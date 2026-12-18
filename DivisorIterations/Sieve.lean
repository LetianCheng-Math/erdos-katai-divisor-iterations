import DivisorIterations.Counting
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! The finite Selberg weights in Section 3. The cutoff is an integer.
We keep the normalizing factor G outside sums until the last step. -/
noncomputable section
namespace EK
open Finset ArithmeticFunction

def mu (n : ℕ) : ℝ := (moebius n:ℤ)
def sieveG (z : ℕ) := ∑ r ∈ Ioc 0 z, mu r ^ 2 / (r.totient:ℝ)
def rawWeight (z d : ℕ) :=
  ∑ r ∈ Ioc 0 z, if d ∣ r then mu (r/d) * mu r / (r.totient:ℝ) else 0
def sieveWeight (z d : ℕ) := d * rawWeight z d / sieveG z

lemma mu_sum (n : ℕ) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) coe_zeta_mul_moebius
  rw [coe_zeta_mul_apply,one_apply] at h
  unfold mu
  rw [← Int.cast_sum, h]
  split <;> simp

lemma mu_delta {z t r : ℕ} (ht : t ∈ Ioc 0 z) (hr : r ∈ Ioc 0 z) :
    (∑ d ∈ Ioc 0 z with t ∣ d, if d ∣ r then mu (r/d) else 0) =
      if t = r then 1 else 0 := by
  obtain ⟨ht',_⟩ := mem_Ioc.mp ht
  obtain ⟨hr',hz⟩ := mem_Ioc.mp hr
  by_cases h : t ∣ r
  · have hp := Nat.div_pos (Nat.le_of_dvd hr' h) ht'
    rw [← sum_filter]
    trans ∑ b ∈ (r/t).divisors, mu b
    · apply sum_bij (fun d _ => r/d)
      · intro d hd
        obtain ⟨hd',hdr⟩ := mem_filter.mp hd
        refine Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd h).mpr ?_,hp.ne'⟩
        rw [mul_comm]
        exact dvd_trans (mul_dvd_mul_left _ (mem_filter.mp hd').2)
          (dvd_of_eq (Nat.div_mul_cancel hdr))
      · intro a ha b hb he
        exact (Nat.div_div_self (mem_filter.mp ha).2 hr'.ne').symm.trans
          ((congrArg (fun i => r/i) he).trans (Nat.div_div_self (mem_filter.mp hb).2 hr'.ne'))
      · intro b hb
        have hd := Nat.dvd_of_mem_divisors hb
        have hbr := dvd_trans hd (Nat.div_dvd_of_dvd h)
        have hb' := Nat.pos_of_mem_divisors hb
        have hx := Nat.div_dvd_of_dvd hbr
        refine ⟨r/b,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨Nat.div_pos (Nat.le_of_dvd hr' hbr) hb', (Nat.div_le_self _ _).trans hz⟩,?_⟩,hx⟩,
            Nat.div_div_self hbr hr'.ne'⟩
        rw [Nat.dvd_div_iff_mul_dvd hbr,mul_comm]
        exact (Nat.dvd_div_iff_mul_dvd h).mp hd
      · intros; rfl
    · simp only [mu_sum, Nat.div_eq_iff_eq_mul_left ht' h, one_mul,eq_comm]
  · rw [ite_eq_right (show t ≠ r by rintro rfl; exact h (dvd_refl _))]
    exact sum_eq_zero fun d hd => ite_eq_right (fun hh => h (dvd_trans (mem_filter.mp hd).2 hh))

theorem sieve_inversion {z t : ℕ} (ht : t ∈ Ioc 0 z) :
    (∑ d ∈ Ioc 0 z with t ∣ d, rawWeight z d) = mu t / (t.totient:ℝ) := by
  unfold rawWeight
  rw [sum_comm]
  trans ∑ r ∈ Ioc 0 z, if t = r then mu r / (r.totient:ℝ) else 0
  · apply sum_congr rfl
    intro r hr
    have h := mu_delta ht hr
    calc
      _ = (∑ d ∈ Ioc 0 z with t ∣ d, if d ∣ r then mu (r/d) else 0) *
          (mu r / (r.totient:ℝ)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro d _
          split <;> ring
      _ = _ := by rw [h]; split <;> ring
  · rw [sum_ite_eq,ite_eq_left ht]


lemma expanded_gcd {z d e : ℕ} (hd : d ∈ Ioc 0 z) (he : e ∈ Ioc 0 z) :
    (∑ r ∈ Ioc 0 z, if r ∣ d ∧ r ∣ e then (r.totient:ℝ) else 0) = (d.gcd e:ℝ) := by
  have hp := Nat.gcd_pos_of_pos_left e (mem_Ioc.mp hd).1
  have h : (Ioc 0 z).filter (fun r => r ∣ d ∧ r ∣ e) = (d.gcd e).divisors := by
    ext r
    rw [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun hr => ⟨hr.2,hp.ne'⟩,fun hr => ⟨mem_Ioc.mpr
      ⟨Nat.pos_of_dvd_of_pos hr.1.2 (mem_Ioc.mp he).1,
        (Nat.le_of_dvd (mem_Ioc.mp hd).1 hr.1.1).trans (mem_Ioc.mp hd).2⟩,hr.1⟩⟩
  rw [← sum_filter,h,← Nat.cast_sum,Nat.sum_totient]

theorem sieve_diagonal (z : ℕ) (w : ℕ → ℝ) :
    (∑ d ∈ Ioc 0 z, ∑ e ∈ Ioc 0 z, w d * w e * (d.gcd e:ℝ)) =
    ∑ r ∈ Ioc 0 z, (r.totient:ℝ) * (∑ d ∈ Ioc 0 z with r ∣ d, w d)^2 := by
  let S := Ioc 0 z
  trans ∑ d ∈ S, ∑ e ∈ S, ∑ r ∈ S, (r.totient:ℝ) *
      ((if r ∣ d then w d else 0)*(if r ∣ e then w e else 0))
  · apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro e he
    rw [← expanded_gcd hd he, mul_sum]
    apply sum_congr rfl
    intro r _
    by_cases a : r ∣ d <;> by_cases b : r ∣ e <;> simp [a,b]
    ring
  · conv_lhs =>
      arg 2; ext d; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [sum_filter, sq, sum_mul, mul_sum]
    apply sum_congr rfl
    intro d _
    rw [mul_sum, mul_sum]

theorem raw_main_term (z : ℕ) :
    (∑ d ∈ Ioc 0 z, ∑ e ∈ Ioc 0 z, rawWeight z d * rawWeight z e * (d.gcd e:ℝ)) =
    sieveG z := by
  rw [sieve_diagonal]
  apply sum_congr rfl
  intro r hr
  have hp : 0 < (r.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Ioc.mp hr).1
  rw [sieve_inversion hr]
  field_simp


lemma sieveG_pos {z : ℕ} (hz : 1 ≤ z) : 0 < sieveG z := by
  have h := single_le_sum (s:=Ioc 0 z) (f:=fun r : ℕ => mu r^2 / (r.totient:ℝ))
    (fun _ _ => by positivity) (mem_Ioc.mpr ⟨Nat.zero_lt_one,hz⟩)
  exact lt_of_lt_of_le (by simp [mu]) h

lemma sieveWeight_one {z : ℕ} (hz : 1 ≤ z) : sieveWeight z 1 = 1 := by
  have he : rawWeight z 1 = sieveG z := by simp [rawWeight,sieveG,sq]
  rw [sieveWeight, he,Nat.cast_one,one_mul,div_self (sieveG_pos hz).ne']

lemma sieveWeight_bound {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |sieveWeight z d| ≤ d := by
  have h : |rawWeight z d| ≤ sieveG z := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    apply sum_le_sum
    intro r _
    split
    · rw [abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r.totient)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h₁ : |mu (r/d)| ≤ 1 := by unfold mu; exact_mod_cast abs_moebius_le_one
      have h₂ : |mu r| ≤ mu r ^ 2 := by
        have h' : |(moebius r:ℤ)| ≤ (moebius r:ℤ)^2 := by
          rw [← sq_abs]
          generalize |(moebius r:ℤ)| = x
          rcases (show x ≤ 0 ∨ 1 ≤ x by omega) with h|h <;> nlinarith
        unfold mu
        exact_mod_cast h'
      exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans h₂
    · rw [abs_zero]; positivity
  rw [sieveWeight,abs_div,abs_mul,abs_of_pos (sieveG_pos hz),abs_of_nonneg (Nat.cast_nonneg _)]
  exact (div_le_iff₀ (sieveG_pos hz)).mpr (mul_le_mul_of_nonneg_left h (by positivity))

theorem sieve_main_term {z : ℕ} (hz : 1 ≤ z) :
    (∑ d ∈ Ioc 0 z, ∑ e ∈ Ioc 0 z,
      sieveWeight z d * sieveWeight z e / (d.lcm e:ℝ)) = 1 / sieveG z := by
  have hG := sieveG_pos hz
  trans (∑ d ∈ Ioc 0 z, ∑ e ∈ Ioc 0 z, rawWeight z d * rawWeight z e *
    (d.gcd e:ℝ)) / (sieveG z)^2
  · rw [div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [sum_mul]
    apply sum_congr rfl
    intro e he
    have hp : (0:ℝ) < d.lcm e := by
      exact_mod_cast Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1
    have hg : (d.gcd e:ℝ) * d.lcm e = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
    unfold sieveWeight
    field_simp
    linear_combination -(rawWeight z d * rawWeight z e) * hg
  · rw [raw_main_term]
    field_simp

end EK
