import DivisorIterations.PrimeSums
import Mathlib.NumberTheory.Chebyshev

/-! A coefficient-one upper bound for prime reciprocal sums via
Chebyshev's theta bound and partial summation. -/
noncomputable section
namespace EK
open Finset Real

theorem sharp_log_prime_sum {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ S, log p / (p:ℝ) ≤ log n + 3 := by
  have hn' : (0:ℝ) < n := by positivity
  have hsum : ∑ p ∈ S, ((n / p : ℕ):ℝ) * log p ≤ (n:ℝ) * log n := by
    calc
      _ = ∑ p ∈ S, ∑ i ∈ range n, if p ∣ i+1 then log p else 0 := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter, sum_const, nsmul_eq_mul,Nat.card_multiples]
      _ ≤ ∑ _i ∈ range n, log n := by
        rw [sum_comm]
        apply sum_le_sum
        intro i hi
        rw [← sum_filter]
        have hsub : S.filter (fun p => p ∣ i+1) ⊆ (i+1).primeFactors := by
          intro p hp
          obtain ⟨hs,hd⟩ := mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨(hS p hs).1,hd,by omega⟩
        refine le_trans (sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => Real.log_natCast_nonneg p)) ?_
        exact (log_prime_factors (Nat.succ_pos i)).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast mem_range.mp hi))
      _ = _ := by rw [sum_const, nsmul_eq_mul, card_range]

  have hlog : ∑ p ∈ S, log p ≤ 3*(n:ℝ) := by
    have h := Chebyshev.theta_le_log4_mul_x hn'.le
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h
    have hsub : S ⊆ Nat.primesLE n := fun p hp => Nat.mem_primesLE.mpr (hS p hp).symm
    refine le_trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)) (h.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) hn'.le
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, (((n/p:ℕ):ℝ) * log p + log p) := by
      apply sum_le_sum
      intro p hp
      have hpp := (hS p hp).1.pos
      have h : (n:ℝ) / p ≤ ((n/p:ℕ):ℝ)+1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        rw [add_mul, one_mul]
        exact_mod_cast (Nat.lt_div_mul_add (a:=n) hpp).le
      convert mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p) using 1 <;> ring
    _ ≤ _ := by rw [sum_add_distrib]; linarith

lemma half_log_two : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
  rw [Real.log_inv] at h
  linarith

lemma partial_step {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : t ≤ a+3) :
    log a + 10 - (a+3-t)/a ≤ log b + 10 - (b+3-t)/b := by
  have hb := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have h' := div_le_div_of_nonneg_left (sub_nonneg.mpr ht) ha hab
  have he : (b+3-t)/b = 1-a/b+(a+3-t)/b := by field_simp; ring
  linarith

lemma prime_potential (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    {x : ℝ} (hx : 2 ≤ x) (hs : ∀ p ∈ S, (p:ℝ) ≤ x) :
    ∑ p ∈ S, (1:ℝ)/p ≤ Y x + 10 - (log x + 3 - ∑ p ∈ S, log p/(p:ℝ))/log x := by
  induction S using Finset.induction_on_max generalizing x with
  | empty =>
    have hl := Real.log_le_log (by norm_num) hx
    have hh : 0 < log x := by linarith [half_log_two]
    have hh' := Real.log_le_log (show (0:ℝ)<2⁻¹ by norm_num)
      (show (2:ℝ)⁻¹ ≤ log x by linarith [half_log_two])
    rw [Real.log_inv] at hh'
    have hu : (log x + 3)/log x ≤ 7 := (div_le_iff₀ hh).mpr (by linarith [half_log_two])
    simp only [sum_empty,sub_zero,Y]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  | @insert p S hmax ih =>
    have hpp := hp p (mem_insert_self _ _)
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have h₀ := Real.log_pos (show (1:ℝ)<p by linarith)
    have hlt : ∀ q ∈ insert p S, q ≤ p := by
      intro q hq
      rcases mem_insert.mp hq with rfl|h
      · exact le_rfl
      · exact (hmax q h).le
    have hlog := sharp_log_prime_sum hpp.pos _ fun q hq => ⟨hp q hq,hlt q hq⟩
    apply le_trans _ (partial_step h₀ (Real.log_le_log (by linarith)
      (hs p (mem_insert_self p S))) hlog)
    have hn : p ∉ S := fun h => lt_irrefl _ (hmax p h)
    rw [sum_insert hn,sum_insert hn]
    have h := ih (fun q hq => hp q (mem_insert_of_mem hq)) h₂
      (fun q hq => by exact_mod_cast (hmax q hq).le)
    unfold Y at h
    have he : (log p + 3 - (log p / (p:ℝ) + ∑ q ∈ S, log q / (q:ℝ))) / log p =
        (log p + 3 - ∑ q ∈ S, log q / (q:ℝ))/log p - 1/(p:ℝ) := by
      have ht : 0 < (p:ℝ) := by linarith
      field_simp
      ring
    linarith

theorem prime_reciprocals (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    {x : ℝ} (hx : 2 ≤ x) (hs : ∀ p ∈ S, (p:ℝ) ≤ x) :
    ∑ p ∈ S, (1:ℝ)/p ≤ Y x + 10 := by
  have hx' : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have h := sharp_log_prime_sum hx' S fun p hh =>
    ⟨hp p hh,(Nat.le_floor_iff (by linarith)).mpr (hs p hh)⟩
  have hl := Real.log_le_log (show (0:ℝ) < ⌊x⌋₊ by positivity) (Nat.floor_le (by linarith : 0 ≤ x))
  exact (prime_potential S hp hx hs).trans
    (sub_le_self _ (div_nonneg (by linarith) (Real.log_nonneg (by linarith))))

end EK
