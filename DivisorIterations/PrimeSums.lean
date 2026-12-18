import DivisorIterations.Counting

/-! Elementary Mertens upper bound for the terminal step. The sharper
coefficient-one Mertens estimate in the local sieve is a separate matter. -/
noncomputable section
namespace EK
open Finset Real

lemma log_prime_factors {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, log p ≤ log n := by
  have h : (∏ p ∈ n.primeFactors, (p:ℝ)) ≤ n := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hp : ∀ p ∈ n.primeFactors, (0:ℝ) < p :=
    fun p ha => by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).pos
  have hl := Real.log_le_log (Finset.prod_pos hp) h
  rwa [Real.log_prod fun _ h => (hp _ h).ne'] at hl

theorem log_prime_sum {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ S, log p / (p:ℝ) ≤ 2 * log n := by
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
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ S, 2 * (((n/p:ℕ):ℝ) * log p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hprime,hp'⟩ := hS p hp
      have ht := Nat.lt_div_mul_add (a:=n) hprime.pos
      have hp₁ : 1 ≤ n/p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa)
      have hm : n ≤ 2*(n/p)*p := by nlinarith
      have hp₀ : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hr : (n:ℝ) / p ≤ 2 * ((n/p:ℕ):ℝ) :=
        (div_le_iff₀ hp₀).mpr (by exact_mod_cast hm)
      convert mul_le_mul_of_nonneg_right hr (Real.log_natCast_nonneg p) using 1 <;> ring
    _ ≤ _ := by rw [← mul_sum]; linarith

lemma prime_band (S : Finset ℕ) {z : ℝ} (hz : 0 < z)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ z ≤ log p ∧ (p:ℝ) ≤ exp (2*z)) :
    ∑ p ∈ S, (1:ℝ) / p ≤ 4 := by
  let n := ⌊exp (2*z)⌋₊
  have h : 0 < n := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    (by rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr (by positivity))
  have hh := log_prime_sum h S fun p hp =>
    ⟨(hS p hp).1,(Nat.le_floor_iff (Real.exp_pos _).le).mpr (hS p hp).2.2⟩
  have hlog : log n ≤ 2*z := by
    simpa [n] using Real.log_le_log (show (0:ℝ) < n by positivity) (Nat.floor_le (Real.exp_pos (2*z)).le)
  apply le_of_mul_le_mul_left _ hz
  rw [mul_sum]
  refine le_trans (b:=∑ p ∈ S, log p / (p:ℝ)) ?_ (by linarith)
  apply sum_le_sum
  intro p hp
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (hS p hp).2.1 (by positivity)

theorem harmonic_primes (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ exp (2^k)) :
    ∑ p ∈ S, (1:ℝ)/p ≤ 4*((k:ℝ)+1) := by
  induction k generalizing S with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_add,mul_one] at *
    apply prime_band S (z:=1/2) (by norm_num)
    intro p hp
    obtain ⟨ha,hb⟩ := hS p hp
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h
    exact ⟨ha,le_trans (by linarith : (1:ℝ)/2 ≤ log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast ha.two_le)), by norm_num; exact hb⟩
  | succ k ih =>
    let P := fun p : ℕ => (p:ℝ) ≤ exp (2^k)
    rw [← sum_filter_add_sum_filter_not S P]
    have h₁ := ih (S.filter P) (fun p hp =>
      ⟨(hS p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    have h₂ : ∑ p ∈ S.filter (fun p => ¬P p), (1:ℝ)/p ≤ 4 := by
      apply prime_band _ (z:=2^k) (by positivity)
      intro p hp
      obtain ⟨hm,ht⟩ := mem_filter.mp hp
      obtain ⟨ha,hb⟩ := hS p hm
      have hl : exp (2^k) ≤ (p:ℝ) := (lt_of_not_ge ht).le
      refine ⟨ha,?_,?_⟩
      · simpa using Real.log_le_log (Real.exp_pos _) hl
      · simpa only [pow_succ',mul_comm] using hb
    rw [Nat.cast_succ]
    linarith

end EK
