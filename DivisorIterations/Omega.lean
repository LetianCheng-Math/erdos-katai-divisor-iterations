import DivisorIterations.PrimeSums

/-! Counting distinct prime factors on intervals of length at least √X. -/
noncomputable section
namespace EK
open Real Finset

lemma few_big_primes {X : ℝ} {I : Finset ℕ} (hI : Window X I) (hH : (2:ℝ) ≤ I.card)
    {v : ℕ} (hv : v ∈ I) :
    ((v.primeFactors.filter (fun p => I.card < p)).card:ℝ) ≤ 3 := by
  have h₂ : (1:ℝ) < I.card := by linarith
  have hpos := window_pos hI hv
  have hx : X ≤ (I.card:ℝ)^2 := (Real.sqrt_le_iff.mp hI.2.2).2
  have hl := Real.log_pos h₂
  apply le_of_mul_le_mul_right _ hl
  rw [← nsmul_eq_mul, ← sum_const]
  calc
    _ ≤ ∑ p ∈ v.primeFactors.filter (fun p => I.card < p), log p :=
      sum_le_sum fun p hp => Real.log_le_log (by linarith)
        (by exact_mod_cast (mem_filter.mp hp).2.le)
    _ ≤ ∑ p ∈ v.primeFactors, log p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => Real.log_natCast_nonneg i)
    _ ≤ log v := log_prime_factors hpos
    _ ≤ log ((I.card:ℝ)^3) := Real.log_le_log (by positivity)
      (by nlinarith [hI.2.1 v hv, mul_le_mul_of_nonneg_right hH (sq_nonneg (I.card:ℝ))])
    _ = _ := by rw [Real.log_pow]; norm_num


lemma primes_cutoff {X u : ℝ} (hu : 6 ≤ u) (hx : exp u < X) (hy : Y X ≤ exp u)
    {v : ℕ} (hv : (v:ℝ) ≤ 2*X) :
    (v:ℝ) ≤ exp (2^⌈4 * exp u⌉₊) := by
  have he : 1 ≤ exp u := by linarith [Real.add_one_le_exp u]
  have hx' : 1 < X := by linarith
  have hh : log X ≤ exp (exp u) := (Real.log_le_iff_le_exp (Real.log_pos hx')).mp hy
  have h₂ : 1/2 ≤ log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2⁻¹)
    rw [Real.log_inv] at h
    linarith
  have ha : exp (2*exp u) ≤ 2^⌈4 * exp u⌉₊ := by
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [Real.log_pow]
    nlinarith [Nat.le_ceil (4*exp u)]
  refine hv.trans ((Real.log_le_iff_le_exp (by linarith)).mp ?_)
  rw [Real.log_mul (by norm_num) (by linarith)]
  rw [two_mul, Real.exp_add] at ha
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2), Real.add_one_le_exp (exp u)]

theorem omega_window {u X : ℝ} {I : Finset ℕ} (hI : Window X I)
    (hu : 6 ≤ u) (hx : exp u < X) (hy : Y X ≤ exp u) :
    ∑ v ∈ I, (v.primeFactors.card:ℝ) ≤ I.card * 28 * exp u := by
  let S := (I.biUnion Nat.primeFactors).filter (fun p => p ≤ I.card)
  have he : 1 ≤ exp u := by linarith [Real.add_one_le_exp u]
  have hH : (2:ℝ) ≤ I.card := by
    have hx' : X ≤ (I.card:ℝ)^2 := (Real.sqrt_le_iff.mp hI.2.2).2
    nlinarith [Real.add_one_le_exp u, Nat.cast_nonneg (α:=ℝ) I.card]
  have hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ exp (2^⌈4*exp u⌉₊) := by
    intro p hp
    obtain ⟨v,hv,hpv⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors hpv, primes_cutoff hu hx hy
      (le_trans (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hpv)) (hI.2.1 v hv))⟩
  have hs : (S.card:ℝ) ≤ I.card := by
    have hsub : S ⊆ Ioc 0 I.card :=
      fun p hp => mem_Ioc.mpr ⟨(hS p hp).1.pos,(mem_filter.mp hp).2⟩
    simpa using Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)
  have hh : ∑ p ∈ S, (1:ℝ)/p ≤ 24 * exp u := by
    refine (harmonic_primes _ S hS).trans ?_
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 4 * exp u by positivity)]
  have hv : ∀ v ∈ I, (v.primeFactors.card:ℝ) ≤
      (∑ p ∈ S, if p ∣ v then (1:ℝ) else 0) + 3 := by
    intro v hi
    have hsub : v.primeFactors.filter (fun p => ¬I.card < p) ⊆ S.filter (fun p => p ∣ v) := by
      intro p hp
      obtain ⟨ha,hb⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨v,hi,ha⟩,le_of_not_gt hb⟩,Nat.dvd_of_mem_primeFactors ha⟩
    rw [sum_boole, ← card_filter_add_card_filter_not (s:=v.primeFactors) (p:=fun p => I.card < p),
      Nat.cast_add, add_comm]
    exact add_le_add (Nat.cast_le.mpr (card_le_card hsub)) (few_big_primes hI hH hi)
  apply le_trans (sum_le_sum hv)
  rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul]
  have hcount : ∀ p ∈ S, (∑ v ∈ I, if p ∣ v then (1:ℝ) else 0) ≤ I.card*(1/(p:ℝ))+1 := by
    intro p hp
    rw [sum_boole, mul_one_div]
    exact count_multiples hI (hS p hp).1.pos
  apply le_trans (add_le_add (sum_le_sum hcount) (le_refl _))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  nlinarith [Nat.cast_nonneg (α:=ℝ) I.card]

end EK
