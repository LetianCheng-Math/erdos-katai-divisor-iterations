import DivisorIterations.Mertens

/-! A fixed exponent divisor bound. We keep the absolute constant
unevaluated and pay for the finitely many small primes in logarithms. -/
noncomputable section
namespace EK
open Real Finset

def smallPrimesCost : ℝ := (⌊exp 16⌋₊:ℝ) * 32

lemma smallPrimesCost_nonneg : 0 ≤ smallPrimesCost := by unfold smallPrimesCost; positivity

lemma factor_cost {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    log ((e:ℝ)+1) ≤ (if p ≤ ⌊exp 16⌋₊ then (32:ℝ) else 0) + e*log p/16 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := half_log_two.trans (Real.log_le_log (by norm_num) hp')
  have he := Nat.cast_nonneg (α:=ℝ) e
  split
  · have ht : (e:ℝ)+1 ≤ 32 * exp (e*log p/16) := by
      nlinarith [Real.add_one_le_exp (e*log p/16)]
    have hl := Real.log_le_log (by positivity) ht
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_exp] at hl
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  · rename_i h'
    have hx := (Nat.floor_lt (Real.exp_pos 16).le).mp (lt_of_not_ge h')
    have hlog := (Real.lt_log_iff_exp_lt (show (0:ℝ) < p by linarith)).mpr hx
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < (e:ℝ)+1 by positivity)]

theorem divisor_bound {n : ℕ} (hn : 0 < n) :
    (tau n:ℝ) ≤ exp (smallPrimesCost + log n/16) := by
  have hp : ∀ p ∈ n.primeFactors, (0:ℝ) < p :=
    fun p h => by exact_mod_cast (Nat.prime_of_mem_primeFactors h).pos
  have hh : ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p = log n := by
    have he := congrArg (fun q : ℕ => log (q:ℝ)) (Nat.prod_primeFactors_pow_factorization hn.ne')
    simp only [Nat.cast_prod,Nat.cast_pow] at he
    rw [Real.log_prod (fun p h => (pow_pos (hp p h) _).ne')] at he
    simp only [Real.log_pow] at he
    exact he.symm
  have hs : ∑ p ∈ n.primeFactors, (if p ≤ ⌊exp 16⌋₊ then (32:ℝ) else 0) ≤ smallPrimesCost := by
    have hsub : n.primeFactors.filter (fun p => p ≤ ⌊exp 16⌋₊) ⊆ Ioc 0 ⌊exp 16⌋₊ := by
      intro p h
      obtain ⟨ht,he⟩ := mem_filter.mp h
      exact mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors ht).pos,he⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ioc,Nat.sub_zero] at hc
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num)
  apply (Real.log_le_iff_le_exp (by exact_mod_cast tau_pos hn)).mp
  rw [tau,Nat.card_divisors hn.ne',Nat.cast_prod,Real.log_prod (by intros; positivity)]
  push_cast
  apply le_trans (sum_le_sum fun p h => factor_cost (Nat.prime_of_mem_primeFactors h)
    (n.factorization p))
  rw [sum_add_distrib]
  apply add_le_add hs
  simp only [div_eq_mul_inv,← sum_mul,hh,le_refl]

end EK
