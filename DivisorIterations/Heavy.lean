import DivisorIterations.Inverse

/-! The inverse-counting step for prime factors with multiplicity,
specialised to the arithmetic function in the paper. -/
noncomputable section
namespace EK
open Real Finset

def heavy (n : ℕ) (U : ℝ) :=
  ∑ p ∈ n.primeFactors.filter (fun p : ℕ => U ≤ (p:ℝ)), (n.factorization p:ℝ)

lemma count_subset (S : Finset ℕ) (n : ℕ) :
    ∑ p ∈ S, (n.factorization p:ℝ) ≤ (bigOmega n:ℝ) := by
  unfold bigOmega
  rw [Nat.cast_sum]
  trans ∑ p ∈ S ∪ n.primeFactors, (n.factorization p:ℝ)
  · exact sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => by positivity)
  apply le_of_eq
  symm
  apply sum_subset subset_union_right
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
  rw [not_not.mp hp,Nat.cast_zero]

lemma column_bound {n : ℕ} (hn : exp (exp 1) ≤ (n:ℝ)) (S : Finset ℕ)
    {p : ℕ} (hp : p ∈ n.primeFactors) :
    ∑ q ∈ S, ((n.factorization p + 1 : ℕ).factorization q:ℝ) ≤ 8*Y n := by
  have hn' : 0 < n := by exact_mod_cast (Real.exp_pos _).trans_le hn
  have he : (n.factorization p:ℝ) ≤ (bigOmega n:ℝ) := by
    exact_mod_cast single_le_sum (f:=fun i => n.factorization i) (fun _ _ => Nat.zero_le _) hp
  have hx : 1 ≤ log n := by
    have ht := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at ht
    linarith [Real.add_one_le_exp 1]
  refine (count_subset S _).trans ((bigOmega_bound (Nat.succ_pos _)).trans ?_)
  have hl := Real.log_le_log (show (0:ℝ) < ((n.factorization p + 1 : ℕ):ℝ) by positivity)
    (show ((n.factorization p + 1 : ℕ):ℝ) ≤ 3*log n by
      push_cast; linarith [bigOmega_bound hn'])
  rw [Real.log_mul (by norm_num) (by linarith)] at hl
  change _ ≤ log 3 + Y n at hl
  linarith [big_Y hn, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

/-- If d(n) has M prime factors ≥ U with multiplicity, n has at least
U*M/(32 log log n) prime factors ≥ M/(32 log log n), also with multiplicity. -/
theorem heavy_preimage {n : ℕ} (hn : exp (exp 1) ≤ (n:ℝ)) {M U : ℝ}
    (hM : 0 < M) (hU : 0 < U) (hh : M ≤ heavy (tau n) U) :
    U * (M / (32*Y n)) ≤ heavy n (M / (32*Y n)) := by
  let T := (tau n).primeFactors.filter (fun q : ℕ => U ≤ (q:ℝ))
  let k := fun p : ℕ => ∑ q ∈ T, ((n.factorization p + 1 : ℕ).factorization q:ℝ)
  have hn' : 0 < n := by exact_mod_cast (Real.exp_pos _).trans_le hn
  rw [show 32*Y n = 4*(8*Y n) by ring]
  apply inverse_count n.primeFactors (fun p => (n.factorization p:ℝ)) k hM hU
    (by linarith [big_Y hn])
  · intro p hp
    have h₁ := Nat.prime_of_mem_primeFactors hp
    refine ⟨h₁.pos,by positivity,column_bound hn T hp,?_⟩
    have h₂ := h₁.factorization_pos_of_dvd hn'.ne' (Nat.dvd_of_mem_primeFactors hp)
    intro hpos
    by_contra! h
    apply hpos.ne'
    apply sum_eq_zero
    intro q hq
    have hh' : ((n.factorization p + 1 : ℕ):ℝ) < q := by
      push_cast
      linarith [(show (1:ℝ) ≤ n.factorization p by exact_mod_cast h₂), (mem_filter.mp hq).2]
    rw [Nat.factorization_eq_zero_of_lt (by exact_mod_cast hh'), Nat.cast_zero]
  · refine hh.trans (le_of_eq ?_)
    unfold k
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [tau, Nat.card_divisors hn'.ne', Nat.factorization_prod_apply (by intros; omega),
      Nat.cast_sum]

end EK
