import DivisorIterations.Distribution

/-! Unconditional conclusions. The last statement expands the two stopping
times using only the divisor finset, real logarithm, iteration and minima. -/
noncomputable section
namespace EK
open Real Finset Filter Topology

theorem erdos_katai : MeanConjecture :=
  mean_of_local local_distribution

theorem uniform_moments {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ I, Window x I →
      ∑ n ∈ I, |(K n:ℝ) - L x|^p ≤ I.card * A * (width (L x))^p :=
  moments_of_local local_distribution hp

theorem real_mean_error :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      |total ⌊x⌋₊ / x - L x| ≤ A * width (L x) :=
  real_mean_error_of_local local_distribution

theorem real_mean :
    Tendsto (fun x : ℝ => (total ⌊x⌋₊ / x) / L x) atTop (𝓝 1) :=
  real_mean_of_local local_distribution

lemma first_eq_min {P : ℕ → Prop} {m : ℕ} (hm : P m) (h : ∀ i < m, ¬ P i) :
    sInf {i : ℕ | P i} = m := by
  have hn : {i : ℕ | P i}.Nonempty := ⟨m,hm⟩
  exact le_antisymm (Nat.sInf_le hm) (le_of_not_gt fun ht => h _ ht (Nat.sInf_mem hn))

theorem divisor_min (n : ℕ) (hn : 2 ≤ n) :
    sInf {j : ℕ | (fun m : ℕ => m.divisors.card)^[j] n = 2} = K n :=
  first_eq_min (P:=fun j => tau^[j] n = 2) (first_hit n hn).1 (first_hit n hn).2

theorem logarithm_min (x : ℝ) :
    sInf {j : ℕ | Real.log^[j] x < 1} = L x :=
  first_eq_min (P:=fun j => Real.log^[j] x < 1) (L_spec x).1
    (fun i hi => not_lt_of_ge ((L_spec x).2 i hi))

lemma total_eq (N : ℕ) :
    (∑ n ∈ Icc 2 N, (↑(sInf {j : ℕ |
      (fun m : ℕ => m.divisors.card)^[j] n = 2}) : ℝ)) = total N := by
  trans ∑ n ∈ Icc 2 N, (K n:ℝ)
  · exact sum_congr rfl fun n hn => congrArg (Nat.cast : ℕ → ℝ) (divisor_min n (mem_Icc.mp hn).1)
  · unfold total
    apply sum_subset
    · intro i hi
      rw [mem_Icc] at hi
      rw [mem_Ioc]; omega
    · intro i hi hh
      rw [mem_Ioc] at hi
      rw [mem_Icc] at hh
      rw [K_small (by omega), Nat.cast_zero]

/-- The mean stopping time from 2 through floor x, divided by the number of
iterated natural logarithms needed to fall strictly below 1, tends to 1.
The statement uses no project-specific definitions or hypotheses. -/
theorem erdos_katai_explicit :
    Tendsto (fun x : ℝ =>
      ((∑ n ∈ Icc 2 ⌊x⌋₊, (↑(sInf {j : ℕ |
        (fun m : ℕ => m.divisors.card)^[j] n = 2}) : ℝ)) / x) /
        (↑(sInf {j : ℕ | Real.log^[j] x < 1}) : ℝ)) atTop (𝓝 1) := by
  simp only [total_eq, logarithm_min]
  exact real_mean

end EK
