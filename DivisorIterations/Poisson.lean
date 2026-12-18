import DivisorIterations.Transfer

/-! Finite Poisson bounds. A telescoping second moment also controls
the variation on blocks, without any asymptotic factorial estimate. -/
noncomputable section
namespace EK
open Real Finset

def poisson (y : ℝ) (j : ℕ) := exp (-y) * (y^j / (j.factorial:ℝ))
def energy (y : ℝ) (j : ℕ) := (1 + ((j:ℝ)-y)^2 / y) * poisson y j

lemma poisson_pos {y : ℝ} (hy : 0 < y) (j : ℕ) : 0 < poisson y j := by
  unfold poisson
  positivity

lemma energy_major {y : ℝ} (hy : 0 < y) (j : ℕ) : poisson y j ≤ energy y j := by
  unfold energy
  exact le_mul_of_one_le_left (poisson_pos hy j).le (by simp; positivity)

lemma energy_pos {y : ℝ} (hy : 0 < y) (j : ℕ) : 0 < energy y j :=
  (poisson_pos hy j).trans_le (energy_major hy j)

lemma poisson_step (y : ℝ) (j : ℕ) : ((j:ℝ)+1)*poisson y (j+1) = y*poisson y j := by
  unfold poisson
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

lemma poisson_mass {y : ℝ} (hy : 0 < y) (n : ℕ) : ∑ j ∈ range n, poisson y j ≤ 1 := by
  unfold poisson
  rw [← mul_sum]
  simpa [← Real.exp_add] using mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hy.le n)
    (Real.exp_pos (-y)).le

lemma energy_mass {y : ℝ} (hy : 0 < y) (S : Finset ℕ) :
    ∑ j ∈ S, energy y j ≤ 2 := by
  let n := S.sup id + 1 + ⌈y⌉₊
  have hsub : S ⊆ range n := by
    intro j hj
    have h : j ≤ S.sup id := le_sup (f:=id) hj
    rw [mem_range]; unfold n; omega
  have hn : y ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  let f := fun j : ℕ => ((j:ℝ)-y)*((j:ℝ)*poisson y j)
  have h : ∀ j : ℕ, y*energy y j + (f (j+1)-f j) = 2*y*poisson y j := by
    intro j
    unfold f energy
    rw [Nat.cast_add,Nat.cast_one,poisson_step]
    field_simp
    ring
  have hm := sum_congr (s₁:=range n) rfl (fun j _ => h j)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,sum_range_sub] at hm
  have h₀ : f 0 = 0 := by simp [f]
  have h₁ : 0 ≤ f n := mul_nonneg (sub_nonneg.mpr hn)
    (mul_nonneg (Nat.cast_nonneg _) (poisson_pos hy n).le)
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => (energy_pos hy j).le)) ?_
  apply le_of_mul_le_mul_left _ hy
  nlinarith [poisson_mass hy n]

lemma poisson_diff {y : ℝ} (hy : 0 < y) {m : ℝ} (_hm : 0 ≤ m) (hm' : m^2 ≤ 4*y)
    (j : ℕ) : m*|poisson y (j+1)-poisson y j| ≤ energy y (j+1) := by
  have he : y * (poisson y (j+1)-poisson y j) =
      (y-((j:ℝ)+1))*poisson y (j+1) := by linarith [poisson_step y j]
  have h : m*|y-((j:ℝ)+1)| ≤ y + ((j:ℝ)+1-y)^2 := by
    nlinarith [sq_nonneg (m-2*|y-((j:ℝ)+1)|),sq_abs (y-((j:ℝ)+1))]
  apply le_of_mul_le_mul_left _ hy
  have he' := congrArg (fun z : ℝ => |z|) he
  simp only [abs_mul, abs_of_pos hy, abs_of_pos (poisson_pos hy _)] at he'
  rw [mul_left_comm,he']
  unfold energy
  rw [Nat.cast_add,Nat.cast_one]
  convert mul_le_mul_of_nonneg_right h (poisson_pos hy (j+1)).le using 1
  · ring
  · field_simp

lemma block_diff {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : (m:ℝ)^2 ≤ 4*y)
    {a i j : ℕ} (hi : a ≤ i) (hij : i ≤ j) (hj : j < a+m) :
    (m:ℝ)*|poisson y j - poisson y i| ≤ ∑ r ∈ Ico a (a+m), energy y r := by
  have h := abs_sum_le_sum_abs (fun k => poisson y (k+1) - poisson y k) (Ico i j)
  rw [sum_Ico_sub (poisson y) hij] at h
  refine le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m)) ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum (fun k _ => poisson_diff hy (Nat.cast_nonneg m) hm k)) ?_
  rw [sum_Ico_add' (energy y)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => (energy_pos hy r).le)
  intro r h
  rw [mem_Ico] at h ⊢
  omega

theorem block_peak {y : ℝ} (hy : 0 < y) {m : ℕ} (hm : (m:ℝ)^2 ≤ 4*y)
    {a j : ℕ} (hj : j ∈ Ico a (a+m)) :
    m * poisson y j ≤ 2 * ∑ r ∈ Ico a (a+m), energy y r := by
  let J := Ico a (a+m)
  have hc : J.card = m := by simp [J,Nat.card_Ico]
  have hp : (0:ℝ) < m := by
    have h := mem_Ico.mp hj
    exact_mod_cast (show 0 < m by omega)

  have hh : ∀ i ∈ J, (m:ℝ) * (poisson y j - energy y i) ≤ ∑ r ∈ J, energy y r := by
    intro i hi
    refine le_trans (b:=(m:ℝ)*|poisson y j - poisson y i|)
      (mul_le_mul_of_nonneg_left (by linarith [energy_major hy i, le_abs_self (poisson y j - poisson y i)]) hp.le) ?_
    rcases le_total i j with h|h
    · exact block_diff hy hm (mem_Ico.mp hi).1 h (mem_Ico.mp hj).2
    · rw [abs_sub_comm]
      exact block_diff hy hm (mem_Ico.mp hj).1 h (mem_Ico.mp hi).2
  have h := sum_le_sum hh
  rw [← mul_sum,sum_sub_distrib, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hc] at h
  apply le_of_mul_le_mul_left _ hp
  change _ ≤ (m:ℝ) * (2 * ∑ r ∈ J, energy y r)
  linarith

end EK
