import DivisorIterations.Poisson

/-! Shifted Poisson weights on the integers. A change of parameter gives
exponential tails on both sides of the central interval. -/
noncomputable section
namespace EK
open Finset Real

def shifted (f : ℕ → ℝ) (i : ℕ) (j : ℤ) : ℝ :=
  if (i:ℤ) ≤ j then f (j-i).toNat else 0

lemma shifted_nonneg {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (i : ℕ) (j : ℤ) :
    0 ≤ shifted f i j := by unfold shifted; split; exact hf _; exact le_rfl

lemma shifted_sum (f : ℕ → ℝ) (i : ℕ) (S : Finset ℤ) :
    ∑ j ∈ S, shifted f i j =
      ∑ k ∈ (S.filter (fun j : ℤ => (i:ℤ) ≤ j)).image (fun j : ℤ => (j-i).toNat), f k := by
  unfold shifted
  rw [← sum_filter, sum_image]
  intro a ha b hb h
  change (a-i).toNat = (b-i).toNat at h
  have := (mem_filter.mp ha).2
  have := (mem_filter.mp hb).2
  omega

lemma shifted_mass {y : ℝ} (hy : 0 < y) (i : ℕ) (S : Finset ℤ) :
    ∑ j ∈ S, shifted (poisson y) i j ≤ 2 := by
  rw [shifted_sum]
  exact le_trans (sum_le_sum fun j _ => energy_major hy j) (energy_mass hy _)

lemma shifted_variation {Z : ℝ} (hz : 1024 ≤ Z) (i : ℕ) (S : Finset ℤ) :
    Real.sqrt Z * ∑ j ∈ S,
      |shifted (poisson (Z+16)) i j - shifted (poisson (Z+16)) i (j-1)| ≤ 2 := by
  let y := Z+16
  have hy : 0 < y := by unfold y; linarith
  have h₁ : Real.sqrt Z ^ 2 ≤ 4*y := by
    rw [Real.sq_sqrt (by linarith)]
    unfold y; linarith
  rw [mul_sum]
  apply le_trans (b:=∑ j ∈ S, shifted (energy y) i j)
  · apply sum_le_sum
    intro j _
    change Real.sqrt Z * |shifted (poisson y) i j - shifted (poisson y) i (j-1)| ≤ _
    rcases lt_trichotomy j (i:ℤ) with h|rfl|h
    · simp [shifted,show ¬(i:ℤ) ≤ j by omega,show ¬(i:ℤ) ≤ j-1 by omega]
    · simp only [shifted,le_refl,ite_true,sub_self,Int.toNat_zero,
        ite_eq_right (show ¬(i:ℤ) ≤ (i:ℤ)-1 by omega),sub_zero,abs_of_pos (poisson_pos hy 0)]
      have h₂ : Real.sqrt Z ≤ 1+y := by nlinarith [Real.sqrt_nonneg Z]
      unfold energy
      apply mul_le_mul_of_nonneg_right _ (poisson_pos hy 0).le
      rw [Nat.cast_zero,zero_sub,neg_sq,sq,mul_div_cancel_right₀ _ hy.ne']
      exact h₂
    · simp only [shifted,ite_eq_left h.le,ite_eq_left (show (i:ℤ) ≤ j-1 by omega)]
      rw [show (j-i).toNat = (j-1-i).toNat+1 by omega]
      exact poisson_diff hy (Real.sqrt_nonneg Z) h₁ _
  · rw [shifted_sum]
    exact energy_mass hy _

lemma change_parameter (y t : ℝ) (k : ℕ) :
    poisson y k = exp (y*(exp t-1)-(k:ℝ)*t) * poisson (y*exp t) k := by
  unfold poisson
  rw [mul_pow,← Real.exp_nat_mul]
  have h : -y = (y*(exp t-1)-(k:ℝ)*t) + -(y*exp t) + (k:ℝ)*t := by ring
  conv_lhs => enter [1,1]; rw [h]
  rw [Real.exp_add,Real.exp_add]
  ring

lemma poisson_tails {Z : ℝ} (hz : 1024 ≤ Z) {r i : ℕ} (hi : i ≤ 2*r)
    {j : ℤ} (hj : Z/2 < |(j:ℝ)-Z|) :
    exp (Z/1024) * shifted (poisson (Z+16)) i j ≤ exp (r/64) *
      (shifted (poisson ((Z+16)*exp (1/256))) i j +
       shifted (poisson ((Z+16)*exp (-(1:ℝ)/256))) i j) := by
  by_cases h : (i:ℤ) ≤ j
  swap
  · simp [shifted,h]
  simp only [shifted, ite_eq_left h]
  let k := (j-i).toNat
  have hk : (k:ℝ)+(i:ℝ) = j := by exact_mod_cast (show (k:ℤ)+i = j by unfold k; omega)
  have hi' : (i:ℝ) ≤ 2*r := by exact_mod_cast hi
  have hZ : 0 < Z+16 := by linarith
  have hc : ∀ t : ℝ, Z/1024+(Z+16)*(exp t-1)-(k:ℝ)*t ≤ r/64 →
      exp (Z/1024) * poisson (Z+16) k ≤ exp (r/64) * poisson ((Z+16)*exp t) k := by
    intro t ht
    rw [change_parameter (Z+16) t k,← mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (poisson_pos (by positivity) k).le
  rw [mul_add]
  rcases lt_abs.mp hj with h|h
  · refine le_trans (hc (1/256) ?_) (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (poisson_pos (by positivity) _).le))
    have he := Real.exp_bound_div_one_sub_of_interval
      (show (0:ℝ) ≤ 1/256 by norm_num) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left he hZ.le,Nat.cast_nonneg (α:=ℝ) r]
  · refine le_trans (hc (-1/256) ?_) (le_add_of_nonneg_left
      (mul_nonneg (Real.exp_pos _).le (poisson_pos (by positivity) _).le))
    have he : exp (-1/256) ≤ (1/256 + 1)⁻¹ := by
      rw [neg_div,Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) (Real.add_one_le_exp (1/256))
    nlinarith [mul_le_mul_of_nonneg_left he hZ.le, Nat.cast_nonneg (α:=ℝ) r,
      Nat.cast_nonneg (α:=ℝ) i]

end EK
