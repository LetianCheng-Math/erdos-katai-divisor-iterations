import DivisorIterations.Tails
import DivisorIterations.Local

/-! A single weight sequence for all intervals at a given scale.
Bounds for arbitrary finite sums include all shifts on the integer line. -/
noncomputable section
namespace EK
open Finset Real

structure Regular (Z : ℝ) (w : ℤ → ℝ) (C : ℝ) : Prop where
  pos : ∀ j, 0 ≤ w j
  mass : ∀ S : Finset ℤ, ∑ j ∈ S, w j ≤ C
  variation : ∀ S : Finset ℤ, Real.sqrt Z * ∑ j ∈ S, |w j-w (j-1)| ≤ C
  tail : ∀ S : Finset ℤ, (∀ j ∈ S, Z/2 < |(j:ℝ)-Z|) →
    exp (Z/1024) * ∑ j ∈ S, w j ≤ C

lemma Regular.scale {Z C : ℝ} {w : ℤ → ℝ} (h : Regular Z w C) {a : ℝ} (ha : 0 ≤ a) :
    Regular Z (fun j => a*w j) (a*C) := by
  refine ⟨fun j => mul_nonneg ha (h.pos j),?_,?_,?_⟩
  · intro S
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.mass S) ha
  · intro S
    simp only [← mul_sub, abs_mul, abs_of_nonneg ha,← mul_sum]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.variation S) ha
  · intro S hS
    rw [← mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.tail S hS) ha

lemma Regular.weaken {Z C D : ℝ} {w : ℤ → ℝ} (h : Regular Z w C) (hc : C ≤ D) :
    Regular Z w D :=
  ⟨h.pos, fun S => (h.mass S).trans hc, fun S => (h.variation S).trans hc,
    fun S hs => (h.tail S hs).trans hc⟩

lemma regular_sum (Z : ℝ) (I : Finset ℕ) (w : ℕ → ℤ → ℝ) (c : ℕ → ℝ)
    (h : ∀ i ∈ I, Regular Z (w i) (c i)) :
    Regular Z (fun j => ∑ i ∈ I, w i j) (∑ i ∈ I, c i) := by
  refine ⟨fun j => sum_nonneg fun i hi => (h i hi).pos j,?_,?_,?_⟩
  · intro S
    rw [sum_comm]; exact sum_le_sum fun i hi => (h i hi).mass S
  · intro S
    simp only [← sum_sub_distrib]
    apply le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun j _ => abs_sum_le_sum_abs (fun i => w i j - w i (j-1)) I))
      (Real.sqrt_nonneg _))
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i hi => (h i hi).variation S
  · intro S hS
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i hi => (h i hi).tail S hS

lemma regular_shift {Z : ℝ} (hz : 1024 ≤ Z) {r i : ℕ} (hi : i ≤ 2*r) :
    Regular Z (shifted (poisson (Z+16)) i) (4*exp (r/64)) := by
  have hy : 0 < Z+16 := by linarith
  have hh : 2 ≤ 4*exp (r/64) := by
    linarith [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (r:ℝ)/64)]
  refine ⟨shifted_nonneg (fun _ => (poisson_pos hy _).le) i,
    fun S => (shifted_mass hy i S).trans hh,fun S => (shifted_variation hz i S).trans hh,?_⟩
  intro S hS
  rw [mul_sum]
  refine (sum_le_sum (fun j hj => poisson_tails hz hi (hS j hj))).trans ?_
  rw [← mul_sum, sum_add_distrib, mul_comm 4]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact le_trans (add_le_add (shifted_mass (by positivity) i S)
    (shifted_mass (by positivity) i S)) (by norm_num)

def bandsAt (X : ℝ) := Ioc 0 (⌊2*log X⌋₊+1)
def weights (X : ℝ) (j : ℤ) :=
  ∑ r ∈ bandsAt X, band r * ∑ i ∈ range (2*r+1), shifted (poisson (Y X+16)) i j

def weightSeries (r : ℕ) := (r:ℝ)^2 * exp (-1/64)^r
def weightC := 12 * (1 + ∑' r : ℕ, weightSeries r)

lemma weightC_pos : 0 < weightC := by
  have h : 0 ≤ ∑' r : ℕ, weightSeries r :=
    tsum_nonneg fun r => by unfold weightSeries; positivity
  unfold weightC; positivity

theorem regular_weights {X : ℝ} (hz : 1024 ≤ Y X) :
    Regular (Y X) (weights X) weightC := by
  have hs : Summable weightSeries :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; norm_num)
  have h : ∀ r ∈ bandsAt X, Regular (Y X)
      (fun j => band r * ∑ i ∈ range (2*r+1), shifted (poisson (Y X+16)) i j)
      (12*weightSeries r) := by
    intro r hr
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast (mem_Ioc.mp hr).1
    have h' := regular_sum (Y X) (range (2*r+1))
      (fun i => shifted (poisson (Y X+16)) i) (fun _ => 4*exp (r/64))
      (fun _ h => regular_shift hz (Nat.le_of_lt_succ (mem_range.mp h)))
    apply (h'.scale (band_nonneg r)).weaken
    rw [sum_const,nsmul_eq_mul,card_range]
    unfold weightSeries band
    push_cast
    rw [← Real.exp_nat_mul,
      show (r:ℝ)*(-1/64) = -r/32 + (r:ℝ)/64 by ring,Real.exp_add]
    have hu : (r:ℝ)*(2*r+1)*4 ≤ 12*(r:ℝ)^2 := by nlinarith
    convert mul_le_mul_of_nonneg_right hu
      (show 0 ≤ exp (-(r:ℝ)/32) * exp (r/64) by positivity) using 1 <;> ring
  apply (regular_sum _ _ _ _ h).weaken
  rw [← mul_sum]
  unfold weightC
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact le_trans (hs.sum_le_tsum _ (fun _ _ => by unfold weightSeries; positivity))
    (le_add_of_nonneg_left zero_le_one)

end EK
