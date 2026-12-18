import DivisorIterations.Poisson
import DivisorIterations.Assembly

/-! Convert a shifted Poisson majorant to a finite cover. Bad blocks are
paid for by the same second moment that controls the peaks. -/
noncomputable section
namespace EK
open Finset Real

lemma edge_bound {Z : ℝ} (hz : 1024 ≤ Z) {a m j δ r : ℕ} (hr : 1 ≤ r)
    (hm : (m:ℝ) ≤ Z/8) (hs : (δ:ℝ) ≤ 2*r + Z/8)
    (h : ¬(2 ≤ a ∧ ((a+δ+m:ℕ):ℝ) ≤ 2*Z)) (hj : j ∈ Ico a (a+m)) :
    poisson (Z+16) j ≤ 64 * r / Z * energy (Z+16) j := by
  have hZ : 0 < Z := by linarith
  have hy : 0 < Z+16 := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  by_cases hlarge : Z ≤ 16*(r:ℝ)
  · exact (energy_major hy j).trans (le_mul_of_one_le_left (energy_pos hy j).le
      ((le_div_iff₀ hZ).mpr (by linarith)))
  have hfar : (j:ℝ) ≤ Z/2 ∨ 3*Z/2 ≤ j := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    have ha' : (a:ℝ) ≤ j := by exact_mod_cast ha
    have hb' : (j:ℝ) < (a:ℝ)+m := by exact_mod_cast hb
    by_cases ha₂ : 2 ≤ a
    · have hh := lt_of_not_ge (fun he => h ⟨ha₂,he⟩)
      push_cast at hh
      right
      linarith
    left
    have ht : (a:ℝ) < 2 := by exact_mod_cast lt_of_not_ge ha₂
    linarith

  have hh : Z/64 ≤ ((j:ℝ)-(Z+16))^2/(Z+16) := by
    apply (le_div_iff₀ hy).mpr
    rcases hfar with h|h
    · nlinarith [sq_le_sq₀ (show 0 ≤ Z/4 by linarith)
        (show 0 ≤ Z+16-(j:ℝ) by linarith) |>.mpr (by linarith)]
    · nlinarith [sq_le_sq₀ (show 0 ≤ Z/4 by linarith)
        (show 0 ≤ (j:ℝ)-(Z+16) by linarith) |>.mpr (by linarith)]
  unfold energy
  rw [← mul_assoc]
  apply le_mul_of_one_le_left (poisson_pos hy _).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hZ]
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) r)]

theorem shifted_cover {Z W : ℝ} (hz : 1024 ≤ Z) (hw : 0 ≤ W)
    {B δ M r : ℕ} (hM : 1 ≤ M) (hr : 1 ≤ r) (hs : (δ:ℝ) ≤ 2*r + Z/8)
    (f : ℕ → Finset ℕ) (hc : ∀ j, ((f j).card:ℝ) ≤ W * poisson (Z+16) j)
    (ht : ∀ j, 2 ≤ j → ∀ v ∈ f j, 2 < tau (B*v) ∧ tau (tau (B*v)) = M*(j+δ+1))
    (N : ℕ) :
    Pass B Z ((range N).biUnion f) (4*W*M) (128*W*r/Z) := by
  let m := ⌈Real.sqrt Z⌉₊
  let y := Z+16
  have hZ : 0 < Z := by linarith
  have hy : 0 < y := by unfold y; linarith
  have hm : 0 < m := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hZ)
  have hm' : 0 < (m:ℝ) := by positivity
  have hsr := Real.sq_sqrt hZ.le
  have hsr' : 32 ≤ Real.sqrt Z := by nlinarith [Real.sqrt_nonneg Z]
  have h₁ : (m:ℝ) ≤ Z/8 := by nlinarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg Z)]
  have h₂ : (m:ℝ)^2 ≤ 4*y := by
    unfold y
    nlinarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg Z)]
  let t := 2*W*M
  let e := W*(64*r/Z)
  let E := fun S : Finset ℕ => ∑ j ∈ S, energy y j
  have hb : ∀ a : ℕ, Pass B Z ((Ico a (a+m)).biUnion f)
      (t * E (Ico a (a+m))) (e * E (Ico a (a+m))) := by
    intro a
    let J := Ico a (a+m)
    have he : 0 ≤ E J := sum_nonneg fun j _ => (energy_pos hy j).le
    by_cases h : 2 ≤ a ∧ ((a+δ+m:ℕ):ℝ) ≤ 2*Z
    · let w := W*(2*E J/m)
      have hpeak : ∀ j ∈ J, ((f j).card:ℝ) ≤ w := by
        intro j hj
        apply (hc j).trans
        apply mul_le_mul_of_nonneg_left _ hw
        apply (le_div_iff₀ hm').mpr
        rw [mul_comm]
        exact block_peak hy h₂ hj
      have hstep : ∀ j ∈ J, ∀ v ∈ f j,
          2 < tau (B*v) ∧ tau (tau (B*v)) = M*(j+δ+1) :=
        fun j hj => ht j (h.1.trans (mem_Ico.mp hj).1)
      apply (pass_block hM (Nat.le_ceil _) h.2 (by unfold w; positivity) hpeak hstep).mono
      · change w*M*m ≤ t * E J
        unfold w t
        exact le_of_eq (by field_simp)
      · change 0 ≤ e * E J
        unfold e; positivity
    · apply Pass.exceptional
      · change 0 ≤ t * E J
        unfold t; positivity
      apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le)
      rw [Nat.cast_sum]
      unfold E
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      apply (hc j).trans
      unfold e y
      rw [mul_assoc W]
      exact mul_le_mul_of_nonneg_left (edge_bound hz hr h₁ hs h hj) hw
  have hi : ∀ k : ℕ, Pass B Z ((Ico 0 (k*m)).biUnion f)
      (t * E (Ico 0 (k*m))) (e * E (Ico 0 (k*m))) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_mul, Ico_self, biUnion_empty]
      apply Pass.exceptional <;> simp [E]
    | succ k ih =>
      have hu := ih.union (hb (k*m))
      unfold E at *
      rw [← union_biUnion,Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _),
          ← mul_add,← mul_add,sum_Ico_consecutive _ (Nat.zero_le _) (Nat.le_add_right _ _)] at hu
      rwa [Nat.succ_mul]
  have hu := hi N
  have hsub : (range N).biUnion f ⊆ (Ico 0 (N*m)).biUnion f := by
    intro n hn
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hn
    exact mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨Nat.zero_le _,
      lt_of_lt_of_le (mem_range.mp hj) (Nat.le_mul_of_pos_right _ hm)⟩,hh⟩
  apply (hu.subset hsub).mono
  · apply le_trans (mul_le_mul_of_nonneg_left (energy_mass hy _) (by unfold t; positivity))
    unfold t
    exact le_of_eq (by ring)
  · apply le_trans (mul_le_mul_of_nonneg_left (energy_mass hy _) (by unfold e; positivity))
    unfold e
    exact le_of_eq (by ring)

end EK
