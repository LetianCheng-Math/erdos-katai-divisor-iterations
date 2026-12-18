import DivisorIterations.Worst
import DivisorIterations.Mean
import DivisorIterations.Squares
import DivisorIterations.Omega

/-! The reduction uses the good set and block majorant from Sections 3–4.
Distribution.lean proves the required estimate independently of K and its moments. -/
noncomputable section
namespace EK
open Real Finset Filter

/-- The local estimate proved as EK.local_distribution in Distribution.lean. -/
def LocalDistribution : Prop :=
  ∃ A X₀ : ℝ, 0 ≤ A ∧ ∀ X : ℝ, X₀ ≤ X → ∀ B : ℕ, 1 ≤ B → (B:ℝ) ≤ Y X →
    ∀ I, Window X I → ∃ G ⊆ I,
    (∀ v ∈ G, 2 < tau (B*v)) ∧
    ((I \ G).card:ℝ) ≤ I.card * A * exp (-(log (Y X))/3) ∧
    Cover B (Y X) G ((B:ℝ)*I.card*A)

theorem final_scale {u X : ℝ} (hu : 6 ≤ u) (hx : exp u < X) (hy : Y X ≤ exp u)
    {B : ℕ} (hb : 1 ≤ B) (hB : (B:ℝ) ≤ exp u) {I : Finset ℕ} (hI : Window X I) :
    ((I.filter (fun v => exp (6*u) < (tau (tau (B*v)):ℝ))).card:ℝ)
      ≤ I.card * 56 * exp (-u/6) := by
  rw [show (56:ℝ) = 2*28 by norm_num]
  refine terminal_count (by linarith) (by norm_num) hI ?_ (omega_window hI hu hx hy) hb hB
  exact (large_square_bound hI hu hx).trans (by gcongr; norm_num)

theorem estimates_of_local (h : LocalDistribution) : ∃ C X₀ : ℝ, Estimates C X₀ := by
  obtain ⟨A,X₀,ha,hlocal⟩ := h
  obtain ⟨D,hd,hw⟩ := worst_uniform
  let C := max (max A D) 56
  have hac : A ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hdc : D ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hfc : 56 ≤ C := le_max_right _ _
  refine ⟨C,max X₀ 6,hd.trans hdc,?_,?_,?_⟩
  · intro X hx B v hb hv
    exact (hw X hx B v hb hv).trans (mul_le_mul_of_nonneg_right hdc (by
      linarith [Real.log_nonneg (big_Y hx), Real.log_natCast_nonneg B]))
  · intro X hx B hb hB I hi
    obtain ⟨G,hg,ht,he,l,b,hv,hm,hf⟩ :=
      hlocal X (le_trans (le_max_left _ _) hx) B hb hB I hi
    exact ⟨G,hg,ht,he.trans (by gcongr),l,b,hv,hm.trans (by gcongr),hf⟩
  · intro u X hu hx hy B hb hB I hi
    exact (final_scale (le_trans (le_max_right _ _) hu) hx hy hb hB hi).trans (by gcongr)

theorem moments_of_local (h : LocalDistribution) {p : ℝ} (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ I, Window x I →
      ∑ n ∈ I, |(K n:ℝ) - L x|^p ≤ I.card * A * (width (L x))^p := by
  obtain ⟨_,_,e⟩ := estimates_of_local h
  exact interval_moments e hp

theorem mean_of_local (h : LocalDistribution) : MeanConjecture := by
  obtain ⟨_,_,e⟩ := estimates_of_local h
  exact mean_conjecture_of_estimates e

lemma floor_window {x : ℝ} (hx : 4 ≤ x) : Window x (Ioc 0 ⌊x⌋₊) := by
  have hf := Nat.floor_le (show 0 ≤ x by linarith)
  refine ⟨⟨0,⌊x⌋₊,by simp⟩,?_,?_⟩
  · intro i hi
    have h := Nat.cast_le (α:=ℝ) |>.mpr (mem_Ioc.mp hi).2
    linarith
  · rw [Nat.card_Ioc,Nat.sub_zero]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Nat.lt_floor_add_one x]⟩

/-- The real cutoff in (2), with the denominator x itself. -/
theorem real_mean_error_of_local (h : LocalDistribution) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop,
      |total ⌊x⌋₊ / x - L x| ≤ A * width (L x) := by
  obtain ⟨A,hA,hm⟩ := moments_of_local h (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨A+2,by positivity,?_⟩
  filter_upwards [hm,eventually_ge_atTop (4:ℝ),
    tendsto_k.eventually (eventually_ge_atTop (exp (exp 1)))] with x hi hx hk
  have hx' : 0 < x := by linarith
  have hw : 1 ≤ width (L x) := by
    unfold width
    linarith [big_Y (show exp (exp 1) ≤ (L x:ℝ) + 10 by linarith)]
  have h₁ := hi _ (floor_window hx)
  simp only [Real.rpow_one,Nat.card_Ioc,Nat.sub_zero] at h₁
  have hs := abs_sum_le_sum_abs (fun j => (K j:ℝ) - L x) (Ioc 0 ⌊x⌋₊)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at hs
  have hf := Nat.floor_le hx'.le
  have h₂ : |(⌊x⌋₊:ℝ)*L x - x*L x| ≤ 2*x := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (L x)),abs_of_nonpos (sub_nonpos.mpr hf)]
    have ht := Nat.lt_floor_add_one x
    nlinarith [cast_L_le hx'.le,Nat.cast_nonneg (α:=ℝ) (L x)]
  rw [div_sub' hx'.ne',abs_div,abs_of_pos hx',div_le_iff₀ hx']
  apply le_trans (abs_sub_le (total ⌊x⌋₊) ((⌊x⌋₊:ℝ) * L x) (x * L x))
  have h₃ : (⌊x⌋₊:ℝ)*A*width (L x) ≤ x*A*width (L x) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hA.le) (by linarith)
  change |total ⌊x⌋₊ - (⌊x⌋₊:ℝ)*L x| ≤ _ at hs
  nlinarith [hs.trans h₁]

open Topology in
theorem real_mean_of_local (h : LocalDistribution) :
    Tendsto (fun x : ℝ => (total ⌊x⌋₊ / x) / L x) atTop (𝓝 1) := by
  obtain ⟨A,_,he⟩ := real_mean_error_of_local h
  have hb : Tendsto (fun x : ℝ => A * (width (L x) / (L x:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_width.comp tendsto_k).const_mul A
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [he,tendsto_k.eventually (eventually_gt_atTop 0)] with x hh hL
  rw [Real.norm_eq_abs, div_sub_one hL.ne', abs_div, abs_of_pos hL, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hh hL.le

end EK
