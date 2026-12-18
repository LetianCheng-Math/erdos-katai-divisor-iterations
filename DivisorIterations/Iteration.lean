import DivisorIterations.Excess

/-! Section 5. The length of the iteration is allowed to grow with x. -/
noncomputable section
namespace EK
open Finset Real Filter

def cost (C u X : ℝ) := (C+1)^(L X) * exp (-u/12)

lemma cost_lower {C : ℝ} (hc : 2 ≤ C) (u X : ℝ) :
    exp (-u/12) ≤ cost C u X :=
  le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith))

lemma cost_step {C u X : ℝ} (hc : 2 ≤ C) (hx : exp 1 ≤ X) :
    exp (-u/12) + C*cost C u (Y X) ≤ cost C u X := by
  have hz := cost_lower hc u (Y X)
  have hp : 0 < cost C u (Y X) := lt_of_lt_of_le (Real.exp_pos _) hz
  have hh : C+1 ≤ (C+1)^2 := by nlinarith
  calc
    _ ≤ (C+1) * cost C u (Y X) := by linarith
    _ ≤ (C+1)^2 * cost C u (Y X) := mul_le_mul_of_nonneg_right hh hp.le
    _ = cost C u X := by unfold cost; rw [step_L hx, pow_add]; ring

lemma large_multiplier {C u X₀ X p : ℝ} (e : Estimates C X₀)
    (hu : exp 1 ≤ u) (hp : 0 < p) (hx : exp u < X)
    (hl : (L X:ℝ) ≤ u)
    (ha : ∀ H : ℝ, u ≤ H → C * exp (-H/6) * ((4*C*H)^p) ≤ exp (-u/12))
    {B : ℕ} (hB : 1 ≤ B) (hb : exp u ≤ B) (hb' : Y X ≤ B)
    {I : Finset ℕ} (hi : Window X I) :
    ∑ v ∈ I, excess C u p X (B*v) ≤ (B:ℝ)*I.card*cost C u X := by
  have hc := e.c
  have hbp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hH : u ≤ log B := by simpa using Real.log_le_log (Real.exp_pos u) hb
  have hy : log (Y X) ≤ log B :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (big_Y ((big_exp hu).trans hx.le))) hb'
  refine le_trans (discarded e hu hp hx hl hH hy (ha _ hH) hB le_rfl hi
    (Subset.refl I) ?_) (mul_le_mul_of_nonneg_left (cost_lower hc u X) (by positivity))
  have hn : 1 ≤ (B:ℝ)*exp (-(log B)/6) := by
    nth_rw 1 [← Real.exp_log hbp]
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hB)]
  have h1 : 1 ≤ C*((B:ℝ)*exp (-(log B)/6)) := by nlinarith
  calc
    _ ≤ (I.card:ℝ)*(C*(B*exp (-(log B)/6))) :=
       le_mul_of_one_le_right (by positivity) h1
    _ = _ := by ring

lemma terminal_budget {C X₀ u p X : ℝ} (e : Estimates C X₀)
    (hu : exp 1 ≤ u) (hu' : X₀ ≤ u) (hp : 0 < p)
    (ha : ∀ H : ℝ, u ≤ H → C * exp (-H/6) * ((4*C*H)^p) ≤ exp (-u/12))
    (hx : exp u < X) (hl : (L X:ℝ) ≤ u) (hy : Y X ≤ exp u) :
    Budget X (excess C u p X) (cost C u X) := by
  intro B hB I hi
  by_cases hb : exp u ≤ (B:ℝ)
  · exact large_multiplier e hu hp hx hl ha hB hb (hy.trans hb) hi
  let J := I.filter (fun v => exp (6*u) < (tau (tau (B*v)):ℝ))
  have hj : J ⊆ I := filter_subset _ _
  have he : (J.card:ℝ) ≤ B * (I.card:ℝ) * (C * exp (-u/6)) := by
    have hc := e.c
    have hcc : 0 < C := by linarith
    refine (e.lastBound u X hu' hx hy B hB (le_of_not_ge hb) I hi).trans ?_
    rw [mul_assoc (I.card:ℝ)]
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB)
  have hs : ∑ v ∈ I, excess C u p X (B*v) = ∑ v ∈ J, excess C u p X (B*v) := by
    symm
    apply sum_subset hj
    intro v hv hv'
    have hg : (tau (tau (B*v)):ℝ) ≤ exp (6*u) :=
      le_of_not_gt (fun ht => hv' (mem_filter.mpr ⟨hv,ht⟩))
    exact terminal_zero e hu hp hx hy hg
  rw [hs]
  have hY := big_Y ((big_exp hu).trans hx.le)
  have hw : log (Y X) ≤ u :=
    (Real.log_le_iff_le_exp (by linarith : 0 < Y X)).mpr hy
  have hbp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hb' := (Real.log_le_iff_le_exp hbp).mpr (le_of_not_ge hb)
  exact (discarded e hu hp hx hl le_rfl hw (ha _ le_rfl) hB hb' hi hj he).trans
    (mul_le_mul_of_nonneg_left (cost_lower e.c _ _) (by positivity))

/-- The growing number of factors is tracked explicitly as (C+1)^L(X). -/
theorem iterate_excess {C X₀ u p : ℝ} (e : Estimates C X₀)
    (hu : exp 1 ≤ u) (hu' : X₀ ≤ u) (hp : 0 < p)
    (ha : ∀ H : ℝ, u ≤ H → C * exp (-H/6) * ((4*C*H)^p) ≤ exp (-u/12))
    (X : ℝ) (hx : exp u < X) (hl : (L X:ℝ) ≤ u) :
    Budget X (excess C u p X) (cost C u X) := by
  suffices ∀ j : ℕ, ∀ Z : ℝ, exp u < Z → (L Z:ℝ) ≤ u → L Z = j →
      Budget Z (excess C u p Z) (cost C u Z) from this _ X hx hl rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro Z hz hj heq
    by_cases hh : Y Z ≤ exp u
    · exact terminal_budget e hu hu' hp ha hz hj hh
    have hy := lt_of_not_ge hh
    have hz' : exp 1 ≤ Z := (Real.exp_le_exp.mpr (by linarith [add_one_le_exp 1])).trans hz.le
    have hstep := step_L hz'
    have hj' : L (Y Z) < L Z := by omega
    have hi := ih _ (show L (Y Z) < j by omega) _ hy
      ((Nat.cast_le.mpr hj'.le).trans hj) rfl
    intro B hB I hI
    by_cases hb : (B:ℝ) ≤ Y Z
    · have hC := e.c
      have hc : 0 < C := by linarith
      have hz₀ : X₀ ≤ Z := by linarith [Real.add_one_le_exp u]
      obtain ⟨G, hg, ht, hm, hw⟩ := e.localBound Z hz₀ B hB hb I hI
      have hpY : 0 < Y Z := (Real.exp_pos u).trans hy
      have hH : u ≤ log (Y Z) := by simpa using Real.log_le_log (Real.exp_pos u) hy.le
      have hb' := Real.log_le_log (show 0 < (B:ℝ) by
        exact_mod_cast (show 0 < B by omega)) hb
      have hd : ((I \ G).card:ℝ) ≤ B * (I.card:ℝ) * (C * exp (-(log (Y Z))/6)) := by
        refine hm.trans ?_
        rw [mul_assoc (I.card:ℝ)]
        have he : exp (-(log (Y Z))/3) ≤ exp (-(log (Y Z))/6) :=
          Real.exp_le_exp.mpr (by linarith [Real.exp_pos 1])
        gcongr
        exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB)
      have herr := discarded e hu hp hz hj hH le_rfl (ha _ hH) hB hb' hI sdiff_subset hd
      have hgood := cover_push hw (excess_nonneg C u p (Y Z))
        ((Real.exp_pos _).le.trans (cost_lower hC u (Y Z))) hi
      rw [← sum_sdiff hg]
      have hrewrite : (∑ v ∈ G, excess C u p Z (B*v)) =
          ∑ v ∈ G, excess C u p (Y Z) (tau (tau (B*v))) :=
        sum_congr rfl fun v hv => shift_excess hz' (ht v hv)
      rw [hrewrite]
      refine (add_le_add herr hgood).trans ?_
      rw [mul_assoc _ C, ← mul_add]
      exact mul_le_mul_of_nonneg_left (cost_step hC hz') (by positivity)
    · exact large_multiplier e hu hp hz hj ha hB (hy.le.trans (le_of_not_ge hb))
        (le_of_not_ge hb) hI
end EK
