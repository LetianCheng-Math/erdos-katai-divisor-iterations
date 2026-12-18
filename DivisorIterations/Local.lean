import DivisorIterations.Prefix

/-! A local majorant, uniform in the prescribed divisor. Each level is
indexed by a prefix length j and a band r. -/
noncomputable section
namespace EK
open Real Finset

def localC := sieveC * exp 17
lemma localC_pos : 0 < localC := mul_pos sieveC_pos (Real.exp_pos 17)
lemma band_nonneg (r : ℕ) : 0 ≤ band r := by unfold band; positivity

def level (X : ℝ) (I : Finset ℕ) (D r j : ℕ) :=
  (prefixes (log X) r j).biUnion fun A =>
    I.filter (Rough (D * ∏ p ∈ A, p) (cutoff (log X) r))

/-- The pointwise estimate in Section 3 before summing over bands and shifts. -/
theorem interval_level_count {X : ℝ} {I : Finset ℕ} (hI : Consecutive I) (hx : 2 ≤ X)
    {D r : ℕ} (hd : 0 < D) (hD : (D:ℝ)*exp (5*log X/16) ≤ I.card) (hr : 1 ≤ r) (j : ℕ) :
    ((level X I D r j).card:ℝ) ≤
      (localC * I.card / D * band r) * poisson (Y X + 16) j := by
  let S := prefixes (log X) r j
  let T := fun A : Finset ℕ =>
    I.filter (Rough (D * ∏ p ∈ A, p) (cutoff (log X) r))
  have hl := Real.log_pos (show 1 < X by linarith)
  let w := sieveC * I.card * r / (D * log X)
  have hc : ∀ A ∈ S, ((T A).card:ℝ) ≤ w * (1/((∏ p ∈ A, p : ℕ):ℝ)) := by
    intro A ha
    have hp := prefix_properties ha
    have he : ((∏ p ∈ A, p : ℕ):ℝ) ≤ exp (log X/8) :=
      (Real.log_le_iff_le_exp (by positivity)).mp (mem_filter.mp ha).2.1
    have hm : ((D*(∏ p ∈ A, p):ℕ):ℝ) * exp (3*log X/16) ≤ I.card := by
      rw [Nat.cast_mul,mul_assoc]
      apply le_trans _ hD
      rw [show 5*log X/16 = log X/8+3*log X/16 by ring,Real.exp_add]
      gcongr
    refine (count_rough hI (by linarith) (Nat.mul_pos hd hp) hm hr).trans ?_
    rw [Nat.cast_mul]
    unfold w
    exact le_of_eq (by ring)
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=S) (t:=T)))
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum hc)
  rw [← mul_sum]
  have hw : 0 ≤ w := by
    have := sieveC_pos
    unfold w
    positivity
  apply le_trans (mul_le_mul_of_nonneg_left (rankin_sum hx hr j) hw)
  unfold w localC band
  exact le_of_eq (by field_simp)


theorem local_count {X : ℝ} {I : Finset ℕ} (hI : Window X I) (hx : 2 ≤ X)
    {D r : ℕ} (hd : 0 < D) (hD : (D:ℝ) ≤ exp (log X/8)) (hr : 1 ≤ r) (j : ℕ) :
    ((level X I D r j).card:ℝ) ≤
      (localC * I.card / D * band r) * poisson (Y X + 16) j := by
  apply interval_level_count hI.1 hx hd _ hr
  apply le_trans (mul_le_mul_of_nonneg_right hD (by positivity))
  rw [← Real.exp_add]
  exact le_trans (Real.exp_le_exp.mpr (by linarith [Real.log_nonneg (show 1 ≤ X by linarith)]))
    ((sqrt_exp (by linarith : 0 < X)).le.trans hI.2.2)

end EK
