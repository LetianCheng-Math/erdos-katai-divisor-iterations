import DivisorIterations.Roots
import DivisorIterations.Reduction

/-! The uniform local distribution theorem, closing the hypothesis
of the stopping-time reduction. -/
noncomputable section
namespace EK
open Real Finset Filter

lemma eventually_large_scale : ∀ᶠ X : ℝ in atTop, LargeScale X := by
  have hy : Tendsto Y atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  have he := isLittleO_log_id_atTop.def (show (0:ℝ) < 1/100 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),hy.eventually (eventually_ge_atTop 1024),
    (tendsto_log_atTop.comp hy).eventually (eventually_ge_atTop 3),hy.eventually he]
    with X hX hY hl hh
  change 3 ≤ log (Y X) at hl
  simp only [id,Real.norm_eq_abs,abs_of_pos (show 0 < Y X by linarith),
    abs_of_pos (show 0 < log (Y X) by linarith)] at hh
  have hx : 0 < X := by linarith
  have h₁ : Y X ≤ log X := Real.log_le_self (Real.log_nonneg (by linarith))
  exact ⟨hX,hY,by linarith,by linarith,
    (Real.lt_log_iff_exp_lt hx).mp (by linarith),hl⟩

lemma root_exhaustion {X : ℝ} (hx : LargeScale X) {I : Finset ℕ} (hI : Window X I)
    {B : ℕ} (hb : 1 ≤ B) :
    I ⊆ smallRoots X I B ∪ I.filter (LargeSquare (2*log (Y X))) := by
  classical
  intro v hv
  by_cases h : LargeSquare (2*log (Y X)) v
  · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
  obtain ⟨q,a,_,ha,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (window_pos hI hv)
  have h₁ : (a:ℝ) ≤ exp (2*log (Y X)/3) :=
    le_of_not_gt fun hh => h ⟨a,⟨q,he.symm⟩,hh⟩
  have ha' : (a:ℝ) ≤ Y X := h₁.trans
    ((Real.le_log_iff_exp_le hx.pos).mp (by linarith [hx.log]))
  let N := B*a^2
  have hn : 0 < N := Nat.mul_pos hb (pow_pos ha _)
  have ht : q.gcd N ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q N,hn.ne'⟩
  refine mem_union_left _ (mem_biUnion.mpr ⟨a,mem_Ioc.mpr
    ⟨ha,(Nat.le_floor_iff hx.pos.le).mpr ha'⟩,mem_biUnion.mpr ⟨q.gcd N,ht,?_⟩⟩)
  unfold part
  exact mem_filter.mpr ⟨hv,q,hs,he,rfl⟩

def distributionC := multC*rootC+8

theorem uniform_pass {X : ℝ} (hx : LargeScale X) {I : Finset ℕ} (hI : Window X I)
    {B : ℕ} (hb : 1 ≤ B) (hB : (B:ℝ) ≤ Y X) :
    Pass B (Y X) I (B*I.card*distributionC) (I.card*distributionC*exp (-log (Y X)/3)) := by
  have he := large_square_bound hI (by linarith [hx.log] : 6 ≤ 2*log (Y X)) hx.square
  rw [show -(2*log (Y X))/6 = -log (Y X)/3 by ring] at he
  have ht := (small_pass hx hI hb hB).union (Pass.exceptional (le_refl (0:ℝ)) he)
  apply (ht.subset (root_exhaustion hx hI hb)).mono
  · unfold distributionC
    nlinarith [show 0 ≤ (B:ℝ)*I.card by positivity]
  · unfold distributionC
    exact le_of_eq (by ring)

/-- Good set and block cover for all large X and every B ≤ log log X. -/
theorem local_distribution : LocalDistribution := by
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp eventually_large_scale
  have hc : 0 ≤ distributionC := by
    have h₁ := multC_pos
    have h₂ := rootC_pos
    unfold distributionC
    positivity
  refine ⟨distributionC,X₀,hc,fun X hx B hb hB I hI => ?_⟩
  obtain ⟨G,hg,ht,hc',he⟩ := uniform_pass (hX₀ X hx) hI hb hB
  exact ⟨G,hg,ht,he,hc'⟩

end EK
