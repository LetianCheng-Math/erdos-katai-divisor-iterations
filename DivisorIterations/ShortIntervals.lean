import DivisorIterations.Weights
import DivisorIterations.Distribution

/-! The short-interval statement in Section 3. The upper bound holds for
any finite set of qualifying integers, so either endpoint may be included.
No lower cutoff on u is needed. -/
noncomputable section
namespace EK
open Real Finset Filter

lemma local_integer_count {X : ℝ} (hx : 2 ≤ X) {I S : Finset ℕ}
    (hI : Consecutive I) (hH : exp (5*log X/16) ≤ I.card) (hs : S ⊆ I)
    {j : ℤ} (h : ∀ u ∈ S, (u:ℝ) ≤ 2*X ∧ Squarefree u ∧ (u.primeFactors.card:ℤ) = j) :
    (S.card:ℝ) ≤ localC * I.card * weights X j := by
  let f := fun r i : ℕ =>
    if (i:ℤ) ≤ j then level X I 1 r (j-i).toNat else ∅
  let g := fun r => (range (2*r+1)).biUnion (f r)
  have hsub : S ⊆ (bandsAt X).biUnion g := by
    intro u hu
    obtain ⟨h₂,hu',hj⟩ := h u hu
    obtain ⟨r,hr,i,hi,l,hl,A,ha,hR⟩ := assign_prefix hx Nat.zero_lt_one hu' h₂
    rw [one_mul u] at hR
    refine mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr ⟨i,hi,?_⟩⟩
    unfold f
    rw [ite_eq_left (show (i:ℤ) ≤ j by omega), show (j-i).toNat = l by omega]
    exact mem_biUnion.mpr ⟨A,ha,mem_filter.mpr ⟨hs hu,hR⟩⟩
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans card_biUnion_le))
  unfold weights
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro r hr
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (t:=f r)))
  rw [Nat.cast_sum,← mul_assoc, mul_sum]
  apply sum_le_sum
  intro i _
  unfold f shifted
  split
  · simpa using interval_level_count hI hx Nat.zero_lt_one
      (by simpa using hH : (↑(1:ℕ):ℝ) * exp (5*log X/16) ≤ I.card)
      (mem_Ioc.mp hr).1 (j-i).toNat
  · simp

theorem local_real_count {X : ℝ} (hx : 2 ≤ X) {a h : ℝ}
    (ha : 0 ≤ a) (hh : X^((1:ℝ)/3) ≤ h) (j : ℤ) (S : Finset ℕ)
    (hs : ∀ u ∈ S, a ≤ u ∧ (u:ℝ) ≤ a+h ∧ (u:ℝ) ≤ 2*X ∧
      Squarefree u ∧ (u.primeFactors.card:ℤ) = j) :
    (S.card:ℝ) ≤ 4*localC * h * weights X j := by
  let A := ⌊a⌋₊ - 1
  let H := ⌈h⌉₊ + 2
  let I := Ioc A (A+H)
  have hH : 1 ≤ h := le_trans (Real.one_le_rpow (by linarith : 1 ≤ X)
    (by norm_num : (0:ℝ) ≤ 1/3)) hh
  have hh' : exp (5*log X/16) ≤ h := by
    rw [Real.rpow_def_of_pos (by linarith)] at hh
    exact le_trans (Real.exp_le_exp.mpr (by linarith [Real.log_nonneg (show 1 ≤ X by linarith)])) hh
  have he : I.card = H := by simp [I,Nat.card_Ioc]
  have h₁ : exp (5*log X/16) ≤ I.card := by
    rw [he]
    unfold H; push_cast; linarith [Nat.le_ceil h]
  have h₂ : (I.card:ℝ) ≤ 4*h := by
    rw [he]
    unfold H; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ h)]
  have hsub : S ⊆ I := by
    intro u hu
    obtain ⟨hl,hr,_,hsq,_⟩ := hs u hu
    have hu' := hsq.ne_zero
    have hl' : ⌊a⌋₊ ≤ u := Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le ha).trans hl)
    have hr' : u ≤ ⌊a⌋₊ + ⌈h⌉₊ + 1 := by
      apply Nat.cast_le (α:=ℝ) |>.mp
      push_cast
      linarith [Nat.lt_floor_add_one a,Nat.le_ceil h]
    rw [show I = Ioc A (A+H) from rfl,mem_Ioc]
    unfold A H
    omega
  apply le_trans (local_integer_count hx ⟨A,H,rfl⟩ h₁ hsub (fun u hu => (hs u hu).2.2))
  have hw : 0 ≤ weights X j := by
    by_cases hy : 0 < Y X+16
    · exact sum_nonneg fun r _ => mul_nonneg (band_nonneg r)
        (sum_nonneg fun i _ => shifted_nonneg (fun k => (poisson_pos hy k).le) i j)
    have hlog := half_log_two.trans (Real.log_le_log (by norm_num) hx)
    have h' := Real.log_le_log (by norm_num : (0:ℝ)<2⁻¹)
      (show (2:ℝ)⁻¹ ≤ log X by linarith)
    rw [Real.log_inv] at h'
    unfold Y at hy
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [localC_pos, mul_le_mul_of_nonneg_left h₂ localC_pos.le]) hw

/-- The full uniform weight statement, including summability over ℤ and
the exponential tail. The implied constants can be chosen as weightC
and 4 * localC. -/
theorem short_interval_distribution :
    ∀ᶠ X : ℝ in atTop, ∃ W : ℤ → ℝ, (∀ j, 0 ≤ W j) ∧
      Summable W ∧ (∑' j : ℤ, W j) ≤ weightC ∧
      Summable (fun j : ℤ => |W j-W (j-1)|) ∧
      (∑' j : ℤ, |W j-W (j-1)|) ≤ weightC / Real.sqrt (Y X) ∧
      (∑' j : ℤ, if Y X/2 < |(j:ℝ) - Y X| then W j else 0) ≤ weightC * exp (-Y X/1024) ∧
      ∀ a h : ℝ, 0 ≤ a → X^((1:ℝ)/3) ≤ h → ∀ j : ℤ, ∀ S : Finset ℕ,
        (∀ u ∈ S, a ≤ u ∧ (u:ℝ) ≤ a+h ∧ (u:ℝ) ≤ 2*X ∧
          Squarefree u ∧ (u.primeFactors.card:ℤ) = j) →
        (S.card:ℝ) ≤ 4*localC * h * W j := by
  filter_upwards [eventually_large_scale] with X hx
  have hw := regular_weights hx.big
  have hvar : ∀ S : Finset ℤ,
      (∑ j ∈ S, |weights X j-weights X (j-1)|) ≤ weightC / Real.sqrt (Y X) := by
    intro S
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hx.pos),mul_comm]
    exact hw.variation S
  have hv : 0 ≤ fun j : ℤ => |weights X j-weights X (j-1)| := fun _ => abs_nonneg _
  refine ⟨weights X,hw.pos,summable_of_sum_le hw.pos hw.mass,Real.tsum_le_of_sum_le hw.pos hw.mass,
    summable_of_sum_le hv hvar,Real.tsum_le_of_sum_le hv hvar,?_,
    fun a h ha hh => local_real_count hx.two ha hh⟩
  apply Real.tsum_le_of_sum_le
  · intro j
    change 0 ≤ if Y X/2 < |(j:ℝ) - Y X| then weights X j else 0
    split
    · exact hw.pos j
    · exact le_rfl
  intro S
  rw [← sum_filter, neg_div, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hw.tail _ fun _ h => (mem_filter.mp h).2

end EK
