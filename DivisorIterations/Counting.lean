import DivisorIterations.Terminal

/-! Two elementary counting tools for arbitrary windows of consecutive integers. -/
noncomputable section
namespace EK
open Real Finset

lemma card_spaced (S : Finset ℕ) (D R : ℝ) (hD : 0 ≤ D)
    (h : ∀ i ∈ S, ∀ j ∈ S, i < j → (i:ℝ) + D ≤ j)
    (hR : ∀ i ∈ S, (i:ℝ) ≤ R) {A : ℝ} (hA : A ≤ R)
    (hL : ∀ i ∈ S, A ≤ (i:ℝ)) : S.card * D ≤ R - A + D := by
  induction S using Finset.induction_on_max generalizing R with
  | empty => simp; linarith
  | @insert a S ha ih =>
    have hh : a ∉ S := fun h => (ha a h).false
    rw [card_insert_of_notMem hh, Nat.cast_add, Nat.cast_one]
    have h₁ := hR a (mem_insert_self _ _)
    have h₂ := hL a (mem_insert_self _ _)
    rcases S.eq_empty_or_nonempty with he|⟨b,hb⟩
    · rw [he,card_empty,Nat.cast_zero]; linarith
    have h₃ := fun i (hi : i ∈ S) => h i (mem_insert_of_mem hi) a
      (mem_insert_self _ _) (ha i hi)
    have h₄ := fun i (hi : i ∈ S) => hL i (mem_insert_of_mem hi)
    have hi := ih ((a:ℝ)-D)
      (fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun i hi => by linarith [h₃ i hi]) (by linarith [h₃ b hb,h₄ b hb]) h₄
    linarith

theorem window_spacing {X D : ℝ} {I S : Finset ℕ} (hI : Window X I) (hs : S ⊆ I)
    (hD : 0 < D) (h : ∀ i ∈ S, ∀ j ∈ S, i < j → (i:ℝ) + D ≤ j) :
    (S.card:ℝ) ≤ I.card / D + 1 := by
  obtain ⟨a,H,rfl⟩ := hI.1
  have hc := card_spaced S D (a+H) hD.le h (A:=a) (hR:=by exact fun i hi => by exact_mod_cast (mem_Ioc.mp (hs hi)).2) (by simp)
    (fun i hi => by exact_mod_cast (mem_Ioc.mp (hs hi)).1.le)
  rw [Nat.card_Ioc, Nat.add_sub_cancel_left, ← sub_le_iff_le_add, le_div_iff₀ hD]
  linarith [hc]

theorem count_multiples {X : ℝ} {I : Finset ℕ} (hI : Window X I) {d : ℕ} (hd : 0 < d) :
    ((I.filter (fun v => d ∣ v)).card:ℝ) ≤ I.card / (d:ℝ) + 1 := by
  apply window_spacing hI (filter_subset _ _) (by positivity)
  intro i hi j hj hij
  have hm := Nat.le_of_dvd (Nat.sub_pos_of_lt hij)
    (Nat.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2)
  exact_mod_cast (show i+d ≤ j by omega)

/-- A telescoping bound for an arbitrary finite set of denominators. -/
lemma tail_sq (S : Finset ℕ) {t : ℝ} (ht : 2 ≤ t) (ha : ∀ a ∈ S, t^2 < (a:ℝ)) :
    ∑ a ∈ S, (1:ℝ) / (a:ℝ)^2 ≤ 1/t := by
  have ht' : 0 < t := by linarith
  let f := fun i : ℕ => -(1:ℝ)/((i:ℝ)-1)
  let m := ⌊t⌋₊ + 2
  let N := m + S.sup id
  have hl : t ≤ (m:ℝ)-1 := by
    unfold m
    push_cast
    linarith [Nat.lt_floor_add_one t]
  have hsub : S ⊆ Ico m N := by
    intro a h
    have h₁ : (m:ℝ) ≤ a := by
      unfold m
      push_cast
      nlinarith [Nat.floor_le ht'.le, ha a h]
    have h₂ : a ≤ S.sup id := le_sup (f:=id) h
    exact mem_Ico.mpr ⟨by exact_mod_cast h₁, by unfold N m; omega⟩
  have hstep : ∀ a ∈ Ico m N, (1:ℝ) / (a:ℝ)^2 ≤ f (a+1) - f a := by
    intro a h
    have h₁ : (m:ℝ) ≤ a := by exact_mod_cast (mem_Ico.mp h).1
    have h₂ : 0 < (a:ℝ) - 1 := by linarith
    have h₃ : 0 < (a:ℝ) := by linarith
    unfold f
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp
    linarith
  have hN : m ≤ N := Nat.le_add_right _ _
  refine le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) ?_
  refine (sum_le_sum hstep).trans ?_
  rw [sum_Ico_sub f hN]
  have hN' : (m:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : f N ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have h₂ : -f m ≤ 1/t := by
    simp only [f,neg_div, neg_neg]
    exact one_div_le_one_div_of_le ht' hl
  linarith

end EK
