import DivisorIterations.Transfer

/-! Finite unions with separate bounds on exceptional cardinality and
the total cost of the blocks. None of the unions need be disjoint. -/
noncomputable section
namespace EK
open Finset Real

def Pass (B : ℕ) (Z : ℝ) (S : Finset ℕ) (T E : ℝ) : Prop :=
  ∃ G ⊆ S, (∀ v ∈ G, 2 < tau (B*v)) ∧ Cover B Z G T ∧ ((S \ G).card:ℝ) ≤ E

variable {B : ℕ} {Z T E T' E' : ℝ} {S S' : Finset ℕ}

lemma Pass.exceptional (ht : 0 ≤ T) (he : (S.card:ℝ) ≤ E) : Pass B Z S T E := by
  refine ⟨∅,empty_subset _,by simp,⟨0,Fin.elim0,?_,?_,?_⟩,by simpa⟩
  · exact fun i => Fin.elim0 i
  · simpa using ht
  · simp

lemma Pass.mono (h : Pass B Z S T E) (ht : T ≤ T') (he : E ≤ E') : Pass B Z S T' E' := by
  obtain ⟨G,hg,ha,⟨l,b,hv,hm,hc⟩,hh⟩ := h
  exact ⟨G,hg,ha,⟨l,b,hv,hm.trans ht,hc⟩,hh.trans he⟩

lemma Pass.subset (h : Pass B Z S T E) (hs : S' ⊆ S) : Pass B Z S' T E := by
  obtain ⟨G,_,ha,⟨l,b,hv,hm,hc⟩,hh⟩ := h
  refine ⟨S' ∩ G,inter_subset_left, fun v h => ha v (mem_inter.mp h).2,
    ⟨l,b,hv,hm,fun n => ?_⟩,?_⟩
  · exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ inter_subset_right))) (hc n)
  · have hsub : S' \ (S' ∩ G) ⊆ S \ G := by
      intro v hv
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨hs h₁,fun ht => h₂ (mem_inter.mpr ⟨h₁,ht⟩)⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans hh

lemma cast_card_union (s t : Finset ℕ) : ((s ∪ t).card:ℝ) ≤ s.card + (t.card:ℝ) := by
  exact_mod_cast card_union_le s t

lemma Pass.union (h : Pass B Z S T E) (h' : Pass B Z S' T' E') :
    Pass B Z (S ∪ S') (T+T') (E+E') := by
  obtain ⟨G,hs,ha,⟨l,b,hv,hm,hc⟩,hh⟩ := h
  obtain ⟨G',hs',ha',⟨l',b',hv',hm',hc'⟩,hh'⟩ := h'
  refine ⟨G ∪ G',union_subset_union hs hs',?_,⟨l+l',Fin.append b b',?_,?_,?_⟩,?_⟩
  · intro v h
    exact (mem_union.mp h).elim (ha v) (ha' v)
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hv j
    · rw [Fin.append_right]; exact hv' j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    exact add_le_add hm hm'
  · intro n
    rw [filter_union,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    exact (cast_card_union _ _).trans (add_le_add (hc n) (hc' n))
  · have hsub : (S ∪ S') \ (G ∪ G') ⊆ (S \ G) ∪ (S' \ G') := by
      intro v
      simp only [mem_union,mem_sdiff]
      tauto
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((cast_card_union _ _).trans (add_le_add hh hh'))

theorem Pass.gather {ι : Type*} (s : Finset ι) (f : ι → Finset ℕ)
    (t e : ι → ℝ) (h : ∀ i ∈ s, Pass B Z (f i) (t i) (e i)) :
    Pass B Z (s.biUnion f) (∑ i ∈ s, t i) (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [biUnion_empty,sum_empty]; exact Pass.exceptional le_rfl (by simp)
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).union (ih fun j hj => h j (mem_insert_of_mem hj))


/-- A single consecutive block of prefix lengths. A positive next multiplier
ensures each output point comes from at most one prefix length in the block. -/
theorem pass_block {f : ℕ → Finset ℕ} {a m M δ : ℕ} {w : ℝ}
    (hM : 1 ≤ M) (hm : Real.sqrt Z ≤ m) (hZ : ((a+δ+m:ℕ):ℝ) ≤ 2*Z)
    (hw : 0 ≤ w) (hc : ∀ j ∈ Ico a (a+m), ((f j).card:ℝ) ≤ w)
    (ht : ∀ j ∈ Ico a (a+m), ∀ v ∈ f j,
      2 < tau (B*v) ∧ tau (tau (B*v)) = M*(j+δ+1)) :
    Pass B Z ((Ico a (a+m)).biUnion f) (w*M*m) 0 := by
  let J := Ico a (a+m)
  let K := Ioc (a+δ) (a+δ+m)
  let U := J.biUnion f
  have hcard : K.card = m := by simp [K,Nat.card_Ioc]
  have hwin : Window Z K := by
    refine ⟨⟨a+δ,m,rfl⟩,fun v hv => ?_,by rwa [hcard]⟩
    exact le_trans (Nat.cast_le.mpr (mem_Ioc.mp hv).2) hZ
  let b : Block := ⟨M,K,w⟩
  refine ⟨U,Subset.rfl,?_,⟨1,fun _ => b,fun _ => ⟨hM,hwin,hw⟩,?_,?_⟩,by simp [U,J]⟩
  · intro v hv
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
    exact (ht j hj v h).1
  · simp [Block.mass,b,hcard]
  · intro n
    simp only [sum_const,card_univ,Fintype.card_fin,one_smul,Block.countAt,b]
    let V := U.filter fun v => tau (tau (B*v)) = n
    let W := K.filter fun u => M*u = n
    change (V.card:ℝ) ≤ w * W.card
    rcases V.eq_empty_or_nonempty with h|⟨v,hv⟩
    · rw [h,card_empty,Nat.cast_zero]; positivity
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp hv
    have hn := (ht j hj v hv').2.symm.trans he
    have hsub : V ⊆ f j := by
      intro x hh
      obtain ⟨h,he'⟩ := mem_filter.mp hh
      obtain ⟨k,hk,hx⟩ := mem_biUnion.mp h
      have ht' := Nat.eq_of_mul_eq_mul_left hM
        (((ht k hk x hx).2.symm.trans he').trans hn.symm)
      rwa [← show k = j by omega]
    have h₁ : 1 ≤ (W.card:ℝ) := by
      have hh : W.Nonempty := ⟨j+δ+1,mem_filter.mpr
        ⟨mem_Ioc.mpr (by have := mem_Ico.mp hj; omega),hn⟩⟩
      exact_mod_cast card_pos.mpr hh
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((hc j hj).trans (le_mul_of_one_le_right hw h₁))

end EK
