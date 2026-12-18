import DivisorIterations.Worst
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Section 6. A split preimage, the one-step counting argument, and
the stability of the golden-ratio recurrence under linear errors. -/
noncomputable section
namespace EK
open Real Finset

/-- The q's may repeat. Only the new primes have to be distinct. -/
theorem split_preimage {ι : Type*} (S : Finset ι) (p q : ι → ℕ)
    (hp : ∀ i ∈ S, Nat.Prime (p i)) (hpair : Set.InjOn p ↑S)
    (hq : ∀ i ∈ S, 1 ≤ q i) :
    tau (∏ i ∈ S, p i ^ (q i - 1)) = ∏ i ∈ S, q i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tau]
  | @insert i S hi ih =>
    have h : S ⊆ insert i S := subset_insert _ _
    have hpi := hp i (mem_insert_self _ _)
    have hqi := hq i (mem_insert_self _ _)
    have hc : (p i).Coprime (∏ j ∈ S, p j ^ (q j - 1)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      apply Nat.Coprime.pow_right
      apply (Nat.coprime_primes hpi (hp j (h hj))).mpr
      intro he
      have hij := hpair (mem_insert_self i S) (h hj) he
      exact hi (hij.symm ▸ hj)
    rw [prod_insert hi,prod_insert hi,tau_mul (hc.pow_left _), tau_pp hpi,
      Nat.sub_add_cancel hqi,ih (fun j hj => hp j (h hj)) (hpair.mono (coe_subset.mpr h))
        (fun j hj => hq j (h hj))]

/-- k(p) counts eligible prime factors in the column α(p)+1. C is the
capacity per column. M and U can be real and can be smaller than 1. -/
theorem inverse_count (S : Finset ℕ) (a k : ℕ → ℝ) {M U C : ℝ}
    (hM : 0 < M) (hU : 0 < U) (hC : 0 < C)
    (h : ∀ p ∈ S, 0 < p ∧ 0 ≤ a p ∧ k p ≤ C ∧ (0 < k p → U ≤ 2*a p))
    (hc : M ≤ ∑ p ∈ S, k p) :
    U * (M / (4*C)) ≤ ∑ p ∈ S.filter (fun p : ℕ => M / (4*C) ≤ (p:ℝ)), a p := by
  let t := M / (4*C)
  let T := S.filter fun p : ℕ => t ≤ (p:ℝ)
  let V := S.filter fun p : ℕ => ¬t ≤ (p:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hsub : V ⊆ Ioc 0 ⌊t⌋₊ := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(h p hi).1,(Nat.le_floor_iff ht.le).mpr (lt_of_not_ge hp').le⟩
  have hv : (V.card:ℝ) ≤ t := by
    have hh := card_le_card hsub
    rw [Nat.card_Ioc,Nat.sub_zero] at hh
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le ht.le)
  have hsum : ∑ p ∈ V, k p ≤ M/4 := by
    calc
      _ ≤ ∑ _p ∈ V, C := sum_le_sum fun p hp => (h p (mem_filter.mp hp).1).2.2.1
      _ = V.card * C := by rw [sum_const, nsmul_eq_mul]
      _ ≤ t*C := mul_le_mul_of_nonneg_right hv hC.le
      _ = M/4 := by unfold t; field_simp
  have hsplit : ∑ p ∈ T, k p + ∑ p ∈ V, k p = ∑ p ∈ S, k p :=
    sum_filter_add_sum_filter_not S _ k
  have hT : M/2 ≤ ∑ p ∈ T, k p := by linarith
  have hc' : U * ∑ p ∈ T, k p ≤ 2*C * ∑ p ∈ T, a p := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨_,ha,hk,hh⟩ := h p (mem_filter.mp hp).1
    rcases le_or_gt (k p) 0 with hm|hm
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hU.le hm) (by positivity)
    nlinarith [hh hm]
  apply le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
  rw [show 2*C*(U*(M/(4*C))) = U*(M/2) by field_simp; norm_num]
  exact (mul_le_mul_of_nonneg_left hT hU.le).trans hc'


/-- For the inverse-chain argument index a from its first term, a(0)=a₁.
A linear correction absorbs the loss at every step, uniformly in the horizon. -/
theorem perturbed_lower (a : ℕ → ℝ) (N : ℕ) {c D : ℝ} (hd : 0 ≤ D)
    (h₀ : c + D*4 ≤ a 0)
    (h₁ : 1 ≤ N → c*goldenRatio + D*5 ≤ a 1)
    (h : ∀ i : ℕ, i+2 ≤ N →
      a (i+1) + a i - D*((i:ℝ)+1) ≤ a (i+2)) :
    ∀ i : ℕ, i ≤ N → c*goldenRatio^i + D*((i:ℝ)+4) ≤ a i := by
  intro i
  induction i using Nat.twoStepInduction with
  | zero => intro; simpa using h₀
  | one => intro hi; norm_num; linarith [h₁ hi]
  | more i hi hj =>
    intro hn
    have hφ := goldenRatio_pow_sub_goldenRatio_pow i
    have he : c*goldenRatio^(i+2) = c*goldenRatio^(i+1) + c*goldenRatio^i := by
      rw [show goldenRatio^(i+2) = goldenRatio^(i+1) + goldenRatio^i by linarith]
      ring
    have h₁' := hi (by omega)
    have h₂' := hj (by omega)
    rw [he]
    push_cast at h₂' ⊢
    linarith [h i hn]

theorem perturbed_upper (a : ℕ → ℝ) (N : ℕ) {c D : ℝ} (hd : 0 ≤ D)
    (h₀ : a 0 + D*4 ≤ c)
    (h₁ : 1 ≤ N → a 1 + D*5 ≤ c*goldenRatio)
    (h : ∀ i : ℕ, i+2 ≤ N →
      a (i+2) ≤ a (i+1) + a i + D*((i:ℝ)+1)) :
    ∀ i : ℕ, i ≤ N → a i ≤ c*goldenRatio^i := by
  have h' := perturbed_lower (fun i => -a i) N (c:=-c) hd (by linarith)
    (fun hn => by linarith [h₁ hn]) (fun i hi => by linarith [h i hi])
  intro i hi
  linarith [h' i hi, show 0 ≤ D*((i:ℝ)+4) by positivity]

/-- A peak of z(i)/φ^i gives both comparisons, even at the endpoints. -/
theorem choose_peak (z : ℕ → ℝ) {i₀ r : ℕ} (hr : i₀ ≤ r) :
    ∃ j ∈ Icc i₀ r, z i₀ * goldenRatio^(j-i₀) ≤ z j ∧
      ∀ s : ℕ, j+s ≤ r → z (j+s) ≤ goldenRatio^s * z j := by
  have hn : (Icc i₀ r).Nonempty := ⟨i₀,mem_Icc.mpr ⟨le_rfl,hr⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image (Icc i₀ r) (fun i => z i / goldenRatio^i) hn
  have hp := goldenRatio_pos
  obtain ⟨hl,_⟩ := mem_Icc.mp hj
  refine ⟨j,hj,?_,?_⟩
  · have h := (div_le_div_iff₀ (pow_pos hp i₀) (pow_pos hp j)).mp
      (hmax i₀ (mem_Icc.mpr ⟨le_rfl,hr⟩))
    apply le_of_mul_le_mul_right _ (pow_pos hp i₀)
    rw [mul_assoc,←pow_add,Nat.sub_add_cancel hl]
    exact h
  · intro s hs
    have h := (div_le_div_iff₀ (pow_pos hp (j+s)) (pow_pos hp j)).mp
      (hmax (j+s) (mem_Icc.mpr ⟨by omega,hs⟩))
    rw [pow_add] at h
    apply le_of_mul_le_mul_right _ (pow_pos hp j)
    linarith

end EK
