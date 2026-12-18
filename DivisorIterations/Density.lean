import DivisorIterations.ErdosKatai

/-! The density consequence in Section 1. Splitting at log n is enough
to compare L(m) with L(n), with a loss of at most one step. -/
noncomputable section
namespace EK
open Finset Real Filter Topology

def atypical (ε : ℝ) (n : ℕ) :=
  (Ioc 0 n).filter fun m => ε ≤ |(K m:ℝ) / L m - 1|

lemma far_from_mean {ε : ℝ} (hε : 0 < ε) {m n : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ (L n:ℝ)) (hk' : 2*(ε+1) ≤ ε*(L n:ℝ))
    (hm : m ∈ atypical ε n) (hl : log n ≤ (m:ℝ)) :
    (ε/2)*(L n:ℝ) ≤ |(K m:ℝ) - L n| := by
  obtain ⟨hi,he⟩ := mem_filter.mp hm
  have h₁ : (L m:ℝ) ≤ L n :=
    Nat.cast_le.mpr (L_mono (Nat.cast_le.mpr (mem_Ioc.mp hi).2))
  have h₂ : (L n:ℝ) ≤ (L m:ℝ)+1 := by
    rw [L_log (by exact_mod_cast hn : (1:ℝ) ≤ n),Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.cast_le.mpr (L_mono hl)) le_rfl
  have hp : 0 < (L m:ℝ) := by linarith
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,le_div_iff₀ hp] at he
  have ht := abs_sub_le (K m:ℝ) (L n:ℝ) (L m:ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)] at ht
  nlinarith

theorem density_one {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((atypical ε n).card:ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨A,hA,h⟩ := uniform_moments (show (0:ℝ)<1 from zero_lt_one)
  have ht : Tendsto (fun n : ℕ => (L n:ℝ)) atTop atTop :=
    tendsto_k.comp tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => log n/n + (2*A/ε)*(width (L n)/(L n:ℝ))) atTop (𝓝 0) := by
    simpa using hd.add ((tendsto_width.comp ht).const_mul (2*A/ε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun n => by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually h,
    ht.eventually (eventually_ge_atTop 2),ht.eventually (eventually_ge_atTop (2*(ε+1)/ε))]
    with n hn hh hk hk'
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 < (L n:ℝ) := by linarith
  have hm := hh _ (initial_window hn)
  simp only [Real.rpow_one,Nat.card_Ioc,Nat.sub_zero] at hm
  let S := atypical ε n
  let T := S.filter (fun m : ℕ => log n ≤ (m:ℝ))
  let U := Ioc 0 ⌊log n⌋₊
  have hs : S ⊆ U ∪ T := by
    intro m h
    rcases le_total (m:ℝ) (log n) with h'|h'
    · exact mem_union_left _ (mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,
        (Nat.le_floor_iff (Real.log_natCast_nonneg n)).mpr h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,h'⟩)
  have hu : (U.card:ℝ) ≤ log n := by
    rw [show U = Ioc 0 ⌊log n⌋₊ from rfl,Nat.card_Ioc,Nat.sub_zero]
    exact Nat.floor_le (Real.log_natCast_nonneg n)
  have hT : (T.card:ℝ) * (ε/2*(L n:ℝ)) ≤ (n:ℝ)*A*width (L n) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ hm
    have hsub : T ⊆ Ioc 0 n := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _))
    exact sum_le_sum fun m h => far_from_mean hε hn hk
      (by linarith [(div_le_iff₀ hε).mp hk']) (mem_filter.mp h).1 (mem_filter.mp h).2
  have hb := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans
    ((cast_card_union _ _).trans (add_le_add hu le_rfl))
  apply le_trans (div_le_div_of_nonneg_right hb hp.le)
  rw [add_div]
  apply add_le_add le_rfl
  field_simp
  linarith

end EK
