import DivisorIterations.Rough
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace EK
open Real Finset

def zetaC := 1 + ∑' a : ℕ, (1:ℝ)/(a:ℝ)^2

lemma zetaC_pos : 0 < zetaC := by
  unfold zetaC
  have h : 0 ≤ ∑' a : ℕ, (1:ℝ)/(a:ℝ)^2 := tsum_nonneg fun _ => by positivity
  linarith

theorem sieveG_lower (z : ℕ) : log ((z:ℝ)+1) ≤ zetaC * sieveG z := by
  let S := Ioc 0 z
  let g := fun k : ℕ × ℕ => (1:ℝ)/(k.1:ℝ)^2 * (mu k.2 ^ 2 / (k.2.totient:ℝ))
  have ha : ∀ n : ℕ, ∃ k : ℕ × ℕ, n ∈ S →
      k ∈ S ×ˢ S ∧ n = k.1^2*k.2 ∧ Squarefree k.2 := by
    intro n
    by_cases h : n ∈ S
    · obtain ⟨hn,hz⟩ := mem_Ioc.mp h
      obtain ⟨r,a,hr,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
      have h₁ : a ≤ n := Nat.le_of_dvd hn ⟨a*r,by rw [← he]; ring⟩
      have h₂ : r ≤ n := Nat.le_of_dvd hn ⟨a^2,by rw [mul_comm]; exact he.symm⟩
      exact ⟨(a,r),fun _ => ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hb,h₁.trans hz⟩,
        mem_Ioc.mpr ⟨hr,h₂.trans hz⟩⟩,he.symm,hs⟩⟩
    exact ⟨(0,0),fun hh => (h hh).elim⟩
  choose k hk using ha
  have hu : ∑ n ∈ S, (n:ℝ)⁻¹ ≤ ∑ i ∈ S ×ˢ S, g i := by
    apply sum_le_sum_of_injOn k
    · intro a ha b hb he
      exact ((hk a ha).2.1.trans (by rw [he])).trans (hk b hb).2.1.symm
    · exact image_subset_iff.mpr fun n h => (hk n h).1
    · intro n h
      obtain ⟨ht,he,hh⟩ := hk n h
      have ht' := (mem_Ioc.mp (mem_product.mp ht).2).1
      have hμ : |mu (k n).2| = 1 := by
        unfold mu
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hh
      have hμ' : mu (k n).2 ^ 2 = 1 := by rw [← sq_abs,hμ,one_pow]
      unfold g
      rw [hμ',← one_div,one_div_mul_one_div]
      conv_lhs => rw [he,Nat.cast_mul,Nat.cast_pow]
      exact one_div_le_one_div_of_le (by
        have htt := Nat.totient_pos.mpr ht'
        have := (mem_Ioc.mp (mem_product.mp ht).1).1
        positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le _)) (by positivity))
    · intros; unfold g; positivity
  have hl := log_add_one_le_harmonic z
  have hS : Icc 1 z = S := by ext; simp [S,Nat.succ_le_iff]
  rw [harmonic_eq_sum_Icc,hS,Rat.cast_sum] at hl
  push_cast at hl
  refine hl.trans (hu.trans ?_)
  unfold g
  rw [sum_product]
  simp only [← mul_sum, ← sum_mul]
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)).sum_le_tsum S
    (fun _ _ => by positivity)
  exact mul_le_mul_of_nonneg_right (by unfold zetaC; linarith : ∑ n ∈ S, (1:ℝ)/(n:ℝ)^2 ≤ zetaC)
    (by positivity)


def cutoff (L : ℝ) (r : ℕ) := ⌊exp (L / (64*r))⌋₊
def sieveC := 64*zetaC + 16
lemma sieveC_pos : 0 < sieveC := by unfold sieveC; linarith [zetaC_pos]

lemma sqrt_exp {X : ℝ} (hx : 0 < X) : exp (log X / 2) = Real.sqrt X := by
  have h : exp (log X / 2) ^ 2 = X := by rw [sq,← Real.exp_add,add_halves,Real.exp_log hx]
  nlinarith [Real.exp_pos (log X / 2), Real.sqrt_nonneg X, Real.sq_sqrt hx.le]

theorem count_rough {X : ℝ} {I : Finset ℕ} (hI : Consecutive I) (hx : 1 < X)
    {D r : ℕ} (hd : 0 < D) (hD : (D:ℝ)*exp (3*log X/16) ≤ I.card) (hr : 1 ≤ r) :
    ((I.filter (Rough D (cutoff (log X) r))).card:ℝ) ≤
      sieveC * I.card * r / ((D:ℝ) * log X) := by
  let L := log X
  let z := cutoff L r
  have hl : 0 < L := Real.log_pos hx
  have hp : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hz : 1 ≤ z := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    (by rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr (by positivity))
  have hg := sieveG_pos hz
  have hG : 1/sieveG z ≤ 64*zetaC*r/L := by
    have h₁ := Nat.lt_floor_add_one (exp (L/(64*r)))
    have h₂ := (Real.le_log_iff_exp_le (show 0 < (z:ℝ)+1 by positivity)).mpr h₁.le
    have h₃ := (div_le_iff₀ (by positivity : (0:ℝ) < 64*r)).mp (h₂.trans (sieveG_lower z))
    rw [div_le_div_iff₀ hg hl]
    linarith

  have hz' : (z:ℝ) ≤ exp (L/(64*r)) := Nat.floor_le (Real.exp_pos _).le
  have he : (z:ℝ)^4 ≤ exp (L/16) := by
    apply le_trans (pow_le_pow_left₀ (by positivity) hz' 4)
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have hh := div_le_div_of_nonneg_left hl.le (show (0:ℝ) < 64 by norm_num)
      (show (64:ℝ) ≤ 64*r by linarith)
    linarith
  have hE : (z:ℝ)^4 ≤ 16 * I.card * r / ((D:ℝ)*L) := by
    rw [le_div_iff₀ (by positivity)]
    have h₁ : L ≤ 16*exp (L/8) := by linarith [Real.add_one_le_exp (L/8)]
    calc
      _ ≤ exp (L/16) * (D * (16*exp (L/8))) := by gcongr
      _ = 16*(D * exp (3*L/16)) := by
        rw [show 3*L/16 = L/16+L/8 by ring, Real.exp_add]
        ring
      _ ≤ _ := le_trans (b:=16*(I.card:ℝ)) (by gcongr)
        (le_mul_of_one_le_right (by positivity) hp)
  apply le_trans (rough_bound hI hz hd)
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hG (by positivity)) hE)
  unfold sieveC L
  exact le_of_eq (by ring)

end EK
