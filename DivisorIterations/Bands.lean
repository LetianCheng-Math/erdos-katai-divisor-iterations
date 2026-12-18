import DivisorIterations.Local
import DivisorIterations.Blocks

/-! Sum the bands and all possible shifts for one prescribed divisor. -/
noncomputable section
namespace EK
open Real Finset

def bandMajor (r : ℕ) := (r:ℝ)^3 * exp (-(1:ℝ)/32) ^ r
def bandC := 1 + ∑' r : ℕ, bandMajor r
def transferC := 384*localC*bandC

lemma bandMajor_nonneg (r : ℕ) : 0 ≤ bandMajor r := by unfold bandMajor; positivity

lemma bandMajor_eq (r : ℕ) : bandMajor r = (r:ℝ)^2 * band r := by
  unfold bandMajor band
  rw [← Real.exp_nat_mul, show (r:ℝ)*(-1/32) = -(r:ℝ)/32 by ring]
  ring

lemma bandC_pos : 0 < bandC :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg bandMajor_nonneg)

lemma transferC_pos : 0 < transferC := by
  unfold transferC
  have := localC_pos
  have := bandC_pos
  positivity

lemma sum_bands (R : Finset ℕ) : ∑ r ∈ R, bandMajor r ≤ bandC := by
  have h : Summable bandMajor :=
    summable_pow_mul_geometric_of_norm_lt_one 3 (by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
      norm_num)
  exact le_trans (h.sum_le_tsum R (fun r _ => bandMajor_nonneg r))
    (le_add_of_nonneg_left zero_le_one)

lemma card_pf_le (u : ℕ) : u.primeFactors.card ≤ u := by
  apply le_trans _ (Nat.card_divisors_le_self u)
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2

theorem sum_shifts {B M b : ℕ} {Z A : ℝ} (hz : 1024 ≤ Z) (ha : 0 ≤ A)
    (hM : 1 ≤ M) (hb : (b:ℝ) ≤ Z/8) (R : Finset ℕ) (hr : ∀ r ∈ R, 1 ≤ r)
    (N : ℕ) (f : ℕ → ℕ → ℕ → Finset ℕ)
    (hc : ∀ r ∈ R, ∀ i j, ((f r i j).card:ℝ) ≤ A * band r * poisson (Z+16) j)
    (ht : ∀ r i j, 2 ≤ j → ∀ v ∈ f r i j,
      2 < tau (B*v) ∧ tau (tau (B*v)) = M*(j+(i+b)+1)) :
    Pass B Z (R.biUnion fun r => (range (2*r+1)).biUnion fun i => (range N).biUnion (f r i))
      (384*A*M*bandC) (384*A/Z*bandC) := by
  have hZ : 0 < Z := by linarith
  let g := fun r i => (range N).biUnion (f r i)
  have hband : ∀ r ∈ R, Pass B Z ((range (2*r+1)).biUnion (g r))
      (384*A*M*bandMajor r) (384*A/Z*bandMajor r) := by
    intro r h
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr r h
    have hh : ∀ i ∈ range (2*r+1), Pass B Z (g r i)
        (4*(A*band r)*M) (128*(A*band r)*r/Z) := by
      intro i hi
      have hi' : (i:ℝ) ≤ 2*r := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      exact shifted_cover hz (mul_nonneg ha (band_nonneg r)) hM (hr r h)
        (δ:=i+b) (by push_cast; linarith) (f r i) (hc r h i) (ht r i) N
    apply (Pass.gather _ (g r) (fun _ => 4*(A*band r)*M)
      (fun _ => 128*(A*band r)*r/Z) hh).mono
    · rw [sum_const,nsmul_eq_mul,card_range,bandMajor_eq]
      push_cast
      have hu : (2*(r:ℝ)+1)*4 ≤ 384*(r:ℝ)^2 := by nlinarith
      have := band_nonneg r
      convert mul_le_mul_of_nonneg_right hu (show 0 ≤ A*M*band r by positivity) using 1 <;> ring
    · rw [sum_const,nsmul_eq_mul,card_range,bandMajor_eq]
      push_cast
      have hu : (2*(r:ℝ)+1)*128*r ≤ 384*(r:ℝ)^2 := by nlinarith
      have := band_nonneg r
      convert mul_le_mul_of_nonneg_right hu (show 0 ≤ A*band r/Z by positivity) using 1 <;> ring
  apply (Pass.gather R (fun r => (range (2*r+1)).biUnion (g r))
    (fun r => 384*A*M*bandMajor r) (fun r => 384*A/Z*bandMajor r) hband).mono
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_bands R) (by positivity)
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_bands R) (by positivity)

theorem fixed_divisor {X : ℝ} {I S : Finset ℕ} (hI : Window X I)
    (hx : 2 ≤ X) (hz : 1024 ≤ Y X) {D B M b : ℕ} (hd : 0 < D)
    (hD : (D:ℝ) ≤ exp (log X/8)) (hM : 1 ≤ M) (hb : (b:ℝ) ≤ Y X/8)
    (hs : S ⊆ I) (h : ∀ v ∈ S, ∃ u : ℕ, Squarefree u ∧ D*u = v ∧
      (2 ≤ u.primeFactors.card → 2 < tau (B*v)) ∧
      tau (tau (B*v)) = M*(u.primeFactors.card+b+1)) :
    Pass B (Y X) S (transferC*I.card*M/D) (transferC*I.card/D/Y X) := by
  let R := Ioc 0 (⌊2*log X⌋₊+1)
  let N := ⌊2*X⌋₊+1
  let f := fun r i j : ℕ => (level X I D r j).filter fun v =>
    (2 ≤ j → 2 < tau (B*v)) ∧ tau (tau (B*v)) = M*(j+(i+b)+1)
  let A := localC * I.card/D
  have ha : 0 ≤ A := by have := localC_pos; unfold A; positivity
  have hc : ∀ r ∈ R, ∀ i j, ((f r i j).card:ℝ) ≤ A * band r * poisson (Y X+16) j :=
    fun r hr i j => le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (local_count hI hx hd hD (mem_Ioc.mp hr).1 j)
  have ht : ∀ r i j, 2 ≤ j → ∀ v ∈ f r i j,
      2 < tau (B*v) ∧ tau (tau (B*v)) = M*(j+(i+b)+1) :=
    fun _ _ _ hj _ hv => ⟨(mem_filter.mp hv).2.1 hj,(mem_filter.mp hv).2.2⟩

  have hc' := sum_shifts hz ha hM hb R (fun _ hr => (mem_Ioc.mp hr).1) N f hc ht
  apply Pass.subset (hc'.mono
    (le_of_eq (by unfold transferC A; ring : 384*A*M*bandC = transferC*I.card*M/D))
    (le_of_eq (by unfold transferC A; ring : 384*A/Y X*bandC = transferC*I.card/D/Y X)))
  intro v hv
  obtain ⟨u,hu,he,hh,hτ⟩ := h v hv
  have hi := hs hv
  have hu₂ : (u:ℝ) ≤ 2*X := le_trans (Nat.cast_le.mpr
    (show u ≤ v by rw [← he]; exact Nat.le_mul_of_pos_left _ hd)) (hI.2.1 v hi)

  obtain ⟨r,hr,i,hi',j,hj,A,hA,hR⟩ := assign_prefix hx hd hu hu₂
  have hj' : j ≤ ⌊2*X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr
    ((Nat.cast_le.mpr (show j ≤ u by have := card_pf_le u; omega)).trans hu₂)
  refine mem_biUnion.mpr ⟨r,hr,mem_biUnion.mpr ⟨i,hi',mem_biUnion.mpr
    ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj'),mem_filter.mpr ⟨?_,?_,?_⟩⟩⟩⟩
  · rw [he] at hR
    exact mem_biUnion.mpr ⟨A,hA,mem_filter.mpr ⟨hi,hR⟩⟩
  · intro hj₂; exact hh (by omega)
  · rw [hτ,hj,add_assoc j i b]

end EK
