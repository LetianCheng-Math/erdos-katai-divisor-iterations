import DivisorIterations.LogStar

/-! Section 4: from a distribution estimate on consecutive blocks to (7).
All averages are written as unnormalised sums, including for the multiplier B. -/
noncomputable section
namespace EK

open Real Finset

def Window (X : ℝ) (I : Finset ℕ) : Prop :=
  (∃ a h : ℕ, I = Ioc a (a+h)) ∧ (∀ v ∈ I, (v:ℝ) ≤ 2*X) ∧
    Real.sqrt X ≤ (I.card:ℝ)

def Budget (X : ℝ) (f : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ B : ℕ, 1 ≤ B → ∀ I, Window X I →
    ∑ v ∈ I, f (B*v) ≤ (B:ℝ)*I.card*a

/-- A majorant by a finite mixture of intervals of multiples. The coefficients
count preimages per point, rather than the total mass of a block. -/
structure Block where
  factor : ℕ
  interval : Finset ℕ
  weight : ℝ

def Block.mass (b : Block) : ℝ := b.weight * b.factor * b.interval.card

def Block.countAt (b : Block) (n : ℕ) : ℝ :=
  b.weight * ((b.interval.filter (fun u => b.factor*u = n)).card : ℝ)

def Block.valid (X : ℝ) (b : Block) :=
  1 ≤ b.factor ∧ Window X b.interval ∧ 0 ≤ b.weight

def Cover (B : ℕ) (Z : ℝ) (G : Finset ℕ) (T : ℝ) : Prop :=
  ∃ (l : ℕ) (b : Fin l → Block),
    (∀ i, (b i).valid Z) ∧ (∑ i, (b i).mass) ≤ T ∧
    ∀ n, ((G.filter (fun v => tau (tau (B*v)) = n)).card:ℝ) ≤ ∑ i, (b i).countAt n

lemma fiber_bound {S : Finset ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (g : ℕ → ℕ)
    (J : Finset ℕ) :
    ∑ n ∈ S, (((J.filter (fun j => g j = n)).card:ℝ) * f n) ≤ ∑ j ∈ J, f (g j) := by
  classical
  calc
    _ = ∑ j ∈ J, ∑ n ∈ S, if g j = n then f n else (0:ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply sum_le_sum
        intro j _
        simp only [sum_ite_eq]
        split <;> simp [hf]

theorem cover_push {B : ℕ} {G : Finset ℕ} {Z T a : ℝ}
    (hc : Cover B Z G T) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (ha : 0 ≤ a) (h : Budget Z f a) :
    ∑ v ∈ G, f (tau (tau (B*v))) ≤ T*a := by
  obtain ⟨l,b,hv,hm,hw⟩ := hc
  let g := fun v => tau (tau (B*v))
  let S := G.image g
  calc
    _ = ∑ n ∈ S, ((G.filter (fun j => g j = n)).card:ℝ) * f n := by
      rw [← sum_fiberwise_of_maps_to (s:=G) (t:=S) (g:=g)
        (fun i hi => mem_image_of_mem g hi) (fun v => f (g v))]
      apply sum_congr rfl
      intro n _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v hv => congrArg f (mem_filter.mp hv).2
    _ ≤ ∑ n ∈ S, (∑ i, (b i).countAt n) * f n :=
      sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (hw n) (hf n)
    _ = ∑ i, ∑ n ∈ S, (b i).countAt n * f n := by simp_rw [sum_mul]; rw [sum_comm]
    _ ≤ ∑ i, (b i).mass * a := by
      apply sum_le_sum
      intro i _
      obtain ⟨hB,hJ,hc⟩ := hv i
      simp only [Block.countAt, Block.mass, mul_assoc]
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      refine le_trans (fiber_bound f hf (fun v => (b i).factor * v) (b i).interval) ?_
      simpa only [mul_assoc] using h _ hB _ hJ
    _ ≤ T*a := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hm ha

/-- Total variation on a block bounds the cost of replacing a weight by its peak. -/
lemma peak_cost {ι : Type*} (J : Finset ι) (W : ι → ℝ) (peak variation : ℝ)
    (h : ∀ j ∈ J, peak - W j ≤ variation) :
    (J.card:ℝ) * peak ≤ ∑ j ∈ J, W j + (J.card:ℝ)*variation := by
  have h' := sum_le_sum (s:=J) h
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at h'
  linarith

/-- When estimating the multiplier cost it suffices to sum B'/(st).
The bound below separates the two variables. -/
lemma multiplier_cost (S T : Finset ℕ) (pay : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (A D : ℝ)
    (ha : 0 ≤ A)
    (h : ∀ s ∈ S, ∀ t ∈ T, pay s t ≤ A * w s)
    (hw : ∑ s ∈ S, w s ≤ D) :
    ∑ s ∈ S, ∑ t ∈ T, pay s t ≤ (T.card:ℝ)*A*D := by
  calc
    _ ≤ ∑ s ∈ S, ∑ _t ∈ T, A*w s := sum_le_sum fun s hs => sum_le_sum (h s hs)
    _ = (T.card:ℝ)*A*(∑ s ∈ S, w s) := by
      rw [mul_sum]
      simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

end EK
