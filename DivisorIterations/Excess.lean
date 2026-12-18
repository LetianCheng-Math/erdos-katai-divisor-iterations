import DivisorIterations.Transfer

/-! Mean theorem, analytic interface and uniform control of the discarded mass.
Nothing in the interface assumes a bound on an average of K. -/
noncomputable section
namespace EK
open Real Finset Filter

/-- The two distribution estimates and the worst-case bound used in Section 5.
The first estimate is at scale X, the second at the last scale, u = k². -/
structure Estimates (C X₀ : ℝ) : Prop where
  c : 2 ≤ C
  worst : ∀ X : ℝ, exp (exp 1) ≤ X → ∀ B v : ℕ, 1 ≤ B → (v:ℝ) ≤ 2*X →
    (K (B*v) : ℝ) ≤ C * (1 + log (Y X) + log B)
  localBound : ∀ X : ℝ, X₀ ≤ X → ∀ B : ℕ, 1 ≤ B → (B:ℝ) ≤ Y X →
    ∀ I, Window X I → ∃ G ⊆ I,
    (∀ v ∈ G, 2 < tau (B*v)) ∧
    ((I \ G).card:ℝ) ≤ I.card * C * exp (-(log (Y X))/3) ∧
    Cover B (Y X) G ((B:ℝ)*I.card*C)
  lastBound : ∀ u X : ℝ, X₀ ≤ u → exp u < X → Y X ≤ exp u →
    ∀ B : ℕ, 1 ≤ B → (B:ℝ) ≤ exp u → ∀ I, Window X I →
    ((I.filter (fun v => exp (6*u) < (tau (tau (B*v)):ℝ))).card:ℝ)
      ≤ I.card * C * exp (-u/6)

def radius (C u : ℝ) := 4 + (L (exp u) : ℝ) + C * (1 + log (Y (exp (6*u))))

def excess (C u p X : ℝ) (n : ℕ) :=
  (max (|(K n:ℝ) - L X| - radius C u) 0) ^ p

lemma excess_nonneg (C u p X : ℝ) (n : ℕ) : 0 ≤ excess C u p X n :=
  Real.rpow_nonneg (le_max_right _ _) _

lemma shift_excess {C u p X : ℝ} {n : ℕ} (hx : exp 1 ≤ X) (h : 2 < tau n) :
    excess C u p X n = excess C u p (Y X) (tau (tau n)) := by
  unfold excess
  rw [K_two_steps h, step_L hx, Nat.cast_add, Nat.cast_add]
  congr 4
  ring

lemma Y_mono {x y : ℝ} (hx : 1 < x) (h : x ≤ y) : Y x ≤ Y y :=
  Real.log_le_log (Real.log_pos hx) (Real.log_le_log (by linarith) h)

lemma big_exp {u : ℝ} (hu : exp 1 ≤ u) : exp (exp 1) ≤ exp u :=
  Real.exp_le_exp.mpr hu

lemma big_Y {x : ℝ} (hx : exp (exp 1) ≤ x) : 1 ≤ Y x := by
  have h : 1 < exp (exp 1) := Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
  simpa [Y] using Y_mono h hx

lemma radius_nonneg {C u : ℝ} (hc : 2 ≤ C) (hu : exp 1 ≤ u) : 0 ≤ radius C u := by
  have h := Real.log_nonneg (big_Y (big_exp (show exp 1 ≤ 6*u by linarith [Real.exp_pos 1])))
  unfold radius
  have : 0 ≤ C := by linarith
  positivity

lemma terminal_zero {C X₀ u p X : ℝ} (e : Estimates C X₀)
    (hu : exp 1 ≤ u) (hp : 0 < p) (hx : exp u < X) (hy : Y X ≤ exp u)
    {n : ℕ} (hn : (tau (tau n) : ℝ) ≤ exp (6*u)) :
    excess C u p X n = 0 := by
  have hb := e.worst (exp (6*u)) (big_exp (by linarith [Real.exp_pos 1])) 1 (tau (tau n))
    le_rfl (by linarith [Real.exp_pos (6*u)])
  simp only [one_mul, Nat.cast_one, Real.log_one, add_zero] at hb
  have hL := L_mono hy
  have hL' : (L X : ℝ) = (L (Y X) : ℝ)+2 := by
    rw [step_L (show exp 1 ≤ X by
      exact le_trans (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp 1])) hx.le)]
    push_cast
    rfl
  have he : (K n:ℝ) ≤ 2 + (K (tau (tau n)):ℝ) := by exact_mod_cast K_le_two_steps n
  have hK := Nat.cast_nonneg (α:=ℝ) (K n)
  have hL₀ := Nat.cast_nonneg (α:=ℝ) (L X)
  have hLL := Nat.cast_le (α:=ℝ) |>.mpr hL
  have hm : |(K n:ℝ) - L X| ≤ radius C u := by
    unfold radius
    rw [abs_le]
    constructor <;> linarith
  rw [excess, max_eq_right (sub_nonpos.mpr hm), Real.zero_rpow hp.ne']

lemma absorb_eventually {C p : ℝ} (hc : 2 ≤ C) :
    ∀ᶠ u : ℝ in atTop, ∀ H : ℝ, u ≤ H →
      C * exp (-H/6) * ((4*C*H)^p) ≤ exp (-u/12) := by
  have hC : 0 < C := by linarith
  have hd : 0 < C * (4*C)^p := by positivity
  obtain ⟨u₀, h⟩ := eventually_atTop.mp
    ((isLittleO_rpow_exp_pos_mul_atTop p (show (0:ℝ) < 1/12 by norm_num)).def
      (inv_pos.mpr hd))
  filter_upwards [eventually_ge_atTop u₀, eventually_ge_atTop (0:ℝ)] with u hu hu'
  intro H hH
  have hp : 0 ≤ H := hu'.trans hH
  have hh := h H (hu.trans hH)
  simp only [Real.norm_eq_abs, Real.abs_exp, abs_of_nonneg (Real.rpow_nonneg hp p)] at hh
  have he : C*(4*C)^p * H^p ≤ exp (1/12*H) := (le_inv_mul_iff₀ hd).mp hh
  calc
    _ = exp (-H/6) * (C*(4*C)^p * H^p) := by rw [Real.mul_rpow (by positivity) hp]; ring
    _ ≤ exp (-H/6) * exp (1/12*H) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

/-- This single lemma treats small exceptional sets as well as arbitrary
multipliers beyond the main range, where all points may be exceptional. -/
lemma discarded {C X₀ u p X H : ℝ} (e : Estimates C X₀)
    (hu : exp 1 ≤ u) (hp : 0 < p) (hx : exp u < X)
    (hl : (L X:ℝ) ≤ u) (hH : u ≤ H) (hy : log (Y X) ≤ H)
    (ha : C * exp (-H/6) * ((4*C*H)^p) ≤ exp (-u/12))
    {B : ℕ} (hB : 1 ≤ B) (hb : log B ≤ H)
    {I J : Finset ℕ} (hi : Window X I) (hj : J ⊆ I)
    (hc : (J.card:ℝ) ≤ B * (I.card:ℝ) * (C * exp (-H/6))) :
    ∑ v ∈ J, excess C u p X (B*v) ≤ B * (I.card:ℝ) * exp (-u/12) := by
  have hC : 2 ≤ C := e.c
  have hcp : 0 < C := by linarith
  have hh : 1 ≤ H := by linarith [Real.add_one_le_exp 1]
  have hpow : ∀ v ∈ J, excess C u p X (B*v) ≤ (4*C*H)^p := by
    intro v hv
    have hw := e.worst X ((big_exp hu).trans hx.le) B v hB (hi.2.1 v (hj hv))
    have hk := Nat.cast_nonneg (α:=ℝ) (K (B*v))
    have hl' := Nat.cast_nonneg (α:=ℝ) (L X)
    have he : |(K (B*v):ℝ) - L X| ≤ 4*C*H := by
      rw [abs_le]
      constructor
      · nlinarith
      · have ht : C*(1+log (Y X)+log B) ≤ C*(3*H) :=
          mul_le_mul_of_nonneg_left (by linarith) hcp.le
        nlinarith
    exact Real.rpow_le_rpow (le_max_right _ _) (max_le (by linarith [radius_nonneg hC hu])
      (by nlinarith)) hp.le
  calc
    _ ≤ ∑ _v ∈ J, (4*C*H)^p := sum_le_sum hpow
    _ = (J.card:ℝ) * (4*C*H)^p := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (B * (I.card:ℝ) * (C * exp (-H/6))) * (4*C*H)^p :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by nlinarith) _)
    _ ≤ _ := by rw [mul_assoc _ (C * _)]; exact mul_le_mul_of_nonneg_left ha (by positivity)
end EK
