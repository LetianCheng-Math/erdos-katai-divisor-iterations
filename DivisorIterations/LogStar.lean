import DivisorIterations.Orbit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
namespace EK
open Real Filter

/-- L(x) is the least j for which the j-fold natural logarithm is strictly below 1. -/
def tower : ℕ → ℝ
  | 0 => 1
  | j + 1 => exp (tower j)

lemma tower_lower (j : ℕ) : (j:ℝ)+1 ≤ tower j := by
  induction j with
  | zero => simp [tower]
  | succ j ih =>
    rw [tower, Nat.cast_succ]
    exact le_trans (by linarith : (j:ℝ)+1+1 ≤ tower j + 1) (Real.add_one_le_exp _)

lemma exists_tower (x : ℝ) : ∃ n, x < tower n := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, by linarith [tower_lower n]⟩

def L (x : ℝ) : ℕ := Nat.find (exists_tower x)

lemma tower_L (x : ℝ) : x < tower (L x) := Nat.find_spec (exists_tower x)

lemma L_mono : Monotone L := by
  intro a b hab
  exact Nat.find_min' (exists_tower a) (lt_of_le_of_lt hab (tower_L b))

lemma L_lt_one {x : ℝ} (hx : x < 1) : L x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (exists_tower x) (show x < tower 0 from hx))

lemma L_log {x : ℝ} (hx : 1 ≤ x) : L x = L (log x) + 1 := by
  have hp : 0 < x := by linarith
  apply le_antisymm
  · apply Nat.find_min' (exists_tower x)
    rw [tower, ← Real.log_lt_iff_lt_exp hp]
    exact tower_L _
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show L x ≠ 0 by
    intro h
    have t := tower_L x
    rw [h, tower] at t
    exact (not_lt_of_ge hx) t)
  rw [hj]
  apply Nat.succ_le_succ
  apply Nat.find_min' (exists_tower (log x))
  rw [Real.log_lt_iff_lt_exp hp, ← tower, ← hj]
  exact tower_L _

theorem L_spec (x : ℝ) :
    log^[L x] x < 1 ∧ ∀ i < L x, 1 ≤ log^[i] x := by
  suffices ∀ n : ℕ, ∀ z : ℝ, L z = n →
      log^[n] z < 1 ∧ ∀ i < n, 1 ≤ log^[i] z from this _ x rfl
  intro n
  induction n with
  | zero =>
    intro z hz
    have t := tower_L z
    rw [hz, tower] at t
    exact ⟨t,fun _ h => False.elim (by omega)⟩
  | succ n ih =>
    intro z hz
    have ho : 1 ≤ z := le_of_not_gt (fun h => by have := L_lt_one h; omega)
    rw [L_log ho] at hz
    obtain ⟨a,b⟩ := ih (log z) (by omega)
    rw [Function.iterate_succ_apply]
    refine ⟨a,?_⟩
    rintro (_|i) hi
    · exact ho
    rw [Function.iterate_succ_apply]
    exact b i (by omega)

lemma tendsto_L : Tendsto L atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop (tower j)] with x hx
  by_contra! h
  have hh := tower_L x
  have hm : Monotone tower := monotone_nat_of_le_succ fun i => by
    rw [tower]
    linarith [Real.add_one_le_exp (tower i)]
  linarith [hm h.le]

lemma cast_L_le {x : ℝ} (hx : 0 ≤ x) : (L x : ℝ) ≤ x + 1 := by
  by_cases h : L x = 0
  · rw [h]; simp; linarith
  have t : tower (L x - 1) ≤ x :=
    le_of_not_gt (Nat.find_min (exists_tower x) (show L x - 1 < L x by omega))
  have hn : (L x : ℝ) = ((L x - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show L x = L x - 1 + 1 by omega)
  linarith [tower_lower (L x - 1)]

def Y (x : ℝ) := log (log x)

lemma step_L {x : ℝ} (hx : exp 1 ≤ x) : L x = L (Y x) + 2 := by
  have a : 1 ≤ x := by linarith [Real.add_one_le_exp 1]
  have b : 1 ≤ log x := by simpa using Real.log_le_log (Real.exp_pos _) hx
  rw [L_log a, L_log b]
  rfl

lemma cast_L_le_Y {x : ℝ} (hx : exp 1 ≤ x) : (L x : ℝ) ≤ Y x + 3 := by
  have a : 1 ≤ log x := by simpa using Real.log_le_log (Real.exp_pos _) hx
  have b := cast_L_le (x:=Y x) (Real.log_nonneg a)
  rw [step_L hx, Nat.cast_add, Nat.cast_ofNat]
  linarith
end EK
