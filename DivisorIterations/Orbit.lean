import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The actual stopping time and the two-step formula in Section 2. -/
namespace EK

open Finset

def tau (n : ℕ) := n.divisors.card

theorem tau_pos {n : ℕ} (hn : 0 < n) : 0 < tau n :=
  card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩

theorem tau_ge_two {n : ℕ} (hn : 2 ≤ n) : 2 ≤ tau n := by
  have h : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha | ha <;> subst a <;> simp [Nat.mem_divisors, show n ≠ 0 by omega]
  have := card_le_card h
  simpa [tau, show 1 ≠ n by omega] using this

theorem tau_lt {n : ℕ} (hn : 2 < n) : tau n < n := by
  have h : n.divisors ⊂ Ico 1 (n + 1) := by
    refine ⟨filter_subset _ _, fun h' => ?_⟩
    have hd := (Nat.mem_divisors.mp (h' (show n - 1 ∈ Ico 1 (n+1) by
      rw [mem_Ico]; omega))).1
    have hd1 : n - 1 ∣ 1 := by
      have := Nat.dvd_sub hd (dvd_refl (n - 1))
      rwa [show n - (n - 1) = 1 by omega] at this
    have := Nat.eq_one_of_dvd_one hd1
    omega
  simpa [tau, Nat.card_Ico] using card_lt_card h

/-- Zero at 0, 1 and 2. The conjecture uses n ≥ 2. -/
def K (n : ℕ) : ℕ := if h : 2 < n then 1 + K (tau n) else 0
termination_by n
decreasing_by exact tau_lt h

theorem K_step {n : ℕ} (h : 2 < n) : K n = 1 + K (tau n) := by
  rw [K, dite_eq_left h]

theorem K_small {n : ℕ} (h : ¬2 < n) : K n = 0 := by
  rw [K, dite_eq_right h]

theorem K_two_steps {n : ℕ} (h : 2 < tau n) : K n = 2 + K (tau (tau n)) := by
  have h' : 2 < n := lt_of_lt_of_le h (Nat.card_divisors_le_self n)
  rw [K_step h', K_step h]
  omega

theorem K_le_two_steps (n : ℕ) : K n ≤ 2 + K (tau (tau n)) := by
  by_cases hn : 2 < n
  · by_cases ht : 2 < tau n
    · exact le_of_eq (K_two_steps ht)
    rw [K_step hn, K_small ht]
    omega
  rw [K_small hn]
  omega

/-- The definition agrees with the *first* visit to 2. -/
theorem first_hit (n : ℕ) (hn : 2 ≤ n) :
    tau^[K n] n = 2 ∧ ∀ j < K n, tau^[j] n ≠ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hg : 2 < n
    · obtain ⟨a,b⟩ := ih (tau n) (tau_lt hg) (tau_ge_two hn)
      rw [K_step hg, add_comm 1, Function.iterate_succ_apply]
      refine ⟨a, ?_⟩
      rintro (_|j) hj
      · simpa using hg.ne'
      rw [Function.iterate_succ_apply]
      exact b j (by omega)
    rw [K_small hg]
    simp [show n = 2 by omega]

theorem tau_mul {m n : ℕ} (h : m.Coprime n) : tau (m*n) = tau m * tau n :=
  h.card_divisors_mul

theorem tau_pp {p : ℕ} (hp : p.Prime) (e : ℕ) : tau (p^e) = e+1 := by
  simp [tau, Nat.divisors_prime_pow hp]

theorem tau_sqfree {u : ℕ} (h : Squarefree u) : tau u = 2 ^ u.primeFactors.card := by
  rw [tau, Nat.card_divisors h.ne_zero]
  calc
    _ = ∏ _p ∈ u.primeFactors, (2:ℕ) := by
      apply prod_congr rfl
      intro p hp
      obtain ⟨p1,p2,_⟩ := Nat.mem_primeFactors.mp hp
      rw [Nat.factorization_eq_one_of_squarefree h p1 p2]
    _ = _ := by simp

/-- If t = gcd(r,B), then all overlap with the multiplier has been removed. -/
theorem split_overlap {B s r : ℕ} (hr : Squarefree r) (hs : s.Coprime r) :
    let t := r.gcd B
    let u := r / t
    t*u = r ∧ Squarefree u ∧ (B*s*t).Coprime u := by
  let t := r.gcd B
  let u := r / t
  have ht : t*u = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r B)
  have htu : Squarefree (t*u) := ht.symm ▸ hr
  have htu' := Nat.coprime_of_squarefree_mul htu
  have hd : u ∣ r := ⟨t, by rw [mul_comm]; exact ht.symm⟩
  have hbu : B.Coprime u := by
    have hcut : (B/t).Coprime u :=
      (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left B (Nat.pos_of_ne_zero hr.ne_zero))).symm
    have hx : t*(B/t) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right r B)
    exact hx ▸ htu'.mul_left hcut
  exact ⟨ht, htu.of_mul_right, (hbu.mul_left (hs.of_dvd_right hd)).mul_left htu'⟩

/-- Equation (3), including the full 2-adic correction in the shifted argument. -/
theorem pair_identity {B s r : ℕ} (hB : 0 < B) (hS : 0 < s)
    (hr : Squarefree r) (hs : s.Coprime r) :
    let t := r.gcd B
    let u := r / t
    let D := tau (B*s*t)
    let b := D.factorization 2
    let w := D / 2^b
    Odd w ∧ tau (B*(s*r)) = 2 ^ (u.primeFactors.card+b) * w ∧
    tau (tau (B*(s*r))) = tau w * (u.primeFactors.card+b+1) := by
  let t := r.gcd B
  let u := r / t
  let D := tau (B*s*t)
  let b := D.factorization 2
  let w := D / 2^b
  obtain ⟨ht, hu, hc⟩ := split_overlap (B:=B) hr hs
  have ht0 : 0 < t := Nat.gcd_pos_of_pos_left B (Nat.pos_of_ne_zero hr.ne_zero)
  have hD : 0 < D := tau_pos (by positivity)
  have hw : Nat.Coprime 2 w := Nat.coprime_ordCompl Nat.prime_two hD.ne'
  have he : 2^b*w = D := Nat.ordProj_mul_ordCompl_eq_self D 2
  have h1 : tau (B*(s*r)) = 2^(u.primeFactors.card+b)*w := by
    have hm : B*(s*r) = (B*s*t)*u := by rw [mul_assoc (B*s) t u, ht, mul_assoc]
    rw [hm, tau_mul hc, tau_sqfree hu, pow_add, mul_assoc _ (2^b) w, he, mul_comm]
  refine ⟨Nat.coprime_two_left.mp hw,h1,?_⟩
  rw [h1, tau_mul (hw.pow_left _), tau_pp Nat.prime_two, mul_comm]
end EK
