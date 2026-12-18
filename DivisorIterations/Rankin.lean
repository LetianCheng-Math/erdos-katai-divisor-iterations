import DivisorIterations.Mertens
import DivisorIterations.Poisson
import DivisorIterations.SieveSize

/-! Finite Rankin bound, using all integer bands r ≥ 1. -/
noncomputable section
namespace EK
open Finset Real

lemma binomial_first {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1)+ y*((n:ℝ)+1)*x^n ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (x+y) (n+1)]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [pow_succ x (n+1),pow_succ x n]
    nlinarith only [show 0 ≤ y^2*((n:ℝ)+1)*x^n by positivity]

lemma subset_power (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (S : Finset ℕ) (j : ℕ) :
    ∑ s ∈ S.powersetCard j, ∏ p ∈ s, f p ≤ (∑ p ∈ S, f p)^j / j.factorial := by
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j => simp [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < j+1)]
  | @insert a S ha ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hdis : Disjoint (S.powersetCard (j+1)) ((S.powersetCard j).image (insert a)) := by
        rw [Finset.disjoint_left]
        intro t ht hh
        obtain ⟨s,_,rfl⟩ := mem_image.mp hh
        exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
      have hinj : Set.InjOn (fun u : Finset ℕ => insert a u) ↑(S.powersetCard j) := by
        intro s hs t ht h
        have hs' : a ∉ s := fun h => ha ((mem_powersetCard.mp hs).1 h)
        have ht' : a ∉ t := fun h => ha ((mem_powersetCard.mp ht).1 h)
        simpa [hs',ht'] using congrArg (fun u : Finset ℕ => u.erase a) h
      rw [powersetCard_succ_insert ha,sum_union hdis,sum_image hinj,sum_insert ha]
      have he : ∑ s ∈ S.powersetCard j, ∏ p ∈ insert a s, f p =
          f a * ∑ s ∈ S.powersetCard j, ∏ p ∈ s, f p := by
        rw [mul_sum]
        exact sum_congr rfl fun _ h => prod_insert
          (fun hh => ha ((mem_powersetCard.mp h).1 hh))
      rw [he]
      refine (add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) (hf a))).trans ?_
      have h := binomial_first (sum_nonneg (s:=S) (fun p _ => hf p)) (hf a) j
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,add_comm (f a)]
      field_simp
      linarith

def pool (L : ℝ) (r : ℕ) := Nat.primesLE ⌊exp (2*L/r)⌋₊
def tilt (L : ℝ) (r p : ℕ) := exp (r * log p / (4*L)) / (p:ℝ)

lemma mem_pool {L : ℝ} {r p : ℕ} :
    p ∈ pool L r ↔ p.Prime ∧ (p:ℝ) ≤ exp (2*L/r) := by
  rw [pool,Nat.mem_primesLE,Nat.le_floor_iff (Real.exp_pos _).le,and_comm]

theorem tilt_sum {X : ℝ} (hx : 2 ≤ X) {r : ℕ} (hr : 1 ≤ r) :
    ∑ p ∈ pool (log X) r, tilt (log X) r p ≤ Y X + 16 := by
  let L := log X
  let S := pool L r
  have hl : 0 < L := Real.log_pos (by linarith)
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ : (0:ℝ) < r := by linarith
  have hm : ∀ p ∈ S, p.Prime ∧ (p:ℝ) ≤ exp (2*L/r) := fun _ hp => mem_pool.mp hp
  have hrec := prime_reciprocals S (fun p h => (hm p h).1)
    (show (2:ℝ) ≤ X^2 by nlinarith) (fun p h =>
      (hm p h).2.trans (by
        apply (Real.le_log_iff_exp_le (by positivity)).mp
        rw [Real.log_pow,Nat.cast_ofNat]
        exact div_le_self (by positivity) hr'))
  have hY : Y (X^2) ≤ Y X + 1 := by
    unfold Y
    rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul (by norm_num) hl.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hn : 1 ≤ ⌊exp (2*L/r)⌋₊ := (Nat.le_floor_iff (Real.exp_pos _).le).mpr
    (by rw [Nat.cast_one]; exact Real.one_le_exp_iff.mpr (by positivity))
  have hsum := log_prime_sum hn S fun p hp =>
    ⟨(hm p hp).1,(Nat.le_floor_iff (Real.exp_pos _).le).mpr (hm p hp).2⟩
  have hn' : log ⌊exp (2*L/r)⌋₊ ≤ 2*L/r := (Real.log_le_iff_le_exp (by positivity)).mpr
    (Nat.floor_le (Real.exp_pos _).le)
  have hw : ∀ p ∈ S, tilt L r p ≤ 1/(p:ℝ) + (r/(2*L))*(log p/(p:ℝ)) := by
    intro p hp
    have hp' := (hm p hp).1.pos
    have h := (le_div_iff₀ hr₀).mp ((Real.log_le_iff_le_exp (by positivity)).mpr (hm p hp).2)
    let t := (r:ℝ)*log p/(4*L)
    have ht : 0 ≤ t := div_nonneg (mul_nonneg hr₀.le (Real.log_natCast_nonneg p)) (by positivity)
    have ht' : t ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have he : exp t ≤ 1+2*t :=
      (Real.exp_bound_div_one_sub_of_interval ht (by linarith)).trans
        ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    refine (div_le_div_of_nonneg_right he (show 0 ≤ (p:ℝ) by positivity)).trans ?_
    unfold t
    exact le_of_eq (by ring)
  apply le_trans (sum_le_sum hw)
  rw [sum_add_distrib,← mul_sum]
  have hh := mul_le_mul_of_nonneg_left (hsum.trans
    (mul_le_mul_of_nonneg_left hn' (by norm_num))) (show 0 ≤ (r:ℝ)/(2*L) by positivity)
  have h₂ : (r:ℝ)/(2*L)*(2*(2*L/r)) = 2 := by field_simp
  linarith


def prefixes (L : ℝ) (r j : ℕ) : Finset (Finset ℕ) :=
  ((pool L r).powersetCard j).filter fun A =>
    log ((∏ p ∈ A, p : ℕ):ℝ) ≤ L/8 ∧
    (r:ℝ)/32-1 ≤ r * log ((∏ p ∈ A, p : ℕ):ℝ)/(4*L)

lemma prefix_properties {L : ℝ} {r j : ℕ} {A : Finset ℕ} (h : A ∈ prefixes L r j) :
    0 < ∏ p ∈ A, p := prod_pos fun _ hp =>
  (mem_pool.mp ((mem_powersetCard.mp (mem_filter.mp h).1).1 hp)).1.pos

def band (r : ℕ) := (r:ℝ) * exp (-(r:ℝ)/32)

theorem rankin_sum {X : ℝ} (hx : 2 ≤ X) {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    ∑ A ∈ prefixes (log X) r j, (1:ℝ)/((∏ p ∈ A, p : ℕ):ℝ) ≤
      exp 17 * exp (-(r:ℝ)/32) * log X * poisson (Y X + 16) j := by
  let L := log X
  let F := tilt L r
  let S := pool L r
  have hf : ∀ p, 0 ≤ F p := by intro; unfold F tilt; positivity
  have hl : 0 < L := Real.log_pos (by linarith)
  have h : ∀ A ∈ prefixes L r j, (1:ℝ)/((∏ p ∈ A, p : ℕ):ℝ) ≤
      exp (1 - (r:ℝ)/32) * ∏ p ∈ A, F p := by
    intro A ha
    have h₁ := (mem_filter.mp ha).2.2
    have hp : ∀ p ∈ A, (0:ℝ) < p := by
      intro p h
      exact_mod_cast (mem_pool.mp ((mem_powersetCard.mp (mem_filter.mp ha).1).1 h)).1.pos
    unfold F tilt
    rw [prod_div_distrib,← Real.exp_sum,← mul_div_assoc,← Real.exp_add,Nat.cast_prod]

    refine div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr ?_) (by positivity)
    rw [Nat.cast_prod, Real.log_prod fun _ h => (hp _ h).ne'] at h₁
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum] at h₁ ⊢
    linarith
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  have hpos : 0 ≤ ∑ p ∈ S, F p := sum_nonneg fun i _ => hf i
  have hmax := pow_le_pow_left₀ hpos (tilt_sum hx hr) j
  have hsub : prefixes L r j ⊆ S.powersetCard j := filter_subset _ _
  have hsum := (sum_le_sum_of_subset_of_nonneg hsub (f:=fun A => ∏ p ∈ A, F p)
    (fun _ _ _ => prod_nonneg fun p _ => hf p)).trans ((subset_power F hf S j).trans
      (div_le_div_of_nonneg_right hmax (by positivity)))
  apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  unfold poisson
  have he : exp (1-(r:ℝ)/32) =
      exp 17 * exp (-(r:ℝ)/32) * log X * exp (-(Y X + 16)) := by
    nth_rw 1 [← Real.exp_log (show 0 < log X from hl)]
    change _ = exp 17 * exp _ * exp (Y X) * _
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [he,mul_assoc]

end EK
