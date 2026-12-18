import DivisorIterations.Excess

/-! A uniform worst-case bound from the factorization of d(n).
This argument makes no distributional assumptions. -/
noncomputable section
namespace EK
open Real Finset Filter

def primeSum (n : ℕ) := ∑ p ∈ n.primeFactors, p
def bigOmega (n : ℕ) := ∑ p ∈ n.primeFactors, n.factorization p

private lemma sum_le_product (s : Finset ℕ) (hs : ∀ a ∈ s, 2 ≤ a) :
    ∑ a ∈ s, a ≤ ∏ a ∈ s, a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := hs a (mem_insert_self a s)
    have ht := fun b (hb : b ∈ s) => hs b (mem_insert_of_mem hb)
    rw [sum_insert ha, prod_insert ha]
    rcases s.eq_empty_or_nonempty with he|⟨b,hb⟩
    · simp [he]
    have hb' : 2 ≤ ∑ c ∈ s, c := le_trans (ht b hb)
      (single_le_sum (f:=fun c => c) (fun _ _ => Nat.zero_le _) hb)
    have hx := ih ht
    nlinarith [Nat.mul_le_mul_left a hx, Nat.mul_le_mul_left 2 hb']

lemma primeSum_le {n : ℕ} (hn : 0 < n) : primeSum n ≤ n :=
  le_trans (sum_le_product n.primeFactors (fun _ h => (Nat.prime_of_mem_primeFactors h).two_le))
    (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

private lemma primeSum_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    primeSum (a*b) ≤ primeSum a + primeSum b := by
  unfold primeSum
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← sum_union_inter]
  exact Nat.le_add_right _ _

private lemma primeSum_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ i, 0 < f i) :
    primeSum (∏ p ∈ s, f p) ≤ ∑ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp [primeSum]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    exact (primeSum_mul (hf a) (prod_pos fun i _ => hf i)).trans
      (Nat.add_le_add (primeSum_le (hf a)) ih)

lemma primeSum_tau {n : ℕ} (hn : 0 < n) : primeSum (tau n) ≤ 2 * bigOmega n := by
  rw [tau, Nat.card_divisors hn.ne', bigOmega, Finset.mul_sum]
  apply (primeSum_prod _ _ (fun _ => Nat.succ_pos _)).trans
  apply sum_le_sum
  intro p hp
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hp)
  omega

private lemma card_sq_bound (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    s.card ^ 2 ≤ 2 * ∑ a ∈ s, a := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert a s ha ih =>
    have h : a ∉ s := fun h => lt_irrefl _ (ha a h)
    have hi := fun b (hb : b ∈ s) => hs b (mem_insert_of_mem hb)
    have hsub : s ⊆ Ico 1 a := fun b hb => mem_Ico.mpr ⟨hi b hb, ha b hb⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have hx : s.card + 1 ≤ a := by have := hs a (mem_insert_self a s); omega
    rw [card_insert_of_notMem h, sum_insert h]
    nlinarith [ih hi]

theorem omega_sq_tau {n : ℕ} (hn : 0 < n) :
    (tau n).primeFactors.card ^ 2 ≤ 4 * bigOmega n := by
  have h := card_sq_bound (tau n).primeFactors fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  change _ ≤ 2 * primeSum _ at h
  nlinarith [primeSum_tau hn]

lemma bigOmega_bound {n : ℕ} (hn : 0 < n) : (bigOmega n:ℝ) ≤ 2 * log n := by
  have h : 2 ^ bigOmega n ≤ n := by
    rw [bigOmega, ← prod_pow_eq_pow_sum]
    refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').ge
    exact Finset.prod_le_prod fun _ hp =>
      Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
  have hh := Real.log_le_log (by positivity)
    (show (2:ℝ) ^ bigOmega n ≤ n by exact_mod_cast h)
  rw [Real.log_pow] at hh
  have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [Real.log_inv] at hl
  nlinarith [Nat.cast_nonneg (α:=ℝ) (bigOmega n)]

lemma log_tau_bound {n : ℕ} (hn : 0 < n) :
    log (tau n) ≤ (n.primeFactors.card:ℝ) * log (bigOmega n + (1:ℝ)) := by
  rw [tau, Nat.card_divisors hn.ne', Nat.cast_prod, Real.log_prod (fun _ _ => by positivity)]
  refine le_trans (b:=∑ _ ∈ n.primeFactors, log (bigOmega n + (1:ℝ))) ?_ (by simp)
  apply sum_le_sum
  intro p hp
  apply Real.log_le_log (by positivity)
  have h : n.factorization p ≤ bigOmega n :=
    single_le_sum (f:=fun i => n.factorization i) (fun _ _ => Nat.zero_le _) hp
  exact_mod_cast Nat.add_le_add_right h 1

lemma log_tau_pair {n : ℕ} (hn : exp (exp 1) ≤ (n:ℝ)) :
    log (tau (tau n)) ≤ 16 * exp (Y n / 2) * Y n := by
  have hp : 0 < n := by exact_mod_cast (Real.exp_pos _).trans_le hn
  have hx : 1 ≤ log n := by
    have ht := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at ht
    linarith [Real.add_one_le_exp 1]
  have hy := big_Y hn
  have hw : ((tau n).primeFactors.card:ℝ) ^ 2 ≤ 4 * (bigOmega n:ℝ) := by
    exact_mod_cast omega_sq_tau hp
  have hw' : ((tau n).primeFactors.card:ℝ) ≤ 4 * exp (Y n / 2) := by
    have he : exp (Y n / 2) ^ 2 = log n := by
      rw [sq, ← Real.exp_add, add_halves, Y, Real.exp_log (by linarith)]
    nlinarith [bigOmega_bound hp, Real.exp_pos (Y n / 2)]
  have hlog : log (bigOmega (tau n) + (1:ℝ)) ≤ 4 * Y n := by
    have hτ : log (tau n) ≤ log n := Real.log_le_log (by exact_mod_cast tau_pos hp)
      (by exact_mod_cast Nat.card_divisors_le_self n)
    calc
      _ ≤ log (3 * log n) := Real.log_le_log (by positivity)
        (by linarith [bigOmega_bound (tau_pos hp)])
      _ = log 3 + Y n := Real.log_mul (by norm_num) (by linarith)
      _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine (log_tau_bound (tau_pos hp)).trans ?_
  convert mul_le_mul hw' hlog (Real.log_nonneg (by simp)) (by positivity) using 1
  ring

/-- Two iterations contract log log n outside a bounded range. -/
theorem pair_contraction : ∃ N : ℝ, exp (exp 1) ≤ N ∧ ∀ n : ℕ, N ≤ (n:ℝ) →
    exp (exp 1) ≤ (tau (tau n):ℝ) → Y (tau (tau n)) ≤ (2/3) * Y n := by
  obtain ⟨z₀,hz₀⟩ := eventually_atTop.1
    (isLittleO_log_id_atTop.def (show (0:ℝ) < 1/12 by norm_num))
  let Z := max (max 1 z₀) (12 * log 16)
  have hZ : 1 ≤ Z := le_trans (le_max_left _ _) (le_max_left _ _)
  have hh := Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hZ)
  refine ⟨exp (exp Z), hh, fun n hn hd => ?_⟩
  have hy : Z ≤ Y n := by
    have h := Real.log_le_log (Real.exp_pos _) hn
    rw [Real.log_exp] at h
    simpa [Y] using Real.log_le_log (Real.exp_pos _) h
  have hl := hz₀ (Y n) (le_trans (le_trans (le_max_right 1 z₀) (le_max_left _ _)) hy)
  have hp : 0 < Y n := by linarith
  simp only [Real.norm_eq_abs, id, abs_of_pos hp] at hl
  have h₁ : 1 < (tau (tau n):ℝ) := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le hd
  have hc := Real.log_le_log (Real.log_pos h₁) (log_tau_pair (hh.trans hn))
  rw [Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hc
  change log (log (tau (tau n))) ≤ _
  linarith [le_abs_self (log (Y n)), show 12 * log 16 ≤ Z from le_max_right _ _]

lemma K_le_self (n : ℕ) : K n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : 2 < n
    · rw [K_step h]
      have := ih (tau n) (tau_lt h)
      have := tau_lt h
      omega
    rw [K_small h]; omega

/-- A worst-case bound at the original argument. -/
theorem worst_K : ∃ A : ℝ, 2 ≤ A ∧ ∀ n : ℕ, exp (exp 1) ≤ (n:ℝ) →
    (K n:ℝ) ≤ A + 8 * log (Y n) := by
  obtain ⟨N,hN,h⟩ := pair_contraction
  refine ⟨N + 2, by linarith [Real.exp_pos (exp 1)], fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hl := Real.log_nonneg (big_Y hn)
    rcases le_total (n:ℝ) N with hn'|hn'
    · linarith [show (K n:ℝ) ≤ n by exact_mod_cast K_le_self n]
    have ht : (K n:ℝ) ≤ 2 + K (tau (tau n)) := by exact_mod_cast K_le_two_steps n
    rcases le_total (tau (tau n):ℝ) (exp (exp 1)) with hd|hd
    · linarith [show (K (tau (tau n)):ℝ) ≤ tau (tau n) by
        exact_mod_cast K_le_self (tau (tau n))]
    have hg : 2 < n := by
      have : 2 < (n:ℝ) := by linarith [Real.add_one_le_exp (exp 1), Real.add_one_le_exp 1]
      exact_mod_cast this
    have hm : tau (tau n) < n := lt_of_le_of_lt (Nat.card_divisors_le_self _) (tau_lt hg)
    have hx := Real.log_le_log (by linarith [big_Y hd] : 0 < Y (tau (tau n))) (h n hn' hd)
    rw [Real.log_mul (by norm_num) (by linarith [big_Y hn])] at hx
    linarith [ih _ hm hd, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2/3)]

lemma Y_of_mul {b x n : ℝ} (hx : exp (exp 1) ≤ x) (hb : 1 ≤ b)
    (hn : exp (exp 1) ≤ n) (hu : n ≤ b*(2*x)) :
    log (Y n) ≤ 5 + log b + log (Y x) := by
  have h₀ : 0 < b := by linarith
  have h₁ : 1 < n := (Real.one_lt_exp_iff.mpr (Real.exp_pos 1)).trans_le hn
  have hx₀ : 0 < x := (Real.exp_pos _).trans_le hx
  have hx₁ : 1 ≤ log x := by
    have t := Real.log_le_log (Real.exp_pos _) hx
    rw [Real.log_exp] at t
    linarith [Real.add_one_le_exp 1]
  have hlog : log n ≤ 3*b*log x := by
    have h := Real.log_le_log (by linarith) hu
    rw [Real.log_mul h₀.ne' (by positivity), Real.log_mul (by norm_num) hx₀.ne'] at h
    nlinarith [Real.log_le_sub_one_of_pos h₀, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hY : Y n ≤ 5*b*Y x := by
    have h := Real.log_le_log (Real.log_pos h₁) hlog
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) h₀.ne'] at h
    change Y n ≤ log 3 + log b + Y x at h
    nlinarith [Real.log_le_sub_one_of_pos h₀, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      big_Y hx]
  have h := Real.log_le_log (by linarith [big_Y hn]) hY
  rw [Real.log_mul (by positivity) (by linarith [big_Y hx]),
      Real.log_mul (by norm_num) h₀.ne'] at h
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

/-- The uniform multiplier form used at every scale, including v = 0. -/
theorem worst_uniform : ∃ C : ℝ, 2 ≤ C ∧ ∀ X : ℝ, exp (exp 1) ≤ X →
    ∀ B v : ℕ, 1 ≤ B → (v:ℝ) ≤ 2*X → (K (B*v):ℝ) ≤ C * (1 + log (Y X) + log B) := by
  obtain ⟨A,ha,h⟩ := worst_K
  let C := A + 40 + exp (exp 1)
  have hc : 8 ≤ C := by unfold C; linarith [Real.exp_pos (exp 1)]
  refine ⟨C, by linarith, fun X hx B v hb hv => ?_⟩
  have hl := add_nonneg (Real.log_nonneg (big_Y hx)) (Real.log_natCast_nonneg B)
  have h₀ : A + 40 + 8*(log (Y X) + log B) ≤ C * (1 + log (Y X) + log B) := by
    have hh : A + 40 ≤ C := by unfold C; linarith [Real.exp_pos (exp 1)]
    nlinarith
  rcases le_total ((B*v:ℕ):ℝ) (exp (exp 1)) with hn|hn
  · have hm : (K (B*v):ℝ) ≤ ((B*v:ℕ):ℝ) := by exact_mod_cast K_le_self _
    have hh : exp (exp 1) ≤ C := by unfold C; linarith
    nlinarith
  have hu : ((B*v:ℕ):ℝ) ≤ (B:ℝ)*(2*X) := by rw [Nat.cast_mul]; gcongr
  linarith [h (B*v) hn, Y_of_mul hx (by exact_mod_cast hb) hn hu]

end EK
