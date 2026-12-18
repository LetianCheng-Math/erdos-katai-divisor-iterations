import DivisorIterations.Iteration

/-! The exact limiting statement and the interval moments, conditional on Estimates. -/
noncomputable section
namespace EK
open Finset Real Filter Topology

def width (k : ℝ) := 1 + Y (k+10)

theorem tendsto_width : Tendsto (fun k : ℝ => width k / k) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 3 / x + log x / x) atTop (𝓝 0) := by
    have h' : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero
    simpa using ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop tendsto_id).add h'
  have h0 : ∀ᶠ k : ℝ in atTop, 0 ≤ width k / k := by
    filter_upwards [eventually_ge_atTop (exp (exp 1))] with k hk
    have h1 := big_Y (show exp (exp 1) ≤ k + 10 by linarith)
    have h2 : 0 < k := lt_of_lt_of_le (exp_pos _) hk
    unfold width
    exact div_nonneg (by linarith) h2.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h h0 ?_
  filter_upwards [eventually_ge_atTop (10:ℝ)] with k hk
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hq := log_le_log (show (0:ℝ) < k+10 by linarith) (show k+10 ≤ 2*k by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at hq
  unfold width Y
  linarith [log_le_self (log_nonneg (show (1:ℝ) ≤ k+10 by linarith)), log_le_self (by norm_num : (0:ℝ) ≤ 2)]

lemma radius_bound {C k : ℝ} (hc : 2 ≤ C) (hk : exp (exp 1) ≤ k) (hg : 10 ≤ k) :
    radius C (k^2) ≤ (12+5*C) * width k := by
  have h1 : exp 1 ≤ k := by linarith [add_one_le_exp (exp 1)]
  have h2 : exp 1 ≤ k^2 := by nlinarith
  have h3 : 1 < k^2 := by nlinarith
  have h4 : 1 < 6*k^2 := by linarith
  have h5 : 6*k^2 ≤ (k+10)^4 := by
    nlinarith [show 0 ≤ k^3 by positivity,show 0 ≤ k^4 by positivity]
  have hv : 1 ≤ Y (k+10) := big_Y (by linarith)
  have h6 := Y_mono h4 h5
  have hy : Y ((k+10)^4) = log 4 + Y (k+10) := by
    unfold Y
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (Real.log_pos (by linarith)))]
    norm_num
  have h7 := Y_mono h3 (show k^2 ≤ 6*k^2 by linarith)
  have ha := cast_L_le_Y h2
  have hb : 1 ≤ exp (k^2) := by linarith [Real.add_one_le_exp (k^2)]
  rw [radius, L_log hb, Real.log_exp, Nat.cast_add, Nat.cast_one]
  unfold width
  rw [hy] at h6
  have he := log_le_self (by norm_num : (0:ℝ) ≤ 4)
  have h8 : C*(1+Y (6*k^2)) ≤ C*(5 + Y (k+10)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [show log (Y (exp (6*k^2))) = Y (6*k^2) by simp [Y]]
  nlinarith

lemma tendsto_k : Tendsto (fun x : ℝ => (L x:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_L

lemma room : ∀ᶠ x : ℝ in atTop, exp ((L x:ℝ)^2) < x := by
  have ht : Tendsto Y atTop atTop := tendsto_log_atTop.comp tendsto_log_atTop
  have he := (isLittleO_rpow_exp_pos_mul_atTop 2 (show (0:ℝ) < 1 by norm_num)).def
    (show (0:ℝ) < 1/8 by norm_num)
  filter_upwards [ht.eventually he, ht.eventually (eventually_ge_atTop (3:ℝ)),
    eventually_ge_atTop (exp 1)] with x hx hy hz
  have hp : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hz
  have hp' := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (show (0:ℝ) < 1 by norm_num)) hz
  have hl : 0 < log x := Real.log_pos hp'
  rw [← Real.lt_log_iff_exp_lt hp]
  have hf : 0 ≤ Y x := by linarith
  simp only [one_mul, Real.norm_eq_abs, Real.abs_exp, Real.rpow_two,
    abs_of_nonneg (sq_nonneg (Y x))] at hx
  rw [show exp (Y x) = log x from Real.exp_log hl] at hx
  have hL : (L x:ℝ) ≤ 2 * Y x := by linarith [cast_L_le_Y hz]
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
  nlinarith

theorem excess_estimate {C X₀ p : ℝ} (e : Estimates C X₀) (hp : 0 < p) :
    ∀ᶠ x : ℝ in atTop, ∀ I, Window x I →
      ∑ n ∈ I, excess C ((L x:ℝ)^2) p x n ≤ (I.card:ℝ)*exp (-((L x:ℝ)^2)/24) := by
  have ht : Tendsto (fun x : ℝ => (L x:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_k
  filter_upwards [room, ht.eventually (absorb_eventually (p:=p) e.c),
    ht.eventually (eventually_ge_atTop X₀), ht.eventually (eventually_ge_atTop (exp 1)),
    tendsto_k.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_k.eventually (eventually_ge_atTop (24 * log (C+1)))] with x hx ha ho hu hk hl
  intro I hI
  have hc := e.c
  have hc' : 0 < C+1 := by linarith
  have he := iterate_excess e hu ho hp ha x hx (by nlinarith) 1 le_rfl I hI
  simp only [Nat.cast_one, one_mul] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [cost, ← Real.exp_log hc', ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (L x))]

lemma moment_split {a r p : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hp : 0 ≤ p) :
    a^p ≤ (2:ℝ)^p * (r^p + (max (a-r) 0)^p) := by
  have hpos : 0 ≤ max (a-r) 0 := le_max_right _ _
  rcases le_total a (2*r) with h|h
  · refine (Real.rpow_le_rpow ha h hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hr]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hpos _)) (by positivity)
  · have he : a ≤ 2 * max (a-r) 0 := by linarith [le_max_left (a-r) 0]
    refine (Real.rpow_le_rpow ha he hp).trans ?_
    rw [Real.mul_rpow (by norm_num) hpos]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hr _)) (by positivity)

/-- Equation (1), for an arbitrary fixed positive real exponent. -/
theorem interval_moments {C X₀ p : ℝ} (e : Estimates C X₀) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℝ in atTop, ∀ I, Window x I →
      ∑ n ∈ I, |(K n:ℝ) - L x|^p ≤ I.card * A * (width (L x))^p := by
  have hc := e.c
  have hcc : 0 < C := by linarith
  refine ⟨(2:ℝ)^p * ((12+5*C)^p + 1), by positivity, ?_⟩
  filter_upwards [excess_estimate e hp,
    tendsto_k.eventually (eventually_ge_atTop (exp (exp 1))),
    tendsto_k.eventually (eventually_ge_atTop (10:ℝ))] with x he hk hg
  intro I hi
  let u := (L x:ℝ)^2
  have hu : exp 1 ≤ u := by unfold u; nlinarith [add_one_le_exp (exp 1)]
  have hr := radius_nonneg e.c hu
  have hd : 1 ≤ width ↑(L x) := by
    unfold width
    linarith [big_Y (show exp (exp 1) ≤ (L x:ℝ)+10 by linarith)]
  have hr' : radius C u ^ p ≤ (12+5*C)^p * width (L x)^p := by
    rw [← Real.mul_rpow (by positivity) (by linarith : 0 ≤ width (L x))]
    exact Real.rpow_le_rpow hr (radius_bound e.c hk hg) hp.le
  have he' : (∑ n ∈ I, excess C u p x n) ≤ I.card * (width (L x))^p :=
    (he I hi).trans (mul_le_mul_of_nonneg_left
      ((Real.exp_le_one_iff.mpr (by nlinarith)).trans (Real.one_le_rpow hd hp.le)) (by positivity))
  calc
    _ ≤ ∑ n ∈ I, (2:ℝ)^p * (radius C u ^ p + excess C u p x n) :=
      sum_le_sum fun n _ => moment_split (abs_nonneg _) hr hp.le
    _ = (2:ℝ)^p * (I.card * radius C u ^ p + ∑ n ∈ I, excess C u p x n) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ (2:ℝ)^p * ((I.card:ℝ) * ((12+5*C)^p * width (L x)^p) + I.card * (width (L x))^p) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hr' (by positivity)) he') (by positivity)
    _ = _ := by ring

def total (n : ℕ) : ℝ := ∑ j ∈ Ioc 0 n, (K j:ℝ)

lemma initial_window {n : ℕ} (hn : 1 ≤ n) : Window (n:ℝ) (Ioc 0 n) := by
  refine ⟨⟨0,n,by simp⟩,?_,?_⟩
  · intro v hv
    have hv' : (v:ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hv).2
    linarith
  · rw [Nat.card_Ioc, Nat.sub_zero]
    apply Real.sqrt_le_iff.mpr
    have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity,by nlinarith⟩

theorem mean_error {C X₀ : ℝ} (e : Estimates C X₀) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    |total n - (n:ℝ) * L n| ≤ (n:ℝ) * A * width (L n) := by
  obtain ⟨A,hA,h⟩ := interval_moments e (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨A,hA,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with n hh hn
  have hh' := hh _ (initial_window hn)
  simp only [Real.rpow_one, Nat.card_Ioc, Nat.sub_zero] at hh'
  have hs := abs_sum_le_sum_abs (fun j => (K j:ℝ) - L n) (Ioc 0 n)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at hs
  exact hs.trans hh'

/-- Erdős and Kátai's 1969 mean stopping-time conjecture. -/
def MeanConjecture : Prop :=
  Tendsto (fun n : ℕ => total n / ((n:ℝ) * L n)) atTop (𝓝 1)

theorem mean_conjecture_of_estimates {C X₀ : ℝ} (e : Estimates C X₀) : MeanConjecture := by
  obtain ⟨A,hA,h⟩ := mean_error e
  have ht : Tendsto (fun n : ℕ => (L n:ℝ)) atTop atTop :=
    tendsto_k.comp tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => A * (width (L n) / (L n:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_width.comp ht).const_mul A
  rw [MeanConjecture, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h, ht.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with n he hL hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hden : 0 < (n:ℝ)*L n := mul_pos hn' hL
  rw [Real.norm_eq_abs, div_sub_one hden.ne', abs_div, abs_of_pos hden]
  refine (div_le_div_of_nonneg_right he hden.le).trans ?_
  exact le_of_eq (by field_simp)

end EK
