import DivisorIterations.Multiplier

/-! Sum over the overlap divisors and over the roots of square divisors. -/
noncomputable section
namespace EK
open Real Finset

def rootWeight (a : ℕ) := 1/(a:ℝ)^((3:ℝ)/2)
def rootC := 1 + ∑' a : ℕ, rootWeight a
def multC := transferC * exp (2*smallPrimesCost)

lemma rootWeight_nonneg (a : ℕ) : 0 ≤ rootWeight a := by unfold rootWeight; positivity
lemma rootC_pos : 0 < rootC :=
  add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg rootWeight_nonneg)
lemma multC_pos : 0 < multC := mul_pos transferC_pos (Real.exp_pos _)

lemma roots_le (S : Finset ℕ) : ∑ a ∈ S, rootWeight a ≤ rootC := by
  have h : Summable rootWeight := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  exact le_trans (h.sum_le_tsum S (fun a _ => rootWeight_nonneg a))
    (le_add_of_nonneg_left zero_le_one)

lemma root_main {B a : ℕ} (hB : 0 < B) (ha : 0 < a) :
    let N := B*a^2
    (tau N:ℝ) * exp (smallPrimesCost+log N/8) / (a:ℝ)^2 ≤
      exp (2*smallPrimesCost)*B*rootWeight a := by
  intro N
  have hn : 0 < N := Nat.mul_pos hB (pow_pos ha _)
  have he : log N = log B + 2*log a := by
    unfold N
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  have h₁ : (a:ℝ)^2 = exp (2*log a) := by
    have h := Real.exp_log (show (0:ℝ) < (a:ℝ)^2 by positivity)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    exact h.symm
  have h₂ : exp (2*smallPrimesCost)*B*rootWeight a =
      exp (2*smallPrimesCost + log B - log a*(3/2)) := by
    rw [Real.exp_sub,Real.exp_add,Real.exp_log (by positivity),rootWeight,
      Real.rpow_def_of_pos (by positivity),mul_one_div]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (divisor_bound hn) (by positivity)) (by positivity)) ?_
  rw [h₁,h₂,← Real.exp_add,← Real.exp_sub,Real.exp_le_exp]
  linarith [Real.log_natCast_nonneg B, Real.log_natCast_nonneg a]

lemma root_error {Z : ℝ} {B a : ℕ} (hB : 0 < B) (hb : (B:ℝ) ≤ Z)
    (ha : 0 < a) (ha' : (a:ℝ) ≤ Z) :
    (tau (B*a^2):ℝ) / (a:ℝ)^2 / Z ≤
      exp (2*smallPrimesCost)*exp (-log Z/3)*rootWeight a := by
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) ha'
  have hl : log (B*a^2:ℕ) ≤ 3 * log Z := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    linarith [Real.log_le_log (by positivity) hb,Real.log_le_log (by positivity) ha']
  have h₁ : (a:ℝ)^2 = exp (2*log a) := by
    have h := Real.exp_log (show (0:ℝ) < (a:ℝ)^2 by positivity)
    rw [Real.log_pow,Nat.cast_ofNat] at h
    exact h.symm
  have h₂ : exp (2*smallPrimesCost)*exp (-log Z/3)*rootWeight a =
      exp (2*smallPrimesCost + -log Z/3 - log a*(3/2)) := by
    rw [Real.exp_sub,Real.exp_add,rootWeight,Real.rpow_def_of_pos (by positivity),mul_one_div]
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (divisor_bound (Nat.mul_pos hB (pow_pos ha 2))) (by positivity)) hz.le) ?_
  rw [h₁,h₂,← Real.exp_sub,div_le_iff₀ hz]
  conv_rhs => arg 2; rw [← Real.exp_log hz]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [smallPrimesCost_nonneg,Real.log_natCast_nonneg a,Real.log_le_log (by positivity) ha']

def rootPart (I : Finset ℕ) (B a : ℕ) :=
  (B*a^2).divisors.biUnion (part I B a)

theorem root_pass {X : ℝ} (hx : LargeScale X) {I : Finset ℕ} (hI : Window X I)
    {B a : ℕ} (hB : 0 < B) (hb : (B:ℝ) ≤ Y X) (ha : 0 < a) (ha' : (a:ℝ) ≤ Y X) :
    Pass B (Y X) (rootPart I B a)
      (multC*I.card*B*rootWeight a)
      (multC*I.card*exp (-log (Y X)/3)*rootWeight a) := by
  let N := B*a^2
  have hp := transferC_pos
  apply (Pass.gather N.divisors (part I B a)
    (fun _ => transferC*I.card*exp (smallPrimesCost+log N/8)/(a:ℝ)^2)
    (fun _ => transferC*I.card/(a:ℝ)^2/Y X) (fun _ ht => part_bound hx hI hB hb ha ha' ht)).mono
  · rw [sum_const,nsmul_eq_mul]
    have h' := mul_le_mul_of_nonneg_left (root_main hB ha)
      (show 0 ≤ transferC*I.card by positivity)
    unfold N multC
    unfold tau at h'
    convert h' using 1 <;> ring
  · rw [sum_const,nsmul_eq_mul]
    have h' := mul_le_mul_of_nonneg_left (root_error hB hb ha ha')
      (show 0 ≤ transferC*I.card by positivity)
    unfold N multC
    unfold tau at h'
    convert h' using 1 <;> ring

def smallRoots (X : ℝ) (I : Finset ℕ) (B : ℕ) :=
  (Ioc 0 ⌊Y X⌋₊).biUnion (rootPart I B)

theorem small_pass {X : ℝ} (hx : LargeScale X) {I : Finset ℕ} (hI : Window X I)
    {B : ℕ} (hB : 0 < B) (hb : (B:ℝ) ≤ Y X) :
    Pass B (Y X) (smallRoots X I B)
      (multC*I.card*B*rootC)
      (multC*I.card*exp (-log (Y X)/3)*rootC) := by
  let S := Ioc 0 ⌊Y X⌋₊
  have hp := multC_pos
  apply (Pass.gather S (rootPart I B)
    (fun a => multC*I.card*B*rootWeight a)
    (fun a => multC*I.card*exp (-log (Y X)/3)*rootWeight a)
    (fun _ h => root_pass hx hI hB hb (mem_Ioc.mp h).1
      ((Nat.le_floor_iff hx.pos.le).mp (mem_Ioc.mp h).2))).mono
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (roots_le S) (by positivity)
  · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (roots_le S) (by positivity)

end EK
