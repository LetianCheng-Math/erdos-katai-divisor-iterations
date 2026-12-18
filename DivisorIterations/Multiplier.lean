import DivisorIterations.Bands
import DivisorIterations.DivisorBound

/-! With v = a² q, q squarefree, absorb the overlap of q with B a².
Only t ∣ B a² must be enumerated. -/
noncomputable section
namespace EK
open Real Finset

def part (I : Finset ℕ) (B a t : ℕ) : Finset ℕ := by
  classical
  exact I.filter fun v => ∃ q : ℕ, Squarefree q ∧ a^2*q = v ∧ q.gcd (B*a^2) = t

lemma part_parameters (I : Finset ℕ) {B a t : ℕ} (hB : 0 < B) (ha : 0 < a) (ht : 0 < t) :
    ∃ M b : ℕ, 1 ≤ M ∧ M ≤ tau (B*a^2*t) ∧ 2^b ≤ B*a^2*t ∧
      ∀ v ∈ part I B a t, ∃ u : ℕ, Squarefree u ∧ a^2*t*u = v ∧
      (2 ≤ u.primeFactors.card → 2 < tau (B*v)) ∧
      tau (tau (B*v)) = M*(u.primeFactors.card+b+1) := by
  classical
  let N := B*a^2
  let Q := tau (N*t)
  let b := Q.factorization 2
  let w := Q / 2^b
  have hn : 0 < N := by unfold N; positivity
  have hq : 0 < Q := tau_pos (by positivity)
  have he : 2^b*w = Q := Nat.ordProj_mul_ordCompl_eq_self Q 2
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro hh; rw [hh,mul_zero] at he; omega)
  refine ⟨tau w,b,tau_pos hw,?_,?_,?_⟩
  · exact (Nat.card_divisors_le_self _).trans (Nat.div_le_self _ _)
  · exact (Nat.le_of_dvd hq ⟨w,he.symm⟩).trans (Nat.card_divisors_le_self (N*t))

  · intro v hv
    unfold part at hv
    obtain ⟨q,hq',rfl,hg⟩ := (mem_filter.mp hv).2
    change q.gcd N = t at hg
    have hd : t ∣ q := hg ▸ Nat.gcd_dvd_left q N
    have hu : t*(q/t) = q := Nat.mul_div_cancel' hd
    have h' := pair_identity hn (show 0 < 1 by decide) hq' (Nat.coprime_one_left _)
    simp only [one_mul,mul_one,hg] at h'
    obtain ⟨_,h₁,h₂⟩ := h'
    change tau (N*q) = 2^((q/t).primeFactors.card+b) * w at h₁
    have hsq : Squarefree (t*(q/t)) := by rwa [hu]
    refine ⟨q/t,hsq.of_mul_right,by rw [mul_assoc,hu],?_,?_⟩
    · intro hh
      rw [← mul_assoc,h₁]
      have hh' : 2^2 ≤ 2^((q/t).primeFactors.card+b) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le (by decide : 2 < 2^2)
        (hh'.trans (Nat.le_mul_of_pos_right _ hw))
    · rw [← mul_assoc B]
      exact h₂

structure LargeScale (X : ℝ) : Prop where
  two : 2 ≤ X
  big : 1024 ≤ Y X
  shift : 12*log (Y X) ≤ Y X/8
  room : 6*log (Y X) ≤ log X/8
  square : exp (2*log (Y X)) < X
  log : 3 ≤ Real.log (Y X)

lemma LargeScale.pos {X : ℝ} (h : LargeScale X) : 0 < Y X := by linarith [h.big]

lemma part_bound {X : ℝ} (hx : LargeScale X) {I : Finset ℕ} (hI : Window X I)
    {B a t : ℕ} (hB : 0 < B) (hb : (B:ℝ) ≤ Y X) (ha : 0 < a) (ha' : (a:ℝ) ≤ Y X)
    (ht : t ∈ (B*a^2).divisors) :
    Pass B (Y X) (part I B a t)
      (transferC*I.card*exp (smallPrimesCost+log (B*a^2:ℕ)/8)/(a:ℝ)^2)
      (transferC*I.card/(a:ℝ)^2/Y X) := by
  classical
  let N := B*a^2
  have hn : 0 < N := by unfold N; positivity
  have h₁ := Nat.pos_of_mem_divisors ht
  have ht' : t ≤ N := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors ht)
  have h₂ : log N ≤ 3*log (Y X) := by
    have h₃ := Real.log_le_log (by positivity) ha'
    have h₄ := Real.log_le_log (by positivity) hb
    unfold N
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    push_cast
    linarith
  have h₃ : log (N*t:ℕ) ≤ 2*log N := by
    have h₄ := Real.log_le_log (by positivity : (0:ℝ) < t) (Nat.cast_le.mpr ht')
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
    linarith
  have hlog : log (N*t:ℕ) ≤ 6*log (Y X) := by linarith
  obtain ⟨M,b,hM,hM',hb',hp⟩ := part_parameters I hB ha h₁
  have hD : ((a^2*t:ℕ):ℝ) ≤ exp (log X/8) := by
    apply le_trans _ ((Real.log_le_iff_le_exp
      (show (0:ℝ) < (↑(N*t:ℕ):ℝ) by positivity)).mp (hlog.trans hx.room))
    exact_mod_cast Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left (a^2) hB)
  have hbb : (b:ℝ) ≤ Y X /8 := by
    have h₄ := Real.log_le_log (show (0:ℝ)<2^b by positivity)
      (show (2:ℝ)^b ≤ (↑(N*t:ℕ):ℝ) by exact_mod_cast hb')
    rw [Real.log_pow] at h₄
    nlinarith [half_log_two,hx.shift,Nat.cast_nonneg (α:=ℝ) b]
  have hMM : (M:ℝ) ≤ exp (smallPrimesCost+log N/8) :=
    (Nat.cast_le.mpr hM').trans ((divisor_bound (Nat.mul_pos hn h₁)).trans
      (Real.exp_le_exp.mpr (by linarith)))
  have hs : part I B a t ⊆ I := by unfold part; exact filter_subset _ _
  apply (fixed_divisor hI hx.two hx.big (by positivity) hD hM hbb hs hp).mono
  all_goals
    have ht₂ : (a:ℝ)^2 ≤ (a:ℝ)^2*t := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast h₁)
    have hpos := transferC_pos
    have hy := hx.pos
    rw [Nat.cast_mul,Nat.cast_pow]
    gcongr

end EK
