import DivisorIterations.Excess

/-! The final scale in Section 5. We use the elementary square-divisor
and first-moment bounds separately from the local sieve estimate. -/
noncomputable section
namespace EK
open Finset Real

lemma window_pos {X : ℝ} {I : Finset ℕ} (hI : Window X I) {v : ℕ} (hv : v ∈ I) :
    0 < v := by
  obtain ⟨a,b,rfl⟩ := hI.1
  exact lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hv).1

/-- Split v as s*r, with r squarefree and prime to s, where s ≤ a³ and a² ∣ v. -/
theorem square_split {v : ℕ} (hv : 0 < v) :
    ∃ a s r : ℕ, 0 < a ∧ a^2 ∣ v ∧ s ≤ a^3 ∧ 0 < s ∧
      s*r = v ∧ Squarefree r ∧ s.Coprime r := by
  obtain ⟨b,a,hb,ha,hv',hs⟩ := Nat.sq_mul_squarefree_of_pos hv
  let t := b.gcd a
  let r := b / t
  have ht : 0 < t := Nat.gcd_pos_of_pos_left a hb
  have he : t*r = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b a)
  have htr : Squarefree (t*r) := he.symm ▸ hs
  have har : a.Coprime r := (Nat.coprime_div_gcd_of_squarefree hs ha.ne').symm
  refine ⟨a,a^2*t,r,ha,⟨b,hv'.symm⟩,?_,by positivity,?_,htr.of_mul_right,?_⟩
  · rw [pow_succ a 2]
    exact Nat.mul_le_mul_left _ (Nat.gcd_le_right b ha)
  · rw [mul_assoc,he,hv']
  · exact (har.pow_left 2).mul_left (Nat.coprime_of_squarefree_mul htr)

/-- Absorb the entire shift using (b+1)d(w) = d(D) ≤ D. -/
lemma pair_upper {s r B : ℕ} (hb : 0 < B) (hs : 0 < s) (hr : Squarefree r)
    (hc : s.Coprime r) :
    tau (tau (B*(s*r))) ≤ B*s*B * ((s*r).primeFactors.card + 1) := by
  let t := r.gcd B
  let w₀ := r / t
  let D := tau (B*s*t)
  let b := D.factorization 2
  let w := D / 2^b
  have ht : 0 < t := Nat.gcd_pos_of_pos_right r hb
  have hd : 0 < D := tau_pos (by positivity)
  have hw : Nat.Coprime 2 w := Nat.coprime_ordCompl Nat.prime_two hd.ne'
  have hτ : tau w * (b+1) = tau D := by
    have he : 2^b*w = D := Nat.ordProj_mul_ordCompl_eq_self D 2
    rw [← he, tau_mul (hw.pow_left _), tau_pp Nat.prime_two, mul_comm]
  have hv : 0 < s*r := Nat.mul_pos hs (Nat.pos_of_ne_zero hr.ne_zero)
  have hsub : w₀ ∣ s*r :=
    dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left r B)) s
  have hu := card_le_card (Nat.primeFactors_mono hsub hv.ne')
  have h₁ : tau D ≤ B*s*B :=
    le_trans (Nat.card_divisors_le_self D) (le_trans (Nat.card_divisors_le_self _)
      (Nat.mul_le_mul_left _ (Nat.gcd_le_right r hb)))
  rw [(pair_identity hb hs hr hc).2.2]
  change tau w * (w₀.primeFactors.card + b + 1) ≤ _
  calc
    _ ≤ tau w * ((b+1)*((s*r).primeFactors.card + 1)) := by
      apply Nat.mul_le_mul_left
      nlinarith
    _ ≤ _ := by rw [← mul_assoc,hτ]; exact Nat.mul_le_mul_right _ h₁

def LargeSquare (u : ℝ) (v : ℕ) : Prop :=
  ∃ a : ℕ, a^2 ∣ v ∧ exp (u/3) < a

instance (u : ℝ) (v : ℕ) : Decidable (LargeSquare u v) := Classical.propDecidable _

theorem terminal_point {u : ℝ} {B v : ℕ} (hu : 1 ≤ u) (hb : 0 < B) (hB : (B:ℝ) ≤ exp u)
    (hv : 0 < v) (ha : ¬ LargeSquare u v) (hw : (v.primeFactors.card:ℝ) ≤ exp (2*u)) :
    (tau (tau (B*v)):ℝ) ≤ exp (6*u) := by
  obtain ⟨a,s,r,_,hd,hs,hp,he,hr,hc⟩ := square_split hv
  have ha' : (a:ℝ) ≤ exp (u/3) := le_of_not_gt fun h => ha ⟨a,hd,h⟩
  have hs' : (s:ℝ) ≤ exp u := by
    calc
      _ ≤ (a:ℝ)^3 := by exact_mod_cast hs
      _ ≤ exp (u/3) ^ 3 := by gcongr
      _ = exp u := by rw [← Real.exp_nat_mul]; norm_num; ring_nf
  have h := pair_upper hb hp hr hc
  rw [he] at h
  have h' := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at h'
  have hω : (v.primeFactors.card:ℝ) + 1 ≤ exp (3*u) := by
    rw [show 3*u = 2*u+u by ring, Real.exp_add]
    nlinarith [Real.add_one_le_exp u, Real.add_one_le_exp (2*u)]
  refine h'.trans ?_
  calc
    _ ≤ exp u * exp u * exp u * exp (3*u) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

/-- Markov and the union bound. Both inputs here are independent of B. -/
theorem terminal_count {u X A : ℝ} {I : Finset ℕ} (hu : 1 ≤ u) (hA : 0 ≤ A)
    (hI : Window X I)
    (hs : ((I.filter (LargeSquare u)).card:ℝ) ≤ I.card * A * exp (-u/6))
    (hw : ∑ v ∈ I, (v.primeFactors.card:ℝ) ≤ I.card * A * exp u)
    {B : ℕ} (hb : 1 ≤ B) (hB : (B:ℝ) ≤ exp u) :
    ((I.filter (fun v => exp (6*u) < (tau (tau (B*v)):ℝ))).card:ℝ) ≤
      I.card * (2*A) * exp (-u/6) := by
  let T := I.filter (fun v => exp (2*u) < (v.primeFactors.card:ℝ))
  have hT : (T.card:ℝ) * exp (2*u) ≤ I.card * A * exp u := by
    calc
      _ = ∑ _v ∈ T, exp (2*u) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, (v.primeFactors.card:ℝ) :=
        sum_le_sum fun _ h => (mem_filter.mp h).2.le
      _ ≤ ∑ v ∈ I, (v.primeFactors.card:ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := hw
  have hT' : (T.card:ℝ) ≤ I.card * A * exp (-u/6) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (2*u))
    refine hT.trans ?_
    rw [mul_assoc _ (exp _) (exp _), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hsub : I.filter (fun v => exp (6*u) < (tau (tau (B*v)):ℝ)) ⊆
      I.filter (LargeSquare u) ∪ T := by
    intro v hv
    obtain ⟨hi,hh⟩ := mem_filter.mp hv
    rw [mem_union]
    by_cases h : LargeSquare u v
    · exact Or.inl (mem_filter.mpr ⟨hi,h⟩)
    right
    refine mem_filter.mpr ⟨hi,lt_of_not_ge ?_⟩
    intro hw'
    exact hh.not_ge (terminal_point hu hb hB (window_pos hI hi) h hw')
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr
    ((card_le_card hsub).trans (card_union_le _ _)))
  rw [Nat.cast_add]
  linarith

end EK
