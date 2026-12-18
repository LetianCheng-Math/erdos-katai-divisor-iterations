import DivisorIterations.Rankin

/-! A squarefree integer is split at the first prime which breaches the
prefix budget. The empty remainder is allowed and goes into band 1. -/
noncomputable section
namespace EK
open Real Finset

lemma prefix_split (S : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ A R : Finset ℕ, A ∪ R = S ∧ Disjoint A R ∧
      (∑ p ∈ A, log p) ≤ t ∧ (∀ p ∈ A, ∀ q ∈ R, p ≤ q) ∧
      ∀ q ∈ R, t < (∑ p ∈ A, log p) + log q := by
  induction S using Finset.induction_on_min generalizing t with
  | empty => exact ⟨∅,∅,by simp [ht]⟩
  | @insert p S hp ih =>
    have hn : p ∉ S := fun h => lt_irrefl _ (hp p h)
    rcases le_or_gt (log p) t with h|h
    · obtain ⟨A,R,he,hd,ha,ho,hm⟩ := ih (sub_nonneg.mpr h)
      subst S
      simp only [mem_union,not_or] at hn
      refine ⟨insert p A,R,by simp,disjoint_insert_left.mpr ⟨hn.2,hd⟩,?_,?_,?_⟩
      · rw [sum_insert hn.1]; linarith
      · intro i hi j hj
        rcases mem_insert.mp hi with rfl|h'
        · exact (hp _ (mem_union_right _ hj)).le
        · exact ho i h' j hj
      · intro q hq
        rw [sum_insert hn.1]
        linarith [hm q hq]
    · refine ⟨∅,insert p S,by simp,by simp,by simpa using ht,by simp,?_⟩
      intro q hq
      rw [sum_empty,zero_add]
      rcases mem_insert.mp hq with rfl|h'
      · exact h
      · have h₁ : 1 < (p:ℝ) := by
          by_contra! hh
          have h₂ := Real.log_nonpos (Nat.cast_nonneg p) hh
          linarith
        exact h.trans_le (Real.log_le_log (by linarith) (by exact_mod_cast (hp q h').le))

lemma band_index {L x : ℝ} (hl : 0 < L) (hx : 1/2 ≤ x) (hu : x ≤ 2*L) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ ⌊2*L⌋₊+1 ∧ L ≤ r*x ∧ r*x ≤ 2*L := by
  rcases le_total L x with h|h
  · exact ⟨1,by simp [h,hu]⟩
  have hx' : 0 < x := by linarith
  refine ⟨⌈L/x⌉₊,Nat.ceil_pos.mpr (by positivity),?_,
    (div_le_iff₀ hx').mp (Nat.le_ceil _),?_⟩
  · have h₁ : L/x ≤ 2*L := (div_le_iff₀ hx').mpr (by nlinarith)
    apply (Nat.ceil_le).mpr
    push_cast
    linarith [Nat.lt_floor_add_one (2*L)]
  · have h₁ := (lt_div_iff₀ hx').mp (show (⌈L/x⌉₊:ℝ)-1 < L/x by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ L/x by positivity)])
    linarith

lemma rough_remainder {L : ℝ} {D r : ℕ} (hl : 0 < L) (hd : 0 < D) (hr : 1 ≤ r)
    {R : Finset ℕ} (hp : ∀ p ∈ R, Nat.Prime p) (hh : ∀ p ∈ R, L ≤ r * log p) :
    Rough D (cutoff L r) (D * ∏ p ∈ R, p) := by
  refine ⟨dvd_mul_right _ _,fun d h hdv => ?_⟩
  by_contra hne
  obtain ⟨p,hp',hpd⟩ := Nat.exists_prime_and_dvd hne
  have hm := dvd_trans hpd (Nat.dvd_of_mul_dvd_mul_left hd hdv)
  have hs : p ∈ R := by
    rw [← Nat.primeFactors_prod hp]
    exact Nat.mem_primeFactors.mpr ⟨hp',hm,(prod_pos fun p h => (hp p h).pos).ne'⟩
  have hx : (p:ℝ) ≤ exp (L/(64*r)) := le_trans (Nat.cast_le.mpr
    ((Nat.le_of_dvd (mem_Ioc.mp h).1 hpd).trans (mem_Ioc.mp h).2))
    (Nat.floor_le (Real.exp_pos _).le)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hlog := (le_div_iff₀ (show (0:ℝ)<64*r by positivity)).mp
    ((Real.log_le_iff_le_exp (by exact_mod_cast hp'.pos)).mpr hx)
  linarith [hh p hs]


theorem assign_prefix {X : ℝ} (hx : 2 ≤ X) {D u : ℕ} (hd : 0 < D)
    (hu : Squarefree u) (hu' : (u:ℝ) ≤ 2*X) :
    ∃ r ∈ Ioc 0 (⌊2*log X⌋₊+1), ∃ i ∈ range (2*r+1), ∃ j : ℕ,
      u.primeFactors.card = j+i ∧ ∃ A ∈ prefixes (log X) r j,
        Rough (D * ∏ p ∈ A, p) (cutoff (log X) r) (D*u) := by
  let L := log X
  have hl : 0 < L := Real.log_pos (by linarith)
  obtain ⟨A,R,he,hdj,ha,ho,hm⟩ := prefix_split u.primeFactors (show 0 ≤ L/8 by positivity)
  have hpA : ∀ p ∈ A, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors
    (he ▸ mem_union_left R hp)
  have hpR : ∀ p ∈ R, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors
    (he ▸ mem_union_right A hp)
  have hsum : (∑ p ∈ A, log p) + (∑ p ∈ R, log p) ≤ 2*L := by
    rw [← sum_union hdj,he]
    apply le_trans (log_prime_factors (Nat.pos_of_ne_zero hu.ne_zero))
    have h := Real.log_le_log (show (0:ℝ) < u by exact_mod_cast Nat.pos_of_ne_zero hu.ne_zero)
      (show (u:ℝ) ≤ X^2 by nlinarith)
    rwa [Real.log_pow,Nat.cast_ofNat] at h
  have hA := sum_nonneg (s:=A) (fun p _ => Real.log_natCast_nonneg p)
  have hc : ∃ r : ℕ, 1 ≤ r ∧ r ≤ ⌊2*L⌋₊+1 ∧
      (∀ p ∈ A, r * log p ≤ 2*L) ∧ (∀ q ∈ R, L ≤ r * log q) ∧
      (r:ℝ)/32-1 ≤ r * (∑ p ∈ A, log p)/(4*L) := by
    rcases R.eq_empty_or_nonempty with hh|hh
    · subst R
      simp only [sum_empty,add_zero] at hsum
      refine ⟨1,le_rfl,by omega,?_,by simp,?_⟩
      · intro p hp
        rw [Nat.cast_one,one_mul]
        exact le_trans (single_le_sum (f:=fun p : ℕ => log p)
          (fun i _ => Real.log_natCast_nonneg i) hp) hsum
      · rw [Nat.cast_one,one_mul]
        exact le_trans (by norm_num : (1:ℝ)/32-1 ≤ 0) (div_nonneg hA (by positivity))
    let q := R.min' hh
    have hq : q ∈ R := min'_mem R hh
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast (hpR q hq).two_le
    have hq₂ := half_log_two.trans (Real.log_le_log (by norm_num) hq')
    have hq₃ : log q ≤ 2*L := le_trans (single_le_sum (f:=fun p : ℕ => log p)
      (fun i _ => Real.log_natCast_nonneg i) hq) (by linarith)
    obtain ⟨r,hr,hb,h₁,h₂⟩ := band_index hl hq₂ hq₃
    refine ⟨r,hr,hb,?_,?_,?_⟩
    · intro p hp
      have h : log p ≤ log q := Real.log_le_log (by exact_mod_cast (hpA p hp).pos)
        (by exact_mod_cast ho p hp q hq)
      exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)).trans h₂
    · intro p hp
      have h : log q ≤ log p := Real.log_le_log (by linarith)
        (by exact_mod_cast min'_le R p hp)
      exact h₁.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r))
    · apply (le_div_iff₀ (by positivity)).mpr
      linarith [mul_le_mul_of_nonneg_left (hm q hq).le (Nat.cast_nonneg (α:=ℝ) r)]
  obtain ⟨r,hr,hb,h₁,h₂,h₃⟩ := hc
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hi : R.card ≤ 2*r := by
    have h := sum_le_sum h₂
    rw [← mul_sum,sum_const,nsmul_eq_mul] at h
    have hi' : (R.card:ℝ) ≤ 2*r := by
      apply le_of_mul_le_mul_right _ hl
      nlinarith [mul_le_mul_of_nonneg_left (show ∑ q ∈ R, log q ≤ 2*L by linarith) hr'.le]
    exact_mod_cast hi'
  refine ⟨r,mem_Ioc.mpr ⟨hr,hb⟩,R.card,mem_range.mpr (by omega),A.card,
    by rw [← he,card_union_of_disjoint hdj],A,?_,?_⟩
  · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,rfl⟩,?_⟩
    · intro p hp
      exact mem_pool.mpr ⟨hpA p hp,(Real.log_le_iff_le_exp
        (by exact_mod_cast (hpA p hp).pos)).mp ((le_div_iff₀ hr').mpr (by linarith [h₁ p hp]))⟩
    · rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hpA p hp).ne_zero)]
      exact ⟨ha,h₃⟩
  · have hv : (∏ p ∈ A, p) * (∏ p ∈ R, p) = u := by
      rw [← prod_union hdj,he,Nat.prod_primeFactors_of_squarefree hu]
    have hd' := Nat.mul_pos hd (prod_pos fun p h => (hpA p h).pos)
    have ht := rough_remainder hl hd' hr hpR h₂
    rwa [mul_assoc D, hv] at ht

end EK
