import DivisorIterations.Counting

/-! Large square divisors in a window of H ≥ √X integers. The splitting
point H/t is convenient when t = exp(u/6) and H ≥ t³. -/
noncomputable section
namespace EK
open Real Finset

lemma union_estimate {S : Finset ℕ} {f : ℕ → Finset ℕ} {t A : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A)
    (h : ∀ m ∈ S, 0 < m ∧ (m:ℝ) ≤ t) (hc : ∀ m ∈ S, ((f m).card:ℝ) ≤ A) :
    ((S.biUnion f).card:ℝ) ≤ t*A := by
  have hsub : S ⊆ Ioc 0 ⌊t⌋₊ := fun i hi =>
    mem_Ioc.mpr ⟨(h i hi).1, (Nat.le_floor_iff ht).mpr (h i hi).2⟩
  have hh := card_le_card hsub
  rw [Nat.card_Ioc,Nat.sub_zero] at hh
  have hs : (S.card:ℝ) ≤ t := le_trans (Nat.cast_le.mpr hh) (Nat.floor_le ht)
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum hc)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hs hA

lemma small_roots {X t : ℝ} {I : Finset ℕ} (hI : Window X I) (ht : 2 ≤ t) :
    let S := (Ioc 0 ⌊I.card / t⌋₊).filter (fun a : ℕ => t^2 < (a:ℝ))
    ((S.biUnion (fun a => I.filter (fun v => a^2 ∣ v))).card:ℝ) ≤ 2*(I.card/t) := by
  intro S
  have ht' : 0 < t := by linarith
  have hS : (S.card:ℝ) ≤ I.card/t := by
    have hc : S.card ≤ (Ioc 0 ⌊I.card / t⌋₊).card := card_le_card (filter_subset _ _)
    rw [Nat.card_Ioc,Nat.sub_zero] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have h : ∀ a ∈ S, ((I.filter (fun v => a^2 ∣ v)).card:ℝ) ≤
      I.card * ((1:ℝ)/(a:ℝ)^2) + 1 := by
    intro a ha
    have hp := (mem_Ioc.mp (mem_filter.mp ha).1).1
    simpa [div_eq_mul_inv] using count_multiples hI (pow_pos hp 2)
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have hs := mul_le_mul_of_nonneg_left (tail_sq S ht (fun _ h => (mem_filter.mp h).2))
    (Nat.cast_nonneg (α:=ℝ) I.card)
  rw [mul_one_div] at hs
  linarith

def rootFiber (I : Finset ℕ) (t : ℝ) (m : ℕ) : Finset ℕ := by
  classical
  exact I.filter fun v => ∃ a : ℕ, v = a^2*m ∧ I.card/t < (a:ℝ)

lemma fiber_size {X t : ℝ} {I : Finset ℕ} (hI : Window X I)
    (hH : 0 < (I.card:ℝ)) (ht : 0 < t) {m : ℕ} (hm : 0 < m) :
    ((rootFiber I t m).card:ℝ) ≤ t / m + 1 := by
  classical
  unfold rootFiber
  have hm' : 0 < (m:ℝ) := by positivity
  have hD : 0 < I.card / t * (m:ℝ) := by positivity
  have he : (I.card:ℝ) / (I.card / t * (m:ℝ)) = t/m := by field_simp
  rw [← he]
  apply window_spacing hI (filter_subset _ _) hD
  intro x hx y hy hxy
  obtain ⟨a,rfl,ha⟩ := (mem_filter.mp hx).2
  obtain ⟨b,rfl,_⟩ := (mem_filter.mp hy).2
  have hab : a < b := by
    by_contra! h
    exact hxy.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
  have hab' : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
  have ha' : (a:ℝ)^2 + I.card/t ≤ (b:ℝ)^2 := by nlinarith
  push_cast
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ha' hm'.le


theorem large_square_bound {u X : ℝ} {I : Finset ℕ} (hI : Window X I)
    (hu : 6 ≤ u) (hx : exp u < X) :
    ((I.filter (LargeSquare u)).card:ℝ) ≤ I.card * 8 * exp (-u/6) := by
  classical
  let t := exp (u/6)
  let H : ℝ := I.card
  have ht : 2 ≤ t := by unfold t; linarith [Real.add_one_le_exp (u/6)]
  have ht' : 0 < t := by linarith
  have hx' : X ≤ H^2 := (Real.sqrt_le_iff.mp hI.2.2).2
  have he : (t^3)^2 = exp u := by
    unfold t
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
    ring_nf
  have hH : t^3 ≤ H := by nlinarith [show 0 ≤ H from Nat.cast_nonneg _]
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hq : t^2 ≤ H/t := (le_div_iff₀ ht').mpr (by rw [← pow_succ]; exact hH)
  let S := (Ioc 0 ⌊H / t⌋₊).filter (fun a : ℕ => t^2 < (a:ℝ))
  let f := fun a : ℕ => I.filter (fun v => a^2 ∣ v)
  let T := Ioc 0 ⌊t⌋₊
  let U := (Ioc 0 ⌊2*t^2⌋₊).filter (fun m : ℕ => t < (m:ℝ))
  let g := rootFiber I t
  have hT : ((T.biUnion g).card:ℝ) ≤ t*(t+1) := by
    apply union_estimate ht'.le (by linarith)
    · exact fun m h => ⟨(mem_Ioc.mp h).1,
        (Nat.le_floor_iff ht'.le).mp (mem_Ioc.mp h).2⟩
    intro m h
    have hm := (mem_Ioc.mp h).1
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact (fiber_size hI hp ht' hm).trans (by gcongr; exact div_le_self ht'.le hm')
  have hU : ((U.biUnion g).card:ℝ) ≤ 2*t^2*2 := by
    apply union_estimate (by positivity) (by norm_num)
    · exact fun m h => ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,
        (Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp (mem_filter.mp h).1).2⟩
    intro m h
    have hm := (mem_Ioc.mp (mem_filter.mp h).1).1
    have hd : t/(m:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (mem_filter.mp h).2.le
    exact (fiber_size hI hp ht' hm).trans (by linarith)

  have hsub : I.filter (LargeSquare u) ⊆ S.biUnion f ∪ (T.biUnion g ∪ U.biUnion g) := by
    intro v hv
    obtain ⟨hi,a,hd,ha⟩ := mem_filter.mp hv
    have hv' := window_pos hI hi
    have h₁ : t^2 < (a:ℝ) := by
      unfold t
      rw [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*(u/6) = u/3 by push_cast; ring]
      exact ha
    have ha' : 0 < a := by exact_mod_cast (show (0:ℝ) < a by linarith [sq_nonneg t])
    rw [mem_union]
    rcases le_or_gt (a:ℝ) (H/t) with h|h
    · exact Or.inl (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha',
        (Nat.le_floor_iff (by positivity)).mpr h⟩,h₁⟩,mem_filter.mpr ⟨hi,hd⟩⟩)
    obtain ⟨m,rfl⟩ := hd
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hv')
    have hm' : (m:ℝ) ≤ 2*t^2 := by
      have hub := hI.2.1 _ hi
      push_cast at hub
      have h₁' : H^2 ≤ (a:ℝ)^2*t^2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hp.le ((div_lt_iff₀ ht').mp h).le _
      apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ)^2 by positivity)
      linarith
    have hg : a^2*m ∈ g m := mem_filter.mpr ⟨hi,a,rfl,h⟩
    right
    rw [mem_union]
    rcases le_or_gt (m:ℝ) t with hh|hh
    · exact Or.inl (mem_biUnion.mpr ⟨m,mem_Ioc.mpr ⟨hm,(Nat.le_floor_iff ht'.le).mpr hh⟩,hg⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨hm,(Nat.le_floor_iff (by positivity)).mpr hm'⟩,hh⟩,hg⟩)
  have hh := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hs : ((S.biUnion f).card:ℝ) ≤ 2*(H/t) := small_roots hI ht
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr hh)
  rw [Nat.cast_add,Nat.cast_add,neg_div,Real.exp_neg]
  change _ ≤ H * 8 * t⁻¹
  rw [show H * 8 * t⁻¹ = 8*(H/t) by ring]
  nlinarith

end EK
