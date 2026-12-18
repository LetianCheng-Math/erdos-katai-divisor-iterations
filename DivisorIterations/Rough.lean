import DivisorIterations.Sieve

/-! Selberg's square on a window, allowing an arbitrary prescribed factor D. -/
noncomputable section
namespace EK
open Finset Real

def Consecutive (I : Finset ℕ) := ∃ a H : ℕ, I = Ioc a (a+H)

lemma initial_multiples (N m : ℕ) :
    ((Ioc 0 N).filter fun i => m ∣ i).card = N/m := by
  rw [← Nat.card_multiples]
  symm
  apply card_bij (fun i _ => i+1)
  · intro i h
    rw [mem_filter,mem_range] at h
    rw [mem_filter,mem_Ioc]; omega
  · intro a _ b _; omega
  · intro b h
    rw [mem_filter,mem_Ioc] at h
    exact ⟨b-1,by rw [mem_filter,mem_range, Nat.sub_add_cancel h.1.1]; exact ⟨by omega,h.2⟩, by omega⟩

lemma error_multiples {I : Finset ℕ} (hI : Consecutive I) {m : ℕ} (hm : 0 < m) :
    |((I.filter fun i => m ∣ i).card:ℝ) - I.card / (m:ℝ)| ≤ 1 := by
  obtain ⟨a,H,rfl⟩ := hI
  have hd : Disjoint (Ioc 0 a) (Ioc a (a+H)) := Ioc_disjoint_Ioc.mpr (by omega)
  have he : a/m + ((Ioc a (a+H)).filter fun i => m ∣ i).card = (a+H)/m := by
    rw [← initial_multiples,← initial_multiples,← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a)
      (Nat.le_add_right a H),filter_union, card_union_of_disjoint
      (Disjoint.mono (filter_subset _ _) (filter_subset _ _) hd)]
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left]
  have ht := Nat.lt_div_mul_add (a:=a+H) hm
  rw [← he,add_mul] at ht
  have hh : H ≤ ((Ioc a (a+H)).filter fun i => m ∣ i).card * m + m := by
    have h' := Nat.mul_div_le a m
    rw [mul_comm m] at h'
    omega
  have hh' : ((Ioc a (a+H)).filter fun i => m ∣ i).card * m ≤ H + m := by
    have h' := Nat.mul_div_le (a+H) m
    rw [mul_comm m, ← he, add_mul] at h'
    have := Nat.lt_div_mul_add (a:=a) hm
    omega
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,sub_neg_eq_add,div_le_iff₀ (by positivity),
        add_mul,one_mul]
    exact_mod_cast hh
  · rw [sub_le_iff_le_add,add_comm (1:ℝ),← sub_le_iff_le_add,le_div_iff₀ (by positivity),
        sub_mul,one_mul,sub_le_iff_le_add]
    exact_mod_cast hh'

def Rough (D z v : ℕ) : Prop :=
  D ∣ v ∧ ∀ d ∈ Ioc 0 z, D*d ∣ v → d = 1

instance (D z v : ℕ) : Decidable (Rough D z v) := Classical.propDecidable _

lemma sieve_pair {I : Finset ℕ} (hI : Consecutive I)
    {z D d e : ℕ} (hz : 1 ≤ z) (hD : 0 < D) (hd : d ∈ Ioc 0 z) (he : e ∈ Ioc 0 z) :
    (∑ v ∈ I, (if D*d ∣ v then sieveWeight z d else 0) *
      (if D*e ∣ v then sieveWeight z e else 0)) ≤
      I.card / (D:ℝ) * (sieveWeight z d * sieveWeight z e / (d.lcm e:ℝ)) + (z:ℝ)^2 := by
  let m := D * d.lcm e
  have hm : 0 < m := Nat.mul_pos hD (Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp he).1)
  let W := sieveWeight z d * sieveWeight z e
  have hw : |W| ≤ (z:ℝ)^2 := by
    unfold W
    rw [abs_mul,sq]
    exact mul_le_mul ((sieveWeight_bound hz d).trans (Nat.cast_le.mpr (mem_Ioc.mp hd).2))
      ((sieveWeight_bound hz e).trans (Nat.cast_le.mpr (mem_Ioc.mp he).2))
      (abs_nonneg _) (by positivity)
  have hu := mul_le_mul (error_multiples hI hm) hw (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at hu
  trans ((I.filter fun i => m ∣ i).card:ℝ)*W
  · apply le_of_eq
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    apply sum_congr rfl
    intro v _
    have ht : m ∣ v ↔ D*d ∣ v ∧ D*e ∣ v := by
      by_cases h : D ∣ v
      · unfold m
        rw [← Nat.dvd_div_iff_mul_dvd h,← Nat.dvd_div_iff_mul_dvd h,
          ← Nat.dvd_div_iff_mul_dvd h,Nat.lcm_dvd_iff]
      · exact iff_of_false (fun hi => h (dvd_of_mul_right_dvd hi))
          (fun hi => h (dvd_of_mul_right_dvd hi.1))
    by_cases h : D*d ∣ v <;> by_cases k : D*e ∣ v <;> simp [ht,h,k,W]
  · have ht := (abs_le.mp hu).2
    rw [sub_mul] at ht
    have hh : (I.card:ℝ)/m * W =
        I.card / (D:ℝ) * (sieveWeight z d * sieveWeight z e / (d.lcm e:ℝ)) := by
      unfold m W
      rw [Nat.cast_mul]
      ring
    linarith


theorem rough_bound {I : Finset ℕ} (hI : Consecutive I)
    {z D : ℕ} (hz : 1 ≤ z) (hD : 0 < D) :
    ((I.filter (Rough D z)).card:ℝ) ≤ (I.card/(D:ℝ))*(1/sieveG z)+(z:ℝ)^4 := by
  let S := Ioc 0 z
  let f := fun v d : ℕ => if D*d ∣ v then sieveWeight z d else 0
  have hh : ∀ v ∈ I.filter (Rough D z), (∑ d ∈ S, f v d) = 1 := by
    intro v hv
    obtain ⟨ha,hb⟩ := (mem_filter.mp hv).2
    rw [sum_eq_single_of_mem 1 (show 1 ∈ S from mem_Ioc.mpr ⟨Nat.zero_lt_one,hz⟩)]
    · simp [f,ha,sieveWeight_one hz]
    · intro d hd h
      exact ite_eq_right fun t => h (hb d hd t)
  calc
    _ = ∑ _v ∈ I.filter (Rough D z), (1:ℝ) := by simp
    _ ≤ ∑ v ∈ I, (∑ d ∈ S, f v d)^2 := by
      apply le_trans (b:=∑ v ∈ I.filter (Rough D z), (∑ d ∈ S, f v d)^2)
      · exact sum_le_sum fun v hv => by rw [hh v hv,one_pow]
      · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ v ∈ I, f v d * f v e := by
      simp only [sq,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, (I.card/(D:ℝ) *
        (sieveWeight z d * sieveWeight z e / (d.lcm e:ℝ)) + (z:ℝ)^2) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => sieve_pair hI hz hD hd he
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum, sum_const,nsmul_eq_mul,S,Nat.card_Ioc,Nat.sub_zero]
      rw [sieve_main_term hz]
      ring

end EK
