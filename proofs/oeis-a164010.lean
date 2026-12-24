import OMAStatements.S_oeis_a164010

/-! Mathar's conjecture for the tenth row of A163280.
A divisor between k and the square root would give two factors k+s and k+t.
Their excess product s*t is a positive multiple of k, although s+t ≤ 8. -/

namespace A164010
open Finset OMA.S_oeis_a164010

lemma divisor_bounds {j k : ℕ} (hk : 0 < k) (h : lowerDiv j = k) : k ∣ j ∧ k*k ≤ j := by
  unfold lowerDiv at h
  obtain ⟨d,hd,lo⟩ := (Finset.le_sup_iff (show ⊥ < k from hk)).mp h.ge
  have hi := (Finset.le_sup (f:=id) hd).trans h.le
  obtain rfl : d = k := le_antisymm hi lo
  exact ⟨Nat.dvd_of_mem_divisors (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩

lemma first_multiples (k r : ℕ) (hk : 16 < k) (hr : r ≤ 9) :
    lowerDiv (k * (k + r)) = k := by
  unfold lowerDiv
  apply le_antisymm
  · apply Finset.sup_le
    intro d hd
    obtain ⟨⟨⟨q,hq⟩,_⟩,hsq⟩ := (Finset.mem_filter.mp hd).imp_left Nat.mem_divisors.mp
    change d ≤ k
    by_contra! h
    have hle : d ≤ q := Nat.le_of_mul_le_mul_left (hq ▸ hsq) (by omega)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ q by omega)
    have pos : 0 < s*t := Nat.mul_pos (by omega) (by omega)
    have eq : k*(s+t) + s*t = k*r := by nlinarith [hq]
    have lt : s+t < r := by
      by_contra! no
      have := Nat.mul_le_mul_left k no
      omega
    have step := Nat.mul_le_mul_left k (Nat.succ_le_of_lt lt)
    have square := Nat.pow_le_pow_left (show s+t ≤ 8 by omega) 2
    nlinarith [four_mul_le_sq_add s t]
  · apply Finset.le_sup (f:=id)
    simp only [Finset.mem_filter,Nat.mem_divisors]
    exact ⟨⟨dvd_mul_right _ _,by positivity⟩,Nat.mul_le_mul_left _ (by omega)⟩

end A164010

open Finset OMA.S_oeis_a164010 A164010 in
theorem OMA.solution : type_of% @OMA.S_oeis_a164010.main := by
  intro k hk
  have pos : 0 < k := by omega
  have good (t) (lo : k ≤ t) (hi : t ≤ k+9) : lowerDiv (k*t) = k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact first_multiples k r hk (by omega)
  have hits : (range (k*(k+9))).filter (fun j => lowerDiv j=k) = (Ico k (k+9)).image (k*·) := by
    ext j
    simp only [mem_filter,mem_range,mem_image,mem_Ico]
    constructor
    · rintro ⟨lt,hit⟩
      obtain ⟨⟨t,rfl⟩,sq⟩ := divisor_bounds pos hit
      exact ⟨t,⟨Nat.le_of_mul_le_mul_left sq pos,Nat.lt_of_mul_lt_mul_left lt⟩,rfl⟩
    · rintro ⟨t,⟨lo,hi⟩,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hi pos,good t lo hi.le⟩
  have ct : Nat.count (fun j => lowerDiv j=k) (k*(k+9)) = 9 := by
    rw [Nat.count_eq_card_filter_range,hits,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h)]
    simp
  simpa [a,pos.ne',T,ct] using Nat.nth_count (p := fun j => lowerDiv j=k) (good (k+9) (by omega) le_rfl)
