import OMAStatements.S_oeis_a164008

/-!
Mathar's row conjecture. Adapted from the A164008 and A164010 proofs on main.
Two larger factors force the product of their excesses to be at least n,
while their sum bounds it by a fixed constant.
-/

open Finset OMA.S_oeis_a164008

theorem OMA.solution : type_of% @OMA.S_oeis_a164008.main := by
  intro n hn
  have pos : 0 < n := by omega
  have E (m) (lo : n ≤ m) (hi : m ≤ n + 7) : lowerDiv (n*m) = n := by
    unfold lowerDiv
    refine le_antisymm (Finset.sup_le fun d hd => ?_) (le_sup (f := id) (by simp; exact ⟨by omega, by nlinarith⟩))
    simp at hd ⊢
    obtain ⟨⟨⟨q, hq⟩, -⟩, hs⟩ := hd
    by_contra! h
    have := Nat.le_of_mul_le_mul_left (hq ▸ hs) (by omega)
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h.le
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ q)
    have lt : n+s+t < m := by nlinarith [Nat.mul_pos (by omega : 0<s) (by omega : 0<t)]
    have := Nat.pow_le_pow_left (by omega : s+t ≤ 6) 2
    nlinarith [four_mul_le_sq_add s t]
  have C : (range (n*(n+7))).filter (lowerDiv · = n) = (Ico n (n+7)).image (n*·) := by
    ext j
    simp only [mem_filter,mem_range,mem_image,mem_Ico]
    constructor
    · rintro ⟨lt,h⟩
      unfold lowerDiv at h
      obtain ⟨d,hd,l⟩ := (Finset.le_sup_iff (show ⊥ < n from pos)).mp h.ge
      obtain rfl : d = n := le_antisymm ((le_sup (f:=id) hd).trans h.le) l
      simp at hd
      obtain ⟨⟨⟨m,rfl⟩,-⟩,sq⟩ := hd
      exact ⟨m,⟨Nat.le_of_mul_le_mul_left sq pos,Nat.lt_of_mul_lt_mul_left lt⟩,rfl⟩
    · rintro ⟨m,⟨l,h⟩,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left h pos,E m l h.le⟩
  have := Nat.nth_count (p := (lowerDiv · = n)) (E (n+7) (by omega) le_rfl)
  rw [Nat.count_eq_card_filter_range,C,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left pos h)] at this
  simpa [a,T,pos.ne'] using this
