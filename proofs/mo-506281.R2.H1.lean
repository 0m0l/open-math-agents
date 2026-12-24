import OMAReductions.R_mo_506281_R2

open Finset

private theorem count_gap (m L U : ℕ) :
    ((range (L+1)).filter (fun r => r.Prime ∧ ¬r ∣ m)).card <
      ((range (U+1)).filter (fun r => r.Prime ∧ ¬r ∣ m)).card ↔
    ∃ r : ℕ, r.Prime ∧ ¬r ∣ m ∧ L < r ∧ r ≤ U := by
  constructor
  · intro h
    obtain ⟨r, hr, hmiss⟩ := exists_mem_notMem_of_card_lt_card h
    obtain ⟨hu, hp, hd⟩ := mem_filter.mp hr
    refine ⟨r, hp, hd, ?_, Nat.le_of_lt_succ (mem_range.mp hu)⟩
    exact lt_of_not_ge (fun hle => hmiss
      (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hp, hd⟩))
  · rintro ⟨r, hp, hd, hl, hu⟩
    apply card_lt_card
    constructor
    · exact filter_subset_filter _ (range_mono (by omega))
    · intro h
      have hr := h (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu), hp, hd⟩)
      have := mem_range.mp (mem_filter.mp hr).1
      omega

-- Multiplicativity turns the excess equation into a linear identity in r.
private theorem excess (m r s D h : ℕ) (hp : r.Prime) (hd : ¬r ∣ m)
    (hs : s = ∑ i ∈ m.divisors, i) (he : s + D = 2*m) :
    (∑ i ∈ (m*r).divisors, i) = 2*(m*r)+h ↔ s = r*D + h := by
  have hc : m.Coprime r := (hp.coprime_iff_not_dvd.mpr hd).symm
  rw [hc.sum_divisors_mul, ← hs, hp.divisors,
    sum_pair hp.ne_one.symm, ← mul_assoc, ← he]
  rw [mul_add, mul_one, add_mul, mul_comm D r]
  omega

theorem OMA.solution : OMA.R_mo_506281_R2.H1 := by
  intro m w _ s B D c hs
  have hD : 0 < D := Nat.sub_pos_of_lt hs
  have he : s + D = 2*m := Nat.add_sub_of_le hs.le
  unfold c
  rw [count_gap]
  constructor
  · rintro ⟨r,hp,hd,hl,hu⟩
    rw [max_lt_iff, Nat.div_lt_iff_lt_mul hD,
      Nat.div_lt_iff_lt_mul (by omega : 0 < D+1), mul_add, mul_one] at hl
    rw [Nat.le_div_iff_mul_le hD] at hu
    have hpos := Nat.mul_pos hp.pos hD
    refine ⟨r,s-r*D,hp,hd,(excess m r s D _ hp hd rfl he).mpr ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨r,h,hp,hd,hm,hB,hlt⟩
    have hh := (excess m r s D h hp hd rfl he).mp hm
    refine ⟨r,hp,hd,?_,?_⟩
    · rw [max_lt_iff, Nat.div_lt_iff_lt_mul hD,
        Nat.div_lt_iff_lt_mul (by omega : 0 < D+1), mul_add, mul_one]
      have hpos := Nat.mul_pos hp.pos hD
      omega
    · rw [Nat.le_div_iff_mul_le hD]
      omega
