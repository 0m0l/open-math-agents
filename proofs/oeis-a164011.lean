import OMAStatements.S_oeis_a164011

-- R. J. Mathar's row-eleven conjecture. First proof #9017; earlier shortenings #14447 and #46449.
-- If n(n+r)=(n+s)(n+t) with s,t positive, then s+t<r and n≤st.
-- But s+t≤9 gives 4st≤81, impossible for n≥21.
open OMA.S_oeis_a164011 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a164011.main := by
  intro n hn
  have pos : 0 < n := by omega
  have key (r : ℕ) (hr : r ≤ 10) : lowerDiv (n * (n+r)) = n := by
    refine le_antisymm (Finset.sup_le fun d hd => ?_) (le_sup (f := id) (by simp; exact ⟨by omega, by nlinarith⟩))
    simp at hd ⊢
    obtain ⟨⟨⟨c,h⟩,_⟩,hsq⟩ := hd
    by_contra! bad
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_lt bad
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt (show n < c by nlinarith)
    have small : s+t+2 < r := by nlinarith
    nlinarith [four_mul_le_sq_add s t, Nat.mul_self_le_mul_self (show s+t ≤ 7 by omega)]
  have count : (range (n*(n+10))).filter (lowerDiv · = n) = (Ico n (n+10)).image (n*·) := by
    ext j
    simp only [mem_filter,mem_range,mem_image,mem_Ico]
    constructor
    · rintro ⟨lt,h⟩
      obtain ⟨d,hd,e⟩ := exists_mem_eq_sup ((Nat.divisors j).filter fun d => d*d ≤ j)
        ⟨1, by cases j <;> simp_all [lowerDiv]⟩ id
      rw [lowerDiv,e,id] at h
      subst d
      simp at hd
      obtain ⟨⟨⟨m,rfl⟩,_⟩,le⟩ := hd
      exact ⟨m, by simpa [pos] using And.intro le lt, rfl⟩
    · rintro ⟨m,⟨lo,hi⟩,rfl⟩
      obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact ⟨Nat.mul_lt_mul_of_pos_left hi pos, key r (by omega)⟩
  simpa [a,T,pos.ne',Nat.count_eq_card_filter_range,count,
    card_image_of_injective _ (mul_right_injective₀ pos.ne')] using
    Nat.nth_count (p := (lowerDiv · = n)) (key 10 le_rfl)
