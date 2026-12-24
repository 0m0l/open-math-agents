import OMAStatements.S_oeis_a164011

-- Shortened from the upstream argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d46f5946622524ccab8d232e677b61fd8747718/proofs/oeis-a164011.lean

-- R. J. Mathar's row-eleven conjecture. First proof #9017; earlier shortenings #14447 and #46449.
-- If n(n+r)=(n+s)(n+t) with s,t positive, then s+t<r and n≤st.
-- But s+t≤9 gives 4st≤81, impossible for n≥21.
open OMA.S_oeis_a164011 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a164011.main := by
  intro n hn
  have pos : 0 < n := by omega
  have key (m) (l : n ≤ m) (u : m ≤ n+10) : lowerDiv (n*m) = n := by
    refine le_antisymm (Finset.sup_le fun d hd => ?_) (le_sup (f := id) (by simp; exact ⟨by omega, by nlinarith⟩))
    simp at hd ⊢
    obtain ⟨⟨⟨c,h⟩,_⟩,hsq⟩ := hd
    by_contra! bad
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_lt bad
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_lt (show n < c by nlinarith)
    have small : s+t+2+n < m := by nlinarith
    nlinarith [four_mul_le_sq_add s t, Nat.pow_le_pow_left (show s+t ≤ 7 by omega) 2]
  have count : (range (n*(n+10))).filter (lowerDiv · = n) = (Ico n (n+10)).image (n*·) := by
    ext j
    simp
    constructor
    · rintro ⟨lt,h⟩
      unfold lowerDiv at h
      obtain ⟨d,hd,e⟩ := (Finset.le_sup_iff (show ⊥ < n from pos)).mp h.ge
      obtain rfl : d = n := le_antisymm ((le_sup (f:=id) hd).trans h.le) e
      simp at hd
      obtain ⟨⟨⟨m,rfl⟩,_⟩,le⟩ := hd
      exact ⟨m, by simpa [pos] using And.intro le lt, rfl⟩
    · rintro ⟨m,⟨lo,hi⟩,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hi pos, key m lo hi.le⟩
  simpa [a,T,pos.ne',Nat.count_eq_card_filter_range,count,
    card_image_of_injective _ (mul_right_injective₀ pos.ne')] using
    Nat.nth_count (p := (lowerDiv · = n)) (key _ (by omega) le_rfl)
