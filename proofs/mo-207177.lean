import OMAStatements.S_mo_207177
import Mathlib
/-- Integer linear arithmetic: choose λ₁ = (m₁ - p₁)₊, transport cone witnesses, and test the
point (m₁ - 1, max m₂ b) in degree 2 for the converse of the ℙ¹ × ℙ¹ region. -/
theorem OMA.solution : type_of% @OMA.S_mo_207177.main := by
  open OMA.S_mo_207177 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i m1 m2 p1 p2
    simp only [InMSCone, InMSPolyhedron]
    constructor
    · rintro ⟨l1, l2, h, h1, h2⟩
      subst h
      refine ⟨by omega, ?_, ?_, ?_⟩ <;> push_cast <;> omega
    · rintro ⟨hi, h1, h2, h3⟩
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h1 h2 h3
      refine ⟨(m1 - p1).toNat, j - (m1 - p1).toNat, ?_, ?_, ?_⟩ <;> omega
  · intro v m1 m2 n1 n2 hm1 hm2 ⟨h0, hi⟩
    refine ⟨fun p1 p2 hp => h0 p1 p2 (by omega), fun i p1 p2 h1 hc => hi i p1 p2 h1 ?_⟩
    obtain ⟨l1, l2, h, h1, h2⟩ := hc
    exact ⟨l1, l2, h, by omega, by omega⟩
  · intro v r m1 m2 hT hr
    refine ⟨fun p1 p2 hp => hT 0 p1 p2 (by push_cast; omega), fun i p1 p2 h1 hc => ?_⟩
    obtain ⟨l1, l2, h, h1, h2⟩ := hc
    exact hT i p1 p2 (by subst h; push_cast; omega)
  · intro a b m1 m2
    constructor
    · intro h
      constructor
      · by_contra hc
        have := h.2 2 (m1 - 1) (max m2 b) (by norm_num) ⟨1, 0, rfl, by push_cast; omega, by omega⟩
        simp only [p1p1ShiftVanishes, if_true] at this
        omega
      · by_contra hc
        have := h.2 2 (max m1 a) (m2 - 1) (by norm_num) ⟨0, 1, rfl, by omega, by push_cast; omega⟩
        simp only [p1p1ShiftVanishes, if_true] at this
        omega
    · rintro ⟨ha, hb⟩
      refine ⟨fun p1 p2 _ => by simp [p1p1ShiftVanishes], fun i p1 p2 hi hc => ?_⟩
      obtain ⟨l1, l2, rfl, h1, h2⟩ := hc
      simp only [p1p1ShiftVanishes]
      split_ifs with h2' h3'
      · omega
      · omega
