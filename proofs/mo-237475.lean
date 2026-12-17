import OMAStatements.S_mo_237475
import Mathlib
open OMA.S_mo_237475 in
theorem OMA.solution : type_of% @OMA.S_mo_237475.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c; funext i; fin_cases i <;> simp [bracket] <;> ring
  · intro q a b; funext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b; funext i; fin_cases i <;> simp [bracket] <;> ring
  · intro a b c; funext i; fin_cases i <;> simp [bracket]
  · refine ⟨![1,0,0,0,0,0], ![0,1,0,0,0,0], fun h => ?_⟩
    have := congr_fun h 2
    simp [bracket] at this
  · intro a b c; simp [pairing] <;> ring
  · intro q a b; simp [pairing] <;> ring
  · intro a b; simp [pairing] <;> ring
  · intro a b c; simp [pairing, bracket] <;> ring
  · rintro a b ⟨ha3, ha4, ha5⟩ ⟨hb3, hb4, hb5⟩
    simp [Left, bracket, ha5, hb5]
  · rintro a b ⟨ha0, ha1, ha2⟩ ⟨hb0, hb1, hb2⟩
    simp [Right, bracket, ha0, ha1, hb0, hb1]
  · intro a
    refine ⟨![a 0, a 1, a 2, 0, 0, 0], ![0, 0, 0, a 3, a 4, a 5], by simp [Left],
      by simp [Right], ?_⟩
    funext i; fin_cases i <;> simp
  · rintro a ⟨⟨h3, h4, h5⟩, ⟨h0, h1, h2⟩⟩
    funext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := h ![1,0,0,0,0,0] (by simp [Left]); simpa [pairing] using this
      · have := h ![0,1,0,0,0,0] (by simp [Left]); simpa [pairing] using this
      · have := h ![0,0,1,0,0,0] (by simp [Left]); simpa [pairing] using this
    · rintro ⟨h3, h4, h5⟩ b ⟨hb3, hb4, hb5⟩
      simp [pairing, h3, h4, h5, hb3, hb4, hb5]
  · intro a
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · have := h ![0,0,0,1,0,0] (by simp [Right]); simpa [pairing] using this
      · have := h ![0,0,0,0,1,0] (by simp [Right]); simpa [pairing] using this
      · have := h ![0,0,0,0,0,1] (by simp [Right]); simpa [pairing] using this
    · rintro ⟨h0, h1, h2⟩ b ⟨hb0, hb1, hb2⟩
      simp [pairing, h0, h1, h2, hb0, hb1, hb2]
