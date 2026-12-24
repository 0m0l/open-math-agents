import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1
import Mathlib

namespace WiefMidRange

/-- Test for one `q`: `q ^ 2` does not divide `2 ^ (q - 1) - 1`. -/
def good (q : ℕ) : Bool :=
  (2 ^ (q - 1) - 1) % (q ^ 2) != 0

theorem chunk0 : (List.range' 8193 2048).all good = true := by decide +kernel
theorem chunk1 : (List.range' 10241 2048).all good = true := by decide +kernel
theorem chunk2 : (List.range' 12289 2048).all good = true := by decide +kernel
theorem chunk3 : (List.range' 14337 2048).all good = true := by decide +kernel
theorem chunk4 : (List.range' 16385 2048).all good = true := by decide +kernel
theorem chunk5 : (List.range' 18433 2048).all good = true := by decide +kernel
theorem chunk6 : (List.range' 20481 2048).all good = true := by decide +kernel
theorem chunk7 : (List.range' 22529 2048).all good = true := by decide +kernel
theorem chunk8 : (List.range' 24577 2048).all good = true := by decide +kernel
theorem chunk9 : (List.range' 26625 2048).all good = true := by decide +kernel
theorem chunk10 : (List.range' 28673 2048).all good = true := by decide +kernel
theorem chunk11 : (List.range' 30721 2048).all good = true := by decide +kernel
theorem chunk12 : (List.range' 32769 2048).all good = true := by decide +kernel
theorem chunk13 : (List.range' 34817 2048).all good = true := by decide +kernel
theorem chunk14 : (List.range' 36865 2048).all good = true := by decide +kernel
theorem chunk15 : (List.range' 38913 2048).all good = true := by decide +kernel
theorem chunk16 : (List.range' 40961 2048).all good = true := by decide +kernel
theorem chunk17 : (List.range' 43009 2048).all good = true := by decide +kernel
theorem chunk18 : (List.range' 45057 2048).all good = true := by decide +kernel
theorem chunk19 : (List.range' 47105 2048).all good = true := by decide +kernel
theorem chunk20 : (List.range' 49153 2048).all good = true := by decide +kernel
theorem chunk21 : (List.range' 51201 2048).all good = true := by decide +kernel
theorem chunk22 : (List.range' 53249 2048).all good = true := by decide +kernel
theorem chunk23 : (List.range' 55297 2048).all good = true := by decide +kernel
theorem chunk24 : (List.range' 57345 2048).all good = true := by decide +kernel
theorem chunk25 : (List.range' 59393 2048).all good = true := by decide +kernel
theorem chunk26 : (List.range' 61441 2048).all good = true := by decide +kernel
theorem chunk27 : (List.range' 63489 2048).all good = true := by decide +kernel

theorem all_good (q : ℕ) (hlo : 8192 < q) (hq : q ≤ 65536) : good q = true := by
  rcases Nat.lt_or_ge q 10241 with h0 | h0
  · exact List.all_eq_true.mp chunk0 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 12289 with h1 | h1
  · exact List.all_eq_true.mp chunk1 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 14337 with h2 | h2
  · exact List.all_eq_true.mp chunk2 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 16385 with h3 | h3
  · exact List.all_eq_true.mp chunk3 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 18433 with h4 | h4
  · exact List.all_eq_true.mp chunk4 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 20481 with h5 | h5
  · exact List.all_eq_true.mp chunk5 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 22529 with h6 | h6
  · exact List.all_eq_true.mp chunk6 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 24577 with h7 | h7
  · exact List.all_eq_true.mp chunk7 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 26625 with h8 | h8
  · exact List.all_eq_true.mp chunk8 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 28673 with h9 | h9
  · exact List.all_eq_true.mp chunk9 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 30721 with h10 | h10
  · exact List.all_eq_true.mp chunk10 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 32769 with h11 | h11
  · exact List.all_eq_true.mp chunk11 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 34817 with h12 | h12
  · exact List.all_eq_true.mp chunk12 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 36865 with h13 | h13
  · exact List.all_eq_true.mp chunk13 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 38913 with h14 | h14
  · exact List.all_eq_true.mp chunk14 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 40961 with h15 | h15
  · exact List.all_eq_true.mp chunk15 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 43009 with h16 | h16
  · exact List.all_eq_true.mp chunk16 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 45057 with h17 | h17
  · exact List.all_eq_true.mp chunk17 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 47105 with h18 | h18
  · exact List.all_eq_true.mp chunk18 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 49153 with h19 | h19
  · exact List.all_eq_true.mp chunk19 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 51201 with h20 | h20
  · exact List.all_eq_true.mp chunk20 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 53249 with h21 | h21
  · exact List.all_eq_true.mp chunk21 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 55297 with h22 | h22
  · exact List.all_eq_true.mp chunk22 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 57345 with h23 | h23
  · exact List.all_eq_true.mp chunk23 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 59393 with h24 | h24
  · exact List.all_eq_true.mp chunk24 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 61441 with h25 | h25
  · exact List.all_eq_true.mp chunk25 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 63489 with h26 | h26
  · exact List.all_eq_true.mp chunk26 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  exact List.all_eq_true.mp chunk27 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))

end WiefMidRange

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1.H2
  intro q hlo hq _ _ hdvd
  have hm : (2 ^ (q - 1) - 1) % (q ^ 2) = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd hdvd
      | exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hg : WiefMidRange.good q = true := WiefMidRange.all_good q hlo hq
  simp [WiefMidRange.good, hm] at hg
