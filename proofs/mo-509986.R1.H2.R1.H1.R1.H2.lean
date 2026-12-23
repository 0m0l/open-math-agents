import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1
import Mathlib

namespace WiefSmallRange

/-- Test for one `q`: it is `1093` or `3511`, or `q ^ 2` does not divide `2 ^ (q - 1) - 1`. -/
def good (q : ℕ) : Bool :=
  q == 1093 || q == 3511 || (2 ^ (q - 1) - 1) % (q ^ 2) != 0

theorem chunk0 : (List.range' 2 510).all good = true := by decide +kernel
theorem chunk1 : (List.range' 512 512).all good = true := by decide +kernel
theorem chunk2 : (List.range' 1024 512).all good = true := by decide +kernel
theorem chunk3 : (List.range' 1536 512).all good = true := by decide +kernel
theorem chunk4 : (List.range' 2048 512).all good = true := by decide +kernel
theorem chunk5 : (List.range' 2560 512).all good = true := by decide +kernel
theorem chunk6 : (List.range' 3072 512).all good = true := by decide +kernel
theorem chunk7 : (List.range' 3584 512).all good = true := by decide +kernel
theorem chunk8 : (List.range' 4096 512).all good = true := by decide +kernel
theorem chunk9 : (List.range' 4608 512).all good = true := by decide +kernel
theorem chunk10 : (List.range' 5120 512).all good = true := by decide +kernel
theorem chunk11 : (List.range' 5632 512).all good = true := by decide +kernel
theorem chunk12 : (List.range' 6144 512).all good = true := by decide +kernel
theorem chunk13 : (List.range' 6656 512).all good = true := by decide +kernel
theorem chunk14 : (List.range' 7168 512).all good = true := by decide +kernel
theorem chunk15 : (List.range' 7680 512).all good = true := by decide +kernel
theorem chunk16 : (List.range' 8192 1).all good = true := by decide +kernel

theorem all_good (q : ℕ) (hq2 : 2 ≤ q) (hq : q < 8193) : good q = true := by
  rcases Nat.lt_or_ge q 512 with h0 | h0
  · exact List.all_eq_true.mp chunk0 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 1024 with h1 | h1
  · exact List.all_eq_true.mp chunk1 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 1536 with h2 | h2
  · exact List.all_eq_true.mp chunk2 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 2048 with h3 | h3
  · exact List.all_eq_true.mp chunk3 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 2560 with h4 | h4
  · exact List.all_eq_true.mp chunk4 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 3072 with h5 | h5
  · exact List.all_eq_true.mp chunk5 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 3584 with h6 | h6
  · exact List.all_eq_true.mp chunk6 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 4096 with h7 | h7
  · exact List.all_eq_true.mp chunk7 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 4608 with h8 | h8
  · exact List.all_eq_true.mp chunk8 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 5120 with h9 | h9
  · exact List.all_eq_true.mp chunk9 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 5632 with h10 | h10
  · exact List.all_eq_true.mp chunk10 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 6144 with h11 | h11
  · exact List.all_eq_true.mp chunk11 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 6656 with h12 | h12
  · exact List.all_eq_true.mp chunk12 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 7168 with h13 | h13
  · exact List.all_eq_true.mp chunk13 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 7680 with h14 | h14
  · exact List.all_eq_true.mp chunk14 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  rcases Nat.lt_or_ge q 8192 with h15 | h15
  · exact List.all_eq_true.mp chunk15 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))
  exact List.all_eq_true.mp chunk16 q (by first | exact List.mem_range'_1.mpr ⟨by omega, by omega⟩ | (simp; omega))

end WiefSmallRange

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_mo_509986_R1_H2_R1_H1_R1.H2
  intro q hq2 hq hdvd
  have hm : (2 ^ (q - 1) - 1) % (q ^ 2) = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd hdvd
      | exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      | omega
  have hg : WiefSmallRange.good q = true := WiefSmallRange.all_good q hq2 (by omega)
  first
    | (simp only [WiefSmallRange.good, hm, bne_self_eq_false, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hg; exact hg)
    | simpa [WiefSmallRange.good, hm] using hg
    | (simp [WiefSmallRange.good, hm] at hg; omega)
