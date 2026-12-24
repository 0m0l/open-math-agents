import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Step mo-509986.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction mo-509986.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1
-- Every q with 1048576 < q <= 2097152 and q % 8 in {1, 7} (prime or not) is checked by the kernel:
-- (2 ^ (q - 1) - 1) % q ^ 2 is nonzero. The range is cut into chunks of 4096 terms of step 8.

namespace WiefH1

/-- Test for one `q`: `q ^ 2` does not divide `2 ^ (q - 1) - 1`. -/
def good (q : ℕ) : Bool :=
  (2 ^ (q - 1) - 1) % (q ^ 2) != 0

theorem cA0 : (List.range' 1048577 4096 8).all good = true := by decide +kernel
theorem cA1 : (List.range' 1081345 4096 8).all good = true := by decide +kernel
theorem cA2 : (List.range' 1114113 4096 8).all good = true := by decide +kernel
theorem cA3 : (List.range' 1146881 4096 8).all good = true := by decide +kernel
theorem cA4 : (List.range' 1179649 4096 8).all good = true := by decide +kernel
theorem cA5 : (List.range' 1212417 4096 8).all good = true := by decide +kernel
theorem cA6 : (List.range' 1245185 4096 8).all good = true := by decide +kernel
theorem cA7 : (List.range' 1277953 4096 8).all good = true := by decide +kernel
theorem cA8 : (List.range' 1310721 4096 8).all good = true := by decide +kernel
theorem cA9 : (List.range' 1343489 4096 8).all good = true := by decide +kernel
theorem cA10 : (List.range' 1376257 4096 8).all good = true := by decide +kernel
theorem cA11 : (List.range' 1409025 4096 8).all good = true := by decide +kernel
theorem cA12 : (List.range' 1441793 4096 8).all good = true := by decide +kernel
theorem cA13 : (List.range' 1474561 4096 8).all good = true := by decide +kernel
theorem cA14 : (List.range' 1507329 4096 8).all good = true := by decide +kernel
theorem cA15 : (List.range' 1540097 4096 8).all good = true := by decide +kernel
theorem cA16 : (List.range' 1572865 4096 8).all good = true := by decide +kernel
theorem cA17 : (List.range' 1605633 4096 8).all good = true := by decide +kernel
theorem cA18 : (List.range' 1638401 4096 8).all good = true := by decide +kernel
theorem cA19 : (List.range' 1671169 4096 8).all good = true := by decide +kernel
theorem cA20 : (List.range' 1703937 4096 8).all good = true := by decide +kernel
theorem cA21 : (List.range' 1736705 4096 8).all good = true := by decide +kernel
theorem cA22 : (List.range' 1769473 4096 8).all good = true := by decide +kernel
theorem cA23 : (List.range' 1802241 4096 8).all good = true := by decide +kernel
theorem cA24 : (List.range' 1835009 4096 8).all good = true := by decide +kernel
theorem cA25 : (List.range' 1867777 4096 8).all good = true := by decide +kernel
theorem cA26 : (List.range' 1900545 4096 8).all good = true := by decide +kernel
theorem cA27 : (List.range' 1933313 4096 8).all good = true := by decide +kernel
theorem cA28 : (List.range' 1966081 4096 8).all good = true := by decide +kernel
theorem cA29 : (List.range' 1998849 4096 8).all good = true := by decide +kernel
theorem cA30 : (List.range' 2031617 4096 8).all good = true := by decide +kernel
theorem cA31 : (List.range' 2064385 4096 8).all good = true := by decide +kernel
theorem cB0 : (List.range' 1048583 4096 8).all good = true := by decide +kernel
theorem cB1 : (List.range' 1081351 4096 8).all good = true := by decide +kernel
theorem cB2 : (List.range' 1114119 4096 8).all good = true := by decide +kernel
theorem cB3 : (List.range' 1146887 4096 8).all good = true := by decide +kernel
theorem cB4 : (List.range' 1179655 4096 8).all good = true := by decide +kernel
theorem cB5 : (List.range' 1212423 4096 8).all good = true := by decide +kernel
theorem cB6 : (List.range' 1245191 4096 8).all good = true := by decide +kernel
theorem cB7 : (List.range' 1277959 4096 8).all good = true := by decide +kernel
theorem cB8 : (List.range' 1310727 4096 8).all good = true := by decide +kernel
theorem cB9 : (List.range' 1343495 4096 8).all good = true := by decide +kernel
theorem cB10 : (List.range' 1376263 4096 8).all good = true := by decide +kernel
theorem cB11 : (List.range' 1409031 4096 8).all good = true := by decide +kernel
theorem cB12 : (List.range' 1441799 4096 8).all good = true := by decide +kernel
theorem cB13 : (List.range' 1474567 4096 8).all good = true := by decide +kernel
theorem cB14 : (List.range' 1507335 4096 8).all good = true := by decide +kernel
theorem cB15 : (List.range' 1540103 4096 8).all good = true := by decide +kernel
theorem cB16 : (List.range' 1572871 4096 8).all good = true := by decide +kernel
theorem cB17 : (List.range' 1605639 4096 8).all good = true := by decide +kernel
theorem cB18 : (List.range' 1638407 4096 8).all good = true := by decide +kernel
theorem cB19 : (List.range' 1671175 4096 8).all good = true := by decide +kernel
theorem cB20 : (List.range' 1703943 4096 8).all good = true := by decide +kernel
theorem cB21 : (List.range' 1736711 4096 8).all good = true := by decide +kernel
theorem cB22 : (List.range' 1769479 4096 8).all good = true := by decide +kernel
theorem cB23 : (List.range' 1802247 4096 8).all good = true := by decide +kernel
theorem cB24 : (List.range' 1835015 4096 8).all good = true := by decide +kernel
theorem cB25 : (List.range' 1867783 4096 8).all good = true := by decide +kernel
theorem cB26 : (List.range' 1900551 4096 8).all good = true := by decide +kernel
theorem cB27 : (List.range' 1933319 4096 8).all good = true := by decide +kernel
theorem cB28 : (List.range' 1966087 4096 8).all good = true := by decide +kernel
theorem cB29 : (List.range' 1998855 4096 8).all good = true := by decide +kernel
theorem cB30 : (List.range' 2031623 4096 8).all good = true := by decide +kernel
theorem cB31 : (List.range' 2064391 4096 8).all good = true := by decide +kernel

theorem all_good (q : ℕ) (hlo : 1048576 < q) (hhi : q ≤ 2097152) (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    good q = true := by
  rcases h8 with h8 | h8
  · rcases Nat.lt_or_ge q 1081345 with h0 | h0
    · exact List.all_eq_true.mp cA0 q (by first | exact List.mem_range'.mpr ⟨(q - 1048577) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1048577) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1114113 with h1 | h1
    · exact List.all_eq_true.mp cA1 q (by first | exact List.mem_range'.mpr ⟨(q - 1081345) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1081345) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1146881 with h2 | h2
    · exact List.all_eq_true.mp cA2 q (by first | exact List.mem_range'.mpr ⟨(q - 1114113) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1114113) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1179649 with h3 | h3
    · exact List.all_eq_true.mp cA3 q (by first | exact List.mem_range'.mpr ⟨(q - 1146881) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1146881) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1212417 with h4 | h4
    · exact List.all_eq_true.mp cA4 q (by first | exact List.mem_range'.mpr ⟨(q - 1179649) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1179649) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1245185 with h5 | h5
    · exact List.all_eq_true.mp cA5 q (by first | exact List.mem_range'.mpr ⟨(q - 1212417) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1212417) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1277953 with h6 | h6
    · exact List.all_eq_true.mp cA6 q (by first | exact List.mem_range'.mpr ⟨(q - 1245185) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1245185) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1310721 with h7 | h7
    · exact List.all_eq_true.mp cA7 q (by first | exact List.mem_range'.mpr ⟨(q - 1277953) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1277953) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1343489 with h8 | h8
    · exact List.all_eq_true.mp cA8 q (by first | exact List.mem_range'.mpr ⟨(q - 1310721) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1310721) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1376257 with h9 | h9
    · exact List.all_eq_true.mp cA9 q (by first | exact List.mem_range'.mpr ⟨(q - 1343489) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1343489) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1409025 with h10 | h10
    · exact List.all_eq_true.mp cA10 q (by first | exact List.mem_range'.mpr ⟨(q - 1376257) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1376257) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1441793 with h11 | h11
    · exact List.all_eq_true.mp cA11 q (by first | exact List.mem_range'.mpr ⟨(q - 1409025) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1409025) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1474561 with h12 | h12
    · exact List.all_eq_true.mp cA12 q (by first | exact List.mem_range'.mpr ⟨(q - 1441793) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1441793) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1507329 with h13 | h13
    · exact List.all_eq_true.mp cA13 q (by first | exact List.mem_range'.mpr ⟨(q - 1474561) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1474561) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1540097 with h14 | h14
    · exact List.all_eq_true.mp cA14 q (by first | exact List.mem_range'.mpr ⟨(q - 1507329) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1507329) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1572865 with h15 | h15
    · exact List.all_eq_true.mp cA15 q (by first | exact List.mem_range'.mpr ⟨(q - 1540097) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1540097) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1605633 with h16 | h16
    · exact List.all_eq_true.mp cA16 q (by first | exact List.mem_range'.mpr ⟨(q - 1572865) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1572865) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1638401 with h17 | h17
    · exact List.all_eq_true.mp cA17 q (by first | exact List.mem_range'.mpr ⟨(q - 1605633) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1605633) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1671169 with h18 | h18
    · exact List.all_eq_true.mp cA18 q (by first | exact List.mem_range'.mpr ⟨(q - 1638401) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1638401) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1703937 with h19 | h19
    · exact List.all_eq_true.mp cA19 q (by first | exact List.mem_range'.mpr ⟨(q - 1671169) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1671169) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1736705 with h20 | h20
    · exact List.all_eq_true.mp cA20 q (by first | exact List.mem_range'.mpr ⟨(q - 1703937) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1703937) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1769473 with h21 | h21
    · exact List.all_eq_true.mp cA21 q (by first | exact List.mem_range'.mpr ⟨(q - 1736705) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1736705) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1802241 with h22 | h22
    · exact List.all_eq_true.mp cA22 q (by first | exact List.mem_range'.mpr ⟨(q - 1769473) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1769473) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1835009 with h23 | h23
    · exact List.all_eq_true.mp cA23 q (by first | exact List.mem_range'.mpr ⟨(q - 1802241) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1802241) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1867777 with h24 | h24
    · exact List.all_eq_true.mp cA24 q (by first | exact List.mem_range'.mpr ⟨(q - 1835009) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1835009) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1900545 with h25 | h25
    · exact List.all_eq_true.mp cA25 q (by first | exact List.mem_range'.mpr ⟨(q - 1867777) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1867777) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1933313 with h26 | h26
    · exact List.all_eq_true.mp cA26 q (by first | exact List.mem_range'.mpr ⟨(q - 1900545) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1900545) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1966081 with h27 | h27
    · exact List.all_eq_true.mp cA27 q (by first | exact List.mem_range'.mpr ⟨(q - 1933313) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1933313) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1998849 with h28 | h28
    · exact List.all_eq_true.mp cA28 q (by first | exact List.mem_range'.mpr ⟨(q - 1966081) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1966081) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 2031617 with h29 | h29
    · exact List.all_eq_true.mp cA29 q (by first | exact List.mem_range'.mpr ⟨(q - 1998849) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1998849) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 2064385 with h30 | h30
    · exact List.all_eq_true.mp cA30 q (by first | exact List.mem_range'.mpr ⟨(q - 2031617) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 2031617) / 8, by omega, by omega⟩))
    exact List.all_eq_true.mp cA31 q (by first | exact List.mem_range'.mpr ⟨(q - 2064385) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 2064385) / 8, by omega, by omega⟩))
  · rcases Nat.lt_or_ge q 1081351 with h0 | h0
    · exact List.all_eq_true.mp cB0 q (by first | exact List.mem_range'.mpr ⟨(q - 1048583) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1048583) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1114119 with h1 | h1
    · exact List.all_eq_true.mp cB1 q (by first | exact List.mem_range'.mpr ⟨(q - 1081351) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1081351) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1146887 with h2 | h2
    · exact List.all_eq_true.mp cB2 q (by first | exact List.mem_range'.mpr ⟨(q - 1114119) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1114119) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1179655 with h3 | h3
    · exact List.all_eq_true.mp cB3 q (by first | exact List.mem_range'.mpr ⟨(q - 1146887) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1146887) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1212423 with h4 | h4
    · exact List.all_eq_true.mp cB4 q (by first | exact List.mem_range'.mpr ⟨(q - 1179655) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1179655) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1245191 with h5 | h5
    · exact List.all_eq_true.mp cB5 q (by first | exact List.mem_range'.mpr ⟨(q - 1212423) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1212423) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1277959 with h6 | h6
    · exact List.all_eq_true.mp cB6 q (by first | exact List.mem_range'.mpr ⟨(q - 1245191) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1245191) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1310727 with h7 | h7
    · exact List.all_eq_true.mp cB7 q (by first | exact List.mem_range'.mpr ⟨(q - 1277959) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1277959) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1343495 with h8 | h8
    · exact List.all_eq_true.mp cB8 q (by first | exact List.mem_range'.mpr ⟨(q - 1310727) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1310727) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1376263 with h9 | h9
    · exact List.all_eq_true.mp cB9 q (by first | exact List.mem_range'.mpr ⟨(q - 1343495) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1343495) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1409031 with h10 | h10
    · exact List.all_eq_true.mp cB10 q (by first | exact List.mem_range'.mpr ⟨(q - 1376263) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1376263) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1441799 with h11 | h11
    · exact List.all_eq_true.mp cB11 q (by first | exact List.mem_range'.mpr ⟨(q - 1409031) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1409031) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1474567 with h12 | h12
    · exact List.all_eq_true.mp cB12 q (by first | exact List.mem_range'.mpr ⟨(q - 1441799) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1441799) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1507335 with h13 | h13
    · exact List.all_eq_true.mp cB13 q (by first | exact List.mem_range'.mpr ⟨(q - 1474567) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1474567) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1540103 with h14 | h14
    · exact List.all_eq_true.mp cB14 q (by first | exact List.mem_range'.mpr ⟨(q - 1507335) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1507335) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1572871 with h15 | h15
    · exact List.all_eq_true.mp cB15 q (by first | exact List.mem_range'.mpr ⟨(q - 1540103) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1540103) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1605639 with h16 | h16
    · exact List.all_eq_true.mp cB16 q (by first | exact List.mem_range'.mpr ⟨(q - 1572871) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1572871) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1638407 with h17 | h17
    · exact List.all_eq_true.mp cB17 q (by first | exact List.mem_range'.mpr ⟨(q - 1605639) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1605639) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1671175 with h18 | h18
    · exact List.all_eq_true.mp cB18 q (by first | exact List.mem_range'.mpr ⟨(q - 1638407) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1638407) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1703943 with h19 | h19
    · exact List.all_eq_true.mp cB19 q (by first | exact List.mem_range'.mpr ⟨(q - 1671175) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1671175) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1736711 with h20 | h20
    · exact List.all_eq_true.mp cB20 q (by first | exact List.mem_range'.mpr ⟨(q - 1703943) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1703943) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1769479 with h21 | h21
    · exact List.all_eq_true.mp cB21 q (by first | exact List.mem_range'.mpr ⟨(q - 1736711) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1736711) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1802247 with h22 | h22
    · exact List.all_eq_true.mp cB22 q (by first | exact List.mem_range'.mpr ⟨(q - 1769479) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1769479) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1835015 with h23 | h23
    · exact List.all_eq_true.mp cB23 q (by first | exact List.mem_range'.mpr ⟨(q - 1802247) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1802247) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1867783 with h24 | h24
    · exact List.all_eq_true.mp cB24 q (by first | exact List.mem_range'.mpr ⟨(q - 1835015) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1835015) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1900551 with h25 | h25
    · exact List.all_eq_true.mp cB25 q (by first | exact List.mem_range'.mpr ⟨(q - 1867783) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1867783) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1933319 with h26 | h26
    · exact List.all_eq_true.mp cB26 q (by first | exact List.mem_range'.mpr ⟨(q - 1900551) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1900551) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1966087 with h27 | h27
    · exact List.all_eq_true.mp cB27 q (by first | exact List.mem_range'.mpr ⟨(q - 1933319) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1933319) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1998855 with h28 | h28
    · exact List.all_eq_true.mp cB28 q (by first | exact List.mem_range'.mpr ⟨(q - 1966087) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1966087) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 2031623 with h29 | h29
    · exact List.all_eq_true.mp cB29 q (by first | exact List.mem_range'.mpr ⟨(q - 1998855) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1998855) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 2064391 with h30 | h30
    · exact List.all_eq_true.mp cB30 q (by first | exact List.mem_range'.mpr ⟨(q - 2031623) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 2031623) / 8, by omega, by omega⟩))
    exact List.all_eq_true.mp cB31 q (by first | exact List.mem_range'.mpr ⟨(q - 2064391) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 2064391) / 8, by omega, by omega⟩))

end WiefH1

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1
  intro q hlo hhi _ h8 hdvd
  have hm : (2 ^ (q - 1) - 1) % (q ^ 2) = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd hdvd
      | exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hg : WiefH1.good q = true := WiefH1.all_good q hlo hhi h8
  simp [WiefH1.good, hm] at hg
