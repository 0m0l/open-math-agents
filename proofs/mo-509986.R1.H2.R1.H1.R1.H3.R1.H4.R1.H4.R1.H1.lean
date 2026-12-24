import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1
import Mathlib

namespace WiefHigh

/-- Test for one `q`: `q ^ 2` does not divide `2 ^ (q - 1) - 1`. -/
def good (q : ℕ) : Bool :=
  (2 ^ (q - 1) - 1) % (q ^ 2) != 0

theorem cA0 : (List.range' 262145 4096 8).all good = true := by decide +kernel
theorem cA1 : (List.range' 294913 4096 8).all good = true := by decide +kernel
theorem cA2 : (List.range' 327681 4096 8).all good = true := by decide +kernel
theorem cA3 : (List.range' 360449 4096 8).all good = true := by decide +kernel
theorem cA4 : (List.range' 393217 4096 8).all good = true := by decide +kernel
theorem cA5 : (List.range' 425985 4096 8).all good = true := by decide +kernel
theorem cA6 : (List.range' 458753 4096 8).all good = true := by decide +kernel
theorem cA7 : (List.range' 491521 4096 8).all good = true := by decide +kernel
theorem cA8 : (List.range' 524289 4096 8).all good = true := by decide +kernel
theorem cA9 : (List.range' 557057 4096 8).all good = true := by decide +kernel
theorem cA10 : (List.range' 589825 4096 8).all good = true := by decide +kernel
theorem cA11 : (List.range' 622593 4096 8).all good = true := by decide +kernel
theorem cA12 : (List.range' 655361 4096 8).all good = true := by decide +kernel
theorem cA13 : (List.range' 688129 4096 8).all good = true := by decide +kernel
theorem cA14 : (List.range' 720897 4096 8).all good = true := by decide +kernel
theorem cA15 : (List.range' 753665 4096 8).all good = true := by decide +kernel
theorem cA16 : (List.range' 786433 4096 8).all good = true := by decide +kernel
theorem cA17 : (List.range' 819201 4096 8).all good = true := by decide +kernel
theorem cA18 : (List.range' 851969 4096 8).all good = true := by decide +kernel
theorem cA19 : (List.range' 884737 4096 8).all good = true := by decide +kernel
theorem cA20 : (List.range' 917505 4096 8).all good = true := by decide +kernel
theorem cA21 : (List.range' 950273 4096 8).all good = true := by decide +kernel
theorem cA22 : (List.range' 983041 4096 8).all good = true := by decide +kernel
theorem cA23 : (List.range' 1015809 4096 8).all good = true := by decide +kernel
theorem cB0 : (List.range' 262151 4096 8).all good = true := by decide +kernel
theorem cB1 : (List.range' 294919 4096 8).all good = true := by decide +kernel
theorem cB2 : (List.range' 327687 4096 8).all good = true := by decide +kernel
theorem cB3 : (List.range' 360455 4096 8).all good = true := by decide +kernel
theorem cB4 : (List.range' 393223 4096 8).all good = true := by decide +kernel
theorem cB5 : (List.range' 425991 4096 8).all good = true := by decide +kernel
theorem cB6 : (List.range' 458759 4096 8).all good = true := by decide +kernel
theorem cB7 : (List.range' 491527 4096 8).all good = true := by decide +kernel
theorem cB8 : (List.range' 524295 4096 8).all good = true := by decide +kernel
theorem cB9 : (List.range' 557063 4096 8).all good = true := by decide +kernel
theorem cB10 : (List.range' 589831 4096 8).all good = true := by decide +kernel
theorem cB11 : (List.range' 622599 4096 8).all good = true := by decide +kernel
theorem cB12 : (List.range' 655367 4096 8).all good = true := by decide +kernel
theorem cB13 : (List.range' 688135 4096 8).all good = true := by decide +kernel
theorem cB14 : (List.range' 720903 4096 8).all good = true := by decide +kernel
theorem cB15 : (List.range' 753671 4096 8).all good = true := by decide +kernel
theorem cB16 : (List.range' 786439 4096 8).all good = true := by decide +kernel
theorem cB17 : (List.range' 819207 4096 8).all good = true := by decide +kernel
theorem cB18 : (List.range' 851975 4096 8).all good = true := by decide +kernel
theorem cB19 : (List.range' 884743 4096 8).all good = true := by decide +kernel
theorem cB20 : (List.range' 917511 4096 8).all good = true := by decide +kernel
theorem cB21 : (List.range' 950279 4096 8).all good = true := by decide +kernel
theorem cB22 : (List.range' 983047 4096 8).all good = true := by decide +kernel
theorem cB23 : (List.range' 1015815 4096 8).all good = true := by decide +kernel

theorem all_good (q : ℕ) (hlo : 262144 < q) (hhi : q ≤ 1048576) (h8 : q % 8 = 1 ∨ q % 8 = 7) :
    good q = true := by
  rcases h8 with h8 | h8
  · rcases Nat.lt_or_ge q 294913 with h0 | h0
    · exact List.all_eq_true.mp cA0 q (by first | exact List.mem_range'.mpr ⟨(q - 262145) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 262145) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 327681 with h1 | h1
    · exact List.all_eq_true.mp cA1 q (by first | exact List.mem_range'.mpr ⟨(q - 294913) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 294913) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 360449 with h2 | h2
    · exact List.all_eq_true.mp cA2 q (by first | exact List.mem_range'.mpr ⟨(q - 327681) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 327681) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 393217 with h3 | h3
    · exact List.all_eq_true.mp cA3 q (by first | exact List.mem_range'.mpr ⟨(q - 360449) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 360449) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 425985 with h4 | h4
    · exact List.all_eq_true.mp cA4 q (by first | exact List.mem_range'.mpr ⟨(q - 393217) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 393217) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 458753 with h5 | h5
    · exact List.all_eq_true.mp cA5 q (by first | exact List.mem_range'.mpr ⟨(q - 425985) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 425985) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 491521 with h6 | h6
    · exact List.all_eq_true.mp cA6 q (by first | exact List.mem_range'.mpr ⟨(q - 458753) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 458753) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 524289 with h7 | h7
    · exact List.all_eq_true.mp cA7 q (by first | exact List.mem_range'.mpr ⟨(q - 491521) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 491521) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 557057 with h8 | h8
    · exact List.all_eq_true.mp cA8 q (by first | exact List.mem_range'.mpr ⟨(q - 524289) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 524289) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 589825 with h9 | h9
    · exact List.all_eq_true.mp cA9 q (by first | exact List.mem_range'.mpr ⟨(q - 557057) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 557057) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 622593 with h10 | h10
    · exact List.all_eq_true.mp cA10 q (by first | exact List.mem_range'.mpr ⟨(q - 589825) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 589825) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 655361 with h11 | h11
    · exact List.all_eq_true.mp cA11 q (by first | exact List.mem_range'.mpr ⟨(q - 622593) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 622593) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 688129 with h12 | h12
    · exact List.all_eq_true.mp cA12 q (by first | exact List.mem_range'.mpr ⟨(q - 655361) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 655361) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 720897 with h13 | h13
    · exact List.all_eq_true.mp cA13 q (by first | exact List.mem_range'.mpr ⟨(q - 688129) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 688129) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 753665 with h14 | h14
    · exact List.all_eq_true.mp cA14 q (by first | exact List.mem_range'.mpr ⟨(q - 720897) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 720897) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 786433 with h15 | h15
    · exact List.all_eq_true.mp cA15 q (by first | exact List.mem_range'.mpr ⟨(q - 753665) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 753665) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 819201 with h16 | h16
    · exact List.all_eq_true.mp cA16 q (by first | exact List.mem_range'.mpr ⟨(q - 786433) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 786433) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 851969 with h17 | h17
    · exact List.all_eq_true.mp cA17 q (by first | exact List.mem_range'.mpr ⟨(q - 819201) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 819201) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 884737 with h18 | h18
    · exact List.all_eq_true.mp cA18 q (by first | exact List.mem_range'.mpr ⟨(q - 851969) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 851969) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 917505 with h19 | h19
    · exact List.all_eq_true.mp cA19 q (by first | exact List.mem_range'.mpr ⟨(q - 884737) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 884737) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 950273 with h20 | h20
    · exact List.all_eq_true.mp cA20 q (by first | exact List.mem_range'.mpr ⟨(q - 917505) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 917505) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 983041 with h21 | h21
    · exact List.all_eq_true.mp cA21 q (by first | exact List.mem_range'.mpr ⟨(q - 950273) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 950273) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1015809 with h22 | h22
    · exact List.all_eq_true.mp cA22 q (by first | exact List.mem_range'.mpr ⟨(q - 983041) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 983041) / 8, by omega, by omega⟩))
    exact List.all_eq_true.mp cA23 q (by first | exact List.mem_range'.mpr ⟨(q - 1015809) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1015809) / 8, by omega, by omega⟩))
  · rcases Nat.lt_or_ge q 294919 with h0 | h0
    · exact List.all_eq_true.mp cB0 q (by first | exact List.mem_range'.mpr ⟨(q - 262151) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 262151) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 327687 with h1 | h1
    · exact List.all_eq_true.mp cB1 q (by first | exact List.mem_range'.mpr ⟨(q - 294919) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 294919) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 360455 with h2 | h2
    · exact List.all_eq_true.mp cB2 q (by first | exact List.mem_range'.mpr ⟨(q - 327687) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 327687) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 393223 with h3 | h3
    · exact List.all_eq_true.mp cB3 q (by first | exact List.mem_range'.mpr ⟨(q - 360455) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 360455) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 425991 with h4 | h4
    · exact List.all_eq_true.mp cB4 q (by first | exact List.mem_range'.mpr ⟨(q - 393223) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 393223) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 458759 with h5 | h5
    · exact List.all_eq_true.mp cB5 q (by first | exact List.mem_range'.mpr ⟨(q - 425991) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 425991) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 491527 with h6 | h6
    · exact List.all_eq_true.mp cB6 q (by first | exact List.mem_range'.mpr ⟨(q - 458759) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 458759) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 524295 with h7 | h7
    · exact List.all_eq_true.mp cB7 q (by first | exact List.mem_range'.mpr ⟨(q - 491527) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 491527) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 557063 with h8 | h8
    · exact List.all_eq_true.mp cB8 q (by first | exact List.mem_range'.mpr ⟨(q - 524295) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 524295) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 589831 with h9 | h9
    · exact List.all_eq_true.mp cB9 q (by first | exact List.mem_range'.mpr ⟨(q - 557063) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 557063) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 622599 with h10 | h10
    · exact List.all_eq_true.mp cB10 q (by first | exact List.mem_range'.mpr ⟨(q - 589831) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 589831) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 655367 with h11 | h11
    · exact List.all_eq_true.mp cB11 q (by first | exact List.mem_range'.mpr ⟨(q - 622599) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 622599) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 688135 with h12 | h12
    · exact List.all_eq_true.mp cB12 q (by first | exact List.mem_range'.mpr ⟨(q - 655367) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 655367) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 720903 with h13 | h13
    · exact List.all_eq_true.mp cB13 q (by first | exact List.mem_range'.mpr ⟨(q - 688135) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 688135) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 753671 with h14 | h14
    · exact List.all_eq_true.mp cB14 q (by first | exact List.mem_range'.mpr ⟨(q - 720903) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 720903) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 786439 with h15 | h15
    · exact List.all_eq_true.mp cB15 q (by first | exact List.mem_range'.mpr ⟨(q - 753671) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 753671) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 819207 with h16 | h16
    · exact List.all_eq_true.mp cB16 q (by first | exact List.mem_range'.mpr ⟨(q - 786439) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 786439) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 851975 with h17 | h17
    · exact List.all_eq_true.mp cB17 q (by first | exact List.mem_range'.mpr ⟨(q - 819207) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 819207) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 884743 with h18 | h18
    · exact List.all_eq_true.mp cB18 q (by first | exact List.mem_range'.mpr ⟨(q - 851975) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 851975) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 917511 with h19 | h19
    · exact List.all_eq_true.mp cB19 q (by first | exact List.mem_range'.mpr ⟨(q - 884743) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 884743) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 950279 with h20 | h20
    · exact List.all_eq_true.mp cB20 q (by first | exact List.mem_range'.mpr ⟨(q - 917511) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 917511) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 983047 with h21 | h21
    · exact List.all_eq_true.mp cB21 q (by first | exact List.mem_range'.mpr ⟨(q - 950279) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 950279) / 8, by omega, by omega⟩))
    rcases Nat.lt_or_ge q 1015815 with h22 | h22
    · exact List.all_eq_true.mp cB22 q (by first | exact List.mem_range'.mpr ⟨(q - 983047) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 983047) / 8, by omega, by omega⟩))
    exact List.all_eq_true.mp cB23 q (by first | exact List.mem_range'.mpr ⟨(q - 1015815) / 8, by omega, by omega⟩ | (rw [List.mem_range']; exact ⟨(q - 1015815) / 8, by omega, by omega⟩))

end WiefHigh

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
  unfold OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1
  intro q hlo hhi _ h8 hdvd
  have hm : (2 ^ (q - 1) - 1) % (q ^ 2) = 0 := by
    first
      | exact Nat.mod_eq_zero_of_dvd hdvd
      | exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
  have hg : WiefHigh.good q = true := WiefHigh.all_good q hlo hhi h8
  simp [WiefHigh.good, hm] at hg
