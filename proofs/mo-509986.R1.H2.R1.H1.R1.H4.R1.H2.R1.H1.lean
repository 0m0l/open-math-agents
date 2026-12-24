import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Step mo-509986.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction mo-509986.R1.H2.R1.H1.R1.H4.R1.H2.R1
-- Every q with 262144 < q <= 1048576 and q % 8 in {1, 3, 5} (prime or not) is checked by the kernel:
-- 2 ^ (q - 1) % q ^ 2 is not 1. The range is cut into chunks of 2048 terms of step 8,
-- and the chunks are collected in groups of 16.

namespace WiefH1

/-- Test for one `q`: `2 ^ (q - 1)` is not `1` modulo `q ^ 2`. -/
def good (q : ℕ) : Bool :=
  2 ^ (q - 1) % (q ^ 2) != 1

theorem cA0 : (List.range' 262145 2048 8).all good = true := by decide +kernel
theorem cA1 : (List.range' 278529 2048 8).all good = true := by decide +kernel
theorem cA2 : (List.range' 294913 2048 8).all good = true := by decide +kernel
theorem cA3 : (List.range' 311297 2048 8).all good = true := by decide +kernel
theorem cA4 : (List.range' 327681 2048 8).all good = true := by decide +kernel
theorem cA5 : (List.range' 344065 2048 8).all good = true := by decide +kernel
theorem cA6 : (List.range' 360449 2048 8).all good = true := by decide +kernel
theorem cA7 : (List.range' 376833 2048 8).all good = true := by decide +kernel
theorem cA8 : (List.range' 393217 2048 8).all good = true := by decide +kernel
theorem cA9 : (List.range' 409601 2048 8).all good = true := by decide +kernel
theorem cA10 : (List.range' 425985 2048 8).all good = true := by decide +kernel
theorem cA11 : (List.range' 442369 2048 8).all good = true := by decide +kernel
theorem cA12 : (List.range' 458753 2048 8).all good = true := by decide +kernel
theorem cA13 : (List.range' 475137 2048 8).all good = true := by decide +kernel
theorem cA14 : (List.range' 491521 2048 8).all good = true := by decide +kernel
theorem cA15 : (List.range' 507905 2048 8).all good = true := by decide +kernel
theorem cA16 : (List.range' 524289 2048 8).all good = true := by decide +kernel
theorem cA17 : (List.range' 540673 2048 8).all good = true := by decide +kernel
theorem cA18 : (List.range' 557057 2048 8).all good = true := by decide +kernel
theorem cA19 : (List.range' 573441 2048 8).all good = true := by decide +kernel
theorem cA20 : (List.range' 589825 2048 8).all good = true := by decide +kernel
theorem cA21 : (List.range' 606209 2048 8).all good = true := by decide +kernel
theorem cA22 : (List.range' 622593 2048 8).all good = true := by decide +kernel
theorem cA23 : (List.range' 638977 2048 8).all good = true := by decide +kernel
theorem cA24 : (List.range' 655361 2048 8).all good = true := by decide +kernel
theorem cA25 : (List.range' 671745 2048 8).all good = true := by decide +kernel
theorem cA26 : (List.range' 688129 2048 8).all good = true := by decide +kernel
theorem cA27 : (List.range' 704513 2048 8).all good = true := by decide +kernel
theorem cA28 : (List.range' 720897 2048 8).all good = true := by decide +kernel
theorem cA29 : (List.range' 737281 2048 8).all good = true := by decide +kernel
theorem cA30 : (List.range' 753665 2048 8).all good = true := by decide +kernel
theorem cA31 : (List.range' 770049 2048 8).all good = true := by decide +kernel
theorem cA32 : (List.range' 786433 2048 8).all good = true := by decide +kernel
theorem cA33 : (List.range' 802817 2048 8).all good = true := by decide +kernel
theorem cA34 : (List.range' 819201 2048 8).all good = true := by decide +kernel
theorem cA35 : (List.range' 835585 2048 8).all good = true := by decide +kernel
theorem cA36 : (List.range' 851969 2048 8).all good = true := by decide +kernel
theorem cA37 : (List.range' 868353 2048 8).all good = true := by decide +kernel
theorem cA38 : (List.range' 884737 2048 8).all good = true := by decide +kernel
theorem cA39 : (List.range' 901121 2048 8).all good = true := by decide +kernel
theorem cA40 : (List.range' 917505 2048 8).all good = true := by decide +kernel
theorem cA41 : (List.range' 933889 2048 8).all good = true := by decide +kernel
theorem cA42 : (List.range' 950273 2048 8).all good = true := by decide +kernel
theorem cA43 : (List.range' 966657 2048 8).all good = true := by decide +kernel
theorem cA44 : (List.range' 983041 2048 8).all good = true := by decide +kernel
theorem cA45 : (List.range' 999425 2048 8).all good = true := by decide +kernel
theorem cA46 : (List.range' 1015809 2048 8).all good = true := by decide +kernel
theorem cA47 : (List.range' 1032193 2048 8).all good = true := by decide +kernel
theorem cB0 : (List.range' 262147 2048 8).all good = true := by decide +kernel
theorem cB1 : (List.range' 278531 2048 8).all good = true := by decide +kernel
theorem cB2 : (List.range' 294915 2048 8).all good = true := by decide +kernel
theorem cB3 : (List.range' 311299 2048 8).all good = true := by decide +kernel
theorem cB4 : (List.range' 327683 2048 8).all good = true := by decide +kernel
theorem cB5 : (List.range' 344067 2048 8).all good = true := by decide +kernel
theorem cB6 : (List.range' 360451 2048 8).all good = true := by decide +kernel
theorem cB7 : (List.range' 376835 2048 8).all good = true := by decide +kernel
theorem cB8 : (List.range' 393219 2048 8).all good = true := by decide +kernel
theorem cB9 : (List.range' 409603 2048 8).all good = true := by decide +kernel
theorem cB10 : (List.range' 425987 2048 8).all good = true := by decide +kernel
theorem cB11 : (List.range' 442371 2048 8).all good = true := by decide +kernel
theorem cB12 : (List.range' 458755 2048 8).all good = true := by decide +kernel
theorem cB13 : (List.range' 475139 2048 8).all good = true := by decide +kernel
theorem cB14 : (List.range' 491523 2048 8).all good = true := by decide +kernel
theorem cB15 : (List.range' 507907 2048 8).all good = true := by decide +kernel
theorem cB16 : (List.range' 524291 2048 8).all good = true := by decide +kernel
theorem cB17 : (List.range' 540675 2048 8).all good = true := by decide +kernel
theorem cB18 : (List.range' 557059 2048 8).all good = true := by decide +kernel
theorem cB19 : (List.range' 573443 2048 8).all good = true := by decide +kernel
theorem cB20 : (List.range' 589827 2048 8).all good = true := by decide +kernel
theorem cB21 : (List.range' 606211 2048 8).all good = true := by decide +kernel
theorem cB22 : (List.range' 622595 2048 8).all good = true := by decide +kernel
theorem cB23 : (List.range' 638979 2048 8).all good = true := by decide +kernel
theorem cB24 : (List.range' 655363 2048 8).all good = true := by decide +kernel
theorem cB25 : (List.range' 671747 2048 8).all good = true := by decide +kernel
theorem cB26 : (List.range' 688131 2048 8).all good = true := by decide +kernel
theorem cB27 : (List.range' 704515 2048 8).all good = true := by decide +kernel
theorem cB28 : (List.range' 720899 2048 8).all good = true := by decide +kernel
theorem cB29 : (List.range' 737283 2048 8).all good = true := by decide +kernel
theorem cB30 : (List.range' 753667 2048 8).all good = true := by decide +kernel
theorem cB31 : (List.range' 770051 2048 8).all good = true := by decide +kernel
theorem cB32 : (List.range' 786435 2048 8).all good = true := by decide +kernel
theorem cB33 : (List.range' 802819 2048 8).all good = true := by decide +kernel
theorem cB34 : (List.range' 819203 2048 8).all good = true := by decide +kernel
theorem cB35 : (List.range' 835587 2048 8).all good = true := by decide +kernel
theorem cB36 : (List.range' 851971 2048 8).all good = true := by decide +kernel
theorem cB37 : (List.range' 868355 2048 8).all good = true := by decide +kernel
theorem cB38 : (List.range' 884739 2048 8).all good = true := by decide +kernel
theorem cB39 : (List.range' 901123 2048 8).all good = true := by decide +kernel
theorem cB40 : (List.range' 917507 2048 8).all good = true := by decide +kernel
theorem cB41 : (List.range' 933891 2048 8).all good = true := by decide +kernel
theorem cB42 : (List.range' 950275 2048 8).all good = true := by decide +kernel
theorem cB43 : (List.range' 966659 2048 8).all good = true := by decide +kernel
theorem cB44 : (List.range' 983043 2048 8).all good = true := by decide +kernel
theorem cB45 : (List.range' 999427 2048 8).all good = true := by decide +kernel
theorem cB46 : (List.range' 1015811 2048 8).all good = true := by decide +kernel
theorem cB47 : (List.range' 1032195 2048 8).all good = true := by decide +kernel
theorem cC0 : (List.range' 262149 2048 8).all good = true := by decide +kernel
theorem cC1 : (List.range' 278533 2048 8).all good = true := by decide +kernel
theorem cC2 : (List.range' 294917 2048 8).all good = true := by decide +kernel
theorem cC3 : (List.range' 311301 2048 8).all good = true := by decide +kernel
theorem cC4 : (List.range' 327685 2048 8).all good = true := by decide +kernel
theorem cC5 : (List.range' 344069 2048 8).all good = true := by decide +kernel
theorem cC6 : (List.range' 360453 2048 8).all good = true := by decide +kernel
theorem cC7 : (List.range' 376837 2048 8).all good = true := by decide +kernel
theorem cC8 : (List.range' 393221 2048 8).all good = true := by decide +kernel
theorem cC9 : (List.range' 409605 2048 8).all good = true := by decide +kernel
theorem cC10 : (List.range' 425989 2048 8).all good = true := by decide +kernel
theorem cC11 : (List.range' 442373 2048 8).all good = true := by decide +kernel
theorem cC12 : (List.range' 458757 2048 8).all good = true := by decide +kernel
theorem cC13 : (List.range' 475141 2048 8).all good = true := by decide +kernel
theorem cC14 : (List.range' 491525 2048 8).all good = true := by decide +kernel
theorem cC15 : (List.range' 507909 2048 8).all good = true := by decide +kernel
theorem cC16 : (List.range' 524293 2048 8).all good = true := by decide +kernel
theorem cC17 : (List.range' 540677 2048 8).all good = true := by decide +kernel
theorem cC18 : (List.range' 557061 2048 8).all good = true := by decide +kernel
theorem cC19 : (List.range' 573445 2048 8).all good = true := by decide +kernel
theorem cC20 : (List.range' 589829 2048 8).all good = true := by decide +kernel
theorem cC21 : (List.range' 606213 2048 8).all good = true := by decide +kernel
theorem cC22 : (List.range' 622597 2048 8).all good = true := by decide +kernel
theorem cC23 : (List.range' 638981 2048 8).all good = true := by decide +kernel
theorem cC24 : (List.range' 655365 2048 8).all good = true := by decide +kernel
theorem cC25 : (List.range' 671749 2048 8).all good = true := by decide +kernel
theorem cC26 : (List.range' 688133 2048 8).all good = true := by decide +kernel
theorem cC27 : (List.range' 704517 2048 8).all good = true := by decide +kernel
theorem cC28 : (List.range' 720901 2048 8).all good = true := by decide +kernel
theorem cC29 : (List.range' 737285 2048 8).all good = true := by decide +kernel
theorem cC30 : (List.range' 753669 2048 8).all good = true := by decide +kernel
theorem cC31 : (List.range' 770053 2048 8).all good = true := by decide +kernel
theorem cC32 : (List.range' 786437 2048 8).all good = true := by decide +kernel
theorem cC33 : (List.range' 802821 2048 8).all good = true := by decide +kernel
theorem cC34 : (List.range' 819205 2048 8).all good = true := by decide +kernel
theorem cC35 : (List.range' 835589 2048 8).all good = true := by decide +kernel
theorem cC36 : (List.range' 851973 2048 8).all good = true := by decide +kernel
theorem cC37 : (List.range' 868357 2048 8).all good = true := by decide +kernel
theorem cC38 : (List.range' 884741 2048 8).all good = true := by decide +kernel
theorem cC39 : (List.range' 901125 2048 8).all good = true := by decide +kernel
theorem cC40 : (List.range' 917509 2048 8).all good = true := by decide +kernel
theorem cC41 : (List.range' 933893 2048 8).all good = true := by decide +kernel
theorem cC42 : (List.range' 950277 2048 8).all good = true := by decide +kernel
theorem cC43 : (List.range' 966661 2048 8).all good = true := by decide +kernel
theorem cC44 : (List.range' 983045 2048 8).all good = true := by decide +kernel
theorem cC45 : (List.range' 999429 2048 8).all good = true := by decide +kernel
theorem cC46 : (List.range' 1015813 2048 8).all good = true := by decide +kernel
theorem cC47 : (List.range' 1032197 2048 8).all good = true := by decide +kernel

theorem dA0 (q : ℕ) (hlo : 262145 ≤ q) (hhi : q < 524289) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 278529 with h0 | h0
  · exact List.all_eq_true.mp cA0 q (List.mem_range'.mpr ⟨(q - 262145) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 294913 with h1 | h1
  · exact List.all_eq_true.mp cA1 q (List.mem_range'.mpr ⟨(q - 278529) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 311297 with h2 | h2
  · exact List.all_eq_true.mp cA2 q (List.mem_range'.mpr ⟨(q - 294913) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 327681 with h3 | h3
  · exact List.all_eq_true.mp cA3 q (List.mem_range'.mpr ⟨(q - 311297) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 344065 with h4 | h4
  · exact List.all_eq_true.mp cA4 q (List.mem_range'.mpr ⟨(q - 327681) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 360449 with h5 | h5
  · exact List.all_eq_true.mp cA5 q (List.mem_range'.mpr ⟨(q - 344065) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 376833 with h6 | h6
  · exact List.all_eq_true.mp cA6 q (List.mem_range'.mpr ⟨(q - 360449) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 393217 with h7 | h7
  · exact List.all_eq_true.mp cA7 q (List.mem_range'.mpr ⟨(q - 376833) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 409601 with h8 | h8
  · exact List.all_eq_true.mp cA8 q (List.mem_range'.mpr ⟨(q - 393217) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 425985 with h9 | h9
  · exact List.all_eq_true.mp cA9 q (List.mem_range'.mpr ⟨(q - 409601) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 442369 with h10 | h10
  · exact List.all_eq_true.mp cA10 q (List.mem_range'.mpr ⟨(q - 425985) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 458753 with h11 | h11
  · exact List.all_eq_true.mp cA11 q (List.mem_range'.mpr ⟨(q - 442369) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 475137 with h12 | h12
  · exact List.all_eq_true.mp cA12 q (List.mem_range'.mpr ⟨(q - 458753) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 491521 with h13 | h13
  · exact List.all_eq_true.mp cA13 q (List.mem_range'.mpr ⟨(q - 475137) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 507905 with h14 | h14
  · exact List.all_eq_true.mp cA14 q (List.mem_range'.mpr ⟨(q - 491521) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA15 q (List.mem_range'.mpr ⟨(q - 507905) / 8, by omega, by omega⟩)

theorem dA1 (q : ℕ) (hlo : 524289 ≤ q) (hhi : q < 786433) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 540673 with h0 | h0
  · exact List.all_eq_true.mp cA16 q (List.mem_range'.mpr ⟨(q - 524289) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 557057 with h1 | h1
  · exact List.all_eq_true.mp cA17 q (List.mem_range'.mpr ⟨(q - 540673) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 573441 with h2 | h2
  · exact List.all_eq_true.mp cA18 q (List.mem_range'.mpr ⟨(q - 557057) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 589825 with h3 | h3
  · exact List.all_eq_true.mp cA19 q (List.mem_range'.mpr ⟨(q - 573441) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 606209 with h4 | h4
  · exact List.all_eq_true.mp cA20 q (List.mem_range'.mpr ⟨(q - 589825) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 622593 with h5 | h5
  · exact List.all_eq_true.mp cA21 q (List.mem_range'.mpr ⟨(q - 606209) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 638977 with h6 | h6
  · exact List.all_eq_true.mp cA22 q (List.mem_range'.mpr ⟨(q - 622593) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 655361 with h7 | h7
  · exact List.all_eq_true.mp cA23 q (List.mem_range'.mpr ⟨(q - 638977) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 671745 with h8 | h8
  · exact List.all_eq_true.mp cA24 q (List.mem_range'.mpr ⟨(q - 655361) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 688129 with h9 | h9
  · exact List.all_eq_true.mp cA25 q (List.mem_range'.mpr ⟨(q - 671745) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 704513 with h10 | h10
  · exact List.all_eq_true.mp cA26 q (List.mem_range'.mpr ⟨(q - 688129) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 720897 with h11 | h11
  · exact List.all_eq_true.mp cA27 q (List.mem_range'.mpr ⟨(q - 704513) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 737281 with h12 | h12
  · exact List.all_eq_true.mp cA28 q (List.mem_range'.mpr ⟨(q - 720897) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 753665 with h13 | h13
  · exact List.all_eq_true.mp cA29 q (List.mem_range'.mpr ⟨(q - 737281) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 770049 with h14 | h14
  · exact List.all_eq_true.mp cA30 q (List.mem_range'.mpr ⟨(q - 753665) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA31 q (List.mem_range'.mpr ⟨(q - 770049) / 8, by omega, by omega⟩)

theorem dA2 (q : ℕ) (hlo : 786433 ≤ q) (hhi : q < 1048577) (h8 : q % 8 = 1) :
    good q = true := by
  rcases Nat.lt_or_ge q 802817 with h0 | h0
  · exact List.all_eq_true.mp cA32 q (List.mem_range'.mpr ⟨(q - 786433) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 819201 with h1 | h1
  · exact List.all_eq_true.mp cA33 q (List.mem_range'.mpr ⟨(q - 802817) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 835585 with h2 | h2
  · exact List.all_eq_true.mp cA34 q (List.mem_range'.mpr ⟨(q - 819201) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 851969 with h3 | h3
  · exact List.all_eq_true.mp cA35 q (List.mem_range'.mpr ⟨(q - 835585) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 868353 with h4 | h4
  · exact List.all_eq_true.mp cA36 q (List.mem_range'.mpr ⟨(q - 851969) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 884737 with h5 | h5
  · exact List.all_eq_true.mp cA37 q (List.mem_range'.mpr ⟨(q - 868353) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 901121 with h6 | h6
  · exact List.all_eq_true.mp cA38 q (List.mem_range'.mpr ⟨(q - 884737) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 917505 with h7 | h7
  · exact List.all_eq_true.mp cA39 q (List.mem_range'.mpr ⟨(q - 901121) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 933889 with h8 | h8
  · exact List.all_eq_true.mp cA40 q (List.mem_range'.mpr ⟨(q - 917505) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 950273 with h9 | h9
  · exact List.all_eq_true.mp cA41 q (List.mem_range'.mpr ⟨(q - 933889) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 966657 with h10 | h10
  · exact List.all_eq_true.mp cA42 q (List.mem_range'.mpr ⟨(q - 950273) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 983041 with h11 | h11
  · exact List.all_eq_true.mp cA43 q (List.mem_range'.mpr ⟨(q - 966657) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 999425 with h12 | h12
  · exact List.all_eq_true.mp cA44 q (List.mem_range'.mpr ⟨(q - 983041) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 1015809 with h13 | h13
  · exact List.all_eq_true.mp cA45 q (List.mem_range'.mpr ⟨(q - 999425) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 1032193 with h14 | h14
  · exact List.all_eq_true.mp cA46 q (List.mem_range'.mpr ⟨(q - 1015809) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cA47 q (List.mem_range'.mpr ⟨(q - 1032193) / 8, by omega, by omega⟩)

theorem dB0 (q : ℕ) (hlo : 262147 ≤ q) (hhi : q < 524291) (h8 : q % 8 = 3) :
    good q = true := by
  rcases Nat.lt_or_ge q 278531 with h0 | h0
  · exact List.all_eq_true.mp cB0 q (List.mem_range'.mpr ⟨(q - 262147) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 294915 with h1 | h1
  · exact List.all_eq_true.mp cB1 q (List.mem_range'.mpr ⟨(q - 278531) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 311299 with h2 | h2
  · exact List.all_eq_true.mp cB2 q (List.mem_range'.mpr ⟨(q - 294915) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 327683 with h3 | h3
  · exact List.all_eq_true.mp cB3 q (List.mem_range'.mpr ⟨(q - 311299) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 344067 with h4 | h4
  · exact List.all_eq_true.mp cB4 q (List.mem_range'.mpr ⟨(q - 327683) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 360451 with h5 | h5
  · exact List.all_eq_true.mp cB5 q (List.mem_range'.mpr ⟨(q - 344067) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 376835 with h6 | h6
  · exact List.all_eq_true.mp cB6 q (List.mem_range'.mpr ⟨(q - 360451) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 393219 with h7 | h7
  · exact List.all_eq_true.mp cB7 q (List.mem_range'.mpr ⟨(q - 376835) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 409603 with h8 | h8
  · exact List.all_eq_true.mp cB8 q (List.mem_range'.mpr ⟨(q - 393219) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 425987 with h9 | h9
  · exact List.all_eq_true.mp cB9 q (List.mem_range'.mpr ⟨(q - 409603) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 442371 with h10 | h10
  · exact List.all_eq_true.mp cB10 q (List.mem_range'.mpr ⟨(q - 425987) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 458755 with h11 | h11
  · exact List.all_eq_true.mp cB11 q (List.mem_range'.mpr ⟨(q - 442371) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 475139 with h12 | h12
  · exact List.all_eq_true.mp cB12 q (List.mem_range'.mpr ⟨(q - 458755) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 491523 with h13 | h13
  · exact List.all_eq_true.mp cB13 q (List.mem_range'.mpr ⟨(q - 475139) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 507907 with h14 | h14
  · exact List.all_eq_true.mp cB14 q (List.mem_range'.mpr ⟨(q - 491523) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB15 q (List.mem_range'.mpr ⟨(q - 507907) / 8, by omega, by omega⟩)

theorem dB1 (q : ℕ) (hlo : 524291 ≤ q) (hhi : q < 786435) (h8 : q % 8 = 3) :
    good q = true := by
  rcases Nat.lt_or_ge q 540675 with h0 | h0
  · exact List.all_eq_true.mp cB16 q (List.mem_range'.mpr ⟨(q - 524291) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 557059 with h1 | h1
  · exact List.all_eq_true.mp cB17 q (List.mem_range'.mpr ⟨(q - 540675) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 573443 with h2 | h2
  · exact List.all_eq_true.mp cB18 q (List.mem_range'.mpr ⟨(q - 557059) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 589827 with h3 | h3
  · exact List.all_eq_true.mp cB19 q (List.mem_range'.mpr ⟨(q - 573443) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 606211 with h4 | h4
  · exact List.all_eq_true.mp cB20 q (List.mem_range'.mpr ⟨(q - 589827) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 622595 with h5 | h5
  · exact List.all_eq_true.mp cB21 q (List.mem_range'.mpr ⟨(q - 606211) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 638979 with h6 | h6
  · exact List.all_eq_true.mp cB22 q (List.mem_range'.mpr ⟨(q - 622595) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 655363 with h7 | h7
  · exact List.all_eq_true.mp cB23 q (List.mem_range'.mpr ⟨(q - 638979) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 671747 with h8 | h8
  · exact List.all_eq_true.mp cB24 q (List.mem_range'.mpr ⟨(q - 655363) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 688131 with h9 | h9
  · exact List.all_eq_true.mp cB25 q (List.mem_range'.mpr ⟨(q - 671747) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 704515 with h10 | h10
  · exact List.all_eq_true.mp cB26 q (List.mem_range'.mpr ⟨(q - 688131) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 720899 with h11 | h11
  · exact List.all_eq_true.mp cB27 q (List.mem_range'.mpr ⟨(q - 704515) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 737283 with h12 | h12
  · exact List.all_eq_true.mp cB28 q (List.mem_range'.mpr ⟨(q - 720899) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 753667 with h13 | h13
  · exact List.all_eq_true.mp cB29 q (List.mem_range'.mpr ⟨(q - 737283) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 770051 with h14 | h14
  · exact List.all_eq_true.mp cB30 q (List.mem_range'.mpr ⟨(q - 753667) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB31 q (List.mem_range'.mpr ⟨(q - 770051) / 8, by omega, by omega⟩)

theorem dB2 (q : ℕ) (hlo : 786435 ≤ q) (hhi : q < 1048577) (h8 : q % 8 = 3) :
    good q = true := by
  rcases Nat.lt_or_ge q 802819 with h0 | h0
  · exact List.all_eq_true.mp cB32 q (List.mem_range'.mpr ⟨(q - 786435) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 819203 with h1 | h1
  · exact List.all_eq_true.mp cB33 q (List.mem_range'.mpr ⟨(q - 802819) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 835587 with h2 | h2
  · exact List.all_eq_true.mp cB34 q (List.mem_range'.mpr ⟨(q - 819203) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 851971 with h3 | h3
  · exact List.all_eq_true.mp cB35 q (List.mem_range'.mpr ⟨(q - 835587) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 868355 with h4 | h4
  · exact List.all_eq_true.mp cB36 q (List.mem_range'.mpr ⟨(q - 851971) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 884739 with h5 | h5
  · exact List.all_eq_true.mp cB37 q (List.mem_range'.mpr ⟨(q - 868355) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 901123 with h6 | h6
  · exact List.all_eq_true.mp cB38 q (List.mem_range'.mpr ⟨(q - 884739) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 917507 with h7 | h7
  · exact List.all_eq_true.mp cB39 q (List.mem_range'.mpr ⟨(q - 901123) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 933891 with h8 | h8
  · exact List.all_eq_true.mp cB40 q (List.mem_range'.mpr ⟨(q - 917507) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 950275 with h9 | h9
  · exact List.all_eq_true.mp cB41 q (List.mem_range'.mpr ⟨(q - 933891) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 966659 with h10 | h10
  · exact List.all_eq_true.mp cB42 q (List.mem_range'.mpr ⟨(q - 950275) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 983043 with h11 | h11
  · exact List.all_eq_true.mp cB43 q (List.mem_range'.mpr ⟨(q - 966659) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 999427 with h12 | h12
  · exact List.all_eq_true.mp cB44 q (List.mem_range'.mpr ⟨(q - 983043) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 1015811 with h13 | h13
  · exact List.all_eq_true.mp cB45 q (List.mem_range'.mpr ⟨(q - 999427) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 1032195 with h14 | h14
  · exact List.all_eq_true.mp cB46 q (List.mem_range'.mpr ⟨(q - 1015811) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cB47 q (List.mem_range'.mpr ⟨(q - 1032195) / 8, by omega, by omega⟩)

theorem dC0 (q : ℕ) (hlo : 262149 ≤ q) (hhi : q < 524293) (h8 : q % 8 = 5) :
    good q = true := by
  rcases Nat.lt_or_ge q 278533 with h0 | h0
  · exact List.all_eq_true.mp cC0 q (List.mem_range'.mpr ⟨(q - 262149) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 294917 with h1 | h1
  · exact List.all_eq_true.mp cC1 q (List.mem_range'.mpr ⟨(q - 278533) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 311301 with h2 | h2
  · exact List.all_eq_true.mp cC2 q (List.mem_range'.mpr ⟨(q - 294917) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 327685 with h3 | h3
  · exact List.all_eq_true.mp cC3 q (List.mem_range'.mpr ⟨(q - 311301) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 344069 with h4 | h4
  · exact List.all_eq_true.mp cC4 q (List.mem_range'.mpr ⟨(q - 327685) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 360453 with h5 | h5
  · exact List.all_eq_true.mp cC5 q (List.mem_range'.mpr ⟨(q - 344069) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 376837 with h6 | h6
  · exact List.all_eq_true.mp cC6 q (List.mem_range'.mpr ⟨(q - 360453) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 393221 with h7 | h7
  · exact List.all_eq_true.mp cC7 q (List.mem_range'.mpr ⟨(q - 376837) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 409605 with h8 | h8
  · exact List.all_eq_true.mp cC8 q (List.mem_range'.mpr ⟨(q - 393221) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 425989 with h9 | h9
  · exact List.all_eq_true.mp cC9 q (List.mem_range'.mpr ⟨(q - 409605) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 442373 with h10 | h10
  · exact List.all_eq_true.mp cC10 q (List.mem_range'.mpr ⟨(q - 425989) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 458757 with h11 | h11
  · exact List.all_eq_true.mp cC11 q (List.mem_range'.mpr ⟨(q - 442373) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 475141 with h12 | h12
  · exact List.all_eq_true.mp cC12 q (List.mem_range'.mpr ⟨(q - 458757) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 491525 with h13 | h13
  · exact List.all_eq_true.mp cC13 q (List.mem_range'.mpr ⟨(q - 475141) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 507909 with h14 | h14
  · exact List.all_eq_true.mp cC14 q (List.mem_range'.mpr ⟨(q - 491525) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cC15 q (List.mem_range'.mpr ⟨(q - 507909) / 8, by omega, by omega⟩)

theorem dC1 (q : ℕ) (hlo : 524293 ≤ q) (hhi : q < 786437) (h8 : q % 8 = 5) :
    good q = true := by
  rcases Nat.lt_or_ge q 540677 with h0 | h0
  · exact List.all_eq_true.mp cC16 q (List.mem_range'.mpr ⟨(q - 524293) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 557061 with h1 | h1
  · exact List.all_eq_true.mp cC17 q (List.mem_range'.mpr ⟨(q - 540677) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 573445 with h2 | h2
  · exact List.all_eq_true.mp cC18 q (List.mem_range'.mpr ⟨(q - 557061) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 589829 with h3 | h3
  · exact List.all_eq_true.mp cC19 q (List.mem_range'.mpr ⟨(q - 573445) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 606213 with h4 | h4
  · exact List.all_eq_true.mp cC20 q (List.mem_range'.mpr ⟨(q - 589829) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 622597 with h5 | h5
  · exact List.all_eq_true.mp cC21 q (List.mem_range'.mpr ⟨(q - 606213) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 638981 with h6 | h6
  · exact List.all_eq_true.mp cC22 q (List.mem_range'.mpr ⟨(q - 622597) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 655365 with h7 | h7
  · exact List.all_eq_true.mp cC23 q (List.mem_range'.mpr ⟨(q - 638981) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 671749 with h8 | h8
  · exact List.all_eq_true.mp cC24 q (List.mem_range'.mpr ⟨(q - 655365) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 688133 with h9 | h9
  · exact List.all_eq_true.mp cC25 q (List.mem_range'.mpr ⟨(q - 671749) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 704517 with h10 | h10
  · exact List.all_eq_true.mp cC26 q (List.mem_range'.mpr ⟨(q - 688133) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 720901 with h11 | h11
  · exact List.all_eq_true.mp cC27 q (List.mem_range'.mpr ⟨(q - 704517) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 737285 with h12 | h12
  · exact List.all_eq_true.mp cC28 q (List.mem_range'.mpr ⟨(q - 720901) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 753669 with h13 | h13
  · exact List.all_eq_true.mp cC29 q (List.mem_range'.mpr ⟨(q - 737285) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 770053 with h14 | h14
  · exact List.all_eq_true.mp cC30 q (List.mem_range'.mpr ⟨(q - 753669) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cC31 q (List.mem_range'.mpr ⟨(q - 770053) / 8, by omega, by omega⟩)

theorem dC2 (q : ℕ) (hlo : 786437 ≤ q) (hhi : q < 1048577) (h8 : q % 8 = 5) :
    good q = true := by
  rcases Nat.lt_or_ge q 802821 with h0 | h0
  · exact List.all_eq_true.mp cC32 q (List.mem_range'.mpr ⟨(q - 786437) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 819205 with h1 | h1
  · exact List.all_eq_true.mp cC33 q (List.mem_range'.mpr ⟨(q - 802821) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 835589 with h2 | h2
  · exact List.all_eq_true.mp cC34 q (List.mem_range'.mpr ⟨(q - 819205) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 851973 with h3 | h3
  · exact List.all_eq_true.mp cC35 q (List.mem_range'.mpr ⟨(q - 835589) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 868357 with h4 | h4
  · exact List.all_eq_true.mp cC36 q (List.mem_range'.mpr ⟨(q - 851973) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 884741 with h5 | h5
  · exact List.all_eq_true.mp cC37 q (List.mem_range'.mpr ⟨(q - 868357) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 901125 with h6 | h6
  · exact List.all_eq_true.mp cC38 q (List.mem_range'.mpr ⟨(q - 884741) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 917509 with h7 | h7
  · exact List.all_eq_true.mp cC39 q (List.mem_range'.mpr ⟨(q - 901125) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 933893 with h8 | h8
  · exact List.all_eq_true.mp cC40 q (List.mem_range'.mpr ⟨(q - 917509) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 950277 with h9 | h9
  · exact List.all_eq_true.mp cC41 q (List.mem_range'.mpr ⟨(q - 933893) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 966661 with h10 | h10
  · exact List.all_eq_true.mp cC42 q (List.mem_range'.mpr ⟨(q - 950277) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 983045 with h11 | h11
  · exact List.all_eq_true.mp cC43 q (List.mem_range'.mpr ⟨(q - 966661) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 999429 with h12 | h12
  · exact List.all_eq_true.mp cC44 q (List.mem_range'.mpr ⟨(q - 983045) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 1015813 with h13 | h13
  · exact List.all_eq_true.mp cC45 q (List.mem_range'.mpr ⟨(q - 999429) / 8, by omega, by omega⟩)
  rcases Nat.lt_or_ge q 1032197 with h14 | h14
  · exact List.all_eq_true.mp cC46 q (List.mem_range'.mpr ⟨(q - 1015813) / 8, by omega, by omega⟩)
  exact List.all_eq_true.mp cC47 q (List.mem_range'.mpr ⟨(q - 1032197) / 8, by omega, by omega⟩)

theorem all_good (q : ℕ) (hlo : 262144 < q) (hhi : q ≤ 1048576) (h8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5) :
    good q = true := by
  rcases h8 with h8 | h8 | h8
  · rcases Nat.lt_or_ge q 524289 with g0 | g0
    · exact dA0 q (by omega) g0 h8
    rcases Nat.lt_or_ge q 786433 with g1 | g1
    · exact dA1 q (by omega) g1 h8
    exact dA2 q (by omega) (by omega) h8
  · rcases Nat.lt_or_ge q 524291 with g0 | g0
    · exact dB0 q (by omega) g0 h8
    rcases Nat.lt_or_ge q 786435 with g1 | g1
    · exact dB1 q (by omega) g1 h8
    exact dB2 q (by omega) (by omega) h8
  · rcases Nat.lt_or_ge q 524293 with g0 | g0
    · exact dC0 q (by omega) g0 h8
    rcases Nat.lt_or_ge q 786437 with g1 | g1
    · exact dC1 q (by omega) g1 h8
    exact dC2 q (by omega) (by omega) h8

end WiefH1

theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_mo_509986_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1
  intro q hlo hhi _ h8 hdvd
  have h1 : 1 ≤ 2 ^ (q - 1) := Nat.one_le_two_pow
  have hq2 : 1 < q ^ 2 := by
    first
      | exact Nat.one_lt_pow two_ne_zero (by omega)
      | (rw [pow_two]; nlinarith)
  have hm : 2 ^ (q - 1) % q ^ 2 = 1 := by
    first
      | (obtain ⟨c, hc⟩ := hdvd
         have e : 2 ^ (q - 1) = 1 + q ^ 2 * c := by omega
         rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq2])
      | (have h := (Nat.modEq_iff_dvd' h1).mpr hdvd
         unfold Nat.ModEq at h
         rw [Nat.mod_eq_of_lt hq2] at h
         exact h.symm)
  have hg : WiefH1.good q = true := WiefH1.all_good q hlo hhi h8
  first
    | simp [WiefH1.good, hm] at hg
    | (rw [WiefH1.good, hm] at hg
       exact absurd hg (by decide))
