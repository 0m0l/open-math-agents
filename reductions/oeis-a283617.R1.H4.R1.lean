import OMAReductions.R_oeis_a283617_R1
import Mathlib

/-
  Explicit witnesses for n ≤ 150 of H4 of oeis-a283617.R1; excluded cases are contradictory.
  The leftover is the same statement for n > 150.
-/

namespace OMA.R_oeis_a283617_R1_H4_R1

private theorem exists_0 (hc : 0%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=0) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=0) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=0 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_1 (hc : 1%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=1) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=1) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=1 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_2 (hc : 2%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=2) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=2) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=2 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_3 (hc : 3%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=3) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=3) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=3 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_4 (hc : 4%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=4) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=4) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=4 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_5 (hc : 5%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=5) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=5) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=5 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_6 (hc : 6%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=6) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=6) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=6 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_7 (hc : 7%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=7) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=7) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=7 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_8 (hc : 8%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=8) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=8) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=8 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_9 (hc : 9%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=9) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=9) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=9 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_10 (hc : 10%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=10) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=10) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=10 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_11 (hc : 11%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=11) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=11) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=11 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_12 (hc : 12%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=12) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=12) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=12 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_13 (hc : 13%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=13) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=13) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=13 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_14 (hc : 14%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=14) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=14) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=14 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 3, by norm_num, by norm_num⟩ h5
private theorem exists_15 (hc : 15%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=15) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=15) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=15 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_16 (hc : 16%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=16) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=16) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=16 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_17 (hc : 17%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=17) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=17) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=17 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_18 (hc : 18%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=18) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=18) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=18 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_19 (hc : 19%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=19) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=19) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=19 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_20 (hc : 20%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=20) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=20) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=20 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_21 (hc : 21%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=21) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=21) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=21 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_22 (hc : 22%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=22) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=22) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=22 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_23 (hc : 23%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=23) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=23) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=23 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_24 (hc : 24%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=24) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=24) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=24 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_25 (hc : 25%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=25) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=25) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=25 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_26 (hc : 26%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=26) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=26) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=26 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_27 (hc : 27%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=27) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=27) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=27 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_28 (hc : 28%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=28) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=28) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=28 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_29 (hc : 29%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=29) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=29) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=29 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_30 (hc : 30%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=30) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=30) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=30 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 5, by norm_num, by norm_num⟩ h5
private theorem exists_31 (hc : 31%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=31) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=31) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=31 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_32 (hc : 32%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=32) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=32) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=32 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_33 (hc : 33%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=33) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=33) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=33 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_34 (hc : 34%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=34) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=34) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=34 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_35 (hc : 35%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=35) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=35) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=35 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_36 (hc : 36%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=36) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=36) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=36 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_37 (hc : 37%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=37) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=37) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=37 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_38 (hc : 38%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=38) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=38) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=38 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_39 (hc : 39%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=39) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=39) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=39 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_40 (hc : 40%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=40) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=40) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=40 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_41 (hc : 41%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=41) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=41) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=41 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_42 (hc : 42%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=42) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=42) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=42 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_43 (hc : 43%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=43) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=43) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=43 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_44 (hc : 44%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=44) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=44) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=44 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_45 (hc : 45%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=45) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=45) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=45 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_46 (hc : 46%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=46) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=46) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=46 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 1, by norm_num, by norm_num⟩ h5
private theorem exists_47 (hc : 47%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=47) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=47) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=47 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_48 (hc : 48%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=48) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=48) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=48 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_49 (hc : 49%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=49) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=49) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=49 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_50 (hc : 50%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=50) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=50) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=50 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_51 (hc : 51%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=51) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=51) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=51 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_52 (hc : 52%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=52) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=52) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=52 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_53 (hc : 53%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=53) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=53) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=53 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_54 (hc : 54%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=54) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=54) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=54 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_55 (hc : 55%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=55) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=55) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=55 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_56 (hc : 56%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=56) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=56) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=56 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_57 (hc : 57%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=57) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=57) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=57 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_58 (hc : 58%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=58) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=58) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=58 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_59 (hc : 59%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=59) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=59) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=59 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_60 (hc : 60%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=60) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=60) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=60 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_61 (hc : 61%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=61) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=61) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=61 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_62 (hc : 62%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=62) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=62) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=62 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-3 : ℤ), 0, 2, 7, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 (hc : 63%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=63) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=63) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=63 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_64 (hc : 64%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=64) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=64) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=64 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_65 (hc : 65%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=65) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=65) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=65 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_66 (hc : 66%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=66) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=66) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=66 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_67 (hc : 67%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=67) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=67) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=67 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_68 (hc : 68%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=68) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=68) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=68 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_69 (hc : 69%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=69) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=69) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=69 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_70 (hc : 70%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=70) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=70) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=70 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_71 (hc : 71%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=71) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=71) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=71 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_72 (hc : 72%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=72) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=72) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=72 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_73 (hc : 73%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=73) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=73) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=73 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_74 (hc : 74%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=74) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=74) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=74 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_75 (hc : 75%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=75) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=75) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=75 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_76 (hc : 76%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=76) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=76) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=76 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_77 (hc : 77%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=77) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=77) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=77 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_78 (hc : 78%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=78) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=78) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=78 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-6 : ℤ), 4, 5, 1, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 (hc : 79%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=79) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=79) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=79 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_80 (hc : 80%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=80) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=80) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=80 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_81 (hc : 81%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=81) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=81) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=81 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_82 (hc : 82%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=82) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=82) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=82 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_83 (hc : 83%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=83) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=83) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=83 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_84 (hc : 84%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=84) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=84) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=84 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_85 (hc : 85%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=85) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=85) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=85 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_86 (hc : 86%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=86) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=86) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=86 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_87 (hc : 87%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=87) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=87) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=87 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_88 (hc : 88%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=88) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=88) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=88 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_89 (hc : 89%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=89) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=89) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=89 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_90 (hc : 90%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=90) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=90) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=90 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_91 (hc : 91%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=91) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=91) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=91 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_92 (hc : 92%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=92) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=92) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=92 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_93 (hc : 93%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=93) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=93) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=93 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_94 (hc : 94%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=94) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=94) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=94 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨3, 7, by norm_num, by norm_num⟩ h5
private theorem exists_95 (hc : 95%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=95) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=95) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=95 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_96 (hc : 96%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=96) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=96) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=96 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_97 (hc : 97%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=97) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=97) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=97 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_98 (hc : 98%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=98) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=98) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=98 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_99 (hc : 99%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=99) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=99) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=99 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_100 (hc : 100%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=100) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=100) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=100 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_101 (hc : 101%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=101) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=101) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=101 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_102 (hc : 102%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=102) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=102) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=102 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_103 (hc : 103%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=103) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=103) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=103 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_104 (hc : 104%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=104) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=104) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=104 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_105 (hc : 105%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=105) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=105) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=105 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_106 (hc : 106%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=106) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=106) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=106 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_107 (hc : 107%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=107) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=107) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=107 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_108 (hc : 108%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=108) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=108) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=108 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_109 (hc : 109%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=109) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=109) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=109 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_110 (hc : 110%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=110) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=110) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=110 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨1, 10, by norm_num, by norm_num⟩ h10
private theorem exists_111 (hc : 111%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=111) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=111) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=111 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_112 (hc : 112%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=112) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=112) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=112 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_113 (hc : 113%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=113) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=113) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=113 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_114 (hc : 114%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=114) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=114) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=114 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_115 (hc : 115%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=115) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=115) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=115 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_116 (hc : 116%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=116) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=116) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=116 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_117 (hc : 117%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=117) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=117) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=117 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_118 (hc : 118%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=118) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=118) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=118 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_119 (hc : 119%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=119) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=119) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=119 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_120 (hc : 120%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=120) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=120) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=120 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_121 (hc : 121%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=121) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=121) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=121 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_122 (hc : 122%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=122) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=122) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=122 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_123 (hc : 123%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=123) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=123) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=123 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_124 (hc : 124%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=124) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=124) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=124 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_125 (hc : 125%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=125) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=125) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=125 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_126 (hc : 126%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=126) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=126) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=126 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd ⟨5, 1, by norm_num, by norm_num⟩ h5
private theorem exists_127 (hc : 127%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=127) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=127) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=127 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_128 (hc : 128%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=128) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=128) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=128 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_129 (hc : 129%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=129) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=129) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=129 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_130 (hc : 130%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=130) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=130) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=130 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_131 (hc : 131%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=131) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=131) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=131 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_132 (hc : 132%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=132) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=132) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=132 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_133 (hc : 133%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=133) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=133) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=133 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_134 (hc : 134%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=134) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=134) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=134 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_135 (hc : 135%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=135) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=135) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=135 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_136 (hc : 136%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=136) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=136) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=136 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_137 (hc : 137%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=137) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=137) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=137 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_138 (hc : 138%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=138) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=138) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=138 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_139 (hc : 139%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=139) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=139) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=139 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_140 (hc : 140%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=140) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=140) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=140 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_141 (hc : 141%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=141) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=141) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=141 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_142 (hc : 142%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=142) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=142) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=142 ∧ x^3+19*y^3+19*z^3=s^3 :=
  ⟨(-10 : ℤ), (-4 : ℤ), 1, 5, (-13 : ℤ), by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 (hc : 143%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=143) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=143) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=143 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_144 (hc : 144%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=144) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=144) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=144 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_145 (hc : 145%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=145) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=145) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=145 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_146 (hc : 146%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=146) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=146) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=146 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_147 (hc : 147%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=147) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=147) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=147 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_148 (hc : 148%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=148) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=148) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=148 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_149 (hc : 149%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=149) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=149) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=149 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_150 (hc : 150%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=150) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=150) : ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=150 ∧ x^3+19*y^3+19*z^3=s^3 :=
  absurd hc (by decide)
private theorem exists_block_0_19 (n : ℕ) (hlo : 0 ≤ n) (hhi : n ≤ 19) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_0 hc h5 h10
  · exact exists_1 hc h5 h10
  · exact exists_2 hc h5 h10
  · exact exists_3 hc h5 h10
  · exact exists_4 hc h5 h10
  · exact exists_5 hc h5 h10
  · exact exists_6 hc h5 h10
  · exact exists_7 hc h5 h10
  · exact exists_8 hc h5 h10
  · exact exists_9 hc h5 h10
  · exact exists_10 hc h5 h10
  · exact exists_11 hc h5 h10
  · exact exists_12 hc h5 h10
  · exact exists_13 hc h5 h10
  · exact exists_14 hc h5 h10
  · exact exists_15 hc h5 h10
  · exact exists_16 hc h5 h10
  · exact exists_17 hc h5 h10
  · exact exists_18 hc h5 h10
  · exact exists_19 hc h5 h10
private theorem exists_block_20_39 (n : ℕ) (hlo : 20 ≤ n) (hhi : n ≤ 39) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_20 hc h5 h10
  · exact exists_21 hc h5 h10
  · exact exists_22 hc h5 h10
  · exact exists_23 hc h5 h10
  · exact exists_24 hc h5 h10
  · exact exists_25 hc h5 h10
  · exact exists_26 hc h5 h10
  · exact exists_27 hc h5 h10
  · exact exists_28 hc h5 h10
  · exact exists_29 hc h5 h10
  · exact exists_30 hc h5 h10
  · exact exists_31 hc h5 h10
  · exact exists_32 hc h5 h10
  · exact exists_33 hc h5 h10
  · exact exists_34 hc h5 h10
  · exact exists_35 hc h5 h10
  · exact exists_36 hc h5 h10
  · exact exists_37 hc h5 h10
  · exact exists_38 hc h5 h10
  · exact exists_39 hc h5 h10
private theorem exists_block_40_59 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 59) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_40 hc h5 h10
  · exact exists_41 hc h5 h10
  · exact exists_42 hc h5 h10
  · exact exists_43 hc h5 h10
  · exact exists_44 hc h5 h10
  · exact exists_45 hc h5 h10
  · exact exists_46 hc h5 h10
  · exact exists_47 hc h5 h10
  · exact exists_48 hc h5 h10
  · exact exists_49 hc h5 h10
  · exact exists_50 hc h5 h10
  · exact exists_51 hc h5 h10
  · exact exists_52 hc h5 h10
  · exact exists_53 hc h5 h10
  · exact exists_54 hc h5 h10
  · exact exists_55 hc h5 h10
  · exact exists_56 hc h5 h10
  · exact exists_57 hc h5 h10
  · exact exists_58 hc h5 h10
  · exact exists_59 hc h5 h10
private theorem exists_block_60_79 (n : ℕ) (hlo : 60 ≤ n) (hhi : n ≤ 79) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_60 hc h5 h10
  · exact exists_61 hc h5 h10
  · exact exists_62 hc h5 h10
  · exact exists_63 hc h5 h10
  · exact exists_64 hc h5 h10
  · exact exists_65 hc h5 h10
  · exact exists_66 hc h5 h10
  · exact exists_67 hc h5 h10
  · exact exists_68 hc h5 h10
  · exact exists_69 hc h5 h10
  · exact exists_70 hc h5 h10
  · exact exists_71 hc h5 h10
  · exact exists_72 hc h5 h10
  · exact exists_73 hc h5 h10
  · exact exists_74 hc h5 h10
  · exact exists_75 hc h5 h10
  · exact exists_76 hc h5 h10
  · exact exists_77 hc h5 h10
  · exact exists_78 hc h5 h10
  · exact exists_79 hc h5 h10
private theorem exists_block_80_99 (n : ℕ) (hlo : 80 ≤ n) (hhi : n ≤ 99) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_80 hc h5 h10
  · exact exists_81 hc h5 h10
  · exact exists_82 hc h5 h10
  · exact exists_83 hc h5 h10
  · exact exists_84 hc h5 h10
  · exact exists_85 hc h5 h10
  · exact exists_86 hc h5 h10
  · exact exists_87 hc h5 h10
  · exact exists_88 hc h5 h10
  · exact exists_89 hc h5 h10
  · exact exists_90 hc h5 h10
  · exact exists_91 hc h5 h10
  · exact exists_92 hc h5 h10
  · exact exists_93 hc h5 h10
  · exact exists_94 hc h5 h10
  · exact exists_95 hc h5 h10
  · exact exists_96 hc h5 h10
  · exact exists_97 hc h5 h10
  · exact exists_98 hc h5 h10
  · exact exists_99 hc h5 h10
private theorem exists_block_100_119 (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 119) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_100 hc h5 h10
  · exact exists_101 hc h5 h10
  · exact exists_102 hc h5 h10
  · exact exists_103 hc h5 h10
  · exact exists_104 hc h5 h10
  · exact exists_105 hc h5 h10
  · exact exists_106 hc h5 h10
  · exact exists_107 hc h5 h10
  · exact exists_108 hc h5 h10
  · exact exists_109 hc h5 h10
  · exact exists_110 hc h5 h10
  · exact exists_111 hc h5 h10
  · exact exists_112 hc h5 h10
  · exact exists_113 hc h5 h10
  · exact exists_114 hc h5 h10
  · exact exists_115 hc h5 h10
  · exact exists_116 hc h5 h10
  · exact exists_117 hc h5 h10
  · exact exists_118 hc h5 h10
  · exact exists_119 hc h5 h10
private theorem exists_block_120_139 (n : ℕ) (hlo : 120 ≤ n) (hhi : n ≤ 139) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_120 hc h5 h10
  · exact exists_121 hc h5 h10
  · exact exists_122 hc h5 h10
  · exact exists_123 hc h5 h10
  · exact exists_124 hc h5 h10
  · exact exists_125 hc h5 h10
  · exact exists_126 hc h5 h10
  · exact exists_127 hc h5 h10
  · exact exists_128 hc h5 h10
  · exact exists_129 hc h5 h10
  · exact exists_130 hc h5 h10
  · exact exists_131 hc h5 h10
  · exact exists_132 hc h5 h10
  · exact exists_133 hc h5 h10
  · exact exists_134 hc h5 h10
  · exact exists_135 hc h5 h10
  · exact exists_136 hc h5 h10
  · exact exists_137 hc h5 h10
  · exact exists_138 hc h5 h10
  · exact exists_139 hc h5 h10
private theorem exists_block_140_150 (n : ℕ) (hlo : 140 ≤ n) (hhi : n ≤ 150) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  interval_cases n
  · exact exists_140 hc h5 h10
  · exact exists_141 hc h5 h10
  · exact exists_142 hc h5 h10
  · exact exists_143 hc h5 h10
  · exact exists_144 hc h5 h10
  · exact exists_145 hc h5 h10
  · exact exists_146 hc h5 h10
  · exact exists_147 hc h5 h10
  · exact exists_148 hc h5 h10
  · exact exists_149 hc h5 h10
  · exact exists_150 hc h5 h10

private theorem exists_of_range (n : ℕ) (hlo : 0 ≤ n) (hN : n ≤ 150) (hc : n%16=14) (h5 : ¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) (h10 : ¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) :
    ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3 := by
  rcases Nat.lt_or_ge n 20 with h20 | h20
  · exact exists_block_0_19 n hlo (Nat.lt_succ_iff.mp h20) hc h5 h10
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact exists_block_20_39 n h20 (Nat.lt_succ_iff.mp h40) hc h5 h10
  rcases Nat.lt_or_ge n 60 with h60 | h60
  · exact exists_block_40_59 n h40 (Nat.lt_succ_iff.mp h60) hc h5 h10
  rcases Nat.lt_or_ge n 80 with h80 | h80
  · exact exists_block_60_79 n h60 (Nat.lt_succ_iff.mp h80) hc h5 h10
  rcases Nat.lt_or_ge n 100 with h100 | h100
  · exact exists_block_80_99 n h80 (Nat.lt_succ_iff.mp h100) hc h5 h10
  rcases Nat.lt_or_ge n 120 with h120 | h120
  · exact exists_block_100_119 n h100 (Nat.lt_succ_iff.mp h120) hc h5 h10
  rcases Nat.lt_or_ge n 140 with h140 | h140
  · exact exists_block_120_139 n h120 (Nat.lt_succ_iff.mp h140) hc h5 h10
  exact exists_block_140_150 n h140 hN hc h5 h10

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n%16=14 → (¬ ∃ t w : ℤ, 0<w ∧ 5*t^2+w^2=n) → (¬ ∃ t w : ℤ, 0<w ∧ 10*t^2+w^2=n) → ∃ x y z w s : ℤ, 0<w ∧ x^2+y^2+z^2+w^2=n ∧ x^3+19*y^3+19*z^3=s^3

theorem H1_holds : H1 := by
  intro n hN hc h5 h10
  exact exists_of_range n (Nat.zero_le n) hN hc h5 h10

theorem main : H1 → H2 → OMA.R_oeis_a283617_R1.H4 := by
  intro h1 h2 n hc h5 h10
  rcases Nat.lt_or_ge 150 n with h | h
  · exact h2 n h hc h5 h10
  · exact h1 n h hc h5 h10

end OMA.R_oeis_a283617_R1_H4_R1
