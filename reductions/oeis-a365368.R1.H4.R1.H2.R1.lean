import OMAReductions.R_oeis_a365368_R1_H4_R1
import Mathlib

/-
  Every n ≤ 1691 satisfies the leftover claim H2 of oeis-a365368.R1.H4.R1, by explicit witnesses.
  The leftover is every n > 1691.
-/

namespace OMA.R_oeis_a365368_R1_H4_R1_H2_R1

open OMA.S_oeis_a365368

private theorem exists_1 (hc0 : 1 ≤ 1) (hc1 : 1 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1 k = m ∧ ((1:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_2 (hc0 : 1 ≤ 2) (hc1 : 2 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 2 k = m ∧ ((2:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_3 (hc0 : 1 ≤ 3) (hc1 : 3 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 3 k = m ∧ ((3:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_4 (hc0 : 1 ≤ 4) (hc1 : 4 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 4 k = m ∧ ((4:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_5 (hc0 : 1 ≤ 5) (hc1 : 5 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 5 k = m ∧ ((5:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_6 (hc0 : 1 ≤ 6) (hc1 : 6 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 6 k = m ∧ ((6:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_7 (hc0 : 1 ≤ 7) (hc1 : 7 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 7 k = m ∧ ((7:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_8 (hc0 : 1 ≤ 8) (hc1 : 8 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 8 k = m ∧ ((8:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_9 (hc0 : 1 ≤ 9) (hc1 : 9 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 9 k = m ∧ ((9:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_10 (hc0 : 1 ≤ 10) (hc1 : 10 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 10 k = m ∧ ((10:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_11 (hc0 : 1 ≤ 11) (hc1 : 11 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 11 k = m ∧ ((11:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_12 (hc0 : 1 ≤ 12) (hc1 : 12 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 12 k = m ∧ ((12:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_13 (hc0 : 1 ≤ 13) (hc1 : 13 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 13 k = m ∧ ((13:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_14 (hc0 : 1 ≤ 14) (hc1 : 14 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 14 k = m ∧ ((14:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_15 (hc0 : 1 ≤ 15) (hc1 : 15 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 15 k = m ∧ ((15:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_16 (hc0 : 1 ≤ 16) (hc1 : 16 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 16 k = m ∧ ((16:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_17 (hc0 : 1 ≤ 17) (hc1 : 17 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 17 k = m ∧ ((17:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_18 (hc0 : 1 ≤ 18) (hc1 : 18 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 18 k = m ∧ ((18:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_19 (hc0 : 1 ≤ 19) (hc1 : 19 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 19 k = m ∧ ((19:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_20 (hc0 : 1 ≤ 20) (hc1 : 20 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 20 k = m ∧ ((20:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_21 (hc0 : 1 ≤ 21) (hc1 : 21 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 21 k = m ∧ ((21:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_22 (hc0 : 1 ≤ 22) (hc1 : 22 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 22 k = m ∧ ((22:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_23 (hc0 : 1 ≤ 23) (hc1 : 23 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 23 k = m ∧ ((23:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_24 (hc0 : 1 ≤ 24) (hc1 : 24 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 24 k = m ∧ ((24:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_25 (hc0 : 1 ≤ 25) (hc1 : 25 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 25 k = m ∧ ((25:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_26 (hc0 : 1 ≤ 26) (hc1 : 26 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 26 k = m ∧ ((26:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_27 (hc0 : 1 ≤ 27) (hc1 : 27 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 27 k = m ∧ ((27:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_28 (hc0 : 1 ≤ 28) (hc1 : 28 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 28 k = m ∧ ((28:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_29 (hc0 : 1 ≤ 29) (hc1 : 29 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 29 k = m ∧ ((29:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_30 (hc0 : 1 ≤ 30) (hc1 : 30 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 30 k = m ∧ ((30:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_31 (hc0 : 1 ≤ 31) (hc1 : 31 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 31 k = m ∧ ((31:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_32 (hc0 : 1 ≤ 32) (hc1 : 32 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 32 k = m ∧ ((32:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_33 (hc0 : 1 ≤ 33) (hc1 : 33 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 33 k = m ∧ ((33:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_34 (hc0 : 1 ≤ 34) (hc1 : 34 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 34 k = m ∧ ((34:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_35 (hc0 : 1 ≤ 35) (hc1 : 35 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 35 k = m ∧ ((35:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_36 (hc0 : 1 ≤ 36) (hc1 : 36 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 36 k = m ∧ ((36:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_37 (hc0 : 1 ≤ 37) (hc1 : 37 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 37 k = m ∧ ((37:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_38 (hc0 : 1 ≤ 38) (hc1 : 38 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 38 k = m ∧ ((38:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_39 (hc0 : 1 ≤ 39) (hc1 : 39 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 39 k = m ∧ ((39:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_40 (hc0 : 1 ≤ 40) (hc1 : 40 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 40 k = m ∧ ((40:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_41 (hc0 : 1 ≤ 41) (hc1 : 41 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 41 k = m ∧ ((41:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_42 (hc0 : 1 ≤ 42) (hc1 : 42 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 42 k = m ∧ ((42:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_43 (hc0 : 1 ≤ 43) (hc1 : 43 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 43 k = m ∧ ((43:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_44 (hc0 : 1 ≤ 44) (hc1 : 44 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 44 k = m ∧ ((44:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_45 (hc0 : 1 ≤ 45) (hc1 : 45 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 45 k = m ∧ ((45:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_46 (hc0 : 1 ≤ 46) (hc1 : 46 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 46 k = m ∧ ((46:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_47 (hc0 : 1 ≤ 47) (hc1 : 47 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 47 k = m ∧ ((47:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_48 (hc0 : 1 ≤ 48) (hc1 : 48 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 48 k = m ∧ ((48:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_49 (hc0 : 1 ≤ 49) (hc1 : 49 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 49 k = m ∧ ((49:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_50 (hc0 : 1 ≤ 50) (hc1 : 50 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 50 k = m ∧ ((50:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_51 (hc0 : 1 ≤ 51) (hc1 : 51 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 51 k = m ∧ ((51:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_52 (hc0 : 1 ≤ 52) (hc1 : 52 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 52 k = m ∧ ((52:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_53 (hc0 : 1 ≤ 53) (hc1 : 53 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 53 k = m ∧ ((53:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_54 (hc0 : 1 ≤ 54) (hc1 : 54 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 54 k = m ∧ ((54:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_55 (hc0 : 1 ≤ 55) (hc1 : 55 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 55 k = m ∧ ((55:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_56 (hc0 : 1 ≤ 56) (hc1 : 56 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 56 k = m ∧ ((56:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_57 (hc0 : 1 ≤ 57) (hc1 : 57 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 57 k = m ∧ ((57:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_58 (hc0 : 1 ≤ 58) (hc1 : 58 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 58 k = m ∧ ((58:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_59 (hc0 : 1 ≤ 59) (hc1 : 59 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 59 k = m ∧ ((59:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_60 (hc0 : 1 ≤ 60) (hc1 : 60 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 60 k = m ∧ ((60:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_61 (hc0 : 1 ≤ 61) (hc1 : 61 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 61 k = m ∧ ((61:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_62 (hc0 : 1 ≤ 62) (hc1 : 62 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 62 k = m ∧ ((62:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_63 (hc0 : 1 ≤ 63) (hc1 : 63 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 63 k = m ∧ ((63:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_64 (hc0 : 1 ≤ 64) (hc1 : 64 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 64 k = m ∧ ((64:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_65 (hc0 : 1 ≤ 65) (hc1 : 65 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 65 k = m ∧ ((65:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_66 (hc0 : 1 ≤ 66) (hc1 : 66 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 66 k = m ∧ ((66:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_67 (hc0 : 1 ≤ 67) (hc1 : 67 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 67 k = m ∧ ((67:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_68 (hc0 : 1 ≤ 68) (hc1 : 68 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 68 k = m ∧ ((68:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_69 (hc0 : 1 ≤ 69) (hc1 : 69 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 69 k = m ∧ ((69:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_70 (hc0 : 1 ≤ 70) (hc1 : 70 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 70 k = m ∧ ((70:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_71 (hc0 : 1 ≤ 71) (hc1 : 71 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 71 k = m ∧ ((71:ℕ) : ℤ) < m :=
  by exact ⟨6, by norm_num, 1520, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_72 (hc0 : 1 ≤ 72) (hc1 : 72 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 72 k = m ∧ ((72:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_73 (hc0 : 1 ≤ 73) (hc1 : 73 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 73 k = m ∧ ((73:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_74 (hc0 : 1 ≤ 74) (hc1 : 74 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 74 k = m ∧ ((74:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_75 (hc0 : 1 ≤ 75) (hc1 : 75 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 75 k = m ∧ ((75:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_76 (hc0 : 1 ≤ 76) (hc1 : 76 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 76 k = m ∧ ((76:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_77 (hc0 : 1 ≤ 77) (hc1 : 77 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 77 k = m ∧ ((77:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_78 (hc0 : 1 ≤ 78) (hc1 : 78 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 78 k = m ∧ ((78:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_79 (hc0 : 1 ≤ 79) (hc1 : 79 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 79 k = m ∧ ((79:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_80 (hc0 : 1 ≤ 80) (hc1 : 80 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 80 k = m ∧ ((80:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_81 (hc0 : 1 ≤ 81) (hc1 : 81 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 81 k = m ∧ ((81:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_82 (hc0 : 1 ≤ 82) (hc1 : 82 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 82 k = m ∧ ((82:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_83 (hc0 : 1 ≤ 83) (hc1 : 83 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 83 k = m ∧ ((83:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_84 (hc0 : 1 ≤ 84) (hc1 : 84 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 84 k = m ∧ ((84:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_85 (hc0 : 1 ≤ 85) (hc1 : 85 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 85 k = m ∧ ((85:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_86 (hc0 : 1 ≤ 86) (hc1 : 86 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 86 k = m ∧ ((86:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_87 (hc0 : 1 ≤ 87) (hc1 : 87 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 87 k = m ∧ ((87:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_88 (hc0 : 1 ≤ 88) (hc1 : 88 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 88 k = m ∧ ((88:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_89 (hc0 : 1 ≤ 89) (hc1 : 89 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 89 k = m ∧ ((89:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_90 (hc0 : 1 ≤ 90) (hc1 : 90 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 90 k = m ∧ ((90:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_91 (hc0 : 1 ≤ 91) (hc1 : 91 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 91 k = m ∧ ((91:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_92 (hc0 : 1 ≤ 92) (hc1 : 92 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 92 k = m ∧ ((92:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_93 (hc0 : 1 ≤ 93) (hc1 : 93 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 93 k = m ∧ ((93:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_94 (hc0 : 1 ≤ 94) (hc1 : 94 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 94 k = m ∧ ((94:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_95 (hc0 : 1 ≤ 95) (hc1 : 95 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 95 k = m ∧ ((95:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_96 (hc0 : 1 ≤ 96) (hc1 : 96 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 96 k = m ∧ ((96:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_97 (hc0 : 1 ≤ 97) (hc1 : 97 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 97 k = m ∧ ((97:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_98 (hc0 : 1 ≤ 98) (hc1 : 98 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 98 k = m ∧ ((98:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_99 (hc0 : 1 ≤ 99) (hc1 : 99 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 99 k = m ∧ ((99:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_100 (hc0 : 1 ≤ 100) (hc1 : 100 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 100 k = m ∧ ((100:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_101 (hc0 : 1 ≤ 101) (hc1 : 101 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 101 k = m ∧ ((101:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_102 (hc0 : 1 ≤ 102) (hc1 : 102 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 102 k = m ∧ ((102:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_103 (hc0 : 1 ≤ 103) (hc1 : 103 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 103 k = m ∧ ((103:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_104 (hc0 : 1 ≤ 104) (hc1 : 104 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 104 k = m ∧ ((104:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_105 (hc0 : 1 ≤ 105) (hc1 : 105 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 105 k = m ∧ ((105:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_106 (hc0 : 1 ≤ 106) (hc1 : 106 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 106 k = m ∧ ((106:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_107 (hc0 : 1 ≤ 107) (hc1 : 107 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 107 k = m ∧ ((107:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_108 (hc0 : 1 ≤ 108) (hc1 : 108 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 108 k = m ∧ ((108:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_109 (hc0 : 1 ≤ 109) (hc1 : 109 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 109 k = m ∧ ((109:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_110 (hc0 : 1 ≤ 110) (hc1 : 110 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 110 k = m ∧ ((110:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_111 (hc0 : 1 ≤ 111) (hc1 : 111 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 111 k = m ∧ ((111:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_112 (hc0 : 1 ≤ 112) (hc1 : 112 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 112 k = m ∧ ((112:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_113 (hc0 : 1 ≤ 113) (hc1 : 113 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 113 k = m ∧ ((113:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_114 (hc0 : 1 ≤ 114) (hc1 : 114 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 114 k = m ∧ ((114:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_115 (hc0 : 1 ≤ 115) (hc1 : 115 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 115 k = m ∧ ((115:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_116 (hc0 : 1 ≤ 116) (hc1 : 116 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 116 k = m ∧ ((116:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_117 (hc0 : 1 ≤ 117) (hc1 : 117 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 117 k = m ∧ ((117:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_118 (hc0 : 1 ≤ 118) (hc1 : 118 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 118 k = m ∧ ((118:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_119 (hc0 : 1 ≤ 119) (hc1 : 119 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 119 k = m ∧ ((119:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_120 (hc0 : 1 ≤ 120) (hc1 : 120 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 120 k = m ∧ ((120:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_121 (hc0 : 1 ≤ 121) (hc1 : 121 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 121 k = m ∧ ((121:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_122 (hc0 : 1 ≤ 122) (hc1 : 122 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 122 k = m ∧ ((122:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_123 (hc0 : 1 ≤ 123) (hc1 : 123 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 123 k = m ∧ ((123:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_124 (hc0 : 1 ≤ 124) (hc1 : 124 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 124 k = m ∧ ((124:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_125 (hc0 : 1 ≤ 125) (hc1 : 125 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 125 k = m ∧ ((125:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_126 (hc0 : 1 ≤ 126) (hc1 : 126 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 126 k = m ∧ ((126:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_127 (hc0 : 1 ≤ 127) (hc1 : 127 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 127 k = m ∧ ((127:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_128 (hc0 : 1 ≤ 128) (hc1 : 128 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 128 k = m ∧ ((128:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_129 (hc0 : 1 ≤ 129) (hc1 : 129 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 129 k = m ∧ ((129:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_130 (hc0 : 1 ≤ 130) (hc1 : 130 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 130 k = m ∧ ((130:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_131 (hc0 : 1 ≤ 131) (hc1 : 131 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 131 k = m ∧ ((131:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_132 (hc0 : 1 ≤ 132) (hc1 : 132 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 132 k = m ∧ ((132:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_133 (hc0 : 1 ≤ 133) (hc1 : 133 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 133 k = m ∧ ((133:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_134 (hc0 : 1 ≤ 134) (hc1 : 134 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 134 k = m ∧ ((134:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_135 (hc0 : 1 ≤ 135) (hc1 : 135 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 135 k = m ∧ ((135:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_136 (hc0 : 1 ≤ 136) (hc1 : 136 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 136 k = m ∧ ((136:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_137 (hc0 : 1 ≤ 137) (hc1 : 137 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 137 k = m ∧ ((137:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_138 (hc0 : 1 ≤ 138) (hc1 : 138 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 138 k = m ∧ ((138:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_139 (hc0 : 1 ≤ 139) (hc1 : 139 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 139 k = m ∧ ((139:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_140 (hc0 : 1 ≤ 140) (hc1 : 140 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 140 k = m ∧ ((140:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_141 (hc0 : 1 ≤ 141) (hc1 : 141 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 141 k = m ∧ ((141:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_142 (hc0 : 1 ≤ 142) (hc1 : 142 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 142 k = m ∧ ((142:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_143 (hc0 : 1 ≤ 143) (hc1 : 143 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 143 k = m ∧ ((143:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_144 (hc0 : 1 ≤ 144) (hc1 : 144 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 144 k = m ∧ ((144:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_145 (hc0 : 1 ≤ 145) (hc1 : 145 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 145 k = m ∧ ((145:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_146 (hc0 : 1 ≤ 146) (hc1 : 146 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 146 k = m ∧ ((146:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_147 (hc0 : 1 ≤ 147) (hc1 : 147 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 147 k = m ∧ ((147:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_148 (hc0 : 1 ≤ 148) (hc1 : 148 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 148 k = m ∧ ((148:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_149 (hc0 : 1 ≤ 149) (hc1 : 149 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 149 k = m ∧ ((149:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_150 (hc0 : 1 ≤ 150) (hc1 : 150 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 150 k = m ∧ ((150:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_151 (hc0 : 1 ≤ 151) (hc1 : 151 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 151 k = m ∧ ((151:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_152 (hc0 : 1 ≤ 152) (hc1 : 152 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 152 k = m ∧ ((152:ℕ) : ℤ) < m :=
  by exact ⟨6, by norm_num, 3255, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_153 (hc0 : 1 ≤ 153) (hc1 : 153 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 153 k = m ∧ ((153:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_154 (hc0 : 1 ≤ 154) (hc1 : 154 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 154 k = m ∧ ((154:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_155 (hc0 : 1 ≤ 155) (hc1 : 155 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 155 k = m ∧ ((155:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_156 (hc0 : 1 ≤ 156) (hc1 : 156 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 156 k = m ∧ ((156:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_157 (hc0 : 1 ≤ 157) (hc1 : 157 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 157 k = m ∧ ((157:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_158 (hc0 : 1 ≤ 158) (hc1 : 158 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 158 k = m ∧ ((158:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_159 (hc0 : 1 ≤ 159) (hc1 : 159 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 159 k = m ∧ ((159:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_160 (hc0 : 1 ≤ 160) (hc1 : 160 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 160 k = m ∧ ((160:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_161 (hc0 : 1 ≤ 161) (hc1 : 161 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 161 k = m ∧ ((161:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_162 (hc0 : 1 ≤ 162) (hc1 : 162 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 162 k = m ∧ ((162:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_163 (hc0 : 1 ≤ 163) (hc1 : 163 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 163 k = m ∧ ((163:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_164 (hc0 : 1 ≤ 164) (hc1 : 164 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 164 k = m ∧ ((164:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_165 (hc0 : 1 ≤ 165) (hc1 : 165 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 165 k = m ∧ ((165:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_166 (hc0 : 1 ≤ 166) (hc1 : 166 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 166 k = m ∧ ((166:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_167 (hc0 : 1 ≤ 167) (hc1 : 167 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 167 k = m ∧ ((167:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_168 (hc0 : 1 ≤ 168) (hc1 : 168 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 168 k = m ∧ ((168:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_169 (hc0 : 1 ≤ 169) (hc1 : 169 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 169 k = m ∧ ((169:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_170 (hc0 : 1 ≤ 170) (hc1 : 170 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 170 k = m ∧ ((170:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_171 (hc0 : 1 ≤ 171) (hc1 : 171 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 171 k = m ∧ ((171:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_172 (hc0 : 1 ≤ 172) (hc1 : 172 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 172 k = m ∧ ((172:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_173 (hc0 : 1 ≤ 173) (hc1 : 173 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 173 k = m ∧ ((173:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_174 (hc0 : 1 ≤ 174) (hc1 : 174 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 174 k = m ∧ ((174:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_175 (hc0 : 1 ≤ 175) (hc1 : 175 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 175 k = m ∧ ((175:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_176 (hc0 : 1 ≤ 176) (hc1 : 176 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 176 k = m ∧ ((176:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_177 (hc0 : 1 ≤ 177) (hc1 : 177 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 177 k = m ∧ ((177:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_178 (hc0 : 1 ≤ 178) (hc1 : 178 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 178 k = m ∧ ((178:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_179 (hc0 : 1 ≤ 179) (hc1 : 179 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 179 k = m ∧ ((179:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_180 (hc0 : 1 ≤ 180) (hc1 : 180 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 180 k = m ∧ ((180:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_181 (hc0 : 1 ≤ 181) (hc1 : 181 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 181 k = m ∧ ((181:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_182 (hc0 : 1 ≤ 182) (hc1 : 182 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 182 k = m ∧ ((182:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_183 (hc0 : 1 ≤ 183) (hc1 : 183 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 183 k = m ∧ ((183:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_184 (hc0 : 1 ≤ 184) (hc1 : 184 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 184 k = m ∧ ((184:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_185 (hc0 : 1 ≤ 185) (hc1 : 185 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 185 k = m ∧ ((185:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_186 (hc0 : 1 ≤ 186) (hc1 : 186 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 186 k = m ∧ ((186:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_187 (hc0 : 1 ≤ 187) (hc1 : 187 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 187 k = m ∧ ((187:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_188 (hc0 : 1 ≤ 188) (hc1 : 188 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 188 k = m ∧ ((188:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_189 (hc0 : 1 ≤ 189) (hc1 : 189 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 189 k = m ∧ ((189:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_190 (hc0 : 1 ≤ 190) (hc1 : 190 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 190 k = m ∧ ((190:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_191 (hc0 : 1 ≤ 191) (hc1 : 191 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 191 k = m ∧ ((191:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_192 (hc0 : 1 ≤ 192) (hc1 : 192 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 192 k = m ∧ ((192:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_193 (hc0 : 1 ≤ 193) (hc1 : 193 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 193 k = m ∧ ((193:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_194 (hc0 : 1 ≤ 194) (hc1 : 194 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 194 k = m ∧ ((194:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_195 (hc0 : 1 ≤ 195) (hc1 : 195 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 195 k = m ∧ ((195:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_196 (hc0 : 1 ≤ 196) (hc1 : 196 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 196 k = m ∧ ((196:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_197 (hc0 : 1 ≤ 197) (hc1 : 197 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 197 k = m ∧ ((197:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_198 (hc0 : 1 ≤ 198) (hc1 : 198 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 198 k = m ∧ ((198:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_199 (hc0 : 1 ≤ 199) (hc1 : 199 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 199 k = m ∧ ((199:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_200 (hc0 : 1 ≤ 200) (hc1 : 200 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 200 k = m ∧ ((200:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_201 (hc0 : 1 ≤ 201) (hc1 : 201 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 201 k = m ∧ ((201:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_202 (hc0 : 1 ≤ 202) (hc1 : 202 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 202 k = m ∧ ((202:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_203 (hc0 : 1 ≤ 203) (hc1 : 203 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 203 k = m ∧ ((203:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_204 (hc0 : 1 ≤ 204) (hc1 : 204 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 204 k = m ∧ ((204:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_205 (hc0 : 1 ≤ 205) (hc1 : 205 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 205 k = m ∧ ((205:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_206 (hc0 : 1 ≤ 206) (hc1 : 206 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 206 k = m ∧ ((206:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_207 (hc0 : 1 ≤ 207) (hc1 : 207 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 207 k = m ∧ ((207:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_208 (hc0 : 1 ≤ 208) (hc1 : 208 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 208 k = m ∧ ((208:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_209 (hc0 : 1 ≤ 209) (hc1 : 209 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 209 k = m ∧ ((209:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_210 (hc0 : 1 ≤ 210) (hc1 : 210 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 210 k = m ∧ ((210:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_211 (hc0 : 1 ≤ 211) (hc1 : 211 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 211 k = m ∧ ((211:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_212 (hc0 : 1 ≤ 212) (hc1 : 212 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 212 k = m ∧ ((212:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_213 (hc0 : 1 ≤ 213) (hc1 : 213 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 213 k = m ∧ ((213:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_214 (hc0 : 1 ≤ 214) (hc1 : 214 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 214 k = m ∧ ((214:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_215 (hc0 : 1 ≤ 215) (hc1 : 215 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 215 k = m ∧ ((215:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_216 (hc0 : 1 ≤ 216) (hc1 : 216 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 216 k = m ∧ ((216:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_217 (hc0 : 1 ≤ 217) (hc1 : 217 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 217 k = m ∧ ((217:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_218 (hc0 : 1 ≤ 218) (hc1 : 218 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 218 k = m ∧ ((218:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_219 (hc0 : 1 ≤ 219) (hc1 : 219 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 219 k = m ∧ ((219:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_220 (hc0 : 1 ≤ 220) (hc1 : 220 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 220 k = m ∧ ((220:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_221 (hc0 : 1 ≤ 221) (hc1 : 221 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 221 k = m ∧ ((221:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_222 (hc0 : 1 ≤ 222) (hc1 : 222 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 222 k = m ∧ ((222:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_223 (hc0 : 1 ≤ 223) (hc1 : 223 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 223 k = m ∧ ((223:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_224 (hc0 : 1 ≤ 224) (hc1 : 224 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 224 k = m ∧ ((224:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_225 (hc0 : 1 ≤ 225) (hc1 : 225 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 225 k = m ∧ ((225:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_226 (hc0 : 1 ≤ 226) (hc1 : 226 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 226 k = m ∧ ((226:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_227 (hc0 : 1 ≤ 227) (hc1 : 227 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 227 k = m ∧ ((227:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_228 (hc0 : 1 ≤ 228) (hc1 : 228 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 228 k = m ∧ ((228:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_229 (hc0 : 1 ≤ 229) (hc1 : 229 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 229 k = m ∧ ((229:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_230 (hc0 : 1 ≤ 230) (hc1 : 230 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 230 k = m ∧ ((230:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_231 (hc0 : 1 ≤ 231) (hc1 : 231 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 231 k = m ∧ ((231:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_232 (hc0 : 1 ≤ 232) (hc1 : 232 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 232 k = m ∧ ((232:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_233 (hc0 : 1 ≤ 233) (hc1 : 233 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 233 k = m ∧ ((233:ℕ) : ℤ) < m :=
  by exact ⟨5, by norm_num, 2995, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_234 (hc0 : 1 ≤ 234) (hc1 : 234 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 234 k = m ∧ ((234:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_235 (hc0 : 1 ≤ 235) (hc1 : 235 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 235 k = m ∧ ((235:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_236 (hc0 : 1 ≤ 236) (hc1 : 236 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 236 k = m ∧ ((236:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_237 (hc0 : 1 ≤ 237) (hc1 : 237 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 237 k = m ∧ ((237:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_238 (hc0 : 1 ≤ 238) (hc1 : 238 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 238 k = m ∧ ((238:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_239 (hc0 : 1 ≤ 239) (hc1 : 239 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 239 k = m ∧ ((239:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_240 (hc0 : 1 ≤ 240) (hc1 : 240 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 240 k = m ∧ ((240:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_241 (hc0 : 1 ≤ 241) (hc1 : 241 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 241 k = m ∧ ((241:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_242 (hc0 : 1 ≤ 242) (hc1 : 242 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 242 k = m ∧ ((242:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_243 (hc0 : 1 ≤ 243) (hc1 : 243 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 243 k = m ∧ ((243:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_244 (hc0 : 1 ≤ 244) (hc1 : 244 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 244 k = m ∧ ((244:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_245 (hc0 : 1 ≤ 245) (hc1 : 245 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 245 k = m ∧ ((245:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_246 (hc0 : 1 ≤ 246) (hc1 : 246 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 246 k = m ∧ ((246:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_247 (hc0 : 1 ≤ 247) (hc1 : 247 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 247 k = m ∧ ((247:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_248 (hc0 : 1 ≤ 248) (hc1 : 248 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 248 k = m ∧ ((248:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_249 (hc0 : 1 ≤ 249) (hc1 : 249 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 249 k = m ∧ ((249:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_250 (hc0 : 1 ≤ 250) (hc1 : 250 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 250 k = m ∧ ((250:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_251 (hc0 : 1 ≤ 251) (hc1 : 251 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 251 k = m ∧ ((251:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_252 (hc0 : 1 ≤ 252) (hc1 : 252 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 252 k = m ∧ ((252:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_253 (hc0 : 1 ≤ 253) (hc1 : 253 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 253 k = m ∧ ((253:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_254 (hc0 : 1 ≤ 254) (hc1 : 254 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 254 k = m ∧ ((254:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_255 (hc0 : 1 ≤ 255) (hc1 : 255 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 255 k = m ∧ ((255:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_256 (hc0 : 1 ≤ 256) (hc1 : 256 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 256 k = m ∧ ((256:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_257 (hc0 : 1 ≤ 257) (hc1 : 257 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 257 k = m ∧ ((257:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_258 (hc0 : 1 ≤ 258) (hc1 : 258 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 258 k = m ∧ ((258:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_259 (hc0 : 1 ≤ 259) (hc1 : 259 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 259 k = m ∧ ((259:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_260 (hc0 : 1 ≤ 260) (hc1 : 260 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 260 k = m ∧ ((260:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_261 (hc0 : 1 ≤ 261) (hc1 : 261 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 261 k = m ∧ ((261:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_262 (hc0 : 1 ≤ 262) (hc1 : 262 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 262 k = m ∧ ((262:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_263 (hc0 : 1 ≤ 263) (hc1 : 263 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 263 k = m ∧ ((263:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_264 (hc0 : 1 ≤ 264) (hc1 : 264 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 264 k = m ∧ ((264:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_265 (hc0 : 1 ≤ 265) (hc1 : 265 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 265 k = m ∧ ((265:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_266 (hc0 : 1 ≤ 266) (hc1 : 266 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 266 k = m ∧ ((266:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_267 (hc0 : 1 ≤ 267) (hc1 : 267 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 267 k = m ∧ ((267:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_268 (hc0 : 1 ≤ 268) (hc1 : 268 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 268 k = m ∧ ((268:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_269 (hc0 : 1 ≤ 269) (hc1 : 269 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 269 k = m ∧ ((269:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_270 (hc0 : 1 ≤ 270) (hc1 : 270 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 270 k = m ∧ ((270:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_271 (hc0 : 1 ≤ 271) (hc1 : 271 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 271 k = m ∧ ((271:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_272 (hc0 : 1 ≤ 272) (hc1 : 272 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 272 k = m ∧ ((272:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_273 (hc0 : 1 ≤ 273) (hc1 : 273 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 273 k = m ∧ ((273:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_274 (hc0 : 1 ≤ 274) (hc1 : 274 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 274 k = m ∧ ((274:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_275 (hc0 : 1 ≤ 275) (hc1 : 275 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 275 k = m ∧ ((275:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_276 (hc0 : 1 ≤ 276) (hc1 : 276 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 276 k = m ∧ ((276:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_277 (hc0 : 1 ≤ 277) (hc1 : 277 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 277 k = m ∧ ((277:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_278 (hc0 : 1 ≤ 278) (hc1 : 278 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 278 k = m ∧ ((278:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_279 (hc0 : 1 ≤ 279) (hc1 : 279 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 279 k = m ∧ ((279:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_280 (hc0 : 1 ≤ 280) (hc1 : 280 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 280 k = m ∧ ((280:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_281 (hc0 : 1 ≤ 281) (hc1 : 281 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 281 k = m ∧ ((281:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_282 (hc0 : 1 ≤ 282) (hc1 : 282 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 282 k = m ∧ ((282:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_283 (hc0 : 1 ≤ 283) (hc1 : 283 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 283 k = m ∧ ((283:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_284 (hc0 : 1 ≤ 284) (hc1 : 284 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 284 k = m ∧ ((284:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_285 (hc0 : 1 ≤ 285) (hc1 : 285 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 285 k = m ∧ ((285:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_286 (hc0 : 1 ≤ 286) (hc1 : 286 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 286 k = m ∧ ((286:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_287 (hc0 : 1 ≤ 287) (hc1 : 287 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 287 k = m ∧ ((287:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_288 (hc0 : 1 ≤ 288) (hc1 : 288 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 288 k = m ∧ ((288:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_289 (hc0 : 1 ≤ 289) (hc1 : 289 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 289 k = m ∧ ((289:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_290 (hc0 : 1 ≤ 290) (hc1 : 290 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 290 k = m ∧ ((290:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_291 (hc0 : 1 ≤ 291) (hc1 : 291 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 291 k = m ∧ ((291:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_292 (hc0 : 1 ≤ 292) (hc1 : 292 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 292 k = m ∧ ((292:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_293 (hc0 : 1 ≤ 293) (hc1 : 293 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 293 k = m ∧ ((293:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_294 (hc0 : 1 ≤ 294) (hc1 : 294 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 294 k = m ∧ ((294:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_295 (hc0 : 1 ≤ 295) (hc1 : 295 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 295 k = m ∧ ((295:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_296 (hc0 : 1 ≤ 296) (hc1 : 296 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 296 k = m ∧ ((296:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_297 (hc0 : 1 ≤ 297) (hc1 : 297 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 297 k = m ∧ ((297:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_298 (hc0 : 1 ≤ 298) (hc1 : 298 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 298 k = m ∧ ((298:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_299 (hc0 : 1 ≤ 299) (hc1 : 299 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 299 k = m ∧ ((299:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_300 (hc0 : 1 ≤ 300) (hc1 : 300 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 300 k = m ∧ ((300:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_301 (hc0 : 1 ≤ 301) (hc1 : 301 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 301 k = m ∧ ((301:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_302 (hc0 : 1 ≤ 302) (hc1 : 302 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 302 k = m ∧ ((302:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_303 (hc0 : 1 ≤ 303) (hc1 : 303 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 303 k = m ∧ ((303:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_304 (hc0 : 1 ≤ 304) (hc1 : 304 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 304 k = m ∧ ((304:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_305 (hc0 : 1 ≤ 305) (hc1 : 305 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 305 k = m ∧ ((305:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_306 (hc0 : 1 ≤ 306) (hc1 : 306 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 306 k = m ∧ ((306:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_307 (hc0 : 1 ≤ 307) (hc1 : 307 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 307 k = m ∧ ((307:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_308 (hc0 : 1 ≤ 308) (hc1 : 308 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 308 k = m ∧ ((308:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_309 (hc0 : 1 ≤ 309) (hc1 : 309 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 309 k = m ∧ ((309:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_310 (hc0 : 1 ≤ 310) (hc1 : 310 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 310 k = m ∧ ((310:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_311 (hc0 : 1 ≤ 311) (hc1 : 311 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 311 k = m ∧ ((311:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_312 (hc0 : 1 ≤ 312) (hc1 : 312 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 312 k = m ∧ ((312:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_313 (hc0 : 1 ≤ 313) (hc1 : 313 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 313 k = m ∧ ((313:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_314 (hc0 : 1 ≤ 314) (hc1 : 314 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 314 k = m ∧ ((314:ℕ) : ℤ) < m :=
  by exact ⟨11, by norm_num, 86520, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_315 (hc0 : 1 ≤ 315) (hc1 : 315 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 315 k = m ∧ ((315:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_316 (hc0 : 1 ≤ 316) (hc1 : 316 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 316 k = m ∧ ((316:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_317 (hc0 : 1 ≤ 317) (hc1 : 317 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 317 k = m ∧ ((317:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_318 (hc0 : 1 ≤ 318) (hc1 : 318 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 318 k = m ∧ ((318:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_319 (hc0 : 1 ≤ 319) (hc1 : 319 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 319 k = m ∧ ((319:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_320 (hc0 : 1 ≤ 320) (hc1 : 320 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 320 k = m ∧ ((320:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_321 (hc0 : 1 ≤ 321) (hc1 : 321 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 321 k = m ∧ ((321:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_322 (hc0 : 1 ≤ 322) (hc1 : 322 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 322 k = m ∧ ((322:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_323 (hc0 : 1 ≤ 323) (hc1 : 323 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 323 k = m ∧ ((323:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_324 (hc0 : 1 ≤ 324) (hc1 : 324 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 324 k = m ∧ ((324:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_325 (hc0 : 1 ≤ 325) (hc1 : 325 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 325 k = m ∧ ((325:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_326 (hc0 : 1 ≤ 326) (hc1 : 326 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 326 k = m ∧ ((326:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_327 (hc0 : 1 ≤ 327) (hc1 : 327 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 327 k = m ∧ ((327:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_328 (hc0 : 1 ≤ 328) (hc1 : 328 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 328 k = m ∧ ((328:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_329 (hc0 : 1 ≤ 329) (hc1 : 329 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 329 k = m ∧ ((329:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_330 (hc0 : 1 ≤ 330) (hc1 : 330 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 330 k = m ∧ ((330:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_331 (hc0 : 1 ≤ 331) (hc1 : 331 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 331 k = m ∧ ((331:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_332 (hc0 : 1 ≤ 332) (hc1 : 332 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 332 k = m ∧ ((332:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_333 (hc0 : 1 ≤ 333) (hc1 : 333 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 333 k = m ∧ ((333:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_334 (hc0 : 1 ≤ 334) (hc1 : 334 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 334 k = m ∧ ((334:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_335 (hc0 : 1 ≤ 335) (hc1 : 335 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 335 k = m ∧ ((335:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_336 (hc0 : 1 ≤ 336) (hc1 : 336 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 336 k = m ∧ ((336:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_337 (hc0 : 1 ≤ 337) (hc1 : 337 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 337 k = m ∧ ((337:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_338 (hc0 : 1 ≤ 338) (hc1 : 338 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 338 k = m ∧ ((338:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_339 (hc0 : 1 ≤ 339) (hc1 : 339 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 339 k = m ∧ ((339:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_340 (hc0 : 1 ≤ 340) (hc1 : 340 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 340 k = m ∧ ((340:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_341 (hc0 : 1 ≤ 341) (hc1 : 341 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 341 k = m ∧ ((341:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_342 (hc0 : 1 ≤ 342) (hc1 : 342 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 342 k = m ∧ ((342:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_343 (hc0 : 1 ≤ 343) (hc1 : 343 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 343 k = m ∧ ((343:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_344 (hc0 : 1 ≤ 344) (hc1 : 344 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 344 k = m ∧ ((344:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_345 (hc0 : 1 ≤ 345) (hc1 : 345 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 345 k = m ∧ ((345:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_346 (hc0 : 1 ≤ 346) (hc1 : 346 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 346 k = m ∧ ((346:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_347 (hc0 : 1 ≤ 347) (hc1 : 347 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 347 k = m ∧ ((347:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_348 (hc0 : 1 ≤ 348) (hc1 : 348 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 348 k = m ∧ ((348:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_349 (hc0 : 1 ≤ 349) (hc1 : 349 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 349 k = m ∧ ((349:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_350 (hc0 : 1 ≤ 350) (hc1 : 350 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 350 k = m ∧ ((350:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_351 (hc0 : 1 ≤ 351) (hc1 : 351 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 351 k = m ∧ ((351:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_352 (hc0 : 1 ≤ 352) (hc1 : 352 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 352 k = m ∧ ((352:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_353 (hc0 : 1 ≤ 353) (hc1 : 353 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 353 k = m ∧ ((353:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_354 (hc0 : 1 ≤ 354) (hc1 : 354 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 354 k = m ∧ ((354:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_355 (hc0 : 1 ≤ 355) (hc1 : 355 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 355 k = m ∧ ((355:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_356 (hc0 : 1 ≤ 356) (hc1 : 356 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 356 k = m ∧ ((356:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_357 (hc0 : 1 ≤ 357) (hc1 : 357 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 357 k = m ∧ ((357:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_358 (hc0 : 1 ≤ 358) (hc1 : 358 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 358 k = m ∧ ((358:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_359 (hc0 : 1 ≤ 359) (hc1 : 359 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 359 k = m ∧ ((359:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_360 (hc0 : 1 ≤ 360) (hc1 : 360 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 360 k = m ∧ ((360:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_361 (hc0 : 1 ≤ 361) (hc1 : 361 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 361 k = m ∧ ((361:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_362 (hc0 : 1 ≤ 362) (hc1 : 362 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 362 k = m ∧ ((362:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_363 (hc0 : 1 ≤ 363) (hc1 : 363 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 363 k = m ∧ ((363:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_364 (hc0 : 1 ≤ 364) (hc1 : 364 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 364 k = m ∧ ((364:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_365 (hc0 : 1 ≤ 365) (hc1 : 365 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 365 k = m ∧ ((365:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_366 (hc0 : 1 ≤ 366) (hc1 : 366 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 366 k = m ∧ ((366:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_367 (hc0 : 1 ≤ 367) (hc1 : 367 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 367 k = m ∧ ((367:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_368 (hc0 : 1 ≤ 368) (hc1 : 368 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 368 k = m ∧ ((368:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_369 (hc0 : 1 ≤ 369) (hc1 : 369 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 369 k = m ∧ ((369:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_370 (hc0 : 1 ≤ 370) (hc1 : 370 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 370 k = m ∧ ((370:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_371 (hc0 : 1 ≤ 371) (hc1 : 371 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 371 k = m ∧ ((371:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_372 (hc0 : 1 ≤ 372) (hc1 : 372 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 372 k = m ∧ ((372:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_373 (hc0 : 1 ≤ 373) (hc1 : 373 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 373 k = m ∧ ((373:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_374 (hc0 : 1 ≤ 374) (hc1 : 374 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 374 k = m ∧ ((374:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_375 (hc0 : 1 ≤ 375) (hc1 : 375 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 375 k = m ∧ ((375:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_376 (hc0 : 1 ≤ 376) (hc1 : 376 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 376 k = m ∧ ((376:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_377 (hc0 : 1 ≤ 377) (hc1 : 377 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 377 k = m ∧ ((377:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_378 (hc0 : 1 ≤ 378) (hc1 : 378 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 378 k = m ∧ ((378:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_379 (hc0 : 1 ≤ 379) (hc1 : 379 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 379 k = m ∧ ((379:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_380 (hc0 : 1 ≤ 380) (hc1 : 380 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 380 k = m ∧ ((380:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_381 (hc0 : 1 ≤ 381) (hc1 : 381 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 381 k = m ∧ ((381:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_382 (hc0 : 1 ≤ 382) (hc1 : 382 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 382 k = m ∧ ((382:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_383 (hc0 : 1 ≤ 383) (hc1 : 383 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 383 k = m ∧ ((383:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_384 (hc0 : 1 ≤ 384) (hc1 : 384 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 384 k = m ∧ ((384:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_385 (hc0 : 1 ≤ 385) (hc1 : 385 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 385 k = m ∧ ((385:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_386 (hc0 : 1 ≤ 386) (hc1 : 386 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 386 k = m ∧ ((386:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_387 (hc0 : 1 ≤ 387) (hc1 : 387 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 387 k = m ∧ ((387:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_388 (hc0 : 1 ≤ 388) (hc1 : 388 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 388 k = m ∧ ((388:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_389 (hc0 : 1 ≤ 389) (hc1 : 389 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 389 k = m ∧ ((389:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_390 (hc0 : 1 ≤ 390) (hc1 : 390 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 390 k = m ∧ ((390:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_391 (hc0 : 1 ≤ 391) (hc1 : 391 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 391 k = m ∧ ((391:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_392 (hc0 : 1 ≤ 392) (hc1 : 392 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 392 k = m ∧ ((392:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_393 (hc0 : 1 ≤ 393) (hc1 : 393 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 393 k = m ∧ ((393:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_394 (hc0 : 1 ≤ 394) (hc1 : 394 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 394 k = m ∧ ((394:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_395 (hc0 : 1 ≤ 395) (hc1 : 395 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 395 k = m ∧ ((395:ℕ) : ℤ) < m :=
  by exact ⟨7, by norm_num, 14105, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_396 (hc0 : 1 ≤ 396) (hc1 : 396 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 396 k = m ∧ ((396:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_397 (hc0 : 1 ≤ 397) (hc1 : 397 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 397 k = m ∧ ((397:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_398 (hc0 : 1 ≤ 398) (hc1 : 398 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 398 k = m ∧ ((398:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_399 (hc0 : 1 ≤ 399) (hc1 : 399 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 399 k = m ∧ ((399:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_400 (hc0 : 1 ≤ 400) (hc1 : 400 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 400 k = m ∧ ((400:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_401 (hc0 : 1 ≤ 401) (hc1 : 401 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 401 k = m ∧ ((401:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_402 (hc0 : 1 ≤ 402) (hc1 : 402 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 402 k = m ∧ ((402:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_403 (hc0 : 1 ≤ 403) (hc1 : 403 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 403 k = m ∧ ((403:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_404 (hc0 : 1 ≤ 404) (hc1 : 404 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 404 k = m ∧ ((404:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_405 (hc0 : 1 ≤ 405) (hc1 : 405 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 405 k = m ∧ ((405:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_406 (hc0 : 1 ≤ 406) (hc1 : 406 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 406 k = m ∧ ((406:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_407 (hc0 : 1 ≤ 407) (hc1 : 407 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 407 k = m ∧ ((407:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_408 (hc0 : 1 ≤ 408) (hc1 : 408 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 408 k = m ∧ ((408:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_409 (hc0 : 1 ≤ 409) (hc1 : 409 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 409 k = m ∧ ((409:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_410 (hc0 : 1 ≤ 410) (hc1 : 410 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 410 k = m ∧ ((410:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_411 (hc0 : 1 ≤ 411) (hc1 : 411 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 411 k = m ∧ ((411:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_412 (hc0 : 1 ≤ 412) (hc1 : 412 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 412 k = m ∧ ((412:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_413 (hc0 : 1 ≤ 413) (hc1 : 413 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 413 k = m ∧ ((413:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_414 (hc0 : 1 ≤ 414) (hc1 : 414 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 414 k = m ∧ ((414:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_415 (hc0 : 1 ≤ 415) (hc1 : 415 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 415 k = m ∧ ((415:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_416 (hc0 : 1 ≤ 416) (hc1 : 416 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 416 k = m ∧ ((416:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_417 (hc0 : 1 ≤ 417) (hc1 : 417 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 417 k = m ∧ ((417:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_418 (hc0 : 1 ≤ 418) (hc1 : 418 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 418 k = m ∧ ((418:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_419 (hc0 : 1 ≤ 419) (hc1 : 419 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 419 k = m ∧ ((419:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_420 (hc0 : 1 ≤ 420) (hc1 : 420 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 420 k = m ∧ ((420:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_421 (hc0 : 1 ≤ 421) (hc1 : 421 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 421 k = m ∧ ((421:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_422 (hc0 : 1 ≤ 422) (hc1 : 422 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 422 k = m ∧ ((422:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_423 (hc0 : 1 ≤ 423) (hc1 : 423 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 423 k = m ∧ ((423:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_424 (hc0 : 1 ≤ 424) (hc1 : 424 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 424 k = m ∧ ((424:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_425 (hc0 : 1 ≤ 425) (hc1 : 425 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 425 k = m ∧ ((425:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_426 (hc0 : 1 ≤ 426) (hc1 : 426 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 426 k = m ∧ ((426:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_427 (hc0 : 1 ≤ 427) (hc1 : 427 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 427 k = m ∧ ((427:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_428 (hc0 : 1 ≤ 428) (hc1 : 428 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 428 k = m ∧ ((428:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_429 (hc0 : 1 ≤ 429) (hc1 : 429 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 429 k = m ∧ ((429:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_430 (hc0 : 1 ≤ 430) (hc1 : 430 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 430 k = m ∧ ((430:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_431 (hc0 : 1 ≤ 431) (hc1 : 431 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 431 k = m ∧ ((431:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_432 (hc0 : 1 ≤ 432) (hc1 : 432 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 432 k = m ∧ ((432:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_433 (hc0 : 1 ≤ 433) (hc1 : 433 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 433 k = m ∧ ((433:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_434 (hc0 : 1 ≤ 434) (hc1 : 434 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 434 k = m ∧ ((434:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_435 (hc0 : 1 ≤ 435) (hc1 : 435 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 435 k = m ∧ ((435:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_436 (hc0 : 1 ≤ 436) (hc1 : 436 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 436 k = m ∧ ((436:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_437 (hc0 : 1 ≤ 437) (hc1 : 437 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 437 k = m ∧ ((437:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_438 (hc0 : 1 ≤ 438) (hc1 : 438 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 438 k = m ∧ ((438:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_439 (hc0 : 1 ≤ 439) (hc1 : 439 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 439 k = m ∧ ((439:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_440 (hc0 : 1 ≤ 440) (hc1 : 440 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 440 k = m ∧ ((440:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_441 (hc0 : 1 ≤ 441) (hc1 : 441 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 441 k = m ∧ ((441:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_442 (hc0 : 1 ≤ 442) (hc1 : 442 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 442 k = m ∧ ((442:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_443 (hc0 : 1 ≤ 443) (hc1 : 443 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 443 k = m ∧ ((443:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_444 (hc0 : 1 ≤ 444) (hc1 : 444 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 444 k = m ∧ ((444:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_445 (hc0 : 1 ≤ 445) (hc1 : 445 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 445 k = m ∧ ((445:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_446 (hc0 : 1 ≤ 446) (hc1 : 446 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 446 k = m ∧ ((446:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_447 (hc0 : 1 ≤ 447) (hc1 : 447 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 447 k = m ∧ ((447:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_448 (hc0 : 1 ≤ 448) (hc1 : 448 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 448 k = m ∧ ((448:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_449 (hc0 : 1 ≤ 449) (hc1 : 449 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 449 k = m ∧ ((449:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_450 (hc0 : 1 ≤ 450) (hc1 : 450 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 450 k = m ∧ ((450:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_451 (hc0 : 1 ≤ 451) (hc1 : 451 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 451 k = m ∧ ((451:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_452 (hc0 : 1 ≤ 452) (hc1 : 452 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 452 k = m ∧ ((452:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_453 (hc0 : 1 ≤ 453) (hc1 : 453 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 453 k = m ∧ ((453:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_454 (hc0 : 1 ≤ 454) (hc1 : 454 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 454 k = m ∧ ((454:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_455 (hc0 : 1 ≤ 455) (hc1 : 455 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 455 k = m ∧ ((455:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_456 (hc0 : 1 ≤ 456) (hc1 : 456 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 456 k = m ∧ ((456:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_457 (hc0 : 1 ≤ 457) (hc1 : 457 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 457 k = m ∧ ((457:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_458 (hc0 : 1 ≤ 458) (hc1 : 458 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 458 k = m ∧ ((458:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_459 (hc0 : 1 ≤ 459) (hc1 : 459 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 459 k = m ∧ ((459:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_460 (hc0 : 1 ≤ 460) (hc1 : 460 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 460 k = m ∧ ((460:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_461 (hc0 : 1 ≤ 461) (hc1 : 461 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 461 k = m ∧ ((461:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_462 (hc0 : 1 ≤ 462) (hc1 : 462 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 462 k = m ∧ ((462:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_463 (hc0 : 1 ≤ 463) (hc1 : 463 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 463 k = m ∧ ((463:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_464 (hc0 : 1 ≤ 464) (hc1 : 464 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 464 k = m ∧ ((464:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_465 (hc0 : 1 ≤ 465) (hc1 : 465 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 465 k = m ∧ ((465:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_466 (hc0 : 1 ≤ 466) (hc1 : 466 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 466 k = m ∧ ((466:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_467 (hc0 : 1 ≤ 467) (hc1 : 467 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 467 k = m ∧ ((467:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_468 (hc0 : 1 ≤ 468) (hc1 : 468 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 468 k = m ∧ ((468:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_469 (hc0 : 1 ≤ 469) (hc1 : 469 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 469 k = m ∧ ((469:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_470 (hc0 : 1 ≤ 470) (hc1 : 470 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 470 k = m ∧ ((470:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_471 (hc0 : 1 ≤ 471) (hc1 : 471 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 471 k = m ∧ ((471:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_472 (hc0 : 1 ≤ 472) (hc1 : 472 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 472 k = m ∧ ((472:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_473 (hc0 : 1 ≤ 473) (hc1 : 473 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 473 k = m ∧ ((473:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_474 (hc0 : 1 ≤ 474) (hc1 : 474 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 474 k = m ∧ ((474:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_475 (hc0 : 1 ≤ 475) (hc1 : 475 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 475 k = m ∧ ((475:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_476 (hc0 : 1 ≤ 476) (hc1 : 476 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 476 k = m ∧ ((476:ℕ) : ℤ) < m :=
  by exact ⟨5, by norm_num, 6120, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_477 (hc0 : 1 ≤ 477) (hc1 : 477 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 477 k = m ∧ ((477:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_478 (hc0 : 1 ≤ 478) (hc1 : 478 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 478 k = m ∧ ((478:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_479 (hc0 : 1 ≤ 479) (hc1 : 479 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 479 k = m ∧ ((479:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_480 (hc0 : 1 ≤ 480) (hc1 : 480 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 480 k = m ∧ ((480:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_481 (hc0 : 1 ≤ 481) (hc1 : 481 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 481 k = m ∧ ((481:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_482 (hc0 : 1 ≤ 482) (hc1 : 482 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 482 k = m ∧ ((482:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_483 (hc0 : 1 ≤ 483) (hc1 : 483 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 483 k = m ∧ ((483:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_484 (hc0 : 1 ≤ 484) (hc1 : 484 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 484 k = m ∧ ((484:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_485 (hc0 : 1 ≤ 485) (hc1 : 485 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 485 k = m ∧ ((485:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_486 (hc0 : 1 ≤ 486) (hc1 : 486 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 486 k = m ∧ ((486:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_487 (hc0 : 1 ≤ 487) (hc1 : 487 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 487 k = m ∧ ((487:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_488 (hc0 : 1 ≤ 488) (hc1 : 488 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 488 k = m ∧ ((488:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_489 (hc0 : 1 ≤ 489) (hc1 : 489 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 489 k = m ∧ ((489:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_490 (hc0 : 1 ≤ 490) (hc1 : 490 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 490 k = m ∧ ((490:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_491 (hc0 : 1 ≤ 491) (hc1 : 491 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 491 k = m ∧ ((491:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_492 (hc0 : 1 ≤ 492) (hc1 : 492 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 492 k = m ∧ ((492:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_493 (hc0 : 1 ≤ 493) (hc1 : 493 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 493 k = m ∧ ((493:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_494 (hc0 : 1 ≤ 494) (hc1 : 494 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 494 k = m ∧ ((494:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_495 (hc0 : 1 ≤ 495) (hc1 : 495 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 495 k = m ∧ ((495:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_496 (hc0 : 1 ≤ 496) (hc1 : 496 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 496 k = m ∧ ((496:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_497 (hc0 : 1 ≤ 497) (hc1 : 497 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 497 k = m ∧ ((497:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_498 (hc0 : 1 ≤ 498) (hc1 : 498 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 498 k = m ∧ ((498:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_499 (hc0 : 1 ≤ 499) (hc1 : 499 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 499 k = m ∧ ((499:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_500 (hc0 : 1 ≤ 500) (hc1 : 500 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 500 k = m ∧ ((500:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_501 (hc0 : 1 ≤ 501) (hc1 : 501 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 501 k = m ∧ ((501:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_502 (hc0 : 1 ≤ 502) (hc1 : 502 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 502 k = m ∧ ((502:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_503 (hc0 : 1 ≤ 503) (hc1 : 503 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 503 k = m ∧ ((503:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_504 (hc0 : 1 ≤ 504) (hc1 : 504 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 504 k = m ∧ ((504:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_505 (hc0 : 1 ≤ 505) (hc1 : 505 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 505 k = m ∧ ((505:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_506 (hc0 : 1 ≤ 506) (hc1 : 506 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 506 k = m ∧ ((506:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_507 (hc0 : 1 ≤ 507) (hc1 : 507 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 507 k = m ∧ ((507:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_508 (hc0 : 1 ≤ 508) (hc1 : 508 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 508 k = m ∧ ((508:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_509 (hc0 : 1 ≤ 509) (hc1 : 509 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 509 k = m ∧ ((509:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_510 (hc0 : 1 ≤ 510) (hc1 : 510 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 510 k = m ∧ ((510:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_511 (hc0 : 1 ≤ 511) (hc1 : 511 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 511 k = m ∧ ((511:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_512 (hc0 : 1 ≤ 512) (hc1 : 512 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 512 k = m ∧ ((512:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_513 (hc0 : 1 ≤ 513) (hc1 : 513 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 513 k = m ∧ ((513:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_514 (hc0 : 1 ≤ 514) (hc1 : 514 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 514 k = m ∧ ((514:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_515 (hc0 : 1 ≤ 515) (hc1 : 515 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 515 k = m ∧ ((515:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_516 (hc0 : 1 ≤ 516) (hc1 : 516 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 516 k = m ∧ ((516:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_517 (hc0 : 1 ≤ 517) (hc1 : 517 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 517 k = m ∧ ((517:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_518 (hc0 : 1 ≤ 518) (hc1 : 518 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 518 k = m ∧ ((518:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_519 (hc0 : 1 ≤ 519) (hc1 : 519 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 519 k = m ∧ ((519:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_520 (hc0 : 1 ≤ 520) (hc1 : 520 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 520 k = m ∧ ((520:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_521 (hc0 : 1 ≤ 521) (hc1 : 521 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 521 k = m ∧ ((521:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_522 (hc0 : 1 ≤ 522) (hc1 : 522 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 522 k = m ∧ ((522:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_523 (hc0 : 1 ≤ 523) (hc1 : 523 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 523 k = m ∧ ((523:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_524 (hc0 : 1 ≤ 524) (hc1 : 524 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 524 k = m ∧ ((524:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_525 (hc0 : 1 ≤ 525) (hc1 : 525 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 525 k = m ∧ ((525:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_526 (hc0 : 1 ≤ 526) (hc1 : 526 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 526 k = m ∧ ((526:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_527 (hc0 : 1 ≤ 527) (hc1 : 527 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 527 k = m ∧ ((527:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_528 (hc0 : 1 ≤ 528) (hc1 : 528 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 528 k = m ∧ ((528:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_529 (hc0 : 1 ≤ 529) (hc1 : 529 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 529 k = m ∧ ((529:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_530 (hc0 : 1 ≤ 530) (hc1 : 530 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 530 k = m ∧ ((530:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_531 (hc0 : 1 ≤ 531) (hc1 : 531 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 531 k = m ∧ ((531:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_532 (hc0 : 1 ≤ 532) (hc1 : 532 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 532 k = m ∧ ((532:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_533 (hc0 : 1 ≤ 533) (hc1 : 533 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 533 k = m ∧ ((533:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_534 (hc0 : 1 ≤ 534) (hc1 : 534 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 534 k = m ∧ ((534:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_535 (hc0 : 1 ≤ 535) (hc1 : 535 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 535 k = m ∧ ((535:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_536 (hc0 : 1 ≤ 536) (hc1 : 536 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 536 k = m ∧ ((536:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_537 (hc0 : 1 ≤ 537) (hc1 : 537 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 537 k = m ∧ ((537:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_538 (hc0 : 1 ≤ 538) (hc1 : 538 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 538 k = m ∧ ((538:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_539 (hc0 : 1 ≤ 539) (hc1 : 539 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 539 k = m ∧ ((539:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_540 (hc0 : 1 ≤ 540) (hc1 : 540 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 540 k = m ∧ ((540:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_541 (hc0 : 1 ≤ 541) (hc1 : 541 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 541 k = m ∧ ((541:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_542 (hc0 : 1 ≤ 542) (hc1 : 542 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 542 k = m ∧ ((542:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_543 (hc0 : 1 ≤ 543) (hc1 : 543 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 543 k = m ∧ ((543:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_544 (hc0 : 1 ≤ 544) (hc1 : 544 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 544 k = m ∧ ((544:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_545 (hc0 : 1 ≤ 545) (hc1 : 545 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 545 k = m ∧ ((545:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_546 (hc0 : 1 ≤ 546) (hc1 : 546 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 546 k = m ∧ ((546:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_547 (hc0 : 1 ≤ 547) (hc1 : 547 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 547 k = m ∧ ((547:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_548 (hc0 : 1 ≤ 548) (hc1 : 548 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 548 k = m ∧ ((548:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_549 (hc0 : 1 ≤ 549) (hc1 : 549 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 549 k = m ∧ ((549:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_550 (hc0 : 1 ≤ 550) (hc1 : 550 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 550 k = m ∧ ((550:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_551 (hc0 : 1 ≤ 551) (hc1 : 551 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 551 k = m ∧ ((551:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_552 (hc0 : 1 ≤ 552) (hc1 : 552 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 552 k = m ∧ ((552:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_553 (hc0 : 1 ≤ 553) (hc1 : 553 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 553 k = m ∧ ((553:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_554 (hc0 : 1 ≤ 554) (hc1 : 554 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 554 k = m ∧ ((554:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_555 (hc0 : 1 ≤ 555) (hc1 : 555 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 555 k = m ∧ ((555:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_556 (hc0 : 1 ≤ 556) (hc1 : 556 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 556 k = m ∧ ((556:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_557 (hc0 : 1 ≤ 557) (hc1 : 557 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 557 k = m ∧ ((557:ℕ) : ℤ) < m :=
  by exact ⟨7, by norm_num, 19895, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_558 (hc0 : 1 ≤ 558) (hc1 : 558 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 558 k = m ∧ ((558:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_559 (hc0 : 1 ≤ 559) (hc1 : 559 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 559 k = m ∧ ((559:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_560 (hc0 : 1 ≤ 560) (hc1 : 560 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 560 k = m ∧ ((560:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_561 (hc0 : 1 ≤ 561) (hc1 : 561 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 561 k = m ∧ ((561:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_562 (hc0 : 1 ≤ 562) (hc1 : 562 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 562 k = m ∧ ((562:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_563 (hc0 : 1 ≤ 563) (hc1 : 563 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 563 k = m ∧ ((563:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_564 (hc0 : 1 ≤ 564) (hc1 : 564 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 564 k = m ∧ ((564:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_565 (hc0 : 1 ≤ 565) (hc1 : 565 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 565 k = m ∧ ((565:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_566 (hc0 : 1 ≤ 566) (hc1 : 566 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 566 k = m ∧ ((566:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_567 (hc0 : 1 ≤ 567) (hc1 : 567 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 567 k = m ∧ ((567:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_568 (hc0 : 1 ≤ 568) (hc1 : 568 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 568 k = m ∧ ((568:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_569 (hc0 : 1 ≤ 569) (hc1 : 569 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 569 k = m ∧ ((569:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_570 (hc0 : 1 ≤ 570) (hc1 : 570 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 570 k = m ∧ ((570:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_571 (hc0 : 1 ≤ 571) (hc1 : 571 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 571 k = m ∧ ((571:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_572 (hc0 : 1 ≤ 572) (hc1 : 572 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 572 k = m ∧ ((572:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_573 (hc0 : 1 ≤ 573) (hc1 : 573 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 573 k = m ∧ ((573:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_574 (hc0 : 1 ≤ 574) (hc1 : 574 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 574 k = m ∧ ((574:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_575 (hc0 : 1 ≤ 575) (hc1 : 575 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 575 k = m ∧ ((575:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_576 (hc0 : 1 ≤ 576) (hc1 : 576 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 576 k = m ∧ ((576:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_577 (hc0 : 1 ≤ 577) (hc1 : 577 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 577 k = m ∧ ((577:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_578 (hc0 : 1 ≤ 578) (hc1 : 578 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 578 k = m ∧ ((578:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_579 (hc0 : 1 ≤ 579) (hc1 : 579 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 579 k = m ∧ ((579:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_580 (hc0 : 1 ≤ 580) (hc1 : 580 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 580 k = m ∧ ((580:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_581 (hc0 : 1 ≤ 581) (hc1 : 581 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 581 k = m ∧ ((581:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_582 (hc0 : 1 ≤ 582) (hc1 : 582 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 582 k = m ∧ ((582:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_583 (hc0 : 1 ≤ 583) (hc1 : 583 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 583 k = m ∧ ((583:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_584 (hc0 : 1 ≤ 584) (hc1 : 584 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 584 k = m ∧ ((584:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_585 (hc0 : 1 ≤ 585) (hc1 : 585 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 585 k = m ∧ ((585:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_586 (hc0 : 1 ≤ 586) (hc1 : 586 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 586 k = m ∧ ((586:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_587 (hc0 : 1 ≤ 587) (hc1 : 587 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 587 k = m ∧ ((587:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_588 (hc0 : 1 ≤ 588) (hc1 : 588 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 588 k = m ∧ ((588:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_589 (hc0 : 1 ≤ 589) (hc1 : 589 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 589 k = m ∧ ((589:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_590 (hc0 : 1 ≤ 590) (hc1 : 590 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 590 k = m ∧ ((590:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_591 (hc0 : 1 ≤ 591) (hc1 : 591 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 591 k = m ∧ ((591:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_592 (hc0 : 1 ≤ 592) (hc1 : 592 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 592 k = m ∧ ((592:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_593 (hc0 : 1 ≤ 593) (hc1 : 593 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 593 k = m ∧ ((593:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_594 (hc0 : 1 ≤ 594) (hc1 : 594 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 594 k = m ∧ ((594:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_595 (hc0 : 1 ≤ 595) (hc1 : 595 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 595 k = m ∧ ((595:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_596 (hc0 : 1 ≤ 596) (hc1 : 596 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 596 k = m ∧ ((596:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_597 (hc0 : 1 ≤ 597) (hc1 : 597 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 597 k = m ∧ ((597:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_598 (hc0 : 1 ≤ 598) (hc1 : 598 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 598 k = m ∧ ((598:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_599 (hc0 : 1 ≤ 599) (hc1 : 599 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 599 k = m ∧ ((599:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_600 (hc0 : 1 ≤ 600) (hc1 : 600 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 600 k = m ∧ ((600:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_601 (hc0 : 1 ≤ 601) (hc1 : 601 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 601 k = m ∧ ((601:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_602 (hc0 : 1 ≤ 602) (hc1 : 602 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 602 k = m ∧ ((602:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_603 (hc0 : 1 ≤ 603) (hc1 : 603 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 603 k = m ∧ ((603:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_604 (hc0 : 1 ≤ 604) (hc1 : 604 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 604 k = m ∧ ((604:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_605 (hc0 : 1 ≤ 605) (hc1 : 605 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 605 k = m ∧ ((605:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_606 (hc0 : 1 ≤ 606) (hc1 : 606 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 606 k = m ∧ ((606:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_607 (hc0 : 1 ≤ 607) (hc1 : 607 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 607 k = m ∧ ((607:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_608 (hc0 : 1 ≤ 608) (hc1 : 608 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 608 k = m ∧ ((608:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_609 (hc0 : 1 ≤ 609) (hc1 : 609 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 609 k = m ∧ ((609:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_610 (hc0 : 1 ≤ 610) (hc1 : 610 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 610 k = m ∧ ((610:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_611 (hc0 : 1 ≤ 611) (hc1 : 611 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 611 k = m ∧ ((611:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_612 (hc0 : 1 ≤ 612) (hc1 : 612 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 612 k = m ∧ ((612:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_613 (hc0 : 1 ≤ 613) (hc1 : 613 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 613 k = m ∧ ((613:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_614 (hc0 : 1 ≤ 614) (hc1 : 614 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 614 k = m ∧ ((614:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_615 (hc0 : 1 ≤ 615) (hc1 : 615 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 615 k = m ∧ ((615:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_616 (hc0 : 1 ≤ 616) (hc1 : 616 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 616 k = m ∧ ((616:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_617 (hc0 : 1 ≤ 617) (hc1 : 617 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 617 k = m ∧ ((617:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_618 (hc0 : 1 ≤ 618) (hc1 : 618 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 618 k = m ∧ ((618:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_619 (hc0 : 1 ≤ 619) (hc1 : 619 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 619 k = m ∧ ((619:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_620 (hc0 : 1 ≤ 620) (hc1 : 620 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 620 k = m ∧ ((620:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_621 (hc0 : 1 ≤ 621) (hc1 : 621 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 621 k = m ∧ ((621:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_622 (hc0 : 1 ≤ 622) (hc1 : 622 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 622 k = m ∧ ((622:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_623 (hc0 : 1 ≤ 623) (hc1 : 623 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 623 k = m ∧ ((623:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_624 (hc0 : 1 ≤ 624) (hc1 : 624 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 624 k = m ∧ ((624:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_625 (hc0 : 1 ≤ 625) (hc1 : 625 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 625 k = m ∧ ((625:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_626 (hc0 : 1 ≤ 626) (hc1 : 626 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 626 k = m ∧ ((626:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_627 (hc0 : 1 ≤ 627) (hc1 : 627 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 627 k = m ∧ ((627:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_628 (hc0 : 1 ≤ 628) (hc1 : 628 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 628 k = m ∧ ((628:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_629 (hc0 : 1 ≤ 629) (hc1 : 629 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 629 k = m ∧ ((629:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_630 (hc0 : 1 ≤ 630) (hc1 : 630 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 630 k = m ∧ ((630:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_631 (hc0 : 1 ≤ 631) (hc1 : 631 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 631 k = m ∧ ((631:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_632 (hc0 : 1 ≤ 632) (hc1 : 632 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 632 k = m ∧ ((632:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_633 (hc0 : 1 ≤ 633) (hc1 : 633 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 633 k = m ∧ ((633:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_634 (hc0 : 1 ≤ 634) (hc1 : 634 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 634 k = m ∧ ((634:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_635 (hc0 : 1 ≤ 635) (hc1 : 635 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 635 k = m ∧ ((635:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_636 (hc0 : 1 ≤ 636) (hc1 : 636 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 636 k = m ∧ ((636:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_637 (hc0 : 1 ≤ 637) (hc1 : 637 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 637 k = m ∧ ((637:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_638 (hc0 : 1 ≤ 638) (hc1 : 638 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 638 k = m ∧ ((638:ℕ) : ℤ) < m :=
  by exact ⟨10, by norm_num, 105495, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_639 (hc0 : 1 ≤ 639) (hc1 : 639 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 639 k = m ∧ ((639:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_640 (hc0 : 1 ≤ 640) (hc1 : 640 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 640 k = m ∧ ((640:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_641 (hc0 : 1 ≤ 641) (hc1 : 641 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 641 k = m ∧ ((641:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_642 (hc0 : 1 ≤ 642) (hc1 : 642 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 642 k = m ∧ ((642:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_643 (hc0 : 1 ≤ 643) (hc1 : 643 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 643 k = m ∧ ((643:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_644 (hc0 : 1 ≤ 644) (hc1 : 644 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 644 k = m ∧ ((644:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_645 (hc0 : 1 ≤ 645) (hc1 : 645 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 645 k = m ∧ ((645:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_646 (hc0 : 1 ≤ 646) (hc1 : 646 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 646 k = m ∧ ((646:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_647 (hc0 : 1 ≤ 647) (hc1 : 647 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 647 k = m ∧ ((647:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_648 (hc0 : 1 ≤ 648) (hc1 : 648 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 648 k = m ∧ ((648:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_649 (hc0 : 1 ≤ 649) (hc1 : 649 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 649 k = m ∧ ((649:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_650 (hc0 : 1 ≤ 650) (hc1 : 650 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 650 k = m ∧ ((650:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_651 (hc0 : 1 ≤ 651) (hc1 : 651 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 651 k = m ∧ ((651:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_652 (hc0 : 1 ≤ 652) (hc1 : 652 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 652 k = m ∧ ((652:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_653 (hc0 : 1 ≤ 653) (hc1 : 653 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 653 k = m ∧ ((653:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_654 (hc0 : 1 ≤ 654) (hc1 : 654 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 654 k = m ∧ ((654:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_655 (hc0 : 1 ≤ 655) (hc1 : 655 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 655 k = m ∧ ((655:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_656 (hc0 : 1 ≤ 656) (hc1 : 656 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 656 k = m ∧ ((656:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_657 (hc0 : 1 ≤ 657) (hc1 : 657 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 657 k = m ∧ ((657:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_658 (hc0 : 1 ≤ 658) (hc1 : 658 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 658 k = m ∧ ((658:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_659 (hc0 : 1 ≤ 659) (hc1 : 659 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 659 k = m ∧ ((659:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_660 (hc0 : 1 ≤ 660) (hc1 : 660 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 660 k = m ∧ ((660:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_661 (hc0 : 1 ≤ 661) (hc1 : 661 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 661 k = m ∧ ((661:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_662 (hc0 : 1 ≤ 662) (hc1 : 662 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 662 k = m ∧ ((662:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_663 (hc0 : 1 ≤ 663) (hc1 : 663 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 663 k = m ∧ ((663:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_664 (hc0 : 1 ≤ 664) (hc1 : 664 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 664 k = m ∧ ((664:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_665 (hc0 : 1 ≤ 665) (hc1 : 665 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 665 k = m ∧ ((665:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_666 (hc0 : 1 ≤ 666) (hc1 : 666 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 666 k = m ∧ ((666:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_667 (hc0 : 1 ≤ 667) (hc1 : 667 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 667 k = m ∧ ((667:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_668 (hc0 : 1 ≤ 668) (hc1 : 668 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 668 k = m ∧ ((668:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_669 (hc0 : 1 ≤ 669) (hc1 : 669 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 669 k = m ∧ ((669:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_670 (hc0 : 1 ≤ 670) (hc1 : 670 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 670 k = m ∧ ((670:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_671 (hc0 : 1 ≤ 671) (hc1 : 671 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 671 k = m ∧ ((671:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_672 (hc0 : 1 ≤ 672) (hc1 : 672 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 672 k = m ∧ ((672:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_673 (hc0 : 1 ≤ 673) (hc1 : 673 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 673 k = m ∧ ((673:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_674 (hc0 : 1 ≤ 674) (hc1 : 674 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 674 k = m ∧ ((674:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_675 (hc0 : 1 ≤ 675) (hc1 : 675 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 675 k = m ∧ ((675:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_676 (hc0 : 1 ≤ 676) (hc1 : 676 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 676 k = m ∧ ((676:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_677 (hc0 : 1 ≤ 677) (hc1 : 677 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 677 k = m ∧ ((677:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_678 (hc0 : 1 ≤ 678) (hc1 : 678 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 678 k = m ∧ ((678:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_679 (hc0 : 1 ≤ 679) (hc1 : 679 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 679 k = m ∧ ((679:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_680 (hc0 : 1 ≤ 680) (hc1 : 680 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 680 k = m ∧ ((680:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_681 (hc0 : 1 ≤ 681) (hc1 : 681 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 681 k = m ∧ ((681:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_682 (hc0 : 1 ≤ 682) (hc1 : 682 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 682 k = m ∧ ((682:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_683 (hc0 : 1 ≤ 683) (hc1 : 683 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 683 k = m ∧ ((683:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_684 (hc0 : 1 ≤ 684) (hc1 : 684 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 684 k = m ∧ ((684:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_685 (hc0 : 1 ≤ 685) (hc1 : 685 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 685 k = m ∧ ((685:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_686 (hc0 : 1 ≤ 686) (hc1 : 686 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 686 k = m ∧ ((686:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_687 (hc0 : 1 ≤ 687) (hc1 : 687 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 687 k = m ∧ ((687:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_688 (hc0 : 1 ≤ 688) (hc1 : 688 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 688 k = m ∧ ((688:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_689 (hc0 : 1 ≤ 689) (hc1 : 689 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 689 k = m ∧ ((689:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_690 (hc0 : 1 ≤ 690) (hc1 : 690 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 690 k = m ∧ ((690:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_691 (hc0 : 1 ≤ 691) (hc1 : 691 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 691 k = m ∧ ((691:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_692 (hc0 : 1 ≤ 692) (hc1 : 692 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 692 k = m ∧ ((692:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_693 (hc0 : 1 ≤ 693) (hc1 : 693 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 693 k = m ∧ ((693:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_694 (hc0 : 1 ≤ 694) (hc1 : 694 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 694 k = m ∧ ((694:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_695 (hc0 : 1 ≤ 695) (hc1 : 695 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 695 k = m ∧ ((695:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_696 (hc0 : 1 ≤ 696) (hc1 : 696 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 696 k = m ∧ ((696:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_697 (hc0 : 1 ≤ 697) (hc1 : 697 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 697 k = m ∧ ((697:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_698 (hc0 : 1 ≤ 698) (hc1 : 698 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 698 k = m ∧ ((698:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_699 (hc0 : 1 ≤ 699) (hc1 : 699 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 699 k = m ∧ ((699:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_700 (hc0 : 1 ≤ 700) (hc1 : 700 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 700 k = m ∧ ((700:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_701 (hc0 : 1 ≤ 701) (hc1 : 701 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 701 k = m ∧ ((701:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_702 (hc0 : 1 ≤ 702) (hc1 : 702 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 702 k = m ∧ ((702:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_703 (hc0 : 1 ≤ 703) (hc1 : 703 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 703 k = m ∧ ((703:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_704 (hc0 : 1 ≤ 704) (hc1 : 704 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 704 k = m ∧ ((704:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_705 (hc0 : 1 ≤ 705) (hc1 : 705 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 705 k = m ∧ ((705:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_706 (hc0 : 1 ≤ 706) (hc1 : 706 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 706 k = m ∧ ((706:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_707 (hc0 : 1 ≤ 707) (hc1 : 707 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 707 k = m ∧ ((707:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_708 (hc0 : 1 ≤ 708) (hc1 : 708 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 708 k = m ∧ ((708:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_709 (hc0 : 1 ≤ 709) (hc1 : 709 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 709 k = m ∧ ((709:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_710 (hc0 : 1 ≤ 710) (hc1 : 710 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 710 k = m ∧ ((710:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_711 (hc0 : 1 ≤ 711) (hc1 : 711 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 711 k = m ∧ ((711:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_712 (hc0 : 1 ≤ 712) (hc1 : 712 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 712 k = m ∧ ((712:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_713 (hc0 : 1 ≤ 713) (hc1 : 713 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 713 k = m ∧ ((713:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_714 (hc0 : 1 ≤ 714) (hc1 : 714 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 714 k = m ∧ ((714:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_715 (hc0 : 1 ≤ 715) (hc1 : 715 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 715 k = m ∧ ((715:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_716 (hc0 : 1 ≤ 716) (hc1 : 716 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 716 k = m ∧ ((716:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_717 (hc0 : 1 ≤ 717) (hc1 : 717 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 717 k = m ∧ ((717:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_718 (hc0 : 1 ≤ 718) (hc1 : 718 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 718 k = m ∧ ((718:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_719 (hc0 : 1 ≤ 719) (hc1 : 719 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 719 k = m ∧ ((719:ℕ) : ℤ) < m :=
  by exact ⟨5, by norm_num, 9245, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_720 (hc0 : 1 ≤ 720) (hc1 : 720 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 720 k = m ∧ ((720:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_721 (hc0 : 1 ≤ 721) (hc1 : 721 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 721 k = m ∧ ((721:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_722 (hc0 : 1 ≤ 722) (hc1 : 722 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 722 k = m ∧ ((722:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_723 (hc0 : 1 ≤ 723) (hc1 : 723 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 723 k = m ∧ ((723:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_724 (hc0 : 1 ≤ 724) (hc1 : 724 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 724 k = m ∧ ((724:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_725 (hc0 : 1 ≤ 725) (hc1 : 725 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 725 k = m ∧ ((725:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_726 (hc0 : 1 ≤ 726) (hc1 : 726 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 726 k = m ∧ ((726:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_727 (hc0 : 1 ≤ 727) (hc1 : 727 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 727 k = m ∧ ((727:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_728 (hc0 : 1 ≤ 728) (hc1 : 728 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 728 k = m ∧ ((728:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_729 (hc0 : 1 ≤ 729) (hc1 : 729 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 729 k = m ∧ ((729:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_730 (hc0 : 1 ≤ 730) (hc1 : 730 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 730 k = m ∧ ((730:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_731 (hc0 : 1 ≤ 731) (hc1 : 731 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 731 k = m ∧ ((731:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_732 (hc0 : 1 ≤ 732) (hc1 : 732 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 732 k = m ∧ ((732:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_733 (hc0 : 1 ≤ 733) (hc1 : 733 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 733 k = m ∧ ((733:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_734 (hc0 : 1 ≤ 734) (hc1 : 734 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 734 k = m ∧ ((734:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_735 (hc0 : 1 ≤ 735) (hc1 : 735 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 735 k = m ∧ ((735:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_736 (hc0 : 1 ≤ 736) (hc1 : 736 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 736 k = m ∧ ((736:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_737 (hc0 : 1 ≤ 737) (hc1 : 737 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 737 k = m ∧ ((737:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_738 (hc0 : 1 ≤ 738) (hc1 : 738 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 738 k = m ∧ ((738:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_739 (hc0 : 1 ≤ 739) (hc1 : 739 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 739 k = m ∧ ((739:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_740 (hc0 : 1 ≤ 740) (hc1 : 740 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 740 k = m ∧ ((740:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_741 (hc0 : 1 ≤ 741) (hc1 : 741 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 741 k = m ∧ ((741:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_742 (hc0 : 1 ≤ 742) (hc1 : 742 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 742 k = m ∧ ((742:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_743 (hc0 : 1 ≤ 743) (hc1 : 743 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 743 k = m ∧ ((743:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_744 (hc0 : 1 ≤ 744) (hc1 : 744 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 744 k = m ∧ ((744:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_745 (hc0 : 1 ≤ 745) (hc1 : 745 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 745 k = m ∧ ((745:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_746 (hc0 : 1 ≤ 746) (hc1 : 746 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 746 k = m ∧ ((746:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_747 (hc0 : 1 ≤ 747) (hc1 : 747 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 747 k = m ∧ ((747:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_748 (hc0 : 1 ≤ 748) (hc1 : 748 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 748 k = m ∧ ((748:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_749 (hc0 : 1 ≤ 749) (hc1 : 749 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 749 k = m ∧ ((749:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_750 (hc0 : 1 ≤ 750) (hc1 : 750 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 750 k = m ∧ ((750:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_751 (hc0 : 1 ≤ 751) (hc1 : 751 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 751 k = m ∧ ((751:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_752 (hc0 : 1 ≤ 752) (hc1 : 752 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 752 k = m ∧ ((752:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_753 (hc0 : 1 ≤ 753) (hc1 : 753 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 753 k = m ∧ ((753:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_754 (hc0 : 1 ≤ 754) (hc1 : 754 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 754 k = m ∧ ((754:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_755 (hc0 : 1 ≤ 755) (hc1 : 755 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 755 k = m ∧ ((755:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_756 (hc0 : 1 ≤ 756) (hc1 : 756 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 756 k = m ∧ ((756:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_757 (hc0 : 1 ≤ 757) (hc1 : 757 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 757 k = m ∧ ((757:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_758 (hc0 : 1 ≤ 758) (hc1 : 758 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 758 k = m ∧ ((758:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_759 (hc0 : 1 ≤ 759) (hc1 : 759 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 759 k = m ∧ ((759:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_760 (hc0 : 1 ≤ 760) (hc1 : 760 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 760 k = m ∧ ((760:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_761 (hc0 : 1 ≤ 761) (hc1 : 761 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 761 k = m ∧ ((761:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_762 (hc0 : 1 ≤ 762) (hc1 : 762 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 762 k = m ∧ ((762:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_763 (hc0 : 1 ≤ 763) (hc1 : 763 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 763 k = m ∧ ((763:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_764 (hc0 : 1 ≤ 764) (hc1 : 764 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 764 k = m ∧ ((764:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_765 (hc0 : 1 ≤ 765) (hc1 : 765 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 765 k = m ∧ ((765:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_766 (hc0 : 1 ≤ 766) (hc1 : 766 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 766 k = m ∧ ((766:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_767 (hc0 : 1 ≤ 767) (hc1 : 767 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 767 k = m ∧ ((767:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_768 (hc0 : 1 ≤ 768) (hc1 : 768 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 768 k = m ∧ ((768:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_769 (hc0 : 1 ≤ 769) (hc1 : 769 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 769 k = m ∧ ((769:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_770 (hc0 : 1 ≤ 770) (hc1 : 770 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 770 k = m ∧ ((770:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_771 (hc0 : 1 ≤ 771) (hc1 : 771 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 771 k = m ∧ ((771:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_772 (hc0 : 1 ≤ 772) (hc1 : 772 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 772 k = m ∧ ((772:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_773 (hc0 : 1 ≤ 773) (hc1 : 773 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 773 k = m ∧ ((773:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_774 (hc0 : 1 ≤ 774) (hc1 : 774 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 774 k = m ∧ ((774:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_775 (hc0 : 1 ≤ 775) (hc1 : 775 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 775 k = m ∧ ((775:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_776 (hc0 : 1 ≤ 776) (hc1 : 776 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 776 k = m ∧ ((776:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_777 (hc0 : 1 ≤ 777) (hc1 : 777 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 777 k = m ∧ ((777:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_778 (hc0 : 1 ≤ 778) (hc1 : 778 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 778 k = m ∧ ((778:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_779 (hc0 : 1 ≤ 779) (hc1 : 779 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 779 k = m ∧ ((779:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_780 (hc0 : 1 ≤ 780) (hc1 : 780 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 780 k = m ∧ ((780:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_781 (hc0 : 1 ≤ 781) (hc1 : 781 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 781 k = m ∧ ((781:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_782 (hc0 : 1 ≤ 782) (hc1 : 782 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 782 k = m ∧ ((782:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_783 (hc0 : 1 ≤ 783) (hc1 : 783 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 783 k = m ∧ ((783:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_784 (hc0 : 1 ≤ 784) (hc1 : 784 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 784 k = m ∧ ((784:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_785 (hc0 : 1 ≤ 785) (hc1 : 785 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 785 k = m ∧ ((785:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_786 (hc0 : 1 ≤ 786) (hc1 : 786 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 786 k = m ∧ ((786:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_787 (hc0 : 1 ≤ 787) (hc1 : 787 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 787 k = m ∧ ((787:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_788 (hc0 : 1 ≤ 788) (hc1 : 788 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 788 k = m ∧ ((788:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_789 (hc0 : 1 ≤ 789) (hc1 : 789 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 789 k = m ∧ ((789:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_790 (hc0 : 1 ≤ 790) (hc1 : 790 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 790 k = m ∧ ((790:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_791 (hc0 : 1 ≤ 791) (hc1 : 791 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 791 k = m ∧ ((791:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_792 (hc0 : 1 ≤ 792) (hc1 : 792 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 792 k = m ∧ ((792:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_793 (hc0 : 1 ≤ 793) (hc1 : 793 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 793 k = m ∧ ((793:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_794 (hc0 : 1 ≤ 794) (hc1 : 794 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 794 k = m ∧ ((794:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_795 (hc0 : 1 ≤ 795) (hc1 : 795 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 795 k = m ∧ ((795:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_796 (hc0 : 1 ≤ 796) (hc1 : 796 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 796 k = m ∧ ((796:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_797 (hc0 : 1 ≤ 797) (hc1 : 797 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 797 k = m ∧ ((797:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_798 (hc0 : 1 ≤ 798) (hc1 : 798 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 798 k = m ∧ ((798:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_799 (hc0 : 1 ≤ 799) (hc1 : 799 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 799 k = m ∧ ((799:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_800 (hc0 : 1 ≤ 800) (hc1 : 800 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 800 k = m ∧ ((800:ℕ) : ℤ) < m :=
  by exact ⟨6, by norm_num, 17145, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_801 (hc0 : 1 ≤ 801) (hc1 : 801 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 801 k = m ∧ ((801:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_802 (hc0 : 1 ≤ 802) (hc1 : 802 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 802 k = m ∧ ((802:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_803 (hc0 : 1 ≤ 803) (hc1 : 803 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 803 k = m ∧ ((803:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_804 (hc0 : 1 ≤ 804) (hc1 : 804 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 804 k = m ∧ ((804:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_805 (hc0 : 1 ≤ 805) (hc1 : 805 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 805 k = m ∧ ((805:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_806 (hc0 : 1 ≤ 806) (hc1 : 806 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 806 k = m ∧ ((806:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_807 (hc0 : 1 ≤ 807) (hc1 : 807 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 807 k = m ∧ ((807:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_808 (hc0 : 1 ≤ 808) (hc1 : 808 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 808 k = m ∧ ((808:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_809 (hc0 : 1 ≤ 809) (hc1 : 809 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 809 k = m ∧ ((809:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_810 (hc0 : 1 ≤ 810) (hc1 : 810 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 810 k = m ∧ ((810:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_811 (hc0 : 1 ≤ 811) (hc1 : 811 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 811 k = m ∧ ((811:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_812 (hc0 : 1 ≤ 812) (hc1 : 812 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 812 k = m ∧ ((812:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_813 (hc0 : 1 ≤ 813) (hc1 : 813 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 813 k = m ∧ ((813:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_814 (hc0 : 1 ≤ 814) (hc1 : 814 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 814 k = m ∧ ((814:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_815 (hc0 : 1 ≤ 815) (hc1 : 815 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 815 k = m ∧ ((815:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_816 (hc0 : 1 ≤ 816) (hc1 : 816 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 816 k = m ∧ ((816:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_817 (hc0 : 1 ≤ 817) (hc1 : 817 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 817 k = m ∧ ((817:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_818 (hc0 : 1 ≤ 818) (hc1 : 818 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 818 k = m ∧ ((818:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_819 (hc0 : 1 ≤ 819) (hc1 : 819 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 819 k = m ∧ ((819:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_820 (hc0 : 1 ≤ 820) (hc1 : 820 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 820 k = m ∧ ((820:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_821 (hc0 : 1 ≤ 821) (hc1 : 821 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 821 k = m ∧ ((821:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_822 (hc0 : 1 ≤ 822) (hc1 : 822 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 822 k = m ∧ ((822:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_823 (hc0 : 1 ≤ 823) (hc1 : 823 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 823 k = m ∧ ((823:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_824 (hc0 : 1 ≤ 824) (hc1 : 824 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 824 k = m ∧ ((824:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_825 (hc0 : 1 ≤ 825) (hc1 : 825 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 825 k = m ∧ ((825:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_826 (hc0 : 1 ≤ 826) (hc1 : 826 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 826 k = m ∧ ((826:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_827 (hc0 : 1 ≤ 827) (hc1 : 827 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 827 k = m ∧ ((827:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_828 (hc0 : 1 ≤ 828) (hc1 : 828 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 828 k = m ∧ ((828:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_829 (hc0 : 1 ≤ 829) (hc1 : 829 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 829 k = m ∧ ((829:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_830 (hc0 : 1 ≤ 830) (hc1 : 830 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 830 k = m ∧ ((830:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_831 (hc0 : 1 ≤ 831) (hc1 : 831 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 831 k = m ∧ ((831:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_832 (hc0 : 1 ≤ 832) (hc1 : 832 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 832 k = m ∧ ((832:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_833 (hc0 : 1 ≤ 833) (hc1 : 833 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 833 k = m ∧ ((833:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_834 (hc0 : 1 ≤ 834) (hc1 : 834 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 834 k = m ∧ ((834:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_835 (hc0 : 1 ≤ 835) (hc1 : 835 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 835 k = m ∧ ((835:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_836 (hc0 : 1 ≤ 836) (hc1 : 836 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 836 k = m ∧ ((836:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_837 (hc0 : 1 ≤ 837) (hc1 : 837 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 837 k = m ∧ ((837:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_838 (hc0 : 1 ≤ 838) (hc1 : 838 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 838 k = m ∧ ((838:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_839 (hc0 : 1 ≤ 839) (hc1 : 839 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 839 k = m ∧ ((839:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_840 (hc0 : 1 ≤ 840) (hc1 : 840 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 840 k = m ∧ ((840:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_841 (hc0 : 1 ≤ 841) (hc1 : 841 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 841 k = m ∧ ((841:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_842 (hc0 : 1 ≤ 842) (hc1 : 842 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 842 k = m ∧ ((842:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_843 (hc0 : 1 ≤ 843) (hc1 : 843 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 843 k = m ∧ ((843:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_844 (hc0 : 1 ≤ 844) (hc1 : 844 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 844 k = m ∧ ((844:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_845 (hc0 : 1 ≤ 845) (hc1 : 845 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 845 k = m ∧ ((845:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_846 (hc0 : 1 ≤ 846) (hc1 : 846 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 846 k = m ∧ ((846:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_847 (hc0 : 1 ≤ 847) (hc1 : 847 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 847 k = m ∧ ((847:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_848 (hc0 : 1 ≤ 848) (hc1 : 848 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 848 k = m ∧ ((848:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_849 (hc0 : 1 ≤ 849) (hc1 : 849 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 849 k = m ∧ ((849:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_850 (hc0 : 1 ≤ 850) (hc1 : 850 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 850 k = m ∧ ((850:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_851 (hc0 : 1 ≤ 851) (hc1 : 851 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 851 k = m ∧ ((851:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_852 (hc0 : 1 ≤ 852) (hc1 : 852 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 852 k = m ∧ ((852:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_853 (hc0 : 1 ≤ 853) (hc1 : 853 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 853 k = m ∧ ((853:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_854 (hc0 : 1 ≤ 854) (hc1 : 854 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 854 k = m ∧ ((854:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_855 (hc0 : 1 ≤ 855) (hc1 : 855 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 855 k = m ∧ ((855:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_856 (hc0 : 1 ≤ 856) (hc1 : 856 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 856 k = m ∧ ((856:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_857 (hc0 : 1 ≤ 857) (hc1 : 857 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 857 k = m ∧ ((857:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_858 (hc0 : 1 ≤ 858) (hc1 : 858 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 858 k = m ∧ ((858:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_859 (hc0 : 1 ≤ 859) (hc1 : 859 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 859 k = m ∧ ((859:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_860 (hc0 : 1 ≤ 860) (hc1 : 860 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 860 k = m ∧ ((860:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_861 (hc0 : 1 ≤ 861) (hc1 : 861 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 861 k = m ∧ ((861:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_862 (hc0 : 1 ≤ 862) (hc1 : 862 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 862 k = m ∧ ((862:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_863 (hc0 : 1 ≤ 863) (hc1 : 863 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 863 k = m ∧ ((863:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_864 (hc0 : 1 ≤ 864) (hc1 : 864 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 864 k = m ∧ ((864:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_865 (hc0 : 1 ≤ 865) (hc1 : 865 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 865 k = m ∧ ((865:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_866 (hc0 : 1 ≤ 866) (hc1 : 866 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 866 k = m ∧ ((866:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_867 (hc0 : 1 ≤ 867) (hc1 : 867 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 867 k = m ∧ ((867:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_868 (hc0 : 1 ≤ 868) (hc1 : 868 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 868 k = m ∧ ((868:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_869 (hc0 : 1 ≤ 869) (hc1 : 869 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 869 k = m ∧ ((869:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_870 (hc0 : 1 ≤ 870) (hc1 : 870 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 870 k = m ∧ ((870:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_871 (hc0 : 1 ≤ 871) (hc1 : 871 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 871 k = m ∧ ((871:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_872 (hc0 : 1 ≤ 872) (hc1 : 872 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 872 k = m ∧ ((872:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_873 (hc0 : 1 ≤ 873) (hc1 : 873 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 873 k = m ∧ ((873:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_874 (hc0 : 1 ≤ 874) (hc1 : 874 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 874 k = m ∧ ((874:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_875 (hc0 : 1 ≤ 875) (hc1 : 875 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 875 k = m ∧ ((875:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_876 (hc0 : 1 ≤ 876) (hc1 : 876 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 876 k = m ∧ ((876:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_877 (hc0 : 1 ≤ 877) (hc1 : 877 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 877 k = m ∧ ((877:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_878 (hc0 : 1 ≤ 878) (hc1 : 878 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 878 k = m ∧ ((878:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_879 (hc0 : 1 ≤ 879) (hc1 : 879 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 879 k = m ∧ ((879:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_880 (hc0 : 1 ≤ 880) (hc1 : 880 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 880 k = m ∧ ((880:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_881 (hc0 : 1 ≤ 881) (hc1 : 881 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 881 k = m ∧ ((881:ℕ) : ℤ) < m :=
  by exact ⟨6, by norm_num, 18880, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_882 (hc0 : 1 ≤ 882) (hc1 : 882 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 882 k = m ∧ ((882:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_883 (hc0 : 1 ≤ 883) (hc1 : 883 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 883 k = m ∧ ((883:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_884 (hc0 : 1 ≤ 884) (hc1 : 884 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 884 k = m ∧ ((884:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_885 (hc0 : 1 ≤ 885) (hc1 : 885 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 885 k = m ∧ ((885:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_886 (hc0 : 1 ≤ 886) (hc1 : 886 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 886 k = m ∧ ((886:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_887 (hc0 : 1 ≤ 887) (hc1 : 887 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 887 k = m ∧ ((887:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_888 (hc0 : 1 ≤ 888) (hc1 : 888 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 888 k = m ∧ ((888:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_889 (hc0 : 1 ≤ 889) (hc1 : 889 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 889 k = m ∧ ((889:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_890 (hc0 : 1 ≤ 890) (hc1 : 890 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 890 k = m ∧ ((890:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_891 (hc0 : 1 ≤ 891) (hc1 : 891 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 891 k = m ∧ ((891:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_892 (hc0 : 1 ≤ 892) (hc1 : 892 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 892 k = m ∧ ((892:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_893 (hc0 : 1 ≤ 893) (hc1 : 893 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 893 k = m ∧ ((893:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_894 (hc0 : 1 ≤ 894) (hc1 : 894 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 894 k = m ∧ ((894:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_895 (hc0 : 1 ≤ 895) (hc1 : 895 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 895 k = m ∧ ((895:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_896 (hc0 : 1 ≤ 896) (hc1 : 896 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 896 k = m ∧ ((896:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_897 (hc0 : 1 ≤ 897) (hc1 : 897 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 897 k = m ∧ ((897:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_898 (hc0 : 1 ≤ 898) (hc1 : 898 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 898 k = m ∧ ((898:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_899 (hc0 : 1 ≤ 899) (hc1 : 899 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 899 k = m ∧ ((899:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_900 (hc0 : 1 ≤ 900) (hc1 : 900 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 900 k = m ∧ ((900:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_901 (hc0 : 1 ≤ 901) (hc1 : 901 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 901 k = m ∧ ((901:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_902 (hc0 : 1 ≤ 902) (hc1 : 902 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 902 k = m ∧ ((902:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_903 (hc0 : 1 ≤ 903) (hc1 : 903 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 903 k = m ∧ ((903:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_904 (hc0 : 1 ≤ 904) (hc1 : 904 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 904 k = m ∧ ((904:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_905 (hc0 : 1 ≤ 905) (hc1 : 905 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 905 k = m ∧ ((905:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_906 (hc0 : 1 ≤ 906) (hc1 : 906 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 906 k = m ∧ ((906:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_907 (hc0 : 1 ≤ 907) (hc1 : 907 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 907 k = m ∧ ((907:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_908 (hc0 : 1 ≤ 908) (hc1 : 908 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 908 k = m ∧ ((908:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_909 (hc0 : 1 ≤ 909) (hc1 : 909 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 909 k = m ∧ ((909:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_910 (hc0 : 1 ≤ 910) (hc1 : 910 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 910 k = m ∧ ((910:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_911 (hc0 : 1 ≤ 911) (hc1 : 911 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 911 k = m ∧ ((911:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_912 (hc0 : 1 ≤ 912) (hc1 : 912 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 912 k = m ∧ ((912:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_913 (hc0 : 1 ≤ 913) (hc1 : 913 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 913 k = m ∧ ((913:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_914 (hc0 : 1 ≤ 914) (hc1 : 914 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 914 k = m ∧ ((914:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_915 (hc0 : 1 ≤ 915) (hc1 : 915 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 915 k = m ∧ ((915:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_916 (hc0 : 1 ≤ 916) (hc1 : 916 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 916 k = m ∧ ((916:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_917 (hc0 : 1 ≤ 917) (hc1 : 917 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 917 k = m ∧ ((917:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_918 (hc0 : 1 ≤ 918) (hc1 : 918 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 918 k = m ∧ ((918:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_919 (hc0 : 1 ≤ 919) (hc1 : 919 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 919 k = m ∧ ((919:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_920 (hc0 : 1 ≤ 920) (hc1 : 920 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 920 k = m ∧ ((920:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_921 (hc0 : 1 ≤ 921) (hc1 : 921 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 921 k = m ∧ ((921:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_922 (hc0 : 1 ≤ 922) (hc1 : 922 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 922 k = m ∧ ((922:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_923 (hc0 : 1 ≤ 923) (hc1 : 923 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 923 k = m ∧ ((923:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_924 (hc0 : 1 ≤ 924) (hc1 : 924 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 924 k = m ∧ ((924:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_925 (hc0 : 1 ≤ 925) (hc1 : 925 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 925 k = m ∧ ((925:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_926 (hc0 : 1 ≤ 926) (hc1 : 926 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 926 k = m ∧ ((926:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_927 (hc0 : 1 ≤ 927) (hc1 : 927 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 927 k = m ∧ ((927:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_928 (hc0 : 1 ≤ 928) (hc1 : 928 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 928 k = m ∧ ((928:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_929 (hc0 : 1 ≤ 929) (hc1 : 929 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 929 k = m ∧ ((929:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_930 (hc0 : 1 ≤ 930) (hc1 : 930 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 930 k = m ∧ ((930:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_931 (hc0 : 1 ≤ 931) (hc1 : 931 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 931 k = m ∧ ((931:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_932 (hc0 : 1 ≤ 932) (hc1 : 932 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 932 k = m ∧ ((932:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_933 (hc0 : 1 ≤ 933) (hc1 : 933 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 933 k = m ∧ ((933:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_934 (hc0 : 1 ≤ 934) (hc1 : 934 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 934 k = m ∧ ((934:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_935 (hc0 : 1 ≤ 935) (hc1 : 935 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 935 k = m ∧ ((935:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_936 (hc0 : 1 ≤ 936) (hc1 : 936 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 936 k = m ∧ ((936:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_937 (hc0 : 1 ≤ 937) (hc1 : 937 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 937 k = m ∧ ((937:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_938 (hc0 : 1 ≤ 938) (hc1 : 938 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 938 k = m ∧ ((938:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_939 (hc0 : 1 ≤ 939) (hc1 : 939 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 939 k = m ∧ ((939:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_940 (hc0 : 1 ≤ 940) (hc1 : 940 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 940 k = m ∧ ((940:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_941 (hc0 : 1 ≤ 941) (hc1 : 941 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 941 k = m ∧ ((941:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_942 (hc0 : 1 ≤ 942) (hc1 : 942 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 942 k = m ∧ ((942:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_943 (hc0 : 1 ≤ 943) (hc1 : 943 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 943 k = m ∧ ((943:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_944 (hc0 : 1 ≤ 944) (hc1 : 944 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 944 k = m ∧ ((944:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_945 (hc0 : 1 ≤ 945) (hc1 : 945 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 945 k = m ∧ ((945:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_946 (hc0 : 1 ≤ 946) (hc1 : 946 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 946 k = m ∧ ((946:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_947 (hc0 : 1 ≤ 947) (hc1 : 947 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 947 k = m ∧ ((947:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_948 (hc0 : 1 ≤ 948) (hc1 : 948 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 948 k = m ∧ ((948:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_949 (hc0 : 1 ≤ 949) (hc1 : 949 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 949 k = m ∧ ((949:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_950 (hc0 : 1 ≤ 950) (hc1 : 950 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 950 k = m ∧ ((950:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_951 (hc0 : 1 ≤ 951) (hc1 : 951 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 951 k = m ∧ ((951:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_952 (hc0 : 1 ≤ 952) (hc1 : 952 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 952 k = m ∧ ((952:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_953 (hc0 : 1 ≤ 953) (hc1 : 953 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 953 k = m ∧ ((953:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_954 (hc0 : 1 ≤ 954) (hc1 : 954 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 954 k = m ∧ ((954:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_955 (hc0 : 1 ≤ 955) (hc1 : 955 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 955 k = m ∧ ((955:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_956 (hc0 : 1 ≤ 956) (hc1 : 956 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 956 k = m ∧ ((956:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_957 (hc0 : 1 ≤ 957) (hc1 : 957 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 957 k = m ∧ ((957:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_958 (hc0 : 1 ≤ 958) (hc1 : 958 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 958 k = m ∧ ((958:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_959 (hc0 : 1 ≤ 959) (hc1 : 959 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 959 k = m ∧ ((959:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_960 (hc0 : 1 ≤ 960) (hc1 : 960 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 960 k = m ∧ ((960:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_961 (hc0 : 1 ≤ 961) (hc1 : 961 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 961 k = m ∧ ((961:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_962 (hc0 : 1 ≤ 962) (hc1 : 962 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 962 k = m ∧ ((962:ℕ) : ℤ) < m :=
  by exact ⟨5, by norm_num, 12370, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_963 (hc0 : 1 ≤ 963) (hc1 : 963 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 963 k = m ∧ ((963:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_964 (hc0 : 1 ≤ 964) (hc1 : 964 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 964 k = m ∧ ((964:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_965 (hc0 : 1 ≤ 965) (hc1 : 965 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 965 k = m ∧ ((965:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_966 (hc0 : 1 ≤ 966) (hc1 : 966 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 966 k = m ∧ ((966:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_967 (hc0 : 1 ≤ 967) (hc1 : 967 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 967 k = m ∧ ((967:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_968 (hc0 : 1 ≤ 968) (hc1 : 968 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 968 k = m ∧ ((968:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_969 (hc0 : 1 ≤ 969) (hc1 : 969 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 969 k = m ∧ ((969:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_970 (hc0 : 1 ≤ 970) (hc1 : 970 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 970 k = m ∧ ((970:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_971 (hc0 : 1 ≤ 971) (hc1 : 971 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 971 k = m ∧ ((971:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_972 (hc0 : 1 ≤ 972) (hc1 : 972 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 972 k = m ∧ ((972:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_973 (hc0 : 1 ≤ 973) (hc1 : 973 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 973 k = m ∧ ((973:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_974 (hc0 : 1 ≤ 974) (hc1 : 974 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 974 k = m ∧ ((974:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_975 (hc0 : 1 ≤ 975) (hc1 : 975 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 975 k = m ∧ ((975:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_976 (hc0 : 1 ≤ 976) (hc1 : 976 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 976 k = m ∧ ((976:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_977 (hc0 : 1 ≤ 977) (hc1 : 977 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 977 k = m ∧ ((977:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_978 (hc0 : 1 ≤ 978) (hc1 : 978 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 978 k = m ∧ ((978:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_979 (hc0 : 1 ≤ 979) (hc1 : 979 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 979 k = m ∧ ((979:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_980 (hc0 : 1 ≤ 980) (hc1 : 980 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 980 k = m ∧ ((980:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_981 (hc0 : 1 ≤ 981) (hc1 : 981 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 981 k = m ∧ ((981:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_982 (hc0 : 1 ≤ 982) (hc1 : 982 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 982 k = m ∧ ((982:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_983 (hc0 : 1 ≤ 983) (hc1 : 983 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 983 k = m ∧ ((983:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_984 (hc0 : 1 ≤ 984) (hc1 : 984 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 984 k = m ∧ ((984:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_985 (hc0 : 1 ≤ 985) (hc1 : 985 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 985 k = m ∧ ((985:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_986 (hc0 : 1 ≤ 986) (hc1 : 986 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 986 k = m ∧ ((986:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_987 (hc0 : 1 ≤ 987) (hc1 : 987 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 987 k = m ∧ ((987:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_988 (hc0 : 1 ≤ 988) (hc1 : 988 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 988 k = m ∧ ((988:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_989 (hc0 : 1 ≤ 989) (hc1 : 989 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 989 k = m ∧ ((989:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_990 (hc0 : 1 ≤ 990) (hc1 : 990 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 990 k = m ∧ ((990:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_991 (hc0 : 1 ≤ 991) (hc1 : 991 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 991 k = m ∧ ((991:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_992 (hc0 : 1 ≤ 992) (hc1 : 992 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 992 k = m ∧ ((992:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_993 (hc0 : 1 ≤ 993) (hc1 : 993 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 993 k = m ∧ ((993:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_994 (hc0 : 1 ≤ 994) (hc1 : 994 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 994 k = m ∧ ((994:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_995 (hc0 : 1 ≤ 995) (hc1 : 995 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 995 k = m ∧ ((995:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_996 (hc0 : 1 ≤ 996) (hc1 : 996 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 996 k = m ∧ ((996:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_997 (hc0 : 1 ≤ 997) (hc1 : 997 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 997 k = m ∧ ((997:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_998 (hc0 : 1 ≤ 998) (hc1 : 998 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 998 k = m ∧ ((998:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_999 (hc0 : 1 ≤ 999) (hc1 : 999 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 999 k = m ∧ ((999:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1000 (hc0 : 1 ≤ 1000) (hc1 : 1000 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1000 k = m ∧ ((1000:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1001 (hc0 : 1 ≤ 1001) (hc1 : 1001 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1001 k = m ∧ ((1001:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1002 (hc0 : 1 ≤ 1002) (hc1 : 1002 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1002 k = m ∧ ((1002:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1003 (hc0 : 1 ≤ 1003) (hc1 : 1003 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1003 k = m ∧ ((1003:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1004 (hc0 : 1 ≤ 1004) (hc1 : 1004 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1004 k = m ∧ ((1004:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1005 (hc0 : 1 ≤ 1005) (hc1 : 1005 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1005 k = m ∧ ((1005:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1006 (hc0 : 1 ≤ 1006) (hc1 : 1006 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1006 k = m ∧ ((1006:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1007 (hc0 : 1 ≤ 1007) (hc1 : 1007 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1007 k = m ∧ ((1007:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1008 (hc0 : 1 ≤ 1008) (hc1 : 1008 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1008 k = m ∧ ((1008:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1009 (hc0 : 1 ≤ 1009) (hc1 : 1009 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1009 k = m ∧ ((1009:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1010 (hc0 : 1 ≤ 1010) (hc1 : 1010 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1010 k = m ∧ ((1010:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1011 (hc0 : 1 ≤ 1011) (hc1 : 1011 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1011 k = m ∧ ((1011:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1012 (hc0 : 1 ≤ 1012) (hc1 : 1012 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1012 k = m ∧ ((1012:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1013 (hc0 : 1 ≤ 1013) (hc1 : 1013 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1013 k = m ∧ ((1013:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1014 (hc0 : 1 ≤ 1014) (hc1 : 1014 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1014 k = m ∧ ((1014:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1015 (hc0 : 1 ≤ 1015) (hc1 : 1015 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1015 k = m ∧ ((1015:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1016 (hc0 : 1 ≤ 1016) (hc1 : 1016 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1016 k = m ∧ ((1016:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1017 (hc0 : 1 ≤ 1017) (hc1 : 1017 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1017 k = m ∧ ((1017:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1018 (hc0 : 1 ≤ 1018) (hc1 : 1018 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1018 k = m ∧ ((1018:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1019 (hc0 : 1 ≤ 1019) (hc1 : 1019 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1019 k = m ∧ ((1019:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1020 (hc0 : 1 ≤ 1020) (hc1 : 1020 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1020 k = m ∧ ((1020:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1021 (hc0 : 1 ≤ 1021) (hc1 : 1021 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1021 k = m ∧ ((1021:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1022 (hc0 : 1 ≤ 1022) (hc1 : 1022 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1022 k = m ∧ ((1022:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1023 (hc0 : 1 ≤ 1023) (hc1 : 1023 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1023 k = m ∧ ((1023:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1024 (hc0 : 1 ≤ 1024) (hc1 : 1024 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1024 k = m ∧ ((1024:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1025 (hc0 : 1 ≤ 1025) (hc1 : 1025 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1025 k = m ∧ ((1025:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1026 (hc0 : 1 ≤ 1026) (hc1 : 1026 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1026 k = m ∧ ((1026:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1027 (hc0 : 1 ≤ 1027) (hc1 : 1027 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1027 k = m ∧ ((1027:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1028 (hc0 : 1 ≤ 1028) (hc1 : 1028 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1028 k = m ∧ ((1028:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1029 (hc0 : 1 ≤ 1029) (hc1 : 1029 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1029 k = m ∧ ((1029:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1030 (hc0 : 1 ≤ 1030) (hc1 : 1030 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1030 k = m ∧ ((1030:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1031 (hc0 : 1 ≤ 1031) (hc1 : 1031 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1031 k = m ∧ ((1031:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1032 (hc0 : 1 ≤ 1032) (hc1 : 1032 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1032 k = m ∧ ((1032:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1033 (hc0 : 1 ≤ 1033) (hc1 : 1033 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1033 k = m ∧ ((1033:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1034 (hc0 : 1 ≤ 1034) (hc1 : 1034 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1034 k = m ∧ ((1034:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1035 (hc0 : 1 ≤ 1035) (hc1 : 1035 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1035 k = m ∧ ((1035:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1036 (hc0 : 1 ≤ 1036) (hc1 : 1036 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1036 k = m ∧ ((1036:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1037 (hc0 : 1 ≤ 1037) (hc1 : 1037 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1037 k = m ∧ ((1037:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1038 (hc0 : 1 ≤ 1038) (hc1 : 1038 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1038 k = m ∧ ((1038:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1039 (hc0 : 1 ≤ 1039) (hc1 : 1039 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1039 k = m ∧ ((1039:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1040 (hc0 : 1 ≤ 1040) (hc1 : 1040 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1040 k = m ∧ ((1040:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1041 (hc0 : 1 ≤ 1041) (hc1 : 1041 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1041 k = m ∧ ((1041:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1042 (hc0 : 1 ≤ 1042) (hc1 : 1042 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1042 k = m ∧ ((1042:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1043 (hc0 : 1 ≤ 1043) (hc1 : 1043 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1043 k = m ∧ ((1043:ℕ) : ℤ) < m :=
  by exact ⟨7, by norm_num, 37255, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1044 (hc0 : 1 ≤ 1044) (hc1 : 1044 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1044 k = m ∧ ((1044:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1045 (hc0 : 1 ≤ 1045) (hc1 : 1045 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1045 k = m ∧ ((1045:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1046 (hc0 : 1 ≤ 1046) (hc1 : 1046 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1046 k = m ∧ ((1046:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1047 (hc0 : 1 ≤ 1047) (hc1 : 1047 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1047 k = m ∧ ((1047:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1048 (hc0 : 1 ≤ 1048) (hc1 : 1048 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1048 k = m ∧ ((1048:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1049 (hc0 : 1 ≤ 1049) (hc1 : 1049 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1049 k = m ∧ ((1049:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1050 (hc0 : 1 ≤ 1050) (hc1 : 1050 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1050 k = m ∧ ((1050:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1051 (hc0 : 1 ≤ 1051) (hc1 : 1051 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1051 k = m ∧ ((1051:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1052 (hc0 : 1 ≤ 1052) (hc1 : 1052 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1052 k = m ∧ ((1052:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1053 (hc0 : 1 ≤ 1053) (hc1 : 1053 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1053 k = m ∧ ((1053:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1054 (hc0 : 1 ≤ 1054) (hc1 : 1054 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1054 k = m ∧ ((1054:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1055 (hc0 : 1 ≤ 1055) (hc1 : 1055 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1055 k = m ∧ ((1055:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1056 (hc0 : 1 ≤ 1056) (hc1 : 1056 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1056 k = m ∧ ((1056:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1057 (hc0 : 1 ≤ 1057) (hc1 : 1057 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1057 k = m ∧ ((1057:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1058 (hc0 : 1 ≤ 1058) (hc1 : 1058 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1058 k = m ∧ ((1058:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1059 (hc0 : 1 ≤ 1059) (hc1 : 1059 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1059 k = m ∧ ((1059:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1060 (hc0 : 1 ≤ 1060) (hc1 : 1060 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1060 k = m ∧ ((1060:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1061 (hc0 : 1 ≤ 1061) (hc1 : 1061 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1061 k = m ∧ ((1061:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1062 (hc0 : 1 ≤ 1062) (hc1 : 1062 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1062 k = m ∧ ((1062:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1063 (hc0 : 1 ≤ 1063) (hc1 : 1063 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1063 k = m ∧ ((1063:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1064 (hc0 : 1 ≤ 1064) (hc1 : 1064 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1064 k = m ∧ ((1064:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1065 (hc0 : 1 ≤ 1065) (hc1 : 1065 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1065 k = m ∧ ((1065:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1066 (hc0 : 1 ≤ 1066) (hc1 : 1066 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1066 k = m ∧ ((1066:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1067 (hc0 : 1 ≤ 1067) (hc1 : 1067 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1067 k = m ∧ ((1067:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1068 (hc0 : 1 ≤ 1068) (hc1 : 1068 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1068 k = m ∧ ((1068:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1069 (hc0 : 1 ≤ 1069) (hc1 : 1069 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1069 k = m ∧ ((1069:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1070 (hc0 : 1 ≤ 1070) (hc1 : 1070 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1070 k = m ∧ ((1070:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1071 (hc0 : 1 ≤ 1071) (hc1 : 1071 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1071 k = m ∧ ((1071:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1072 (hc0 : 1 ≤ 1072) (hc1 : 1072 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1072 k = m ∧ ((1072:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1073 (hc0 : 1 ≤ 1073) (hc1 : 1073 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1073 k = m ∧ ((1073:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1074 (hc0 : 1 ≤ 1074) (hc1 : 1074 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1074 k = m ∧ ((1074:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1075 (hc0 : 1 ≤ 1075) (hc1 : 1075 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1075 k = m ∧ ((1075:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1076 (hc0 : 1 ≤ 1076) (hc1 : 1076 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1076 k = m ∧ ((1076:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1077 (hc0 : 1 ≤ 1077) (hc1 : 1077 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1077 k = m ∧ ((1077:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1078 (hc0 : 1 ≤ 1078) (hc1 : 1078 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1078 k = m ∧ ((1078:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1079 (hc0 : 1 ≤ 1079) (hc1 : 1079 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1079 k = m ∧ ((1079:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1080 (hc0 : 1 ≤ 1080) (hc1 : 1080 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1080 k = m ∧ ((1080:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1081 (hc0 : 1 ≤ 1081) (hc1 : 1081 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1081 k = m ∧ ((1081:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1082 (hc0 : 1 ≤ 1082) (hc1 : 1082 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1082 k = m ∧ ((1082:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1083 (hc0 : 1 ≤ 1083) (hc1 : 1083 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1083 k = m ∧ ((1083:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1084 (hc0 : 1 ≤ 1084) (hc1 : 1084 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1084 k = m ∧ ((1084:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1085 (hc0 : 1 ≤ 1085) (hc1 : 1085 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1085 k = m ∧ ((1085:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1086 (hc0 : 1 ≤ 1086) (hc1 : 1086 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1086 k = m ∧ ((1086:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1087 (hc0 : 1 ≤ 1087) (hc1 : 1087 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1087 k = m ∧ ((1087:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1088 (hc0 : 1 ≤ 1088) (hc1 : 1088 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1088 k = m ∧ ((1088:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1089 (hc0 : 1 ≤ 1089) (hc1 : 1089 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1089 k = m ∧ ((1089:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1090 (hc0 : 1 ≤ 1090) (hc1 : 1090 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1090 k = m ∧ ((1090:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1091 (hc0 : 1 ≤ 1091) (hc1 : 1091 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1091 k = m ∧ ((1091:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1092 (hc0 : 1 ≤ 1092) (hc1 : 1092 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1092 k = m ∧ ((1092:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1093 (hc0 : 1 ≤ 1093) (hc1 : 1093 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1093 k = m ∧ ((1093:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1094 (hc0 : 1 ≤ 1094) (hc1 : 1094 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1094 k = m ∧ ((1094:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1095 (hc0 : 1 ≤ 1095) (hc1 : 1095 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1095 k = m ∧ ((1095:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1096 (hc0 : 1 ≤ 1096) (hc1 : 1096 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1096 k = m ∧ ((1096:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1097 (hc0 : 1 ≤ 1097) (hc1 : 1097 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1097 k = m ∧ ((1097:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1098 (hc0 : 1 ≤ 1098) (hc1 : 1098 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1098 k = m ∧ ((1098:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1099 (hc0 : 1 ≤ 1099) (hc1 : 1099 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1099 k = m ∧ ((1099:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1100 (hc0 : 1 ≤ 1100) (hc1 : 1100 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1100 k = m ∧ ((1100:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1101 (hc0 : 1 ≤ 1101) (hc1 : 1101 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1101 k = m ∧ ((1101:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1102 (hc0 : 1 ≤ 1102) (hc1 : 1102 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1102 k = m ∧ ((1102:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1103 (hc0 : 1 ≤ 1103) (hc1 : 1103 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1103 k = m ∧ ((1103:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1104 (hc0 : 1 ≤ 1104) (hc1 : 1104 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1104 k = m ∧ ((1104:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1105 (hc0 : 1 ≤ 1105) (hc1 : 1105 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1105 k = m ∧ ((1105:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1106 (hc0 : 1 ≤ 1106) (hc1 : 1106 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1106 k = m ∧ ((1106:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1107 (hc0 : 1 ≤ 1107) (hc1 : 1107 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1107 k = m ∧ ((1107:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1108 (hc0 : 1 ≤ 1108) (hc1 : 1108 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1108 k = m ∧ ((1108:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1109 (hc0 : 1 ≤ 1109) (hc1 : 1109 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1109 k = m ∧ ((1109:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1110 (hc0 : 1 ≤ 1110) (hc1 : 1110 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1110 k = m ∧ ((1110:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1111 (hc0 : 1 ≤ 1111) (hc1 : 1111 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1111 k = m ∧ ((1111:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1112 (hc0 : 1 ≤ 1112) (hc1 : 1112 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1112 k = m ∧ ((1112:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1113 (hc0 : 1 ≤ 1113) (hc1 : 1113 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1113 k = m ∧ ((1113:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1114 (hc0 : 1 ≤ 1114) (hc1 : 1114 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1114 k = m ∧ ((1114:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1115 (hc0 : 1 ≤ 1115) (hc1 : 1115 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1115 k = m ∧ ((1115:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1116 (hc0 : 1 ≤ 1116) (hc1 : 1116 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1116 k = m ∧ ((1116:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1117 (hc0 : 1 ≤ 1117) (hc1 : 1117 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1117 k = m ∧ ((1117:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1118 (hc0 : 1 ≤ 1118) (hc1 : 1118 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1118 k = m ∧ ((1118:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1119 (hc0 : 1 ≤ 1119) (hc1 : 1119 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1119 k = m ∧ ((1119:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1120 (hc0 : 1 ≤ 1120) (hc1 : 1120 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1120 k = m ∧ ((1120:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1121 (hc0 : 1 ≤ 1121) (hc1 : 1121 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1121 k = m ∧ ((1121:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1122 (hc0 : 1 ≤ 1122) (hc1 : 1122 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1122 k = m ∧ ((1122:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1123 (hc0 : 1 ≤ 1123) (hc1 : 1123 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1123 k = m ∧ ((1123:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1124 (hc0 : 1 ≤ 1124) (hc1 : 1124 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1124 k = m ∧ ((1124:ℕ) : ℤ) < m :=
  by exact ⟨9, by norm_num, 111520, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1125 (hc0 : 1 ≤ 1125) (hc1 : 1125 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1125 k = m ∧ ((1125:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1126 (hc0 : 1 ≤ 1126) (hc1 : 1126 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1126 k = m ∧ ((1126:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1127 (hc0 : 1 ≤ 1127) (hc1 : 1127 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1127 k = m ∧ ((1127:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1128 (hc0 : 1 ≤ 1128) (hc1 : 1128 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1128 k = m ∧ ((1128:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1129 (hc0 : 1 ≤ 1129) (hc1 : 1129 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1129 k = m ∧ ((1129:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1130 (hc0 : 1 ≤ 1130) (hc1 : 1130 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1130 k = m ∧ ((1130:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1131 (hc0 : 1 ≤ 1131) (hc1 : 1131 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1131 k = m ∧ ((1131:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1132 (hc0 : 1 ≤ 1132) (hc1 : 1132 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1132 k = m ∧ ((1132:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1133 (hc0 : 1 ≤ 1133) (hc1 : 1133 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1133 k = m ∧ ((1133:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1134 (hc0 : 1 ≤ 1134) (hc1 : 1134 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1134 k = m ∧ ((1134:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1135 (hc0 : 1 ≤ 1135) (hc1 : 1135 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1135 k = m ∧ ((1135:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1136 (hc0 : 1 ≤ 1136) (hc1 : 1136 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1136 k = m ∧ ((1136:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1137 (hc0 : 1 ≤ 1137) (hc1 : 1137 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1137 k = m ∧ ((1137:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1138 (hc0 : 1 ≤ 1138) (hc1 : 1138 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1138 k = m ∧ ((1138:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1139 (hc0 : 1 ≤ 1139) (hc1 : 1139 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1139 k = m ∧ ((1139:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1140 (hc0 : 1 ≤ 1140) (hc1 : 1140 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1140 k = m ∧ ((1140:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1141 (hc0 : 1 ≤ 1141) (hc1 : 1141 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1141 k = m ∧ ((1141:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1142 (hc0 : 1 ≤ 1142) (hc1 : 1142 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1142 k = m ∧ ((1142:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1143 (hc0 : 1 ≤ 1143) (hc1 : 1143 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1143 k = m ∧ ((1143:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1144 (hc0 : 1 ≤ 1144) (hc1 : 1144 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1144 k = m ∧ ((1144:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1145 (hc0 : 1 ≤ 1145) (hc1 : 1145 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1145 k = m ∧ ((1145:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1146 (hc0 : 1 ≤ 1146) (hc1 : 1146 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1146 k = m ∧ ((1146:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1147 (hc0 : 1 ≤ 1147) (hc1 : 1147 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1147 k = m ∧ ((1147:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1148 (hc0 : 1 ≤ 1148) (hc1 : 1148 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1148 k = m ∧ ((1148:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1149 (hc0 : 1 ≤ 1149) (hc1 : 1149 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1149 k = m ∧ ((1149:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1150 (hc0 : 1 ≤ 1150) (hc1 : 1150 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1150 k = m ∧ ((1150:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1151 (hc0 : 1 ≤ 1151) (hc1 : 1151 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1151 k = m ∧ ((1151:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1152 (hc0 : 1 ≤ 1152) (hc1 : 1152 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1152 k = m ∧ ((1152:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1153 (hc0 : 1 ≤ 1153) (hc1 : 1153 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1153 k = m ∧ ((1153:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1154 (hc0 : 1 ≤ 1154) (hc1 : 1154 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1154 k = m ∧ ((1154:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1155 (hc0 : 1 ≤ 1155) (hc1 : 1155 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1155 k = m ∧ ((1155:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1156 (hc0 : 1 ≤ 1156) (hc1 : 1156 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1156 k = m ∧ ((1156:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1157 (hc0 : 1 ≤ 1157) (hc1 : 1157 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1157 k = m ∧ ((1157:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1158 (hc0 : 1 ≤ 1158) (hc1 : 1158 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1158 k = m ∧ ((1158:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1159 (hc0 : 1 ≤ 1159) (hc1 : 1159 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1159 k = m ∧ ((1159:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1160 (hc0 : 1 ≤ 1160) (hc1 : 1160 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1160 k = m ∧ ((1160:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1161 (hc0 : 1 ≤ 1161) (hc1 : 1161 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1161 k = m ∧ ((1161:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1162 (hc0 : 1 ≤ 1162) (hc1 : 1162 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1162 k = m ∧ ((1162:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1163 (hc0 : 1 ≤ 1163) (hc1 : 1163 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1163 k = m ∧ ((1163:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1164 (hc0 : 1 ≤ 1164) (hc1 : 1164 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1164 k = m ∧ ((1164:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1165 (hc0 : 1 ≤ 1165) (hc1 : 1165 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1165 k = m ∧ ((1165:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1166 (hc0 : 1 ≤ 1166) (hc1 : 1166 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1166 k = m ∧ ((1166:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1167 (hc0 : 1 ≤ 1167) (hc1 : 1167 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1167 k = m ∧ ((1167:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1168 (hc0 : 1 ≤ 1168) (hc1 : 1168 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1168 k = m ∧ ((1168:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1169 (hc0 : 1 ≤ 1169) (hc1 : 1169 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1169 k = m ∧ ((1169:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1170 (hc0 : 1 ≤ 1170) (hc1 : 1170 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1170 k = m ∧ ((1170:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1171 (hc0 : 1 ≤ 1171) (hc1 : 1171 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1171 k = m ∧ ((1171:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1172 (hc0 : 1 ≤ 1172) (hc1 : 1172 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1172 k = m ∧ ((1172:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1173 (hc0 : 1 ≤ 1173) (hc1 : 1173 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1173 k = m ∧ ((1173:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1174 (hc0 : 1 ≤ 1174) (hc1 : 1174 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1174 k = m ∧ ((1174:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1175 (hc0 : 1 ≤ 1175) (hc1 : 1175 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1175 k = m ∧ ((1175:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1176 (hc0 : 1 ≤ 1176) (hc1 : 1176 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1176 k = m ∧ ((1176:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1177 (hc0 : 1 ≤ 1177) (hc1 : 1177 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1177 k = m ∧ ((1177:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1178 (hc0 : 1 ≤ 1178) (hc1 : 1178 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1178 k = m ∧ ((1178:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1179 (hc0 : 1 ≤ 1179) (hc1 : 1179 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1179 k = m ∧ ((1179:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1180 (hc0 : 1 ≤ 1180) (hc1 : 1180 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1180 k = m ∧ ((1180:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1181 (hc0 : 1 ≤ 1181) (hc1 : 1181 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1181 k = m ∧ ((1181:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1182 (hc0 : 1 ≤ 1182) (hc1 : 1182 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1182 k = m ∧ ((1182:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1183 (hc0 : 1 ≤ 1183) (hc1 : 1183 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1183 k = m ∧ ((1183:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1184 (hc0 : 1 ≤ 1184) (hc1 : 1184 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1184 k = m ∧ ((1184:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1185 (hc0 : 1 ≤ 1185) (hc1 : 1185 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1185 k = m ∧ ((1185:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1186 (hc0 : 1 ≤ 1186) (hc1 : 1186 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1186 k = m ∧ ((1186:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1187 (hc0 : 1 ≤ 1187) (hc1 : 1187 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1187 k = m ∧ ((1187:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1188 (hc0 : 1 ≤ 1188) (hc1 : 1188 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1188 k = m ∧ ((1188:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1189 (hc0 : 1 ≤ 1189) (hc1 : 1189 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1189 k = m ∧ ((1189:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1190 (hc0 : 1 ≤ 1190) (hc1 : 1190 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1190 k = m ∧ ((1190:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1191 (hc0 : 1 ≤ 1191) (hc1 : 1191 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1191 k = m ∧ ((1191:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1192 (hc0 : 1 ≤ 1192) (hc1 : 1192 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1192 k = m ∧ ((1192:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1193 (hc0 : 1 ≤ 1193) (hc1 : 1193 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1193 k = m ∧ ((1193:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1194 (hc0 : 1 ≤ 1194) (hc1 : 1194 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1194 k = m ∧ ((1194:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1195 (hc0 : 1 ≤ 1195) (hc1 : 1195 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1195 k = m ∧ ((1195:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1196 (hc0 : 1 ≤ 1196) (hc1 : 1196 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1196 k = m ∧ ((1196:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1197 (hc0 : 1 ≤ 1197) (hc1 : 1197 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1197 k = m ∧ ((1197:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1198 (hc0 : 1 ≤ 1198) (hc1 : 1198 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1198 k = m ∧ ((1198:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1199 (hc0 : 1 ≤ 1199) (hc1 : 1199 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1199 k = m ∧ ((1199:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1200 (hc0 : 1 ≤ 1200) (hc1 : 1200 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1200 k = m ∧ ((1200:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1201 (hc0 : 1 ≤ 1201) (hc1 : 1201 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1201 k = m ∧ ((1201:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1202 (hc0 : 1 ≤ 1202) (hc1 : 1202 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1202 k = m ∧ ((1202:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1203 (hc0 : 1 ≤ 1203) (hc1 : 1203 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1203 k = m ∧ ((1203:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1204 (hc0 : 1 ≤ 1204) (hc1 : 1204 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1204 k = m ∧ ((1204:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1205 (hc0 : 1 ≤ 1205) (hc1 : 1205 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1205 k = m ∧ ((1205:ℕ) : ℤ) < m :=
  by exact ⟨5, by norm_num, 15495, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1206 (hc0 : 1 ≤ 1206) (hc1 : 1206 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1206 k = m ∧ ((1206:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1207 (hc0 : 1 ≤ 1207) (hc1 : 1207 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1207 k = m ∧ ((1207:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1208 (hc0 : 1 ≤ 1208) (hc1 : 1208 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1208 k = m ∧ ((1208:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1209 (hc0 : 1 ≤ 1209) (hc1 : 1209 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1209 k = m ∧ ((1209:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1210 (hc0 : 1 ≤ 1210) (hc1 : 1210 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1210 k = m ∧ ((1210:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1211 (hc0 : 1 ≤ 1211) (hc1 : 1211 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1211 k = m ∧ ((1211:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1212 (hc0 : 1 ≤ 1212) (hc1 : 1212 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1212 k = m ∧ ((1212:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1213 (hc0 : 1 ≤ 1213) (hc1 : 1213 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1213 k = m ∧ ((1213:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1214 (hc0 : 1 ≤ 1214) (hc1 : 1214 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1214 k = m ∧ ((1214:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1215 (hc0 : 1 ≤ 1215) (hc1 : 1215 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1215 k = m ∧ ((1215:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1216 (hc0 : 1 ≤ 1216) (hc1 : 1216 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1216 k = m ∧ ((1216:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1217 (hc0 : 1 ≤ 1217) (hc1 : 1217 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1217 k = m ∧ ((1217:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1218 (hc0 : 1 ≤ 1218) (hc1 : 1218 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1218 k = m ∧ ((1218:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1219 (hc0 : 1 ≤ 1219) (hc1 : 1219 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1219 k = m ∧ ((1219:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1220 (hc0 : 1 ≤ 1220) (hc1 : 1220 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1220 k = m ∧ ((1220:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1221 (hc0 : 1 ≤ 1221) (hc1 : 1221 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1221 k = m ∧ ((1221:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1222 (hc0 : 1 ≤ 1222) (hc1 : 1222 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1222 k = m ∧ ((1222:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1223 (hc0 : 1 ≤ 1223) (hc1 : 1223 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1223 k = m ∧ ((1223:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1224 (hc0 : 1 ≤ 1224) (hc1 : 1224 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1224 k = m ∧ ((1224:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1225 (hc0 : 1 ≤ 1225) (hc1 : 1225 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1225 k = m ∧ ((1225:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1226 (hc0 : 1 ≤ 1226) (hc1 : 1226 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1226 k = m ∧ ((1226:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1227 (hc0 : 1 ≤ 1227) (hc1 : 1227 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1227 k = m ∧ ((1227:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1228 (hc0 : 1 ≤ 1228) (hc1 : 1228 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1228 k = m ∧ ((1228:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1229 (hc0 : 1 ≤ 1229) (hc1 : 1229 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1229 k = m ∧ ((1229:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1230 (hc0 : 1 ≤ 1230) (hc1 : 1230 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1230 k = m ∧ ((1230:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1231 (hc0 : 1 ≤ 1231) (hc1 : 1231 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1231 k = m ∧ ((1231:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1232 (hc0 : 1 ≤ 1232) (hc1 : 1232 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1232 k = m ∧ ((1232:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1233 (hc0 : 1 ≤ 1233) (hc1 : 1233 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1233 k = m ∧ ((1233:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1234 (hc0 : 1 ≤ 1234) (hc1 : 1234 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1234 k = m ∧ ((1234:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1235 (hc0 : 1 ≤ 1235) (hc1 : 1235 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1235 k = m ∧ ((1235:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1236 (hc0 : 1 ≤ 1236) (hc1 : 1236 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1236 k = m ∧ ((1236:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1237 (hc0 : 1 ≤ 1237) (hc1 : 1237 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1237 k = m ∧ ((1237:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1238 (hc0 : 1 ≤ 1238) (hc1 : 1238 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1238 k = m ∧ ((1238:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1239 (hc0 : 1 ≤ 1239) (hc1 : 1239 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1239 k = m ∧ ((1239:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1240 (hc0 : 1 ≤ 1240) (hc1 : 1240 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1240 k = m ∧ ((1240:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1241 (hc0 : 1 ≤ 1241) (hc1 : 1241 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1241 k = m ∧ ((1241:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1242 (hc0 : 1 ≤ 1242) (hc1 : 1242 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1242 k = m ∧ ((1242:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1243 (hc0 : 1 ≤ 1243) (hc1 : 1243 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1243 k = m ∧ ((1243:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1244 (hc0 : 1 ≤ 1244) (hc1 : 1244 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1244 k = m ∧ ((1244:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1245 (hc0 : 1 ≤ 1245) (hc1 : 1245 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1245 k = m ∧ ((1245:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1246 (hc0 : 1 ≤ 1246) (hc1 : 1246 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1246 k = m ∧ ((1246:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1247 (hc0 : 1 ≤ 1247) (hc1 : 1247 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1247 k = m ∧ ((1247:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1248 (hc0 : 1 ≤ 1248) (hc1 : 1248 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1248 k = m ∧ ((1248:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1249 (hc0 : 1 ≤ 1249) (hc1 : 1249 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1249 k = m ∧ ((1249:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1250 (hc0 : 1 ≤ 1250) (hc1 : 1250 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1250 k = m ∧ ((1250:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1251 (hc0 : 1 ≤ 1251) (hc1 : 1251 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1251 k = m ∧ ((1251:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1252 (hc0 : 1 ≤ 1252) (hc1 : 1252 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1252 k = m ∧ ((1252:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1253 (hc0 : 1 ≤ 1253) (hc1 : 1253 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1253 k = m ∧ ((1253:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1254 (hc0 : 1 ≤ 1254) (hc1 : 1254 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1254 k = m ∧ ((1254:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1255 (hc0 : 1 ≤ 1255) (hc1 : 1255 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1255 k = m ∧ ((1255:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1256 (hc0 : 1 ≤ 1256) (hc1 : 1256 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1256 k = m ∧ ((1256:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1257 (hc0 : 1 ≤ 1257) (hc1 : 1257 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1257 k = m ∧ ((1257:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1258 (hc0 : 1 ≤ 1258) (hc1 : 1258 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1258 k = m ∧ ((1258:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1259 (hc0 : 1 ≤ 1259) (hc1 : 1259 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1259 k = m ∧ ((1259:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1260 (hc0 : 1 ≤ 1260) (hc1 : 1260 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1260 k = m ∧ ((1260:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1261 (hc0 : 1 ≤ 1261) (hc1 : 1261 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1261 k = m ∧ ((1261:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1262 (hc0 : 1 ≤ 1262) (hc1 : 1262 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1262 k = m ∧ ((1262:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1263 (hc0 : 1 ≤ 1263) (hc1 : 1263 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1263 k = m ∧ ((1263:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1264 (hc0 : 1 ≤ 1264) (hc1 : 1264 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1264 k = m ∧ ((1264:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1265 (hc0 : 1 ≤ 1265) (hc1 : 1265 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1265 k = m ∧ ((1265:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1266 (hc0 : 1 ≤ 1266) (hc1 : 1266 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1266 k = m ∧ ((1266:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1267 (hc0 : 1 ≤ 1267) (hc1 : 1267 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1267 k = m ∧ ((1267:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1268 (hc0 : 1 ≤ 1268) (hc1 : 1268 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1268 k = m ∧ ((1268:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1269 (hc0 : 1 ≤ 1269) (hc1 : 1269 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1269 k = m ∧ ((1269:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1270 (hc0 : 1 ≤ 1270) (hc1 : 1270 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1270 k = m ∧ ((1270:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1271 (hc0 : 1 ≤ 1271) (hc1 : 1271 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1271 k = m ∧ ((1271:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1272 (hc0 : 1 ≤ 1272) (hc1 : 1272 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1272 k = m ∧ ((1272:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1273 (hc0 : 1 ≤ 1273) (hc1 : 1273 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1273 k = m ∧ ((1273:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1274 (hc0 : 1 ≤ 1274) (hc1 : 1274 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1274 k = m ∧ ((1274:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1275 (hc0 : 1 ≤ 1275) (hc1 : 1275 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1275 k = m ∧ ((1275:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1276 (hc0 : 1 ≤ 1276) (hc1 : 1276 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1276 k = m ∧ ((1276:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1277 (hc0 : 1 ≤ 1277) (hc1 : 1277 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1277 k = m ∧ ((1277:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1278 (hc0 : 1 ≤ 1278) (hc1 : 1278 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1278 k = m ∧ ((1278:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1279 (hc0 : 1 ≤ 1279) (hc1 : 1279 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1279 k = m ∧ ((1279:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1280 (hc0 : 1 ≤ 1280) (hc1 : 1280 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1280 k = m ∧ ((1280:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1281 (hc0 : 1 ≤ 1281) (hc1 : 1281 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1281 k = m ∧ ((1281:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1282 (hc0 : 1 ≤ 1282) (hc1 : 1282 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1282 k = m ∧ ((1282:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1283 (hc0 : 1 ≤ 1283) (hc1 : 1283 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1283 k = m ∧ ((1283:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1284 (hc0 : 1 ≤ 1284) (hc1 : 1284 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1284 k = m ∧ ((1284:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1285 (hc0 : 1 ≤ 1285) (hc1 : 1285 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1285 k = m ∧ ((1285:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1286 (hc0 : 1 ≤ 1286) (hc1 : 1286 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1286 k = m ∧ ((1286:ℕ) : ℤ) < m :=
  by exact ⟨12, by norm_num, 590755, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1287 (hc0 : 1 ≤ 1287) (hc1 : 1287 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1287 k = m ∧ ((1287:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1288 (hc0 : 1 ≤ 1288) (hc1 : 1288 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1288 k = m ∧ ((1288:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1289 (hc0 : 1 ≤ 1289) (hc1 : 1289 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1289 k = m ∧ ((1289:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1290 (hc0 : 1 ≤ 1290) (hc1 : 1290 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1290 k = m ∧ ((1290:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1291 (hc0 : 1 ≤ 1291) (hc1 : 1291 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1291 k = m ∧ ((1291:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1292 (hc0 : 1 ≤ 1292) (hc1 : 1292 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1292 k = m ∧ ((1292:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1293 (hc0 : 1 ≤ 1293) (hc1 : 1293 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1293 k = m ∧ ((1293:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1294 (hc0 : 1 ≤ 1294) (hc1 : 1294 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1294 k = m ∧ ((1294:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1295 (hc0 : 1 ≤ 1295) (hc1 : 1295 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1295 k = m ∧ ((1295:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1296 (hc0 : 1 ≤ 1296) (hc1 : 1296 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1296 k = m ∧ ((1296:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1297 (hc0 : 1 ≤ 1297) (hc1 : 1297 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1297 k = m ∧ ((1297:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1298 (hc0 : 1 ≤ 1298) (hc1 : 1298 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1298 k = m ∧ ((1298:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1299 (hc0 : 1 ≤ 1299) (hc1 : 1299 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1299 k = m ∧ ((1299:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1300 (hc0 : 1 ≤ 1300) (hc1 : 1300 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1300 k = m ∧ ((1300:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1301 (hc0 : 1 ≤ 1301) (hc1 : 1301 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1301 k = m ∧ ((1301:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1302 (hc0 : 1 ≤ 1302) (hc1 : 1302 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1302 k = m ∧ ((1302:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1303 (hc0 : 1 ≤ 1303) (hc1 : 1303 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1303 k = m ∧ ((1303:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1304 (hc0 : 1 ≤ 1304) (hc1 : 1304 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1304 k = m ∧ ((1304:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1305 (hc0 : 1 ≤ 1305) (hc1 : 1305 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1305 k = m ∧ ((1305:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1306 (hc0 : 1 ≤ 1306) (hc1 : 1306 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1306 k = m ∧ ((1306:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1307 (hc0 : 1 ≤ 1307) (hc1 : 1307 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1307 k = m ∧ ((1307:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1308 (hc0 : 1 ≤ 1308) (hc1 : 1308 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1308 k = m ∧ ((1308:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1309 (hc0 : 1 ≤ 1309) (hc1 : 1309 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1309 k = m ∧ ((1309:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1310 (hc0 : 1 ≤ 1310) (hc1 : 1310 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1310 k = m ∧ ((1310:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1311 (hc0 : 1 ≤ 1311) (hc1 : 1311 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1311 k = m ∧ ((1311:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1312 (hc0 : 1 ≤ 1312) (hc1 : 1312 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1312 k = m ∧ ((1312:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1313 (hc0 : 1 ≤ 1313) (hc1 : 1313 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1313 k = m ∧ ((1313:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1314 (hc0 : 1 ≤ 1314) (hc1 : 1314 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1314 k = m ∧ ((1314:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1315 (hc0 : 1 ≤ 1315) (hc1 : 1315 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1315 k = m ∧ ((1315:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1316 (hc0 : 1 ≤ 1316) (hc1 : 1316 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1316 k = m ∧ ((1316:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1317 (hc0 : 1 ≤ 1317) (hc1 : 1317 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1317 k = m ∧ ((1317:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1318 (hc0 : 1 ≤ 1318) (hc1 : 1318 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1318 k = m ∧ ((1318:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1319 (hc0 : 1 ≤ 1319) (hc1 : 1319 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1319 k = m ∧ ((1319:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1320 (hc0 : 1 ≤ 1320) (hc1 : 1320 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1320 k = m ∧ ((1320:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1321 (hc0 : 1 ≤ 1321) (hc1 : 1321 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1321 k = m ∧ ((1321:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1322 (hc0 : 1 ≤ 1322) (hc1 : 1322 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1322 k = m ∧ ((1322:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1323 (hc0 : 1 ≤ 1323) (hc1 : 1323 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1323 k = m ∧ ((1323:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1324 (hc0 : 1 ≤ 1324) (hc1 : 1324 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1324 k = m ∧ ((1324:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1325 (hc0 : 1 ≤ 1325) (hc1 : 1325 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1325 k = m ∧ ((1325:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1326 (hc0 : 1 ≤ 1326) (hc1 : 1326 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1326 k = m ∧ ((1326:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1327 (hc0 : 1 ≤ 1327) (hc1 : 1327 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1327 k = m ∧ ((1327:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1328 (hc0 : 1 ≤ 1328) (hc1 : 1328 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1328 k = m ∧ ((1328:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1329 (hc0 : 1 ≤ 1329) (hc1 : 1329 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1329 k = m ∧ ((1329:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1330 (hc0 : 1 ≤ 1330) (hc1 : 1330 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1330 k = m ∧ ((1330:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1331 (hc0 : 1 ≤ 1331) (hc1 : 1331 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1331 k = m ∧ ((1331:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1332 (hc0 : 1 ≤ 1332) (hc1 : 1332 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1332 k = m ∧ ((1332:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1333 (hc0 : 1 ≤ 1333) (hc1 : 1333 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1333 k = m ∧ ((1333:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1334 (hc0 : 1 ≤ 1334) (hc1 : 1334 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1334 k = m ∧ ((1334:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1335 (hc0 : 1 ≤ 1335) (hc1 : 1335 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1335 k = m ∧ ((1335:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1336 (hc0 : 1 ≤ 1336) (hc1 : 1336 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1336 k = m ∧ ((1336:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1337 (hc0 : 1 ≤ 1337) (hc1 : 1337 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1337 k = m ∧ ((1337:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1338 (hc0 : 1 ≤ 1338) (hc1 : 1338 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1338 k = m ∧ ((1338:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1339 (hc0 : 1 ≤ 1339) (hc1 : 1339 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1339 k = m ∧ ((1339:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1340 (hc0 : 1 ≤ 1340) (hc1 : 1340 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1340 k = m ∧ ((1340:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1341 (hc0 : 1 ≤ 1341) (hc1 : 1341 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1341 k = m ∧ ((1341:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1342 (hc0 : 1 ≤ 1342) (hc1 : 1342 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1342 k = m ∧ ((1342:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1343 (hc0 : 1 ≤ 1343) (hc1 : 1343 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1343 k = m ∧ ((1343:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1344 (hc0 : 1 ≤ 1344) (hc1 : 1344 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1344 k = m ∧ ((1344:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1345 (hc0 : 1 ≤ 1345) (hc1 : 1345 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1345 k = m ∧ ((1345:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1346 (hc0 : 1 ≤ 1346) (hc1 : 1346 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1346 k = m ∧ ((1346:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1347 (hc0 : 1 ≤ 1347) (hc1 : 1347 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1347 k = m ∧ ((1347:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1348 (hc0 : 1 ≤ 1348) (hc1 : 1348 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1348 k = m ∧ ((1348:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1349 (hc0 : 1 ≤ 1349) (hc1 : 1349 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1349 k = m ∧ ((1349:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1350 (hc0 : 1 ≤ 1350) (hc1 : 1350 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1350 k = m ∧ ((1350:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1351 (hc0 : 1 ≤ 1351) (hc1 : 1351 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1351 k = m ∧ ((1351:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1352 (hc0 : 1 ≤ 1352) (hc1 : 1352 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1352 k = m ∧ ((1352:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1353 (hc0 : 1 ≤ 1353) (hc1 : 1353 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1353 k = m ∧ ((1353:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1354 (hc0 : 1 ≤ 1354) (hc1 : 1354 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1354 k = m ∧ ((1354:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1355 (hc0 : 1 ≤ 1355) (hc1 : 1355 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1355 k = m ∧ ((1355:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1356 (hc0 : 1 ≤ 1356) (hc1 : 1356 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1356 k = m ∧ ((1356:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1357 (hc0 : 1 ≤ 1357) (hc1 : 1357 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1357 k = m ∧ ((1357:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1358 (hc0 : 1 ≤ 1358) (hc1 : 1358 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1358 k = m ∧ ((1358:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1359 (hc0 : 1 ≤ 1359) (hc1 : 1359 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1359 k = m ∧ ((1359:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1360 (hc0 : 1 ≤ 1360) (hc1 : 1360 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1360 k = m ∧ ((1360:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1361 (hc0 : 1 ≤ 1361) (hc1 : 1361 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1361 k = m ∧ ((1361:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1362 (hc0 : 1 ≤ 1362) (hc1 : 1362 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1362 k = m ∧ ((1362:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1363 (hc0 : 1 ≤ 1363) (hc1 : 1363 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1363 k = m ∧ ((1363:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1364 (hc0 : 1 ≤ 1364) (hc1 : 1364 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1364 k = m ∧ ((1364:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1365 (hc0 : 1 ≤ 1365) (hc1 : 1365 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1365 k = m ∧ ((1365:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1366 (hc0 : 1 ≤ 1366) (hc1 : 1366 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1366 k = m ∧ ((1366:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1367 (hc0 : 1 ≤ 1367) (hc1 : 1367 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1367 k = m ∧ ((1367:ℕ) : ℤ) < m :=
  by exact ⟨8, by norm_num, 81380, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1368 (hc0 : 1 ≤ 1368) (hc1 : 1368 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1368 k = m ∧ ((1368:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1369 (hc0 : 1 ≤ 1369) (hc1 : 1369 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1369 k = m ∧ ((1369:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1370 (hc0 : 1 ≤ 1370) (hc1 : 1370 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1370 k = m ∧ ((1370:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1371 (hc0 : 1 ≤ 1371) (hc1 : 1371 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1371 k = m ∧ ((1371:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1372 (hc0 : 1 ≤ 1372) (hc1 : 1372 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1372 k = m ∧ ((1372:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1373 (hc0 : 1 ≤ 1373) (hc1 : 1373 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1373 k = m ∧ ((1373:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1374 (hc0 : 1 ≤ 1374) (hc1 : 1374 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1374 k = m ∧ ((1374:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1375 (hc0 : 1 ≤ 1375) (hc1 : 1375 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1375 k = m ∧ ((1375:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1376 (hc0 : 1 ≤ 1376) (hc1 : 1376 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1376 k = m ∧ ((1376:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1377 (hc0 : 1 ≤ 1377) (hc1 : 1377 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1377 k = m ∧ ((1377:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1378 (hc0 : 1 ≤ 1378) (hc1 : 1378 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1378 k = m ∧ ((1378:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1379 (hc0 : 1 ≤ 1379) (hc1 : 1379 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1379 k = m ∧ ((1379:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1380 (hc0 : 1 ≤ 1380) (hc1 : 1380 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1380 k = m ∧ ((1380:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1381 (hc0 : 1 ≤ 1381) (hc1 : 1381 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1381 k = m ∧ ((1381:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1382 (hc0 : 1 ≤ 1382) (hc1 : 1382 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1382 k = m ∧ ((1382:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1383 (hc0 : 1 ≤ 1383) (hc1 : 1383 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1383 k = m ∧ ((1383:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1384 (hc0 : 1 ≤ 1384) (hc1 : 1384 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1384 k = m ∧ ((1384:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1385 (hc0 : 1 ≤ 1385) (hc1 : 1385 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1385 k = m ∧ ((1385:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1386 (hc0 : 1 ≤ 1386) (hc1 : 1386 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1386 k = m ∧ ((1386:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1387 (hc0 : 1 ≤ 1387) (hc1 : 1387 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1387 k = m ∧ ((1387:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1388 (hc0 : 1 ≤ 1388) (hc1 : 1388 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1388 k = m ∧ ((1388:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1389 (hc0 : 1 ≤ 1389) (hc1 : 1389 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1389 k = m ∧ ((1389:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1390 (hc0 : 1 ≤ 1390) (hc1 : 1390 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1390 k = m ∧ ((1390:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1391 (hc0 : 1 ≤ 1391) (hc1 : 1391 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1391 k = m ∧ ((1391:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1392 (hc0 : 1 ≤ 1392) (hc1 : 1392 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1392 k = m ∧ ((1392:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1393 (hc0 : 1 ≤ 1393) (hc1 : 1393 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1393 k = m ∧ ((1393:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1394 (hc0 : 1 ≤ 1394) (hc1 : 1394 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1394 k = m ∧ ((1394:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1395 (hc0 : 1 ≤ 1395) (hc1 : 1395 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1395 k = m ∧ ((1395:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1396 (hc0 : 1 ≤ 1396) (hc1 : 1396 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1396 k = m ∧ ((1396:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1397 (hc0 : 1 ≤ 1397) (hc1 : 1397 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1397 k = m ∧ ((1397:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1398 (hc0 : 1 ≤ 1398) (hc1 : 1398 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1398 k = m ∧ ((1398:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1399 (hc0 : 1 ≤ 1399) (hc1 : 1399 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1399 k = m ∧ ((1399:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1400 (hc0 : 1 ≤ 1400) (hc1 : 1400 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1400 k = m ∧ ((1400:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1401 (hc0 : 1 ≤ 1401) (hc1 : 1401 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1401 k = m ∧ ((1401:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1402 (hc0 : 1 ≤ 1402) (hc1 : 1402 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1402 k = m ∧ ((1402:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1403 (hc0 : 1 ≤ 1403) (hc1 : 1403 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1403 k = m ∧ ((1403:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1404 (hc0 : 1 ≤ 1404) (hc1 : 1404 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1404 k = m ∧ ((1404:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1405 (hc0 : 1 ≤ 1405) (hc1 : 1405 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1405 k = m ∧ ((1405:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1406 (hc0 : 1 ≤ 1406) (hc1 : 1406 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1406 k = m ∧ ((1406:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1407 (hc0 : 1 ≤ 1407) (hc1 : 1407 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1407 k = m ∧ ((1407:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1408 (hc0 : 1 ≤ 1408) (hc1 : 1408 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1408 k = m ∧ ((1408:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1409 (hc0 : 1 ≤ 1409) (hc1 : 1409 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1409 k = m ∧ ((1409:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1410 (hc0 : 1 ≤ 1410) (hc1 : 1410 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1410 k = m ∧ ((1410:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1411 (hc0 : 1 ≤ 1411) (hc1 : 1411 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1411 k = m ∧ ((1411:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1412 (hc0 : 1 ≤ 1412) (hc1 : 1412 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1412 k = m ∧ ((1412:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1413 (hc0 : 1 ≤ 1413) (hc1 : 1413 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1413 k = m ∧ ((1413:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1414 (hc0 : 1 ≤ 1414) (hc1 : 1414 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1414 k = m ∧ ((1414:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1415 (hc0 : 1 ≤ 1415) (hc1 : 1415 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1415 k = m ∧ ((1415:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1416 (hc0 : 1 ≤ 1416) (hc1 : 1416 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1416 k = m ∧ ((1416:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1417 (hc0 : 1 ≤ 1417) (hc1 : 1417 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1417 k = m ∧ ((1417:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1418 (hc0 : 1 ≤ 1418) (hc1 : 1418 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1418 k = m ∧ ((1418:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1419 (hc0 : 1 ≤ 1419) (hc1 : 1419 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1419 k = m ∧ ((1419:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1420 (hc0 : 1 ≤ 1420) (hc1 : 1420 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1420 k = m ∧ ((1420:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1421 (hc0 : 1 ≤ 1421) (hc1 : 1421 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1421 k = m ∧ ((1421:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1422 (hc0 : 1 ≤ 1422) (hc1 : 1422 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1422 k = m ∧ ((1422:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1423 (hc0 : 1 ≤ 1423) (hc1 : 1423 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1423 k = m ∧ ((1423:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1424 (hc0 : 1 ≤ 1424) (hc1 : 1424 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1424 k = m ∧ ((1424:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1425 (hc0 : 1 ≤ 1425) (hc1 : 1425 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1425 k = m ∧ ((1425:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1426 (hc0 : 1 ≤ 1426) (hc1 : 1426 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1426 k = m ∧ ((1426:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1427 (hc0 : 1 ≤ 1427) (hc1 : 1427 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1427 k = m ∧ ((1427:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1428 (hc0 : 1 ≤ 1428) (hc1 : 1428 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1428 k = m ∧ ((1428:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1429 (hc0 : 1 ≤ 1429) (hc1 : 1429 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1429 k = m ∧ ((1429:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1430 (hc0 : 1 ≤ 1430) (hc1 : 1430 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1430 k = m ∧ ((1430:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1431 (hc0 : 1 ≤ 1431) (hc1 : 1431 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1431 k = m ∧ ((1431:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1432 (hc0 : 1 ≤ 1432) (hc1 : 1432 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1432 k = m ∧ ((1432:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1433 (hc0 : 1 ≤ 1433) (hc1 : 1433 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1433 k = m ∧ ((1433:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1434 (hc0 : 1 ≤ 1434) (hc1 : 1434 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1434 k = m ∧ ((1434:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1435 (hc0 : 1 ≤ 1435) (hc1 : 1435 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1435 k = m ∧ ((1435:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1436 (hc0 : 1 ≤ 1436) (hc1 : 1436 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1436 k = m ∧ ((1436:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1437 (hc0 : 1 ≤ 1437) (hc1 : 1437 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1437 k = m ∧ ((1437:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1438 (hc0 : 1 ≤ 1438) (hc1 : 1438 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1438 k = m ∧ ((1438:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1439 (hc0 : 1 ≤ 1439) (hc1 : 1439 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1439 k = m ∧ ((1439:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1440 (hc0 : 1 ≤ 1440) (hc1 : 1440 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1440 k = m ∧ ((1440:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1441 (hc0 : 1 ≤ 1441) (hc1 : 1441 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1441 k = m ∧ ((1441:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1442 (hc0 : 1 ≤ 1442) (hc1 : 1442 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1442 k = m ∧ ((1442:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1443 (hc0 : 1 ≤ 1443) (hc1 : 1443 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1443 k = m ∧ ((1443:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1444 (hc0 : 1 ≤ 1444) (hc1 : 1444 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1444 k = m ∧ ((1444:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1445 (hc0 : 1 ≤ 1445) (hc1 : 1445 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1445 k = m ∧ ((1445:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1446 (hc0 : 1 ≤ 1446) (hc1 : 1446 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1446 k = m ∧ ((1446:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1447 (hc0 : 1 ≤ 1447) (hc1 : 1447 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1447 k = m ∧ ((1447:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1448 (hc0 : 1 ≤ 1448) (hc1 : 1448 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1448 k = m ∧ ((1448:ℕ) : ℤ) < m :=
  by exact ⟨5, by norm_num, 18620, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1449 (hc0 : 1 ≤ 1449) (hc1 : 1449 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1449 k = m ∧ ((1449:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1450 (hc0 : 1 ≤ 1450) (hc1 : 1450 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1450 k = m ∧ ((1450:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1451 (hc0 : 1 ≤ 1451) (hc1 : 1451 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1451 k = m ∧ ((1451:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1452 (hc0 : 1 ≤ 1452) (hc1 : 1452 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1452 k = m ∧ ((1452:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1453 (hc0 : 1 ≤ 1453) (hc1 : 1453 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1453 k = m ∧ ((1453:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1454 (hc0 : 1 ≤ 1454) (hc1 : 1454 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1454 k = m ∧ ((1454:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1455 (hc0 : 1 ≤ 1455) (hc1 : 1455 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1455 k = m ∧ ((1455:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1456 (hc0 : 1 ≤ 1456) (hc1 : 1456 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1456 k = m ∧ ((1456:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1457 (hc0 : 1 ≤ 1457) (hc1 : 1457 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1457 k = m ∧ ((1457:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1458 (hc0 : 1 ≤ 1458) (hc1 : 1458 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1458 k = m ∧ ((1458:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1459 (hc0 : 1 ≤ 1459) (hc1 : 1459 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1459 k = m ∧ ((1459:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1460 (hc0 : 1 ≤ 1460) (hc1 : 1460 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1460 k = m ∧ ((1460:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1461 (hc0 : 1 ≤ 1461) (hc1 : 1461 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1461 k = m ∧ ((1461:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1462 (hc0 : 1 ≤ 1462) (hc1 : 1462 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1462 k = m ∧ ((1462:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1463 (hc0 : 1 ≤ 1463) (hc1 : 1463 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1463 k = m ∧ ((1463:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1464 (hc0 : 1 ≤ 1464) (hc1 : 1464 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1464 k = m ∧ ((1464:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1465 (hc0 : 1 ≤ 1465) (hc1 : 1465 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1465 k = m ∧ ((1465:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1466 (hc0 : 1 ≤ 1466) (hc1 : 1466 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1466 k = m ∧ ((1466:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1467 (hc0 : 1 ≤ 1467) (hc1 : 1467 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1467 k = m ∧ ((1467:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1468 (hc0 : 1 ≤ 1468) (hc1 : 1468 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1468 k = m ∧ ((1468:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1469 (hc0 : 1 ≤ 1469) (hc1 : 1469 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1469 k = m ∧ ((1469:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1470 (hc0 : 1 ≤ 1470) (hc1 : 1470 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1470 k = m ∧ ((1470:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1471 (hc0 : 1 ≤ 1471) (hc1 : 1471 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1471 k = m ∧ ((1471:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1472 (hc0 : 1 ≤ 1472) (hc1 : 1472 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1472 k = m ∧ ((1472:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1473 (hc0 : 1 ≤ 1473) (hc1 : 1473 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1473 k = m ∧ ((1473:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1474 (hc0 : 1 ≤ 1474) (hc1 : 1474 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1474 k = m ∧ ((1474:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1475 (hc0 : 1 ≤ 1475) (hc1 : 1475 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1475 k = m ∧ ((1475:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1476 (hc0 : 1 ≤ 1476) (hc1 : 1476 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1476 k = m ∧ ((1476:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1477 (hc0 : 1 ≤ 1477) (hc1 : 1477 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1477 k = m ∧ ((1477:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1478 (hc0 : 1 ≤ 1478) (hc1 : 1478 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1478 k = m ∧ ((1478:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1479 (hc0 : 1 ≤ 1479) (hc1 : 1479 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1479 k = m ∧ ((1479:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1480 (hc0 : 1 ≤ 1480) (hc1 : 1480 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1480 k = m ∧ ((1480:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1481 (hc0 : 1 ≤ 1481) (hc1 : 1481 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1481 k = m ∧ ((1481:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1482 (hc0 : 1 ≤ 1482) (hc1 : 1482 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1482 k = m ∧ ((1482:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1483 (hc0 : 1 ≤ 1483) (hc1 : 1483 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1483 k = m ∧ ((1483:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1484 (hc0 : 1 ≤ 1484) (hc1 : 1484 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1484 k = m ∧ ((1484:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1485 (hc0 : 1 ≤ 1485) (hc1 : 1485 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1485 k = m ∧ ((1485:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1486 (hc0 : 1 ≤ 1486) (hc1 : 1486 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1486 k = m ∧ ((1486:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1487 (hc0 : 1 ≤ 1487) (hc1 : 1487 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1487 k = m ∧ ((1487:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1488 (hc0 : 1 ≤ 1488) (hc1 : 1488 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1488 k = m ∧ ((1488:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1489 (hc0 : 1 ≤ 1489) (hc1 : 1489 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1489 k = m ∧ ((1489:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1490 (hc0 : 1 ≤ 1490) (hc1 : 1490 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1490 k = m ∧ ((1490:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1491 (hc0 : 1 ≤ 1491) (hc1 : 1491 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1491 k = m ∧ ((1491:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1492 (hc0 : 1 ≤ 1492) (hc1 : 1492 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1492 k = m ∧ ((1492:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1493 (hc0 : 1 ≤ 1493) (hc1 : 1493 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1493 k = m ∧ ((1493:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1494 (hc0 : 1 ≤ 1494) (hc1 : 1494 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1494 k = m ∧ ((1494:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1495 (hc0 : 1 ≤ 1495) (hc1 : 1495 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1495 k = m ∧ ((1495:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1496 (hc0 : 1 ≤ 1496) (hc1 : 1496 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1496 k = m ∧ ((1496:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1497 (hc0 : 1 ≤ 1497) (hc1 : 1497 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1497 k = m ∧ ((1497:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1498 (hc0 : 1 ≤ 1498) (hc1 : 1498 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1498 k = m ∧ ((1498:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1499 (hc0 : 1 ≤ 1499) (hc1 : 1499 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1499 k = m ∧ ((1499:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1500 (hc0 : 1 ≤ 1500) (hc1 : 1500 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1500 k = m ∧ ((1500:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1501 (hc0 : 1 ≤ 1501) (hc1 : 1501 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1501 k = m ∧ ((1501:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1502 (hc0 : 1 ≤ 1502) (hc1 : 1502 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1502 k = m ∧ ((1502:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1503 (hc0 : 1 ≤ 1503) (hc1 : 1503 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1503 k = m ∧ ((1503:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1504 (hc0 : 1 ≤ 1504) (hc1 : 1504 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1504 k = m ∧ ((1504:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1505 (hc0 : 1 ≤ 1505) (hc1 : 1505 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1505 k = m ∧ ((1505:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1506 (hc0 : 1 ≤ 1506) (hc1 : 1506 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1506 k = m ∧ ((1506:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1507 (hc0 : 1 ≤ 1507) (hc1 : 1507 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1507 k = m ∧ ((1507:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1508 (hc0 : 1 ≤ 1508) (hc1 : 1508 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1508 k = m ∧ ((1508:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1509 (hc0 : 1 ≤ 1509) (hc1 : 1509 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1509 k = m ∧ ((1509:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1510 (hc0 : 1 ≤ 1510) (hc1 : 1510 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1510 k = m ∧ ((1510:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1511 (hc0 : 1 ≤ 1511) (hc1 : 1511 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1511 k = m ∧ ((1511:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1512 (hc0 : 1 ≤ 1512) (hc1 : 1512 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1512 k = m ∧ ((1512:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1513 (hc0 : 1 ≤ 1513) (hc1 : 1513 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1513 k = m ∧ ((1513:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1514 (hc0 : 1 ≤ 1514) (hc1 : 1514 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1514 k = m ∧ ((1514:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1515 (hc0 : 1 ≤ 1515) (hc1 : 1515 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1515 k = m ∧ ((1515:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1516 (hc0 : 1 ≤ 1516) (hc1 : 1516 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1516 k = m ∧ ((1516:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1517 (hc0 : 1 ≤ 1517) (hc1 : 1517 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1517 k = m ∧ ((1517:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1518 (hc0 : 1 ≤ 1518) (hc1 : 1518 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1518 k = m ∧ ((1518:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1519 (hc0 : 1 ≤ 1519) (hc1 : 1519 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1519 k = m ∧ ((1519:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1520 (hc0 : 1 ≤ 1520) (hc1 : 1520 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1520 k = m ∧ ((1520:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1521 (hc0 : 1 ≤ 1521) (hc1 : 1521 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1521 k = m ∧ ((1521:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1522 (hc0 : 1 ≤ 1522) (hc1 : 1522 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1522 k = m ∧ ((1522:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1523 (hc0 : 1 ≤ 1523) (hc1 : 1523 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1523 k = m ∧ ((1523:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1524 (hc0 : 1 ≤ 1524) (hc1 : 1524 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1524 k = m ∧ ((1524:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1525 (hc0 : 1 ≤ 1525) (hc1 : 1525 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1525 k = m ∧ ((1525:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1526 (hc0 : 1 ≤ 1526) (hc1 : 1526 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1526 k = m ∧ ((1526:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1527 (hc0 : 1 ≤ 1527) (hc1 : 1527 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1527 k = m ∧ ((1527:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1528 (hc0 : 1 ≤ 1528) (hc1 : 1528 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1528 k = m ∧ ((1528:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1529 (hc0 : 1 ≤ 1529) (hc1 : 1529 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1529 k = m ∧ ((1529:ℕ) : ℤ) < m :=
  by exact ⟨6, by norm_num, 32770, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1530 (hc0 : 1 ≤ 1530) (hc1 : 1530 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1530 k = m ∧ ((1530:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1531 (hc0 : 1 ≤ 1531) (hc1 : 1531 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1531 k = m ∧ ((1531:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1532 (hc0 : 1 ≤ 1532) (hc1 : 1532 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1532 k = m ∧ ((1532:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1533 (hc0 : 1 ≤ 1533) (hc1 : 1533 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1533 k = m ∧ ((1533:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1534 (hc0 : 1 ≤ 1534) (hc1 : 1534 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1534 k = m ∧ ((1534:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1535 (hc0 : 1 ≤ 1535) (hc1 : 1535 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1535 k = m ∧ ((1535:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1536 (hc0 : 1 ≤ 1536) (hc1 : 1536 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1536 k = m ∧ ((1536:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1537 (hc0 : 1 ≤ 1537) (hc1 : 1537 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1537 k = m ∧ ((1537:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1538 (hc0 : 1 ≤ 1538) (hc1 : 1538 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1538 k = m ∧ ((1538:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1539 (hc0 : 1 ≤ 1539) (hc1 : 1539 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1539 k = m ∧ ((1539:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1540 (hc0 : 1 ≤ 1540) (hc1 : 1540 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1540 k = m ∧ ((1540:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1541 (hc0 : 1 ≤ 1541) (hc1 : 1541 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1541 k = m ∧ ((1541:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1542 (hc0 : 1 ≤ 1542) (hc1 : 1542 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1542 k = m ∧ ((1542:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1543 (hc0 : 1 ≤ 1543) (hc1 : 1543 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1543 k = m ∧ ((1543:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1544 (hc0 : 1 ≤ 1544) (hc1 : 1544 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1544 k = m ∧ ((1544:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1545 (hc0 : 1 ≤ 1545) (hc1 : 1545 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1545 k = m ∧ ((1545:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1546 (hc0 : 1 ≤ 1546) (hc1 : 1546 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1546 k = m ∧ ((1546:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1547 (hc0 : 1 ≤ 1547) (hc1 : 1547 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1547 k = m ∧ ((1547:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1548 (hc0 : 1 ≤ 1548) (hc1 : 1548 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1548 k = m ∧ ((1548:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1549 (hc0 : 1 ≤ 1549) (hc1 : 1549 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1549 k = m ∧ ((1549:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1550 (hc0 : 1 ≤ 1550) (hc1 : 1550 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1550 k = m ∧ ((1550:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1551 (hc0 : 1 ≤ 1551) (hc1 : 1551 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1551 k = m ∧ ((1551:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1552 (hc0 : 1 ≤ 1552) (hc1 : 1552 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1552 k = m ∧ ((1552:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1553 (hc0 : 1 ≤ 1553) (hc1 : 1553 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1553 k = m ∧ ((1553:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1554 (hc0 : 1 ≤ 1554) (hc1 : 1554 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1554 k = m ∧ ((1554:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1555 (hc0 : 1 ≤ 1555) (hc1 : 1555 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1555 k = m ∧ ((1555:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1556 (hc0 : 1 ≤ 1556) (hc1 : 1556 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1556 k = m ∧ ((1556:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1557 (hc0 : 1 ≤ 1557) (hc1 : 1557 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1557 k = m ∧ ((1557:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1558 (hc0 : 1 ≤ 1558) (hc1 : 1558 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1558 k = m ∧ ((1558:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1559 (hc0 : 1 ≤ 1559) (hc1 : 1559 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1559 k = m ∧ ((1559:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1560 (hc0 : 1 ≤ 1560) (hc1 : 1560 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1560 k = m ∧ ((1560:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1561 (hc0 : 1 ≤ 1561) (hc1 : 1561 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1561 k = m ∧ ((1561:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1562 (hc0 : 1 ≤ 1562) (hc1 : 1562 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1562 k = m ∧ ((1562:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1563 (hc0 : 1 ≤ 1563) (hc1 : 1563 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1563 k = m ∧ ((1563:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1564 (hc0 : 1 ≤ 1564) (hc1 : 1564 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1564 k = m ∧ ((1564:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1565 (hc0 : 1 ≤ 1565) (hc1 : 1565 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1565 k = m ∧ ((1565:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1566 (hc0 : 1 ≤ 1566) (hc1 : 1566 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1566 k = m ∧ ((1566:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1567 (hc0 : 1 ≤ 1567) (hc1 : 1567 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1567 k = m ∧ ((1567:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1568 (hc0 : 1 ≤ 1568) (hc1 : 1568 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1568 k = m ∧ ((1568:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1569 (hc0 : 1 ≤ 1569) (hc1 : 1569 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1569 k = m ∧ ((1569:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1570 (hc0 : 1 ≤ 1570) (hc1 : 1570 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1570 k = m ∧ ((1570:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1571 (hc0 : 1 ≤ 1571) (hc1 : 1571 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1571 k = m ∧ ((1571:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1572 (hc0 : 1 ≤ 1572) (hc1 : 1572 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1572 k = m ∧ ((1572:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1573 (hc0 : 1 ≤ 1573) (hc1 : 1573 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1573 k = m ∧ ((1573:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1574 (hc0 : 1 ≤ 1574) (hc1 : 1574 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1574 k = m ∧ ((1574:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1575 (hc0 : 1 ≤ 1575) (hc1 : 1575 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1575 k = m ∧ ((1575:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1576 (hc0 : 1 ≤ 1576) (hc1 : 1576 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1576 k = m ∧ ((1576:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1577 (hc0 : 1 ≤ 1577) (hc1 : 1577 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1577 k = m ∧ ((1577:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1578 (hc0 : 1 ≤ 1578) (hc1 : 1578 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1578 k = m ∧ ((1578:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1579 (hc0 : 1 ≤ 1579) (hc1 : 1579 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1579 k = m ∧ ((1579:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1580 (hc0 : 1 ≤ 1580) (hc1 : 1580 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1580 k = m ∧ ((1580:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1581 (hc0 : 1 ≤ 1581) (hc1 : 1581 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1581 k = m ∧ ((1581:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1582 (hc0 : 1 ≤ 1582) (hc1 : 1582 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1582 k = m ∧ ((1582:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1583 (hc0 : 1 ≤ 1583) (hc1 : 1583 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1583 k = m ∧ ((1583:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1584 (hc0 : 1 ≤ 1584) (hc1 : 1584 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1584 k = m ∧ ((1584:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1585 (hc0 : 1 ≤ 1585) (hc1 : 1585 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1585 k = m ∧ ((1585:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1586 (hc0 : 1 ≤ 1586) (hc1 : 1586 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1586 k = m ∧ ((1586:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1587 (hc0 : 1 ≤ 1587) (hc1 : 1587 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1587 k = m ∧ ((1587:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1588 (hc0 : 1 ≤ 1588) (hc1 : 1588 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1588 k = m ∧ ((1588:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1589 (hc0 : 1 ≤ 1589) (hc1 : 1589 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1589 k = m ∧ ((1589:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1590 (hc0 : 1 ≤ 1590) (hc1 : 1590 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1590 k = m ∧ ((1590:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1591 (hc0 : 1 ≤ 1591) (hc1 : 1591 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1591 k = m ∧ ((1591:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1592 (hc0 : 1 ≤ 1592) (hc1 : 1592 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1592 k = m ∧ ((1592:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1593 (hc0 : 1 ≤ 1593) (hc1 : 1593 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1593 k = m ∧ ((1593:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1594 (hc0 : 1 ≤ 1594) (hc1 : 1594 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1594 k = m ∧ ((1594:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1595 (hc0 : 1 ≤ 1595) (hc1 : 1595 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1595 k = m ∧ ((1595:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1596 (hc0 : 1 ≤ 1596) (hc1 : 1596 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1596 k = m ∧ ((1596:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1597 (hc0 : 1 ≤ 1597) (hc1 : 1597 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1597 k = m ∧ ((1597:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1598 (hc0 : 1 ≤ 1598) (hc1 : 1598 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1598 k = m ∧ ((1598:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1599 (hc0 : 1 ≤ 1599) (hc1 : 1599 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1599 k = m ∧ ((1599:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1600 (hc0 : 1 ≤ 1600) (hc1 : 1600 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1600 k = m ∧ ((1600:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1601 (hc0 : 1 ≤ 1601) (hc1 : 1601 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1601 k = m ∧ ((1601:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1602 (hc0 : 1 ≤ 1602) (hc1 : 1602 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1602 k = m ∧ ((1602:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1603 (hc0 : 1 ≤ 1603) (hc1 : 1603 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1603 k = m ∧ ((1603:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1604 (hc0 : 1 ≤ 1604) (hc1 : 1604 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1604 k = m ∧ ((1604:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1605 (hc0 : 1 ≤ 1605) (hc1 : 1605 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1605 k = m ∧ ((1605:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1606 (hc0 : 1 ≤ 1606) (hc1 : 1606 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1606 k = m ∧ ((1606:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1607 (hc0 : 1 ≤ 1607) (hc1 : 1607 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1607 k = m ∧ ((1607:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1608 (hc0 : 1 ≤ 1608) (hc1 : 1608 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1608 k = m ∧ ((1608:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1609 (hc0 : 1 ≤ 1609) (hc1 : 1609 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1609 k = m ∧ ((1609:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1610 (hc0 : 1 ≤ 1610) (hc1 : 1610 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1610 k = m ∧ ((1610:ℕ) : ℤ) < m :=
  by exact ⟨6, by norm_num, 34505, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_1611 (hc0 : 1 ≤ 1611) (hc1 : 1611 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1611 k = m ∧ ((1611:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1612 (hc0 : 1 ≤ 1612) (hc1 : 1612 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1612 k = m ∧ ((1612:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1613 (hc0 : 1 ≤ 1613) (hc1 : 1613 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1613 k = m ∧ ((1613:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1614 (hc0 : 1 ≤ 1614) (hc1 : 1614 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1614 k = m ∧ ((1614:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1615 (hc0 : 1 ≤ 1615) (hc1 : 1615 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1615 k = m ∧ ((1615:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1616 (hc0 : 1 ≤ 1616) (hc1 : 1616 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1616 k = m ∧ ((1616:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1617 (hc0 : 1 ≤ 1617) (hc1 : 1617 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1617 k = m ∧ ((1617:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1618 (hc0 : 1 ≤ 1618) (hc1 : 1618 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1618 k = m ∧ ((1618:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1619 (hc0 : 1 ≤ 1619) (hc1 : 1619 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1619 k = m ∧ ((1619:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1620 (hc0 : 1 ≤ 1620) (hc1 : 1620 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1620 k = m ∧ ((1620:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1621 (hc0 : 1 ≤ 1621) (hc1 : 1621 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1621 k = m ∧ ((1621:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1622 (hc0 : 1 ≤ 1622) (hc1 : 1622 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1622 k = m ∧ ((1622:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1623 (hc0 : 1 ≤ 1623) (hc1 : 1623 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1623 k = m ∧ ((1623:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1624 (hc0 : 1 ≤ 1624) (hc1 : 1624 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1624 k = m ∧ ((1624:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1625 (hc0 : 1 ≤ 1625) (hc1 : 1625 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1625 k = m ∧ ((1625:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1626 (hc0 : 1 ≤ 1626) (hc1 : 1626 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1626 k = m ∧ ((1626:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1627 (hc0 : 1 ≤ 1627) (hc1 : 1627 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1627 k = m ∧ ((1627:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1628 (hc0 : 1 ≤ 1628) (hc1 : 1628 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1628 k = m ∧ ((1628:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1629 (hc0 : 1 ≤ 1629) (hc1 : 1629 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1629 k = m ∧ ((1629:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1630 (hc0 : 1 ≤ 1630) (hc1 : 1630 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1630 k = m ∧ ((1630:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1631 (hc0 : 1 ≤ 1631) (hc1 : 1631 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1631 k = m ∧ ((1631:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1632 (hc0 : 1 ≤ 1632) (hc1 : 1632 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1632 k = m ∧ ((1632:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1633 (hc0 : 1 ≤ 1633) (hc1 : 1633 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1633 k = m ∧ ((1633:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1634 (hc0 : 1 ≤ 1634) (hc1 : 1634 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1634 k = m ∧ ((1634:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1635 (hc0 : 1 ≤ 1635) (hc1 : 1635 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1635 k = m ∧ ((1635:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1636 (hc0 : 1 ≤ 1636) (hc1 : 1636 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1636 k = m ∧ ((1636:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1637 (hc0 : 1 ≤ 1637) (hc1 : 1637 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1637 k = m ∧ ((1637:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1638 (hc0 : 1 ≤ 1638) (hc1 : 1638 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1638 k = m ∧ ((1638:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1639 (hc0 : 1 ≤ 1639) (hc1 : 1639 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1639 k = m ∧ ((1639:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1640 (hc0 : 1 ≤ 1640) (hc1 : 1640 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1640 k = m ∧ ((1640:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1641 (hc0 : 1 ≤ 1641) (hc1 : 1641 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1641 k = m ∧ ((1641:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1642 (hc0 : 1 ≤ 1642) (hc1 : 1642 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1642 k = m ∧ ((1642:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1643 (hc0 : 1 ≤ 1643) (hc1 : 1643 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1643 k = m ∧ ((1643:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1644 (hc0 : 1 ≤ 1644) (hc1 : 1644 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1644 k = m ∧ ((1644:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1645 (hc0 : 1 ≤ 1645) (hc1 : 1645 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1645 k = m ∧ ((1645:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1646 (hc0 : 1 ≤ 1646) (hc1 : 1646 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1646 k = m ∧ ((1646:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1647 (hc0 : 1 ≤ 1647) (hc1 : 1647 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1647 k = m ∧ ((1647:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1648 (hc0 : 1 ≤ 1648) (hc1 : 1648 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1648 k = m ∧ ((1648:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1649 (hc0 : 1 ≤ 1649) (hc1 : 1649 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1649 k = m ∧ ((1649:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1650 (hc0 : 1 ≤ 1650) (hc1 : 1650 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1650 k = m ∧ ((1650:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1651 (hc0 : 1 ≤ 1651) (hc1 : 1651 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1651 k = m ∧ ((1651:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1652 (hc0 : 1 ≤ 1652) (hc1 : 1652 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1652 k = m ∧ ((1652:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1653 (hc0 : 1 ≤ 1653) (hc1 : 1653 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1653 k = m ∧ ((1653:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1654 (hc0 : 1 ≤ 1654) (hc1 : 1654 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1654 k = m ∧ ((1654:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1655 (hc0 : 1 ≤ 1655) (hc1 : 1655 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1655 k = m ∧ ((1655:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1656 (hc0 : 1 ≤ 1656) (hc1 : 1656 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1656 k = m ∧ ((1656:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1657 (hc0 : 1 ≤ 1657) (hc1 : 1657 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1657 k = m ∧ ((1657:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1658 (hc0 : 1 ≤ 1658) (hc1 : 1658 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1658 k = m ∧ ((1658:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1659 (hc0 : 1 ≤ 1659) (hc1 : 1659 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1659 k = m ∧ ((1659:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1660 (hc0 : 1 ≤ 1660) (hc1 : 1660 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1660 k = m ∧ ((1660:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1661 (hc0 : 1 ≤ 1661) (hc1 : 1661 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1661 k = m ∧ ((1661:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1662 (hc0 : 1 ≤ 1662) (hc1 : 1662 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1662 k = m ∧ ((1662:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1663 (hc0 : 1 ≤ 1663) (hc1 : 1663 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1663 k = m ∧ ((1663:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1664 (hc0 : 1 ≤ 1664) (hc1 : 1664 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1664 k = m ∧ ((1664:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1665 (hc0 : 1 ≤ 1665) (hc1 : 1665 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1665 k = m ∧ ((1665:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1666 (hc0 : 1 ≤ 1666) (hc1 : 1666 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1666 k = m ∧ ((1666:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1667 (hc0 : 1 ≤ 1667) (hc1 : 1667 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1667 k = m ∧ ((1667:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1668 (hc0 : 1 ≤ 1668) (hc1 : 1668 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1668 k = m ∧ ((1668:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1669 (hc0 : 1 ≤ 1669) (hc1 : 1669 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1669 k = m ∧ ((1669:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1670 (hc0 : 1 ≤ 1670) (hc1 : 1670 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1670 k = m ∧ ((1670:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1671 (hc0 : 1 ≤ 1671) (hc1 : 1671 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1671 k = m ∧ ((1671:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1672 (hc0 : 1 ≤ 1672) (hc1 : 1672 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1672 k = m ∧ ((1672:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1673 (hc0 : 1 ≤ 1673) (hc1 : 1673 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1673 k = m ∧ ((1673:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1674 (hc0 : 1 ≤ 1674) (hc1 : 1674 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1674 k = m ∧ ((1674:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1675 (hc0 : 1 ≤ 1675) (hc1 : 1675 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1675 k = m ∧ ((1675:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1676 (hc0 : 1 ≤ 1676) (hc1 : 1676 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1676 k = m ∧ ((1676:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1677 (hc0 : 1 ≤ 1677) (hc1 : 1677 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1677 k = m ∧ ((1677:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1678 (hc0 : 1 ≤ 1678) (hc1 : 1678 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1678 k = m ∧ ((1678:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1679 (hc0 : 1 ≤ 1679) (hc1 : 1679 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1679 k = m ∧ ((1679:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1680 (hc0 : 1 ≤ 1680) (hc1 : 1680 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1680 k = m ∧ ((1680:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1681 (hc0 : 1 ≤ 1681) (hc1 : 1681 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1681 k = m ∧ ((1681:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1682 (hc0 : 1 ≤ 1682) (hc1 : 1682 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1682 k = m ∧ ((1682:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1683 (hc0 : 1 ≤ 1683) (hc1 : 1683 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1683 k = m ∧ ((1683:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1684 (hc0 : 1 ≤ 1684) (hc1 : 1684 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1684 k = m ∧ ((1684:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1685 (hc0 : 1 ≤ 1685) (hc1 : 1685 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1685 k = m ∧ ((1685:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1686 (hc0 : 1 ≤ 1686) (hc1 : 1686 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1686 k = m ∧ ((1686:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1687 (hc0 : 1 ≤ 1687) (hc1 : 1687 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1687 k = m ∧ ((1687:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1688 (hc0 : 1 ≤ 1688) (hc1 : 1688 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1688 k = m ∧ ((1688:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1689 (hc0 : 1 ≤ 1689) (hc1 : 1689 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1689 k = m ∧ ((1689:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1690 (hc0 : 1 ≤ 1690) (hc1 : 1690 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1690 k = m ∧ ((1690:ℕ) : ℤ) < m :=
  by exact absurd hc1 (by decide)
private theorem exists_1691 (hc0 : 1 ≤ 1691) (hc1 : 1691 % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb 1691 k = m ∧ ((1691:ℕ) : ℤ) < m :=
  by exact ⟨5, by norm_num, 21745, by simp only [orb]; norm_num [round_eq], by norm_num⟩
private theorem exists_block_1_25 (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 25) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1 hc0 hc1
  · exact exists_2 hc0 hc1
  · exact exists_3 hc0 hc1
  · exact exists_4 hc0 hc1
  · exact exists_5 hc0 hc1
  · exact exists_6 hc0 hc1
  · exact exists_7 hc0 hc1
  · exact exists_8 hc0 hc1
  · exact exists_9 hc0 hc1
  · exact exists_10 hc0 hc1
  · exact exists_11 hc0 hc1
  · exact exists_12 hc0 hc1
  · exact exists_13 hc0 hc1
  · exact exists_14 hc0 hc1
  · exact exists_15 hc0 hc1
  · exact exists_16 hc0 hc1
  · exact exists_17 hc0 hc1
  · exact exists_18 hc0 hc1
  · exact exists_19 hc0 hc1
  · exact exists_20 hc0 hc1
  · exact exists_21 hc0 hc1
  · exact exists_22 hc0 hc1
  · exact exists_23 hc0 hc1
  · exact exists_24 hc0 hc1
  · exact exists_25 hc0 hc1
private theorem exists_block_26_50 (n : ℕ) (hlo : 26 ≤ n) (hhi : n ≤ 50) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_26 hc0 hc1
  · exact exists_27 hc0 hc1
  · exact exists_28 hc0 hc1
  · exact exists_29 hc0 hc1
  · exact exists_30 hc0 hc1
  · exact exists_31 hc0 hc1
  · exact exists_32 hc0 hc1
  · exact exists_33 hc0 hc1
  · exact exists_34 hc0 hc1
  · exact exists_35 hc0 hc1
  · exact exists_36 hc0 hc1
  · exact exists_37 hc0 hc1
  · exact exists_38 hc0 hc1
  · exact exists_39 hc0 hc1
  · exact exists_40 hc0 hc1
  · exact exists_41 hc0 hc1
  · exact exists_42 hc0 hc1
  · exact exists_43 hc0 hc1
  · exact exists_44 hc0 hc1
  · exact exists_45 hc0 hc1
  · exact exists_46 hc0 hc1
  · exact exists_47 hc0 hc1
  · exact exists_48 hc0 hc1
  · exact exists_49 hc0 hc1
  · exact exists_50 hc0 hc1
private theorem exists_block_51_75 (n : ℕ) (hlo : 51 ≤ n) (hhi : n ≤ 75) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_51 hc0 hc1
  · exact exists_52 hc0 hc1
  · exact exists_53 hc0 hc1
  · exact exists_54 hc0 hc1
  · exact exists_55 hc0 hc1
  · exact exists_56 hc0 hc1
  · exact exists_57 hc0 hc1
  · exact exists_58 hc0 hc1
  · exact exists_59 hc0 hc1
  · exact exists_60 hc0 hc1
  · exact exists_61 hc0 hc1
  · exact exists_62 hc0 hc1
  · exact exists_63 hc0 hc1
  · exact exists_64 hc0 hc1
  · exact exists_65 hc0 hc1
  · exact exists_66 hc0 hc1
  · exact exists_67 hc0 hc1
  · exact exists_68 hc0 hc1
  · exact exists_69 hc0 hc1
  · exact exists_70 hc0 hc1
  · exact exists_71 hc0 hc1
  · exact exists_72 hc0 hc1
  · exact exists_73 hc0 hc1
  · exact exists_74 hc0 hc1
  · exact exists_75 hc0 hc1
private theorem exists_block_76_100 (n : ℕ) (hlo : 76 ≤ n) (hhi : n ≤ 100) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_76 hc0 hc1
  · exact exists_77 hc0 hc1
  · exact exists_78 hc0 hc1
  · exact exists_79 hc0 hc1
  · exact exists_80 hc0 hc1
  · exact exists_81 hc0 hc1
  · exact exists_82 hc0 hc1
  · exact exists_83 hc0 hc1
  · exact exists_84 hc0 hc1
  · exact exists_85 hc0 hc1
  · exact exists_86 hc0 hc1
  · exact exists_87 hc0 hc1
  · exact exists_88 hc0 hc1
  · exact exists_89 hc0 hc1
  · exact exists_90 hc0 hc1
  · exact exists_91 hc0 hc1
  · exact exists_92 hc0 hc1
  · exact exists_93 hc0 hc1
  · exact exists_94 hc0 hc1
  · exact exists_95 hc0 hc1
  · exact exists_96 hc0 hc1
  · exact exists_97 hc0 hc1
  · exact exists_98 hc0 hc1
  · exact exists_99 hc0 hc1
  · exact exists_100 hc0 hc1
private theorem exists_block_101_125 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 125) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_101 hc0 hc1
  · exact exists_102 hc0 hc1
  · exact exists_103 hc0 hc1
  · exact exists_104 hc0 hc1
  · exact exists_105 hc0 hc1
  · exact exists_106 hc0 hc1
  · exact exists_107 hc0 hc1
  · exact exists_108 hc0 hc1
  · exact exists_109 hc0 hc1
  · exact exists_110 hc0 hc1
  · exact exists_111 hc0 hc1
  · exact exists_112 hc0 hc1
  · exact exists_113 hc0 hc1
  · exact exists_114 hc0 hc1
  · exact exists_115 hc0 hc1
  · exact exists_116 hc0 hc1
  · exact exists_117 hc0 hc1
  · exact exists_118 hc0 hc1
  · exact exists_119 hc0 hc1
  · exact exists_120 hc0 hc1
  · exact exists_121 hc0 hc1
  · exact exists_122 hc0 hc1
  · exact exists_123 hc0 hc1
  · exact exists_124 hc0 hc1
  · exact exists_125 hc0 hc1
private theorem exists_block_126_150 (n : ℕ) (hlo : 126 ≤ n) (hhi : n ≤ 150) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_126 hc0 hc1
  · exact exists_127 hc0 hc1
  · exact exists_128 hc0 hc1
  · exact exists_129 hc0 hc1
  · exact exists_130 hc0 hc1
  · exact exists_131 hc0 hc1
  · exact exists_132 hc0 hc1
  · exact exists_133 hc0 hc1
  · exact exists_134 hc0 hc1
  · exact exists_135 hc0 hc1
  · exact exists_136 hc0 hc1
  · exact exists_137 hc0 hc1
  · exact exists_138 hc0 hc1
  · exact exists_139 hc0 hc1
  · exact exists_140 hc0 hc1
  · exact exists_141 hc0 hc1
  · exact exists_142 hc0 hc1
  · exact exists_143 hc0 hc1
  · exact exists_144 hc0 hc1
  · exact exists_145 hc0 hc1
  · exact exists_146 hc0 hc1
  · exact exists_147 hc0 hc1
  · exact exists_148 hc0 hc1
  · exact exists_149 hc0 hc1
  · exact exists_150 hc0 hc1
private theorem exists_block_151_175 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 175) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_151 hc0 hc1
  · exact exists_152 hc0 hc1
  · exact exists_153 hc0 hc1
  · exact exists_154 hc0 hc1
  · exact exists_155 hc0 hc1
  · exact exists_156 hc0 hc1
  · exact exists_157 hc0 hc1
  · exact exists_158 hc0 hc1
  · exact exists_159 hc0 hc1
  · exact exists_160 hc0 hc1
  · exact exists_161 hc0 hc1
  · exact exists_162 hc0 hc1
  · exact exists_163 hc0 hc1
  · exact exists_164 hc0 hc1
  · exact exists_165 hc0 hc1
  · exact exists_166 hc0 hc1
  · exact exists_167 hc0 hc1
  · exact exists_168 hc0 hc1
  · exact exists_169 hc0 hc1
  · exact exists_170 hc0 hc1
  · exact exists_171 hc0 hc1
  · exact exists_172 hc0 hc1
  · exact exists_173 hc0 hc1
  · exact exists_174 hc0 hc1
  · exact exists_175 hc0 hc1
private theorem exists_block_176_200 (n : ℕ) (hlo : 176 ≤ n) (hhi : n ≤ 200) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_176 hc0 hc1
  · exact exists_177 hc0 hc1
  · exact exists_178 hc0 hc1
  · exact exists_179 hc0 hc1
  · exact exists_180 hc0 hc1
  · exact exists_181 hc0 hc1
  · exact exists_182 hc0 hc1
  · exact exists_183 hc0 hc1
  · exact exists_184 hc0 hc1
  · exact exists_185 hc0 hc1
  · exact exists_186 hc0 hc1
  · exact exists_187 hc0 hc1
  · exact exists_188 hc0 hc1
  · exact exists_189 hc0 hc1
  · exact exists_190 hc0 hc1
  · exact exists_191 hc0 hc1
  · exact exists_192 hc0 hc1
  · exact exists_193 hc0 hc1
  · exact exists_194 hc0 hc1
  · exact exists_195 hc0 hc1
  · exact exists_196 hc0 hc1
  · exact exists_197 hc0 hc1
  · exact exists_198 hc0 hc1
  · exact exists_199 hc0 hc1
  · exact exists_200 hc0 hc1
private theorem exists_block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_201 hc0 hc1
  · exact exists_202 hc0 hc1
  · exact exists_203 hc0 hc1
  · exact exists_204 hc0 hc1
  · exact exists_205 hc0 hc1
  · exact exists_206 hc0 hc1
  · exact exists_207 hc0 hc1
  · exact exists_208 hc0 hc1
  · exact exists_209 hc0 hc1
  · exact exists_210 hc0 hc1
  · exact exists_211 hc0 hc1
  · exact exists_212 hc0 hc1
  · exact exists_213 hc0 hc1
  · exact exists_214 hc0 hc1
  · exact exists_215 hc0 hc1
  · exact exists_216 hc0 hc1
  · exact exists_217 hc0 hc1
  · exact exists_218 hc0 hc1
  · exact exists_219 hc0 hc1
  · exact exists_220 hc0 hc1
  · exact exists_221 hc0 hc1
  · exact exists_222 hc0 hc1
  · exact exists_223 hc0 hc1
  · exact exists_224 hc0 hc1
  · exact exists_225 hc0 hc1
private theorem exists_block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_226 hc0 hc1
  · exact exists_227 hc0 hc1
  · exact exists_228 hc0 hc1
  · exact exists_229 hc0 hc1
  · exact exists_230 hc0 hc1
  · exact exists_231 hc0 hc1
  · exact exists_232 hc0 hc1
  · exact exists_233 hc0 hc1
  · exact exists_234 hc0 hc1
  · exact exists_235 hc0 hc1
  · exact exists_236 hc0 hc1
  · exact exists_237 hc0 hc1
  · exact exists_238 hc0 hc1
  · exact exists_239 hc0 hc1
  · exact exists_240 hc0 hc1
  · exact exists_241 hc0 hc1
  · exact exists_242 hc0 hc1
  · exact exists_243 hc0 hc1
  · exact exists_244 hc0 hc1
  · exact exists_245 hc0 hc1
  · exact exists_246 hc0 hc1
  · exact exists_247 hc0 hc1
  · exact exists_248 hc0 hc1
  · exact exists_249 hc0 hc1
  · exact exists_250 hc0 hc1
private theorem exists_block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_251 hc0 hc1
  · exact exists_252 hc0 hc1
  · exact exists_253 hc0 hc1
  · exact exists_254 hc0 hc1
  · exact exists_255 hc0 hc1
  · exact exists_256 hc0 hc1
  · exact exists_257 hc0 hc1
  · exact exists_258 hc0 hc1
  · exact exists_259 hc0 hc1
  · exact exists_260 hc0 hc1
  · exact exists_261 hc0 hc1
  · exact exists_262 hc0 hc1
  · exact exists_263 hc0 hc1
  · exact exists_264 hc0 hc1
  · exact exists_265 hc0 hc1
  · exact exists_266 hc0 hc1
  · exact exists_267 hc0 hc1
  · exact exists_268 hc0 hc1
  · exact exists_269 hc0 hc1
  · exact exists_270 hc0 hc1
  · exact exists_271 hc0 hc1
  · exact exists_272 hc0 hc1
  · exact exists_273 hc0 hc1
  · exact exists_274 hc0 hc1
  · exact exists_275 hc0 hc1
private theorem exists_block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_276 hc0 hc1
  · exact exists_277 hc0 hc1
  · exact exists_278 hc0 hc1
  · exact exists_279 hc0 hc1
  · exact exists_280 hc0 hc1
  · exact exists_281 hc0 hc1
  · exact exists_282 hc0 hc1
  · exact exists_283 hc0 hc1
  · exact exists_284 hc0 hc1
  · exact exists_285 hc0 hc1
  · exact exists_286 hc0 hc1
  · exact exists_287 hc0 hc1
  · exact exists_288 hc0 hc1
  · exact exists_289 hc0 hc1
  · exact exists_290 hc0 hc1
  · exact exists_291 hc0 hc1
  · exact exists_292 hc0 hc1
  · exact exists_293 hc0 hc1
  · exact exists_294 hc0 hc1
  · exact exists_295 hc0 hc1
  · exact exists_296 hc0 hc1
  · exact exists_297 hc0 hc1
  · exact exists_298 hc0 hc1
  · exact exists_299 hc0 hc1
  · exact exists_300 hc0 hc1
private theorem exists_block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_301 hc0 hc1
  · exact exists_302 hc0 hc1
  · exact exists_303 hc0 hc1
  · exact exists_304 hc0 hc1
  · exact exists_305 hc0 hc1
  · exact exists_306 hc0 hc1
  · exact exists_307 hc0 hc1
  · exact exists_308 hc0 hc1
  · exact exists_309 hc0 hc1
  · exact exists_310 hc0 hc1
  · exact exists_311 hc0 hc1
  · exact exists_312 hc0 hc1
  · exact exists_313 hc0 hc1
  · exact exists_314 hc0 hc1
  · exact exists_315 hc0 hc1
  · exact exists_316 hc0 hc1
  · exact exists_317 hc0 hc1
  · exact exists_318 hc0 hc1
  · exact exists_319 hc0 hc1
  · exact exists_320 hc0 hc1
  · exact exists_321 hc0 hc1
  · exact exists_322 hc0 hc1
  · exact exists_323 hc0 hc1
  · exact exists_324 hc0 hc1
  · exact exists_325 hc0 hc1
private theorem exists_block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_326 hc0 hc1
  · exact exists_327 hc0 hc1
  · exact exists_328 hc0 hc1
  · exact exists_329 hc0 hc1
  · exact exists_330 hc0 hc1
  · exact exists_331 hc0 hc1
  · exact exists_332 hc0 hc1
  · exact exists_333 hc0 hc1
  · exact exists_334 hc0 hc1
  · exact exists_335 hc0 hc1
  · exact exists_336 hc0 hc1
  · exact exists_337 hc0 hc1
  · exact exists_338 hc0 hc1
  · exact exists_339 hc0 hc1
  · exact exists_340 hc0 hc1
  · exact exists_341 hc0 hc1
  · exact exists_342 hc0 hc1
  · exact exists_343 hc0 hc1
  · exact exists_344 hc0 hc1
  · exact exists_345 hc0 hc1
  · exact exists_346 hc0 hc1
  · exact exists_347 hc0 hc1
  · exact exists_348 hc0 hc1
  · exact exists_349 hc0 hc1
  · exact exists_350 hc0 hc1
private theorem exists_block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_351 hc0 hc1
  · exact exists_352 hc0 hc1
  · exact exists_353 hc0 hc1
  · exact exists_354 hc0 hc1
  · exact exists_355 hc0 hc1
  · exact exists_356 hc0 hc1
  · exact exists_357 hc0 hc1
  · exact exists_358 hc0 hc1
  · exact exists_359 hc0 hc1
  · exact exists_360 hc0 hc1
  · exact exists_361 hc0 hc1
  · exact exists_362 hc0 hc1
  · exact exists_363 hc0 hc1
  · exact exists_364 hc0 hc1
  · exact exists_365 hc0 hc1
  · exact exists_366 hc0 hc1
  · exact exists_367 hc0 hc1
  · exact exists_368 hc0 hc1
  · exact exists_369 hc0 hc1
  · exact exists_370 hc0 hc1
  · exact exists_371 hc0 hc1
  · exact exists_372 hc0 hc1
  · exact exists_373 hc0 hc1
  · exact exists_374 hc0 hc1
  · exact exists_375 hc0 hc1
private theorem exists_block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_376 hc0 hc1
  · exact exists_377 hc0 hc1
  · exact exists_378 hc0 hc1
  · exact exists_379 hc0 hc1
  · exact exists_380 hc0 hc1
  · exact exists_381 hc0 hc1
  · exact exists_382 hc0 hc1
  · exact exists_383 hc0 hc1
  · exact exists_384 hc0 hc1
  · exact exists_385 hc0 hc1
  · exact exists_386 hc0 hc1
  · exact exists_387 hc0 hc1
  · exact exists_388 hc0 hc1
  · exact exists_389 hc0 hc1
  · exact exists_390 hc0 hc1
  · exact exists_391 hc0 hc1
  · exact exists_392 hc0 hc1
  · exact exists_393 hc0 hc1
  · exact exists_394 hc0 hc1
  · exact exists_395 hc0 hc1
  · exact exists_396 hc0 hc1
  · exact exists_397 hc0 hc1
  · exact exists_398 hc0 hc1
  · exact exists_399 hc0 hc1
  · exact exists_400 hc0 hc1
private theorem exists_block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_401 hc0 hc1
  · exact exists_402 hc0 hc1
  · exact exists_403 hc0 hc1
  · exact exists_404 hc0 hc1
  · exact exists_405 hc0 hc1
  · exact exists_406 hc0 hc1
  · exact exists_407 hc0 hc1
  · exact exists_408 hc0 hc1
  · exact exists_409 hc0 hc1
  · exact exists_410 hc0 hc1
  · exact exists_411 hc0 hc1
  · exact exists_412 hc0 hc1
  · exact exists_413 hc0 hc1
  · exact exists_414 hc0 hc1
  · exact exists_415 hc0 hc1
  · exact exists_416 hc0 hc1
  · exact exists_417 hc0 hc1
  · exact exists_418 hc0 hc1
  · exact exists_419 hc0 hc1
  · exact exists_420 hc0 hc1
  · exact exists_421 hc0 hc1
  · exact exists_422 hc0 hc1
  · exact exists_423 hc0 hc1
  · exact exists_424 hc0 hc1
  · exact exists_425 hc0 hc1
private theorem exists_block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_426 hc0 hc1
  · exact exists_427 hc0 hc1
  · exact exists_428 hc0 hc1
  · exact exists_429 hc0 hc1
  · exact exists_430 hc0 hc1
  · exact exists_431 hc0 hc1
  · exact exists_432 hc0 hc1
  · exact exists_433 hc0 hc1
  · exact exists_434 hc0 hc1
  · exact exists_435 hc0 hc1
  · exact exists_436 hc0 hc1
  · exact exists_437 hc0 hc1
  · exact exists_438 hc0 hc1
  · exact exists_439 hc0 hc1
  · exact exists_440 hc0 hc1
  · exact exists_441 hc0 hc1
  · exact exists_442 hc0 hc1
  · exact exists_443 hc0 hc1
  · exact exists_444 hc0 hc1
  · exact exists_445 hc0 hc1
  · exact exists_446 hc0 hc1
  · exact exists_447 hc0 hc1
  · exact exists_448 hc0 hc1
  · exact exists_449 hc0 hc1
  · exact exists_450 hc0 hc1
private theorem exists_block_451_475 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 475) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_451 hc0 hc1
  · exact exists_452 hc0 hc1
  · exact exists_453 hc0 hc1
  · exact exists_454 hc0 hc1
  · exact exists_455 hc0 hc1
  · exact exists_456 hc0 hc1
  · exact exists_457 hc0 hc1
  · exact exists_458 hc0 hc1
  · exact exists_459 hc0 hc1
  · exact exists_460 hc0 hc1
  · exact exists_461 hc0 hc1
  · exact exists_462 hc0 hc1
  · exact exists_463 hc0 hc1
  · exact exists_464 hc0 hc1
  · exact exists_465 hc0 hc1
  · exact exists_466 hc0 hc1
  · exact exists_467 hc0 hc1
  · exact exists_468 hc0 hc1
  · exact exists_469 hc0 hc1
  · exact exists_470 hc0 hc1
  · exact exists_471 hc0 hc1
  · exact exists_472 hc0 hc1
  · exact exists_473 hc0 hc1
  · exact exists_474 hc0 hc1
  · exact exists_475 hc0 hc1
private theorem exists_block_476_500 (n : ℕ) (hlo : 476 ≤ n) (hhi : n ≤ 500) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_476 hc0 hc1
  · exact exists_477 hc0 hc1
  · exact exists_478 hc0 hc1
  · exact exists_479 hc0 hc1
  · exact exists_480 hc0 hc1
  · exact exists_481 hc0 hc1
  · exact exists_482 hc0 hc1
  · exact exists_483 hc0 hc1
  · exact exists_484 hc0 hc1
  · exact exists_485 hc0 hc1
  · exact exists_486 hc0 hc1
  · exact exists_487 hc0 hc1
  · exact exists_488 hc0 hc1
  · exact exists_489 hc0 hc1
  · exact exists_490 hc0 hc1
  · exact exists_491 hc0 hc1
  · exact exists_492 hc0 hc1
  · exact exists_493 hc0 hc1
  · exact exists_494 hc0 hc1
  · exact exists_495 hc0 hc1
  · exact exists_496 hc0 hc1
  · exact exists_497 hc0 hc1
  · exact exists_498 hc0 hc1
  · exact exists_499 hc0 hc1
  · exact exists_500 hc0 hc1
private theorem exists_block_501_525 (n : ℕ) (hlo : 501 ≤ n) (hhi : n ≤ 525) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_501 hc0 hc1
  · exact exists_502 hc0 hc1
  · exact exists_503 hc0 hc1
  · exact exists_504 hc0 hc1
  · exact exists_505 hc0 hc1
  · exact exists_506 hc0 hc1
  · exact exists_507 hc0 hc1
  · exact exists_508 hc0 hc1
  · exact exists_509 hc0 hc1
  · exact exists_510 hc0 hc1
  · exact exists_511 hc0 hc1
  · exact exists_512 hc0 hc1
  · exact exists_513 hc0 hc1
  · exact exists_514 hc0 hc1
  · exact exists_515 hc0 hc1
  · exact exists_516 hc0 hc1
  · exact exists_517 hc0 hc1
  · exact exists_518 hc0 hc1
  · exact exists_519 hc0 hc1
  · exact exists_520 hc0 hc1
  · exact exists_521 hc0 hc1
  · exact exists_522 hc0 hc1
  · exact exists_523 hc0 hc1
  · exact exists_524 hc0 hc1
  · exact exists_525 hc0 hc1
private theorem exists_block_526_550 (n : ℕ) (hlo : 526 ≤ n) (hhi : n ≤ 550) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_526 hc0 hc1
  · exact exists_527 hc0 hc1
  · exact exists_528 hc0 hc1
  · exact exists_529 hc0 hc1
  · exact exists_530 hc0 hc1
  · exact exists_531 hc0 hc1
  · exact exists_532 hc0 hc1
  · exact exists_533 hc0 hc1
  · exact exists_534 hc0 hc1
  · exact exists_535 hc0 hc1
  · exact exists_536 hc0 hc1
  · exact exists_537 hc0 hc1
  · exact exists_538 hc0 hc1
  · exact exists_539 hc0 hc1
  · exact exists_540 hc0 hc1
  · exact exists_541 hc0 hc1
  · exact exists_542 hc0 hc1
  · exact exists_543 hc0 hc1
  · exact exists_544 hc0 hc1
  · exact exists_545 hc0 hc1
  · exact exists_546 hc0 hc1
  · exact exists_547 hc0 hc1
  · exact exists_548 hc0 hc1
  · exact exists_549 hc0 hc1
  · exact exists_550 hc0 hc1
private theorem exists_block_551_575 (n : ℕ) (hlo : 551 ≤ n) (hhi : n ≤ 575) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_551 hc0 hc1
  · exact exists_552 hc0 hc1
  · exact exists_553 hc0 hc1
  · exact exists_554 hc0 hc1
  · exact exists_555 hc0 hc1
  · exact exists_556 hc0 hc1
  · exact exists_557 hc0 hc1
  · exact exists_558 hc0 hc1
  · exact exists_559 hc0 hc1
  · exact exists_560 hc0 hc1
  · exact exists_561 hc0 hc1
  · exact exists_562 hc0 hc1
  · exact exists_563 hc0 hc1
  · exact exists_564 hc0 hc1
  · exact exists_565 hc0 hc1
  · exact exists_566 hc0 hc1
  · exact exists_567 hc0 hc1
  · exact exists_568 hc0 hc1
  · exact exists_569 hc0 hc1
  · exact exists_570 hc0 hc1
  · exact exists_571 hc0 hc1
  · exact exists_572 hc0 hc1
  · exact exists_573 hc0 hc1
  · exact exists_574 hc0 hc1
  · exact exists_575 hc0 hc1
private theorem exists_block_576_600 (n : ℕ) (hlo : 576 ≤ n) (hhi : n ≤ 600) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_576 hc0 hc1
  · exact exists_577 hc0 hc1
  · exact exists_578 hc0 hc1
  · exact exists_579 hc0 hc1
  · exact exists_580 hc0 hc1
  · exact exists_581 hc0 hc1
  · exact exists_582 hc0 hc1
  · exact exists_583 hc0 hc1
  · exact exists_584 hc0 hc1
  · exact exists_585 hc0 hc1
  · exact exists_586 hc0 hc1
  · exact exists_587 hc0 hc1
  · exact exists_588 hc0 hc1
  · exact exists_589 hc0 hc1
  · exact exists_590 hc0 hc1
  · exact exists_591 hc0 hc1
  · exact exists_592 hc0 hc1
  · exact exists_593 hc0 hc1
  · exact exists_594 hc0 hc1
  · exact exists_595 hc0 hc1
  · exact exists_596 hc0 hc1
  · exact exists_597 hc0 hc1
  · exact exists_598 hc0 hc1
  · exact exists_599 hc0 hc1
  · exact exists_600 hc0 hc1
private theorem exists_block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_601 hc0 hc1
  · exact exists_602 hc0 hc1
  · exact exists_603 hc0 hc1
  · exact exists_604 hc0 hc1
  · exact exists_605 hc0 hc1
  · exact exists_606 hc0 hc1
  · exact exists_607 hc0 hc1
  · exact exists_608 hc0 hc1
  · exact exists_609 hc0 hc1
  · exact exists_610 hc0 hc1
  · exact exists_611 hc0 hc1
  · exact exists_612 hc0 hc1
  · exact exists_613 hc0 hc1
  · exact exists_614 hc0 hc1
  · exact exists_615 hc0 hc1
  · exact exists_616 hc0 hc1
  · exact exists_617 hc0 hc1
  · exact exists_618 hc0 hc1
  · exact exists_619 hc0 hc1
  · exact exists_620 hc0 hc1
  · exact exists_621 hc0 hc1
  · exact exists_622 hc0 hc1
  · exact exists_623 hc0 hc1
  · exact exists_624 hc0 hc1
  · exact exists_625 hc0 hc1
private theorem exists_block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_626 hc0 hc1
  · exact exists_627 hc0 hc1
  · exact exists_628 hc0 hc1
  · exact exists_629 hc0 hc1
  · exact exists_630 hc0 hc1
  · exact exists_631 hc0 hc1
  · exact exists_632 hc0 hc1
  · exact exists_633 hc0 hc1
  · exact exists_634 hc0 hc1
  · exact exists_635 hc0 hc1
  · exact exists_636 hc0 hc1
  · exact exists_637 hc0 hc1
  · exact exists_638 hc0 hc1
  · exact exists_639 hc0 hc1
  · exact exists_640 hc0 hc1
  · exact exists_641 hc0 hc1
  · exact exists_642 hc0 hc1
  · exact exists_643 hc0 hc1
  · exact exists_644 hc0 hc1
  · exact exists_645 hc0 hc1
  · exact exists_646 hc0 hc1
  · exact exists_647 hc0 hc1
  · exact exists_648 hc0 hc1
  · exact exists_649 hc0 hc1
  · exact exists_650 hc0 hc1
private theorem exists_block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_651 hc0 hc1
  · exact exists_652 hc0 hc1
  · exact exists_653 hc0 hc1
  · exact exists_654 hc0 hc1
  · exact exists_655 hc0 hc1
  · exact exists_656 hc0 hc1
  · exact exists_657 hc0 hc1
  · exact exists_658 hc0 hc1
  · exact exists_659 hc0 hc1
  · exact exists_660 hc0 hc1
  · exact exists_661 hc0 hc1
  · exact exists_662 hc0 hc1
  · exact exists_663 hc0 hc1
  · exact exists_664 hc0 hc1
  · exact exists_665 hc0 hc1
  · exact exists_666 hc0 hc1
  · exact exists_667 hc0 hc1
  · exact exists_668 hc0 hc1
  · exact exists_669 hc0 hc1
  · exact exists_670 hc0 hc1
  · exact exists_671 hc0 hc1
  · exact exists_672 hc0 hc1
  · exact exists_673 hc0 hc1
  · exact exists_674 hc0 hc1
  · exact exists_675 hc0 hc1
private theorem exists_block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_676 hc0 hc1
  · exact exists_677 hc0 hc1
  · exact exists_678 hc0 hc1
  · exact exists_679 hc0 hc1
  · exact exists_680 hc0 hc1
  · exact exists_681 hc0 hc1
  · exact exists_682 hc0 hc1
  · exact exists_683 hc0 hc1
  · exact exists_684 hc0 hc1
  · exact exists_685 hc0 hc1
  · exact exists_686 hc0 hc1
  · exact exists_687 hc0 hc1
  · exact exists_688 hc0 hc1
  · exact exists_689 hc0 hc1
  · exact exists_690 hc0 hc1
  · exact exists_691 hc0 hc1
  · exact exists_692 hc0 hc1
  · exact exists_693 hc0 hc1
  · exact exists_694 hc0 hc1
  · exact exists_695 hc0 hc1
  · exact exists_696 hc0 hc1
  · exact exists_697 hc0 hc1
  · exact exists_698 hc0 hc1
  · exact exists_699 hc0 hc1
  · exact exists_700 hc0 hc1
private theorem exists_block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_701 hc0 hc1
  · exact exists_702 hc0 hc1
  · exact exists_703 hc0 hc1
  · exact exists_704 hc0 hc1
  · exact exists_705 hc0 hc1
  · exact exists_706 hc0 hc1
  · exact exists_707 hc0 hc1
  · exact exists_708 hc0 hc1
  · exact exists_709 hc0 hc1
  · exact exists_710 hc0 hc1
  · exact exists_711 hc0 hc1
  · exact exists_712 hc0 hc1
  · exact exists_713 hc0 hc1
  · exact exists_714 hc0 hc1
  · exact exists_715 hc0 hc1
  · exact exists_716 hc0 hc1
  · exact exists_717 hc0 hc1
  · exact exists_718 hc0 hc1
  · exact exists_719 hc0 hc1
  · exact exists_720 hc0 hc1
  · exact exists_721 hc0 hc1
  · exact exists_722 hc0 hc1
  · exact exists_723 hc0 hc1
  · exact exists_724 hc0 hc1
  · exact exists_725 hc0 hc1
private theorem exists_block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_726 hc0 hc1
  · exact exists_727 hc0 hc1
  · exact exists_728 hc0 hc1
  · exact exists_729 hc0 hc1
  · exact exists_730 hc0 hc1
  · exact exists_731 hc0 hc1
  · exact exists_732 hc0 hc1
  · exact exists_733 hc0 hc1
  · exact exists_734 hc0 hc1
  · exact exists_735 hc0 hc1
  · exact exists_736 hc0 hc1
  · exact exists_737 hc0 hc1
  · exact exists_738 hc0 hc1
  · exact exists_739 hc0 hc1
  · exact exists_740 hc0 hc1
  · exact exists_741 hc0 hc1
  · exact exists_742 hc0 hc1
  · exact exists_743 hc0 hc1
  · exact exists_744 hc0 hc1
  · exact exists_745 hc0 hc1
  · exact exists_746 hc0 hc1
  · exact exists_747 hc0 hc1
  · exact exists_748 hc0 hc1
  · exact exists_749 hc0 hc1
  · exact exists_750 hc0 hc1
private theorem exists_block_751_775 (n : ℕ) (hlo : 751 ≤ n) (hhi : n ≤ 775) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_751 hc0 hc1
  · exact exists_752 hc0 hc1
  · exact exists_753 hc0 hc1
  · exact exists_754 hc0 hc1
  · exact exists_755 hc0 hc1
  · exact exists_756 hc0 hc1
  · exact exists_757 hc0 hc1
  · exact exists_758 hc0 hc1
  · exact exists_759 hc0 hc1
  · exact exists_760 hc0 hc1
  · exact exists_761 hc0 hc1
  · exact exists_762 hc0 hc1
  · exact exists_763 hc0 hc1
  · exact exists_764 hc0 hc1
  · exact exists_765 hc0 hc1
  · exact exists_766 hc0 hc1
  · exact exists_767 hc0 hc1
  · exact exists_768 hc0 hc1
  · exact exists_769 hc0 hc1
  · exact exists_770 hc0 hc1
  · exact exists_771 hc0 hc1
  · exact exists_772 hc0 hc1
  · exact exists_773 hc0 hc1
  · exact exists_774 hc0 hc1
  · exact exists_775 hc0 hc1
private theorem exists_block_776_800 (n : ℕ) (hlo : 776 ≤ n) (hhi : n ≤ 800) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_776 hc0 hc1
  · exact exists_777 hc0 hc1
  · exact exists_778 hc0 hc1
  · exact exists_779 hc0 hc1
  · exact exists_780 hc0 hc1
  · exact exists_781 hc0 hc1
  · exact exists_782 hc0 hc1
  · exact exists_783 hc0 hc1
  · exact exists_784 hc0 hc1
  · exact exists_785 hc0 hc1
  · exact exists_786 hc0 hc1
  · exact exists_787 hc0 hc1
  · exact exists_788 hc0 hc1
  · exact exists_789 hc0 hc1
  · exact exists_790 hc0 hc1
  · exact exists_791 hc0 hc1
  · exact exists_792 hc0 hc1
  · exact exists_793 hc0 hc1
  · exact exists_794 hc0 hc1
  · exact exists_795 hc0 hc1
  · exact exists_796 hc0 hc1
  · exact exists_797 hc0 hc1
  · exact exists_798 hc0 hc1
  · exact exists_799 hc0 hc1
  · exact exists_800 hc0 hc1
private theorem exists_block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_801 hc0 hc1
  · exact exists_802 hc0 hc1
  · exact exists_803 hc0 hc1
  · exact exists_804 hc0 hc1
  · exact exists_805 hc0 hc1
  · exact exists_806 hc0 hc1
  · exact exists_807 hc0 hc1
  · exact exists_808 hc0 hc1
  · exact exists_809 hc0 hc1
  · exact exists_810 hc0 hc1
  · exact exists_811 hc0 hc1
  · exact exists_812 hc0 hc1
  · exact exists_813 hc0 hc1
  · exact exists_814 hc0 hc1
  · exact exists_815 hc0 hc1
  · exact exists_816 hc0 hc1
  · exact exists_817 hc0 hc1
  · exact exists_818 hc0 hc1
  · exact exists_819 hc0 hc1
  · exact exists_820 hc0 hc1
  · exact exists_821 hc0 hc1
  · exact exists_822 hc0 hc1
  · exact exists_823 hc0 hc1
  · exact exists_824 hc0 hc1
  · exact exists_825 hc0 hc1
private theorem exists_block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_826 hc0 hc1
  · exact exists_827 hc0 hc1
  · exact exists_828 hc0 hc1
  · exact exists_829 hc0 hc1
  · exact exists_830 hc0 hc1
  · exact exists_831 hc0 hc1
  · exact exists_832 hc0 hc1
  · exact exists_833 hc0 hc1
  · exact exists_834 hc0 hc1
  · exact exists_835 hc0 hc1
  · exact exists_836 hc0 hc1
  · exact exists_837 hc0 hc1
  · exact exists_838 hc0 hc1
  · exact exists_839 hc0 hc1
  · exact exists_840 hc0 hc1
  · exact exists_841 hc0 hc1
  · exact exists_842 hc0 hc1
  · exact exists_843 hc0 hc1
  · exact exists_844 hc0 hc1
  · exact exists_845 hc0 hc1
  · exact exists_846 hc0 hc1
  · exact exists_847 hc0 hc1
  · exact exists_848 hc0 hc1
  · exact exists_849 hc0 hc1
  · exact exists_850 hc0 hc1
private theorem exists_block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_851 hc0 hc1
  · exact exists_852 hc0 hc1
  · exact exists_853 hc0 hc1
  · exact exists_854 hc0 hc1
  · exact exists_855 hc0 hc1
  · exact exists_856 hc0 hc1
  · exact exists_857 hc0 hc1
  · exact exists_858 hc0 hc1
  · exact exists_859 hc0 hc1
  · exact exists_860 hc0 hc1
  · exact exists_861 hc0 hc1
  · exact exists_862 hc0 hc1
  · exact exists_863 hc0 hc1
  · exact exists_864 hc0 hc1
  · exact exists_865 hc0 hc1
  · exact exists_866 hc0 hc1
  · exact exists_867 hc0 hc1
  · exact exists_868 hc0 hc1
  · exact exists_869 hc0 hc1
  · exact exists_870 hc0 hc1
  · exact exists_871 hc0 hc1
  · exact exists_872 hc0 hc1
  · exact exists_873 hc0 hc1
  · exact exists_874 hc0 hc1
  · exact exists_875 hc0 hc1
private theorem exists_block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_876 hc0 hc1
  · exact exists_877 hc0 hc1
  · exact exists_878 hc0 hc1
  · exact exists_879 hc0 hc1
  · exact exists_880 hc0 hc1
  · exact exists_881 hc0 hc1
  · exact exists_882 hc0 hc1
  · exact exists_883 hc0 hc1
  · exact exists_884 hc0 hc1
  · exact exists_885 hc0 hc1
  · exact exists_886 hc0 hc1
  · exact exists_887 hc0 hc1
  · exact exists_888 hc0 hc1
  · exact exists_889 hc0 hc1
  · exact exists_890 hc0 hc1
  · exact exists_891 hc0 hc1
  · exact exists_892 hc0 hc1
  · exact exists_893 hc0 hc1
  · exact exists_894 hc0 hc1
  · exact exists_895 hc0 hc1
  · exact exists_896 hc0 hc1
  · exact exists_897 hc0 hc1
  · exact exists_898 hc0 hc1
  · exact exists_899 hc0 hc1
  · exact exists_900 hc0 hc1
private theorem exists_block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_901 hc0 hc1
  · exact exists_902 hc0 hc1
  · exact exists_903 hc0 hc1
  · exact exists_904 hc0 hc1
  · exact exists_905 hc0 hc1
  · exact exists_906 hc0 hc1
  · exact exists_907 hc0 hc1
  · exact exists_908 hc0 hc1
  · exact exists_909 hc0 hc1
  · exact exists_910 hc0 hc1
  · exact exists_911 hc0 hc1
  · exact exists_912 hc0 hc1
  · exact exists_913 hc0 hc1
  · exact exists_914 hc0 hc1
  · exact exists_915 hc0 hc1
  · exact exists_916 hc0 hc1
  · exact exists_917 hc0 hc1
  · exact exists_918 hc0 hc1
  · exact exists_919 hc0 hc1
  · exact exists_920 hc0 hc1
  · exact exists_921 hc0 hc1
  · exact exists_922 hc0 hc1
  · exact exists_923 hc0 hc1
  · exact exists_924 hc0 hc1
  · exact exists_925 hc0 hc1
private theorem exists_block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_926 hc0 hc1
  · exact exists_927 hc0 hc1
  · exact exists_928 hc0 hc1
  · exact exists_929 hc0 hc1
  · exact exists_930 hc0 hc1
  · exact exists_931 hc0 hc1
  · exact exists_932 hc0 hc1
  · exact exists_933 hc0 hc1
  · exact exists_934 hc0 hc1
  · exact exists_935 hc0 hc1
  · exact exists_936 hc0 hc1
  · exact exists_937 hc0 hc1
  · exact exists_938 hc0 hc1
  · exact exists_939 hc0 hc1
  · exact exists_940 hc0 hc1
  · exact exists_941 hc0 hc1
  · exact exists_942 hc0 hc1
  · exact exists_943 hc0 hc1
  · exact exists_944 hc0 hc1
  · exact exists_945 hc0 hc1
  · exact exists_946 hc0 hc1
  · exact exists_947 hc0 hc1
  · exact exists_948 hc0 hc1
  · exact exists_949 hc0 hc1
  · exact exists_950 hc0 hc1
private theorem exists_block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_951 hc0 hc1
  · exact exists_952 hc0 hc1
  · exact exists_953 hc0 hc1
  · exact exists_954 hc0 hc1
  · exact exists_955 hc0 hc1
  · exact exists_956 hc0 hc1
  · exact exists_957 hc0 hc1
  · exact exists_958 hc0 hc1
  · exact exists_959 hc0 hc1
  · exact exists_960 hc0 hc1
  · exact exists_961 hc0 hc1
  · exact exists_962 hc0 hc1
  · exact exists_963 hc0 hc1
  · exact exists_964 hc0 hc1
  · exact exists_965 hc0 hc1
  · exact exists_966 hc0 hc1
  · exact exists_967 hc0 hc1
  · exact exists_968 hc0 hc1
  · exact exists_969 hc0 hc1
  · exact exists_970 hc0 hc1
  · exact exists_971 hc0 hc1
  · exact exists_972 hc0 hc1
  · exact exists_973 hc0 hc1
  · exact exists_974 hc0 hc1
  · exact exists_975 hc0 hc1
private theorem exists_block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_976 hc0 hc1
  · exact exists_977 hc0 hc1
  · exact exists_978 hc0 hc1
  · exact exists_979 hc0 hc1
  · exact exists_980 hc0 hc1
  · exact exists_981 hc0 hc1
  · exact exists_982 hc0 hc1
  · exact exists_983 hc0 hc1
  · exact exists_984 hc0 hc1
  · exact exists_985 hc0 hc1
  · exact exists_986 hc0 hc1
  · exact exists_987 hc0 hc1
  · exact exists_988 hc0 hc1
  · exact exists_989 hc0 hc1
  · exact exists_990 hc0 hc1
  · exact exists_991 hc0 hc1
  · exact exists_992 hc0 hc1
  · exact exists_993 hc0 hc1
  · exact exists_994 hc0 hc1
  · exact exists_995 hc0 hc1
  · exact exists_996 hc0 hc1
  · exact exists_997 hc0 hc1
  · exact exists_998 hc0 hc1
  · exact exists_999 hc0 hc1
  · exact exists_1000 hc0 hc1
private theorem exists_block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1001 hc0 hc1
  · exact exists_1002 hc0 hc1
  · exact exists_1003 hc0 hc1
  · exact exists_1004 hc0 hc1
  · exact exists_1005 hc0 hc1
  · exact exists_1006 hc0 hc1
  · exact exists_1007 hc0 hc1
  · exact exists_1008 hc0 hc1
  · exact exists_1009 hc0 hc1
  · exact exists_1010 hc0 hc1
  · exact exists_1011 hc0 hc1
  · exact exists_1012 hc0 hc1
  · exact exists_1013 hc0 hc1
  · exact exists_1014 hc0 hc1
  · exact exists_1015 hc0 hc1
  · exact exists_1016 hc0 hc1
  · exact exists_1017 hc0 hc1
  · exact exists_1018 hc0 hc1
  · exact exists_1019 hc0 hc1
  · exact exists_1020 hc0 hc1
  · exact exists_1021 hc0 hc1
  · exact exists_1022 hc0 hc1
  · exact exists_1023 hc0 hc1
  · exact exists_1024 hc0 hc1
  · exact exists_1025 hc0 hc1
private theorem exists_block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1026 hc0 hc1
  · exact exists_1027 hc0 hc1
  · exact exists_1028 hc0 hc1
  · exact exists_1029 hc0 hc1
  · exact exists_1030 hc0 hc1
  · exact exists_1031 hc0 hc1
  · exact exists_1032 hc0 hc1
  · exact exists_1033 hc0 hc1
  · exact exists_1034 hc0 hc1
  · exact exists_1035 hc0 hc1
  · exact exists_1036 hc0 hc1
  · exact exists_1037 hc0 hc1
  · exact exists_1038 hc0 hc1
  · exact exists_1039 hc0 hc1
  · exact exists_1040 hc0 hc1
  · exact exists_1041 hc0 hc1
  · exact exists_1042 hc0 hc1
  · exact exists_1043 hc0 hc1
  · exact exists_1044 hc0 hc1
  · exact exists_1045 hc0 hc1
  · exact exists_1046 hc0 hc1
  · exact exists_1047 hc0 hc1
  · exact exists_1048 hc0 hc1
  · exact exists_1049 hc0 hc1
  · exact exists_1050 hc0 hc1
private theorem exists_block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1051 hc0 hc1
  · exact exists_1052 hc0 hc1
  · exact exists_1053 hc0 hc1
  · exact exists_1054 hc0 hc1
  · exact exists_1055 hc0 hc1
  · exact exists_1056 hc0 hc1
  · exact exists_1057 hc0 hc1
  · exact exists_1058 hc0 hc1
  · exact exists_1059 hc0 hc1
  · exact exists_1060 hc0 hc1
  · exact exists_1061 hc0 hc1
  · exact exists_1062 hc0 hc1
  · exact exists_1063 hc0 hc1
  · exact exists_1064 hc0 hc1
  · exact exists_1065 hc0 hc1
  · exact exists_1066 hc0 hc1
  · exact exists_1067 hc0 hc1
  · exact exists_1068 hc0 hc1
  · exact exists_1069 hc0 hc1
  · exact exists_1070 hc0 hc1
  · exact exists_1071 hc0 hc1
  · exact exists_1072 hc0 hc1
  · exact exists_1073 hc0 hc1
  · exact exists_1074 hc0 hc1
  · exact exists_1075 hc0 hc1
private theorem exists_block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1076 hc0 hc1
  · exact exists_1077 hc0 hc1
  · exact exists_1078 hc0 hc1
  · exact exists_1079 hc0 hc1
  · exact exists_1080 hc0 hc1
  · exact exists_1081 hc0 hc1
  · exact exists_1082 hc0 hc1
  · exact exists_1083 hc0 hc1
  · exact exists_1084 hc0 hc1
  · exact exists_1085 hc0 hc1
  · exact exists_1086 hc0 hc1
  · exact exists_1087 hc0 hc1
  · exact exists_1088 hc0 hc1
  · exact exists_1089 hc0 hc1
  · exact exists_1090 hc0 hc1
  · exact exists_1091 hc0 hc1
  · exact exists_1092 hc0 hc1
  · exact exists_1093 hc0 hc1
  · exact exists_1094 hc0 hc1
  · exact exists_1095 hc0 hc1
  · exact exists_1096 hc0 hc1
  · exact exists_1097 hc0 hc1
  · exact exists_1098 hc0 hc1
  · exact exists_1099 hc0 hc1
  · exact exists_1100 hc0 hc1
private theorem exists_block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1101 hc0 hc1
  · exact exists_1102 hc0 hc1
  · exact exists_1103 hc0 hc1
  · exact exists_1104 hc0 hc1
  · exact exists_1105 hc0 hc1
  · exact exists_1106 hc0 hc1
  · exact exists_1107 hc0 hc1
  · exact exists_1108 hc0 hc1
  · exact exists_1109 hc0 hc1
  · exact exists_1110 hc0 hc1
  · exact exists_1111 hc0 hc1
  · exact exists_1112 hc0 hc1
  · exact exists_1113 hc0 hc1
  · exact exists_1114 hc0 hc1
  · exact exists_1115 hc0 hc1
  · exact exists_1116 hc0 hc1
  · exact exists_1117 hc0 hc1
  · exact exists_1118 hc0 hc1
  · exact exists_1119 hc0 hc1
  · exact exists_1120 hc0 hc1
  · exact exists_1121 hc0 hc1
  · exact exists_1122 hc0 hc1
  · exact exists_1123 hc0 hc1
  · exact exists_1124 hc0 hc1
  · exact exists_1125 hc0 hc1
private theorem exists_block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1126 hc0 hc1
  · exact exists_1127 hc0 hc1
  · exact exists_1128 hc0 hc1
  · exact exists_1129 hc0 hc1
  · exact exists_1130 hc0 hc1
  · exact exists_1131 hc0 hc1
  · exact exists_1132 hc0 hc1
  · exact exists_1133 hc0 hc1
  · exact exists_1134 hc0 hc1
  · exact exists_1135 hc0 hc1
  · exact exists_1136 hc0 hc1
  · exact exists_1137 hc0 hc1
  · exact exists_1138 hc0 hc1
  · exact exists_1139 hc0 hc1
  · exact exists_1140 hc0 hc1
  · exact exists_1141 hc0 hc1
  · exact exists_1142 hc0 hc1
  · exact exists_1143 hc0 hc1
  · exact exists_1144 hc0 hc1
  · exact exists_1145 hc0 hc1
  · exact exists_1146 hc0 hc1
  · exact exists_1147 hc0 hc1
  · exact exists_1148 hc0 hc1
  · exact exists_1149 hc0 hc1
  · exact exists_1150 hc0 hc1
private theorem exists_block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1151 hc0 hc1
  · exact exists_1152 hc0 hc1
  · exact exists_1153 hc0 hc1
  · exact exists_1154 hc0 hc1
  · exact exists_1155 hc0 hc1
  · exact exists_1156 hc0 hc1
  · exact exists_1157 hc0 hc1
  · exact exists_1158 hc0 hc1
  · exact exists_1159 hc0 hc1
  · exact exists_1160 hc0 hc1
  · exact exists_1161 hc0 hc1
  · exact exists_1162 hc0 hc1
  · exact exists_1163 hc0 hc1
  · exact exists_1164 hc0 hc1
  · exact exists_1165 hc0 hc1
  · exact exists_1166 hc0 hc1
  · exact exists_1167 hc0 hc1
  · exact exists_1168 hc0 hc1
  · exact exists_1169 hc0 hc1
  · exact exists_1170 hc0 hc1
  · exact exists_1171 hc0 hc1
  · exact exists_1172 hc0 hc1
  · exact exists_1173 hc0 hc1
  · exact exists_1174 hc0 hc1
  · exact exists_1175 hc0 hc1
private theorem exists_block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1176 hc0 hc1
  · exact exists_1177 hc0 hc1
  · exact exists_1178 hc0 hc1
  · exact exists_1179 hc0 hc1
  · exact exists_1180 hc0 hc1
  · exact exists_1181 hc0 hc1
  · exact exists_1182 hc0 hc1
  · exact exists_1183 hc0 hc1
  · exact exists_1184 hc0 hc1
  · exact exists_1185 hc0 hc1
  · exact exists_1186 hc0 hc1
  · exact exists_1187 hc0 hc1
  · exact exists_1188 hc0 hc1
  · exact exists_1189 hc0 hc1
  · exact exists_1190 hc0 hc1
  · exact exists_1191 hc0 hc1
  · exact exists_1192 hc0 hc1
  · exact exists_1193 hc0 hc1
  · exact exists_1194 hc0 hc1
  · exact exists_1195 hc0 hc1
  · exact exists_1196 hc0 hc1
  · exact exists_1197 hc0 hc1
  · exact exists_1198 hc0 hc1
  · exact exists_1199 hc0 hc1
  · exact exists_1200 hc0 hc1
private theorem exists_block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1201 hc0 hc1
  · exact exists_1202 hc0 hc1
  · exact exists_1203 hc0 hc1
  · exact exists_1204 hc0 hc1
  · exact exists_1205 hc0 hc1
  · exact exists_1206 hc0 hc1
  · exact exists_1207 hc0 hc1
  · exact exists_1208 hc0 hc1
  · exact exists_1209 hc0 hc1
  · exact exists_1210 hc0 hc1
  · exact exists_1211 hc0 hc1
  · exact exists_1212 hc0 hc1
  · exact exists_1213 hc0 hc1
  · exact exists_1214 hc0 hc1
  · exact exists_1215 hc0 hc1
  · exact exists_1216 hc0 hc1
  · exact exists_1217 hc0 hc1
  · exact exists_1218 hc0 hc1
  · exact exists_1219 hc0 hc1
  · exact exists_1220 hc0 hc1
  · exact exists_1221 hc0 hc1
  · exact exists_1222 hc0 hc1
  · exact exists_1223 hc0 hc1
  · exact exists_1224 hc0 hc1
  · exact exists_1225 hc0 hc1
private theorem exists_block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1226 hc0 hc1
  · exact exists_1227 hc0 hc1
  · exact exists_1228 hc0 hc1
  · exact exists_1229 hc0 hc1
  · exact exists_1230 hc0 hc1
  · exact exists_1231 hc0 hc1
  · exact exists_1232 hc0 hc1
  · exact exists_1233 hc0 hc1
  · exact exists_1234 hc0 hc1
  · exact exists_1235 hc0 hc1
  · exact exists_1236 hc0 hc1
  · exact exists_1237 hc0 hc1
  · exact exists_1238 hc0 hc1
  · exact exists_1239 hc0 hc1
  · exact exists_1240 hc0 hc1
  · exact exists_1241 hc0 hc1
  · exact exists_1242 hc0 hc1
  · exact exists_1243 hc0 hc1
  · exact exists_1244 hc0 hc1
  · exact exists_1245 hc0 hc1
  · exact exists_1246 hc0 hc1
  · exact exists_1247 hc0 hc1
  · exact exists_1248 hc0 hc1
  · exact exists_1249 hc0 hc1
  · exact exists_1250 hc0 hc1
private theorem exists_block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1251 hc0 hc1
  · exact exists_1252 hc0 hc1
  · exact exists_1253 hc0 hc1
  · exact exists_1254 hc0 hc1
  · exact exists_1255 hc0 hc1
  · exact exists_1256 hc0 hc1
  · exact exists_1257 hc0 hc1
  · exact exists_1258 hc0 hc1
  · exact exists_1259 hc0 hc1
  · exact exists_1260 hc0 hc1
  · exact exists_1261 hc0 hc1
  · exact exists_1262 hc0 hc1
  · exact exists_1263 hc0 hc1
  · exact exists_1264 hc0 hc1
  · exact exists_1265 hc0 hc1
  · exact exists_1266 hc0 hc1
  · exact exists_1267 hc0 hc1
  · exact exists_1268 hc0 hc1
  · exact exists_1269 hc0 hc1
  · exact exists_1270 hc0 hc1
  · exact exists_1271 hc0 hc1
  · exact exists_1272 hc0 hc1
  · exact exists_1273 hc0 hc1
  · exact exists_1274 hc0 hc1
  · exact exists_1275 hc0 hc1
private theorem exists_block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1276 hc0 hc1
  · exact exists_1277 hc0 hc1
  · exact exists_1278 hc0 hc1
  · exact exists_1279 hc0 hc1
  · exact exists_1280 hc0 hc1
  · exact exists_1281 hc0 hc1
  · exact exists_1282 hc0 hc1
  · exact exists_1283 hc0 hc1
  · exact exists_1284 hc0 hc1
  · exact exists_1285 hc0 hc1
  · exact exists_1286 hc0 hc1
  · exact exists_1287 hc0 hc1
  · exact exists_1288 hc0 hc1
  · exact exists_1289 hc0 hc1
  · exact exists_1290 hc0 hc1
  · exact exists_1291 hc0 hc1
  · exact exists_1292 hc0 hc1
  · exact exists_1293 hc0 hc1
  · exact exists_1294 hc0 hc1
  · exact exists_1295 hc0 hc1
  · exact exists_1296 hc0 hc1
  · exact exists_1297 hc0 hc1
  · exact exists_1298 hc0 hc1
  · exact exists_1299 hc0 hc1
  · exact exists_1300 hc0 hc1
private theorem exists_block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1301 hc0 hc1
  · exact exists_1302 hc0 hc1
  · exact exists_1303 hc0 hc1
  · exact exists_1304 hc0 hc1
  · exact exists_1305 hc0 hc1
  · exact exists_1306 hc0 hc1
  · exact exists_1307 hc0 hc1
  · exact exists_1308 hc0 hc1
  · exact exists_1309 hc0 hc1
  · exact exists_1310 hc0 hc1
  · exact exists_1311 hc0 hc1
  · exact exists_1312 hc0 hc1
  · exact exists_1313 hc0 hc1
  · exact exists_1314 hc0 hc1
  · exact exists_1315 hc0 hc1
  · exact exists_1316 hc0 hc1
  · exact exists_1317 hc0 hc1
  · exact exists_1318 hc0 hc1
  · exact exists_1319 hc0 hc1
  · exact exists_1320 hc0 hc1
  · exact exists_1321 hc0 hc1
  · exact exists_1322 hc0 hc1
  · exact exists_1323 hc0 hc1
  · exact exists_1324 hc0 hc1
  · exact exists_1325 hc0 hc1
private theorem exists_block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1326 hc0 hc1
  · exact exists_1327 hc0 hc1
  · exact exists_1328 hc0 hc1
  · exact exists_1329 hc0 hc1
  · exact exists_1330 hc0 hc1
  · exact exists_1331 hc0 hc1
  · exact exists_1332 hc0 hc1
  · exact exists_1333 hc0 hc1
  · exact exists_1334 hc0 hc1
  · exact exists_1335 hc0 hc1
  · exact exists_1336 hc0 hc1
  · exact exists_1337 hc0 hc1
  · exact exists_1338 hc0 hc1
  · exact exists_1339 hc0 hc1
  · exact exists_1340 hc0 hc1
  · exact exists_1341 hc0 hc1
  · exact exists_1342 hc0 hc1
  · exact exists_1343 hc0 hc1
  · exact exists_1344 hc0 hc1
  · exact exists_1345 hc0 hc1
  · exact exists_1346 hc0 hc1
  · exact exists_1347 hc0 hc1
  · exact exists_1348 hc0 hc1
  · exact exists_1349 hc0 hc1
  · exact exists_1350 hc0 hc1
private theorem exists_block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1351 hc0 hc1
  · exact exists_1352 hc0 hc1
  · exact exists_1353 hc0 hc1
  · exact exists_1354 hc0 hc1
  · exact exists_1355 hc0 hc1
  · exact exists_1356 hc0 hc1
  · exact exists_1357 hc0 hc1
  · exact exists_1358 hc0 hc1
  · exact exists_1359 hc0 hc1
  · exact exists_1360 hc0 hc1
  · exact exists_1361 hc0 hc1
  · exact exists_1362 hc0 hc1
  · exact exists_1363 hc0 hc1
  · exact exists_1364 hc0 hc1
  · exact exists_1365 hc0 hc1
  · exact exists_1366 hc0 hc1
  · exact exists_1367 hc0 hc1
  · exact exists_1368 hc0 hc1
  · exact exists_1369 hc0 hc1
  · exact exists_1370 hc0 hc1
  · exact exists_1371 hc0 hc1
  · exact exists_1372 hc0 hc1
  · exact exists_1373 hc0 hc1
  · exact exists_1374 hc0 hc1
  · exact exists_1375 hc0 hc1
private theorem exists_block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1376 hc0 hc1
  · exact exists_1377 hc0 hc1
  · exact exists_1378 hc0 hc1
  · exact exists_1379 hc0 hc1
  · exact exists_1380 hc0 hc1
  · exact exists_1381 hc0 hc1
  · exact exists_1382 hc0 hc1
  · exact exists_1383 hc0 hc1
  · exact exists_1384 hc0 hc1
  · exact exists_1385 hc0 hc1
  · exact exists_1386 hc0 hc1
  · exact exists_1387 hc0 hc1
  · exact exists_1388 hc0 hc1
  · exact exists_1389 hc0 hc1
  · exact exists_1390 hc0 hc1
  · exact exists_1391 hc0 hc1
  · exact exists_1392 hc0 hc1
  · exact exists_1393 hc0 hc1
  · exact exists_1394 hc0 hc1
  · exact exists_1395 hc0 hc1
  · exact exists_1396 hc0 hc1
  · exact exists_1397 hc0 hc1
  · exact exists_1398 hc0 hc1
  · exact exists_1399 hc0 hc1
  · exact exists_1400 hc0 hc1
private theorem exists_block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1401 hc0 hc1
  · exact exists_1402 hc0 hc1
  · exact exists_1403 hc0 hc1
  · exact exists_1404 hc0 hc1
  · exact exists_1405 hc0 hc1
  · exact exists_1406 hc0 hc1
  · exact exists_1407 hc0 hc1
  · exact exists_1408 hc0 hc1
  · exact exists_1409 hc0 hc1
  · exact exists_1410 hc0 hc1
  · exact exists_1411 hc0 hc1
  · exact exists_1412 hc0 hc1
  · exact exists_1413 hc0 hc1
  · exact exists_1414 hc0 hc1
  · exact exists_1415 hc0 hc1
  · exact exists_1416 hc0 hc1
  · exact exists_1417 hc0 hc1
  · exact exists_1418 hc0 hc1
  · exact exists_1419 hc0 hc1
  · exact exists_1420 hc0 hc1
  · exact exists_1421 hc0 hc1
  · exact exists_1422 hc0 hc1
  · exact exists_1423 hc0 hc1
  · exact exists_1424 hc0 hc1
  · exact exists_1425 hc0 hc1
private theorem exists_block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1426 hc0 hc1
  · exact exists_1427 hc0 hc1
  · exact exists_1428 hc0 hc1
  · exact exists_1429 hc0 hc1
  · exact exists_1430 hc0 hc1
  · exact exists_1431 hc0 hc1
  · exact exists_1432 hc0 hc1
  · exact exists_1433 hc0 hc1
  · exact exists_1434 hc0 hc1
  · exact exists_1435 hc0 hc1
  · exact exists_1436 hc0 hc1
  · exact exists_1437 hc0 hc1
  · exact exists_1438 hc0 hc1
  · exact exists_1439 hc0 hc1
  · exact exists_1440 hc0 hc1
  · exact exists_1441 hc0 hc1
  · exact exists_1442 hc0 hc1
  · exact exists_1443 hc0 hc1
  · exact exists_1444 hc0 hc1
  · exact exists_1445 hc0 hc1
  · exact exists_1446 hc0 hc1
  · exact exists_1447 hc0 hc1
  · exact exists_1448 hc0 hc1
  · exact exists_1449 hc0 hc1
  · exact exists_1450 hc0 hc1
private theorem exists_block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1451 hc0 hc1
  · exact exists_1452 hc0 hc1
  · exact exists_1453 hc0 hc1
  · exact exists_1454 hc0 hc1
  · exact exists_1455 hc0 hc1
  · exact exists_1456 hc0 hc1
  · exact exists_1457 hc0 hc1
  · exact exists_1458 hc0 hc1
  · exact exists_1459 hc0 hc1
  · exact exists_1460 hc0 hc1
  · exact exists_1461 hc0 hc1
  · exact exists_1462 hc0 hc1
  · exact exists_1463 hc0 hc1
  · exact exists_1464 hc0 hc1
  · exact exists_1465 hc0 hc1
  · exact exists_1466 hc0 hc1
  · exact exists_1467 hc0 hc1
  · exact exists_1468 hc0 hc1
  · exact exists_1469 hc0 hc1
  · exact exists_1470 hc0 hc1
  · exact exists_1471 hc0 hc1
  · exact exists_1472 hc0 hc1
  · exact exists_1473 hc0 hc1
  · exact exists_1474 hc0 hc1
  · exact exists_1475 hc0 hc1
private theorem exists_block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1476 hc0 hc1
  · exact exists_1477 hc0 hc1
  · exact exists_1478 hc0 hc1
  · exact exists_1479 hc0 hc1
  · exact exists_1480 hc0 hc1
  · exact exists_1481 hc0 hc1
  · exact exists_1482 hc0 hc1
  · exact exists_1483 hc0 hc1
  · exact exists_1484 hc0 hc1
  · exact exists_1485 hc0 hc1
  · exact exists_1486 hc0 hc1
  · exact exists_1487 hc0 hc1
  · exact exists_1488 hc0 hc1
  · exact exists_1489 hc0 hc1
  · exact exists_1490 hc0 hc1
  · exact exists_1491 hc0 hc1
  · exact exists_1492 hc0 hc1
  · exact exists_1493 hc0 hc1
  · exact exists_1494 hc0 hc1
  · exact exists_1495 hc0 hc1
  · exact exists_1496 hc0 hc1
  · exact exists_1497 hc0 hc1
  · exact exists_1498 hc0 hc1
  · exact exists_1499 hc0 hc1
  · exact exists_1500 hc0 hc1
private theorem exists_block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1501 hc0 hc1
  · exact exists_1502 hc0 hc1
  · exact exists_1503 hc0 hc1
  · exact exists_1504 hc0 hc1
  · exact exists_1505 hc0 hc1
  · exact exists_1506 hc0 hc1
  · exact exists_1507 hc0 hc1
  · exact exists_1508 hc0 hc1
  · exact exists_1509 hc0 hc1
  · exact exists_1510 hc0 hc1
  · exact exists_1511 hc0 hc1
  · exact exists_1512 hc0 hc1
  · exact exists_1513 hc0 hc1
  · exact exists_1514 hc0 hc1
  · exact exists_1515 hc0 hc1
  · exact exists_1516 hc0 hc1
  · exact exists_1517 hc0 hc1
  · exact exists_1518 hc0 hc1
  · exact exists_1519 hc0 hc1
  · exact exists_1520 hc0 hc1
  · exact exists_1521 hc0 hc1
  · exact exists_1522 hc0 hc1
  · exact exists_1523 hc0 hc1
  · exact exists_1524 hc0 hc1
  · exact exists_1525 hc0 hc1
private theorem exists_block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1526 hc0 hc1
  · exact exists_1527 hc0 hc1
  · exact exists_1528 hc0 hc1
  · exact exists_1529 hc0 hc1
  · exact exists_1530 hc0 hc1
  · exact exists_1531 hc0 hc1
  · exact exists_1532 hc0 hc1
  · exact exists_1533 hc0 hc1
  · exact exists_1534 hc0 hc1
  · exact exists_1535 hc0 hc1
  · exact exists_1536 hc0 hc1
  · exact exists_1537 hc0 hc1
  · exact exists_1538 hc0 hc1
  · exact exists_1539 hc0 hc1
  · exact exists_1540 hc0 hc1
  · exact exists_1541 hc0 hc1
  · exact exists_1542 hc0 hc1
  · exact exists_1543 hc0 hc1
  · exact exists_1544 hc0 hc1
  · exact exists_1545 hc0 hc1
  · exact exists_1546 hc0 hc1
  · exact exists_1547 hc0 hc1
  · exact exists_1548 hc0 hc1
  · exact exists_1549 hc0 hc1
  · exact exists_1550 hc0 hc1
private theorem exists_block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1551 hc0 hc1
  · exact exists_1552 hc0 hc1
  · exact exists_1553 hc0 hc1
  · exact exists_1554 hc0 hc1
  · exact exists_1555 hc0 hc1
  · exact exists_1556 hc0 hc1
  · exact exists_1557 hc0 hc1
  · exact exists_1558 hc0 hc1
  · exact exists_1559 hc0 hc1
  · exact exists_1560 hc0 hc1
  · exact exists_1561 hc0 hc1
  · exact exists_1562 hc0 hc1
  · exact exists_1563 hc0 hc1
  · exact exists_1564 hc0 hc1
  · exact exists_1565 hc0 hc1
  · exact exists_1566 hc0 hc1
  · exact exists_1567 hc0 hc1
  · exact exists_1568 hc0 hc1
  · exact exists_1569 hc0 hc1
  · exact exists_1570 hc0 hc1
  · exact exists_1571 hc0 hc1
  · exact exists_1572 hc0 hc1
  · exact exists_1573 hc0 hc1
  · exact exists_1574 hc0 hc1
  · exact exists_1575 hc0 hc1
private theorem exists_block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1576 hc0 hc1
  · exact exists_1577 hc0 hc1
  · exact exists_1578 hc0 hc1
  · exact exists_1579 hc0 hc1
  · exact exists_1580 hc0 hc1
  · exact exists_1581 hc0 hc1
  · exact exists_1582 hc0 hc1
  · exact exists_1583 hc0 hc1
  · exact exists_1584 hc0 hc1
  · exact exists_1585 hc0 hc1
  · exact exists_1586 hc0 hc1
  · exact exists_1587 hc0 hc1
  · exact exists_1588 hc0 hc1
  · exact exists_1589 hc0 hc1
  · exact exists_1590 hc0 hc1
  · exact exists_1591 hc0 hc1
  · exact exists_1592 hc0 hc1
  · exact exists_1593 hc0 hc1
  · exact exists_1594 hc0 hc1
  · exact exists_1595 hc0 hc1
  · exact exists_1596 hc0 hc1
  · exact exists_1597 hc0 hc1
  · exact exists_1598 hc0 hc1
  · exact exists_1599 hc0 hc1
  · exact exists_1600 hc0 hc1
private theorem exists_block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1601 hc0 hc1
  · exact exists_1602 hc0 hc1
  · exact exists_1603 hc0 hc1
  · exact exists_1604 hc0 hc1
  · exact exists_1605 hc0 hc1
  · exact exists_1606 hc0 hc1
  · exact exists_1607 hc0 hc1
  · exact exists_1608 hc0 hc1
  · exact exists_1609 hc0 hc1
  · exact exists_1610 hc0 hc1
  · exact exists_1611 hc0 hc1
  · exact exists_1612 hc0 hc1
  · exact exists_1613 hc0 hc1
  · exact exists_1614 hc0 hc1
  · exact exists_1615 hc0 hc1
  · exact exists_1616 hc0 hc1
  · exact exists_1617 hc0 hc1
  · exact exists_1618 hc0 hc1
  · exact exists_1619 hc0 hc1
  · exact exists_1620 hc0 hc1
  · exact exists_1621 hc0 hc1
  · exact exists_1622 hc0 hc1
  · exact exists_1623 hc0 hc1
  · exact exists_1624 hc0 hc1
  · exact exists_1625 hc0 hc1
private theorem exists_block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1626 hc0 hc1
  · exact exists_1627 hc0 hc1
  · exact exists_1628 hc0 hc1
  · exact exists_1629 hc0 hc1
  · exact exists_1630 hc0 hc1
  · exact exists_1631 hc0 hc1
  · exact exists_1632 hc0 hc1
  · exact exists_1633 hc0 hc1
  · exact exists_1634 hc0 hc1
  · exact exists_1635 hc0 hc1
  · exact exists_1636 hc0 hc1
  · exact exists_1637 hc0 hc1
  · exact exists_1638 hc0 hc1
  · exact exists_1639 hc0 hc1
  · exact exists_1640 hc0 hc1
  · exact exists_1641 hc0 hc1
  · exact exists_1642 hc0 hc1
  · exact exists_1643 hc0 hc1
  · exact exists_1644 hc0 hc1
  · exact exists_1645 hc0 hc1
  · exact exists_1646 hc0 hc1
  · exact exists_1647 hc0 hc1
  · exact exists_1648 hc0 hc1
  · exact exists_1649 hc0 hc1
  · exact exists_1650 hc0 hc1
private theorem exists_block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1651 hc0 hc1
  · exact exists_1652 hc0 hc1
  · exact exists_1653 hc0 hc1
  · exact exists_1654 hc0 hc1
  · exact exists_1655 hc0 hc1
  · exact exists_1656 hc0 hc1
  · exact exists_1657 hc0 hc1
  · exact exists_1658 hc0 hc1
  · exact exists_1659 hc0 hc1
  · exact exists_1660 hc0 hc1
  · exact exists_1661 hc0 hc1
  · exact exists_1662 hc0 hc1
  · exact exists_1663 hc0 hc1
  · exact exists_1664 hc0 hc1
  · exact exists_1665 hc0 hc1
  · exact exists_1666 hc0 hc1
  · exact exists_1667 hc0 hc1
  · exact exists_1668 hc0 hc1
  · exact exists_1669 hc0 hc1
  · exact exists_1670 hc0 hc1
  · exact exists_1671 hc0 hc1
  · exact exists_1672 hc0 hc1
  · exact exists_1673 hc0 hc1
  · exact exists_1674 hc0 hc1
  · exact exists_1675 hc0 hc1
private theorem exists_block_1676_1691 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1691) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  interval_cases n
  · exact exists_1676 hc0 hc1
  · exact exists_1677 hc0 hc1
  · exact exists_1678 hc0 hc1
  · exact exists_1679 hc0 hc1
  · exact exists_1680 hc0 hc1
  · exact exists_1681 hc0 hc1
  · exact exists_1682 hc0 hc1
  · exact exists_1683 hc0 hc1
  · exact exists_1684 hc0 hc1
  · exact exists_1685 hc0 hc1
  · exact exists_1686 hc0 hc1
  · exact exists_1687 hc0 hc1
  · exact exists_1688 hc0 hc1
  · exact exists_1689 hc0 hc1
  · exact exists_1690 hc0 hc1
  · exact exists_1691 hc0 hc1

private theorem exists_of_range (n : ℕ) (hN : n ≤ 1691) (hc0 : 1 ≤ n) (hc1 : n % 81 = 71) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m := by
  rcases Nat.lt_or_ge n 26 with h26 | h26
  · exact exists_block_1_25 n hc0 (Nat.lt_succ_iff.mp h26) hc0 hc1
  rcases Nat.lt_or_ge n 51 with h51 | h51
  · exact exists_block_26_50 n h26 (Nat.lt_succ_iff.mp h51) hc0 hc1
  rcases Nat.lt_or_ge n 76 with h76 | h76
  · exact exists_block_51_75 n h51 (Nat.lt_succ_iff.mp h76) hc0 hc1
  rcases Nat.lt_or_ge n 101 with h101 | h101
  · exact exists_block_76_100 n h76 (Nat.lt_succ_iff.mp h101) hc0 hc1
  rcases Nat.lt_or_ge n 126 with h126 | h126
  · exact exists_block_101_125 n h101 (Nat.lt_succ_iff.mp h126) hc0 hc1
  rcases Nat.lt_or_ge n 151 with h151 | h151
  · exact exists_block_126_150 n h126 (Nat.lt_succ_iff.mp h151) hc0 hc1
  rcases Nat.lt_or_ge n 176 with h176 | h176
  · exact exists_block_151_175 n h151 (Nat.lt_succ_iff.mp h176) hc0 hc1
  rcases Nat.lt_or_ge n 201 with h201 | h201
  · exact exists_block_176_200 n h176 (Nat.lt_succ_iff.mp h201) hc0 hc1
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact exists_block_201_225 n h201 (Nat.lt_succ_iff.mp h226) hc0 hc1
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact exists_block_226_250 n h226 (Nat.lt_succ_iff.mp h251) hc0 hc1
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact exists_block_251_275 n h251 (Nat.lt_succ_iff.mp h276) hc0 hc1
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_276_300 n h276 (Nat.lt_succ_iff.mp h301) hc0 hc1
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact exists_block_301_325 n h301 (Nat.lt_succ_iff.mp h326) hc0 hc1
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact exists_block_326_350 n h326 (Nat.lt_succ_iff.mp h351) hc0 hc1
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact exists_block_351_375 n h351 (Nat.lt_succ_iff.mp h376) hc0 hc1
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_376_400 n h376 (Nat.lt_succ_iff.mp h401) hc0 hc1
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact exists_block_401_425 n h401 (Nat.lt_succ_iff.mp h426) hc0 hc1
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact exists_block_426_450 n h426 (Nat.lt_succ_iff.mp h451) hc0 hc1
  rcases Nat.lt_or_ge n 476 with h476 | h476
  · exact exists_block_451_475 n h451 (Nat.lt_succ_iff.mp h476) hc0 hc1
  rcases Nat.lt_or_ge n 501 with h501 | h501
  · exact exists_block_476_500 n h476 (Nat.lt_succ_iff.mp h501) hc0 hc1
  rcases Nat.lt_or_ge n 526 with h526 | h526
  · exact exists_block_501_525 n h501 (Nat.lt_succ_iff.mp h526) hc0 hc1
  rcases Nat.lt_or_ge n 551 with h551 | h551
  · exact exists_block_526_550 n h526 (Nat.lt_succ_iff.mp h551) hc0 hc1
  rcases Nat.lt_or_ge n 576 with h576 | h576
  · exact exists_block_551_575 n h551 (Nat.lt_succ_iff.mp h576) hc0 hc1
  rcases Nat.lt_or_ge n 601 with h601 | h601
  · exact exists_block_576_600 n h576 (Nat.lt_succ_iff.mp h601) hc0 hc1
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact exists_block_601_625 n h601 (Nat.lt_succ_iff.mp h626) hc0 hc1
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact exists_block_626_650 n h626 (Nat.lt_succ_iff.mp h651) hc0 hc1
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact exists_block_651_675 n h651 (Nat.lt_succ_iff.mp h676) hc0 hc1
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact exists_block_676_700 n h676 (Nat.lt_succ_iff.mp h701) hc0 hc1
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact exists_block_701_725 n h701 (Nat.lt_succ_iff.mp h726) hc0 hc1
  rcases Nat.lt_or_ge n 751 with h751 | h751
  · exact exists_block_726_750 n h726 (Nat.lt_succ_iff.mp h751) hc0 hc1
  rcases Nat.lt_or_ge n 776 with h776 | h776
  · exact exists_block_751_775 n h751 (Nat.lt_succ_iff.mp h776) hc0 hc1
  rcases Nat.lt_or_ge n 801 with h801 | h801
  · exact exists_block_776_800 n h776 (Nat.lt_succ_iff.mp h801) hc0 hc1
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact exists_block_801_825 n h801 (Nat.lt_succ_iff.mp h826) hc0 hc1
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact exists_block_826_850 n h826 (Nat.lt_succ_iff.mp h851) hc0 hc1
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact exists_block_851_875 n h851 (Nat.lt_succ_iff.mp h876) hc0 hc1
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact exists_block_876_900 n h876 (Nat.lt_succ_iff.mp h901) hc0 hc1
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact exists_block_901_925 n h901 (Nat.lt_succ_iff.mp h926) hc0 hc1
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact exists_block_926_950 n h926 (Nat.lt_succ_iff.mp h951) hc0 hc1
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact exists_block_951_975 n h951 (Nat.lt_succ_iff.mp h976) hc0 hc1
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact exists_block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) hc0 hc1
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact exists_block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) hc0 hc1
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact exists_block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) hc0 hc1
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact exists_block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) hc0 hc1
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact exists_block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) hc0 hc1
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact exists_block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) hc0 hc1
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact exists_block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) hc0 hc1
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact exists_block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) hc0 hc1
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact exists_block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) hc0 hc1
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact exists_block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) hc0 hc1
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact exists_block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251) hc0 hc1
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact exists_block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276) hc0 hc1
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact exists_block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) hc0 hc1
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact exists_block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) hc0 hc1
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact exists_block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) hc0 hc1
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact exists_block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) hc0 hc1
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact exists_block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401) hc0 hc1
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact exists_block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426) hc0 hc1
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact exists_block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451) hc0 hc1
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact exists_block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476) hc0 hc1
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact exists_block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501) hc0 hc1
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact exists_block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526) hc0 hc1
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact exists_block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551) hc0 hc1
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact exists_block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576) hc0 hc1
  rcases Nat.lt_or_ge n 1601 with h1601 | h1601
  · exact exists_block_1576_1600 n h1576 (Nat.lt_succ_iff.mp h1601) hc0 hc1
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact exists_block_1601_1625 n h1601 (Nat.lt_succ_iff.mp h1626) hc0 hc1
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact exists_block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651) hc0 hc1
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact exists_block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676) hc0 hc1
  exact exists_block_1676_1691 n h1676 hN hc0 hc1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1691 → 1 ≤ n → n % 81 = 71 →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m

def H2 : Prop :=
  ∀ n : ℕ, 1691 < n → 1 ≤ n → n % 81 = 71 →
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ ((n:ℕ) : ℤ) < m

theorem H1_holds : H1 := by
  intro n hN hc0 hc1
  exact exists_of_range n hN hc0 hc1

theorem main : H1 → H2 → OMA.R_oeis_a365368_R1_H4_R1.H2 := by
  intro h1 h2 n hc0 hc1
  rcases Nat.lt_or_ge 1691 n with h | h
  · exact h2 n h hc0 hc1
  · exact h1 n h hc0 hc1

end OMA.R_oeis_a365368_R1_H4_R1_H2_R1
