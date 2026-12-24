import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1
import Mathlib

/-
  Explicit witnesses for primes t with 5 ≤ t ≤ 400 of H1 of Kourovka.20.51.kourovka_20_51.R1.H1.R1.
  The leftover is the same statement for primes t > 400.
-/

namespace OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H1_R1

private theorem exists_5 (ht : Nat.Prime 5) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 5 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨3, 2, 7, 1, by norm_num, ⟨1, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_6 (ht : Nat.Prime 6) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 6 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_7 (ht : Nat.Prime 7) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 7 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨5, 2, 11, 1, by norm_num, ⟨2, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_8 (ht : Nat.Prime 8) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 8 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_9 (ht : Nat.Prime 9) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 9 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_10 (ht : Nat.Prime 10) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 10 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_11 (ht : Nat.Prime 11) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 11 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨7, 4, 29, 1, by norm_num, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_12 (ht : Nat.Prime 12) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 12 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_13 (ht : Nat.Prime 13) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 13 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨7, 6, 43, 1, by norm_num, ⟨3, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨21, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_14 (ht : Nat.Prime 14) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 14 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_15 (ht : Nat.Prime 15) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 15 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_16 (ht : Nat.Prime 16) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 16 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_17 (ht : Nat.Prime 17) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 17 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨11, 6, 67, 1, by norm_num, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨33, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_18 (ht : Nat.Prime 18) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 18 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_19 (ht : Nat.Prime 19) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 19 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨11, 8, 89, 1, by norm_num, ⟨5, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨44, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_20 (ht : Nat.Prime 20) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 20 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_21 (ht : Nat.Prime 21) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 21 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_22 (ht : Nat.Prime 22) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 22 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_23 (ht : Nat.Prime 23) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 23 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨13, 10, 131, 1, by norm_num, ⟨6, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨65, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_24 (ht : Nat.Prime 24) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 24 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_25 (ht : Nat.Prime 25) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 25 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_26 (ht : Nat.Prime 26) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 26 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_27 (ht : Nat.Prime 27) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 27 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_28 (ht : Nat.Prime 28) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 28 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_29 (ht : Nat.Prime 29) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 29 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨19, 10, 191, 1, by norm_num, ⟨9, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨95, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_30 (ht : Nat.Prime 30) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 30 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_31 (ht : Nat.Prime 31) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 31 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨17, 14, 239, 1, by norm_num, ⟨8, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨119, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_32 (ht : Nat.Prime 32) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 32 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_33 (ht : Nat.Prime 33) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 33 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_34 (ht : Nat.Prime 34) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 34 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_35 (ht : Nat.Prime 35) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 35 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_36 (ht : Nat.Prime 36) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 36 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_37 (ht : Nat.Prime 37) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 37 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨19, 18, 7, 3, by norm_num, ⟨9, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_38 (ht : Nat.Prime 38) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 38 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_39 (ht : Nat.Prime 39) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 39 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_40 (ht : Nat.Prime 40) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 40 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_41 (ht : Nat.Prime 41) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 41 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨29, 12, 349, 1, by norm_num, ⟨14, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨174, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_42 (ht : Nat.Prime 42) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 42 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_43 (ht : Nat.Prime 43) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 43 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨23, 20, 461, 1, by norm_num, ⟨11, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨230, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_44 (ht : Nat.Prime 44) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 44 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_45 (ht : Nat.Prime 45) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 45 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_46 (ht : Nat.Prime 46) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 46 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_47 (ht : Nat.Prime 47) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 47 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨29, 18, 523, 1, by norm_num, ⟨14, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨261, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_48 (ht : Nat.Prime 48) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 48 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_49 (ht : Nat.Prime 49) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 49 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_50 (ht : Nat.Prime 50) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 50 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_51 (ht : Nat.Prime 51) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 51 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_52 (ht : Nat.Prime 52) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 52 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_53 (ht : Nat.Prime 53) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 53 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨31, 22, 683, 1, by norm_num, ⟨15, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨341, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_54 (ht : Nat.Prime 54) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 54 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_55 (ht : Nat.Prime 55) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 55 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_56 (ht : Nat.Prime 56) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 56 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_57 (ht : Nat.Prime 57) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 57 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_58 (ht : Nat.Prime 58) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 58 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_59 (ht : Nat.Prime 59) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 59 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨41, 18, 739, 1, by norm_num, ⟨20, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨369, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_60 (ht : Nat.Prime 60) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 60 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_61 (ht : Nat.Prime 61) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 61 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨41, 20, 821, 1, by norm_num, ⟨20, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨410, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_62 (ht : Nat.Prime 62) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 62 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_63 (ht : Nat.Prime 63) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 63 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_64 (ht : Nat.Prime 64) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 64 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_65 (ht : Nat.Prime 65) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 65 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_66 (ht : Nat.Prime 66) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 66 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_67 (ht : Nat.Prime 67) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 67 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨43, 24, 1033, 1, by norm_num, ⟨21, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨516, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_68 (ht : Nat.Prime 68) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 68 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_69 (ht : Nat.Prime 69) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 69 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_70 (ht : Nat.Prime 70) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 70 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_71 (ht : Nat.Prime 71) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 71 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨37, 34, 1259, 1, by norm_num, ⟨18, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨629, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_72 (ht : Nat.Prime 72) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 72 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_73 (ht : Nat.Prime 73) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 73 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨43, 30, 1291, 1, by norm_num, ⟨21, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨645, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_74 (ht : Nat.Prime 74) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 74 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_75 (ht : Nat.Prime 75) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 75 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_76 (ht : Nat.Prime 76) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 76 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_77 (ht : Nat.Prime 77) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 77 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_78 (ht : Nat.Prime 78) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 78 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_79 (ht : Nat.Prime 79) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 79 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨41, 38, 1559, 1, by norm_num, ⟨20, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨779, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_80 (ht : Nat.Prime 80) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 80 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_81 (ht : Nat.Prime 81) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 81 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_82 (ht : Nat.Prime 82) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 82 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_83 (ht : Nat.Prime 83) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 83 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨43, 40, 1721, 1, by norm_num, ⟨21, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨860, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_84 (ht : Nat.Prime 84) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 84 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_85 (ht : Nat.Prime 85) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 85 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_86 (ht : Nat.Prime 86) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 86 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_87 (ht : Nat.Prime 87) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 87 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_88 (ht : Nat.Prime 88) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 88 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_89 (ht : Nat.Prime 89) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 89 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨61, 28, 1709, 1, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨854, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_90 (ht : Nat.Prime 90) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 90 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_91 (ht : Nat.Prime 91) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 91 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_92 (ht : Nat.Prime 92) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 92 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_93 (ht : Nat.Prime 93) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 93 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_94 (ht : Nat.Prime 94) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 94 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_95 (ht : Nat.Prime 95) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 95 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_96 (ht : Nat.Prime 96) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 96 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_97 (ht : Nat.Prime 97) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 97 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨53, 44, 2333, 1, by norm_num, ⟨26, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1166, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_98 (ht : Nat.Prime 98) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 98 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_99 (ht : Nat.Prime 99) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 99 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_100 (ht : Nat.Prime 100) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 100 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_101 (ht : Nat.Prime 101) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 101 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨61, 40, 2441, 1, by norm_num, ⟨30, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1220, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_102 (ht : Nat.Prime 102) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 102 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_103 (ht : Nat.Prime 103) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 103 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨71, 32, 2273, 1, by norm_num, ⟨35, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1136, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_104 (ht : Nat.Prime 104) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 104 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_105 (ht : Nat.Prime 105) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 105 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_106 (ht : Nat.Prime 106) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 106 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_107 (ht : Nat.Prime 107) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 107 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨59, 48, 2833, 1, by norm_num, ⟨29, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1416, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_108 (ht : Nat.Prime 108) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 108 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_109 (ht : Nat.Prime 109) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 109 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨71, 38, 2699, 1, by norm_num, ⟨35, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1349, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_110 (ht : Nat.Prime 110) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 110 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_111 (ht : Nat.Prime 111) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 111 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_112 (ht : Nat.Prime 112) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 112 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_113 (ht : Nat.Prime 113) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 113 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨59, 54, 3187, 1, by norm_num, ⟨29, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨1593, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_114 (ht : Nat.Prime 114) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 114 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_115 (ht : Nat.Prime 115) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 115 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_116 (ht : Nat.Prime 116) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 116 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_117 (ht : Nat.Prime 117) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 117 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_118 (ht : Nat.Prime 118) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 118 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_119 (ht : Nat.Prime 119) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 119 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_120 (ht : Nat.Prime 120) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 120 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_121 (ht : Nat.Prime 121) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 121 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_122 (ht : Nat.Prime 122) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 122 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_123 (ht : Nat.Prime 123) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 123 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_124 (ht : Nat.Prime 124) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 124 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_125 (ht : Nat.Prime 125) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 125 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_126 (ht : Nat.Prime 126) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 126 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_127 (ht : Nat.Prime 127) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 127 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨67, 60, 4021, 1, by norm_num, ⟨33, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2010, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_128 (ht : Nat.Prime 128) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 128 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_129 (ht : Nat.Prime 129) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 129 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_130 (ht : Nat.Prime 130) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 130 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_131 (ht : Nat.Prime 131) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 131 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨67, 64, 4289, 1, by norm_num, ⟨33, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2144, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_132 (ht : Nat.Prime 132) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 132 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_133 (ht : Nat.Prime 133) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 133 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_134 (ht : Nat.Prime 134) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 134 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_135 (ht : Nat.Prime 135) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 135 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_136 (ht : Nat.Prime 136) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 136 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_137 (ht : Nat.Prime 137) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 137 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨73, 64, 4673, 1, by norm_num, ⟨36, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2336, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_138 (ht : Nat.Prime 138) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 138 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_139 (ht : Nat.Prime 139) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 139 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨83, 56, 4649, 1, by norm_num, ⟨41, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2324, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_140 (ht : Nat.Prime 140) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 140 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_141 (ht : Nat.Prime 141) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 141 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_142 (ht : Nat.Prime 142) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 142 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_143 (ht : Nat.Prime 143) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 143 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_144 (ht : Nat.Prime 144) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 144 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_145 (ht : Nat.Prime 145) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 145 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_146 (ht : Nat.Prime 146) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 146 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_147 (ht : Nat.Prime 147) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 147 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_148 (ht : Nat.Prime 148) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 148 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_149 (ht : Nat.Prime 149) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 149 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨79, 70, 5531, 1, by norm_num, ⟨39, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2765, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_150 (ht : Nat.Prime 150) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 150 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_151 (ht : Nat.Prime 151) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 151 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨79, 72, 5689, 1, by norm_num, ⟨39, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨2844, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_152 (ht : Nat.Prime 152) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 152 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_153 (ht : Nat.Prime 153) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 153 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_154 (ht : Nat.Prime 154) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 154 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_155 (ht : Nat.Prime 155) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 155 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_156 (ht : Nat.Prime 156) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 156 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_157 (ht : Nat.Prime 157) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 157 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨79, 78, 6163, 1, by norm_num, ⟨39, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3081, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_158 (ht : Nat.Prime 158) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 158 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_159 (ht : Nat.Prime 159) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 159 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_160 (ht : Nat.Prime 160) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 160 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_161 (ht : Nat.Prime 161) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 161 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_162 (ht : Nat.Prime 162) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 162 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_163 (ht : Nat.Prime 163) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 163 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨101, 62, 6263, 1, by norm_num, ⟨50, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3131, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_164 (ht : Nat.Prime 164) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 164 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_165 (ht : Nat.Prime 165) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 165 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_166 (ht : Nat.Prime 166) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 166 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_167 (ht : Nat.Prime 167) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 167 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨97, 70, 6791, 1, by norm_num, ⟨48, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3395, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_168 (ht : Nat.Prime 168) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 168 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_169 (ht : Nat.Prime 169) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 169 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_170 (ht : Nat.Prime 170) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 170 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_171 (ht : Nat.Prime 171) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 171 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_172 (ht : Nat.Prime 172) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 172 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_173 (ht : Nat.Prime 173) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 173 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨89, 84, 7477, 1, by norm_num, ⟨44, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3738, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_174 (ht : Nat.Prime 174) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 174 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_175 (ht : Nat.Prime 175) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 175 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_176 (ht : Nat.Prime 176) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 176 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_177 (ht : Nat.Prime 177) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 177 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_178 (ht : Nat.Prime 178) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 178 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_179 (ht : Nat.Prime 179) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 179 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨101, 78, 7879, 1, by norm_num, ⟨50, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3939, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_180 (ht : Nat.Prime 180) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 180 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_181 (ht : Nat.Prime 181) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 181 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨101, 80, 8081, 1, by norm_num, ⟨50, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4040, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_182 (ht : Nat.Prime 182) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 182 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_183 (ht : Nat.Prime 183) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 183 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_184 (ht : Nat.Prime 184) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 184 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_185 (ht : Nat.Prime 185) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 185 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_186 (ht : Nat.Prime 186) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 186 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_187 (ht : Nat.Prime 187) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 187 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_188 (ht : Nat.Prime 188) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 188 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_189 (ht : Nat.Prime 189) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 189 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_190 (ht : Nat.Prime 190) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 190 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_191 (ht : Nat.Prime 191) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 191 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨101, 90, 9091, 1, by norm_num, ⟨50, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4545, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_192 (ht : Nat.Prime 192) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 192 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_193 (ht : Nat.Prime 193) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 193 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨101, 92, 9293, 1, by norm_num, ⟨50, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4646, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_194 (ht : Nat.Prime 194) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 194 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_195 (ht : Nat.Prime 195) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 195 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_196 (ht : Nat.Prime 196) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 196 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_197 (ht : Nat.Prime 197) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 197 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨101, 96, 9697, 1, by norm_num, ⟨50, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4848, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_198 (ht : Nat.Prime 198) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 198 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_199 (ht : Nat.Prime 199) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 199 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨109, 90, 9811, 1, by norm_num, ⟨54, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨4905, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_200 (ht : Nat.Prime 200) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 200 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_201 (ht : Nat.Prime 201) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 201 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_202 (ht : Nat.Prime 202) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 202 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_203 (ht : Nat.Prime 203) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 203 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_204 (ht : Nat.Prime 204) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 204 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_205 (ht : Nat.Prime 205) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 205 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_206 (ht : Nat.Prime 206) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 206 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_207 (ht : Nat.Prime 207) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 207 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_208 (ht : Nat.Prime 208) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 208 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_209 (ht : Nat.Prime 209) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 209 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_210 (ht : Nat.Prime 210) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 210 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_211 (ht : Nat.Prime 211) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 211 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨109, 102, 11119, 1, by norm_num, ⟨54, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨5559, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_212 (ht : Nat.Prime 212) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 212 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_213 (ht : Nat.Prime 213) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 213 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_214 (ht : Nat.Prime 214) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 214 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_215 (ht : Nat.Prime 215) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 215 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_216 (ht : Nat.Prime 216) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 216 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_217 (ht : Nat.Prime 217) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 217 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_218 (ht : Nat.Prime 218) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 218 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_219 (ht : Nat.Prime 219) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 219 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_220 (ht : Nat.Prime 220) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 220 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_221 (ht : Nat.Prime 221) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 221 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_222 (ht : Nat.Prime 222) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 222 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_223 (ht : Nat.Prime 223) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 223 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨137, 86, 11783, 1, by norm_num, ⟨68, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨5891, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_224 (ht : Nat.Prime 224) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 224 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_225 (ht : Nat.Prime 225) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 225 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_226 (ht : Nat.Prime 226) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 226 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_227 (ht : Nat.Prime 227) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 227 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨131, 96, 12577, 1, by norm_num, ⟨65, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6288, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_228 (ht : Nat.Prime 228) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 228 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_229 (ht : Nat.Prime 229) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 229 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨139, 90, 12511, 1, by norm_num, ⟨69, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6255, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_230 (ht : Nat.Prime 230) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 230 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_231 (ht : Nat.Prime 231) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 231 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_232 (ht : Nat.Prime 232) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 232 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_233 (ht : Nat.Prime 233) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 233 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨127, 106, 13463, 1, by norm_num, ⟨63, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨6731, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_234 (ht : Nat.Prime 234) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 234 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_235 (ht : Nat.Prime 235) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 235 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_236 (ht : Nat.Prime 236) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 236 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_237 (ht : Nat.Prime 237) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 237 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_238 (ht : Nat.Prime 238) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 238 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_239 (ht : Nat.Prime 239) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 239 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨131, 108, 14149, 1, by norm_num, ⟨65, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨7074, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_240 (ht : Nat.Prime 240) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 240 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_241 (ht : Nat.Prime 241) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 241 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨127, 114, 14479, 1, by norm_num, ⟨63, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨7239, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_242 (ht : Nat.Prime 242) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 242 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_243 (ht : Nat.Prime 243) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 243 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_244 (ht : Nat.Prime 244) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 244 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_245 (ht : Nat.Prime 245) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 245 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_246 (ht : Nat.Prime 246) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 246 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_247 (ht : Nat.Prime 247) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 247 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_248 (ht : Nat.Prime 248) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 248 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_249 (ht : Nat.Prime 249) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 249 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_250 (ht : Nat.Prime 250) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 250 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_251 (ht : Nat.Prime 251) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 251 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨127, 124, 15749, 1, by norm_num, ⟨63, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨7874, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_252 (ht : Nat.Prime 252) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 252 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_253 (ht : Nat.Prime 253) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 253 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_254 (ht : Nat.Prime 254) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 254 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_255 (ht : Nat.Prime 255) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 255 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_256 (ht : Nat.Prime 256) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 256 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_257 (ht : Nat.Prime 257) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 257 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨151, 106, 16007, 1, by norm_num, ⟨75, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8003, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_258 (ht : Nat.Prime 258) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 258 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_259 (ht : Nat.Prime 259) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 259 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_260 (ht : Nat.Prime 260) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 260 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_261 (ht : Nat.Prime 261) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 261 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_262 (ht : Nat.Prime 262) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 262 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_263 (ht : Nat.Prime 263) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 263 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨149, 114, 16987, 1, by norm_num, ⟨74, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8493, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_264 (ht : Nat.Prime 264) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 264 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_265 (ht : Nat.Prime 265) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 265 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_266 (ht : Nat.Prime 266) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 266 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_267 (ht : Nat.Prime 267) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 267 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_268 (ht : Nat.Prime 268) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 268 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_269 (ht : Nat.Prime 269) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 269 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨149, 120, 17881, 1, by norm_num, ⟨74, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨8940, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_270 (ht : Nat.Prime 270) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 270 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_271 (ht : Nat.Prime 271) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 271 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨151, 120, 18121, 1, by norm_num, ⟨75, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨9060, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_272 (ht : Nat.Prime 272) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 272 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_273 (ht : Nat.Prime 273) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 273 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_274 (ht : Nat.Prime 274) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 274 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_275 (ht : Nat.Prime 275) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 275 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_276 (ht : Nat.Prime 276) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 276 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_277 (ht : Nat.Prime 277) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 277 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨139, 138, 19183, 1, by norm_num, ⟨69, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨9591, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_278 (ht : Nat.Prime 278) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 278 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_279 (ht : Nat.Prime 279) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 279 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_280 (ht : Nat.Prime 280) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 280 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_281 (ht : Nat.Prime 281) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 281 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨157, 124, 19469, 1, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨9734, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_282 (ht : Nat.Prime 282) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 282 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_283 (ht : Nat.Prime 283) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 283 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨167, 116, 19373, 1, by norm_num, ⟨83, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨9686, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_284 (ht : Nat.Prime 284) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 284 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_285 (ht : Nat.Prime 285) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 285 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_286 (ht : Nat.Prime 286) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 286 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_287 (ht : Nat.Prime 287) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 287 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_288 (ht : Nat.Prime 288) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 288 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_289 (ht : Nat.Prime 289) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 289 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_290 (ht : Nat.Prime 290) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 290 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_291 (ht : Nat.Prime 291) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 291 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_292 (ht : Nat.Prime 292) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 292 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_293 (ht : Nat.Prime 293) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 293 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨163, 130, 21191, 1, by norm_num, ⟨81, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨10595, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_294 (ht : Nat.Prime 294) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 294 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_295 (ht : Nat.Prime 295) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 295 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_296 (ht : Nat.Prime 296) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 296 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_297 (ht : Nat.Prime 297) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 297 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_298 (ht : Nat.Prime 298) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 298 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_299 (ht : Nat.Prime 299) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 299 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_300 (ht : Nat.Prime 300) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 300 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_301 (ht : Nat.Prime 301) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 301 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_302 (ht : Nat.Prime 302) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 302 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_303 (ht : Nat.Prime 303) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 303 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_304 (ht : Nat.Prime 304) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 304 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_305 (ht : Nat.Prime 305) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 305 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_306 (ht : Nat.Prime 306) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 306 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_307 (ht : Nat.Prime 307) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 307 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨163, 144, 23473, 1, by norm_num, ⟨81, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨11736, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_308 (ht : Nat.Prime 308) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 308 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_309 (ht : Nat.Prime 309) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 309 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_310 (ht : Nat.Prime 310) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 310 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_311 (ht : Nat.Prime 311) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 311 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨157, 154, 24179, 1, by norm_num, ⟨78, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨12089, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_312 (ht : Nat.Prime 312) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 312 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_313 (ht : Nat.Prime 313) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 313 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨181, 132, 23893, 1, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨11946, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_314 (ht : Nat.Prime 314) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 314 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_315 (ht : Nat.Prime 315) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 315 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_316 (ht : Nat.Prime 316) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 316 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_317 (ht : Nat.Prime 317) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 317 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨211, 106, 22367, 1, by norm_num, ⟨105, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨11183, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_318 (ht : Nat.Prime 318) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 318 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_319 (ht : Nat.Prime 319) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 319 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_320 (ht : Nat.Prime 320) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 320 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_321 (ht : Nat.Prime 321) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 321 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_322 (ht : Nat.Prime 322) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 322 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_323 (ht : Nat.Prime 323) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 323 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_324 (ht : Nat.Prime 324) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 324 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_325 (ht : Nat.Prime 325) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 325 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_326 (ht : Nat.Prime 326) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 326 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_327 (ht : Nat.Prime 327) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 327 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_328 (ht : Nat.Prime 328) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 328 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_329 (ht : Nat.Prime 329) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 329 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_330 (ht : Nat.Prime 330) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 330 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_331 (ht : Nat.Prime 331) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 331 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨197, 134, 26399, 1, by norm_num, ⟨98, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨13199, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_332 (ht : Nat.Prime 332) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 332 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_333 (ht : Nat.Prime 333) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 333 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_334 (ht : Nat.Prime 334) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 334 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_335 (ht : Nat.Prime 335) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 335 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_336 (ht : Nat.Prime 336) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 336 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_337 (ht : Nat.Prime 337) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 337 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨179, 158, 28283, 1, by norm_num, ⟨89, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨14141, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_338 (ht : Nat.Prime 338) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 338 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_339 (ht : Nat.Prime 339) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 339 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_340 (ht : Nat.Prime 340) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 340 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_341 (ht : Nat.Prime 341) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 341 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_342 (ht : Nat.Prime 342) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 342 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_343 (ht : Nat.Prime 343) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 343 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_344 (ht : Nat.Prime 344) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 344 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_345 (ht : Nat.Prime 345) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 345 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_346 (ht : Nat.Prime 346) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 346 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_347 (ht : Nat.Prime 347) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 347 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨181, 166, 30047, 1, by norm_num, ⟨90, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨15023, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_348 (ht : Nat.Prime 348) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 348 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_349 (ht : Nat.Prime 349) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 349 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨179, 170, 30431, 1, by norm_num, ⟨89, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨15215, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_350 (ht : Nat.Prime 350) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 350 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_351 (ht : Nat.Prime 351) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 351 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_352 (ht : Nat.Prime 352) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 352 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_353 (ht : Nat.Prime 353) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 353 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨179, 174, 31147, 1, by norm_num, ⟨89, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨15573, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_354 (ht : Nat.Prime 354) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 354 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_355 (ht : Nat.Prime 355) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 355 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_356 (ht : Nat.Prime 356) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 356 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_357 (ht : Nat.Prime 357) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 357 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_358 (ht : Nat.Prime 358) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 358 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_359 (ht : Nat.Prime 359) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 359 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨191, 168, 32089, 1, by norm_num, ⟨95, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16044, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_360 (ht : Nat.Prime 360) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 360 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_361 (ht : Nat.Prime 361) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 361 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_362 (ht : Nat.Prime 362) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 362 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_363 (ht : Nat.Prime 363) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 363 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_364 (ht : Nat.Prime 364) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 364 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_365 (ht : Nat.Prime 365) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 365 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_366 (ht : Nat.Prime 366) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 366 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_367 (ht : Nat.Prime 367) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 367 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨191, 176, 33617, 1, by norm_num, ⟨95, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨16808, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_368 (ht : Nat.Prime 368) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 368 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_369 (ht : Nat.Prime 369) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 369 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_370 (ht : Nat.Prime 370) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 370 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_371 (ht : Nat.Prime 371) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 371 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_372 (ht : Nat.Prime 372) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 372 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_373 (ht : Nat.Prime 373) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 373 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨191, 182, 34763, 1, by norm_num, ⟨95, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨17381, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_374 (ht : Nat.Prime 374) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 374 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_375 (ht : Nat.Prime 375) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 375 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_376 (ht : Nat.Prime 376) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 376 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_377 (ht : Nat.Prime 377) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 377 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_378 (ht : Nat.Prime 378) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 378 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_379 (ht : Nat.Prime 379) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 379 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨193, 186, 35899, 1, by norm_num, ⟨96, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨17949, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_380 (ht : Nat.Prime 380) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 380 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_381 (ht : Nat.Prime 381) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 381 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_382 (ht : Nat.Prime 382) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 382 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_383 (ht : Nat.Prime 383) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 383 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨193, 190, 36671, 1, by norm_num, ⟨96, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18335, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_384 (ht : Nat.Prime 384) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 384 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_385 (ht : Nat.Prime 385) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 385 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_386 (ht : Nat.Prime 386) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 386 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_387 (ht : Nat.Prime 387) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 387 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_388 (ht : Nat.Prime 388) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 388 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_389 (ht : Nat.Prime 389) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 389 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨199, 190, 37811, 1, by norm_num, ⟨99, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨18905, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_390 (ht : Nat.Prime 390) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 390 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_391 (ht : Nat.Prime 391) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 391 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_392 (ht : Nat.Prime 392) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 392 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_393 (ht : Nat.Prime 393) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 393 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_394 (ht : Nat.Prime 394) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 394 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_395 (ht : Nat.Prime 395) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 395 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_396 (ht : Nat.Prime 396) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 396 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_397 (ht : Nat.Prime 397) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 397 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  ⟨223, 174, 38803, 1, by norm_num, ⟨111, by norm_num⟩, by norm_num, by norm_num, by norm_num, by norm_num, ⟨19401, by norm_num⟩, by norm_num, by norm_num⟩
private theorem exists_398 (ht : Nat.Prime 398) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 398 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_399 (ht : Nat.Prime 399) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 399 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_400 (ht : Nat.Prime 400) : ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ 400 = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e :=
  absurd ht (by norm_num)
private theorem exists_block_5_24 (t : ℕ) (hlo : 5 ≤ t) (hhi : t ≤ 24) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_5 ht
  · exact exists_6 ht
  · exact exists_7 ht
  · exact exists_8 ht
  · exact exists_9 ht
  · exact exists_10 ht
  · exact exists_11 ht
  · exact exists_12 ht
  · exact exists_13 ht
  · exact exists_14 ht
  · exact exists_15 ht
  · exact exists_16 ht
  · exact exists_17 ht
  · exact exists_18 ht
  · exact exists_19 ht
  · exact exists_20 ht
  · exact exists_21 ht
  · exact exists_22 ht
  · exact exists_23 ht
  · exact exists_24 ht
private theorem exists_block_25_44 (t : ℕ) (hlo : 25 ≤ t) (hhi : t ≤ 44) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_25 ht
  · exact exists_26 ht
  · exact exists_27 ht
  · exact exists_28 ht
  · exact exists_29 ht
  · exact exists_30 ht
  · exact exists_31 ht
  · exact exists_32 ht
  · exact exists_33 ht
  · exact exists_34 ht
  · exact exists_35 ht
  · exact exists_36 ht
  · exact exists_37 ht
  · exact exists_38 ht
  · exact exists_39 ht
  · exact exists_40 ht
  · exact exists_41 ht
  · exact exists_42 ht
  · exact exists_43 ht
  · exact exists_44 ht
private theorem exists_block_45_64 (t : ℕ) (hlo : 45 ≤ t) (hhi : t ≤ 64) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_45 ht
  · exact exists_46 ht
  · exact exists_47 ht
  · exact exists_48 ht
  · exact exists_49 ht
  · exact exists_50 ht
  · exact exists_51 ht
  · exact exists_52 ht
  · exact exists_53 ht
  · exact exists_54 ht
  · exact exists_55 ht
  · exact exists_56 ht
  · exact exists_57 ht
  · exact exists_58 ht
  · exact exists_59 ht
  · exact exists_60 ht
  · exact exists_61 ht
  · exact exists_62 ht
  · exact exists_63 ht
  · exact exists_64 ht
private theorem exists_block_65_84 (t : ℕ) (hlo : 65 ≤ t) (hhi : t ≤ 84) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_65 ht
  · exact exists_66 ht
  · exact exists_67 ht
  · exact exists_68 ht
  · exact exists_69 ht
  · exact exists_70 ht
  · exact exists_71 ht
  · exact exists_72 ht
  · exact exists_73 ht
  · exact exists_74 ht
  · exact exists_75 ht
  · exact exists_76 ht
  · exact exists_77 ht
  · exact exists_78 ht
  · exact exists_79 ht
  · exact exists_80 ht
  · exact exists_81 ht
  · exact exists_82 ht
  · exact exists_83 ht
  · exact exists_84 ht
private theorem exists_block_85_104 (t : ℕ) (hlo : 85 ≤ t) (hhi : t ≤ 104) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_85 ht
  · exact exists_86 ht
  · exact exists_87 ht
  · exact exists_88 ht
  · exact exists_89 ht
  · exact exists_90 ht
  · exact exists_91 ht
  · exact exists_92 ht
  · exact exists_93 ht
  · exact exists_94 ht
  · exact exists_95 ht
  · exact exists_96 ht
  · exact exists_97 ht
  · exact exists_98 ht
  · exact exists_99 ht
  · exact exists_100 ht
  · exact exists_101 ht
  · exact exists_102 ht
  · exact exists_103 ht
  · exact exists_104 ht
private theorem exists_block_105_124 (t : ℕ) (hlo : 105 ≤ t) (hhi : t ≤ 124) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_105 ht
  · exact exists_106 ht
  · exact exists_107 ht
  · exact exists_108 ht
  · exact exists_109 ht
  · exact exists_110 ht
  · exact exists_111 ht
  · exact exists_112 ht
  · exact exists_113 ht
  · exact exists_114 ht
  · exact exists_115 ht
  · exact exists_116 ht
  · exact exists_117 ht
  · exact exists_118 ht
  · exact exists_119 ht
  · exact exists_120 ht
  · exact exists_121 ht
  · exact exists_122 ht
  · exact exists_123 ht
  · exact exists_124 ht
private theorem exists_block_125_144 (t : ℕ) (hlo : 125 ≤ t) (hhi : t ≤ 144) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_125 ht
  · exact exists_126 ht
  · exact exists_127 ht
  · exact exists_128 ht
  · exact exists_129 ht
  · exact exists_130 ht
  · exact exists_131 ht
  · exact exists_132 ht
  · exact exists_133 ht
  · exact exists_134 ht
  · exact exists_135 ht
  · exact exists_136 ht
  · exact exists_137 ht
  · exact exists_138 ht
  · exact exists_139 ht
  · exact exists_140 ht
  · exact exists_141 ht
  · exact exists_142 ht
  · exact exists_143 ht
  · exact exists_144 ht
private theorem exists_block_145_164 (t : ℕ) (hlo : 145 ≤ t) (hhi : t ≤ 164) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_145 ht
  · exact exists_146 ht
  · exact exists_147 ht
  · exact exists_148 ht
  · exact exists_149 ht
  · exact exists_150 ht
  · exact exists_151 ht
  · exact exists_152 ht
  · exact exists_153 ht
  · exact exists_154 ht
  · exact exists_155 ht
  · exact exists_156 ht
  · exact exists_157 ht
  · exact exists_158 ht
  · exact exists_159 ht
  · exact exists_160 ht
  · exact exists_161 ht
  · exact exists_162 ht
  · exact exists_163 ht
  · exact exists_164 ht
private theorem exists_block_165_184 (t : ℕ) (hlo : 165 ≤ t) (hhi : t ≤ 184) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_165 ht
  · exact exists_166 ht
  · exact exists_167 ht
  · exact exists_168 ht
  · exact exists_169 ht
  · exact exists_170 ht
  · exact exists_171 ht
  · exact exists_172 ht
  · exact exists_173 ht
  · exact exists_174 ht
  · exact exists_175 ht
  · exact exists_176 ht
  · exact exists_177 ht
  · exact exists_178 ht
  · exact exists_179 ht
  · exact exists_180 ht
  · exact exists_181 ht
  · exact exists_182 ht
  · exact exists_183 ht
  · exact exists_184 ht
private theorem exists_block_185_204 (t : ℕ) (hlo : 185 ≤ t) (hhi : t ≤ 204) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_185 ht
  · exact exists_186 ht
  · exact exists_187 ht
  · exact exists_188 ht
  · exact exists_189 ht
  · exact exists_190 ht
  · exact exists_191 ht
  · exact exists_192 ht
  · exact exists_193 ht
  · exact exists_194 ht
  · exact exists_195 ht
  · exact exists_196 ht
  · exact exists_197 ht
  · exact exists_198 ht
  · exact exists_199 ht
  · exact exists_200 ht
  · exact exists_201 ht
  · exact exists_202 ht
  · exact exists_203 ht
  · exact exists_204 ht
private theorem exists_block_205_224 (t : ℕ) (hlo : 205 ≤ t) (hhi : t ≤ 224) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_205 ht
  · exact exists_206 ht
  · exact exists_207 ht
  · exact exists_208 ht
  · exact exists_209 ht
  · exact exists_210 ht
  · exact exists_211 ht
  · exact exists_212 ht
  · exact exists_213 ht
  · exact exists_214 ht
  · exact exists_215 ht
  · exact exists_216 ht
  · exact exists_217 ht
  · exact exists_218 ht
  · exact exists_219 ht
  · exact exists_220 ht
  · exact exists_221 ht
  · exact exists_222 ht
  · exact exists_223 ht
  · exact exists_224 ht
private theorem exists_block_225_244 (t : ℕ) (hlo : 225 ≤ t) (hhi : t ≤ 244) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_225 ht
  · exact exists_226 ht
  · exact exists_227 ht
  · exact exists_228 ht
  · exact exists_229 ht
  · exact exists_230 ht
  · exact exists_231 ht
  · exact exists_232 ht
  · exact exists_233 ht
  · exact exists_234 ht
  · exact exists_235 ht
  · exact exists_236 ht
  · exact exists_237 ht
  · exact exists_238 ht
  · exact exists_239 ht
  · exact exists_240 ht
  · exact exists_241 ht
  · exact exists_242 ht
  · exact exists_243 ht
  · exact exists_244 ht
private theorem exists_block_245_264 (t : ℕ) (hlo : 245 ≤ t) (hhi : t ≤ 264) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_245 ht
  · exact exists_246 ht
  · exact exists_247 ht
  · exact exists_248 ht
  · exact exists_249 ht
  · exact exists_250 ht
  · exact exists_251 ht
  · exact exists_252 ht
  · exact exists_253 ht
  · exact exists_254 ht
  · exact exists_255 ht
  · exact exists_256 ht
  · exact exists_257 ht
  · exact exists_258 ht
  · exact exists_259 ht
  · exact exists_260 ht
  · exact exists_261 ht
  · exact exists_262 ht
  · exact exists_263 ht
  · exact exists_264 ht
private theorem exists_block_265_284 (t : ℕ) (hlo : 265 ≤ t) (hhi : t ≤ 284) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_265 ht
  · exact exists_266 ht
  · exact exists_267 ht
  · exact exists_268 ht
  · exact exists_269 ht
  · exact exists_270 ht
  · exact exists_271 ht
  · exact exists_272 ht
  · exact exists_273 ht
  · exact exists_274 ht
  · exact exists_275 ht
  · exact exists_276 ht
  · exact exists_277 ht
  · exact exists_278 ht
  · exact exists_279 ht
  · exact exists_280 ht
  · exact exists_281 ht
  · exact exists_282 ht
  · exact exists_283 ht
  · exact exists_284 ht
private theorem exists_block_285_304 (t : ℕ) (hlo : 285 ≤ t) (hhi : t ≤ 304) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_285 ht
  · exact exists_286 ht
  · exact exists_287 ht
  · exact exists_288 ht
  · exact exists_289 ht
  · exact exists_290 ht
  · exact exists_291 ht
  · exact exists_292 ht
  · exact exists_293 ht
  · exact exists_294 ht
  · exact exists_295 ht
  · exact exists_296 ht
  · exact exists_297 ht
  · exact exists_298 ht
  · exact exists_299 ht
  · exact exists_300 ht
  · exact exists_301 ht
  · exact exists_302 ht
  · exact exists_303 ht
  · exact exists_304 ht
private theorem exists_block_305_324 (t : ℕ) (hlo : 305 ≤ t) (hhi : t ≤ 324) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_305 ht
  · exact exists_306 ht
  · exact exists_307 ht
  · exact exists_308 ht
  · exact exists_309 ht
  · exact exists_310 ht
  · exact exists_311 ht
  · exact exists_312 ht
  · exact exists_313 ht
  · exact exists_314 ht
  · exact exists_315 ht
  · exact exists_316 ht
  · exact exists_317 ht
  · exact exists_318 ht
  · exact exists_319 ht
  · exact exists_320 ht
  · exact exists_321 ht
  · exact exists_322 ht
  · exact exists_323 ht
  · exact exists_324 ht
private theorem exists_block_325_344 (t : ℕ) (hlo : 325 ≤ t) (hhi : t ≤ 344) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_325 ht
  · exact exists_326 ht
  · exact exists_327 ht
  · exact exists_328 ht
  · exact exists_329 ht
  · exact exists_330 ht
  · exact exists_331 ht
  · exact exists_332 ht
  · exact exists_333 ht
  · exact exists_334 ht
  · exact exists_335 ht
  · exact exists_336 ht
  · exact exists_337 ht
  · exact exists_338 ht
  · exact exists_339 ht
  · exact exists_340 ht
  · exact exists_341 ht
  · exact exists_342 ht
  · exact exists_343 ht
  · exact exists_344 ht
private theorem exists_block_345_364 (t : ℕ) (hlo : 345 ≤ t) (hhi : t ≤ 364) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_345 ht
  · exact exists_346 ht
  · exact exists_347 ht
  · exact exists_348 ht
  · exact exists_349 ht
  · exact exists_350 ht
  · exact exists_351 ht
  · exact exists_352 ht
  · exact exists_353 ht
  · exact exists_354 ht
  · exact exists_355 ht
  · exact exists_356 ht
  · exact exists_357 ht
  · exact exists_358 ht
  · exact exists_359 ht
  · exact exists_360 ht
  · exact exists_361 ht
  · exact exists_362 ht
  · exact exists_363 ht
  · exact exists_364 ht
private theorem exists_block_365_384 (t : ℕ) (hlo : 365 ≤ t) (hhi : t ≤ 384) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_365 ht
  · exact exists_366 ht
  · exact exists_367 ht
  · exact exists_368 ht
  · exact exists_369 ht
  · exact exists_370 ht
  · exact exists_371 ht
  · exact exists_372 ht
  · exact exists_373 ht
  · exact exists_374 ht
  · exact exists_375 ht
  · exact exists_376 ht
  · exact exists_377 ht
  · exact exists_378 ht
  · exact exists_379 ht
  · exact exists_380 ht
  · exact exists_381 ht
  · exact exists_382 ht
  · exact exists_383 ht
  · exact exists_384 ht
private theorem exists_block_385_400 (t : ℕ) (hlo : 385 ≤ t) (hhi : t ≤ 400) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  interval_cases t
  · exact exists_385 ht
  · exact exists_386 ht
  · exact exists_387 ht
  · exact exists_388 ht
  · exact exists_389 ht
  · exact exists_390 ht
  · exact exists_391 ht
  · exact exists_392 ht
  · exact exists_393 ht
  · exact exists_394 ht
  · exact exists_395 ht
  · exact exists_396 ht
  · exact exists_397 ht
  · exact exists_398 ht
  · exact exists_399 ht
  · exact exists_400 ht

private theorem exists_of_range (t : ℕ) (hlo : 5 ≤ t) (hN : t ≤ 400) (ht : Nat.Prime t) :
    ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e := by
  rcases Nat.lt_or_ge t 25 with h25 | h25
  · exact exists_block_5_24 t hlo (Nat.lt_succ_iff.mp h25) ht
  rcases Nat.lt_or_ge t 45 with h45 | h45
  · exact exists_block_25_44 t h25 (Nat.lt_succ_iff.mp h45) ht
  rcases Nat.lt_or_ge t 65 with h65 | h65
  · exact exists_block_45_64 t h45 (Nat.lt_succ_iff.mp h65) ht
  rcases Nat.lt_or_ge t 85 with h85 | h85
  · exact exists_block_65_84 t h65 (Nat.lt_succ_iff.mp h85) ht
  rcases Nat.lt_or_ge t 105 with h105 | h105
  · exact exists_block_85_104 t h85 (Nat.lt_succ_iff.mp h105) ht
  rcases Nat.lt_or_ge t 125 with h125 | h125
  · exact exists_block_105_124 t h105 (Nat.lt_succ_iff.mp h125) ht
  rcases Nat.lt_or_ge t 145 with h145 | h145
  · exact exists_block_125_144 t h125 (Nat.lt_succ_iff.mp h145) ht
  rcases Nat.lt_or_ge t 165 with h165 | h165
  · exact exists_block_145_164 t h145 (Nat.lt_succ_iff.mp h165) ht
  rcases Nat.lt_or_ge t 185 with h185 | h185
  · exact exists_block_165_184 t h165 (Nat.lt_succ_iff.mp h185) ht
  rcases Nat.lt_or_ge t 205 with h205 | h205
  · exact exists_block_185_204 t h185 (Nat.lt_succ_iff.mp h205) ht
  rcases Nat.lt_or_ge t 225 with h225 | h225
  · exact exists_block_205_224 t h205 (Nat.lt_succ_iff.mp h225) ht
  rcases Nat.lt_or_ge t 245 with h245 | h245
  · exact exists_block_225_244 t h225 (Nat.lt_succ_iff.mp h245) ht
  rcases Nat.lt_or_ge t 265 with h265 | h265
  · exact exists_block_245_264 t h245 (Nat.lt_succ_iff.mp h265) ht
  rcases Nat.lt_or_ge t 285 with h285 | h285
  · exact exists_block_265_284 t h265 (Nat.lt_succ_iff.mp h285) ht
  rcases Nat.lt_or_ge t 305 with h305 | h305
  · exact exists_block_285_304 t h285 (Nat.lt_succ_iff.mp h305) ht
  rcases Nat.lt_or_ge t 325 with h325 | h325
  · exact exists_block_305_324 t h305 (Nat.lt_succ_iff.mp h325) ht
  rcases Nat.lt_or_ge t 345 with h345 | h345
  · exact exists_block_325_344 t h325 (Nat.lt_succ_iff.mp h345) ht
  rcases Nat.lt_or_ge t 365 with h365 | h365
  · exact exists_block_345_364 t h345 (Nat.lt_succ_iff.mp h365) ht
  rcases Nat.lt_or_ge t 385 with h385 | h385
  · exact exists_block_365_384 t h365 (Nat.lt_succ_iff.mp h385) ht
  exact exists_block_385_400 t h385 hN ht

def H1 : Prop :=
  ∀ t : ℕ, t.Prime → 3 < t → t ≤ 400 → ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e

def H2 : Prop :=
  ∀ t : ℕ, t.Prime → 400 < t → ∃ p d r e : ℕ, p.Prime ∧ Odd p ∧ 0 < d ∧ d < p ∧ t = p + d ∧ r.Prime ∧ Odd r ∧ 0 < e ∧ p * d + 1 = r ^ e

theorem H1_holds : H1 := by
  intro t ht hlo hhi
  have h5 : 5 ≤ t := by by_contra h; interval_cases t <;> norm_num at ht
  exact exists_of_range t h5 hhi ht

theorem main : H1 → H2 → OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1.H1 := by
  intro h1 h2 t ht hlo
  rcases Nat.lt_or_ge 400 t with h | h
  · exact h2 t ht h
  · exact h1 t ht hlo h

end OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H1_R1
