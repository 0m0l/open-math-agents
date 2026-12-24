import OMAReductions.R_oeis_a352259_R1_H3_R1
import Mathlib

/-
  For 40960 ≤ n ≤ 41110, n has a representation with w ≤ 3, contradicting the hypothesis of H3 of oeis-a352259.R1.H3.R1.
  The leftover is the same statement for n > 41110.
-/

namespace OMA.R_oeis_a352259_R1_H3_R1_H3_R1

private theorem exists_40960 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40960)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40960 :=
  absurd ⟨0, 10, 12, 98, by decide, by decide⟩ hs
private theorem exists_40961 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40961)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40961 :=
  absurd ⟨0, 3, 46, 90, by decide, by decide⟩ hs
private theorem exists_40962 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40962)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40962 :=
  absurd ⟨0, 0, 141, 20, by decide, by decide⟩ hs
private theorem exists_40963 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40963)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40963 :=
  absurd ⟨0, 4, 136, 7, by decide, by decide⟩ hs
private theorem exists_40964 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40964)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40964 :=
  absurd ⟨0, 3, 32, 99, by decide, by decide⟩ hs
private theorem exists_40965 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40965)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40965 :=
  absurd ⟨0, 31, 13, 66, by decide, by decide⟩ hs
private theorem exists_40966 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40966)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40966 :=
  absurd ⟨0, 2, 63, 86, by decide, by decide⟩ hs
private theorem exists_40967 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40967)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40967 :=
  absurd ⟨0, 3, 43, 92, by decide, by decide⟩ hs
private theorem exists_40968 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40968)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40968 :=
  absurd ⟨0, 96, 126, 0, by decide, by decide⟩ hs
private theorem exists_40969 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40969)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40969 :=
  absurd ⟨0, 4, 23, 101, by decide, by decide⟩ hs
private theorem exists_40970 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40970)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40970 :=
  absurd ⟨0, 35, 14, 59, by decide, by decide⟩ hs
private theorem exists_40971 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40971)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40971 :=
  absurd ⟨0, 0, 72, 101, by decide, by decide⟩ hs
private theorem exists_40972 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40972)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40972 :=
  absurd ⟨0, 2, 66, 84, by decide, by decide⟩ hs
private theorem exists_40973 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40973)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40973 :=
  absurd ⟨0, 0, 143, 5, by decide, by decide⟩ hs
private theorem exists_40974 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40974)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40974 :=
  absurd ⟨0, 11, 50, 51, by decide, by decide⟩ hs
private theorem exists_40975 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40975)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40975 :=
  absurd ⟨0, 5, 1, 116, by decide, by decide⟩ hs
private theorem exists_40976 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40976)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40976 :=
  absurd ⟨0, 2, 130, 22, by decide, by decide⟩ hs
private theorem exists_40977 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40977)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40977 :=
  absurd ⟨0, 1, 14, 114, by decide, by decide⟩ hs
private theorem exists_40978 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40978)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40978 :=
  absurd ⟨0, 4, 135, 8, by decide, by decide⟩ hs
private theorem exists_40979 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40979)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40979 :=
  absurd ⟨0, 3, 49, 88, by decide, by decide⟩ hs
private theorem exists_40980 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40980)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40980 :=
  absurd ⟨0, 0, 78, 98, by decide, by decide⟩ hs
private theorem exists_40981 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40981)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40981 :=
  absurd ⟨0, 17, 36, 50, by decide, by decide⟩ hs
private theorem exists_40982 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40982)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40982 :=
  absurd ⟨0, 2, 121, 34, by decide, by decide⟩ hs
private theorem exists_40983 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40983)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40983 :=
  absurd ⟨0, 10, 35, 69, by decide, by decide⟩ hs
private theorem exists_40984 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40984)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40984 :=
  absurd ⟨0, 4, 30, 96, by decide, by decide⟩ hs
private theorem exists_40985 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40985)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40985 :=
  absurd ⟨0, 5, 64, 64, by decide, by decide⟩ hs
private theorem exists_40986 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40986)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40986 :=
  absurd ⟨0, 135, 18, 9, by decide, by decide⟩ hs
private theorem exists_40987 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40987)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40987 :=
  absurd ⟨0, 8, 30, 81, by decide, by decide⟩ hs
private theorem exists_40988 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40988)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40988 :=
  absurd ⟨0, 5, 112, 25, by decide, by decide⟩ hs
private theorem exists_40989 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40989)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40989 :=
  absurd ⟨0, 1, 25, 111, by decide, by decide⟩ hs
private theorem exists_40990 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40990)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40990 :=
  absurd ⟨0, 1, 18, 113, by decide, by decide⟩ hs
private theorem exists_40991 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40991)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40991 :=
  absurd ⟨0, 3, 59, 81, by decide, by decide⟩ hs
private theorem exists_40992 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40992)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40992 :=
  absurd ⟨0, 2, 140, 6, by decide, by decide⟩ hs
private theorem exists_40993 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40993)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40993 :=
  absurd ⟨0, 25, 0, 116, by decide, by decide⟩ hs
private theorem exists_40994 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40994)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40994 :=
  absurd ⟨0, 0, 41, 112, by decide, by decide⟩ hs
private theorem exists_40995 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40995)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40995 :=
  absurd ⟨0, 4, 134, 9, by decide, by decide⟩ hs
private theorem exists_40996 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40996)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40996 :=
  absurd ⟨0, 2, 60, 88, by decide, by decide⟩ hs
private theorem exists_40997 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40997)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40997 :=
  absurd ⟨0, 0, 119, 65, by decide, by decide⟩ hs
private theorem exists_40998 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40998)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40998 :=
  absurd ⟨0, 6, 39, 80, by decide, by decide⟩ hs
private theorem exists_40999 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40999)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 40999 :=
  absurd ⟨0, 1, 5, 116, by decide, by decide⟩ hs
private theorem exists_41000 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41000)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41000 :=
  absurd ⟨0, 21, 68, 21, by decide, by decide⟩ hs
private theorem exists_41001 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41001)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41001 :=
  absurd ⟨0, 23, 58, 24, by decide, by decide⟩ hs
private theorem exists_41002 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41002)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41002 :=
  absurd ⟨0, 7, 94, 31, by decide, by decide⟩ hs
private theorem exists_41003 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41003)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41003 :=
  absurd ⟨0, 0, 130, 49, by decide, by decide⟩ hs
private theorem exists_41004 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41004)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41004 :=
  absurd ⟨0, 13, 88, 21, by decide, by decide⟩ hs
private theorem exists_41005 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41005)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41005 :=
  absurd ⟨0, 11, 19, 86, by decide, by decide⟩ hs
private theorem exists_41006 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41006)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41006 :=
  absurd ⟨0, 0, 97, 86, by decide, by decide⟩ hs
private theorem exists_41007 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41007)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41007 :=
  absurd ⟨0, 3, 15, 109, by decide, by decide⟩ hs
private theorem exists_41008 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41008)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41008 :=
  absurd ⟨0, 14, 136, 2, by decide, by decide⟩ hs
private theorem exists_41009 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41009)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41009 :=
  absurd ⟨0, 9, 28, 80, by decide, by decide⟩ hs
private theorem exists_41010 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41010)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41010 :=
  absurd ⟨0, 20, 17, 72, by decide, by decide⟩ hs
private theorem exists_41011 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41011)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41011 :=
  absurd ⟨0, 2, 45, 97, by decide, by decide⟩ hs
private theorem exists_41012 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41012)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41012 :=
  absurd ⟨0, 0, 70, 102, by decide, by decide⟩ hs
private theorem exists_41013 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41013)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41013 :=
  absurd ⟨0, 0, 45, 111, by decide, by decide⟩ hs
private theorem exists_41014 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41014)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41014 :=
  absurd ⟨0, 1, 42, 105, by decide, by decide⟩ hs
private theorem exists_41015 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41015)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41015 :=
  absurd ⟨0, 10, 28, 77, by decide, by decide⟩ hs
private theorem exists_41016 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41016)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41016 :=
  absurd ⟨0, 0, 18, 116, by decide, by decide⟩ hs
private theorem exists_41017 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41017)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41017 :=
  absurd ⟨0, 5, 30, 92, by decide, by decide⟩ hs
private theorem exists_41018 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41018)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41018 :=
  absurd ⟨0, 15, 50, 41, by decide, by decide⟩ hs
private theorem exists_41019 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41019)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41019 :=
  absurd ⟨0, 1, 85, 81, by decide, by decide⟩ hs
private theorem exists_41020 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41020)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41020 :=
  absurd ⟨0, 4, 16, 106, by decide, by decide⟩ hs
private theorem exists_41021 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41021)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41021 :=
  absurd ⟨0, 3, 52, 86, by decide, by decide⟩ hs
private theorem exists_41022 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41022)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41022 :=
  absurd ⟨0, 2, 23, 108, by decide, by decide⟩ hs
private theorem exists_41023 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41023)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41023 :=
  absurd ⟨0, 19, 31, 52, by decide, by decide⟩ hs
private theorem exists_41024 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41024)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41024 :=
  absurd ⟨0, 6, 28, 90, by decide, by decide⟩ hs
private theorem exists_41025 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41025)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41025 :=
  absurd ⟨0, 5, 47, 78, by decide, by decide⟩ hs
private theorem exists_41026 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41026)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41026 :=
  absurd ⟨0, 1, 10, 115, by decide, by decide⟩ hs
private theorem exists_41027 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41027)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41027 :=
  absurd ⟨0, 0, 26, 115, by decide, by decide⟩ hs
private theorem exists_41028 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41028)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41028 :=
  absurd ⟨0, 5, 80, 51, by decide, by decide⟩ hs
private theorem exists_41029 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41029)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41029 :=
  absurd ⟨0, 5, 96, 38, by decide, by decide⟩ hs
private theorem exists_41030 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41030)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41030 :=
  absurd ⟨0, 5, 122, 17, by decide, by decide⟩ hs
private theorem exists_41031 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41031)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41031 :=
  absurd ⟨0, 2, 16, 111, by decide, by decide⟩ hs
private theorem exists_41032 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41032)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41032 :=
  absurd ⟨0, 8, 10, 104, by decide, by decide⟩ hs
private theorem exists_41033 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41033)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41033 :=
  absurd ⟨0, 1, 130, 32, by decide, by decide⟩ hs
private theorem exists_41034 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41034)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41034 :=
  absurd ⟨0, 17, 2, 111, by decide, by decide⟩ hs
private theorem exists_41035 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41035)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41035 :=
  absurd ⟨0, 4, 78, 59, by decide, by decide⟩ hs
private theorem exists_41036 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41036)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41036 :=
  absurd ⟨0, 0, 32, 114, by decide, by decide⟩ hs
private theorem exists_41037 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41037)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41037 :=
  absurd ⟨0, 1, 89, 78, by decide, by decide⟩ hs
private theorem exists_41038 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41038)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41038 :=
  absurd ⟨0, 16, 31, 58, by decide, by decide⟩ hs
private theorem exists_41039 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41039)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41039 :=
  absurd ⟨0, 2, 11, 113, by decide, by decide⟩ hs
private theorem exists_41040 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41040)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41040 :=
  absurd ⟨0, 15, 132, 3, by decide, by decide⟩ hs
private theorem exists_41041 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41041)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41041 :=
  absurd ⟨0, 4, 45, 85, by decide, by decide⟩ hs
private theorem exists_41042 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41042)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41042 :=
  absurd ⟨0, 0, 55, 108, by decide, by decide⟩ hs
private theorem exists_41043 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41043)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41043 :=
  absurd ⟨0, 0, 90, 91, by decide, by decide⟩ hs
private theorem exists_41044 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41044)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41044 :=
  absurd ⟨0, 5, 24, 97, by decide, by decide⟩ hs
private theorem exists_41045 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41045)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41045 :=
  absurd ⟨0, 0, 37, 113, by decide, by decide⟩ hs
private theorem exists_41046 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41046)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41046 :=
  absurd ⟨0, 5, 58, 69, by decide, by decide⟩ hs
private theorem exists_41047 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41047)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41047 :=
  absurd ⟨0, 2, 76, 77, by decide, by decide⟩ hs
private theorem exists_41048 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41048)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41048 :=
  absurd ⟨0, 9, 76, 37, by decide, by decide⟩ hs
private theorem exists_41049 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41049)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41049 :=
  absurd ⟨0, 7, 79, 42, by decide, by decide⟩ hs
private theorem exists_41050 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41050)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41050 :=
  absurd ⟨1, 15, 132, 3, by decide, by decide⟩ hs
private theorem exists_41051 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41051)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41051 :=
  absurd ⟨0, 0, 52, 109, by decide, by decide⟩ hs
private theorem exists_41052 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41052)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41052 :=
  absurd ⟨0, 7, 16, 99, by decide, by decide⟩ hs
private theorem exists_41053 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41053)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41053 :=
  absurd ⟨0, 11, 135, 3, by decide, by decide⟩ hs
private theorem exists_41054 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41054)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41054 :=
  absurd ⟨0, 2, 85, 70, by decide, by decide⟩ hs
private theorem exists_41055 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41055)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41055 :=
  absurd ⟨0, 10, 47, 57, by decide, by decide⟩ hs
private theorem exists_41056 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41056)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41056 :=
  absurd ⟨0, 5, 132, 9, by decide, by decide⟩ hs
private theorem exists_41057 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41057)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41057 :=
  absurd ⟨0, 1, 94, 74, by decide, by decide⟩ hs
private theorem exists_41058 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41058)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41058 :=
  absurd ⟨0, 0, 123, 60, by decide, by decide⟩ hs
private theorem exists_41059 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41059)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41059 :=
  absurd ⟨0, 1, 105, 64, by decide, by decide⟩ hs
private theorem exists_41060 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41060)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41060 :=
  absurd ⟨0, 9, 88, 29, by decide, by decide⟩ hs
private theorem exists_41061 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41061)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41061 :=
  absurd ⟨0, 0, 93, 89, by decide, by decide⟩ hs
private theorem exists_41062 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41062)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41062 :=
  absurd ⟨0, 2, 57, 90, by decide, by decide⟩ hs
private theorem exists_41063 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41063)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41063 :=
  absurd ⟨0, 5, 137, 5, by decide, by decide⟩ hs
private theorem exists_41064 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41064)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41064 :=
  absurd ⟨0, 20, 94, 12, by decide, by decide⟩ hs
private theorem exists_41065 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41065)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41065 :=
  absurd ⟨0, 1, 22, 112, by decide, by decide⟩ hs
private theorem exists_41066 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41066)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41066 :=
  absurd ⟨0, 5, 142, 1, by decide, by decide⟩ hs
private theorem exists_41067 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41067)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41067 :=
  absurd ⟨0, 0, 0, 117, by decide, by decide⟩ hs
private theorem exists_41068 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41068)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41068 :=
  absurd ⟨0, 1, 0, 117, by decide, by decide⟩ hs
private theorem exists_41069 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41069)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41069 :=
  absurd ⟨0, 0, 1, 117, by decide, by decide⟩ hs
private theorem exists_41070 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41070)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41070 :=
  absurd ⟨0, 0, 111, 74, by decide, by decide⟩ hs
private theorem exists_41071 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41071)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41071 :=
  absurd ⟨0, 2, 0, 117, by decide, by decide⟩ hs
private theorem exists_41072 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41072)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41072 :=
  absurd ⟨0, 2, 80, 74, by decide, by decide⟩ hs
private theorem exists_41073 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41073)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41073 :=
  absurd ⟨0, 4, 115, 27, by decide, by decide⟩ hs
private theorem exists_41074 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41074)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41074 :=
  absurd ⟨0, 4, 105, 36, by decide, by decide⟩ hs
private theorem exists_41075 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41075)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41075 :=
  absurd ⟨0, 0, 2, 117, by decide, by decide⟩ hs
private theorem exists_41076 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41076)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41076 :=
  absurd ⟨0, 3, 0, 117, by decide, by decide⟩ hs
private theorem exists_41077 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41077)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41077 :=
  absurd ⟨0, 5, 85, 47, by decide, by decide⟩ hs
private theorem exists_41078 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41078)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41078 :=
  absurd ⟨0, 6, 5, 112, by decide, by decide⟩ hs
private theorem exists_41079 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41079)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41079 :=
  absurd ⟨0, 3, 111, 37, by decide, by decide⟩ hs
private theorem exists_41080 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41080)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41080 :=
  absurd ⟨0, 1, 108, 61, by decide, by decide⟩ hs
private theorem exists_41081 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41081)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41081 :=
  absurd ⟨0, 3, 2, 116, by decide, by decide⟩ hs
private theorem exists_41082 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41082)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41082 :=
  absurd ⟨0, 67, 94, 3, by decide, by decide⟩ hs
private theorem exists_41083 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41083)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41083 :=
  absurd ⟨0, 1, 75, 88, by decide, by decide⟩ hs
private theorem exists_41084 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41084)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41084 :=
  absurd ⟨0, 3, 80, 65, by decide, by decide⟩ hs
private theorem exists_41085 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41085)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41085 :=
  absurd ⟨0, 0, 3, 117, by decide, by decide⟩ hs
private theorem exists_41086 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41086)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41086 :=
  absurd ⟨0, 2, 3, 116, by decide, by decide⟩ hs
private theorem exists_41087 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41087)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41087 :=
  absurd ⟨0, 1, 47, 103, by decide, by decide⟩ hs
private theorem exists_41088 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41088)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41088 :=
  absurd ⟨0, 0, 120, 64, by decide, by decide⟩ hs
private theorem exists_41089 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41089)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41089 :=
  absurd ⟨0, 4, 3, 115, by decide, by decide⟩ hs
private theorem exists_41090 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41090)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41090 :=
  absurd ⟨0, 0, 19, 116, by decide, by decide⟩ hs
private theorem exists_41091 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41091)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41091 :=
  absurd ⟨0, 2, 106, 51, by decide, by decide⟩ hs
private theorem exists_41092 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41092)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41092 :=
  absurd ⟨0, 2, 72, 80, by decide, by decide⟩ hs
private theorem exists_41093 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41093)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41093 :=
  absurd ⟨0, 9, 59, 50, by decide, by decide⟩ hs
private theorem exists_41094 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41094)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41094 :=
  absurd ⟨0, 2, 47, 96, by decide, by decide⟩ hs
private theorem exists_41095 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41095)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41095 :=
  absurd ⟨0, 1, 81, 84, by decide, by decide⟩ hs
private theorem exists_41096 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41096)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41096 :=
  absurd ⟨0, 0, 82, 96, by decide, by decide⟩ hs
private theorem exists_41097 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41097)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41097 :=
  absurd ⟨0, 3, 24, 104, by decide, by decide⟩ hs
private theorem exists_41098 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41098)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41098 :=
  absurd ⟨0, 79, 66, 5, by decide, by decide⟩ hs
private theorem exists_41099 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41099)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41099 :=
  absurd ⟨0, 0, 4, 117, by decide, by decide⟩ hs
private theorem exists_41100 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41100)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41100 :=
  absurd ⟨0, 130, 110, 0, by decide, by decide⟩ hs
private theorem exists_41101 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41101)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41101 :=
  absurd ⟨0, 5, 52, 74, by decide, by decide⟩ hs
private theorem exists_41102 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41102)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41102 :=
  absurd ⟨0, 0, 49, 110, by decide, by decide⟩ hs
private theorem exists_41103 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41103)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41103 :=
  absurd ⟨0, 1, 109, 60, by decide, by decide⟩ hs
private theorem exists_41104 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41104)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41104 :=
  absurd ⟨0, 1, 140, 11, by decide, by decide⟩ hs
private theorem exists_41105 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41105)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41105 :=
  absurd ⟨0, 4, 53, 79, by decide, by decide⟩ hs
private theorem exists_41106 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41106)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41106 :=
  absurd ⟨0, 12, 9, 100, by decide, by decide⟩ hs
private theorem exists_41107 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41107)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41107 :=
  absurd ⟨0, 2, 21, 109, by decide, by decide⟩ hs
private theorem exists_41108 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41108)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41108 :=
  absurd ⟨0, 20, 2, 110, by decide, by decide⟩ hs
private theorem exists_41109 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41109)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41109 :=
  absurd ⟨0, 88, 79, 3, by decide, by decide⟩ hs
private theorem exists_41110 (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41110)) : ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = 41110 :=
  absurd ⟨0, 1, 102, 67, by decide, by decide⟩ hs
private theorem exists_block_40960_40979 (n : ℕ) (hlo : 40960 ≤ n) (hhi : n ≤ 40979) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_40960 hs
  · exact exists_40961 hs
  · exact exists_40962 hs
  · exact exists_40963 hs
  · exact exists_40964 hs
  · exact exists_40965 hs
  · exact exists_40966 hs
  · exact exists_40967 hs
  · exact exists_40968 hs
  · exact exists_40969 hs
  · exact exists_40970 hs
  · exact exists_40971 hs
  · exact exists_40972 hs
  · exact exists_40973 hs
  · exact exists_40974 hs
  · exact exists_40975 hs
  · exact exists_40976 hs
  · exact exists_40977 hs
  · exact exists_40978 hs
  · exact exists_40979 hs
private theorem exists_block_40980_40999 (n : ℕ) (hlo : 40980 ≤ n) (hhi : n ≤ 40999) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_40980 hs
  · exact exists_40981 hs
  · exact exists_40982 hs
  · exact exists_40983 hs
  · exact exists_40984 hs
  · exact exists_40985 hs
  · exact exists_40986 hs
  · exact exists_40987 hs
  · exact exists_40988 hs
  · exact exists_40989 hs
  · exact exists_40990 hs
  · exact exists_40991 hs
  · exact exists_40992 hs
  · exact exists_40993 hs
  · exact exists_40994 hs
  · exact exists_40995 hs
  · exact exists_40996 hs
  · exact exists_40997 hs
  · exact exists_40998 hs
  · exact exists_40999 hs
private theorem exists_block_41000_41019 (n : ℕ) (hlo : 41000 ≤ n) (hhi : n ≤ 41019) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_41000 hs
  · exact exists_41001 hs
  · exact exists_41002 hs
  · exact exists_41003 hs
  · exact exists_41004 hs
  · exact exists_41005 hs
  · exact exists_41006 hs
  · exact exists_41007 hs
  · exact exists_41008 hs
  · exact exists_41009 hs
  · exact exists_41010 hs
  · exact exists_41011 hs
  · exact exists_41012 hs
  · exact exists_41013 hs
  · exact exists_41014 hs
  · exact exists_41015 hs
  · exact exists_41016 hs
  · exact exists_41017 hs
  · exact exists_41018 hs
  · exact exists_41019 hs
private theorem exists_block_41020_41039 (n : ℕ) (hlo : 41020 ≤ n) (hhi : n ≤ 41039) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_41020 hs
  · exact exists_41021 hs
  · exact exists_41022 hs
  · exact exists_41023 hs
  · exact exists_41024 hs
  · exact exists_41025 hs
  · exact exists_41026 hs
  · exact exists_41027 hs
  · exact exists_41028 hs
  · exact exists_41029 hs
  · exact exists_41030 hs
  · exact exists_41031 hs
  · exact exists_41032 hs
  · exact exists_41033 hs
  · exact exists_41034 hs
  · exact exists_41035 hs
  · exact exists_41036 hs
  · exact exists_41037 hs
  · exact exists_41038 hs
  · exact exists_41039 hs
private theorem exists_block_41040_41059 (n : ℕ) (hlo : 41040 ≤ n) (hhi : n ≤ 41059) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_41040 hs
  · exact exists_41041 hs
  · exact exists_41042 hs
  · exact exists_41043 hs
  · exact exists_41044 hs
  · exact exists_41045 hs
  · exact exists_41046 hs
  · exact exists_41047 hs
  · exact exists_41048 hs
  · exact exists_41049 hs
  · exact exists_41050 hs
  · exact exists_41051 hs
  · exact exists_41052 hs
  · exact exists_41053 hs
  · exact exists_41054 hs
  · exact exists_41055 hs
  · exact exists_41056 hs
  · exact exists_41057 hs
  · exact exists_41058 hs
  · exact exists_41059 hs
private theorem exists_block_41060_41079 (n : ℕ) (hlo : 41060 ≤ n) (hhi : n ≤ 41079) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_41060 hs
  · exact exists_41061 hs
  · exact exists_41062 hs
  · exact exists_41063 hs
  · exact exists_41064 hs
  · exact exists_41065 hs
  · exact exists_41066 hs
  · exact exists_41067 hs
  · exact exists_41068 hs
  · exact exists_41069 hs
  · exact exists_41070 hs
  · exact exists_41071 hs
  · exact exists_41072 hs
  · exact exists_41073 hs
  · exact exists_41074 hs
  · exact exists_41075 hs
  · exact exists_41076 hs
  · exact exists_41077 hs
  · exact exists_41078 hs
  · exact exists_41079 hs
private theorem exists_block_41080_41099 (n : ℕ) (hlo : 41080 ≤ n) (hhi : n ≤ 41099) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_41080 hs
  · exact exists_41081 hs
  · exact exists_41082 hs
  · exact exists_41083 hs
  · exact exists_41084 hs
  · exact exists_41085 hs
  · exact exists_41086 hs
  · exact exists_41087 hs
  · exact exists_41088 hs
  · exact exists_41089 hs
  · exact exists_41090 hs
  · exact exists_41091 hs
  · exact exists_41092 hs
  · exact exists_41093 hs
  · exact exists_41094 hs
  · exact exists_41095 hs
  · exact exists_41096 hs
  · exact exists_41097 hs
  · exact exists_41098 hs
  · exact exists_41099 hs
private theorem exists_block_41100_41110 (n : ℕ) (hlo : 41100 ≤ n) (hhi : n ≤ 41110) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  interval_cases n
  · exact exists_41100 hs
  · exact exists_41101 hs
  · exact exists_41102 hs
  · exact exists_41103 hs
  · exact exists_41104 hs
  · exact exists_41105 hs
  · exact exists_41106 hs
  · exact exists_41107 hs
  · exact exists_41108 hs
  · exact exists_41109 hs
  · exact exists_41110 hs

private theorem exists_of_range (n : ℕ) (hlo : 40960 ≤ n) (hN : n ≤ 41110) (hs : ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n)) :
    ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n := by
  rcases Nat.lt_or_ge n 40980 with h40980 | h40980
  · exact exists_block_40960_40979 n hlo (Nat.lt_succ_iff.mp h40980) hs
  rcases Nat.lt_or_ge n 41000 with h41000 | h41000
  · exact exists_block_40980_40999 n h40980 (Nat.lt_succ_iff.mp h41000) hs
  rcases Nat.lt_or_ge n 41020 with h41020 | h41020
  · exact exists_block_41000_41019 n h41000 (Nat.lt_succ_iff.mp h41020) hs
  rcases Nat.lt_or_ge n 41040 with h41040 | h41040
  · exact exists_block_41020_41039 n h41020 (Nat.lt_succ_iff.mp h41040) hs
  rcases Nat.lt_or_ge n 41060 with h41060 | h41060
  · exact exists_block_41040_41059 n h41040 (Nat.lt_succ_iff.mp h41060) hs
  rcases Nat.lt_or_ge n 41080 with h41080 | h41080
  · exact exists_block_41060_41079 n h41060 (Nat.lt_succ_iff.mp h41080) hs
  rcases Nat.lt_or_ge n 41100 with h41100 | h41100
  · exact exists_block_41080_41099 n h41080 (Nat.lt_succ_iff.mp h41100) hs
  exact exists_block_41100_41110 n h41100 hN hs

def H1 : Prop :=
  ∀ n : ℕ, 40960 ≤ n → n ≤ 41110 → ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n) → ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n

def H2 : Prop :=
  ∀ n : ℕ, 41110 < n → ¬ (∃ w x y z : ℕ, w ≤ 3 ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n) → ∃ w x y z : ℕ, 3 < w ∧ 10 * w ^ 6 + x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + x * y * z = n

theorem H1_holds : H1 := by
  intro n hlo hN hs
  exact exists_of_range n hlo hN hs

theorem main : H1 → H2 → OMA.R_oeis_a352259_R1_H3_R1.H3 := by
  intro h1 h2 n hlo hs
  rcases Nat.lt_or_ge 41110 n with h | h
  · exact h2 n h hs
  · exact h1 n hlo h hs

end OMA.R_oeis_a352259_R1_H3_R1_H3_R1
