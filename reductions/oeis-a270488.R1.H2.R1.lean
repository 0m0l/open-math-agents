import OMAReductions.R_oeis_a270488_R1
import Mathlib

/-
  Every n with 10000 < n ≤ 10150 satisfies the leftover claim H2 of oeis-a270488.R1, by explicit witnesses.
  The leftover is every n > 10150.
-/

namespace OMA.R_oeis_a270488_R1_H2_R1

private theorem exists_10001 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10001 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10001 :=
  ⟨89, 45, 2, 17, 98, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10002 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10002 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10002 :=
  ⟨100, 1, 0, 100, 0, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10003 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10003 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10003 :=
  ⟨91, 41, 0, 99, 8, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10004 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10004 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10004 :=
  ⟨100, 1, 1, 76, 64, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10005 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10005 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10005 :=
  ⟨91, 41, 1, 63, 77, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10006 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10006 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10006 :=
  ⟨100, 2, 0, 62, 78, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10007 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10007 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10007 :=
  ⟨55, 83, 2, 85, 51, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10008 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10008 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10008 :=
  ⟨100, 2, 1, 62, 78, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10009 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10009 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10009 :=
  ⟨97, 24, 0, 27, 94, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10010 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10010 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10010 :=
  ⟨100, 0, 2, 88, 47, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10011 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10011 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10011 :=
  ⟨99, 14, 0, 71, 70, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10012 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10012 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10012 :=
  ⟨100, 3, 0, 70, 71, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10013 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10013 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10013 :=
  ⟨99, 14, 1, 71, 70, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10014 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10014 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10014 :=
  ⟨72, 69, 0, 52, 85, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10015 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10015 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10015 :=
  ⟨21, 97, 4, 73, 67, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10016 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10016 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10016 :=
  ⟨72, 69, 1, 52, 85, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10017 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10017 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10017 :=
  ⟨95, 31, 0, 69, 72, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10018 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10018 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10018 :=
  ⟨26, 96, 3, 54, 83, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10019 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10019 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10019 :=
  ⟨87, 49, 0, 33, 94, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10020 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10020 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10020 :=
  ⟨100, 4, 0, 30, 95, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10021 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10021 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10021 :=
  ⟨73, 68, 0, 11, 99, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10022 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10022 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10022 :=
  ⟨100, 4, 1, 30, 95, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10023 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10023 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10023 :=
  ⟨79, 61, 0, 73, 68, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10024 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10024 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10024 :=
  ⟨98, 20, 0, 92, 39, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10025 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10025 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10025 :=
  ⟨79, 61, 1, 99, 12, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10026 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10026 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10026 :=
  ⟨94, 34, 0, 84, 54, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10027 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10027 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10027 :=
  ⟨95, 31, 2, 69, 72, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10028 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10028 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10028 :=
  ⟨96, 28, 0, 94, 34, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10029 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10029 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10029 :=
  ⟨87, 49, 2, 33, 94, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10030 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10030 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10030 :=
  ⟨100, 5, 0, 82, 57, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10031 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10031 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10031 :=
  ⟨73, 68, 2, 11, 99, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10032 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10032 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10032 :=
  ⟨74, 67, 0, 100, 5, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10033 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10033 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10033 :=
  ⟨79, 61, 2, 91, 41, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10034 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10034 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10034 :=
  ⟨74, 67, 1, 98, 20, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10035 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10035 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10035 :=
  ⟨45, 89, 0, 23, 97, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10036 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10036 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10036 :=
  ⟨94, 34, 2, 84, 54, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10037 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10037 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10037 :=
  ⟨45, 89, 1, 23, 97, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10038 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10038 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10038 :=
  ⟨36, 93, 0, 96, 28, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10039 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10039 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10039 :=
  ⟨67, 74, 0, 43, 90, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10040 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10040 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10040 :=
  ⟨36, 93, 1, 100, 5, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10041 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10041 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10041 :=
  ⟨99, 15, 0, 61, 79, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10042 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10042 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10042 :=
  ⟨100, 6, 0, 74, 67, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10043 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10043 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10043 :=
  ⟨99, 15, 1, 61, 79, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10044 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10044 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10044 :=
  ⟨12, 99, 0, 100, 6, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10045 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10045 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10045 :=
  ⟨45, 89, 2, 23, 97, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10046 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10046 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10046 :=
  ⟨12, 99, 1, 82, 56, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10047 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10047 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10047 :=
  ⟨75, 66, 0, 95, 31, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10048 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10048 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10048 :=
  ⟨86, 51, 0, 36, 93, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10049 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10049 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10049 :=
  ⟨75, 66, 1, 67, 74, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10050 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10050 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10050 :=
  ⟨86, 51, 1, 100, 4, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10051 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10051 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10051 :=
  ⟨99, 15, 2, 61, 79, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10052 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10052 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10052 :=
  ⟨100, 6, 2, 98, 19, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10053 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10053 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10053 :=
  ⟨41, 91, 0, 79, 61, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10054 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10054 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10054 :=
  ⟨12, 99, 2, 98, 20, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10055 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10055 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10055 :=
  ⟨93, 37, 0, 57, 82, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10056 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10056 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10056 :=
  ⟨100, 7, 0, 66, 75, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10057 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10057 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10057 :=
  ⟨49, 87, 0, 93, 37, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10058 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10058 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10058 :=
  ⟨100, 7, 1, 66, 75, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10059 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10059 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10059 :=
  ⟨97, 25, 0, 49, 87, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10060 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10060 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10060 :=
  ⟨80, 60, 0, 100, 5, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10061 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10061 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10061 :=
  ⟨97, 25, 1, 93, 34, 6, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10062 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10062 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10062 :=
  ⟨80, 60, 1, 74, 67, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10063 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10063 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10063 :=
  ⟨19, 98, 0, 41, 91, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10064 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10064 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10064 :=
  ⟨98, 10, 7, 28, 94, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10065 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10065 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10065 :=
  ⟨19, 98, 1, 93, 37, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10066 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10066 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10066 :=
  ⟨98, 21, 0, 76, 65, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10067 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10067 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10067 :=
  ⟨49, 87, 2, 25, 96, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10068 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10068 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10068 :=
  ⟨98, 21, 1, 76, 65, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10069 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10069 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10069 :=
  ⟨13, 99, 0, 97, 25, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10070 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10070 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10070 :=
  ⟨80, 60, 2, 100, 1, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10071 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10071 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10071 :=
  ⟨13, 99, 1, 99, 15, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10072 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10072 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10072 :=
  ⟨100, 8, 0, 100, 6, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10073 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10073 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10073 :=
  ⟨99, 16, 0, 19, 98, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10074 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10074 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10074 :=
  ⟨100, 8, 1, 12, 99, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10075 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10075 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10075 :=
  ⟨99, 16, 1, 25, 94, 8, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10076 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10076 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10076 :=
  ⟨98, 21, 2, 76, 65, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10077 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10077 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10077 :=
  ⟨65, 76, 0, 39, 92, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10078 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10078 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10078 :=
  ⟨86, 51, 3, 64, 76, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10079 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10079 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10079 :=
  ⟨65, 76, 1, 39, 92, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10080 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10080 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10080 :=
  ⟨90, 44, 0, 60, 80, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10081 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10081 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10081 :=
  ⟨95, 32, 0, 83, 56, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10082 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10082 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10082 :=
  ⟨24, 97, 0, 90, 44, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10083 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10083 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10083 :=
  ⟨89, 46, 0, 51, 86, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10084 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10084 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10084 :=
  ⟨24, 97, 1, 42, 90, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10085 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10085 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10085 :=
  ⟨89, 46, 1, 51, 86, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10086 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10086 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10086 :=
  ⟨96, 29, 0, 34, 94, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10087 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10087 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10087 :=
  ⟨91, 42, 0, 85, 53, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10088 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10088 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10088 :=
  ⟨96, 29, 1, 34, 94, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10089 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10089 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10089 :=
  ⟨77, 64, 0, 91, 42, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10090 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10090 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10090 :=
  ⟨100, 9, 0, 90, 44, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10091 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10091 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10091 :=
  ⟨77, 64, 1, 95, 32, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10092 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10092 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10092 :=
  ⟨100, 9, 1, 24, 97, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10093 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10093 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10093 :=
  ⟨89, 46, 2, 51, 86, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10094 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10094 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10094 :=
  ⟨94, 34, 4, 84, 54, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10095 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10095 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10095 :=
  ⟨99, 8, 6, 69, 71, 6, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10096 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10096 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10096 :=
  ⟨94, 35, 0, 88, 48, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10097 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10097 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10097 :=
  ⟨91, 42, 2, 85, 53, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10098 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10098 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10098 :=
  ⟨94, 35, 1, 88, 48, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10099 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10099 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10099 :=
  ⟨77, 64, 2, 13, 99, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10100 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10100 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10100 :=
  ⟨100, 9, 2, 74, 67, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10101 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10101 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10101 :=
  ⟨81, 59, 0, 1, 100, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10102 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10102 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10102 :=
  ⟨64, 77, 0, 20, 98, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10103 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10103 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10103 :=
  ⟨81, 59, 1, 1, 100, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10104 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10104 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10104 :=
  ⟨92, 40, 0, 2, 100, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10105 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10105 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10105 :=
  ⟨63, 77, 5, 61, 78, 6, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10106 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10106 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10106 :=
  ⟨92, 40, 1, 2, 100, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10107 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10107 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10107 :=
  ⟨99, 17, 0, 65, 76, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10108 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10108 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10108 :=
  ⟨56, 83, 0, 66, 73, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10109 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10109 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10109 :=
  ⟨3, 100, 0, 99, 17, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10110 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10110 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10110 :=
  ⟨100, 10, 0, 98, 22, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10111 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10111 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10111 :=
  ⟨97, 26, 0, 37, 93, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10112 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10112 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10112 :=
  ⟨100, 10, 1, 98, 22, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10113 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10113 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10113 :=
  ⟨97, 26, 1, 37, 93, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10114 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10114 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10114 :=
  ⟨92, 40, 2, 2, 100, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10115 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10115 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10115 :=
  ⟨75, 66, 4, 39, 91, 6, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10116 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10116 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10116 :=
  ⟨78, 63, 0, 4, 100, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10117 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10117 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10117 :=
  ⟨99, 17, 2, 91, 42, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10118 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10118 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10118 :=
  ⟨78, 63, 1, 4, 100, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10119 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10119 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10119 :=
  ⟨87, 50, 0, 53, 85, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10120 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10120 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10120 :=
  ⟨100, 10, 2, 98, 22, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10121 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10121 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10121 :=
  ⟨87, 50, 1, 53, 85, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10122 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10122 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10122 :=
  ⟨90, 43, 5, 46, 87, 7, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10123 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10123 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10123 :=
  ⟨59, 81, 0, 93, 37, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10124 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10124 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10124 :=
  ⟨100, 7, 4, 66, 75, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10125 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10125 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10125 :=
  ⟨15, 99, 0, 5, 100, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10126 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10126 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10126 :=
  ⟨46, 89, 0, 44, 90, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10127 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10127 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10127 :=
  ⟨15, 99, 1, 5, 100, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10128 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10128 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10128 :=
  ⟨46, 89, 1, 44, 90, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10129 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10129 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10129 :=
  ⟨87, 50, 2, 53, 85, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10130 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10130 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10130 :=
  ⟨100, 0, 5, 88, 47, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10131 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10131 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10131 :=
  ⟨93, 38, 0, 63, 78, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10132 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10132 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10132 :=
  ⟨100, 11, 0, 64, 77, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10133 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10133 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10133 :=
  ⟨93, 38, 1, 63, 78, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10134 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10134 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10134 :=
  ⟨100, 11, 1, 92, 40, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10135 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10135 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10135 :=
  ⟨15, 99, 2, 5, 100, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10136 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10136 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10136 :=
  ⟨84, 55, 0, 48, 88, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10137 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10137 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10137 :=
  ⟨99, 17, 3, 13, 99, 4, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10138 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10138 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10138 :=
  ⟨84, 55, 1, 48, 88, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10139 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10139 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10139 :=
  ⟨3, 100, 3, 97, 24, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10140 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10140 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10140 :=
  ⟨100, 10, 3, 98, 22, 3, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10141 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10141 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10141 :=
  ⟨93, 38, 2, 63, 78, 2, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10142 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10142 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10142 :=
  ⟨100, 11, 2, 100, 3, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10143 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10143 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10143 :=
  ⟨99, 18, 0, 21, 98, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10144 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10144 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10144 :=
  ⟨32, 95, 0, 72, 69, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10145 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10145 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10145 :=
  ⟨99, 18, 1, 21, 98, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10146 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10146 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10146 :=
  ⟨96, 30, 0, 82, 58, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10147 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10147 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10147 :=
  ⟨95, 33, 0, 79, 62, 0, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10148 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10148 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10148 :=
  ⟨96, 30, 1, 82, 58, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10149 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10149 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10149 :=
  ⟨7, 100, 0, 95, 33, 1, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_10150 :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = 10150 ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = 10150 :=
  ⟨24, 97, 4, 100, 4, 5, by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10001
  · exact exists_10002
  · exact exists_10003
  · exact exists_10004
  · exact exists_10005
  · exact exists_10006
  · exact exists_10007
  · exact exists_10008
  · exact exists_10009
  · exact exists_10010
  · exact exists_10011
  · exact exists_10012
  · exact exists_10013
  · exact exists_10014
  · exact exists_10015
  · exact exists_10016
  · exact exists_10017
  · exact exists_10018
  · exact exists_10019
  · exact exists_10020
private theorem exists_block_10021_10040 (n : ℕ) (hlo : 10021 ≤ n) (hhi : n ≤ 10040) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10021
  · exact exists_10022
  · exact exists_10023
  · exact exists_10024
  · exact exists_10025
  · exact exists_10026
  · exact exists_10027
  · exact exists_10028
  · exact exists_10029
  · exact exists_10030
  · exact exists_10031
  · exact exists_10032
  · exact exists_10033
  · exact exists_10034
  · exact exists_10035
  · exact exists_10036
  · exact exists_10037
  · exact exists_10038
  · exact exists_10039
  · exact exists_10040
private theorem exists_block_10041_10060 (n : ℕ) (hlo : 10041 ≤ n) (hhi : n ≤ 10060) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10041
  · exact exists_10042
  · exact exists_10043
  · exact exists_10044
  · exact exists_10045
  · exact exists_10046
  · exact exists_10047
  · exact exists_10048
  · exact exists_10049
  · exact exists_10050
  · exact exists_10051
  · exact exists_10052
  · exact exists_10053
  · exact exists_10054
  · exact exists_10055
  · exact exists_10056
  · exact exists_10057
  · exact exists_10058
  · exact exists_10059
  · exact exists_10060
private theorem exists_block_10061_10080 (n : ℕ) (hlo : 10061 ≤ n) (hhi : n ≤ 10080) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10061
  · exact exists_10062
  · exact exists_10063
  · exact exists_10064
  · exact exists_10065
  · exact exists_10066
  · exact exists_10067
  · exact exists_10068
  · exact exists_10069
  · exact exists_10070
  · exact exists_10071
  · exact exists_10072
  · exact exists_10073
  · exact exists_10074
  · exact exists_10075
  · exact exists_10076
  · exact exists_10077
  · exact exists_10078
  · exact exists_10079
  · exact exists_10080
private theorem exists_block_10081_10100 (n : ℕ) (hlo : 10081 ≤ n) (hhi : n ≤ 10100) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10081
  · exact exists_10082
  · exact exists_10083
  · exact exists_10084
  · exact exists_10085
  · exact exists_10086
  · exact exists_10087
  · exact exists_10088
  · exact exists_10089
  · exact exists_10090
  · exact exists_10091
  · exact exists_10092
  · exact exists_10093
  · exact exists_10094
  · exact exists_10095
  · exact exists_10096
  · exact exists_10097
  · exact exists_10098
  · exact exists_10099
  · exact exists_10100
private theorem exists_block_10101_10120 (n : ℕ) (hlo : 10101 ≤ n) (hhi : n ≤ 10120) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10101
  · exact exists_10102
  · exact exists_10103
  · exact exists_10104
  · exact exists_10105
  · exact exists_10106
  · exact exists_10107
  · exact exists_10108
  · exact exists_10109
  · exact exists_10110
  · exact exists_10111
  · exact exists_10112
  · exact exists_10113
  · exact exists_10114
  · exact exists_10115
  · exact exists_10116
  · exact exists_10117
  · exact exists_10118
  · exact exists_10119
  · exact exists_10120
private theorem exists_block_10121_10140 (n : ℕ) (hlo : 10121 ≤ n) (hhi : n ≤ 10140) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10121
  · exact exists_10122
  · exact exists_10123
  · exact exists_10124
  · exact exists_10125
  · exact exists_10126
  · exact exists_10127
  · exact exists_10128
  · exact exists_10129
  · exact exists_10130
  · exact exists_10131
  · exact exists_10132
  · exact exists_10133
  · exact exists_10134
  · exact exists_10135
  · exact exists_10136
  · exact exists_10137
  · exact exists_10138
  · exact exists_10139
  · exact exists_10140
private theorem exists_block_10141_10150 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10150) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  interval_cases n
  · exact exists_10141
  · exact exists_10142
  · exact exists_10143
  · exact exists_10144
  · exact exists_10145
  · exact exists_10146
  · exact exists_10147
  · exact exists_10148
  · exact exists_10149
  · exact exists_10150

private theorem exists_of_range (n : ℕ) (hn : 10000 < n) (hN : n ≤ 10150) :
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n := by
  rcases Nat.lt_or_ge n 10021 with h10021 | h10021
  · exact exists_block_10001_10020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021)
  rcases Nat.lt_or_ge n 10041 with h10041 | h10041
  · exact exists_block_10021_10040 n h10021 (Nat.lt_succ_iff.mp h10041)
  rcases Nat.lt_or_ge n 10061 with h10061 | h10061
  · exact exists_block_10041_10060 n h10041 (Nat.lt_succ_iff.mp h10061)
  rcases Nat.lt_or_ge n 10081 with h10081 | h10081
  · exact exists_block_10061_10080 n h10061 (Nat.lt_succ_iff.mp h10081)
  rcases Nat.lt_or_ge n 10101 with h10101 | h10101
  · exact exists_block_10081_10100 n h10081 (Nat.lt_succ_iff.mp h10101)
  rcases Nat.lt_or_ge n 10121 with h10121 | h10121
  · exact exists_block_10101_10120 n h10101 (Nat.lt_succ_iff.mp h10121)
  rcases Nat.lt_or_ge n 10141 with h10141 | h10141
  · exact exists_block_10121_10140 n h10121 (Nat.lt_succ_iff.mp h10141)
  exact exists_block_10141_10150 n h10141 hN

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10150 →
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n

def H2 : Prop :=
  ∀ n : ℕ, 10150 < n →
    ∃ x y z x' y' z' : ℕ, 0 < x ∧ 0 < x' ∧ (x, y, z) ≠ (x', y', z') ∧
    x ^ 2 + y * (y + 1) + z * (z ^ 2 + 1) = n ∧ x' ^ 2 + y' * (y' + 1) + z' * (z' ^ 2 + 1) = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a270488_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 10150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a270488_R1_H2_R1
