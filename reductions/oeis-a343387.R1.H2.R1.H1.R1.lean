import OMAReductions.R_oeis_a343387_R1_H2_R1
import Mathlib

/-
  Every m with 500000 < m ≤ 500150: m = 2x^2 + ⌊y^2/4⌋ + ⌊z^4/16⌋ with y, z > 0.
  The leftover is every m > 500150.
-/

namespace OMA.R_oeis_a343387_R1_H2_R1_H1_R1

private theorem exists_500001 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500001 :=
  ⟨500, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500002 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500002 :=
  ⟨500, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500003 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500003 :=
  ⟨500, 3, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500004 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500004 :=
  ⟨500, 4, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500005 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500005 :=
  ⟨500, 4, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500006 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500006 :=
  ⟨500, 5, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500007 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500007 :=
  ⟨500, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500008 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500008 :=
  ⟨343, 1029, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500009 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500009 :=
  ⟨500, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500010 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500010 :=
  ⟨500, 6, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500011 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500011 :=
  ⟨285, 1162, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500012 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500012 :=
  ⟨500, 7, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500013 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500013 :=
  ⟨500, 7, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500014 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500014 :=
  ⟨500, 6, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500015 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500015 :=
  ⟨290, 1152, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500016 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500016 :=
  ⟨500, 8, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500017 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500017 :=
  ⟨500, 8, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500018 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500018 :=
  ⟨484, 355, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500019 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500019 :=
  ⟨484, 355, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500020 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500020 :=
  ⟨500, 9, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500021 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500021 :=
  ⟨500, 9, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500022 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500022 :=
  ⟨493, 236, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500023 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500023 :=
  ⟨493, 236, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500024 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500024 :=
  ⟨497, 155, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500025 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500025 :=
  ⟨500, 10, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500026 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500026 :=
  ⟨500, 10, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500027 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500027 :=
  ⟨499, 90, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500028 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500028 :=
  ⟨402, 841, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500029 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500029 :=
  ⟨402, 841, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500030 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500030 :=
  ⟨500, 11, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500031 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500031 :=
  ⟨500, 11, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500032 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500032 :=
  ⟨499, 90, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500033 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500033 :=
  ⟨402, 841, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500034 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500034 :=
  ⟨485, 344, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500035 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500035 :=
  ⟨485, 344, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500036 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500036 :=
  ⟨500, 12, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500037 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500037 :=
  ⟨500, 12, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500038 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500038 :=
  ⟨329, 1065, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500039 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500039 :=
  ⟨329, 1065, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500040 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500040 :=
  ⟨498, 127, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500041 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500041 :=
  ⟨54, 1406, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500042 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500042 :=
  ⟨500, 13, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500043 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500043 :=
  ⟨500, 13, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500044 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500044 :=
  ⟨431, 717, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500045 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500045 :=
  ⟨431, 717, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500046 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500046 :=
  ⟨54, 1406, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500047 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500047 :=
  ⟨500, 13, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500048 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500048 :=
  ⟨500, 6, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500049 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500049 :=
  ⟨500, 14, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500050 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500050 :=
  ⟨495, 200, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500051 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500051 :=
  ⟨495, 200, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500052 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500052 :=
  ⟨111, 1379, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500053 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500053 :=
  ⟨111, 1379, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500054 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500054 :=
  ⟨355, 996, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500055 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500055 :=
  ⟨355, 996, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500056 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500056 :=
  ⟨500, 15, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500057 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500057 :=
  ⟨268, 1194, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500058 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500058 :=
  ⟨462, 541, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500059 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500059 :=
  ⟨462, 541, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500060 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500060 :=
  ⟨431, 717, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500061 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500061 :=
  ⟨500, 15, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500062 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500062 :=
  ⟨494, 219, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500063 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500063 :=
  ⟨494, 219, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500064 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500064 :=
  ⟨500, 16, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500065 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500065 :=
  ⟨500, 16, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500066 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500066 :=
  ⟨495, 200, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500067 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500067 :=
  ⟨483, 366, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500068 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500068 :=
  ⟨96, 1388, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500069 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500069 :=
  ⟨96, 1388, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500070 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500070 :=
  ⟨78, 1397, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500071 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500071 :=
  ⟨78, 1397, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500072 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500072 :=
  ⟨500, 17, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500073 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500073 :=
  ⟨500, 17, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500074 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500074 :=
  ⟨462, 541, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500075 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500075 :=
  ⟨335, 1050, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500076 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500076 :=
  ⟨335, 1050, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500077 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500077 :=
  ⟨500, 17, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500078 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500078 :=
  ⟨494, 219, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500079 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500079 :=
  ⟨498, 127, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500080 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500080 :=
  ⟨415, 789, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500081 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500081 :=
  ⟨500, 18, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500082 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500082 :=
  ⟨443, 656, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500083 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500083 :=
  ⟨327, 1070, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500084 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500084 :=
  ⟨327, 1070, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500085 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500085 :=
  ⟨415, 789, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500086 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500086 :=
  ⟨381, 916, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500087 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500087 :=
  ⟨381, 916, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500088 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500088 :=
  ⟨471, 475, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500089 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500089 :=
  ⟨471, 475, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500090 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500090 :=
  ⟨500, 19, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500091 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500091 :=
  ⟨479, 406, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500092 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500092 :=
  ⟨479, 406, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500093 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500093 :=
  ⟨471, 475, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500094 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500094 :=
  ⟨312, 1105, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500095 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500095 :=
  ⟨500, 19, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500096 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500096 :=
  ⟨440, 672, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500097 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500097 :=
  ⟨440, 672, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500098 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500098 :=
  ⟨487, 321, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500099 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500099 :=
  ⟨373, 942, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500100 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500100 :=
  ⟨500, 20, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500101 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500101 :=
  ⟨500, 20, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500102 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500102 :=
  ⟨497, 156, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500103 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500103 :=
  ⟨497, 156, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500104 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500104 :=
  ⟨498, 128, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500105 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500105 :=
  ⟨498, 128, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500106 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500106 :=
  ⟨500, 19, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500107 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500107 :=
  ⟨447, 634, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500108 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500108 :=
  ⟨401, 845, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500109 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500109 :=
  ⟨401, 845, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500110 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500110 :=
  ⟨500, 21, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500111 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500111 :=
  ⟨500, 21, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500112 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500112 :=
  ⟨447, 634, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500113 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500113 :=
  ⟨66, 1402, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500114 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500114 :=
  ⟨486, 333, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500115 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500115 :=
  ⟨486, 333, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500116 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500116 :=
  ⟨500, 20, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500117 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500117 :=
  ⟨500, 12, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500118 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500118 :=
  ⟨499, 92, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500119 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500119 :=
  ⟨499, 92, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500120 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500120 :=
  ⟨498, 128, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500121 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500121 :=
  ⟨500, 22, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500122 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500122 :=
  ⟨470, 483, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500123 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500123 :=
  ⟨470, 483, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500124 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500124 :=
  ⟨141, 1357, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500125 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500125 :=
  ⟨141, 1357, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500126 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500126 :=
  ⟨500, 22, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500127 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500127 :=
  ⟨470, 483, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500128 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500128 :=
  ⟨473, 459, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500129 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500129 :=
  ⟨473, 459, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500130 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500130 :=
  ⟨492, 253, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500131 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500131 :=
  ⟨492, 253, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500132 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500132 :=
  ⟨500, 23, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500133 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500133 :=
  ⟨500, 23, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500134 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500134 :=
  ⟨499, 92, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500135 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500135 :=
  ⟨492, 253, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500136 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500136 :=
  ⟨312, 1103, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500137 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500137 :=
  ⟨378, 926, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500138 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500138 :=
  ⟨378, 926, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500139 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500139 :=
  ⟨500, 20, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500140 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500140 :=
  ⟨493, 237, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500141 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500141 :=
  ⟨493, 237, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500142 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500142 :=
  ⟨378, 926, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500143 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500143 :=
  ⟨498, 128, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500144 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500144 :=
  ⟨500, 24, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500145 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500145 :=
  ⟨500, 24, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500146 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500146 :=
  ⟨489, 296, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500147 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500147 :=
  ⟨281, 1170, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500148 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500148 :=
  ⟨281, 1170, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500149 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500149 :=
  ⟨500, 24, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500150 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = 500150 :=
  ⟨495, 201, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_500001_500020 (m : ℕ) (hlo : 500001 ≤ m) (hhi : m ≤ 500020) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500001
  · exact exists_500002
  · exact exists_500003
  · exact exists_500004
  · exact exists_500005
  · exact exists_500006
  · exact exists_500007
  · exact exists_500008
  · exact exists_500009
  · exact exists_500010
  · exact exists_500011
  · exact exists_500012
  · exact exists_500013
  · exact exists_500014
  · exact exists_500015
  · exact exists_500016
  · exact exists_500017
  · exact exists_500018
  · exact exists_500019
  · exact exists_500020
private theorem exists_block_500021_500040 (m : ℕ) (hlo : 500021 ≤ m) (hhi : m ≤ 500040) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500021
  · exact exists_500022
  · exact exists_500023
  · exact exists_500024
  · exact exists_500025
  · exact exists_500026
  · exact exists_500027
  · exact exists_500028
  · exact exists_500029
  · exact exists_500030
  · exact exists_500031
  · exact exists_500032
  · exact exists_500033
  · exact exists_500034
  · exact exists_500035
  · exact exists_500036
  · exact exists_500037
  · exact exists_500038
  · exact exists_500039
  · exact exists_500040
private theorem exists_block_500041_500060 (m : ℕ) (hlo : 500041 ≤ m) (hhi : m ≤ 500060) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500041
  · exact exists_500042
  · exact exists_500043
  · exact exists_500044
  · exact exists_500045
  · exact exists_500046
  · exact exists_500047
  · exact exists_500048
  · exact exists_500049
  · exact exists_500050
  · exact exists_500051
  · exact exists_500052
  · exact exists_500053
  · exact exists_500054
  · exact exists_500055
  · exact exists_500056
  · exact exists_500057
  · exact exists_500058
  · exact exists_500059
  · exact exists_500060
private theorem exists_block_500061_500080 (m : ℕ) (hlo : 500061 ≤ m) (hhi : m ≤ 500080) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500061
  · exact exists_500062
  · exact exists_500063
  · exact exists_500064
  · exact exists_500065
  · exact exists_500066
  · exact exists_500067
  · exact exists_500068
  · exact exists_500069
  · exact exists_500070
  · exact exists_500071
  · exact exists_500072
  · exact exists_500073
  · exact exists_500074
  · exact exists_500075
  · exact exists_500076
  · exact exists_500077
  · exact exists_500078
  · exact exists_500079
  · exact exists_500080
private theorem exists_block_500081_500100 (m : ℕ) (hlo : 500081 ≤ m) (hhi : m ≤ 500100) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500081
  · exact exists_500082
  · exact exists_500083
  · exact exists_500084
  · exact exists_500085
  · exact exists_500086
  · exact exists_500087
  · exact exists_500088
  · exact exists_500089
  · exact exists_500090
  · exact exists_500091
  · exact exists_500092
  · exact exists_500093
  · exact exists_500094
  · exact exists_500095
  · exact exists_500096
  · exact exists_500097
  · exact exists_500098
  · exact exists_500099
  · exact exists_500100
private theorem exists_block_500101_500120 (m : ℕ) (hlo : 500101 ≤ m) (hhi : m ≤ 500120) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500101
  · exact exists_500102
  · exact exists_500103
  · exact exists_500104
  · exact exists_500105
  · exact exists_500106
  · exact exists_500107
  · exact exists_500108
  · exact exists_500109
  · exact exists_500110
  · exact exists_500111
  · exact exists_500112
  · exact exists_500113
  · exact exists_500114
  · exact exists_500115
  · exact exists_500116
  · exact exists_500117
  · exact exists_500118
  · exact exists_500119
  · exact exists_500120
private theorem exists_block_500121_500140 (m : ℕ) (hlo : 500121 ≤ m) (hhi : m ≤ 500140) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500121
  · exact exists_500122
  · exact exists_500123
  · exact exists_500124
  · exact exists_500125
  · exact exists_500126
  · exact exists_500127
  · exact exists_500128
  · exact exists_500129
  · exact exists_500130
  · exact exists_500131
  · exact exists_500132
  · exact exists_500133
  · exact exists_500134
  · exact exists_500135
  · exact exists_500136
  · exact exists_500137
  · exact exists_500138
  · exact exists_500139
  · exact exists_500140
private theorem exists_block_500141_500150 (m : ℕ) (hlo : 500141 ≤ m) (hhi : m ≤ 500150) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500141
  · exact exists_500142
  · exact exists_500143
  · exact exists_500144
  · exact exists_500145
  · exact exists_500146
  · exact exists_500147
  · exact exists_500148
  · exact exists_500149
  · exact exists_500150

private theorem exists_of_range (m : ℕ) (hn : 500000 < m) (hN : m ≤ 500150) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m := by
  rcases Nat.lt_or_ge m 500021 with h500021 | h500021
  · exact exists_block_500001_500020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h500021)
  rcases Nat.lt_or_ge m 500041 with h500041 | h500041
  · exact exists_block_500021_500040 m h500021 (Nat.lt_succ_iff.mp h500041)
  rcases Nat.lt_or_ge m 500061 with h500061 | h500061
  · exact exists_block_500041_500060 m h500041 (Nat.lt_succ_iff.mp h500061)
  rcases Nat.lt_or_ge m 500081 with h500081 | h500081
  · exact exists_block_500061_500080 m h500061 (Nat.lt_succ_iff.mp h500081)
  rcases Nat.lt_or_ge m 500101 with h500101 | h500101
  · exact exists_block_500081_500100 m h500081 (Nat.lt_succ_iff.mp h500101)
  rcases Nat.lt_or_ge m 500121 with h500121 | h500121
  · exact exists_block_500101_500120 m h500101 (Nat.lt_succ_iff.mp h500121)
  rcases Nat.lt_or_ge m 500141 with h500141 | h500141
  · exact exists_block_500121_500140 m h500121 (Nat.lt_succ_iff.mp h500141)
  exact exists_block_500141_500150 m h500141 hN

def H1 : Prop :=
  ∀ m : ℕ, 500000 < m → m ≤ 500150 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m

def H2 : Prop :=
  ∀ m : ℕ, 500150 < m → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x^2 + y^2/4 + z^4/16 = m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1_H2_R1.H1 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 500150 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a343387_R1_H2_R1_H1_R1
