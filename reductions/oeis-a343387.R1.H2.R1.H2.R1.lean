import OMAReductions.R_oeis_a343387_R1_H2_R1
import Mathlib

/-
  Every m with 500000 ≤ m ≤ 500149 is 2x(x+1) + ⌊y^2/4⌋ + ⌊z^4/16⌋ with y, z > 0.
  The leftover is every m > 500149.
-/

namespace OMA.R_oeis_a343387_R1_H2_R1_H2_R1

private theorem exists_500000 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500000 :=
  ⟨285, 1161, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500001 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500001 :=
  ⟨75, 1398, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500002 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500002 :=
  ⟨75, 1398, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500003 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500003 :=
  ⟨326, 1071, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500004 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500004 :=
  ⟨232, 1252, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500005 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500005 :=
  ⟨366, 962, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500006 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500006 :=
  ⟨366, 962, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500007 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500007 :=
  ⟨458, 564, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500008 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500008 :=
  ⟨499, 63, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500009 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500009 :=
  ⟨468, 494, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500010 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500010 :=
  ⟨366, 962, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500011 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500011 :=
  ⟨289, 1153, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500012 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500012 :=
  ⟨104, 1383, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500013 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500013 :=
  ⟨104, 1383, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500014 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500014 :=
  ⟨466, 509, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500015 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500015 :=
  ⟨466, 509, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500016 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500016 :=
  ⟨456, 577, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500017 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500017 :=
  ⟨456, 577, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500018 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500018 :=
  ⟨192, 1305, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500019 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500019 :=
  ⟨466, 509, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500020 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500020 :=
  ⟨460, 551, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500021 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500021 :=
  ⟨460, 551, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500022 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500022 :=
  ⟨482, 371, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500023 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500023 :=
  ⟨482, 371, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500024 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500024 :=
  ⟨499, 64, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500025 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500025 :=
  ⟨499, 64, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500026 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500026 :=
  ⟨238, 1243, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500027 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500027 :=
  ⟨238, 1243, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500028 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500028 :=
  ⟨104, 1383, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500029 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500029 :=
  ⟨498, 110, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500030 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500030 :=
  ⟨498, 110, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500031 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500031 :=
  ⟨238, 1243, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500032 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500032 :=
  ⟨367, 959, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500033 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500033 :=
  ⟨256, 1214, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500034 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500034 :=
  ⟨256, 1214, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500035 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500035 :=
  ⟨496, 167, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500036 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500036 :=
  ⟨308, 1113, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500037 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500037 :=
  ⟨308, 1113, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500038 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500038 :=
  ⟨256, 1214, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500039 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500039 :=
  ⟨285, 1161, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500040 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500040 :=
  ⟨479, 401, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500041 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500041 :=
  ⟨479, 401, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500042 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500042 :=
  ⟨238, 1243, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500043 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500043 :=
  ⟨302, 1125, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500044 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500044 :=
  ⟨491, 260, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500045 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500045 :=
  ⟨491, 260, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500046 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500046 :=
  ⟨426, 738, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500047 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500047 :=
  ⟨493, 227, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500048 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500048 :=
  ⟨367, 959, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500049 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500049 :=
  ⟨99, 1386, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500050 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500050 :=
  ⟨394, 869, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500051 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500051 :=
  ⟨394, 869, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500052 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500052 :=
  ⟨447, 631, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500053 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500053 :=
  ⟨497, 142, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500054 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500054 :=
  ⟨497, 142, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500055 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500055 :=
  ⟨394, 869, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500056 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500056 :=
  ⟨499, 65, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500057 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500057 :=
  ⟨499, 65, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500058 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500058 :=
  ⟨497, 142, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500059 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500059 :=
  ⟨460, 551, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500060 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500060 :=
  ⟨28, 1412, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500061 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500061 :=
  ⟨28, 1412, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500062 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500062 :=
  ⟨485, 338, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500063 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500063 :=
  ⟨499, 64, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500064 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500064 :=
  ⟨491, 259, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500065 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500065 :=
  ⟨495, 190, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500066 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500066 :=
  ⟨401, 843, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500067 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500067 :=
  ⟨401, 843, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500068 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500068 :=
  ⟨441, 664, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500069 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500069 :=
  ⟨10, 1414, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500070 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500070 :=
  ⟨10, 1414, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500071 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500071 :=
  ⟨401, 843, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500072 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500072 :=
  ⟨294, 1143, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500073 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500073 :=
  ⟨294, 1143, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500074 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500074 :=
  ⟨10, 1414, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500075 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500075 :=
  ⟨308, 1113, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500076 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500076 :=
  ⟨435, 695, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500077 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500077 :=
  ⟨435, 695, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500078 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500078 :=
  ⟨327, 1068, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500079 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500079 :=
  ⟨479, 401, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500080 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500080 :=
  ⟨496, 168, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500081 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500081 :=
  ⟨496, 168, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500082 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500082 :=
  ⟨401, 843, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500083 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500083 :=
  ⟨491, 260, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500084 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500084 :=
  ⟨498, 111, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500085 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500085 :=
  ⟨494, 210, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500086 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500086 :=
  ⟨490, 275, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500087 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500087 :=
  ⟨490, 275, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500088 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500088 :=
  ⟨294, 1143, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500089 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500089 :=
  ⟨499, 66, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500090 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500090 :=
  ⟨499, 66, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500091 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500091 :=
  ⟨490, 275, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500092 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500092 :=
  ⟨382, 911, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500093 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500093 :=
  ⟨358, 986, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500094 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500094 :=
  ⟨358, 986, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500095 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500095 :=
  ⟨499, 65, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500096 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500096 :=
  ⟨486, 327, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500097 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500097 :=
  ⟨486, 327, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500098 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500098 :=
  ⟨358, 986, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500099 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500099 :=
  ⟨28, 1412, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500100 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500100 :=
  ⟨489, 289, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500101 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500101 :=
  ⟨489, 289, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500102 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500102 :=
  ⟨490, 275, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500103 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500103 :=
  ⟨482, 371, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500104 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500104 :=
  ⟨472, 463, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500105 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500105 :=
  ⟨484, 350, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500106 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500106 :=
  ⟨484, 350, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500107 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500107 :=
  ⟨441, 664, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500108 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500108 :=
  ⟨382, 911, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500109 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500109 :=
  ⟨472, 463, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500110 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500110 :=
  ⟨295, 1141, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500111 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500111 :=
  ⟨295, 1141, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500112 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500112 :=
  ⟨477, 420, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500113 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500113 :=
  ⟨467, 502, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500114 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500114 :=
  ⟨476, 429, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500115 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500115 :=
  ⟨476, 429, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500116 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500116 :=
  ⟨489, 289, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500117 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500117 :=
  ⟨477, 420, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500118 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500118 :=
  ⟨492, 245, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500119 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500119 :=
  ⟨492, 245, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500120 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500120 :=
  ⟨451, 608, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500121 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500121 :=
  ⟨459, 558, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500122 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500122 :=
  ⟨499, 67, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500123 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500123 :=
  ⟨499, 67, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500124 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500124 :=
  ⟨497, 143, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500125 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500125 :=
  ⟨497, 143, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500126 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500126 :=
  ⟨459, 558, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500127 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500127 :=
  ⟨499, 67, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500128 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500128 :=
  ⟨453, 596, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500129 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500129 :=
  ⟨453, 596, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500130 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500130 :=
  ⟨476, 429, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500131 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500131 :=
  ⟨382, 911, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500132 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500132 :=
  ⟨358, 986, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500133 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500133 :=
  ⟨453, 596, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500134 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500134 :=
  ⟨226, 1261, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500135 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500135 :=
  ⟨226, 1261, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500136 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500136 :=
  ⟨444, 648, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500137 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500137 :=
  ⟨432, 710, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500138 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500138 :=
  ⟨432, 710, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500139 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500139 :=
  ⟨226, 1261, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500140 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500140 :=
  ⟨498, 112, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500141 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500141 :=
  ⟨498, 112, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500142 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500142 :=
  ⟨357, 989, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500143 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500143 :=
  ⟨357, 989, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500144 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500144 :=
  ⟨391, 880, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500145 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500145 :=
  ⟨39, 1410, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500146 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500146 :=
  ⟨39, 1410, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500147 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500147 :=
  ⟨357, 989, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500148 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500148 :=
  ⟨493, 199, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500149 : ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = 500149 :=
  ⟨450, 614, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_500000_500019 (m : ℕ) (hlo : 500000 ≤ m) (hhi : m ≤ 500019) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500000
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
private theorem exists_block_500020_500039 (m : ℕ) (hlo : 500020 ≤ m) (hhi : m ≤ 500039) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500020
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
private theorem exists_block_500040_500059 (m : ℕ) (hlo : 500040 ≤ m) (hhi : m ≤ 500059) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500040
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
private theorem exists_block_500060_500079 (m : ℕ) (hlo : 500060 ≤ m) (hhi : m ≤ 500079) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500060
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
private theorem exists_block_500080_500099 (m : ℕ) (hlo : 500080 ≤ m) (hhi : m ≤ 500099) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500080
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
private theorem exists_block_500100_500119 (m : ℕ) (hlo : 500100 ≤ m) (hhi : m ≤ 500119) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500100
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
private theorem exists_block_500120_500139 (m : ℕ) (hlo : 500120 ≤ m) (hhi : m ≤ 500139) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500120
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
private theorem exists_block_500140_500149 (m : ℕ) (hlo : 500140 ≤ m) (hhi : m ≤ 500149) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  interval_cases m
  · exact exists_500140
  · exact exists_500141
  · exact exists_500142
  · exact exists_500143
  · exact exists_500144
  · exact exists_500145
  · exact exists_500146
  · exact exists_500147
  · exact exists_500148
  · exact exists_500149

private theorem exists_of_range (m : ℕ) (hn : 499999 < m) (hN : m ≤ 500149) :
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m := by
  rcases Nat.lt_or_ge m 500020 with h500020 | h500020
  · exact exists_block_500000_500019 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h500020)
  rcases Nat.lt_or_ge m 500040 with h500040 | h500040
  · exact exists_block_500020_500039 m h500020 (Nat.lt_succ_iff.mp h500040)
  rcases Nat.lt_or_ge m 500060 with h500060 | h500060
  · exact exists_block_500040_500059 m h500040 (Nat.lt_succ_iff.mp h500060)
  rcases Nat.lt_or_ge m 500080 with h500080 | h500080
  · exact exists_block_500060_500079 m h500060 (Nat.lt_succ_iff.mp h500080)
  rcases Nat.lt_or_ge m 500100 with h500100 | h500100
  · exact exists_block_500080_500099 m h500080 (Nat.lt_succ_iff.mp h500100)
  rcases Nat.lt_or_ge m 500120 with h500120 | h500120
  · exact exists_block_500100_500119 m h500100 (Nat.lt_succ_iff.mp h500120)
  rcases Nat.lt_or_ge m 500140 with h500140 | h500140
  · exact exists_block_500120_500139 m h500120 (Nat.lt_succ_iff.mp h500140)
  exact exists_block_500140_500149 m h500140 hN

def H1 : Prop :=
  ∀ m : ℕ, 500000 ≤ m → m ≤ 500149 → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m

def H2 : Prop :=
  ∀ m : ℕ, 500149 < m → ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ 2*x*(x+1) + y^2/4 + z^4/16 = m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a343387_R1_H2_R1.H2 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 500149 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a343387_R1_H2_R1_H2_R1
