import OMAReductions.R_oeis_a329931_R2_H1_R1
import Mathlib

/-
  Every n with 15 ≤ n ≤ 164: there is a prime p with n^3 - n < p < n^3.
  The leftover is every n > 164.
-/

namespace OMA.R_oeis_a329931_R2_H1_R1_H2_R1

private theorem exists_15 : ∃ p : ℕ, p.Prime ∧ 15 ^ 3 - 15 < p ∧ p < 15 ^ 3 :=
  ⟨3361, by norm_num, by norm_num, by norm_num⟩
private theorem exists_16 : ∃ p : ℕ, p.Prime ∧ 16 ^ 3 - 16 < p ∧ p < 16 ^ 3 :=
  ⟨4091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_17 : ∃ p : ℕ, p.Prime ∧ 17 ^ 3 - 17 < p ∧ p < 17 ^ 3 :=
  ⟨4903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_18 : ∃ p : ℕ, p.Prime ∧ 18 ^ 3 - 18 < p ∧ p < 18 ^ 3 :=
  ⟨5821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_19 : ∃ p : ℕ, p.Prime ∧ 19 ^ 3 - 19 < p ∧ p < 19 ^ 3 :=
  ⟨6841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20 : ∃ p : ℕ, p.Prime ∧ 20 ^ 3 - 20 < p ∧ p < 20 ^ 3 :=
  ⟨7993, by norm_num, by norm_num, by norm_num⟩
private theorem exists_21 : ∃ p : ℕ, p.Prime ∧ 21 ^ 3 - 21 < p ∧ p < 21 ^ 3 :=
  ⟨9241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22 : ∃ p : ℕ, p.Prime ∧ 22 ^ 3 - 22 < p ∧ p < 22 ^ 3 :=
  ⟨10627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_23 : ∃ p : ℕ, p.Prime ∧ 23 ^ 3 - 23 < p ∧ p < 23 ^ 3 :=
  ⟨12149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_24 : ∃ p : ℕ, p.Prime ∧ 24 ^ 3 - 24 < p ∧ p < 24 ^ 3 :=
  ⟨13807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_25 : ∃ p : ℕ, p.Prime ∧ 25 ^ 3 - 25 < p ∧ p < 25 ^ 3 :=
  ⟨15601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_26 : ∃ p : ℕ, p.Prime ∧ 26 ^ 3 - 26 < p ∧ p < 26 ^ 3 :=
  ⟨17551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_27 : ∃ p : ℕ, p.Prime ∧ 27 ^ 3 - 27 < p ∧ p < 27 ^ 3 :=
  ⟨19661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_28 : ∃ p : ℕ, p.Prime ∧ 28 ^ 3 - 28 < p ∧ p < 28 ^ 3 :=
  ⟨21929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_29 : ∃ p : ℕ, p.Prime ∧ 29 ^ 3 - 29 < p ∧ p < 29 ^ 3 :=
  ⟨24371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_30 : ∃ p : ℕ, p.Prime ∧ 30 ^ 3 - 30 < p ∧ p < 30 ^ 3 :=
  ⟨26981, by norm_num, by norm_num, by norm_num⟩
private theorem exists_31 : ∃ p : ℕ, p.Prime ∧ 31 ^ 3 - 31 < p ∧ p < 31 ^ 3 :=
  ⟨29761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_32 : ∃ p : ℕ, p.Prime ∧ 32 ^ 3 - 32 < p ∧ p < 32 ^ 3 :=
  ⟨32749, by norm_num, by norm_num, by norm_num⟩
private theorem exists_33 : ∃ p : ℕ, p.Prime ∧ 33 ^ 3 - 33 < p ∧ p < 33 ^ 3 :=
  ⟨35911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_34 : ∃ p : ℕ, p.Prime ∧ 34 ^ 3 - 34 < p ∧ p < 34 ^ 3 :=
  ⟨39293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_35 : ∃ p : ℕ, p.Prime ∧ 35 ^ 3 - 35 < p ∧ p < 35 ^ 3 :=
  ⟨42841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_36 : ∃ p : ℕ, p.Prime ∧ 36 ^ 3 - 36 < p ∧ p < 36 ^ 3 :=
  ⟨46633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_37 : ∃ p : ℕ, p.Prime ∧ 37 ^ 3 - 37 < p ∧ p < 37 ^ 3 :=
  ⟨50627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_38 : ∃ p : ℕ, p.Prime ∧ 38 ^ 3 - 38 < p ∧ p < 38 ^ 3 :=
  ⟨54851, by norm_num, by norm_num, by norm_num⟩
private theorem exists_39 : ∃ p : ℕ, p.Prime ∧ 39 ^ 3 - 39 < p ∧ p < 39 ^ 3 :=
  ⟨59281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_40 : ∃ p : ℕ, p.Prime ∧ 40 ^ 3 - 40 < p ∧ p < 40 ^ 3 :=
  ⟨63977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_41 : ∃ p : ℕ, p.Prime ∧ 41 ^ 3 - 41 < p ∧ p < 41 ^ 3 :=
  ⟨68881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_42 : ∃ p : ℕ, p.Prime ∧ 42 ^ 3 - 42 < p ∧ p < 42 ^ 3 :=
  ⟨74047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_43 : ∃ p : ℕ, p.Prime ∧ 43 ^ 3 - 43 < p ∧ p < 43 ^ 3 :=
  ⟨79481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_44 : ∃ p : ℕ, p.Prime ∧ 44 ^ 3 - 44 < p ∧ p < 44 ^ 3 :=
  ⟨85147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_45 : ∃ p : ℕ, p.Prime ∧ 45 ^ 3 - 45 < p ∧ p < 45 ^ 3 :=
  ⟨91081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_46 : ∃ p : ℕ, p.Prime ∧ 46 ^ 3 - 46 < p ∧ p < 46 ^ 3 :=
  ⟨97301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_47 : ∃ p : ℕ, p.Prime ∧ 47 ^ 3 - 47 < p ∧ p < 47 ^ 3 :=
  ⟨103787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_48 : ∃ p : ℕ, p.Prime ∧ 48 ^ 3 - 48 < p ∧ p < 48 ^ 3 :=
  ⟨110557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_49 : ∃ p : ℕ, p.Prime ∧ 49 ^ 3 - 49 < p ∧ p < 49 ^ 3 :=
  ⟨117617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_50 : ∃ p : ℕ, p.Prime ∧ 50 ^ 3 - 50 < p ∧ p < 50 ^ 3 :=
  ⟨124951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_51 : ∃ p : ℕ, p.Prime ∧ 51 ^ 3 - 51 < p ∧ p < 51 ^ 3 :=
  ⟨132607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_52 : ∃ p : ℕ, p.Prime ∧ 52 ^ 3 - 52 < p ∧ p < 52 ^ 3 :=
  ⟨140557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_53 : ∃ p : ℕ, p.Prime ∧ 53 ^ 3 - 53 < p ∧ p < 53 ^ 3 :=
  ⟨148829, by norm_num, by norm_num, by norm_num⟩
private theorem exists_54 : ∃ p : ℕ, p.Prime ∧ 54 ^ 3 - 54 < p ∧ p < 54 ^ 3 :=
  ⟨157411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_55 : ∃ p : ℕ, p.Prime ∧ 55 ^ 3 - 55 < p ∧ p < 55 ^ 3 :=
  ⟨166349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_56 : ∃ p : ℕ, p.Prime ∧ 56 ^ 3 - 56 < p ∧ p < 56 ^ 3 :=
  ⟨175573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_57 : ∃ p : ℕ, p.Prime ∧ 57 ^ 3 - 57 < p ∧ p < 57 ^ 3 :=
  ⟨185137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_58 : ∃ p : ℕ, p.Prime ∧ 58 ^ 3 - 58 < p ∧ p < 58 ^ 3 :=
  ⟨195071, by norm_num, by norm_num, by norm_num⟩
private theorem exists_59 : ∃ p : ℕ, p.Prime ∧ 59 ^ 3 - 59 < p ∧ p < 59 ^ 3 :=
  ⟨205327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_60 : ∃ p : ℕ, p.Prime ∧ 60 ^ 3 - 60 < p ∧ p < 60 ^ 3 :=
  ⟨215953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_61 : ∃ p : ℕ, p.Prime ∧ 61 ^ 3 - 61 < p ∧ p < 61 ^ 3 :=
  ⟨226937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_62 : ∃ p : ℕ, p.Prime ∧ 62 ^ 3 - 62 < p ∧ p < 62 ^ 3 :=
  ⟨238267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_63 : ∃ p : ℕ, p.Prime ∧ 63 ^ 3 - 63 < p ∧ p < 63 ^ 3 :=
  ⟨249989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_64 : ∃ p : ℕ, p.Prime ∧ 64 ^ 3 - 64 < p ∧ p < 64 ^ 3 :=
  ⟨262103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_65 : ∃ p : ℕ, p.Prime ∧ 65 ^ 3 - 65 < p ∧ p < 65 ^ 3 :=
  ⟨274579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_66 : ∃ p : ℕ, p.Prime ∧ 66 ^ 3 - 66 < p ∧ p < 66 ^ 3 :=
  ⟨287437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_67 : ∃ p : ℕ, p.Prime ∧ 67 ^ 3 - 67 < p ∧ p < 67 ^ 3 :=
  ⟨300719, by norm_num, by norm_num, by norm_num⟩
private theorem exists_68 : ∃ p : ℕ, p.Prime ∧ 68 ^ 3 - 68 < p ∧ p < 68 ^ 3 :=
  ⟨314399, by norm_num, by norm_num, by norm_num⟩
private theorem exists_69 : ∃ p : ℕ, p.Prime ∧ 69 ^ 3 - 69 < p ∧ p < 69 ^ 3 :=
  ⟨328481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_70 : ∃ p : ℕ, p.Prime ∧ 70 ^ 3 - 70 < p ∧ p < 70 ^ 3 :=
  ⟨342949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_71 : ∃ p : ℕ, p.Prime ∧ 71 ^ 3 - 71 < p ∧ p < 71 ^ 3 :=
  ⟨357859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_72 : ∃ p : ℕ, p.Prime ∧ 72 ^ 3 - 72 < p ∧ p < 72 ^ 3 :=
  ⟨373181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_73 : ∃ p : ℕ, p.Prime ∧ 73 ^ 3 - 73 < p ∧ p < 73 ^ 3 :=
  ⟨388961, by norm_num, by norm_num, by norm_num⟩
private theorem exists_74 : ∃ p : ℕ, p.Prime ∧ 74 ^ 3 - 74 < p ∧ p < 74 ^ 3 :=
  ⟨405157, by norm_num, by norm_num, by norm_num⟩
private theorem exists_75 : ∃ p : ℕ, p.Prime ∧ 75 ^ 3 - 75 < p ∧ p < 75 ^ 3 :=
  ⟨421801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_76 : ∃ p : ℕ, p.Prime ∧ 76 ^ 3 - 76 < p ∧ p < 76 ^ 3 :=
  ⟨438913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_77 : ∃ p : ℕ, p.Prime ∧ 77 ^ 3 - 77 < p ∧ p < 77 ^ 3 :=
  ⟨456457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_78 : ∃ p : ℕ, p.Prime ∧ 78 ^ 3 - 78 < p ∧ p < 78 ^ 3 :=
  ⟨474479, by norm_num, by norm_num, by norm_num⟩
private theorem exists_79 : ∃ p : ℕ, p.Prime ∧ 79 ^ 3 - 79 < p ∧ p < 79 ^ 3 :=
  ⟨492967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_80 : ∃ p : ℕ, p.Prime ∧ 80 ^ 3 - 80 < p ∧ p < 80 ^ 3 :=
  ⟨511933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_81 : ∃ p : ℕ, p.Prime ∧ 81 ^ 3 - 81 < p ∧ p < 81 ^ 3 :=
  ⟨531383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_82 : ∃ p : ℕ, p.Prime ∧ 82 ^ 3 - 82 < p ∧ p < 82 ^ 3 :=
  ⟨551297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_83 : ∃ p : ℕ, p.Prime ∧ 83 ^ 3 - 83 < p ∧ p < 83 ^ 3 :=
  ⟨571709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_84 : ∃ p : ℕ, p.Prime ∧ 84 ^ 3 - 84 < p ∧ p < 84 ^ 3 :=
  ⟨592621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_85 : ∃ p : ℕ, p.Prime ∧ 85 ^ 3 - 85 < p ∧ p < 85 ^ 3 :=
  ⟨614041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_86 : ∃ p : ℕ, p.Prime ∧ 86 ^ 3 - 86 < p ∧ p < 86 ^ 3 :=
  ⟨635977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_87 : ∃ p : ℕ, p.Prime ∧ 87 ^ 3 - 87 < p ∧ p < 87 ^ 3 :=
  ⟨658417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_88 : ∃ p : ℕ, p.Prime ∧ 88 ^ 3 - 88 < p ∧ p < 88 ^ 3 :=
  ⟨681403, by norm_num, by norm_num, by norm_num⟩
private theorem exists_89 : ∃ p : ℕ, p.Prime ∧ 89 ^ 3 - 89 < p ∧ p < 89 ^ 3 :=
  ⟨704897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_90 : ∃ p : ℕ, p.Prime ∧ 90 ^ 3 - 90 < p ∧ p < 90 ^ 3 :=
  ⟨728911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_91 : ∃ p : ℕ, p.Prime ∧ 91 ^ 3 - 91 < p ∧ p < 91 ^ 3 :=
  ⟨753497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_92 : ∃ p : ℕ, p.Prime ∧ 92 ^ 3 - 92 < p ∧ p < 92 ^ 3 :=
  ⟨778597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_93 : ∃ p : ℕ, p.Prime ∧ 93 ^ 3 - 93 < p ∧ p < 93 ^ 3 :=
  ⟨804281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_94 : ∃ p : ℕ, p.Prime ∧ 94 ^ 3 - 94 < p ∧ p < 94 ^ 3 :=
  ⟨830497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_95 : ∃ p : ℕ, p.Prime ∧ 95 ^ 3 - 95 < p ∧ p < 95 ^ 3 :=
  ⟨857281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_96 : ∃ p : ℕ, p.Prime ∧ 96 ^ 3 - 96 < p ∧ p < 96 ^ 3 :=
  ⟨884651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_97 : ∃ p : ℕ, p.Prime ∧ 97 ^ 3 - 97 < p ∧ p < 97 ^ 3 :=
  ⟨912581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_98 : ∃ p : ℕ, p.Prime ∧ 98 ^ 3 - 98 < p ∧ p < 98 ^ 3 :=
  ⟨941099, by norm_num, by norm_num, by norm_num⟩
private theorem exists_99 : ∃ p : ℕ, p.Prime ∧ 99 ^ 3 - 99 < p ∧ p < 99 ^ 3 :=
  ⟨970201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_100 : ∃ p : ℕ, p.Prime ∧ 100 ^ 3 - 100 < p ∧ p < 100 ^ 3 :=
  ⟨999907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_101 : ∃ p : ℕ, p.Prime ∧ 101 ^ 3 - 101 < p ∧ p < 101 ^ 3 :=
  ⟨1030201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_102 : ∃ p : ℕ, p.Prime ∧ 102 ^ 3 - 102 < p ∧ p < 102 ^ 3 :=
  ⟨1061107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_103 : ∃ p : ℕ, p.Prime ∧ 103 ^ 3 - 103 < p ∧ p < 103 ^ 3 :=
  ⟨1092629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_104 : ∃ p : ℕ, p.Prime ∧ 104 ^ 3 - 104 < p ∧ p < 104 ^ 3 :=
  ⟨1124789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_105 : ∃ p : ℕ, p.Prime ∧ 105 ^ 3 - 105 < p ∧ p < 105 ^ 3 :=
  ⟨1157531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_106 : ∃ p : ℕ, p.Prime ∧ 106 ^ 3 - 106 < p ∧ p < 106 ^ 3 :=
  ⟨1190911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_107 : ∃ p : ℕ, p.Prime ∧ 107 ^ 3 - 107 < p ∧ p < 107 ^ 3 :=
  ⟨1224943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_108 : ∃ p : ℕ, p.Prime ∧ 108 ^ 3 - 108 < p ∧ p < 108 ^ 3 :=
  ⟨1259627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_109 : ∃ p : ℕ, p.Prime ∧ 109 ^ 3 - 109 < p ∧ p < 109 ^ 3 :=
  ⟨1294939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_110 : ∃ p : ℕ, p.Prime ∧ 110 ^ 3 - 110 < p ∧ p < 110 ^ 3 :=
  ⟨1330909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_111 : ∃ p : ℕ, p.Prime ∧ 111 ^ 3 - 111 < p ∧ p < 111 ^ 3 :=
  ⟨1367521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_112 : ∃ p : ℕ, p.Prime ∧ 112 ^ 3 - 112 < p ∧ p < 112 ^ 3 :=
  ⟨1404833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_113 : ∃ p : ℕ, p.Prime ∧ 113 ^ 3 - 113 < p ∧ p < 113 ^ 3 :=
  ⟨1442797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_114 : ∃ p : ℕ, p.Prime ∧ 114 ^ 3 - 114 < p ∧ p < 114 ^ 3 :=
  ⟨1481477, by norm_num, by norm_num, by norm_num⟩
private theorem exists_115 : ∃ p : ℕ, p.Prime ∧ 115 ^ 3 - 115 < p ∧ p < 115 ^ 3 :=
  ⟨1520777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_116 : ∃ p : ℕ, p.Prime ∧ 116 ^ 3 - 116 < p ∧ p < 116 ^ 3 :=
  ⟨1560781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_117 : ∃ p : ℕ, p.Prime ∧ 117 ^ 3 - 117 < p ∧ p < 117 ^ 3 :=
  ⟨1601503, by norm_num, by norm_num, by norm_num⟩
private theorem exists_118 : ∃ p : ℕ, p.Prime ∧ 118 ^ 3 - 118 < p ∧ p < 118 ^ 3 :=
  ⟨1642919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_119 : ∃ p : ℕ, p.Prime ∧ 119 ^ 3 - 119 < p ∧ p < 119 ^ 3 :=
  ⟨1685051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_120 : ∃ p : ℕ, p.Prime ∧ 120 ^ 3 - 120 < p ∧ p < 120 ^ 3 :=
  ⟨1727881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_121 : ∃ p : ℕ, p.Prime ∧ 121 ^ 3 - 121 < p ∧ p < 121 ^ 3 :=
  ⟨1771453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_122 : ∃ p : ℕ, p.Prime ∧ 122 ^ 3 - 122 < p ∧ p < 122 ^ 3 :=
  ⟨1815731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_123 : ∃ p : ℕ, p.Prime ∧ 123 ^ 3 - 123 < p ∧ p < 123 ^ 3 :=
  ⟨1860757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_124 : ∃ p : ℕ, p.Prime ∧ 124 ^ 3 - 124 < p ∧ p < 124 ^ 3 :=
  ⟨1906511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_125 : ∃ p : ℕ, p.Prime ∧ 125 ^ 3 - 125 < p ∧ p < 125 ^ 3 :=
  ⟨1953001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_126 : ∃ p : ℕ, p.Prime ∧ 126 ^ 3 - 126 < p ∧ p < 126 ^ 3 :=
  ⟨2000261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_127 : ∃ p : ℕ, p.Prime ∧ 127 ^ 3 - 127 < p ∧ p < 127 ^ 3 :=
  ⟨2048261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_128 : ∃ p : ℕ, p.Prime ∧ 128 ^ 3 - 128 < p ∧ p < 128 ^ 3 :=
  ⟨2097031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_129 : ∃ p : ℕ, p.Prime ∧ 129 ^ 3 - 129 < p ∧ p < 129 ^ 3 :=
  ⟨2146561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_130 : ∃ p : ℕ, p.Prime ∧ 130 ^ 3 - 130 < p ∧ p < 130 ^ 3 :=
  ⟨2196871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_131 : ∃ p : ℕ, p.Prime ∧ 131 ^ 3 - 131 < p ∧ p < 131 ^ 3 :=
  ⟨2247977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_132 : ∃ p : ℕ, p.Prime ∧ 132 ^ 3 - 132 < p ∧ p < 132 ^ 3 :=
  ⟨2299837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_133 : ∃ p : ℕ, p.Prime ∧ 133 ^ 3 - 133 < p ∧ p < 133 ^ 3 :=
  ⟨2352521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_134 : ∃ p : ℕ, p.Prime ∧ 134 ^ 3 - 134 < p ∧ p < 134 ^ 3 :=
  ⟨2405971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_135 : ∃ p : ℕ, p.Prime ∧ 135 ^ 3 - 135 < p ∧ p < 135 ^ 3 :=
  ⟨2460277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_136 : ∃ p : ℕ, p.Prime ∧ 136 ^ 3 - 136 < p ∧ p < 136 ^ 3 :=
  ⟨2515321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_137 : ∃ p : ℕ, p.Prime ∧ 137 ^ 3 - 137 < p ∧ p < 137 ^ 3 :=
  ⟨2571269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_138 : ∃ p : ℕ, p.Prime ∧ 138 ^ 3 - 138 < p ∧ p < 138 ^ 3 :=
  ⟨2627953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_139 : ∃ p : ℕ, p.Prime ∧ 139 ^ 3 - 139 < p ∧ p < 139 ^ 3 :=
  ⟨2685481, by norm_num, by norm_num, by norm_num⟩
private theorem exists_140 : ∃ p : ℕ, p.Prime ∧ 140 ^ 3 - 140 < p ∧ p < 140 ^ 3 :=
  ⟨2743861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_141 : ∃ p : ℕ, p.Prime ∧ 141 ^ 3 - 141 < p ∧ p < 141 ^ 3 :=
  ⟨2803081, by norm_num, by norm_num, by norm_num⟩
private theorem exists_142 : ∃ p : ℕ, p.Prime ∧ 142 ^ 3 - 142 < p ∧ p < 142 ^ 3 :=
  ⟨2863169, by norm_num, by norm_num, by norm_num⟩
private theorem exists_143 : ∃ p : ℕ, p.Prime ∧ 143 ^ 3 - 143 < p ∧ p < 143 ^ 3 :=
  ⟨2924069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_144 : ∃ p : ℕ, p.Prime ∧ 144 ^ 3 - 144 < p ∧ p < 144 ^ 3 :=
  ⟨2985847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_145 : ∃ p : ℕ, p.Prime ∧ 145 ^ 3 - 145 < p ∧ p < 145 ^ 3 :=
  ⟨3048497, by norm_num, by norm_num, by norm_num⟩
private theorem exists_146 : ∃ p : ℕ, p.Prime ∧ 146 ^ 3 - 146 < p ∧ p < 146 ^ 3 :=
  ⟨3112007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_147 : ∃ p : ℕ, p.Prime ∧ 147 ^ 3 - 147 < p ∧ p < 147 ^ 3 :=
  ⟨3176377, by norm_num, by norm_num, by norm_num⟩
private theorem exists_148 : ∃ p : ℕ, p.Prime ∧ 148 ^ 3 - 148 < p ∧ p < 148 ^ 3 :=
  ⟨3241657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_149 : ∃ p : ℕ, p.Prime ∧ 149 ^ 3 - 149 < p ∧ p < 149 ^ 3 :=
  ⟨3307807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_150 : ∃ p : ℕ, p.Prime ∧ 150 ^ 3 - 150 < p ∧ p < 150 ^ 3 :=
  ⟨3374867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_151 : ∃ p : ℕ, p.Prime ∧ 151 ^ 3 - 151 < p ∧ p < 151 ^ 3 :=
  ⟨3442807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_152 : ∃ p : ℕ, p.Prime ∧ 152 ^ 3 - 152 < p ∧ p < 152 ^ 3 :=
  ⟨3511667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_153 : ∃ p : ℕ, p.Prime ∧ 153 ^ 3 - 153 < p ∧ p < 153 ^ 3 :=
  ⟨3581429, by norm_num, by norm_num, by norm_num⟩
private theorem exists_154 : ∃ p : ℕ, p.Prime ∧ 154 ^ 3 - 154 < p ∧ p < 154 ^ 3 :=
  ⟨3652151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_155 : ∃ p : ℕ, p.Prime ∧ 155 ^ 3 - 155 < p ∧ p < 155 ^ 3 :=
  ⟨3723721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_156 : ∃ p : ℕ, p.Prime ∧ 156 ^ 3 - 156 < p ∧ p < 156 ^ 3 :=
  ⟨3796277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_157 : ∃ p : ℕ, p.Prime ∧ 157 ^ 3 - 157 < p ∧ p < 157 ^ 3 :=
  ⟨3869741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_158 : ∃ p : ℕ, p.Prime ∧ 158 ^ 3 - 158 < p ∧ p < 158 ^ 3 :=
  ⟨3944173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_159 : ∃ p : ℕ, p.Prime ∧ 159 ^ 3 - 159 < p ∧ p < 159 ^ 3 :=
  ⟨4019527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_160 : ∃ p : ℕ, p.Prime ∧ 160 ^ 3 - 160 < p ∧ p < 160 ^ 3 :=
  ⟨4095857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_161 : ∃ p : ℕ, p.Prime ∧ 161 ^ 3 - 161 < p ∧ p < 161 ^ 3 :=
  ⟨4173139, by norm_num, by norm_num, by norm_num⟩
private theorem exists_162 : ∃ p : ℕ, p.Prime ∧ 162 ^ 3 - 162 < p ∧ p < 162 ^ 3 :=
  ⟨4251397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_163 : ∃ p : ℕ, p.Prime ∧ 163 ^ 3 - 163 < p ∧ p < 163 ^ 3 :=
  ⟨4330589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_164 : ∃ p : ℕ, p.Prime ∧ 164 ^ 3 - 164 < p ∧ p < 164 ^ 3 :=
  ⟨4410787, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_15_34 (n : ℕ) (hlo : 15 ≤ n) (hhi : n ≤ 34) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
  · exact exists_33
  · exact exists_34
private theorem exists_block_35_54 (n : ℕ) (hlo : 35 ≤ n) (hhi : n ≤ 54) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
  · exact exists_53
  · exact exists_54
private theorem exists_block_55_74 (n : ℕ) (hlo : 55 ≤ n) (hhi : n ≤ 74) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
  · exact exists_73
  · exact exists_74
private theorem exists_block_75_94 (n : ℕ) (hlo : 75 ≤ n) (hhi : n ≤ 94) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
  · exact exists_93
  · exact exists_94
private theorem exists_block_95_114 (n : ℕ) (hlo : 95 ≤ n) (hhi : n ≤ 114) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
private theorem exists_block_115_134 (n : ℕ) (hlo : 115 ≤ n) (hhi : n ≤ 134) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
private theorem exists_block_135_154 (n : ℕ) (hlo : 135 ≤ n) (hhi : n ≤ 154) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
private theorem exists_block_155_164 (n : ℕ) (hlo : 155 ≤ n) (hhi : n ≤ 164) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  interval_cases n
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164

private theorem exists_of_range (n : ℕ) (hn : 14 < n) (hN : n ≤ 164) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3 := by
  rcases Nat.lt_or_ge n 35 with h35 | h35
  · exact exists_block_15_34 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h35)
  rcases Nat.lt_or_ge n 55 with h55 | h55
  · exact exists_block_35_54 n h35 (Nat.lt_succ_iff.mp h55)
  rcases Nat.lt_or_ge n 75 with h75 | h75
  · exact exists_block_55_74 n h55 (Nat.lt_succ_iff.mp h75)
  rcases Nat.lt_or_ge n 95 with h95 | h95
  · exact exists_block_75_94 n h75 (Nat.lt_succ_iff.mp h95)
  rcases Nat.lt_or_ge n 115 with h115 | h115
  · exact exists_block_95_114 n h95 (Nat.lt_succ_iff.mp h115)
  rcases Nat.lt_or_ge n 135 with h135 | h135
  · exact exists_block_115_134 n h115 (Nat.lt_succ_iff.mp h135)
  rcases Nat.lt_or_ge n 155 with h155 | h155
  · exact exists_block_135_154 n h135 (Nat.lt_succ_iff.mp h155)
  exact exists_block_155_164 n h155 hN

def H1 : Prop :=
  ∀ n : ℕ, 15 ≤ n → n ≤ 164 → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 164 < n → ∃ p : ℕ, p.Prime ∧ n ^ 3 - n < p ∧ p < n ^ 3

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a329931_R2_H1_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 164 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a329931_R2_H1_R1_H2_R1
