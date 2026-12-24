import OMAReductions.R_oeis_a066065_R1
import Mathlib

/-
  Explicit witnesses for primes p with 32 ≤ p ≤ 947 of H2 of oeis-a066065.R1; composite p are contradictory.
  The leftover is the same statement for primes p > 947.
-/

namespace OMA.R_oeis_a066065_R1_H2_R1

open OMA.S_oeis_a066065

private theorem exists_32 (hp : Nat.Prime 32) : ∃ q : ℕ, q.Prime ∧ q < 32 ∧ (concat 32 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_33 (hp : Nat.Prime 33) : ∃ q : ℕ, q.Prime ∧ q < 33 ∧ (concat 33 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_34 (hp : Nat.Prime 34) : ∃ q : ℕ, q.Prime ∧ q < 34 ∧ (concat 34 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_35 (hp : Nat.Prime 35) : ∃ q : ℕ, q.Prime ∧ q < 35 ∧ (concat 35 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_36 (hp : Nat.Prime 36) : ∃ q : ℕ, q.Prime ∧ q < 36 ∧ (concat 36 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_37 (hp : Nat.Prime 37) : ∃ q : ℕ, q.Prime ∧ q < 37 ∧ (concat 37 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_38 (hp : Nat.Prime 38) : ∃ q : ℕ, q.Prime ∧ q < 38 ∧ (concat 38 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_39 (hp : Nat.Prime 39) : ∃ q : ℕ, q.Prime ∧ q < 39 ∧ (concat 39 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_40 (hp : Nat.Prime 40) : ∃ q : ℕ, q.Prime ∧ q < 40 ∧ (concat 40 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_41 (hp : Nat.Prime 41) : ∃ q : ℕ, q.Prime ∧ q < 41 ∧ (concat 41 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_42 (hp : Nat.Prime 42) : ∃ q : ℕ, q.Prime ∧ q < 42 ∧ (concat 42 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_43 (hp : Nat.Prime 43) : ∃ q : ℕ, q.Prime ∧ q < 43 ∧ (concat 43 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_44 (hp : Nat.Prime 44) : ∃ q : ℕ, q.Prime ∧ q < 44 ∧ (concat 44 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_45 (hp : Nat.Prime 45) : ∃ q : ℕ, q.Prime ∧ q < 45 ∧ (concat 45 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_46 (hp : Nat.Prime 46) : ∃ q : ℕ, q.Prime ∧ q < 46 ∧ (concat 46 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_47 (hp : Nat.Prime 47) : ∃ q : ℕ, q.Prime ∧ q < 47 ∧ (concat 47 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_48 (hp : Nat.Prime 48) : ∃ q : ℕ, q.Prime ∧ q < 48 ∧ (concat 48 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_49 (hp : Nat.Prime 49) : ∃ q : ℕ, q.Prime ∧ q < 49 ∧ (concat 49 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_50 (hp : Nat.Prime 50) : ∃ q : ℕ, q.Prime ∧ q < 50 ∧ (concat 50 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_51 (hp : Nat.Prime 51) : ∃ q : ℕ, q.Prime ∧ q < 51 ∧ (concat 51 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_52 (hp : Nat.Prime 52) : ∃ q : ℕ, q.Prime ∧ q < 52 ∧ (concat 52 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_53 (hp : Nat.Prime 53) : ∃ q : ℕ, q.Prime ∧ q < 53 ∧ (concat 53 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_54 (hp : Nat.Prime 54) : ∃ q : ℕ, q.Prime ∧ q < 54 ∧ (concat 54 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_55 (hp : Nat.Prime 55) : ∃ q : ℕ, q.Prime ∧ q < 55 ∧ (concat 55 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_56 (hp : Nat.Prime 56) : ∃ q : ℕ, q.Prime ∧ q < 56 ∧ (concat 56 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_57 (hp : Nat.Prime 57) : ∃ q : ℕ, q.Prime ∧ q < 57 ∧ (concat 57 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_58 (hp : Nat.Prime 58) : ∃ q : ℕ, q.Prime ∧ q < 58 ∧ (concat 58 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_59 (hp : Nat.Prime 59) : ∃ q : ℕ, q.Prime ∧ q < 59 ∧ (concat 59 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_60 (hp : Nat.Prime 60) : ∃ q : ℕ, q.Prime ∧ q < 60 ∧ (concat 60 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_61 (hp : Nat.Prime 61) : ∃ q : ℕ, q.Prime ∧ q < 61 ∧ (concat 61 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_62 (hp : Nat.Prime 62) : ∃ q : ℕ, q.Prime ∧ q < 62 ∧ (concat 62 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_63 (hp : Nat.Prime 63) : ∃ q : ℕ, q.Prime ∧ q < 63 ∧ (concat 63 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_64 (hp : Nat.Prime 64) : ∃ q : ℕ, q.Prime ∧ q < 64 ∧ (concat 64 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_65 (hp : Nat.Prime 65) : ∃ q : ℕ, q.Prime ∧ q < 65 ∧ (concat 65 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_66 (hp : Nat.Prime 66) : ∃ q : ℕ, q.Prime ∧ q < 66 ∧ (concat 66 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_67 (hp : Nat.Prime 67) : ∃ q : ℕ, q.Prime ∧ q < 67 ∧ (concat 67 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_68 (hp : Nat.Prime 68) : ∃ q : ℕ, q.Prime ∧ q < 68 ∧ (concat 68 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_69 (hp : Nat.Prime 69) : ∃ q : ℕ, q.Prime ∧ q < 69 ∧ (concat 69 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_70 (hp : Nat.Prime 70) : ∃ q : ℕ, q.Prime ∧ q < 70 ∧ (concat 70 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_71 (hp : Nat.Prime 71) : ∃ q : ℕ, q.Prime ∧ q < 71 ∧ (concat 71 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_72 (hp : Nat.Prime 72) : ∃ q : ℕ, q.Prime ∧ q < 72 ∧ (concat 72 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_73 (hp : Nat.Prime 73) : ∃ q : ℕ, q.Prime ∧ q < 73 ∧ (concat 73 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_74 (hp : Nat.Prime 74) : ∃ q : ℕ, q.Prime ∧ q < 74 ∧ (concat 74 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_75 (hp : Nat.Prime 75) : ∃ q : ℕ, q.Prime ∧ q < 75 ∧ (concat 75 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_76 (hp : Nat.Prime 76) : ∃ q : ℕ, q.Prime ∧ q < 76 ∧ (concat 76 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_77 (hp : Nat.Prime 77) : ∃ q : ℕ, q.Prime ∧ q < 77 ∧ (concat 77 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_78 (hp : Nat.Prime 78) : ∃ q : ℕ, q.Prime ∧ q < 78 ∧ (concat 78 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_79 (hp : Nat.Prime 79) : ∃ q : ℕ, q.Prime ∧ q < 79 ∧ (concat 79 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_80 (hp : Nat.Prime 80) : ∃ q : ℕ, q.Prime ∧ q < 80 ∧ (concat 80 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_81 (hp : Nat.Prime 81) : ∃ q : ℕ, q.Prime ∧ q < 81 ∧ (concat 81 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_82 (hp : Nat.Prime 82) : ∃ q : ℕ, q.Prime ∧ q < 82 ∧ (concat 82 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_83 (hp : Nat.Prime 83) : ∃ q : ℕ, q.Prime ∧ q < 83 ∧ (concat 83 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_84 (hp : Nat.Prime 84) : ∃ q : ℕ, q.Prime ∧ q < 84 ∧ (concat 84 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_85 (hp : Nat.Prime 85) : ∃ q : ℕ, q.Prime ∧ q < 85 ∧ (concat 85 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_86 (hp : Nat.Prime 86) : ∃ q : ℕ, q.Prime ∧ q < 86 ∧ (concat 86 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_87 (hp : Nat.Prime 87) : ∃ q : ℕ, q.Prime ∧ q < 87 ∧ (concat 87 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_88 (hp : Nat.Prime 88) : ∃ q : ℕ, q.Prime ∧ q < 88 ∧ (concat 88 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_89 (hp : Nat.Prime 89) : ∃ q : ℕ, q.Prime ∧ q < 89 ∧ (concat 89 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_90 (hp : Nat.Prime 90) : ∃ q : ℕ, q.Prime ∧ q < 90 ∧ (concat 90 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_91 (hp : Nat.Prime 91) : ∃ q : ℕ, q.Prime ∧ q < 91 ∧ (concat 91 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_92 (hp : Nat.Prime 92) : ∃ q : ℕ, q.Prime ∧ q < 92 ∧ (concat 92 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_93 (hp : Nat.Prime 93) : ∃ q : ℕ, q.Prime ∧ q < 93 ∧ (concat 93 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_94 (hp : Nat.Prime 94) : ∃ q : ℕ, q.Prime ∧ q < 94 ∧ (concat 94 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_95 (hp : Nat.Prime 95) : ∃ q : ℕ, q.Prime ∧ q < 95 ∧ (concat 95 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_96 (hp : Nat.Prime 96) : ∃ q : ℕ, q.Prime ∧ q < 96 ∧ (concat 96 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_97 (hp : Nat.Prime 97) : ∃ q : ℕ, q.Prime ∧ q < 97 ∧ (concat 97 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_98 (hp : Nat.Prime 98) : ∃ q : ℕ, q.Prime ∧ q < 98 ∧ (concat 98 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_99 (hp : Nat.Prime 99) : ∃ q : ℕ, q.Prime ∧ q < 99 ∧ (concat 99 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_100 (hp : Nat.Prime 100) : ∃ q : ℕ, q.Prime ∧ q < 100 ∧ (concat 100 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_101 (hp : Nat.Prime 101) : ∃ q : ℕ, q.Prime ∧ q < 101 ∧ (concat 101 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_102 (hp : Nat.Prime 102) : ∃ q : ℕ, q.Prime ∧ q < 102 ∧ (concat 102 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_103 (hp : Nat.Prime 103) : ∃ q : ℕ, q.Prime ∧ q < 103 ∧ (concat 103 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_104 (hp : Nat.Prime 104) : ∃ q : ℕ, q.Prime ∧ q < 104 ∧ (concat 104 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_105 (hp : Nat.Prime 105) : ∃ q : ℕ, q.Prime ∧ q < 105 ∧ (concat 105 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_106 (hp : Nat.Prime 106) : ∃ q : ℕ, q.Prime ∧ q < 106 ∧ (concat 106 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_107 (hp : Nat.Prime 107) : ∃ q : ℕ, q.Prime ∧ q < 107 ∧ (concat 107 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_108 (hp : Nat.Prime 108) : ∃ q : ℕ, q.Prime ∧ q < 108 ∧ (concat 108 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_109 (hp : Nat.Prime 109) : ∃ q : ℕ, q.Prime ∧ q < 109 ∧ (concat 109 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_110 (hp : Nat.Prime 110) : ∃ q : ℕ, q.Prime ∧ q < 110 ∧ (concat 110 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_111 (hp : Nat.Prime 111) : ∃ q : ℕ, q.Prime ∧ q < 111 ∧ (concat 111 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_112 (hp : Nat.Prime 112) : ∃ q : ℕ, q.Prime ∧ q < 112 ∧ (concat 112 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_113 (hp : Nat.Prime 113) : ∃ q : ℕ, q.Prime ∧ q < 113 ∧ (concat 113 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_114 (hp : Nat.Prime 114) : ∃ q : ℕ, q.Prime ∧ q < 114 ∧ (concat 114 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_115 (hp : Nat.Prime 115) : ∃ q : ℕ, q.Prime ∧ q < 115 ∧ (concat 115 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_116 (hp : Nat.Prime 116) : ∃ q : ℕ, q.Prime ∧ q < 116 ∧ (concat 116 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_117 (hp : Nat.Prime 117) : ∃ q : ℕ, q.Prime ∧ q < 117 ∧ (concat 117 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_118 (hp : Nat.Prime 118) : ∃ q : ℕ, q.Prime ∧ q < 118 ∧ (concat 118 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_119 (hp : Nat.Prime 119) : ∃ q : ℕ, q.Prime ∧ q < 119 ∧ (concat 119 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_120 (hp : Nat.Prime 120) : ∃ q : ℕ, q.Prime ∧ q < 120 ∧ (concat 120 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_121 (hp : Nat.Prime 121) : ∃ q : ℕ, q.Prime ∧ q < 121 ∧ (concat 121 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_122 (hp : Nat.Prime 122) : ∃ q : ℕ, q.Prime ∧ q < 122 ∧ (concat 122 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_123 (hp : Nat.Prime 123) : ∃ q : ℕ, q.Prime ∧ q < 123 ∧ (concat 123 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_124 (hp : Nat.Prime 124) : ∃ q : ℕ, q.Prime ∧ q < 124 ∧ (concat 124 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_125 (hp : Nat.Prime 125) : ∃ q : ℕ, q.Prime ∧ q < 125 ∧ (concat 125 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_126 (hp : Nat.Prime 126) : ∃ q : ℕ, q.Prime ∧ q < 126 ∧ (concat 126 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_127 (hp : Nat.Prime 127) : ∃ q : ℕ, q.Prime ∧ q < 127 ∧ (concat 127 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_128 (hp : Nat.Prime 128) : ∃ q : ℕ, q.Prime ∧ q < 128 ∧ (concat 128 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_129 (hp : Nat.Prime 129) : ∃ q : ℕ, q.Prime ∧ q < 129 ∧ (concat 129 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_130 (hp : Nat.Prime 130) : ∃ q : ℕ, q.Prime ∧ q < 130 ∧ (concat 130 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_131 (hp : Nat.Prime 131) : ∃ q : ℕ, q.Prime ∧ q < 131 ∧ (concat 131 q).Prime :=
  ⟨47, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 47).length = 2 by decide]; norm_num⟩
private theorem exists_132 (hp : Nat.Prime 132) : ∃ q : ℕ, q.Prime ∧ q < 132 ∧ (concat 132 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_133 (hp : Nat.Prime 133) : ∃ q : ℕ, q.Prime ∧ q < 133 ∧ (concat 133 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_134 (hp : Nat.Prime 134) : ∃ q : ℕ, q.Prime ∧ q < 134 ∧ (concat 134 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_135 (hp : Nat.Prime 135) : ∃ q : ℕ, q.Prime ∧ q < 135 ∧ (concat 135 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_136 (hp : Nat.Prime 136) : ∃ q : ℕ, q.Prime ∧ q < 136 ∧ (concat 136 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_137 (hp : Nat.Prime 137) : ∃ q : ℕ, q.Prime ∧ q < 137 ∧ (concat 137 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_138 (hp : Nat.Prime 138) : ∃ q : ℕ, q.Prime ∧ q < 138 ∧ (concat 138 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_139 (hp : Nat.Prime 139) : ∃ q : ℕ, q.Prime ∧ q < 139 ∧ (concat 139 q).Prime :=
  ⟨13, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 13).length = 2 by decide]; norm_num⟩
private theorem exists_140 (hp : Nat.Prime 140) : ∃ q : ℕ, q.Prime ∧ q < 140 ∧ (concat 140 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_141 (hp : Nat.Prime 141) : ∃ q : ℕ, q.Prime ∧ q < 141 ∧ (concat 141 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_142 (hp : Nat.Prime 142) : ∃ q : ℕ, q.Prime ∧ q < 142 ∧ (concat 142 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_143 (hp : Nat.Prime 143) : ∃ q : ℕ, q.Prime ∧ q < 143 ∧ (concat 143 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_144 (hp : Nat.Prime 144) : ∃ q : ℕ, q.Prime ∧ q < 144 ∧ (concat 144 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_145 (hp : Nat.Prime 145) : ∃ q : ℕ, q.Prime ∧ q < 145 ∧ (concat 145 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_146 (hp : Nat.Prime 146) : ∃ q : ℕ, q.Prime ∧ q < 146 ∧ (concat 146 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_147 (hp : Nat.Prime 147) : ∃ q : ℕ, q.Prime ∧ q < 147 ∧ (concat 147 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_148 (hp : Nat.Prime 148) : ∃ q : ℕ, q.Prime ∧ q < 148 ∧ (concat 148 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_149 (hp : Nat.Prime 149) : ∃ q : ℕ, q.Prime ∧ q < 149 ∧ (concat 149 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_150 (hp : Nat.Prime 150) : ∃ q : ℕ, q.Prime ∧ q < 150 ∧ (concat 150 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_151 (hp : Nat.Prime 151) : ∃ q : ℕ, q.Prime ∧ q < 151 ∧ (concat 151 q).Prime :=
  ⟨31, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 31).length = 2 by decide]; norm_num⟩
private theorem exists_152 (hp : Nat.Prime 152) : ∃ q : ℕ, q.Prime ∧ q < 152 ∧ (concat 152 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_153 (hp : Nat.Prime 153) : ∃ q : ℕ, q.Prime ∧ q < 153 ∧ (concat 153 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_154 (hp : Nat.Prime 154) : ∃ q : ℕ, q.Prime ∧ q < 154 ∧ (concat 154 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_155 (hp : Nat.Prime 155) : ∃ q : ℕ, q.Prime ∧ q < 155 ∧ (concat 155 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_156 (hp : Nat.Prime 156) : ∃ q : ℕ, q.Prime ∧ q < 156 ∧ (concat 156 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_157 (hp : Nat.Prime 157) : ∃ q : ℕ, q.Prime ∧ q < 157 ∧ (concat 157 q).Prime :=
  ⟨31, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 31).length = 2 by decide]; norm_num⟩
private theorem exists_158 (hp : Nat.Prime 158) : ∃ q : ℕ, q.Prime ∧ q < 158 ∧ (concat 158 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_159 (hp : Nat.Prime 159) : ∃ q : ℕ, q.Prime ∧ q < 159 ∧ (concat 159 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_160 (hp : Nat.Prime 160) : ∃ q : ℕ, q.Prime ∧ q < 160 ∧ (concat 160 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_161 (hp : Nat.Prime 161) : ∃ q : ℕ, q.Prime ∧ q < 161 ∧ (concat 161 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_162 (hp : Nat.Prime 162) : ∃ q : ℕ, q.Prime ∧ q < 162 ∧ (concat 162 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_163 (hp : Nat.Prime 163) : ∃ q : ℕ, q.Prime ∧ q < 163 ∧ (concat 163 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_164 (hp : Nat.Prime 164) : ∃ q : ℕ, q.Prime ∧ q < 164 ∧ (concat 164 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_165 (hp : Nat.Prime 165) : ∃ q : ℕ, q.Prime ∧ q < 165 ∧ (concat 165 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_166 (hp : Nat.Prime 166) : ∃ q : ℕ, q.Prime ∧ q < 166 ∧ (concat 166 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_167 (hp : Nat.Prime 167) : ∃ q : ℕ, q.Prime ∧ q < 167 ∧ (concat 167 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_168 (hp : Nat.Prime 168) : ∃ q : ℕ, q.Prime ∧ q < 168 ∧ (concat 168 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_169 (hp : Nat.Prime 169) : ∃ q : ℕ, q.Prime ∧ q < 169 ∧ (concat 169 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_170 (hp : Nat.Prime 170) : ∃ q : ℕ, q.Prime ∧ q < 170 ∧ (concat 170 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_171 (hp : Nat.Prime 171) : ∃ q : ℕ, q.Prime ∧ q < 171 ∧ (concat 171 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_172 (hp : Nat.Prime 172) : ∃ q : ℕ, q.Prime ∧ q < 172 ∧ (concat 172 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_173 (hp : Nat.Prime 173) : ∃ q : ℕ, q.Prime ∧ q < 173 ∧ (concat 173 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_174 (hp : Nat.Prime 174) : ∃ q : ℕ, q.Prime ∧ q < 174 ∧ (concat 174 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_175 (hp : Nat.Prime 175) : ∃ q : ℕ, q.Prime ∧ q < 175 ∧ (concat 175 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_176 (hp : Nat.Prime 176) : ∃ q : ℕ, q.Prime ∧ q < 176 ∧ (concat 176 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_177 (hp : Nat.Prime 177) : ∃ q : ℕ, q.Prime ∧ q < 177 ∧ (concat 177 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_178 (hp : Nat.Prime 178) : ∃ q : ℕ, q.Prime ∧ q < 178 ∧ (concat 178 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_179 (hp : Nat.Prime 179) : ∃ q : ℕ, q.Prime ∧ q < 179 ∧ (concat 179 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_180 (hp : Nat.Prime 180) : ∃ q : ℕ, q.Prime ∧ q < 180 ∧ (concat 180 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_181 (hp : Nat.Prime 181) : ∃ q : ℕ, q.Prime ∧ q < 181 ∧ (concat 181 q).Prime :=
  ⟨19, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 19).length = 2 by decide]; norm_num⟩
private theorem exists_182 (hp : Nat.Prime 182) : ∃ q : ℕ, q.Prime ∧ q < 182 ∧ (concat 182 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_183 (hp : Nat.Prime 183) : ∃ q : ℕ, q.Prime ∧ q < 183 ∧ (concat 183 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_184 (hp : Nat.Prime 184) : ∃ q : ℕ, q.Prime ∧ q < 184 ∧ (concat 184 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_185 (hp : Nat.Prime 185) : ∃ q : ℕ, q.Prime ∧ q < 185 ∧ (concat 185 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_186 (hp : Nat.Prime 186) : ∃ q : ℕ, q.Prime ∧ q < 186 ∧ (concat 186 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_187 (hp : Nat.Prime 187) : ∃ q : ℕ, q.Prime ∧ q < 187 ∧ (concat 187 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_188 (hp : Nat.Prime 188) : ∃ q : ℕ, q.Prime ∧ q < 188 ∧ (concat 188 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_189 (hp : Nat.Prime 189) : ∃ q : ℕ, q.Prime ∧ q < 189 ∧ (concat 189 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_190 (hp : Nat.Prime 190) : ∃ q : ℕ, q.Prime ∧ q < 190 ∧ (concat 190 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_191 (hp : Nat.Prime 191) : ∃ q : ℕ, q.Prime ∧ q < 191 ∧ (concat 191 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_192 (hp : Nat.Prime 192) : ∃ q : ℕ, q.Prime ∧ q < 192 ∧ (concat 192 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_193 (hp : Nat.Prime 193) : ∃ q : ℕ, q.Prime ∧ q < 193 ∧ (concat 193 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_194 (hp : Nat.Prime 194) : ∃ q : ℕ, q.Prime ∧ q < 194 ∧ (concat 194 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_195 (hp : Nat.Prime 195) : ∃ q : ℕ, q.Prime ∧ q < 195 ∧ (concat 195 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_196 (hp : Nat.Prime 196) : ∃ q : ℕ, q.Prime ∧ q < 196 ∧ (concat 196 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_197 (hp : Nat.Prime 197) : ∃ q : ℕ, q.Prime ∧ q < 197 ∧ (concat 197 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_198 (hp : Nat.Prime 198) : ∃ q : ℕ, q.Prime ∧ q < 198 ∧ (concat 198 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_199 (hp : Nat.Prime 199) : ∃ q : ℕ, q.Prime ∧ q < 199 ∧ (concat 199 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_200 (hp : Nat.Prime 200) : ∃ q : ℕ, q.Prime ∧ q < 200 ∧ (concat 200 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_201 (hp : Nat.Prime 201) : ∃ q : ℕ, q.Prime ∧ q < 201 ∧ (concat 201 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_202 (hp : Nat.Prime 202) : ∃ q : ℕ, q.Prime ∧ q < 202 ∧ (concat 202 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_203 (hp : Nat.Prime 203) : ∃ q : ℕ, q.Prime ∧ q < 203 ∧ (concat 203 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_204 (hp : Nat.Prime 204) : ∃ q : ℕ, q.Prime ∧ q < 204 ∧ (concat 204 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_205 (hp : Nat.Prime 205) : ∃ q : ℕ, q.Prime ∧ q < 205 ∧ (concat 205 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_206 (hp : Nat.Prime 206) : ∃ q : ℕ, q.Prime ∧ q < 206 ∧ (concat 206 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_207 (hp : Nat.Prime 207) : ∃ q : ℕ, q.Prime ∧ q < 207 ∧ (concat 207 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_208 (hp : Nat.Prime 208) : ∃ q : ℕ, q.Prime ∧ q < 208 ∧ (concat 208 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_209 (hp : Nat.Prime 209) : ∃ q : ℕ, q.Prime ∧ q < 209 ∧ (concat 209 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_210 (hp : Nat.Prime 210) : ∃ q : ℕ, q.Prime ∧ q < 210 ∧ (concat 210 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_211 (hp : Nat.Prime 211) : ∃ q : ℕ, q.Prime ∧ q < 211 ∧ (concat 211 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_212 (hp : Nat.Prime 212) : ∃ q : ℕ, q.Prime ∧ q < 212 ∧ (concat 212 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_213 (hp : Nat.Prime 213) : ∃ q : ℕ, q.Prime ∧ q < 213 ∧ (concat 213 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_214 (hp : Nat.Prime 214) : ∃ q : ℕ, q.Prime ∧ q < 214 ∧ (concat 214 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_215 (hp : Nat.Prime 215) : ∃ q : ℕ, q.Prime ∧ q < 215 ∧ (concat 215 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_216 (hp : Nat.Prime 216) : ∃ q : ℕ, q.Prime ∧ q < 216 ∧ (concat 216 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_217 (hp : Nat.Prime 217) : ∃ q : ℕ, q.Prime ∧ q < 217 ∧ (concat 217 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_218 (hp : Nat.Prime 218) : ∃ q : ℕ, q.Prime ∧ q < 218 ∧ (concat 218 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_219 (hp : Nat.Prime 219) : ∃ q : ℕ, q.Prime ∧ q < 219 ∧ (concat 219 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_220 (hp : Nat.Prime 220) : ∃ q : ℕ, q.Prime ∧ q < 220 ∧ (concat 220 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_221 (hp : Nat.Prime 221) : ∃ q : ℕ, q.Prime ∧ q < 221 ∧ (concat 221 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_222 (hp : Nat.Prime 222) : ∃ q : ℕ, q.Prime ∧ q < 222 ∧ (concat 222 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_223 (hp : Nat.Prime 223) : ∃ q : ℕ, q.Prime ∧ q < 223 ∧ (concat 223 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_224 (hp : Nat.Prime 224) : ∃ q : ℕ, q.Prime ∧ q < 224 ∧ (concat 224 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_225 (hp : Nat.Prime 225) : ∃ q : ℕ, q.Prime ∧ q < 225 ∧ (concat 225 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_226 (hp : Nat.Prime 226) : ∃ q : ℕ, q.Prime ∧ q < 226 ∧ (concat 226 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_227 (hp : Nat.Prime 227) : ∃ q : ℕ, q.Prime ∧ q < 227 ∧ (concat 227 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_228 (hp : Nat.Prime 228) : ∃ q : ℕ, q.Prime ∧ q < 228 ∧ (concat 228 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_229 (hp : Nat.Prime 229) : ∃ q : ℕ, q.Prime ∧ q < 229 ∧ (concat 229 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_230 (hp : Nat.Prime 230) : ∃ q : ℕ, q.Prime ∧ q < 230 ∧ (concat 230 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_231 (hp : Nat.Prime 231) : ∃ q : ℕ, q.Prime ∧ q < 231 ∧ (concat 231 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_232 (hp : Nat.Prime 232) : ∃ q : ℕ, q.Prime ∧ q < 232 ∧ (concat 232 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_233 (hp : Nat.Prime 233) : ∃ q : ℕ, q.Prime ∧ q < 233 ∧ (concat 233 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_234 (hp : Nat.Prime 234) : ∃ q : ℕ, q.Prime ∧ q < 234 ∧ (concat 234 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_235 (hp : Nat.Prime 235) : ∃ q : ℕ, q.Prime ∧ q < 235 ∧ (concat 235 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_236 (hp : Nat.Prime 236) : ∃ q : ℕ, q.Prime ∧ q < 236 ∧ (concat 236 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_237 (hp : Nat.Prime 237) : ∃ q : ℕ, q.Prime ∧ q < 237 ∧ (concat 237 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_238 (hp : Nat.Prime 238) : ∃ q : ℕ, q.Prime ∧ q < 238 ∧ (concat 238 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_239 (hp : Nat.Prime 239) : ∃ q : ℕ, q.Prime ∧ q < 239 ∧ (concat 239 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_240 (hp : Nat.Prime 240) : ∃ q : ℕ, q.Prime ∧ q < 240 ∧ (concat 240 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_241 (hp : Nat.Prime 241) : ∃ q : ℕ, q.Prime ∧ q < 241 ∧ (concat 241 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_242 (hp : Nat.Prime 242) : ∃ q : ℕ, q.Prime ∧ q < 242 ∧ (concat 242 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_243 (hp : Nat.Prime 243) : ∃ q : ℕ, q.Prime ∧ q < 243 ∧ (concat 243 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_244 (hp : Nat.Prime 244) : ∃ q : ℕ, q.Prime ∧ q < 244 ∧ (concat 244 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_245 (hp : Nat.Prime 245) : ∃ q : ℕ, q.Prime ∧ q < 245 ∧ (concat 245 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_246 (hp : Nat.Prime 246) : ∃ q : ℕ, q.Prime ∧ q < 246 ∧ (concat 246 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_247 (hp : Nat.Prime 247) : ∃ q : ℕ, q.Prime ∧ q < 247 ∧ (concat 247 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_248 (hp : Nat.Prime 248) : ∃ q : ℕ, q.Prime ∧ q < 248 ∧ (concat 248 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_249 (hp : Nat.Prime 249) : ∃ q : ℕ, q.Prime ∧ q < 249 ∧ (concat 249 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_250 (hp : Nat.Prime 250) : ∃ q : ℕ, q.Prime ∧ q < 250 ∧ (concat 250 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_251 (hp : Nat.Prime 251) : ∃ q : ℕ, q.Prime ∧ q < 251 ∧ (concat 251 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_252 (hp : Nat.Prime 252) : ∃ q : ℕ, q.Prime ∧ q < 252 ∧ (concat 252 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_253 (hp : Nat.Prime 253) : ∃ q : ℕ, q.Prime ∧ q < 253 ∧ (concat 253 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_254 (hp : Nat.Prime 254) : ∃ q : ℕ, q.Prime ∧ q < 254 ∧ (concat 254 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_255 (hp : Nat.Prime 255) : ∃ q : ℕ, q.Prime ∧ q < 255 ∧ (concat 255 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_256 (hp : Nat.Prime 256) : ∃ q : ℕ, q.Prime ∧ q < 256 ∧ (concat 256 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_257 (hp : Nat.Prime 257) : ∃ q : ℕ, q.Prime ∧ q < 257 ∧ (concat 257 q).Prime :=
  ⟨17, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 17).length = 2 by decide]; norm_num⟩
private theorem exists_258 (hp : Nat.Prime 258) : ∃ q : ℕ, q.Prime ∧ q < 258 ∧ (concat 258 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_259 (hp : Nat.Prime 259) : ∃ q : ℕ, q.Prime ∧ q < 259 ∧ (concat 259 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_260 (hp : Nat.Prime 260) : ∃ q : ℕ, q.Prime ∧ q < 260 ∧ (concat 260 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_261 (hp : Nat.Prime 261) : ∃ q : ℕ, q.Prime ∧ q < 261 ∧ (concat 261 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_262 (hp : Nat.Prime 262) : ∃ q : ℕ, q.Prime ∧ q < 262 ∧ (concat 262 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_263 (hp : Nat.Prime 263) : ∃ q : ℕ, q.Prime ∧ q < 263 ∧ (concat 263 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_264 (hp : Nat.Prime 264) : ∃ q : ℕ, q.Prime ∧ q < 264 ∧ (concat 264 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_265 (hp : Nat.Prime 265) : ∃ q : ℕ, q.Prime ∧ q < 265 ∧ (concat 265 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_266 (hp : Nat.Prime 266) : ∃ q : ℕ, q.Prime ∧ q < 266 ∧ (concat 266 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_267 (hp : Nat.Prime 267) : ∃ q : ℕ, q.Prime ∧ q < 267 ∧ (concat 267 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_268 (hp : Nat.Prime 268) : ∃ q : ℕ, q.Prime ∧ q < 268 ∧ (concat 268 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_269 (hp : Nat.Prime 269) : ∃ q : ℕ, q.Prime ∧ q < 269 ∧ (concat 269 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_270 (hp : Nat.Prime 270) : ∃ q : ℕ, q.Prime ∧ q < 270 ∧ (concat 270 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_271 (hp : Nat.Prime 271) : ∃ q : ℕ, q.Prime ∧ q < 271 ∧ (concat 271 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_272 (hp : Nat.Prime 272) : ∃ q : ℕ, q.Prime ∧ q < 272 ∧ (concat 272 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_273 (hp : Nat.Prime 273) : ∃ q : ℕ, q.Prime ∧ q < 273 ∧ (concat 273 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_274 (hp : Nat.Prime 274) : ∃ q : ℕ, q.Prime ∧ q < 274 ∧ (concat 274 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_275 (hp : Nat.Prime 275) : ∃ q : ℕ, q.Prime ∧ q < 275 ∧ (concat 275 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_276 (hp : Nat.Prime 276) : ∃ q : ℕ, q.Prime ∧ q < 276 ∧ (concat 276 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_277 (hp : Nat.Prime 277) : ∃ q : ℕ, q.Prime ∧ q < 277 ∧ (concat 277 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_278 (hp : Nat.Prime 278) : ∃ q : ℕ, q.Prime ∧ q < 278 ∧ (concat 278 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_279 (hp : Nat.Prime 279) : ∃ q : ℕ, q.Prime ∧ q < 279 ∧ (concat 279 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_280 (hp : Nat.Prime 280) : ∃ q : ℕ, q.Prime ∧ q < 280 ∧ (concat 280 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_281 (hp : Nat.Prime 281) : ∃ q : ℕ, q.Prime ∧ q < 281 ∧ (concat 281 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_282 (hp : Nat.Prime 282) : ∃ q : ℕ, q.Prime ∧ q < 282 ∧ (concat 282 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_283 (hp : Nat.Prime 283) : ∃ q : ℕ, q.Prime ∧ q < 283 ∧ (concat 283 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_284 (hp : Nat.Prime 284) : ∃ q : ℕ, q.Prime ∧ q < 284 ∧ (concat 284 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_285 (hp : Nat.Prime 285) : ∃ q : ℕ, q.Prime ∧ q < 285 ∧ (concat 285 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_286 (hp : Nat.Prime 286) : ∃ q : ℕ, q.Prime ∧ q < 286 ∧ (concat 286 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_287 (hp : Nat.Prime 287) : ∃ q : ℕ, q.Prime ∧ q < 287 ∧ (concat 287 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_288 (hp : Nat.Prime 288) : ∃ q : ℕ, q.Prime ∧ q < 288 ∧ (concat 288 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_289 (hp : Nat.Prime 289) : ∃ q : ℕ, q.Prime ∧ q < 289 ∧ (concat 289 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_290 (hp : Nat.Prime 290) : ∃ q : ℕ, q.Prime ∧ q < 290 ∧ (concat 290 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_291 (hp : Nat.Prime 291) : ∃ q : ℕ, q.Prime ∧ q < 291 ∧ (concat 291 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_292 (hp : Nat.Prime 292) : ∃ q : ℕ, q.Prime ∧ q < 292 ∧ (concat 292 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_293 (hp : Nat.Prime 293) : ∃ q : ℕ, q.Prime ∧ q < 293 ∧ (concat 293 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_294 (hp : Nat.Prime 294) : ∃ q : ℕ, q.Prime ∧ q < 294 ∧ (concat 294 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_295 (hp : Nat.Prime 295) : ∃ q : ℕ, q.Prime ∧ q < 295 ∧ (concat 295 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_296 (hp : Nat.Prime 296) : ∃ q : ℕ, q.Prime ∧ q < 296 ∧ (concat 296 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_297 (hp : Nat.Prime 297) : ∃ q : ℕ, q.Prime ∧ q < 297 ∧ (concat 297 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_298 (hp : Nat.Prime 298) : ∃ q : ℕ, q.Prime ∧ q < 298 ∧ (concat 298 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_299 (hp : Nat.Prime 299) : ∃ q : ℕ, q.Prime ∧ q < 299 ∧ (concat 299 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_300 (hp : Nat.Prime 300) : ∃ q : ℕ, q.Prime ∧ q < 300 ∧ (concat 300 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_301 (hp : Nat.Prime 301) : ∃ q : ℕ, q.Prime ∧ q < 301 ∧ (concat 301 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_302 (hp : Nat.Prime 302) : ∃ q : ℕ, q.Prime ∧ q < 302 ∧ (concat 302 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_303 (hp : Nat.Prime 303) : ∃ q : ℕ, q.Prime ∧ q < 303 ∧ (concat 303 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_304 (hp : Nat.Prime 304) : ∃ q : ℕ, q.Prime ∧ q < 304 ∧ (concat 304 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_305 (hp : Nat.Prime 305) : ∃ q : ℕ, q.Prime ∧ q < 305 ∧ (concat 305 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_306 (hp : Nat.Prime 306) : ∃ q : ℕ, q.Prime ∧ q < 306 ∧ (concat 306 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_307 (hp : Nat.Prime 307) : ∃ q : ℕ, q.Prime ∧ q < 307 ∧ (concat 307 q).Prime :=
  ⟨13, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 13).length = 2 by decide]; norm_num⟩
private theorem exists_308 (hp : Nat.Prime 308) : ∃ q : ℕ, q.Prime ∧ q < 308 ∧ (concat 308 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_309 (hp : Nat.Prime 309) : ∃ q : ℕ, q.Prime ∧ q < 309 ∧ (concat 309 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_310 (hp : Nat.Prime 310) : ∃ q : ℕ, q.Prime ∧ q < 310 ∧ (concat 310 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_311 (hp : Nat.Prime 311) : ∃ q : ℕ, q.Prime ∧ q < 311 ∧ (concat 311 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_312 (hp : Nat.Prime 312) : ∃ q : ℕ, q.Prime ∧ q < 312 ∧ (concat 312 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_313 (hp : Nat.Prime 313) : ∃ q : ℕ, q.Prime ∧ q < 313 ∧ (concat 313 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_314 (hp : Nat.Prime 314) : ∃ q : ℕ, q.Prime ∧ q < 314 ∧ (concat 314 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_315 (hp : Nat.Prime 315) : ∃ q : ℕ, q.Prime ∧ q < 315 ∧ (concat 315 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_316 (hp : Nat.Prime 316) : ∃ q : ℕ, q.Prime ∧ q < 316 ∧ (concat 316 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_317 (hp : Nat.Prime 317) : ∃ q : ℕ, q.Prime ∧ q < 317 ∧ (concat 317 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_318 (hp : Nat.Prime 318) : ∃ q : ℕ, q.Prime ∧ q < 318 ∧ (concat 318 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_319 (hp : Nat.Prime 319) : ∃ q : ℕ, q.Prime ∧ q < 319 ∧ (concat 319 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_320 (hp : Nat.Prime 320) : ∃ q : ℕ, q.Prime ∧ q < 320 ∧ (concat 320 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_321 (hp : Nat.Prime 321) : ∃ q : ℕ, q.Prime ∧ q < 321 ∧ (concat 321 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_322 (hp : Nat.Prime 322) : ∃ q : ℕ, q.Prime ∧ q < 322 ∧ (concat 322 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_323 (hp : Nat.Prime 323) : ∃ q : ℕ, q.Prime ∧ q < 323 ∧ (concat 323 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_324 (hp : Nat.Prime 324) : ∃ q : ℕ, q.Prime ∧ q < 324 ∧ (concat 324 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_325 (hp : Nat.Prime 325) : ∃ q : ℕ, q.Prime ∧ q < 325 ∧ (concat 325 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_326 (hp : Nat.Prime 326) : ∃ q : ℕ, q.Prime ∧ q < 326 ∧ (concat 326 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_327 (hp : Nat.Prime 327) : ∃ q : ℕ, q.Prime ∧ q < 327 ∧ (concat 327 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_328 (hp : Nat.Prime 328) : ∃ q : ℕ, q.Prime ∧ q < 328 ∧ (concat 328 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_329 (hp : Nat.Prime 329) : ∃ q : ℕ, q.Prime ∧ q < 329 ∧ (concat 329 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_330 (hp : Nat.Prime 330) : ∃ q : ℕ, q.Prime ∧ q < 330 ∧ (concat 330 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_331 (hp : Nat.Prime 331) : ∃ q : ℕ, q.Prime ∧ q < 331 ∧ (concat 331 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_332 (hp : Nat.Prime 332) : ∃ q : ℕ, q.Prime ∧ q < 332 ∧ (concat 332 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_333 (hp : Nat.Prime 333) : ∃ q : ℕ, q.Prime ∧ q < 333 ∧ (concat 333 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_334 (hp : Nat.Prime 334) : ∃ q : ℕ, q.Prime ∧ q < 334 ∧ (concat 334 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_335 (hp : Nat.Prime 335) : ∃ q : ℕ, q.Prime ∧ q < 335 ∧ (concat 335 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_336 (hp : Nat.Prime 336) : ∃ q : ℕ, q.Prime ∧ q < 336 ∧ (concat 336 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_337 (hp : Nat.Prime 337) : ∃ q : ℕ, q.Prime ∧ q < 337 ∧ (concat 337 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_338 (hp : Nat.Prime 338) : ∃ q : ℕ, q.Prime ∧ q < 338 ∧ (concat 338 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_339 (hp : Nat.Prime 339) : ∃ q : ℕ, q.Prime ∧ q < 339 ∧ (concat 339 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_340 (hp : Nat.Prime 340) : ∃ q : ℕ, q.Prime ∧ q < 340 ∧ (concat 340 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_341 (hp : Nat.Prime 341) : ∃ q : ℕ, q.Prime ∧ q < 341 ∧ (concat 341 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_342 (hp : Nat.Prime 342) : ∃ q : ℕ, q.Prime ∧ q < 342 ∧ (concat 342 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_343 (hp : Nat.Prime 343) : ∃ q : ℕ, q.Prime ∧ q < 343 ∧ (concat 343 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_344 (hp : Nat.Prime 344) : ∃ q : ℕ, q.Prime ∧ q < 344 ∧ (concat 344 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_345 (hp : Nat.Prime 345) : ∃ q : ℕ, q.Prime ∧ q < 345 ∧ (concat 345 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_346 (hp : Nat.Prime 346) : ∃ q : ℕ, q.Prime ∧ q < 346 ∧ (concat 346 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_347 (hp : Nat.Prime 347) : ∃ q : ℕ, q.Prime ∧ q < 347 ∧ (concat 347 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_348 (hp : Nat.Prime 348) : ∃ q : ℕ, q.Prime ∧ q < 348 ∧ (concat 348 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_349 (hp : Nat.Prime 349) : ∃ q : ℕ, q.Prime ∧ q < 349 ∧ (concat 349 q).Prime :=
  ⟨13, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 13).length = 2 by decide]; norm_num⟩
private theorem exists_350 (hp : Nat.Prime 350) : ∃ q : ℕ, q.Prime ∧ q < 350 ∧ (concat 350 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_351 (hp : Nat.Prime 351) : ∃ q : ℕ, q.Prime ∧ q < 351 ∧ (concat 351 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_352 (hp : Nat.Prime 352) : ∃ q : ℕ, q.Prime ∧ q < 352 ∧ (concat 352 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_353 (hp : Nat.Prime 353) : ∃ q : ℕ, q.Prime ∧ q < 353 ∧ (concat 353 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_354 (hp : Nat.Prime 354) : ∃ q : ℕ, q.Prime ∧ q < 354 ∧ (concat 354 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_355 (hp : Nat.Prime 355) : ∃ q : ℕ, q.Prime ∧ q < 355 ∧ (concat 355 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_356 (hp : Nat.Prime 356) : ∃ q : ℕ, q.Prime ∧ q < 356 ∧ (concat 356 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_357 (hp : Nat.Prime 357) : ∃ q : ℕ, q.Prime ∧ q < 357 ∧ (concat 357 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_358 (hp : Nat.Prime 358) : ∃ q : ℕ, q.Prime ∧ q < 358 ∧ (concat 358 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_359 (hp : Nat.Prime 359) : ∃ q : ℕ, q.Prime ∧ q < 359 ∧ (concat 359 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_360 (hp : Nat.Prime 360) : ∃ q : ℕ, q.Prime ∧ q < 360 ∧ (concat 360 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_361 (hp : Nat.Prime 361) : ∃ q : ℕ, q.Prime ∧ q < 361 ∧ (concat 361 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_362 (hp : Nat.Prime 362) : ∃ q : ℕ, q.Prime ∧ q < 362 ∧ (concat 362 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_363 (hp : Nat.Prime 363) : ∃ q : ℕ, q.Prime ∧ q < 363 ∧ (concat 363 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_364 (hp : Nat.Prime 364) : ∃ q : ℕ, q.Prime ∧ q < 364 ∧ (concat 364 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_365 (hp : Nat.Prime 365) : ∃ q : ℕ, q.Prime ∧ q < 365 ∧ (concat 365 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_366 (hp : Nat.Prime 366) : ∃ q : ℕ, q.Prime ∧ q < 366 ∧ (concat 366 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_367 (hp : Nat.Prime 367) : ∃ q : ℕ, q.Prime ∧ q < 367 ∧ (concat 367 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_368 (hp : Nat.Prime 368) : ∃ q : ℕ, q.Prime ∧ q < 368 ∧ (concat 368 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_369 (hp : Nat.Prime 369) : ∃ q : ℕ, q.Prime ∧ q < 369 ∧ (concat 369 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_370 (hp : Nat.Prime 370) : ∃ q : ℕ, q.Prime ∧ q < 370 ∧ (concat 370 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_371 (hp : Nat.Prime 371) : ∃ q : ℕ, q.Prime ∧ q < 371 ∧ (concat 371 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_372 (hp : Nat.Prime 372) : ∃ q : ℕ, q.Prime ∧ q < 372 ∧ (concat 372 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_373 (hp : Nat.Prime 373) : ∃ q : ℕ, q.Prime ∧ q < 373 ∧ (concat 373 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_374 (hp : Nat.Prime 374) : ∃ q : ℕ, q.Prime ∧ q < 374 ∧ (concat 374 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_375 (hp : Nat.Prime 375) : ∃ q : ℕ, q.Prime ∧ q < 375 ∧ (concat 375 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_376 (hp : Nat.Prime 376) : ∃ q : ℕ, q.Prime ∧ q < 376 ∧ (concat 376 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_377 (hp : Nat.Prime 377) : ∃ q : ℕ, q.Prime ∧ q < 377 ∧ (concat 377 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_378 (hp : Nat.Prime 378) : ∃ q : ℕ, q.Prime ∧ q < 378 ∧ (concat 378 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_379 (hp : Nat.Prime 379) : ∃ q : ℕ, q.Prime ∧ q < 379 ∧ (concat 379 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_380 (hp : Nat.Prime 380) : ∃ q : ℕ, q.Prime ∧ q < 380 ∧ (concat 380 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_381 (hp : Nat.Prime 381) : ∃ q : ℕ, q.Prime ∧ q < 381 ∧ (concat 381 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_382 (hp : Nat.Prime 382) : ∃ q : ℕ, q.Prime ∧ q < 382 ∧ (concat 382 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_383 (hp : Nat.Prime 383) : ∃ q : ℕ, q.Prime ∧ q < 383 ∧ (concat 383 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_384 (hp : Nat.Prime 384) : ∃ q : ℕ, q.Prime ∧ q < 384 ∧ (concat 384 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_385 (hp : Nat.Prime 385) : ∃ q : ℕ, q.Prime ∧ q < 385 ∧ (concat 385 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_386 (hp : Nat.Prime 386) : ∃ q : ℕ, q.Prime ∧ q < 386 ∧ (concat 386 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_387 (hp : Nat.Prime 387) : ∃ q : ℕ, q.Prime ∧ q < 387 ∧ (concat 387 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_388 (hp : Nat.Prime 388) : ∃ q : ℕ, q.Prime ∧ q < 388 ∧ (concat 388 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_389 (hp : Nat.Prime 389) : ∃ q : ℕ, q.Prime ∧ q < 389 ∧ (concat 389 q).Prime :=
  ⟨17, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 17).length = 2 by decide]; norm_num⟩
private theorem exists_390 (hp : Nat.Prime 390) : ∃ q : ℕ, q.Prime ∧ q < 390 ∧ (concat 390 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_391 (hp : Nat.Prime 391) : ∃ q : ℕ, q.Prime ∧ q < 391 ∧ (concat 391 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_392 (hp : Nat.Prime 392) : ∃ q : ℕ, q.Prime ∧ q < 392 ∧ (concat 392 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_393 (hp : Nat.Prime 393) : ∃ q : ℕ, q.Prime ∧ q < 393 ∧ (concat 393 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_394 (hp : Nat.Prime 394) : ∃ q : ℕ, q.Prime ∧ q < 394 ∧ (concat 394 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_395 (hp : Nat.Prime 395) : ∃ q : ℕ, q.Prime ∧ q < 395 ∧ (concat 395 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_396 (hp : Nat.Prime 396) : ∃ q : ℕ, q.Prime ∧ q < 396 ∧ (concat 396 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_397 (hp : Nat.Prime 397) : ∃ q : ℕ, q.Prime ∧ q < 397 ∧ (concat 397 q).Prime :=
  ⟨19, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 19).length = 2 by decide]; norm_num⟩
private theorem exists_398 (hp : Nat.Prime 398) : ∃ q : ℕ, q.Prime ∧ q < 398 ∧ (concat 398 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_399 (hp : Nat.Prime 399) : ∃ q : ℕ, q.Prime ∧ q < 399 ∧ (concat 399 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_400 (hp : Nat.Prime 400) : ∃ q : ℕ, q.Prime ∧ q < 400 ∧ (concat 400 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_401 (hp : Nat.Prime 401) : ∃ q : ℕ, q.Prime ∧ q < 401 ∧ (concat 401 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_402 (hp : Nat.Prime 402) : ∃ q : ℕ, q.Prime ∧ q < 402 ∧ (concat 402 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_403 (hp : Nat.Prime 403) : ∃ q : ℕ, q.Prime ∧ q < 403 ∧ (concat 403 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_404 (hp : Nat.Prime 404) : ∃ q : ℕ, q.Prime ∧ q < 404 ∧ (concat 404 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_405 (hp : Nat.Prime 405) : ∃ q : ℕ, q.Prime ∧ q < 405 ∧ (concat 405 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_406 (hp : Nat.Prime 406) : ∃ q : ℕ, q.Prime ∧ q < 406 ∧ (concat 406 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_407 (hp : Nat.Prime 407) : ∃ q : ℕ, q.Prime ∧ q < 407 ∧ (concat 407 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_408 (hp : Nat.Prime 408) : ∃ q : ℕ, q.Prime ∧ q < 408 ∧ (concat 408 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_409 (hp : Nat.Prime 409) : ∃ q : ℕ, q.Prime ∧ q < 409 ∧ (concat 409 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_410 (hp : Nat.Prime 410) : ∃ q : ℕ, q.Prime ∧ q < 410 ∧ (concat 410 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_411 (hp : Nat.Prime 411) : ∃ q : ℕ, q.Prime ∧ q < 411 ∧ (concat 411 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_412 (hp : Nat.Prime 412) : ∃ q : ℕ, q.Prime ∧ q < 412 ∧ (concat 412 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_413 (hp : Nat.Prime 413) : ∃ q : ℕ, q.Prime ∧ q < 413 ∧ (concat 413 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_414 (hp : Nat.Prime 414) : ∃ q : ℕ, q.Prime ∧ q < 414 ∧ (concat 414 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_415 (hp : Nat.Prime 415) : ∃ q : ℕ, q.Prime ∧ q < 415 ∧ (concat 415 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_416 (hp : Nat.Prime 416) : ∃ q : ℕ, q.Prime ∧ q < 416 ∧ (concat 416 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_417 (hp : Nat.Prime 417) : ∃ q : ℕ, q.Prime ∧ q < 417 ∧ (concat 417 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_418 (hp : Nat.Prime 418) : ∃ q : ℕ, q.Prime ∧ q < 418 ∧ (concat 418 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_419 (hp : Nat.Prime 419) : ∃ q : ℕ, q.Prime ∧ q < 419 ∧ (concat 419 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_420 (hp : Nat.Prime 420) : ∃ q : ℕ, q.Prime ∧ q < 420 ∧ (concat 420 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_421 (hp : Nat.Prime 421) : ∃ q : ℕ, q.Prime ∧ q < 421 ∧ (concat 421 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_422 (hp : Nat.Prime 422) : ∃ q : ℕ, q.Prime ∧ q < 422 ∧ (concat 422 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_423 (hp : Nat.Prime 423) : ∃ q : ℕ, q.Prime ∧ q < 423 ∧ (concat 423 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_424 (hp : Nat.Prime 424) : ∃ q : ℕ, q.Prime ∧ q < 424 ∧ (concat 424 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_425 (hp : Nat.Prime 425) : ∃ q : ℕ, q.Prime ∧ q < 425 ∧ (concat 425 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_426 (hp : Nat.Prime 426) : ∃ q : ℕ, q.Prime ∧ q < 426 ∧ (concat 426 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_427 (hp : Nat.Prime 427) : ∃ q : ℕ, q.Prime ∧ q < 427 ∧ (concat 427 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_428 (hp : Nat.Prime 428) : ∃ q : ℕ, q.Prime ∧ q < 428 ∧ (concat 428 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_429 (hp : Nat.Prime 429) : ∃ q : ℕ, q.Prime ∧ q < 429 ∧ (concat 429 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_430 (hp : Nat.Prime 430) : ∃ q : ℕ, q.Prime ∧ q < 430 ∧ (concat 430 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_431 (hp : Nat.Prime 431) : ∃ q : ℕ, q.Prime ∧ q < 431 ∧ (concat 431 q).Prime :=
  ⟨17, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 17).length = 2 by decide]; norm_num⟩
private theorem exists_432 (hp : Nat.Prime 432) : ∃ q : ℕ, q.Prime ∧ q < 432 ∧ (concat 432 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_433 (hp : Nat.Prime 433) : ∃ q : ℕ, q.Prime ∧ q < 433 ∧ (concat 433 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_434 (hp : Nat.Prime 434) : ∃ q : ℕ, q.Prime ∧ q < 434 ∧ (concat 434 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_435 (hp : Nat.Prime 435) : ∃ q : ℕ, q.Prime ∧ q < 435 ∧ (concat 435 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_436 (hp : Nat.Prime 436) : ∃ q : ℕ, q.Prime ∧ q < 436 ∧ (concat 436 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_437 (hp : Nat.Prime 437) : ∃ q : ℕ, q.Prime ∧ q < 437 ∧ (concat 437 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_438 (hp : Nat.Prime 438) : ∃ q : ℕ, q.Prime ∧ q < 438 ∧ (concat 438 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_439 (hp : Nat.Prime 439) : ∃ q : ℕ, q.Prime ∧ q < 439 ∧ (concat 439 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_440 (hp : Nat.Prime 440) : ∃ q : ℕ, q.Prime ∧ q < 440 ∧ (concat 440 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_441 (hp : Nat.Prime 441) : ∃ q : ℕ, q.Prime ∧ q < 441 ∧ (concat 441 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_442 (hp : Nat.Prime 442) : ∃ q : ℕ, q.Prime ∧ q < 442 ∧ (concat 442 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_443 (hp : Nat.Prime 443) : ∃ q : ℕ, q.Prime ∧ q < 443 ∧ (concat 443 q).Prime :=
  ⟨71, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 71).length = 2 by decide]; norm_num⟩
private theorem exists_444 (hp : Nat.Prime 444) : ∃ q : ℕ, q.Prime ∧ q < 444 ∧ (concat 444 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_445 (hp : Nat.Prime 445) : ∃ q : ℕ, q.Prime ∧ q < 445 ∧ (concat 445 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_446 (hp : Nat.Prime 446) : ∃ q : ℕ, q.Prime ∧ q < 446 ∧ (concat 446 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_447 (hp : Nat.Prime 447) : ∃ q : ℕ, q.Prime ∧ q < 447 ∧ (concat 447 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_448 (hp : Nat.Prime 448) : ∃ q : ℕ, q.Prime ∧ q < 448 ∧ (concat 448 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_449 (hp : Nat.Prime 449) : ∃ q : ℕ, q.Prime ∧ q < 449 ∧ (concat 449 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_450 (hp : Nat.Prime 450) : ∃ q : ℕ, q.Prime ∧ q < 450 ∧ (concat 450 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_451 (hp : Nat.Prime 451) : ∃ q : ℕ, q.Prime ∧ q < 451 ∧ (concat 451 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_452 (hp : Nat.Prime 452) : ∃ q : ℕ, q.Prime ∧ q < 452 ∧ (concat 452 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_453 (hp : Nat.Prime 453) : ∃ q : ℕ, q.Prime ∧ q < 453 ∧ (concat 453 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_454 (hp : Nat.Prime 454) : ∃ q : ℕ, q.Prime ∧ q < 454 ∧ (concat 454 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_455 (hp : Nat.Prime 455) : ∃ q : ℕ, q.Prime ∧ q < 455 ∧ (concat 455 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_456 (hp : Nat.Prime 456) : ∃ q : ℕ, q.Prime ∧ q < 456 ∧ (concat 456 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_457 (hp : Nat.Prime 457) : ∃ q : ℕ, q.Prime ∧ q < 457 ∧ (concat 457 q).Prime :=
  ⟨37, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 37).length = 2 by decide]; norm_num⟩
private theorem exists_458 (hp : Nat.Prime 458) : ∃ q : ℕ, q.Prime ∧ q < 458 ∧ (concat 458 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_459 (hp : Nat.Prime 459) : ∃ q : ℕ, q.Prime ∧ q < 459 ∧ (concat 459 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_460 (hp : Nat.Prime 460) : ∃ q : ℕ, q.Prime ∧ q < 460 ∧ (concat 460 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_461 (hp : Nat.Prime 461) : ∃ q : ℕ, q.Prime ∧ q < 461 ∧ (concat 461 q).Prime :=
  ⟨41, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 41).length = 2 by decide]; norm_num⟩
private theorem exists_462 (hp : Nat.Prime 462) : ∃ q : ℕ, q.Prime ∧ q < 462 ∧ (concat 462 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_463 (hp : Nat.Prime 463) : ∃ q : ℕ, q.Prime ∧ q < 463 ∧ (concat 463 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_464 (hp : Nat.Prime 464) : ∃ q : ℕ, q.Prime ∧ q < 464 ∧ (concat 464 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_465 (hp : Nat.Prime 465) : ∃ q : ℕ, q.Prime ∧ q < 465 ∧ (concat 465 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_466 (hp : Nat.Prime 466) : ∃ q : ℕ, q.Prime ∧ q < 466 ∧ (concat 466 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_467 (hp : Nat.Prime 467) : ∃ q : ℕ, q.Prime ∧ q < 467 ∧ (concat 467 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_468 (hp : Nat.Prime 468) : ∃ q : ℕ, q.Prime ∧ q < 468 ∧ (concat 468 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_469 (hp : Nat.Prime 469) : ∃ q : ℕ, q.Prime ∧ q < 469 ∧ (concat 469 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_470 (hp : Nat.Prime 470) : ∃ q : ℕ, q.Prime ∧ q < 470 ∧ (concat 470 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_471 (hp : Nat.Prime 471) : ∃ q : ℕ, q.Prime ∧ q < 471 ∧ (concat 471 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_472 (hp : Nat.Prime 472) : ∃ q : ℕ, q.Prime ∧ q < 472 ∧ (concat 472 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_473 (hp : Nat.Prime 473) : ∃ q : ℕ, q.Prime ∧ q < 473 ∧ (concat 473 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_474 (hp : Nat.Prime 474) : ∃ q : ℕ, q.Prime ∧ q < 474 ∧ (concat 474 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_475 (hp : Nat.Prime 475) : ∃ q : ℕ, q.Prime ∧ q < 475 ∧ (concat 475 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_476 (hp : Nat.Prime 476) : ∃ q : ℕ, q.Prime ∧ q < 476 ∧ (concat 476 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_477 (hp : Nat.Prime 477) : ∃ q : ℕ, q.Prime ∧ q < 477 ∧ (concat 477 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_478 (hp : Nat.Prime 478) : ∃ q : ℕ, q.Prime ∧ q < 478 ∧ (concat 478 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_479 (hp : Nat.Prime 479) : ∃ q : ℕ, q.Prime ∧ q < 479 ∧ (concat 479 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_480 (hp : Nat.Prime 480) : ∃ q : ℕ, q.Prime ∧ q < 480 ∧ (concat 480 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_481 (hp : Nat.Prime 481) : ∃ q : ℕ, q.Prime ∧ q < 481 ∧ (concat 481 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_482 (hp : Nat.Prime 482) : ∃ q : ℕ, q.Prime ∧ q < 482 ∧ (concat 482 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_483 (hp : Nat.Prime 483) : ∃ q : ℕ, q.Prime ∧ q < 483 ∧ (concat 483 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_484 (hp : Nat.Prime 484) : ∃ q : ℕ, q.Prime ∧ q < 484 ∧ (concat 484 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_485 (hp : Nat.Prime 485) : ∃ q : ℕ, q.Prime ∧ q < 485 ∧ (concat 485 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_486 (hp : Nat.Prime 486) : ∃ q : ℕ, q.Prime ∧ q < 486 ∧ (concat 486 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_487 (hp : Nat.Prime 487) : ∃ q : ℕ, q.Prime ∧ q < 487 ∧ (concat 487 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_488 (hp : Nat.Prime 488) : ∃ q : ℕ, q.Prime ∧ q < 488 ∧ (concat 488 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_489 (hp : Nat.Prime 489) : ∃ q : ℕ, q.Prime ∧ q < 489 ∧ (concat 489 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_490 (hp : Nat.Prime 490) : ∃ q : ℕ, q.Prime ∧ q < 490 ∧ (concat 490 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_491 (hp : Nat.Prime 491) : ∃ q : ℕ, q.Prime ∧ q < 491 ∧ (concat 491 q).Prime :=
  ⟨17, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 17).length = 2 by decide]; norm_num⟩
private theorem exists_492 (hp : Nat.Prime 492) : ∃ q : ℕ, q.Prime ∧ q < 492 ∧ (concat 492 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_493 (hp : Nat.Prime 493) : ∃ q : ℕ, q.Prime ∧ q < 493 ∧ (concat 493 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_494 (hp : Nat.Prime 494) : ∃ q : ℕ, q.Prime ∧ q < 494 ∧ (concat 494 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_495 (hp : Nat.Prime 495) : ∃ q : ℕ, q.Prime ∧ q < 495 ∧ (concat 495 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_496 (hp : Nat.Prime 496) : ∃ q : ℕ, q.Prime ∧ q < 496 ∧ (concat 496 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_497 (hp : Nat.Prime 497) : ∃ q : ℕ, q.Prime ∧ q < 497 ∧ (concat 497 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_498 (hp : Nat.Prime 498) : ∃ q : ℕ, q.Prime ∧ q < 498 ∧ (concat 498 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_499 (hp : Nat.Prime 499) : ∃ q : ℕ, q.Prime ∧ q < 499 ∧ (concat 499 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_500 (hp : Nat.Prime 500) : ∃ q : ℕ, q.Prime ∧ q < 500 ∧ (concat 500 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_501 (hp : Nat.Prime 501) : ∃ q : ℕ, q.Prime ∧ q < 501 ∧ (concat 501 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_502 (hp : Nat.Prime 502) : ∃ q : ℕ, q.Prime ∧ q < 502 ∧ (concat 502 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_503 (hp : Nat.Prime 503) : ∃ q : ℕ, q.Prime ∧ q < 503 ∧ (concat 503 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_504 (hp : Nat.Prime 504) : ∃ q : ℕ, q.Prime ∧ q < 504 ∧ (concat 504 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_505 (hp : Nat.Prime 505) : ∃ q : ℕ, q.Prime ∧ q < 505 ∧ (concat 505 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_506 (hp : Nat.Prime 506) : ∃ q : ℕ, q.Prime ∧ q < 506 ∧ (concat 506 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_507 (hp : Nat.Prime 507) : ∃ q : ℕ, q.Prime ∧ q < 507 ∧ (concat 507 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_508 (hp : Nat.Prime 508) : ∃ q : ℕ, q.Prime ∧ q < 508 ∧ (concat 508 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_509 (hp : Nat.Prime 509) : ∃ q : ℕ, q.Prime ∧ q < 509 ∧ (concat 509 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_510 (hp : Nat.Prime 510) : ∃ q : ℕ, q.Prime ∧ q < 510 ∧ (concat 510 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_511 (hp : Nat.Prime 511) : ∃ q : ℕ, q.Prime ∧ q < 511 ∧ (concat 511 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_512 (hp : Nat.Prime 512) : ∃ q : ℕ, q.Prime ∧ q < 512 ∧ (concat 512 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_513 (hp : Nat.Prime 513) : ∃ q : ℕ, q.Prime ∧ q < 513 ∧ (concat 513 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_514 (hp : Nat.Prime 514) : ∃ q : ℕ, q.Prime ∧ q < 514 ∧ (concat 514 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_515 (hp : Nat.Prime 515) : ∃ q : ℕ, q.Prime ∧ q < 515 ∧ (concat 515 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_516 (hp : Nat.Prime 516) : ∃ q : ℕ, q.Prime ∧ q < 516 ∧ (concat 516 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_517 (hp : Nat.Prime 517) : ∃ q : ℕ, q.Prime ∧ q < 517 ∧ (concat 517 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_518 (hp : Nat.Prime 518) : ∃ q : ℕ, q.Prime ∧ q < 518 ∧ (concat 518 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_519 (hp : Nat.Prime 519) : ∃ q : ℕ, q.Prime ∧ q < 519 ∧ (concat 519 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_520 (hp : Nat.Prime 520) : ∃ q : ℕ, q.Prime ∧ q < 520 ∧ (concat 520 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_521 (hp : Nat.Prime 521) : ∃ q : ℕ, q.Prime ∧ q < 521 ∧ (concat 521 q).Prime :=
  ⟨47, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 47).length = 2 by decide]; norm_num⟩
private theorem exists_522 (hp : Nat.Prime 522) : ∃ q : ℕ, q.Prime ∧ q < 522 ∧ (concat 522 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_523 (hp : Nat.Prime 523) : ∃ q : ℕ, q.Prime ∧ q < 523 ∧ (concat 523 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_524 (hp : Nat.Prime 524) : ∃ q : ℕ, q.Prime ∧ q < 524 ∧ (concat 524 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_525 (hp : Nat.Prime 525) : ∃ q : ℕ, q.Prime ∧ q < 525 ∧ (concat 525 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_526 (hp : Nat.Prime 526) : ∃ q : ℕ, q.Prime ∧ q < 526 ∧ (concat 526 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_527 (hp : Nat.Prime 527) : ∃ q : ℕ, q.Prime ∧ q < 527 ∧ (concat 527 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_528 (hp : Nat.Prime 528) : ∃ q : ℕ, q.Prime ∧ q < 528 ∧ (concat 528 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_529 (hp : Nat.Prime 529) : ∃ q : ℕ, q.Prime ∧ q < 529 ∧ (concat 529 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_530 (hp : Nat.Prime 530) : ∃ q : ℕ, q.Prime ∧ q < 530 ∧ (concat 530 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_531 (hp : Nat.Prime 531) : ∃ q : ℕ, q.Prime ∧ q < 531 ∧ (concat 531 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_532 (hp : Nat.Prime 532) : ∃ q : ℕ, q.Prime ∧ q < 532 ∧ (concat 532 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_533 (hp : Nat.Prime 533) : ∃ q : ℕ, q.Prime ∧ q < 533 ∧ (concat 533 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_534 (hp : Nat.Prime 534) : ∃ q : ℕ, q.Prime ∧ q < 534 ∧ (concat 534 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_535 (hp : Nat.Prime 535) : ∃ q : ℕ, q.Prime ∧ q < 535 ∧ (concat 535 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_536 (hp : Nat.Prime 536) : ∃ q : ℕ, q.Prime ∧ q < 536 ∧ (concat 536 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_537 (hp : Nat.Prime 537) : ∃ q : ℕ, q.Prime ∧ q < 537 ∧ (concat 537 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_538 (hp : Nat.Prime 538) : ∃ q : ℕ, q.Prime ∧ q < 538 ∧ (concat 538 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_539 (hp : Nat.Prime 539) : ∃ q : ℕ, q.Prime ∧ q < 539 ∧ (concat 539 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_540 (hp : Nat.Prime 540) : ∃ q : ℕ, q.Prime ∧ q < 540 ∧ (concat 540 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_541 (hp : Nat.Prime 541) : ∃ q : ℕ, q.Prime ∧ q < 541 ∧ (concat 541 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_542 (hp : Nat.Prime 542) : ∃ q : ℕ, q.Prime ∧ q < 542 ∧ (concat 542 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_543 (hp : Nat.Prime 543) : ∃ q : ℕ, q.Prime ∧ q < 543 ∧ (concat 543 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_544 (hp : Nat.Prime 544) : ∃ q : ℕ, q.Prime ∧ q < 544 ∧ (concat 544 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_545 (hp : Nat.Prime 545) : ∃ q : ℕ, q.Prime ∧ q < 545 ∧ (concat 545 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_546 (hp : Nat.Prime 546) : ∃ q : ℕ, q.Prime ∧ q < 546 ∧ (concat 546 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_547 (hp : Nat.Prime 547) : ∃ q : ℕ, q.Prime ∧ q < 547 ∧ (concat 547 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_548 (hp : Nat.Prime 548) : ∃ q : ℕ, q.Prime ∧ q < 548 ∧ (concat 548 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_549 (hp : Nat.Prime 549) : ∃ q : ℕ, q.Prime ∧ q < 549 ∧ (concat 549 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_550 (hp : Nat.Prime 550) : ∃ q : ℕ, q.Prime ∧ q < 550 ∧ (concat 550 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_551 (hp : Nat.Prime 551) : ∃ q : ℕ, q.Prime ∧ q < 551 ∧ (concat 551 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_552 (hp : Nat.Prime 552) : ∃ q : ℕ, q.Prime ∧ q < 552 ∧ (concat 552 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_553 (hp : Nat.Prime 553) : ∃ q : ℕ, q.Prime ∧ q < 553 ∧ (concat 553 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_554 (hp : Nat.Prime 554) : ∃ q : ℕ, q.Prime ∧ q < 554 ∧ (concat 554 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_555 (hp : Nat.Prime 555) : ∃ q : ℕ, q.Prime ∧ q < 555 ∧ (concat 555 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_556 (hp : Nat.Prime 556) : ∃ q : ℕ, q.Prime ∧ q < 556 ∧ (concat 556 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_557 (hp : Nat.Prime 557) : ∃ q : ℕ, q.Prime ∧ q < 557 ∧ (concat 557 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_558 (hp : Nat.Prime 558) : ∃ q : ℕ, q.Prime ∧ q < 558 ∧ (concat 558 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_559 (hp : Nat.Prime 559) : ∃ q : ℕ, q.Prime ∧ q < 559 ∧ (concat 559 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_560 (hp : Nat.Prime 560) : ∃ q : ℕ, q.Prime ∧ q < 560 ∧ (concat 560 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_561 (hp : Nat.Prime 561) : ∃ q : ℕ, q.Prime ∧ q < 561 ∧ (concat 561 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_562 (hp : Nat.Prime 562) : ∃ q : ℕ, q.Prime ∧ q < 562 ∧ (concat 562 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_563 (hp : Nat.Prime 563) : ∃ q : ℕ, q.Prime ∧ q < 563 ∧ (concat 563 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_564 (hp : Nat.Prime 564) : ∃ q : ℕ, q.Prime ∧ q < 564 ∧ (concat 564 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_565 (hp : Nat.Prime 565) : ∃ q : ℕ, q.Prime ∧ q < 565 ∧ (concat 565 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_566 (hp : Nat.Prime 566) : ∃ q : ℕ, q.Prime ∧ q < 566 ∧ (concat 566 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_567 (hp : Nat.Prime 567) : ∃ q : ℕ, q.Prime ∧ q < 567 ∧ (concat 567 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_568 (hp : Nat.Prime 568) : ∃ q : ℕ, q.Prime ∧ q < 568 ∧ (concat 568 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_569 (hp : Nat.Prime 569) : ∃ q : ℕ, q.Prime ∧ q < 569 ∧ (concat 569 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_570 (hp : Nat.Prime 570) : ∃ q : ℕ, q.Prime ∧ q < 570 ∧ (concat 570 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_571 (hp : Nat.Prime 571) : ∃ q : ℕ, q.Prime ∧ q < 571 ∧ (concat 571 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_572 (hp : Nat.Prime 572) : ∃ q : ℕ, q.Prime ∧ q < 572 ∧ (concat 572 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_573 (hp : Nat.Prime 573) : ∃ q : ℕ, q.Prime ∧ q < 573 ∧ (concat 573 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_574 (hp : Nat.Prime 574) : ∃ q : ℕ, q.Prime ∧ q < 574 ∧ (concat 574 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_575 (hp : Nat.Prime 575) : ∃ q : ℕ, q.Prime ∧ q < 575 ∧ (concat 575 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_576 (hp : Nat.Prime 576) : ∃ q : ℕ, q.Prime ∧ q < 576 ∧ (concat 576 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_577 (hp : Nat.Prime 577) : ∃ q : ℕ, q.Prime ∧ q < 577 ∧ (concat 577 q).Prime :=
  ⟨13, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 13).length = 2 by decide]; norm_num⟩
private theorem exists_578 (hp : Nat.Prime 578) : ∃ q : ℕ, q.Prime ∧ q < 578 ∧ (concat 578 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_579 (hp : Nat.Prime 579) : ∃ q : ℕ, q.Prime ∧ q < 579 ∧ (concat 579 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_580 (hp : Nat.Prime 580) : ∃ q : ℕ, q.Prime ∧ q < 580 ∧ (concat 580 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_581 (hp : Nat.Prime 581) : ∃ q : ℕ, q.Prime ∧ q < 581 ∧ (concat 581 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_582 (hp : Nat.Prime 582) : ∃ q : ℕ, q.Prime ∧ q < 582 ∧ (concat 582 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_583 (hp : Nat.Prime 583) : ∃ q : ℕ, q.Prime ∧ q < 583 ∧ (concat 583 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_584 (hp : Nat.Prime 584) : ∃ q : ℕ, q.Prime ∧ q < 584 ∧ (concat 584 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_585 (hp : Nat.Prime 585) : ∃ q : ℕ, q.Prime ∧ q < 585 ∧ (concat 585 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_586 (hp : Nat.Prime 586) : ∃ q : ℕ, q.Prime ∧ q < 586 ∧ (concat 586 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_587 (hp : Nat.Prime 587) : ∃ q : ℕ, q.Prime ∧ q < 587 ∧ (concat 587 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_588 (hp : Nat.Prime 588) : ∃ q : ℕ, q.Prime ∧ q < 588 ∧ (concat 588 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_589 (hp : Nat.Prime 589) : ∃ q : ℕ, q.Prime ∧ q < 589 ∧ (concat 589 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_590 (hp : Nat.Prime 590) : ∃ q : ℕ, q.Prime ∧ q < 590 ∧ (concat 590 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_591 (hp : Nat.Prime 591) : ∃ q : ℕ, q.Prime ∧ q < 591 ∧ (concat 591 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_592 (hp : Nat.Prime 592) : ∃ q : ℕ, q.Prime ∧ q < 592 ∧ (concat 592 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_593 (hp : Nat.Prime 593) : ∃ q : ℕ, q.Prime ∧ q < 593 ∧ (concat 593 q).Prime :=
  ⟨41, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 41).length = 2 by decide]; norm_num⟩
private theorem exists_594 (hp : Nat.Prime 594) : ∃ q : ℕ, q.Prime ∧ q < 594 ∧ (concat 594 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_595 (hp : Nat.Prime 595) : ∃ q : ℕ, q.Prime ∧ q < 595 ∧ (concat 595 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_596 (hp : Nat.Prime 596) : ∃ q : ℕ, q.Prime ∧ q < 596 ∧ (concat 596 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_597 (hp : Nat.Prime 597) : ∃ q : ℕ, q.Prime ∧ q < 597 ∧ (concat 597 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_598 (hp : Nat.Prime 598) : ∃ q : ℕ, q.Prime ∧ q < 598 ∧ (concat 598 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_599 (hp : Nat.Prime 599) : ∃ q : ℕ, q.Prime ∧ q < 599 ∧ (concat 599 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_600 (hp : Nat.Prime 600) : ∃ q : ℕ, q.Prime ∧ q < 600 ∧ (concat 600 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_601 (hp : Nat.Prime 601) : ∃ q : ℕ, q.Prime ∧ q < 601 ∧ (concat 601 q).Prime :=
  ⟨61, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 61).length = 2 by decide]; norm_num⟩
private theorem exists_602 (hp : Nat.Prime 602) : ∃ q : ℕ, q.Prime ∧ q < 602 ∧ (concat 602 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_603 (hp : Nat.Prime 603) : ∃ q : ℕ, q.Prime ∧ q < 603 ∧ (concat 603 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_604 (hp : Nat.Prime 604) : ∃ q : ℕ, q.Prime ∧ q < 604 ∧ (concat 604 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_605 (hp : Nat.Prime 605) : ∃ q : ℕ, q.Prime ∧ q < 605 ∧ (concat 605 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_606 (hp : Nat.Prime 606) : ∃ q : ℕ, q.Prime ∧ q < 606 ∧ (concat 606 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_607 (hp : Nat.Prime 607) : ∃ q : ℕ, q.Prime ∧ q < 607 ∧ (concat 607 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_608 (hp : Nat.Prime 608) : ∃ q : ℕ, q.Prime ∧ q < 608 ∧ (concat 608 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_609 (hp : Nat.Prime 609) : ∃ q : ℕ, q.Prime ∧ q < 609 ∧ (concat 609 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_610 (hp : Nat.Prime 610) : ∃ q : ℕ, q.Prime ∧ q < 610 ∧ (concat 610 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_611 (hp : Nat.Prime 611) : ∃ q : ℕ, q.Prime ∧ q < 611 ∧ (concat 611 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_612 (hp : Nat.Prime 612) : ∃ q : ℕ, q.Prime ∧ q < 612 ∧ (concat 612 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_613 (hp : Nat.Prime 613) : ∃ q : ℕ, q.Prime ∧ q < 613 ∧ (concat 613 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_614 (hp : Nat.Prime 614) : ∃ q : ℕ, q.Prime ∧ q < 614 ∧ (concat 614 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_615 (hp : Nat.Prime 615) : ∃ q : ℕ, q.Prime ∧ q < 615 ∧ (concat 615 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_616 (hp : Nat.Prime 616) : ∃ q : ℕ, q.Prime ∧ q < 616 ∧ (concat 616 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_617 (hp : Nat.Prime 617) : ∃ q : ℕ, q.Prime ∧ q < 617 ∧ (concat 617 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_618 (hp : Nat.Prime 618) : ∃ q : ℕ, q.Prime ∧ q < 618 ∧ (concat 618 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_619 (hp : Nat.Prime 619) : ∃ q : ℕ, q.Prime ∧ q < 619 ∧ (concat 619 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_620 (hp : Nat.Prime 620) : ∃ q : ℕ, q.Prime ∧ q < 620 ∧ (concat 620 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_621 (hp : Nat.Prime 621) : ∃ q : ℕ, q.Prime ∧ q < 621 ∧ (concat 621 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_622 (hp : Nat.Prime 622) : ∃ q : ℕ, q.Prime ∧ q < 622 ∧ (concat 622 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_623 (hp : Nat.Prime 623) : ∃ q : ℕ, q.Prime ∧ q < 623 ∧ (concat 623 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_624 (hp : Nat.Prime 624) : ∃ q : ℕ, q.Prime ∧ q < 624 ∧ (concat 624 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_625 (hp : Nat.Prime 625) : ∃ q : ℕ, q.Prime ∧ q < 625 ∧ (concat 625 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_626 (hp : Nat.Prime 626) : ∃ q : ℕ, q.Prime ∧ q < 626 ∧ (concat 626 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_627 (hp : Nat.Prime 627) : ∃ q : ℕ, q.Prime ∧ q < 627 ∧ (concat 627 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_628 (hp : Nat.Prime 628) : ∃ q : ℕ, q.Prime ∧ q < 628 ∧ (concat 628 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_629 (hp : Nat.Prime 629) : ∃ q : ℕ, q.Prime ∧ q < 629 ∧ (concat 629 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_630 (hp : Nat.Prime 630) : ∃ q : ℕ, q.Prime ∧ q < 630 ∧ (concat 630 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_631 (hp : Nat.Prime 631) : ∃ q : ℕ, q.Prime ∧ q < 631 ∧ (concat 631 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_632 (hp : Nat.Prime 632) : ∃ q : ℕ, q.Prime ∧ q < 632 ∧ (concat 632 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_633 (hp : Nat.Prime 633) : ∃ q : ℕ, q.Prime ∧ q < 633 ∧ (concat 633 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_634 (hp : Nat.Prime 634) : ∃ q : ℕ, q.Prime ∧ q < 634 ∧ (concat 634 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_635 (hp : Nat.Prime 635) : ∃ q : ℕ, q.Prime ∧ q < 635 ∧ (concat 635 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_636 (hp : Nat.Prime 636) : ∃ q : ℕ, q.Prime ∧ q < 636 ∧ (concat 636 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_637 (hp : Nat.Prime 637) : ∃ q : ℕ, q.Prime ∧ q < 637 ∧ (concat 637 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_638 (hp : Nat.Prime 638) : ∃ q : ℕ, q.Prime ∧ q < 638 ∧ (concat 638 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_639 (hp : Nat.Prime 639) : ∃ q : ℕ, q.Prime ∧ q < 639 ∧ (concat 639 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_640 (hp : Nat.Prime 640) : ∃ q : ℕ, q.Prime ∧ q < 640 ∧ (concat 640 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_641 (hp : Nat.Prime 641) : ∃ q : ℕ, q.Prime ∧ q < 641 ∧ (concat 641 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_642 (hp : Nat.Prime 642) : ∃ q : ℕ, q.Prime ∧ q < 642 ∧ (concat 642 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_643 (hp : Nat.Prime 643) : ∃ q : ℕ, q.Prime ∧ q < 643 ∧ (concat 643 q).Prime :=
  ⟨19, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 19).length = 2 by decide]; norm_num⟩
private theorem exists_644 (hp : Nat.Prime 644) : ∃ q : ℕ, q.Prime ∧ q < 644 ∧ (concat 644 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_645 (hp : Nat.Prime 645) : ∃ q : ℕ, q.Prime ∧ q < 645 ∧ (concat 645 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_646 (hp : Nat.Prime 646) : ∃ q : ℕ, q.Prime ∧ q < 646 ∧ (concat 646 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_647 (hp : Nat.Prime 647) : ∃ q : ℕ, q.Prime ∧ q < 647 ∧ (concat 647 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_648 (hp : Nat.Prime 648) : ∃ q : ℕ, q.Prime ∧ q < 648 ∧ (concat 648 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_649 (hp : Nat.Prime 649) : ∃ q : ℕ, q.Prime ∧ q < 649 ∧ (concat 649 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_650 (hp : Nat.Prime 650) : ∃ q : ℕ, q.Prime ∧ q < 650 ∧ (concat 650 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_651 (hp : Nat.Prime 651) : ∃ q : ℕ, q.Prime ∧ q < 651 ∧ (concat 651 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_652 (hp : Nat.Prime 652) : ∃ q : ℕ, q.Prime ∧ q < 652 ∧ (concat 652 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_653 (hp : Nat.Prime 653) : ∃ q : ℕ, q.Prime ∧ q < 653 ∧ (concat 653 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_654 (hp : Nat.Prime 654) : ∃ q : ℕ, q.Prime ∧ q < 654 ∧ (concat 654 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_655 (hp : Nat.Prime 655) : ∃ q : ℕ, q.Prime ∧ q < 655 ∧ (concat 655 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_656 (hp : Nat.Prime 656) : ∃ q : ℕ, q.Prime ∧ q < 656 ∧ (concat 656 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_657 (hp : Nat.Prime 657) : ∃ q : ℕ, q.Prime ∧ q < 657 ∧ (concat 657 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_658 (hp : Nat.Prime 658) : ∃ q : ℕ, q.Prime ∧ q < 658 ∧ (concat 658 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_659 (hp : Nat.Prime 659) : ∃ q : ℕ, q.Prime ∧ q < 659 ∧ (concat 659 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_660 (hp : Nat.Prime 660) : ∃ q : ℕ, q.Prime ∧ q < 660 ∧ (concat 660 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_661 (hp : Nat.Prime 661) : ∃ q : ℕ, q.Prime ∧ q < 661 ∧ (concat 661 q).Prime :=
  ⟨37, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 37).length = 2 by decide]; norm_num⟩
private theorem exists_662 (hp : Nat.Prime 662) : ∃ q : ℕ, q.Prime ∧ q < 662 ∧ (concat 662 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_663 (hp : Nat.Prime 663) : ∃ q : ℕ, q.Prime ∧ q < 663 ∧ (concat 663 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_664 (hp : Nat.Prime 664) : ∃ q : ℕ, q.Prime ∧ q < 664 ∧ (concat 664 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_665 (hp : Nat.Prime 665) : ∃ q : ℕ, q.Prime ∧ q < 665 ∧ (concat 665 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_666 (hp : Nat.Prime 666) : ∃ q : ℕ, q.Prime ∧ q < 666 ∧ (concat 666 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_667 (hp : Nat.Prime 667) : ∃ q : ℕ, q.Prime ∧ q < 667 ∧ (concat 667 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_668 (hp : Nat.Prime 668) : ∃ q : ℕ, q.Prime ∧ q < 668 ∧ (concat 668 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_669 (hp : Nat.Prime 669) : ∃ q : ℕ, q.Prime ∧ q < 669 ∧ (concat 669 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_670 (hp : Nat.Prime 670) : ∃ q : ℕ, q.Prime ∧ q < 670 ∧ (concat 670 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_671 (hp : Nat.Prime 671) : ∃ q : ℕ, q.Prime ∧ q < 671 ∧ (concat 671 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_672 (hp : Nat.Prime 672) : ∃ q : ℕ, q.Prime ∧ q < 672 ∧ (concat 672 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_673 (hp : Nat.Prime 673) : ∃ q : ℕ, q.Prime ∧ q < 673 ∧ (concat 673 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_674 (hp : Nat.Prime 674) : ∃ q : ℕ, q.Prime ∧ q < 674 ∧ (concat 674 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_675 (hp : Nat.Prime 675) : ∃ q : ℕ, q.Prime ∧ q < 675 ∧ (concat 675 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_676 (hp : Nat.Prime 676) : ∃ q : ℕ, q.Prime ∧ q < 676 ∧ (concat 676 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_677 (hp : Nat.Prime 677) : ∃ q : ℕ, q.Prime ∧ q < 677 ∧ (concat 677 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_678 (hp : Nat.Prime 678) : ∃ q : ℕ, q.Prime ∧ q < 678 ∧ (concat 678 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_679 (hp : Nat.Prime 679) : ∃ q : ℕ, q.Prime ∧ q < 679 ∧ (concat 679 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_680 (hp : Nat.Prime 680) : ∃ q : ℕ, q.Prime ∧ q < 680 ∧ (concat 680 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_681 (hp : Nat.Prime 681) : ∃ q : ℕ, q.Prime ∧ q < 681 ∧ (concat 681 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_682 (hp : Nat.Prime 682) : ∃ q : ℕ, q.Prime ∧ q < 682 ∧ (concat 682 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_683 (hp : Nat.Prime 683) : ∃ q : ℕ, q.Prime ∧ q < 683 ∧ (concat 683 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_684 (hp : Nat.Prime 684) : ∃ q : ℕ, q.Prime ∧ q < 684 ∧ (concat 684 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_685 (hp : Nat.Prime 685) : ∃ q : ℕ, q.Prime ∧ q < 685 ∧ (concat 685 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_686 (hp : Nat.Prime 686) : ∃ q : ℕ, q.Prime ∧ q < 686 ∧ (concat 686 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_687 (hp : Nat.Prime 687) : ∃ q : ℕ, q.Prime ∧ q < 687 ∧ (concat 687 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_688 (hp : Nat.Prime 688) : ∃ q : ℕ, q.Prime ∧ q < 688 ∧ (concat 688 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_689 (hp : Nat.Prime 689) : ∃ q : ℕ, q.Prime ∧ q < 689 ∧ (concat 689 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_690 (hp : Nat.Prime 690) : ∃ q : ℕ, q.Prime ∧ q < 690 ∧ (concat 690 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_691 (hp : Nat.Prime 691) : ∃ q : ℕ, q.Prime ∧ q < 691 ∧ (concat 691 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_692 (hp : Nat.Prime 692) : ∃ q : ℕ, q.Prime ∧ q < 692 ∧ (concat 692 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_693 (hp : Nat.Prime 693) : ∃ q : ℕ, q.Prime ∧ q < 693 ∧ (concat 693 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_694 (hp : Nat.Prime 694) : ∃ q : ℕ, q.Prime ∧ q < 694 ∧ (concat 694 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_695 (hp : Nat.Prime 695) : ∃ q : ℕ, q.Prime ∧ q < 695 ∧ (concat 695 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_696 (hp : Nat.Prime 696) : ∃ q : ℕ, q.Prime ∧ q < 696 ∧ (concat 696 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_697 (hp : Nat.Prime 697) : ∃ q : ℕ, q.Prime ∧ q < 697 ∧ (concat 697 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_698 (hp : Nat.Prime 698) : ∃ q : ℕ, q.Prime ∧ q < 698 ∧ (concat 698 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_699 (hp : Nat.Prime 699) : ∃ q : ℕ, q.Prime ∧ q < 699 ∧ (concat 699 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_700 (hp : Nat.Prime 700) : ∃ q : ℕ, q.Prime ∧ q < 700 ∧ (concat 700 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_701 (hp : Nat.Prime 701) : ∃ q : ℕ, q.Prime ∧ q < 701 ∧ (concat 701 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_702 (hp : Nat.Prime 702) : ∃ q : ℕ, q.Prime ∧ q < 702 ∧ (concat 702 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) : ∃ q : ℕ, q.Prime ∧ q < 703 ∧ (concat 703 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) : ∃ q : ℕ, q.Prime ∧ q < 704 ∧ (concat 704 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) : ∃ q : ℕ, q.Prime ∧ q < 705 ∧ (concat 705 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) : ∃ q : ℕ, q.Prime ∧ q < 706 ∧ (concat 706 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) : ∃ q : ℕ, q.Prime ∧ q < 707 ∧ (concat 707 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) : ∃ q : ℕ, q.Prime ∧ q < 708 ∧ (concat 708 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime 709) : ∃ q : ℕ, q.Prime ∧ q < 709 ∧ (concat 709 q).Prime :=
  ⟨13, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 13).length = 2 by decide]; norm_num⟩
private theorem exists_710 (hp : Nat.Prime 710) : ∃ q : ℕ, q.Prime ∧ q < 710 ∧ (concat 710 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) : ∃ q : ℕ, q.Prime ∧ q < 711 ∧ (concat 711 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) : ∃ q : ℕ, q.Prime ∧ q < 712 ∧ (concat 712 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) : ∃ q : ℕ, q.Prime ∧ q < 713 ∧ (concat 713 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) : ∃ q : ℕ, q.Prime ∧ q < 714 ∧ (concat 714 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) : ∃ q : ℕ, q.Prime ∧ q < 715 ∧ (concat 715 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) : ∃ q : ℕ, q.Prime ∧ q < 716 ∧ (concat 716 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) : ∃ q : ℕ, q.Prime ∧ q < 717 ∧ (concat 717 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) : ∃ q : ℕ, q.Prime ∧ q < 718 ∧ (concat 718 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime 719) : ∃ q : ℕ, q.Prime ∧ q < 719 ∧ (concat 719 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_720 (hp : Nat.Prime 720) : ∃ q : ℕ, q.Prime ∧ q < 720 ∧ (concat 720 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) : ∃ q : ℕ, q.Prime ∧ q < 721 ∧ (concat 721 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) : ∃ q : ℕ, q.Prime ∧ q < 722 ∧ (concat 722 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) : ∃ q : ℕ, q.Prime ∧ q < 723 ∧ (concat 723 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) : ∃ q : ℕ, q.Prime ∧ q < 724 ∧ (concat 724 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) : ∃ q : ℕ, q.Prime ∧ q < 725 ∧ (concat 725 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) : ∃ q : ℕ, q.Prime ∧ q < 726 ∧ (concat 726 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_727 (hp : Nat.Prime 727) : ∃ q : ℕ, q.Prime ∧ q < 727 ∧ (concat 727 q).Prime :=
  ⟨19, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 19).length = 2 by decide]; norm_num⟩
private theorem exists_728 (hp : Nat.Prime 728) : ∃ q : ℕ, q.Prime ∧ q < 728 ∧ (concat 728 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) : ∃ q : ℕ, q.Prime ∧ q < 729 ∧ (concat 729 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) : ∃ q : ℕ, q.Prime ∧ q < 730 ∧ (concat 730 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) : ∃ q : ℕ, q.Prime ∧ q < 731 ∧ (concat 731 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) : ∃ q : ℕ, q.Prime ∧ q < 732 ∧ (concat 732 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime 733) : ∃ q : ℕ, q.Prime ∧ q < 733 ∧ (concat 733 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_734 (hp : Nat.Prime 734) : ∃ q : ℕ, q.Prime ∧ q < 734 ∧ (concat 734 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) : ∃ q : ℕ, q.Prime ∧ q < 735 ∧ (concat 735 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) : ∃ q : ℕ, q.Prime ∧ q < 736 ∧ (concat 736 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) : ∃ q : ℕ, q.Prime ∧ q < 737 ∧ (concat 737 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) : ∃ q : ℕ, q.Prime ∧ q < 738 ∧ (concat 738 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime 739) : ∃ q : ℕ, q.Prime ∧ q < 739 ∧ (concat 739 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_740 (hp : Nat.Prime 740) : ∃ q : ℕ, q.Prime ∧ q < 740 ∧ (concat 740 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) : ∃ q : ℕ, q.Prime ∧ q < 741 ∧ (concat 741 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) : ∃ q : ℕ, q.Prime ∧ q < 742 ∧ (concat 742 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime 743) : ∃ q : ℕ, q.Prime ∧ q < 743 ∧ (concat 743 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_744 (hp : Nat.Prime 744) : ∃ q : ℕ, q.Prime ∧ q < 744 ∧ (concat 744 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) : ∃ q : ℕ, q.Prime ∧ q < 745 ∧ (concat 745 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) : ∃ q : ℕ, q.Prime ∧ q < 746 ∧ (concat 746 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) : ∃ q : ℕ, q.Prime ∧ q < 747 ∧ (concat 747 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) : ∃ q : ℕ, q.Prime ∧ q < 748 ∧ (concat 748 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) : ∃ q : ℕ, q.Prime ∧ q < 749 ∧ (concat 749 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) : ∃ q : ℕ, q.Prime ∧ q < 750 ∧ (concat 750 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime 751) : ∃ q : ℕ, q.Prime ∧ q < 751 ∧ (concat 751 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_752 (hp : Nat.Prime 752) : ∃ q : ℕ, q.Prime ∧ q < 752 ∧ (concat 752 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_753 (hp : Nat.Prime 753) : ∃ q : ℕ, q.Prime ∧ q < 753 ∧ (concat 753 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_754 (hp : Nat.Prime 754) : ∃ q : ℕ, q.Prime ∧ q < 754 ∧ (concat 754 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_755 (hp : Nat.Prime 755) : ∃ q : ℕ, q.Prime ∧ q < 755 ∧ (concat 755 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime 756) : ∃ q : ℕ, q.Prime ∧ q < 756 ∧ (concat 756 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_757 (hp : Nat.Prime 757) : ∃ q : ℕ, q.Prime ∧ q < 757 ∧ (concat 757 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_758 (hp : Nat.Prime 758) : ∃ q : ℕ, q.Prime ∧ q < 758 ∧ (concat 758 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_759 (hp : Nat.Prime 759) : ∃ q : ℕ, q.Prime ∧ q < 759 ∧ (concat 759 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime 760) : ∃ q : ℕ, q.Prime ∧ q < 760 ∧ (concat 760 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_761 (hp : Nat.Prime 761) : ∃ q : ℕ, q.Prime ∧ q < 761 ∧ (concat 761 q).Prime :=
  ⟨23, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 23).length = 2 by decide]; norm_num⟩
private theorem exists_762 (hp : Nat.Prime 762) : ∃ q : ℕ, q.Prime ∧ q < 762 ∧ (concat 762 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime 763) : ∃ q : ℕ, q.Prime ∧ q < 763 ∧ (concat 763 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime 764) : ∃ q : ℕ, q.Prime ∧ q < 764 ∧ (concat 764 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime 765) : ∃ q : ℕ, q.Prime ∧ q < 765 ∧ (concat 765 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_766 (hp : Nat.Prime 766) : ∃ q : ℕ, q.Prime ∧ q < 766 ∧ (concat 766 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_767 (hp : Nat.Prime 767) : ∃ q : ℕ, q.Prime ∧ q < 767 ∧ (concat 767 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_768 (hp : Nat.Prime 768) : ∃ q : ℕ, q.Prime ∧ q < 768 ∧ (concat 768 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_769 (hp : Nat.Prime 769) : ∃ q : ℕ, q.Prime ∧ q < 769 ∧ (concat 769 q).Prime :=
  ⟨13, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 13).length = 2 by decide]; norm_num⟩
private theorem exists_770 (hp : Nat.Prime 770) : ∃ q : ℕ, q.Prime ∧ q < 770 ∧ (concat 770 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_771 (hp : Nat.Prime 771) : ∃ q : ℕ, q.Prime ∧ q < 771 ∧ (concat 771 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime 772) : ∃ q : ℕ, q.Prime ∧ q < 772 ∧ (concat 772 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_773 (hp : Nat.Prime 773) : ∃ q : ℕ, q.Prime ∧ q < 773 ∧ (concat 773 q).Prime :=
  ⟨17, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 17).length = 2 by decide]; norm_num⟩
private theorem exists_774 (hp : Nat.Prime 774) : ∃ q : ℕ, q.Prime ∧ q < 774 ∧ (concat 774 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime 775) : ∃ q : ℕ, q.Prime ∧ q < 775 ∧ (concat 775 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_776 (hp : Nat.Prime 776) : ∃ q : ℕ, q.Prime ∧ q < 776 ∧ (concat 776 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_777 (hp : Nat.Prime 777) : ∃ q : ℕ, q.Prime ∧ q < 777 ∧ (concat 777 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_778 (hp : Nat.Prime 778) : ∃ q : ℕ, q.Prime ∧ q < 778 ∧ (concat 778 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime 779) : ∃ q : ℕ, q.Prime ∧ q < 779 ∧ (concat 779 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime 780) : ∃ q : ℕ, q.Prime ∧ q < 780 ∧ (concat 780 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime 781) : ∃ q : ℕ, q.Prime ∧ q < 781 ∧ (concat 781 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime 782) : ∃ q : ℕ, q.Prime ∧ q < 782 ∧ (concat 782 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime 783) : ∃ q : ℕ, q.Prime ∧ q < 783 ∧ (concat 783 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime 784) : ∃ q : ℕ, q.Prime ∧ q < 784 ∧ (concat 784 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime 785) : ∃ q : ℕ, q.Prime ∧ q < 785 ∧ (concat 785 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime 786) : ∃ q : ℕ, q.Prime ∧ q < 786 ∧ (concat 786 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_787 (hp : Nat.Prime 787) : ∃ q : ℕ, q.Prime ∧ q < 787 ∧ (concat 787 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_788 (hp : Nat.Prime 788) : ∃ q : ℕ, q.Prime ∧ q < 788 ∧ (concat 788 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_789 (hp : Nat.Prime 789) : ∃ q : ℕ, q.Prime ∧ q < 789 ∧ (concat 789 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime 790) : ∃ q : ℕ, q.Prime ∧ q < 790 ∧ (concat 790 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime 791) : ∃ q : ℕ, q.Prime ∧ q < 791 ∧ (concat 791 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime 792) : ∃ q : ℕ, q.Prime ∧ q < 792 ∧ (concat 792 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime 793) : ∃ q : ℕ, q.Prime ∧ q < 793 ∧ (concat 793 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_794 (hp : Nat.Prime 794) : ∃ q : ℕ, q.Prime ∧ q < 794 ∧ (concat 794 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime 795) : ∃ q : ℕ, q.Prime ∧ q < 795 ∧ (concat 795 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime 796) : ∃ q : ℕ, q.Prime ∧ q < 796 ∧ (concat 796 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_797 (hp : Nat.Prime 797) : ∃ q : ℕ, q.Prime ∧ q < 797 ∧ (concat 797 q).Prime :=
  ⟨131, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 131).length = 3 by decide]; norm_num⟩
private theorem exists_798 (hp : Nat.Prime 798) : ∃ q : ℕ, q.Prime ∧ q < 798 ∧ (concat 798 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_799 (hp : Nat.Prime 799) : ∃ q : ℕ, q.Prime ∧ q < 799 ∧ (concat 799 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime 800) : ∃ q : ℕ, q.Prime ∧ q < 800 ∧ (concat 800 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_801 (hp : Nat.Prime 801) : ∃ q : ℕ, q.Prime ∧ q < 801 ∧ (concat 801 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_802 (hp : Nat.Prime 802) : ∃ q : ℕ, q.Prime ∧ q < 802 ∧ (concat 802 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_803 (hp : Nat.Prime 803) : ∃ q : ℕ, q.Prime ∧ q < 803 ∧ (concat 803 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_804 (hp : Nat.Prime 804) : ∃ q : ℕ, q.Prime ∧ q < 804 ∧ (concat 804 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_805 (hp : Nat.Prime 805) : ∃ q : ℕ, q.Prime ∧ q < 805 ∧ (concat 805 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_806 (hp : Nat.Prime 806) : ∃ q : ℕ, q.Prime ∧ q < 806 ∧ (concat 806 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_807 (hp : Nat.Prime 807) : ∃ q : ℕ, q.Prime ∧ q < 807 ∧ (concat 807 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_808 (hp : Nat.Prime 808) : ∃ q : ℕ, q.Prime ∧ q < 808 ∧ (concat 808 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_809 (hp : Nat.Prime 809) : ∃ q : ℕ, q.Prime ∧ q < 809 ∧ (concat 809 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_810 (hp : Nat.Prime 810) : ∃ q : ℕ, q.Prime ∧ q < 810 ∧ (concat 810 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_811 (hp : Nat.Prime 811) : ∃ q : ℕ, q.Prime ∧ q < 811 ∧ (concat 811 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_812 (hp : Nat.Prime 812) : ∃ q : ℕ, q.Prime ∧ q < 812 ∧ (concat 812 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_813 (hp : Nat.Prime 813) : ∃ q : ℕ, q.Prime ∧ q < 813 ∧ (concat 813 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_814 (hp : Nat.Prime 814) : ∃ q : ℕ, q.Prime ∧ q < 814 ∧ (concat 814 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_815 (hp : Nat.Prime 815) : ∃ q : ℕ, q.Prime ∧ q < 815 ∧ (concat 815 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_816 (hp : Nat.Prime 816) : ∃ q : ℕ, q.Prime ∧ q < 816 ∧ (concat 816 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_817 (hp : Nat.Prime 817) : ∃ q : ℕ, q.Prime ∧ q < 817 ∧ (concat 817 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_818 (hp : Nat.Prime 818) : ∃ q : ℕ, q.Prime ∧ q < 818 ∧ (concat 818 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_819 (hp : Nat.Prime 819) : ∃ q : ℕ, q.Prime ∧ q < 819 ∧ (concat 819 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_820 (hp : Nat.Prime 820) : ∃ q : ℕ, q.Prime ∧ q < 820 ∧ (concat 820 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_821 (hp : Nat.Prime 821) : ∃ q : ℕ, q.Prime ∧ q < 821 ∧ (concat 821 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_822 (hp : Nat.Prime 822) : ∃ q : ℕ, q.Prime ∧ q < 822 ∧ (concat 822 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_823 (hp : Nat.Prime 823) : ∃ q : ℕ, q.Prime ∧ q < 823 ∧ (concat 823 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_824 (hp : Nat.Prime 824) : ∃ q : ℕ, q.Prime ∧ q < 824 ∧ (concat 824 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_825 (hp : Nat.Prime 825) : ∃ q : ℕ, q.Prime ∧ q < 825 ∧ (concat 825 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_826 (hp : Nat.Prime 826) : ∃ q : ℕ, q.Prime ∧ q < 826 ∧ (concat 826 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_827 (hp : Nat.Prime 827) : ∃ q : ℕ, q.Prime ∧ q < 827 ∧ (concat 827 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_828 (hp : Nat.Prime 828) : ∃ q : ℕ, q.Prime ∧ q < 828 ∧ (concat 828 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_829 (hp : Nat.Prime 829) : ∃ q : ℕ, q.Prime ∧ q < 829 ∧ (concat 829 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_830 (hp : Nat.Prime 830) : ∃ q : ℕ, q.Prime ∧ q < 830 ∧ (concat 830 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_831 (hp : Nat.Prime 831) : ∃ q : ℕ, q.Prime ∧ q < 831 ∧ (concat 831 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_832 (hp : Nat.Prime 832) : ∃ q : ℕ, q.Prime ∧ q < 832 ∧ (concat 832 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_833 (hp : Nat.Prime 833) : ∃ q : ℕ, q.Prime ∧ q < 833 ∧ (concat 833 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_834 (hp : Nat.Prime 834) : ∃ q : ℕ, q.Prime ∧ q < 834 ∧ (concat 834 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_835 (hp : Nat.Prime 835) : ∃ q : ℕ, q.Prime ∧ q < 835 ∧ (concat 835 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_836 (hp : Nat.Prime 836) : ∃ q : ℕ, q.Prime ∧ q < 836 ∧ (concat 836 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_837 (hp : Nat.Prime 837) : ∃ q : ℕ, q.Prime ∧ q < 837 ∧ (concat 837 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_838 (hp : Nat.Prime 838) : ∃ q : ℕ, q.Prime ∧ q < 838 ∧ (concat 838 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_839 (hp : Nat.Prime 839) : ∃ q : ℕ, q.Prime ∧ q < 839 ∧ (concat 839 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_840 (hp : Nat.Prime 840) : ∃ q : ℕ, q.Prime ∧ q < 840 ∧ (concat 840 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_841 (hp : Nat.Prime 841) : ∃ q : ℕ, q.Prime ∧ q < 841 ∧ (concat 841 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_842 (hp : Nat.Prime 842) : ∃ q : ℕ, q.Prime ∧ q < 842 ∧ (concat 842 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_843 (hp : Nat.Prime 843) : ∃ q : ℕ, q.Prime ∧ q < 843 ∧ (concat 843 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_844 (hp : Nat.Prime 844) : ∃ q : ℕ, q.Prime ∧ q < 844 ∧ (concat 844 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_845 (hp : Nat.Prime 845) : ∃ q : ℕ, q.Prime ∧ q < 845 ∧ (concat 845 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_846 (hp : Nat.Prime 846) : ∃ q : ℕ, q.Prime ∧ q < 846 ∧ (concat 846 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_847 (hp : Nat.Prime 847) : ∃ q : ℕ, q.Prime ∧ q < 847 ∧ (concat 847 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_848 (hp : Nat.Prime 848) : ∃ q : ℕ, q.Prime ∧ q < 848 ∧ (concat 848 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_849 (hp : Nat.Prime 849) : ∃ q : ℕ, q.Prime ∧ q < 849 ∧ (concat 849 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_850 (hp : Nat.Prime 850) : ∃ q : ℕ, q.Prime ∧ q < 850 ∧ (concat 850 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_851 (hp : Nat.Prime 851) : ∃ q : ℕ, q.Prime ∧ q < 851 ∧ (concat 851 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_852 (hp : Nat.Prime 852) : ∃ q : ℕ, q.Prime ∧ q < 852 ∧ (concat 852 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_853 (hp : Nat.Prime 853) : ∃ q : ℕ, q.Prime ∧ q < 853 ∧ (concat 853 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_854 (hp : Nat.Prime 854) : ∃ q : ℕ, q.Prime ∧ q < 854 ∧ (concat 854 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_855 (hp : Nat.Prime 855) : ∃ q : ℕ, q.Prime ∧ q < 855 ∧ (concat 855 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_856 (hp : Nat.Prime 856) : ∃ q : ℕ, q.Prime ∧ q < 856 ∧ (concat 856 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_857 (hp : Nat.Prime 857) : ∃ q : ℕ, q.Prime ∧ q < 857 ∧ (concat 857 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_858 (hp : Nat.Prime 858) : ∃ q : ℕ, q.Prime ∧ q < 858 ∧ (concat 858 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_859 (hp : Nat.Prime 859) : ∃ q : ℕ, q.Prime ∧ q < 859 ∧ (concat 859 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_860 (hp : Nat.Prime 860) : ∃ q : ℕ, q.Prime ∧ q < 860 ∧ (concat 860 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_861 (hp : Nat.Prime 861) : ∃ q : ℕ, q.Prime ∧ q < 861 ∧ (concat 861 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_862 (hp : Nat.Prime 862) : ∃ q : ℕ, q.Prime ∧ q < 862 ∧ (concat 862 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_863 (hp : Nat.Prime 863) : ∃ q : ℕ, q.Prime ∧ q < 863 ∧ (concat 863 q).Prime :=
  ⟨11, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 11).length = 2 by decide]; norm_num⟩
private theorem exists_864 (hp : Nat.Prime 864) : ∃ q : ℕ, q.Prime ∧ q < 864 ∧ (concat 864 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_865 (hp : Nat.Prime 865) : ∃ q : ℕ, q.Prime ∧ q < 865 ∧ (concat 865 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_866 (hp : Nat.Prime 866) : ∃ q : ℕ, q.Prime ∧ q < 866 ∧ (concat 866 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_867 (hp : Nat.Prime 867) : ∃ q : ℕ, q.Prime ∧ q < 867 ∧ (concat 867 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_868 (hp : Nat.Prime 868) : ∃ q : ℕ, q.Prime ∧ q < 868 ∧ (concat 868 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_869 (hp : Nat.Prime 869) : ∃ q : ℕ, q.Prime ∧ q < 869 ∧ (concat 869 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_870 (hp : Nat.Prime 870) : ∃ q : ℕ, q.Prime ∧ q < 870 ∧ (concat 870 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_871 (hp : Nat.Prime 871) : ∃ q : ℕ, q.Prime ∧ q < 871 ∧ (concat 871 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_872 (hp : Nat.Prime 872) : ∃ q : ℕ, q.Prime ∧ q < 872 ∧ (concat 872 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_873 (hp : Nat.Prime 873) : ∃ q : ℕ, q.Prime ∧ q < 873 ∧ (concat 873 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_874 (hp : Nat.Prime 874) : ∃ q : ℕ, q.Prime ∧ q < 874 ∧ (concat 874 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_875 (hp : Nat.Prime 875) : ∃ q : ℕ, q.Prime ∧ q < 875 ∧ (concat 875 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_876 (hp : Nat.Prime 876) : ∃ q : ℕ, q.Prime ∧ q < 876 ∧ (concat 876 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_877 (hp : Nat.Prime 877) : ∃ q : ℕ, q.Prime ∧ q < 877 ∧ (concat 877 q).Prime :=
  ⟨19, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 19).length = 2 by decide]; norm_num⟩
private theorem exists_878 (hp : Nat.Prime 878) : ∃ q : ℕ, q.Prime ∧ q < 878 ∧ (concat 878 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_879 (hp : Nat.Prime 879) : ∃ q : ℕ, q.Prime ∧ q < 879 ∧ (concat 879 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_880 (hp : Nat.Prime 880) : ∃ q : ℕ, q.Prime ∧ q < 880 ∧ (concat 880 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_881 (hp : Nat.Prime 881) : ∃ q : ℕ, q.Prime ∧ q < 881 ∧ (concat 881 q).Prime :=
  ⟨17, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 17).length = 2 by decide]; norm_num⟩
private theorem exists_882 (hp : Nat.Prime 882) : ∃ q : ℕ, q.Prime ∧ q < 882 ∧ (concat 882 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_883 (hp : Nat.Prime 883) : ∃ q : ℕ, q.Prime ∧ q < 883 ∧ (concat 883 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_884 (hp : Nat.Prime 884) : ∃ q : ℕ, q.Prime ∧ q < 884 ∧ (concat 884 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_885 (hp : Nat.Prime 885) : ∃ q : ℕ, q.Prime ∧ q < 885 ∧ (concat 885 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_886 (hp : Nat.Prime 886) : ∃ q : ℕ, q.Prime ∧ q < 886 ∧ (concat 886 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_887 (hp : Nat.Prime 887) : ∃ q : ℕ, q.Prime ∧ q < 887 ∧ (concat 887 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_888 (hp : Nat.Prime 888) : ∃ q : ℕ, q.Prime ∧ q < 888 ∧ (concat 888 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_889 (hp : Nat.Prime 889) : ∃ q : ℕ, q.Prime ∧ q < 889 ∧ (concat 889 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_890 (hp : Nat.Prime 890) : ∃ q : ℕ, q.Prime ∧ q < 890 ∧ (concat 890 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_891 (hp : Nat.Prime 891) : ∃ q : ℕ, q.Prime ∧ q < 891 ∧ (concat 891 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_892 (hp : Nat.Prime 892) : ∃ q : ℕ, q.Prime ∧ q < 892 ∧ (concat 892 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_893 (hp : Nat.Prime 893) : ∃ q : ℕ, q.Prime ∧ q < 893 ∧ (concat 893 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_894 (hp : Nat.Prime 894) : ∃ q : ℕ, q.Prime ∧ q < 894 ∧ (concat 894 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_895 (hp : Nat.Prime 895) : ∃ q : ℕ, q.Prime ∧ q < 895 ∧ (concat 895 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_896 (hp : Nat.Prime 896) : ∃ q : ℕ, q.Prime ∧ q < 896 ∧ (concat 896 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_897 (hp : Nat.Prime 897) : ∃ q : ℕ, q.Prime ∧ q < 897 ∧ (concat 897 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_898 (hp : Nat.Prime 898) : ∃ q : ℕ, q.Prime ∧ q < 898 ∧ (concat 898 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_899 (hp : Nat.Prime 899) : ∃ q : ℕ, q.Prime ∧ q < 899 ∧ (concat 899 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_900 (hp : Nat.Prime 900) : ∃ q : ℕ, q.Prime ∧ q < 900 ∧ (concat 900 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_901 (hp : Nat.Prime 901) : ∃ q : ℕ, q.Prime ∧ q < 901 ∧ (concat 901 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_902 (hp : Nat.Prime 902) : ∃ q : ℕ, q.Prime ∧ q < 902 ∧ (concat 902 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_903 (hp : Nat.Prime 903) : ∃ q : ℕ, q.Prime ∧ q < 903 ∧ (concat 903 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_904 (hp : Nat.Prime 904) : ∃ q : ℕ, q.Prime ∧ q < 904 ∧ (concat 904 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_905 (hp : Nat.Prime 905) : ∃ q : ℕ, q.Prime ∧ q < 905 ∧ (concat 905 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_906 (hp : Nat.Prime 906) : ∃ q : ℕ, q.Prime ∧ q < 906 ∧ (concat 906 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_907 (hp : Nat.Prime 907) : ∃ q : ℕ, q.Prime ∧ q < 907 ∧ (concat 907 q).Prime :=
  ⟨31, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 31).length = 2 by decide]; norm_num⟩
private theorem exists_908 (hp : Nat.Prime 908) : ∃ q : ℕ, q.Prime ∧ q < 908 ∧ (concat 908 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_909 (hp : Nat.Prime 909) : ∃ q : ℕ, q.Prime ∧ q < 909 ∧ (concat 909 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_910 (hp : Nat.Prime 910) : ∃ q : ℕ, q.Prime ∧ q < 910 ∧ (concat 910 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_911 (hp : Nat.Prime 911) : ∃ q : ℕ, q.Prime ∧ q < 911 ∧ (concat 911 q).Prime :=
  ⟨29, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 29).length = 2 by decide]; norm_num⟩
private theorem exists_912 (hp : Nat.Prime 912) : ∃ q : ℕ, q.Prime ∧ q < 912 ∧ (concat 912 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_913 (hp : Nat.Prime 913) : ∃ q : ℕ, q.Prime ∧ q < 913 ∧ (concat 913 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_914 (hp : Nat.Prime 914) : ∃ q : ℕ, q.Prime ∧ q < 914 ∧ (concat 914 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_915 (hp : Nat.Prime 915) : ∃ q : ℕ, q.Prime ∧ q < 915 ∧ (concat 915 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_916 (hp : Nat.Prime 916) : ∃ q : ℕ, q.Prime ∧ q < 916 ∧ (concat 916 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_917 (hp : Nat.Prime 917) : ∃ q : ℕ, q.Prime ∧ q < 917 ∧ (concat 917 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_918 (hp : Nat.Prime 918) : ∃ q : ℕ, q.Prime ∧ q < 918 ∧ (concat 918 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_919 (hp : Nat.Prime 919) : ∃ q : ℕ, q.Prime ∧ q < 919 ∧ (concat 919 q).Prime :=
  ⟨43, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 43).length = 2 by decide]; norm_num⟩
private theorem exists_920 (hp : Nat.Prime 920) : ∃ q : ℕ, q.Prime ∧ q < 920 ∧ (concat 920 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_921 (hp : Nat.Prime 921) : ∃ q : ℕ, q.Prime ∧ q < 921 ∧ (concat 921 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_922 (hp : Nat.Prime 922) : ∃ q : ℕ, q.Prime ∧ q < 922 ∧ (concat 922 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_923 (hp : Nat.Prime 923) : ∃ q : ℕ, q.Prime ∧ q < 923 ∧ (concat 923 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_924 (hp : Nat.Prime 924) : ∃ q : ℕ, q.Prime ∧ q < 924 ∧ (concat 924 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_925 (hp : Nat.Prime 925) : ∃ q : ℕ, q.Prime ∧ q < 925 ∧ (concat 925 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_926 (hp : Nat.Prime 926) : ∃ q : ℕ, q.Prime ∧ q < 926 ∧ (concat 926 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_927 (hp : Nat.Prime 927) : ∃ q : ℕ, q.Prime ∧ q < 927 ∧ (concat 927 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_928 (hp : Nat.Prime 928) : ∃ q : ℕ, q.Prime ∧ q < 928 ∧ (concat 928 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_929 (hp : Nat.Prime 929) : ∃ q : ℕ, q.Prime ∧ q < 929 ∧ (concat 929 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_930 (hp : Nat.Prime 930) : ∃ q : ℕ, q.Prime ∧ q < 930 ∧ (concat 930 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_931 (hp : Nat.Prime 931) : ∃ q : ℕ, q.Prime ∧ q < 931 ∧ (concat 931 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_932 (hp : Nat.Prime 932) : ∃ q : ℕ, q.Prime ∧ q < 932 ∧ (concat 932 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_933 (hp : Nat.Prime 933) : ∃ q : ℕ, q.Prime ∧ q < 933 ∧ (concat 933 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_934 (hp : Nat.Prime 934) : ∃ q : ℕ, q.Prime ∧ q < 934 ∧ (concat 934 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_935 (hp : Nat.Prime 935) : ∃ q : ℕ, q.Prime ∧ q < 935 ∧ (concat 935 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_936 (hp : Nat.Prime 936) : ∃ q : ℕ, q.Prime ∧ q < 936 ∧ (concat 936 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_937 (hp : Nat.Prime 937) : ∃ q : ℕ, q.Prime ∧ q < 937 ∧ (concat 937 q).Prime :=
  ⟨7, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 7).length = 1 by decide]; norm_num⟩
private theorem exists_938 (hp : Nat.Prime 938) : ∃ q : ℕ, q.Prime ∧ q < 938 ∧ (concat 938 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_939 (hp : Nat.Prime 939) : ∃ q : ℕ, q.Prime ∧ q < 939 ∧ (concat 939 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_940 (hp : Nat.Prime 940) : ∃ q : ℕ, q.Prime ∧ q < 940 ∧ (concat 940 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_941 (hp : Nat.Prime 941) : ∃ q : ℕ, q.Prime ∧ q < 941 ∧ (concat 941 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_942 (hp : Nat.Prime 942) : ∃ q : ℕ, q.Prime ∧ q < 942 ∧ (concat 942 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_943 (hp : Nat.Prime 943) : ∃ q : ℕ, q.Prime ∧ q < 943 ∧ (concat 943 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_944 (hp : Nat.Prime 944) : ∃ q : ℕ, q.Prime ∧ q < 944 ∧ (concat 944 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_945 (hp : Nat.Prime 945) : ∃ q : ℕ, q.Prime ∧ q < 945 ∧ (concat 945 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_946 (hp : Nat.Prime 946) : ∃ q : ℕ, q.Prime ∧ q < 946 ∧ (concat 946 q).Prime :=
  absurd hp (by norm_num)
private theorem exists_947 (hp : Nat.Prime 947) : ∃ q : ℕ, q.Prime ∧ q < 947 ∧ (concat 947 q).Prime :=
  ⟨3, by norm_num, by norm_num, by unfold concat; rw [show (Nat.digits 10 3).length = 1 by decide]; norm_num⟩
private theorem exists_block_32_51 (p : ℕ) (hlo : 32 ≤ p) (hhi : p ≤ 51) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_32 hp
  · exact exists_33 hp
  · exact exists_34 hp
  · exact exists_35 hp
  · exact exists_36 hp
  · exact exists_37 hp
  · exact exists_38 hp
  · exact exists_39 hp
  · exact exists_40 hp
  · exact exists_41 hp
  · exact exists_42 hp
  · exact exists_43 hp
  · exact exists_44 hp
  · exact exists_45 hp
  · exact exists_46 hp
  · exact exists_47 hp
  · exact exists_48 hp
  · exact exists_49 hp
  · exact exists_50 hp
  · exact exists_51 hp
private theorem exists_block_52_71 (p : ℕ) (hlo : 52 ≤ p) (hhi : p ≤ 71) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_52 hp
  · exact exists_53 hp
  · exact exists_54 hp
  · exact exists_55 hp
  · exact exists_56 hp
  · exact exists_57 hp
  · exact exists_58 hp
  · exact exists_59 hp
  · exact exists_60 hp
  · exact exists_61 hp
  · exact exists_62 hp
  · exact exists_63 hp
  · exact exists_64 hp
  · exact exists_65 hp
  · exact exists_66 hp
  · exact exists_67 hp
  · exact exists_68 hp
  · exact exists_69 hp
  · exact exists_70 hp
  · exact exists_71 hp
private theorem exists_block_72_91 (p : ℕ) (hlo : 72 ≤ p) (hhi : p ≤ 91) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_72 hp
  · exact exists_73 hp
  · exact exists_74 hp
  · exact exists_75 hp
  · exact exists_76 hp
  · exact exists_77 hp
  · exact exists_78 hp
  · exact exists_79 hp
  · exact exists_80 hp
  · exact exists_81 hp
  · exact exists_82 hp
  · exact exists_83 hp
  · exact exists_84 hp
  · exact exists_85 hp
  · exact exists_86 hp
  · exact exists_87 hp
  · exact exists_88 hp
  · exact exists_89 hp
  · exact exists_90 hp
  · exact exists_91 hp
private theorem exists_block_92_111 (p : ℕ) (hlo : 92 ≤ p) (hhi : p ≤ 111) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_92 hp
  · exact exists_93 hp
  · exact exists_94 hp
  · exact exists_95 hp
  · exact exists_96 hp
  · exact exists_97 hp
  · exact exists_98 hp
  · exact exists_99 hp
  · exact exists_100 hp
  · exact exists_101 hp
  · exact exists_102 hp
  · exact exists_103 hp
  · exact exists_104 hp
  · exact exists_105 hp
  · exact exists_106 hp
  · exact exists_107 hp
  · exact exists_108 hp
  · exact exists_109 hp
  · exact exists_110 hp
  · exact exists_111 hp
private theorem exists_block_112_131 (p : ℕ) (hlo : 112 ≤ p) (hhi : p ≤ 131) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_112 hp
  · exact exists_113 hp
  · exact exists_114 hp
  · exact exists_115 hp
  · exact exists_116 hp
  · exact exists_117 hp
  · exact exists_118 hp
  · exact exists_119 hp
  · exact exists_120 hp
  · exact exists_121 hp
  · exact exists_122 hp
  · exact exists_123 hp
  · exact exists_124 hp
  · exact exists_125 hp
  · exact exists_126 hp
  · exact exists_127 hp
  · exact exists_128 hp
  · exact exists_129 hp
  · exact exists_130 hp
  · exact exists_131 hp
private theorem exists_block_132_151 (p : ℕ) (hlo : 132 ≤ p) (hhi : p ≤ 151) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_132 hp
  · exact exists_133 hp
  · exact exists_134 hp
  · exact exists_135 hp
  · exact exists_136 hp
  · exact exists_137 hp
  · exact exists_138 hp
  · exact exists_139 hp
  · exact exists_140 hp
  · exact exists_141 hp
  · exact exists_142 hp
  · exact exists_143 hp
  · exact exists_144 hp
  · exact exists_145 hp
  · exact exists_146 hp
  · exact exists_147 hp
  · exact exists_148 hp
  · exact exists_149 hp
  · exact exists_150 hp
  · exact exists_151 hp
private theorem exists_block_152_171 (p : ℕ) (hlo : 152 ≤ p) (hhi : p ≤ 171) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_152 hp
  · exact exists_153 hp
  · exact exists_154 hp
  · exact exists_155 hp
  · exact exists_156 hp
  · exact exists_157 hp
  · exact exists_158 hp
  · exact exists_159 hp
  · exact exists_160 hp
  · exact exists_161 hp
  · exact exists_162 hp
  · exact exists_163 hp
  · exact exists_164 hp
  · exact exists_165 hp
  · exact exists_166 hp
  · exact exists_167 hp
  · exact exists_168 hp
  · exact exists_169 hp
  · exact exists_170 hp
  · exact exists_171 hp
private theorem exists_block_172_191 (p : ℕ) (hlo : 172 ≤ p) (hhi : p ≤ 191) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_172 hp
  · exact exists_173 hp
  · exact exists_174 hp
  · exact exists_175 hp
  · exact exists_176 hp
  · exact exists_177 hp
  · exact exists_178 hp
  · exact exists_179 hp
  · exact exists_180 hp
  · exact exists_181 hp
  · exact exists_182 hp
  · exact exists_183 hp
  · exact exists_184 hp
  · exact exists_185 hp
  · exact exists_186 hp
  · exact exists_187 hp
  · exact exists_188 hp
  · exact exists_189 hp
  · exact exists_190 hp
  · exact exists_191 hp
private theorem exists_block_192_211 (p : ℕ) (hlo : 192 ≤ p) (hhi : p ≤ 211) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_192 hp
  · exact exists_193 hp
  · exact exists_194 hp
  · exact exists_195 hp
  · exact exists_196 hp
  · exact exists_197 hp
  · exact exists_198 hp
  · exact exists_199 hp
  · exact exists_200 hp
  · exact exists_201 hp
  · exact exists_202 hp
  · exact exists_203 hp
  · exact exists_204 hp
  · exact exists_205 hp
  · exact exists_206 hp
  · exact exists_207 hp
  · exact exists_208 hp
  · exact exists_209 hp
  · exact exists_210 hp
  · exact exists_211 hp
private theorem exists_block_212_231 (p : ℕ) (hlo : 212 ≤ p) (hhi : p ≤ 231) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_212 hp
  · exact exists_213 hp
  · exact exists_214 hp
  · exact exists_215 hp
  · exact exists_216 hp
  · exact exists_217 hp
  · exact exists_218 hp
  · exact exists_219 hp
  · exact exists_220 hp
  · exact exists_221 hp
  · exact exists_222 hp
  · exact exists_223 hp
  · exact exists_224 hp
  · exact exists_225 hp
  · exact exists_226 hp
  · exact exists_227 hp
  · exact exists_228 hp
  · exact exists_229 hp
  · exact exists_230 hp
  · exact exists_231 hp
private theorem exists_block_232_251 (p : ℕ) (hlo : 232 ≤ p) (hhi : p ≤ 251) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_232 hp
  · exact exists_233 hp
  · exact exists_234 hp
  · exact exists_235 hp
  · exact exists_236 hp
  · exact exists_237 hp
  · exact exists_238 hp
  · exact exists_239 hp
  · exact exists_240 hp
  · exact exists_241 hp
  · exact exists_242 hp
  · exact exists_243 hp
  · exact exists_244 hp
  · exact exists_245 hp
  · exact exists_246 hp
  · exact exists_247 hp
  · exact exists_248 hp
  · exact exists_249 hp
  · exact exists_250 hp
  · exact exists_251 hp
private theorem exists_block_252_271 (p : ℕ) (hlo : 252 ≤ p) (hhi : p ≤ 271) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_252 hp
  · exact exists_253 hp
  · exact exists_254 hp
  · exact exists_255 hp
  · exact exists_256 hp
  · exact exists_257 hp
  · exact exists_258 hp
  · exact exists_259 hp
  · exact exists_260 hp
  · exact exists_261 hp
  · exact exists_262 hp
  · exact exists_263 hp
  · exact exists_264 hp
  · exact exists_265 hp
  · exact exists_266 hp
  · exact exists_267 hp
  · exact exists_268 hp
  · exact exists_269 hp
  · exact exists_270 hp
  · exact exists_271 hp
private theorem exists_block_272_291 (p : ℕ) (hlo : 272 ≤ p) (hhi : p ≤ 291) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_272 hp
  · exact exists_273 hp
  · exact exists_274 hp
  · exact exists_275 hp
  · exact exists_276 hp
  · exact exists_277 hp
  · exact exists_278 hp
  · exact exists_279 hp
  · exact exists_280 hp
  · exact exists_281 hp
  · exact exists_282 hp
  · exact exists_283 hp
  · exact exists_284 hp
  · exact exists_285 hp
  · exact exists_286 hp
  · exact exists_287 hp
  · exact exists_288 hp
  · exact exists_289 hp
  · exact exists_290 hp
  · exact exists_291 hp
private theorem exists_block_292_311 (p : ℕ) (hlo : 292 ≤ p) (hhi : p ≤ 311) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_292 hp
  · exact exists_293 hp
  · exact exists_294 hp
  · exact exists_295 hp
  · exact exists_296 hp
  · exact exists_297 hp
  · exact exists_298 hp
  · exact exists_299 hp
  · exact exists_300 hp
  · exact exists_301 hp
  · exact exists_302 hp
  · exact exists_303 hp
  · exact exists_304 hp
  · exact exists_305 hp
  · exact exists_306 hp
  · exact exists_307 hp
  · exact exists_308 hp
  · exact exists_309 hp
  · exact exists_310 hp
  · exact exists_311 hp
private theorem exists_block_312_331 (p : ℕ) (hlo : 312 ≤ p) (hhi : p ≤ 331) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_312 hp
  · exact exists_313 hp
  · exact exists_314 hp
  · exact exists_315 hp
  · exact exists_316 hp
  · exact exists_317 hp
  · exact exists_318 hp
  · exact exists_319 hp
  · exact exists_320 hp
  · exact exists_321 hp
  · exact exists_322 hp
  · exact exists_323 hp
  · exact exists_324 hp
  · exact exists_325 hp
  · exact exists_326 hp
  · exact exists_327 hp
  · exact exists_328 hp
  · exact exists_329 hp
  · exact exists_330 hp
  · exact exists_331 hp
private theorem exists_block_332_351 (p : ℕ) (hlo : 332 ≤ p) (hhi : p ≤ 351) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_332 hp
  · exact exists_333 hp
  · exact exists_334 hp
  · exact exists_335 hp
  · exact exists_336 hp
  · exact exists_337 hp
  · exact exists_338 hp
  · exact exists_339 hp
  · exact exists_340 hp
  · exact exists_341 hp
  · exact exists_342 hp
  · exact exists_343 hp
  · exact exists_344 hp
  · exact exists_345 hp
  · exact exists_346 hp
  · exact exists_347 hp
  · exact exists_348 hp
  · exact exists_349 hp
  · exact exists_350 hp
  · exact exists_351 hp
private theorem exists_block_352_371 (p : ℕ) (hlo : 352 ≤ p) (hhi : p ≤ 371) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_352 hp
  · exact exists_353 hp
  · exact exists_354 hp
  · exact exists_355 hp
  · exact exists_356 hp
  · exact exists_357 hp
  · exact exists_358 hp
  · exact exists_359 hp
  · exact exists_360 hp
  · exact exists_361 hp
  · exact exists_362 hp
  · exact exists_363 hp
  · exact exists_364 hp
  · exact exists_365 hp
  · exact exists_366 hp
  · exact exists_367 hp
  · exact exists_368 hp
  · exact exists_369 hp
  · exact exists_370 hp
  · exact exists_371 hp
private theorem exists_block_372_391 (p : ℕ) (hlo : 372 ≤ p) (hhi : p ≤ 391) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_372 hp
  · exact exists_373 hp
  · exact exists_374 hp
  · exact exists_375 hp
  · exact exists_376 hp
  · exact exists_377 hp
  · exact exists_378 hp
  · exact exists_379 hp
  · exact exists_380 hp
  · exact exists_381 hp
  · exact exists_382 hp
  · exact exists_383 hp
  · exact exists_384 hp
  · exact exists_385 hp
  · exact exists_386 hp
  · exact exists_387 hp
  · exact exists_388 hp
  · exact exists_389 hp
  · exact exists_390 hp
  · exact exists_391 hp
private theorem exists_block_392_411 (p : ℕ) (hlo : 392 ≤ p) (hhi : p ≤ 411) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_392 hp
  · exact exists_393 hp
  · exact exists_394 hp
  · exact exists_395 hp
  · exact exists_396 hp
  · exact exists_397 hp
  · exact exists_398 hp
  · exact exists_399 hp
  · exact exists_400 hp
  · exact exists_401 hp
  · exact exists_402 hp
  · exact exists_403 hp
  · exact exists_404 hp
  · exact exists_405 hp
  · exact exists_406 hp
  · exact exists_407 hp
  · exact exists_408 hp
  · exact exists_409 hp
  · exact exists_410 hp
  · exact exists_411 hp
private theorem exists_block_412_431 (p : ℕ) (hlo : 412 ≤ p) (hhi : p ≤ 431) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_412 hp
  · exact exists_413 hp
  · exact exists_414 hp
  · exact exists_415 hp
  · exact exists_416 hp
  · exact exists_417 hp
  · exact exists_418 hp
  · exact exists_419 hp
  · exact exists_420 hp
  · exact exists_421 hp
  · exact exists_422 hp
  · exact exists_423 hp
  · exact exists_424 hp
  · exact exists_425 hp
  · exact exists_426 hp
  · exact exists_427 hp
  · exact exists_428 hp
  · exact exists_429 hp
  · exact exists_430 hp
  · exact exists_431 hp
private theorem exists_block_432_451 (p : ℕ) (hlo : 432 ≤ p) (hhi : p ≤ 451) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_432 hp
  · exact exists_433 hp
  · exact exists_434 hp
  · exact exists_435 hp
  · exact exists_436 hp
  · exact exists_437 hp
  · exact exists_438 hp
  · exact exists_439 hp
  · exact exists_440 hp
  · exact exists_441 hp
  · exact exists_442 hp
  · exact exists_443 hp
  · exact exists_444 hp
  · exact exists_445 hp
  · exact exists_446 hp
  · exact exists_447 hp
  · exact exists_448 hp
  · exact exists_449 hp
  · exact exists_450 hp
  · exact exists_451 hp
private theorem exists_block_452_471 (p : ℕ) (hlo : 452 ≤ p) (hhi : p ≤ 471) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_452 hp
  · exact exists_453 hp
  · exact exists_454 hp
  · exact exists_455 hp
  · exact exists_456 hp
  · exact exists_457 hp
  · exact exists_458 hp
  · exact exists_459 hp
  · exact exists_460 hp
  · exact exists_461 hp
  · exact exists_462 hp
  · exact exists_463 hp
  · exact exists_464 hp
  · exact exists_465 hp
  · exact exists_466 hp
  · exact exists_467 hp
  · exact exists_468 hp
  · exact exists_469 hp
  · exact exists_470 hp
  · exact exists_471 hp
private theorem exists_block_472_491 (p : ℕ) (hlo : 472 ≤ p) (hhi : p ≤ 491) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_472 hp
  · exact exists_473 hp
  · exact exists_474 hp
  · exact exists_475 hp
  · exact exists_476 hp
  · exact exists_477 hp
  · exact exists_478 hp
  · exact exists_479 hp
  · exact exists_480 hp
  · exact exists_481 hp
  · exact exists_482 hp
  · exact exists_483 hp
  · exact exists_484 hp
  · exact exists_485 hp
  · exact exists_486 hp
  · exact exists_487 hp
  · exact exists_488 hp
  · exact exists_489 hp
  · exact exists_490 hp
  · exact exists_491 hp
private theorem exists_block_492_511 (p : ℕ) (hlo : 492 ≤ p) (hhi : p ≤ 511) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_492 hp
  · exact exists_493 hp
  · exact exists_494 hp
  · exact exists_495 hp
  · exact exists_496 hp
  · exact exists_497 hp
  · exact exists_498 hp
  · exact exists_499 hp
  · exact exists_500 hp
  · exact exists_501 hp
  · exact exists_502 hp
  · exact exists_503 hp
  · exact exists_504 hp
  · exact exists_505 hp
  · exact exists_506 hp
  · exact exists_507 hp
  · exact exists_508 hp
  · exact exists_509 hp
  · exact exists_510 hp
  · exact exists_511 hp
private theorem exists_block_512_531 (p : ℕ) (hlo : 512 ≤ p) (hhi : p ≤ 531) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_512 hp
  · exact exists_513 hp
  · exact exists_514 hp
  · exact exists_515 hp
  · exact exists_516 hp
  · exact exists_517 hp
  · exact exists_518 hp
  · exact exists_519 hp
  · exact exists_520 hp
  · exact exists_521 hp
  · exact exists_522 hp
  · exact exists_523 hp
  · exact exists_524 hp
  · exact exists_525 hp
  · exact exists_526 hp
  · exact exists_527 hp
  · exact exists_528 hp
  · exact exists_529 hp
  · exact exists_530 hp
  · exact exists_531 hp
private theorem exists_block_532_551 (p : ℕ) (hlo : 532 ≤ p) (hhi : p ≤ 551) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_532 hp
  · exact exists_533 hp
  · exact exists_534 hp
  · exact exists_535 hp
  · exact exists_536 hp
  · exact exists_537 hp
  · exact exists_538 hp
  · exact exists_539 hp
  · exact exists_540 hp
  · exact exists_541 hp
  · exact exists_542 hp
  · exact exists_543 hp
  · exact exists_544 hp
  · exact exists_545 hp
  · exact exists_546 hp
  · exact exists_547 hp
  · exact exists_548 hp
  · exact exists_549 hp
  · exact exists_550 hp
  · exact exists_551 hp
private theorem exists_block_552_571 (p : ℕ) (hlo : 552 ≤ p) (hhi : p ≤ 571) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_552 hp
  · exact exists_553 hp
  · exact exists_554 hp
  · exact exists_555 hp
  · exact exists_556 hp
  · exact exists_557 hp
  · exact exists_558 hp
  · exact exists_559 hp
  · exact exists_560 hp
  · exact exists_561 hp
  · exact exists_562 hp
  · exact exists_563 hp
  · exact exists_564 hp
  · exact exists_565 hp
  · exact exists_566 hp
  · exact exists_567 hp
  · exact exists_568 hp
  · exact exists_569 hp
  · exact exists_570 hp
  · exact exists_571 hp
private theorem exists_block_572_591 (p : ℕ) (hlo : 572 ≤ p) (hhi : p ≤ 591) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_572 hp
  · exact exists_573 hp
  · exact exists_574 hp
  · exact exists_575 hp
  · exact exists_576 hp
  · exact exists_577 hp
  · exact exists_578 hp
  · exact exists_579 hp
  · exact exists_580 hp
  · exact exists_581 hp
  · exact exists_582 hp
  · exact exists_583 hp
  · exact exists_584 hp
  · exact exists_585 hp
  · exact exists_586 hp
  · exact exists_587 hp
  · exact exists_588 hp
  · exact exists_589 hp
  · exact exists_590 hp
  · exact exists_591 hp
private theorem exists_block_592_611 (p : ℕ) (hlo : 592 ≤ p) (hhi : p ≤ 611) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_592 hp
  · exact exists_593 hp
  · exact exists_594 hp
  · exact exists_595 hp
  · exact exists_596 hp
  · exact exists_597 hp
  · exact exists_598 hp
  · exact exists_599 hp
  · exact exists_600 hp
  · exact exists_601 hp
  · exact exists_602 hp
  · exact exists_603 hp
  · exact exists_604 hp
  · exact exists_605 hp
  · exact exists_606 hp
  · exact exists_607 hp
  · exact exists_608 hp
  · exact exists_609 hp
  · exact exists_610 hp
  · exact exists_611 hp
private theorem exists_block_612_631 (p : ℕ) (hlo : 612 ≤ p) (hhi : p ≤ 631) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_612 hp
  · exact exists_613 hp
  · exact exists_614 hp
  · exact exists_615 hp
  · exact exists_616 hp
  · exact exists_617 hp
  · exact exists_618 hp
  · exact exists_619 hp
  · exact exists_620 hp
  · exact exists_621 hp
  · exact exists_622 hp
  · exact exists_623 hp
  · exact exists_624 hp
  · exact exists_625 hp
  · exact exists_626 hp
  · exact exists_627 hp
  · exact exists_628 hp
  · exact exists_629 hp
  · exact exists_630 hp
  · exact exists_631 hp
private theorem exists_block_632_651 (p : ℕ) (hlo : 632 ≤ p) (hhi : p ≤ 651) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_632 hp
  · exact exists_633 hp
  · exact exists_634 hp
  · exact exists_635 hp
  · exact exists_636 hp
  · exact exists_637 hp
  · exact exists_638 hp
  · exact exists_639 hp
  · exact exists_640 hp
  · exact exists_641 hp
  · exact exists_642 hp
  · exact exists_643 hp
  · exact exists_644 hp
  · exact exists_645 hp
  · exact exists_646 hp
  · exact exists_647 hp
  · exact exists_648 hp
  · exact exists_649 hp
  · exact exists_650 hp
  · exact exists_651 hp
private theorem exists_block_652_671 (p : ℕ) (hlo : 652 ≤ p) (hhi : p ≤ 671) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_652 hp
  · exact exists_653 hp
  · exact exists_654 hp
  · exact exists_655 hp
  · exact exists_656 hp
  · exact exists_657 hp
  · exact exists_658 hp
  · exact exists_659 hp
  · exact exists_660 hp
  · exact exists_661 hp
  · exact exists_662 hp
  · exact exists_663 hp
  · exact exists_664 hp
  · exact exists_665 hp
  · exact exists_666 hp
  · exact exists_667 hp
  · exact exists_668 hp
  · exact exists_669 hp
  · exact exists_670 hp
  · exact exists_671 hp
private theorem exists_block_672_691 (p : ℕ) (hlo : 672 ≤ p) (hhi : p ≤ 691) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_672 hp
  · exact exists_673 hp
  · exact exists_674 hp
  · exact exists_675 hp
  · exact exists_676 hp
  · exact exists_677 hp
  · exact exists_678 hp
  · exact exists_679 hp
  · exact exists_680 hp
  · exact exists_681 hp
  · exact exists_682 hp
  · exact exists_683 hp
  · exact exists_684 hp
  · exact exists_685 hp
  · exact exists_686 hp
  · exact exists_687 hp
  · exact exists_688 hp
  · exact exists_689 hp
  · exact exists_690 hp
  · exact exists_691 hp
private theorem exists_block_692_711 (p : ℕ) (hlo : 692 ≤ p) (hhi : p ≤ 711) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_692 hp
  · exact exists_693 hp
  · exact exists_694 hp
  · exact exists_695 hp
  · exact exists_696 hp
  · exact exists_697 hp
  · exact exists_698 hp
  · exact exists_699 hp
  · exact exists_700 hp
  · exact exists_701 hp
  · exact exists_702 hp
  · exact exists_703 hp
  · exact exists_704 hp
  · exact exists_705 hp
  · exact exists_706 hp
  · exact exists_707 hp
  · exact exists_708 hp
  · exact exists_709 hp
  · exact exists_710 hp
  · exact exists_711 hp
private theorem exists_block_712_731 (p : ℕ) (hlo : 712 ≤ p) (hhi : p ≤ 731) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_712 hp
  · exact exists_713 hp
  · exact exists_714 hp
  · exact exists_715 hp
  · exact exists_716 hp
  · exact exists_717 hp
  · exact exists_718 hp
  · exact exists_719 hp
  · exact exists_720 hp
  · exact exists_721 hp
  · exact exists_722 hp
  · exact exists_723 hp
  · exact exists_724 hp
  · exact exists_725 hp
  · exact exists_726 hp
  · exact exists_727 hp
  · exact exists_728 hp
  · exact exists_729 hp
  · exact exists_730 hp
  · exact exists_731 hp
private theorem exists_block_732_751 (p : ℕ) (hlo : 732 ≤ p) (hhi : p ≤ 751) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_732 hp
  · exact exists_733 hp
  · exact exists_734 hp
  · exact exists_735 hp
  · exact exists_736 hp
  · exact exists_737 hp
  · exact exists_738 hp
  · exact exists_739 hp
  · exact exists_740 hp
  · exact exists_741 hp
  · exact exists_742 hp
  · exact exists_743 hp
  · exact exists_744 hp
  · exact exists_745 hp
  · exact exists_746 hp
  · exact exists_747 hp
  · exact exists_748 hp
  · exact exists_749 hp
  · exact exists_750 hp
  · exact exists_751 hp
private theorem exists_block_752_771 (p : ℕ) (hlo : 752 ≤ p) (hhi : p ≤ 771) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_752 hp
  · exact exists_753 hp
  · exact exists_754 hp
  · exact exists_755 hp
  · exact exists_756 hp
  · exact exists_757 hp
  · exact exists_758 hp
  · exact exists_759 hp
  · exact exists_760 hp
  · exact exists_761 hp
  · exact exists_762 hp
  · exact exists_763 hp
  · exact exists_764 hp
  · exact exists_765 hp
  · exact exists_766 hp
  · exact exists_767 hp
  · exact exists_768 hp
  · exact exists_769 hp
  · exact exists_770 hp
  · exact exists_771 hp
private theorem exists_block_772_791 (p : ℕ) (hlo : 772 ≤ p) (hhi : p ≤ 791) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_772 hp
  · exact exists_773 hp
  · exact exists_774 hp
  · exact exists_775 hp
  · exact exists_776 hp
  · exact exists_777 hp
  · exact exists_778 hp
  · exact exists_779 hp
  · exact exists_780 hp
  · exact exists_781 hp
  · exact exists_782 hp
  · exact exists_783 hp
  · exact exists_784 hp
  · exact exists_785 hp
  · exact exists_786 hp
  · exact exists_787 hp
  · exact exists_788 hp
  · exact exists_789 hp
  · exact exists_790 hp
  · exact exists_791 hp
private theorem exists_block_792_811 (p : ℕ) (hlo : 792 ≤ p) (hhi : p ≤ 811) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_792 hp
  · exact exists_793 hp
  · exact exists_794 hp
  · exact exists_795 hp
  · exact exists_796 hp
  · exact exists_797 hp
  · exact exists_798 hp
  · exact exists_799 hp
  · exact exists_800 hp
  · exact exists_801 hp
  · exact exists_802 hp
  · exact exists_803 hp
  · exact exists_804 hp
  · exact exists_805 hp
  · exact exists_806 hp
  · exact exists_807 hp
  · exact exists_808 hp
  · exact exists_809 hp
  · exact exists_810 hp
  · exact exists_811 hp
private theorem exists_block_812_831 (p : ℕ) (hlo : 812 ≤ p) (hhi : p ≤ 831) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_812 hp
  · exact exists_813 hp
  · exact exists_814 hp
  · exact exists_815 hp
  · exact exists_816 hp
  · exact exists_817 hp
  · exact exists_818 hp
  · exact exists_819 hp
  · exact exists_820 hp
  · exact exists_821 hp
  · exact exists_822 hp
  · exact exists_823 hp
  · exact exists_824 hp
  · exact exists_825 hp
  · exact exists_826 hp
  · exact exists_827 hp
  · exact exists_828 hp
  · exact exists_829 hp
  · exact exists_830 hp
  · exact exists_831 hp
private theorem exists_block_832_851 (p : ℕ) (hlo : 832 ≤ p) (hhi : p ≤ 851) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_832 hp
  · exact exists_833 hp
  · exact exists_834 hp
  · exact exists_835 hp
  · exact exists_836 hp
  · exact exists_837 hp
  · exact exists_838 hp
  · exact exists_839 hp
  · exact exists_840 hp
  · exact exists_841 hp
  · exact exists_842 hp
  · exact exists_843 hp
  · exact exists_844 hp
  · exact exists_845 hp
  · exact exists_846 hp
  · exact exists_847 hp
  · exact exists_848 hp
  · exact exists_849 hp
  · exact exists_850 hp
  · exact exists_851 hp
private theorem exists_block_852_871 (p : ℕ) (hlo : 852 ≤ p) (hhi : p ≤ 871) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_852 hp
  · exact exists_853 hp
  · exact exists_854 hp
  · exact exists_855 hp
  · exact exists_856 hp
  · exact exists_857 hp
  · exact exists_858 hp
  · exact exists_859 hp
  · exact exists_860 hp
  · exact exists_861 hp
  · exact exists_862 hp
  · exact exists_863 hp
  · exact exists_864 hp
  · exact exists_865 hp
  · exact exists_866 hp
  · exact exists_867 hp
  · exact exists_868 hp
  · exact exists_869 hp
  · exact exists_870 hp
  · exact exists_871 hp
private theorem exists_block_872_891 (p : ℕ) (hlo : 872 ≤ p) (hhi : p ≤ 891) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_872 hp
  · exact exists_873 hp
  · exact exists_874 hp
  · exact exists_875 hp
  · exact exists_876 hp
  · exact exists_877 hp
  · exact exists_878 hp
  · exact exists_879 hp
  · exact exists_880 hp
  · exact exists_881 hp
  · exact exists_882 hp
  · exact exists_883 hp
  · exact exists_884 hp
  · exact exists_885 hp
  · exact exists_886 hp
  · exact exists_887 hp
  · exact exists_888 hp
  · exact exists_889 hp
  · exact exists_890 hp
  · exact exists_891 hp
private theorem exists_block_892_911 (p : ℕ) (hlo : 892 ≤ p) (hhi : p ≤ 911) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_892 hp
  · exact exists_893 hp
  · exact exists_894 hp
  · exact exists_895 hp
  · exact exists_896 hp
  · exact exists_897 hp
  · exact exists_898 hp
  · exact exists_899 hp
  · exact exists_900 hp
  · exact exists_901 hp
  · exact exists_902 hp
  · exact exists_903 hp
  · exact exists_904 hp
  · exact exists_905 hp
  · exact exists_906 hp
  · exact exists_907 hp
  · exact exists_908 hp
  · exact exists_909 hp
  · exact exists_910 hp
  · exact exists_911 hp
private theorem exists_block_912_931 (p : ℕ) (hlo : 912 ≤ p) (hhi : p ≤ 931) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_912 hp
  · exact exists_913 hp
  · exact exists_914 hp
  · exact exists_915 hp
  · exact exists_916 hp
  · exact exists_917 hp
  · exact exists_918 hp
  · exact exists_919 hp
  · exact exists_920 hp
  · exact exists_921 hp
  · exact exists_922 hp
  · exact exists_923 hp
  · exact exists_924 hp
  · exact exists_925 hp
  · exact exists_926 hp
  · exact exists_927 hp
  · exact exists_928 hp
  · exact exists_929 hp
  · exact exists_930 hp
  · exact exists_931 hp
private theorem exists_block_932_947 (p : ℕ) (hlo : 932 ≤ p) (hhi : p ≤ 947) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  interval_cases p
  · exact exists_932 hp
  · exact exists_933 hp
  · exact exists_934 hp
  · exact exists_935 hp
  · exact exists_936 hp
  · exact exists_937 hp
  · exact exists_938 hp
  · exact exists_939 hp
  · exact exists_940 hp
  · exact exists_941 hp
  · exact exists_942 hp
  · exact exists_943 hp
  · exact exists_944 hp
  · exact exists_945 hp
  · exact exists_946 hp
  · exact exists_947 hp

private theorem exists_of_range (p : ℕ) (hlo : 32 ≤ p) (hN : p ≤ 947) (hp : Nat.Prime p) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime := by
  rcases Nat.lt_or_ge p 52 with h52 | h52
  · exact exists_block_32_51 p hlo (Nat.lt_succ_iff.mp h52) hp
  rcases Nat.lt_or_ge p 72 with h72 | h72
  · exact exists_block_52_71 p h52 (Nat.lt_succ_iff.mp h72) hp
  rcases Nat.lt_or_ge p 92 with h92 | h92
  · exact exists_block_72_91 p h72 (Nat.lt_succ_iff.mp h92) hp
  rcases Nat.lt_or_ge p 112 with h112 | h112
  · exact exists_block_92_111 p h92 (Nat.lt_succ_iff.mp h112) hp
  rcases Nat.lt_or_ge p 132 with h132 | h132
  · exact exists_block_112_131 p h112 (Nat.lt_succ_iff.mp h132) hp
  rcases Nat.lt_or_ge p 152 with h152 | h152
  · exact exists_block_132_151 p h132 (Nat.lt_succ_iff.mp h152) hp
  rcases Nat.lt_or_ge p 172 with h172 | h172
  · exact exists_block_152_171 p h152 (Nat.lt_succ_iff.mp h172) hp
  rcases Nat.lt_or_ge p 192 with h192 | h192
  · exact exists_block_172_191 p h172 (Nat.lt_succ_iff.mp h192) hp
  rcases Nat.lt_or_ge p 212 with h212 | h212
  · exact exists_block_192_211 p h192 (Nat.lt_succ_iff.mp h212) hp
  rcases Nat.lt_or_ge p 232 with h232 | h232
  · exact exists_block_212_231 p h212 (Nat.lt_succ_iff.mp h232) hp
  rcases Nat.lt_or_ge p 252 with h252 | h252
  · exact exists_block_232_251 p h232 (Nat.lt_succ_iff.mp h252) hp
  rcases Nat.lt_or_ge p 272 with h272 | h272
  · exact exists_block_252_271 p h252 (Nat.lt_succ_iff.mp h272) hp
  rcases Nat.lt_or_ge p 292 with h292 | h292
  · exact exists_block_272_291 p h272 (Nat.lt_succ_iff.mp h292) hp
  rcases Nat.lt_or_ge p 312 with h312 | h312
  · exact exists_block_292_311 p h292 (Nat.lt_succ_iff.mp h312) hp
  rcases Nat.lt_or_ge p 332 with h332 | h332
  · exact exists_block_312_331 p h312 (Nat.lt_succ_iff.mp h332) hp
  rcases Nat.lt_or_ge p 352 with h352 | h352
  · exact exists_block_332_351 p h332 (Nat.lt_succ_iff.mp h352) hp
  rcases Nat.lt_or_ge p 372 with h372 | h372
  · exact exists_block_352_371 p h352 (Nat.lt_succ_iff.mp h372) hp
  rcases Nat.lt_or_ge p 392 with h392 | h392
  · exact exists_block_372_391 p h372 (Nat.lt_succ_iff.mp h392) hp
  rcases Nat.lt_or_ge p 412 with h412 | h412
  · exact exists_block_392_411 p h392 (Nat.lt_succ_iff.mp h412) hp
  rcases Nat.lt_or_ge p 432 with h432 | h432
  · exact exists_block_412_431 p h412 (Nat.lt_succ_iff.mp h432) hp
  rcases Nat.lt_or_ge p 452 with h452 | h452
  · exact exists_block_432_451 p h432 (Nat.lt_succ_iff.mp h452) hp
  rcases Nat.lt_or_ge p 472 with h472 | h472
  · exact exists_block_452_471 p h452 (Nat.lt_succ_iff.mp h472) hp
  rcases Nat.lt_or_ge p 492 with h492 | h492
  · exact exists_block_472_491 p h472 (Nat.lt_succ_iff.mp h492) hp
  rcases Nat.lt_or_ge p 512 with h512 | h512
  · exact exists_block_492_511 p h492 (Nat.lt_succ_iff.mp h512) hp
  rcases Nat.lt_or_ge p 532 with h532 | h532
  · exact exists_block_512_531 p h512 (Nat.lt_succ_iff.mp h532) hp
  rcases Nat.lt_or_ge p 552 with h552 | h552
  · exact exists_block_532_551 p h532 (Nat.lt_succ_iff.mp h552) hp
  rcases Nat.lt_or_ge p 572 with h572 | h572
  · exact exists_block_552_571 p h552 (Nat.lt_succ_iff.mp h572) hp
  rcases Nat.lt_or_ge p 592 with h592 | h592
  · exact exists_block_572_591 p h572 (Nat.lt_succ_iff.mp h592) hp
  rcases Nat.lt_or_ge p 612 with h612 | h612
  · exact exists_block_592_611 p h592 (Nat.lt_succ_iff.mp h612) hp
  rcases Nat.lt_or_ge p 632 with h632 | h632
  · exact exists_block_612_631 p h612 (Nat.lt_succ_iff.mp h632) hp
  rcases Nat.lt_or_ge p 652 with h652 | h652
  · exact exists_block_632_651 p h632 (Nat.lt_succ_iff.mp h652) hp
  rcases Nat.lt_or_ge p 672 with h672 | h672
  · exact exists_block_652_671 p h652 (Nat.lt_succ_iff.mp h672) hp
  rcases Nat.lt_or_ge p 692 with h692 | h692
  · exact exists_block_672_691 p h672 (Nat.lt_succ_iff.mp h692) hp
  rcases Nat.lt_or_ge p 712 with h712 | h712
  · exact exists_block_692_711 p h692 (Nat.lt_succ_iff.mp h712) hp
  rcases Nat.lt_or_ge p 732 with h732 | h732
  · exact exists_block_712_731 p h712 (Nat.lt_succ_iff.mp h732) hp
  rcases Nat.lt_or_ge p 752 with h752 | h752
  · exact exists_block_732_751 p h732 (Nat.lt_succ_iff.mp h752) hp
  rcases Nat.lt_or_ge p 772 with h772 | h772
  · exact exists_block_752_771 p h752 (Nat.lt_succ_iff.mp h772) hp
  rcases Nat.lt_or_ge p 792 with h792 | h792
  · exact exists_block_772_791 p h772 (Nat.lt_succ_iff.mp h792) hp
  rcases Nat.lt_or_ge p 812 with h812 | h812
  · exact exists_block_792_811 p h792 (Nat.lt_succ_iff.mp h812) hp
  rcases Nat.lt_or_ge p 832 with h832 | h832
  · exact exists_block_812_831 p h812 (Nat.lt_succ_iff.mp h832) hp
  rcases Nat.lt_or_ge p 852 with h852 | h852
  · exact exists_block_832_851 p h832 (Nat.lt_succ_iff.mp h852) hp
  rcases Nat.lt_or_ge p 872 with h872 | h872
  · exact exists_block_852_871 p h852 (Nat.lt_succ_iff.mp h872) hp
  rcases Nat.lt_or_ge p 892 with h892 | h892
  · exact exists_block_872_891 p h872 (Nat.lt_succ_iff.mp h892) hp
  rcases Nat.lt_or_ge p 912 with h912 | h912
  · exact exists_block_892_911 p h892 (Nat.lt_succ_iff.mp h912) hp
  rcases Nat.lt_or_ge p 932 with h932 | h932
  · exact exists_block_912_931 p h912 (Nat.lt_succ_iff.mp h932) hp
  exact exists_block_932_947 p h932 hN hp

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 31 < p → p ≤ 947 → ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 947 < p → ∃ q : ℕ, q.Prime ∧ q < p ∧ (concat p q).Prime

theorem H1_holds : H1 := by
  intro p hp h31 hN
  exact exists_of_range p (by omega) hN hp

theorem main : H1 → H2 → OMA.R_oeis_a066065_R1.H2 := by
  intro h1 h2 p hp h31
  rcases Nat.lt_or_ge 947 p with h | h
  · exact h2 p hp h
  · exact h1 p hp h31 h

end OMA.R_oeis_a066065_R1_H2_R1
