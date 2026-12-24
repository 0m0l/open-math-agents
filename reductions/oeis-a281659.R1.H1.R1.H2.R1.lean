import OMAReductions.R_oeis_a281659_R1_H1_R1
import Mathlib

/-
  Explicit witnesses for 85 < core ≤ 385 of H2 of oeis-a281659.R1.H1.R1; cases excluded by side hypotheses are discharged by contradiction.
  The leftover is the same statement for core > 385.
-/

open OMA.S_oeis_a281659

namespace OMA.R_oeis_a281659_R1_H1_R1_H2_R1

private theorem exists_86 (hp1 : Odd 86) (hp2 : Squarefree 86) (hp3 : (∀ first second : ℕ, 86 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 86) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_87 (hp1 : Odd 87) (hp2 : Squarefree 87) (hp3 : (∀ first second : ℕ, 87 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 87) x y z w :=
  by exact ⟨1, 3, 13, 13, ⟨111, by decide⟩, by decide⟩
private theorem exists_88 (hp1 : Odd 88) (hp2 : Squarefree 88) (hp3 : (∀ first second : ℕ, 88 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 88) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_89 (hp1 : Odd 89) (hp2 : Squarefree 89) (hp3 : (∀ first second : ℕ, 89 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 89) x y z w :=
  by exact ⟨0, 6, 8, 16, ⟨120, by decide⟩, by decide⟩
private theorem exists_90 (hp1 : Odd 90) (hp2 : Squarefree 90) (hp3 : (∀ first second : ℕ, 90 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 90) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_91 (hp1 : Odd 91) (hp2 : Squarefree 91) (hp3 : (∀ first second : ℕ, 91 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 91) x y z w :=
  by exact ⟨2, 16, 10, 2, ⟨82, by decide⟩, by decide⟩
private theorem exists_92 (hp1 : Odd 92) (hp2 : Squarefree 92) (hp3 : (∀ first second : ℕ, 92 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 92) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_93 (hp1 : Odd 93) (hp2 : Squarefree 93) (hp3 : (∀ first second : ℕ, 93 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 93) x y z w :=
  by exact ⟨1, 9, 11, 13, ⟨111, by decide⟩, by decide⟩
private theorem exists_94 (hp1 : Odd 94) (hp2 : Squarefree 94) (hp3 : (∀ first second : ℕ, 94 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 94) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_95 (hp1 : Odd 95) (hp2 : Squarefree 95) (hp3 : (∀ first second : ℕ, 95 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 95) x y z w :=
  by exact ⟨6, 10, 10, 12, ⟨106, by decide⟩, by decide⟩
private theorem exists_96 (hp1 : Odd 96) (hp2 : Squarefree 96) (hp3 : (∀ first second : ℕ, 96 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 96) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_97 (hp1 : Odd 97) (hp2 : Squarefree 97) (hp3 : (∀ first second : ℕ, 97 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 97) x y z w :=
  by exact ⟨2, 8, 8, 16, ⟨122, by decide⟩, by decide⟩
private theorem exists_98 (hp1 : Odd 98) (hp2 : Squarefree 98) (hp3 : (∀ first second : ℕ, 98 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 98) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_99 (hp1 : Odd 99) (hp2 : Squarefree 99) (hp3 : (∀ first second : ℕ, 99 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 99) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_100 (hp1 : Odd 100) (hp2 : Squarefree 100) (hp3 : (∀ first second : ℕ, 100 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 100) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_101 (hp1 : Odd 101) (hp2 : Squarefree 101) (hp3 : (∀ first second : ℕ, 101 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 101) x y z w :=
  by exact ⟨0, 16, 12, 2, ⟨88, by decide⟩, by decide⟩
private theorem exists_102 (hp1 : Odd 102) (hp2 : Squarefree 102) (hp3 : (∀ first second : ℕ, 102 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 102) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_103 (hp1 : Odd 103) (hp2 : Squarefree 103) (hp3 : (∀ first second : ℕ, 103 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 103) x y z w :=
  by exact ⟨1, 1, 17, 11, ⟨113, by decide⟩, by decide⟩
private theorem exists_104 (hp1 : Odd 104) (hp2 : Squarefree 104) (hp3 : (∀ first second : ℕ, 104 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 104) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_105 (hp1 : Odd 105) (hp2 : Squarefree 105) (hp3 : (∀ first second : ℕ, 105 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 105) x y z w :=
  by exact ⟨0, 10, 16, 8, ⟨104, by decide⟩, by decide⟩
private theorem exists_106 (hp1 : Odd 106) (hp2 : Squarefree 106) (hp3 : (∀ first second : ℕ, 106 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 106) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_107 (hp1 : Odd 107) (hp2 : Squarefree 107) (hp3 : (∀ first second : ℕ, 107 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 107) x y z w :=
  by exact ⟨6, 2, 18, 8, ⟨106, by decide⟩, by decide⟩
private theorem exists_108 (hp1 : Odd 108) (hp2 : Squarefree 108) (hp3 : (∀ first second : ℕ, 108 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 108) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_109 (hp1 : Odd 109) (hp2 : Squarefree 109) (hp3 : (∀ first second : ℕ, 109 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 109) x y z w :=
  by exact ⟨5, 19, 7, 1, ⟨85, by decide⟩, by decide⟩
private theorem exists_110 (hp1 : Odd 110) (hp2 : Squarefree 110) (hp3 : (∀ first second : ℕ, 110 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 110) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_111 (hp1 : Odd 111) (hp2 : Squarefree 111) (hp3 : (∀ first second : ℕ, 111 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 111) x y z w :=
  by exact ⟨2, 2, 6, 20, ⟨142, by decide⟩, by decide⟩
private theorem exists_112 (hp1 : Odd 112) (hp2 : Squarefree 112) (hp3 : (∀ first second : ℕ, 112 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 112) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_113 (hp1 : Odd 113) (hp2 : Squarefree 113) (hp3 : (∀ first second : ℕ, 113 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 113) x y z w :=
  by exact ⟨5, 11, 15, 9, ⟨107, by decide⟩, by decide⟩
private theorem exists_114 (hp1 : Odd 114) (hp2 : Squarefree 114) (hp3 : (∀ first second : ℕ, 114 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 114) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_115 (hp1 : Odd 115) (hp2 : Squarefree 115) (hp3 : (∀ first second : ℕ, 115 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 115) x y z w :=
  by exact ⟨1, 17, 1, 13, ⟨113, by decide⟩, by decide⟩
private theorem exists_116 (hp1 : Odd 116) (hp2 : Squarefree 116) (hp3 : (∀ first second : ℕ, 116 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 116) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_117 (hp1 : Odd 117) (hp2 : Squarefree 117) (hp3 : (∀ first second : ℕ, 117 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 117) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_118 (hp1 : Odd 118) (hp2 : Squarefree 118) (hp3 : (∀ first second : ℕ, 118 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 118) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_119 (hp1 : Odd 119) (hp2 : Squarefree 119) (hp3 : (∀ first second : ℕ, 119 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 119) x y z w :=
  by exact ⟨3, 1, 21, 5, ⟨109, by decide⟩, by decide⟩
private theorem exists_120 (hp1 : Odd 120) (hp2 : Squarefree 120) (hp3 : (∀ first second : ℕ, 120 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 120) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_121 (hp1 : Odd 121) (hp2 : Squarefree 121) (hp3 : (∀ first second : ℕ, 121 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 121) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 11 (by decide))
private theorem exists_122 (hp1 : Odd 122) (hp2 : Squarefree 122) (hp3 : (∀ first second : ℕ, 122 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 122) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_123 (hp1 : Odd 123) (hp2 : Squarefree 123) (hp3 : (∀ first second : ℕ, 123 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 123) x y z w :=
  by exact ⟨1, 9, 19, 7, ⟨111, by decide⟩, by decide⟩
private theorem exists_124 (hp1 : Odd 124) (hp2 : Squarefree 124) (hp3 : (∀ first second : ℕ, 124 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 124) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_125 (hp1 : Odd 125) (hp2 : Squarefree 125) (hp3 : (∀ first second : ℕ, 125 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 125) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_126 (hp1 : Odd 126) (hp2 : Squarefree 126) (hp3 : (∀ first second : ℕ, 126 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 126) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_127 (hp1 : Odd 127) (hp2 : Squarefree 127) (hp3 : (∀ first second : ℕ, 127 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 127) x y z w :=
  by exact ⟨2, 2, 4, 22, ⟨154, by decide⟩, by decide⟩
private theorem exists_128 (hp1 : Odd 128) (hp2 : Squarefree 128) (hp3 : (∀ first second : ℕ, 128 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 128) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_129 (hp1 : Odd 129) (hp2 : Squarefree 129) (hp3 : (∀ first second : ℕ, 129 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 129) x y z w :=
  by exact ⟨0, 2, 16, 16, ⟨136, by decide⟩, by decide⟩
private theorem exists_130 (hp1 : Odd 130) (hp2 : Squarefree 130) (hp3 : (∀ first second : ℕ, 130 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 130) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_131 (hp1 : Odd 131) (hp2 : Squarefree 131) (hp3 : (∀ first second : ℕ, 131 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 131) x y z w :=
  by exact ⟨6, 8, 18, 10, ⟨118, by decide⟩, by decide⟩
private theorem exists_132 (hp1 : Odd 132) (hp2 : Squarefree 132) (hp3 : (∀ first second : ℕ, 132 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 132) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_133 (hp1 : Odd 133) (hp2 : Squarefree 133) (hp3 : (∀ first second : ℕ, 133 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 133) x y z w :=
  by exact ⟨1, 1, 23, 1, ⟨113, by decide⟩, by decide⟩
private theorem exists_134 (hp1 : Odd 134) (hp2 : Squarefree 134) (hp3 : (∀ first second : ℕ, 134 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 134) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_135 (hp1 : Odd 135) (hp2 : Squarefree 135) (hp3 : (∀ first second : ℕ, 135 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 135) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_136 (hp1 : Odd 136) (hp2 : Squarefree 136) (hp3 : (∀ first second : ℕ, 136 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 136) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_137 (hp1 : Odd 137) (hp2 : Squarefree 137) (hp3 : (∀ first second : ℕ, 137 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 137) x y z w :=
  by exact ⟨0, 22, 0, 8, ⟨104, by decide⟩, by decide⟩
private theorem exists_138 (hp1 : Odd 138) (hp2 : Squarefree 138) (hp3 : (∀ first second : ℕ, 138 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 138) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_139 (hp1 : Odd 139) (hp2 : Squarefree 139) (hp3 : (∀ first second : ℕ, 139 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 139) x y z w :=
  by exact ⟨6, 14, 18, 0, ⟨106, by decide⟩, by decide⟩
private theorem exists_140 (hp1 : Odd 140) (hp2 : Squarefree 140) (hp3 : (∀ first second : ℕ, 140 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 140) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_141 (hp1 : Odd 141) (hp2 : Squarefree 141) (hp3 : (∀ first second : ℕ, 141 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 141) x y z w :=
  by exact ⟨3, 5, 23, 1, ⟨115, by decide⟩, by decide⟩
private theorem exists_142 (hp1 : Odd 142) (hp2 : Squarefree 142) (hp3 : (∀ first second : ℕ, 142 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 142) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_143 (hp1 : Odd 143) (hp2 : Squarefree 143) (hp3 : (∀ first second : ℕ, 143 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 143) x y z w :=
  by exact ⟨3, 9, 11, 19, ⟨147, by decide⟩, by decide⟩
private theorem exists_144 (hp1 : Odd 144) (hp2 : Squarefree 144) (hp3 : (∀ first second : ℕ, 144 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 144) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_145 (hp1 : Odd 145) (hp2 : Squarefree 145) (hp3 : (∀ first second : ℕ, 145 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 145) x y z w :=
  by exact ⟨2, 16, 8, 16, ⟨134, by decide⟩, by decide⟩
private theorem exists_146 (hp1 : Odd 146) (hp2 : Squarefree 146) (hp3 : (∀ first second : ℕ, 146 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 146) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_147 (hp1 : Odd 147) (hp2 : Squarefree 147) (hp3 : (∀ first second : ℕ, 147 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 147) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_148 (hp1 : Odd 148) (hp2 : Squarefree 148) (hp3 : (∀ first second : ℕ, 148 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 148) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_149 (hp1 : Odd 149) (hp2 : Squarefree 149) (hp3 : (∀ first second : ℕ, 149 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 149) x y z w :=
  by exact ⟨6, 12, 20, 4, ⟨114, by decide⟩, by decide⟩
private theorem exists_150 (hp1 : Odd 150) (hp2 : Squarefree 150) (hp3 : (∀ first second : ℕ, 150 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 150) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_151 (hp1 : Odd 151) (hp2 : Squarefree 151) (hp3 : (∀ first second : ℕ, 151 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 151) x y z w :=
  by exact ⟨1, 17, 17, 5, ⟨113, by decide⟩, by decide⟩
private theorem exists_152 (hp1 : Odd 152) (hp2 : Squarefree 152) (hp3 : (∀ first second : ℕ, 152 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 152) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_153 (hp1 : Odd 153) (hp2 : Squarefree 153) (hp3 : (∀ first second : ℕ, 153 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 153) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_154 (hp1 : Odd 154) (hp2 : Squarefree 154) (hp3 : (∀ first second : ℕ, 154 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 154) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_155 (hp1 : Odd 155) (hp2 : Squarefree 155) (hp3 : (∀ first second : ℕ, 155 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 155) x y z w :=
  by exact ⟨3, 15, 5, 19, ⟨147, by decide⟩, by decide⟩
private theorem exists_156 (hp1 : Odd 156) (hp2 : Squarefree 156) (hp3 : (∀ first second : ℕ, 156 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 156) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_157 (hp1 : Odd 157) (hp2 : Squarefree 157) (hp3 : (∀ first second : ℕ, 157 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 157) x y z w :=
  by exact ⟨5, 17, 5, 17, ⟨139, by decide⟩, by decide⟩
private theorem exists_158 (hp1 : Odd 158) (hp2 : Squarefree 158) (hp3 : (∀ first second : ℕ, 158 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 158) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_159 (hp1 : Odd 159) (hp2 : Squarefree 159) (hp3 : (∀ first second : ℕ, 159 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 159) x y z w :=
  by exact ⟨1, 21, 13, 5, ⟨111, by decide⟩, by decide⟩
private theorem exists_160 (hp1 : Odd 160) (hp2 : Squarefree 160) (hp3 : (∀ first second : ℕ, 160 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 160) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_161 (hp1 : Odd 161) (hp2 : Squarefree 161) (hp3 : (∀ first second : ℕ, 161 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 161) x y z w :=
  by exact ⟨0, 18, 16, 8, ⟨120, by decide⟩, by decide⟩
private theorem exists_162 (hp1 : Odd 162) (hp2 : Squarefree 162) (hp3 : (∀ first second : ℕ, 162 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 162) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_163 (hp1 : Odd 163) (hp2 : Squarefree 163) (hp3 : (∀ first second : ℕ, 163 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 163) x y z w :=
  by exact ⟨1, 1, 5, 25, ⟨175, by decide⟩, by decide⟩
private theorem exists_164 (hp1 : Odd 164) (hp2 : Squarefree 164) (hp3 : (∀ first second : ℕ, 164 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 164) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_165 (hp1 : Odd 165) (hp2 : Squarefree 165) (hp3 : (∀ first second : ℕ, 165 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 165) x y z w :=
  by exact ⟨1, 5, 3, 25, ⟨175, by decide⟩, by decide⟩
private theorem exists_166 (hp1 : Odd 166) (hp2 : Squarefree 166) (hp3 : (∀ first second : ℕ, 166 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 166) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_167 (hp1 : Odd 167) (hp2 : Squarefree 167) (hp3 : (∀ first second : ℕ, 167 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 167) x y z w :=
  by exact ⟨3, 19, 17, 3, ⟨115, by decide⟩, by decide⟩
private theorem exists_168 (hp1 : Odd 168) (hp2 : Squarefree 168) (hp3 : (∀ first second : ℕ, 168 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 168) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_169 (hp1 : Odd 169) (hp2 : Squarefree 169) (hp3 : (∀ first second : ℕ, 169 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 169) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 13 (by decide))
private theorem exists_170 (hp1 : Odd 170) (hp2 : Squarefree 170) (hp3 : (∀ first second : ℕ, 170 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 170) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_171 (hp1 : Odd 171) (hp2 : Squarefree 171) (hp3 : (∀ first second : ℕ, 171 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 171) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_172 (hp1 : Odd 172) (hp2 : Squarefree 172) (hp3 : (∀ first second : ℕ, 172 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 172) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_173 (hp1 : Odd 173) (hp2 : Squarefree 173) (hp3 : (∀ first second : ℕ, 173 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 173) x y z w :=
  by exact ⟨0, 24, 4, 10, ⟨120, by decide⟩, by decide⟩
private theorem exists_174 (hp1 : Odd 174) (hp2 : Squarefree 174) (hp3 : (∀ first second : ℕ, 174 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 174) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_175 (hp1 : Odd 175) (hp2 : Squarefree 175) (hp3 : (∀ first second : ℕ, 175 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 175) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_176 (hp1 : Odd 176) (hp2 : Squarefree 176) (hp3 : (∀ first second : ℕ, 176 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 176) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_177 (hp1 : Odd 177) (hp2 : Squarefree 177) (hp3 : (∀ first second : ℕ, 177 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 177) x y z w :=
  by exact ⟨1, 9, 1, 25, ⟨177, by decide⟩, by decide⟩
private theorem exists_178 (hp1 : Odd 178) (hp2 : Squarefree 178) (hp3 : (∀ first second : ℕ, 178 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 178) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_179 (hp1 : Odd 179) (hp2 : Squarefree 179) (hp3 : (∀ first second : ℕ, 179 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 179) x y z w :=
  by exact ⟨3, 1, 9, 25, ⟨179, by decide⟩, by decide⟩
private theorem exists_180 (hp1 : Odd 180) (hp2 : Squarefree 180) (hp3 : (∀ first second : ℕ, 180 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 180) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_181 (hp1 : Odd 181) (hp2 : Squarefree 181) (hp3 : (∀ first second : ℕ, 181 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 181) x y z w :=
  by exact ⟨0, 16, 12, 18, ⟨152, by decide⟩, by decide⟩
private theorem exists_182 (hp1 : Odd 182) (hp2 : Squarefree 182) (hp3 : (∀ first second : ℕ, 182 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 182) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_183 (hp1 : Odd 183) (hp2 : Squarefree 183) (hp3 : (∀ first second : ℕ, 183 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 183) x y z w :=
  by exact ⟨2, 10, 22, 12, ⟨142, by decide⟩, by decide⟩
private theorem exists_184 (hp1 : Odd 184) (hp2 : Squarefree 184) (hp3 : (∀ first second : ℕ, 184 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 184) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_185 (hp1 : Odd 185) (hp2 : Squarefree 185) (hp3 : (∀ first second : ℕ, 185 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 185) x y z w :=
  by exact ⟨0, 10, 24, 8, ⟨136, by decide⟩, by decide⟩
private theorem exists_186 (hp1 : Odd 186) (hp2 : Squarefree 186) (hp3 : (∀ first second : ℕ, 186 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 186) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_187 (hp1 : Odd 187) (hp2 : Squarefree 187) (hp3 : (∀ first second : ℕ, 187 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 187) x y z w :=
  by exact ⟨1, 27, 3, 3, ⟨111, by decide⟩, by decide⟩
private theorem exists_188 (hp1 : Odd 188) (hp2 : Squarefree 188) (hp3 : (∀ first second : ℕ, 188 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 188) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_189 (hp1 : Odd 189) (hp2 : Squarefree 189) (hp3 : (∀ first second : ℕ, 189 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 189) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_190 (hp1 : Odd 190) (hp2 : Squarefree 190) (hp3 : (∀ first second : ℕ, 190 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 190) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_191 (hp1 : Odd 191) (hp2 : Squarefree 191) (hp3 : (∀ first second : ℕ, 191 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 191) x y z w :=
  by exact ⟨3, 21, 5, 17, ⟨147, by decide⟩, by decide⟩
private theorem exists_192 (hp1 : Odd 192) (hp2 : Squarefree 192) (hp3 : (∀ first second : ℕ, 192 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 192) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_193 (hp1 : Odd 193) (hp2 : Squarefree 193) (hp3 : (∀ first second : ℕ, 193 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 193) x y z w :=
  by exact ⟨1, 11, 23, 11, ⟨143, by decide⟩, by decide⟩
private theorem exists_194 (hp1 : Odd 194) (hp2 : Squarefree 194) (hp3 : (∀ first second : ℕ, 194 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 194) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_195 (hp1 : Odd 195) (hp2 : Squarefree 195) (hp3 : (∀ first second : ℕ, 195 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 195) x y z w :=
  by exact ⟨2, 6, 8, 26, ⟨186, by decide⟩, by decide⟩
private theorem exists_196 (hp1 : Odd 196) (hp2 : Squarefree 196) (hp3 : (∀ first second : ℕ, 196 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 196) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_197 (hp1 : Odd 197) (hp2 : Squarefree 197) (hp3 : (∀ first second : ℕ, 197 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 197) x y z w :=
  by exact ⟨9, 25, 1, 9, ⟨121, by decide⟩, by decide⟩
private theorem exists_198 (hp1 : Odd 198) (hp2 : Squarefree 198) (hp3 : (∀ first second : ℕ, 198 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 198) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_199 (hp1 : Odd 199) (hp2 : Squarefree 199) (hp3 : (∀ first second : ℕ, 199 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 199) x y z w :=
  by exact ⟨2, 4, 26, 10, ⟨146, by decide⟩, by decide⟩
private theorem exists_200 (hp1 : Odd 200) (hp2 : Squarefree 200) (hp3 : (∀ first second : ℕ, 200 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 200) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_201 (hp1 : Odd 201) (hp2 : Squarefree 201) (hp3 : (∀ first second : ℕ, 201 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 201) x y z w :=
  by exact ⟨1, 23, 7, 15, ⟨143, by decide⟩, by decide⟩
private theorem exists_202 (hp1 : Odd 202) (hp2 : Squarefree 202) (hp3 : (∀ first second : ℕ, 202 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 202) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_203 (hp1 : Odd 203) (hp2 : Squarefree 203) (hp3 : (∀ first second : ℕ, 203 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 203) x y z w :=
  by exact ⟨2, 14, 6, 24, ⟨178, by decide⟩, by decide⟩
private theorem exists_204 (hp1 : Odd 204) (hp2 : Squarefree 204) (hp3 : (∀ first second : ℕ, 204 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 204) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_205 (hp1 : Odd 205) (hp2 : Squarefree 205) (hp3 : (∀ first second : ℕ, 205 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 205) x y z w :=
  by exact ⟨11, 23, 1, 13, ⟨133, by decide⟩, by decide⟩
private theorem exists_206 (hp1 : Odd 206) (hp2 : Squarefree 206) (hp3 : (∀ first second : ℕ, 206 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 206) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_207 (hp1 : Odd 207) (hp2 : Squarefree 207) (hp3 : (∀ first second : ℕ, 207 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 207) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_208 (hp1 : Odd 208) (hp2 : Squarefree 208) (hp3 : (∀ first second : ℕ, 208 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 208) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_209 (hp1 : Odd 209) (hp2 : Squarefree 209) (hp3 : (∀ first second : ℕ, 209 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 209) x y z w :=
  by exact ⟨0, 2, 16, 24, ⟨184, by decide⟩, by decide⟩
private theorem exists_210 (hp1 : Odd 210) (hp2 : Squarefree 210) (hp3 : (∀ first second : ℕ, 210 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 210) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_211 (hp1 : Odd 211) (hp2 : Squarefree 211) (hp3 : (∀ first second : ℕ, 211 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 211) x y z w :=
  by exact ⟨1, 17, 5, 23, ⟨175, by decide⟩, by decide⟩
private theorem exists_212 (hp1 : Odd 212) (hp2 : Squarefree 212) (hp3 : (∀ first second : ℕ, 212 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 212) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_213 (hp1 : Odd 213) (hp2 : Squarefree 213) (hp3 : (∀ first second : ℕ, 213 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 213) x y z w :=
  by exact ⟨0, 16, 20, 14, ⟨152, by decide⟩, by decide⟩
private theorem exists_214 (hp1 : Odd 214) (hp2 : Squarefree 214) (hp3 : (∀ first second : ℕ, 214 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 214) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_215 (hp1 : Odd 215) (hp2 : Squarefree 215) (hp3 : (∀ first second : ℕ, 215 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 215) x y z w :=
  by exact ⟨1, 25, 3, 15, ⟨145, by decide⟩, by decide⟩
private theorem exists_216 (hp1 : Odd 216) (hp2 : Squarefree 216) (hp3 : (∀ first second : ℕ, 216 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 216) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_217 (hp1 : Odd 217) (hp2 : Squarefree 217) (hp3 : (∀ first second : ℕ, 217 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 217) x y z w :=
  by exact ⟨2, 28, 8, 4, ⟨122, by decide⟩, by decide⟩
private theorem exists_218 (hp1 : Odd 218) (hp2 : Squarefree 218) (hp3 : (∀ first second : ℕ, 218 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 218) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_219 (hp1 : Odd 219) (hp2 : Squarefree 219) (hp3 : (∀ first second : ℕ, 219 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 219) x y z w :=
  by exact ⟨1, 5, 29, 3, ⟨145, by decide⟩, by decide⟩
private theorem exists_220 (hp1 : Odd 220) (hp2 : Squarefree 220) (hp3 : (∀ first second : ℕ, 220 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 220) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_221 (hp1 : Odd 221) (hp2 : Squarefree 221) (hp3 : (∀ first second : ℕ, 221 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 221) x y z w :=
  by exact ⟨3, 3, 29, 5, ⟨147, by decide⟩, by decide⟩
private theorem exists_222 (hp1 : Odd 222) (hp2 : Squarefree 222) (hp3 : (∀ first second : ℕ, 222 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 222) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_223 (hp1 : Odd 223) (hp2 : Squarefree 223) (hp3 : (∀ first second : ℕ, 223 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 223) x y z w :=
  by exact ⟨1, 7, 29, 1, ⟨145, by decide⟩, by decide⟩
private theorem exists_224 (hp1 : Odd 224) (hp2 : Squarefree 224) (hp3 : (∀ first second : ℕ, 224 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 224) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_225 (hp1 : Odd 225) (hp2 : Squarefree 225) (hp3 : (∀ first second : ℕ, 225 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 225) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_226 (hp1 : Odd 226) (hp2 : Squarefree 226) (hp3 : (∀ first second : ℕ, 226 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 226) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_227 (hp1 : Odd 227) (hp2 : Squarefree 227) (hp3 : (∀ first second : ℕ, 227 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 227) x y z w :=
  by exact ⟨3, 17, 9, 23, ⟨179, by decide⟩, by decide⟩
private theorem exists_228 (hp1 : Odd 228) (hp2 : Squarefree 228) (hp3 : (∀ first second : ℕ, 228 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 228) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_229 (hp1 : Odd 229) (hp2 : Squarefree 229) (hp3 : (∀ first second : ℕ, 229 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 229) x y z w :=
  by exact ⟨1, 25, 11, 13, ⟨145, by decide⟩, by decide⟩
private theorem exists_230 (hp1 : Odd 230) (hp2 : Squarefree 230) (hp3 : (∀ first second : ℕ, 230 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 230) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_231 (hp1 : Odd 231) (hp2 : Squarefree 231) (hp3 : (∀ first second : ℕ, 231 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 231) x y z w :=
  by exact ⟨2, 26, 10, 12, ⟨142, by decide⟩, by decide⟩
private theorem exists_232 (hp1 : Odd 232) (hp2 : Squarefree 232) (hp3 : (∀ first second : ℕ, 232 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 232) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_233 (hp1 : Odd 233) (hp2 : Squarefree 233) (hp3 : (∀ first second : ℕ, 233 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 233) x y z w :=
  by exact ⟨0, 26, 0, 16, ⟨152, by decide⟩, by decide⟩
private theorem exists_234 (hp1 : Odd 234) (hp2 : Squarefree 234) (hp3 : (∀ first second : ℕ, 234 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 234) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_235 (hp1 : Odd 235) (hp2 : Squarefree 235) (hp3 : (∀ first second : ℕ, 235 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 235) x y z w :=
  by exact ⟨2, 0, 6, 30, ⟨210, by decide⟩, by decide⟩
private theorem exists_236 (hp1 : Odd 236) (hp2 : Squarefree 236) (hp3 : (∀ first second : ℕ, 236 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 236) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_237 (hp1 : Odd 237) (hp2 : Squarefree 237) (hp3 : (∀ first second : ℕ, 237 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 237) x y z w :=
  by exact ⟨0, 8, 20, 22, ⟨184, by decide⟩, by decide⟩
private theorem exists_238 (hp1 : Odd 238) (hp2 : Squarefree 238) (hp3 : (∀ first second : ℕ, 238 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 238) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_239 (hp1 : Odd 239) (hp2 : Squarefree 239) (hp3 : (∀ first second : ℕ, 239 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 239) x y z w :=
  by exact ⟨5, 7, 21, 21, ⟨181, by decide⟩, by decide⟩
private theorem exists_240 (hp1 : Odd 240) (hp2 : Squarefree 240) (hp3 : (∀ first second : ℕ, 240 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 240) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_241 (hp1 : Odd 241) (hp2 : Squarefree 241) (hp3 : (∀ first second : ℕ, 241 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 241) x y z w :=
  by exact ⟨7, 23, 19, 5, ⟨137, by decide⟩, by decide⟩
private theorem exists_242 (hp1 : Odd 242) (hp2 : Squarefree 242) (hp3 : (∀ first second : ℕ, 242 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 242) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_243 (hp1 : Odd 243) (hp2 : Squarefree 243) (hp3 : (∀ first second : ℕ, 243 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 243) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_244 (hp1 : Odd 244) (hp2 : Squarefree 244) (hp3 : (∀ first second : ℕ, 244 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 244) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_245 (hp1 : Odd 245) (hp2 : Squarefree 245) (hp3 : (∀ first second : ℕ, 245 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 245) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_246 (hp1 : Odd 246) (hp2 : Squarefree 246) (hp3 : (∀ first second : ℕ, 246 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 246) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_247 (hp1 : Odd 247) (hp2 : Squarefree 247) (hp3 : (∀ first second : ℕ, 247 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 247) x y z w :=
  by exact ⟨1, 5, 11, 29, ⟨209, by decide⟩, by decide⟩
private theorem exists_248 (hp1 : Odd 248) (hp2 : Squarefree 248) (hp3 : (∀ first second : ℕ, 248 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 248) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_249 (hp1 : Odd 249) (hp2 : Squarefree 249) (hp3 : (∀ first second : ℕ, 249 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 249) x y z w :=
  by exact ⟨5, 13, 19, 21, ⟨181, by decide⟩, by decide⟩
private theorem exists_250 (hp1 : Odd 250) (hp2 : Squarefree 250) (hp3 : (∀ first second : ℕ, 250 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 250) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_251 (hp1 : Odd 251) (hp2 : Squarefree 251) (hp3 : (∀ first second : ℕ, 251 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 251) x y z w :=
  by exact ⟨9, 13, 15, 23, ⟨185, by decide⟩, by decide⟩
private theorem exists_252 (hp1 : Odd 252) (hp2 : Squarefree 252) (hp3 : (∀ first second : ℕ, 252 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 252) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_253 (hp1 : Odd 253) (hp2 : Squarefree 253) (hp3 : (∀ first second : ℕ, 253 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 253) x y z w :=
  by exact ⟨1, 17, 19, 19, ⟨175, by decide⟩, by decide⟩
private theorem exists_254 (hp1 : Odd 254) (hp2 : Squarefree 254) (hp3 : (∀ first second : ℕ, 254 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 254) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_255 (hp1 : Odd 255) (hp2 : Squarefree 255) (hp3 : (∀ first second : ℕ, 255 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 255) x y z w :=
  by exact ⟨2, 14, 28, 6, ⟨154, by decide⟩, by decide⟩
private theorem exists_256 (hp1 : Odd 256) (hp2 : Squarefree 256) (hp3 : (∀ first second : ℕ, 256 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 256) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_257 (hp1 : Odd 257) (hp2 : Squarefree 257) (hp3 : (∀ first second : ℕ, 257 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 257) x y z w :=
  by exact ⟨3, 1, 17, 27, ⟨205, by decide⟩, by decide⟩
private theorem exists_258 (hp1 : Odd 258) (hp2 : Squarefree 258) (hp3 : (∀ first second : ℕ, 258 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 258) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_259 (hp1 : Odd 259) (hp2 : Squarefree 259) (hp3 : (∀ first second : ℕ, 259 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 259) x y z w :=
  by exact ⟨1, 13, 5, 29, ⟨209, by decide⟩, by decide⟩
private theorem exists_260 (hp1 : Odd 260) (hp2 : Squarefree 260) (hp3 : (∀ first second : ℕ, 260 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 260) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_261 (hp1 : Odd 261) (hp2 : Squarefree 261) (hp3 : (∀ first second : ℕ, 261 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 261) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_262 (hp1 : Odd 262) (hp2 : Squarefree 262) (hp3 : (∀ first second : ℕ, 262 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 262) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_263 (hp1 : Odd 263) (hp2 : Squarefree 263) (hp3 : (∀ first second : ℕ, 263 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 263) x y z w :=
  by exact ⟨3, 27, 17, 5, ⟨141, by decide⟩, by decide⟩
private theorem exists_264 (hp1 : Odd 264) (hp2 : Squarefree 264) (hp3 : (∀ first second : ℕ, 264 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 264) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_265 (hp1 : Odd 265) (hp2 : Squarefree 265) (hp3 : (∀ first second : ℕ, 265 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 265) x y z w :=
  by exact ⟨2, 16, 28, 4, ⟨154, by decide⟩, by decide⟩
private theorem exists_266 (hp1 : Odd 266) (hp2 : Squarefree 266) (hp3 : (∀ first second : ℕ, 266 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 266) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_267 (hp1 : Odd 267) (hp2 : Squarefree 267) (hp3 : (∀ first second : ℕ, 267 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 267) x y z w :=
  by exact ⟨2, 18, 8, 26, ⟨198, by decide⟩, by decide⟩
private theorem exists_268 (hp1 : Odd 268) (hp2 : Squarefree 268) (hp3 : (∀ first second : ℕ, 268 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 268) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_269 (hp1 : Odd 269) (hp2 : Squarefree 269) (hp3 : (∀ first second : ℕ, 269 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 269) x y z w :=
  by exact ⟨0, 16, 12, 26, ⟨200, by decide⟩, by decide⟩
private theorem exists_270 (hp1 : Odd 270) (hp2 : Squarefree 270) (hp3 : (∀ first second : ℕ, 270 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 270) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_271 (hp1 : Odd 271) (hp2 : Squarefree 271) (hp3 : (∀ first second : ℕ, 271 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 271) x y z w :=
  by exact ⟨2, 22, 14, 20, ⟨178, by decide⟩, by decide⟩
private theorem exists_272 (hp1 : Odd 272) (hp2 : Squarefree 272) (hp3 : (∀ first second : ℕ, 272 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 272) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_273 (hp1 : Odd 273) (hp2 : Squarefree 273) (hp3 : (∀ first second : ℕ, 273 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 273) x y z w :=
  by exact ⟨1, 1, 19, 27, ⟨209, by decide⟩, by decide⟩
private theorem exists_274 (hp1 : Odd 274) (hp2 : Squarefree 274) (hp3 : (∀ first second : ℕ, 274 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 274) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_275 (hp1 : Odd 275) (hp2 : Squarefree 275) (hp3 : (∀ first second : ℕ, 275 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 275) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_276 (hp1 : Odd 276) (hp2 : Squarefree 276) (hp3 : (∀ first second : ℕ, 276 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 276) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_277 (hp1 : Odd 277) (hp2 : Squarefree 277) (hp3 : (∀ first second : ℕ, 277 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 277) x y z w :=
  by exact ⟨8, 2, 4, 32, ⟨224, by decide⟩, by decide⟩
private theorem exists_278 (hp1 : Odd 278) (hp2 : Squarefree 278) (hp3 : (∀ first second : ℕ, 278 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 278) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_279 (hp1 : Odd 279) (hp2 : Squarefree 279) (hp3 : (∀ first second : ℕ, 279 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 279) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_280 (hp1 : Odd 280) (hp2 : Squarefree 280) (hp3 : (∀ first second : ℕ, 280 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 280) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_281 (hp1 : Odd 281) (hp2 : Squarefree 281) (hp3 : (∀ first second : ℕ, 281 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 281) x y z w :=
  by exact ⟨0, 6, 32, 8, ⟨168, by decide⟩, by decide⟩
private theorem exists_282 (hp1 : Odd 282) (hp2 : Squarefree 282) (hp3 : (∀ first second : ℕ, 282 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 282) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_283 (hp1 : Odd 283) (hp2 : Squarefree 283) (hp3 : (∀ first second : ℕ, 283 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 283) x y z w :=
  by exact ⟨1, 29, 17, 1, ⟨143, by decide⟩, by decide⟩
private theorem exists_284 (hp1 : Odd 284) (hp2 : Squarefree 284) (hp3 : (∀ first second : ℕ, 284 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 284) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_285 (hp1 : Odd 285) (hp2 : Squarefree 285) (hp3 : (∀ first second : ℕ, 285 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 285) x y z w :=
  by exact ⟨1, 3, 31, 13, ⟨177, by decide⟩, by decide⟩
private theorem exists_286 (hp1 : Odd 286) (hp2 : Squarefree 286) (hp3 : (∀ first second : ℕ, 286 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 286) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_287 (hp1 : Odd 287) (hp2 : Squarefree 287) (hp3 : (∀ first second : ℕ, 287 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 287) x y z w :=
  by exact ⟨3, 7, 19, 27, ⟨211, by decide⟩, by decide⟩
private theorem exists_288 (hp1 : Odd 288) (hp2 : Squarefree 288) (hp3 : (∀ first second : ℕ, 288 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 288) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_289 (hp1 : Odd 289) (hp2 : Squarefree 289) (hp3 : (∀ first second : ℕ, 289 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 289) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 17 (by decide))
private theorem exists_290 (hp1 : Odd 290) (hp2 : Squarefree 290) (hp3 : (∀ first second : ℕ, 290 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 290) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_291 (hp1 : Odd 291) (hp2 : Squarefree 291) (hp3 : (∀ first second : ℕ, 291 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 291) x y z w :=
  by exact ⟨1, 3, 23, 25, ⟨207, by decide⟩, by decide⟩
private theorem exists_292 (hp1 : Odd 292) (hp2 : Squarefree 292) (hp3 : (∀ first second : ℕ, 292 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 292) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_293 (hp1 : Odd 293) (hp2 : Squarefree 293) (hp3 : (∀ first second : ℕ, 293 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 293) x y z w :=
  by exact ⟨0, 24, 20, 14, ⟨168, by decide⟩, by decide⟩
private theorem exists_294 (hp1 : Odd 294) (hp2 : Squarefree 294) (hp3 : (∀ first second : ℕ, 294 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 294) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_295 (hp1 : Odd 295) (hp2 : Squarefree 295) (hp3 : (∀ first second : ℕ, 295 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 295) x y z w :=
  by exact ⟨7, 31, 7, 11, ⟨151, by decide⟩, by decide⟩
private theorem exists_296 (hp1 : Odd 296) (hp2 : Squarefree 296) (hp3 : (∀ first second : ℕ, 296 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 296) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_297 (hp1 : Odd 297) (hp2 : Squarefree 297) (hp3 : (∀ first second : ℕ, 297 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 297) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_298 (hp1 : Odd 298) (hp2 : Squarefree 298) (hp3 : (∀ first second : ℕ, 298 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 298) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_299 (hp1 : Odd 299) (hp2 : Squarefree 299) (hp3 : (∀ first second : ℕ, 299 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 299) x y z w :=
  by exact ⟨6, 6, 32, 10, ⟨174, by decide⟩, by decide⟩
private theorem exists_300 (hp1 : Odd 300) (hp2 : Squarefree 300) (hp3 : (∀ first second : ℕ, 300 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 300) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_301 (hp1 : Odd 301) (hp2 : Squarefree 301) (hp3 : (∀ first second : ℕ, 301 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 301) x y z w :=
  by exact ⟨2, 4, 20, 28, ⟨218, by decide⟩, by decide⟩
private theorem exists_302 (hp1 : Odd 302) (hp2 : Squarefree 302) (hp3 : (∀ first second : ℕ, 302 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 302) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_303 (hp1 : Odd 303) (hp2 : Squarefree 303) (hp3 : (∀ first second : ℕ, 303 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 303) x y z w :=
  by exact ⟨1, 19, 11, 27, ⟨209, by decide⟩, by decide⟩
private theorem exists_304 (hp1 : Odd 304) (hp2 : Squarefree 304) (hp3 : (∀ first second : ℕ, 304 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 304) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_305 (hp1 : Odd 305) (hp2 : Squarefree 305) (hp3 : (∀ first second : ℕ, 305 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 305) x y z w :=
  by exact ⟨0, 30, 8, 16, ⟨168, by decide⟩, by decide⟩
private theorem exists_306 (hp1 : Odd 306) (hp2 : Squarefree 306) (hp3 : (∀ first second : ℕ, 306 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 306) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_307 (hp1 : Odd 307) (hp2 : Squarefree 307) (hp3 : (∀ first second : ℕ, 307 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 307) x y z w :=
  by exact ⟨2, 8, 2, 34, ⟨238, by decide⟩, by decide⟩
private theorem exists_308 (hp1 : Odd 308) (hp2 : Squarefree 308) (hp3 : (∀ first second : ℕ, 308 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 308) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_309 (hp1 : Odd 309) (hp2 : Squarefree 309) (hp3 : (∀ first second : ℕ, 309 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 309) x y z w :=
  by exact ⟨2, 24, 16, 20, ⟨186, by decide⟩, by decide⟩
private theorem exists_310 (hp1 : Odd 310) (hp2 : Squarefree 310) (hp3 : (∀ first second : ℕ, 310 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 310) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_311 (hp1 : Odd 311) (hp2 : Squarefree 311) (hp3 : (∀ first second : ℕ, 311 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 311) x y z w :=
  by exact ⟨2, 14, 30, 12, ⟨178, by decide⟩, by decide⟩
private theorem exists_312 (hp1 : Odd 312) (hp2 : Squarefree 312) (hp3 : (∀ first second : ℕ, 312 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 312) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_313 (hp1 : Odd 313) (hp2 : Squarefree 313) (hp3 : (∀ first second : ℕ, 313 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 313) x y z w :=
  by exact ⟨1, 1, 35, 5, ⟨175, by decide⟩, by decide⟩
private theorem exists_314 (hp1 : Odd 314) (hp2 : Squarefree 314) (hp3 : (∀ first second : ℕ, 314 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 314) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_315 (hp1 : Odd 315) (hp2 : Squarefree 315) (hp3 : (∀ first second : ℕ, 315 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 315) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_316 (hp1 : Odd 316) (hp2 : Squarefree 316) (hp3 : (∀ first second : ℕ, 316 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 316) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_317 (hp1 : Odd 317) (hp2 : Squarefree 317) (hp3 : (∀ first second : ℕ, 317 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 317) x y z w :=
  by exact ⟨1, 23, 3, 27, ⟨209, by decide⟩, by decide⟩
private theorem exists_318 (hp1 : Odd 318) (hp2 : Squarefree 318) (hp3 : (∀ first second : ℕ, 318 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 318) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_319 (hp1 : Odd 319) (hp2 : Squarefree 319) (hp3 : (∀ first second : ℕ, 319 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 319) x y z w :=
  by exact ⟨2, 34, 4, 10, ⟨154, by decide⟩, by decide⟩
private theorem exists_320 (hp1 : Odd 320) (hp2 : Squarefree 320) (hp3 : (∀ first second : ℕ, 320 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 320) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_321 (hp1 : Odd 321) (hp2 : Squarefree 321) (hp3 : (∀ first second : ℕ, 321 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 321) x y z w :=
  by exact ⟨0, 14, 8, 32, ⟨232, by decide⟩, by decide⟩
private theorem exists_322 (hp1 : Odd 322) (hp2 : Squarefree 322) (hp3 : (∀ first second : ℕ, 322 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 322) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_323 (hp1 : Odd 323) (hp2 : Squarefree 323) (hp3 : (∀ first second : ℕ, 323 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 323) x y z w :=
  by exact ⟨3, 19, 29, 9, ⟨173, by decide⟩, by decide⟩
private theorem exists_324 (hp1 : Odd 324) (hp2 : Squarefree 324) (hp3 : (∀ first second : ℕ, 324 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 324) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_325 (hp1 : Odd 325) (hp2 : Squarefree 325) (hp3 : (∀ first second : ℕ, 325 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 325) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_326 (hp1 : Odd 326) (hp2 : Squarefree 326) (hp3 : (∀ first second : ℕ, 326 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 326) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_327 (hp1 : Odd 327) (hp2 : Squarefree 327) (hp3 : (∀ first second : ℕ, 327 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 327) x y z w :=
  by exact ⟨1, 7, 13, 33, ⟨239, by decide⟩, by decide⟩
private theorem exists_328 (hp1 : Odd 328) (hp2 : Squarefree 328) (hp3 : (∀ first second : ℕ, 328 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 328) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_329 (hp1 : Odd 329) (hp2 : Squarefree 329) (hp3 : (∀ first second : ℕ, 329 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 329) x y z w :=
  by exact ⟨0, 22, 24, 16, ⟨184, by decide⟩, by decide⟩
private theorem exists_330 (hp1 : Odd 330) (hp2 : Squarefree 330) (hp3 : (∀ first second : ℕ, 330 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 330) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_331 (hp1 : Odd 331) (hp2 : Squarefree 331) (hp3 : (∀ first second : ℕ, 331 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 331) x y z w :=
  by exact ⟨5, 35, 7, 5, ⟨149, by decide⟩, by decide⟩
private theorem exists_332 (hp1 : Odd 332) (hp2 : Squarefree 332) (hp3 : (∀ first second : ℕ, 332 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 332) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_333 (hp1 : Odd 333) (hp2 : Squarefree 333) (hp3 : (∀ first second : ℕ, 333 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 333) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_334 (hp1 : Odd 334) (hp2 : Squarefree 334) (hp3 : (∀ first second : ℕ, 334 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 334) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_335 (hp1 : Odd 335) (hp2 : Squarefree 335) (hp3 : (∀ first second : ℕ, 335 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 335) x y z w :=
  by exact ⟨1, 5, 15, 33, ⟨241, by decide⟩, by decide⟩
private theorem exists_336 (hp1 : Odd 336) (hp2 : Squarefree 336) (hp3 : (∀ first second : ℕ, 336 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 336) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_337 (hp1 : Odd 337) (hp2 : Squarefree 337) (hp3 : (∀ first second : ℕ, 337 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 337) x y z w :=
  by exact ⟨3, 23, 27, 9, ⟨173, by decide⟩, by decide⟩
private theorem exists_338 (hp1 : Odd 338) (hp2 : Squarefree 338) (hp3 : (∀ first second : ℕ, 338 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 338) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_339 (hp1 : Odd 339) (hp2 : Squarefree 339) (hp3 : (∀ first second : ℕ, 339 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 339) x y z w :=
  by exact ⟨2, 24, 10, 26, ⟨210, by decide⟩, by decide⟩
private theorem exists_340 (hp1 : Odd 340) (hp2 : Squarefree 340) (hp3 : (∀ first second : ℕ, 340 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 340) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_341 (hp1 : Odd 341) (hp2 : Squarefree 341) (hp3 : (∀ first second : ℕ, 341 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 341) x y z w :=
  by exact ⟨0, 8, 20, 30, ⟨232, by decide⟩, by decide⟩
private theorem exists_342 (hp1 : Odd 342) (hp2 : Squarefree 342) (hp3 : (∀ first second : ℕ, 342 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 342) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_343 (hp1 : Odd 343) (hp2 : Squarefree 343) (hp3 : (∀ first second : ℕ, 343 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 343) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 7 (by decide))
private theorem exists_344 (hp1 : Odd 344) (hp2 : Squarefree 344) (hp3 : (∀ first second : ℕ, 344 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 344) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_345 (hp1 : Odd 345) (hp2 : Squarefree 345) (hp3 : (∀ first second : ℕ, 345 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 345) x y z w :=
  by exact ⟨1, 33, 1, 17, ⟨177, by decide⟩, by decide⟩
private theorem exists_346 (hp1 : Odd 346) (hp2 : Squarefree 346) (hp3 : (∀ first second : ℕ, 346 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 346) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_347 (hp1 : Odd 347) (hp2 : Squarefree 347) (hp3 : (∀ first second : ℕ, 347 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 347) x y z w :=
  by exact ⟨1, 17, 3, 33, ⟨239, by decide⟩, by decide⟩
private theorem exists_348 (hp1 : Odd 348) (hp2 : Squarefree 348) (hp3 : (∀ first second : ℕ, 348 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 348) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_349 (hp1 : Odd 349) (hp2 : Squarefree 349) (hp3 : (∀ first second : ℕ, 349 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 349) x y z w :=
  by exact ⟨0, 8, 36, 6, ⟨184, by decide⟩, by decide⟩
private theorem exists_350 (hp1 : Odd 350) (hp2 : Squarefree 350) (hp3 : (∀ first second : ℕ, 350 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 350) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_351 (hp1 : Odd 351) (hp2 : Squarefree 351) (hp3 : (∀ first second : ℕ, 351 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 351) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_352 (hp1 : Odd 352) (hp2 : Squarefree 352) (hp3 : (∀ first second : ℕ, 352 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 352) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_353 (hp1 : Odd 353) (hp2 : Squarefree 353) (hp3 : (∀ first second : ℕ, 353 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 353) x y z w :=
  by exact ⟨3, 9, 19, 31, ⟨237, by decide⟩, by decide⟩
private theorem exists_354 (hp1 : Odd 354) (hp2 : Squarefree 354) (hp3 : (∀ first second : ℕ, 354 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 354) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_355 (hp1 : Odd 355) (hp2 : Squarefree 355) (hp3 : (∀ first second : ℕ, 355 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 355) x y z w :=
  by exact ⟨6, 32, 6, 18, ⟨182, by decide⟩, by decide⟩
private theorem exists_356 (hp1 : Odd 356) (hp2 : Squarefree 356) (hp3 : (∀ first second : ℕ, 356 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 356) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_357 (hp1 : Odd 357) (hp2 : Squarefree 357) (hp3 : (∀ first second : ℕ, 357 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 357) x y z w :=
  by exact ⟨1, 5, 21, 31, ⟨239, by decide⟩, by decide⟩
private theorem exists_358 (hp1 : Odd 358) (hp2 : Squarefree 358) (hp3 : (∀ first second : ℕ, 358 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 358) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_359 (hp1 : Odd 359) (hp2 : Squarefree 359) (hp3 : (∀ first second : ℕ, 359 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 359) x y z w :=
  by exact ⟨3, 19, 25, 21, ⟨205, by decide⟩, by decide⟩
private theorem exists_360 (hp1 : Odd 360) (hp2 : Squarefree 360) (hp3 : (∀ first second : ℕ, 360 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 360) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_361 (hp1 : Odd 361) (hp2 : Squarefree 361) (hp3 : (∀ first second : ℕ, 361 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 361) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 19 (by decide))
private theorem exists_362 (hp1 : Odd 362) (hp2 : Squarefree 362) (hp3 : (∀ first second : ℕ, 362 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 362) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_363 (hp1 : Odd 363) (hp2 : Squarefree 363) (hp3 : (∀ first second : ℕ, 363 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 363) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 11 (by decide))
private theorem exists_364 (hp1 : Odd 364) (hp2 : Squarefree 364) (hp3 : (∀ first second : ℕ, 364 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 364) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_365 (hp1 : Odd 365) (hp2 : Squarefree 365) (hp3 : (∀ first second : ℕ, 365 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 365) x y z w :=
  by exact ⟨0, 0, 4, 38, ⟨264, by decide⟩, by decide⟩
private theorem exists_366 (hp1 : Odd 366) (hp2 : Squarefree 366) (hp3 : (∀ first second : ℕ, 366 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 366) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_367 (hp1 : Odd 367) (hp2 : Squarefree 367) (hp3 : (∀ first second : ℕ, 367 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 367) x y z w :=
  by exact ⟨2, 38, 4, 2, ⟨154, by decide⟩, by decide⟩
private theorem exists_368 (hp1 : Odd 368) (hp2 : Squarefree 368) (hp3 : (∀ first second : ℕ, 368 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 368) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_369 (hp1 : Odd 369) (hp2 : Squarefree 369) (hp3 : (∀ first second : ℕ, 369 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 369) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 3 (by decide))
private theorem exists_370 (hp1 : Odd 370) (hp2 : Squarefree 370) (hp3 : (∀ first second : ℕ, 370 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 370) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_371 (hp1 : Odd 371) (hp2 : Squarefree 371) (hp3 : (∀ first second : ℕ, 371 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 371) x y z w :=
  by exact ⟨11, 7, 33, 15, ⟨197, by decide⟩, by decide⟩
private theorem exists_372 (hp1 : Odd 372) (hp2 : Squarefree 372) (hp3 : (∀ first second : ℕ, 372 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 372) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_373 (hp1 : Odd 373) (hp2 : Squarefree 373) (hp3 : (∀ first second : ℕ, 373 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 373) x y z w :=
  by have _ := hp1; have _ := hp2; exact absurd (by decide) (hp3 2 3)
private theorem exists_374 (hp1 : Odd 374) (hp2 : Squarefree 374) (hp3 : (∀ first second : ℕ, 374 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 374) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_375 (hp1 : Odd 375) (hp2 : Squarefree 375) (hp3 : (∀ first second : ℕ, 375 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 375) x y z w :=
  by have _ := hp1; have _ := hp3; exact absurd (by decide) (Nat.squarefree_iff_prime_squarefree.mp hp2 5 (by decide))
private theorem exists_376 (hp1 : Odd 376) (hp2 : Squarefree 376) (hp3 : (∀ first second : ℕ, 376 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 376) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_377 (hp1 : Odd 377) (hp2 : Squarefree 377) (hp3 : (∀ first second : ℕ, 377 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 377) x y z w :=
  by exact ⟨3, 3, 23, 31, ⟨243, by decide⟩, by decide⟩
private theorem exists_378 (hp1 : Odd 378) (hp2 : Squarefree 378) (hp3 : (∀ first second : ℕ, 378 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 378) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_379 (hp1 : Odd 379) (hp2 : Squarefree 379) (hp3 : (∀ first second : ℕ, 379 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 379) x y z w :=
  by exact ⟨1, 35, 11, 13, ⟨175, by decide⟩, by decide⟩
private theorem exists_380 (hp1 : Odd 380) (hp2 : Squarefree 380) (hp3 : (∀ first second : ℕ, 380 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 380) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_381 (hp1 : Odd 381) (hp2 : Squarefree 381) (hp3 : (∀ first second : ℕ, 381 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 381) x y z w :=
  by exact ⟨0, 32, 4, 22, ⟨200, by decide⟩, by decide⟩
private theorem exists_382 (hp1 : Odd 382) (hp2 : Squarefree 382) (hp3 : (∀ first second : ℕ, 382 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 382) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_383 (hp1 : Odd 383) (hp2 : Squarefree 383) (hp3 : (∀ first second : ℕ, 383 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 383) x y z w :=
  by exact ⟨3, 21, 11, 31, ⟨237, by decide⟩, by decide⟩
private theorem exists_384 (hp1 : Odd 384) (hp2 : Squarefree 384) (hp3 : (∀ first second : ℕ, 384 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 384) x y z w :=
  by have _ := hp2; have _ := hp3; exact absurd hp1 (by decide)
private theorem exists_385 (hp1 : Odd 385) (hp2 : Squarefree 385) (hp3 : (∀ first second : ℕ, 385 ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) : ∃ x y z w : ℕ, P (4 * 385) x y z w :=
  by exact ⟨1, 5, 35, 17, ⟨209, by decide⟩, by decide⟩
private theorem exists_block_86_105 (core : ℕ) (hlo : 86 ≤ core) (hhi : core ≤ 105) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_86 hp1 hp2 hp3
  · exact exists_87 hp1 hp2 hp3
  · exact exists_88 hp1 hp2 hp3
  · exact exists_89 hp1 hp2 hp3
  · exact exists_90 hp1 hp2 hp3
  · exact exists_91 hp1 hp2 hp3
  · exact exists_92 hp1 hp2 hp3
  · exact exists_93 hp1 hp2 hp3
  · exact exists_94 hp1 hp2 hp3
  · exact exists_95 hp1 hp2 hp3
  · exact exists_96 hp1 hp2 hp3
  · exact exists_97 hp1 hp2 hp3
  · exact exists_98 hp1 hp2 hp3
  · exact exists_99 hp1 hp2 hp3
  · exact exists_100 hp1 hp2 hp3
  · exact exists_101 hp1 hp2 hp3
  · exact exists_102 hp1 hp2 hp3
  · exact exists_103 hp1 hp2 hp3
  · exact exists_104 hp1 hp2 hp3
  · exact exists_105 hp1 hp2 hp3
private theorem exists_block_106_125 (core : ℕ) (hlo : 106 ≤ core) (hhi : core ≤ 125) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_106 hp1 hp2 hp3
  · exact exists_107 hp1 hp2 hp3
  · exact exists_108 hp1 hp2 hp3
  · exact exists_109 hp1 hp2 hp3
  · exact exists_110 hp1 hp2 hp3
  · exact exists_111 hp1 hp2 hp3
  · exact exists_112 hp1 hp2 hp3
  · exact exists_113 hp1 hp2 hp3
  · exact exists_114 hp1 hp2 hp3
  · exact exists_115 hp1 hp2 hp3
  · exact exists_116 hp1 hp2 hp3
  · exact exists_117 hp1 hp2 hp3
  · exact exists_118 hp1 hp2 hp3
  · exact exists_119 hp1 hp2 hp3
  · exact exists_120 hp1 hp2 hp3
  · exact exists_121 hp1 hp2 hp3
  · exact exists_122 hp1 hp2 hp3
  · exact exists_123 hp1 hp2 hp3
  · exact exists_124 hp1 hp2 hp3
  · exact exists_125 hp1 hp2 hp3
private theorem exists_block_126_145 (core : ℕ) (hlo : 126 ≤ core) (hhi : core ≤ 145) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_126 hp1 hp2 hp3
  · exact exists_127 hp1 hp2 hp3
  · exact exists_128 hp1 hp2 hp3
  · exact exists_129 hp1 hp2 hp3
  · exact exists_130 hp1 hp2 hp3
  · exact exists_131 hp1 hp2 hp3
  · exact exists_132 hp1 hp2 hp3
  · exact exists_133 hp1 hp2 hp3
  · exact exists_134 hp1 hp2 hp3
  · exact exists_135 hp1 hp2 hp3
  · exact exists_136 hp1 hp2 hp3
  · exact exists_137 hp1 hp2 hp3
  · exact exists_138 hp1 hp2 hp3
  · exact exists_139 hp1 hp2 hp3
  · exact exists_140 hp1 hp2 hp3
  · exact exists_141 hp1 hp2 hp3
  · exact exists_142 hp1 hp2 hp3
  · exact exists_143 hp1 hp2 hp3
  · exact exists_144 hp1 hp2 hp3
  · exact exists_145 hp1 hp2 hp3
private theorem exists_block_146_165 (core : ℕ) (hlo : 146 ≤ core) (hhi : core ≤ 165) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_146 hp1 hp2 hp3
  · exact exists_147 hp1 hp2 hp3
  · exact exists_148 hp1 hp2 hp3
  · exact exists_149 hp1 hp2 hp3
  · exact exists_150 hp1 hp2 hp3
  · exact exists_151 hp1 hp2 hp3
  · exact exists_152 hp1 hp2 hp3
  · exact exists_153 hp1 hp2 hp3
  · exact exists_154 hp1 hp2 hp3
  · exact exists_155 hp1 hp2 hp3
  · exact exists_156 hp1 hp2 hp3
  · exact exists_157 hp1 hp2 hp3
  · exact exists_158 hp1 hp2 hp3
  · exact exists_159 hp1 hp2 hp3
  · exact exists_160 hp1 hp2 hp3
  · exact exists_161 hp1 hp2 hp3
  · exact exists_162 hp1 hp2 hp3
  · exact exists_163 hp1 hp2 hp3
  · exact exists_164 hp1 hp2 hp3
  · exact exists_165 hp1 hp2 hp3
private theorem exists_block_166_185 (core : ℕ) (hlo : 166 ≤ core) (hhi : core ≤ 185) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_166 hp1 hp2 hp3
  · exact exists_167 hp1 hp2 hp3
  · exact exists_168 hp1 hp2 hp3
  · exact exists_169 hp1 hp2 hp3
  · exact exists_170 hp1 hp2 hp3
  · exact exists_171 hp1 hp2 hp3
  · exact exists_172 hp1 hp2 hp3
  · exact exists_173 hp1 hp2 hp3
  · exact exists_174 hp1 hp2 hp3
  · exact exists_175 hp1 hp2 hp3
  · exact exists_176 hp1 hp2 hp3
  · exact exists_177 hp1 hp2 hp3
  · exact exists_178 hp1 hp2 hp3
  · exact exists_179 hp1 hp2 hp3
  · exact exists_180 hp1 hp2 hp3
  · exact exists_181 hp1 hp2 hp3
  · exact exists_182 hp1 hp2 hp3
  · exact exists_183 hp1 hp2 hp3
  · exact exists_184 hp1 hp2 hp3
  · exact exists_185 hp1 hp2 hp3
private theorem exists_block_186_205 (core : ℕ) (hlo : 186 ≤ core) (hhi : core ≤ 205) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_186 hp1 hp2 hp3
  · exact exists_187 hp1 hp2 hp3
  · exact exists_188 hp1 hp2 hp3
  · exact exists_189 hp1 hp2 hp3
  · exact exists_190 hp1 hp2 hp3
  · exact exists_191 hp1 hp2 hp3
  · exact exists_192 hp1 hp2 hp3
  · exact exists_193 hp1 hp2 hp3
  · exact exists_194 hp1 hp2 hp3
  · exact exists_195 hp1 hp2 hp3
  · exact exists_196 hp1 hp2 hp3
  · exact exists_197 hp1 hp2 hp3
  · exact exists_198 hp1 hp2 hp3
  · exact exists_199 hp1 hp2 hp3
  · exact exists_200 hp1 hp2 hp3
  · exact exists_201 hp1 hp2 hp3
  · exact exists_202 hp1 hp2 hp3
  · exact exists_203 hp1 hp2 hp3
  · exact exists_204 hp1 hp2 hp3
  · exact exists_205 hp1 hp2 hp3
private theorem exists_block_206_225 (core : ℕ) (hlo : 206 ≤ core) (hhi : core ≤ 225) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_206 hp1 hp2 hp3
  · exact exists_207 hp1 hp2 hp3
  · exact exists_208 hp1 hp2 hp3
  · exact exists_209 hp1 hp2 hp3
  · exact exists_210 hp1 hp2 hp3
  · exact exists_211 hp1 hp2 hp3
  · exact exists_212 hp1 hp2 hp3
  · exact exists_213 hp1 hp2 hp3
  · exact exists_214 hp1 hp2 hp3
  · exact exists_215 hp1 hp2 hp3
  · exact exists_216 hp1 hp2 hp3
  · exact exists_217 hp1 hp2 hp3
  · exact exists_218 hp1 hp2 hp3
  · exact exists_219 hp1 hp2 hp3
  · exact exists_220 hp1 hp2 hp3
  · exact exists_221 hp1 hp2 hp3
  · exact exists_222 hp1 hp2 hp3
  · exact exists_223 hp1 hp2 hp3
  · exact exists_224 hp1 hp2 hp3
  · exact exists_225 hp1 hp2 hp3
private theorem exists_block_226_245 (core : ℕ) (hlo : 226 ≤ core) (hhi : core ≤ 245) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_226 hp1 hp2 hp3
  · exact exists_227 hp1 hp2 hp3
  · exact exists_228 hp1 hp2 hp3
  · exact exists_229 hp1 hp2 hp3
  · exact exists_230 hp1 hp2 hp3
  · exact exists_231 hp1 hp2 hp3
  · exact exists_232 hp1 hp2 hp3
  · exact exists_233 hp1 hp2 hp3
  · exact exists_234 hp1 hp2 hp3
  · exact exists_235 hp1 hp2 hp3
  · exact exists_236 hp1 hp2 hp3
  · exact exists_237 hp1 hp2 hp3
  · exact exists_238 hp1 hp2 hp3
  · exact exists_239 hp1 hp2 hp3
  · exact exists_240 hp1 hp2 hp3
  · exact exists_241 hp1 hp2 hp3
  · exact exists_242 hp1 hp2 hp3
  · exact exists_243 hp1 hp2 hp3
  · exact exists_244 hp1 hp2 hp3
  · exact exists_245 hp1 hp2 hp3
private theorem exists_block_246_265 (core : ℕ) (hlo : 246 ≤ core) (hhi : core ≤ 265) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_246 hp1 hp2 hp3
  · exact exists_247 hp1 hp2 hp3
  · exact exists_248 hp1 hp2 hp3
  · exact exists_249 hp1 hp2 hp3
  · exact exists_250 hp1 hp2 hp3
  · exact exists_251 hp1 hp2 hp3
  · exact exists_252 hp1 hp2 hp3
  · exact exists_253 hp1 hp2 hp3
  · exact exists_254 hp1 hp2 hp3
  · exact exists_255 hp1 hp2 hp3
  · exact exists_256 hp1 hp2 hp3
  · exact exists_257 hp1 hp2 hp3
  · exact exists_258 hp1 hp2 hp3
  · exact exists_259 hp1 hp2 hp3
  · exact exists_260 hp1 hp2 hp3
  · exact exists_261 hp1 hp2 hp3
  · exact exists_262 hp1 hp2 hp3
  · exact exists_263 hp1 hp2 hp3
  · exact exists_264 hp1 hp2 hp3
  · exact exists_265 hp1 hp2 hp3
private theorem exists_block_266_285 (core : ℕ) (hlo : 266 ≤ core) (hhi : core ≤ 285) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_266 hp1 hp2 hp3
  · exact exists_267 hp1 hp2 hp3
  · exact exists_268 hp1 hp2 hp3
  · exact exists_269 hp1 hp2 hp3
  · exact exists_270 hp1 hp2 hp3
  · exact exists_271 hp1 hp2 hp3
  · exact exists_272 hp1 hp2 hp3
  · exact exists_273 hp1 hp2 hp3
  · exact exists_274 hp1 hp2 hp3
  · exact exists_275 hp1 hp2 hp3
  · exact exists_276 hp1 hp2 hp3
  · exact exists_277 hp1 hp2 hp3
  · exact exists_278 hp1 hp2 hp3
  · exact exists_279 hp1 hp2 hp3
  · exact exists_280 hp1 hp2 hp3
  · exact exists_281 hp1 hp2 hp3
  · exact exists_282 hp1 hp2 hp3
  · exact exists_283 hp1 hp2 hp3
  · exact exists_284 hp1 hp2 hp3
  · exact exists_285 hp1 hp2 hp3
private theorem exists_block_286_305 (core : ℕ) (hlo : 286 ≤ core) (hhi : core ≤ 305) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_286 hp1 hp2 hp3
  · exact exists_287 hp1 hp2 hp3
  · exact exists_288 hp1 hp2 hp3
  · exact exists_289 hp1 hp2 hp3
  · exact exists_290 hp1 hp2 hp3
  · exact exists_291 hp1 hp2 hp3
  · exact exists_292 hp1 hp2 hp3
  · exact exists_293 hp1 hp2 hp3
  · exact exists_294 hp1 hp2 hp3
  · exact exists_295 hp1 hp2 hp3
  · exact exists_296 hp1 hp2 hp3
  · exact exists_297 hp1 hp2 hp3
  · exact exists_298 hp1 hp2 hp3
  · exact exists_299 hp1 hp2 hp3
  · exact exists_300 hp1 hp2 hp3
  · exact exists_301 hp1 hp2 hp3
  · exact exists_302 hp1 hp2 hp3
  · exact exists_303 hp1 hp2 hp3
  · exact exists_304 hp1 hp2 hp3
  · exact exists_305 hp1 hp2 hp3
private theorem exists_block_306_325 (core : ℕ) (hlo : 306 ≤ core) (hhi : core ≤ 325) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_306 hp1 hp2 hp3
  · exact exists_307 hp1 hp2 hp3
  · exact exists_308 hp1 hp2 hp3
  · exact exists_309 hp1 hp2 hp3
  · exact exists_310 hp1 hp2 hp3
  · exact exists_311 hp1 hp2 hp3
  · exact exists_312 hp1 hp2 hp3
  · exact exists_313 hp1 hp2 hp3
  · exact exists_314 hp1 hp2 hp3
  · exact exists_315 hp1 hp2 hp3
  · exact exists_316 hp1 hp2 hp3
  · exact exists_317 hp1 hp2 hp3
  · exact exists_318 hp1 hp2 hp3
  · exact exists_319 hp1 hp2 hp3
  · exact exists_320 hp1 hp2 hp3
  · exact exists_321 hp1 hp2 hp3
  · exact exists_322 hp1 hp2 hp3
  · exact exists_323 hp1 hp2 hp3
  · exact exists_324 hp1 hp2 hp3
  · exact exists_325 hp1 hp2 hp3
private theorem exists_block_326_345 (core : ℕ) (hlo : 326 ≤ core) (hhi : core ≤ 345) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_326 hp1 hp2 hp3
  · exact exists_327 hp1 hp2 hp3
  · exact exists_328 hp1 hp2 hp3
  · exact exists_329 hp1 hp2 hp3
  · exact exists_330 hp1 hp2 hp3
  · exact exists_331 hp1 hp2 hp3
  · exact exists_332 hp1 hp2 hp3
  · exact exists_333 hp1 hp2 hp3
  · exact exists_334 hp1 hp2 hp3
  · exact exists_335 hp1 hp2 hp3
  · exact exists_336 hp1 hp2 hp3
  · exact exists_337 hp1 hp2 hp3
  · exact exists_338 hp1 hp2 hp3
  · exact exists_339 hp1 hp2 hp3
  · exact exists_340 hp1 hp2 hp3
  · exact exists_341 hp1 hp2 hp3
  · exact exists_342 hp1 hp2 hp3
  · exact exists_343 hp1 hp2 hp3
  · exact exists_344 hp1 hp2 hp3
  · exact exists_345 hp1 hp2 hp3
private theorem exists_block_346_365 (core : ℕ) (hlo : 346 ≤ core) (hhi : core ≤ 365) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_346 hp1 hp2 hp3
  · exact exists_347 hp1 hp2 hp3
  · exact exists_348 hp1 hp2 hp3
  · exact exists_349 hp1 hp2 hp3
  · exact exists_350 hp1 hp2 hp3
  · exact exists_351 hp1 hp2 hp3
  · exact exists_352 hp1 hp2 hp3
  · exact exists_353 hp1 hp2 hp3
  · exact exists_354 hp1 hp2 hp3
  · exact exists_355 hp1 hp2 hp3
  · exact exists_356 hp1 hp2 hp3
  · exact exists_357 hp1 hp2 hp3
  · exact exists_358 hp1 hp2 hp3
  · exact exists_359 hp1 hp2 hp3
  · exact exists_360 hp1 hp2 hp3
  · exact exists_361 hp1 hp2 hp3
  · exact exists_362 hp1 hp2 hp3
  · exact exists_363 hp1 hp2 hp3
  · exact exists_364 hp1 hp2 hp3
  · exact exists_365 hp1 hp2 hp3
private theorem exists_block_366_385 (core : ℕ) (hlo : 366 ≤ core) (hhi : core ≤ 385) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  interval_cases core
  · exact exists_366 hp1 hp2 hp3
  · exact exists_367 hp1 hp2 hp3
  · exact exists_368 hp1 hp2 hp3
  · exact exists_369 hp1 hp2 hp3
  · exact exists_370 hp1 hp2 hp3
  · exact exists_371 hp1 hp2 hp3
  · exact exists_372 hp1 hp2 hp3
  · exact exists_373 hp1 hp2 hp3
  · exact exists_374 hp1 hp2 hp3
  · exact exists_375 hp1 hp2 hp3
  · exact exists_376 hp1 hp2 hp3
  · exact exists_377 hp1 hp2 hp3
  · exact exists_378 hp1 hp2 hp3
  · exact exists_379 hp1 hp2 hp3
  · exact exists_380 hp1 hp2 hp3
  · exact exists_381 hp1 hp2 hp3
  · exact exists_382 hp1 hp2 hp3
  · exact exists_383 hp1 hp2 hp3
  · exact exists_384 hp1 hp2 hp3
  · exact exists_385 hp1 hp2 hp3

private theorem exists_of_range (core : ℕ) (hn : 85 < core) (hN : core ≤ 385) (hp1 : Odd core) (hp2 : Squarefree core) (hp3 : (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4)) :
    ∃ x y z w : ℕ, P (4 * core) x y z w := by
  rcases Nat.lt_or_ge core 106 with h106 | h106
  · exact exists_block_86_105 core (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h106) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 126 with h126 | h126
  · exact exists_block_106_125 core h106 (Nat.lt_succ_iff.mp h126) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 146 with h146 | h146
  · exact exists_block_126_145 core h126 (Nat.lt_succ_iff.mp h146) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 166 with h166 | h166
  · exact exists_block_146_165 core h146 (Nat.lt_succ_iff.mp h166) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 186 with h186 | h186
  · exact exists_block_166_185 core h166 (Nat.lt_succ_iff.mp h186) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 206 with h206 | h206
  · exact exists_block_186_205 core h186 (Nat.lt_succ_iff.mp h206) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 226 with h226 | h226
  · exact exists_block_206_225 core h206 (Nat.lt_succ_iff.mp h226) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 246 with h246 | h246
  · exact exists_block_226_245 core h226 (Nat.lt_succ_iff.mp h246) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 266 with h266 | h266
  · exact exists_block_246_265 core h246 (Nat.lt_succ_iff.mp h266) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 286 with h286 | h286
  · exact exists_block_266_285 core h266 (Nat.lt_succ_iff.mp h286) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 306 with h306 | h306
  · exact exists_block_286_305 core h286 (Nat.lt_succ_iff.mp h306) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 326 with h326 | h326
  · exact exists_block_306_325 core h306 (Nat.lt_succ_iff.mp h326) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 346 with h346 | h346
  · exact exists_block_326_345 core h326 (Nat.lt_succ_iff.mp h346) hp1 hp2 hp3
  rcases Nat.lt_or_ge core 366 with h366 | h366
  · exact exists_block_346_365 core h346 (Nat.lt_succ_iff.mp h366) hp1 hp2 hp3
  exact exists_block_366_385 core h366 hN hp1 hp2 hp3

def H1 : Prop :=
  ∀ core : ℕ, 85 < core → core ≤ 385 → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

def H2 : Prop :=
  ∀ core : ℕ, 385 < core → Odd core → Squarefree core → (∀ first second : ℕ, core ≠ 16 * first ^ 4 + first ^ 2 * second ^ 2 + second ^ 4) → ∃ x y z w : ℕ, P (4 * core) x y z w

theorem H1_holds : H1 := by
  intro core hn hN hp1 hp2 hp3
  exact exists_of_range core hn hN hp1 hp2 hp3

theorem main : H1 → H2 → OMA.R_oeis_a281659_R1_H1_R1.H2 := by
  intro h1 h2 core hn hp1 hp2 hp3
  rcases Nat.lt_or_ge 385 core with h | h
  · exact h2 core h hp1 hp2 hp3
  · exact h1 core hn h hp1 hp2 hp3

end OMA.R_oeis_a281659_R1_H1_R1_H2_R1
