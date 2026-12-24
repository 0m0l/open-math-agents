import OMAReductions.R_mo_369969_R1
import Mathlib

/-
  Every n with 6068 ≤ n ≤ 6147 has a twin prime pair between T(n) and T(n+1).
  The leftover is every n ≥ 6148.
-/

namespace OMA.R_mo_369969_R1_H2_R1

open OMA.S_mo_369969 (T)

private theorem exists_6068 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6068 < p ∧ p + 2 < T (6068 + 1) :=
  ⟨18413651, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6069 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6069 < p ∧ p + 2 < T (6069 + 1) :=
  ⟨18420749, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6070 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6070 < p ∧ p + 2 < T (6070 + 1) :=
  ⟨18425861, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6071 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6071 < p ∧ p + 2 < T (6071 + 1) :=
  ⟨18431627, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6072 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6072 < p ∧ p + 2 < T (6072 + 1) :=
  ⟨18437717, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6073 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6073 < p ∧ p + 2 < T (6073 + 1) :=
  ⟨18443837, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6074 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6074 < p ∧ p + 2 < T (6074 + 1) :=
  ⟨18450629, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6075 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6075 < p ∧ p + 2 < T (6075 + 1) :=
  ⟨18455909, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6076 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6076 < p ∧ p + 2 < T (6076 + 1) :=
  ⟨18462047, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6077 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6077 < p ∧ p + 2 < T (6077 + 1) :=
  ⟨18468251, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6078 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6078 < p ∧ p + 2 < T (6078 + 1) :=
  ⟨18474089, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6079 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6079 < p ∧ p + 2 < T (6079 + 1) :=
  ⟨18480191, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6080 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6080 < p ∧ p + 2 < T (6080 + 1) :=
  ⟨18486269, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6081 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6081 < p ∧ p + 2 < T (6081 + 1) :=
  ⟨18492347, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6082 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6082 < p ∧ p + 2 < T (6082 + 1) :=
  ⟨18498827, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6083 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6083 < p ∧ p + 2 < T (6083 + 1) :=
  ⟨18504557, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6084 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6084 < p ∧ p + 2 < T (6084 + 1) :=
  ⟨18510647, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6085 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6085 < p ∧ p + 2 < T (6085 + 1) :=
  ⟨18516779, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6086 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6086 < p ∧ p + 2 < T (6086 + 1) :=
  ⟨18522869, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6087 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6087 < p ∧ p + 2 < T (6087 + 1) :=
  ⟨18529109, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6088 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6088 < p ∧ p + 2 < T (6088 + 1) :=
  ⟨18534959, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6089 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6089 < p ∧ p + 2 < T (6089 + 1) :=
  ⟨18541247, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6090 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6090 < p ∧ p + 2 < T (6090 + 1) :=
  ⟨18547301, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6091 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6091 < p ∧ p + 2 < T (6091 + 1) :=
  ⟨18553259, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6092 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6092 < p ∧ p + 2 < T (6092 + 1) :=
  ⟨18559727, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6093 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6093 < p ∧ p + 2 < T (6093 + 1) :=
  ⟨18565607, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6094 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6094 < p ∧ p + 2 < T (6094 + 1) :=
  ⟨18571517, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6095 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6095 < p ∧ p + 2 < T (6095 + 1) :=
  ⟨18577919, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6096 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6096 < p ∧ p + 2 < T (6096 + 1) :=
  ⟨18584087, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6097 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6097 < p ∧ p + 2 < T (6097 + 1) :=
  ⟨18590069, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6098 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6098 < p ∧ p + 2 < T (6098 + 1) :=
  ⟨18595859, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6099 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6099 < p ∧ p + 2 < T (6099 + 1) :=
  ⟨18602189, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6100 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6100 < p ∧ p + 2 < T (6100 + 1) :=
  ⟨18608321, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6101 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6101 < p ∧ p + 2 < T (6101 + 1) :=
  ⟨18614171, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6102 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6102 < p ∧ p + 2 < T (6102 + 1) :=
  ⟨18620351, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6103 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6103 < p ∧ p + 2 < T (6103 + 1) :=
  ⟨18626369, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6104 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6104 < p ∧ p + 2 < T (6104 + 1) :=
  ⟨18632609, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6105 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6105 < p ∧ p + 2 < T (6105 + 1) :=
  ⟨18638591, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6106 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6106 < p ∧ p + 2 < T (6106 + 1) :=
  ⟨18645089, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6107 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6107 < p ∧ p + 2 < T (6107 + 1) :=
  ⟨18650789, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6108 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6108 < p ∧ p + 2 < T (6108 + 1) :=
  ⟨18657017, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6109 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6109 < p ∧ p + 2 < T (6109 + 1) :=
  ⟨18663017, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6110 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6110 < p ∧ p + 2 < T (6110 + 1) :=
  ⟨18669137, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6111 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6111 < p ∧ p + 2 < T (6111 + 1) :=
  ⟨18675749, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6112 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6112 < p ∧ p + 2 < T (6112 + 1) :=
  ⟨18681329, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6113 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6113 < p ∧ p + 2 < T (6113 + 1) :=
  ⟨18687971, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6114 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6114 < p ∧ p + 2 < T (6114 + 1) :=
  ⟨18693599, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6115 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6115 < p ∧ p + 2 < T (6115 + 1) :=
  ⟨18699869, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6116 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6116 < p ∧ p + 2 < T (6116 + 1) :=
  ⟨18706097, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6117 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6117 < p ∧ p + 2 < T (6117 + 1) :=
  ⟨18712457, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6118 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6118 < p ∧ p + 2 < T (6118 + 1) :=
  ⟨18718121, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6119 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6119 < p ∧ p + 2 < T (6119 + 1) :=
  ⟨18724241, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6120 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6120 < p ∧ p + 2 < T (6120 + 1) :=
  ⟨18730289, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6121 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6121 < p ∧ p + 2 < T (6121 + 1) :=
  ⟨18736427, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6122 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6122 < p ∧ p + 2 < T (6122 + 1) :=
  ⟨18742541, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6123 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6123 < p ∧ p + 2 < T (6123 + 1) :=
  ⟨18749231, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6124 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6124 < p ∧ p + 2 < T (6124 + 1) :=
  ⟨18754829, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6125 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6125 < p ∧ p + 2 < T (6125 + 1) :=
  ⟨18761087, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6126 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6126 < p ∧ p + 2 < T (6126 + 1) :=
  ⟨18767069, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6127 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6127 < p ∧ p + 2 < T (6127 + 1) :=
  ⟨18773141, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6128 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6128 < p ∧ p + 2 < T (6128 + 1) :=
  ⟨18779531, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6129 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6129 < p ∧ p + 2 < T (6129 + 1) :=
  ⟨18785579, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6130 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6130 < p ∧ p + 2 < T (6130 + 1) :=
  ⟨18791657, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6131 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6131 < p ∧ p + 2 < T (6131 + 1) :=
  ⟨18797927, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6132 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6132 < p ∧ p + 2 < T (6132 + 1) :=
  ⟨18803927, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6133 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6133 < p ∧ p + 2 < T (6133 + 1) :=
  ⟨18809969, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6134 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6134 < p ∧ p + 2 < T (6134 + 1) :=
  ⟨18816179, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6135 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6135 < p ∧ p + 2 < T (6135 + 1) :=
  ⟨18822569, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6136 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6136 < p ∧ p + 2 < T (6136 + 1) :=
  ⟨18828461, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6137 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6137 < p ∧ p + 2 < T (6137 + 1) :=
  ⟨18834551, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6138 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6138 < p ∧ p + 2 < T (6138 + 1) :=
  ⟨18840791, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6139 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6139 < p ∧ p + 2 < T (6139 + 1) :=
  ⟨18846767, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6140 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6140 < p ∧ p + 2 < T (6140 + 1) :=
  ⟨18853421, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6141 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6141 < p ∧ p + 2 < T (6141 + 1) :=
  ⟨18859121, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6142 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6142 < p ∧ p + 2 < T (6142 + 1) :=
  ⟨18865181, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6143 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6143 < p ∧ p + 2 < T (6143 + 1) :=
  ⟨18871607, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6144 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6144 < p ∧ p + 2 < T (6144 + 1) :=
  ⟨18877721, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6145 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6145 < p ∧ p + 2 < T (6145 + 1) :=
  ⟨18883721, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6146 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6146 < p ∧ p + 2 < T (6146 + 1) :=
  ⟨18889919, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_6147 : ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T 6147 < p ∧ p + 2 < T (6147 + 1) :=
  ⟨18896261, by norm_num, by norm_num, by norm_num [T], by norm_num [T]⟩
private theorem exists_block_6068_6087 (n : ℕ) (hlo : 6068 ≤ n) (hhi : n ≤ 6087) :
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1) := by
  interval_cases n
  · exact exists_6068
  · exact exists_6069
  · exact exists_6070
  · exact exists_6071
  · exact exists_6072
  · exact exists_6073
  · exact exists_6074
  · exact exists_6075
  · exact exists_6076
  · exact exists_6077
  · exact exists_6078
  · exact exists_6079
  · exact exists_6080
  · exact exists_6081
  · exact exists_6082
  · exact exists_6083
  · exact exists_6084
  · exact exists_6085
  · exact exists_6086
  · exact exists_6087
private theorem exists_block_6088_6107 (n : ℕ) (hlo : 6088 ≤ n) (hhi : n ≤ 6107) :
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1) := by
  interval_cases n
  · exact exists_6088
  · exact exists_6089
  · exact exists_6090
  · exact exists_6091
  · exact exists_6092
  · exact exists_6093
  · exact exists_6094
  · exact exists_6095
  · exact exists_6096
  · exact exists_6097
  · exact exists_6098
  · exact exists_6099
  · exact exists_6100
  · exact exists_6101
  · exact exists_6102
  · exact exists_6103
  · exact exists_6104
  · exact exists_6105
  · exact exists_6106
  · exact exists_6107
private theorem exists_block_6108_6127 (n : ℕ) (hlo : 6108 ≤ n) (hhi : n ≤ 6127) :
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1) := by
  interval_cases n
  · exact exists_6108
  · exact exists_6109
  · exact exists_6110
  · exact exists_6111
  · exact exists_6112
  · exact exists_6113
  · exact exists_6114
  · exact exists_6115
  · exact exists_6116
  · exact exists_6117
  · exact exists_6118
  · exact exists_6119
  · exact exists_6120
  · exact exists_6121
  · exact exists_6122
  · exact exists_6123
  · exact exists_6124
  · exact exists_6125
  · exact exists_6126
  · exact exists_6127
private theorem exists_block_6128_6147 (n : ℕ) (hlo : 6128 ≤ n) (hhi : n ≤ 6147) :
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1) := by
  interval_cases n
  · exact exists_6128
  · exact exists_6129
  · exact exists_6130
  · exact exists_6131
  · exact exists_6132
  · exact exists_6133
  · exact exists_6134
  · exact exists_6135
  · exact exists_6136
  · exact exists_6137
  · exact exists_6138
  · exact exists_6139
  · exact exists_6140
  · exact exists_6141
  · exact exists_6142
  · exact exists_6143
  · exact exists_6144
  · exact exists_6145
  · exact exists_6146
  · exact exists_6147

private theorem exists_of_range (n : ℕ) (hn : 6067 < n) (hN : n ≤ 6147) :
    ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1) := by
  rcases Nat.lt_or_ge n 6088 with h6088 | h6088
  · exact exists_block_6068_6087 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h6088)
  rcases Nat.lt_or_ge n 6108 with h6108 | h6108
  · exact exists_block_6088_6107 n h6088 (Nat.lt_succ_iff.mp h6108)
  rcases Nat.lt_or_ge n 6128 with h6128 | h6128
  · exact exists_block_6108_6127 n h6108 (Nat.lt_succ_iff.mp h6128)
  exact exists_block_6128_6147 n h6128 hN

def H1 : Prop :=
  ∀ n : ℕ, 6067 < n → n ≤ 6147 → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 6148 ≤ n → ∃ p : ℕ, p.Prime ∧ (p + 2).Prime ∧ T n < p ∧ p + 2 < T (n + 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_mo_369969_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 6147 n with h | h
  · exact h2 n h
  · exact h1 n (by omega) h

end OMA.R_mo_369969_R1_H2_R1
