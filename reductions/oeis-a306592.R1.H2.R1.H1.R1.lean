import OMAReductions.R_oeis_a306592_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 1068 < n ≤ 1300 of H1 of oeis-a306592.R1.H2.R1; cases excluded by parity are discharged by contradiction.
  The leftover is the same statement for n > 1300.
-/

namespace OMA.R_oeis_a306592_R1_H2_R1_H1_R1

private theorem exists_1069 (hp1 : 1069 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1069 :=
  by exact absurd hp1 (by decide)
private theorem exists_1070 (hp1 : 1070 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1070 :=
  by exact ⟨0, 5, 15, 5, 7, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1071 (hp1 : 1071 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1071 :=
  by exact absurd hp1 (by decide)
private theorem exists_1072 (hp1 : 1072 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1072 :=
  by exact ⟨1, 2, 7, 7, 12, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1073 (hp1 : 1073 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1073 :=
  by exact absurd hp1 (by decide)
private theorem exists_1074 (hp1 : 1074 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1074 :=
  by exact ⟨1, 7, 5, 15, 0, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
private theorem exists_1075 (hp1 : 1075 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1075 :=
  by exact absurd hp1 (by decide)
private theorem exists_1076 (hp1 : 1076 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1076 :=
  by exact ⟨0, 22, 1, 5, 1, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1077 (hp1 : 1077 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1077 :=
  by exact absurd hp1 (by decide)
private theorem exists_1078 (hp1 : 1078 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1078 :=
  by exact ⟨0, 5, 1, 15, 5, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1079 (hp1 : 1079 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1079 :=
  by exact absurd hp1 (by decide)
private theorem exists_1080 (hp1 : 1080 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1080 :=
  by exact ⟨0, 22, 2, 5, 0, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, by decide⟩
private theorem exists_1081 (hp1 : 1081 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1081 :=
  by exact absurd hp1 (by decide)
private theorem exists_1082 (hp1 : 1082 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1082 :=
  by exact ⟨2, 5, 1, 15, 5, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1083 (hp1 : 1083 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1083 :=
  by exact absurd hp1 (by decide)
private theorem exists_1084 (hp1 : 1084 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1084 :=
  by exact ⟨1, 12, 5, 0, 12, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1085 (hp1 : 1085 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1085 :=
  by exact absurd hp1 (by decide)
private theorem exists_1086 (hp1 : 1086 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1086 :=
  by exact ⟨1, 22, 2, 5, 1, ⟨5, by decide⟩, ⟨23, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1087 (hp1 : 1087 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1087 :=
  by exact absurd hp1 (by decide)
private theorem exists_1088 (hp1 : 1088 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1088 :=
  by exact ⟨0, 12, 15, 0, 5, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1089 (hp1 : 1089 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1089 :=
  by exact absurd hp1 (by decide)
private theorem exists_1090 (hp1 : 1090 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1090 :=
  by exact ⟨1, 7, 5, 7, 12, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1091 (hp1 : 1091 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1091 :=
  by exact absurd hp1 (by decide)
private theorem exists_1092 (hp1 : 1092 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1092 :=
  by exact ⟨0, 12, 15, 1, 5, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1093 (hp1 : 1093 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1093 :=
  by exact absurd hp1 (by decide)
private theorem exists_1094 (hp1 : 1094 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1094 :=
  by exact ⟨0, 7, 15, 7, 5, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1095 (hp1 : 1095 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1095 :=
  by exact absurd hp1 (by decide)
private theorem exists_1096 (hp1 : 1096 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1096 :=
  by exact ⟨0, 22, 1, 0, 5, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1097 (hp1 : 1097 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1097 :=
  by exact absurd hp1 (by decide)
private theorem exists_1098 (hp1 : 1098 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1098 :=
  by exact ⟨0, 15, 12, 7, 2, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, by decide⟩
private theorem exists_1099 (hp1 : 1099 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1099 :=
  by exact absurd hp1 (by decide)
private theorem exists_1100 (hp1 : 1100 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1100 :=
  by exact ⟨0, 0, 5, 15, 5, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1101 (hp1 : 1101 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1101 :=
  by exact absurd hp1 (by decide)
private theorem exists_1102 (hp1 : 1102 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1102 :=
  by exact ⟨0, 1, 5, 15, 5, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1103 (hp1 : 1103 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1103 :=
  by exact absurd hp1 (by decide)
private theorem exists_1104 (hp1 : 1104 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1104 :=
  by exact ⟨0, 12, 15, 2, 5, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1105 (hp1 : 1105 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1105 :=
  by exact absurd hp1 (by decide)
private theorem exists_1106 (hp1 : 1106 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1106 :=
  by exact ⟨0, 7, 12, 12, 0, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, by decide⟩
private theorem exists_1107 (hp1 : 1107 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1107 :=
  by exact absurd hp1 (by decide)
private theorem exists_1108 (hp1 : 1108 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1108 :=
  by exact ⟨0, 2, 5, 15, 5, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1109 (hp1 : 1109 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1109 :=
  by exact absurd hp1 (by decide)
private theorem exists_1110 (hp1 : 1110 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1110 :=
  by exact ⟨1, 12, 0, 12, 7, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1111 (hp1 : 1111 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1111 :=
  by exact absurd hp1 (by decide)
private theorem exists_1112 (hp1 : 1112 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1112 :=
  by exact ⟨0, 12, 1, 12, 7, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1113 (hp1 : 1113 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1113 :=
  by exact absurd hp1 (by decide)
private theorem exists_1114 (hp1 : 1114 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1114 :=
  by exact ⟨1, 5, 7, 7, 12, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1115 (hp1 : 1115 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1115 :=
  by exact absurd hp1 (by decide)
private theorem exists_1116 (hp1 : 1116 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1116 :=
  by exact ⟨0, 0, 15, 7, 7, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1117 (hp1 : 1117 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1117 :=
  by exact absurd hp1 (by decide)
private theorem exists_1118 (hp1 : 1118 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1118 :=
  by exact ⟨0, 1, 15, 7, 7, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1119 (hp1 : 1119 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1119 :=
  by exact absurd hp1 (by decide)
private theorem exists_1120 (hp1 : 1120 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1120 :=
  by exact ⟨0, 12, 2, 5, 12, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1121 (hp1 : 1121 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1121 :=
  by exact absurd hp1 (by decide)
private theorem exists_1122 (hp1 : 1122 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1122 :=
  by exact ⟨1, 12, 2, 12, 7, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1123 (hp1 : 1123 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1123 :=
  by exact absurd hp1 (by decide)
private theorem exists_1124 (hp1 : 1124 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1124 :=
  by exact ⟨0, 2, 15, 7, 7, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1125 (hp1 : 1125 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1125 :=
  by exact absurd hp1 (by decide)
private theorem exists_1126 (hp1 : 1126 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1126 :=
  by exact ⟨0, 7, 1, 15, 5, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1127 (hp1 : 1127 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1127 :=
  by exact absurd hp1 (by decide)
private theorem exists_1128 (hp1 : 1128 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1128 :=
  by exact ⟨0, 0, 1, 0, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1129 (hp1 : 1129 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1129 :=
  by exact absurd hp1 (by decide)
private theorem exists_1130 (hp1 : 1130 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1130 :=
  by exact ⟨0, 1, 1, 0, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1131 (hp1 : 1131 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1131 :=
  by exact absurd hp1 (by decide)
private theorem exists_1132 (hp1 : 1132 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1132 :=
  by exact ⟨0, 0, 1, 1, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1133 (hp1 : 1133 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1133 :=
  by exact absurd hp1 (by decide)
private theorem exists_1134 (hp1 : 1134 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1134 :=
  by exact ⟨0, 1, 1, 1, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1135 (hp1 : 1135 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1135 :=
  by exact absurd hp1 (by decide)
private theorem exists_1136 (hp1 : 1136 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1136 :=
  by exact ⟨0, 2, 1, 0, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1137 (hp1 : 1137 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1137 :=
  by exact absurd hp1 (by decide)
private theorem exists_1138 (hp1 : 1138 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1138 :=
  by exact ⟨1, 0, 2, 0, 15, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1139 (hp1 : 1139 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1139 :=
  by exact absurd hp1 (by decide)
private theorem exists_1140 (hp1 : 1140 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1140 :=
  by exact ⟨0, 2, 1, 1, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1141 (hp1 : 1141 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1141 :=
  by exact absurd hp1 (by decide)
private theorem exists_1142 (hp1 : 1142 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1142 :=
  by exact ⟨1, 0, 0, 2, 15, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1143 (hp1 : 1143 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1143 :=
  by exact absurd hp1 (by decide)
private theorem exists_1144 (hp1 : 1144 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1144 :=
  by exact ⟨0, 0, 1, 2, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1145 (hp1 : 1145 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1145 :=
  by exact absurd hp1 (by decide)
private theorem exists_1146 (hp1 : 1146 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1146 :=
  by exact ⟨0, 1, 1, 2, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1147 (hp1 : 1147 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1147 :=
  by exact absurd hp1 (by decide)
private theorem exists_1148 (hp1 : 1148 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1148 :=
  by exact ⟨0, 0, 1, 15, 7, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1149 (hp1 : 1149 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1149 :=
  by exact absurd hp1 (by decide)
private theorem exists_1150 (hp1 : 1150 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1150 :=
  by exact ⟨0, 1, 1, 15, 7, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1151 (hp1 : 1151 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1151 :=
  by exact absurd hp1 (by decide)
private theorem exists_1152 (hp1 : 1152 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1152 :=
  by exact ⟨0, 0, 12, 0, 12, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1153 (hp1 : 1153 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1153 :=
  by exact absurd hp1 (by decide)
private theorem exists_1154 (hp1 : 1154 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1154 :=
  by exact ⟨0, 1, 12, 0, 12, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1155 (hp1 : 1155 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1155 :=
  by exact absurd hp1 (by decide)
private theorem exists_1156 (hp1 : 1156 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1156 :=
  by exact ⟨0, 0, 12, 1, 12, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1157 (hp1 : 1157 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1157 :=
  by exact absurd hp1 (by decide)
private theorem exists_1158 (hp1 : 1158 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1158 :=
  by exact ⟨0, 1, 12, 1, 12, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1159 (hp1 : 1159 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1159 :=
  by exact absurd hp1 (by decide)
private theorem exists_1160 (hp1 : 1160 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1160 :=
  by exact ⟨0, 2, 12, 0, 12, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1161 (hp1 : 1161 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1161 :=
  by exact absurd hp1 (by decide)
private theorem exists_1162 (hp1 : 1162 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1162 :=
  by exact ⟨1, 2, 2, 2, 15, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1163 (hp1 : 1163 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1163 :=
  by exact absurd hp1 (by decide)
private theorem exists_1164 (hp1 : 1164 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1164 :=
  by exact ⟨0, 2, 12, 1, 12, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1165 (hp1 : 1165 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1165 :=
  by exact absurd hp1 (by decide)
private theorem exists_1166 (hp1 : 1166 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1166 :=
  by exact ⟨0, 5, 15, 7, 7, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1167 (hp1 : 1167 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1167 :=
  by exact absurd hp1 (by decide)
private theorem exists_1168 (hp1 : 1168 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1168 :=
  by exact ⟨0, 0, 12, 2, 12, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1169 (hp1 : 1169 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1169 :=
  by exact absurd hp1 (by decide)
private theorem exists_1170 (hp1 : 1170 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1170 :=
  by exact ⟨0, 1, 12, 2, 12, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1171 (hp1 : 1171 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1171 :=
  by exact absurd hp1 (by decide)
private theorem exists_1172 (hp1 : 1172 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1172 :=
  by exact ⟨0, 0, 7, 15, 5, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1173 (hp1 : 1173 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1173 :=
  by exact absurd hp1 (by decide)
private theorem exists_1174 (hp1 : 1174 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1174 :=
  by exact ⟨0, 1, 7, 15, 5, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1175 (hp1 : 1175 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1175 :=
  by exact absurd hp1 (by decide)
private theorem exists_1176 (hp1 : 1176 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1176 :=
  by exact ⟨0, 2, 12, 2, 12, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1177 (hp1 : 1177 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1177 :=
  by exact absurd hp1 (by decide)
private theorem exists_1178 (hp1 : 1178 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1178 :=
  by exact ⟨0, 5, 1, 0, 15, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1179 (hp1 : 1179 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1179 :=
  by exact absurd hp1 (by decide)
private theorem exists_1180 (hp1 : 1180 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1180 :=
  by exact ⟨0, 2, 7, 15, 5, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1181 (hp1 : 1181 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1181 :=
  by exact absurd hp1 (by decide)
private theorem exists_1182 (hp1 : 1182 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1182 :=
  by exact ⟨0, 5, 1, 1, 15, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1183 (hp1 : 1183 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1183 :=
  by exact absurd hp1 (by decide)
private theorem exists_1184 (hp1 : 1184 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1184 :=
  by exact ⟨0, 12, 5, 12, 7, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1185 (hp1 : 1185 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1185 :=
  by exact absurd hp1 (by decide)
private theorem exists_1186 (hp1 : 1186 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1186 :=
  by exact ⟨0, 15, 0, 2, 12, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1187 (hp1 : 1187 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1187 :=
  by exact absurd hp1 (by decide)
private theorem exists_1188 (hp1 : 1188 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1188 :=
  by exact ⟨0, 12, 0, 15, 0, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨1, by decide⟩, by decide⟩
private theorem exists_1189 (hp1 : 1189 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1189 :=
  by exact absurd hp1 (by decide)
private theorem exists_1190 (hp1 : 1190 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1190 :=
  by exact ⟨1, 15, 1, 2, 12, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1191 (hp1 : 1191 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1191 :=
  by exact absurd hp1 (by decide)
private theorem exists_1192 (hp1 : 1192 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1192 :=
  by exact ⟨1, 5, 0, 2, 15, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1193 (hp1 : 1193 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1193 :=
  by exact absurd hp1 (by decide)
private theorem exists_1194 (hp1 : 1194 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1194 :=
  by exact ⟨0, 5, 1, 2, 15, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1195 (hp1 : 1195 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1195 :=
  by exact absurd hp1 (by decide)
private theorem exists_1196 (hp1 : 1196 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1196 :=
  by exact ⟨0, 12, 1, 15, 1, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1197 (hp1 : 1197 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1197 :=
  by exact absurd hp1 (by decide)
private theorem exists_1198 (hp1 : 1198 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1198 :=
  by exact ⟨0, 5, 1, 15, 7, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1199 (hp1 : 1199 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1199 :=
  by exact absurd hp1 (by decide)
private theorem exists_1200 (hp1 : 1200 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1200 :=
  by exact ⟨0, 0, 5, 0, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1201 (hp1 : 1201 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1201 :=
  by exact absurd hp1 (by decide)
private theorem exists_1202 (hp1 : 1202 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1202 :=
  by exact ⟨0, 1, 5, 0, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1203 (hp1 : 1203 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1203 :=
  by exact absurd hp1 (by decide)
private theorem exists_1204 (hp1 : 1204 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1204 :=
  by exact ⟨0, 0, 5, 1, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1205 (hp1 : 1205 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1205 :=
  by exact absurd hp1 (by decide)
private theorem exists_1206 (hp1 : 1206 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1206 :=
  by exact ⟨0, 1, 5, 1, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1207 (hp1 : 1207 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1207 :=
  by exact absurd hp1 (by decide)
private theorem exists_1208 (hp1 : 1208 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1208 :=
  by exact ⟨0, 2, 5, 0, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1209 (hp1 : 1209 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1209 :=
  by exact absurd hp1 (by decide)
private theorem exists_1210 (hp1 : 1210 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1210 :=
  by exact ⟨2, 1, 5, 1, 15, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1211 (hp1 : 1211 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1211 :=
  by exact absurd hp1 (by decide)
private theorem exists_1212 (hp1 : 1212 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1212 :=
  by exact ⟨0, 2, 5, 1, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1213 (hp1 : 1213 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1213 :=
  by exact absurd hp1 (by decide)
private theorem exists_1214 (hp1 : 1214 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1214 :=
  by exact ⟨0, 7, 15, 7, 7, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1215 (hp1 : 1215 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1215 :=
  by exact absurd hp1 (by decide)
private theorem exists_1216 (hp1 : 1216 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1216 :=
  by exact ⟨0, 0, 5, 2, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1217 (hp1 : 1217 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1217 :=
  by exact absurd hp1 (by decide)
private theorem exists_1218 (hp1 : 1218 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1218 :=
  by exact ⟨0, 1, 5, 2, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1219 (hp1 : 1219 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1219 :=
  by exact absurd hp1 (by decide)
private theorem exists_1220 (hp1 : 1220 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1220 :=
  by exact ⟨0, 0, 5, 15, 7, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1221 (hp1 : 1221 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1221 :=
  by exact absurd hp1 (by decide)
private theorem exists_1222 (hp1 : 1222 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1222 :=
  by exact ⟨0, 1, 5, 15, 7, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1223 (hp1 : 1223 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1223 :=
  by exact absurd hp1 (by decide)
private theorem exists_1224 (hp1 : 1224 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1224 :=
  by exact ⟨0, 2, 5, 2, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1225 (hp1 : 1225 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1225 :=
  by exact absurd hp1 (by decide)
private theorem exists_1226 (hp1 : 1226 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1226 :=
  by exact ⟨0, 7, 1, 0, 15, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1227 (hp1 : 1227 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1227 :=
  by exact absurd hp1 (by decide)
private theorem exists_1228 (hp1 : 1228 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1228 :=
  by exact ⟨0, 0, 1, 5, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1229 (hp1 : 1229 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1229 :=
  by exact absurd hp1 (by decide)
private theorem exists_1230 (hp1 : 1230 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1230 :=
  by exact ⟨0, 1, 1, 5, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1231 (hp1 : 1231 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1231 :=
  by exact absurd hp1 (by decide)
private theorem exists_1232 (hp1 : 1232 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1232 :=
  by exact ⟨0, 22, 1, 2, 7, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1233 (hp1 : 1233 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1233 :=
  by exact absurd hp1 (by decide)
private theorem exists_1234 (hp1 : 1234 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1234 :=
  by exact ⟨1, 2, 0, 5, 15, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1235 (hp1 : 1235 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1235 :=
  by exact absurd hp1 (by decide)
private theorem exists_1236 (hp1 : 1236 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1236 :=
  by exact ⟨0, 2, 1, 5, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨5, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1237 (hp1 : 1237 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1237 :=
  by exact absurd hp1 (by decide)
private theorem exists_1238 (hp1 : 1238 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1238 :=
  by exact ⟨1, 0, 2, 5, 15, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1239 (hp1 : 1239 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1239 :=
  by exact absurd hp1 (by decide)
private theorem exists_1240 (hp1 : 1240 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1240 :=
  by exact ⟨0, 22, 7, 0, 5, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, by decide⟩
private theorem exists_1241 (hp1 : 1241 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1241 :=
  by exact absurd hp1 (by decide)
private theorem exists_1242 (hp1 : 1242 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1242 :=
  by exact ⟨0, 7, 1, 2, 15, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1243 (hp1 : 1243 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1243 :=
  by exact absurd hp1 (by decide)
private theorem exists_1244 (hp1 : 1244 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1244 :=
  by exact ⟨0, 22, 5, 7, 1, ⟨1, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1245 (hp1 : 1245 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1245 :=
  by exact absurd hp1 (by decide)
private theorem exists_1246 (hp1 : 1246 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1246 :=
  by exact ⟨0, 7, 1, 15, 7, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1247 (hp1 : 1247 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1247 :=
  by exact absurd hp1 (by decide)
private theorem exists_1248 (hp1 : 1248 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1248 :=
  by exact ⟨2, 22, 5, 7, 1, ⟨7, by decide⟩, ⟨23, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1249 (hp1 : 1249 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1249 :=
  by exact absurd hp1 (by decide)
private theorem exists_1250 (hp1 : 1250 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1250 :=
  by exact ⟨0, 5, 5, 0, 15, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1251 (hp1 : 1251 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1251 :=
  by exact absurd hp1 (by decide)
private theorem exists_1252 (hp1 : 1252 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1252 :=
  by exact ⟨0, 0, 12, 5, 12, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1253 (hp1 : 1253 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1253 :=
  by exact absurd hp1 (by decide)
private theorem exists_1254 (hp1 : 1254 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1254 :=
  by exact ⟨0, 1, 12, 5, 12, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1255 (hp1 : 1255 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1255 :=
  by exact absurd hp1 (by decide)
private theorem exists_1256 (hp1 : 1256 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1256 :=
  by exact ⟨0, 0, 15, 12, 1, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1257 (hp1 : 1257 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1257 :=
  by exact absurd hp1 (by decide)
private theorem exists_1258 (hp1 : 1258 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1258 :=
  by exact ⟨0, 1, 15, 12, 1, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1259 (hp1 : 1259 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1259 :=
  by exact absurd hp1 (by decide)
private theorem exists_1260 (hp1 : 1260 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1260 :=
  by exact ⟨0, 2, 12, 5, 12, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1261 (hp1 : 1261 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1261 :=
  by exact absurd hp1 (by decide)
private theorem exists_1262 (hp1 : 1262 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1262 :=
  by exact ⟨1, 2, 12, 12, 7, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1263 (hp1 : 1263 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1263 :=
  by exact absurd hp1 (by decide)
private theorem exists_1264 (hp1 : 1264 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1264 :=
  by exact ⟨0, 2, 15, 12, 1, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, ⟨17, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1265 (hp1 : 1265 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1265 :=
  by exact absurd hp1 (by decide)
private theorem exists_1266 (hp1 : 1266 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1266 :=
  by exact ⟨0, 5, 5, 2, 15, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1267 (hp1 : 1267 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1267 :=
  by exact absurd hp1 (by decide)
private theorem exists_1268 (hp1 : 1268 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1268 :=
  by exact ⟨0, 12, 5, 15, 1, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨5, by decide⟩, by decide⟩
private theorem exists_1269 (hp1 : 1269 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1269 :=
  by exact absurd hp1 (by decide)
private theorem exists_1270 (hp1 : 1270 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1270 :=
  by exact ⟨0, 5, 5, 15, 7, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1271 (hp1 : 1271 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1271 :=
  by exact absurd hp1 (by decide)
private theorem exists_1272 (hp1 : 1272 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1272 :=
  by exact ⟨0, 0, 7, 0, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1273 (hp1 : 1273 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1273 :=
  by exact absurd hp1 (by decide)
private theorem exists_1274 (hp1 : 1274 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1274 :=
  by exact ⟨0, 1, 7, 0, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1275 (hp1 : 1275 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1275 :=
  by exact absurd hp1 (by decide)
private theorem exists_1276 (hp1 : 1276 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1276 :=
  by exact ⟨0, 0, 7, 1, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1277 (hp1 : 1277 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1277 :=
  by exact absurd hp1 (by decide)
private theorem exists_1278 (hp1 : 1278 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1278 :=
  by exact ⟨0, 1, 7, 1, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1279 (hp1 : 1279 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1279 :=
  by exact absurd hp1 (by decide)
private theorem exists_1280 (hp1 : 1280 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1280 :=
  by exact ⟨0, 2, 7, 0, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨1, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1281 (hp1 : 1281 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1281 :=
  by exact absurd hp1 (by decide)
private theorem exists_1282 (hp1 : 1282 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1282 :=
  by exact ⟨0, 15, 2, 5, 12, ⟨1, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1283 (hp1 : 1283 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1283 :=
  by exact absurd hp1 (by decide)
private theorem exists_1284 (hp1 : 1284 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1284 :=
  by exact ⟨0, 2, 7, 1, 15, ⟨1, by decide⟩, ⟨7, by decide⟩, ⟨13, by decide⟩, ⟨5, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1285 (hp1 : 1285 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1285 :=
  by exact absurd hp1 (by decide)
private theorem exists_1286 (hp1 : 1286 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1286 :=
  by exact ⟨2, 15, 2, 5, 12, ⟨7, by decide⟩, ⟨19, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1287 (hp1 : 1287 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1287 :=
  by exact absurd hp1 (by decide)
private theorem exists_1288 (hp1 : 1288 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1288 :=
  by exact ⟨0, 0, 7, 2, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1289 (hp1 : 1289 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1289 :=
  by exact absurd hp1 (by decide)
private theorem exists_1290 (hp1 : 1290 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1290 :=
  by exact ⟨0, 1, 7, 2, 15, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨7, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_1291 (hp1 : 1291 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1291 :=
  by exact absurd hp1 (by decide)
private theorem exists_1292 (hp1 : 1292 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1292 :=
  by exact ⟨0, 0, 7, 15, 7, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1293 (hp1 : 1293 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1293 :=
  by exact absurd hp1 (by decide)
private theorem exists_1294 (hp1 : 1294 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1294 :=
  by exact ⟨0, 1, 7, 15, 7, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨13, by decide⟩, ⟨19, by decide⟩, ⟨13, by decide⟩, by decide⟩
private theorem exists_1295 (hp1 : 1295 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1295 :=
  by exact absurd hp1 (by decide)
private theorem exists_1296 (hp1 : 1296 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1296 :=
  by exact ⟨0, 0, 0, 12, 12, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1297 (hp1 : 1297 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1297 :=
  by exact absurd hp1 (by decide)
private theorem exists_1298 (hp1 : 1298 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1298 :=
  by exact ⟨0, 1, 0, 12, 12, ⟨1, by decide⟩, ⟨5, by decide⟩, ⟨1, by decide⟩, ⟨17, by decide⟩, ⟨17, by decide⟩, by decide⟩
private theorem exists_1299 (hp1 : 1299 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1299 :=
  by exact absurd hp1 (by decide)
private theorem exists_1300 (hp1 : 1300 % 2 = 0) : ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=1300 :=
  by exact ⟨0, 0, 5, 5, 15, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨11, by decide⟩, ⟨11, by decide⟩, ⟨19, by decide⟩, by decide⟩
private theorem exists_block_1069_1088 (n : ℕ) (hlo : 1069 ≤ n) (hhi : n ≤ 1088) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1069 hp1
  · exact exists_1070 hp1
  · exact exists_1071 hp1
  · exact exists_1072 hp1
  · exact exists_1073 hp1
  · exact exists_1074 hp1
  · exact exists_1075 hp1
  · exact exists_1076 hp1
  · exact exists_1077 hp1
  · exact exists_1078 hp1
  · exact exists_1079 hp1
  · exact exists_1080 hp1
  · exact exists_1081 hp1
  · exact exists_1082 hp1
  · exact exists_1083 hp1
  · exact exists_1084 hp1
  · exact exists_1085 hp1
  · exact exists_1086 hp1
  · exact exists_1087 hp1
  · exact exists_1088 hp1
private theorem exists_block_1089_1108 (n : ℕ) (hlo : 1089 ≤ n) (hhi : n ≤ 1108) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1089 hp1
  · exact exists_1090 hp1
  · exact exists_1091 hp1
  · exact exists_1092 hp1
  · exact exists_1093 hp1
  · exact exists_1094 hp1
  · exact exists_1095 hp1
  · exact exists_1096 hp1
  · exact exists_1097 hp1
  · exact exists_1098 hp1
  · exact exists_1099 hp1
  · exact exists_1100 hp1
  · exact exists_1101 hp1
  · exact exists_1102 hp1
  · exact exists_1103 hp1
  · exact exists_1104 hp1
  · exact exists_1105 hp1
  · exact exists_1106 hp1
  · exact exists_1107 hp1
  · exact exists_1108 hp1
private theorem exists_block_1109_1128 (n : ℕ) (hlo : 1109 ≤ n) (hhi : n ≤ 1128) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1109 hp1
  · exact exists_1110 hp1
  · exact exists_1111 hp1
  · exact exists_1112 hp1
  · exact exists_1113 hp1
  · exact exists_1114 hp1
  · exact exists_1115 hp1
  · exact exists_1116 hp1
  · exact exists_1117 hp1
  · exact exists_1118 hp1
  · exact exists_1119 hp1
  · exact exists_1120 hp1
  · exact exists_1121 hp1
  · exact exists_1122 hp1
  · exact exists_1123 hp1
  · exact exists_1124 hp1
  · exact exists_1125 hp1
  · exact exists_1126 hp1
  · exact exists_1127 hp1
  · exact exists_1128 hp1
private theorem exists_block_1129_1148 (n : ℕ) (hlo : 1129 ≤ n) (hhi : n ≤ 1148) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1129 hp1
  · exact exists_1130 hp1
  · exact exists_1131 hp1
  · exact exists_1132 hp1
  · exact exists_1133 hp1
  · exact exists_1134 hp1
  · exact exists_1135 hp1
  · exact exists_1136 hp1
  · exact exists_1137 hp1
  · exact exists_1138 hp1
  · exact exists_1139 hp1
  · exact exists_1140 hp1
  · exact exists_1141 hp1
  · exact exists_1142 hp1
  · exact exists_1143 hp1
  · exact exists_1144 hp1
  · exact exists_1145 hp1
  · exact exists_1146 hp1
  · exact exists_1147 hp1
  · exact exists_1148 hp1
private theorem exists_block_1149_1168 (n : ℕ) (hlo : 1149 ≤ n) (hhi : n ≤ 1168) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1149 hp1
  · exact exists_1150 hp1
  · exact exists_1151 hp1
  · exact exists_1152 hp1
  · exact exists_1153 hp1
  · exact exists_1154 hp1
  · exact exists_1155 hp1
  · exact exists_1156 hp1
  · exact exists_1157 hp1
  · exact exists_1158 hp1
  · exact exists_1159 hp1
  · exact exists_1160 hp1
  · exact exists_1161 hp1
  · exact exists_1162 hp1
  · exact exists_1163 hp1
  · exact exists_1164 hp1
  · exact exists_1165 hp1
  · exact exists_1166 hp1
  · exact exists_1167 hp1
  · exact exists_1168 hp1
private theorem exists_block_1169_1188 (n : ℕ) (hlo : 1169 ≤ n) (hhi : n ≤ 1188) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1169 hp1
  · exact exists_1170 hp1
  · exact exists_1171 hp1
  · exact exists_1172 hp1
  · exact exists_1173 hp1
  · exact exists_1174 hp1
  · exact exists_1175 hp1
  · exact exists_1176 hp1
  · exact exists_1177 hp1
  · exact exists_1178 hp1
  · exact exists_1179 hp1
  · exact exists_1180 hp1
  · exact exists_1181 hp1
  · exact exists_1182 hp1
  · exact exists_1183 hp1
  · exact exists_1184 hp1
  · exact exists_1185 hp1
  · exact exists_1186 hp1
  · exact exists_1187 hp1
  · exact exists_1188 hp1
private theorem exists_block_1189_1208 (n : ℕ) (hlo : 1189 ≤ n) (hhi : n ≤ 1208) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1189 hp1
  · exact exists_1190 hp1
  · exact exists_1191 hp1
  · exact exists_1192 hp1
  · exact exists_1193 hp1
  · exact exists_1194 hp1
  · exact exists_1195 hp1
  · exact exists_1196 hp1
  · exact exists_1197 hp1
  · exact exists_1198 hp1
  · exact exists_1199 hp1
  · exact exists_1200 hp1
  · exact exists_1201 hp1
  · exact exists_1202 hp1
  · exact exists_1203 hp1
  · exact exists_1204 hp1
  · exact exists_1205 hp1
  · exact exists_1206 hp1
  · exact exists_1207 hp1
  · exact exists_1208 hp1
private theorem exists_block_1209_1228 (n : ℕ) (hlo : 1209 ≤ n) (hhi : n ≤ 1228) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1209 hp1
  · exact exists_1210 hp1
  · exact exists_1211 hp1
  · exact exists_1212 hp1
  · exact exists_1213 hp1
  · exact exists_1214 hp1
  · exact exists_1215 hp1
  · exact exists_1216 hp1
  · exact exists_1217 hp1
  · exact exists_1218 hp1
  · exact exists_1219 hp1
  · exact exists_1220 hp1
  · exact exists_1221 hp1
  · exact exists_1222 hp1
  · exact exists_1223 hp1
  · exact exists_1224 hp1
  · exact exists_1225 hp1
  · exact exists_1226 hp1
  · exact exists_1227 hp1
  · exact exists_1228 hp1
private theorem exists_block_1229_1248 (n : ℕ) (hlo : 1229 ≤ n) (hhi : n ≤ 1248) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1229 hp1
  · exact exists_1230 hp1
  · exact exists_1231 hp1
  · exact exists_1232 hp1
  · exact exists_1233 hp1
  · exact exists_1234 hp1
  · exact exists_1235 hp1
  · exact exists_1236 hp1
  · exact exists_1237 hp1
  · exact exists_1238 hp1
  · exact exists_1239 hp1
  · exact exists_1240 hp1
  · exact exists_1241 hp1
  · exact exists_1242 hp1
  · exact exists_1243 hp1
  · exact exists_1244 hp1
  · exact exists_1245 hp1
  · exact exists_1246 hp1
  · exact exists_1247 hp1
  · exact exists_1248 hp1
private theorem exists_block_1249_1268 (n : ℕ) (hlo : 1249 ≤ n) (hhi : n ≤ 1268) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1249 hp1
  · exact exists_1250 hp1
  · exact exists_1251 hp1
  · exact exists_1252 hp1
  · exact exists_1253 hp1
  · exact exists_1254 hp1
  · exact exists_1255 hp1
  · exact exists_1256 hp1
  · exact exists_1257 hp1
  · exact exists_1258 hp1
  · exact exists_1259 hp1
  · exact exists_1260 hp1
  · exact exists_1261 hp1
  · exact exists_1262 hp1
  · exact exists_1263 hp1
  · exact exists_1264 hp1
  · exact exists_1265 hp1
  · exact exists_1266 hp1
  · exact exists_1267 hp1
  · exact exists_1268 hp1
private theorem exists_block_1269_1288 (n : ℕ) (hlo : 1269 ≤ n) (hhi : n ≤ 1288) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1269 hp1
  · exact exists_1270 hp1
  · exact exists_1271 hp1
  · exact exists_1272 hp1
  · exact exists_1273 hp1
  · exact exists_1274 hp1
  · exact exists_1275 hp1
  · exact exists_1276 hp1
  · exact exists_1277 hp1
  · exact exists_1278 hp1
  · exact exists_1279 hp1
  · exact exists_1280 hp1
  · exact exists_1281 hp1
  · exact exists_1282 hp1
  · exact exists_1283 hp1
  · exact exists_1284 hp1
  · exact exists_1285 hp1
  · exact exists_1286 hp1
  · exact exists_1287 hp1
  · exact exists_1288 hp1
private theorem exists_block_1289_1300 (n : ℕ) (hlo : 1289 ≤ n) (hhi : n ≤ 1300) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  interval_cases n
  · exact exists_1289 hp1
  · exact exists_1290 hp1
  · exact exists_1291 hp1
  · exact exists_1292 hp1
  · exact exists_1293 hp1
  · exact exists_1294 hp1
  · exact exists_1295 hp1
  · exact exists_1296 hp1
  · exact exists_1297 hp1
  · exact exists_1298 hp1
  · exact exists_1299 hp1
  · exact exists_1300 hp1

private theorem exists_of_range (n : ℕ) (hn : 1068 < n) (hN : n ≤ 1300) (hp1 : n % 2 = 0) :
    ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n := by
  rcases Nat.lt_or_ge n 1089 with h1089 | h1089
  · exact exists_block_1069_1088 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1089) hp1
  rcases Nat.lt_or_ge n 1109 with h1109 | h1109
  · exact exists_block_1089_1108 n h1089 (Nat.lt_succ_iff.mp h1109) hp1
  rcases Nat.lt_or_ge n 1129 with h1129 | h1129
  · exact exists_block_1109_1128 n h1109 (Nat.lt_succ_iff.mp h1129) hp1
  rcases Nat.lt_or_ge n 1149 with h1149 | h1149
  · exact exists_block_1129_1148 n h1129 (Nat.lt_succ_iff.mp h1149) hp1
  rcases Nat.lt_or_ge n 1169 with h1169 | h1169
  · exact exists_block_1149_1168 n h1149 (Nat.lt_succ_iff.mp h1169) hp1
  rcases Nat.lt_or_ge n 1189 with h1189 | h1189
  · exact exists_block_1169_1188 n h1169 (Nat.lt_succ_iff.mp h1189) hp1
  rcases Nat.lt_or_ge n 1209 with h1209 | h1209
  · exact exists_block_1189_1208 n h1189 (Nat.lt_succ_iff.mp h1209) hp1
  rcases Nat.lt_or_ge n 1229 with h1229 | h1229
  · exact exists_block_1209_1228 n h1209 (Nat.lt_succ_iff.mp h1229) hp1
  rcases Nat.lt_or_ge n 1249 with h1249 | h1249
  · exact exists_block_1229_1248 n h1229 (Nat.lt_succ_iff.mp h1249) hp1
  rcases Nat.lt_or_ge n 1269 with h1269 | h1269
  · exact exists_block_1249_1268 n h1249 (Nat.lt_succ_iff.mp h1269) hp1
  rcases Nat.lt_or_ge n 1289 with h1289 | h1289
  · exact exists_block_1269_1288 n h1269 (Nat.lt_succ_iff.mp h1289) hp1
  exact exists_block_1289_1300 n h1289 hN hp1

def H1 : Prop :=
  ∀ n : ℕ, 1068 < n → n ≤ 1300 → n % 2 = 0 → ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → n % 2 = 0 → ∃ u v x y z : ℕ, IsSquare (24*u+1) ∧ IsSquare (24*v+1) ∧ IsSquare (24*x+1) ∧ IsSquare (24*y+1) ∧ IsSquare (24*z+1) ∧ u^2+2*v^2+3*x^2+4*y^2+5*z^2=n

theorem H1_holds : H1 := by
  intro n hn hN hp1
  exact exists_of_range n hn hN hp1

theorem main : H1 → H2 → OMA.R_oeis_a306592_R1_H2_R1.H1 := by
  intro h1 h2 n hn hp1
  rcases Nat.lt_or_ge 1300 n with h | h
  · exact h2 n h hp1
  · exact h1 n hn h hp1

end OMA.R_oeis_a306592_R1_H2_R1_H1_R1
