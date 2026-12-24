import OMAStatements.S_mo_95582

/-!
Source: https://mathoverflow.net/questions/95582
Credit: @Kay0k1

Frobenius obstruction for equivariant trilinear operations on pure eigenvectors with mismatched output weight. No geometric purity or formality theorem.
-/

open OMA.S_mo_95582

theorem OMA.solution : type_of% @OMA.S_mo_95582.main := by
  intro K V _ _ _ F m x y z a b c d hx hy hz he ho hn
  rw [ho, hx, hy, hz] at he
  simp only [map_smul, LinearMap.smul_apply, smul_smul] at he
  exact (smul_eq_zero.mp (show (d - a * (b * c)) • m x y z = 0 by
    rw [sub_smul, he, show c * (b * a) = a * (b * c) by ring, sub_self])).resolve_left (sub_ne_zero.mpr hn)
