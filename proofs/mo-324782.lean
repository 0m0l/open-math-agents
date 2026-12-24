import OMAStatements.S_mo_324782
open OMA.S_mo_324782 KaehlerDifferential SymmetricAlgebra Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_324782.main := fun sym hs ⟨d, hd⟩ => by
  let f := sym.symm
  let i := ι ℚ G
  let : LieRing U := .ofAssociativeRing
  let : LieAlgebra ℚ U := .ofAssociativeAlgebra
  let j : G →ₗ⁅ℚ⁆ U := UniversalEnvelopingAlgebra.ι ℚ
  let D := KaehlerDifferential.D ℚ S
  have E {R} [Ring R] (u v : R) : (u+v)*(u+v)=u*u+v*v+(u*v+v*u) := by noncomm_ring
  have h1 : f 1 = 1 := by simpa [f] using congrArg f (hs 0 0).symm
  have hgen g : f (j g) = i g := by simpa [f, i, j] using congrArg f (hs g 1).symm
  have hgen2 g : f (j g * j g) = i g * i g := by simpa [f, i, j, pow_two] using congrArg f (hs g 2).symm
  have hj x y : f (j x * j y + j y * j x) = i x * i y + i y * i x := by
    have h := hgen2 (x + y)
    simp only [map_add] at h
    rw [E, E, map_add, map_add, hgen2, hgen2] at h
    exact add_left_cancel h
  have hsq b : D (f (b * b)) = D (f b * f b) := by
    have h := hd 1 b b
    have halt : (exteriorPower.ιMulti S 2) ![D (f b), D (f b)] = 0 :=
      AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)
    change d ((1 / 2 : ℚ) • (f 1 • (exteriorPower.ιMulti S 2) ![D (f b), D (f b)])) =
      f (1 * b) • D (f b) - f 1 • D (f (b * b)) + f (b * 1) • D (f b) at h
    simp only [halt, smul_zero, map_zero, h1, one_mul, mul_one, one_smul] at h
    rw [sub_add_eq_add_sub] at h
    rw [Derivation.leibniz, eq_of_sub_eq_zero h.symm]
  have hJ a b : D (f (a * b + b * a)) = D (f a * f b + f b * f a) := by
    have h := hsq (a + b)
    rw [map_add f, E, E, map_add f, map_add f, map_add D, map_add D, map_add D, map_add D, hsq, hsq] at h
    exact add_left_cancel h
  let x : G := Matrix.single 0 0 1
  let y : G := Matrix.single 0 1 1
  let a := j x; let b := j y
  have H1 := hJ (a * a) b
  have H2 := hJ a (a * b + b * a)
  rw [hgen2, hgen] at H1
  rw [hgen, hj] at H2
  have hb : D (i y) = 0 := by
    have hxy : a * b - b * a = b := by
      have h := j.map_lie x y
      rw [show ⁅x, y⁆ = y from by change x * y - y * x = y; simp [x, y]] at h
      exact h.symm
    have he : (a * a * b + b * (a * a)) + (a * a * b + b * (a * a)) -
        (a * (a * b + b * a) + (a * b + b * a) * a) = j y :=
      calc _ = a * (a * b - b * a) - (a * b - b * a) * a := by noncomm_ring
        _ = b := by rw [hxy, hxy]
    rw [← hgen y, ← he, map_sub f, map_add f, map_sub D, map_add D, H1, H2, ← map_add D, ← map_sub D]
    convert map_zero D
    ring
  let φ : S →ₐ[ℚ] Polynomial ℚ := lift ((Matrix.entryLinearMap ℚ ℚ 0 1).smulRight X)
  let : Algebra S (Polynomial ℚ) := φ.toAlgebra
  let : IsScalarTower ℚ S (Polynomial ℚ) := .of_algebraMap_eq fun r => (φ.commutes r).symm
  have hh := congrArg ((derivative' (R := ℚ)).compAlgebraMap S).liftKaehlerDifferential hb
  rw [Derivation.liftKaehlerDifferential_comp_D, map_zero] at hh
  change derivative (φ (i y)) = 0 at hh
  simp [φ, i, y] at hh
