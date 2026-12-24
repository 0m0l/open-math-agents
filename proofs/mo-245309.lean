import OMAStatements.S_mo_245309

open OMA.S_mo_245309 Matrix Polynomial

universe u

private def shear {R : Type*} [CommRing R] (i j : Fin 4) (h : i ≠ j)
    (a : R) : GL (Fin 4) R :=
  SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h a)

private theorem shear_coe {R : Type*} [CommRing R] (i j : Fin 4) (h : i ≠ j)
    (a : R) : (shear i j h a : Matrix (Fin 4) (Fin 4) R) =
    Matrix.transvection i j a := rfl

private theorem shear_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (i j : Fin 4) (h : i ≠ j) (a : R) :
    GeneralLinearGroup.map f (shear i j h a) = shear i j h (f a) := by
  apply GeneralLinearGroup.ext
  intro x y
  change f ((shear i j h a : Matrix (Fin 4) (Fin 4) R) x y) =
    (shear i j h (f a) : Matrix (Fin 4) (Fin 4) S) x y
  rw [shear_coe, shear_coe]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, map_add]
  split_ifs <;> simp

private def path {R : Type*} [CommRing R] (a : R) : GL (Fin 4) R :=
  let w := shear 2 3 (by decide) a * shear 3 2 (by decide) (-a) *
    shear 2 3 (by decide) a
  w * w

private theorem path_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) :
    GeneralLinearGroup.map f (path a) = path (f a) := by
  simp [path, shear_map]

private theorem path_zero {R : Type*} [CommRing R] : path (0 : R) = 1 := by
  apply GeneralLinearGroup.ext
  intro i j
  simp [path, GeneralLinearGroup.coe_mul, shear_coe]

private theorem path_one_apply {R : Type*} [CommRing R] (i j : Fin 4) :
    (path (1 : R) : Matrix (Fin 4) (Fin 4) R) i j =
      if i = j then (if i.val < 2 then 1 else -1) else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [path, GeneralLinearGroup.coe_mul, shear_coe, Matrix.transvection,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.single_apply]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245309.main) := by
  intro h
  let K := ULift ℚ
  obtain ⟨c, hn, he⟩ := h K 3 (by decide)
  let e0 : K[X] →ₐ[K] K := aeval (0 : K)
  let e1 : K[X] →ₐ[K] K := aeval (1 : K)
  let A : GL (Fin 4) K[X] := path X
  obtain ⟨r, hr, hconst⟩ := Polynomial.isUnit_iff.mp (c K[X] A).isUnit
  have H0 := congrArg Units.val (hn K[X] K e0 A)
  have H1 := congrArg Units.val (hn K[X] K e1 A)
  change (c K (GeneralLinearGroup.map e0.toRingHom A) : K) =
    e0 (c K[X] A : K[X]) at H0
  change (c K (GeneralLinearGroup.map e1.toRingHom A) : K) =
    e1 (c K[X] A : K[X]) at H1
  have he0 : GeneralLinearGroup.map e0.toRingHom A = 1 := by
    simp [A, path_map, e0, path_zero]
  have he1 : GeneralLinearGroup.map e1.toRingHom A = path (1 : K) := by
    simp [A, path_map, e1]
  rw [he0, ← hconst] at H0
  rw [he1, ← hconst] at H1
  simp [e0, e1] at H0 H1
  have hh : (c K (path (1 : K)) : K) = (c K 1 : K) := H1.trans H0.symm
  have hf : PreservesStandardFlag (path (1 : K)) := by
    constructor <;> intro i j hi hj
    all_goals
      have hne : i ≠ j := by
        intro eq
        subst j
        omega
      change (path (1 : K) : Matrix (Fin 4) (Fin 4) K) i j = 0
      exact (path_one_apply i j).trans (if_neg hne)
  have hq : quotientBasisMultiplier (n := 3) (by decide) (path (1 : K)) = -1 := by
    change (path (1 : K) : Matrix (Fin 4) (Fin 4) K) 2 2 = -1
    rw [path_one_apply]
    rfl
  have hd : determinantBasisMultiplier (n := 3) (by decide) (path (1 : K)) = 1 := by
    let M : Matrix (Fin 2) (Fin 2) K := fun i j =>
      (path (1 : K) : Matrix (Fin 4) (Fin 4) K)
        (Fin.castLE (by decide : 2 ≤ 4) i)
        (Fin.castLE (by decide : 2 ≤ 4) j)
    change M.det = 1
    refine (Matrix.det_fin_two M).trans ?_
    change (path (1 : K) : Matrix (Fin 4) (Fin 4) K) 0 0 *
      (path (1 : K) : Matrix (Fin 4) (Fin 4) K) 1 1 -
      (path (1 : K) : Matrix (Fin 4) (Fin 4) K) 0 1 *
      (path (1 : K) : Matrix (Fin 4) (Fin 4) K) 1 0 = 1
    simp [path_one_apply]
  have hh' := he K 1 (path (1 : K)) hf
  rw [one_mul, hq, hd, mul_one, neg_one_mul, hh] at hh'
  have hnz := (c K 1).ne_zero
  have hc : (2 : K) * (c K 1 : K) = 0 := by linear_combination hh'
  have ht : (2 : K) ≠ 0 := by
    intro hz
    have hz' : (2 : ℚ) = 0 := congrArg ULift.down hz
    norm_num at hz'
  exact hnz ((mul_eq_zero.mp hc).resolve_left ht)
