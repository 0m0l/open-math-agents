import OMAStatements.S_mo_373983

open OMA.S_mo_373983
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_373983.main := by
  intro g
  let D := LieDerivation.inner ℚ (SurfaceLie g) (SurfaceLie g) (omega g)
  have hD (x : SurfaceLie g) : D x = ⁅x, omega g⁆ := rfl
  refine ⟨D, ?_, ?_, ?_⟩
  · intro hz
    have h := LieDerivation.congr_fun hz (a g 0)
    rw [hD, LieDerivation.zero_apply] at h
    letI : LieRing (Matrix (Fin 2) (Fin 2) ℚ) := LieRing.ofAssociativeRing
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]
    let f : Fin (g + 1) ⊕ Fin (g + 1) → Matrix (Fin 2) (Fin 2) ℚ :=
      Sum.elim (fun i => if i = 0 then A else 0) (fun i => if i = 0 then B else 0)
    let F := FreeLieAlgebra.lift ℚ f
    have ha (i : Fin (g + 1)) : F (a g i) = if i = 0 then A else 0 := by
      simp [F, a, f]
    have hb (i : Fin (g + 1)) : F (b g i) = if i = 0 then B else 0 := by
      simp [F, b, f]
    have hw : F (omega g) = ⁅A, B⁆ := by
      rw [omega, map_sum]
      simp only [LieHom.map_lie, ha, hb]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [hi]
      · simp
    have hh := congrArg F h
    rw [LieHom.map_lie, ha, hw, map_zero, if_pos rfl] at hh
    have hc := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hh
    norm_num [A, B, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] at hc
  · rw [hD, lie_self]
  · intro E hE
    apply LieDerivation.ext
    intro x
    rw [LieDerivation.commutator_apply, hD, hD, LieDerivation.apply_lie_eq_add, hE]
    simp [LieDerivation.zero_apply]
