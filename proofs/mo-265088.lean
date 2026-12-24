import OMAStatements.S_mo_265088

open OMA.S_mo_265088

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265088.main) := by
  classical
  intro H
  let G := Equiv.Perm (Fin 3)
  let L : Subgroup G := MulAction.stabilizer G (0 : Fin 3)
  let h : G := Equiv.swap 1 2
  let g : G := Equiv.swap 0 1
  let c : G ⧸ L := QuotientGroup.mk 1
  let q : G ⧸ L := QuotientGroup.mk g
  letI := Classical.decEq (G ⧸ L)
  have hc : h⁻¹ • c = c := by
    apply MulAction.injective_ofQuotientStabilizer G (0 : Fin 3)
    rw [MulAction.ofQuotientStabilizer_smul]
    change h⁻¹ • ((1 : G) • (0 : Fin 3)) = (1 : G) • (0 : Fin 3)
    decide
  have hq : h⁻¹ • q ≠ q := by
    intro e
    have e' := congrArg (MulAction.ofQuotientStabilizer G (0 : Fin 3)) e
    rw [MulAction.ofQuotientStabilizer_smul] at e'
    change h⁻¹ • (g • (0 : Fin 3)) = g • (0 : Fin 3) at e'
    exact (by decide : ¬ h⁻¹ • (g • (0 : Fin 3)) = g • (0 : Fin 3)) e'
  let A : L2Cosets G L →L[ℂ] L2Cosets G L := quasiregular G L h - 1
  have memQ : quasiregular G L h ∈ vonNeumannAlgebra G L := by
    apply StarAlgebra.adjoin_le_centralizer_centralizer
    exact StarAlgebra.subset_adjoin ℂ _ ⟨h, rfl⟩
  have memA : A ∈ vonNeumannAlgebra G L :=
    (vonNeumannAlgebra G L).sub_mem memQ (vonNeumannAlgebra G L).one_mem
  have kill : A (baseVector G L) = 0 := by
    change quasiregular G L h (baseVector G L) - baseVector G L = 0
    rw [sub_eq_zero]
    apply lp.ext
    funext x
    change baseVector G L (h⁻¹ • x) = baseVector G L x
    change (lp.single 2 c (1 : ℂ) : L2Cosets G L) (h⁻¹ • x) = (lp.single 2 c (1 : ℂ) : L2Cosets G L) x
    by_cases hx : x = c
    · rw [hx, hc]
    · have hx' : h⁻¹ • x ≠ c := by
        intro he
        exact hx (MulAction.injective h⁻¹ (he.trans hc.symm))
      rw [lp.single_apply_ne _ _ _ hx', lp.single_apply_ne _ _ _ hx]
  have nonzero : A ≠ 0 := by
    intro e
    have E := congrArg (fun B : L2Cosets G L →L[ℂ] L2Cosets G L =>
      B ((lp.single 2 q (1 : ℂ) : L2Cosets G L))) e
    change quasiregular G L h ((lp.single 2 q (1 : ℂ) : L2Cosets G L)) - (lp.single 2 q (1 : ℂ) : L2Cosets G L) = 0 at E
    have E' := congrArg (fun f : L2Cosets G L => f q) (sub_eq_zero.mp E)
    change (lp.single 2 q (1 : ℂ) : L2Cosets G L) (h⁻¹ • q) = (lp.single 2 q (1 : ℂ) : L2Cosets G L) q at E'
    rw [lp.single_apply_ne _ _ _ hq, lp.single_apply_self] at E'
    exact zero_ne_one E'
  have memT : star A * A ∈ vonNeumannAlgebra G L :=
    (vonNeumannAlgebra G L).mul_mem ((vonNeumannAlgebra G L).star_mem' memA) memA
  have pos : (star A * A).IsPositive := by
    exact ContinuousLinearMap.isPositive_adjoint_comp_self A
  have z : quasiregularState G L (star A * A) = 0 := by
    unfold quasiregularState
    change inner (𝕜 := ℂ) (baseVector G L) ((star A) (A (baseVector G L))) = 0
    rw [kill, map_zero, inner_zero_right]
  exact nonzero ((CStarRing.star_mul_self_eq_zero_iff A).mp (H G L _ memT pos z))
