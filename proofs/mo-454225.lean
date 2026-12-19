import OMAStatements.S_mo_454225

/-- Lift the group basis with the identity lifted to the unit. The relations
record left multiplication of every lifted basis element by each variable. -/
theorem OMA.solution : type_of% @OMA.S_mo_454225.main := by
  classical
  intro K G _ _ _ d f hf
  let A := FreeAlgebra K (Fin d)
  let B := MonoidAlgebra K G
  let basis : Module.Basis G K B := MonoidAlgebra.basis G K
  let X : Fin d → A := FreeAlgebra.ι K
  have basis_one : basis 1 = 1 := rfl
  let liftBasis (g : G) : A := if g = 1 then 1 else (hf (basis g)).choose
  have hliftBasis (g : G) : f (liftBasis g) = basis g := by
    by_cases hg : g = 1
    · subst g
      simp [liftBasis, basis_one]
    · simpa only [liftBasis, if_neg hg] using (hf (basis g)).choose_spec
  let lift : B →ₗ[K] A := basis.constr K liftBasis
  have hlift (y : B) : f (lift y) = y := by
    have h : f.toLinearMap.comp lift = LinearMap.id := by
      apply basis.ext
      intro g
      simp only [LinearMap.comp_apply, LinearMap.id_apply, lift, Module.Basis.constr_basis]
      exact hliftBasis g
    exact LinearMap.congr_fun h y
  have lift_one : lift 1 = 1 := by
    rw [← basis_one, show lift (basis 1) = liftBasis 1 from basis.constr_basis K liftBasis 1]
    simp [liftBasis]
  let relations (ig : Fin d × G) : A :=
    X ig.1 * lift (basis ig.2) - lift (f (X ig.1) * basis ig.2)
  let I : TwoSidedIdeal A := TwoSidedIdeal.span (Set.range relations)
  have hrelations (i : Fin d) (g : G) : relations (i, g) ∈ I :=
    TwoSidedIdeal.subset_span ⟨(i, g), rfl⟩
  have hvariable (i : Fin d) (y : B) :
      I.ringCon (X i * lift y) (lift (f (X i) * y)) := by
    apply (I.rel_iff _ _).2
    rw [← basis.sum_repr y]
    simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [mul_smul_comm, ← smul_sub]
    refine sum_mem fun g _ => ?_
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ (hrelations i g)
  have reduce (a : A) : ∀ y : B, I.ringCon (a * lift y) (lift (f a * y)) := by
    induction a using FreeAlgebra.induction with
    | grade0 r =>
        intro y
        rw [f.commutes, ← Algebra.smul_def, ← Algebra.smul_def, lift.map_smul]
        exact I.ringCon.refl _
    | grade1 i => exact hvariable i
    | mul a b ha hb =>
        intro y
        rw [show f (a * b) = f a * f b from map_mul f a b, mul_assoc, mul_assoc]
        exact (I.ringCon.mul (I.ringCon.refl a) (hb y)).trans (ha (f b * y))
    | add a b ha hb =>
        intro y
        rw [show f (a + b) = f a + f b from map_add f a b, add_mul, add_mul, lift.map_add]
        exact I.ringCon.add (ha y) (hb y)
  refine ⟨relations, le_antisymm ?_ ?_⟩
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨⟨i, g⟩, rfl⟩
    change f (X i * lift (basis g) - lift (f (X i) * basis g)) = f 0
    simp [hlift]
  · intro a ha
    change f a = f 0 at ha
    have hzero : f a = 0 := ha.trans f.map_zero
    change I.ringCon a 0
    simpa only [lift_one, mul_one, hzero, map_zero] using reduce a 1
