import OMAStatements.S_mo_454225

open OMA.S_mo_454225

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_454225.main := by
  classical
  intro K G _ _ _ d f hf
  let A := FreeAlgebra K (Fin d)
  let B := MonoidAlgebra K G
  let b : Module.Basis G K B := MonoidAlgebra.basis G K
  have hb : b 1 = 1 := by
    change MonoidAlgebra.single (1 : G) (1 : K) = 1
    exact MonoidAlgebra.one_def.symm
  choose u hu using fun g : G => hf (b g)
  let v : G → A := fun g => if g = 1 then 1 else u g
  have hv (g : G) : f (v g) = b g := by
    by_cases h : g = 1
    · subst g
      simp [v, hb]
    · simp [v, h, hu]
  let L : B →ₗ[K] A := b.constr K v
  have hL (g : G) : L (b g) = v g := b.constr_basis K v g
  have hL1 : L 1 = 1 := by
    rw [← hb, hL]
    simp [v]
  have hsec (y : B) : f (L y) = y := by
    have he : f.toLinearMap.comp L = LinearMap.id := by
      apply b.ext
      intro g
      simp [hL, hv]
    exact LinearMap.congr_fun he y
  let r : Fin d × G → A := fun p =>
    FreeAlgebra.ι K p.1 * v p.2 - L (f (FreeAlgebra.ι K p.1) * b p.2)
  let I := TwoSidedIdeal.span (Set.range r)
  refine ⟨r, le_antisymm ?_ ?_⟩
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨⟨i,g⟩, rfl⟩
    apply (TwoSidedIdeal.mem_ker f.toRingHom).mpr
    change f (r (i,g)) = 0
    simp [r, hv, hsec]
  have hgen (i : Fin d) (y : B) :
      FreeAlgebra.ι K i * L y - L (f (FreeAlgebra.ι K i) * y) ∈ I := by
    have H : FreeAlgebra.ι K i * L (∑ g, b.repr y g • b g) -
        L (f (FreeAlgebra.ι K i) * (∑ g, b.repr y g • b g)) ∈ I := by
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm,
        ← Finset.sum_sub_distrib, ← smul_sub, hL]
      apply I.finsetSum_mem
      intro g _
      rw [Algebra.smul_def]
      apply I.mul_mem_left
      exact TwoSidedIdeal.subset_span (Set.mem_range_self (i,g))
    simpa only [b.sum_repr] using H
  have H (a : A) : ∀ y : B, a * L y - L (f a * y) ∈ I := by
    induction a using FreeAlgebra.induction with
    | grade0 k =>
      intro y
      rw [f.commutes, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, sub_self]
      exact I.zero_mem
    | grade1 i => exact hgen i
    | add a c ha hc =>
      intro y
      rw [map_add, add_mul, add_mul, map_add]
      convert I.add_mem (ha y) (hc y) using 1 <;> abel
    | mul a c ha hc =>
      intro y
      rw [map_mul f a c, mul_assoc a c (L y), mul_assoc (f a) (f c) y]
      have h := I.add_mem (I.mul_mem_left a _ (hc y)) (ha (f c * y))
      have he : a * (c * L y) - L (f a * (f c * y)) =
          a * (c * L y - L (f c * y)) +
            (a * L (f c * y) - L (f a * (f c * y))) := by
        rw [mul_sub]
        abel
      rw [he]
      exact h
  intro a ha
  change a ∈ TwoSidedIdeal.ker f.toRingHom at ha
  change a ∈ I
  have hz : f a = 0 := (TwoSidedIdeal.mem_ker f.toRingHom).mp ha
  simpa [hL1, hz] using H a 1
