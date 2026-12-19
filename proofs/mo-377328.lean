import OMAStatements.S_mo_377328

namespace OMA.S_mo_377328

local instance productAction (M : Type*) : AddAction CircleGroup (M × CircleGroup) where
  vadd g v := (v.1, g + v.2)
  zero_vadd v := Prod.ext rfl (zero_add v.2)
  add_vadd g h v := Prod.ext rfl (add_assoc g h v.2)

private theorem product_principal (M : Type*) [TopologicalSpace M] :
    IsPrincipalCircleBundle (ContinuousMap.fst : C(M × CircleGroup, M)) := by
  let e : Bundle.Trivialization CircleGroup (Prod.fst : M × CircleGroup → M) :=
    { toOpenPartialHomeomorph := (Homeomorph.refl _).toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := Set.univ_prod_univ.symm
      proj_toFun _ _ := rfl }
  refine ⟨continuous_snd.fst.prodMk (continuous_fst.add continuous_snd.snd), ?_, ?_⟩
  · intro g v
    rfl
  · intro x
    exact ⟨e, Set.mem_univ _, fun _ _ _ => rfl⟩

private theorem exists_real_lift {n : ℕ} (f : C(Simplex n, CircleGroup)) :
    ∃ lift : C(Simplex n, ℝ), ∀ x, (lift x : CircleGroup) = f x := by
  let x : Simplex n := stdSimplex.vertex 0
  let : ContractibleSpace (Simplex n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨x, x.property⟩
  let : LocallyPathConnectedSpace (Simplex n) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f x)
  obtain ⟨lift, ⟨_, hlift⟩, _⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f x r hr
  exact ⟨lift, congrFun hlift⟩

private theorem faceMap_vertex {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    faceMap i (stdSimplex.vertex j) = stdSimplex.vertex (i.succAbove j) :=
  stdSimplex.map_vertex i.succAbove j

private theorem product_euler_zero (M : Type*) [TopologicalSpace M]
    (e : EulerCocycle (ContinuousMap.fst : C(M × CircleGroup, M)))
    (c : SingularChain M 2) (hc : boundary 1 c = 0) :
    Finsupp.linearCombination ℤ e.value c = 0 := by
  classical
  choose edgeAngle hedge using fun σ => exists_real_lift (ContinuousMap.snd.comp (e.edgeLift σ))
  choose triangleAngle htriangle using fun σ =>
    exists_real_lift (ContinuousMap.snd.comp (e.triangleLift σ))
  let increment (σ : SingularSimplex M 1) : ℝ :=
    edgeAngle σ (stdSimplex.vertex 1) - edgeAngle σ (stdSimplex.vertex 0)
  have compare (σ : SingularSimplex M 2) (i : Fin 3) :
      e.realLift σ i (stdSimplex.vertex 1) - e.realLift σ i (stdSimplex.vertex 0) =
      increment (face σ i) -
        (triangleAngle σ (stdSimplex.vertex (i.succAbove 1)) -
          triangleAngle σ (stdSimplex.vertex (i.succAbove 0))) := by
    let difference (x : Simplex 1) : ℝ :=
      e.realLift σ i x + triangleAngle σ (faceMap i x) - edgeAngle (face σ i) x
    have hcontinuous : Continuous difference :=
      ((e.realLift σ i).continuous.add ((triangleAngle σ).continuous.comp
        (faceMap i).continuous)).sub (edgeAngle (face σ i)).continuous
    have hzero (x : Simplex 1) : (difference x : CircleGroup) = 0 := by
      dsimp only [difference]
      rw [AddCircle.coe_sub, AddCircle.coe_add, htriangle, hedge]
      exact sub_eq_zero.mpr (congrArg Prod.snd (e.real_spec σ i x))
    have hconstant := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
      hcontinuous (fun x y => (hzero x).trans (hzero y).symm)
      (stdSimplex.vertex 1) (stdSimplex.vertex 0)
    dsimp only [difference] at hconstant
    rw [faceMap_vertex, faceMap_vertex] at hconstant
    dsimp only [increment]
    linarith only [hconstant]
  -- The three triangle angle increments cancel at their vertices.
  let evalIncrement := Finsupp.linearCombination ℤ increment
  have hvalue (σ : SingularSimplex M 2) : (e.value σ : ℝ) =
      evalIncrement (boundary 1 (Finsupp.single σ 1)) := by
    rw [e.value_spec]
    simp only [boundary, Finsupp.linearCombination_single, one_smul]
    rw [map_sum]
    simp only [evalIncrement, map_smul, Finsupp.linearCombination_single, one_smul, compare]
    change (∑ i : Fin 3, (-1 : ℝ) ^ i.val *
      (increment (face σ i) -
        (triangleAngle σ (stdSimplex.vertex (i.succAbove 1)) -
          triangleAngle σ (stdSimplex.vertex (i.succAbove 0))))) =
      ∑ i : Fin 3, (-1 : ℤ) ^ i.val • increment (face σ i)
    simp only [Fin.sum_univ_three]
    norm_num [← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul,
      show (0 : Fin 3).succAbove 0 = 1 by decide,
      show (0 : Fin 3).succAbove 1 = 2 by decide,
      show (1 : Fin 3).succAbove 0 = 0 by decide,
      show (1 : Fin 3).succAbove 1 = 2 by decide,
      show (2 : Fin 3).succAbove 0 = 0 by decide,
      show (2 : Fin 3).succAbove 1 = 1 by decide]
    ring
  -- Thus over the reals the Euler cochain is a coboundary.
  have htotal (d : SingularChain M 2) : (Finsupp.linearCombination ℤ e.value d : ℝ) =
      evalIncrement (boundary 1 d) := by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, Int.cast_add, hx, hy]
    | single σ k =>
      rw [← Finsupp.smul_single_one σ k, map_smul, map_smul, map_smul,
        Finsupp.linearCombination_single, one_smul]
      simpa only [zsmul_eq_mul, Int.cast_mul, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul] using
        congrArg (fun x : ℝ => (k : ℝ) * x) (hvalue σ)
  have hreal : (Finsupp.linearCombination ℤ e.value c : ℝ) = 0 := by
    simpa only [hc, map_zero] using htotal c
  exact_mod_cast hreal

end OMA.S_mo_377328

open OMA.S_mo_377328 in
/-- The product circle bundle over the two-torus has identically zero Euler pairing. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377328.main) := by
  intro h
  let M := ULift (CircleGroup × CircleGroup)
  obtain ⟨e, c, hc, he⟩ := @h M (M × CircleGroup) _ _ (productAction M) ContinuousMap.fst (product_principal M)
  exact zero_ne_one ((product_euler_zero M e c hc).symm.trans he)
