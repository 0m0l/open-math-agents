import OMAStatements.S_mo_479400

open OMA.S_mo_479400

-- Converse: the coordinates below k of P.symm give a linear map LinearMap.pi of EuclideanSpace.proj, injective on the range.
theorem OMA.solution : type_of% @OMA.S_mo_479400.main := by
  intro m n k W hk
  let V : Submodule ℝ (Space m) := LinearMap.range W
  let d := Module.finrank ℝ V
  refine ⟨fun hdk => ?_, fun ⟨P, hP, _⟩ => ?_⟩
  · have hdm : d ≤ m := hdk.trans hk
    let b := stdOrthonormalBasis ℝ V
    let v : Fin m → Space m := fun i => if h : i.val < d then (b ⟨i.val, h⟩ : Space m) else 0
    let j : {i : Fin m | i.val < d} → Fin d := fun i => ⟨i.val.val, i.property⟩
    have hOrtho : Orthonormal ℝ ({i : Fin m | i.val < d}.domRestrict v) := by
      convert (b.orthonormal.comp_linearIsometry V.subtypeₗᵢ).comp j fun a c h => Subtype.ext (Fin.ext (congrArg Fin.val h :)) using 1
      ext i
      simp [v, j, show i.val.val < d from i.property]
    obtain ⟨a, ha⟩ := hOrtho.exists_orthonormalBasis_extension_of_card_eq (by simp)
    refine ⟨a.repr.symm, fun x i hi => ?_, fun X x => congrArg X (a.repr.symm_apply_apply (W x))⟩
    change a.repr (W x) i = 0
    rw [a.repr_apply_apply]
    have hsum : (∑ u, b.repr ⟨W x, LinearMap.mem_range_self W x⟩ u • (b u : Space m)) = W x := by
      simpa using congrArg (fun z : V => (z : Space m)) (b.sum_repr ⟨W x, LinearMap.mem_range_self W x⟩)
    rw [← hsum, inner_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    have hne : i ≠ Fin.castLE hdm u := fun he => (not_lt_of_ge (hdk.trans hi)) (congrArg Fin.val he ▸ u.isLt)
    rw [inner_smul_right, ← show a (Fin.castLE hdm u) = (b u : Space m) by rw [ha _ u.isLt]; simp [v], a.orthonormal.inner_eq_zero hne, mul_zero]
  · refine (LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.pi fun i : Fin k => (EuclideanSpace.proj (Fin.castLE hk i)).toLinearMap) ∘ₗ P.symm.toLinearMap ∘ₗ V.subtype) ?_).trans (by simp)
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    refine Subtype.ext (P.symm.injective (PiLp.ext fun i => ?_))
    by_cases hi : i.val < k
    · exact congrFun h ⟨i, hi⟩
    · rw [hP x i (by omega), hP y i (by omega)]
