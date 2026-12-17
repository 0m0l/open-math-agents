import OMAStatements.S_mo_383751
open OMA.S_mo_383751
-- Part one: any nonzero functional l gives an injective, hence bijective, map b -> l(b*-).
-- Part two: a linear norm is multiplicative, so l inverts algebraMap; conversely use the inverse AlgEquiv.
theorem OMA.solution : type_of% @OMA.S_mo_383751.main := by
  refine ⟨fun F K _ _ _ _ => ?_, fun R B _ _ _ _ _ => ⟨fun ⟨l, hl, hi, _⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨l, hl⟩ := exists_ne (0 : Module.Dual F K)
    have hi : Function.Injective ((LinearMap.mul F K).compr₂ l) := (injective_iff_map_eq_zero _).2 fun x h =>
      by_contra fun hn => hl (LinearMap.ext fun y => by simpa [hn] using LinearMap.congr_fun h (x⁻¹ * y))
    exact ⟨l, hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hi⟩
  · have hm (a b : B) : l (a * b) = l a * l b := by simp [hl]
    exact Function.bijective_iff_has_inverse.2 ⟨l, fun r => by simpa [hl, Algebra.algebraMap_eq_smul_one] using l.map_smul r 1, fun b => hi (LinearMap.ext fun x => by simp [hm])⟩
  · let e := AlgEquiv.ofBijective (Algebra.ofId R B) h
    refine ⟨e.symm.toLinearMap, fun x => by simp [← Algebra.norm_eq_of_algEquiv e.symm x, Algebra.norm_self], fun a b hab => by simpa using LinearMap.congr_fun hab 1, fun f => ⟨e (f 1), LinearMap.ext fun x => ?_⟩⟩
    obtain ⟨r, rfl⟩ := h.2 x
    simp [Algebra.algebraMap_eq_smul_one]
