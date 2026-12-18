import OMAStatements.S_mo_267807
open OMA.S_mo_267807

-- The law is a local instance family; composition is an AddMonoidHom built inline with AddMonoidHom.mk'.
theorem OMA.solution : type_of% @OMA.S_mo_267807.main := by
  intro R B _ _ _ L
  let _ := L.grp
  refine ⟨fun f => ⟨f.val (AlgHom.id R B), fun T _ _ x => by simpa using f.natural x (AlgHom.id R B), fun b h => (h B (AlgHom.id R B)).symm⟩, ⟨(Algebra.TensorProduct.includeLeft : B →ₐ[R] _) + Algebra.TensorProduct.includeRight, 0, -AlgHom.id R B, fun T _ _ x y => ⟨by rw [L.natural]; simp [pair], (AddMonoidHom.mk' (Algebra.ofId R T).comp (L.natural _)).map_zero, by simpa using (AddMonoidHom.mk' x.comp (L.natural x)).map_neg (AlgHom.id R B)⟩⟩, fun p n => ⟨Ideal.span (Set.range fun b => ((p^n) • AlgHom.id R B) b - (0 : B →ₐ[R] B) b), fun T _ _ x => ?_⟩⟩
  rw [← (AddMonoidHom.mk' x.comp (L.natural x)).map_zero, show p^n • x = x.comp ((p^n) • AlgHom.id R B) by simpa using ((AddMonoidHom.mk' x.comp (L.natural x)).map_nsmul (p^n) (AlgHom.id R B)).symm]
  simp [Ideal.span_le, Set.range_subset_iff, AlgHom.ext_iff, sub_eq_zero]
