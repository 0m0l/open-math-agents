import OMAStatements.S_mo_426532
import Mathlib

open CategoryTheory Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_426532.main := by
  intro C _ D _ J _ _ L R a I X hjr hcomp
  have hiso : ∀ i, coyoneda.obj (op (L.obj (X i))) ≅ R ⋙ coyoneda.obj (op (X i)) :=
    fun i => a.compCoyonedaIso.app (op (X i))
  constructor
  · intro hR i
    exact preservesColimitsOfShape_of_natIso (hiso i).symm
  · intro h
    have h' : ∀ i, PreservesColimitsOfShape J (R ⋙ coyoneda.obj (op (X i))) :=
      fun i => preservesColimitsOfShape_of_natIso (hiso i)
    have key : ∀ K : J ⥤ D, HasColimit K → PreservesColimit K R := by
      intro K hK
      have hall : ∀ i, IsIso ((coyoneda.obj (op (X i))).map (colimit.post K R)) := by
        intro i
        have := h' i
        have := hcomp i
        have e := colimit.post_post K R (coyoneda.obj (op (X i)))
        have e2 : (coyoneda.obj (op (X i))).map (colimit.post K R) =
            inv (colimit.post (K ⋙ R) (coyoneda.obj (op (X i)))) ≫
              colimit.post K (R ⋙ coyoneda.obj (op (X i))) := by
          rw [← e]; simp
        rw [e2]
        infer_instance
      have : IsIso (colimit.post K R) := hjr.isIso (colimit.post K R)
      exact preservesColimit_of_isIso_post (F := K) (G := R)
    exact ⟨fun {K} => ⟨fun {c} hc => by
      have hK : HasColimit K := ⟨⟨⟨c, hc⟩⟩⟩
      have := key K hK
      exact PreservesColimit.preserves hc⟩⟩
