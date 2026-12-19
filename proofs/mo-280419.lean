import OMAStatements.S_mo_280419

open OMA.S_mo_280419 NumberField IsDedekindDomain

/-- Changing coefficients commutes with changing characters and with another
change of coefficients. -/
private theorem localizeAction {E R S : Type*} [Field E] [NumberField E] [IsCMField E]
    [CommRing R] [CommRing S] (p : R →+* S) (α : R →+* R) (β : S →+* S)
    (h : p.comp α = β.comp p) (σ : E ≃ₐ[ℚ] E) (a : Points E R) :
    mapPoints E p (actOnPoints E σ α a) =
      actOnPoints E σ β (mapPoints E p a) := by
  apply AddMonoidHom.ext
  intro χ
  apply Units.ext
  exact DFunLike.congr_fun h (a (pullCharacter E σ χ)).toMul.val

theorem OMA.solution : type_of% @OMA.S_mo_280419.main := by
  intro E _ _ _ _ adelicAction a z hz w L _ embed D _ res localAction hequiv
  let p := embed.comp (project E w)
  refine ⟨mapPoints E p a, fun d => ?_⟩
  calc
    -- The projection of a diagonal adele is the canonical completion embedding.
    _ = mapPoints E p (mapPoints E (algebraMap E (Adeles E)) (z (res d))) := rfl
    _ = mapPoints E p (actOnPoints E (res d) (adelicAction (res d)).toRingHom a - a) :=
      congrArg (mapPoints E p) (hz (res d))
    _ = mapPoints E p (actOnPoints E (res d) (adelicAction (res d)).toRingHom a) -
        mapPoints E p a := map_sub (mapPoints E p) _ _
    _ = _ := congrArg (fun b => b - mapPoints E p a)
      (localizeAction p _ _ (hequiv d) (res d) a)
