import OMAStatements.S_mo_102967

open OMA.S_mo_102967
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite ZeroObject

namespace OMA.P_mo_102967

lemma obstruction {C : Type} [SmallCategory C] [HasFiniteColimits C]
    (F : ℕᵒᵖ ⥤ C) (c : Cone F) (hc : IsLimit c) (hi : IsInitial c.pt)
    (a b : F.obj (op 0) ⟶ F.obj (op 0))
    (hne : ∀ (n : ℕ) (f : op n ⟶ op 0), F.map f ≫ a ≠ F.map f ≫ b)
    (U : (Ind Cᵒᵖ)ᵒᵖ ⥤ Ind C)
    (α : Ind.yoneda.rightOp ⋙ U ≅ Ind.yoneda)
    [PreservesLimitsOfShape ℕᵒᵖ U] : ¬ U.Faithful := by
  intro hU
  let E : ℕ ⥤ Ind Cᵒᵖ := F.rightOp ⋙ Ind.yoneda
  let K : ℕᵒᵖ ⥤ (Ind Cᵒᵖ)ᵒᵖ := F ⋙ Ind.yoneda.rightOp
  let q : Cone K := (colimit.cocone E).op
  have hq : IsLimit q := (colimit.isColimit E).op
  let t : K ⋙ U ≅ F ⋙ Ind.yoneda :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft F α
  have hl := (IsLimit.postcomposeHomEquiv t (U.mapCone q)).symm (isLimitOfPreserves U hq)
  have hi' : IsInitial (U.obj q.pt) :=
    (hi.isInitialObj Ind.yoneda _).ofIso
      ((isLimitOfPreserves Ind.yoneda hc).conePointUniqueUpToIso hl)
  have he : Ind.yoneda.map a.op ≫ colimit.ι E 0 =
      Ind.yoneda.map b.op ≫ colimit.ι E 0 := by
    apply Quiver.Hom.op_inj
    apply U.map_injective
    exact hi'.hom_ext _ _
  let I := Ind.inclusion Cᵒᵖ
  let β : E ⋙ I ≅ F.rightOp ⋙ yoneda :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ Ind.yonedaCompInclusion
  let d := (Cocone.precompose β.inv).obj (I.mapCocone (colimit.cocone E))
  have hd := (IsColimit.precomposeInvEquiv β (I.mapCocone (colimit.cocone E))).symm
    (isColimitOfPreserves I (colimit.isColimit E))
  let V := (evaluation (Cᵒᵖ)ᵒᵖ (Type)).obj (op (op (F.obj (op 0))))
  have hv := isColimitOfPreserves V hd
  have he' : (V.mapCocone d).ι.app 0 a.op = (V.mapCocone d).ι.app 0 b.op := by
    have hh := congrArg (fun f => I.map f) he
    rw [Functor.map_comp, Functor.map_comp] at hh
    let γ := (Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.app (op (F.obj (op 0)))
    have hn (g : F.obj (op 0) ⟶ F.obj (op 0)) :
        yoneda.map g.op ≫ γ = γ ≫ I.map (Ind.yoneda.map g.op) :=
      (Ind.yonedaCompInclusion (C := Cᵒᵖ)).inv.naturality g.op
    have hγ : β.inv.app 0 = γ := by simp [β, γ, E]
    have hh' : (yoneda.map a.op ≫ γ) ≫ I.map (colimit.ι E 0) =
        (yoneda.map b.op ≫ γ) ≫ I.map (colimit.ι E 0) := by
      rw [hn a, hn b, Category.assoc, Category.assoc, hh]
    have hval := congrArg (fun f => f.app (op (op (F.obj (op 0)))) (𝟙 (op (F.obj (op 0))))) hh'
    change (β.inv.app 0 ≫ I.map (colimit.ι E 0)).app _ a.op =
      (β.inv.app 0 ≫ I.map (colimit.ι E 0)).app _ b.op
    rw [hγ]
    simpa [yoneda] using hval
  obtain ⟨n, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hv _ _).mp he'
  apply hne n f.op
  exact Quiver.Hom.op_inj hf

noncomputable def tower : ℕᵒᵖ ⥤ FGModuleCat ℤ where
  obj _ := FGModuleCat.of ℤ ℤ
  map {i j} _ := FGModuleCat.ofHom ((2 : ℤ) ^ (i.unop - j.unop) • LinearMap.id)
  map_id i := by
    apply FGModuleCat.hom_ext
    change (2 : ℤ) ^ (i.unop - i.unop) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ) = LinearMap.id
    simp
  map_comp {i j k} f g := by
    have h₁ : j.unop ≤ i.unop := leOfHom f.unop
    have h₂ : k.unop ≤ j.unop := leOfHom g.unop
    have he : i.unop - k.unop = (i.unop - j.unop) + (j.unop - k.unop) := by omega
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (2 : ℤ) ^ (i.unop - k.unop) * x =
      (2 : ℤ) ^ (j.unop - k.unop) * ((2 : ℤ) ^ (i.unop - j.unop) * x)
    rw [he, pow_add]
    ring

noncomputable def zcone : Cone tower where
  pt := 0
  π := { app := fun _ => 0 }

lemma tower_zero (s : Cone tower) (i : ℕᵒᵖ) : s.π.app i = 0 := by
  apply FGModuleCat.hom_ext
  ext x
  change (s.π.app i).hom.hom x = 0
  let z : ℤ := (s.π.app i).hom.hom x
  by_contra hz
  let n := z.natAbs
  let j := op (i.unop + n)
  let f : j ⟶ i := (homOfLE (Nat.le_add_right i.unop n)).op
  have h := congrArg (fun m => m.hom.hom x) (s.w f)
  let y : ℤ := (s.π.app j).hom.hom x
  change (2 : ℤ) ^ (j.unop - i.unop) * y = z at h
  have hsub : j.unop - i.unop = n := by simp [j]
  rw [hsub] at h
  have hd : (2 : ℤ)^n ∣ z := ⟨_, h.symm⟩
  have hle := Int.natAbs_le_of_dvd_ne_zero hd hz
  simp [n] at hle
  exact (Nat.lt_two_pow_self (n := z.natAbs)).not_ge hle

noncomputable def zlim : IsLimit zcone where
  lift _ := 0
  fac s i := by
    change 0 ≫ 0 = s.π.app i
    simp [tower_zero s i]
  uniq s m _ := (isZero_zero _).eq_of_tgt m 0

end OMA.P_mo_102967

open OMA.P_mo_102967

theorem OMA.solution : type_of% @OMA.S_mo_102967.main := by
  let A := FGModuleCat.{0} ℤ
  let C := SmallModel.{0} A
  let e := equivSmallModel.{0} A
  letI : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits e.inverse
  letI : HasFiniteColimits C := hasFiniteColimits_of_hasColimits_of_createsFiniteColimits e.inverse
  refine ⟨C, inferInstance, inferInstance, inferInstance, ?_⟩
  rintro U ⟨α⟩ hp
  letI := hp ℕᵒᵖ
  let F := tower ⋙ e.functor
  let c := e.functor.mapCone zcone
  refine obstruction F c (isLimitOfPreserves e.functor zlim)
    ((isZero_zero A).isInitial.isInitialObj e.functor _) (e.functor.map (𝟙 _))
      (e.functor.map 0) ?_ U α
  intro n f h
  change e.functor.map (tower.map f) ≫ e.functor.map (𝟙 _) =
    e.functor.map (tower.map f) ≫ e.functor.map 0 at h
  rw [← Functor.map_comp, ← Functor.map_comp] at h
  have h' := e.functor.map_injective h
  have hv := congrArg (fun m : tower.obj (op n) ⟶ tower.obj (op 0) => m.hom.hom (show (tower.obj (op n)).obj from (1 : ℤ))) h'
  change (2 : ℤ)^ (n - 0) * 1 = 0 at hv
  exact (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)) (by simpa using hv)
