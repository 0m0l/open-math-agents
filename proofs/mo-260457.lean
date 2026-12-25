import OMAStatements.S_mo_260457

open OMA.S_mo_260457
open CategoryTheory CategoryTheory.Limits
open scoped DirectSum

namespace OMA.P_mo_260457

noncomputable def derivedFanLimit {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {I : Type*} [HasLimitsOfShape (Discrete I) C]
    {K : I → CochainComplex C ℤ}
    {P : CochainComplex C ℤ} (p : ∀ i, P ⟶ K i)
    (h : IsLimit (Fan.mk P p))
    [P.IsKInjective] [∀ i, (K i).IsKInjective] :
    IsLimit (Fan.mk
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj P))
      (fun i => DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map (p i)))) := by
  classical
  let H := HomotopyCategory.quotient C (.up ℤ)
  let Q := DerivedCategory.Qh (C := C)
  have inj {X : CochainComplex C ℤ} (f g : X ⟶ P)
      (hp : ∀ i, H.map (f ≫ p i) = H.map (g ≫ p i)) : H.map f = H.map g := by
    let hs (i : I) := HomotopyCategory.homotopyOfEq _ _ (hp i)
    let hl (n : ℤ) : IsLimit (Fan.mk (P.X n) fun i => (p i).f n) :=
      (Fan.isLimitMapConeEquiv (HomologicalComplex.eval C (.up ℤ) n) K (Fan.mk P p))
        (isLimitOfPreserves _ h)
    let lift (m n : ℤ) : X.X m ⟶ P.X n :=
      (hl n).lift (Fan.mk _ fun i => (hs i).hom m n)
    have fac (m n : ℤ) (i : I) : lift m n ≫ (p i).f n = (hs i).hom m n :=
      (hl n).fac _ ⟨i⟩
    apply HomotopyCategory.eq_of_homotopy
    refine ⟨lift, ?_, ?_⟩
    · intro m n hn
      apply (hl n).hom_ext
      rintro ⟨i⟩
      change lift m n ≫ (p i).f n = 0 ≫ (p i).f n
      rw [fac, zero_comp, (hs i).zero _ _ hn]
    · intro n
      apply (hl n).hom_ext
      rintro ⟨i⟩
      change f.f n ≫ (p i).f n =
        (dNext n lift + prevD n lift + g.f n) ≫ (p i).f n
      have ef : (fun a b => lift a b ≫ (p i).f b) = (hs i).hom :=
        funext fun a => funext fun b => fac a b i
      rw [Preadditive.add_comp, Preadditive.add_comp, ← dNext_comp_right,
        ← prevD_comp_right, ef]
      exact (hs i).comm n
  let D := Fan.mk (Q.obj (H.obj P)) (fun i => Q.map (H.map (p i)))
  let X (s : Fan fun i => Q.obj (H.obj (K i))) : CochainComplex C ℤ :=
    (Q.objPreimage s.pt).as
  let e (s : Fan fun i => Q.obj (H.obj (K i))) : Q.obj (H.obj (X s)) ≅ s.pt :=
    Q.objObjPreimageIso s.pt
  let k (s : Fan fun i => Q.obj (H.obj (K i))) (i : I) :=
    ((CochainComplex.IsKInjective.Qh_map_bijective (H.obj (X s)) (K i)).surjective
      ((e s).hom ≫ s.proj i)).choose
  let l (s : Fan fun i => Q.obj (H.obj (K i))) : X s ⟶ P :=
    Fan.IsLimit.lift h fun i => (k s i).out
  let q {A B : CochainComplex C ℤ} (a : A ⟶ B) := Q.map (H.map a)
  have qcomp {A B E : CochainComplex C ℤ} (a : A ⟶ B) (b : B ⟶ E) :
      q (a ≫ b) = q a ≫ q b :=
    (congrArg Q.map (H.map_comp a b)).trans (Q.map_comp _ _)
  have ql (s : Fan fun i => Q.obj (H.obj (K i))) (i : I) :
      q (l s) ≫ q (p i) = (e s).hom ≫ s.proj i := by
    have fac : l s ≫ p i = (k s i).out := Fan.IsLimit.fac h _ i
    have hk : Q.map (k s i) = (e s).hom ≫ s.proj i :=
      ((CochainComplex.IsKInjective.Qh_map_bijective _ (K i)).surjective _).choose_spec
    exact (qcomp _ _).symm.trans ((congrArg (fun a => q a) fac).trans
      ((congrArg Q.map (HomotopyCategory.quotient_map_out (k s i))).trans hk))
  refine Fan.IsLimit.mk D (fun s => (e s).inv ≫ q (l s)) ?_ ?_
  · intro s i
    change ((e s).inv ≫ q (l s)) ≫ q (p i) = s.proj i
    exact (Category.assoc _ _ _).trans
      ((congrArg ((e s).inv ≫ ·) (ql s i)).trans (Iso.inv_hom_id_assoc _ _))
  · intro s m hm
    obtain ⟨f, hf⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (H.obj (X s)) P).surjective
      ((e s).hom ≫ m)
    have hf' : q f.out = (e s).hom ≫ m :=
      (congrArg Q.map (HomotopyCategory.quotient_map_out f)).trans hf
    have eq : H.map f.out = H.map (l s) := by
      apply inj
      intro i
      apply (CochainComplex.IsKInjective.Qh_map_bijective (H.obj (X s)) (K i)).injective
      change q (f.out ≫ p i) = q (l s ≫ p i)
      have hi : m ≫ q (p i) = s.proj i := hm i
      exact (qcomp _ _).trans ((congrArg (· ≫ q (p i)) hf').trans
        ((Category.assoc _ _ _).trans ((congrArg ((e s).hom ≫ ·) hi).trans
          ((ql s i).symm.trans (qcomp _ _).symm))))
    exact (Iso.inv_hom_id_assoc (e s) m).symm.trans
      (congrArg ((e s).inv ≫ ·) (hf'.symm.trans (congrArg Q.map eq)))

lemma rationalInjective (M : ModuleCat.{0} ℚ) : Injective M := by
  change Injective (ModuleCat.of ℚ M)
  refine Module.injective_object_of_injective_module ℚ M (inj := ?_)
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g.comp r, fun x => ?_⟩
  exact congrArg g (DFunLike.congr_fun hr x)

end OMA.P_mo_260457

open OMA.P_mo_260457

set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260457.main) := by
  classical
  intro h
  let C := ModuleCat.{0} ℚ
  letI := HasDerivedCategory.standard C
  let V : C := ModuleCat.of ℚ ℚ
  let Z : ℕ → C := fun _ => V
  let c₀ := ModuleCat.productCone Z
  let S := CochainComplex.singleFunctor C 0
  let F := DerivedCategory.singleFunctor C 0
  let p (i : ℕ) := S.map (c₀.proj i)
  let c : Fan (fun _ : ℕ => F.obj V) := Fan.mk (F.obj c₀.pt) (fun i => F.map (c₀.proj i))
  letI : PreservesLimitsOfShape (Discrete ℕ) S :=
    inferInstanceAs (PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.single C (.up ℤ) (0 : ℤ)))
  have hp : IsLimit (Fan.mk (S.obj c₀.pt) p) :=
    (Fan.isLimitMapConeEquiv S Z c₀) (isLimitOfPreserves S (ModuleCat.productConeIsLimit Z))
  letI (n : ℤ) : Injective ((S.obj c₀.pt).X n) := rationalInjective _
  letI pInj : (S.obj c₀.pt).IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  letI kInj (i : ℕ) : (S.obj (Z i)).IsKInjective := by
    letI (n : ℤ) : Injective ((S.obj (Z i)).X n) := rationalInjective _
    exact CochainComplex.isKInjective_of_injective _ 0
  have hc : IsLimit c :=
    @derivedFanLimit C _ _ _ ℕ inferInstance (fun i => S.obj (Z i)) (S.obj c₀.pt) p hp pInj kInj
  have hfin : FiniteInjectiveDimension c.pt := by
    refine ⟨S.obj c₀.pt, 0, 0, inferInstance, inferInstance, fun n => inferInstance, ?_⟩
    exact ⟨((DerivedCategory.quotientCompQhIso C).app _).symm⟩
  have hb := h ℚ c.pt hfin ℕ (fun _ => F.obj V) c ⟨hc⟩ 0
  let e := (shiftFunctorZero (DerivedCategory C) ℤ).app c.pt
  obtain ⟨x, hx⟩ := hb.surjective e.inv
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset x.support
  let δ : V ⟶ c₀.pt := ModuleCat.ofHom (LinearMap.single ℚ (fun _ : ℕ => ℚ) j)
  have hδ (i : ℕ) (hi : i ∈ x.support) : δ ≫ c₀.proj i = 0 := by
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (Pi.single j a : ℕ → ℚ) i = 0
    simp [Pi.single_eq_of_ne hij]
  have hn : δ ≠ 0 := by
    intro he
    have hh := congrArg (fun (k : V ⟶ c₀.pt) => k (1 : ℚ) j) he
    change (Pi.single j (1 : ℚ) : ℕ → ℚ) j = 0 at hh
    simpa using hh
  have heq := congrArg (Preadditive.leftComp _ (F.map δ)) hx
  rw [← DirectSum.sum_support_of x, map_sum, map_sum, Finset.sum_eq_zero] at heq
  · change 0 = F.map δ ≫ e.inv at heq
    have hz : F.map δ = 0 := by
      rw [← cancel_mono e.inv, zero_comp, ← heq]
    exact hn (F.map_injective (by simpa using hz))
  · intro i hi
    change F.map δ ≫ homComparison c _ (DirectSum.of _ i (x i)) = 0
    let T := c.pt⟦(0 : ℤ)⟧
    have hs : homComparison c T (DirectSum.of _ i (x i)) = c.proj i ≫ x i := by
      unfold homComparison
      exact DirectSum.toAddMonoid_of (β := fun _ : ℕ => F.obj V ⟶ T)
        (fun k => Preadditive.leftComp T (c.proj k)) i (x i)
    rw [hs]
    change F.map δ ≫ F.map (c₀.proj i) ≫ x i = 0
    rw [← Category.assoc, ← F.map_comp, hδ i hi, Functor.map_zero, zero_comp]
