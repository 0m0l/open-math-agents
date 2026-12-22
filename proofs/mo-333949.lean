import OMAStatements.S_mo_333949

/- Crux. For every universe u, every E B : SSet.{u}, and every k : E ⟶ B,
if SSet.modelCategoryQuillen.J.rlp k and
  ∀ y : Δ[0] ⟶ B, (monomorphisms SSet.{u}).rlp (pullback.snd k y),
then (monomorphisms SSet.{u}).rlp k.
Tested on 1060 finite groupoid isofibrations via their nerves.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty Simplicial
open MonoidalCategory CartesianMonoidalCategory
open SSet SSet.modelCategoryQuillen

universe u

private lemma endpoint_anodyne (j : Fin 2) :
    SSet.anodyneExtensions (stdSimplex.δ j : Δ[0] ⟶ (Δ[1] : SSet.{u})) := by
  let a : Δ[0] ⟶ (Λ[1, j.rev] : SSet.{u}) := horn.ι j.rev j (by fin_cases j <;> decide)
  have ha : IsIso a := by
    let r := stdSimplex.isTerminalObj₀.from (Λ[1, j.rev] : SSet.{u})
    refine ⟨⟨r, stdSimplex.ext₀, ?_⟩⟩
    apply horn.hom_ext'
    intro i hi
    have h : i = j := by fin_cases j <;> fin_cases i <;> first | rfl | contradiction
    subst i
    change a ≫ r ≫ a = a ≫ 𝟙 _
    rw [← Category.assoc, show a ≫ r = 𝟙 _ from stdSimplex.ext₀]
    simp
  rw [← horn.ι_ι j.rev j (by fin_cases j <;> decide : j ≠ j.rev)]
  exact SSet.anodyneExtensions.comp_mem _ _
    (SSet.anodyneExtensions.of_isIso a) (SSet.anodyneExtensions.horn_ι _)

private noncomputable def lastVertex (n : ℕ) : Δ[0] ⟶ (Δ[n] : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))

-- The cylinder contracts the standard simplex to its last vertex.
private def contractSimplex (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app := fun ⟨⟨m⟩⟩ => ↾fun z => stdSimplex.objMk
    { toFun := fun i => if z.2 i = 0 then z.1 i else Fin.last n
      monotone' := by
        intro i j hij
        by_cases hj : z.2 j = 0
        · have hi : z.2 i = 0 :=
            le_antisymm (hj ▸ stdSimplex.monotone_apply z.2 hij) (Fin.zero_le _)
          simpa only [hi, hj, if_true] using stdSimplex.monotone_apply z.1 hij
        · simp only [hj, if_false]
          split <;> exact Fin.le_last _ }
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨k⟩⟩ f
    apply ConcreteCategory.ext_apply
    intro z
    exact SSet.stdSimplex.ext _ _ (fun i => rfl)

private lemma contractSimplex_zero (n : ℕ) :
    SSet.ι₀ ≫ contractSimplex.{u} n = 𝟙 _ := by
  ext ⟨⟨m⟩⟩ : 1
  apply ConcreteCategory.ext_apply
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (if (0 : Fin 2) = 0 then z i else Fin.last n) = z i
  simp

private lemma contractSimplex_one (n : ℕ) :
    SSet.ι₁ ≫ contractSimplex.{u} n =
      stdSimplex.isTerminalObj₀.from _ ≫ lastVertex.{u} n := by
  ext ⟨⟨m⟩⟩ : 1
  apply ConcreteCategory.ext_apply
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (if (1 : Fin 2) = 0 then z i else Fin.last n) = Fin.last n
  simp

private lemma whisker_endpoint_zero (A : SSet.{u}) :
    A ◁ stdSimplex.δ (1 : Fin 2) =
      CartesianMonoidalCategory.fst A Δ[0] ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [whiskerLeft_snd, Category.assoc, stdSimplex.δ_one_eq_const]
    rfl

private lemma whisker_endpoint_one (A : SSet.{u}) :
    A ◁ stdSimplex.δ (0 : Fin 2) =
      CartesianMonoidalCategory.fst A Δ[0] ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [whiskerLeft_snd, Category.assoc, stdSimplex.δ_zero_eq_const]
    rfl

private lemma endpoint_zero_anodyne (A : SSet.{u}) :
    SSet.anodyneExtensions (SSet.ι₀ : A ⟶ _) := by
  have h := (endpoint_anodyne.{u} 1).whiskerLeft A
  rw [whisker_endpoint_zero] at h
  have eq : CartesianMonoidalCategory.lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
      CartesianMonoidalCategory.fst A Δ[0] = 𝟙 A := by simp
  have hinv : IsIso (CartesianMonoidalCategory.lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A)) := by
    refine ⟨⟨_, eq, ?_⟩⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · exact stdSimplex.ext₀
  simpa only [← Category.assoc, eq, Category.id_comp] using
    SSet.anodyneExtensions.comp_mem _ _
      (SSet.anodyneExtensions.of_isIso
        (CartesianMonoidalCategory.lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A))) h

private lemma trivial_of_vertex_fibers {E B : SSet.{u}} (k : E ⟶ B)
    (hk : J.rlp k)
    (hf : ∀ y : Δ[0] ⟶ B, (monomorphisms SSet.{u}).rlp (pullback.snd k y)) :
    (monomorphisms SSet.{u}).rlp k := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro a b sq
  let i := (boundary.{u} n).ι
  let H := contractSimplex n ≫ b
  let y := lastVertex n ≫ b
  have H₀ : SSet.ι₀ ≫ H = b := by simp [H, ← Category.assoc, contractSimplex_zero]
  have H₁ : SSet.ι₁ ≫ H = stdSimplex.isTerminalObj₀.from _ ≫ y := by
    simp [H, y, ← Category.assoc, contractSimplex_one]
  -- Transport the given boundary lift along the contraction.
  let K := i ▷ Δ[1] ≫ H
  have : HasLiftingProperty (SSet.ι₀ : (boundary.{u} n).toSSet ⟶ _) k :=
    (SSet.anodyneExtensions_eq_llp_rlp ▸ endpoint_zero_anodyne _) _ hk
  let sq₀ : CommSq a SSet.ι₀ k K := ⟨by
    simpa [K, i, H₀] using sq.w⟩
  let lift₀ := sq₀.lift
  have hlift₀ : lift₀ ≫ k = K := sq₀.fac_right
  let a₁ := SSet.ι₁ ≫ lift₀
  have ha₁ : a₁ ≫ k = stdSimplex.isTerminalObj₀.from _ ≫ y := by
    dsimp [a₁]
    rw [Category.assoc, hlift₀]
    change SSet.ι₁ ≫ (i ▷ Δ[1]) ≫ H = _
    rw [SSet.ι₁_comp_assoc, H₁, ← Category.assoc]
    rw [show i ≫ stdSimplex.isTerminalObj₀.from Δ[n] =
      stdSimplex.isTerminalObj₀.from _ from stdSimplex.ext₀]
  -- Extend the transported lift in the fiber over the last vertex.
  let af := pullback.lift a₁ (stdSimplex.isTerminalObj₀.from _) ha₁
  have : HasLiftingProperty i (pullback.snd k y) := hf y i inferInstance
  let sqf : CommSq af i (pullback.snd k y) (stdSimplex.isTerminalObj₀.from _) := ⟨by
    rw [pullback.lift_snd]
    exact stdSimplex.ext₀⟩
  let b₁ := sqf.lift ≫ pullback.fst k y
  have hb₁ : b₁ ≫ k = stdSimplex.isTerminalObj₀.from _ ≫ y := by
    change (sqf.lift ≫ pullback.fst k y) ≫ k = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, sqf.fac_right]
  have hab₁ : i ≫ b₁ = a₁ := by
    change i ≫ sqf.lift ≫ pullback.fst k y = _
    rw [← Category.assoc, sqf.fac_left]
    exact pullback.lift_fst ..
  -- Extend the boundary homotopy relative to its filled endpoint.
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i
    (stdSimplex.δ (0 : Fin 2))
  let top := po.isPushout.desc (CartesianMonoidalCategory.fst _ _ ≫ b₁) lift₀ (by
    change (i ▷ Δ[0]) ≫ CartesianMonoidalCategory.fst _ _ ≫ b₁ =
      ((boundary.{u} n).toSSet ◁ stdSimplex.δ (0 : Fin 2)) ≫ lift₀
    simp [whisker_endpoint_one, hab₁, a₁])
  have : HasLiftingProperty po.ι k :=
    (SSet.anodyneExtensions_eq_llp_rlp ▸
      SSet.anodyneExtensions_pushoutObjObjι po (endpoint_anodyne 0)) _ hk
  let sqH : CommSq top po.ι k H := ⟨by
    apply po.hom_ext
    · simp only [top, IsPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      change _ = (Δ[n] ◁ stdSimplex.δ (0 : Fin 2)) ≫ H
      simp only [Category.assoc, hb₁, whisker_endpoint_one, H₁]
    · simp only [top, IsPushout.inr_desc_assoc, Functor.PushoutObjObj.inr_ι_assoc]
      exact hlift₀⟩
  have hside : i ▷ Δ[1] ≫ sqH.lift = lift₀ := by
    change ((curriedTensor SSet.{u}).map i).app Δ[1] ≫ sqH.lift = lift₀
    simpa only [Functor.PushoutObjObj.inr_ι_assoc, top, IsPushout.inr_desc] using
      congrArg (fun t => po.inr ≫ t) sqH.fac_left
  refine CommSq.HasLift.mk' ⟨SSet.ι₀ ≫ sqH.lift, ?_, ?_⟩
  · change i ≫ SSet.ι₀ ≫ sqH.lift = a
    rw [← SSet.ι₀_comp_assoc, hside]
    exact sq₀.fac_left
  · rw [Category.assoc, sqH.fac_right, H₀]

open OMA.S_mo_333949

private lemma trivial_of_fibration_weakEquivalence {A B : SSet.{u}} {k : A ⟶ B}
    (hk : J.rlp k) (hw : IsWeakEquivalence k) :
    (monomorphisms SSet.{u}).rlp k := by
  obtain ⟨data⟩ := hw
  have hi : J.rlp.llp data.i := by
    simpa only [← SSet.anodyneExtensions_eq_llp_rlp] using data.hi
  have : HasLiftingProperty data.i k := hi _ hk
  exact of_retract (RetractArrow.ofRightLiftingProperty data.fac) data.hp

theorem OMA.solution : type_of% @OMA.S_mo_333949.main := by
  intro P X Y Z p q f g h hf
  let l := (fibrationReplacement q).p
  let Q := pullback p l
  let r : Q ⟶ X := pullback.fst p l
  let s : Q ⟶ (fibrationReplacement q).Z := pullback.snd p l
  let R := fibrationReplacement (comparison h)
  let k : R.Z ⟶ Q := R.p
  refine ⟨⟨R.Z, R.i, k, R.fac, R.hi, trivial_of_vertex_fibers k R.hp ?_⟩⟩
  intro y
  let x := y ≫ r
  let F := pullback (k ≫ r) x
  let G := pullback l (x ≫ p)
  let Gfst := pullback.fst l (x ≫ p)
  let Gsnd := pullback.snd l (x ≫ p)
  let Ffst := pullback.fst (k ≫ r) x
  let Fsnd := pullback.snd (k ≫ r) x
  let m : F ⟶ G := homotopyFiberMap h x
  -- Pullback pasting exhibits the given fiber map as a base change of k.
  have hQ : IsPullback s r l p := (IsPullback.of_hasPullback p l).flip
  have hGouter : IsPullback Gfst Gsnd l (x ≫ p) := IsPullback.of_hasPullback l _
  let b : G ⟶ Q := hQ.lift Gfst (Gsnd ≫ x) (by
    exact hGouter.w.trans (Category.assoc _ _ _).symm)
  have hG : IsPullback b Gsnd r x := IsPullback.of_right' hGouter hQ
  have hF : IsPullback Ffst Fsnd (k ≫ r) x := IsPullback.of_hasPullback _ _
  have hms : m ≫ Gsnd = Fsnd := stdSimplex.ext₀
  have hmf : m ≫ Gfst = Ffst ≫ k ≫ s := by
    exact pullback.lift_fst ..
  have hmb : m ≫ b = Ffst ≫ k := by
    apply pullback.hom_ext
    · change (m ≫ b) ≫ r = (Ffst ≫ k) ≫ r
      calc
        (m ≫ b) ≫ r = m ≫ (b ≫ r) := Category.assoc _ _ _
        _ = m ≫ (Gsnd ≫ x) := congrArg (m ≫ ·) hG.w
        _ = (m ≫ Gsnd) ≫ x := (Category.assoc _ _ _).symm
        _ = Fsnd ≫ x := congrArg (· ≫ x) hms
        _ = Ffst ≫ (k ≫ r) := hF.w.symm
        _ = (Ffst ≫ k) ≫ r := (Category.assoc _ _ _).symm
    · change (m ≫ b) ≫ s = (Ffst ≫ k) ≫ s
      have hbs : b ≫ s = Gfst := hQ.lift_fst _ _ _
      simpa only [Category.assoc, hbs] using hmf
  have hm : IsPullback m Ffst b k :=
    IsPullback.of_right (by simpa only [hms] using hF.flip) hmb hG.flip
  have mFib : J.rlp m := J.rlp.of_isPullback hm.flip R.hp
  have mTriv : (monomorphisms _).rlp m :=
    trivial_of_fibration_weakEquivalence mFib (hf x)
  -- Each vertex of the comparison target gives a vertex of the corresponding fiber.
  let v : Δ[0] ⟶ G := hG.lift y (𝟙 _) (by simp [x])
  have hv : v ≫ b = y := hG.lift_fst _ _ _
  have hfiber : IsPullback (pullback.fst k y) (pullback.snd k y) k (v ≫ b) := by
    exact (congrArg (fun t => IsPullback (pullback.fst k y) (pullback.snd k y) k t) hv).mpr
      (IsPullback.of_hasPullback k y)
  exact (monomorphisms _).rlp.of_isPullback (IsPullback.of_right' hfiber hm.flip) mTriv
