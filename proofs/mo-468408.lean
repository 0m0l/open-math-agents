import OMAStatements.S_mo_468408

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex CochainComplex HomComplex

namespace OMA.P_mo_468408

open OMA.S_mo_468408

universe u

noncomputable section

variable {X : TopCat.{u}} {k : Type u} [Ring k]

open scoped Classical ZeroObject

private abbrev sky (x : X) : ModuleCat.{u} k ⥤ Sheaves X k :=
  skyscraperSheafFunctor x

private def adj (x : X) : stalk k x ⊣ sky x :=
  stalkSkyscraperSheafAdjunction x

private abbrev god (A : Sheaves X k) : Sheaves X k :=
  ∏ᶜ fun x : X => (sky (k := k) x).obj ((stalk k x).obj A)

private def unit (A : Sheaves X k) : A ⟶ god A :=
  Pi.lift fun x => (adj (k := k) x).unit.app A

private def retract (A : Sheaves X k) (x : X) :
    (stalk k x).obj (god A) ⟶ (stalk k x).obj A :=
  (stalk k x).map (Pi.π (fun y : X => (sky (k := k) y).obj ((stalk k y).obj A)) x) ≫
    (adj x).counit.app ((stalk k x).obj A)

@[simp]
private lemma unit_retract (A : Sheaves X k) (x : X) :
    (stalk k x).map (unit A) ≫ retract A x = 𝟙 _ := by
  rw [retract, ← Functor.map_comp_assoc]
  simpa only [unit, Pi.lift_π] using (adj (k := k) x).left_triangle_components A

private abbrev KPlus := HomotopyCategory.Plus (Sheaves X k)

private def nulls : ObjectProperty (KPlus (X := X) (k := k)) :=
  fun K => ∀ x : X, IsZero (((stalk k x).mapHomotopyCategoryPlus).obj K)

private instance : (nulls (X := X) (k := k)).IsClosedUnderIsomorphisms where
  of_iso e h x := (h x).of_iso (((stalk k x).mapHomotopyCategoryPlus).mapIso e).symm

private instance (x : X) : ((stalk k x).mapHomotopyCategoryPlus).PreservesZeroMorphisms where
  map_zero := by
    intro A B
    ext
    exact Functor.map_zero ((stalk k x).mapHomotopyCategory _) _ _

private instance : (nulls (X := X) (k := k)).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun x => Functor.map_isZero _ (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun A hA x =>
    ((CategoryTheory.shiftFunctor _ n).map_isZero (hA x)).of_iso
      (((stalk k x).mapHomotopyCategoryPlus.commShiftIso n).app A)⟩
  toIsTriangulatedClosed₂ := .mk' (fun T hT h₁ h₃ x => by
    let F := (stalk k x).mapHomotopyCategoryPlus
    have h := F.map_distinguished T hT
    haveI : IsIso (F.map T.mor₁) :=
      ((F.mapTriangle.obj T).isZero₃_iff_isIso₁ h).mp (h₃ x)
    exact (h₁ x).of_iso (asIso (F.map T.mor₁)).symm)

private lemma trW_eq : (nulls (X := X) (k := k)).trW = stalkwiseEquiv X k := by
  ext A B f
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  refine (ObjectProperty.trW_iff_of_distinguished _ _ hT).trans ?_
  exact forall_congr' fun x =>
    (( (stalk k x).mapHomotopyCategoryPlus).mapTriangle.obj _).isZero₃_iff_isIso₁
      (((stalk k x).mapHomotopyCategoryPlus).map_distinguished _ hT)

private abbrev onStalk (x : X) :=
  (stalk k x).mapHomologicalComplex (ComplexShape.up ℤ)

private def FiberContractible (K : CochainComplex (Sheaves X k) ℤ) : Prop :=
  ∀ x : X, Nonempty (Homotopy (𝟙 ((onStalk (k := k) x).obj K)) 0)

private def homotopy_of_isZero {C : Type*} [Category C] [Preadditive C]
    (K : CochainComplex C ℤ)
    (h : IsZero ((HomotopyCategory.quotient C (.up ℤ)).obj K)) :
    Homotopy (𝟙 K) 0 :=
  HomotopyCategory.homotopyOfEq _ _ (h.eq_of_src _ _)

/-- The extension property needed to null-homotope maps from stalkwise contractible
complexes. It is enough to have this property in each degree of the target. -/
private def RelativeTerm (J : Sheaves X k) : Prop :=
  ∀ (K : CochainComplex (Sheaves X k) ℤ), FiberContractible K →
    ∀ (n : ℤ) (u : K.X (n + 1) ⟶ J), K.d n (n + 1) ≫ u = 0 →
      ∃ b : K.X (n + 2) ⟶ J, K.d (n + 1) (n + 2) ≫ b = u

private lemma relative_zero {J : Sheaves X k} (hJ : IsZero J) : RelativeTerm J := by
  intro K _ n u _
  exact ⟨0, hJ.eq_of_tgt _ _⟩

private lemma relative_iso {A B : Sheaves X k} (e : A ≅ B)
    (hA : RelativeTerm A) : RelativeTerm B := by
  intro K hK n u hu
  obtain ⟨b, hb⟩ := hA K hK n (u ≫ e.inv) (by rw [← assoc, hu, zero_comp])
  exact ⟨b ≫ e.hom, by rw [← assoc, hb, assoc, e.inv_hom_id, comp_id]⟩

private lemma contractible_factor {C : Type*} [Category C] [Preadditive C]
    {K : CochainComplex C ℤ} (h : Homotopy (𝟙 K) 0)
    (n : ℤ) {J : C} (u : K.X (n + 1) ⟶ J) (hu : K.d n (n + 1) ≫ u = 0) :
    K.d (n + 1) (n + 2) ≫ h.hom (n + 2) (n + 1) ≫ u = u := by
  have h₁ := congrArg (fun z => z ≫ u) (h.comm (n + 1))
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n + 1) (n + 2) from by change n + 1 + 1 = n + 2; omega),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)] at h₁
  simpa [add_comp, assoc, hu] using h₁.symm

private lemma relative_god (A : Sheaves X k) : RelativeTerm (god A) := by
  intro K hK n u hu
  let U (x : X) : (stalk k x).obj (K.X (n + 1)) ⟶ (stalk k x).obj A :=
    ((adj (k := k) x).homEquiv _ _).symm (u ≫ Pi.π _ x)
  let b (x : X) : (stalk k x).obj (K.X (n + 2)) ⟶ (stalk k x).obj A :=
    (hK x).some.hom (n + 2) (n + 1) ≫ U x
  refine ⟨Pi.lift (fun x => (adj (k := k) x).homEquiv _ _ (b x)), ?_⟩
  apply Pi.hom_ext
  intro x
  rw [assoc, Pi.lift_π]
  have hz : (stalk k x).map (K.d n (n + 1)) ≫ U x = 0 := by
    dsimp only [U]
    rw [← Adjunction.homEquiv_naturality_left_symm, ← assoc, hu, zero_comp]
    rw [Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  rw [← Adjunction.homEquiv_naturality_left]
  have hh : (stalk k x).map (K.d (n + 1) (n + 2)) ≫ b x = U x :=
    contractible_factor (hK x).some n (U x) hz
  rw [hh]
  exact Equiv.apply_symm_apply _ _

private lemma relative_nullhomotopy_aux {K L : CochainComplex (Sheaves X k) ℤ}
    (f : K ⟶ L) (α : Cochain K L (-1)) (n m : ℤ) (hnm : n + 1 = m)
    (hK : FiberContractible K) (hL : RelativeTerm (L.X m))
    (hα : (δ (-1) 0 α).EqUpTo (Cochain.ofHom f) n) :
    ∃ (h : K.X (n + 2) ⟶ L.X (n + 1)),
      (δ (-1) 0 (α + Cochain.single h (-1))).EqUpTo (Cochain.ofHom f) m := by
  subst hnm
  let u := f.f (n + 1) - α.v (n + 1) n (by lia) ≫ L.d n (n + 1) -
    K.d (n + 1) (n + 2) ≫ α.v (n + 2) (n + 1) (by lia)
  have hu : K.d n (n + 1) ≫ u = 0 := by
    have eq := hα n n (add_zero n) (by rfl)
    simp only [δ_v (-1) 0 (neg_add_cancel 1) α n n (add_zero _) (n - 1) (n + 1)
      (by lia) (by lia), Int.negOnePow_zero, one_smul, Cochain.ofHom_v] at eq
    simp only [u, comp_sub, HomologicalComplex.d_comp_d_assoc, zero_comp,
      ← f.comm, ← eq, add_comp, assoc, L.d_comp_d, comp_zero, zero_add, sub_self]
  obtain ⟨β, hβ⟩ := hL K hK n u hu
  refine ⟨β, ?_⟩
  intro p q hpq hp
  obtain rfl : p = q := by lia
  obtain hp | rfl := hp.lt_or_eq
  · rw [δ_add, Cochain.add_v, hα p p (by lia) (by lia), add_eq_left,
      δ_v (-1) 0 (neg_add_cancel 1) _ p p hpq (p - 1) (p + 1) rfl rfl,
      Cochain.single_v_eq_zero _ _ _ _ _ (by lia), Cochain.single_v_eq_zero _ _ _ _ _ (by lia)]
    simp
  · rw [δ_v (-1) 0 (neg_add_cancel 1) _ (n + 1) (n + 1) (by lia) n (n + 2)
      (by lia) (by lia), Cochain.add_v, Cochain.single_v_eq_zero _ _ _ _ _ (by lia)]
    simp [hβ, u]

open Cochain.InductionUp in
private lemma relative_nullhomotopy {K L : CochainComplex (Sheaves X k) ℤ}
    (f : K ⟶ L) (d : ℤ) [L.IsStrictlyGE d]
    (hK : FiberContractible K) (hL : ∀ n, RelativeTerm (L.X n)) :
    Nonempty (Homotopy f 0) := by
  let T (n : ℕ) : Set (Cochain K L (-1)) :=
    Set.ofPred (fun α => (δ (-1) 0 α).EqUpTo (Cochain.ofHom f) (n + d - 1))
  let x₀ : T 0 := ⟨0, fun p q hpq hp ↦
    IsZero.eq_of_tgt (L.isZero_of_isStrictlyGE d _ (by lia)) _ _⟩
  let φ (n : ℕ) (α : T n) : T (n + 1) :=
    ⟨_, (relative_nullhomotopy_aux f α.1 (n + d - 1) ((n + 1 : ℕ) + d - 1)
      (by lia) hK (hL _) α.2).choose_spec⟩
  have hφ (j : ℕ) (x : T j) : (φ j x).1.EqUpTo x.1 (d + j) := fun p q hpq hp => by
    dsimp [φ]
    rw [add_eq_left, Cochain.single_v_eq_zero _ _ _ _ _ (by lia)]
  refine ⟨(Cochain.equivHomotopy f 0).symm ⟨limitSequence φ hφ x₀, ?_⟩⟩
  rw [Cochain.ofHom_zero, add_zero]
  ext n
  let j₀ := (n - d + 1).toNat
  rw [← (sequence φ x₀ j₀).2 n n (add_zero n) (by lia), δ_v (-1) 0 (neg_add_cancel 1) _ n n
    (by lia) (n - 1) (n + 1) rfl (by lia), δ_v (-1) 0 (neg_add_cancel 1) _ n n
    (by lia) (n - 1) (n + 1) rfl (by lia), limitSequence_eqUpTo φ hφ x₀ j₀ n (n - 1)
    (by lia) (by lia), limitSequence_eqUpTo φ hφ x₀ j₀ (n + 1) n (by lia) (by lia)]

/-- The current mapping-cone term and its incoming differential. Pass to its
cokernel, then embed the cokernel into the product of its skyscraper sheaves. -/
private structure Stage (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) where
  prev : Sheaves X k
  src : Sheaves X k
  a : src ⟶ K.X n ⊞ prev
  square : a ≫ biprod.fst ≫ K.d n (n + 1) = 0

private def Stage.q {K : CochainComplex (Sheaves X k) ℕ} {n : ℕ} (s : Stage K n) :=
  cokernel.π s.a

private abbrev Stage.next {K : CochainComplex (Sheaves X k) ℕ} {n : ℕ} (s : Stage K n) :
    Stage K (n + 1) where
  prev := god (cokernel s.a)
  src := K.X n ⊞ s.prev
  a := biprod.lift (-(biprod.fst ≫ K.d n (n + 1))) (s.q ≫ unit _)
  square := by simp [neg_comp]

private abbrev stages (K : CochainComplex (Sheaves X k) ℕ) : (n : ℕ) → Stage K n
  | 0 => ⟨0, 0, 0, by simp⟩
  | n + 1 => (stages K n).next

private abbrev mixed (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :=
  K.X n ⊞ (stages K n).prev

private abbrev Q (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :=
  cokernel (stages K n).a

private abbrev mixD (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    mixed K n ⟶ mixed K (n + 1) := (stages K (n + 1)).a

private def mixIn (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    Q K n ⟶ mixed K (n + 1) :=
  biprod.lift
    (cokernel.desc (stages K n).a (-(biprod.fst ≫ K.d n (n + 1)))
      (by rw [comp_neg, (stages K n).square, neg_zero]))
    (unit _)

private lemma mixD_eq (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    mixD K n = cokernel.π (stages K n).a ≫ mixIn K n := by
  apply biprod.hom_ext
  · change biprod.lift _ _ ≫ biprod.fst = _
    rw [biprod.lift_fst, assoc, mixIn, biprod.lift_fst, cokernel.π_desc]
  · change biprod.lift _ _ ≫ biprod.snd = _
    rw [biprod.lift_snd, assoc, mixIn, biprod.lift_snd]
    rfl

private lemma mixD_sq (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    mixD K n ≫ mixD K (n + 1) = 0 := by
  rw [mixD_eq K (n + 1), ← assoc]
  change (mixD K n ≫ cokernel.π (mixD K n)) ≫ _ = 0
  rw [cokernel.condition, zero_comp]

private abbrev mixComplex (K : CochainComplex (Sheaves X k) ℕ) :=
  CochainComplex.of (mixed K) (mixD K) (mixD_sq K)

private abbrev term (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) := god (Q K n)

private def resD (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) : term K n ⟶ term K (n + 1) :=
  biprod.inr ≫ cokernel.π (stages K (n + 1)).a ≫ unit _

private def resF (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) : K.X n ⟶ term K n :=
  biprod.inl ≫ cokernel.π (stages K n).a ≫ unit _

private lemma mixD_fst (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    mixD K n ≫ biprod.fst = -(biprod.fst ≫ K.d n (n + 1)) := by
  change biprod.lift _ _ ≫ biprod.fst = _
  simp

private lemma mixD_snd (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    mixD K n ≫ biprod.snd = cokernel.π (stages K n).a ≫ unit _ := by
  change biprod.lift _ _ ≫ biprod.snd = _
  rw [biprod.lift_snd]
  rfl

private lemma mixD_top (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    (biprod.inl : K.X n ⟶ mixed K n) ≫ mixD K n =
      -(K.d n (n + 1) ≫ biprod.inl) + resF K n ≫ biprod.inr := by
  apply biprod.hom_ext
  · rw [assoc, mixD_fst, add_comp, neg_comp]
    simp [assoc, comp_neg]
  · rw [assoc, mixD_snd, add_comp, neg_comp]
    simp [assoc, resF]

private lemma mixD_bot (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    (biprod.inr : term K n ⟶ mixed K (n + 1)) ≫ mixD K (n + 1) =
      resD K n ≫ biprod.inr := by
  apply biprod.hom_ext
  · rw [assoc, mixD_fst, assoc]
    simp [comp_neg, assoc]
  · rw [assoc, mixD_snd, resD, assoc, assoc, biprod.inr_snd, comp_id]

private lemma resD_sq (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    resD K n ≫ resD K (n + 1) = 0 := by
  have h : ((biprod.inr : term K n ⟶ mixed K (n + 1)) ≫
      mixD K (n + 1)) ≫ mixD K (n + 2) = 0 := by
    rw [assoc, mixD_sq, comp_zero]
  rw [mixD_bot, assoc, mixD_bot K (n + 1), ← assoc] at h
  have hh := congrArg (fun f => f ≫ (biprod.snd : mixed K (n + 3) ⟶ term K (n + 2))) h
  simpa only [assoc, biprod.inr_snd, comp_id, zero_comp] using hh

private abbrev resNat (K : CochainComplex (Sheaves X k) ℕ) :=
  CochainComplex.of (term K) (resD K) (resD_sq K)

private lemma resF_comm (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    resF K n ≫ resD K n = K.d n (n + 1) ≫ resF K (n + 1) := by
  have h : ((biprod.inl : K.X n ⟶ mixed K n) ≫ mixD K n) ≫
      cokernel.π (mixD K n) ≫ unit (Q K (n + 1)) = 0 := by
    rw [assoc, cokernel.condition_assoc (mixD K n), zero_comp, comp_zero]
  rw [mixD_top, add_comp, neg_comp] at h
  simp only [assoc] at h
  change -(K.d n (n + 1) ≫ resF K (n + 1)) + resF K n ≫ resD K n = 0 at h
  exact sub_eq_zero.mp (by rw [sub_eq_neg_add]; exact h)

private def resMapNat (K : CochainComplex (Sheaves X k) ℕ) : K ⟶ resNat K where
  f := resF K
  comm' i j h := by
    change i + 1 = j at h
    subst j
    change resF K i ≫ CochainComplex.of.d _ _ i (i + 1) = _
    rw [CochainComplex.of_d]
    exact resF_comm K i

private abbrev stalkNat (x : X) :=
  (stalk k x).mapHomologicalComplex (ComplexShape.up ℕ)

private def mixR (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    (stalk k x).obj (mixed K (n + 1)) ⟶ (stalk k x).obj (Q K n) :=
  (stalk k x).map biprod.snd ≫ retract (Q K n) x

private lemma mixIn_R (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    (stalk k x).map (mixIn K n) ≫ mixR K x n = 𝟙 _ := by
  rw [mixR, ← Functor.map_comp_assoc, mixIn, biprod.lift_snd, unit_retract]

/-- Project away from the image of the preceding differential on a stalk.
The difference between the identity and this projection is the other summand
in the contracting homotopy equation. -/
private def mixProj (K : CochainComplex (Sheaves X k) ℕ) (x : X) :
    (n : ℕ) → ((stalk k x).obj (mixed K n) ⟶ (stalk k x).obj (mixed K n))
  | 0 => 𝟙 _
  | n + 1 => 𝟙 _ - mixR K x n ≫ (stalk k x).map (mixIn K n)

private lemma mixProj_condition (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    (stalk k x).map (stages K n).a ≫ mixProj K x n = 0 := by
  cases n with
  | zero =>
    change (stalk k x).map (0 : (0 : Sheaves X k) ⟶ mixed K 0) ≫ 𝟙 _ = 0
    rw [Functor.map_zero, zero_comp]
  | succ n =>
    change (stalk k x).map (mixD K n) ≫ _ = _
    rw [mixD_eq, Functor.map_comp, assoc]
    have h : (stalk k x).map (mixIn K n) ≫ mixProj K x (n + 1) = 0 := by
      rw [mixProj, comp_sub, comp_id, ← assoc, mixIn_R, id_comp, sub_self]
    rw [h, comp_zero]

private def mixSectionPair (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :=
  CokernelCofork.IsColimit.desc' (isColimitOfHasCokernelOfPreservesColimit (stalk k x) (stages K n).a)
    (mixProj K x n) (mixProj_condition K x n)

private abbrev mixH (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    (stalk k x).obj (mixed K (n + 1)) ⟶ (stalk k x).obj (mixed K n) :=
  mixR K x n ≫ (mixSectionPair K x n).1

private lemma mixDH (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    (stalk k x).map (mixD K n) ≫ mixH K x n = mixProj K x n := by
  rw [mixD_eq, Functor.map_comp, assoc, ← assoc ((stalk k x).map (mixIn K n)), mixIn_R,
    id_comp]
  exact (mixSectionPair K x n).2

private lemma mixHD (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    mixH K x n ≫ (stalk k x).map (mixD K n) = mixR K x n ≫ (stalk k x).map (mixIn K n) := by
  rw [mixD_eq, Functor.map_comp, assoc]
  congr 1
  haveI : Epi ((stalk k x).map (cokernel.π (stages K n).a)) := Functor.map_epi _ _
  apply (cancel_epi ((stalk k x).map (cokernel.π (stages K n).a))).mp
  have hπ : (stalk k x).map (cokernel.π (stages K n).a) ≫
      (mixSectionPair K x n).1 = mixProj K x n := (mixSectionPair K x n).2
  rw [← assoc, hπ]
  cases n with
  | zero => simp [mixProj]
  | succ n =>
    rw [mixProj, sub_comp, id_comp, assoc]
    have h : mixIn K n ≫ cokernel.π (stages K (n + 1)).a = 0 := by
      apply (cancel_epi (cokernel.π (stages K n).a)).mp
      rw [← assoc, ← mixD_eq, cokernel.condition, comp_zero]
    rw [← Functor.map_comp_assoc (stalk k x) (mixIn K n)
      (cokernel.π (stages K (n + 1)).a), h, Functor.map_zero, zero_comp, comp_zero, sub_zero]

private abbrev mixStalk (K : CochainComplex (Sheaves X k) ℕ) (x : X) :=
  (stalkNat (k := k) x).obj (mixComplex K)

private def mixHom (K : CochainComplex (Sheaves X k) ℕ) (x : X) (i j : ℕ) :
    (mixStalk K x).X i ⟶ (mixStalk K x).X j :=
  if h : j + 1 = i then
    eqToHom (congrArg (mixStalk K x).X h.symm) ≫
      (show (mixStalk K x).X (j + 1) ⟶ (mixStalk K x).X j from mixH K x j)
  else 0

private lemma mixHom_step (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    mixHom K x (n + 1) n = mixH K x n := by
  unfold mixHom
  rw [dif_pos rfl, eqToHom_refl, id_comp]

private lemma mixStalk_d (K : CochainComplex (Sheaves X k) ℕ) (x : X) (n : ℕ) :
    (mixStalk K x).d n (n + 1) = (stalk k x).map (mixD K n) := by
  change (stalk k x).map (CochainComplex.of.d (mixed K) (mixD K) n (n + 1)) = _
  rw [CochainComplex.of_d]

private def mixContract (K : CochainComplex (Sheaves X k) ℕ) (x : X) :
    Homotopy (𝟙 (mixStalk K x)) 0 where
  hom := mixHom K x
  zero i j h := dif_neg h
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)]
    cases i with
    | zero =>
      have hn : ¬ (ComplexShape.up ℕ).Rel ((ComplexShape.up ℕ).prev 0) 0 := by decide
      simp only [prevD_eq_zero (mixHom K x) 0 hn, zero_f_apply, add_zero, id_f]
      erw [mixHom_step, mixStalk_d, mixDH] <;> rfl
    | succ i =>
      rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl),
        zero_f_apply, add_zero, id_f]
      erw [mixHom_step K x (i + 1), mixHom_step K x i, mixStalk_d K x (i + 1), mixStalk_d K x i,
        mixDH, mixHD, mixProj, sub_add_cancel] <;> rfl


private abbrev eGE := ComplexShape.embeddingUpIntGE

private abbrev above {C : Type*} [Category C] [HasZeroMorphisms C]
    (K : CochainComplex C ℤ) (b : ℤ) :=
  K.restriction (eGE b)

private def extendComponent {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (b : ℤ) {n : ℕ} {i : ℤ} (h : (eGE b).f n = i) :
    ((above K b).extend (eGE b)).X i ≅ K.X i :=
  (above K b).extendXIso (eGE b) h ≪≫ eqToIso (congrArg K.X h)

private def assembleX {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b] (i : ℤ) :
    ((above K b).extend (eGE b)).X i ≅ K.X i :=
  if h : ∃ n : ℕ, (eGE b).f n = i then extendComponent K b h.choose_spec
  else (isZero_extend_X (above K b) (eGE b) i (by simpa using h)).iso
    (K.isZero_of_isStrictlyGE b i ((ComplexShape.notMem_range_embeddingUpIntGE_iff b i).1
      (by simpa using h)))

private lemma assembleX_eq {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b] (n : ℕ) :
    assembleX K b ((eGE b).f n) = extendComponent K b (n := n) rfl := by
  unfold assembleX
  let h : ∃ j, (eGE b).f j = (eGE b).f n := ⟨n, rfl⟩
  rw [dif_pos h]
  have aux {m : ℕ} (hm : (eGE b).f m = (eGE b).f n) :
      extendComponent K b hm = extendComponent K b (n := n) rfl := by
    obtain rfl : m = n := (eGE b).injective_f hm
    rfl
  exact aux h.choose_spec

private lemma extend_cancel {C : Type*} [Category C] {A B P Q : C}
    (i : A ≅ P) (j : B ≅ Q) (f : P ⟶ Q) :
    (i.hom ≫ 𝟙 _) ≫ f = (i.hom ≫ f ≫ j.inv) ≫ (j.hom ≫ 𝟙 _) := by
  simp

private lemma extend_cancel_both {C : Type*} [Category C] {A B P Q : C}
    (i : A ≅ P) (j : B ≅ Q) (f : P ⟶ Q) :
    (i.inv ≫ i.hom ≫ f ≫ j.inv) ≫ j.hom = f := by
  simp

private def assemble {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (K : CochainComplex C ℤ) (b : ℤ) [K.IsStrictlyGE b] : (above K b).extend (eGE b) ≅ K :=
  Hom.isoOfComponents (assembleX K b) (by
    intro i j hij
    by_cases hi : ∃ n : ℕ, (eGE b).f n = i
    · obtain ⟨n, rfl⟩ := hi
      have hj : j = (eGE b).f (n + 1) := by
        change (eGE b).f n + 1 = j at hij
        simp only [ComplexShape.embeddingUpIntGE_f, Nat.cast_add, Nat.cast_one] at hij ⊢
        omega
      rw [hj, assembleX_eq, assembleX_eq]
      change (extendComponent K b (n := n) rfl).hom ≫ K.d _ _ =
        ((above K b).extend (eGE b)).d _ _ ≫ (extendComponent K b (n := n + 1) rfl).hom
      rw [extend_d_eq (above K b) (eGE b) rfl rfl]
      exact extend_cancel ((above K b).extendXIso (eGE b) (i := n) rfl)
        ((above K b).extendXIso (eGE b) (i := n + 1) rfl)
        (K.d ((eGE b).f n) ((eGE b).f (n + 1)))
    · exact (K.isZero_stupidTrunc_X (eGE b) i (by simpa using hi)).eq_of_src _ _)

private abbrev resolved (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ) :=
  (resNat (above K b)).extend (eGE b)

private def resolveMap (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ) [K.IsStrictlyGE b] :
    K ⟶ resolved K b :=
  (assemble K b).inv ≫ extendMap (resMapNat (above K b)) (eGE b)

private lemma resolveMap_comp_XIso (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] (n : ℕ) :
    (resolveMap K b).f ((eGE b).f n) ≫ ((resNat (above K b)).extendXIso (eGE b) rfl).hom =
      resF (above K b) n := by
  have hh : (assemble K b).inv.f ((eGE b).f n) =
      ((above K b).extendXIso (eGE b) (i := n) rfl).inv := by
    change (assembleX K b _).inv = _
    rw [assembleX_eq]
    change 𝟙 _ ≫ ((above K b).extendXIso (eGE b) (i := n) rfl).inv = _
    exact id_comp _
  change ((assemble K b).inv.f _ ≫ (extendMap (resMapNat (above K b)) (eGE b)).f _) ≫ _ = _
  rw [hh, extendMap_f (resMapNat (above K b)) (eGE b) rfl]
  exact extend_cancel_both ((above K b).extendXIso (eGE b) (i := n) rfl)
    ((resNat (above K b)).extendXIso (eGE b) (i := n) rfl) (resF (above K b) n)

private lemma relResolved (K : CochainComplex (Sheaves X k) ℤ) (b i : ℤ) :
    RelativeTerm ((resolved K b).X i) := by
  by_cases h : ∃ n : ℕ, (eGE b).f n = i
  · obtain ⟨n, rfl⟩ := h
    exact relative_iso (((resNat (above K b)).extendXIso (eGE b) (i := n) rfl).symm)
      (relative_god (Q (above K b) n))
  · exact relative_zero (isZero_extend_X _ _ _ (by simpa using h))

private abbrev coneNumber (b : ℤ) : ℕ → ℤ
  | 0 => b - 1
  | n + 1 => (eGE b).f n

private lemma coneNumber_eq (b : ℤ) (n : ℕ) : coneNumber b n = (eGE (b - 1)).f n := by
  cases n <;> simp [coneNumber, Nat.cast_succ] <;> omega

private abbrev eCone (b : ℤ) : ComplexShape.Embedding (.up ℕ) (.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (coneNumber b)
    (by intro i j h; exact (eGE (b - 1)).injective_f (by simpa only [coneNumber_eq] using h))
    (by
      intro i j
      change i + 1 = j ↔ coneNumber b i + 1 = coneNumber b j
      rw [coneNumber_eq, coneNumber_eq]
      exact ((eGE (b - 1)).rel_iff i j).symm)

private lemma eCone_eq (b : ℤ) : eCone b = eGE (b - 1) := by
  have ext_f (e e' : ComplexShape.Embedding (.up ℕ) (.up ℤ)) (h : e.f = e'.f) : e = e' := by
    rcases e with ⟨f, hf, rf⟩
    rcases e' with ⟨g, hg, rg⟩
    change f = g at h
    subst g
    rfl
  exact ext_f _ _ (funext (coneNumber_eq b))

private instance (b : ℤ) : (eCone b).IsRelIff := by
  rw [eCone_eq]
  infer_instance

private lemma coneRel (b : ℤ) (n : ℕ) :
    (ComplexShape.up ℤ).Rel (coneNumber b n) (coneNumber b (n + 1)) :=
  (eCone b).rel (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)

private def resolvePrevIso (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ) :
    (n : ℕ) → (resolved K b).X (coneNumber b n) ≅ (stages (above K b) n).prev
  | 0 => (isZero_of_isStrictlyGE (resolved K b) b _ (by change b - 1 < b; omega)).isoZero
  | n + 1 => (resNat (above K b)).extendXIso (eGE b) (i := n) rfl

private def prevDRes (K : CochainComplex (Sheaves X k) ℕ) :
    (n : ℕ) → (stages K n).prev ⟶ term K n
  | 0 => 0
  | n + 1 => resD K n

private lemma resolvePrevIso_comm (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ) (n : ℕ) :
    (resolved K b).d (coneNumber b n) (coneNumber b (n + 1)) ≫
      (resolvePrevIso K b (n + 1)).hom =
      (resolvePrevIso K b n).hom ≫ prevDRes (above K b) n := by
  cases n with
  | zero =>
    exact (isZero_of_isStrictlyGE (resolved K b) b _ (by change b - 1 < b; omega)).eq_of_src _ _
  | succ n =>
    let N := resNat (above K b)
    change (N.extend (eGE b)).d ((eGE b).f n) ((eGE b).f (n + 1)) ≫
      (N.extendXIso (eGE b) (i := n + 1) rfl).hom =
      (N.extendXIso (eGE b) (i := n) rfl).hom ≫ resD (above K b) n
    rw [extend_d_eq N (eGE b) rfl rfl]
    simp only [assoc, Iso.inv_hom_id, comp_id]
    change _ ≫ CochainComplex.of.d _ _ n (n + 1) = _
    rw [CochainComplex.of_d]

private lemma mixD_snd_formula (K : CochainComplex (Sheaves X k) ℕ) (n : ℕ) :
    mixD K n ≫ biprod.snd = biprod.fst ≫ resF K n + biprod.snd ≫ prevDRes K n := by
  rw [mixD_snd]
  apply biprod.hom_ext'
  · simp [comp_add, resF, assoc]
  · cases n with
    | zero =>
      exact (isZero_zero (Sheaves X k)).eq_of_src _ _
    | succ n => simp [comp_add, resD, prevDRes, assoc]

private def resolveConePiece (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] (n : ℕ) :
    homotopyCofiber.X (resolveMap K b) (coneNumber b n) ≅ mixed (above K b) n :=
  homotopyCofiber.XIsoBiprod (resolveMap K b) _ _ (coneRel b n) ≪≫
    biprod.mapIso (Iso.refl _) (resolvePrevIso K b n)

private lemma resolveConePiece_fst (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] (n : ℕ) :
    (resolveConePiece K b n).hom ≫ biprod.fst =
      homotopyCofiber.fstX (resolveMap K b) _ _ (coneRel b n) := by
  unfold resolveConePiece
  erw [Iso.trans_hom, assoc, biprod.mapIso_hom, biprod.map_fst, Iso.refl_hom, comp_id] <;> rfl

private lemma cone_projection_snd {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {F G : CochainComplex C ℤ} (f : F ⟶ G) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel i j) :
    (homotopyCofiber.XIsoBiprod f i j h).hom ≫ biprod.snd = homotopyCofiber.sndX f i := by
  obtain rfl := (ComplexShape.up ℤ).next_eq' h
  rw [homotopyCofiber.sndX, dif_pos h]

private lemma resolveConePiece_snd (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] (n : ℕ) :
    (resolveConePiece K b n).hom ≫ biprod.snd =
      homotopyCofiber.sndX (resolveMap K b) (coneNumber b n) ≫
        (resolvePrevIso K b n).hom := by
  erw [resolveConePiece, Iso.trans_hom, assoc, biprod.mapIso_hom, biprod.map_snd,
    ← assoc, cone_projection_snd]

private def resolveConeIso' (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] :
    (mappingCone (resolveMap K b)).restriction (eCone b) ≅ mixComplex (above K b) :=
  Hom.isoOfComponents (resolveConePiece K b) (by
    intro n j hnj
    change n + 1 = j at hnj
    subst j
    change _ ≫ CochainComplex.of.d _ _ n (n + 1) =
      homotopyCofiber.d (resolveMap K b) (coneNumber b n) (coneNumber b (n + 1)) ≫ _
    rw [CochainComplex.of_d]
    apply biprod.hom_ext
    · rw [assoc, mixD_fst, comp_neg, ← assoc, resolveConePiece_fst,
        assoc, resolveConePiece_fst]
      have hh := (homotopyCofiber.d_fstX (resolveMap K b) _ _ _
        (coneRel b n) (coneRel b (n + 1))).symm
      first
      | exact hh
      | rw [neg_comp] at hh
        exact hh
    · rw [assoc, mixD_snd_formula, comp_add, ← assoc _ biprod.fst, resolveConePiece_fst,
        ← assoc _ biprod.snd, resolveConePiece_snd,
        assoc _ _ biprod.snd, resolveConePiece_snd, ← assoc _ (homotopyCofiber.sndX _ _)]
      rw [homotopyCofiber.d_sndX (resolveMap K b) _ _ (coneRel b n), add_comp]
      simp only [assoc]
      have hh : (resolveMap K b).f (coneNumber b (n + 1)) ≫
          (resolvePrevIso K b (n + 1)).hom = resF (above K b) n :=
        resolveMap_comp_XIso K b n
      erw [hh, resolvePrevIso_comm K b n] <;> rfl)

private def resolveConeIso (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] :
    above (mappingCone (resolveMap K b)) (b - 1) ≅ mixComplex (above K b) := by
  simpa only [eCone_eq] using resolveConeIso' K b

private lemma isZero_of_contraction {C : Type*} [Category C] [Preadditive C]
    (K : CochainComplex C ℤ) (h : Homotopy (𝟙 K) 0) :
    IsZero ((HomotopyCategory.quotient C (.up ℤ)).obj K) := by
  rw [IsZero.iff_id_eq_zero]
  have hh := HomotopyCategory.eq_of_homotopy _ _ h
  rw [CategoryTheory.Functor.map_id, Functor.map_zero] at hh
  exact hh

private lemma resolveConeContractible (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] : FiberContractible (mappingCone (resolveMap K b)) := by
  intro x
  let C : CochainComplex (ModuleCat.{u} k) ℤ := (onStalk (k := k) x).obj (mappingCone (resolveMap K b))
  haveI : (mappingCone (resolveMap K b)).IsStrictlyGE (b - 1) :=
    isStrictlyGE_mappingCone _ b b _ (by omega) (by omega)
  haveI : C.IsStrictlyGE (b - 1) := inferInstanceAs
    (CochainComplex.IsStrictlyGE ((onStalk (k := k) x).obj (mappingCone (resolveMap K b))) (b - 1))
  let E : above C (b - 1) ≅ (stalkNat (k := k) x).obj (mixComplex (above K b)) :=
    (stalkNat (k := k) x).mapIso (resolveConeIso K b)
  let E' := (assemble C (b - 1)).symm ≪≫ (ComplexShape.Embedding.extendFunctor (eGE (b - 1)) _).mapIso E
  let M := ((stalkNat (k := k) x).obj (mixComplex (above K b))).extend (eGE (b - 1))
  have h : Homotopy (𝟙 M) 0 := by
    simpa only [extendMap_id, extendMap_zero] using
      (mixContract (above K b) x).extend (eGE (b - 1))
  exact ⟨homotopy_of_isZero C
    ((isZero_of_contraction _ h).of_iso ((HomotopyCategory.quotient _ _).mapIso E'))⟩

private abbrev quotientPlus (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ) [K.IsStrictlyGE b] :
    KPlus (X := X) (k := k) :=
  (HomotopyCategory.Plus.quotient _).obj ⟨K, ⟨b, inferInstance⟩⟩

private def resolvePlusMap (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] : quotientPlus K b ⟶ quotientPlus (resolved K b) b :=
  (HomotopyCategory.Plus.quotient _).map (ObjectProperty.homMk (resolveMap K b))

private lemma resolve_mem (K : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [K.IsStrictlyGE b] : stalkwiseEquiv X k (resolvePlusMap K b) := by
  intro x
  let F := HomotopyCategory.Plus.ι (ModuleCat.{u} k)
  let s := ((stalk k x).mapHomotopyCategoryPlus).map (resolvePlusMap K b)
  haveI : IsIso (F.map s) := by
    change IsIso (((stalk k x).mapHomotopyCategory (.up ℤ)).map
      ((HomotopyCategory.quotient _ _).map (resolveMap K b)))
    rw [Functor.mapHomotopyCategory_map]
    let φ := (onStalk (k := k) x).map (resolveMap K b)
    let e : (onStalk (k := k) x).obj (mappingCone (resolveMap K b)) ≅ mappingCone φ :=
      homotopyCofiber.mapHomologicalComplexObjIso (resolveMap K b) (stalk k x)
    have hz := isZero_of_contraction _ ((resolveConeContractible K b x).some)
    exact ((mappingCone.triangleh φ).isZero₃_iff_isIso₁
      (HomotopyCategory.mappingCone_triangleh_distinguished φ)).mp
        (hz.of_iso ((HomotopyCategory.quotient _ _).mapIso e).symm)
  exact isIso_of_reflects_iso s F

private lemma relative_orthogonal (L : CochainComplex (Sheaves X k) ℤ) (b : ℤ)
    [L.IsStrictlyGE b] (hL : ∀ n, RelativeTerm (L.X n)) :
    (nulls (X := X) (k := k)).rightOrthogonal (quotientPlus L b) := by
  intro Z f hZ
  obtain ⟨K, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective Z
  obtain ⟨g, rfl⟩ := (HomotopyCategory.Plus.quotient _).map_surjective f
  have hK : FiberContractible K.obj := fun x =>
    ⟨homotopy_of_isZero _ (Functor.map_isZero (HomotopyCategory.Plus.ι _) (hZ x))⟩
  apply (HomotopyCategory.Plus.ι _).map_injective
  change (HomotopyCategory.quotient _ _).map g.hom = 0
  simpa only [Functor.map_zero] using
    HomotopyCategory.eq_of_homotopy _ _ (relative_nullhomotopy g.hom b hK hL).some

lemma small_localization (A B : KPlus (X := X) (k := k)) :
    Localization.HasSmallLocalizedHom.{u} (stalkwiseEquiv X k) A B := by
  rw [← trW_eq]
  obtain ⟨B', rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective B
  obtain ⟨b, hb⟩ := B'.property
  let L : CochainComplex (Sheaves X k) ℤ := resolved B'.obj b
  have hL := relative_orthogonal L b (relResolved B'.obj b)
  change Localization.HasSmallLocalizedHom.{u} (nulls (X := X) (k := k)).trW A (quotientPlus B'.obj b)
  have hr : (nulls (X := X) (k := k)).trW (resolvePlusMap B'.obj b) := by
    rw [trW_eq]
    exact resolve_mem B'.obj b
  rw [Localization.hasSmallLocalizedHom_iff_target (nulls (X := X) (k := k)).trW A _ hr]
  let LQ := (nulls (X := X) (k := k)).trW.Q
  have bij := hL.map_bijective_of_isTriangulated LQ A
  exact ⟨small_map (Equiv.ofBijective (LQ.map : (A ⟶ quotientPlus L b) → _) bij).symm⟩

end

end OMA.P_mo_468408

theorem OMA.solution : type_of% @OMA.S_mo_468408.main := by
  intro X k _ A B
  exact OMA.P_mo_468408.small_localization A B
