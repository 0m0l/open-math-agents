import OMAStatements.S_mo_401099

open CategoryTheory Limits Opposite AlgebraicGeometry
open OMA.S_mo_401099

namespace OMA.P_mo_401099

universe u

variable {k : Type u} [Field k]

lemma line_smooth : Smooth (lineMap k) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  change RingHom.Smooth (algebraMap k (MvPolynomial (ULift.{u} Unit) k))
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

lemma line_locallyFiniteType : LocallyOfFiniteType (lineMap k) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
  change RingHom.FiniteType (algebraMap k (MvPolynomial (ULift.{u} Unit) k))
  exact RingHom.finiteType_algebraMap.mpr inferInstance

noncomputable abbrev cylinder (X : Sm k) : Sm k := by
  letI : Smooth X.obj.hom := X.property.1
  letI : IsSeparated X.obj.hom := X.property.2.1
  letI : LocallyOfFiniteType X.obj.hom := X.property.2.2.1
  letI : QuasiCompact X.obj.hom := X.property.2.2.2
  letI : Smooth (lineMap k) := line_smooth
  letI : LocallyOfFiniteType (lineMap k) := line_locallyFiniteType
  letI : IsSeparated (lineMap k) := by unfold lineMap; infer_instance
  letI : IsAffineHom (lineMap k) := by unfold lineMap; infer_instance
  refine ⟨Over.mk (pr X ≫ X.obj.hom), ?_⟩
  change Smooth (pr X ≫ X.obj.hom) ∧ IsSeparated (pr X ≫ X.obj.hom) ∧
    LocallyOfFiniteType (pr X ≫ X.obj.hom) ∧ QuasiCompact (pr X ≫ X.obj.hom)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

noncomputable def overHom {X Y : Sm k} (f : X.obj.left ⟶ Y.obj.left)
    (hf : f ≫ Y.obj.hom = X.obj.hom) : X ⟶ Y :=
  ObjectProperty.homMk (Over.homMk f hf)

noncomputable def project (X : Sm k) : cylinder X ⟶ X :=
  overHom (pr X) rfl

noncomputable def sectionAt (X : Sm k) (a : k) : X ⟶ cylinder X :=
  overHom (endpoint X a) (by
    change endpoint X a ≫ pr X ≫ X.obj.hom = X.obj.hom
    simp only [endpoint, pr, pullback.lift_fst_assoc, Category.id_comp])

noncomputable abbrev whole (X : Sm k) : Neighborhood X where
  obj := cylinder X
  incl := 𝟙 _
  isOpen := by
    change IsOpenImmersion (𝟙 (Cyl X))
    infer_instance
  over_eq := by simp [cylinder]
  zeroSection := sectionAt X 0
  oneSection := sectionAt X 1
  zero_eq := by
    change endpoint X 0 ≫ 𝟙 _ = endpoint X 0
    exact Category.comp_id _
  one_eq := by
    change endpoint X 1 ≫ 𝟙 _ = endpoint X 1
    exact Category.comp_id _

lemma cylMap_id (X : Sm k) : cylMap (𝟙 X) = 𝟙 (Cyl X) := by
  apply pullback.hom_ext <;> simp [cylMap]

noncomputable def wholeMap {X Y : Sm k} (f : Y ⟶ X) :
    Restriction f (whole Y) (whole X) where
  hom := overHom (cylMap f) (by
    change cylMap f ≫ pr X ≫ X.obj.hom = pr Y ≫ Y.obj.hom
    simp only [cylMap, pr, pullback.lift_fst_assoc, Category.assoc, Over.w])
  comm := by
    change cylMap f ≫ 𝟙 _ = 𝟙 _ ≫ cylMap f
    rw [Category.comp_id, Category.id_comp]

noncomputable def wholeId (X : Sm k) : Restriction (𝟙 X) (whole X) (whole X) where
  hom := 𝟙 _
  comm := by
    change 𝟙 (Cyl X) ≫ 𝟙 (Cyl X) = 𝟙 _ ≫ cylMap (𝟙 X)
    rw [cylMap_id]

lemma project_section (X : Sm k) (a : k) : sectionAt X a ≫ project X = 𝟙 X := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change endpoint X a ≫ pr X = 𝟙 _
  exact pullback.lift_fst _ _ _

lemma project_natural {X Y : Sm k} (f : Y ⟶ X) :
    (wholeMap f).hom ≫ project X = project Y ≫ f := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change cylMap f ≫ pr X = pr Y ≫ f.hom.left
  exact pullback.lift_fst _ _ _

lemma points_distinct (A : Sm k) (hA : Nonempty A.obj.left) :
    A.obj.hom ≫ point (0 : k) ≠ A.obj.hom ≫ point (1 : k) := by
  intro e
  obtain ⟨x⟩ := hA
  let p : PrimeSpectrum k := A.obj.hom x
  have ep : (point (0 : k)) p = (point (1 : k)) p :=
    congrArg (fun f : A.obj.left ⟶ Line k => f x) e
  let t : MvPolynomial (ULift.{u} Unit) k := MvPolynomial.X ⟨()⟩
  have h0 : t ∈ ((point (0 : k)) p : PrimeSpectrum _).asIdeal := by
    change MvPolynomial.eval (fun _ => (0 : k)) t ∈ p.asIdeal
    simp [t]
  rw [ep] at h0
  change MvPolynomial.eval (fun _ => (1 : k)) t ∈ p.asIdeal at h0
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa [t] using h0) isUnit_one)

def Reduced (F : Presheaf k) : Prop :=
  ∀ X : Sm k, IsEmpty X.obj.left → Subsingleton (F.obj (op X))

lemma reduced_of_rational {F : Presheaf k} (hF : RationallyContractible F) : Reduced F := by
  obtain ⟨U, s, h0, h1, _, _⟩ := hF
  intro X hX
  let _ := hX
  have hx (x : F.obj (op X)) : x = 0 := by
    have he : (U X x).zeroSection = (U X x).oneSection := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact (isInitialOfIsEmpty (X := X.obj.left)).hom_ext _ _
    rw [← h1 X x, ← he, h0 X x]
  exact ⟨fun x y => (hx x).trans (hx y).symm⟩

/-- Nonempty schemes supply the coordinates of the cofree presheaf. -/
abbrev Index (k : Type u) [Field k] :=
  {A : (Sm k)ᵒᵖ // Nonempty A.unop.obj.left}

noncomputable abbrev Coordinates (F : Presheaf k) (X : (Sm k)ᵒᵖ) :=
  ∀ A : Index k, (X ⟶ A.val) → (Injective.under (F.obj A.val)).carrier

noncomputable instance coordinatesGroup (F : Presheaf k) (X : (Sm k)ᵒᵖ) :
    AddCommGroup (Coordinates F X) := by
  unfold Coordinates
  infer_instance

noncomputable abbrev cofree (F : Presheaf k) : Presheaf k where
  obj X := AddCommGrpCat.of (Coordinates F X)
  map f := AddCommGrpCat.ofHom
    { toFun := fun t A g => t A (f ≫ g)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id X := by
    ext t A g
    change t A (𝟙 X ≫ g) = t A g
    rw [Category.id_comp]
  map_comp f g := by
    ext t A h
    change t A ((f ≫ g) ≫ h) = t A (f ≫ g ≫ h)
    rw [Category.assoc]

noncomputable def embed (F : Presheaf k) : F ⟶ cofree F where
  app X := AddCommGrpCat.ofHom
    { toFun := fun t A g => Injective.ι (F.obj A.val) (F.map g t)
      map_zero' := by funext A g; simp
      map_add' := by intro x y; funext A g; simp }
  naturality X Y f := by
    ext t A g
    change Injective.ι (F.obj A.val) (F.map g (F.map f t)) =
      Injective.ι (F.obj A.val) (F.map (f ≫ g) t)
    rw [F.map_comp]
    rfl

lemma embed_mono {F : Presheaf k} (hF : Reduced F) : Mono (embed F) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro X
  rw [AddCommGrpCat.mono_iff_injective]
  intro x y h
  by_cases hx : Nonempty X.unop.obj.left
  · let A : Index k := ⟨X, hx⟩
    have he := congrFun (congrFun h A) (𝟙 X)
    change Injective.ι (F.obj X) (F.map (𝟙 X) x) =
      Injective.ι (F.obj X) (F.map (𝟙 X) y) at he
    rw [F.map_id] at he
    exact (AddCommGrpCat.mono_iff_injective _).mp inferInstance he
  · exact (hF X.unop (not_nonempty_iff.mp hx)).elim x y

lemma cofree_injective (F : Presheaf k) : Injective (cofree F) := by
  constructor
  intro G H α f hf
  let e (A : Index k) : G.obj A.val ⟶ Injective.under (F.obj A.val) :=
    α.app A.val ≫ AddCommGrpCat.ofHom
      { toFun := fun t => t A (𝟙 _)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let ℓ (A : Index k) : H.obj A.val ⟶ Injective.under (F.obj A.val) :=
    Injective.factorThru (e A) (f.app A.val)
  let β : H ⟶ cofree F :=
    { app := fun X => AddCommGrpCat.ofHom
        { toFun := fun x A g => ℓ A (H.map g x)
          map_zero' := by funext A g; simp
          map_add' := by intro x y; funext A g; simp }
      naturality := by
        intro X Y g
        ext x A p
        change ℓ A (H.map p (H.map g x)) = ℓ A (H.map (g ≫ p) x)
        rw [H.map_comp]
        rfl }
  refine ⟨β, ?_⟩
  apply NatTrans.ext'
  funext X
  ext x A g
  change ℓ A (H.map g (f.app X x)) = α.app X x A g
  have hn := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (f.naturality g)) x
  change f.app A.val (G.map g x) = H.map g (f.app X x) at hn
  rw [← hn]
  have he := DFunLike.congr_fun
    (congrArg AddCommGrpCat.Hom.hom (Injective.comp_factorThru (e A) (f.app A.val))) (G.map g x)
  change ℓ A (f.app A.val (G.map g x)) = α.app A.val (G.map g x) A (𝟙 _) at he
  rw [he]
  have ha := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (α.naturality g)) x
  have ha' := congrFun (congrFun ha A) (𝟙 A.val)
  change α.app A.val (G.map g x) A (𝟙 _) = α.app X x A (g ≫ 𝟙 _) at ha'
  simpa only [Category.comp_id] using ha'

lemma cofree_reduced (F : Presheaf k) : Reduced (cofree F) := by
  intro X hX
  refine ⟨fun s t => ?_⟩
  funext A g
  obtain ⟨a⟩ := A.property
  exact (hX.false (g.unop.hom.left a)).elim

/-- Retain a coordinate when its map into the cylinder has time coordinate one. -/
noncomputable def contract (F : Presheaf k) (X : Sm k)
    (x : (cofree F).obj (op X)) : (cofree F).obj (op (cylinder X)) := by
  classical
  exact fun (A : Index k) (g : op (cylinder X) ⟶ A.val) =>
    if g.unop.hom.left ≫ time X = A.val.unop.obj.hom ≫ point (1 : k)
    then x A ((project X).op ≫ g) else 0

lemma contract_zero (F : Presheaf k) (X : Sm k) (x : (cofree F).obj (op X)) :
    (cofree F).map (sectionAt X 0).op (contract F X x) = 0 := by
  classical
  funext A g
  change (if ((sectionAt X 0).op ≫ g).unop.hom.left ≫ time X =
      A.val.unop.obj.hom ≫ point (1 : k)
    then x A ((project X).op ≫ (sectionAt X 0).op ≫ g) else 0) = 0
  have ht : ((sectionAt X 0).op ≫ g).unop.hom.left ≫ time X =
      A.val.unop.obj.hom ≫ point (0 : k) := by
    change (g.unop.hom.left ≫ endpoint X _) ≫ time X = _
    rw [Category.assoc]
    simp only [endpoint, time, pullback.lift_snd, ← Category.assoc, Over.w]
  rw [ht, if_neg (points_distinct _ A.property)]

lemma contract_one (F : Presheaf k) (X : Sm k) (x : (cofree F).obj (op X)) :
    (cofree F).map (sectionAt X 1).op (contract F X x) = x := by
  classical
  funext A g
  change (if ((sectionAt X 1).op ≫ g).unop.hom.left ≫ time X =
      A.val.unop.obj.hom ≫ point (1 : k)
    then x A ((project X).op ≫ (sectionAt X 1).op ≫ g) else 0) = x A g
  have ht : ((sectionAt X 1).op ≫ g).unop.hom.left ≫ time X =
      A.val.unop.obj.hom ≫ point (1 : k) := by
    change (g.unop.hom.left ≫ endpoint X _) ≫ time X = _
    rw [Category.assoc]
    simp only [endpoint, time, pullback.lift_snd, ← Category.assoc, Over.w]
  rw [if_pos ht, ← Category.assoc, ← op_comp, project_section]
  simp

lemma contract_add (F : Presheaf k) (X : Sm k) (x y : (cofree F).obj (op X)) :
    contract F X (x + y) = contract F X x + contract F X y := by
  classical
  funext A g
  let p := g.unop.hom.left ≫ time X = A.val.unop.obj.hom ≫ point (1 : k)
  let q := (project X).op ≫ g
  change (if p then x A q + y A q else 0) =
    (if p then x A q else 0) + (if p then y A q else 0)
  split_ifs <;> simp

lemma contract_natural (F : Presheaf k) {X Y : Sm k} (f : Y ⟶ X)
    (x : (cofree F).obj (op X)) :
    (cofree F).map (wholeMap f).hom.op (contract F X x) =
      contract F Y ((cofree F).map f.op x) := by
  classical
  funext A g
  change (if ((wholeMap f).hom.op ≫ g).unop.hom.left ≫ time X =
      A.val.unop.obj.hom ≫ point (1 : k)
    then x A ((project X).op ≫ (wholeMap f).hom.op ≫ g) else 0) =
      (if g.unop.hom.left ≫ time Y = A.val.unop.obj.hom ≫ point (1 : k)
        then x A (f.op ≫ (project Y).op ≫ g) else 0)
  have ht : ((wholeMap f).hom.op ≫ g).unop.hom.left ≫ time X =
      g.unop.hom.left ≫ time Y := by
    change (g.unop.hom.left ≫ cylMap f) ≫ time X = _
    rw [Category.assoc]
    simp only [cylMap, time, pullback.lift_snd]
  rw [ht, ← Category.assoc, ← op_comp, project_natural, op_comp, Category.assoc]

lemma cofree_rational (F : Presheaf k) : RationallyContractible (cofree F) := by
  refine ⟨fun X _ => whole X, contract F, contract_zero F, contract_one F, ?_, ?_⟩
  · intro X x y
    refine ⟨whole X, wholeId X, wholeId X, wholeId X, ?_⟩
    simpa [wholeId, id] using contract_add F X x y
  · intro X Y f x
    refine ⟨whole Y, wholeMap f, wholeId Y, ?_⟩
    simpa [wholeId, id] using contract_natural F f x

lemma reduced_cokernel (F : Presheaf k) : Reduced (cokernel (embed F)) := by
  intro X hX
  have hsur := (AddCommGrpCat.epi_iff_surjective _).mp
    (inferInstance : Epi ((cokernel.π (embed F)).app (op X)))
  let _ := cofree_reduced F X hX
  exact hsur.subsingleton

end OMA.P_mo_401099

open OMA.P_mo_401099

theorem OMA.solution : type_of% @OMA.S_mo_401099.main := by
  intro k _ F hF
  have hred := reduced_of_rational hF
  refine ⟨⟨cofree F, embed F, embed_mono hred, cofree_injective F, cofree_rational F⟩, ?_⟩
  let K : ℕ → Presheaf k := Nat.rec F (fun _ A => cokernel (embed A))
  refine ⟨K, fun n => cofree (K n), rfl, ?_⟩
  intro n
  have hK : Reduced (K n) := by
    cases n with
    | zero => exact hred
    | succ m => exact reduced_cokernel (K m)
  exact ⟨embed (K n), embed_mono hK, cofree_injective _, cofree_rational _,
    ⟨Iso.refl _⟩⟩
