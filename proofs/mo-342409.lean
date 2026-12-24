import OMAStatements.S_mo_342409
import Mathlib

/-!
# Disproof of MathOverflow 342409

Neither Dwyer-Kan's standard simplicial localization `L : RelCat.{u} ⥤ SCat.{u}` nor Dwyer-Kan's
hammock localization `L^H : RelCat.{u} ⥤ SCat.{u}` is part of a Quillen equivalence (as either
left or right adjoint) between the Barwick-Kan model structure on `RelCat.{u}` and Bergner's
model structure on `SCat.{u}`. In every Grothendieck universe `u`, neither functor admits a right
adjoint (neither preserves pushouts) and neither functor admits a left adjoint (neither preserves
binary products):

1. `L` is not a left adjoint: the two inclusions `[1] ⟶ [2]` of minimal relative categories are
   jointly epimorphic in `RelCat` (`[2] = [1] ⊔_{[0]} [1]`), whereas `Ev0 (L [2])` has a free
   generator `[0 < 2]` independent of `[0 < 1]` and `[1 < 2]`.
2. `L` is not a right adjoint: in the binary product `[1] × [1]`, the generator
   `[(0, 0) ≤ (1, 1)]` and the two-step chain `[(0, 0) ≤ (1, 0)] · [(1, 0) ≤ (1, 1)]` have equal
   projections in `L [1] × L [1]` (via dropping identity edges) yet differ in `Ev0 (L ([1] × [1]))`.
3. `L^H` is not a left adjoint: writing `maxRel 2` as the pushout of
   `P = ([2], {ids, 1 < 2, 0 < 2})` and `maxRel 1` along `[1]`, backward column merging forces
   `[2 ← 1] ≫ [1 ← 0] = [2 ← 0]` on the nose in `Ev0 (L^H (maxRel 2))`, obstructing a compatible
   pair of functors out of `Ev0 (L^H P)` and `Ev0 (L^H (maxRel 1))`.
4. `L^H` is not a right adjoint: in the product `maxRel 1 × maxRel 1`, the length-`2` hammocks
   `[(1, 0) ← (0, 0)] ≫ [(0, 0) → (0, 1)]` and `[(1, 0) → (1, 1)] ≫ [(1, 1) ← (0, 1)]` have equal
   projections in `L^H (maxRel 1) × L^H (maxRel 1)` (via omitting identity columns) yet differ in
   `Ev0 (L^H (W1 × [1]))`.
-/

namespace Mo342409Proof

open CategoryTheory Opposite OMA.S_mo_342409

universe u

private abbrev RCat : Type (u + 1) := OMA.S_mo_342409.RelCat.{u}

private abbrev pt0 : SimplexCategoryᵒᵖ := op (SimplexCategory.mk 0)

/-! ## Section 1: Degree-0 adjointness obstructions on `SCat` -/

private structure Ev0 (A : SCat.{u}) where
  of : A.Obj

private instance instCatEv0 (A : SCat.{u}) : SmallCategory (Ev0 A) where
  Hom x y := (A.hom x.of y.of).obj pt0
  id x := A.id x.of pt0
  comp f g := A.comp pt0 f g
  id_comp f := A.id_comp pt0 f
  comp_id f := A.comp_id pt0 f
  assoc f g h := A.assoc pt0 f g h

private def ev0Map {A B : SCat.{u}} (Φ : A ⟶ B) : Ev0 A ⥤ Ev0 B where
  obj x := ⟨Φ.obj x.of⟩
  map f := Φ.map.app pt0 f
  map_id x := Φ.map_id x.of pt0
  map_comp f g := Φ.map_comp pt0 f g

private def cosk0 (M : Type u) [SmallCategory M] : SCat.{u} where
  Obj := M
  hom x y :=
    { obj := fun n => Fin ((unop n).len + 1) → (x ⟶ y)
      map := fun θ => TypeCat.ofHom fun g i => g (θ.unop.toOrderHom i)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  id x _ _ := 𝟙 x
  id_map _ {_ _} _ := rfl
  comp _ f g i := f i ≫ g i
  comp_map {_ _ _ _ _} _ _ _ := rfl
  id_comp _ f := funext fun i => Category.id_comp (f i)
  comp_id _ f := funext fun i => Category.comp_id (f i)
  assoc _ f g h := funext fun i => Category.assoc (f i) (g i) (h i)

private def vtx (n : SimplexCategoryᵒᵖ) (i : Fin ((unop n).len + 1)) : n ⟶ pt0 :=
  (SimplexCategory.const (SimplexCategory.mk 0) (unop n) i).op

private lemma vtx_pt0 : vtx pt0 0 = 𝟙 pt0 :=
  Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => (Fin.eq_zero i).symm)))

private lemma comp_vtx {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (i : Fin ((unop n).len + 1)) :
    θ ≫ vtx n i = vtx m (θ.unop.toOrderHom i) :=
  Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

private def toCosk0 {A : SCat.{u}} {M : Type u} [SmallCategory M] (Ψ : Ev0 A ⥤ M) :
    A ⟶ cosk0 M where
  obj x := Ψ.obj ⟨x⟩
  map {x y} :=
    { app := fun n => TypeCat.ofHom fun σ i =>
        Ψ.map (X := ⟨x⟩) (Y := ⟨y⟩) ((A.hom x y).map (vtx n i) σ)
      naturality := fun _ n θ => congrArg TypeCat.ofHom (funext fun σ => funext fun i => by
        change Ψ.map ((A.hom x y).map (vtx n i) ((A.hom x y).map θ σ)) =
          Ψ.map ((A.hom x y).map (vtx _ (θ.unop.toOrderHom i)) σ)
        rw [← Functor.map_comp_apply, comp_vtx]) }
  map_id x n := funext fun i => by
    change Ψ.map ((A.hom x x).map (vtx n i) (A.id x n)) = 𝟙 (Ψ.obj ⟨x⟩)
    rw [A.id_map]
    exact Ψ.map_id ⟨x⟩
  map_comp {x y z} n f g := funext fun i => by
    change Ψ.map ((A.hom x z).map (vtx n i) (A.comp n f g)) =
      Ψ.map ((A.hom x y).map (vtx n i) f) ≫ Ψ.map ((A.hom y z).map (vtx n i) g)
    rw [A.comp_map]
    exact Ψ.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) _ _

private def fromCosk0 {A : SCat.{u}} {M : Type u} [SmallCategory M] (Φ : A ⟶ cosk0 M) :
    Ev0 A ⥤ M where
  obj x := Φ.obj x.of
  map f := Φ.map.app pt0 f 0
  map_id x := congrFun (Φ.map_id x.of pt0) 0
  map_comp f g := congrFun (Φ.map_comp pt0 f g) 0

private lemma fromCosk0_toCosk0 {A : SCat.{u}} {M : Type u} [SmallCategory M] (Ψ : Ev0 A ⥤ M) :
    fromCosk0 (toCosk0 Ψ) = Ψ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  refine Eq.trans ?_ (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _)))
  change Ψ.map ((A.hom x.of y.of).map (vtx pt0 0) f) = Ψ.map f
  rw [vtx_pt0, Functor.map_id_apply]

private lemma sfunctor_ext {A B : SCat.{u}} {Φ Ψ : SFunctor A B} (ho : Φ.obj = Ψ.obj)
    (hm : ∀ a b : A.Obj, HEq (Φ.map (x := a) (y := b)) (Ψ.map (x := a) (y := b))) : Φ = Ψ := by
  cases Φ with | mk o₁ m₁ _ _ =>
  cases Ψ with | mk o₂ m₂ _ _ =>
  cases ho
  have : @m₁ = @m₂ := funext fun a => funext fun b => eq_of_heq (hm a b)
  cases this
  rfl

private lemma precomp_toCosk0 {A B : SCat.{u}} {M : Type u} [SmallCategory M]
    (Θ : A ⟶ B) (Ψ : Ev0 B ⥤ M) : Θ ≫ toCosk0 Ψ = toCosk0 (ev0Map Θ ⋙ Ψ) := by
  refine sfunctor_ext rfl fun x y => heq_of_eq (NatTrans.ext (funext fun n =>
    congrArg TypeCat.ofHom (funext fun σ => funext fun i => ?_)))
  change Ψ.map ((B.hom (Θ.obj x) (Θ.obj y)).map (vtx n i) (Θ.map.app n σ)) =
    Ψ.map (Θ.map.app pt0 ((A.hom x y).map (vtx n i) σ))
  rw [NatTrans.naturality_apply]

private lemma ev0_joint_epi_of_leftAdj {F : RCat.{u} ⥤ SCat.{u}} {G : SCat.{u} ⥤ RCat.{u}}
    (adj : F ⊣ G) {B C Q : RCat.{u}} (j₁ : B ⟶ Q) (j₂ : C ⟶ Q)
    (hepi : ∀ {R : RCat.{u}} (q₁ q₂ : Q ⟶ R), j₁ ≫ q₁ = j₁ ≫ q₂ → j₂ ≫ q₁ = j₂ ≫ q₂ → q₁ = q₂)
    {M : Type u} [SmallCategory M] (γ₁ γ₂ : Ev0 (F.obj Q) ⥤ M)
    (h₁ : ev0Map (F.map j₁) ⋙ γ₁ = ev0Map (F.map j₁) ⋙ γ₂)
    (h₂ : ev0Map (F.map j₂) ⋙ γ₁ = ev0Map (F.map j₂) ⋙ γ₂) : γ₁ = γ₂ := by
  have hq : adj.homEquiv Q (cosk0 M) (toCosk0 γ₁) = adj.homEquiv Q (cosk0 M) (toCosk0 γ₂) := by
    apply hepi
    · rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
        precomp_toCosk0, precomp_toCosk0, h₁]
    · rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
        precomp_toCosk0, precomp_toCosk0, h₂]
  have ht : toCosk0 γ₁ = toCosk0 γ₂ := (adj.homEquiv Q (cosk0 M)).injective hq
  rw [← fromCosk0_toCosk0 γ₁, ht, fromCosk0_toCosk0]

private lemma ev0_pushout_lift_of_leftAdj {F : RCat.{u} ⥤ SCat.{u}} {G : SCat.{u} ⥤ RCat.{u}}
    (adj : F ⊣ G) {A B C Q : RCat.{u}} (i₁ : A ⟶ B) (i₂ : A ⟶ C) (j₁ : B ⟶ Q) (j₂ : C ⟶ Q)
    (hlift : ∀ {R : RCat.{u}} (b : B ⟶ R) (c : C ⟶ R),
      i₁ ≫ b = i₂ ≫ c → ∃ q : Q ⟶ R, j₁ ≫ q = b ∧ j₂ ≫ q = c)
    {M : Type u} [SmallCategory M] (α : Ev0 (F.obj B) ⥤ M) (β : Ev0 (F.obj C) ⥤ M)
    (hcomm : ev0Map (F.map i₁) ⋙ α = ev0Map (F.map i₂) ⋙ β) :
    ∃ γ : Ev0 (F.obj Q) ⥤ M, ev0Map (F.map j₁) ⋙ γ = α ∧ ev0Map (F.map j₂) ⋙ γ = β := by
  have hab : i₁ ≫ adj.homEquiv B (cosk0 M) (toCosk0 α) =
      i₂ ≫ adj.homEquiv C (cosk0 M) (toCosk0 β) := by
    rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left,
      precomp_toCosk0, precomp_toCosk0, hcomm]
  obtain ⟨q, hq₁, hq₂⟩ := hlift _ _ hab
  let Φ : F.obj Q ⟶ cosk0 M := (adj.homEquiv Q (cosk0 M)).symm q
  have hΦ₁ : F.map j₁ ≫ Φ = toCosk0 α :=
    (adj.homEquiv B (cosk0 M)).injective
      (by rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, hq₁])
  have hΦ₂ : F.map j₂ ≫ Φ = toCosk0 β :=
    (adj.homEquiv C (cosk0 M)).injective
      (by rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, hq₂])
  refine ⟨fromCosk0 Φ, ?_, ?_⟩
  · change fromCosk0 (F.map j₁ ≫ Φ) = α
    rw [hΦ₁, fromCosk0_toCosk0]
  · change fromCosk0 (F.map j₂ ≫ Φ) = β
    rw [hΦ₂, fromCosk0_toCosk0]

private def arrowSCat : SCat.{u} where
  Obj := ULift.{u} Bool
  hom i j := discSSet (ULift.{u} (PLift (i.down ≤ j.down)))
  id i _ := ⟨⟨le_refl i.down⟩⟩
  id_map _ {_ _} _ := rfl
  comp _ f g := ⟨⟨le_trans f.down.down g.down.down⟩⟩
  comp_map {_ _ _ _ _} _ _ _ := rfl
  id_comp _ _ := rfl
  comp_id _ _ := rfl
  assoc _ _ _ _ := rfl

private def arrowObj {K : SCat.{u}} (x y : K.Obj) : ULift.{u} Bool → K.Obj
  | ⟨false⟩ => x
  | ⟨true⟩ => y

private def arrowTo (K : SCat.{u}) (x y : K.Obj) (σ : (K.hom x y).obj pt0) :
    arrowSCat.{u} ⟶ K where
  obj := arrowObj x y
  map {i j} :=
    match i, j with
    | ⟨false⟩, ⟨false⟩ =>
      { app := fun n => TypeCat.ofHom fun _ => K.id x n
        naturality := fun _ _ θ => congrArg TypeCat.ofHom (funext fun _ => (K.id_map x θ).symm) }
    | ⟨true⟩, ⟨true⟩ =>
      { app := fun n => TypeCat.ofHom fun _ => K.id y n
        naturality := fun _ _ θ => congrArg TypeCat.ofHom (funext fun _ => (K.id_map y θ).symm) }
    | ⟨false⟩, ⟨true⟩ =>
      { app := fun n => TypeCat.ofHom fun _ =>
          (K.hom x y).map (SimplexCategory.const (unop n) (SimplexCategory.mk 0) 0).op σ
        naturality := fun m n θ => congrArg TypeCat.ofHom (funext fun _ => by
          change (K.hom x y).map (SimplexCategory.const (unop n) (SimplexCategory.mk 0) 0).op σ =
            (K.hom x y).map θ
              ((K.hom x y).map (SimplexCategory.const (unop m) (SimplexCategory.mk 0) 0).op σ)
          rw [← Functor.map_comp_apply]
          exact congrArg (fun φ => (K.hom x y).map φ σ)
            (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
              (OrderHom.ext _ _ (funext fun _ => rfl))))) }
    | ⟨true⟩, ⟨false⟩ =>
      { app := fun _ => TypeCat.ofHom fun h => nomatch h.down.down
        naturality := fun _ _ _ => congrArg TypeCat.ofHom (funext fun h => nomatch h.down.down) }
  map_id i _ := by rcases i with ⟨false | true⟩ <;> rfl
  map_comp {i j k} n f g := by
    rcases i with ⟨false | true⟩ <;> rcases j with ⟨false | true⟩ <;> rcases k with ⟨false | true⟩
    · exact (K.id_comp n _).symm
    · exact (K.id_comp n _).symm
    · exact nomatch g.down.down
    · exact (K.comp_id n _).symm
    · exact nomatch f.down.down
    · exact nomatch f.down.down
    · exact nomatch g.down.down
    · exact (K.id_comp n _).symm

private lemma arrowTo_ev (K : SCat.{u}) (x y : K.Obj) (σ : (K.hom x y).obj pt0) :
    ((arrowTo K x y σ).map (x := ⟨false⟩) (y := ⟨true⟩)).app pt0 ⟨⟨Bool.false_le true⟩⟩ = σ := by
  have hid : (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0).op = 𝟙 pt0 :=
    Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => (Fin.eq_zero i).symm)))
  exact Eq.trans (congrArg (fun φ => (K.hom x y).map φ σ) hid)
    (ConcreteCategory.congr_hom ((K.hom x y).map_id pt0) σ)

private lemma arrowTo_comp {K L : SCat.{u}} (x y : K.Obj) (σ : (K.hom x y).obj pt0) (Θ : K ⟶ L) :
    arrowTo K x y σ ≫ Θ = arrowTo L (Θ.obj x) (Θ.obj y) (Θ.map.app pt0 σ) := by
  refine sfunctor_ext (funext fun i => by rcases i with ⟨false | true⟩ <;> rfl) fun i j => ?_
  rcases i with ⟨false | true⟩ <;> rcases j with ⟨false | true⟩
  · exact heq_of_eq (NatTrans.ext (funext fun n =>
      congrArg TypeCat.ofHom (funext fun _ => Θ.map_id x n)))
  · exact heq_of_eq (NatTrans.ext (funext fun n => congrArg TypeCat.ofHom (funext fun _ =>
      ConcreteCategory.congr_hom (Θ.map.naturality
        (SimplexCategory.const (unop n) (SimplexCategory.mk 0) 0).op) σ)))
  · exact heq_of_eq (NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun h =>
      nomatch h.down.down)))
  · exact heq_of_eq (NatTrans.ext (funext fun n =>
      congrArg TypeCat.ofHom (funext fun _ => Θ.map_id y n)))

private lemma ev0_prod_sep_of_rightAdj {F : RCat.{u} ⥤ SCat.{u}} {G : SCat.{u} ⥤ RCat.{u}}
    (adj : G ⊣ F) {P B C : RCat.{u}} (fst : P ⟶ B) (snd : P ⟶ C)
    (hsep : ∀ {R : RCat.{u}} (g₁ g₂ : R ⟶ P),
      g₁ ≫ fst = g₂ ≫ fst → g₁ ≫ snd = g₂ ≫ snd → g₁ = g₂)
    {p q : (F.obj P).Obj} (σ₁ σ₂ : ((F.obj P).hom p q).obj pt0)
    (h₁ : (F.map fst).map.app pt0 σ₁ = (F.map fst).map.app pt0 σ₂)
    (h₂ : (F.map snd).map.app pt0 σ₁ = (F.map snd).map.app pt0 σ₂) : σ₁ = σ₂ := by
  have hg : (adj.homEquiv arrowSCat.{u} P).symm (arrowTo (F.obj P) p q σ₁) =
      (adj.homEquiv arrowSCat.{u} P).symm (arrowTo (F.obj P) p q σ₂) := by
    apply hsep
    · rw [← Adjunction.homEquiv_naturality_right_symm,
        ← Adjunction.homEquiv_naturality_right_symm, arrowTo_comp, arrowTo_comp, h₁]
    · rw [← Adjunction.homEquiv_naturality_right_symm,
        ← Adjunction.homEquiv_naturality_right_symm, arrowTo_comp, arrowTo_comp, h₂]
  have hΦ : arrowTo (F.obj P) p q σ₁ = arrowTo (F.obj P) p q σ₂ :=
    (adj.homEquiv arrowSCat.{u} P).symm.injective hg
  have hev : ∀ Φ : arrowSCat.{u} ⟶ F.obj P, Φ = arrowTo (F.obj P) p q σ₂ →
      HEq ((Φ.map (x := ⟨false⟩) (y := ⟨true⟩)).app pt0 ⟨⟨Bool.false_le true⟩⟩) σ₂ := by
    rintro _ rfl
    exact heq_of_eq (arrowTo_ev (F.obj P) p q σ₂)
  exact (arrowTo_ev (F.obj P) p q σ₁).symm.trans (eq_of_heq (hev _ hΦ))

/-! ## Section 2: Finite relative posets, pushouts, and binary products -/

private lemma relFunctor_ext {A B : RCat.{u}} {F G : RelFunctor A B}
    (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F; cases G; cases h; rfl

private def finRel (n : ℕ) (we : Fin (n + 1) → Fin (n + 1) → Prop)
    (hrefl : ∀ i, we i i) (htrans : ∀ {i j k}, we i j → we j k → we i k) : RCat.{u} where
  Obj := ULift.{u} (Fin (n + 1))
  cat :=
    { Hom := fun i j => ULift.{u} (PLift (i.down ≤ j.down))
      id := fun i => ⟨⟨le_refl i.down⟩⟩
      comp := fun f g => ⟨⟨le_trans f.down.down g.down.down⟩⟩
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  we i j _ := we i.down j.down
  we_id i := hrefl i.down
  we_comp h₁ h₂ := htrans h₁ h₂

private abbrev minRel (n : ℕ) : RCat.{u} :=
  finRel n (· = ·) (fun _ => rfl) fun h₁ h₂ => h₁.trans h₂

private abbrev maxRel (n : ℕ) : RCat.{u} :=
  finRel n (· ≤ ·) le_refl fun h₁ h₂ => le_trans h₁ h₂

private abbrev relP : RCat.{u} :=
  finRel 2 (fun i j => i = j ∨ (i ≤ j ∧ j = 2)) (fun _ => Or.inl rfl)
    (by
      rintro i j k (rfl | ⟨hij, rfl⟩) (rfl | ⟨hjk, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hjk, rfl⟩
      · exact Or.inr ⟨hij, rfl⟩
      · exact Or.inr ⟨le_trans hij hjk, rfl⟩)

private def finHom {m n : ℕ} {w₁ : Fin (m + 1) → Fin (m + 1) → Prop} {r₁ t₁}
    {w₂ : Fin (n + 1) → Fin (n + 1) → Prop} {r₂ t₂} (f : Fin (m + 1) →o Fin (n + 1))
    (hw : ∀ {i j}, w₁ i j → w₂ (f i) (f j)) :
    finRel.{u} m w₁ r₁ t₁ ⟶ finRel.{u} n w₂ r₂ t₂ where
  toFunctor :=
    { obj := fun i => ⟨f i.down⟩
      map := fun h => ⟨⟨f.monotone h.down.down⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_we h := hw h

private def incl01 : minRel.{u} 1 ⟶ minRel.{u} 2 :=
  finHom ⟨Fin.castSucc, fun _ _ h => h⟩ (congrArg Fin.castSucc)

private def incl12 : minRel.{u} 1 ⟶ minRel.{u} 2 :=
  finHom ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩ (congrArg Fin.succ)

private lemma f3_01 : (0 : Fin 3) ≤ 1 := Fin.le_iff_val_le_val.2 (by omega)
private lemma f3_12 : (1 : Fin 3) ≤ 2 := Fin.le_iff_val_le_val.2 (by omega)
private lemma f3_02 : (0 : Fin 3) ≤ 2 := Fin.le_iff_val_le_val.2 (by omega)

private lemma minRel2_joint_epi {R : RCat.{u}} (q₁ q₂ : minRel.{u} 2 ⟶ R)
    (h₁ : incl01 ≫ q₁ = incl01 ≫ q₂) (h₂ : incl12 ≫ q₁ = incl12 ≫ q₂) : q₁ = q₂ := by
  apply relFunctor_ext
  have ho : ∀ x : (minRel.{u} 2).Obj, q₁.toFunctor.obj x = q₂.toFunctor.obj x := by
    rintro ⟨i⟩
    fin_cases i
    · exact congrArg (fun H : minRel.{u} 1 ⟶ R => H.toFunctor.obj ⟨0⟩) h₁
    · exact congrArg (fun H : minRel.{u} 1 ⟶ R => H.toFunctor.obj ⟨1⟩) h₁
    · exact congrArg (fun H : minRel.{u} 1 ⟶ R => H.toFunctor.obj ⟨1⟩) h₂
  have h01 : q₁.toFunctor.map (X := ⟨0⟩) (Y := ⟨1⟩) ⟨⟨f3_01⟩⟩ =
      eqToHom (ho ⟨0⟩) ≫ q₂.toFunctor.map (X := ⟨0⟩) (Y := ⟨1⟩) ⟨⟨f3_01⟩⟩ ≫
        eqToHom (ho ⟨1⟩).symm :=
    Functor.congr_hom (congrArg RelFunctor.toFunctor h₁) (X := ⟨0⟩) (Y := ⟨1⟩) ⟨⟨Fin.zero_le 1⟩⟩
  have h12 : q₁.toFunctor.map (X := ⟨1⟩) (Y := ⟨2⟩) ⟨⟨f3_12⟩⟩ =
      eqToHom (ho ⟨1⟩) ≫ q₂.toFunctor.map (X := ⟨1⟩) (Y := ⟨2⟩) ⟨⟨f3_12⟩⟩ ≫
        eqToHom (ho ⟨2⟩).symm :=
    Functor.congr_hom (congrArg RelFunctor.toFunctor h₂) (X := ⟨0⟩) (Y := ⟨1⟩) ⟨⟨Fin.zero_le 1⟩⟩
  have hid : ∀ i : (minRel.{u} 2).Obj,
      q₁.toFunctor.map (𝟙 i) = eqToHom (ho i) ≫ q₂.toFunctor.map (𝟙 i) ≫ eqToHom (ho i).symm :=
    fun i => by rw [q₁.toFunctor.map_id, q₂.toFunctor.map_id, Category.id_comp, eqToHom_trans,
      eqToHom_refl]
  refine CategoryTheory.Functor.ext ho ?_
  rintro ⟨i⟩ ⟨j⟩ f
  have hle : i.1 ≤ j.1 := f.down.down
  fin_cases i <;> fin_cases j
  · exact hid ⟨0⟩
  · exact h01
  · let e01 : (⟨0⟩ : (minRel.{u} 2).Obj) ⟶ ⟨1⟩ := ⟨⟨f3_01⟩⟩
    let e12 : (⟨1⟩ : (minRel.{u} 2).Obj) ⟶ ⟨2⟩ := ⟨⟨f3_12⟩⟩
    have hc : q₁.toFunctor.map e01 ≫ q₁.toFunctor.map e12 =
        eqToHom (ho ⟨0⟩) ≫ (q₂.toFunctor.map e01 ≫ q₂.toFunctor.map e12) ≫
          eqToHom (ho ⟨2⟩).symm := by
      rw [h01, h12]
      have hmid : ∀ {a b c d e₁ e₂ : R.Obj} (h₁ : a = b) (h₂ : c = d) (h₃ : e₁ = e₂)
          (u : b ⟶ c) (v : c ⟶ e₁),
          (eqToHom h₁ ≫ u ≫ eqToHom h₂) ≫ (eqToHom h₂.symm ≫ v ≫ eqToHom h₃) =
            eqToHom h₁ ≫ (u ≫ v) ≫ eqToHom h₃ := by
        rintro _ _ _ _ _ _ rfl rfl rfl u v
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact hmid (ho ⟨0⟩) (ho ⟨1⟩).symm (ho ⟨2⟩).symm _ _
    exact Eq.trans (q₁.toFunctor.map_comp e01 e12)
      (Eq.trans hc (congrArg (fun t => eqToHom (ho ⟨0⟩) ≫ t ≫ eqToHom (ho ⟨2⟩).symm)
        (q₂.toFunctor.map_comp e01 e12).symm))
  · simp at hle
  · exact hid ⟨1⟩
  · exact h12
  · simp at hle
  · simp at hle
  · exact hid ⟨2⟩

private def kToP : minRel.{u} 1 ⟶ relP.{u} :=
  finHom ⟨Fin.castSucc, fun _ _ h => h⟩ fun h => Or.inl (congrArg Fin.castSucc h)

private def kToW1 : minRel.{u} 1 ⟶ maxRel.{u} 1 :=
  finHom OrderHom.id le_of_eq

private def jPToW2 : relP.{u} ⟶ maxRel.{u} 2 :=
  finHom OrderHom.id (by rintro i _ (rfl | ⟨h, _⟩); exacts [le_refl i, h])

private def jW1ToW2 : maxRel.{u} 1 ⟶ maxRel.{u} 2 :=
  finHom ⟨Fin.castSucc, fun _ _ h => h⟩ fun h => h

private lemma w2_pushout_lift {R : RCat.{u}} (b : relP.{u} ⟶ R) (c : maxRel.{u} 1 ⟶ R)
    (h : kToP ≫ b = kToW1 ≫ c) :
    ∃ q : maxRel.{u} 2 ⟶ R, jPToW2 ≫ q = b ∧ jW1ToW2 ≫ q = c := by
  have weEq : ∀ {x y : R.Obj} (hxy : x = y), R.we (eqToHom hxy) := by
    rintro x _ rfl; exact R.we_id x
  refine ⟨{ toFunctor := b.toFunctor, map_we := ?_ }, rfl,
    relFunctor_ext (show jW1ToW2.toFunctor ⋙ b.toFunctor = c.toFunctor from
      congrArg RelFunctor.toFunctor h)⟩
  rintro ⟨i⟩ ⟨j⟩ f hwe
  have hle : i.1 ≤ j.1 := hwe
  fin_cases i <;> fin_cases j
  · exact b.map_we (f := f) (Or.inl rfl)
  · have ho0 : b.toFunctor.obj ⟨0⟩ = c.toFunctor.obj ⟨0⟩ :=
      congrArg (fun H : minRel.{u} 1 ⟶ R => H.toFunctor.obj ⟨0⟩) h
    have ho1 : b.toFunctor.obj ⟨1⟩ = c.toFunctor.obj ⟨1⟩ :=
      congrArg (fun H : minRel.{u} 1 ⟶ R => H.toFunctor.obj ⟨1⟩) h
    have hm : b.toFunctor.map f =
        eqToHom ho0 ≫ c.toFunctor.map (X := ⟨0⟩) (Y := ⟨1⟩) ⟨⟨Fin.zero_le 1⟩⟩ ≫
          eqToHom ho1.symm :=
      Functor.congr_hom (congrArg RelFunctor.toFunctor h) (X := ⟨0⟩) (Y := ⟨1⟩) ⟨⟨Fin.zero_le 1⟩⟩
    rw [hm]
    exact R.we_comp (weEq ho0)
      (R.we_comp (c.map_we (show (0 : Fin 2) ≤ 1 from Fin.zero_le 1)) (weEq ho1.symm))
  · exact b.map_we (f := f) (Or.inr ⟨f3_02, rfl⟩)
  · simp at hle
  · exact b.map_we (f := f) (Or.inl rfl)
  · exact b.map_we (f := f) (Or.inr ⟨f3_12, rfl⟩)
  · simp at hle
  · simp at hle
  · exact b.map_we (f := f) (Or.inl rfl)

private def relProd (B C : RCat.{u}) : RCat.{u} where
  Obj := B.Obj × C.Obj
  cat :=
    { Hom := fun x y => (x.1 ⟶ y.1) × (x.2 ⟶ y.2)
      id := fun x => (𝟙 x.1, 𝟙 x.2)
      comp := fun f g => (f.1 ≫ g.1, f.2 ≫ g.2)
      id_comp := fun _ => Prod.ext (Category.id_comp _) (Category.id_comp _)
      comp_id := fun _ => Prod.ext (Category.comp_id _) (Category.comp_id _)
      assoc := fun _ _ _ => Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _) }
  we _ _ f := B.we f.1 ∧ C.we f.2
  we_id x := ⟨B.we_id x.1, C.we_id x.2⟩
  we_comp h₁ h₂ := ⟨B.we_comp h₁.1 h₂.1, C.we_comp h₁.2 h₂.2⟩

private def relFst (B C : RCat.{u}) : relProd B C ⟶ B where
  toFunctor :=
    { obj := Prod.fst, map := Prod.fst, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  map_we h := h.1

private def relSnd (B C : RCat.{u}) : relProd B C ⟶ C where
  toFunctor :=
    { obj := Prod.snd, map := Prod.snd, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  map_we h := h.2

private lemma prod_eqToHom {B C : RCat.{u}} {x y : (relProd B C).Obj} (h : x = y) :
    (eqToHom h : x ⟶ y) = (eqToHom (congrArg Prod.fst h), eqToHom (congrArg Prod.snd h)) := by
  cases h; rfl

private lemma relProd_sep {B C R : RCat.{u}} (g₁ g₂ : R ⟶ relProd B C)
    (h₁ : g₁ ≫ relFst B C = g₂ ≫ relFst B C) (h₂ : g₁ ≫ relSnd B C = g₂ ≫ relSnd B C) :
    g₁ = g₂ := by
  apply relFunctor_ext
  have ho : ∀ x : R.Obj, g₁.toFunctor.obj x = g₂.toFunctor.obj x := fun x =>
    Prod.ext (congrArg (fun H : R ⟶ B => H.toFunctor.obj x) h₁)
      (congrArg (fun H : R ⟶ C => H.toFunctor.obj x) h₂)
  refine CategoryTheory.Functor.ext ho fun x y f => ?_
  rw [prod_eqToHom (ho x), prod_eqToHom (ho y).symm]
  exact Prod.ext (Functor.congr_hom (congrArg RelFunctor.toFunctor h₁) f)
    (Functor.congr_hom (congrArg RelFunctor.toFunctor h₂) f)

/-! ## Section 3: Standard simplicial localization `L` is neither left nor right adjoint -/

private def evalBarNE {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) {x y : C.Obj} :
    RawBarNE C 0 x y → (obj x ⟶ obj y)
  | .single f => φ f
  | .cons f _ p => φ f ≫ evalBarNE obj φ p

private def evalBarRaw {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) :
    ∀ {x y : C.Obj}, RawBar C 0 x y → (obj x ⟶ obj y)
  | _, _, .nil x => 𝟙 (obj x)
  | _, _, .ne p => evalBarNE obj φ p

private def evalBar {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) (hid : ∀ x, φ (𝟙 x) = 𝟙 (obj x))
    {x y : C.Obj} : BarHom C 0 x y → (obj x ⟶ obj y) :=
  Quot.lift (evalBarRaw obj φ) (by
    intro a b hs
    cases hs with
    | single_id => exact hid _
    | head_id _ rest =>
      exact Eq.trans (congrArg (· ≫ evalBarNE obj φ rest) (hid _)) (Category.id_comp _)
    | of_ne h =>
      change evalBarNE obj φ _ = evalBarNE obj φ _
      induction h with
      | tail_id f _ => simp [evalBarNE, hid]
      | mid_id f _ _ _ => simp [evalBarNE, hid]
      | cong_tail f _ _ ih => exact congrArg (φ f ≫ ·) ih)

private lemma evalBar_comp {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) (hid : ∀ x, φ (𝟙 x) = 𝟙 (obj x))
    {x y z : C.Obj} (p : BarHom C 0 x y) (q : BarHom C 0 y z) :
    evalBar obj φ hid (BarHom.comp p q) = evalBar obj φ hid p ≫ evalBar obj φ hid q := by
  refine Quot.inductionOn p fun p => Quot.inductionOn q fun q => ?_
  cases p with
  | nil => exact (Category.id_comp _).symm
  | ne p =>
    cases q with
    | nil => exact (Category.comp_id _).symm
    | ne q =>
      change evalBarNE obj φ (p.appendAt 0 q) = evalBarNE obj φ p ≫ evalBarNE obj φ q
      induction p with
      | single _ => rfl
      | cons g _ rest ih =>
        exact Eq.trans (congrArg (φ g ≫ ·)
          (ih (Quot.mk _ (.ne rest)) (Quot.mk _ (.ne q)) q))
          (Category.assoc (φ g) (evalBarNE obj φ rest) (evalBarNE obj φ q)).symm

private lemma evalBar_we {C : RCat.{u}}
    (hmin : ∀ {x y : C.Obj} (f : x ⟶ y), C.we f → ∃ h : x = y, f = eqToHom h)
    {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) (hid : ∀ x, φ (𝟙 x) = 𝟙 (obj x))
    {x y : C.Obj} (w : BarHom C 0 x y) (hw : (barRelCat C 0).we w) :
    ∃ h : obj x = obj y, evalBar obj φ hid w = eqToHom h := by
  rcases hw with ⟨c, hc, rfl⟩
  cases c with
  | nil => exact ⟨rfl, rfl⟩
  | ne p =>
    change ∃ h : obj _ = obj _, evalBarNE obj φ p = eqToHom h
    induction p with
    | single f =>
      obtain ⟨rfl, rfl⟩ := hmin f hc
      exact ⟨rfl, hid _⟩
    | cons f _ _ ih =>
      obtain ⟨rfl, rfl⟩ := hmin f hc.1
      obtain ⟨h₂, e₂⟩ := ih hc.2
      exact ⟨h₂, by change φ (𝟙 _) ≫ _ = _; rw [hid, Category.id_comp, e₂]⟩

private def evalZigStd {C : RCat.{u}}
    (hmin : ∀ {x y : C.Obj} (f : x ⟶ y), C.we f → ∃ h : x = y, f = eqToHom h)
    {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) (hid : ∀ x, φ (𝟙 x) = 𝟙 (obj x)) :
    ∀ {x y : C.Obj}, LocZig (barRelCat C 0) x y → (obj x ⟶ obj y)
  | _, _, .nil x => 𝟙 (obj x)
  | _, _, .fwd f p => evalBar obj φ hid f ≫ evalZigStd hmin obj φ hid p
  | _, _, .bwd w hw p =>
    eqToHom (evalBar_we hmin obj φ hid w hw).1.symm ≫ evalZigStd hmin obj φ hid p

private lemma evalZigStd_step {C : RCat.{u}}
    (hmin : ∀ {x y : C.Obj} (f : x ⟶ y), C.we f → ∃ h : x = y, f = eqToHom h)
    {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) (hid : ∀ x, φ (𝟙 x) = 𝟙 (obj x))
    {x y : (barRelCat C 0).Obj} {p₁ p₂ : LocZig (barRelCat C 0) x y} (hs : LocStep p₁ p₂) :
    evalZigStd hmin obj φ hid p₁ = evalZigStd hmin obj φ hid p₂ := by
  induction hs with
  | fwd_id => exact Category.id_comp _
  | fwd_comp f g p =>
    exact Eq.trans (Category.assoc (evalBar obj φ hid f) (evalBar obj φ hid g)
      (evalZigStd hmin obj φ hid p)).symm
      (congrArg (· ≫ evalZigStd hmin obj φ hid p) (evalBar_comp obj φ hid f g).symm)
  | fwd_bwd w hw p =>
    obtain ⟨h, eh⟩ := evalBar_we hmin obj φ hid w hw
    simp [evalZigStd, eh]
  | bwd_fwd w hw p =>
    obtain ⟨h, eh⟩ := evalBar_we hmin obj φ hid w hw
    simp [evalZigStd, eh]
  | cong_fwd _ _ ih => exact congrArg (_ ≫ ·) ih
  | cong_bwd _ _ _ ih => exact congrArg (_ ≫ ·) ih

private def liftStd0 {C : RCat.{u}}
    (hmin : ∀ {x y : C.Obj} (f : x ⟶ y), C.we f → ∃ h : x = y, f = eqToHom h)
    {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) (hid : ∀ x, φ (𝟙 x) = 𝟙 (obj x)) :
    Ev0 (stdSimplicialLocalization.{u}.obj C) ⥤ M where
  obj x := obj x.of
  map := Quot.lift (evalZigStd hmin obj φ hid) (fun _ _ h => evalZigStd_step hmin obj φ hid h)
  map_id _ := rfl
  map_comp := fun {x y z} => Quot.ind fun p => Quot.ind fun q => by
    have hcomp : ∀ {a b c : (barRelCat C 0).Obj} (p : LocZig (barRelCat C 0) a b)
        (q : LocZig (barRelCat C 0) b c),
        evalZigStd hmin obj φ hid (p.append q) =
          evalZigStd hmin obj φ hid p ≫ evalZigStd hmin obj φ hid q := by
      intro a b c p q
      induction p with
      | nil => exact (Category.id_comp _).symm
      | fwd _ _ ih => simp [LocZig.append, evalZigStd, ih, Category.assoc]
      | bwd _ _ _ ih => simp [LocZig.append, evalZigStd, ih, Category.assoc]
    exact hcomp (a := x.of) (b := y.of) (c := z.of) p q

private lemma minRel_isMin (n : ℕ) {x y : (minRel.{u} n).Obj} (f : x ⟶ y)
    (hw : (minRel.{u} n).we f) : ∃ h : x = y, f = eqToHom h :=
  ⟨congrArg ULift.up hw, by cases x; cases y; cases (hw : _ = _); rfl⟩

private lemma std_precomp_lift {B C : RCat.{u}} (F : B ⟶ C)
    (hminB : ∀ {x y : B.Obj} (f : x ⟶ y), B.we f → ∃ h : x = y, f = eqToHom h)
    (hminC : ∀ {x y : C.Obj} (f : x ⟶ y), C.we f → ∃ h : x = y, f = eqToHom h)
    {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φ : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y)) (hid : ∀ x, φ (𝟙 x) = 𝟙 (obj x)) :
    ev0Map (stdSimplicialLocalization.{u}.map F) ⋙ liftStd0 hminC obj φ hid =
      liftStd0 hminB (fun x => obj (F.toFunctor.obj x)) (fun f => φ (F.toFunctor.map f))
        (fun x => by rw [F.toFunctor.map_id, hid]) := by
  let hidB : ∀ x : B.Obj, φ (F.toFunctor.map (𝟙 x)) = 𝟙 (obj (F.toFunctor.obj x)) :=
    fun x => by rw [F.toFunctor.map_id, hid]
  have hbar : ∀ {a b : B.Obj} (c : BarHom B 0 a b),
      evalBar obj φ hid ((barRelMap F 0).toFunctor.map c) =
        evalBar (fun x => obj (F.toFunctor.obj x)) (fun f => φ (F.toFunctor.map f)) hidB c := by
    intro a b c
    refine Quot.inductionOn c fun c => ?_
    cases c with
    | nil => rfl
    | ne p =>
      induction p with
      | single _ => rfl
      | cons g _ rest ih =>
        exact congrArg (φ (F.toFunctor.map g) ≫ ·) (ih (Quot.mk _ (.ne rest)))
  have hzig : ∀ {a b : (barRelCat B 0).Obj} (z : LocZig (barRelCat B 0) a b),
      evalZigStd hminC obj φ hid (z.mapRel (barRelMap F 0)) =
        evalZigStd hminB (fun x => obj (F.toFunctor.obj x))
          (fun f => φ (F.toFunctor.map f)) hidB z := by
    intro a b z
    induction z with
    | nil => rfl
    | fwd f rest ih =>
      exact Eq.trans (congrArg (· ≫ evalZigStd hminC obj φ hid (rest.mapRel (barRelMap F 0)))
        (hbar f)) (congrArg _ ih)
    | bwd w hw _ ih =>
      obtain ⟨hB, _⟩ := evalBar_we hminB (fun x => obj (F.toFunctor.obj x))
        (fun f => φ (F.toFunctor.map f)) hidB w hw
      exact congrArg (eqToHom hB.symm ≫ ·) ih
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y => Quot.ind fun z => ?_
  exact Eq.trans (hzig (a := x.of) (b := y.of) z)
    (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _)))

private structure TriObj where
  val : ULift.{u} (Fin 3)

private instance instCatTriObj : SmallCategory TriObj.{u} where
  Hom x y := ULift.{u} {b : Bool // x.val.down ≤ y.val.down ∧ (x.val.down = y.val.down → b = true)}
  id x := ⟨⟨true, le_refl _, fun _ => rfl⟩⟩
  comp {x y z} f g :=
    ⟨⟨if x.val.down = y.val.down then g.down.1
      else if y.val.down = z.val.down then f.down.1 else false,
      le_trans f.down.2.1 g.down.2.1,
      fun hxz => by
        have hxy : x.val.down = y.val.down := le_antisymm f.down.2.1 (hxz ▸ g.down.2.1)
        rw [if_pos hxy]
        exact g.down.2.2 (hxy.symm.trans hxz)⟩⟩
  id_comp _ := congrArg ULift.up (Subtype.ext (if_pos rfl))
  comp_id {x y} f := congrArg ULift.up (Subtype.ext (by
    change (if x.val.down = y.val.down then true
      else if y.val.down = y.val.down then f.down.1 else false) = f.down.1
    by_cases h : x.val.down = y.val.down
    · rw [if_pos h, f.down.2.2 h]
    · rw [if_neg h, if_pos rfl]))
  assoc {w x y z} f g h := congrArg ULift.up (Subtype.ext (by
    change (if w.val.down = y.val.down then h.down.1
        else if y.val.down = z.val.down then
          (if w.val.down = x.val.down then g.down.1
            else if x.val.down = y.val.down then f.down.1 else false)
        else false) =
      (if w.val.down = x.val.down then
          (if x.val.down = y.val.down then h.down.1
            else if y.val.down = z.val.down then g.down.1 else false)
        else if x.val.down = z.val.down then f.down.1 else false)
    have hwx : w.val.down ≤ x.val.down := f.down.2.1
    have hxy : x.val.down ≤ y.val.down := g.down.2.1
    have hyz : y.val.down ≤ z.val.down := h.down.2.1
    by_cases e₁ : w.val.down = x.val.down
    · by_cases e₂ : x.val.down = y.val.down
      · rw [if_pos (Eq.trans e₁ e₂), if_pos e₁, if_pos e₂]
      · have hwy : w.val.down ≠ y.val.down := fun hc => e₂ (Eq.trans (Eq.symm e₁) hc)
        rw [if_neg hwy, if_pos e₁, if_pos e₁, if_neg e₂]
    · have hwy : w.val.down ≠ y.val.down := fun hc => e₁ (le_antisymm hwx (hc ▸ hxy))
      rw [if_neg hwy, if_neg e₁, if_neg e₁]
      by_cases e₂ : x.val.down = y.val.down
      · by_cases e₃ : y.val.down = z.val.down
        · rw [if_pos e₃, if_pos e₂, if_pos (Eq.trans e₂ e₃)]
        · have hxz : x.val.down ≠ z.val.down := fun hc => e₃ (Eq.trans (Eq.symm e₂) hc)
          rw [if_neg e₃, if_neg hxz]
      · have hxz : x.val.down ≠ z.val.down := fun hc => e₂ (le_antisymm hxy (hc ▸ hyz))
        rw [if_neg e₂, if_neg hxz, ite_self]))

private lemma std_not_leftAdj {G : SCat.{u} ⥤ RCat.{u}}
    (adj : stdSimplicialLocalization.{u} ⊣ G) : False := by
  let mkPhi (tag : Bool) : ∀ {x y : (minRel.{u} 2).Obj},
      (x ⟶ y) → ((⟨x⟩ : TriObj.{u}) ⟶ ⟨y⟩) := fun {x y} f =>
    ⟨⟨if x.down = 0 ∧ y.down = 2 then tag else true, f.down.down,
      fun h => if_neg fun hc => by have := hc.1.symm.trans (h.trans hc.2); simp at this⟩⟩
  have hid : ∀ (tag : Bool) (x : (minRel.{u} 2).Obj),
      mkPhi tag (𝟙 x) = 𝟙 (⟨x⟩ : TriObj.{u}) := fun _ x =>
    congrArg ULift.up (Subtype.ext (if_neg fun hc => by
      have := hc.1.symm.trans hc.2; simp at this))
  let γ₁ := liftStd0 (minRel_isMin 2) (fun x => (⟨x⟩ : TriObj.{u})) (mkPhi false) (hid false)
  let γ₂ := liftStd0 (minRel_isMin 2) (fun x => (⟨x⟩ : TriObj.{u})) (mkPhi true) (hid true)
  have h01 : ev0Map (stdSimplicialLocalization.{u}.map incl01) ⋙ γ₁ =
      ev0Map (stdSimplicialLocalization.{u}.map incl01) ⋙ γ₂ := by
    rw [std_precomp_lift incl01 (minRel_isMin 1) (minRel_isMin 2),
      std_precomp_lift incl01 (minRel_isMin 1) (minRel_isMin 2)]
    have hφ : (fun {x y : (minRel.{u} 1).Obj} (f : x ⟶ y) => mkPhi false (incl01.toFunctor.map f)) =
        (fun {x y : (minRel.{u} 1).Obj} (f : x ⟶ y) => mkPhi true (incl01.toFunctor.map f)) := by
      funext ⟨i⟩ ⟨j⟩ _
      refine congrArg ULift.up (Subtype.ext ?_)
      have hne : ¬ (i.castSucc = (0 : Fin 3) ∧ j.castSucc = (2 : Fin 3)) := by
        rintro ⟨_, hj⟩; fin_cases j <;> simp at hj
      exact (if_neg (t := false) hne).trans (if_neg (t := true) hne).symm
    simp only [hφ]
  have h12 : ev0Map (stdSimplicialLocalization.{u}.map incl12) ⋙ γ₁ =
      ev0Map (stdSimplicialLocalization.{u}.map incl12) ⋙ γ₂ := by
    rw [std_precomp_lift incl12 (minRel_isMin 1) (minRel_isMin 2),
      std_precomp_lift incl12 (minRel_isMin 1) (minRel_isMin 2)]
    have hφ : (fun {x y : (minRel.{u} 1).Obj} (f : x ⟶ y) => mkPhi false (incl12.toFunctor.map f)) =
        (fun {x y : (minRel.{u} 1).Obj} (f : x ⟶ y) => mkPhi true (incl12.toFunctor.map f)) := by
      funext ⟨i⟩ ⟨j⟩ _
      refine congrArg ULift.up (Subtype.ext ?_)
      have hne : ¬ (i.succ = (0 : Fin 3) ∧ j.succ = (2 : Fin 3)) := by
        rintro ⟨hi, _⟩; fin_cases i <;> simp at hi
      exact (if_neg (t := false) hne).trans (if_neg (t := true) hne).symm
    simp only [hφ]
  have heq : γ₁ = γ₂ :=
    ev0_joint_epi_of_leftAdj adj incl01 incl12 minRel2_joint_epi γ₁ γ₂ h01 h12
  let e02 : (⟨0⟩ : (minRel.{u} 2).Obj) ⟶ ⟨2⟩ := ⟨⟨f3_02⟩⟩
  let σ : (⟨⟨0⟩⟩ : Ev0 (stdSimplicialLocalization.{u}.obj (minRel.{u} 2))) ⟶ ⟨⟨2⟩⟩ :=
    Quot.mk _ (.fwd (Quot.mk _ (.ne (.single e02)))
      (.nil (R := barRelCat (minRel.{u} 2) 0) (ULift.up 2)))
  have hval : (γ₁.map σ).down.1 = (γ₂.map σ).down.1 := by rw [heq]
  have h₁ : (γ₁.map σ).down.1 = false := rfl
  have h₂ : (γ₂.map σ).down.1 = true := rfl
  rw [h₁, h₂] at hval
  cases hval

private structure NatMon where
  unit : PUnit.{u + 1}

private instance instCatNatMon : SmallCategory NatMon.{u} where
  Hom _ _ := ULift.{u} ℕ
  id _ := ⟨0⟩
  comp a b := ⟨a.down + b.down⟩
  id_comp a := congrArg ULift.up (Nat.zero_add a.down)
  comp_id a := congrArg ULift.up (Nat.add_zero a.down)
  assoc a b c := congrArg ULift.up (Nat.add_assoc a.down b.down c.down)

private lemma std_not_rightAdj {G : SCat.{u} ⥤ RCat.{u}}
    (adj : G ⊣ stdSimplicialLocalization.{u}) : False := by
  let P : RCat.{u} := relProd (minRel.{u} 1) (minRel.{u} 1)
  have hminP : ∀ {x y : P.Obj} (f : x ⟶ y), P.we f → ∃ h : x = y, f = eqToHom h := by
    intro x y f hw
    rcases x with ⟨⟨a₁⟩, ⟨a₂⟩⟩; rcases y with ⟨⟨b₁⟩, ⟨b₂⟩⟩
    obtain rfl : a₁ = b₁ := hw.1; obtain rfl : a₂ = b₂ := hw.2
    exact ⟨rfl, rfl⟩
  let e : (⟨0⟩ : (minRel.{u} 1).Obj) ⟶ ⟨1⟩ := ⟨⟨Fin.zero_le 1⟩⟩
  let p00 : P.Obj := (⟨0⟩, ⟨0⟩)
  let p10 : P.Obj := (⟨1⟩, ⟨0⟩)
  let p11 : P.Obj := (⟨1⟩, ⟨1⟩)
  let fdiag : p00 ⟶ p11 := (e, e)
  let fh : p00 ⟶ p10 := (e, 𝟙 (⟨0⟩ : (minRel.{u} 1).Obj))
  let fv : p10 ⟶ p11 := (𝟙 (⟨1⟩ : (minRel.{u} 1).Obj), e)
  let σ₁ : ((stdSimplicialLocalization.{u}.obj P).hom p00 p11).obj pt0 :=
    Quot.mk _ (.fwd (Quot.mk _ (.ne (.single fdiag))) (.nil (R := barRelCat P 0) p11))
  let σ₂ : ((stdSimplicialLocalization.{u}.obj P).hom p00 p11).obj pt0 :=
    Quot.mk _ (.fwd (Quot.mk _ (.ne (.cons fh 0 (.single fv)))) (.nil (R := barRelCat P 0) p11))
  have hp1 : (stdSimplicialLocalization.{u}.map (relFst _ _)).map.app pt0 σ₁ =
      (stdSimplicialLocalization.{u}.map (relFst _ _)).map.app pt0 σ₂ :=
    congrArg (fun b => Quot.mk LocStep (.fwd b
      (.nil (R := barRelCat (minRel.{u} 1) 0) (ULift.up 1))))
      (Eq.symm (Quot.sound (RawBarStep.of_ne
        (RawBarNEStep.tail_id (C := minRel.{u} 1) e 0))))
  have hp2 : (stdSimplicialLocalization.{u}.map (relSnd _ _)).map.app pt0 σ₁ =
      (stdSimplicialLocalization.{u}.map (relSnd _ _)).map.app pt0 σ₂ :=
    congrArg (fun b => Quot.mk LocStep (.fwd b
      (.nil (R := barRelCat (minRel.{u} 1) 0) (ULift.up 1))))
      (Eq.symm (Quot.sound (RawBarStep.head_id (C := minRel.{u} 1) 0 (.single e))))
  have heq : σ₁ = σ₂ :=
    ev0_prod_sep_of_rightAdj adj (relFst _ _) (relSnd _ _) relProd_sep σ₁ σ₂ hp1 hp2
  let Ψ := liftStd0 hminP (fun _ => (⟨.unit⟩ : NatMon.{u}))
    (fun {x y} _ =>
      if x.1.down = y.1.down ∧ x.2.down = y.2.down then ULift.up 0 else ULift.up 1)
    (fun _ => if_pos (And.intro rfl rfl))
  have hval : (Ψ.map (X := ⟨p00⟩) (Y := ⟨p11⟩) σ₁).down =
      (Ψ.map (X := ⟨p00⟩) (Y := ⟨p11⟩) σ₂).down := congrArg ULift.down (congrArg Ψ.map heq)
  have h₁ : (Ψ.map (X := ⟨p00⟩) (Y := ⟨p11⟩) σ₁).down = 1 := rfl
  have h₂ : (Ψ.map (X := ⟨p00⟩) (Y := ⟨p11⟩) σ₂).down = 2 := rfl
  rw [h₁, h₂] at hval
  omega

/-! ## Section 4: Hammock localization `L^H` is neither left nor right adjoint -/

private def evalHamChain {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φf : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y))
    (φb : ∀ {x y : C.Obj} (w : y ⟶ x), C.we w → (obj x ⟶ obj y)) :
    ∀ {u v : VCol C 0}, HammockChain C 0 u v → (obj (u.toFunctor.obj 0) ⟶ obj (v.toFunctor.obj 0))
  | _, _, .nil u => 𝟙 (obj (u.toFunctor.obj 0))
  | _, _, .fwd s p => φf (s.app 0) ≫ evalHamChain obj φf φb p
  | _, _, .bwd s p => φb (s.nat.app 0) (s.app_we 0) ≫ evalHamChain obj φf φb p

private lemma evalHamChain_step {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φf : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y))
    (hf_id : ∀ x, φf (𝟙 x) = 𝟙 (obj x))
    (hf_comp : ∀ {x y z : C.Obj} (f : x ⟶ y) (g : y ⟶ z), φf (f ≫ g) = φf f ≫ φf g)
    (φb : ∀ {x y : C.Obj} (w : y ⟶ x), C.we w → (obj x ⟶ obj y))
    (hb_id : ∀ x, φb (𝟙 x) (C.we_id x) = 𝟙 (obj x))
    (hb_comp : ∀ {x y z : C.Obj} (w₁ : y ⟶ x) (w₂ : z ⟶ y) (h₁ : C.we w₁) (h₂ : C.we w₂),
      φb (w₂ ≫ w₁) (C.we_comp h₂ h₁) = φb w₁ h₁ ≫ φb w₂ h₂)
    {u v : VCol C 0} {p₁ p₂ : HammockChain C 0 u v} (hs : HammockStep p₁ p₂) :
    evalHamChain obj φf φb p₁ = evalHamChain obj φf φb p₂ := by
  induction hs with
  | omit_fwd => simp [evalHamChain, hf_id]
  | omit_bwd => simp [evalHamChain, BwdStrip.id, hb_id]
  | merge_fwd => simp [evalHamChain, hf_comp, Category.assoc]
  | merge_bwd s₁ s₂ p =>
    exact Eq.trans
      (Category.assoc (φb (s₁.nat.app 0) (s₁.app_we 0)) (φb (s₂.nat.app 0) (s₂.app_we 0))
        (evalHamChain obj φf φb p)).symm
      (congrArg (· ≫ evalHamChain obj φf φb p)
        (hb_comp (s₁.nat.app 0) (s₂.nat.app 0) (s₁.app_we 0) (s₂.app_we 0)).symm)
  | cong_fwd _ _ ih => exact congrArg (_ ≫ ·) ih
  | cong_bwd _ _ ih => exact congrArg (_ ≫ ·) ih

private def liftHam0 {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φf : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y))
    (hf_id : ∀ x, φf (𝟙 x) = 𝟙 (obj x))
    (hf_comp : ∀ {x y z : C.Obj} (f : x ⟶ y) (g : y ⟶ z), φf (f ≫ g) = φf f ≫ φf g)
    (φb : ∀ {x y : C.Obj} (w : y ⟶ x), C.we w → (obj x ⟶ obj y))
    (hb_id : ∀ x, φb (𝟙 x) (C.we_id x) = 𝟙 (obj x))
    (hb_comp : ∀ {x y z : C.Obj} (w₁ : y ⟶ x) (w₂ : z ⟶ y) (h₁ : C.we w₁) (h₂ : C.we w₂),
      φb (w₂ ≫ w₁) (C.we_comp h₂ h₁) = φb w₁ h₁ ≫ φb w₂ h₂) :
    Ev0 (hammockLocalization.{u}.obj C) ⥤ M where
  obj x := obj x.of
  map := Quot.lift (evalHamChain obj φf φb)
    (fun _ _ h => evalHamChain_step obj φf hf_id hf_comp φb hb_id hb_comp h)
  map_id _ := rfl
  map_comp := fun {x y z} => Quot.ind fun p => Quot.ind fun q => by
    have hcomp : ∀ {a b c : VCol C 0} (p : HammockChain C 0 a b) (q : HammockChain C 0 b c),
        evalHamChain obj φf φb (p.append q) =
          evalHamChain obj φf φb p ≫ evalHamChain obj φf φb q := by
      intro a b c p q
      induction p with
      | nil => exact (Category.id_comp _).symm
      | fwd _ _ ih => simp [HammockChain.append, evalHamChain, ih, Category.assoc]
      | bwd _ _ ih => simp [HammockChain.append, evalHamChain, ih, Category.assoc]
    exact hcomp (a := VCol.const C 0 x.of) (b := VCol.const C 0 y.of)
      (c := VCol.const C 0 z.of) p q

private lemma evalHam_mapRel {B C : RCat.{u}} (F : B ⟶ C) {M : Type u} [SmallCategory M]
    (obj : C.Obj → M) (φf : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y))
    (φb : ∀ {x y : C.Obj} (w : y ⟶ x), C.we w → (obj x ⟶ obj y))
    {u v : VCol B 0} (p : HammockChain B 0 u v) :
    evalHamChain obj φf φb (p.mapRel F) =
      evalHamChain (fun x => obj (F.toFunctor.obj x)) (fun f => φf (F.toFunctor.map f))
        (fun w hw => φb (F.toFunctor.map w) (F.map_we hw)) p := by
  induction p with
  | nil => rfl
  | fwd s _ ih => exact congrArg (φf (F.toFunctor.map (s.app 0)) ≫ ·) ih
  | bwd s _ ih =>
    exact congrArg (φb (F.toFunctor.map (s.nat.app 0)) (F.map_we (s.app_we 0)) ≫ ·) ih

private lemma evalHam_cast {C : RCat.{u}} {M : Type u} [SmallCategory M] (obj : C.Obj → M)
    (φf : ∀ {x y : C.Obj}, (x ⟶ y) → (obj x ⟶ obj y))
    (φb : ∀ {x y : C.Obj} (w : y ⟶ x), C.we w → (obj x ⟶ obj y))
    {u₁ u₂ v₁ v₂ : VCol C 0} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (p : HammockChain C 0 u₁ v₁) :
    evalHamChain obj φf φb (p.castEnds hu hv) =
      eqToHom (congrArg (fun u : VCol C 0 => obj (u.toFunctor.obj 0)) hu.symm) ≫
        evalHamChain obj φf φb p ≫
          eqToHom (congrArg (fun v : VCol C 0 => obj (v.toFunctor.obj 0)) hv) := by
  cases hu; cases hv
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private def constNat0 {C : RCat.{u}} {x y : C.Obj} (f : x ⟶ y) :
    (VCol.const C 0 x).toFunctor ⟶ (VCol.const C 0 y).toFunctor where
  app _ := f
  naturality _ _ _ := (Category.id_comp f).trans (Category.comp_id f).symm

private def mkBwd0 {C : RCat.{u}} {x y : C.Obj} (w : y ⟶ x) (hw : C.we w) :
    ((hammockLocalization.{u}.obj C).hom x y).obj pt0 :=
  Quot.mk _ (.bwd ⟨constNat0 w, fun _ => hw⟩ (.nil (VCol.const C 0 y)))

private def mkFwd0 {C : RCat.{u}} {x y : C.Obj} (f : x ⟶ y) :
    ((hammockLocalization.{u}.obj C).hom x y).obj pt0 :=
  Quot.mk _ (.fwd (constNat0 f) (.nil (VCol.const C 0 y)))

private structure HamCat where
  val : ULift.{u} (Fin 3)

private def hamComp (i j k : Fin 3) (a b : Bool) : Bool :=
  if i = j ∨ j = k ∨ (i = 0 ∧ j = 1 ∧ k = 2) then a && b else false

private lemma hamComp_assoc (w x y z : Fin 3) (a b c : Bool) :
    hamComp w y z (hamComp w x y a b) c = hamComp w x z a (hamComp x y z b c) := by
  cases a <;> cases b <;> cases c <;>
    simp only [hamComp, Bool.false_and, Bool.and_false, Bool.true_and, ite_self]
  by_cases h₁ : w = x
  · subst h₁; simp
  · by_cases h₂ : x = y
    · subst h₂; simp
    · by_cases h₃ : y = z
      · subst h₃; simp
      · by_cases hwy : w = y
        · subst hwy
          have h₁' : ¬ (w = 0 ∧ x = 1 ∧ w = 2) := by rintro ⟨h0, _, h2⟩; cases h0.symm.trans h2
          by_cases hc : x = 0 ∧ w = 1 ∧ z = 2
          · rcases hc with ⟨rfl, rfl, rfl⟩; simp
          · simp [h₁, h₂, h₃, h₁', hc]
        · by_cases hxz : x = z
          · subst hxz
            have h₂' : ¬ (x = 0 ∧ y = 1 ∧ x = 2) := by rintro ⟨h0, _, h2⟩; cases h0.symm.trans h2
            by_cases ha : w = 0 ∧ x = 1 ∧ y = 2
            · rcases ha with ⟨rfl, rfl, rfl⟩; simp
            · simp [h₁, h₂, h₃, hwy, ha, h₂']
          · by_cases ha : w = 0 ∧ x = 1 ∧ y = 2
            · rcases ha with ⟨rfl, rfl, rfl⟩; simp [h₃]
            · by_cases hc : x = 0 ∧ y = 1 ∧ z = 2
              · rcases hc with ⟨rfl, rfl, rfl⟩; simp [h₁, hwy]
              · simp [h₁, h₂, h₃, hwy, hxz, ha, hc]

private instance instCatHamCat : SmallCategory HamCat.{u} where
  Hom _ _ := ULift.{u} Bool
  id _ := ⟨true⟩
  comp {x y z} a b := ⟨hamComp x.val.down y.val.down z.val.down a.down b.down⟩
  id_comp a := congrArg ULift.up (by cases a.down <;> simp [hamComp])
  comp_id a := congrArg ULift.up (by cases a.down <;> simp [hamComp])
  assoc a b c := congrArg ULift.up (hamComp_assoc _ _ _ _ a.down b.down c.down)

private lemma ham_not_leftAdj {G : SCat.{u} ⥤ RCat.{u}}
    (adj : hammockLocalization.{u} ⊣ G) : False := by
  let α : Ev0 (hammockLocalization.{u}.obj relP.{u}) ⥤ HamCat.{u} :=
    liftHam0 (fun x => ⟨x⟩) (fun _ => ⟨true⟩) (fun _ => rfl)
      (by
        rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ f g
        have hij : i.1 ≤ j.1 := f.down.down; have hjk : j.1 ≤ k.1 := g.down.down
        refine congrArg ULift.up ?_
        by_cases h₁ : i = j
        · simp [hamComp, h₁]
        · by_cases h₂ : j = k
          · simp [hamComp, h₂]
          · have h012 : i = 0 ∧ j = 1 ∧ k = 2 := by
              have hne1 : i.1 ≠ j.1 := fun e => h₁ (Fin.ext e)
              have hne2 : j.1 ≠ k.1 := fun e => h₂ (Fin.ext e)
              have hk : k.1 < 3 := k.2
              exact ⟨Fin.ext (show i.1 = 0 by omega), Fin.ext (show j.1 = 1 by omega),
                Fin.ext (show k.1 = 2 by omega)⟩
            simp [hamComp, h012])
      (fun _ _ => ⟨true⟩) (fun _ => rfl)
      (by
        rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ _ _ h₁ h₂
        refine congrArg ULift.up ?_
        by_cases e₁ : i = j
        · simp [hamComp, e₁]
        · by_cases e₂ : j = k
          · simp [hamComp, e₂]
          · exfalso
            rcases h₁ with rfl | ⟨_, rfl⟩
            · exact e₁ rfl
            · rcases h₂ with rfl | ⟨_, rfl⟩
              · exact e₂ rfl
              · exact e₁ rfl)
  let emb01 : Fin 2 → Fin 3 := Fin.castSucc
  let β : Ev0 (hammockLocalization.{u}.obj (maxRel.{u} 1)) ⥤ HamCat.{u} :=
    liftHam0 (fun x => ⟨⟨emb01 x.down⟩⟩) (fun _ => ⟨true⟩) (fun _ => rfl)
      (by
        rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ f g
        have hij : i.1 ≤ j.1 := f.down.down; have hjk : j.1 ≤ k.1 := g.down.down
        refine congrArg ULift.up ?_
        have : emb01 i = emb01 j ∨ emb01 j = emb01 k := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [emb01]
        rcases this with h | h <;> simp [hamComp, h])
      (fun _ _ => ⟨true⟩) (fun _ => rfl)
      (by
        rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ w₁ w₂ _ _
        have hji : j.1 ≤ i.1 := w₁.down.down; have hkj : k.1 ≤ j.1 := w₂.down.down
        refine congrArg ULift.up ?_
        have : emb01 i = emb01 j ∨ emb01 j = emb01 k := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [emb01]
        rcases this with h | h <;> simp [hamComp, h])
  have hcomm : ev0Map (hammockLocalization.{u}.map kToP) ⋙ α =
      ev0Map (hammockLocalization.{u}.map kToW1) ⋙ β := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y => Quot.ind fun p => ?_
    refine Eq.trans ?_ (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _)))
    change evalHamChain (fun z : relP.{u}.Obj => (⟨z⟩ : HamCat.{u})) _ _
        ((p.mapRel kToP).castEnds _ _) =
      evalHamChain (fun z : (maxRel.{u} 1).Obj => (⟨⟨emb01 z.down⟩⟩ : HamCat.{u})) _ _
        ((p.mapRel kToW1).castEnds _ _)
    have hL := evalHam_cast (fun z : relP.{u}.Obj => (⟨z⟩ : HamCat.{u}))
      (fun _ => ULift.up true) (fun _ _ => ULift.up true)
      (rfl : (VCol.const (minRel.{u} 1) 0 x.of).mapRel kToP =
        VCol.const relP.{u} 0 (kToP.toFunctor.obj x.of))
      (rfl : (VCol.const (minRel.{u} 1) 0 y.of).mapRel kToP =
        VCol.const relP.{u} 0 (kToP.toFunctor.obj y.of)) (p.mapRel kToP)
    have hR := evalHam_cast (fun z : (maxRel.{u} 1).Obj => (⟨⟨emb01 z.down⟩⟩ : HamCat.{u}))
      (fun _ => ULift.up true) (fun _ _ => ULift.up true)
      (rfl : (VCol.const (minRel.{u} 1) 0 x.of).mapRel kToW1 =
        VCol.const (maxRel.{u} 1) 0 (kToW1.toFunctor.obj x.of))
      (rfl : (VCol.const (minRel.{u} 1) 0 y.of).mapRel kToW1 =
        VCol.const (maxRel.{u} 1) 0 (kToW1.toFunctor.obj y.of)) (p.mapRel kToW1)
    exact Eq.trans hL (Eq.trans (by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rw [evalHam_mapRel, evalHam_mapRel]; rfl) hR.symm)
  obtain ⟨γ, hγ₁, hγ₂⟩ := ev0_pushout_lift_of_leftAdj adj kToP kToW1 jPToW2 jW1ToW2
    w2_pushout_lift α β hcomm
  let w01 : (⟨0⟩ : (maxRel.{u} 2).Obj) ⟶ ⟨1⟩ := ⟨⟨f3_01⟩⟩
  let w12 : (⟨1⟩ : (maxRel.{u} 2).Obj) ⟶ ⟨2⟩ := ⟨⟨f3_12⟩⟩
  let w02 : (⟨0⟩ : (maxRel.{u} 2).Obj) ⟶ ⟨2⟩ := ⟨⟨f3_02⟩⟩
  let b21 : (⟨⟨2⟩⟩ : Ev0 (hammockLocalization.{u}.obj (maxRel.{u} 2))) ⟶ ⟨⟨1⟩⟩ := mkBwd0 w12 f3_12
  let b10 : (⟨⟨1⟩⟩ : Ev0 (hammockLocalization.{u}.obj (maxRel.{u} 2))) ⟶ ⟨⟨0⟩⟩ := mkBwd0 w01 f3_01
  let b20 : (⟨⟨2⟩⟩ : Ev0 (hammockLocalization.{u}.obj (maxRel.{u} 2))) ⟶ ⟨⟨0⟩⟩ := mkBwd0 w02 f3_02
  have hmerge : b21 ≫ b10 = b20 := by
    let s21 : BwdStrip (VCol.const (maxRel.{u} 2) 0 ⟨2⟩) (VCol.const (maxRel.{u} 2) 0 ⟨1⟩) :=
      ⟨constNat0 (C := maxRel.{u} 2) w12, fun _ => f3_12⟩
    let s10 : BwdStrip (VCol.const (maxRel.{u} 2) 0 ⟨1⟩) (VCol.const (maxRel.{u} 2) 0 ⟨0⟩) :=
      ⟨constNat0 (C := maxRel.{u} 2) w01, fun _ => f3_01⟩
    let s20 : BwdStrip (VCol.const (maxRel.{u} 2) 0 ⟨2⟩) (VCol.const (maxRel.{u} 2) 0 ⟨0⟩) :=
      ⟨constNat0 (C := maxRel.{u} 2) w02, fun _ => f3_02⟩
    have hs : s21.comp s10 = s20 := rfl
    exact Eq.trans (Quot.sound (HammockStep.merge_bwd s21 s10
      (.nil (VCol.const (maxRel.{u} 2) 0 ⟨0⟩))))
      (congrArg (fun s => Quot.mk HammockStep (.bwd s (.nil _))) hs)
  have hmap : γ.map b21 ≫ γ.map b10 = γ.map b20 := by rw [← γ.map_comp, hmerge]
  have heq_down : ∀ {a b c d : HamCat.{u}} (h₁ : a = c) (h₂ : d = b) (f : c ⟶ d),
      (eqToHom h₁ ≫ f ≫ eqToHom h₂).down = f.down := by
    rintro _ _ _ _ rfl rfl f
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hliftP : ∀ (i j : Fin 3) (w : (⟨j⟩ : relP.{u}.Obj) ⟶ ⟨i⟩) (hw : relP.{u}.we w),
      (γ.map (X := ⟨⟨i⟩⟩) (Y := ⟨⟨j⟩⟩)
        (mkBwd0 (C := maxRel.{u} 2) w (jPToW2.map_we hw))).down = true := by
    intro i j w hw
    have hev : (ev0Map (hammockLocalization.{u}.map jPToW2)).map
        (X := ⟨⟨i⟩⟩) (Y := ⟨⟨j⟩⟩) (mkBwd0 w hw) =
        mkBwd0 (C := maxRel.{u} 2) w (jPToW2.map_we hw) := rfl
    have hc := Functor.congr_hom hγ₁ (X := ⟨⟨i⟩⟩) (Y := ⟨⟨j⟩⟩) (mkBwd0 w hw)
    have hr : (α.map (X := ⟨⟨i⟩⟩) (Y := ⟨⟨j⟩⟩) (mkBwd0 w hw)).down = true :=
      congrArg ULift.down (Category.comp_id (X := (⟨⟨i⟩⟩ : HamCat.{u})) (Y := ⟨⟨j⟩⟩)
        (ULift.up true))
    exact hev ▸ (congrArg ULift.down hc).trans ((heq_down _ _ _).trans hr)
  have h20 : (γ.map b20).down = true := hliftP 2 0 ⟨⟨f3_02⟩⟩ (Or.inr ⟨f3_02, rfl⟩)
  have h21 : (γ.map b21).down = true := hliftP 2 1 ⟨⟨f3_12⟩⟩ (Or.inr ⟨f3_12, rfl⟩)
  have h10 : (γ.map b10).down = true := by
    have hev : (ev0Map (hammockLocalization.{u}.map jW1ToW2)).map
        (X := ⟨⟨1⟩⟩) (Y := ⟨⟨0⟩⟩) (mkBwd0 (C := maxRel.{u} 1) ⟨⟨Fin.zero_le 1⟩⟩ (Fin.zero_le 1)) =
        b10 := rfl
    have hc := Functor.congr_hom hγ₂ (X := ⟨⟨1⟩⟩) (Y := ⟨⟨0⟩⟩)
      (mkBwd0 (C := maxRel.{u} 1) ⟨⟨Fin.zero_le 1⟩⟩ (Fin.zero_le 1))
    have hr : (β.map (X := ⟨⟨1⟩⟩) (Y := ⟨⟨0⟩⟩)
        (mkBwd0 (C := maxRel.{u} 1) ⟨⟨Fin.zero_le 1⟩⟩ (Fin.zero_le 1))).down = true :=
      congrArg ULift.down (Category.comp_id (X := (⟨⟨emb01 1⟩⟩ : HamCat.{u}))
        (Y := ⟨⟨emb01 0⟩⟩) (ULift.up true))
    exact hev ▸ (congrArg ULift.down hc).trans ((heq_down _ _ _).trans hr)
  have hd : hamComp (γ.obj ⟨⟨2⟩⟩).val.down (γ.obj ⟨⟨1⟩⟩).val.down (γ.obj ⟨⟨0⟩⟩).val.down
      (γ.map b21).down (γ.map b10).down = (γ.map b20).down := congrArg ULift.down hmap
  have ho : ∀ i : Fin 3, (γ.obj ⟨⟨i⟩⟩).val.down = i := fun i =>
    congrArg (fun z : HamCat.{u} => z.val.down) (Functor.congr_obj hγ₁ ⟨⟨i⟩⟩)
  rw [ho 2, ho 1, ho 0, h21, h10, h20] at hd
  simp [hamComp] at hd

private structure LZMon where
  unit : PUnit.{u + 1}

private def lzMul : Option Bool → Option Bool → Option Bool
  | none, y => y
  | x, none => x
  | some a, some _ => some a

private instance instCatLZMon : SmallCategory LZMon.{u} where
  Hom _ _ := ULift.{u} (Option Bool)
  id _ := ⟨none⟩
  comp a b := ⟨lzMul a.down b.down⟩
  id_comp a := by rcases a with ⟨_ | _⟩ <;> rfl
  comp_id a := by rcases a with ⟨_ | _⟩ <;> rfl
  assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl

private lemma ham_not_rightAdj {G : SCat.{u} ⥤ RCat.{u}}
    (adj : G ⊣ hammockLocalization.{u}) : False := by
  let P : RCat.{u} := relProd (maxRel.{u} 1) (minRel.{u} 1)
  let eW : (⟨0⟩ : (maxRel.{u} 1).Obj) ⟶ ⟨1⟩ := ⟨⟨Fin.zero_le 1⟩⟩
  let eM : (⟨0⟩ : (minRel.{u} 1).Obj) ⟶ ⟨1⟩ := ⟨⟨Fin.zero_le 1⟩⟩
  let p10 : P.Obj := (⟨1⟩, ⟨0⟩)
  let p00 : P.Obj := (⟨0⟩, ⟨0⟩)
  let p11 : P.Obj := (⟨1⟩, ⟨1⟩)
  let p01 : P.Obj := (⟨0⟩, ⟨1⟩)
  let wL : p00 ⟶ p10 := (eW, 𝟙 (⟨0⟩ : (minRel.{u} 1).Obj))
  let fB : p00 ⟶ p01 := (𝟙 (⟨0⟩ : (maxRel.{u} 1).Obj), eM)
  let fT : p10 ⟶ p11 := (𝟙 (⟨1⟩ : (maxRel.{u} 1).Obj), eM)
  let wR : p01 ⟶ p11 := (eW, 𝟙 (⟨1⟩ : (minRel.{u} 1).Obj))
  let τ₁ : ((hammockLocalization.{u}.obj P).hom p10 p01).obj pt0 :=
    HammockHom.comp (mkBwd0 wL ⟨Fin.zero_le 1, rfl⟩) (mkFwd0 fB)
  let τ₂ : ((hammockLocalization.{u}.obj P).hom p10 p01).obj pt0 :=
    HammockHom.comp (mkFwd0 fT) (mkBwd0 wR ⟨Fin.zero_le 1, rfl⟩)
  have hp1 : (hammockLocalization.{u}.map (relFst _ _)).map.app pt0 τ₁ =
      (hammockLocalization.{u}.map (relFst _ _)).map.app pt0 τ₂ := by
    have h₁ : (hammockLocalization.{u}.map (relFst _ _)).map.app pt0 τ₁ =
        mkBwd0 eW (Fin.zero_le 1) :=
      Quot.sound (HammockStep.cong_bwd
        (s := ⟨constNat0 (C := maxRel.{u} 1) eW, fun _ => Fin.zero_le 1⟩)
        (HammockStep.omit_fwd (.nil (VCol.const (maxRel.{u} 1) 0 ⟨0⟩))))
    have h₂ : (hammockLocalization.{u}.map (relFst _ _)).map.app pt0 τ₂ =
        mkBwd0 eW (Fin.zero_le 1) :=
      Quot.sound (HammockStep.omit_fwd
        (.bwd ⟨constNat0 (C := maxRel.{u} 1) eW, fun _ => Fin.zero_le 1⟩
          (.nil (VCol.const (maxRel.{u} 1) 0 ⟨0⟩))))
    exact h₁.trans h₂.symm
  have hp2 : (hammockLocalization.{u}.map (relSnd _ _)).map.app pt0 τ₁ =
      (hammockLocalization.{u}.map (relSnd _ _)).map.app pt0 τ₂ := by
    have h₁ : (hammockLocalization.{u}.map (relSnd _ _)).map.app pt0 τ₁ = mkFwd0 eM :=
      Quot.sound (HammockStep.omit_bwd
        (.fwd (constNat0 (C := minRel.{u} 1) eM) (.nil (VCol.const (minRel.{u} 1) 0 ⟨1⟩))))
    have h₂ : (hammockLocalization.{u}.map (relSnd _ _)).map.app pt0 τ₂ = mkFwd0 eM :=
      Quot.sound (HammockStep.cong_fwd (s := constNat0 (C := minRel.{u} 1) eM)
        (HammockStep.omit_bwd (.nil (VCol.const (minRel.{u} 1) 0 ⟨1⟩))))
    exact h₁.trans h₂.symm
  have heq : τ₁ = τ₂ :=
    ev0_prod_sep_of_rightAdj adj (relFst _ _) (relSnd _ _) relProd_sep τ₁ τ₂ hp1 hp2
  let tag (b : Bool) (x y : P.Obj) : ULift.{u} (Option Bool) :=
    if x.1.down = y.1.down ∧ x.2.down = y.2.down then ⟨none⟩ else ⟨some b⟩
  have htag : ∀ (b : Bool) (x y z : P.Obj),
      x.1.down.1 ≤ y.1.down.1 → x.2.down.1 ≤ y.2.down.1 →
      y.1.down.1 ≤ z.1.down.1 → y.2.down.1 ≤ z.2.down.1 →
      tag b x z = ⟨lzMul (tag b x y).down (tag b y z).down⟩ := by
    intro b x y z h1 h2 h3 h4
    dsimp [tag]
    by_cases e1 : x.1.down = y.1.down ∧ x.2.down = y.2.down
    · rw [if_pos e1, e1.1, e1.2]; rfl
    · rw [if_neg e1]
      have e3 : ¬ (x.1.down = z.1.down ∧ x.2.down = z.2.down) := fun ⟨k1, k2⟩ =>
        e1 ⟨Fin.ext (by have := congrArg Fin.val k1; omega),
          Fin.ext (by have := congrArg Fin.val k2; omega)⟩
      rw [if_neg e3]
      by_cases e2 : y.1.down = z.1.down ∧ y.2.down = z.2.down <;> simp [e2, lzMul]
  let Ψ := liftHam0 (C := P) (fun _ => (⟨.unit⟩ : LZMon.{u}))
    (fun {x y} _ => tag true x y) (fun _ => if_pos ⟨rfl, rfl⟩)
    (fun {x y z} f g => htag true x y z f.1.down.down f.2.down.down g.1.down.down g.2.down.down)
    (fun {x y} _ _ => tag false x y) (fun _ => if_pos ⟨rfl, rfl⟩)
    (fun {x y z} w₁ w₂ _ _ => by
      have h := htag false z y x w₂.1.down.down w₂.2.down.down w₁.1.down.down w₁.2.down.down
      have sym : ∀ (a c : P.Obj), tag false a c = tag false c a := fun _ _ => by
        simp only [tag, eq_comm]
      have hcomm : ∀ (o₁ o₂ : Option Bool),
          (∀ b, o₁ = some b → b = false) → (∀ b, o₂ = some b → b = false) →
            lzMul o₁ o₂ = lzMul o₂ o₁ := by
        rintro (_ | b₁) (_ | b₂) h₁ h₂
        · rfl
        · rfl
        · rfl
        · rw [h₁ b₁ rfl, h₂ b₂ rfl]
      rw [sym x z, sym x y, sym y z]
      refine h.trans (congrArg ULift.up (hcomm _ _ ?_ ?_))
      · intro b hb; dsimp [tag] at hb; split_ifs at hb; exact (Option.some.inj hb).symm
      · intro b hb; dsimp [tag] at hb; split_ifs at hb; exact (Option.some.inj hb).symm)
  have hval : (Ψ.map (X := ⟨p10⟩) (Y := ⟨p01⟩) τ₁).down =
      (Ψ.map (X := ⟨p10⟩) (Y := ⟨p01⟩) τ₂).down := congrArg ULift.down (congrArg Ψ.map heq)
  have h₁ : (Ψ.map (X := ⟨p10⟩) (Y := ⟨p01⟩) τ₁).down = some false := rfl
  have h₂ : (Ψ.map (X := ⟨p10⟩) (Y := ⟨p01⟩) τ₂).down = some true := rfl
  rw [h₁, h₂] at hval
  cases hval

end Mo342409Proof

/-- Neither Dwyer-Kan's standard simplicial localization nor Dwyer-Kan's hammock localization
is part of a Quillen equivalence between the Barwick-Kan model structure on `RelCat` and
Bergner's model structure on `SCat`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342409.main) := by
  rintro ((⟨G, adj, _⟩ | ⟨G, adj, _⟩) | (⟨G, adj, _⟩ | ⟨G, adj, _⟩))
  · exact Mo342409Proof.std_not_leftAdj adj
  · exact Mo342409Proof.std_not_rightAdj adj
  · exact Mo342409Proof.ham_not_leftAdj adj
  · exact Mo342409Proof.ham_not_rightAdj adj
