import OMAStatements.S_mo_473203

open CategoryTheory

namespace BarrKockLocal

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A : Type u₁} {B : Type u₂} {X : Type u₃} {Y : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} X] [Category.{v₄} Y]
  {F : A ⥤ X} {U : A ⥤ B} {G : B ⥤ Y} {S : X ⥤ Y}

def opSquareIso (h : U ⋙ G ≅ F ⋙ S) : U.op ⋙ G.op ≅ F.op ⋙ S.op :=
  NatIso.op h.symm

@[simp] theorem shadow_id (h : U ⋙ G ≅ F ⋙ S) (a : A) :
    shadow h (𝟙 (F.obj a)) = 𝟙 _ := by simp [shadow]

@[simp] theorem shadow_comp (h : U ⋙ G ≅ F ⋙ S) {a a' a'' : A}
    (φ : F.obj a ⟶ F.obj a') (ψ : F.obj a' ⟶ F.obj a'') :
    shadow h (φ ≫ ψ) = shadow h φ ≫ shadow h ψ := by simp [shadow]

@[simp] theorem shadow_map (h : U ⋙ G ≅ F ⋙ S) {a a' : A} (φ : a ⟶ a') :
    shadow h (F.map φ) = G.map (U.map φ) := by
  change h.hom.app a ≫ (F ⋙ S).map φ ≫ h.inv.app a' = (U ⋙ G).map φ
  rw [← h.hom.naturality_assoc]
  simp

/-- The essentially-surjective and fully faithful clauses of the canonical
source-projection comparison of comma kernels, written on representatives
with the first endpoint normalized. -/
structure SourcePullback (h : U ⋙ G ≅ F ⋙ S) : Prop where
  liftObj (a : A) (b : B) (θ : G.obj (U.obj a) ⟶ G.obj b) :
    ∃ (a' : A) (iB : U.obj a' ≅ b) (φ : F.obj a ⟶ F.obj a'),
      shadow h φ ≫ G.map iB.hom = θ
  liftHom (a₀ a₁ b₀ b₁ : A) (φ : F.obj a₀ ⟶ F.obj b₀)
      (ψ : F.obj a₁ ⟶ F.obj b₁) (α : a₀ ⟶ a₁)
      (β : U.obj b₀ ⟶ U.obj b₁)
      (w : G.map (U.map α) ≫ shadow h ψ = shadow h φ ≫ G.map β) :
    ∃! δ : b₀ ⟶ b₁, U.map δ = β ∧ F.map α ≫ ψ = φ ≫ F.map δ

theorem compatible_hom (h : U ⋙ G ≅ F ⋙ S) (left : SourcePullback h)
    (a a' : A) (β : U.obj a ⟶ U.obj a') (φ : F.obj a ⟶ F.obj a')
    (w : G.map β = shadow h φ) :
    ∃! δ : a ⟶ a', U.map δ = β ∧ F.map δ = φ := by
  obtain ⟨δ, hδ, unique⟩ := left.liftHom a a a a' (𝟙 _) φ (𝟙 a) β (by simpa using w.symm)
  refine ⟨δ, ⟨hδ.1, ?_⟩, ?_⟩
  · simpa using hδ.2.symm
  · intro k hk
    exact unique k ⟨hk.1, by simpa using hk.2.symm⟩

theorem iso_split (h : U ⋙ G ≅ F ⋙ S) (left : SourcePullback h)
    {a b : A} (φ : F.obj a ⟶ F.obj b) [IsIso (shadow h φ)] :
    ∃ (c : A) (ψ : F.obj b ⟶ F.obj c), IsIso (shadow h ψ) ∧ IsIso (φ ≫ ψ) := by
  obtain ⟨c, μ, ψ, hψ⟩ := left.liftObj b (U.obj a) (inv (shadow h φ))
  have hw : 𝟙 _ = shadow h (φ ≫ ψ) ≫ G.map μ.hom := by
    simp [Category.assoc, hψ]
  have hv : shadow h (φ ≫ ψ) = G.map μ.inv := by
    calc
      shadow h (φ ≫ ψ) = shadow h (φ ≫ ψ) ≫ G.map μ.hom ≫ G.map μ.inv := by simp
      _ = G.map μ.inv := by rw [← Category.assoc, ← hw]; simp
  have h₀ : ∃! δ : c ⟶ a, U.map δ = μ.hom ∧ 𝟙 _ = (φ ≫ ψ) ≫ F.map δ := by
    simpa using left.liftHom a a c a (φ ≫ ψ) (𝟙 _) (𝟙 a) μ.hom (by simpa using hw)
  obtain ⟨δ, ⟨hUδ, hδ⟩, _⟩ := h₀
  have h₁ : ∃! δ' : a ⟶ c, U.map δ' = μ.inv ∧ φ ≫ ψ = F.map δ' := by
    simpa using left.liftHom a a a c (𝟙 _) (φ ≫ ψ) (𝟙 a) μ.inv (by simpa using hv)
  obtain ⟨δ', ⟨hUδ', hδ'⟩, _⟩ := h₁
  have uniqC := left.liftHom a a c c (φ ≫ ψ) (φ ≫ ψ) (𝟙 a) (𝟙 (U.obj c))
    (by simp)
  have uniqA := left.liftHom a a a a (𝟙 _) (𝟙 _) (𝟙 a) (𝟙 (U.obj a))
    (by simp)
  have hcc : δ ≫ δ' = 𝟙 c := by
    obtain ⟨w, _, huniq⟩ := uniqC
    calc
      δ ≫ δ' = w := huniq _ (by
        constructor
        · simp [hUδ, hUδ']
        · simpa [Category.assoc, ← hδ'] using congrArg (· ≫ F.map δ') hδ)
      _ = 𝟙 c := (huniq _ (by simp)).symm
  have haa : δ' ≫ δ = 𝟙 a := by
    obtain ⟨w, _, huniq⟩ := uniqA
    calc
      δ' ≫ δ = w := huniq _ (by simp [hUδ, hUδ', ← hδ', ← hδ])
      _ = 𝟙 a := (huniq _ (by simp)).symm
  let i : a ≅ c := ⟨δ', δ, haa, hcc⟩
  have hψIso : shadow h ψ = inv (shadow h φ) ≫ G.map μ.inv := by
    calc
      shadow h ψ = (shadow h ψ ≫ G.map μ.hom) ≫ G.map μ.inv := by simp [Category.assoc]
      _ = _ := by rw [hψ]
  refine ⟨c, ψ, ?_, ?_⟩
  · rw [hψIso]
    infer_instance
  · rw [hδ']
    change IsIso (F.map i.hom)
    exact (F.mapIso i).isIso_hom

theorem shadow_reflects_iso (h : U ⋙ G ≅ F ⋙ S) (left : SourcePullback h)
    {a b : A} (φ : F.obj a ⟶ F.obj b) [IsIso (shadow h φ)] : IsIso φ := by
  obtain ⟨c, ψ, hψ, hprod⟩ := iso_split h left φ
  let _ : IsIso (shadow h ψ) := hψ
  let _ : IsIso (φ ≫ ψ) := hprod
  obtain ⟨_, η, _, hprod'⟩ := iso_split h left ψ
  let _ : IsIso (ψ ≫ η) := hprod'
  let l := η ≫ inv (ψ ≫ η)
  let r := inv (φ ≫ ψ) ≫ φ
  have hl : ψ ≫ l = 𝟙 _ := by simp [l, ← Category.assoc]
  have hr : r ≫ ψ = 𝟙 _ := by simp [r, Category.assoc]
  have he : l = r := by
    calc
      l = (r ≫ ψ) ≫ l := by rw [hr, Category.id_comp]
      _ = r ≫ (ψ ≫ l) := Category.assoc _ _ _
      _ = r := by rw [hl, Category.comp_id]
  let i : F.obj b ≅ F.obj c := ⟨ψ, l, hl, he.symm ▸ hr⟩
  have hback : (φ ≫ ψ) ≫ i.inv = φ := by
    rw [Category.assoc]
    change φ ≫ ψ ≫ l = φ
    rw [hl, Category.comp_id]
  let _ : IsIso i.inv := i.isIso_inv
  have hIso : IsIso ((φ ≫ ψ) ≫ i.inv) := IsIso.comp_isIso' hprod i.isIso_inv
  exact hback ▸ hIso

theorem iso_lift (h : U ⋙ G ≅ F ⋙ S) (left : SourcePullback h)
    (a : A) (b : B) (θ : G.obj (U.obj a) ≅ G.obj b) :
    ∃ (c : A) (iB : U.obj c ≅ b) (φ : F.obj a ≅ F.obj c),
      shadow h φ.hom ≫ G.map iB.hom = θ.hom := by
  obtain ⟨c, iB, φ, hφ⟩ := left.liftObj a b θ.hom
  have he : shadow h φ = θ.hom ≫ G.map iB.inv := by
    calc
      shadow h φ = (shadow h φ ≫ G.map iB.hom) ≫ G.map iB.inv := by simp [Category.assoc]
      _ = _ := by rw [hφ]
  haveI : IsIso (shadow h φ) := by rw [he]; infer_instance
  haveI := shadow_reflects_iso h left φ
  exact ⟨c, iB, asIso φ, hφ⟩

abbrev coneIsoProperty : ObjectProperty (Comma G S) := OMAProbe473203.isoCommaProperty G S

def commaComparison (h : U ⋙ G ≅ F ⋙ S) : A ⥤ Comma G S where
  obj a := ⟨U.obj a, F.obj a, (h.app a).hom⟩
  map δ := ⟨U.map δ, F.map δ, h.hom.naturality δ⟩
  map_id a := Comma.hom_ext _ _ (by simp) (by simp)
  map_comp η θ := Comma.hom_ext _ _ (by simp) (by simp)

def isoCommaComparison (h : U ⋙ G ≅ F ⋙ S) :
    A ⥤ (coneIsoProperty (G := G) (S := S)).FullSubcategory :=
  (coneIsoProperty (G := G) (S := S)).lift (commaComparison h) fun a => by
    change IsIso (h.app a).hom
    infer_instance

theorem normalized_comparison_ff (h : U ⋙ G ≅ F ⋙ S)
    (lift : ∀ (a a' : A) (β : U.obj a ⟶ U.obj a') (φ : F.obj a ⟶ F.obj a'),
      G.map β = shadow h φ → ∃! δ : a ⟶ a', U.map δ = β ∧ F.map δ = φ) :
    Nonempty (isoCommaComparison h).FullyFaithful := by
  classical
  have hinj (a a' : A) : Function.Injective
      ((isoCommaComparison h).map : (a ⟶ a') → _) := by
    intro δ other he
    have hp := congrArg (fun t => t.hom.left) he
    have hq := congrArg (fun t => t.hom.right) he
    obtain ⟨k, _, hk⟩ := lift a a' (U.map δ) (F.map δ) (by simp)
    exact (hk δ ⟨rfl, rfl⟩).trans (hk other ⟨hp.symm, hq.symm⟩).symm
  have hsurj (a a' : A) : Function.Surjective
      ((isoCommaComparison h).map : (a ⟶ a') → _) := by
    intro γ
    let beta : U.obj a ⟶ U.obj a' := γ.hom.left
    let phi : F.obj a ⟶ F.obj a' := γ.hom.right
    let i : G.obj (U.obj a') ≅ S.obj (F.obj a') := h.app a'
    have he : G.map beta = shadow h phi := by
      have w : G.map beta ≫ i.hom = (h.app a).hom ≫ S.map phi := γ.hom.w
      calc
        G.map beta = (G.map beta ≫ i.hom) ≫ i.inv := by
          rw [CategoryTheory.Category.assoc, i.hom_inv_id, Category.comp_id]
        _ = ((h.app a).hom ≫ S.map phi) ≫ i.inv := congrArg (· ≫ i.inv) w
        _ = shadow h phi := CategoryTheory.Category.assoc _ _ _
    obtain ⟨δ, ⟨hU, hF⟩, _⟩ := lift a a' beta phi he
    refine ⟨δ, ?_⟩
    apply ObjectProperty.hom_ext
    exact Comma.hom_ext _ _ hU hF
  let _ : (isoCommaComparison h).Faithful := ⟨fun {a a'} _ _ he => hinj a a' he⟩
  let _ : (isoCommaComparison h).Full := ⟨hsurj _ _⟩
  exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

theorem normalized_cone_covered (h : U ⋙ G ≅ F ⋙ S)
    (lift : ∀ (a : A) (b : B) (θ : G.obj (U.obj a) ≅ G.obj b),
      ∃ (c : A) (iB : U.obj c ≅ b) (φ : F.obj a ≅ F.obj c),
        shadow h φ.hom ≫ G.map iB.hom = θ.hom)
    (a : A) (t : (coneIsoProperty (G := G) (S := S)).FullSubcategory)
    (iX : F.obj a ≅ t.obj.right) :
    ∃ c : A, Nonempty ((isoCommaComparison h).obj c ≅ t) := by
  let iY : G.obj t.obj.left ≅ S.obj t.obj.right := by
    let _ : IsIso t.obj.hom := t.property
    exact asIso t.obj.hom
  let θ := h.app a ≪≫ S.mapIso iX ≪≫ iY.symm
  obtain ⟨c, iB, jX, he⟩ := lift a t.obj.left θ
  let kX := jX.symm ≪≫ iX
  refine ⟨c, ⟨(coneIsoProperty (G := G) (S := S)).isoMk (Comma.isoMk iB kX ?_)⟩⟩
  change G.map iB.hom ≫ t.obj.hom = (h.app c).hom ≫ S.map kX.hom
  have he' : (h.app a).hom ≫ S.map jX.hom ≫ (h.app c).inv ≫ G.map iB.hom =
      (h.app a).hom ≫ S.map iX.hom ≫ iY.inv := by
    simpa only [shadow, θ, Iso.trans_hom, Iso.symm_hom,
      CategoryTheory.Functor.mapIso_hom, CategoryTheory.Category.assoc] using he
  have eqn := congrArg
    (fun z => (h.app c).hom ≫ S.map jX.inv ≫ (h.app a).inv ≫ z ≫ iY.hom) he'
  have hiY : iY.hom = t.obj.hom := rfl
  have hcancel : iY.inv ≫ t.obj.hom = 𝟙 _ := iY.inv_hom_id
  simpa [kX, hiY, hcancel, CategoryTheory.Category.assoc] using eqn


end BarrKockLocal

open CategoryTheory
open scoped CategoryTheory.Bicategory

namespace OMAProbe473203

open Bicategory

universe u v w

variable {K : Type u} [Bicategory.{w, v} K]

variable {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}

theorem equivalent_of_cover_factors {A B E : K} (q : A ⟶ B) (e : E ⟶ B)
    (j : E ⟶ A) (comm : e ≅ j ≫ q) (hq : RepresentablyFF q) (he : ESO e) :
    EquivalentVia q := by
  obtain ⟨d, ⟨hd⟩⟩ := he q hq j (𝟙 B) ((ρ_ e) ≪≫ comm)
  letI : (postcomp A q).Full := (hq A).1
  letI : (postcomp A q).Faithful := (hq A).2
  let other : (q ≫ d) ≫ q ≅ (𝟙 A) ≫ q :=
    (α_ q d q) ≪≫ (q ◁ᵢ hd) ≪≫ (ρ_ q) ≪≫ (λ_ q).symm
  exact ⟨d, ⟨(postcomp A q).preimageIso other⟩, ⟨hd⟩⟩

theorem Comparison.coherent {upper lower : WeakSquare f g} (q : Comparison upper lower) :
    (q.leftIso.hom ▷ f) ≫ upper.cell.hom =
    (lower.representedCell upper.apex).hom.app q.hom ≫ (q.rightIso.hom ▷ g) :=
  q.coneIso.hom.hom.w

def Comparison.leftAt {upper lower : WeakSquare f g} (q : Comparison upper lower)
    {T : K} (a : T ⟶ upper.apex) :
    (a ≫ q.hom) ≫ lower.left ≅ a ≫ upper.left :=
  (α_ a q.hom lower.left) ≪≫ (a ◁ᵢ q.leftIso)

def Comparison.rightAt {upper lower : WeakSquare f g} (q : Comparison upper lower)
    {T : K} (a : T ⟶ upper.apex) :
    (a ≫ q.hom) ≫ lower.right ≅ a ≫ upper.right :=
  (α_ a q.hom lower.right) ≪≫ (a ◁ᵢ q.rightIso)

theorem representedCell_app (c : WeakSquare f g) {T : K} (a : T ⟶ c.apex) :
    (c.representedCell T).hom.app a =
      (α_ a c.left f).hom ≫ (a ◁ c.cell.hom) ≫ (α_ a c.right g).inv := by
  rfl

theorem Comparison.coherentAt {upper lower : WeakSquare f g} (q : Comparison upper lower)
    {T : K} (a : T ⟶ upper.apex) :
    ((q.leftAt a).hom ▷ f) ≫ (upper.representedCell T).hom.app a =
    (lower.representedCell T).hom.app (a ≫ q.hom) ≫ ((q.rightAt a).hom ▷ g) := by
  let start := (α_ (a ≫ q.hom) lower.left f).hom ≫
    (α_ a q.hom (lower.left ≫ f)).hom ≫ (a ◁ (α_ q.hom lower.left f).inv)
  let finish := (α_ a upper.right g).inv
  calc
    _ = start ≫ (a ◁ ((q.leftIso.hom ▷ f) ≫ upper.cell.hom)) ≫ finish := by
      simp only [start, finish, Comparison.leftAt, representedCell_app, Iso.trans_hom,
        whiskerLeftIso_hom]
      bicategory
    _ = start ≫ (a ◁ ((lower.representedCell upper.apex).hom.app q.hom ≫
        (q.rightIso.hom ▷ g))) ≫ finish :=
      congrArg (fun cell => start ≫ (a ◁ cell) ≫ finish) q.coherent
    _ = _ := by
      simp only [start, finish, Comparison.rightAt, representedCell_app, Iso.trans_hom,
        whiskerLeftIso_hom]
      bicategory

def Comparison.coneIsoAt {upper lower : WeakSquare f g} (q : Comparison upper lower)
    {T : K} (a : T ⟶ upper.apex) :
    (lower.represented T).obj (a ≫ q.hom) ≅ (upper.represented T).obj a :=
  (isoCommaProperty (postcomp T f) (postcomp T g)).isoMk
    (Comma.isoMk (q.leftAt a) (q.rightAt a) (q.coherentAt a))

def Comparison.natIsoAt {upper lower : WeakSquare f g} (q : Comparison upper lower)
    (T : K) : postcomp T q.hom ⋙ lower.represented T ≅ upper.represented T :=
  NatIso.ofComponents (fun a => q.coneIsoAt a) fun η => by
    apply ObjectProperty.hom_ext
    apply Comma.hom_ext
    · change ((η ▷ q.hom) ▷ lower.left) ≫ (q.leftAt _).hom =
        (q.leftAt _).hom ≫ (η ▷ upper.left)
      simp only [Comparison.leftAt, Iso.trans_hom, whiskerLeftIso_hom,
        Category.assoc, associator_naturality_left_assoc]
      rw [whisker_exchange]
    · change ((η ▷ q.hom) ▷ lower.right) ≫ (q.rightAt _).hom =
        (q.rightAt _).hom ≫ (η ▷ upper.right)
      simp only [Comparison.rightAt, Iso.trans_hom, whiskerLeftIso_hom,
        Category.assoc, associator_naturality_left_assoc]
      rw [whisker_exchange]

end OMAProbe473203

open CategoryTheory

namespace BarrKockLocal

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A : Type u₁} {B : Type u₂} {X : Type u₃} {Y : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} X] [Category.{v₄} Y]
  {F : A ⥤ X} {U : A ⥤ B} {G : B ⥤ Y} {S : X ⥤ Y}

theorem sourcePullback_of_comparison (h : U ⋙ G ≅ F ⋙ S)
    (hEquiv : (kernelComparison h .source).IsEquivalence) : SourcePullback h := by
  let C := kernelComparison h .source
  letI : C.IsEquivalence := hEquiv
  constructor
  · intro a b θ
    let d : OMAProbe473203.IsoComma U (Endpoint.source.proj G) :=
      ⟨⟨a, ⟨U.obj a, b, θ⟩, 𝟙 (U.obj a)⟩, by
        change IsIso (𝟙 (U.obj a))
        infer_instance⟩
    let c := C.inv.obj d
    let i := C.asEquivalence.counitIso.app d
    let j := (OMAProbe473203.isoCommaProperty U (Endpoint.source.proj G)).ι.mapIso i
    let iA : c.left ≅ a := (Comma.fst _ _).mapIso j
    let iK : (mapCommaKernel h).obj c ≅ d.obj.right := (Comma.snd _ _).mapIso j
    let iB : U.obj c.right ≅ b := (Comma.snd _ _).mapIso iK
    refine ⟨c.right, iB, F.map iA.inv ≫ c.hom, ?_⟩
    have hj : G.map (U.map iA.hom) ≫ θ = shadow h c.hom ≫ G.map iB.hom := by
      have hJ : U.map iA.hom = iK.hom.left := by
        let k : U.obj c.left ⟶ U.obj a := iK.hom.left
        have hw := j.hom.w
        change U.map iA.hom ≫ 𝟙 (U.obj a) = 𝟙 (U.obj c.left) ≫ k at hw
        exact (Category.comp_id (U.map iA.hom)).symm.trans (hw.trans (Category.id_comp k))
      rw [hJ]
      exact iK.hom.w
    change shadow h (F.map iA.inv ≫ c.hom) ≫ G.map iB.hom = θ
    calc
      _ = G.map (U.map iA.inv) ≫ (shadow h c.hom ≫ G.map iB.hom) := by
        rw [shadow_comp, shadow_map, Category.assoc]
      _ = (G.map (U.map iA.inv) ≫ G.map (U.map iA.hom)) ≫ θ := by
        rw [← hj, Category.assoc]
      _ = θ := by
        rw [← G.map_comp, ← U.map_comp, iA.inv_hom_id, U.map_id, G.map_id, Category.id_comp]
  · intro a₀ a₁ b₀ b₁ φ ψ α β w
    let c₀ : Comma F F := ⟨a₀, b₀, φ⟩
    let c₁ : Comma F F := ⟨a₁, b₁, ψ⟩
    let p : C.obj c₀ ⟶ C.obj c₁ := ObjectProperty.homMk
      ⟨α, ⟨U.map α, β, w⟩, by
        change U.map α ≫ 𝟙 _ = 𝟙 _ ≫ U.map α
        simp⟩
    let η : c₀ ⟶ c₁ := C.preimage p
    have hη : C.map η = p := C.map_preimage p
    have hα : η.left = α := congrArg (fun q => q.hom.left) hη
    have hβ : U.map η.right = β := congrArg (fun q => q.hom.right.right) hη
    refine ⟨η.right, ⟨hβ, ?_⟩, ?_⟩
    · simpa [hα, c₀, c₁] using η.w
    · intro δ hδ
      let ζ : c₀ ⟶ c₁ := ⟨α, δ, hδ.2⟩
      have hζ : C.map ζ = p := by
        apply ObjectProperty.hom_ext
        apply Comma.hom_ext
        · rfl
        · apply Comma.hom_ext
          · rfl
          · exact hδ.1
      exact congrArg (fun q : c₀ ⟶ c₁ => q.right) (C.map_injective (hζ.trans hη.symm))

@[simp] theorem shadow_op_unop (h : U ⋙ G ≅ F ⋙ S) {a b : Aᵒᵖ}
    (φ : F.op.obj a ⟶ F.op.obj b) :
    (shadow (opSquareIso h) φ).unop = shadow h φ.unop := by
  simp [shadow, opSquareIso, Category.assoc]

theorem targetPullback_of_comparison (h : U ⋙ G ≅ F ⋙ S)
    (hEquiv : (kernelComparison h .target).IsEquivalence) : SourcePullback (opSquareIso h) := by
  let C := kernelComparison h .target
  letI : C.IsEquivalence := hEquiv
  constructor
  · intro a b θ
    let d : OMAProbe473203.IsoComma U (Endpoint.target.proj G) :=
      ⟨⟨a.unop, ⟨b.unop, U.obj a.unop, θ.unop⟩, 𝟙 (U.obj a.unop)⟩, by
        change IsIso (𝟙 (U.obj a.unop))
        infer_instance⟩
    let c := C.inv.obj d
    let i := C.asEquivalence.counitIso.app d
    let j := (OMAProbe473203.isoCommaProperty U (Endpoint.target.proj G)).ι.mapIso i
    let iA : c.right ≅ a.unop := (Comma.fst _ _).mapIso j
    let iK : (mapCommaKernel h).obj c ≅ d.obj.right := (Comma.snd _ _).mapIso j
    let iB : U.obj c.left ≅ b.unop := (Comma.fst _ _).mapIso iK
    refine ⟨Opposite.op c.left, iB.symm.op, (c.hom ≫ F.map iA.hom).op, ?_⟩
    apply Quiver.Hom.unop_inj
    have hJ : U.map iA.hom = iK.hom.right := by
      let k : U.obj c.right ⟶ U.obj a.unop := iK.hom.right
      have hw := j.hom.w
      change U.map iA.hom ≫ 𝟙 (U.obj a.unop) = 𝟙 (U.obj c.right) ≫ k at hw
      exact (Category.comp_id (U.map iA.hom)).symm.trans (hw.trans (Category.id_comp k))
    have hj : G.map iB.hom ≫ θ.unop = shadow h c.hom ≫ G.map (U.map iA.hom) := by
      rw [hJ]
      exact iK.hom.w
    rw [CategoryTheory.unop_comp, shadow_op_unop]
    change G.map iB.inv ≫ shadow h (c.hom ≫ F.map iA.hom) = θ.unop
    calc
      _ = G.map iB.inv ≫ (shadow h c.hom ≫ G.map (U.map iA.hom)) := by
        rw [shadow_comp, shadow_map]
      _ = (G.map iB.inv ≫ G.map iB.hom) ≫ θ.unop := by
        rw [← hj, Category.assoc]
      _ = θ.unop := by rw [← G.map_comp, iB.inv_hom_id, G.map_id, Category.id_comp]
  · intro a₀ a₁ b₀ b₁ φ ψ α β w
    let c₀ : Comma F F := ⟨b₁.unop, a₁.unop, ψ.unop⟩
    let c₁ : Comma F F := ⟨b₀.unop, a₀.unop, φ.unop⟩
    have hw : G.map β.unop ≫ shadow h φ.unop =
        shadow h ψ.unop ≫ G.map (U.map α.unop) := by
      simpa using (congrArg Quiver.Hom.unop w).symm
    let p : C.obj c₀ ⟶ C.obj c₁ := ObjectProperty.homMk
      ⟨α.unop, ⟨β.unop, U.map α.unop, hw⟩, by
        change U.map α.unop ≫ 𝟙 _ = 𝟙 _ ≫ U.map α.unop
        simp⟩
    let η : c₀ ⟶ c₁ := C.preimage p
    have hη : C.map η = p := C.map_preimage p
    have hα : η.right = α.unop := congrArg (fun q => q.hom.left) hη
    have hβ : U.map η.left = β.unop := congrArg (fun q => q.hom.right.left) hη
    refine ⟨η.left.op, ⟨Quiver.Hom.unop_inj hβ, ?_⟩, ?_⟩
    · apply Quiver.Hom.unop_inj
      simpa [hα, c₀, c₁] using η.w.symm
    · intro δ hδ
      have hδ₀ : U.map δ.unop = β.unop := congrArg Quiver.Hom.unop hδ.1
      have hδ₁ : F.map δ.unop ≫ φ.unop = ψ.unop ≫ F.map α.unop := by
        simpa using (congrArg Quiver.Hom.unop hδ.2).symm
      let ζ : c₀ ⟶ c₁ := ⟨δ.unop, α.unop, hδ₁⟩
      have hζ : C.map ζ = p := by
        apply ObjectProperty.hom_ext
        apply Comma.hom_ext
        · rfl
        · apply Comma.hom_ext
          · exact hδ₀
          · rfl
      have hEq : ζ = η := C.map_injective (hζ.trans hη.symm)
      exact Quiver.Hom.unop_inj (congrArg (fun q : c₀ ⟶ c₁ => q.left) hEq)

end BarrKockLocal


open CategoryTheory Opposite

namespace BarrKockLocal

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

variable {A : Type u₁} {B : Type u₂} {X : Type u₃} {Y : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} X] [Category.{v₄} Y]
  {F : A ⥤ X} {U : A ⥤ B} {G : B ⥤ Y} {S : X ⥤ Y}

theorem shadow_op (h : U ⋙ G ≅ F ⋙ S) {a a' : A} (φ : F.obj a ⟶ F.obj a') :
    shadow (opSquareIso h) φ.op = (shadow h φ).op := by
  apply Quiver.Hom.unop_inj
  simpa only [Quiver.Hom.unop_op] using (shadow_op_unop h (a := op a') (b := op a) φ.op)

theorem compatible_hom_of_op (h : U ⋙ G ≅ F ⋙ S) (left : SourcePullback (opSquareIso h))
    (a a' : A) (β : U.obj a ⟶ U.obj a') (φ : F.obj a ⟶ F.obj a')
    (w : G.map β = shadow h φ) :
    ∃! δ : a ⟶ a', U.map δ = β ∧ F.map δ = φ := by
  have hop : G.op.map β.op = shadow (opSquareIso h) φ.op := by
    rw [shadow_op]
    exact congrArg Quiver.Hom.op w
  obtain ⟨δ, ⟨hU, hF⟩, hu⟩ := compatible_hom (opSquareIso h) left (op a') (op a) β.op φ.op hop
  refine ⟨δ.unop, ⟨congrArg Quiver.Hom.unop hU, congrArg Quiver.Hom.unop hF⟩, ?_⟩
  intro k hk
  exact congrArg Quiver.Hom.unop (hu k.op
    ⟨congrArg Quiver.Hom.op hk.1, congrArg Quiver.Hom.op hk.2⟩)

theorem inverse_shadow (h : U ⋙ G ≅ F ⋙ S) {a b : A} (φ : F.obj a ≅ F.obj b) :
    shadow h φ.inv ≫ shadow h φ.hom = 𝟙 _ := by
  rw [← shadow_comp]
  simp

theorem iso_lift_of_op (h : U ⋙ G ≅ F ⋙ S) (left : SourcePullback (opSquareIso h))
    (a : A) (b : B) (θ : G.obj (U.obj a) ≅ G.obj b) :
    ∃ (c : A) (iB : U.obj c ≅ b) (φ : F.obj a ≅ F.obj c),
      shadow h φ.hom ≫ G.map iB.hom = θ.hom := by
  obtain ⟨c, jB, jX, he⟩ := iso_lift (opSquareIso h) left (op a) (op b) θ.symm.op
  let iB := jB.unop.symm
  let iX := jX.unop.symm
  have w : G.map iB.inv ≫ shadow h iX.inv = θ.inv := by
    apply Quiver.Hom.op_inj
    have hop : shadow (opSquareIso h) jX.hom = (shadow h jX.hom.unop).op := by
      simpa only [Quiver.Hom.op_unop] using shadow_op h jX.hom.unop
    rw [hop] at he
    simpa [iB, iX] using he
  refine ⟨c.unop, iB, iX, ?_⟩
  calc
    shadow h iX.hom ≫ G.map iB.hom =
        (shadow h iX.hom ≫ G.map iB.hom) ≫ θ.inv ≫ θ.hom := by simp
    _ = shadow h iX.hom ≫ (G.map iB.hom ≫ G.map iB.inv) ≫ shadow h iX.inv ≫ θ.hom := by
      rw [← w]
      simp only [Category.assoc]
    _ = θ.hom := by
      have hB : G.map iB.hom ≫ G.map iB.inv = 𝟙 (G.obj (U.obj c.unop)) :=
        (G.mapIso iB).hom_inv_id
      have hX : shadow h iX.hom ≫ shadow h iX.inv = 𝟙 (G.obj (U.obj a)) :=
        inverse_shadow h iX.symm
      rw [hB, Category.id_comp, ← Category.assoc, hX, Category.id_comp]

end BarrKockLocal

open CategoryTheory

namespace OMAProbe473203

open Bicategory BarrKockLocal

universe u v w

variable {K : Type u} [Bicategory.{w, v} K] {A B Y : K} {f : A ⟶ Y} {g : B ⟶ Y}

theorem barrKock (upper lower : WeakSquare f g)
    (hP : lower.IsPullback) (pullbacks : HasWeakPullbacks K)
    (stable : StableESO (K := K)) (fEso : ESO upper.right)
    (left : (∀ T, (upper.kernelComparisonAt T .source).IsEquivalence) ∨
      (∀ T, (upper.kernelComparisonAt T .target).IsEquivalence))
    (q : Comparison upper lower) : EquivalentVia q.hom := by
  have hq : RepresentablyFF q.hom := by
    intro T
    let _ : (lower.represented T).IsEquivalence := hP T
    have hLocal : Nonempty (upper.represented T).FullyFaithful := by
      apply normalized_comparison_ff (upper.representedCell T)
      rcases left with hs | ht
      · exact compatible_hom _ (sourcePullback_of_comparison _ (hs T))
      · exact compatible_hom_of_op _ (targetPullback_of_comparison _ (ht T))
    obtain ⟨h⟩ := hLocal
    let hc := (h.ofIso (q.natIsoAt T).symm).ofCompFaithful
    exact ⟨hc.full, hc.faithful⟩
  obtain ⟨E, hE⟩ := pullbacks upper.right lower.right
  have he : ESO E.right := stable _ _ E hE fEso
  have cover :
      ∃ c, Nonempty ((upper.represented E.apex).obj c ≅ (lower.represented E.apex).obj E.right) := by
    refine normalized_cone_covered (upper.representedCell E.apex) ?_ E.left
      ((lower.represented E.apex).obj E.right) E.cell
    rcases left with hs | ht
    · exact iso_lift _ (sourcePullback_of_comparison _ (hs E.apex))
    · exact iso_lift_of_op _ (targetPullback_of_comparison _ (ht E.apex))
  obtain ⟨c, ⟨hc⟩⟩ := cover
  let _ : (lower.represented E.apex).IsEquivalence := hP E.apex
  have image : (lower.represented E.apex).obj (c ≫ q.hom) ≅
      (lower.represented E.apex).obj E.right :=
    (q.natIsoAt E.apex).app c ≪≫ hc
  exact equivalent_of_cover_factors q.hom E.right c
    ((lower.represented E.apex).preimageIso image).symm hq he

end OMAProbe473203


theorem OMA.solution : type_of% @OMA.S_mo_473203.main :=
  @OMAProbe473203.barrKock
