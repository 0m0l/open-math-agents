import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow #418590: Skeletal topological groupoid

Let `G` be a topological groupoid with the property that any two isomorphic objects
are topologically indistinguishable in `Ob(G)`. Does that imply that `G` is equivalent
to a skeletal topological groupoid (where equivalence of topological groupoids is
defined via continuous functors `F : G → H`, `K : H → G` and continuous natural
isomorphisms `K ∘ F ≅ id_G`, `F ∘ K ≅ id_H`)?

Answer: No.
-/

namespace OMA.S_mo_418590

universe u

/-- A topological space on a carrier type in universe `u`. -/
structure TopSpace where
  carrier : Type u
  IsOpen : (carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (F : (carrier → Prop) → Prop),
    (∀ U, F U → IsOpen U) → IsOpen (fun x => ∃ U, F U ∧ U x)

/-- Continuity of a map between topological spaces. -/
def Continuous (X Y : TopSpace.{u}) (f : X.carrier → Y.carrier) : Prop :=
  ∀ U, Y.IsOpen U → X.IsOpen (fun x => U (f x))

/-- The product topology on `X × Y`. -/
def ProdTop (X Y : TopSpace.{u}) : TopSpace.{u} where
  carrier := X.carrier × Y.carrier
  IsOpen W := ∀ p, W p →
    ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ q, U q.1 → V q.2 → W q
  isOpen_univ _ _ :=
    ⟨fun _ => True, fun _ => True, X.isOpen_univ, Y.isOpen_univ, trivial, trivial,
      fun _ _ _ => trivial⟩
  isOpen_inter W₁ W₂ hW₁ hW₂ p hp := by
    rcases hW₁ p hp.1 with ⟨U₁, V₁, hU₁, hV₁, hpU₁, hpV₁, hsub₁⟩
    rcases hW₂ p hp.2 with ⟨U₂, V₂, hU₂, hV₂, hpU₂, hpV₂, hsub₂⟩
    exact ⟨fun x => U₁ x ∧ U₂ x, fun y => V₁ y ∧ V₂ y,
      X.isOpen_inter U₁ U₂ hU₁ hU₂, Y.isOpen_inter V₁ V₂ hV₁ hV₂,
      ⟨hpU₁, hpU₂⟩, ⟨hpV₁, hpV₂⟩,
      fun q hqU hqV => ⟨hsub₁ q hqU.1 hqV.1, hsub₂ q hqU.2 hqV.2⟩⟩
  isOpen_sUnion F hF p hp := by
    rcases hp with ⟨W, hFW, hpW⟩
    rcases hF W hFW p hpW with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hFW, hsub q hqU hqV⟩⟩

/-- The subspace topology on `{ x : X.carrier // P x }`. -/
def SubspaceTop (X : TopSpace.{u}) (P : X.carrier → Prop) : TopSpace.{u} where
  carrier := { x : X.carrier // P x }
  IsOpen U := ∃ V, X.IsOpen V ∧ ∀ x, U x ↔ V x.val
  isOpen_univ := ⟨fun _ => True, X.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter U₁ U₂ hU₁ hU₂ := by
    rcases hU₁ with ⟨V₁, hV₁, h1⟩
    rcases hU₂ with ⟨V₂, hV₂, h2⟩
    exact ⟨fun x => V₁ x ∧ V₂ x, X.isOpen_inter V₁ V₂ hV₁ hV₂,
      fun x => ⟨fun h => ⟨(h1 x).mp h.1, (h2 x).mp h.2⟩,
                fun h => ⟨(h1 x).mpr h.1, (h2 x).mpr h.2⟩⟩⟩
  isOpen_sUnion F hF := by
    refine ⟨fun x => ∃ V, (X.IsOpen V ∧ ∃ U, F U ∧ ∀ y, U y ↔ V y.val) ∧ V x, ?_, ?_⟩
    · exact X.isOpen_sUnion
        (fun V => X.IsOpen V ∧ ∃ U, F U ∧ ∀ y, U y ↔ V y.val)
        (fun _ hV => hV.1)
    · intro x
      constructor
      · rintro ⟨U, hFU, hUx⟩
        rcases hF U hFU with ⟨V, hVopen, hVeq⟩
        exact ⟨V, ⟨hVopen, U, hFU, hVeq⟩, (hVeq x).mp hUx⟩
      · rintro ⟨V, ⟨_, U, hFU, hVeq⟩, hVx⟩
        exact ⟨U, hFU, (hVeq x).mpr hVx⟩

/-- Two points in a topological space are topologically indistinguishable if they belong
to exactly the same open sets. -/
def TopIndistinguishable (X : TopSpace.{u}) (x y : X.carrier) : Prop :=
  ∀ U, X.IsOpen U → (U x ↔ U y)

/-- A topological groupoid: an internal groupoid in the category of topological spaces. -/
structure TopGroupoid where
  Ob : TopSpace.{u}
  Mor : TopSpace.{u}
  src : Mor.carrier → Ob.carrier
  tgt : Mor.carrier → Ob.carrier
  idMor : Ob.carrier → Mor.carrier
  inv : Mor.carrier → Mor.carrier
  comp : { p : Mor.carrier × Mor.carrier // src p.1 = tgt p.2 } → Mor.carrier
  src_id : ∀ x, src (idMor x) = x
  tgt_id : ∀ x, tgt (idMor x) = x
  src_inv : ∀ f, src (inv f) = tgt f
  tgt_inv : ∀ f, tgt (inv f) = src f
  src_comp : ∀ g f (h : src g = tgt f), src (comp ⟨(g, f), h⟩) = src f
  tgt_comp : ∀ g f (h : src g = tgt f), tgt (comp ⟨(g, f), h⟩) = tgt g
  comp_assoc : ∀ k g f (hkg : src k = tgt g) (hgf : src g = tgt f),
    comp ⟨(comp ⟨(k, g), hkg⟩, f), by rw [src_comp]; exact hgf⟩ =
    comp ⟨(k, comp ⟨(g, f), hgf⟩), by rw [tgt_comp]; exact hkg⟩
  id_comp : ∀ f, comp ⟨(idMor (tgt f), f), src_id (tgt f)⟩ = f
  comp_id : ∀ f, comp ⟨(f, idMor (src f)), (tgt_id (src f)).symm⟩ = f
  inv_comp : ∀ f, comp ⟨(inv f, f), src_inv f⟩ = idMor (src f)
  comp_inv : ∀ f, comp ⟨(f, inv f), (tgt_inv f).symm⟩ = idMor (tgt f)
  continuous_src : Continuous Mor Ob src
  continuous_tgt : Continuous Mor Ob tgt
  continuous_id : Continuous Ob Mor idMor
  continuous_inv : Continuous Mor Mor inv
  continuous_comp :
    Continuous (SubspaceTop (ProdTop Mor Mor) (fun p => src p.1 = tgt p.2)) Mor comp

/-- Two objects in a groupoid are isomorphic if there is a morphism between them. -/
def IsIso (G : TopGroupoid.{u}) (x y : G.Ob.carrier) : Prop :=
  ∃ f : G.Mor.carrier, G.src f = x ∧ G.tgt f = y

/-- A topological groupoid is skeletal if any two isomorphic objects are equal. -/
def IsSkeletal (G : TopGroupoid.{u}) : Prop :=
  ∀ x y : G.Ob.carrier, IsIso G x y → x = y

/-- A continuous functor between topological groupoids. -/
structure TopFunctor (C D : TopGroupoid.{u}) where
  obj : C.Ob.carrier → D.Ob.carrier
  map : C.Mor.carrier → D.Mor.carrier
  continuous_obj : Continuous C.Ob D.Ob obj
  continuous_map : Continuous C.Mor D.Mor map
  map_src : ∀ f, D.src (map f) = obj (C.src f)
  map_tgt : ∀ f, D.tgt (map f) = obj (C.tgt f)
  map_id : ∀ x, map (C.idMor x) = D.idMor (obj x)
  map_comp : ∀ g f (h : C.src g = C.tgt f),
    map (C.comp ⟨(g, f), h⟩) =
      D.comp ⟨(map g, map f), by rw [map_src, map_tgt, h]⟩

/-- The identity continuous functor on a topological groupoid. -/
def TopFunctor.id (C : TopGroupoid.{u}) : TopFunctor C C where
  obj x := x
  map f := f
  continuous_obj _ hU := hU
  continuous_map _ hU := hU
  map_src _ := rfl
  map_tgt _ := rfl
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Composition of continuous functors between topological groupoids. -/
def TopFunctor.comp {C D E : TopGroupoid.{u}}
    (G : TopFunctor D E) (F : TopFunctor C D) : TopFunctor C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  continuous_obj U hU := F.continuous_obj _ (G.continuous_obj U hU)
  continuous_map U hU := F.continuous_map _ (G.continuous_map U hU)
  map_src f := by rw [G.map_src, F.map_src]
  map_tgt f := by rw [G.map_tgt, F.map_tgt]
  map_id x := by rw [F.map_id, G.map_id]
  map_comp g f h := by rw [F.map_comp g f h, G.map_comp]

/-- A continuous natural isomorphism between two continuous functors `F, G : C → D`. -/
structure TopNatIso {C D : TopGroupoid.{u}} (F G : TopFunctor C D) where
  hom : C.Ob.carrier → D.Mor.carrier
  inv : C.Ob.carrier → D.Mor.carrier
  continuous_hom : Continuous C.Ob D.Mor hom
  continuous_inv : Continuous C.Ob D.Mor inv
  src_hom : ∀ x, D.src (hom x) = F.obj x
  tgt_hom : ∀ x, D.tgt (hom x) = G.obj x
  src_inv : ∀ x, D.src (inv x) = G.obj x
  tgt_inv : ∀ x, D.tgt (inv x) = F.obj x
  naturality : ∀ f,
    D.comp ⟨(G.map f, hom (C.src f)), by rw [G.map_src, tgt_hom]⟩ =
    D.comp ⟨(hom (C.tgt f), F.map f), by rw [src_hom, F.map_tgt]⟩
  hom_inv : ∀ x, D.comp ⟨(hom x, inv x), by rw [src_hom, tgt_inv]⟩ = D.idMor (G.obj x)
  inv_hom : ∀ x, D.comp ⟨(inv x, hom x), by rw [src_inv, tgt_hom]⟩ = D.idMor (F.obj x)

/-- Equivalence of topological groupoids via continuous functors and continuous natural
isomorphisms. -/
def IsEquivalent (C D : TopGroupoid.{u}) : Prop :=
  ∃ (F : TopFunctor C D) (K : TopFunctor D C),
    Nonempty (TopNatIso (TopFunctor.comp K F) (TopFunctor.id C)) ∧
    Nonempty (TopNatIso (TopFunctor.comp F K) (TopFunctor.id D))

/-- Topological indistinguishability of isomorphic objects does not imply that a
topological groupoid is equivalent to a skeletal topological groupoid. -/
theorem main :
    ¬ (∀ G : TopGroupoid.{u},
        (∀ x y : G.Ob.carrier, IsIso G x y → TopIndistinguishable G.Ob x y) →
        ∃ H : TopGroupoid.{u}, IsSkeletal H ∧ IsEquivalent G H) := by
  sorry

end OMA.S_mo_418590
