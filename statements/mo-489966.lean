import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Picard group and sheaf cohomology of ind-schemes

Source: https://mathoverflow.net/questions/489966

As explained in the comments, for an ind-scheme `X = colim_n X_n` of integral proper schemes,
the groupoid of line bundles is the 2-limit `TwoLim_n G_n` of the groupoids `G_n` of line
bundles on `X_n`, and passing to Picard groups takes isomorphism classes `π₀`. In general `π₀`
need not commute with cofiltered 2-limits of groupoids, but for an inverse sequence of
groupoids `⋯ → G_2 → G_1 → G_0`:
1. The canonical comparison map `π₀(TwoLim G F) → lim_n π₀(G n)` is always surjective.
2. When every transition functor `F n : G (n + 1) ⥤ G n` is full (in particular, fully
   faithful, as for line bundles on integral proper schemes), the comparison map is a
   bijection `π₀(TwoLim G F) ≃ lim_n π₀(G n)`.
-/

open CategoryTheory

namespace OMA.S_mo_489966

/-- Objects of the 2-limit (homotopy limit) of an inverse sequence of groupoids
`⋯ →[F 1] G 1 →[F 0] G 0`: sequences `obj n : G n` equipped with isomorphisms
`trans n : (F n).obj (obj (n + 1)) ≅ obj n`. -/
structure TwoLimObj (G : ℕ → Type) [∀ n, Groupoid (G n)]
    (F : ∀ n, G (n + 1) ⥤ G n) where
  obj : ∀ n, G n
  trans : ∀ n, (F n).obj (obj (n + 1)) ≅ obj n

/-- An isomorphism between two objects of the 2-limit: a family of isomorphisms
`hom n : x.obj n ≅ y.obj n` commuting with the transition isomorphisms. -/
structure TwoLimIso {G : ℕ → Type} [∀ n, Groupoid (G n)]
    {F : ∀ n, G (n + 1) ⥤ G n} (x y : TwoLimObj G F) where
  hom : ∀ n, x.obj n ≅ y.obj n
  comm : ∀ n, (F n).map (hom (n + 1)).hom ≫ (y.trans n).hom = (x.trans n).hom ≫ (hom n).hom

/-- Isomorphism equivalence relation on objects of a groupoid `H`. -/
def isoSetoid (H : Type) [Groupoid H] : Setoid H where
  r a b := Nonempty (a ≅ b)
  iseqv :=
    { refl := fun a => ⟨Iso.refl a⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Connected components (isomorphism classes) `π₀(H)` of a groupoid `H`. -/
abbrev Pi0 (H : Type) [Groupoid H] : Type := Quotient (isoSetoid H)

/-- Induced map `π₀(F) : π₀(H₁) → π₀(H₂)` of a functor `F : H₁ ⥤ H₂`. -/
def pi0Map {H₁ H₂ : Type} [Groupoid H₁] [Groupoid H₂] (F : H₁ ⥤ H₂) : Pi0 H₁ → Pi0 H₂ :=
  Quotient.lift (fun x => Quotient.mk (isoSetoid H₂) (F.obj x))
    (fun _ _ ⟨e⟩ => Quotient.sound ⟨F.mapIso e⟩)

/-- Isomorphism equivalence relation on `TwoLimObj G F`. -/
def twoLimSetoid (G : ℕ → Type) [∀ n, Groupoid (G n)]
    (F : ∀ n, G (n + 1) ⥤ G n) : Setoid (TwoLimObj G F) where
  r x y := Nonempty (TwoLimIso x y)
  iseqv :=
    { refl := fun x => ⟨⟨fun n => Iso.refl (x.obj n), fun n => by simp⟩⟩
      symm := fun {x y} ⟨e⟩ => ⟨⟨fun n => (e.hom n).symm, fun n => by
        have h := e.comm n
        have h1 : (F n).map (e.hom (n + 1)).inv ≫ (F n).map (e.hom (n + 1)).hom = 𝟙 _ := by
          rw [← (F n).map_comp, Iso.inv_hom_id, (F n).map_id]
        calc (F n).map (e.hom (n + 1)).inv ≫ (x.trans n).hom
            = (F n).map (e.hom (n + 1)).inv ≫ ((x.trans n).hom ≫ (e.hom n).hom) ≫
                (e.hom n).inv := by simp [Category.assoc]
          _ = (F n).map (e.hom (n + 1)).inv ≫ ((F n).map (e.hom (n + 1)).hom ≫
                (y.trans n).hom) ≫ (e.hom n).inv := by rw [← h]
          _ = (y.trans n).hom ≫ (e.hom n).inv := by
              rw [← Category.assoc, ← Category.assoc, h1, Category.id_comp]⟩⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨⟨fun n => (e₁.hom n).trans (e₂.hom n), fun n => by
        simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
        rw [e₂.comm n, ← Category.assoc, e₁.comm n, Category.assoc]⟩⟩ }

/-- The inverse limit `lim_n π₀(G n)` of isomorphism-class sets. -/
def LimPi0 (G : ℕ → Type) [∀ n, Groupoid (G n)] (F : ∀ n, G (n + 1) ⥤ G n) : Type :=
  {c : ∀ n, Pi0 (G n) // ∀ n, pi0Map (F n) (c (n + 1)) = c n}

/-- Canonical comparison map `π₀(TwoLim G F) → lim_n π₀(G n)`. -/
def compare (G : ℕ → Type) [∀ n, Groupoid (G n)] (F : ∀ n, G (n + 1) ⥤ G n) :
    Quotient (twoLimSetoid G F) → LimPi0 G F :=
  Quotient.lift
    (fun x => ⟨fun n => Quotient.mk (isoSetoid (G n)) (x.obj n),
      fun n => Quotient.sound ⟨x.trans n⟩⟩)
    (fun _ _ ⟨e⟩ => Subtype.ext (funext fun n => Quotient.sound ⟨e.hom n⟩))

/-- For any inverse sequence of groupoids `G_n` with transition functors `F_n`, the comparison
map `π₀(TwoLim G F) → lim_n π₀(G n)` is always surjective, and is bijective whenever every
`F_n` is full. -/
theorem main :
    ∀ (G : ℕ → Type) [∀ n, Groupoid (G n)] (F : ∀ n, G (n + 1) ⥤ G n),
      Function.Surjective (compare G F) ∧
      ((∀ n, (F n).Full) → Function.Bijective (compare G F)) := by
  sorry

end OMA.S_mo_489966
