import Mathlib
namespace OMA.S_mo_106451
open CategoryTheory MonoidalCategory Simplicial Opposite
open scoped Simplicial
-- Use the classifying space of the entire category, as in the
-- group-completion convention for symmetric monoidal categories.
-- The counterexample consists entirely of groupoids, so taking
-- maximal subgroupoids gives the same example.
namespace Cof
noncomputable section
abbrev D := SimplexCategoryᵒᵖ
abbrev Space := SSet.{0}
abbrev Diagram := D ⥤ Space
def diag (Y : Diagram) : Space := Functor.diag D ⋙ Functor.uncurry.obj Y
def components (Y : Diagram) : Space := Y ⋙ SSet.π₀Functor

-- Detect pi_1 by representations in arbitrary groups. Edge labels satisfy
-- the triangle law, and changes of trivialization are fixed at the basepoint.
def Flat (X : Space) {G : Type} [Group G] (a : X _⦋1⦌ → G) : Prop :=
  ∀ t : X _⦋2⦌, a (X.δ 2 t) * a (X.δ 0 t) = a (X.δ 1 t)
def Gauge (X : Space) {G : Type} [Group G] (x : X _⦋0⦌)
    (a b : X _⦋1⦌ → G) : Prop :=
  ∃ u : X _⦋0⦌ → G, u x = 1 ∧ ∀ e : X _⦋1⦌,
    a e * u (X.δ 0 e) = u (X.δ 1 e) * b e

-- On the marked component the gauge classes are Hom(pi_1,G).
-- On other components they are conjugacy classes of representations.
-- With bijectivity on components, testing every marking and every G
-- detects isomorphisms of fundamental groups by Yoneda.
def OnLoops {X Y : Space} (f : X ⟶ Y) : Prop :=
  ∀ (G : Type) [Group G] (x : X _⦋0⦌),
    (∀ a : X _⦋1⦌ → G, Flat X a → ∃ b : Y _⦋1⦌ → G, Flat Y b ∧
      Gauge X x a (fun e => b (f.app _ e))) ∧
    (∀ a b : Y _⦋1⦌ → G, Flat Y a → Flat Y b →
      Gauge X x (fun e => a (f.app _ e)) (fun e => b (f.app _ e)) →
      Gauge Y (f.app _ x) a b)

-- Higher homotopy groups via relative maps of cubes.
abbrev Box (n : ℕ) := Fin (n+2) → unitInterval
def bd (n : ℕ) : Set (Box n) := {p | ∃ i, p i = 0 ∨ p i = 1}
def Higher {X Y : TopCat.{0}} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (x : X),
    (∀ b : C(Box n, Y), (∀ p ∈ bd n, b p = f x) →
      ∃ a : C(Box n, X), (∀ p ∈ bd n, a p = x) ∧
        ContinuousMap.HomotopicRel (f.hom.comp a) b (bd n)) ∧
    (∀ a b : C(Box n, X), (∀ p ∈ bd n, a p = x) → (∀ p ∈ bd n, b p = x) →
      ContinuousMap.HomotopicRel (f.hom.comp a) (f.hom.comp b) (bd n) →
      ContinuousMap.HomotopicRel a b (bd n))

def Weak (X Y : Space) : Prop :=
  ∃ f : X ⟶ Y, Function.Bijective (SSet.mapπ₀ f) ∧ OnLoops f ∧ Higher (SSet.toTop.map f)
abbrev SameType := Relation.EqvGen Weak

def ht {X Y : Space} : (X ⟶ Y) → (X ⟶ Y) → Prop :=
  Relation.EqvGen (fun f g => Nonempty (SSet.Homotopy f g))
def pair {U X Y : Space} (f : U ⟶ X) (g : U ⟶ Y) : U ⟶ X ⊗ Y :=
  CartesianMonoidalCategory.lift f g

def mulN (C : Type) [Category.{0} C] [MonoidalCategory C] :
    nerve C ⊗ nerve C ⟶ nerve C where
  app _ := ↾fun t => (t.1.prod' t.2) ⋙ tensor C
  naturality _ _ _ := rfl

abbrev vertex {C : Type} [Category.{0} C] (x : C) : (nerve C) _⦋0⦌ :=
  ComposableArrows.mk₀ x

-- Weibel IV, Definition 4.4. Localization is written in fractions:
-- every class has a numerator after translation, and equal images
-- become equal after one translation. H-map compatibility gives products.
def Completion {C : Type} [Category.{0} C] [MonoidalCategory C]
    {Y : Space} (η : nerve C ⟶ Y) (m : Y ⊗ Y ⟶ Y) : Prop :=
  let e := η.app _ (vertex (𝟙_ C))
  let add := fun a b : Y _⦋0⦌ => m.app _ (a,b)
  let v := fun x : C => η.app _ (vertex x)
  ht (pair (SSet.const e) (𝟙 Y) ≫ m) (𝟙 Y) ∧
  ht (pair (𝟙 Y) (SSet.const e) ≫ m) (𝟙 Y) ∧
  (∀ (U : Space) (a b : U ⟶ Y), ht (pair a b ≫ m) (pair b a ≫ m)) ∧
  (∀ (U : Space) (a b c : U ⟶ Y),
    ht (pair (pair a b ≫ m) c ≫ m) (pair a (pair b c ≫ m) ≫ m)) ∧
  ht (mulN C ≫ η) ((η ⊗ₘ η) ≫ m) ∧
  (∀ a, ∃ b, SSet.π₀.mk (add a b) = SSet.π₀.mk e ∧ SSet.π₀.mk (add b a) = SSet.π₀.mk e) ∧
  (∀ a, ∃ x y, SSet.π₀.mk (add a (v x)) = SSet.π₀.mk (v y)) ∧
  (∀ x y, SSet.π₀.mk (v x) = SSet.π₀.mk (v y) → ∃ z : C,
    SSet.π₀.mk (vertex (z ⊗ x)) = SSet.π₀.mk (vertex (z ⊗ y))) ∧
  (∀ (R : Type) [CommRing R] (n : ℕ),
    let k := ModuleCat.of R R
    let h := SSet.homologyMap η k n
    (∀ b : ↥(Y.homology k n), ∃ (x : C) (a : ↥((nerve C).homology k n)),
      SSet.homologyMap (pair (SSet.const (v x)) (𝟙 Y) ≫ m) k n b = h a) ∧
    (∀ a b, h a = h b → ∃ x : C,
      SSet.homologyMap (nerveMap (tensorLeft x)) k n a =
      SSet.homologyMap (nerveMap (tensorLeft x)) k n b))

structure Input where
  X : D ⥤ Cat.{0,0}
  mon : ∀ i, MonoidalCategory (X.obj i)
  sym : ∀ i, letI := mon i; SymmetricCategory (X.obj i)
  maps : ∀ {i j} (f : i ⟶ j), letI := mon i; letI := mon j
    letI := sym i; letI := sym j
    (X.map f).toFunctor.Braided
  -- The underlying functors already compose strictly in Cat.
  -- Require agreement of the strong monoidal structures as well.
  id_coherence : ∀ i, letI := mon i; letI := sym i
    HEq (maps (𝟙 i)) (inferInstance : (𝟭 (X.obj i)).Braided)
  comp_coherence : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k),
    letI := mon i; letI := mon j; letI := mon k
    letI := sym i; letI := sym j; letI := sym k
    letI := maps f; letI := maps g
    HEq (maps (f ≫ g)) (inferInstance :
      ((X.map f).toFunctor ⋙ (X.map g).toFunctor).Braided)
  A : D → Cat.{0,0}
  contract : ∀ i, ContractibleSpace (SSet.toTop.obj (nerve (A i)))
  F : ∀ i, A i ⥤ X.obj i
  full : ∀ i, (F i).Full
  cof : ∀ (n : ℕ) (x : X.obj (op ⦋n⦌)), letI := mon (op ⦋n⦌)
    ∃ (b : X.obj (op ⦋n⦌)) (a : A (op ⦋0⦌)) (t : X.obj (op ⦋n+1⦌)) (i : Fin (n+2)),
      (X.map (SimplexCategory.δ i).op).toFunctor.obj t = x ⊗ b ∧
      (X.map (SimplexCategory.const ⦋0⦌ ⦋n+1⦌ i).op).toFunctor.obj t = (F _).obj a

-- Quantify over natural models of degreewise group completion.
-- The comparison is between the resulting homotopy types themselves,
-- so its failure excludes even an equivalence via an unrelated zigzag.
structure KModel (I : Input) where
  K : Diagram
  η : I.X ⋙ nerveFunctor ⟶ K
  mul : ∀ i, K.obj i ⊗ K.obj i ⟶ K.obj i
  completion : ∀ i, letI := I.mon i
    Completion (C := I.X.obj i) (η.app i) (mul i)
  compatible : ∀ {i j} (f : i ⟶ j),
    ht (mul i ≫ K.map f) ((K.map f ⊗ₘ K.map f) ≫ mul j)

end
end Cof
open Cof
-- The diagonal models realization of a simplicial space.
theorem main : ∀ (I : Input) (M : KModel I), SameType (diag M.K) (components M.K) := by sorry
end OMA.S_mo_106451
