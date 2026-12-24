import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.ByContra

/-!
# Characterising simple modules in the stable Auslander algebra

Source: https://mathoverflow.net/questions/502027

Direct an edge between two distinct indecomposable projective B-modules when
their Hom space is nonzero. The projectives corresponding to simple modules
form the unique independent set hit by an outgoing edge from each outside
vertex.

We use the bound-quiver representation model of A-modules. The category of
representations satisfying the relations is specified by its objects; its
morphisms are all arrow-compatible families of linear maps. The standard
vertex simples and their projective covers supply the data in BoundQuiver.
For KQ/I the cover at i is the representation on paths from i modulo I. Its
augmentation is the projection onto the trivial path. A subrepresentation
surjecting onto this augmentation contains the trivial path generator, since
acyclicity leaves only the trivial path at i; it therefore contains every
path class. The path representation is projective by evaluation at i.
The vertex representations exhaust the simples: a nonzero representation
maps onto the vertex simple at a first vertex of its support.

If e_X denotes the summand idempotent of X in the stable endomorphism algebra
B, then the right projective attached to X is e_X B. The corner e_Y B e_X
identifies both its Hom space into e_Y B and the stable maps from X to Y.
Thus the graph in the conclusion can be constructed from B alone.
-/

universe u v w z

namespace OMA.S_mo_502027

variable {K : Type u} [Field K] {V : Type v}

/-- Representations of a quiver, prior to imposing its relations. -/
structure Rep (Q : V → V → Type w) where
  space : V → Type u
  [add : ∀ i, AddCommGroup (space i)]
  [mod : ∀ i, Module K (space i)]
  arrow : ∀ {i j}, Q i j → (space i →ₗ[K] space j)

variable {Q : V → V → Type w}

instance (X : Rep (K := K) Q) (i : V) : AddCommGroup (X.space i) := X.add i

instance (X : Rep (K := K) Q) (i : V) : Module K (X.space i) := X.mod i

/-- Ordinary module morphisms in vertex coordinates. -/
structure Hom (X Y : Rep (K := K) Q) where
  app : ∀ i, X.space i →ₗ[K] Y.space i
  comm : ∀ {i j} (a : Q i j) (x : X.space i),
    app j (X.arrow a x) = Y.arrow a (app i x)

def Hom.comp {X Y Z : Rep (K := K) Q} (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  app i := (g.app i).comp (f.app i)
  comm a x := by
    simp only [LinearMap.comp_apply, f.comm, g.comm]

def Hom.id (X : Rep (K := K) Q) : Hom X X :=
  ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

def Hom.zero (X Y : Rep (K := K) Q) : Hom X Y :=
  ⟨fun _ => 0, fun _ _ => by simp⟩

def Epi {X Y : Rep (K := K) Q} (f : Hom X Y) : Prop :=
  ∀ i, Function.Surjective (f.app i)

def Isomorphic (X Y : Rep (K := K) Q) : Prop :=
  ∃ (f : Hom X Y) (g : Hom Y X), g.comp f = Hom.id X ∧ f.comp g = Hom.id Y

def Nonzero (X : Rep (K := K) Q) : Prop :=
  ∃ (i : V) (x : X.space i), x ≠ 0

/-- The nonzero representations with no nontrivial direct summand. -/
def Indecomp (X : Rep (K := K) Q) : Prop :=
  Nonzero X ∧ ∀ {Y : Rep (K := K) Q} (f : Hom X Y) (g : Hom Y X),
    f.comp g = Hom.id Y → Nonzero Y → g.comp f = Hom.id X

def IsProjective (valid : Rep (K := K) Q → Prop) (P : Rep (K := K) Q) : Prop :=
  ∀ ⦃X Y⦄, valid X → valid Y → ∀ (e : Hom X Y), Epi e →
    ∀ f : Hom P Y, ∃ lift : Hom P X, e.comp lift = f

/-- Standard vertex simples and projective covers in a bound-quiver category. -/
structure BoundQuiver (Q : V → V → Type w) where
  rank : V → ℕ
  increasing : ∀ {i j}, Q i j → rank i < rank j
  valid : Rep (K := K) Q → Prop
  simple : V → Rep (K := K) Q
  simpleValid : ∀ i, valid (simple i)
  coordinate : ∀ i, (simple i).space i ≃ₗ[K] K
  away : ∀ {i j}, j ≠ i → ∀ x : (simple i).space j, x = 0
  cover : V → Rep (K := K) Q
  coverValid : ∀ i, valid (cover i)
  coverProjective : ∀ i, IsProjective valid (cover i)
  augment : ∀ i, Hom (cover i) (simple i)
  augmentEpi : ∀ i, Epi (augment i)
  coverEssential : ∀ {X i} (f : Hom X (cover i)), Epi ((augment i).comp f) → Epi f

variable (A : BoundQuiver (K := K) Q)

def Factors {X Y : Rep (K := K) Q} (f : Hom X Y) : Prop :=
  ∃ P, A.valid P ∧ IsProjective A.valid P ∧
    ∃ (a : Hom X P) (b : Hom P Y), b.comp a = f

/-- A full list of representatives of nonprojective indecomposables. -/
structure Representatives (I : Type z) where
  obj : I → Rep (K := K) Q
  valid : ∀ x, A.valid (obj x)
  indecomp : ∀ x, Indecomp (obj x)
  nonprojective : ∀ x, ¬ IsProjective A.valid (obj x)
  complete : ∀ X, A.valid X → Indecomp X → ¬ IsProjective A.valid X →
    ∃ x, Isomorphic (obj x) X
  distinct : ∀ {x y}, Isomorphic (obj x) (obj y) → x = y

variable {I : Type z}

/-- The nonzero stable Hom relation, with the diagonal removed. The stable
Yoneda identification sends this to the nonzero Hom relation on projective
B-modules. Maps factoring through projectives are precisely the zero class. -/
def Edge (M : Representatives A I) (x y : I) : Prop :=
  x ≠ y ∧ ∃ f : Hom (M.obj x) (M.obj y), ¬ Factors A f

def AbsorbingIndependent (E : I → I → Prop) (S : Set I) : Prop :=
  (∀ ⦃x y⦄, x ∈ S → y ∈ S → ¬ E x y) ∧
  (∀ ⦃x⦄, x ∉ S → ∃ y ∈ S, E x y)

def SimpleVertices (M : Representatives A I) : Set I :=
  {x | ∃ i, Isomorphic (M.obj x) (A.simple i)}

/-- The simple vertices are intrinsically recovered from the stable Hom relation. -/
theorem main :
    ∀ (K : Type u) [Field K] (V : Type v) (Q : V → V → Type w)
      (I : Type z) (A : BoundQuiver (K := K) Q) (M : Representatives A I),
      ∀ S : Set I, AbsorbingIndependent (Edge A M) S ↔ S = SimpleVertices A M := by sorry

end OMA.S_mo_502027
