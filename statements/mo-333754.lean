import Mathlib

/-!
# Straightening of a marked simplicial set

Source: https://mathoverflow.net/questions/333754

Claim: For every quasi-category X, let φ be the identity of its homotopy coherent
realization and equip X with the marking X♯ of all edges. For every vertex x of X,
every edge of the marked straightening St⁺_φ(X♯)(x) is marked.

We use the right cone X ⋆ Δ⁰ of HTT §3.2.1, writing maps from x to the cone point.
In this convention the square in the question is at vertex 0 of Δ². Reversing the
order of vertices gives the question's left-cone convention with vertex 2. These
conventions give the same universal claim since opposites preserve quasi-categories.

Only simplicial degree 1 of the mapping spaces is needed. In that degree coherent
realization of a simplex has an arrow i → j for each pair of nested subsets of
[i,j] containing both endpoints, with composition given by levelwise union.
Coherent realization of the cone is the colimit of these categories over the
coned simplices of X, including a separate cone point. These simplices present
the cone: base faces omit the cone point and repeated cone vertices are
degeneracies. The presentation below imposes simplex restriction, composition
in each simplex, and category laws. Mapping into the cone point gives the edge
type of straightening for the identity base map. Paths between two base vertices
stay in the base, since there are no arrows out of the cone point except its
identity. The marking is the image of the coned edges of X under precomposition
in degree 1, as in HTT Definition 3.2.1.2.
-/

namespace OMA.S_mo_333754

open CategoryTheory Opposite

/-- An edge in the nerve of a poset of subsets. -/
structure Flag (A : Type) where
  low : Set A
  high : Set A

def Flag.Between {A : Type} [Preorder A] (F : Flag A) (i j : A) : Prop :=
  i ∈ F.low ∧ j ∈ F.low ∧ F.low ⊆ F.high ∧ F.high ⊆ Set.Icc i j

def Flag.map {A B : Type} (F : Flag A) (f : A → B) : Flag B :=
  ⟨f '' F.low, f '' F.high⟩

def Flag.union {A : Type} (F G : Flag A) : Flag A :=
  ⟨F.low ∪ G.low, F.high ∪ G.high⟩

def Flag.single {A : Type} (i : A) : Flag A := ⟨{i}, {i}⟩

abbrev Simplex (X : SSet.{0}) (n : ℕ) := X.obj (op (SimplexCategory.mk n))

abbrev Vertex (X : SSet.{0}) := Simplex X 0

abbrev ConeIndex (n : ℕ) := WithTop (Fin (n + 1))

def vertex {X : SSet} {n : ℕ} (s : Simplex X n) (i : Fin (n + 1)) : Vertex X :=
  X.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk n) i).op s

def label {X : SSet} {n : ℕ} (s : Simplex X n) (i : ConeIndex n) : Option (Vertex X) :=
  Option.map (vertex s) i

def extend {m n : ℕ} (θ : (SimplexCategory.mk m) ⟶ (SimplexCategory.mk n)) (i : ConeIndex m) : ConeIndex n :=
  Option.map θ.toOrderHom i

/-- Terms for arrows in simplicial degree 1 of the coherent realization of the cone. -/
inductive Path (X : SSet.{0}) : Option (Vertex X) → Option (Vertex X) → Type where
  | id : ∀ (a : Option (Vertex X)), Path X a a
  | cell : ∀ {n : ℕ} (s : Simplex X n) (i j : ConeIndex n) (F : Flag (ConeIndex n)),
      F.Between i j → ∀ {a b : Option (Vertex X)},
      label s i = a → label s j = b → Path X a b
  | comp : ∀ {a b c : Option (Vertex X)}, Path X a b → Path X b c → Path X a c

/-- The relations for the colimit of the cone simplex categories in degree 1. -/
inductive PathRel (X : SSet.{0}) :
    ∀ {a b : Option (Vertex X)}, Path X a b → Path X a b → Prop where
  | refl : ∀ {a b : Option (Vertex X)} (p : Path X a b), PathRel X p p
  | comp : ∀ {a b c : Option (Vertex X)} {p p' : Path X a b} {q q' : Path X b c},
      PathRel X p p' → PathRel X q q' → PathRel X (.comp p q) (.comp p' q')
  | id_comp : ∀ {a b : Option (Vertex X)} (p : Path X a b),
      PathRel X (.comp (.id a) p) p
  | comp_id : ∀ {a b : Option (Vertex X)} (p : Path X a b),
      PathRel X (.comp p (.id b)) p
  | assoc : ∀ {a b c d : Option (Vertex X)}
      (p : Path X a b) (q : Path X b c) (r : Path X c d),
      PathRel X (.comp (.comp p q) r) (.comp p (.comp q r))
  | cell_id : ∀ {n : ℕ} (s : Simplex X n) (i : ConeIndex n)
      (h : (Flag.single i).Between i i),
      PathRel X (.cell s i i (.single i) h rfl rfl) (.id (label s i))
  | cell_comp : ∀ {n : ℕ} (s : Simplex X n) (i j k : ConeIndex n)
      (F G : Flag (ConeIndex n)) (hF : F.Between i j) (hG : G.Between j k)
      (h : (F.union G).Between i k),
      PathRel X (.comp (.cell s i j F hF rfl rfl) (.cell s j k G hG rfl rfl))
        (.cell s i k (F.union G) h rfl rfl)
  | restrict : ∀ {m n : ℕ} (s : Simplex X n) (θ : (SimplexCategory.mk m) ⟶ (SimplexCategory.mk n))
      (i j : ConeIndex m) (F : Flag (ConeIndex m))
      (h : F.Between i j) (h' : (F.map (extend θ)).Between (extend θ i) (extend θ j))
      {a b : Option (Vertex X)}
      (ha : label (X.map θ.op s) i = a) (hb : label (X.map θ.op s) j = b)
      (ha' : label s (extend θ i) = a) (hb' : label s (extend θ j) = b),
      PathRel X (.cell (X.map θ.op s) i j F h ha hb)
        (.cell s (extend θ i) (extend θ j) (F.map (extend θ)) h' ha' hb')

def Edge (X : SSet.{0}) (x : Vertex X) :=
  Quot (@PathRel X (some x) none)

def coneEdgeFlag : Flag (ConeIndex 1) :=
  ⟨{↑(0 : Fin 2), ⊤}, {↑(0 : Fin 2), ↑(1 : Fin 2), ⊤}⟩

/-- The edge from the cone arrow at the source of f to its composite through f. -/
def coneEdge {X : SSet} (f : Simplex X 1) : Path X (some (vertex f 0)) none :=
  .cell f (↑(0 : Fin 2)) ⊤ coneEdgeFlag (by
    simp [coneEdgeFlag, Flag.Between, Set.insert_subset_iff, Set.singleton_subset_iff]) rfl rfl

def Marked {X : SSet} {x : Vertex X} (e : Edge X x) : Prop :=
  ∃ (f : Simplex X 1) (g : Path X (some x) (some (vertex f 0))),
    e = Quot.mk (@PathRel X (some x) none) (Path.comp g (coneEdge f))

theorem main : ∀ (X : SSet.{0}), X.Quasicategory →
    ∀ (x : Vertex X) (e : Edge X x), Marked e := by
  sorry

end OMA.S_mo_333754
