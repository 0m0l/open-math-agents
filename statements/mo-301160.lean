import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# MO 301160. Homological transfer by a terminating integer search

Finite integral chain formulation. All vectors are indexed by oriented simplices.
For a simplicial map f : M^m → N^n and q = n-p, take the following four blocks,
using zero groups outside the dimension range.

* U = C^q(N), T = C^q(M), V = C_p(sd N), S = C_(m-q)(M).
  Subdivide the input cycle by summing flags of faces with permutation signs.
* A : U → V sends a simplex cochain to its oriented dual block (the sum of
  maximal flags starting at that face), P : U → T is simplicial pullback
  (row σ is the coordinate at fσ, or zero for a collapsed simplex), and
  D : T → S caps with the fundamental cycle. For D sum, over top simplices,
  the signed entry at the back face row and front face column. Order
  vertices by image, breaking ties arbitrarily, and use the degree signs
  making the cap differentials commute. One can also use dual blocks on
  M and the simplicial last-vertex map to return to the given triangulation.

The inputs below are integer matrices. The theorem works more generally for
any such finite chain presentation. For A, local data come from filtering
flags of sd N by their minimal face, ordered by increasing dimension.
The layer at σ is the relative chain complex of the dual block modulo its
boundary (the cone on the subdivided link relative to its base). The layer
on the cochain side is a single generator in degree n-dim σ. Its image
is the oriented top cycle of that relative complex. Thus the diagonal
mapping cone is precisely the relative complex augmented by this generator.
Diagonal exactness is the local integral homology sphere condition on links.
All local tests only use entries within a single layer. They can alternatively
be checked on the finite incidence matrices by integral row and column operations.

We derive global existence and uniqueness modulo coboundaries by a finite
filtration argument. No global duality isomorphism, induced homology map,
dual cocycle, or oracle for integer systems is supplied. The algorithm
only reads the four blocks, the central matrices and the input cycle.
It searches synchronously for a cocycle u and a bounding chain b with
A u = c + ∂b. It outputs D(P u). We prove that this is a cycle, every
cycle input eventually succeeds, and the output class agrees with the
dual-pullback-dual construction for every homologous input representative.
-/

namespace OMA.S_mo_301160

abbrev Vec (r : ℕ) := Fin r → ℤ
abbrev Mat (r s : ℕ) := Fin s → Fin r → ℤ

def act {r s : ℕ} (A : Mat r s) (v : Vec r) : Vec s :=
  fun i => ∑ j, A i j * v j

structure Block where
  prev : ℕ
  size : ℕ
  nextSize : ℕ
  incoming : Mat prev size
  outgoing : Mat size nextSize

  sq : ∀ x, act outgoing (act incoming x) = 0

def Cycle (B : Block) (c : Vec B.size) := act B.outgoing c = 0

structure ChainMatrix (B C : Block) where
  prev : Mat B.prev C.prev
  now : Mat B.size C.size
  nextMat : Mat B.nextSize C.nextSize
  left : ∀ x, act now (act B.incoming x) = act C.incoming (act prev x)
  right : ∀ x, act C.outgoing (act now x) = act nextMat (act B.outgoing x)

def Equivalent (B : Block) (x y : Vec B.size) : Prop :=
  ∃ b, x = y + act B.incoming b

abbrev PairV (r s : ℕ) := Vec r × Vec s

/-- k is the number of faces. In the first summand each flag is indexed
by its first face. In the second a simplex indexes itself. -/
structure Layers (k r s : ℕ) where
  first : Fin r → Fin k
  second : Fin s → Fin k
  distinct : Function.Injective second

def Below {k r s : ℕ} (L : Layers k r s) (i : ℕ) (x : PairV r s) : Prop :=
  (∀ j, (L.first j).val < i → x.1 j = 0) ∧
  (∀ j, (L.second j).val < i → x.2 j = 0)

def sliceAt {k r s : ℕ} (L : Layers k r s) (i : ℕ) (x : PairV r s) : PairV r s :=
  (fun j => if (L.first j).val = i then x.1 j else 0,
   fun j => if (L.second j).val = i then x.2 j else 0)

/-- The diagonal complexes for successive layers are exact. Both arrows
are triangular with respect to the stated coordinate partition. -/
def LocalData {k a b c d e g : ℕ} (I : Layers k a b) (J : Layers k c d)
    (K : Layers k e g) (f : PairV a b → PairV c d) (h : PairV c d → PairV e g) : Prop :=
  (∀ i x, Below I i x → Below J i (f x)) ∧
  (∀ i y, Below J i y → Below K i (h y)) ∧
  ∀ i, i < k → ∀ y, sliceAt K i (h (sliceAt J i y)) = 0 →
    ∃ x, sliceAt J i (f (sliceAt I i x)) = sliceAt J i y

def step {a b c d : ℕ} (boundary : Mat a c) (dual : Mat b c)
    (delta : Mat b d) (x : PairV a b) : PairV c d :=
  (act dual x.2 - act boundary x.1, act delta x.2)

structure LocalOrientation {U V : Block} (A : ChainMatrix U V) where
  k : ℕ
  leftSize : ℕ
  rightSize : ℕ
  before : Mat leftSize V.prev
  after : Mat U.nextSize rightSize
  before_sq : ∀ b, act V.incoming (act before b) = 0
  after_sq : ∀ b, act after (act U.outgoing b) = 0
  L : Layers k leftSize U.prev
  I : Layers k V.prev U.size
  J : Layers k V.size U.nextSize
  K : Layers k V.nextSize rightSize
  first : LocalData L I J (step before A.prev U.incoming) (step V.incoming A.now U.outgoing)
  second : LocalData I J K (step V.incoming A.now U.outgoing) (step V.outgoing A.nextMat after)

def trial (U V : Block) (A : Mat U.size V.size) (c : Vec V.size)
    (k : ℕ) : Option (Vec U.size) :=
  match (Encodable.decode k : Option (Vec U.size × Vec V.prev)) with
  | none => none
  | some (u,b) =>
    if act U.outgoing u = 0 ∧ act A u = c + act V.incoming b then some u else none

def search (U V : Block) (A : Mat U.size V.size) (c : Vec V.size) :
    ℕ → Option (Vec U.size)
  | 0 => none
  | k + 1 => (search U V A c k).or (trial U V A c k)

def run (U V T S : Block) (A : Mat U.size V.size) (P : Mat U.size T.size)
    (D : Mat T.size S.size) (c : Vec V.size) (k : ℕ) : Option (Vec S.size) :=
  (search U V A c k).map (fun u => act D (act P u))

theorem main : ∀ {U V T S : Block} (A : ChainMatrix U V) (P : ChainMatrix U T)
    (D : ChainMatrix T S) (_o : LocalOrientation A) (c : Vec V.size) (_hc : Cycle V c),
    (∃ k, ∀ j ≥ k, ∃ d, run U V T S A.now P.now D.now c j = some d) ∧
    (∀ k d, run U V T S A.now P.now D.now c k = some d →
      Cycle S d ∧
      (∃ u, Cycle U u ∧ Equivalent V (act A.now u) c ∧ d = act D.now (act P.now u)) ∧
      (∀ c' u', Equivalent V c' c → Cycle U u' → Equivalent V (act A.now u') c' →
        Equivalent S d (act D.now (act P.now u')))) ∧
    (∀ u v, Cycle U u → Cycle U v → Equivalent V (act A.now u) (act A.now v) →
      Equivalent U u v) := by
  sorry

end OMA.S_mo_301160
