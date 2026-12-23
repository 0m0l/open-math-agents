import Mathlib

namespace OMA.S_mo_352180
namespace Links
open Finset
structure Surf where
  V : Type
  [fin : Fintype V]
  [ne : Nonempty V]
  tri : V → V → V → Prop
  rot : ∀ {a b c}, tri a b c → tri b c a
  unique : ∀ {a b c d}, tri a b c → tri a b d → c = d
  deg : V → ℕ
  low : ∀ a, 3 ≤ deg a
  star : ∀ a, ∃ s : ℤ → V, (∀ i, s i ≠ a) ∧
    (∀ i j, s i = s j ↔ (i : ZMod (deg a)) = (j : ZMod (deg a))) ∧
    (∀ b c, tri a b c ↔ ∃ i, s i = b ∧ s (i+1) = c)
  conn : ∀ p : V → Prop, (∀ a b c, tri a b c → p a → p b) → ∀ a b, p a → p b
instance (S : Surf) : Fintype S.V := S.fin
instance (S : Surf) : Nonempty S.V := S.ne

def curv (S : Surf) : ℤ := ∑ a : S.V, (6 - (S.deg a : ℤ))

/- Closed connected orientable surfaces, in oriented triangle notation.
   Each triangle is listed in its three cyclic orders. We forget orientation
   when comparing triangulations. By surface classification their unmarked PL
   types are indexed by genus, and curv is six times the Euler characteristic. -/
def OK (L : Finset ℕ) (S : Surf) := ∀ a, S.deg a ∈ L

def faces {W : Type} (S : Surf) (f : S.V → W) : Set (Set W) :=
  {t | ∃ a b c, S.tri a b c ∧ t = {f a, f b, f c}}

def iso (S T : Surf) := ∃ e : S.V ≃ T.V, faces S e = faces T id ∧
  ∀ a, T.deg (e a) = S.deg a

-- Record the incidence changes of the elementary moves alongside their faces.
open Classical in
def splitFace (S T : Surf) : Prop :=
  ∃ (e : Option S.V ≃ T.V) (a b c : S.V), S.tri a b c ∧
    (let x := e (some a)
     let y := e (some b)
     let z := e (some c)
     let w := e none
     faces T id = (faces S (e ∘ some) \ {{x,y,z}}) ∪
       {{w,x,y},{w,y,z},{w,z,x}}) ∧
    T.deg (e none) = 3 ∧
    ∀ i, T.deg (e (some i)) = S.deg i + (if i ∈ ({a,b,c} : Set S.V) then 1 else 0)

open Classical in
def flipEdge (S T : Surf) : Prop :=
  ∃ (e : S.V ≃ T.V) (a b c d : S.V), S.tri a b c ∧ S.tri b a d ∧
    c ≠ d ∧ (¬ ∃ i, S.tri c d i) ∧
    (let x := e a
     let y := e b
     let z := e c
     let w := e d
     faces T id = (faces S e \ {{x,y,z},{x,y,w}}) ∪ {{x,z,w},{y,z,w}}) ∧
    ∀ i, T.deg (e i) + (if i ∈ ({a,b} : Set S.V) then 1 else 0) =
      S.deg i + (if i ∈ ({c,d} : Set S.V) then 1 else 0)

def step (L : Finset ℕ) (S T : Surf) :=
  OK L S ∧ OK L T ∧ (iso S T ∨ splitFace S T ∨ splitFace T S ∨ flipEdge S T)

def OrientableCase (L : Finset ℕ) :=
  (∀ g : ℕ, ∃ S : Surf, OK L S ∧ curv S = 12 - 12 * (g : ℤ)) ∧
  ∀ S T, OK L S → OK L T → curv S = curv T → Relation.ReflTransGen (step L) S T

/- Dimension-independent facet notation. Use the unrestricted Pachner
   characterization of PL type from the question. Vertices have natural
   number labels, up to relabelling. The link test uses the boundary of a
   simplex as the standard sphere. -/
abbrev K := Finset (Finset ℕ)

def verts (X : K) := X.biUnion id
def link (X : K) (v : ℕ) := (X.filter (v ∈ ·)).image (·.erase v)
def rename (X Y : K) := ∃ e : Equiv.Perm ℕ, Y = X.image (fun t => t.image e)
def patch (A B : Finset ℕ) : K := B.image fun b => A ∪ B.erase b

def bistellar (X Y : K) :=
  ∃ A B : Finset ℕ, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    X.filter (A ⊆ ·) = patch A B ∧ (∀ t ∈ X, ¬ B ⊆ t) ∧
    Y = (X \ patch A B) ∪ patch B A

def move (X Y : K) := rename X Y ∨ bistellar X Y ∨ bistellar Y X
def samePL := Relation.ReflTransGen move
def closedPL (n : ℕ) (X : K) :=
  X.Nonempty ∧ (∀ t ∈ X, t.card = n+1) ∧
    ∀ v ∈ verts X, samePL (patch ∅ (range (n+1))) (link X v)

-- The connected orientable sector is handled by OrientableCase.
-- All other surfaces (including disconnected ones) use facet notation.
def otherSurface (X : K) :=
  closedPL 2 X ∧ ¬ ∃ (S : Surf) (f : S.V ↪ ℕ),
    ∀ t : Finset ℕ, t ∈ X ↔ (t : Set ℕ) ∈ faces S f

def sufficient (domain P : K → Prop) :=
  let good := fun X => domain X ∧ ∀ v ∈ verts X, P (link X v)
  (∀ X, domain X → ∃ Y, good Y ∧ samePL X Y) ∧
  ∀ X Y, good X → good Y → samePL X Y →
    Relation.ReflTransGen (fun A B => good A ∧ good B ∧ move A B) X Y

-- The requested scheme must work at least in dimensions two and three.
-- Both surface sectors use exactly the same allowed polygon sizes.
-- No numerical upper bound on the size is needed for the negative answer.
def scheme :=
  (∃ L : Finset ℕ, (∀ k ∈ L, 3 ≤ k) ∧ OrientableCase L ∧
    sufficient otherSurface (fun X => (verts X).card ∈ L)) ∧
  (∃ L : Finset K, (∀ X ∈ L, samePL (patch ∅ (range 4)) X) ∧
    sufficient (closedPL 3) (fun X => ∃ Y ∈ L, rename Y X))
end Links

theorem main : Links.scheme := by sorry
end OMA.S_mo_352180
