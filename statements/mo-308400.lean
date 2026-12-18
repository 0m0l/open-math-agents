import Mathlib

/-!
Source: https://mathoverflow.net/questions/308400
See also the author's formulation at https://math.stackexchange.com/questions/2884130.

The question asks for bounds on the size of one triangulation of `S^n` whose
simplicial maps into a fixed triangulation of `S^m` realize every homotopy
class. We formalize a necessary size bound and its consequence for the number
of classes. If the source has `v` vertices and the target has `w` vertices,
then the set of free homotopy classes of maps `S^n → S^m` is finite and has
at most `w^v` elements. Equivalently, if `w ≥ 2` and there are `q` classes,
the source needs at least `⌈log_w q⌉` vertices, and hence at least that many
nonempty simplices. For a simplex-boundary target, `w = m + 2`. We use free
homotopy to match the question's description in terms of all maps up to homotopy.
-/

namespace OMA.S_mo_308400

open scoped BigOperators

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Sphere (d : ℕ) :=
  ↥(Metric.sphere (0 : Euc (d + 1)) 1)

def sphereMapSetoid (n m : ℕ) : Setoid C(Sphere n, Sphere m) where
  r := ContinuousMap.Homotopic
  iseqv := ContinuousMap.Homotopic.equivalence

def SphereMapClasses (n m : ℕ) := Quotient (sphereMapSetoid n m)

def classOf {n m : ℕ} (f : C(Sphere n, Sphere m)) : SphereMapClasses n m :=
  Quotient.mk (sphereMapSetoid n m) f

variable {a b n m : ℕ}
variable {K : Geometry.SimplicialComplex ℝ (Euc a)}
variable {L : Geometry.SimplicialComplex ℝ (Euc b)}

/-- Regard a vertex of a face as a vertex of the complex. -/
def faceVertex {s : Finset (Euc a)} (hs : s ∈ K.faces)
    {v : Euc a} (hv : v ∈ s) : ↥K.vertices :=
  ⟨v, K.mem_vertices.mpr (K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v))⟩

/-- A simplicial vertex map takes the vertices of each face into one target face. -/
def TakesFaces (p : ↥K.vertices → ↥L.vertices) : Prop :=
  ∀ (s : Finset (Euc a)) (hs : s ∈ K.faces),
    ∃ t ∈ L.faces, ∀ (v : Euc a) (hv : v ∈ s), (p (faceVertex hs hv) : Euc b) ∈ t

/-- Via the specified homeomorphisms, the map of spheres sends a convex
combination in a source simplex to the same combination of its vertex images. -/
def Realizes (eK : ↥K.space ≃ₜ Sphere n) (eL : ↥L.space ≃ₜ Sphere m)
    (p : ↥K.vertices → ↥L.vertices) (f : C(Sphere n, Sphere m)) : Prop :=
  ∀ (s : Finset (Euc a)) (hs : s ∈ K.faces) (ι : Type) [Fintype ι]
    (w : ι → ℝ) (z : ι → Euc a) (hz : ∀ i, z i ∈ s)
    (x : ↥K.space), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∑ i, w i • z i) = (x : Euc a) →
      (eL.symm (f (eK x)) : Euc b) = ∑ i, w i • (p (faceVertex hs (hz i)) : Euc b)

theorem main : ∀ (a b n m : ℕ)
    (K : Geometry.SimplicialComplex ℝ (Euc a))
    (L : Geometry.SimplicialComplex ℝ (Euc b))
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (eK : ↥K.space ≃ₜ Sphere n) (eL : ↥L.space ≃ₜ Sphere m)
    (h : ∀ f : C(Sphere n, Sphere m),
      ∃ (p : ↥K.vertices → ↥L.vertices) (g : C(Sphere n, Sphere m)),
        TakesFaces p ∧ Realizes eK eL p g ∧ f.Homotopic g),
    Finite (SphereMapClasses n m) ∧
      Nat.card (SphereMapClasses n m) ≤ Nat.card ↥L.vertices ^ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.vertices ∧
      Nat.clog (Nat.card ↥L.vertices) (Nat.card (SphereMapClasses n m)) ≤ Nat.card ↥K.faces := by
  sorry

end OMA.S_mo_308400
