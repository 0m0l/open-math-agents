import Mathlib.Logic.Equiv.Defs

/-!
# Equivalence of Two Descriptions of Delzant Polytopes

Source: https://mathoverflow.net/questions/349009

Formalization answering MathOverflow #349009 on the equivalence between the
vertex-edge lattice-basis description of a Delzant polytope (Cannas da Silva)
and the half-space inward-conormal lattice-basis description (arXiv:1308.3224):
1. **Vertex-to-Conormal Smoothness**: At a vertex of a simple rational polytope
   whose edge directions `U₁, ..., Uₙ ∈ ℤⁿ` form a `ℤ`-basis of `ℤⁿ`, any
   primitive inward-pointing facet conormals `V₁, ..., Vₙ ∈ ℤⁿ` satisfying the
   dual pairing (`⟨Uᵢ, Vⱼ⟩ = 0` for `i ≠ j` and `⟨Uᵢ, Vᵢ⟩ > 0`) satisfy
   `⟨Uᵢ, Vᵢ⟩ = 1`, form a `ℤ`-basis of `ℤⁿ`, and every `k`-subset of conormals
   (for any `k`-codimensional face) extends to a `ℤ`-basis of `ℤⁿ`.
2. **Conormal-to-Vertex Smoothness**: Conversely, if the inward facet conormals
   `V₁, ..., Vₙ ∈ ℤⁿ` form a `ℤ`-basis of `ℤⁿ`, then any primitive edge vectors
   `U₁, ..., Uₙ ∈ ℤⁿ` satisfying the dual pairing satisfy `⟨Uᵢ, Vᵢ⟩ = 1` and
   form a `ℤ`-basis of `ℤⁿ`.
3. **Concrete Sheared 2D Witness**: Explicit unimodular Delzant vertex pair
   `witnessU = [(1, 1), (0, 1)]` and `witnessV = [(1, 0), (-1, 1)]`.
-/

namespace OMA.S_mo_349009

/-- Integer lattice vectors in `ℤⁿ`. -/
abbrev Vec (n : Nat) := Fin n → Int

/-- Sum of an integer-valued function on `Fin n`. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

/-- Standard Euclidean dot product on `ℤⁿ`. -/
def dot {n : Nat} (u v : Vec n) : Int :=
  sumFin (fun i => u i * v i)

/-- Integer linear combination `∑ i, c i • B i`. -/
def linComb {n m : Nat} (c : Fin m → Int) (B : Fin m → Vec n) : Vec n :=
  fun j => sumFin (fun i => c i * B i j)

/-- Standard `i`-th basis vector of `ℤⁿ`. -/
def stdBasis {n : Nat} (i : Fin n) : Vec n :=
  fun j => if i = j then 1 else 0

/-- A lattice vector `v ∈ ℤⁿ` is primitive if `⟨v, w⟩ = 1` for some `w ∈ ℤⁿ`. -/
def IsPrimitive {n : Nat} (v : Vec n) : Prop :=
  ∃ w : Vec n, dot v w = 1

/-- A family `B : Fin n → Vec n` is a `ℤ`-basis of `ℤⁿ` if every `x ∈ ℤⁿ`
is uniquely an integer linear combination of `B`. -/
def IsZBasis {n : Nat} (B : Fin n → Vec n) : Prop :=
  ∀ x : Vec n, ∃ c : Fin n → Int, linComb c B = x ∧ ∀ c', linComb c' B = x → c' = c

/-- A `k`-tuple of vectors extends to a `ℤ`-basis of `ℤⁿ`. -/
def ExtendsToZBasis {n k : Nat} (S : Fin k → Vec n) : Prop :=
  ∃ (ι : Fin k → Fin n) (B : Fin n → Vec n),
    (∀ a b, ι a = ι b → a = b) ∧ IsZBasis B ∧ ∀ a, B (ι a) = S a

/-- Dual pairing between edge directions `U` and inward facet conormals `V`
at a vertex of a simple rational polytope. -/
def DualEdgeConormalPair {n : Nat} (U V : Fin n → Vec n) : Prop :=
  (∀ i j, i ≠ j → dot (U i) (V j) = 0) ∧ (∀ i, 0 < dot (U i) (V i))

/-- Concrete sheared 2D Delzant edge directions `[(1, 1), (0, 1)]`. -/
def witnessU : Fin 2 → Vec 2
  | ⟨0, _⟩ => fun j => if j.val = 0 then 1 else 1
  | ⟨1, _⟩ => fun j => if j.val = 0 then 0 else 1

/-- Concrete sheared 2D Delzant inward conormals `[(1, 0), (-1, 1)]`. -/
def witnessV : Fin 2 → Vec 2
  | ⟨0, _⟩ => fun j => if j.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun j => if j.val = 0 then -1 else 1

/-- Equivalence of vertex-edge and half-space conormal Delzant smoothness,
together with a concrete sheared 2D Delzant vertex witness. -/
theorem main :
    (∀ {n : Nat} (U V : Fin n → Vec n),
      IsZBasis U → (∀ j, IsPrimitive (V j)) → DualEdgeConormalPair U V →
        (∀ i, dot (U i) (V i) = 1) ∧ IsZBasis V ∧
          (∀ {k : Nat} (f : Fin k → Fin n),
            (∀ a b, f a = f b → a = b) → ExtendsToZBasis (fun a => V (f a)))) ∧
    (∀ {n : Nat} (U V : Fin n → Vec n),
      IsZBasis V → (∀ i, IsPrimitive (U i)) → DualEdgeConormalPair U V →
        (∀ i, dot (U i) (V i) = 1) ∧ IsZBasis U) ∧
    (IsZBasis witnessU ∧ IsZBasis witnessV ∧ DualEdgeConormalPair witnessU witnessV ∧
      (∀ i, IsPrimitive (witnessU i)) ∧ (∀ j, IsPrimitive (witnessV j))) := by
  sorry

end OMA.S_mo_349009
