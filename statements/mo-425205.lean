import Mathlib

/-!
# Homology groups of a certain simplicial complex

Source: https://mathoverflow.net/questions/425205 (Marcel K. Goh)
Credit: parton69, Codex gpt-6.

The vertex labels enumerate the family without repetitions. The ground elements
`0, ..., n - 1` represent the numbers `1, ..., n`. We use the source's stated
condition on the second family, including only the size requirement on the
first family. Homology has integral coefficients with the degree-zero augmentation.
-/

namespace OMA.S_mo_425205

abbrev First {n m : ℕ} (label : Fin m → Finset (Fin n)) (first : Fin n) (s : ℕ)
    (v : Fin m) : Prop := first ∈ label v ∧ (label v).card = s

abbrev IsFace {n m : ℕ} (label : Fin m → Finset (Fin n)) (k : ℕ)
    (vertices : Finset (Fin m)) : Prop :=
  vertices.card = k ∧ ∃ x : Fin n, ∀ v ∈ vertices, x ∈ label v

def Faces {n m : ℕ} (label : Fin m → Finset (Fin n)) (k : ℕ) :=
  {vertices : Finset (Fin m) // IsFace label k vertices}

instance {n m : ℕ} (label : Fin m → Finset (Fin n)) (k : ℕ) : Fintype (Faces label k) :=
  Fintype.subtype (Finset.univ.filter (IsFace label k)) (by simp)

abbrev faceVertices {n m k : ℕ} {label : Fin m → Finset (Fin n)}
    (face : Faces label k) : Finset (Fin m) :=
  face.val

/-- The deletion sign is the parity of the number of earlier vertices. -/
def boundaryEntry {n m : ℕ} (label : Fin m → Finset (Fin n)) (k : ℕ)
    (face : Faces label k) (cell : Faces label (k + 1)) : ℤ :=
  ∑ v ∈ faceVertices cell,
    if (faceVertices cell).erase v = faceVertices face then
      (-1 : ℤ) ^ ((faceVertices cell).filter (· < v)).card
    else 0

/-- The map indexed by `k` takes `k`-chains to `(k-1)`-chains.
The zero index is the augmentation to the empty face. -/
def boundary {n m : ℕ} (label : Fin m → Finset (Fin n)) (k : ℕ) :
    (Faces label (k + 1) → ℤ) →ₗ[ℤ] (Faces label k → ℤ) :=
  Matrix.mulVecLin (boundaryEntry label k)

abbrev Cycles {n m : ℕ} (label : Fin m → Finset (Fin n)) (k : ℕ) :=
  LinearMap.ker (boundary label k)

/-- The augmentation is included, so this is reduced simplicial homology. -/
abbrev ReducedHomology {n m : ℕ} (label : Fin m → Finset (Fin n)) (k : ℕ) :=
  (Cycles label k) ⧸ (LinearMap.range (boundary label (k + 1))).comap (Cycles label k).subtype

theorem main :
    ∀ (s n m : ℕ) (_hs : 2 ≤ s) (_hn : s < n) (primeVertex : Fin n)
    (_hp : Nat.Prime (primeVertex.val + 1))
    (_hpmax : ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ primeVertex.val + 1)
    (label : Fin m → Finset (Fin n)) (_hinj : Function.Injective label),
    let first : Fin n := ⟨0, by omega⟩
    (∀ A : Finset (Fin n), first ∈ A → A.card = s → ∃ v, label v = A) →
    (∀ v, ¬ First label first s v → primeVertex ∈ label v ∧ first ∉ label v) →
    (∀ T : Finset (Fin m), T.card = s - 1 → (∀ v ∈ T, First label first s v) →
      ∃ w, ¬ First label first s w ∧ ∀ v ∈ T, (label v ∩ label w).Nonempty) →
    ∀ k : ℕ, Nonempty (ReducedHomology label k ≃ₗ[ℤ]
      (Fin (if k = s - 1 then (n - 2).choose (s - 1) else 0) → ℤ)) := by
  sorry

end OMA.S_mo_425205
