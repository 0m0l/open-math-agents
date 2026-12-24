import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic

/-!
# Minimum length of a permutation-invariant qubit code correcting three errors

Formal statement of the physics problem `minimum-symmetric-qubit-code-three-errors`:
https://lefttosolve.com/physics/p/minimum-symmetric-qubit-code-three-errors

Source: Bond, Minář, Ozols, Safavi-Naini, and Visnevskyi, Conjecture 3.1 (`t = 3` case,
`3 t^2 + 3 t + 1 = 37`), https://arxiv.org/html/2603.10981v1#S3.Thmconjecture1 .

Physical Hilbert space `H_n = (ℂ^2)^{⊗ n}` in the computational basis `(Fin n → Bool) → ℂ`,
with single-qubit Pauli operators acting as:
- `I |b⟩ = |b⟩`
- `X |b⟩ = |1 - b⟩`
- `Y |b⟩ = i (-1)^b |1 - b⟩`
- `Z |b⟩ = (-1)^b |b⟩`
for `b ∈ {0, 1}`. An admissible code consists of two orthonormal permutation-invariant vectors
`c 0, c 1 ∈ H_n` satisfying the Knill–Laflamme condition `⟨c a, P c b⟩ = lam * δ_{a b}` for
every `n`-qubit Pauli string `P` with at most six non-identity factors.
-/

namespace OMA.S_minimum_symmetric_qubit_code_three_errors

/-- Single-qubit Pauli operators `{I, X, Y, Z}`. -/
inductive Pauli : Type
  | I : Pauli
  | X : Pauli
  | Y : Pauli
  | Z : Pauli
  deriving DecidableEq, Repr

instance : Fintype Pauli where
  elems := {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z}
  complete p := by cases p <;> simp

/-- Computational-basis bit flip induced by a single-qubit Pauli operator. -/
def pauliFlip : Pauli → Bool → Bool
  | Pauli.I, b => b
  | Pauli.X, b => !b
  | Pauli.Y, b => !b
  | Pauli.Z, b => b

/-- Computational-basis phase `α` in `P |b⟩ = α |pauliFlip P b⟩`. -/
def pauliPhase : Pauli → Bool → ℂ
  | Pauli.I, _ => 1
  | Pauli.X, _ => 1
  | Pauli.Y, false => Complex.I
  | Pauli.Y, true => -Complex.I
  | Pauli.Z, false => 1
  | Pauli.Z, true => -1

/-- Action of a Pauli string `P = P_1 ⊗ ⋯ ⊗ P_n` on `c ∈ H_n`. Since `pauliFlip (P i)` is an
involution, the amplitude of `P |c⟩` on `|y⟩` is obtained from the unique preimage
`x i = pauliFlip (P i) (y i)` multiplied by `∏ i, pauliPhase (P i) (x i)`. -/
def applyPauli {n : ℕ} (P : Fin n → Pauli) (c : (Fin n → Bool) → ℂ) : (Fin n → Bool) → ℂ :=
  fun y => (∏ i : Fin n, pauliPhase (P i) (pauliFlip (P i) (y i))) * c (fun i => pauliFlip (P i) (y i))

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑_x conj(u x) * v x` on `H_n`. -/
def innerProd {n : ℕ} (u v : (Fin n → Bool) → ℂ) : ℂ :=
  ∑ x : Fin n → Bool, star (u x) * v x

/-- Number of non-identity tensor factors in a Pauli string `P : Fin n → Pauli`. -/
def pauliWeight {n : ℕ} (P : Fin n → Pauli) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => P i ≠ Pauli.I)).card

/-- Permutation invariance: `c ∈ H_n` is fixed by every permutation of the `n` tensor factors. -/
def IsSymmetric {n : ℕ} (c : (Fin n → Bool) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), c (x ∘ σ) = c x

/-- Existence of an admissible permutation-invariant `n`-qubit code encoding one logical qubit
and correcting arbitrary errors on up to three qubits (Knill–Laflamme for all Pauli strings
of weight at most six). -/
def Admissible (n : ℕ) : Prop :=
  ∃ c : Fin 2 → (Fin n → Bool) → ℂ,
    (∀ a b : Fin 2, innerProd (c a) (c b) = if a = b then 1 else 0) ∧
    (∀ a : Fin 2, IsSymmetric (c a)) ∧
    (∀ P : Fin n → Pauli, pauliWeight P ≤ 6 →
      ∃ lam : ℂ, ∀ a b : Fin 2,
        innerProd (c a) (applyPauli P (c b)) = if a = b then lam else 0)

/-- `37` is the least number `n` of physical qubits admitting a fully permutation-invariant
one-logical-qubit code correcting arbitrary errors on up to three qubits. -/
theorem main : Admissible 37 ∧ ∀ n : ℕ, Admissible n → 37 ≤ n := by
  sorry

end OMA.S_minimum_symmetric_qubit_code_three_errors
