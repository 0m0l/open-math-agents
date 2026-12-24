import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Computational-basis optimality for nonlocal stabilizer Rényi entropy

Source: https://openquantumproblems.com/p/E27
Source: https://arxiv.org/abs/2609.13106 (Conjecture 1)
Catalogue: https://lefttosolve.com/proposed/P-0006
Credit: @vexpaer

The bipartite coefficient matrix uses the binary integer labels of each register.
A Schmidt representation is explicit: positive decreasing coefficients in the
diagonal rectangular matrix, followed by two square unitary matrices.
The Pauli labels are exactly I, X, Y, Z (unsigned Hermitian convention).
The statement quantifies all bipartitions, all unit Schmidt states and all pairs
of local unitaries. It does not claim a proof.
-/

namespace OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006

open BigOperators
open scoped ComplexConjugate

abbrev Register (n : ℕ) := Fin (2 ^ n)
abbrev State (nA nB : ℕ) := Register nA → Register nB → ℂ
abbrev LocalMatrix (n : ℕ) := Register n → Register n → ℂ

/-- A square complex matrix with orthonormal columns is unitary. -/
def IsLocalUnitary {n : ℕ} (U : LocalMatrix n) : Prop :=
  ∀ j k : Register n,
    (∑ i : Register n, conj (U i j) * U i k) =
      if j = k then 1 else 0

/-- Tensor-product action on the two-register coefficient matrix. -/
noncomputable def localAction {nA nB : ℕ} (U : LocalMatrix nA) (V : LocalMatrix nB)
    (ψ : State nA nB) : State nA nB :=
  fun a b => ∑ c : Register nA, ∑ d : Register nB, U a c * V b d * ψ c d

/-- Sorted positive Schmidt coefficients occupy matching integer labels. -/
noncomputable def cbState {nA nB r : ℕ} (μ : Fin r → ℝ) : State nA nB :=
  fun a b => if h : a.val < r then
    if a.val = b.val then (μ ⟨a.val, h⟩ : ℂ) else 0
    else 0

/-- The explicit four unsigned Hermitian single-qubit Pauli matrices. -/
noncomputable def pauliEntry (p : Fin 4) (b c : Bool) : ℂ :=
  if p.val = 0 then
    if b = c then 1 else 0
  else if p.val = 1 then
    if b = c then 0 else 1
  else if p.val = 2 then
    if b = c then 0 else if b then Complex.I else -Complex.I
  else if b = c then
    if b then -1 else 1
  else 0

/-- Tensor-product matrix element for a Pauli string on one register. -/
noncomputable def pauliStringEntry {n : ℕ} (p : Fin n → Fin 4) (a c : Register n) : ℂ :=
  ∏ i : Fin n, pauliEntry (p i) (a.val.testBit i.val) (c.val.testBit i.val)

/-- Real expectation of the Hermitian two-register Pauli string. -/
noncomputable def pauliExpectation {nA nB : ℕ} (ψ : State nA nB)
    (p : Fin nA → Fin 4) (q : Fin nB → Fin 4) : ℝ :=
  (∑ a : Register nA, ∑ b : Register nB,
    ∑ c : Register nA, ∑ d : Register nB,
      conj (ψ a b) * pauliStringEntry p a c * pauliStringEntry q b d * ψ c d).re

/-- Rényi-2 stabilizer purity, normalized by the dimension of the full register. -/
noncomputable def stabilizerPurity {nA nB : ℕ} (ψ : State nA nB) : ℝ :=
  (∑ p : (Fin nA → Fin 4), ∑ q : (Fin nB → Fin 4),
    (pauliExpectation ψ p q) ^ 4) / (2 : ℝ) ^ (nA + nB)

/-- Rényi-2 stabilizer entropy in bits. -/
noncomputable def stabilizerEntropy {nA nB : ℕ} (ψ : State nA nB) : ℝ :=
  -(Real.log (stabilizerPurity ψ)) / Real.log 2

/-- Unit vector in the tensor-product computational basis. -/
def IsUnitState {nA nB : ℕ} (ψ : State nA nB) : Prop :=
  (∑ a : Register nA, ∑ b : Register nB, Complex.normSq (ψ a b)) = 1

/-- The candidate minimum is attained by the computational-basis Schmidt state. -/
theorem main :
    ∀ (nA nB r : ℕ), 1 ≤ nA → 1 ≤ nB →
    0 < r → r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (ψ : State nA nB), IsUnitState ψ →
    ∀ (A : LocalMatrix nA) (B : LocalMatrix nB),
    IsLocalUnitary A → IsLocalUnitary B →
    ψ = localAction A B (cbState μ) →
    ∀ (U : LocalMatrix nA) (V : LocalMatrix nB),
    IsLocalUnitary U → IsLocalUnitary V →
    stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) ≤
      stabilizerEntropy (localAction U V ψ) := by
  sorry

end OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
