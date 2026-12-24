import Mathlib

/-!
# Explicit Valiant-rigid matrices

Source: L. G. Valiant, Graph-theoretic arguments in low-level complexity, MFCS 1977;
M. A. Shokrollahi, D. A. Spielman and V. Stemann, A remark on matrix rigidity, Inform. Process.
Lett. 64 (1997); J. Alman and L. Chen, Efficient construction of rigid matrices using an NP
oracle, SIAM J. Comput. (2025).
Problem: https://lefttosolve.com/cs/p/valiant-rigid-matrices
Credit: @nlhoahiep

Over `F₂`, give a deterministic polynomial-time algorithm that on input `1^N` outputs an `N × N`
matrix `A_N` such that, for some constants `ε, δ > 0` and infinitely many `N`, at least
`N^{1+δ}` entries of `A_N` must be changed to bring its rank down to `εN`
(rigidity `R_{A_N}(εN) ≥ N^{1+δ}`).

Conventions:
* Matrices are over `ZMod 2`. The algorithm reads `N` in unary (`N` times `true`) and writes the
  `N²` entries of `A_N` row by row as bits (`true` for `1`).
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool`, with finite stack
  alphabets.
* Rigidity is stated directly: every matrix `B` with `rank B ≤ εN` differs from `A_N` in at least
  `N^{1+δ}` entries.
* `main` states that such an explicit family exists. Its negation answers the question too.
-/

namespace OMA.S_valiant_rigid_matrices

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- The entries of an `N × N` matrix over `ZMod 2`, row by row, as bits. -/
def matrixBits {N : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod 2)) : List Bool :=
  (List.finRange N).flatMap fun i => (List.finRange N).map fun j => decide (A i j = 1)

/-- The number of entries in which `A` and `B` differ. -/
def hamming {N : ℕ} (A B : Matrix (Fin N) (Fin N) (ZMod 2)) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N => A p.1 p.2 ≠ B p.1 p.2).card

/-- Rigidity: every matrix of rank at most `r` differs from `A` in at least `s` entries. -/
def IsRigid {N : ℕ} (A : Matrix (Fin N) (Fin N) (ZMod 2)) (r s : ℝ) : Prop :=
  ∀ B : Matrix (Fin N) (Fin N) (ZMod 2), (B.rank : ℝ) ≤ r → s ≤ hamming A B

/-- A polynomial-time computable family of `F₂` matrices is Valiant-rigid for infinitely many
`N`. (A proof of the negation answers the question too.) -/
theorem main : ∃ (A : ∀ N : ℕ, Matrix (Fin N) (Fin N) (ZMod 2)) (g : List Bool → List Bool),
    PolyTimeFun g ∧ (∀ N, g (List.replicate N true) = matrixBits (A N)) ∧
      ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀,
        IsRigid (A N) (ε * N) ((N : ℝ) ^ (1 + δ)) := by
  sorry

end OMA.S_valiant_rigid_matrices
