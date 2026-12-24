import Mathlib

/-!
# Symplectic Zauner conjecture for equiangular tight frames in real symplectic space

Source: https://arxiv.org/abs/2509.14463 (Conjecture 2, Symplectic Zauner's Conjecture; K. Fallon,
Equiangular tight frames in real symplectic space: Zauner's conjecture and the skew Hadamard
conjecture, v1, the only revision)

Setting (Section 2 and Example 5 of the paper). For even d, real symplectic space R_S^d is R^d with
the symplectic form [x, y] = xᵀ Ω y, where Ω is the block diagonal matrix with d / 2 diagonal blocks
[[0, 1], [-1, 0]]. A sequence Φ = (φ_1, ..., φ_n) of vectors in R_S^d is identified with the d × n
matrix whose columns are the φ_i. Its analysis operator is Φ^† = Φᵀ Ω, its frame operator is the
d × d matrix Φ Φ^† = Φ Φᵀ Ω, and its Gram matrix is the n × n matrix Φ^† Φ, with entries [φ_i, φ_j].

Definition 7: Φ is a frame with frame bounds A and B, positive constants, if A ≤ |λ| ≤ B for every
λ in the spectrum σ(Φ Φ^†).
Definition 8: a frame is c-tight if it has frame bounds A = B = c > 0, and tight if it is c-tight
for some c.
Definition 18: Φ is equiangular if there is μ > 0 with |(Φ^† Φ)_ij| = μ whenever i ≠ j.
An equiangular tight frame (ETF) in R_S^d is a frame that is both tight and equiangular; a d × n
ETF consists of n vectors.

Conjecture 2 (Symplectic Zauner's Conjecture): there exists a d × n ETF in real symplectic space if
and only if n = d when d ≡ 0 mod 4 or d = 2, and n = d + 1 when d ≡ 2 mod 4.

Conventions:
- d ranges over the positive even natural numbers: R_S^d is defined only for even d, and the paper
  works with d > 0 (at d = 0 a single vector of R^0 would vacuously be a 0 × 1 ETF, against the
  formula). n ranges over all natural numbers, 0 included.
- The two cases of the display overlap at d = 2 and are read as a union, so for d = 2 both n = 2 and
  n = 3 are allowed. This is the paper's own reading: the proof of Theorem 1 says that when d = 2 we
  may have n ∈ {d, d + 1}, and Examples 22 and 23 give a 2 × 2 and a 2 × 3 ETF.
- Vectors have coordinates indexed by Fin d, numbered from 0. Omega d has entry 1 at (2t, 2t + 1),
  entry -1 at (2t + 1, 2t) and 0 elsewhere, which for even d is exactly the block diagonal Ω.
- The eigenvalues of Φ Φ^† are purely imaginary, so σ is the complex spectrum: Mathlib's
  spectrum ℂ of the frame operator with its entries mapped into ℂ, and |λ| is the modulus ‖λ‖.
- The statement is the full biconditional of Conjecture 2. Its only-if direction is the paper's
  Theorem 1 (Main Result A); by the paper's Theorem 3 (Main Result B) its if direction is equivalent
  to the skew Hadamard conjecture.
- The problem page's excerpt asks only whether a (4m - 2) × (4m - 1) ETF exists for every m ≥ 1,
  written with J = [[0, I], [-I, 0]] and Euclidean unit-norm tight frames: an equivalent
  normalization of the case d ≡ 2 mod 4 of the if direction. The paper's conjecture is stated here.

Credit: @cenyejinxi
-/

namespace OMA.S_symplectic_zauner_conjecture

/-- The matrix Ω of Example 5 on R^d, coordinates numbered from 0: entry 1 at (2t, 2t + 1),
entry -1 at (2t + 1, 2t), 0 elsewhere. For even d this is the block diagonal matrix with d / 2
blocks [[0, 1], [-1, 0]], and [x, y] = xᵀ Ω y is the symplectic form of R_S^d. -/
def Omega (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then 1
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then -1
    else 0

/-- The frame operator Φ Φ^† = Φ Φᵀ Ω of the sequence of columns of the d × n matrix Φ. -/
def frameOperator {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Φ * Φ.transpose * Omega d

/-- The Gram matrix Φ^† Φ = Φᵀ Ω Φ, whose (i, j) entry is [φ_i, φ_j] = φ_iᵀ Ω φ_j. -/
def gram {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Φ.transpose * Omega d * Φ

/-- Definition 7: the columns of Φ form a frame in R_S^d with frame bounds A and B: A and B are
positive and A ≤ |λ| ≤ B for every complex eigenvalue λ of the frame operator. -/
def HasFrameBounds {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧
    ∀ z ∈ spectrum ℂ ((frameOperator Φ).map (algebraMap ℝ ℂ)), A ≤ ‖z‖ ∧ ‖z‖ ≤ B

/-- Definition 8: the columns of Φ form a tight frame: a c-tight frame for some c > 0, that is, a
frame with frame bounds A = B = c. -/
def IsTightFrame {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ HasFrameBounds Φ c c

/-- Definition 18: the columns of Φ are equiangular: |[φ_i, φ_j]| = μ for all i ≠ j, for some
μ > 0. -/
def IsEquiangular {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∃ μ : ℝ, 0 < μ ∧ ∀ i j : Fin n, i ≠ j → |gram Φ i j| = μ

/-- The columns of the d × n matrix Φ form an equiangular tight frame (ETF) in R_S^d. -/
def IsETF {d n : ℕ} (Φ : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  IsTightFrame Φ ∧ IsEquiangular Φ

theorem main :
    ∀ d n : ℕ, 0 < d → Even d →
      ((∃ Φ : Matrix (Fin d) (Fin n) ℝ, IsETF Φ) ↔
        (n = d ∧ (d % 4 = 0 ∨ d = 2)) ∨ (n = d + 1 ∧ d % 4 = 2)) := by
  sorry

end OMA.S_symplectic_zauner_conjecture
