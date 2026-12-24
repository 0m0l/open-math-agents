import Mathlib

/-!
# P-matrix linear complementarity in polynomial time

Source: R. W. Cottle, J.-S. Pang and R. E. Stone, The Linear Complementarity Problem (1992);
N. Megiddo, A note on the complexity of P-matrix LCP and computing an equilibrium (1988);
J. Fearnley, P. W. Goldberg, A. Hollender and R. Savani, The complexity of gradient descent:
CLS = PPAD ∩ PLS, STOC 2021 (P-matrix LCP is in CLS);
https://doi.org/10.1016/0024-3795(72)90019-5 (P-matrices).
Reference: TCS500, https://vaclavrozhon.github.io/TCS500/
Problem: https://lefttosolve.com/cs/p/g-p-matrix-lcp-poly
Credit: @nlhoahiep

The linear complementarity problem LCP(M, q): given an `n × n` matrix `M` and a vector `q`,
find `z` with `z ≥ 0`, `w = M z + q ≥ 0` and `zᵀ w = 0`. When `M` is a P-matrix (every principal
minor is positive) the solution exists and is unique for every `q` (Samelson, Thrall and
Wesler 1958). Can it be computed in polynomial time?

Conventions:
* Inputs are rational: `M : Matrix (Fin n) (Fin n) ℚ` and `q : Fin n → ℚ`. The input is promised
  to be a P-matrix (deciding whether a matrix is a P-matrix is coNP-complete); on other inputs the
  algorithm may answer anything.
* Encoding: a natural number `k` is written with doubled bits, `k ↦` the bits of `Nat.bits k`
  (least significant first) each as `[true, b]`, then the end mark `[false, false]`. An integer is
  its sign bit (`true` for negative) then its absolute value; a rational is its numerator then its
  (positive) denominator in lowest terms. An instance is `n` then the entries of `M` row by row,
  then the entries of `q`; the answer is the entries of `z` in order.
* Polynomial time is Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool`, with finite stack
  alphabets. The solution has polynomial bit size (it solves a linear system given by a subset of
  the columns), so writing it out is allowed.
* `main` states that a polynomial-time algorithm outputs the solution. Its negation answers the
  question too.
-/

namespace OMA.S_g_p_matrix_lcp_poly

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- `M` is a P-matrix: every principal minor is positive. -/
def IsPMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ S : Finset (Fin n), 0 < (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det

/-- `z` solves LCP(M, q): `z ≥ 0`, `M z + q ≥ 0`, and `zᵀ (M z + q) = 0`. -/
def IsLCPSolution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q z : Fin n → ℚ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M.mulVec z + q) i) ∧ z ⬝ᵥ (M.mulVec z + q) = 0

/-- Self-delimiting code of a natural number. -/
def encodeNat (k : ℕ) : List Bool :=
  (Nat.bits k).flatMap (fun b => [true, b]) ++ [false, false]

/-- Code of an integer: sign bit, then absolute value. -/
def encodeInt (k : ℤ) : List Bool :=
  decide (k < 0) :: encodeNat k.natAbs

/-- Code of a rational: numerator, then denominator (lowest terms). -/
def encodeRat (x : ℚ) : List Bool :=
  encodeInt x.num ++ encodeNat x.den

/-- Code of a vector. -/
def encodeVec {n : ℕ} (v : Fin n → ℚ) : List Bool :=
  (List.finRange n).flatMap fun i => encodeRat (v i)

/-- Code of an instance `(M, q)`. -/
def encodeInstance (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) : List Bool :=
  encodeNat n ++ (List.finRange n).flatMap (fun i => encodeVec (M i)) ++ encodeVec q

/-- Some polynomial-time algorithm outputs a solution of LCP(M, q) for every P-matrix `M` and
every `q`. (A proof of the negation answers the question too.) -/
theorem main : ∃ g : List Bool → List Bool, PolyTimeFun g ∧
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ), IsPMatrix M →
      ∃ z : Fin n → ℚ, IsLCPSolution M q z ∧ g (encodeInstance n M q) = encodeVec z := by
  sorry

end OMA.S_g_p_matrix_lcp_poly
