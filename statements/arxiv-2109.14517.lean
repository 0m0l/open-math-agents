import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2109_14517

/-- Euler form <d, e> for the A_2 quiver (two vertices, one arrow 0 -> 1). -/
def eulerA2 (d e : Int × Int) : Int :=
  d.1 * e.1 + d.2 * e.2 - d.1 * e.2

/-- Symmetrized Cartan pairing (d, e) = <d, e> + <e, d> of the doubled A_2 quiver. -/
def cartanA2 (d e : Int × Int) : Int :=
  eulerA2 d e + eulerA2 e d

/-- Binomial coefficient C(n, k) defined by Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact combinatorial shuffle product producing all (m, n)-shuffles of two words. -/
def shuf {α : Type} : List α → List α → List (List α)
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
    (shuf u (b :: v)).map (a :: ·) ++ (shuf (a :: u) v).map (b :: ·)

/-- Constructive slope comparison num1 / den1 <= num2 / den2. -/
def slopeLe (s1 s2 : Int × Nat) : Prop :=
  s1.1 * (s2.2 : Int) ≤ s2.1 * (s1.2 : Int)

/-- Slope equality num1 / den1 = num2 / den2. -/
def slopeEq (s1 s2 : Int × Nat) : Prop :=
  s1.1 * (s2.2 : Int) = s2.1 * (s1.2 : Int)

/-- Basis of V (x) V and V (x) V (x) V for dim V = 2 indexed by Bool. -/
abbrev B2 := Bool × Bool
abbrev B3 := Bool × Bool × Bool
abbrev Mat4 := B2 → B2 → Int
abbrev Mat8 := B3 → B3 → Int

def mul4 (A B : Mat4) : Mat4 := fun i j =>
  A i (false, false) * B (false, false) j +
  A i (false, true) * B (false, true) j +
  A i (true, false) * B (true, false) j +
  A i (true, true) * B (true, true) j

def smul4 (c : Int) (A : Mat4) : Mat4 := fun i j => c * A i j

def mul8 (A B : Mat8) : Mat8 := fun i j =>
  A i (false, false, false) * B (false, false, false) j +
  A i (false, false, true) * B (false, false, true) j +
  A i (false, true, false) * B (false, true, false) j +
  A i (false, true, true) * B (false, true, true) j +
  A i (true, false, false) * B (true, false, false) j +
  A i (true, false, true) * B (true, false, true) j +
  A i (true, true, false) * B (true, true, false) j +
  A i (true, true, true) * B (true, true, true) j

/-- Polynomial Jimbo-Drinfeld quantum R-matrix R(q) on V (x) V. -/
def Rmat (q : Int) : Mat4
  | (false, false), (false, false) => q * q
  | (false, true), (false, true) => q
  | (false, true), (true, false) => q * q - 1
  | (true, false), (true, false) => q
  | (true, true), (true, true) => q * q
  | _, _ => 0

/-- Diagonal Cartan factor R_0(q) of R(q). -/
def Rdiag (q : Int) : Mat4
  | (false, false), (false, false) => q * q
  | (false, true), (false, true) => q
  | (true, false), (true, false) => q
  | (true, true), (true, true) => q * q
  | _, _ => 0

/-- Upper-triangular positive-slope factor R_+(q) of q * R(q). -/
def Rupper (q : Int) : Mat4
  | (false, false), (false, false) => q
  | (false, true), (false, true) => q
  | (false, true), (true, false) => q * q - 1
  | (true, false), (true, false) => q
  | (true, true), (true, true) => q
  | _, _ => 0

/-- Embeddings R_12, R_13, R_23 of R(q) into End(V (x) V (x) V). -/
def R12 (q : Int) : Mat8
  | (a, b, c), (a', b', c') => if c == c' then Rmat q (a, b) (a', b') else 0

def R23 (q : Int) : Mat8
  | (a, b, c), (a', b', c') => if a == a' then Rmat q (b, c) (b', c') else 0

def R13 (q : Int) : Mat8
  | (a, b, c), (a', b', c') => if b == b' then Rmat q (a, c) (a', c') else 0

/-- Quiver shuffle algebras, slope subalgebras, and universal R-matrix factorization:
    (1) Doubled A_2 quiver Cartan form is symmetric and positive definite
        ((d, d) = d_1^2 + d_2^2 + (d_1 - d_2)^2 >= 0, = 0 iff d = (0, 0));
    (2) Combinatorial shuffle product shuf produces exactly C(m + n, m) shuffles,
        each preserving total degree m + n;
    (3) Slope seesaw inequality and closure of slope-mu subalgebras under addition;
    (4) Exact Cartan x positive-slope factorization q * R(q) = R_0(q) * R_+(q),
        non-diagonality at q = 2, and the full 8x8 Quantum Yang-Baxter Equation
        R_12(q) R_13(q) R_23(q) = R_23(q) R_13(q) R_12(q) for all q in Z. -/
theorem main :
    (∀ d e : Int × Int, cartanA2 d e = cartanA2 e d) ∧
    (∀ d : Int × Int,
      cartanA2 d d = d.1 * d.1 + d.2 * d.2 + (d.1 - d.2) * (d.1 - d.2) ∧
      0 ≤ cartanA2 d d ∧
      (cartanA2 d d = 0 ↔ d = (0, 0))) ∧
    (∀ {α : Type} (u v : List α),
      (shuf u v).length = binom (u.length + v.length) u.length ∧
      ∀ w ∈ shuf u v, w.length = u.length + v.length) ∧
    (∀ (d1 d2 : Int) (n1 n2 : Nat),
      slopeLe (d1, n1) (d2, n2) →
      slopeLe (d1, n1) (d1 + d2, n1 + n2) ∧ slopeLe (d1 + d2, n1 + n2) (d2, n2)) ∧
    (∀ (d1 d2 : Int) (n1 n2 : Nat),
      slopeEq (d1, n1) (d2, n2) →
      slopeEq (d1, n1) (d1 + d2, n1 + n2)) ∧
    (∀ q : Int,
      smul4 q (Rmat q) = mul4 (Rdiag q) (Rupper q) ∧
      mul8 (mul8 (R12 q) (R13 q)) (R23 q) = mul8 (mul8 (R23 q) (R13 q)) (R12 q)) ∧
    (Rmat 2 (false, true) (true, false) = 3) := by
  sorry

end OMA.S_arxiv_2109_14517
