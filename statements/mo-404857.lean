import Mathlib.Init

namespace OMA.S_mo_404857

/-- A monomial in `n` variables represented by its exponent vector in `ℕ^n`. -/
abbrev Monom (n : Nat) := Fin n → Nat

/-- Multiplication of monomials corresponds to pointwise addition of exponent vectors. -/
def monomAdd {n : Nat} (a b : Monom n) : Monom n :=
  fun i => a i + b i

/-- Exact monomial division exponent vector (truncated subtraction pointwise). -/
def monomSub {n : Nat} (a b : Monom n) : Monom n :=
  fun i => a i - b i

/-- Least common multiple of two monomials (pointwise maximum of exponents). -/
def monomLcm {n : Nat} (a b : Monom n) : Monom n :=
  fun i => max (a i) (b i)

/-- Two monomials are coprime iff their exponent supports are disjoint. -/
def monomCoprime {n : Nat} (a b : Monom n) : Prop :=
  ∀ i, a i = 0 ∨ b i = 0

/-- Lexicographic strict monomial order on `ℕ^n`. -/
def lexLt {n : Nat} (a b : Monom n) : Prop :=
  ∃ i : Fin n, a i < b i ∧ ∀ j : Fin n, j.val < i.val → a j = b j

/-- A sparse multivariate polynomial over `ℤ` as a list of `(monomial, coefficient)` terms. -/
abbrev SPoly (n : Nat) := List (Monom n × Int)

/-- Evaluation of a monomial at a point `x : Fin n → ℤ`. -/
def evalMonom : ∀ {n : Nat}, Monom n → (Fin n → Int) → Int
  | 0, _, _ => 1
  | _ + 1, m, x => (x 0) ^ (m 0) * evalMonom (fun i => m i.succ) (fun i => x i.succ)

/-- Evaluation of a sparse polynomial at a point `x : Fin n → ℤ`. -/
def evalSPoly {n : Nat} : SPoly n → (Fin n → Int) → Int
  | [], _ => 0
  | (m, c) :: rest, x => c * evalMonom m x + evalSPoly rest x

/-- Multiplication of a sparse polynomial by a monomial. -/
def spMulMonom {n : Nat} (m : Monom n) (p : SPoly n) : SPoly n :=
  p.map (fun t => (monomAdd m t.1, t.2))

/-- Negation of a sparse polynomial. -/
def spNeg {n : Nat} (p : SPoly n) : SPoly n :=
  p.map (fun t => (t.1, -t.2))

/-- S-polynomial of two monic polynomials with leading monomials `α` and `β`. -/
def sPoly {n : Nat} (α β : Monom n) (f g : SPoly n) : SPoly n :=
  spMulMonom (monomSub (monomLcm α β) α) f ++
    spNeg (spMulMonom (monomSub (monomLcm α β) β) g)

/-- Total-degree Bézout path count `d^n` for homotopy continuation on `n` degree-`d` equations. -/
def bezoutBound (d n : Nat) : Nat :=
  d ^ n

/-- Mayr-Meyer doubly exponential worst-case Gröbner basis degree bound `d^(2^n)`. -/
def mayrMeyerBound (d n : Nat) : Nat :=
  d ^ (2 ^ n)

/-- First-principles structural and complexity comparison between Gröbner bases and homotopy
continuation:
1. Lexicographic monomial order axioms (irreflexivity, transitivity, trichotomy, and
   multiplicative compatibility) and characterization of coprime leading monomials via
   `lcm(α, β) = α + β`.
2. Buchberger's First (Product) Criterion: whenever leading monomials `α, β` are coprime,
   the S-polynomial of `f = x^α + ftail` and `g = x^β + gtail` evaluates identically to the
   trivial syzygy `ftail * g - gtail * f`, showing that coprime-LM / triangular systems of
   size `n` require zero S-polynomial reductions.
3. Two-sided complexity separation: for `d ≥ 2` and `n ≥ 1`, linear Gröbner size `n` is
   strictly smaller than the Bézout homotopy count `d^n`, which is strictly smaller than the
   Mayr-Meyer worst-case Gröbner degree `d^(2^n)`; moreover, `d^(2^n)` strictly dominates
   every fixed polynomial power `(d^n)^k` of the Bézout bound for sufficiently large `n`. -/
theorem main :
    (∀ (n : Nat) (a b c : Monom n),
      ¬ lexLt a a ∧
      (lexLt a b → lexLt b c → lexLt a c) ∧
      (lexLt a b ∨ a = b ∨ lexLt b a) ∧
      (lexLt a b → lexLt (monomAdd a c) (monomAdd b c)) ∧
      (monomCoprime a b ↔ monomLcm a b = monomAdd a b)) ∧
    (∀ (n : Nat) (α β : Monom n) (ftail gtail : SPoly n) (x : Fin n → Int),
      monomCoprime α β →
      evalSPoly (sPoly α β ((α, 1) :: ftail) ((β, 1) :: gtail)) x =
        evalSPoly ftail x * evalSPoly ((β, 1) :: gtail) x -
          evalSPoly gtail x * evalSPoly ((α, 1) :: ftail) x) ∧
    (∀ d n : Nat, 2 ≤ d → 1 ≤ n →
      n < bezoutBound d n ∧ bezoutBound d n < mayrMeyerBound d n) ∧
    (∀ d k : Nat, 2 ≤ d → 1 ≤ k →
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
        (bezoutBound d n) ^ k < mayrMeyerBound d n) := by
  sorry

end OMA.S_mo_404857
