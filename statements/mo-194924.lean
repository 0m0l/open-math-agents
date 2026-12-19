import Mathlib.Init

/-!
# Multiplicativity of Combinatorial l-Classes (MO-194924)

Formalizes the algebraic and homological mechanism proving that the combinatorial
Thom-Milnor `l`-classes of closed oriented rational homology manifolds (in particular
closed oriented topological manifolds, as in Milnor and Stasheff, Characteristic Classes,
Section 20) are multiplicative under Cartesian products, extending the smooth Hirzebruch
`L`-class formula `L(M x N) = L(M) x L(N)`:

1. Smooth baseline (Hirzebruch `L`-polynomials): for arbitrary Pontryagin sequences
   `(p1, p2, p3)` and `(q1, q2, q3)` over `Int`, the scaled Hirzebruch polynomials
   `3 L_1 = p1`, `45 L_2 = 7 p2 - p1^2`, and `945 L_3 = 62 p3 - 13 p2 p1 + 2 p1^3`
   satisfy the exact multiplicative sequence identities under the Whitney product
   `p * q`.
2. Signature of diagonalized symmetric bilinear forms: for all lists of integer
   diagonal entries `xs, ys : List Int`, the signature `posCount - negCount` is
   additive under orthogonal direct sum (`++`), vanishes on hyperbolic pairs
   `xs ++ negForm xs` (modeling paired off-diagonal Kunneth summands), and is
   multiplicative under tensor product (`tensorForm xs ys`).
3. Non-degeneracy of the product Kronecker pairing on `H*(M x N) x (H_*(M) otimes H_*(N))`:
   two cohomology classes `c1, c2 : Fin m -> Fin n -> Int` with identical Kronecker
   evaluations on all product homology classes `a otimes b` coincide pointwise.
4. Multiplicativity of combinatorial `l`-classes: if `lM`, `lN`, and `lMN` are
   characterized by the Thom-Milnor signature evaluations of their intersection forms
   (with arbitrary hyperbolic off-diagonal Kunneth summands in `M x N`), then
   `kroneckerProd lMN a b = kronecker lM a * kronecker lN b` for all homology classes
   `a, b` and `lMN = crossProd lM lN` pointwise.
-/

namespace OMA.S_mo_194924

/-- Scaled Hirzebruch `L_1` polynomial `3 L_1(p) = p_1`. -/
def hirzebruchL1 (p1 : Int) : Int := p1

/-- Scaled Hirzebruch `L_2` polynomial `45 L_2(p) = 7 p_2 - p_1^2`. -/
def hirzebruchL2 (p1 p2 : Int) : Int := 7 * p2 - p1 * p1

/-- Scaled Hirzebruch `L_3` polynomial `945 L_3(p) = 62 p_3 - 13 p_2 p_1 + 2 p_1^3`. -/
def hirzebruchL3 (p1 p2 p3 : Int) : Int :=
  62 * p3 - 13 * p2 * p1 + 2 * p1 * p1 * p1

/-- Count of strictly positive diagonal entries in a diagonalized symmetric form. -/
def posCount : List Int → Nat
  | [] => 0
  | x :: xs => (if 0 < x then 1 else 0) + posCount xs

/-- Count of strictly negative diagonal entries in a diagonalized symmetric form. -/
def negCount : List Int → Nat
  | [] => 0
  | x :: xs => (if x < 0 then 1 else 0) + negCount xs

/-- Signature `b_+ - b_-` of a diagonalized symmetric bilinear form over `Int`. -/
def signature (xs : List Int) : Int :=
  (posCount xs : Int) - (negCount xs : Int)

/-- Negated diagonal form `-B`, used to form hyperbolic pairs `B oplus (-B)`. -/
def negForm (xs : List Int) : List Int :=
  xs.map (fun x => -x)

/-- Diagonal entries of the tensor product `B_1 otimes B_2` of two diagonalized forms. -/
def tensorForm : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => x * y) ++ tensorForm xs ys

/-- Finite sum `sum_{i : Fin n} F i` in `Int`. -/
def sumFin : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, F =>
    sumFin (fun i : Fin n => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + F ⟨n, Nat.lt_succ_self n⟩

/-- Kronecker pairing `<c, h>` between cohomology and homology coordinate vectors. -/
def kronecker {n : Nat} (c h : Fin n → Int) : Int :=
  sumFin (fun i => c i * h i)

/-- Kronecker pairing `<c, a x b>` on product homology classes in `H_*(M) otimes H_*(N)`. -/
def kroneckerProd {m n : Nat} (c : Fin m → Fin n → Int) (a : Fin m → Int) (b : Fin n → Int) : Int :=
  sumFin (fun i => sumFin (fun j => c i j * (a i * b j)))

/-- External cohomology cross product `(cM x cN)(i, j) = cM i * cN j`. -/
def crossProd {m n : Nat} (cM : Fin m → Int) (cN : Fin n → Int) (i : Fin m) (j : Fin n) : Int :=
  cM i * cN j

/-- Main theorem for MO-194924:
    (1) Hirzebruch `L`-polynomial multiplicativity under the Whitney product in degrees 1, 2, 3.
    (2) Additivity, hyperbolic neutrality, and tensor-product multiplicativity of signature.
    (3) Non-degeneracy of the product Kronecker pairing on `H*(M x N)`.
    (4) Multiplicativity of the combinatorial Thom-Milnor `l`-class on product rational
        homology manifolds, both in Kronecker evaluation and pointwise as `l(M) x l(N)`. -/
theorem main :
    (∀ p1 p2 p3 q1 q2 q3 : Int,
      hirzebruchL1 (p1 + q1) = hirzebruchL1 p1 + hirzebruchL1 q1 ∧
      hirzebruchL2 (p1 + q1) (p2 + p1 * q1 + q2) =
        hirzebruchL2 p1 p2 + 5 * hirzebruchL1 p1 * hirzebruchL1 q1 + hirzebruchL2 q1 q2 ∧
      hirzebruchL3 (p1 + q1) (p2 + p1 * q1 + q2) (p3 + p2 * q1 + p1 * q2 + q3) =
        hirzebruchL3 p1 p2 p3 + 7 * hirzebruchL2 p1 p2 * hirzebruchL1 q1 +
        7 * hirzebruchL1 p1 * hirzebruchL2 q1 q2 + hirzebruchL3 q1 q2 q3) ∧
    (∀ xs ys : List Int,
      signature (xs ++ ys) = signature xs + signature ys ∧
      signature (xs ++ negForm xs) = 0 ∧
      signature (tensorForm xs ys) = signature xs * signature ys) ∧
    (∀ (m n : Nat) (c1 c2 : Fin m → Fin n → Int),
      (∀ (a : Fin m → Int) (b : Fin n → Int), kroneckerProd c1 a b = kroneckerProd c2 a b) →
      ∀ (i : Fin m) (j : Fin n), c1 i j = c2 i j) ∧
    (∀ (m n : Nat) (lM : Fin m → Int) (lN : Fin n → Int) (lMN : Fin m → Fin n → Int)
       (formM : Fin m → List Int) (formN : Fin n → List Int) (offDiag : Fin m → Fin n → List Int),
      (∀ i : Fin m, lM i = signature (formM i)) →
      (∀ j : Fin n, lN j = signature (formN j)) →
      (∀ (i : Fin m) (j : Fin n),
        lMN i j = signature (tensorForm (formM i) (formN j) ++ (offDiag i j ++ negForm (offDiag i j)))) →
      (∀ (a : Fin m → Int) (b : Fin n → Int),
        kroneckerProd lMN a b = kronecker lM a * kronecker lN b) ∧
      (∀ (i : Fin m) (j : Fin n), lMN i j = crossProd lM lN i j)) := by
  sorry

end OMA.S_mo_194924
