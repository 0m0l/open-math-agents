import Mathlib.Init

namespace OMA.S_mo_375979

/-!
# Finite Simply-Connected Spaces Determined by Homotopy Groups or Homotopy Lie Algebras (mo-375979)

We formalize four core algebraic-topological theorems governing when finite simply-connected
CW complexes are determined by their homotopy groups or their rational homotopy Lie algebra:

1. **Whitehead-Samelson Graded Homotopy Lie Algebra Identities**: In any 2- and 3-torsion-free
   graded Lie algebra (modeling `π_*(ΩX) ⊗ ℚ`), every homogeneous element `x` of even shifted
   degree satisfies `[x, x] = 0`, while every homogeneous element `x` of odd shifted degree
   satisfies `[x, [x, x]] = 0`, `[[x, x], x] = 0`, and `[[x, x], [x, x]] = 0`. Thus the free
   graded Lie algebra on one generator has dimension 1 (odd spheres `S^(2k+1)`) or 2 (even
   spheres `S^(2k)`).
2. **Friedlander-Halperin Elliptic Invariants & Rational Sphere Rigidity**: For finite lists
   of even and odd rational homotopy degrees, the homotopy Euler characteristic `χ_π` and
   formal dimension `fd` are additive under products; odd spheres `S^(2k+1)` satisfy `χ_π = -1,
   fd = 2k+1`; even spheres `S^(2k)` satisfy `χ_π = 0, fd = 2k`; and for a 2-generator elliptic
   space `[e], [o]` with `fd = e`, the odd degree `o = 2e - 1` is uniquely forced.
3. **Hurewicz-Whitehead Homology-Sphere Rigidity**: A finite simply-connected homology
   `n`-sphere (`b_0 = 1, b_n = 1`, all other `b_k = 0`, `n ≥ 2`) has Euler characteristic
   `2` (if `n` even) or `0` (if `n` odd), and two homology spheres with the same least
   positive non-vanishing homotopy degree `n` have identical Betti numbers and Euler
   characteristic.
4. **Homotopy Groups Do Not Determine the Homotopy Lie Algebra**: For every shift `d`, we
   construct two explicit 3-dimensional graded Lie algebras over `ℤ` (`abelianLie d` and
   `heisenbergLie d`) on the exact same underlying graded abelian group `ℤ × ℤ × ℤ` (modeling
   `S^(d+1) × S^(d+1)` vs. the weight-≤2 Whitehead product in `S^(d+1) ∨ S^(d+1)`) and prove
   that no surjective bracket-preserving homomorphism exists between them.
-/

/-- Graded sign action on an additive group: `+x` if `k` is even, `-x` if `k` is odd. -/
def signAct {L : Type} (neg : L → L) (k : Nat) (x : L) : L :=
  if k % 2 = 0 then x else neg x

/-- A 2- and 3-torsion-free graded Lie algebra modeling the rational homotopy Lie algebra. -/
structure GradedLie (L : Type) where
  zero : L
  add : L → L → L
  neg : L → L
  bracket : L → L → L
  homog : Nat → L → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  neg_zero : neg zero = zero
  neg_add : ∀ x y, neg (add x y) = add (neg x) (neg y)
  bracket_zero_left : ∀ y, bracket zero y = zero
  bracket_zero_right : ∀ x, bracket x zero = zero
  homog_zero : ∀ p, homog p zero
  homog_bracket : ∀ p q x y, homog p x → homog q y → homog (p + q) (bracket x y)
  skew_symm : ∀ p q x y, homog p x → homog q y →
    bracket x y = signAct neg (p * q + 1) (bracket y x)
  jacobi : ∀ p q r x y z, homog p x → homog q y → homog r z →
    add (add (signAct neg (p * r) (bracket x (bracket y z)))
             (signAct neg (q * p) (bracket y (bracket z x))))
        (signAct neg (r * q) (bracket z (bracket x y))) = zero
  two_torsion_free : ∀ x, add x x = zero → x = zero
  three_torsion_free : ∀ x, add (add x x) x = zero → x = zero

/-- Sum of a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Sum of `x - 1` over a list of natural numbers. -/
def sumPred : List Nat → Nat
  | [] => 0
  | x :: xs => (x - 1) + sumPred xs

/-- Rational homotopy Euler characteristic `χ_π = #evens - #odds`. -/
def homotopyEuler (evens odds : List Nat) : Int :=
  (evens.length : Int) - (odds.length : Int)

/-- Friedlander-Halperin formal dimension `∑ odds - ∑ (evens - 1)`. -/
def formalDim (evens odds : List Nat) : Int :=
  (sumNat odds : Int) - (sumPred evens : Int)

/-- Alternating Betti sum `∑_{j=0}^{m-1} (-1)^j b(j)`. -/
def altBetti (b : Nat → Nat) : Nat → Int
  | 0 => 0
  | m + 1 => altBetti b m + if m % 2 = 0 then (b m : Int) else -(b m : Int)

/-- Predicate stating that `n` is the least positive index where `pi` is non-zero. -/
def isConnectivity (pi : Nat → Nat) (n : Nat) : Prop :=
  1 ≤ n ∧ pi n ≠ 0 ∧ ∀ k, 1 ≤ k → k < n → pi k = 0

/-- Predicate for a homology `n`-sphere Betti sequence (`b 0 = 1`, `b n = 1`, else `0`). -/
def isHomologySphere (b : Nat → Nat) (n : Nat) : Prop :=
  2 ≤ n ∧ b 0 = 1 ∧ b n = 1 ∧ ∀ k, k ≠ 0 → k ≠ n → b k = 0

/-- Common underlying carrier `ℤ × ℤ × ℤ` for the two 3-dimensional graded Lie algebras. -/
abbrev Vec3 : Type := Int × Int × Int

/-- Homogeneity predicate on `Vec3` with generators in degree `d` and bracket in degree `2d`. -/
def vec3Homog (d k : Nat) (v : Vec3) : Prop :=
  v = (0, 0, 0) ∨ (k = d ∧ v.2.2 = 0) ∨ (k = 2 * d ∧ v.1 = 0 ∧ v.2.1 = 0)

/-- Trivial (abelian) bracket on `Vec3` modeling `S^(d+1) × S^(d+1)`. -/
def abelianBracket (_ _ : Vec3) : Vec3 :=
  (0, 0, 0)

/-- Graded Heisenberg bracket on `Vec3` modeling the non-trivial Whitehead product in `S^(d+1) ∨ S^(d+1)`. -/
def heisenbergBracket (d : Nat) (u v : Vec3) : Vec3 :=
  if d % 2 = 0 then (0, 0, u.1 * v.2.1 - u.2.1 * v.1)
  else (0, 0, u.1 * v.2.1 + u.2.1 * v.1)

/--
Main theorem for `mo-375979`: Whitehead-Samelson graded Lie algebra identities,
Friedlander-Halperin elliptic formal dimension and rational sphere uniqueness,
Hurewicz-Whitehead homology-sphere rigidity, and separation of abelian vs. graded
Heisenberg homotopy Lie algebras on the same underlying graded abelian group.
-/
theorem main :
    (∀ (L : Type) (G : GradedLie L) (p : Nat) (x : L),
      G.homog p x →
      (p % 2 = 0 → G.bracket x x = G.zero) ∧
      (p % 2 = 1 →
        G.bracket x (G.bracket x x) = G.zero ∧
        G.bracket (G.bracket x x) x = G.zero ∧
        G.bracket (G.bracket x x) (G.bracket x x) = G.zero)) ∧
    ((∀ e1 e2 o1 o2 : List Nat,
        homotopyEuler (e1 ++ e2) (o1 ++ o2) = homotopyEuler e1 o1 + homotopyEuler e2 o2 ∧
        formalDim (e1 ++ e2) (o1 ++ o2) = formalDim e1 o1 + formalDim e2 o2) ∧
      (∀ k : Nat, 1 ≤ k →
        homotopyEuler [] [2 * k + 1] = -1 ∧
        formalDim [] [2 * k + 1] = (2 * k + 1 : Int) ∧
        homotopyEuler [2 * k] [4 * k - 1] = 0 ∧
        formalDim [2 * k] [4 * k - 1] = (2 * k : Int)) ∧
      (∀ e o : Nat, 2 ≤ e → formalDim [e] [o] = (e : Int) → o = 2 * e - 1)) ∧
    ((∀ (b : Nat → Nat) (n d : Nat),
        isHomologySphere b n → n ≤ d →
        altBetti b (d + 1) = if n % 2 = 0 then 2 else 0) ∧
      (∀ (pi1 pi2 b1 b2 : Nat → Nat) (n1 n2 : Nat),
        isConnectivity pi1 n1 →
        isConnectivity pi2 n2 →
        (∀ k, pi1 k = pi2 k) →
        isHomologySphere b1 n1 →
        isHomologySphere b2 n2 →
        n1 = n2 ∧ ∀ k, b1 k = b2 k)) ∧
    (∀ d : Nat,
      (∃ (GA GH : GradedLie Vec3),
        GA.zero = (0, 0, 0) ∧
        GH.zero = (0, 0, 0) ∧
        GA.homog = vec3Homog d ∧
        GH.homog = vec3Homog d ∧
        GA.bracket = abelianBracket ∧
        GH.bracket = heisenbergBracket d) ∧
      ¬ ∃ f : Vec3 → Vec3,
        (∀ w, ∃ u, f u = w) ∧
        f (0, 0, 0) = (0, 0, 0) ∧
        (∀ u v, f (abelianBracket u v) = heisenbergBracket d (f u) (f v))) := by
  sorry

end OMA.S_mo_375979
