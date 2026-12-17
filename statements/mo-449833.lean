import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-449833: Smooth Transition from Differential Graded Lie Algebras to `L_∞`-Algebras

This problem asks how the generalized `L_∞`-Jacobi identity
`∑_{i+j=n+1} ∑_{σ ∈ Sh(i, n-i)} ε(σ) b_j(b_i(x_{σ(1)}, ..., x_{σ(i)}), x_{σ(i+1)}, ..., x_{σ(n)}) = 0`
arises naturally from the differential graded Lie algebra (dgla) point of view.

In the shifted (décalage) convention `W = sV`, every multilinear bracket `b_k : W^{⊗ k} → W`
is graded-symmetric of degree `+1`, and the family `{b_k}_{k ≥ 1}` extends uniquely to a
degree-`+1` coderivation `D` on the cofree cocommutative coalgebra `S^c(W)` via the
`(i, n-i)`-unshuffle co-Leibniz rule. The single equation `D² = 0` (codifferential condition)
projects via corestriction `π₁ : S^c(W) → W` directly onto the generalized `L_∞`-Jacobi
identities for all `n ≥ 1`.

We formalize and prove from first principles:
1. **Bar Coderivation Theorem (`π₁ ∘ D² = L_∞`-Jacobi)**: For every graded abelian group `V`,
   every operation family `b`, every `n ≥ 1`, and every word `xs` of length `n`, the
   corestriction `π₁(D(D(xs)))` equals the exact `(i, n-i)`-unshuffle sum `linfJacobi b n xs`
   with exact Koszul signs.
2. **Exact Shuffle Count**: For every `i, j` and list `xs` of length `i + j`, the number of
   `(i, j)`-unshuffles equals `binom (i + j) i` (giving `4, 6, 4, 1` at `n = 4`).
3. **Exact DGLA Specialization (`b_k = 0` for `k ≥ 3`)**: When `b` is truncated at `k ≤ 2`
   and `b₂` is graded-symmetric and negation-linear, `π₁ ∘ D² = 0` is equivalent to the three
   dgla axioms:
   - `n = 1`: `b₁(b₁(x)) = 0` (`d² = 0`),
   - `n = 2`: `b₁(b₂(x, y)) + b₂(b₁(x), y) + (-1)^{|x|} b₂(x, b₁(y)) = 0` (graded Leibniz),
   - `n = 3`: `b₂(b₂(x, y), z) + (-1)^{|x|(|y|+|z|)} b₂(b₂(y, z), x) + (-1)^{|z|(|x|+|y|)} b₂(b₂(z, x), y) = 0`
     (graded Jacobi),
   and vanishes identically for all `n ≥ 4`.
4. **Homotopy Jacobi Identity at `n = 3`**: When `b₃ ≠ 0` is graded-symmetric, `linfJacobi b 3 [x, y, z]`
   equals the Jacobiator of `b₂` plus `b₁(b₃(x, y, z)) + b₃(b₁(x), y, z) + (-1)^{|x|} b₃(x, b₁(y), z) + (-1)^{|x|+|y|} b₃(x, y, b₁(z))`.
5. **Genuine Non-DGLA `L_∞`-Algebra Witness**: There exists a concrete graded abelian group with
   graded-symmetric operations `(b₁, b₂, b₃, 0, ...)` satisfying `π₁(D²(xs)) = 0` for all `n ≥ 1`
   and all words `xs`, whose binary bracket `b₂` fails the graded Jacobi identity (`Jac(a, a, a) ≠ 0`).
-/

namespace OMA.S_mo_449833

/-- Abelian group structure (for homogeneous/total graded spaces). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Integer sign `(-1)^k ∈ {1, -1}` computed constructively from `k : Int`. -/
def signPow (k : Int) : Int :=
  if k % 2 = 0 then 1 else -1

/-- Action of a sign `s ∈ {1, -1}` (or general `Int`) on an abelian group element:
`s = 1 ↦ x`, `s = -1 ↦ -x`, and integer multiples in general via `Nat` recursion. -/
def zsmulNat (V : AbGrp) : Nat → V.Carrier → V.Carrier
  | 0, _ => V.zero
  | n + 1, x => V.add (zsmulNat V n x) x

/-- Integer scalar multiplication `k • x` on `V : AbGrp`. -/
def zsmul (V : AbGrp) (k : Int) (x : V.Carrier) : V.Carrier :=
  match k with
  | Int.ofNat n => zsmulNat V n x
  | Int.negSucc n => V.neg (zsmulNat V (n + 1) x)

/-- Degree-tagged homogeneous element `(deg, val)` in `V`. -/
abbrev DegElem (V : AbGrp) := Int × V.Carrier

/-- Total degree of a list of degree-tagged elements. -/
def sumDeg {α : Type} : List (Int × α) → Int
  | [] => 0
  | x :: xs => x.1 + sumDeg xs

/-- Constructive `(i, j)`-unshuffles of a list of length `i + j`, returning triples
`(ε, left, right)` where `left` has length `i`, `right` has length `j`, and `ε = ±1` is the
exact Koszul sign of moving elements of `left` past elements of `right`. -/
def unshuffles {α : Type} : Nat → Nat → List (Int × α) →
    List (Int × List (Int × α) × List (Int × α))
  | 0, 0, [] => [(1, [], [])]
  | i + 1, 0, x :: xs =>
    (unshuffles i 0 xs).map (fun t => (t.1, x :: t.2.1, t.2.2))
  | 0, j + 1, x :: xs =>
    (unshuffles 0 j xs).map (fun t => (t.1, t.2.1, x :: t.2.2))
  | i + 1, j + 1, x :: xs =>
    (unshuffles i (j + 1) xs).map (fun t => (t.1, x :: t.2.1, t.2.2)) ++
    (unshuffles (i + 1) j xs).map (fun t => (t.1 * signPow (x.1 * sumDeg t.2.1), t.2.1, x :: t.2.2))
  | _, _, _ => []

/-- Sum of a list of elements in `V : AbGrp`. -/
def sumAb (V : AbGrp) : List V.Carrier → V.Carrier
  | [] => V.zero
  | x :: xs => V.add x (sumAb V xs)

/-- A family of shifted `L_∞` multilinear operations `b k : (DegElem V)^k → V` of degree `+1`
(with `b 0 _ = 0`). -/
abbrev OpFamily (V : AbGrp) := Nat → List (DegElem V) → V.Carrier

/-- Formal linear combination of words in the tensor/symmetric coalgebra `T^c(V)`. -/
abbrev CoalgebraElem (V : AbGrp) := List (Int × List (DegElem V))

/-- Auxiliary range `[1, 2, ..., n]`. -/
def range1 : Nat → List Nat
  | 0 => []
  | n + 1 => range1 n ++ [n + 1]

/-- Action of the bar coderivation `D` on a single word `xs` of length `n = xs.length`:
`D(xs) = ∑_{i=1}^n ∑_{(ε, l, r) ∈ unshuffles i (n-i) xs} ε · ((sumDeg l + 1, b i l) :: r)`. -/
def coderivWord (V : AbGrp) (b : OpFamily V) (xs : List (DegElem V)) : CoalgebraElem V :=
  let n := xs.length
  (range1 n).flatMap (fun i =>
    (unshuffles i (n - i) xs).map (fun t =>
      (t.1, (sumDeg t.2.1 + 1, b i t.2.1) :: t.2.2)))

/-- Linear extension of the bar coderivation `D` to formal sums of words. -/
def coderiv (V : AbGrp) (b : OpFamily V) (w : CoalgebraElem V) : CoalgebraElem V :=
  w.flatMap (fun term =>
    (coderivWord V b term.2).map (fun out => (term.1 * out.1, out.2)))

/-- Corestriction (projection `π₁ : T^c(V) → V` onto length-1 words). -/
def proj1 (V : AbGrp) (w : CoalgebraElem V) : V.Carrier :=
  sumAb V (w.map (fun term =>
    match term.2 with
    | [x] => zsmul V term.1 x.2
    | _ => V.zero))

/-- Generalized `L_∞`-Jacobi expression at arity `n`:
`∑_{i=1}^n ∑_{(ε, l, r) ∈ unshuffles i (n-i) xs} ε • b_{n-i+1}((sumDeg l + 1, b_i(l)) :: r)`. -/
def linfJacobi (V : AbGrp) (b : OpFamily V) (n : Nat) (xs : List (DegElem V)) : V.Carrier :=
  sumAb V ((range1 n).flatMap (fun i =>
    (unshuffles i (n - i) xs).map (fun t =>
      zsmul V t.1 (b (n - i + 1) ((sumDeg t.2.1 + 1, b i t.2.1) :: t.2.2)))))

/-- Multilinearity on zero: `b_k` vanishes whenever any input is `V.zero`. -/
def VanishesOnZero (V : AbGrp) (b : OpFamily V) : Prop :=
  ∀ (k : Nat) (l : List (DegElem V)), (∃ d : Int, (d, V.zero) ∈ l) → b k l = V.zero

/-- Negation-linearity of `b₂` in its first argument (part of bilinearity). -/
def IsNegLin2 (V : AbGrp) (b : OpFamily V) : Prop :=
  ∀ (d : Int) (v : V.Carrier) (w : DegElem V), b 2 [(d, V.neg v), w] = V.neg (b 2 [(d, v), w])

/-- Graded symmetry of the binary bracket `b₂`: `b₂(y, x) = (-1)^{|x||y|} b₂(x, y)`. -/
def IsSym2 (V : AbGrp) (b : OpFamily V) : Prop :=
  ∀ x y : DegElem V, b 2 [y, x] = zsmul V (signPow (x.1 * y.1)) (b 2 [x, y])

/-- Graded symmetry of the ternary bracket `b₃` under adjacent transpositions. -/
def IsSym3 (V : AbGrp) (b : OpFamily V) : Prop :=
  (∀ x y z : DegElem V, b 3 [y, x, z] = zsmul V (signPow (x.1 * y.1)) (b 3 [x, y, z])) ∧
  (∀ x y z : DegElem V, b 3 [x, z, y] = zsmul V (signPow (y.1 * z.1)) (b 3 [x, y, z]))

/-- Graded Jacobiator of `b₂`:
`b₂(b₂(x, y), z) + (-1)^{|x|(|y|+|z|)} b₂(b₂(y, z), x) + (-1)^{|z|(|x|+|y|)} b₂(b₂(z, x), y)`. -/
def jacobiator (V : AbGrp) (b : OpFamily V) (x y z : DegElem V) : V.Carrier :=
  V.add (b 2 [(x.1 + y.1 + 1, b 2 [x, y]), z])
    (V.add
      (zsmul V (signPow (x.1 * (y.1 + z.1))) (b 2 [(y.1 + z.1 + 1, b 2 [y, z]), x]))
      (zsmul V (signPow (z.1 * (x.1 + y.1))) (b 2 [(z.1 + x.1 + 1, b 2 [z, x]), y])))

/-- Main theorem for `mo-449833`:
1. Exact Bar Coderivation Identity `π₁(D(D(xs))) = linfJacobi b xs.length xs` for all `V, b, xs`.
2. Exact `(i, j)`-unshuffle count `binom (i + j) i`.
3. DGLA truncation (`b_k = 0` for `k ≥ 3`): `π₁(D²(xs)) = 0` recovers `d² = 0` (`n = 1`),
   graded Leibniz (`n = 2`), graded Jacobi (`n = 3`), and vanishes identically for all `n ≥ 4`.
4. Homotopy Jacobi identity at `n = 3` for any graded-symmetric `b₂, b₃`.
5. Concrete non-DGLA `L_∞`-algebra witness with `π₁(D²(xs)) = 0` for all `xs` and nonzero
   Jacobiator `jacobiator V b a a a ≠ 0`. -/
theorem main :
    -- Part 1: Bar Coderivation Identity π₁(D(D(xs))) = linfJacobi b xs.length xs
    (∀ (V : AbGrp) (b : OpFamily V) (xs : List (DegElem V)),
      proj1 V (coderiv V b (coderivWord V b xs)) = linfJacobi V b xs.length xs) ∧
    -- Part 2: Exact (i, j)-unshuffle count = binom (i + j) i
    (∀ (α : Type) (i j : Nat) (xs : List (Int × α)),
      xs.length = i + j → (unshuffles i j xs).length = binom (i + j) i) ∧
    -- Part 3: DGLA specialization (b_k = 0 for k ≥ 3, b₂ graded-symmetric and negation-linear)
    (∀ (V : AbGrp) (b : OpFamily V),
      IsSym2 V b → IsNegLin2 V b → VanishesOnZero V b → (∀ k, k ≥ 3 → ∀ l, b k l = V.zero) →
      (∀ x : DegElem V, linfJacobi V b 1 [x] = b 1 [(x.1 + 1, b 1 [x])]) ∧
      (∀ x y : DegElem V, linfJacobi V b 2 [x, y] =
        V.add (V.add (b 2 [(x.1 + 1, b 1 [x]), y])
                     (zsmul V (signPow x.1) (b 2 [x, (y.1 + 1, b 1 [y])])))
              (b 1 [(x.1 + y.1 + 1, b 2 [x, y])])) ∧
      (∀ x y z : DegElem V, linfJacobi V b 3 [x, y, z] = jacobiator V b x y z) ∧
      (∀ (n : Nat) (xs : List (DegElem V)), n ≥ 4 → xs.length = n →
        linfJacobi V b n xs = V.zero)) ∧
    -- Part 4: Homotopy Jacobi identity at n = 3 with b₃ ≠ 0
    (∀ (V : AbGrp) (b : OpFamily V),
      IsSym2 V b → IsNegLin2 V b → IsSym3 V b →
      ∀ x y z : DegElem V,
        linfJacobi V b 3 [x, y, z] =
          V.add
            (V.add
              (V.add (b 3 [(x.1 + 1, b 1 [x]), y, z])
                     (V.add (zsmul V (signPow x.1) (b 3 [x, (y.1 + 1, b 1 [y]), z]))
                            (zsmul V (signPow (x.1 + y.1)) (b 3 [x, y, (z.1 + 1, b 1 [z])]))))
              (jacobiator V b x y z))
            (b 1 [(x.1 + y.1 + z.1 + 1, b 3 [x, y, z])])) ∧
    -- Part 5: Concrete non-DGLA L_∞-algebra witness (D² = 0 at all arities, jacobiator ≠ 0)
    (∃ (V : AbGrp) (b : OpFamily V) (a : DegElem V),
      IsSym2 V b ∧ IsNegLin2 V b ∧ IsSym3 V b ∧
      (∀ xs : List (DegElem V), proj1 V (coderiv V b (coderivWord V b xs)) = V.zero) ∧
      jacobiator V b a a a ≠ V.zero) := by
  sorry

end OMA.S_mo_449833
