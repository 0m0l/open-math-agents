import Mathlib.Init

/-!
# Galois Theory for Real Algebraic Sets (MathOverflow 71573)

Formalization of MathOverflow problem `mo-71573`:
> Is there a "Galois" theory for rational functions of real algebraic sets similar to the one
> relating coverings of Riemann surfaces with Galois extensions of meromorphic functions?

Unlike over `ℂ` (where finite Galois extensions of function fields correspond directly to
branched Galois coverings of Riemann surfaces), over `ℝ` (modeled generally by an arbitrary
ordered field `F`) the algebraic Galois theory of function fields `F(X)` splits sharply
according to **formal reality** (Artin–Schreier / Klein surface theory):

1. **Ordered and Formally Real Fields**: Every ordered field `F` is formally real (`-1` is not
   a sum of squares), and `OrderedField` is non-vacuously inhabited (witnessed by `ℚ`).
2. **Quadratic Galois Theory**: For any ordered field `K` and any non-square `d ∈ K`, the
   extension `K(√d) = K[u]/(u² - d)` is a commutative field whose `K`-automorphism group is
   exactly `{id, conj} ≅ C₂` with fixed field `K`. In particular, complexification `K(i)/K`
   is always a degree-2 Galois extension that is not formally real.
3. **Real Function Field `F(t)` and the Galois-vs-Real-Covering Dichotomy**: For every ordered
   field `F`, there exists an ordered function field `K` (realized by `F(t)` with the ordering
   at `t = +∞`) containing `F` via an order-preserving field embedding `ι` and a transcendental
   element `t ∈ K` over `F` such that:
   - *(Obstruction — empty real locus)* `d₋ = -(t² + 1)` is a non-square in `K`, so
     `K(√(-(t² + 1)))/K` is a degree-2 Galois extension of function fields, yet it is **not**
     formally real and its real algebraic set `{(x, y) ∈ F² | y² + x² + 1 = 0}` is empty.
   - *(Formally real Galois covering)* `d₊ = t` is a non-square in `K`, `K(√t)/K` is a
     **formally real** degree-2 Galois extension of `K`, and on the real algebraic curve
     `{(x, y) ∈ F² | y² = x} → F`, the fiber is empty over `x < 0`, a unique ramified point
     `{0}` over `x = 0`, and an exact 2-element Galois orbit `{s, -s}` over every `x = s²`
     (`0 < s`).

Formalized from first principles in pure `Mathlib.Init` with zero `Classical.choice`.
-/

namespace OMA.S_mo_71573

/-- A commutative field equipped with a strict total order compatible with addition and
multiplication, together with a computable trichotomy comparator `cmp`. -/
structure OrderedField where
  F : Type
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  cmp : F → F → Ordering
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  cmp_lt : ∀ a b, cmp a b = Ordering.lt ↔ lt a b
  cmp_eq : ∀ a b, cmp a b = Ordering.eq ↔ a = b
  cmp_gt : ∀ a b, cmp a b = Ordering.gt ↔ lt b a

/-- Inductive predicate for finite sums of squares in a ring `(α, zero, add, mul)`. -/
inductive SumOfSquares {α : Type} (zero : α) (add mul : α → α → α) : α → Prop
  | zero : SumOfSquares zero add mul zero
  | add_sq (s x : α) : SumOfSquares zero add mul s →
      SumOfSquares zero add mul (add s (mul x x))

/-- A ring is formally real if `-1` is not a finite sum of squares. -/
def IsFormallyReal {α : Type} (zero one : α) (add : α → α → α) (neg : α → α) (mul : α → α → α) : Prop :=
  ¬ SumOfSquares zero add mul (neg one)

/-- Predicate stating that `d ∈ K` is not a square in `K`. -/
def IsNonSquare (K : OrderedField) (d : K.F) : Prop :=
  ∀ a : K.F, K.mul a a ≠ d

/-- Carrier of the quadratic extension `K[u]/(u² - d)`, representing `a + b√d`. -/
def QuadExt (K : OrderedField) (_d : K.F) : Type := K.F × K.F

/-- Zero element `0 + 0√d` of `QuadExt K d`. -/
def qeZero (K : OrderedField) (d : K.F) : QuadExt K d := (K.zero, K.zero)

/-- Multiplicative identity `1 + 0√d` of `QuadExt K d`. -/
def qeOne (K : OrderedField) (d : K.F) : QuadExt K d := (K.one, K.zero)

/-- Addition in `QuadExt K d`. -/
def qeAdd (K : OrderedField) (d : K.F) (x y : QuadExt K d) : QuadExt K d :=
  (K.add x.1 y.1, K.add x.2 y.2)

/-- Negation in `QuadExt K d`. -/
def qeNeg (K : OrderedField) (d : K.F) (x : QuadExt K d) : QuadExt K d :=
  (K.neg x.1, K.neg x.2)

/-- Multiplication `(a + b√d)(c + e√d) = (ac + b·e·d) + (ae + bc)√d` in `QuadExt K d`. -/
def qeMul (K : OrderedField) (d : K.F) (x y : QuadExt K d) : QuadExt K d :=
  (K.add (K.mul x.1 y.1) (K.mul (K.mul x.2 y.2) d),
   K.add (K.mul x.1 y.2) (K.mul x.2 y.1))

/-- Canonical embedding `K ↪ QuadExt K d`, `a ↦ a + 0√d`. -/
def qeEmbed (K : OrderedField) (d : K.F) (a : K.F) : QuadExt K d := (a, K.zero)

/-- Galois conjugation `a + b√d ↦ a - b√d` on `QuadExt K d`. -/
def qeConj (K : OrderedField) (d : K.F) (x : QuadExt K d) : QuadExt K d :=
  (x.1, K.neg x.2)

/-- Predicate asserting that `QuadExt K d` is a commutative field (every nonzero element has a
multiplicative inverse). -/
def IsQuadField (K : OrderedField) (d : K.F) : Prop :=
  (∀ x y z, qeAdd K d (qeAdd K d x y) z = qeAdd K d x (qeAdd K d y z)) ∧
  (∀ x y, qeAdd K d x y = qeAdd K d y x) ∧
  (∀ x, qeAdd K d (qeZero K d) x = x) ∧
  (∀ x, qeAdd K d x (qeNeg K d x) = qeZero K d) ∧
  (∀ x y z, qeMul K d (qeMul K d x y) z = qeMul K d x (qeMul K d y z)) ∧
  (∀ x y, qeMul K d x y = qeMul K d y x) ∧
  (∀ x, qeMul K d (qeOne K d) x = x) ∧
  (∀ x y z, qeMul K d x (qeAdd K d y z) = qeAdd K d (qeMul K d x y) (qeMul K d x z)) ∧
  qeZero K d ≠ qeOne K d ∧
  (∀ x, x ≠ qeZero K d → ∃ y, qeMul K d x y = qeOne K d)

/-- A `K`-algebra endomorphism (automatically a Galois automorphism) of `QuadExt K d`. -/
def IsQuadKAut (K : OrderedField) (d : K.F) (σ : QuadExt K d → QuadExt K d) : Prop :=
  σ (qeOne K d) = qeOne K d ∧
  (∀ x y, σ (qeAdd K d x y) = qeAdd K d (σ x) (σ y)) ∧
  (∀ x y, σ (qeMul K d x y) = qeMul K d (σ x) (σ y)) ∧
  (∀ a : K.F, σ (qeEmbed K d a) = qeEmbed K d a)

/-- Order-preserving field embedding `ι : F ↪ K` between ordered fields. -/
def IsOrderedFieldEmbedding (F K : OrderedField) (ι : F.F → K.F) : Prop :=
  ι F.zero = K.zero ∧
  ι F.one = K.one ∧
  (∀ a b, ι (F.add a b) = K.add (ι a) (ι b)) ∧
  (∀ a b, ι (F.mul a b) = K.mul (ι a) (ι b)) ∧
  (∀ a b, F.lt a b → K.lt (ι a) (ι b))

/-- Evaluation of a little-endian polynomial `p : List F.F` at `t ∈ K` via `ι : F → K`. -/
def polyEvalAt (F K : OrderedField) (ι : F.F → K.F) (t : K.F) : List F.F → K.F
  | [] => K.zero
  | c :: cs => K.add (ι c) (K.mul t (polyEvalAt F K ι t cs))

/-- Every coefficient in a list `p : List F.F` is zero. -/
def allZeroCoeffs (F : OrderedField) : List F.F → Prop
  | [] => True
  | c :: cs => c = F.zero ∧ allZeroCoeffs F cs

/-- `t ∈ K` is transcendental over `F` (via `ι : F ↪ K`) if no nonzero polynomial over `F`
vanishes at `t`. -/
def IsTranscendental (F K : OrderedField) (ι : F.F → K.F) (t : K.F) : Prop :=
  ∀ p : List F.F, polyEvalAt F K ι t p = K.zero → allZeroCoeffs F p

/--
Main theorem for `mo-71573` (*Galois theory for real algebraic sets*):
1. **Non-vacuity & Formal Reality**: `OrderedField` is inhabited (by `ℚ`), and every ordered
   field is formally real (`-1` is not a sum of squares).
2. **Quadratic Galois Correspondence & Complexification**: For every ordered field `K` and
   every non-square `d ∈ K`, `K(√d) = QuadExt K d` is a commutative field whose Galois group
   `Gal(K(√d)/K)` consists of exactly `{id, conj}` (with `conj ≠ id`, `conj² = id`, and fixed
   field `K`). Moreover, `-1` is always a non-square in `K` and `K(i)` is never formally real.
3. **Real Function Field `F(t)` & Galois-vs-Real-Covering Dichotomy**: For every ordered field
   `F`, there exists an ordered function field `K` with an order-preserving field embedding
   `ι : F ↪ K` and a transcendental element `t ∈ K` over `F` such that:
   - **(a) Non-real Galois obstruction (empty real locus)**: `d₋ = -(t² + 1)` is a non-square
     in `K`, `QuadExt K d₋` is **not** formally real, and the real curve
     `{(x, y) ∈ F² | y² + x² + 1 = 0}` has no `F`-points at all.
   - **(b) Formally real Galois covering (ramified 2-sheeted real locus)**: `d₊ = t` is a
     non-square in `K`, `QuadExt K t` **is** formally real, and on the real curve
     `{(x, y) ∈ F² | y² = x} → F`: every `x < 0` has empty fiber, `x = 0` has the unique
     ramified fiber `{0}`, and every positive square `x = s²` (`0 < s`) has the exact 2-element
     fiber `{s, -s}` swapped freely and transitively by the Galois involution `y ↦ -y`.
-/
theorem main :
    Nonempty OrderedField ∧
    (∀ K : OrderedField, IsFormallyReal K.zero K.one K.add K.neg K.mul) ∧
    (∀ (K : OrderedField) (d : K.F), IsNonSquare K d →
      IsQuadField K d ∧
      IsQuadKAut K d (qeConj K d) ∧
      (∀ x, qeConj K d (qeConj K d x) = x) ∧
      (∃ x, qeConj K d x ≠ x) ∧
      (∀ x, qeConj K d x = x ↔ x.2 = K.zero) ∧
      (∀ σ, IsQuadKAut K d σ → (∀ x, σ x = x) ∨ (∀ x, σ x = qeConj K d x))) ∧
    (∀ K : OrderedField,
      IsNonSquare K (K.neg K.one) ∧
      ¬ IsFormallyReal (qeZero K (K.neg K.one)) (qeOne K (K.neg K.one))
          (qeAdd K (K.neg K.one)) (qeNeg K (K.neg K.one)) (qeMul K (K.neg K.one))) ∧
    (∀ F : OrderedField,
      ∃ (K : OrderedField) (ι : F.F → K.F) (t : K.F),
        IsOrderedFieldEmbedding F K ι ∧
        IsTranscendental F K ι t ∧
        (let dNeg := K.neg (K.add (K.mul t t) K.one)
         IsNonSquare K dNeg ∧
         ¬ IsFormallyReal (qeZero K dNeg) (qeOne K dNeg)
             (qeAdd K dNeg) (qeNeg K dNeg) (qeMul K dNeg) ∧
         (∀ x y : F.F, F.add (F.mul y y) (F.add (F.mul x x) F.one) ≠ F.zero)) ∧
        (IsNonSquare K t ∧
         IsFormallyReal (qeZero K t) (qeOne K t) (qeAdd K t) (qeNeg K t) (qeMul K t) ∧
         (∀ x : F.F, F.lt x F.zero → ∀ y : F.F, F.mul y y ≠ x) ∧
         (∀ y : F.F, F.mul y y = F.zero ↔ y = F.zero) ∧
         (∀ s : F.F, F.lt F.zero s →
           s ≠ F.neg s ∧
           (∀ y : F.F, F.mul y y = F.mul s s ↔ y = s ∨ y = F.neg s)))) := by
  sorry

end OMA.S_mo_71573
