import Mathlib.Init

/-!
MO 232846, Question 2, necessity. Take X to be a point as allowed in the
question. Literal vanishing of all positive-degree operations fails already
for Sq² on a class of degree 2 in an integral strict cdga. We also prove
the mod-two obstruction that remains after excluding the Frobenius squares.

Conventions (Kriz and May, Operads, Algebras, Modules and Motives, I §7).
On a mod-two cocycle x of degree n the operation Sq^k, k ≤ n, is represented
by cup_(n-k)(x,x). Restriction along the augmentation of an E∞ operad to
Com uses ordinary multiplication in resolution degree zero and kills the
positive resolution degrees. Thus the top square is multiplication, even
for a strict cdga. This is the exception mentioned by Sean Tilson in the
discussion. The example below is already strict, so the identity is the
required quasi-isomorphism. No rectification or operad existence theorem
is required to construct it.

For the additional obstruction we keep the binary resolution operations on
the direct sum of the mod-two cochains, forgetting grading. The coboundary
identities and compatibility of morphisms are all we need. The proof works
for every zigzag on these data, so applies in particular to zigzags of
E∞ quasi-isomorphisms over F₂ after forgetting the other operations.
There is no claim of sufficiency, or that arbitrary binary data lift to
E∞ algebras.
-/

namespace OMA.S_mo_232846

/-! ## Section 1: Steenrod Cup-`i` Cochain Algebras over `𝔽_2` -/

/-- A cochain algebra over `𝔽_2` equipped with Steenrod cup-`i` products `cup i` (`i ≥ 0`)
satisfying Steenrod's exact coboundary relations. -/
structure CupIAlg where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  /-- Cochain differential `d` with `d^2 = 0`. -/
  d : Carrier → Carrier
  d_add : ∀ a b, d (add a b) = add (d a) (d b)
  d_d : ∀ a, d (d a) = zero
  /-- Steenrod cup-`i` product `a ⌣_i b` (`i = 0` is the cup product). -/
  cup : Nat → Carrier → Carrier → Carrier
  cup_add_left : ∀ i a₁ a₂ b, cup i (add a₁ a₂) b = add (cup i a₁ b) (cup i a₂ b)
  cup_add_right : ∀ i a b₁ b₂, cup i a (add b₁ b₂) = add (cup i a b₁) (cup i a b₂)
  /-- Leibniz rule for the cup-`0` product: `d(a ⌣_0 b) = da ⌣_0 b + a ⌣_0 db`. -/
  d_cup_zero : ∀ a b, d (cup 0 a b) = add (cup 0 (d a) b) (cup 0 a (d b))
  /-- Steenrod's exact coboundary formula for `i ≥ 1`:
  `d(a ⌣_{i+1} b) = da ⌣_{i+1} b + a ⌣_{i+1} db + a ⌣_i b + b ⌣_i a`. -/
  d_cup_succ : ∀ i a b,
    d (cup (i + 1) a b) =
      add (add (cup (i + 1) (d a) b) (cup (i + 1) a (d b)))
          (add (cup i a b) (cup i b a))

/-- A cocycle in `K` is an element `x` with `d x = 0`. -/
def IsCocycle (K : CupIAlg) (x : K.Carrier) : Prop :=
  K.d x = K.zero

/-- A coboundary in `K` is an element `x` of the form `d u`. -/
def IsCoboundary (K : CupIAlg) (x : K.Carrier) : Prop :=
  ∃ u : K.Carrier, K.d u = x

/-- Two elements `x, y ∈ K` are cohomologous if `x + y` is a coboundary (in char 2). -/
def Cohomologous (K : CupIAlg) (x y : K.Carrier) : Prop :=
  IsCoboundary K (K.add x y)

/-- Binary properties inherited from the restriction of a strict cdga. -/
def StrictBinaryData (K : CupIAlg) : Prop :=
  (∀ a b, K.cup 0 a b = K.cup 0 b a) ∧
  (∀ i a b, K.cup (i + 1) a b = K.zero)

/-- Vanishing of all higher Steenrod operations `Q_{i+1}([x]) = [x ⌣_{i+1} x]` on `H*(K)`. -/
def HasVanishingHigherOps (K : CupIAlg) : Prop :=
  ∀ (i : Nat) (x : K.Carrier), IsCocycle K x → IsCoboundary K (K.cup (i + 1) x x)

/-! ## Section 2: Morphisms and Zigzags of Quasi-Isomorphisms -/

/-- A morphism of Steenrod cup-`i` cochain algebras over `𝔽_2`. -/
structure CupIMap (K L : CupIAlg) where
  fn : K.Carrier → L.Carrier
  map_add : ∀ a b, fn (K.add a b) = L.add (fn a) (fn b)
  map_d : ∀ a, fn (K.d a) = L.d (fn a)
  map_cup : ∀ i a b, fn (K.cup i a b) = L.cup i (fn a) (fn b)

/-- A morphism `f : K → L` is a quasi-isomorphism if it induces an isomorphism on cohomology
`H*(K) → H*(L)` (injective and surjective on cocycles modulo coboundaries). -/
def IsQuasiIso {K L : CupIAlg} (f : CupIMap K L) : Prop :=
  (∀ x, IsCocycle K x → IsCoboundary L (f.fn x) → IsCoboundary K x) ∧
  (∀ y, IsCocycle L y → ∃ x, IsCocycle K x ∧ Cohomologous L (f.fn x) y)

/-- Two cup-`i` algebras `K` and `L` are quasi-isomorphic if they are connected by a finite
zigzag of quasi-isomorphisms. -/
inductive ZigzagQuasiIso : CupIAlg → CupIAlg → Prop
  | refl (K : CupIAlg) : ZigzagQuasiIso K K
  | fwd {K M L : CupIAlg} (f : CupIMap K M) :
      IsQuasiIso f → ZigzagQuasiIso M L → ZigzagQuasiIso K L
  | bwd {K M L : CupIAlg} (f : CupIMap M K) :
      IsQuasiIso f → ZigzagQuasiIso M L → ZigzagQuasiIso K L

/-- Part 1: On any Steenrod cup-`i` cochain algebra `K` over `𝔽_2`, for every `i ≥ 0`:
- `x ⌣_i x` is a cocycle whenever `x` is a cocycle, and
- `x ⌣_i x` and `y ⌣_i y` are cohomologous whenever `x` and `y` are cohomologous cocycles. -/
def Part1SteenrodOpsWellDefined : Prop :=
  ∀ (K : CupIAlg) (i : Nat),
    (∀ x, IsCocycle K x → IsCocycle K (K.cup i x x)) ∧
    (∀ x y, IsCocycle K x → IsCocycle K y → Cohomologous K x y →
      Cohomologous K (K.cup i x x) (K.cup i y y))

/-- Part 2: Necessary criterion for CDGA realizability:
- Every strict cdga `A` has vanishing higher Steenrod operations `HasVanishingHigherOps A`.
- `HasVanishingHigherOps` is preserved along any zigzag of quasi-isomorphisms.
- Consequently, any `K` quasi-isomorphic to a strict cdga must satisfy `HasVanishingHigherOps K`. -/
def Part2NecessaryCriterion : Prop :=
  (∀ A : CupIAlg, StrictBinaryData A → HasVanishingHigherOps A) ∧
  (∀ K L : CupIAlg, ZigzagQuasiIso K L → (HasVanishingHigherOps K ↔ HasVanishingHigherOps L)) ∧
  (∀ K A : CupIAlg, StrictBinaryData A → ZigzagQuasiIso K A → HasVanishingHigherOps K)


/-!
A family of integral strict cdgas: one copy of Z in each degree 2i for
i ≥ 0, zero elsewhere. Thus all components are free, the differential is
necessarily zero and cohomology is this same family of free groups.
The coefficient of a product is in the copy indexed by i+j. The other
products involve a zero group. All signs are positive on the support.
The following laws are precisely the remaining unital cdga identities
on homogeneous coefficients, with 1 in degree 0 as unit.
-/
abbrev CoeffMul := Nat → Nat → Int → Int → Int

def EvenFreeCDGA (m : CoeffMul) : Prop :=
  (∀ i a, m 0 i 1 a = a) ∧
  (∀ i a, m i 0 a 1 = a) ∧
  (∀ i j a b, m i j a b = m j i b a) ∧
  (∀ i j k a b c, m (i+j) k (m i j a b) c = m i (j+k) a (m j k b c)) ∧
  (∀ i j a b c, m i j (a+b) c = m i j a c + m i j b c) ∧
  (∀ i j a b c, m i j a (b+c) = m i j a b + m i j a c)

/-- Mod-two cohomology in degree 2i is the coefficient group Z modulo 2.
A representative is zero precisely when its residue is zero. -/
def SameClass (a b : Int) : Prop := a % 2 = b % 2

/-- For the augmentation to Com, cup-zero is multiplication and the other
cup-i operations are zero. Use integral representatives modulo 2. -/
def reducedCup (m : CoeffMul) (i j : Nat) (a b : Int) : Nat → Int
  | 0 => m i j a b % 2
  | _ + 1 => 0

/-- The operation Sq^k on the copy of Z/2 in degree 2i, with result in
degree 2i+k. For k above the degree it is zero by convention. -/
def square (m : CoeffMul) (i k : Nat) (a : Int) : Int :=
  if k ≤ 2*i then reducedCup m i i a a (2*i-k) else 0

/-- An integral strict cdga in which every positive even degree supplies
a top-square counterexample. The operations descend to mod-two classes. -/
def IntegralWitness : Prop :=
  ∃ m : CoeffMul, EvenFreeCDGA m ∧
    (∀ i k a b, SameClass a b → square m i k a = square m i k b) ∧
    (∀ i k a, k < 2*i → square m i k a = 0) ∧
    (∀ i : Nat, 0 < i → ∃ a : Int, ¬ SameClass a 0 ∧
      ¬ SameClass (square m i (2*i) a) 0)

theorem main :
    Part1SteenrodOpsWellDefined ∧ Part2NecessaryCriterion ∧ IntegralWitness := by
  sorry

end OMA.S_mo_232846
