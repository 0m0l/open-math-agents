import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# MathOverflow 322510: Tropical Lie Algebras, Semirings with a Negation Map, and Lifting

Following Guy Blachar's *Modules and Lie Semialgebras over Semirings with a Negation Map*
(arXiv:1705.01075), we formalize the algebraic framework of semirings with a negation map,
Lie semialgebras over them, and lifting (tropicalization) morphisms:

1. **Semirings with a negation map & symmetrized tropical model (`NegSemiring`, `SymTropZ`)**:
   We define a commutative semiring with a negation map `negMap`, its quasi-zero elements
   `a° = a + negMap a`, and the surpassing relation `a ≼ b` (`∃ c, b = a + c°`). We establish
   the basic algebraic laws of `negMap`, `surpasses`, and the quasi-zero ideal `R°`, verify
   that classical commutative rings recover exact equality (`a ≼ b ↔ a = b`), and construct
   the symmetrized max-plus tropical semiring `SymTropZ` with swap negation `(a, b) ↦ (b, a)`,
   where `IsSurpassingZero x ↔ x.pos = x.neg` and `surpasses` is strictly coarser than equality.

2. **Lie semialgebras over semirings with a negation map (`IsLieSemialgebra`)**:
   We define modules with a negation map (`NegModule`) and Lie semialgebras (`IsLieSemialgebra`)
   using the surpassing alternating (`0 ≼ [x, x]`) and surpassing Jacobi axioms. We prove
   surpassing skew-symmetry (`0 ≼ [x, y] + [y, x]`), show that over classical rings/modules
   this recovers ordinary Lie algebras, and construct the matrix Lie semialgebra
   `gl_n(R)` with commutator `[A, B] = A * B + negMat (B * A)` over every `NegSemiring R`
   (including `SymTropZ`).

3. **Lifting / tropicalization (`IsNegLift`) & identity transfer**:
   We formalize lifting morphisms `ν : K → R` from a classical commutative ring `K` to a
   `NegSemiring R` (multiplicative, negation-preserving, surpassing-additive:
   `ν (x + y) ≼ ν x + ν y`). We prove the general Lifting Principle (classical zero-sum
   identities transfer to surpassing-zero identities in `R`), prove that entrywise lifting of
   matrices is surpassing-multiplicative and lifts the classical commutator `AB - BA` to the
   tropical Lie bracket `matBracket`, and construct the concrete signed-degree tropicalization
   lift `polyTropLift : Polynomial ℤ → SymTropZ`, showing it is genuinely surpassing (not
   strictly additive).
-/

namespace OMA.S_mo_322510

/-! ### Part 1: Semirings with a negation map and the symmetrized tropical semiring -/

/-- A commutative semiring equipped with an involutive negation map (Rowen–Blachar). -/
structure NegSemiring (R : Type) [CommSemiring R] where
  negMap : R → R
  negMap_zero : negMap 0 = 0
  negMap_add : ∀ a b, negMap (a + b) = negMap a + negMap b
  negMap_mul_left : ∀ a b, negMap (a * b) = negMap a * b
  negMap_negMap : ∀ a, negMap (negMap a) = a

/-- The quasi-zero (ghost / balanced) element `a° := a + negMap a`. -/
def quasiZero {R : Type} [CommSemiring R] (N : NegSemiring R) (a : R) : R :=
  a + N.negMap a

/-- The surpassing relation `a ≼ b`: `b` equals `a` plus a quasi-zero element. -/
def surpasses {R : Type} [CommSemiring R] (N : NegSemiring R) (a b : R) : Prop :=
  ∃ c : R, b = a + quasiZero N c

/-- Surpassing zero (`0 ≼ a`), i.e., membership in the quasi-zero ideal `R°`. -/
def IsSurpassingZero {R : Type} [CommSemiring R] (N : NegSemiring R) (a : R) : Prop :=
  surpasses N 0 a

/-- Any commutative ring carries a canonical `NegSemiring` structure via additive negation. -/
def ringNegSemiring (K : Type) [CommRing K] : NegSemiring K where
  negMap := fun a => -a
  negMap_zero := neg_zero
  negMap_add := neg_add
  negMap_mul_left := fun a b => (neg_mul a b).symm
  negMap_negMap := neg_neg

/-- The max-plus tropical semiring `ℤ ∪ {-∞}`. -/
inductive TropZ : Type
  | negInf : TropZ
  | fin : ℤ → TropZ
  deriving DecidableEq

/-- Tropical addition (`max`, with `-∞` as identity). -/
def tropAdd : TropZ → TropZ → TropZ
  | TropZ.negInf, b => b
  | a, TropZ.negInf => a
  | TropZ.fin a, TropZ.fin b => TropZ.fin (max a b)

/-- Tropical multiplication (`+`, with `-∞` absorbing and `0` as identity). -/
def tropMul : TropZ → TropZ → TropZ
  | TropZ.negInf, _ => TropZ.negInf
  | _, TropZ.negInf => TropZ.negInf
  | TropZ.fin a, TropZ.fin b => TropZ.fin (a + b)

/-- The symmetrized max-plus tropical semiring `S(ℤ) = TropZ × TropZ`. -/
structure SymTropZ : Type where
  pos : TropZ
  neg : TropZ
  deriving DecidableEq

/-- Addition on `SymTropZ` (componentwise tropical max). -/
def symTropAdd (x y : SymTropZ) : SymTropZ :=
  ⟨tropAdd x.pos y.pos, tropAdd x.neg y.neg⟩

/-- Multiplication on `SymTropZ` (signed tropical product). -/
def symTropMul (x y : SymTropZ) : SymTropZ :=
  ⟨tropAdd (tropMul x.pos y.pos) (tropMul x.neg y.neg),
   tropAdd (tropMul x.pos y.neg) (tropMul x.neg y.pos)⟩

/-- Zero element `(-∞, -∞)` of `SymTropZ`. -/
def symTropZero : SymTropZ := ⟨TropZ.negInf, TropZ.negInf⟩

/-- Multiplicative identity `(0, -∞)` of `SymTropZ`. -/
def symTropOne : SymTropZ := ⟨TropZ.fin 0, TropZ.negInf⟩

/-- Swap negation map `(a, b) ↦ (b, a)` on `SymTropZ`. -/
def symTropNeg (x : SymTropZ) : SymTropZ := ⟨x.neg, x.pos⟩

/-! ### Part 2: Modules with a negation map, Lie semialgebras, and matrix commutators -/

/-- A module with a negation map over a `NegSemiring R`. -/
structure NegModule (R : Type) [CommSemiring R] (N : NegSemiring R)
    (M : Type) [AddCommMonoid M] [Module R M] where
  negM : M → M
  negM_zero : negM 0 = 0
  negM_add : ∀ x y, negM (x + y) = negM x + negM y
  negM_smul : ∀ (r : R) (x : M), negM (r • x) = N.negMap r • x
  negM_negM : ∀ x, negM (negM x) = x

/-- Quasi-zero element `x° := x + negM x` in a `NegModule`. -/
def quasiZeroM {R : Type} [CommSemiring R] {N : NegSemiring R}
    {M : Type} [AddCommMonoid M] [Module R M] (NM : NegModule R N M) (x : M) : M :=
  x + NM.negM x

/-- Surpassing relation `x ≼M y` in a `NegModule`. -/
def surpassesM {R : Type} [CommSemiring R] {N : NegSemiring R}
    {M : Type} [AddCommMonoid M] [Module R M] (NM : NegModule R N M) (x y : M) : Prop :=
  ∃ z : M, y = x + quasiZeroM NM z

/-- Canonical `NegModule` on any classical module over a commutative ring. -/
def ringNegModule (K : Type) [CommRing K] (M : Type) [AddCommGroup M] [Module K M] :
    NegModule K (ringNegSemiring K) M where
  negM := fun x => -x
  negM_zero := neg_zero
  negM_add := neg_add
  negM_smul := fun r x => (neg_smul r x).symm
  negM_negM := neg_neg

/-- A Lie semialgebra bracket on a `NegModule` (Blachar, arXiv:1705.01075, Def. 5.1):
    bilinear, compatible with `negM`, surpassing alternating (`0 ≼ [x, x]`), and
    satisfying the surpassing Jacobi identity (`0 ≼ [x, [y, z]] + [y, [z, x]] + [z, [x, y]]`). -/
def IsLieSemialgebra {R : Type} [CommSemiring R] {N : NegSemiring R}
    {M : Type} [AddCommMonoid M] [Module R M] (NM : NegModule R N M)
    (br : M → M → M) : Prop :=
  (∀ x₁ x₂ y, br (x₁ + x₂) y = br x₁ y + br x₂ y) ∧
  (∀ x y₁ y₂, br x (y₁ + y₂) = br x y₁ + br x y₂) ∧
  (∀ (r : R) (x y : M), br (r • x) y = r • br x y) ∧
  (∀ (r : R) (x y : M), br x (r • y) = r • br x y) ∧
  (∀ x y, br (NM.negM x) y = NM.negM (br x y)) ∧
  (∀ x y, br x (NM.negM y) = NM.negM (br x y)) ∧
  (∀ x, surpassesM NM 0 (br x x)) ∧
  (∀ x y z, surpassesM NM 0 (br x (br y z) + br y (br z x) + br z (br x y)))

/-- Entrywise negation on `n × n` matrices over a `NegSemiring R`. -/
def matNeg {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  fun i j => N.negMap (A i j)

/-- The `NegModule` structure on `Matrix (Fin n) (Fin n) R`. -/
def matNegModule {R : Type} [CommSemiring R] (N : NegSemiring R) (n : ℕ) :
    NegModule R N (Matrix (Fin n) (Fin n) R) where
  negM := matNeg N
  negM_zero := by ext i j; exact N.negMap_zero
  negM_add := fun A B => by ext i j; exact N.negMap_add (A i j) (B i j)
  negM_smul := fun r A => by ext i j; exact N.negMap_mul_left r (A i j)
  negM_negM := fun A => by ext i j; exact N.negMap_negMap (A i j)

/-- The tropical / negation matrix commutator `[A, B] := A * B + negMat (B * A)`. -/
def matBracket {R : Type} [CommSemiring R] (N : NegSemiring R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  A * B + matNeg N (B * A)

/-! ### Part 3: Lifting / tropicalization morphisms and polynomial tropicalization -/

/-- A lifting (tropicalization) morphism `ν : K → R` from a commutative ring `K` to a
    `NegSemiring R`: preserves `0`, `1`, multiplication, and negation, and is
    surpassing-additive (`ν (x + y) ≼ ν x + ν y`). -/
def IsNegLift (K : Type) [CommRing K] {R : Type} [CommSemiring R] (N : NegSemiring R)
    (ν : K → R) : Prop :=
  ν 0 = 0 ∧
  ν 1 = 1 ∧
  (∀ x y, ν (x * y) = ν x * ν y) ∧
  (∀ x, ν (-x) = N.negMap (ν x)) ∧
  (∀ x y, surpasses N (ν (x + y)) (ν x + ν y))

/-- Entrywise lifting of an `n × n` matrix along `ν : K → R`. -/
def mapMat {K R : Type} {n : ℕ} (ν : K → R) (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) R :=
  fun i j => ν (A i j)

/-- Concrete signed-degree tropicalization lift `Polynomial ℤ → SymTropZ`:
    maps `0` to `(-∞, -∞)` and nonzero `f` to `(deg f, -∞)` if `lc(f) > 0`,
    or `(-∞, deg f)` if `lc(f) < 0`. -/
noncomputable def polyTropLift (f : Polynomial ℤ) : SymTropZ :=
  if f = 0 then symTropZero
  else if 0 < f.leadingCoeff then ⟨TropZ.fin (f.natDegree : ℤ), TropZ.negInf⟩
  else ⟨TropZ.negInf, TropZ.fin (f.natDegree : ℤ)⟩

/-! ### Main Theorem -/

/-- Main theorem for MathOverflow 322510:
1. Semirings with a negation map: algebraic laws of `negMap`, `surpasses`, and the quasi-zero
   ideal `R°`; classical ring specialization (`surpasses ↔ Eq`); and the symmetrized max-plus
   tropical semiring `SymTropZ` where `IsSurpassingZero x ↔ x.pos = x.neg` and `surpasses` is
   strictly coarser than equality.
2. Lie semialgebras: surpassing skew-symmetry; exact recovery of classical Lie algebras over
   rings; and the matrix Lie semialgebra `gl_n(R)` with `matBracket` over every `NegSemiring R`.
3. Lifting / tropicalization: the Lifting Principle transferring classical zero-sum identities
   to surpassing-zero identities; surpassing multiplicativity and commutator lifting for
   `mapMat ν`; and verification that `polyTropLift : Polynomial ℤ → SymTropZ` is a genuine,
   strictly surpassing lift. -/
theorem main :
    -- Part 1a: General NegSemiring laws
    (∀ (R : Type) [CommSemiring R] (N : NegSemiring R),
      (∀ a b, N.negMap (a * b) = a * N.negMap b) ∧
      (∀ a b, N.negMap a * N.negMap b = a * b) ∧
      (∀ a, surpasses N a a) ∧
      (∀ a b c, surpasses N a b → surpasses N b c → surpasses N a c) ∧
      (∀ a b c d, surpasses N a b → surpasses N c d → surpasses N (a + c) (b + d)) ∧
      (∀ r a b, surpasses N a b → surpasses N (r * a) (r * b)) ∧
      (∀ a b, surpasses N a b → surpasses N (N.negMap a) (N.negMap b)) ∧
      IsSurpassingZero N 0 ∧
      (∀ a b, IsSurpassingZero N a → IsSurpassingZero N b → IsSurpassingZero N (a + b)) ∧
      (∀ r a, IsSurpassingZero N a → IsSurpassingZero N (r * a))) ∧
    -- Part 1b: Classical ring specialization
    (∀ (K : Type) [CommRing K] (a b : K),
      (IsSurpassingZero (ringNegSemiring K) a ↔ a = 0) ∧
      (surpasses (ringNegSemiring K) a b ↔ a = b)) ∧
    -- Part 1c: Symmetrized tropical semiring SymTropZ
    (∃ (inst : CommSemiring SymTropZ) (N : @NegSemiring SymTropZ inst),
      inst.add = symTropAdd ∧ inst.mul = symTropMul ∧
      inst.zero = symTropZero ∧ inst.one = symTropOne ∧
      N.negMap = symTropNeg ∧
      (∀ x : SymTropZ, @IsSurpassingZero SymTropZ inst N x ↔ x.pos = x.neg) ∧
      (@surpasses SymTropZ inst N ⟨TropZ.fin 0, TropZ.negInf⟩ ⟨TropZ.fin 0, TropZ.fin 0⟩ ∧
        (⟨TropZ.fin 0, TropZ.negInf⟩ : SymTropZ) ≠ ⟨TropZ.fin 0, TropZ.fin 0⟩)) ∧
    -- Part 2a: Surpassing skew-symmetry of every Lie semialgebra
    (∀ (R : Type) [CommSemiring R] (N : NegSemiring R)
      (M : Type) [AddCommMonoid M] [Module R M] (NM : NegModule R N M)
      (br : M → M → M), IsLieSemialgebra NM br →
      ∀ x y, ∃ w, surpassesM NM (br x y + br y x) w ∧ surpassesM NM 0 w) ∧
    -- Part 2b: Classical Lie algebra specialization
    (∀ (K : Type) [CommRing K] (M : Type) [AddCommGroup M] [Module K M] (br : M → M → M),
      IsLieSemialgebra (ringNegModule K M) br ↔
        ((∀ x₁ x₂ y, br (x₁ + x₂) y = br x₁ y + br x₂ y) ∧
         (∀ x y₁ y₂, br x (y₁ + y₂) = br x y₁ + br x y₂) ∧
         (∀ (r : K) (x y : M), br (r • x) y = r • br x y) ∧
         (∀ (r : K) (x y : M), br x (r • y) = r • br x y) ∧
         (∀ x, br x x = 0) ∧
         (∀ x y z, br x (br y z) + br y (br z x) + br z (br x y) = 0))) ∧
    -- Part 2c: Matrix Lie semialgebra gl_n(R) over any NegSemiring R
    (∀ (R : Type) [CommSemiring R] (N : NegSemiring R) (n : ℕ),
      IsLieSemialgebra (matNegModule N n) (matBracket N) ∧
      ∀ A B : Matrix (Fin n) (Fin n) R,
        surpassesM (matNegModule N n) 0 (matBracket N A B + matBracket N B A)) ∧
    -- Part 3a: Lifting Principle (transfer of zero sums & matrix commutators)
    (∀ (K : Type) [CommRing K] (R : Type) [CommSemiring R] (N : NegSemiring R)
      (ν : K → R), IsNegLift K N ν →
      (∀ L : List K, surpasses N (ν L.sum) (L.map ν).sum) ∧
      (∀ L : List K, L.sum = 0 → IsSurpassingZero N (L.map ν).sum) ∧
      (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) K),
        surpassesM (matNegModule N n) (mapMat ν (A * B)) (mapMat ν A * mapMat ν B) ∧
        surpassesM (matNegModule N n) (mapMat ν (A * B - B * A))
          (matBracket N (mapMat ν A) (mapMat ν B)))) ∧
    -- Part 3b: Concrete polynomial tropicalization lift into SymTropZ
    (∀ (inst : CommSemiring SymTropZ) (N : @NegSemiring SymTropZ inst),
      inst.add = symTropAdd → inst.mul = symTropMul →
      inst.zero = symTropZero → inst.one = symTropOne →
      N.negMap = symTropNeg →
      @IsNegLift (Polynomial ℤ) _ SymTropZ inst N polyTropLift ∧
      polyTropLift (Polynomial.X + (-Polynomial.X)) = symTropZero ∧
      symTropAdd (polyTropLift Polynomial.X) (polyTropLift (-Polynomial.X)) ≠ symTropZero) := by
  sorry

end OMA.S_mo_322510
