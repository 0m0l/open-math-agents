import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_338000

/-- Pure group operations on a carrier type. -/
structure GroupOps (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G

/-- Group axioms for `GroupOps`. -/
structure IsGroup {G : Type} (ops : GroupOps G) : Prop where
  mul_assoc : ∀ a b c : G, ops.mul (ops.mul a b) c = ops.mul a (ops.mul b c)
  one_mul : ∀ a : G, ops.mul ops.one a = a
  mul_one : ∀ a : G, ops.mul a ops.one = a
  inv_mul_cancel : ∀ a : G, ops.mul (ops.inv a) a = ops.one
  mul_inv_cancel : ∀ a : G, ops.mul a (ops.inv a) = ops.one

/-- Natural power in a group. -/
def gpow {G : Type} (ops : GroupOps G) (g : G) : Nat → G
  | 0 => ops.one
  | n + 1 => ops.mul g (gpow ops g n)

/-- Commutator `[a, b] = a b a⁻¹ b⁻¹`. -/
def comm {G : Type} (ops : GroupOps G) (a b : G) : G :=
  ops.mul (ops.mul (ops.mul a b) (ops.inv a)) (ops.inv b)

/-- A group is abelian if multiplication is commutative. -/
def IsAbelian {G : Type} (ops : GroupOps G) : Prop :=
  ∀ a b : G, ops.mul a b = ops.mul b a

/-- Pure operations for an ordered abelian group. -/
structure OrdAbOps (V : Type) where
  add : V → V → V
  zero : V
  neg : V → V
  le : V → V → Prop

/-- Subtraction in an ordered abelian group. -/
def osub {V : Type} (Vops : OrdAbOps V) (x y : V) : V :=
  Vops.add x (Vops.neg y)

/-- Natural scalar multiplication in an ordered abelian group. -/
def nsmul {V : Type} (Vops : OrdAbOps V) : Nat → V → V
  | 0, _ => Vops.zero
  | n + 1, x => Vops.add x (nsmul Vops n x)

/-- Boundedness `|x| ≤ d` expressed as `-d ≤ x ∧ x ≤ d`. -/
def absLe {V : Type} (Vops : OrdAbOps V) (x d : V) : Prop :=
  Vops.le (Vops.neg d) x ∧ Vops.le x d

/-- Axioms for an Archimedean linearly ordered abelian group (e.g., `ℝ`, `ℚ`, `ℤ`). -/
structure IsOrdAbGrp {V : Type} (Vops : OrdAbOps V) : Prop where
  add_assoc : ∀ a b c : V, Vops.add (Vops.add a b) c = Vops.add a (Vops.add b c)
  zero_add : ∀ a : V, Vops.add Vops.zero a = a
  add_zero : ∀ a : V, Vops.add a Vops.zero = a
  add_neg_cancel : ∀ a : V, Vops.add a (Vops.neg a) = Vops.zero
  add_comm : ∀ a b : V, Vops.add a b = Vops.add b a
  le_refl : ∀ a : V, Vops.le a a
  le_trans : ∀ a b c : V, Vops.le a b → Vops.le b c → Vops.le a c
  le_antisymm : ∀ a b : V, Vops.le a b → Vops.le b a → a = b
  le_total : ∀ a b : V, Vops.le a b ∨ Vops.le b a
  add_le_add_left : ∀ a b c : V, Vops.le a b → Vops.le (Vops.add c a) (Vops.add c b)
  archimedean : ∀ x y : V, Vops.le Vops.zero x → Vops.le Vops.zero y →
    (∀ n : Nat, Vops.le (nsmul Vops n x) y) → x = Vops.zero

/-- Inhomogeneous 2-cocycle condition for `f : G × G → V` (trivial `G`-action). -/
def IsTwoCocycle {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (f : G → G → V) : Prop :=
  ∀ g h k : G,
    Vops.add (f h k) (f g (Gops.mul h k)) =
    Vops.add (f (Gops.mul g h) k) (f g h)

/-- Coboundary `δφ(g, h) = φ(g) + φ(h) - φ(g h)`. -/
def coboundary {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (φ : G → V) (g h : G) : V :=
  osub Vops (Vops.add (φ g) (φ h)) (φ (Gops.mul g h))

/-- A 1-cochain `b : G → V` is uniformly bounded. -/
def IsBounded1 {G : Type} {V : Type} (Vops : OrdAbOps V) (b : G → V) : Prop :=
  ∃ B : V, Vops.le Vops.zero B ∧ ∀ g : G, absLe Vops (b g) B

/-- A 2-cochain `f : G × G → V` is uniformly bounded. -/
def IsBounded2 {G : Type} {V : Type} (Vops : OrdAbOps V) (f : G → G → V) : Prop :=
  ∃ B : V, Vops.le Vops.zero B ∧ ∀ g h : G, absLe Vops (f g h) B

/-- `f` is an ordinary 2-coboundary (trivial in `H^2(G, V)`). -/
def IsCoboundary {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (f : G → G → V) : Prop :=
  ∃ φ : G → V, ∀ g h : G, f g h = coboundary Gops Vops φ g h

/-- `f` is a bounded 2-coboundary (trivial in `H_b^2(G, V)`). -/
def IsBoundedCoboundary {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (f : G → G → V) : Prop :=
  ∃ b : G → V, IsBounded1 Vops b ∧ ∀ g h : G, f g h = coboundary Gops Vops b g h

/-- `f` represents a class in `ker(c : H_b^2(G, V) → H^2(G, V))`. -/
def InComparisonKernel {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (f : G → G → V) : Prop :=
  IsTwoCocycle Gops Vops f ∧ IsBounded2 Vops f ∧ IsCoboundary Gops Vops f

/-- The comparison homomorphism `c : H_b^2(G, V) → H^2(G, V)` has trivial kernel. -/
def ComparisonKernelTrivial {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V) :
    Prop :=
  ∀ f : G → G → V, InComparisonKernel Gops Vops f → IsBoundedCoboundary Gops Vops f

/-- Group homomorphism `G → V`. -/
def IsHom {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (h : G → V) : Prop :=
  ∀ g₁ g₂ : G, h (Gops.mul g₁ g₂) = Vops.add (h g₁) (h g₂)

/-- Quasimorphism `φ : G → V`: defect `|φ(g) + φ(h) - φ(gh)|` is uniformly bounded. -/
def IsQuasimorphism {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (φ : G → V) : Prop :=
  IsBounded2 Vops (coboundary Gops Vops φ)

/-- `φ` is a uniformly bounded perturbation of a group homomorphism. -/
def CloseToHom {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (φ : G → V) : Prop :=
  ∃ h : G → V, IsHom Gops Vops h ∧ IsBounded1 Vops (fun g => osub Vops (φ g) (h g))

/-- Homogeneous quasimorphism: quasimorphism satisfying `φ(g^n) = n φ(g)` and `φ(g⁻¹) = -φ(g)`. -/
def IsHomogeneousQM {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (φ : G → V) : Prop :=
  IsQuasimorphism Gops Vops φ ∧
  (∀ g : G, ∀ n : Nat, φ (gpow Gops g n) = nsmul Vops n (φ g)) ∧
  (∀ g : G, φ (Gops.inv g) = Vops.neg (φ g))

/-- Element `x` is a product of `k` commutators in `G`. -/
inductive IsProdOfCommutators {G : Type} (ops : GroupOps G) : Nat → G → Prop where
  | zero : IsProdOfCommutators ops 0 ops.one
  | succ {k : Nat} {x : G} (a b : G) :
      IsProdOfCommutators ops k x →
      IsProdOfCommutators ops (k + 1) (ops.mul (comm ops a b) x)

/-- Uniformly perfect group: every element is a product of at most `K` commutators. -/
def IsUniformlyPerfect {G : Type} (ops : GroupOps G) : Prop :=
  ∃ K : Nat, ∀ g : G, ∃ k : Nat, k ≤ K ∧ IsProdOfCommutators ops k g

/-- Bounded-exponent group (includes every finite group). -/
def HasBoundedExponent {G : Type} (ops : GroupOps G) : Prop :=
  ∃ N : Nat, N ≥ 1 ∧ ∀ g : G, gpow ops g N = ops.one

/-- Vanishing stable commutator length (`scl(g) = 0` for all `g ∈ G`):
    for every `g` and `M ≥ 1`, some power `g^n` (`n ≥ 1`) is a product of `k` commutators
    with `M * k < n`. -/
def HasVanishingScl {G : Type} (ops : GroupOps G) : Prop :=
  ∀ g : G, ∀ M : Nat, M ≥ 1 →
    ∃ n k : Nat, n ≥ 1 ∧ IsProdOfCommutators ops k (gpow ops g n) ∧ M * k < n

/-- Standard ordered abelian group operations on `Int`. -/
def intOrdAbOps : OrdAbOps Int where
  add := Int.add
  zero := 0
  neg := Int.neg
  le := Int.le

/-- Elements of the symmetric group `S_3` (`⟨r, s | r^3 = s^2 = 1, s r = r^2 s⟩`). -/
inductive S3Elem : Type where
  | e | r | r2 | s | sr | sr2
deriving DecidableEq

/-- Multiplication table for `S_3`. -/
def s3Mul : S3Elem → S3Elem → S3Elem
  | .e, y => y
  | x, .e => x
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r, .s => .sr2
  | .r, .sr => .s
  | .r, .sr2 => .sr
  | .r2, .r => .e
  | .r2, .r2 => .r
  | .r2, .s => .sr
  | .r2, .sr => .sr2
  | .r2, .sr2 => .s
  | .s, .r => .sr
  | .s, .r2 => .sr2
  | .s, .s => .e
  | .s, .sr => .r
  | .s, .sr2 => .r2
  | .sr, .r => .sr2
  | .sr, .r2 => .s
  | .sr, .s => .r2
  | .sr, .sr => .e
  | .sr, .sr2 => .r
  | .sr2, .r => .s
  | .sr2, .r2 => .sr
  | .sr2, .s => .r
  | .sr2, .sr => .r2
  | .sr2, .sr2 => .e

/-- Inverse in `S_3`. -/
def s3Inv : S3Elem → S3Elem
  | .e => .e
  | .r => .r2
  | .r2 => .r
  | .s => .s
  | .sr => .sr
  | .sr2 => .sr2

/-- Group operations for `S_3`. -/
def s3Ops : GroupOps S3Elem where
  mul := s3Mul
  one := .e
  inv := s3Inv

/-- Alphabet `{a, a⁻¹, b, b⁻¹}` for the free group `F_2`. -/
inductive F2Letter : Type where
  | a | aInv | b | bInv
deriving DecidableEq

/-- Formal inverse of a letter in `F_2`. -/
def f2LetterInv : F2Letter → F2Letter
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

/-- Prepend a letter to a word with immediate free cancellation. -/
def f2Cons (x : F2Letter) : List F2Letter → List F2Letter
  | [] => [x]
  | y :: rest => if y == f2LetterInv x then rest else x :: y :: rest

/-- Free reduction of a word in `{a, a⁻¹, b, b⁻¹}^*`. -/
def f2Reduce : List F2Letter → List F2Letter
  | [] => []
  | x :: rest => f2Cons x (f2Reduce rest)

/-- Formal inverse of a word: reverse and invert each letter. -/
def f2InvList (w : List F2Letter) : List F2Letter :=
  w.reverse.map f2LetterInv

/-- Boolean predicate checking that a word has no adjacent inverse pair. -/
def isReduced : List F2Letter → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (y ≠ f2LetterInv x) && isReduced (y :: rest)

/-- Carrier of the free group `F_2 = ⟨a, b⟩`: reduced words. -/
abbrev F2 := { w : List F2Letter // isReduced w = true }

/-- Canonical specification of the free-group operations on `F_2`. -/
def IsF2Ops (ops : GroupOps F2) : Prop :=
  (∀ u v : F2, (ops.mul u v).val = f2Reduce (u.val ++ v.val)) ∧
  ops.one.val = [] ∧
  (∀ u : F2, (ops.inv u).val = f2InvList u.val)

/-- Pair score for the Brooks counting quasimorphism `φ_{ab}` on `F_2`. -/
def brooksPairScore : F2Letter → F2Letter → Int
  | .a, .b => 1
  | .bInv, .aInv => -1
  | _, _ => 0

/-- Brooks counting quasimorphism `φ_{ab}(w) = #(ab in w) - #(b⁻¹a⁻¹ in w)`. -/
def brooksCount : List F2Letter → Int
  | [] => 0
  | [_] => 0
  | x :: y :: rest => brooksPairScore x y + brooksCount (y :: rest)

/-- Main theorem for MO 338000 (Groups for which quasimorphisms are close to homomorphisms):
    1. Exact cohomological characterization: for every group `G` and every Archimedean
       linearly ordered abelian group `V`, `ker(c : H_b^2(G, V) → H^2(G, V)) = 0` iff
       every quasimorphism `G → V` is a uniformly bounded perturbation of a homomorphism.
    2. Positive classes: every uniformly perfect group and every bounded-exponent group
       has trivial comparison kernel `ker(c) = 0`.
    3. Bavard-duality link and abelian homogeneity: every homogeneous quasimorphism is
       conjugacy-invariant; on an abelian group every homogeneous quasimorphism is a
       homomorphism; on any group with vanishing stable commutator length (`scl = 0`),
       every homogeneous quasimorphism is identically zero.
    4. Non-degenerate positive witness: `S_3` is a non-abelian group with bounded exponent
       and trivial comparison kernel `ker(c : H_b^2(S_3, ℤ) → H^2(S_3, ℤ)) = 0`.
    5. Non-elementary Gromov-hyperbolic negative contrast: the free group `F_2` is
       non-abelian, the Brooks counting map `φ_{ab}` is a quasimorphism not within
       uniformly bounded distance of any homomorphism, `ker(c : H_b^2(F_2, ℤ) → H^2(F_2, ℤ))`
       is nontrivial, and the multiples `[k · δφ_{ab}]` (`k ∈ ℤ`) represent pairwise
       distinct classes in `ker(c)`. -/
theorem main :
    (∀ {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V),
      IsGroup Gops → IsOrdAbGrp Vops →
        (ComparisonKernelTrivial Gops Vops ↔
          ∀ φ : G → V, IsQuasimorphism Gops Vops φ → CloseToHom Gops Vops φ)) ∧
    (∀ {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V),
      IsGroup Gops → IsOrdAbGrp Vops →
        (IsUniformlyPerfect Gops → ComparisonKernelTrivial Gops Vops) ∧
        (HasBoundedExponent Gops → ComparisonKernelTrivial Gops Vops)) ∧
    (∀ {G : Type} {V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V),
      IsGroup Gops → IsOrdAbGrp Vops →
        (∀ φ : G → V, IsHomogeneousQM Gops Vops φ →
          ∀ a b : G, φ (Gops.mul (Gops.mul a b) (Gops.inv a)) = φ b) ∧
        (IsAbelian Gops → ∀ φ : G → V, IsHomogeneousQM Gops Vops φ → IsHom Gops Vops φ) ∧
        (HasVanishingScl Gops → ∀ φ : G → V, IsHomogeneousQM Gops Vops φ →
          ∀ g : G, φ g = Vops.zero)) ∧
    (IsOrdAbGrp intOrdAbOps ∧ IsGroup s3Ops ∧ ¬ IsAbelian s3Ops ∧
      HasBoundedExponent s3Ops ∧ ComparisonKernelTrivial s3Ops intOrdAbOps) ∧
    (∃ ops : GroupOps F2,
      IsF2Ops ops ∧ IsGroup ops ∧ ¬ IsAbelian ops ∧
      IsQuasimorphism ops intOrdAbOps (fun w => brooksCount w.val) ∧
      ¬ CloseToHom ops intOrdAbOps (fun w => brooksCount w.val) ∧
      ¬ ComparisonKernelTrivial ops intOrdAbOps ∧
      (∀ k₁ k₂ : Int, k₁ ≠ k₂ →
        ¬ IsBoundedCoboundary ops intOrdAbOps
            (fun g h => (k₁ - k₂) * coboundary ops intOrdAbOps (fun w => brooksCount w.val) g h))) := by
  sorry

end OMA.S_mo_338000
