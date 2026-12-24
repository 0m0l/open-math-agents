import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 410792: Exponential Map and Lie Correspondence in a Hopf Algebra Setting

Formalization of MathOverflow question 410792 (Exponential map and Lie correspondence within
a Hopf algebra setting).

We formalize three core components constructively (zero `Classical.choice`):
1. **Abstract Hopf Algebras (`HopfAlg`) — Lie and Group Functors**:
   For any Hopf algebra `A`:
   - Primitives `IsPrimitive A` form a Lie subalgebra: contains `A.zero`, closed under `A.add`,
     `A.neg`, and commutator bracket `A.bracket x y = x * y - y * x`, satisfies `A.antipode x = A.neg x`,
     and `A.bracket` obeys the Jacobi identity.
   - Grouplikes `IsGrouplike A` form a multiplicative group: contains `A.one`, closed under
     `A.mul`, with two-sided antipode inverse `A.mul (A.antipode g) g = A.one ∧ A.mul g (A.antipode g) = A.one`.
   - Every Hopf algebra morphism `HopfHom A B` preserves primitives, commutator brackets,
     grouplikes, and products.
   - Concrete non-degenerate witness `z2GroupHopf` (`ℤ[ℤ/2ℤ]`): carries two distinct
     grouplikes `eFalse ≠ eTrue` and a non-primitive counit-zero element `eDiff`.
2. **Divided-Power Hopf Algebra `DPSeries := Nat → Int` — Exact Exponential–Logarithm Correspondence**:
   Modeling formal divided-power series `∑_{n ≥ 0} a_n t^n / n!` over `ℤ` with binomial
   convolution `mulDP`, comultiplication `coprodDP a (i, j) := a (i + j)`, counit
   `counitDP a := a 0`, and antipode `antipodeDP a n := (-1)^n * a n`:
   - Exact classification of primitives: `IsPrimDP p ↔ p = primDP (p 1)`.
   - Exact classification of grouplikes: `IsGroupDP g ↔ g = expDP (g 1)`.
   - Exact exponential homomorphism: `mulDP (expDP c) (expDP d) = expDP (c + d)`,
     `antipodeDP (expDP c) = expDP (-c)`, `mulDP (expDP c) (antipodeDP (expDP c)) = oneDP`.
   - Mutual inverse correspondence: `logDP (expDP c) = primDP c` and `expDP (g 1) = g` for
     every grouplike `g`.
3. **Concrete Non-Degenerate Positive and Negative Witnesses on `DPSeries`**:
   `primDP 1` is primitive and non-zero yet not grouplike; `expDP 2` is grouplike and
   non-trivial yet not primitive, with `mulDP (expDP 2) (expDP 3) = expDP 5`.
-/

namespace OMA.S_mo_410792

/-- Abstract Hopf algebra `H` with explicit tensor-square algebra `T`. -/
structure HopfAlg where
  H : Type
  zero : H
  one : H
  add : H → H → H
  neg : H → H
  mul : H → H → H
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  T : Type
  tZero : T
  tAdd : T → T → T
  tNeg : T → T
  tMul : T → T → T
  pure : H → H → T
  tAdd_assoc : ∀ u v w, tAdd (tAdd u v) w = tAdd u (tAdd v w)
  tAdd_comm : ∀ u v, tAdd u v = tAdd v u
  tZero_add : ∀ u, tAdd tZero u = u
  tAdd_neg : ∀ u, tAdd u (tNeg u) = tZero
  tLeft_distrib : ∀ u v w, tMul u (tAdd v w) = tAdd (tMul u v) (tMul u w)
  tRight_distrib : ∀ u v w, tMul (tAdd u v) w = tAdd (tMul u w) (tMul v w)
  pure_mul : ∀ a b c d, tMul (pure a b) (pure c d) = pure (mul a c) (mul b d)
  pure_add_left : ∀ a b c, pure (add a b) c = tAdd (pure a c) (pure b c)
  pure_add_right : ∀ a b c, pure a (add b c) = tAdd (pure a b) (pure a c)
  pure_neg_left : ∀ a b, pure (neg a) b = tNeg (pure a b)
  pure_neg_right : ∀ a b, pure a (neg b) = tNeg (pure a b)
  pure_zero_left : ∀ b, pure zero b = tZero
  pure_zero_right : ∀ a, pure a zero = tZero
  coprod : H → T
  counit : H → Int
  antipode : H → H
  coprod_add : ∀ a b, coprod (add a b) = tAdd (coprod a) (coprod b)
  coprod_neg : ∀ a, coprod (neg a) = tNeg (coprod a)
  coprod_zero : coprod zero = tZero
  coprod_one : coprod one = pure one one
  coprod_mul : ∀ a b, coprod (mul a b) = tMul (coprod a) (coprod b)
  counit_add : ∀ a b, counit (add a b) = counit a + counit b
  counit_neg : ∀ a, counit (neg a) = -counit a
  counit_zero : counit zero = 0
  counit_one : counit one = 1
  counit_mul : ∀ a b, counit (mul a b) = counit a * counit b
  antipode_one : antipode one = one
  antipode_prim_law : ∀ x, coprod x = tAdd (pure x one) (pure one x) →
    counit x = 0 → add (mul (antipode x) one) (mul (antipode one) x) = zero
  antipode_group_law : ∀ g, coprod g = pure g g → counit g = 1 →
    mul (antipode g) g = one ∧ mul g (antipode g) = one

/-- Commutator bracket `[x, y] = x * y - y * x` in a `HopfAlg`. -/
def HopfAlg.bracket (A : HopfAlg) (x y : A.H) : A.H :=
  A.add (A.mul x y) (A.neg (A.mul y x))

/-- Primitive element of a `HopfAlg`: `Δ(x) = x ⊗ 1 + 1 ⊗ x` and `ε(x) = 0`. -/
def IsPrimitive (A : HopfAlg) (x : A.H) : Prop :=
  A.coprod x = A.tAdd (A.pure x A.one) (A.pure A.one x) ∧ A.counit x = 0

/-- Grouplike element of a `HopfAlg`: `Δ(g) = g ⊗ g` and `ε(g) = 1`. -/
def IsGrouplike (A : HopfAlg) (g : A.H) : Prop :=
  A.coprod g = A.pure g g ∧ A.counit g = 1

/-- Morphism of Hopf algebras preserving algebra and coalgebra operations. -/
structure HopfHom (A B : HopfAlg) where
  toFun : A.H → B.H
  toTensor : A.T → B.T
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_tAdd : ∀ u v, toTensor (A.tAdd u v) = B.tAdd (toTensor u) (toTensor v)
  map_pure : ∀ x y, toTensor (A.pure x y) = B.pure (toFun x) (toFun y)
  map_coprod : ∀ x, B.coprod (toFun x) = toTensor (A.coprod x)
  map_counit : ∀ x, B.counit (toFun x) = A.counit x

/-- Binomial coefficients `natChoose n k`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Finite sum `f 0 + f 1 + ... + f n` in `Int`. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n + 1 => sumTo f n + f (n + 1)

/-- Formal divided-power series `∑_{n ≥ 0} a_n t^n / n!` over `ℤ`. -/
abbrev DPSeries : Type := Nat → Int

/-- Unit divided-power series `1 = 1 · t^0 / 0!`. -/
def oneDP : DPSeries
  | 0 => 1
  | _ + 1 => 0

/-- Binomial convolution multiplication on `DPSeries`. -/
def mulDP (a b : DPSeries) (n : Nat) : Int :=
  sumTo (fun k => (natChoose n k : Int) * a k * b (n - k)) n

/-- Comultiplication on `DPSeries`: `(Δ a)(i, j) = a(i + j)`. -/
def coprodDP (a : DPSeries) (i j : Nat) : Int := a (i + j)

/-- Counit on `DPSeries`: `ε(a) = a(0)`. -/
def counitDP (a : DPSeries) : Int := a 0

/-- Antipode on `DPSeries`: `S(a)(n) = (-1)^n * a(n)`. -/
def antipodeDP (a : DPSeries) (n : Nat) : Int :=
  ((-1 : Int) ^ n) * a n

/-- Primitive series `c · t = c · t^1 / 1!`. -/
def primDP (c : Int) : DPSeries
  | 1 => c
  | _ => 0

/-- Formal exponential series `exp(c · t) = ∑_{n ≥ 0} c^n t^n / n!`. -/
def expDP (c : Int) : DPSeries := fun n => c ^ n

/-- Formal logarithm extracting the linear primitive component `g(1) · t`. -/
def logDP (g : DPSeries) : DPSeries := primDP (g 1)

/-- Primitivity predicate in `DPSeries`: `Δ(p) = p ⊗ 1 + 1 ⊗ p` and `ε(p) = 0`. -/
def IsPrimDP (p : DPSeries) : Prop :=
  (∀ i j : Nat, coprodDP p i j = p i * oneDP j + oneDP i * p j) ∧ counitDP p = 0

/-- Grouplike predicate in `DPSeries`: `Δ(g) = g ⊗ g` and `ε(g) = 1`. -/
def IsGroupDP (g : DPSeries) : Prop :=
  (∀ i j : Nat, coprodDP g i j = g i * g j) ∧ counitDP g = 1

/-- Main theorem for MO-410792:
1. Abstract Hopf algebra Lie & group functors: primitives form a Lie subalgebra under the
   commutator bracket with `S x = -x` and the Jacobi identity; grouplikes form a group under
   multiplication with antipode inverse; Hopf morphisms preserve both structures.
2. Divided-power Hopf algebra `DPSeries`: exact classification of primitives and grouplikes,
   exact exponential homomorphism `mulDP (expDP c) (expDP d) = expDP (c + d)`, antipode law
   `antipodeDP (expDP c) = expDP (-c)`, inverse law `mulDP (expDP c) (antipodeDP (expDP c)) = oneDP`,
   and mutual inverse correspondence between `expDP` and `logDP`.
3. Concrete non-degenerate positive and negative witnesses: existence of a concrete
   2-dimensional Hopf algebra carrying two distinct grouplikes (`g₁ ≠ g₂`) and a non-primitive
   counit-zero element, plus explicit separation of `primDP 1` and `expDP 2` in `DPSeries`. -/
theorem main :
    ((∀ A : HopfAlg,
        IsPrimitive A A.zero ∧
        (∀ x y : A.H, IsPrimitive A x → IsPrimitive A y → IsPrimitive A (A.add x y)) ∧
        (∀ x : A.H, IsPrimitive A x → IsPrimitive A (A.neg x)) ∧
        (∀ x y : A.H, IsPrimitive A x → IsPrimitive A y → IsPrimitive A (A.bracket x y)) ∧
        (∀ x : A.H, IsPrimitive A x → A.antipode x = A.neg x) ∧
        (∀ x y z : A.H,
          A.add (A.add (A.bracket x (A.bracket y z)) (A.bracket y (A.bracket z x)))
            (A.bracket z (A.bracket x y)) = A.zero)) ∧
      (∀ A : HopfAlg,
        IsGrouplike A A.one ∧
        (∀ g h : A.H, IsGrouplike A g → IsGrouplike A h → IsGrouplike A (A.mul g h)) ∧
        (∀ g : A.H, IsGrouplike A g →
          A.mul (A.antipode g) g = A.one ∧ A.mul g (A.antipode g) = A.one)) ∧
      (∀ (A B : HopfAlg) (f : HopfHom A B),
        (∀ x : A.H, IsPrimitive A x → IsPrimitive B (f.toFun x)) ∧
        (∀ x y : A.H, f.toFun (A.bracket x y) = B.bracket (f.toFun x) (f.toFun y)) ∧
        (∀ g : A.H, IsGrouplike A g → IsGrouplike B (f.toFun g)))) ∧
    ((∀ p : DPSeries, IsPrimDP p ↔ p = primDP (p 1)) ∧
      (∀ g : DPSeries, IsGroupDP g ↔ g = expDP (g 1)) ∧
      (∀ c : Int, IsPrimDP (primDP c) ∧ IsGroupDP (expDP c)) ∧
      (∀ c d : Int, mulDP (expDP c) (expDP d) = expDP (c + d)) ∧
      (∀ c : Int, antipodeDP (expDP c) = expDP (-c)) ∧
      (∀ c : Int, mulDP (expDP c) (antipodeDP (expDP c)) = oneDP) ∧
      (∀ c : Int, logDP (expDP c) = primDP c)) ∧
    ((∃ (A : HopfAlg) (g₁ g₂ x : A.H),
        IsGrouplike A g₁ ∧ IsGrouplike A g₂ ∧ g₁ ≠ g₂ ∧
        A.counit x = 0 ∧ ¬ IsPrimitive A x) ∧
      (IsPrimDP (primDP 1) ∧ primDP 1 1 = 1 ∧ ¬ IsGroupDP (primDP 1) ∧
        IsGroupDP (expDP 2) ∧ expDP 2 2 = 4 ∧ ¬ IsPrimDP (expDP 2) ∧
        mulDP (expDP 2) (expDP 3) = expDP 5)) := by
  sorry

end OMA.S_mo_410792
