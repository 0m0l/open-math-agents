import Mathlib

/-!
# Equivariant L-infinity structure associated to a DGBV algebra

Source: https://mathoverflow.net/questions/319258

For a differential graded Batalin–Vilkovisky algebra over the complex numbers, use the
equivariant complex with coefficients indexed by `u⁻ʲ` for `j ≥ 0` and differential `d + uΔ`.
Here `u` has degree `2` and kills the constant term in the coefficient module.
Does this complex admit natural L-infinity operations of degree `4 − 3j` in arity `j`,
with unary operation the equivariant differential and with the binary operation represented
on homology by the constant term `(Δ x₀) · (Δ y₀)` as displayed in the question?

Naturality is expressed by compatibility with morphisms of DGBV algebras. The operations
use the skew-symmetric convention on the grading shifted down by two. Agreement on
homology is stated on homogeneous cycles, by equality modulo equivariant boundaries.
-/

namespace OMA.S_mo_319258

open scoped BigOperators

def sign (p : ℤ) : ℂ := if p % 2 = 0 then 1 else -1

section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def bvBracket (mul : V →ₗ[ℂ] V →ₗ[ℂ] V) (delta : V →ₗ[ℂ] V)
    (p : ℤ) (x y : V) : V :=
  sign p • (delta (mul x y) - mul (delta x) y - sign p • mul x (delta y))

/-- The grading is specified by its projections and finite decomposition. -/
structure DGBV (V : Type) [AddCommGroup V] [Module ℂ V] where
  grade : ℤ → V →ₗ[ℂ] V
  grade_self : ∀ p x, grade p (grade p x) = grade p x
  grade_other : ∀ p q, p ≠ q → ∀ x, grade p (grade q x) = 0
  grade_sum : ∀ x, ∃ s : Finset ℤ, ∑ p ∈ s, grade p x = x
  mul : V →ₗ[ℂ] V →ₗ[ℂ] V
  unit : V
  unit_deg : grade 0 unit = unit
  unit_left : ∀ x, mul unit x = x
  unit_right : ∀ x, mul x unit = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_deg : ∀ p q x y, grade p x = x → grade q y = y →
    grade (p + q) (mul x y) = mul x y
  graded_comm : ∀ p q x y, grade p x = x → grade q y = y →
    mul x y = sign (p * q) • mul y x
  d : V →ₗ[ℂ] V
  delta : V →ₗ[ℂ] V
  d_deg : ∀ p x, grade p x = x → grade (p + 1) (d x) = d x
  delta_deg : ∀ p x, grade p x = x → grade (p - 1) (delta x) = delta x
  d_sq : ∀ x, d (d x) = 0
  delta_sq : ∀ x, delta (delta x) = 0
  mixed : ∀ x, d (delta x) + delta (d x) = 0
  d_leibniz : ∀ p x y, grade p x = x →
    d (mul x y) = mul (d x) y + sign p • mul x (d y)
  bv_leibniz : ∀ p q x y z, grade p x = x → grade q y = y →
    bvBracket mul delta p x (mul y z) =
      mul (bvBracket mul delta p x y) z +
        sign ((p - 1) * q) • mul y (bvBracket mul delta p x z)

abbrev EquivComplex (V : Type) [AddCommGroup V] := ℕ →₀ V

noncomputable def equivDiff (A : DGBV V) : EquivComplex V →ₗ[ℂ] EquivComplex V :=
  Finsupp.mapRange.linearMap A.d +
    (Finsupp.mapRange.linearMap A.delta).comp
      (Finsupp.lcomapDomain Nat.succ Nat.succ_injective)

def Homogeneous (A : DGBV V) (p : ℤ) (x : EquivComplex V) : Prop :=
  ∀ k : ℕ, A.grade (p + 2 * (k : ℤ)) (x k) = x k

noncomputable def displayedBracket (A : DGBV V) (x y : EquivComplex V) : EquivComplex V :=
  Finsupp.single 0 (A.mul (A.delta (x 0)) (A.delta (y 0)))

/-- The antisymmetric Koszul sign of the permuted list of homogeneous inputs. -/
def koszul {n : ℕ} (p : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : ℂ :=
  ∏ a : Fin n, ∏ b : Fin n,
    if a < b ∧ σ b < σ a then sign (1 + p (σ a) * p (σ b)) else 1

def IsUnshuffle {n : ℕ} (k : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a < b → (b.val < k ∨ k ≤ a.val) → σ a < σ b

abbrev Operations (V : Type) [AddCommGroup V] [Module ℂ V] :=
  (n : ℕ) → MultilinearMap ℂ (fun _ : Fin (n + 1) => EquivComplex V) (EquivComplex V)

noncomputable def jacobiSum (l : Operations V) (n : ℕ) (p : Fin (n + 1) → ℤ)
    (x : Fin (n + 1) → EquivComplex V) : EquivComplex V := by
  classical
  exact ∑ i : Fin (n + 1), ∑ σ : Equiv.Perm (Fin (n + 1)),
    if IsUnshuffle (i.val + 1) σ then
      (sign (((i.val + 1) * (n - i.val) : ℕ) : ℤ) * koszul p σ) •
        l (n - i.val) (fun a =>
          if a.val = 0 then
            l i.val (fun b => x (σ ⟨b.val, by omega⟩))
          else x (σ ⟨a.val + i.val, by omega⟩))
    else 0

structure IsLift (A : DGBV V) (l : Operations V) : Prop where
  unary : ∀ x, l 0 (fun _ => x) = equivDiff A x
  degree : ∀ n (p : Fin (n + 1) → ℤ) (x : Fin (n + 1) → EquivComplex V),
    (∀ i, Homogeneous A (p i) (x i)) →
    Homogeneous A ((∑ i, p i) + 4 - 3 * ((n : ℤ) + 1)) (l n x)
  adjacent_skew : ∀ n (p : Fin (n + 1) → ℤ) (x : Fin (n + 1) → EquivComplex V),
    (∀ i, Homogeneous A (p i) (x i)) →
    ∀ a b : Fin (n + 1), a.val + 1 = b.val →
      l n (x ∘ Equiv.swap a b) = sign (1 + p a * p b) • l n x
  jacobi : ∀ n (p : Fin (n + 1) → ℤ) (x : Fin (n + 1) → EquivComplex V),
    (∀ i, Homogeneous A (p i) (x i)) → jacobiSum l n p x = 0
  agrees : ∀ p q x y, Homogeneous A p x → Homogeneous A q y →
    equivDiff A x = 0 → equivDiff A y = 0 →
    equivDiff A (displayedBracket A x y) = 0 ∧
      ∃ w, l 1 ![x, y] - displayedBracket A x y = equivDiff A w

variable {W : Type} [AddCommGroup W] [Module ℂ W]

def IsMorphism (A : DGBV V) (B : DGBV W) (f : V →ₗ[ℂ] W) : Prop :=
  (∀ p x, f (A.grade p x) = B.grade p (f x)) ∧
  f A.unit = B.unit ∧
  (∀ x y, f (A.mul x y) = B.mul (f x) (f y)) ∧
  (∀ x, f (A.d x) = B.d (f x)) ∧
  (∀ x, f (A.delta x) = B.delta (f x))

end

theorem main :
    ∃ l : (V : Type) → [AddCommGroup V] → [Module ℂ V] → DGBV V → Operations V,
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] (A : DGBV V), IsLift A (l V A)) ∧
      (∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (A : DGBV V) (B : DGBV W) (f : V →ₗ[ℂ] W), IsMorphism A B f →
          ∀ n (x : Fin (n + 1) → EquivComplex V),
            Finsupp.mapRange.linearMap f (l V A n x) =
              l W B n (fun i => Finsupp.mapRange.linearMap f (x i))) := by
  sorry

end OMA.S_mo_319258
