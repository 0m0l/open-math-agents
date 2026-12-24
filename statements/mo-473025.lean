import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Defs

namespace OMA.S_mo_473025

/-!
# Ordinarity of deformations of 2-dimensional Galois representations (`mo-473025`)

Source: https://mathoverflow.net/questions/473025

MathOverflow question 473025 asks about the claim on page 11 of Cornell–Silverman–Stevens
(*Modular Forms and Fermat's Last Theorem*) concerning ordinary deformations
`ρ : G_ℚ → GL₂(A)` over a complete Noetherian local coefficient ring `(A, 𝔪, k)` of a residually
ordinary representation `ρ₀ : G_ℚ → GL₂(k)` (`ρ₀|_{I_p} ~ [[χ_p, *], [0, 1]]`).

We formalize from first principles over an arbitrary local commutative ring `A`:
1. **Exact characterization of ordinarity**: A representation `ρ : I → GL₂(A)` is ordinary with
   character `χ : I → Aˣ` (conjugate in `GL₂(A)` to `[[χ, *], [0, 1]]`) if and only if there
   exists a unimodular vector `v ∈ A²` (`IsUnit v.1 ∨ IsUnit v.2`) such that `ρ(g) v = χ(g) v`
   and `det(ρ(g)) = χ(g)` for all `g ∈ I`.
2. **Uniqueness of the ordinary invariant line**: If `ρ` is ordinary with character `χ` and
   `χ(g₀) - 1 ∈ Aˣ` for some `g₀ ∈ I` (e.g. the cyclotomic character `χ_p` for `p ≥ 3`), then the
   `χ`-eigenspace is uniquely generated over `A` by the first column of any witnessing `P ∈ GL₂(A)`.
3. **Automatic diagonalization of ordinary lifts of a single inertia element**: If `M ∈ GL₂(A)`
   has `det M = χ₀`, `tr M = χ₀ + 1`, `M.a - 1 ∈ Aˣ`, `χ₀ - M.d ∈ Aˣ`, and `M.c ∈ 𝔪` (i.e.
   `¬ IsUnit M.c`), then `M` is conjugate in `GL₂(A)` to `diag(χ₀, 1)`.
4. **Necessity of the ordinary deformation condition (counterexample over `k[ε]/(ε²)`)**: Over
   the dual numbers `k[ε]/(ε²)` of any nontrivial commutative ring `k`, there is a representation
   `ρ : ℤ → GL₂(k[ε]/(ε²))` with `det ρ = 1` lifting the trivial (ordinary) representation
   `ρ₀ : ℤ → GL₂(k)` modulo `ε` that is *not* ordinary—showing why ordinarity of type `D`
   deformations must be part of the defining local condition rather than automatic from `ρ₀`.
-/

/-- A `2 × 2` matrix over a commutative ring `A`. -/
structure Mat2 (A : Type) where
  a : A
  b : A
  c : A
  d : A

/-- Determinant of a `2 × 2` matrix. -/
def Mat2.det {A : Type} [CommRing A] (M : Mat2 A) : A :=
  M.a * M.d - M.b * M.c

/-- Trace of a `2 × 2` matrix. -/
def Mat2.trace {A : Type} [Add A] (M : Mat2 A) : A :=
  M.a + M.d

/-- Multiplication of `2 × 2` matrices. -/
def Mat2.mul {A : Type} [CommRing A] (M N : Mat2 A) : Mat2 A :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Identity `2 × 2` matrix. -/
def Mat2.one {A : Type} [CommRing A] : Mat2 A :=
  ⟨1, 0, 0, 1⟩

/-- Action of a `2 × 2` matrix on column vectors `A × A`. -/
def Mat2.mulVec {A : Type} [CommRing A] (M : Mat2 A) (v : A × A) : A × A :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/-- An element of `GL₂(A)`: a `2 × 2` matrix over `A` with unit determinant. -/
structure GL2 (A : Type) [CommRing A] where
  mat : Mat2 A
  detUnit : Aˣ
  det_eq : mat.det = detUnit.1

/-- Explicit inverse of an element of `GL₂(A)`. -/
def GL2.inv {A : Type} [CommRing A] (P : GL2 A) : GL2 A where
  mat := ⟨P.detUnit.inv * P.mat.d, -(P.detUnit.inv * P.mat.b),
          -(P.detUnit.inv * P.mat.c), P.detUnit.inv * P.mat.a⟩
  detUnit := P.detUnit⁻¹
  det_eq := by
    unfold Mat2.det
    have hdet : P.mat.a * P.mat.d - P.mat.b * P.mat.c = P.detUnit.1 := P.det_eq
    have hinv : P.detUnit.inv * P.detUnit.1 = 1 := P.detUnit.inv_val
    calc
      P.detUnit.inv * P.mat.d * (P.detUnit.inv * P.mat.a) -
          -(P.detUnit.inv * P.mat.b) * -(P.detUnit.inv * P.mat.c)
          = P.detUnit.inv * (P.detUnit.inv * (P.mat.a * P.mat.d - P.mat.b * P.mat.c)) := by
            rw [neg_mul_neg]
            have h1 : P.detUnit.inv * P.mat.d * (P.detUnit.inv * P.mat.a) =
                P.detUnit.inv * (P.detUnit.inv * (P.mat.a * P.mat.d)) := by
              rw [mul_assoc, mul_left_comm P.mat.d, mul_comm P.mat.d P.mat.a]
            have h2 : P.detUnit.inv * P.mat.b * (P.detUnit.inv * P.mat.c) =
                P.detUnit.inv * (P.detUnit.inv * (P.mat.b * P.mat.c)) := by
              rw [mul_assoc, mul_left_comm P.mat.b]
            rw [h1, h2, ← mul_sub, ← mul_sub]
      _ = P.detUnit.inv * (P.detUnit.inv * P.detUnit.1) := by rw [hdet]
      _ = P.detUnit.inv := by rw [hinv, mul_one]

/-- A commutative ring `A` is local if `1 ≠ 0` and whenever `x + y` is a unit, either `x` or `y`
is a unit. -/
def IsLocalCommRing (A : Type) [CommRing A] : Prop :=
  (1 : A) ≠ 0 ∧ ∀ x y : A, IsUnit (x + y) → IsUnit x ∨ IsUnit y

/-- A `2`-dimensional representation `ρ : I → GL₂(A)` of a group `I`. -/
structure Rep2 (I : Type) [Group I] (A : Type) [CommRing A] where
  toFun : I → GL2 A
  map_one : (toFun 1).mat = Mat2.one
  map_mul : ∀ g h : I, (toFun (g * h)).mat = (toFun g).mat.mul (toFun h).mat

/-- A representation `ρ : I → GL₂(A)` is *ordinary* with character `χ : I → Aˣ` if there exists
a change-of-basis matrix `P ∈ GL₂(A)` conjugating `ρ(g)` into `[[χ(g), *], [0, 1]]` for all `g`. -/
def IsOrdinary {I : Type} [Group I] {A : Type} [CommRing A]
    (ρ : Rep2 I A) (χ : I → Aˣ) : Prop :=
  ∃ P : GL2 A, ∀ g : I,
    let M := (P.inv.mat.mul (ρ.toFun g).mat).mul P.mat
    M.a = (χ g).1 ∧ M.c = 0 ∧ M.d = 1

/-- A vector `v ∈ A²` is unimodular over a local ring `A` if at least one coordinate is a unit. -/
def IsUnimodular {A : Type} [CommRing A] (v : A × A) : Prop :=
  IsUnit v.1 ∨ IsUnit v.2

/-- The ring of dual numbers `k[ε]/(ε²)` over a commutative ring `k`. -/
structure DualNum (k : Type) where
  re : k
  eps : k

instance {k : Type} [Zero k] : Zero (DualNum k) :=
  ⟨⟨0, 0⟩⟩

instance {k : Type} [Zero k] [One k] : One (DualNum k) :=
  ⟨⟨1, 0⟩⟩

instance {k : Type} [Add k] : Add (DualNum k) :=
  ⟨fun x y => ⟨x.re + y.re, x.eps + y.eps⟩⟩

instance {k : Type} [Neg k] : Neg (DualNum k) :=
  ⟨fun x => ⟨-x.re, -x.eps⟩⟩

instance {k : Type} [Add k] [Mul k] : Mul (DualNum k) :=
  ⟨fun x y => ⟨x.re * y.re, x.re * y.eps + x.eps * y.re⟩⟩

instance {k : Type} [CommRing k] : CommRing (DualNum k) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := congrArg₂ DualNum.mk (add_assoc x.re y.re z.re) (add_assoc x.eps y.eps z.eps)
  zero_add x := congrArg₂ DualNum.mk (zero_add x.re) (zero_add x.eps)
  add_zero x := congrArg₂ DualNum.mk (add_zero x.re) (add_zero x.eps)
  neg_add_cancel x := congrArg₂ DualNum.mk (neg_add_cancel x.re) (neg_add_cancel x.eps)
  add_comm x y := congrArg₂ DualNum.mk (add_comm x.re y.re) (add_comm x.eps y.eps)
  mul_assoc x y z := congrArg₂ DualNum.mk (mul_assoc x.re y.re z.re) (by
    change (x.re * y.re) * z.eps + (x.re * y.eps + x.eps * y.re) * z.re =
      x.re * (y.re * z.eps + y.eps * z.re) + x.eps * (y.re * z.re)
    rw [mul_add, add_mul, mul_assoc, mul_assoc, mul_assoc, add_assoc])
  one_mul x := congrArg₂ DualNum.mk (one_mul x.re) (by
    change 1 * x.eps + 0 * x.re = x.eps
    rw [one_mul, zero_mul, add_zero])
  mul_one x := congrArg₂ DualNum.mk (mul_one x.re) (by
    change x.re * 0 + x.eps * 1 = x.eps
    rw [mul_zero, mul_one, zero_add])
  left_distrib x y z := congrArg₂ DualNum.mk (left_distrib x.re y.re z.re) (by
    change x.re * (y.eps + z.eps) + x.eps * (y.re + z.re) =
      (x.re * y.eps + x.eps * y.re) + (x.re * z.eps + x.eps * z.re)
    rw [left_distrib, left_distrib, add_assoc, add_assoc, add_left_comm (x.re * z.eps)])
  right_distrib x y z := congrArg₂ DualNum.mk (right_distrib x.re y.re z.re) (by
    change (x.re + y.re) * z.eps + (x.eps + y.eps) * z.re =
      (x.re * z.eps + x.eps * z.re) + (y.re * z.eps + y.eps * z.re)
    rw [right_distrib, right_distrib, add_assoc, add_assoc, add_left_comm (y.re * z.eps)])
  zero_mul x := congrArg₂ DualNum.mk (zero_mul x.re) (by
    change 0 * x.eps + 0 * x.re = 0
    rw [zero_mul, zero_mul, add_zero])
  mul_zero x := congrArg₂ DualNum.mk (mul_zero x.re) (by
    change x.re * 0 + x.eps * 0 = 0
    rw [mul_zero, mul_zero, add_zero])
  mul_comm x y := congrArg₂ DualNum.mk (mul_comm x.re y.re) (by
    rw [mul_comm x.re y.eps, mul_comm x.eps y.re, add_comm])

/-- Multiplicative copy of `ℤ` as a group (for cyclic inertia representations). -/
structure ZGroup where
  val : ℤ

instance : Group ZGroup where
  one := ⟨0⟩
  mul x y := ⟨x.val + y.val⟩
  inv x := ⟨-x.val⟩
  mul_assoc x y z := congrArg ZGroup.mk (Int.add_assoc x.val y.val z.val)
  one_mul x := congrArg ZGroup.mk (Int.zero_add x.val)
  mul_one x := congrArg ZGroup.mk (Int.add_zero x.val)
  inv_mul_cancel x := congrArg ZGroup.mk (Int.add_left_neg x.val)

/-- Reduction of a `2 × 2` matrix over `k[ε]/(ε²)` modulo `(ε)`. -/
def matRed {k : Type} (M : Mat2 (DualNum k)) : Mat2 k :=
  ⟨M.a.re, M.b.re, M.c.re, M.d.re⟩

/-- Main theorem for `mo-473025`:
1. Over any local commutative ring `A`, `ρ : I → GL₂(A)` is ordinary with character `χ` iff
   there exists a unimodular `v ∈ A²` with `ρ(g) v = χ(g) v` and `det(ρ(g)) = χ(g)` for all `g`.
2. If `P ∈ GL₂(A)` puts `ρ` in ordinary form and `χ(g₀) - 1 ∈ Aˣ` for some `g₀ ∈ I`, then every
   `χ`-eigenvector `w ∈ A²` is an `A`-multiple of the first column `(P.mat.a, P.mat.c)` of `P`.
3. Over any local commutative ring `A`, any `M ∈ GL₂(A)` with `det M = χ₀`, `tr M = χ₀ + 1`,
   `M.a - 1 ∈ Aˣ`, `χ₀ - M.d ∈ Aˣ`, and `¬ IsUnit M.c` is conjugate in `GL₂(A)` to `diag(χ₀, 1)`.
4. Over `k[ε]/(ε²)` for any nontrivial commutative ring `k`, there exists a representation
   `ρ : ZGroup → GL₂(k[ε]/(ε²))` with `det ρ(g) = 1` lifting the trivial representation modulo
   `(ε)` that is *not* ordinary with character `χ = 1`. -/
theorem main :
    (∀ (I : Type) [Group I] (A : Type) [CommRing A], IsLocalCommRing A →
      ∀ (ρ : Rep2 I A) (χ : I → Aˣ),
        IsOrdinary ρ χ ↔
          (∃ v : A × A, IsUnimodular v ∧
            ∀ g : I, (ρ.toFun g).mat.mulVec v = ((χ g).1 * v.1, (χ g).1 * v.2) ∧
              (ρ.toFun g).mat.det = (χ g).1)) ∧
    (∀ (I : Type) [Group I] (A : Type) [CommRing A]
      (ρ : Rep2 I A) (χ : I → Aˣ) (P : GL2 A),
      (∀ g : I,
        let M := (P.inv.mat.mul (ρ.toFun g).mat).mul P.mat
        M.a = (χ g).1 ∧ M.c = 0 ∧ M.d = 1) →
      (∃ g₀ : I, IsUnit ((χ g₀).1 - 1)) →
      ∀ w : A × A,
        (∀ g : I, (ρ.toFun g).mat.mulVec w = ((χ g).1 * w.1, (χ g).1 * w.2)) →
        ∃ t : A, w = (t * P.mat.a, t * P.mat.c)) ∧
    (∀ (A : Type) [CommRing A], IsLocalCommRing A →
      ∀ (M : GL2 A) (χ₀ : Aˣ),
        M.mat.det = χ₀.1 →
        M.mat.trace = χ₀.1 + 1 →
        IsUnit (M.mat.a - 1) →
        IsUnit (χ₀.1 - M.mat.d) →
        ¬ IsUnit M.mat.c →
        ∃ P : GL2 A, (P.inv.mat.mul M.mat).mul P.mat = ⟨χ₀.1, 0, 0, 1⟩) ∧
    (∀ (k : Type) [CommRing k], (1 : k) ≠ 0 →
      ∃ ρ : Rep2 ZGroup (DualNum k),
        (∀ g : ZGroup, matRed (ρ.toFun g).mat = Mat2.one) ∧
        (∀ g : ZGroup, (ρ.toFun g).mat.det = 1) ∧
        ¬ IsOrdinary ρ (fun _ => 1)) := by
  sorry

end OMA.S_mo_473025
