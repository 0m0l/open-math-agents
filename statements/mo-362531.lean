import Mathlib

/-!
# Derivations of differential operators

Source: https://mathoverflow.net/questions/362531
Credit: @bufoproover

For a smooth affine `Spec A` over a ring `R`, can one describe the derivations
of its PD differential operator algebra, rather than its Grothendieck
differential operator algebra? The source mentions the relation with `Ω¹`
over `ℂ` as motivation and asks in particular for the description when
`R = ℤ/pⁿℤ` and `A = R[x]`.

Smoothness means that `A` is a smooth commutative `R`-algebra. The PD algebra
`D` is the crystalline algebra: the associative enveloping algebra of
functions and `R`-linear vector fields, with no restricted-power relations.
The derivations to be described are all `R`-linear derivations `D → D`, not
their quotient by inner derivations. In general the description gives exactly
which pairs of linear maps on functions and vector fields extend uniquely
to such a derivation, by imposing the linearized defining relations.

In the affine-line case, `p` is any prime, including `2`, and `n ≥ 1`.
Write `x` for the polynomial generator and `y` for the vector field `d/dx`,
so that `yx − xy = 1`. Use the normal-order basis `xⁱyʲ` for `i, j ≥ 0`.
For a derivation with values `f = δ(x)` and `g = δ(y)`, the two boundary
polynomials record the coefficients of `x⁰yʲ` in `f` and `xⁱy⁰` in `g`,
respectively. For each `i, j ≥ 0`, the interior component records the
coefficients of `xⁱ⁺¹yʲ` in `f` and `xⁱyʲ⁺¹` in `g`. It lies in the kernel
of `(a, b) ↦ (i+1)a + (j+1)b`, with the integer coefficients read in `R`.
The interior components form a direct sum, so only finitely many are
nonzero. The description is an `R`-linear equivalence: every such choice
of boundary polynomials and interior components gives exactly one derivation.
-/

namespace OMA.S_mo_362531

abbrev PDTensor (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :=
  TensorAlgebra R (A × Derivation R A A)

noncomputable def functionGen (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (a : A) : PDTensor R A :=
  TensorAlgebra.ι R (a, (0 : Derivation R A A))

noncomputable def fieldGen (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (s : Derivation R A A) : PDTensor R A :=
  TensorAlgebra.ι R ((0 : A), s)

def pdRel (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (u v : PDTensor R A) : Prop :=
  let ι := functionGen R A
  let τ := fieldGen R A
  (u = ι 1 ∧ v = 1) ∨
  (∃ a b : A, u = ι (a * b) ∧ v = ι a * ι b) ∨
  (∃ (a : A) (s : Derivation R A A), u = τ (a • s) ∧ v = ι a * τ s) ∨
  (∃ (s : Derivation R A A) (a : A),
    u = τ s * ι a - ι a * τ s ∧ v = ι (s a)) ∨
  (∃ s t : Derivation R A A,
    u = τ s * τ t - τ t * τ s ∧ v = τ ⁅s, t⁆)

abbrev PDAlgebra (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :=
  RingQuot (pdRel R A)

noncomputable def pdFunction (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (a : A) : PDAlgebra R A :=
  RingQuot.mkAlgHom R (pdRel R A) (functionGen R A a)

noncomputable def pdField (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (s : Derivation R A A) : PDAlgebra R A :=
  RingQuot.mkAlgHom R (pdRel R A) (fieldGen R A s)

def algebraDerivations (R D : Type*) [CommRing R] [Ring D] [Algebra R D] :
    Submodule R (D →ₗ[R] D) where
  carrier := {d | ∀ a b : D, d (a * b) = d a * b + a * d b}
  zero_mem' := by
    change ∀ a b : D, (0 : D) = 0 * b + a * 0
    simp
  add_mem' := by
    intro d e hd he a b
    change ∀ a b : D, d (a * b) = d a * b + a * d b at hd
    change ∀ a b : D, e (a * b) = e a * b + a * e b at he
    change d (a * b) + e (a * b) = (d a + e a) * b + a * (d b + e b)
    rw [hd a b, he a b, add_mul, mul_add]
    ac_rfl
  smul_mem' := by
    intro r d hd a b
    change ∀ a b : D, d (a * b) = d a * b + a * d b at hd
    change r • d (a * b) = (r • d a) * b + a * (r • d b)
    rw [hd a b, smul_add, smul_mul_assoc, mul_smul_comm]

def coefficientKernel (R : Type*) [CommRing R] (i j : ℕ) :
    Submodule R (R × R) :=
  LinearMap.ker ((i : R) • LinearMap.fst R R R + (j : R) • LinearMap.snd R R R)

theorem main :
    (∀ (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [Algebra.Smooth R A],
      let D := PDAlgebra R A
      let ι := pdFunction R A
      let τ := pdField R A
      let comm := fun (u v : D) => u * v - v * u
      ∀ (f : A →ₗ[R] D) (g : Derivation R A A →ₗ[R] D),
        (f 1 = 0 ∧
          (∀ a b : A, f (a * b) = f a * ι b + ι a * f b) ∧
          (∀ (a : A) (s : Derivation R A A),
            g (a • s) = f a * τ s + ι a * g s) ∧
          (∀ (s : Derivation R A A) (a : A),
            comm (g s) (ι a) + comm (τ s) (f a) = f (s a)) ∧
          (∀ s t : Derivation R A A,
            comm (g s) (τ t) + comm (τ s) (g t) = g ⁅s, t⁆)) ↔
        ∃! d : ↥(algebraDerivations R D),
          (∀ a : A, d.val (ι a) = f a) ∧
          (∀ s : Derivation R A A, d.val (τ s) = g s)) ∧
    (∀ (p n : ℕ), Nat.Prime p → 1 ≤ n →
      let R := ZMod (p ^ n)
      let D := PDAlgebra R (Polynomial R)
      let x : D := pdFunction R (Polynomial R) Polynomial.X
      let y : D := pdField R (Polynomial R) Polynomial.derivative'
      ∃ B : Module.Basis (ℕ × ℕ) R D,
        (∀ i j : ℕ, B (i, j) = x ^ i * y ^ j) ∧
        ∃ e : ↥(algebraDerivations R D) ≃ₗ[R]
            ((Polynomial R × Polynomial R) ×
              DirectSum (ℕ × ℕ) (fun k => ↥(coefficientKernel R (k.1 + 1) (k.2 + 1)))),
          ∀ d,
            let f := B.repr (d.val x)
            let g := B.repr (d.val y)
            (∀ j : ℕ, Polynomial.coeff (e d).1.1 j = f (0, j)) ∧
            (∀ i : ℕ, Polynomial.coeff (e d).1.2 i = g (i, 0)) ∧
            (∀ i j : ℕ, ((e d).2 (i, j)).val = (f (i + 1, j), g (i, j + 1)))) := by
  sorry

end OMA.S_mo_362531
