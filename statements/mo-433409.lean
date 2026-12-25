import Mathlib

/-!
# Linearization Dichotomy and Wild Cyclic Quotient Singularities `A^n / C_n`

Source: https://mathoverflow.net/questions/433409

This file formalizes the exact algebraic core behind the tame-vs-wild cyclic quotient
question in MathOverflow 433409, where `C_n` acts on `A^n` over a field `k` by cyclic
permutation of coordinates:
1. **Linearization dichotomy (`n ≥ 2`):** On the cyclic permutation representation
   `Fin n → k` with generator `T v i = v (i + 1)`, invariant diagonal line
   `D = { v | ∀ i, v i = v 0 }`, and trace-zero hyperplane `H = { v | ∑ i, v i = 0 }`:
   - If `(n : k) ≠ 0`, `D` admits a `T`-invariant complement (`H`), giving a
     `T`-equivariant direct sum decomposition `Fin n → k = D ⊕ H`.
   - If `(n : k) = 0`, then `D ≤ H` and `D` admits NO `T`-invariant complement in
     `Fin n → k` (exact obstruction to equivariant linearization).
2. **Smooth wild case (`n = 2`, `char k = 2`):** Over any commutative ring `R` (in
   particular any field of characteristic `2`), the `C_2`-invariant ring
   `R[X_0, X_1]^{C_2}` is isomorphic as an `R`-algebra to the polynomial ring
   `R[E_1, E_2]` via `E_1 ↦ X_0 + X_1`, `E_2 ↦ X_0 * X_1` (so `A^2 / C_2 ≅ A^2` is
   already smooth even when `2 = 0` in `k`).
3. **Wild hypersurface singularity (`n = 3`, `char k = 3`):**
   - Over any integral domain `R`, the `C_3`-invariant ring `R[X_0, X_1, X_2]^{C_3}`
     is isomorphic as an `R`-algebra to the hypersurface quotient
     `R[E_1, E_2, E_3, C] / (F)` where
     `F = C^2 - (E_1 * E_2 - 3 * E_3) * C + (E_1^3 * E_3 + E_2^3 - 6 * E_1 * E_2 * E_3 + 9 * E_3^2)`,
     sending `E_1, E_2, E_3` to the elementary symmetric polynomials and `C` to
     `X_0^2 * X_1 + X_1^2 * X_2 + X_2^2 * X_0`.
   - Over any field `k` of characteristic `3`, `F` simplifies to
     `C^2 - E_1 * E_2 * C + E_1^3 * E_3 + E_2^3`, and its Jacobian singular locus
     (common vanishing locus of `F` and all four formal partial derivatives `pderiv`)
     is precisely the affine line `{ (e_1, e_2, e_3, c) | e_1 = 0 ∧ e_2 = 0 ∧ c = 0 }`,
     the image of the diagonal `X_0 = X_1 = X_2` (in particular, `A^3 / C_3` is singular
     along a line).

Conventions:
- Uses `MvPolynomial (Fin n) R`, `MvPolynomial.rename`, `MvPolynomial.pderiv`,
  `Ideal.span`, `Submodule`, `Equiv.addRight`, and `AlgEquiv` from Mathlib.
- The `C_n`-invariant subalgebra is defined as the fixed subalgebra of the cyclic
  coordinate shift `i ↦ i + 1` in `Fin n`.

What is not stated:
- Resolution of singularities of `A^n / C_n` in general characteristic `p ∣ n` (whether
  exceptional divisors are projective spaces or whether equivariant blow-ups of `A^n`
  resolve the quotient) and the higher-dimensional geometry for `n ≥ 4` are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_433409

universe u

/-- Cyclic shift permutation `i ↦ i + 1` generating `C_n` on `Fin n`. -/
def cycShift (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) :=
  Equiv.addRight (1 : Fin n)

/-- The `C_n`-invariant subalgebra `R[X_0, ..., X_{n-1}]^{C_n}` of `MvPolynomial (Fin n) R`. -/
noncomputable def cycInvSubalg (R : Type u) [CommRing R] (n : ℕ) [NeZero n] :
    Subalgebra R (MvPolynomial (Fin n) R) where
  carrier := { f | MvPolynomial.rename (cycShift n) f = f }
  mul_mem' := fun {a b} ha hb => by
    change MvPolynomial.rename (cycShift n) (a * b) = a * b
    rw [map_mul, show MvPolynomial.rename (cycShift n) a = a from ha,
      show MvPolynomial.rename (cycShift n) b = b from hb]
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    change MvPolynomial.rename (cycShift n) (a + b) = a + b
    rw [map_add, show MvPolynomial.rename (cycShift n) a = a from ha,
      show MvPolynomial.rename (cycShift n) b = b from hb]
  zero_mem' := by simp
  algebraMap_mem' := fun r => by simp

/-- Cyclic shift linear operator `T(v)_i = v_{i+1}` on `Fin n → k`. -/
def cycLinOp (k : Type u) [Field k] (n : ℕ) [NeZero n] : (Fin n → k) →ₗ[k] (Fin n → k) where
  toFun v i := v (cycShift n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Invariant diagonal line `D = { v | ∀ i, v i = v 0 }`. -/
def diagLine (k : Type u) [Field k] (n : ℕ) [NeZero n] : Submodule k (Fin n → k) where
  carrier := { v | ∀ i : Fin n, v i = v 0 }
  add_mem' := fun ha hb i => by simp [ha i, hb i]
  zero_mem' := fun _ => rfl
  smul_mem' := fun c _ ha i => by simp [ha i]

/-- Trace-zero hyperplane `H = { v | ∑ i, v i = 0 }`. -/
def traceZero (k : Type u) [Field k] (n : ℕ) : Submodule k (Fin n → k) where
  carrier := { v | Finset.univ.sum v = 0 }
  add_mem' := fun {a b} ha hb => by
    change Finset.univ.sum (a + b) = 0
    simp [Finset.sum_add_distrib, show Finset.univ.sum a = 0 from ha,
      show Finset.univ.sum b = 0 from hb]
  zero_mem' := by simp
  smul_mem' := fun c v ha => by
    change Finset.univ.sum (c • v) = 0
    simp [← Finset.mul_sum, show Finset.univ.sum v = 0 from ha]

/-- Defining hypersurface polynomial for `R[X_0, X_1, X_2]^{C_3}` in variables
`E_1 = X 0`, `E_2 = X 1`, `E_3 = X 2`, `C = X 3`. -/
noncomputable def c3Rel (R : Type u) [CommRing R] : MvPolynomial (Fin 4) R :=
  MvPolynomial.X 3 ^ 2 -
    (MvPolynomial.X 0 * MvPolynomial.X 1 - 3 * MvPolynomial.X 2) * MvPolynomial.X 3 +
    (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 3 -
      6 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 + 9 * MvPolynomial.X 2 ^ 2)

/-- Evaluation map `R[E_1, E_2, E_3, C] →ₐ[R] R[X_0, X_1, X_2]` sending
`E_1, E_2, E_3` to the elementary symmetric polynomials and `C` to `X_0^2 X_1 + X_1^2 X_2 + X_2^2 X_0`. -/
noncomputable def c3Eval (R : Type u) [CommRing R] :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R :=
  MvPolynomial.aeval fun i : Fin 4 =>
    match i with
    | 0 => MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    | 1 => MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 2 * MvPolynomial.X 0
    | 2 => MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
    | 3 => MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
        MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0

/-- Linearization dichotomy for the `C_n` permutation representation, smoothness of
`R[X_0, X_1]^{C_2}` (including in char `2`), exact hypersurface presentation of
`R[X_0, X_1, X_2]^{C_3}` over any integral domain `R`, and exact singular line of
`A^3 / C_3` over any field of characteristic `3`. -/
theorem main : (∀ (k : Type u) [Field k] (n : ℕ) [NeZero n], 2 ≤ n → ((n : k) ≠ 0 → IsCompl (diagLine k n) (traceZero k n) ∧ ∀ v ∈ traceZero k n, cycLinOp k n v ∈ traceZero k n) ∧ ((n : k) = 0 → diagLine k n ≤ traceZero k n ∧ ¬ ∃ W : Submodule k (Fin n → k), IsCompl (diagLine k n) W ∧ ∀ v ∈ W, cycLinOp k n v ∈ W)) ∧ (∀ (R : Type u) [CommRing R], Nonempty (MvPolynomial (Fin 2) R ≃ₐ[R] cycInvSubalg R 2) ∧ ∀ e : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R, e (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 → e (MvPolynomial.X 1) = MvPolynomial.X 0 * MvPolynomial.X 1 → Function.Injective e ∧ (∀ f : MvPolynomial (Fin 2) R, f ∈ cycInvSubalg R 2 ↔ f ∈ e.range)) ∧ (∀ (R : Type u) [CommRing R] [IsDomain R], (∀ f ∈ (c3Eval R).range, f ∈ cycInvSubalg R 3) ∧ (∀ f : MvPolynomial (Fin 3) R, f ∈ cycInvSubalg R 3 ↔ f ∈ (c3Eval R).range) ∧ RingHom.ker (c3Eval R).toRingHom = Ideal.span {c3Rel R}) ∧ (∀ (k : Type u) [Field k] [CharP k 3], c3Rel k = MvPolynomial.X 3 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 3 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 + MvPolynomial.X 1 ^ 3 ∧ ∀ pt : Fin 4 → k, (MvPolynomial.eval pt (c3Rel k) = 0 ∧ ∀ i : Fin 4, MvPolynomial.eval pt (MvPolynomial.pderiv i (c3Rel k)) = 0) ↔ pt 0 = 0 ∧ pt 1 = 0 ∧ pt 3 = 0) := by sorry

end OMA.S_mo_433409
