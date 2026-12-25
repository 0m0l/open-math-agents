import Mathlib

/-!
# Free algebras of adjoint invariants: Chevalley's theorem for `SL_n` and `GL_n` on `M_n` and `sl_n`

Source: https://mathoverflow.net/q/295384
- Question body: over an algebraically closed field of characteristic zero, which
  connected semisimple algebraic groups admit representations with a free algebra
  of invariants?
- Comment (Jim Humphreys): every semisimple algebraic group admits at least one
  representation whose algebra of invariants is free, namely the adjoint representation
  (by Chevalley's theorem, `k[g]^G ≃ k[h]^W` is a polynomial algebra).

Formalization conventions:
- Over any algebraically closed field `k` with `CharZero k` and any `n : ℕ`:
  - `adjInv k n` is the subalgebra of `MvPolynomial (Fin n × Fin n) k` consisting of
    polynomial functions on `M_n(k)` invariant under conjugation by `SL_n(k)`.
  - `glAdjInv k n` is the subalgebra of polynomials invariant under conjugation by `GL_n(k)`.
  - `charPolyGen k n r` (`r : Fin n`) is `(-1)^(r+1)` times the coefficient of
    `X^(n - 1 - r)` in the characteristic polynomial of the generic `n × n` matrix
    (so on `diagonal d` it evaluates to the elementary symmetric polynomial `e_{r+1}(d)`).
  - For `n ≥ 1`, we prove:
    1. `adjInv k n = glAdjInv k n` (since `k` is algebraically closed, every `g ∈ GL_n(k)`
       is a scalar multiple of an element of `SL_n(k)`),
    2. there is a `k`-algebra isomorphism `MvPolynomial (Fin n) k ≃ₐ[k] adjInv k n`
       sending `X r` to `charPolyGen k n r` (so `k[M_n]^{SL_n} = k[M_n]^{GL_n}` is a free
       polynomial algebra in `n` variables).
  - For `n ≥ 2`, `slQuot k n := MvPolynomial (Fin n × Fin n) k ⧸ Ideal.span {∑ i, X (i, i)}`
    is the coordinate ring `k[sl_n]` of traceless `n × n` matrices, and `slAdjInv k n` is
    its `SL_n(k)`-invariant subalgebra. We prove there is a `k`-algebra isomorphism
    `MvPolynomial (Fin (n - 1)) k ≃ₐ[k] slAdjInv k n` sending `X j` to the class of
    `charPolyGen k n ⟨j + 1, _⟩` (`e_2, ..., e_n`), so `k[sl_n]^{SL_n}` is a free
    polynomial algebra in `n - 1` variables.
- Honestly NOT formalized here: Chevalley's theorem for general semisimple groups
  beyond type `A` (`SL_n`), or the classification of all representations `(G, V)` with
  free invariant ring (still open in the post).

Credit: @yhay81
-/

namespace OMA.S_mo_295384

/-- Conjugation action on polynomial functions on `M_n(k)`. -/
noncomputable def conjEval {k : Type} [Field k] {n : ℕ}
    (g : Matrix (Fin n) (Fin n) k) (A : Matrix (Fin n) (Fin n) k) : Fin n × Fin n → k :=
  fun p => (g * A * g⁻¹) p.1 p.2

/-- Polynomial functions on `M_n(k)` invariant under conjugation by `SL_n(k)`. -/
noncomputable def adjInv (k : Type) [Field k] (n : ℕ) :
    Subalgebra k (MvPolynomial (Fin n × Fin n) k) where
  carrier := {P | ∀ (g : Matrix.SpecialLinearGroup (Fin n) k) (A : Matrix (Fin n) (Fin n) k),
    MvPolynomial.eval (conjEval g.val A) P = MvPolynomial.eval (fun p => A p.1 p.2) P}
  mul_mem' := by intro x y hx hy g A; simp only [map_mul, hx g A, hy g A]
  one_mem' := by intro g A; simp
  add_mem' := by intro x y hx hy g A; simp only [map_add, hx g A, hy g A]
  zero_mem' := by intro g A; simp
  algebraMap_mem' := by intro r g A; simp

/-- Polynomial functions on `M_n(k)` invariant under conjugation by `GL_n(k)`. -/
noncomputable def glAdjInv (k : Type) [Field k] (n : ℕ) :
    Subalgebra k (MvPolynomial (Fin n × Fin n) k) where
  carrier := {P | ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (A : Matrix (Fin n) (Fin n) k),
    MvPolynomial.eval (conjEval g.val A) P = MvPolynomial.eval (fun p => A p.1 p.2) P}
  mul_mem' := by intro x y hx hy g A; simp only [map_mul, hx g A, hy g A]
  one_mem' := by intro g A; simp
  add_mem' := by intro x y hx hy g A; simp only [map_add, hx g A, hy g A]
  zero_mem' := by intro g A; simp
  algebraMap_mem' := by intro r g A; simp

/-- Generic `n × n` matrix with entries `X (i, j) ∈ MvPolynomial (Fin n × Fin n) k`. -/
noncomputable def genMat (k : Type) [Field k] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k) :=
  Matrix.of fun i j => MvPolynomial.X (i, j)

/-- The `(r+1)`-th elementary symmetric function of the eigenvalues of the generic matrix:
`(-1)^(r+1)` times the coefficient of `X^(n - 1 - r)` in `charpoly (genMat k n)`. -/
noncomputable def charPolyGen (k : Type) [Field k] (n : ℕ) (r : Fin n) :
    MvPolynomial (Fin n × Fin n) k :=
  (-1 : MvPolynomial (Fin n × Fin n) k) ^ (r.val + 1) *
    (genMat k n).charpoly.coeff (n - 1 - r.val)

/-- Generic trace polynomial `∑ i, X (i, i)`. -/
noncomputable def trPoly (k : Type) [Field k] (n : ℕ) :
    MvPolynomial (Fin n × Fin n) k :=
  ∑ i : Fin n, MvPolynomial.X (i, i)

/-- Coordinate ring `k[sl_n] = k[M_n] / (tr)` of traceless `n × n` matrices. -/
abbrev slQuot (k : Type) [Field k] (n : ℕ) :=
  MvPolynomial (Fin n × Fin n) k ⧸ Ideal.span {trPoly k n}

/-- Conjugation action of `SL_n(k)` on `k[M_n]`. -/
noncomputable def conjAlgHom {k : Type} [Field k] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) k) :
    MvPolynomial (Fin n × Fin n) k →ₐ[k] MvPolynomial (Fin n × Fin n) k :=
  MvPolynomial.aeval fun p : Fin n × Fin n =>
    ((Matrix.of (fun i j => MvPolynomial.C (g.val i j)) * genMat k n *
      Matrix.of (fun i j => MvPolynomial.C (g.val⁻¹ i j))) :
        Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k)) p.1 p.2

/-- Induced conjugation action of `SL_n(k)` on `k[sl_n]`. -/
noncomputable def conjQuotHom {k : Type} [Field k] {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) k) :
    slQuot k n →ₐ[k] slQuot k n :=
  Ideal.Quotient.liftₐ (Ideal.span {trPoly k n})
    ((Ideal.Quotient.mkₐ k (Ideal.span {trPoly k n})).comp (conjAlgHom g))
    (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      change Ideal.Quotient.mk (Ideal.span {trPoly k n}) (conjAlgHom g (trPoly k n * c)) = 0
      rw [map_mul]
      have htr : conjAlgHom g (trPoly k n) = trPoly k n := by
        unfold conjAlgHom trPoly
        simp only [map_sum, MvPolynomial.aeval_X]
        change Matrix.trace (Matrix.of (fun i j => MvPolynomial.C (g.val i j)) * genMat k n *
          Matrix.of (fun i j => MvPolynomial.C (g.val⁻¹ i j))) = Matrix.trace (genMat k n)
        have hinv : Matrix.of (fun i j => MvPolynomial.C (g.val⁻¹ i j)) *
            Matrix.of (fun i j => MvPolynomial.C (g.val i j)) =
            (1 : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k)) := by
          have hg1 : g.val⁻¹ * g.val = 1 := Matrix.nonsing_inv_mul g.val (by rw [g.prop]; exact isUnit_one)
          apply Matrix.ext; intro i j
          have hij := congrFun (congrFun hg1 i) j
          simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at hij ⊢
          have hc := congrArg (MvPolynomial.C (R := k) (σ := Fin n × Fin n)) hij
          simp only [map_sum, map_mul, apply_ite (MvPolynomial.C (R := k) (σ := Fin n × Fin n)), map_one, map_zero] at hc
          exact hc
        rw [Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
      rw [htr, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))

/-- Subalgebra of `SL_n(k)`-invariant elements of `k[sl_n]`. -/
noncomputable def slAdjInv (k : Type) [Field k] (n : ℕ) : Subalgebra k (slQuot k n) where
  carrier := {q | ∀ g : Matrix.SpecialLinearGroup (Fin n) k, conjQuotHom g q = q}
  mul_mem' := by intro x y hx hy g; rw [map_mul, hx g, hy g]
  one_mem' := by intro g; exact map_one _
  add_mem' := by intro x y hx hy g; rw [map_add, hx g, hy g]
  zero_mem' := by intro g; exact map_zero _
  algebraMap_mem' := by intro r g; exact AlgHom.commutes _ r

theorem main : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], (∀ n : ℕ, 1 ≤ n → adjInv k n = glAdjInv k n ∧ (∃ φ : MvPolynomial (Fin n) k ≃ₐ[k] adjInv k n, ∀ r : Fin n, ((φ (MvPolynomial.X r) : adjInv k n) : MvPolynomial (Fin n × Fin n) k) = charPolyGen k n r)) ∧ (∀ n : ℕ, 2 ≤ n → ∃ ψ : MvPolynomial (Fin (n - 1)) k ≃ₐ[k] slAdjInv k n, ∀ j : Fin (n - 1), ((ψ (MvPolynomial.X j) : slAdjInv k n) : slQuot k n) = Ideal.Quotient.mk (Ideal.span {trPoly k n}) (charPolyGen k n ⟨j.val + 1, by omega⟩)) := by sorry

end OMA.S_mo_295384
