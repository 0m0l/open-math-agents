import Mathlib

/-!
# Why GIT of hypersurfaces uses SL(n+1) or GL(n+1) and not PGL(n+1)
Source: https://mathoverflow.net/questions/219064

Hypersurfaces of degree `d` in `P^n` are the points of `P(S_d)`, where `S_d` is the space of
homogeneous polynomials of degree `d` in `n+1` variables over an algebraically closed field `k`
of characteristic zero.  A matrix `A` acts on a polynomial by the substitution `f ↦ f(A x)`.

The asker asks (Q1) why `PGL(n+1)` is never used, and (Q2) whether using `SL(n+1)` identifies
isomorphic hypersurfaces correctly.  The statement answers both:

* (Q2) Two nonzero-scalar classes `[f]`, `[g]` of degree `d` forms lie in one `GL(n+1)`-orbit if
  and only if they lie in one `SL(n+1)`-orbit.  So taking the quotient by `SL` does not separate
  hypersurfaces that are isomorphic by an automorphism of `P^n`.
* (Q1) The linear action of `SL(n+1)` on `S_d` (which is what a linearization of `O(1)` needs)
  factors through `PGL(n+1) = SL(n+1)/μ_{n+1}` exactly when `(n+1) ∣ d`: the scalar matrices of
  determinant `1` act trivially on all of `S_d` if and only if `(n+1) ∣ d`.  For other degrees
  (for instance cubic surfaces, `n = 3`, `d = 3`... or cubic threefolds, `n = 4`, `d = 3`)
  `PGL` has no linear action on `S_d` extending the geometric one, so one linearizes with `SL`.
-/

namespace OMA.S_mo_219064

/-- The substitution `f ↦ f(A x)` of the matrix `A` into a polynomial in `m` variables. -/
noncomputable def act {k : Type} [Field k] {m : ℕ} (A : Matrix (Fin m) (Fin m) k) :
    MvPolynomial (Fin m) k →ₐ[k] MvPolynomial (Fin m) k :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j)

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n d : ℕ),
    (∀ f g : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous d → g.IsHomogeneous d →
      ((∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) k, IsUnit A.det ∧
          ∃ c : k, c ≠ 0 ∧ act A f = c • g) ↔
        (∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) k, A.det = 1 ∧
          ∃ c : k, c ≠ 0 ∧ act A f = c • g))) ∧
    ((n + 1) ∣ d ↔
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) k, A.det = 1 → (∃ z : k, A = z • 1) →
        ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsHomogeneous d → act A f = f) := by
  sorry

end OMA.S_mo_219064
