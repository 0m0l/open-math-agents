import Mathlib

/-!
# Hypersurfaces in projective space over F_p containing no line

Source: https://mathoverflow.net/questions/473109

The asker fixes a field `k` and asks under what assumptions on `k` there is a hypersurface `H = V(F)`
of `P^n_k` (`F` homogeneous of positive degree in `k[x_0, ..., x_n]`, degree irrelevant) that contains
no line of `P^n_k`.  They know the answer is yes for `k` algebraically closed and are specifically
interested in `k = F_p`.

Answer proved here: such hypersurfaces exist over every field that is not algebraically closed, in
particular over every `F_p`, and in every `P^n`.  Together with the algebraically closed case recalled
by the asker, no assumption on `k` is needed.

Precise claim.  A line of `P^n_k` is spanned by two linearly independent vectors `u, v` of `k^(n+1)`;
the hypersurface `V(F)` contains it exactly when the binary form `F(s u + t v)` in `k[s, t]` (the
equation of `V(F)` restricted to the line, see `restrictToLine`) is the zero polynomial.  For every
field `k` that is not algebraically closed and every `n`, we produce a nonzero homogeneous `F` of
positive degree in `n + 1` variables with no nontrivial zero in `k^(n+1)` (so `V(F)` has no
`k`-point at all), and such that `F(s u + t v) ≠ 0` for every independent pair `u, v`.  The second
conjunct records the case `k = ZMod p` singled out by the asker.

Construction (classical): a norm form of a proper finite extension `L / k` of degree `d ≥ 2` is an
anisotropic form of degree `d` in `d` variables; substituting copies of it into itself gives
anisotropic forms in `d^r` variables, and restricting to `n + 1` of the variables (setting the others
to zero) keeps anisotropy.
-/

namespace OMA.S_mo_473109

open MvPolynomial

/-- The restriction `F(s u + t v)` of `F` to the line through the points `[u]` and `[v]`, a binary
form in the two variables `s = X 0`, `t = X 1`. -/
noncomputable def restrictToLine {k : Type} [Field k] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) k)
    (u v : Fin (n + 1) → k) : MvPolynomial (Fin 2) k :=
  aeval (fun i => X 0 * C (u i) + X 1 * C (v i)) F

/-- The hypersurface `V(F) ⊆ P^n_k` contains no line of `P^n_k`. -/
def ContainsNoLine {k : Type} [Field k] {n : ℕ} (F : MvPolynomial (Fin (n + 1)) k) : Prop :=
  ∀ u v : Fin (n + 1) → k, LinearIndependent k ![u, v] → restrictToLine F u v ≠ 0

theorem main :
    (∀ (k : Type) [Field k], ¬ IsAlgClosed k → ∀ n : ℕ,
      ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) k),
        0 < d ∧ F.IsHomogeneous d ∧ F ≠ 0 ∧
        (∀ x : Fin (n + 1) → k, x ≠ 0 → eval x F ≠ 0) ∧ ContainsNoLine F) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ),
      ∃ (d : ℕ) (F : MvPolynomial (Fin (n + 1)) (ZMod p)),
        0 < d ∧ F.IsHomogeneous d ∧ F ≠ 0 ∧ ContainsNoLine F) := by
  sorry

end OMA.S_mo_473109
