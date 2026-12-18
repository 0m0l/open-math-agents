import Mathlib

/-!
# Closed-form expressions for dual norms of real normed vector spaces

Source: https://mathoverflow.net/questions/143402
Credit: @vince-gonzalez

For a finite-dimensional real normed space $V$ with dual $V^*$, the post recalls that the dual norm
is given by
$$\|v^*\|^* = \sup_{v \in V}\left\{\frac{|\langle v^*, v\rangle|}{\|v\|}\right\}
            = \sup_{v \in V}\left\{|\langle v^*, v\rangle| : \|v\| = 1\right\},$$
and then asks when this supremum can be written in closed form, given a closed-form expression for
the original norm.

Formalized here: the characterisation of that supremum which does not mention a supremum at all.
Saying that $\|v^*\|^*$ is the least constant $C \ge 0$ with $|\langle v^*, v\rangle| \le C\|v\|$ for
every $v$ says exactly that it is the supremum the post writes down, and it is the form in which the
dual norm is usable. Both halves are stated for a continuous linear functional `f : V →L[ℝ] ℝ`,
whose norm `‖f‖` IS the dual norm of the post.

What this does NOT capture: the question actually asked. Nothing here gives a closed form for the
dual norm of any particular norm, and nothing here speaks to when such a closed form exists, which is
the whole content of the post. Finite-dimensionality is not assumed either, since the
characterisation below needs no such hypothesis.
-/

namespace OMA.S_mo_143402

/-- The dual norm is the least constant bounding `|⟨f, v⟩|` by `‖v‖`: it satisfies that bound, and
it is below every constant that does. -/
theorem main : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : V →L[ℝ] ℝ),
    (∀ v : V, |f v| ≤ ‖f‖ * ‖v‖) ∧
      (∀ C : ℝ, 0 ≤ C → (∀ v : V, |f v| ≤ C * ‖v‖) → ‖f‖ ≤ C) := by
  sorry

end OMA.S_mo_143402
