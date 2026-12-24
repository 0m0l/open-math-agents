import Mathlib

/-!
# Pullback of numerically trivial divisors (MO 343826): the negativity lemma for exceptional curves

Source: https://mathoverflow.net/questions/343826
Question (quoted): "Let $f: Y \to X$ be a birational morphism, and $D$ be a Cartier divisor on $Y$. Suppose
that $D$ is numerically trivial over $X$ ... Then it is claimed that there exists a Cartier divisor $D_X$ such
that $D = f^*D_X$. Why this is true?"
Proved here: let `M : Matrix ι ι ℝ` (ι finite) be symmetric, negative definite, with nonnegative off-diagonal
entries -- the intersection matrix `M i j = E_i · E_j` of the exceptional curves `E_i` of a resolution of a
normal surface singularity (Mumford/Grauert). If a real vector `a` satisfies `(M a)_j ≤ 0` for all `j`, i.e. the
exceptional divisor `Z = ∑ a_i E_i` has `Z · E_j ≤ 0` for every exceptional curve, then every `a_i ≥ 0`
(negativity lemma). Moreover if `(M a)_j = 0` for all `j` (Z numerically trivial over X) then `a = 0`.
Relation to the question: a lemma for the surface case only. When `X` and `Y` are normal surfaces, the
divisor `D - f^*(f_* D)` (with Mumford's Q-pullback `f^*`) is exceptional and numerically trivial over `X`,
hence zero by the second part; so `D` equals the Mumford Q-pullback of `D_X = f_* D`, which is therefore the
only candidate for `D_X` (as the first comment says).
Not settled here: that `D_X` is Q-Cartier or Cartier (this is where rational singularities are used,
Artin/Lipman), and every case of dimension ≥ 3; no geometry (resolutions, intersection theory, Mumford
pullback) is formalized.
Modelling choices: exceptional divisors `∑ a_i E_i` are coefficient vectors `a : ι → ℝ`, and the intersection
pairing is encoded by the matrix `M`; negative definiteness is `v ⬝ᵥ M v < 0` for `v ≠ 0`; nonnegative
off-diagonal entries record that distinct curves meet nonnegatively.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_343826

theorem main :
    ∀ {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ), M.IsSymm →
      (∀ i j, i ≠ j → 0 ≤ M i j) →
      (∀ v : ι → ℝ, v ≠ 0 → v ⬝ᵥ M.mulVec v < 0) →
      ∀ a : ι → ℝ, (∀ j, M.mulVec a j ≤ 0) →
        (∀ i, 0 ≤ a i) ∧ ((∀ j, M.mulVec a j = 0) → a = 0) := by
  sorry

end OMA.S_mo_343826
