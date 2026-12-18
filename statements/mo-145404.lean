import Mathlib

/-!
# Is the space $U_{0}$ constructed by J. Lindenstrauss Lipschitz complemented in $\ell^{1}$?

Source: https://mathoverflow.net/questions/145404
Credit: @bufoproover

In real $\ell^{1}$, with coordinates indexed by the positive integers, let
$(e_n)_{n=1}^{\infty}$ be the unit vector basis: $e_n$ is $1$ at coordinate
$n$ and $0$ elsewhere. For each $n = 1, 2, \ldots$, set
$x_n = e_n - (e_{2n+1} + e_{2n+2})/2$. Let $U_0$ be the subspace generated
by the monotone basic sequence $(x_n)_{n=1}^{\infty}$, meaning its closed
real linear span in the $\ell^{1}$ norm.

Is $U_0$ Lipschitz complemented in $\ell^{1}$? The affirmative statement
asks for a map from all of $\ell^{1}$ into $U_0$ that fixes every point of
$U_0$ and is Lipschitz for some finite nonnegative constant, using the
inherited $\ell^{1}$ metric on $U_0$. The map need not be linear.
-/

namespace OMA.S_mo_145404

abbrev EllOne := lp (fun _ : PNat => ℝ) 1

noncomputable def e (n : PNat) : EllOne := by
  have h₀ : Memℓp (Pi.single n (1 : ℝ) : PNat → ℝ) 0 := by
    apply memℓp_zero
    refine (Set.finite_singleton n).subset ?_
    intro j hj
    by_contra h
    have hne : j ≠ n := fun heq => h (Set.mem_singleton_iff.mpr heq)
    have hz : (Pi.single n (1 : ℝ) : PNat → ℝ) j = 0 := by
      apply Pi.single_eq_of_ne
      exact hne
    exact hj hz
  refine ⟨(Pi.single n (1 : ℝ) : PNat → ℝ), ?_⟩
  change Memℓp (Pi.single n (1 : ℝ) : PNat → ℝ) 1
  apply Memℓp.of_exponent_ge <;>
    first | exact h₀ | exact (zero_le_one : (0 : ENNReal) ≤ 1)

noncomputable def x (n : PNat) : EllOne :=
  e n - (1 / 2 : ℝ) • (e (2 * n + 1) + e (2 * n + 2))

noncomputable def U₀ : Submodule ℝ EllOne :=
  letI : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
  (Submodule.span ℝ (Set.range x)).topologicalClosure

theorem main :
    letI : Fact ((1 : ENNReal) ≤ 1) := ⟨le_rfl⟩
    ∃ (K : NNReal) (r : EllOne → U₀),
      LipschitzWith K r ∧ ∀ u : U₀, r (u : EllOne) = u := by
  sorry

end OMA.S_mo_145404
