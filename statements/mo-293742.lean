import Mathlib

/-!
# Vector fields on quasi-spheres
Source: https://mathoverflow.net/questions/293742
Credit: @Aryan-Poonacha
The source asks whether Adams's nonexistence of ρ(n) independent fields is still true
for a quasi-sphere. I address that original question. The comments mention counterexamples
and suggest a different bounds question, which I leave out. There was no accepted answer
on 2026-11-29 UTC. I independently give a negative answer using the explicit
rotation field on the two-dimensional one-sheeted hyperboloid.
The quasi-sphere is the positive unit level of the diagonal form with ν negative squares, nonempty for ν < n.
As in Adams's theorem, fields are continuous. Tangency on this level means orthogonality to the base point.
-/

namespace OMA.S_mo_293742

open scoped BigOperators

noncomputable def rho (n : ℕ) : ℕ :=
  8 * (n.factorization 2 / 4) + 2 ^ (n.factorization 2 % 4)

noncomputable def form {n : ℕ} (ν : ℕ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if i.val < ν then -(x i * y i) else x i * y i

theorem main :
    ¬ (∀ (n ν : ℕ), ν < n →
      let S := {x : Fin n → ℝ // form ν x x = 1}
      ¬ ∃ V : Fin (rho n) → ContinuousMap S (Fin n → ℝ),
        (∀ (p : S) (i : Fin (rho n)), form ν p.1 (V i p) = 0) ∧
        (∀ p : S, LinearIndependent ℝ (fun i => V i p))) := by
  sorry

end OMA.S_mo_293742
