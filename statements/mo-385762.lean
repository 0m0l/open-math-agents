import Mathlib

/-!
# $\ell_\infty$-norm covering number of RKHS ball $\{f\in\mathcal{H}: \|f\|_\mathcal{H} \leq R\}$

Source: https://mathoverflow.net/questions/385762
Credit: @marcusbuffett

An upper bound for the supremum-norm covering number of a real RKHS
ball can use a finite net for the kernel distance instead of an
eigenvalue-decay assumption. A domain net of size M at kernel distance
δ and a scalar net of size Q at distance η on the interval [-κR,κR]
give a cover of the radius-R ball by at most Q^M balls of radius
2η + 2Rδ. Here κ bounds the norm of an evaluation representer.
-/

namespace OMA.S_mo_385762

open InnerProductSpace

noncomputable def value {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (feature : X → H) (f : H) (x : X) : ℝ :=
  inner ℝ (feature x) f

theorem main :
  ∀ {X H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (feature : X → H)
    (_ : Function.Injective (value feature))
    (R κ δ η : ℝ) (_ : 0 ≤ R) (_ : ∀ x, ‖feature x‖ ≤ κ)
    (S : Finset X) (_ : ∀ x, ∃ s ∈ S, ‖feature x - feature s‖ ≤ δ)
    (Q : Finset ℝ) (_ : ∀ z : ℝ, |z| ≤ κ * R → ∃ q ∈ Q, |z - q| ≤ η),
    ∃ centers : Finset H,
      centers.card ≤ Q.card ^ S.card ∧
      (∀ g ∈ centers, ‖g‖ ≤ R) ∧
      ∀ f : H, ‖f‖ ≤ R → ∃ g ∈ centers,
        ∀ x, |value feature f x - value feature g x| ≤ 2 * η + 2 * R * δ := by
  sorry

end OMA.S_mo_385762
