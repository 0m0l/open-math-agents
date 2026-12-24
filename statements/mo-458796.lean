import Mathlib

/-!
Source: https://mathoverflow.net/questions/458796
Credit: @Kay0k1

Orbit obstruction for elliptic curves under a degree-preserving automorphism: finite degree stratum forces every curve to be periodic, and a common finite period suffices for finiteness with finitely many orbit representatives. Abstract curve sets only; no threefold existence claim.
-/

namespace OMA.S_mo_458796

theorem main :
  ∀ (C : Type) (f : C ≃ C) (degree : C → ℕ), (∀ x, degree (f x) = degree x) →
    ∀ e, (Set.Finite {x | degree x = e} → ∀ x, degree x = e →
      ∃ n : ℕ, 0 < n ∧ f^[n] x = x) ∧
    (∀ (s : Finset C) (N : ℕ), 0 < N → (∀ x ∈ s, f^[N] x = x) →
      (∀ x, degree x = e → ∃ y ∈ s, ∃ k : ℕ, f^[k] y = x) →
      Set.Finite {x | degree x = e}) := by
  sorry

end OMA.S_mo_458796
