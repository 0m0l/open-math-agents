import Mathlib

/-!
# The map theta of Fontaine does not split
Source: https://mathoverflow.net/questions/397653

Let `O = 𝓞_ℂ_[p]` be the ring of integers of `ℂ_p`, `O♭ = PreTilt O p` its tilt
(the perfection of `O/p`) and `A_inf = 𝕎 (O♭)` the ring of Witt vectors of the tilt.
The asker asks whether Fontaine's map `θ : A_inf → O` has a section, possibly after
inverting `p` (`θ[1/p] : A_inf[1/p] → ℂ_p`).

We prove a stronger statement, which answers both: there is no ring homomorphism at all
`O → A_inf`, and no ring homomorphism at all `ℂ_p → A_inf[1/p]`.  In particular `θ` and `θ[1/p]`
admit no ring-theoretic section.  (The obstruction is the element `p^(1/p)` of `ℂ_p`.)
The statement uses Mathlib's `PreTilt`, `WittVector` and `Localization.Away`.
-/

namespace OMA.S_mo_397653

instance padicComplexInt_not_isUnit (p : ℕ) [Fact p.Prime] : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := by
  refine ⟨fun h => ?_⟩
  have h1 := (PadicComplexInt.integers p).isUnit_iff_valuation_eq_one.mp h
  have h2 : (algebraMap 𝓞_ℂ_[p] ℂ_[p]) (p : 𝓞_ℂ_[p]) = (p : ℂ_[p]) := map_natCast _ p
  rw [h2, PadicComplex.valuation_p] at h1
  have hp : (2 : NNReal) ≤ (p : NNReal) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h3 : (p : NNReal) = 1 := by
    have := h1
    rw [one_div, inv_eq_one] at this
    exact this
  rw [h3] at hp
  norm_num at hp

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (¬ Nonempty (𝓞_ℂ_[p] →+* WittVector p (PreTilt 𝓞_ℂ_[p] p))) ∧
    (¬ Nonempty (ℂ_[p] →+* Localization.Away (p : WittVector p (PreTilt 𝓞_ℂ_[p] p)))) := by
  sorry

end OMA.S_mo_397653
