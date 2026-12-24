import Mathlib

/-!
# Hyperfinite parity is noise sensitive

Source: https://mathoverflow.net/questions/123347
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks whether a black noise (a noise with no white, that is linear
or stable, part) has been constructed by nonstandard methods in the spirit of
the hyperfinite random walk construction of Brownian motion by Nelson.

Scope: noises in the sense of Tsirelson and their classification are not in
Mathlib, and no black noise is constructed here. main proves the hyperfinite
mechanism behind blackness, namely total noise sensitivity, for the simplest
functional. Take n fair signs and perturb each independently, flipping it
with probability (1 - rho) / 2. The correlation between the parity of the
signs and the parity of the perturbed signs is the sum over flip patterns z
of the product of the weights times the sign changes, and it equals rho ^ n.
Evaluated at the infinite hypernatural index given by the identity sequence,
this correlation is infinitesimal whenever the absolute value of rho is less
than 1: the hyperfinite parity functional retains no standard stable part.
-/

namespace OMA.S_mo_123347

theorem main :
    ∀ ρ : ℝ, |ρ| < 1 →
      (∀ n : ℕ, (∑ z : Fin n → Bool,
          ∏ i, ((if z i then (1 - ρ) / 2 else (1 + ρ) / 2) * (if z i then (-1 : ℝ) else 1)))
          = ρ ^ n) ∧
      ∀ ε : ℝ, 0 < ε →
        -(ε : ℝ*) < Hyperreal.ofSeq (fun n : ℕ => ∑ z : Fin n → Bool,
          ∏ i, ((if z i then (1 - ρ) / 2 else (1 + ρ) / 2) * (if z i then (-1 : ℝ) else 1))) ∧
        Hyperreal.ofSeq (fun n : ℕ => ∑ z : Fin n → Bool,
          ∏ i, ((if z i then (1 - ρ) / 2 else (1 + ρ) / 2) * (if z i then (-1 : ℝ) else 1)))
          < (ε : ℝ*) := by
  sorry

end OMA.S_mo_123347
