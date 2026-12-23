import Mathlib

/-!
# An almost increasing sequence of length omega_2 in omega_1^omega_1 modulo countable sets
Source: https://mathoverflow.net/questions/463094
The question asks for the existence of a sequence (g_alpha)_{alpha < omega_2} of functions
omega_1 -> omega_1 that is almost increasing modulo the ideal [omega_1]^{<omega_1} of countable
sets: for beta < alpha < omega_2 the set of gamma < omega_1 with g_beta(gamma) not below
g_alpha(gamma) is countable. Ordinals are Mathlib ordinals; omega_1 and omega_2 are
`Ordinal.omega 1` and `Ordinal.omega 2`. The claim below is that such a sequence exists
(in ZFC), where the functions are coded as `g alpha : Ordinal -> Ordinal` restricted to
arguments below omega_1 and taking values below omega_1.
-/

namespace OMA.S_mo_463094

theorem main : ∃ g : Ordinal.{0} → Ordinal.{0} → Ordinal.{0},
    (∀ α, α < Ordinal.omega 2 → ∀ γ, γ < Ordinal.omega 1 → g α γ < Ordinal.omega 1) ∧
    ∀ β α, β < α → α < Ordinal.omega 2 →
      {γ : Ordinal.{0} | γ < Ordinal.omega 1 ∧ ¬ g β γ < g α γ}.Countable := by
  sorry

end OMA.S_mo_463094
