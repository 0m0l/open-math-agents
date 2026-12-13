import Mathlib

/-!
# Endoscopic groups of simply laced groups embed in the dual group
Source: https://mathoverflow.net/questions/69292

Let `G` be a connected reductive complex group with root datum `P` (characters `M`, cocharacters
`N`, roots `P.root`, coroots `P.coroot`), maximal torus `T = Hom(M, ℂˣ)` and `g ∈ T`.
The centralizer `Z(g)` is the connected reductive group containing `T` whose roots are
`Φ_g = {α | α(g) = 1}`; its Langlands dual `Z(g)^∨` has root datum with roots the coroots `α^∨`,
`α ∈ Φ_g`.  The dual group `G^∨` has the same `T^∨` and roots the coroots of `G`.  `Z(g)^∨`
embeds into `G^∨` as a subgroup containing `T^∨` exactly when the set of coroots `{α^∨ | α ∈ Φ_g}`
is closed under addition inside the full set of coroots of `G`.

The asker observes (case by case) that this always holds when `G` is simply laced, and asks for a
uniform explanation.  Here simply laced means: for two roots that are neither equal nor opposite
the Cartan integer `⟨α, β^∨⟩` has absolute value at most `1` (equivalently all roots have the
same length).  The theorem states that the coroots of `Φ_g` are closed in the coroots of `G`,
for every simply laced root datum and every `g` in the torus.
-/

namespace OMA.S_mo_69292

theorem main : ∀ (ι M N : Type) [AddCommGroup M] [AddCommGroup N] [Finite ι]
    (P : RootPairing ι ℤ M N),
    (∀ i j : ι, P.root j ≠ P.root i → P.root j ≠ -P.root i → |P.pairing i j| ≤ 1) →
    ∀ g : M → ℂˣ, (∀ x y : M, g (x + y) = g x * g y) →
    ∀ i j k : ι, g (P.root i) = 1 → g (P.root j) = 1 →
      P.coroot k = P.coroot i + P.coroot j → g (P.root k) = 1 := by
  sorry

end OMA.S_mo_69292
