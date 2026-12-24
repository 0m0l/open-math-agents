import Mathlib

/-!
# Failure of internal countable choice in the Grothendieck topos Sh(R)

Source: https://mathoverflow.net/q/430040 (question body, background remark
that over ZFC Grothendieck topoi do not in general satisfy countable choice,
with explicit counterexamples).

Formalization notes:
- We work in the Grothendieck topos `TopCat.Sheaf (Type 0) (TopCat.of ℝ)` of
  sheaves of sets on the real line `ℝ` with its standard topology.
- In a topos, internal countable choice implies that for every countable family
  `F : ℕ → Sh(ℝ)` of inhabited objects (i.e., `F n ⟶ ⊤_` is an epimorphism for
  every `n : ℕ`), the countable product `∏ᶜ F` is also inhabited (i.e.,
  `∏ᶜ F ⟶ ⊤_` is an epimorphism).
- We construct an explicit family `F : ℕ → TopCat.Sheaf (Type 0) (TopCat.of ℝ)`
  (sheaves of locally constant `ℤ`-valued functions approximating the identity
  within radius `1 / (n + 1)`) such that:
  1. For every `n : ℕ`, `Limits.terminal.from (F n)` is an epimorphism in `Sh(ℝ)`.
  2. `Limits.terminal.from (∏ᶜ F)` is NOT an epimorphism in `Sh(ℝ)` (in fact,
     `(∏ᶜ F).obj.obj (op U)` is empty for every nonempty open set `U ⊆ ℝ`, so
     the internal sheaf of choice sequences is nowhere inhabited).
- Equivalently, the canonical map `∐ᶜ F ⟶ Δ(ℕ)` is an epimorphism whose sheaf
  of sections is empty on every nonempty open set.
- What is not stated: the main open question about which other choice axioms
  besides WISC are inherited by Grothendieck topoi.

Credit: @yhay81
-/

open CategoryTheory Limits TopologicalSpace Opposite

namespace OMA.S_mo_430040

theorem main : ∃ (F : ℕ → TopCat.Sheaf (Type 0) (TopCat.of ℝ)), (∀ n : ℕ, Epi (terminal.from (F n))) ∧ ¬ Epi (terminal.from (∏ᶜ F)) ∧ ∀ U : Opens (TopCat.of ℝ), (U : Set ℝ).Nonempty → IsEmpty ((∏ᶜ F).obj.obj (op U)) := by sorry

end OMA.S_mo_430040
