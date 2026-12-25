import Mathlib

/-!
# `SL_2(ℤ)` Relations, Abelianization Bound, and Conjugation Action in Group Extensions

Source: https://mathoverflow.net/questions/406776 (question body on Grothendieck's
construction of Galois representations via homomorphisms `SL_2(ℤ) → G_0(ℤ)` and
group extensions `1 → N → G → G_0 → 1`).

This statement formalizes two exact group-theoretic pillars:
1. **`SL_2(ℤ)` relations and abelianization:** for the standard matrices
   `S = !![0, -1; 1, 0]` and `T = !![1, 1; 0, 1]` in
   `Matrix.SpecialLinearGroup (Fin 2) ℤ`, we have `S ^ 2 = -1`, `S ^ 4 = 1`,
   `(S * T) ^ 3 = -1`, and `(S * T) ^ 6 = 1`; and in any group `G`, if `s, t : G`
   satisfy `s ^ 2 = (s * t) ^ 3` and `s ^ 4 = 1`, then
   `(Abelianization.of t) ^ 12 = 1`.
2. **Well-defined outer conjugation action of a quotient on an abelian kernel:**
   for any surjective homomorphism `π : G →* G₀` whose kernel `N = π.ker` is
   abelian, conjugation `g • n = g * n * g⁻¹` descends to a well-defined
   monoid homomorphism `G₀ →* MulAut N`.

What is not formalized: profinite completions `SL_2(ℤ̂)`, `G_ℚ`-actions on Tate
modules, or non-reductive group schemes over `ℤ`.

Credit: @yhay81
-/

namespace OMA.S_mo_406776

theorem main : (let S : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![0, -1; 1, 0], by decide⟩; let T : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by decide⟩; S ^ 2 = -1 ∧ S ^ 4 = 1 ∧ (S * T) ^ 3 = -1 ∧ (S * T) ^ 6 = 1 ∧ (∀ (G : Type) [Group G] (s t : G), s ^ 2 = (s * t) ^ 3 → s ^ 4 = 1 → (Abelianization.of t) ^ 12 = 1)) ∧ (∀ (G G₀ : Type) [Group G] [Group G₀] (π : G →* G₀), Function.Surjective π → (∀ a b : π.ker, a * b = b * a) → ∃ φ : G₀ →* MulAut π.ker, ∀ (g : G) (n : π.ker), ((φ (π g) n) : G) = g * (n : G) * g⁻¹) := by sorry

end OMA.S_mo_406776
