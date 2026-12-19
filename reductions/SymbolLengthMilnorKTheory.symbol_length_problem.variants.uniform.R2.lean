import FormalConjectures.Other.SymbolLengthMilnorKTheory
import Mathlib.Algebra.MvPolynomial.Equiv

-- Credit: @bigdegenenergy

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2

open MilnorK

/-- One variable: all Milnor K-groups modulo a prime vanish in degrees at least two.
Over `ℂ`, every nonzero rational function factors into a constant and integral powers of
linear factors. Constants have zero degree-one class modulo `p`, since they are `p`th powers.
For `a ≠ b`, apply Steinberg to `(x - a)/(b - a)` and `-(x - b)/(b - a)`;
these sum to `1` and have the same classes as `x - a` and `x - b`, respectively.
For a repeated factor `u = x - a`, apply Steinberg to `u⁻¹` and
`1 - u⁻¹ = -(1 - u)/u`. By bilinearity, and since `-1` has zero class, this gives
`{u,u} = {u,1-u} = 0`. Thus every product of two degree-one classes vanishes.
Every symbol in degree at least two begins with such a product. -/
def H1 : Prop :=
  ∀ n p : ℕ, 2 ≤ n → p.Prime → grade (MvRatFunc (Fin 1) ℂ) p n = ⊥

/-- The remaining uniform-bound problem: at least two variables and degree at least two. -/
def H2 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∃ k : ℕ, ∀ p : ℕ, p.Prime →
    k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n

private theorem constants_surjective :
    Function.Surjective (algebraMap ℂ (MvRatFunc (Fin 0) ℂ)) := by
  intro f
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 0) ℂ) f
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) a
  obtain ⟨d, rfl⟩ := MvPolynomial.C_surjective (Fin 0) b
  refine ⟨c / d, ?_⟩
  rw [map_div₀]
  congr 1 <;> exact (IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 0) ℂ) _ _)

private theorem zero_variables_bound (n p : ℕ) (hn : 0 < n) (hp : p.Prime) :
    0 ∈ symbolLengthBounds (MvRatFunc (Fin 0) ℂ) p n := by
  rw [zero_mem_symbolLengthBounds_iff]
  apply grade_eq_bot_of_forall_exists_pow_eq _ p _ hn.ne'
  intro a
  obtain ⟨c, hc⟩ := constants_surjective (a : MvRatFunc (Fin 0) ℂ)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
  let w := algebraMap ℂ (MvRatFunc (Fin 0) ℂ) z
  have hw : w ^ p = (a : MvRatFunc (Fin 0) ℂ) := by
    dsimp [w]
    rw [← map_pow, hz, hc]
  have hw0 : w ≠ 0 := fun h ↦ a.ne_zero (by rw [← hw, h, zero_pow hp.ne_zero])
  exact ⟨Units.mk0 w hw0, Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using hw)⟩

/-- The uniform choices are `1` in degree one and `0` in higher degrees with at most one
variable. Only the higher degrees in at least two variables require the open hypothesis. -/
theorem main : H1 → H2 → type_of% @SymbolLengthMilnorKTheory.symbol_length_problem.variants.uniform := by
  intro h1 h2 m n hn
  by_cases hn1 : n = 1
  · subst n
    exact ⟨1, fun p _ ↦ one_mem_symbolLengthBounds_one _ p⟩
  have hn2 : 2 ≤ n := by omega
  rcases m with _ | m
  · exact ⟨0, fun p hp ↦ zero_variables_bound n p hn hp⟩
  rcases m with _ | m
  · exact ⟨0, fun p hp ↦ (zero_mem_symbolLengthBounds_iff _ p).2 (h1 n p hn2 hp)⟩
  exact h2 _ n (by omega) hn2

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2
