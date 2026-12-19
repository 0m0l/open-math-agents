import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1

-- Reduction Transcendental.pi_pow_exp_transcendental.R1.H3.R1 of step Transcendental.pi_pow_exp_transcendental.R1.H3
-- Credit: @Oceanswave

/-!
# Lindemann–Weierstrass Separation & Scaling Invariance for 4-Variable Schanuel (`Transcendental.pi_pow_exp_transcendental.R1.H3`)

Reduces `OMA.R_Transcendental_pi_pow_exp_transcendental_R1.H3` (Schanuel's conjecture for `n = 4`)
by separating the classical algebraic-coordinate regime (the 4-tuple Lindemann–Weierstrass theorem)
from the genuinely open transcendental-coordinate core, while proving transcendence-degree
invariance under algebraic coordinate adjunction and positive-integer scaling:

* `H1`: **Algebraic-Coordinate Collapse & Scaling Invariance** —
  1. When all four coordinates `z i` are algebraic over `ℚ`, adjoining `Set.range z` does not raise
     the transcendence degree above `Algebra.trdeg ℚ (adjoin ℚ (Set.range (Complex.exp ∘ z)))`.
  2. Any `ℚ`-linearly independent `z : Fin 4 → ℂ` has all coordinates nonzero and distinct, and
     scaling `z ↦ m • z` (`0 < m`) preserves both `ℚ`-linear independence and the transcendence
     degree of the Schanuel field `ℚ(z, exp z)`.
* `H2`: **4-Tuple Lindemann–Weierstrass Theorem (Purely Exponential Transcendence Degree)** —
  for `ℚ`-linearly independent algebraic `z : Fin 4 → ℂ`,
  `((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range (Complex.exp ∘ z)))`.
* `H3`: **Transcendental-Coordinate 4-Variable Schanuel Core** — restricts Schanuel's conjecture
  for `n = 4` to tuples with all coordinates nonzero, pairwise distinct, and at least one
  transcendental coordinate `∃ i, ¬ IsAlgebraic ℚ (z i)`.
-/

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1

open IntermediateField

/-- Algebraic-coordinate transcendence-degree collapse, coordinate nonvanishing/injectivity, and
positive-integer scaling invariance for 4-variable Schanuel fields. -/
def H1 : Prop :=
  (∀ z : Fin 4 → ℂ, (∀ i : Fin 4, IsAlgebraic ℚ (z i)) →
    Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))) =
      Algebra.trdeg ℚ (adjoin ℚ (Set.range (Complex.exp ∘ z)))) ∧
  (∀ z : Fin 4 → ℂ, LinearIndependent ℚ z →
    (∀ i : Fin 4, z i ≠ 0) ∧ Function.Injective z ∧
    ∀ m : ℕ, 0 < m →
      LinearIndependent ℚ (fun i => (m : ℂ) * z i) ∧
      Algebra.trdeg ℚ
          (adjoin ℚ (Set.range (fun i => (m : ℂ) * z i) ∪
            Set.range (Complex.exp ∘ fun i => (m : ℂ) * z i))) =
        Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))))

/-- 4-tuple Lindemann–Weierstrass theorem: purely exponential transcendence degree lower bound
for four `ℚ`-linearly independent algebraic numbers. -/
def H2 : Prop :=
  ∀ z : Fin 4 → ℂ, LinearIndependent ℚ z → (∀ i : Fin 4, IsAlgebraic ℚ (z i)) →
    ((4 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range (Complex.exp ∘ z)))

/-- Transcendental-coordinate core of 4-variable Schanuel's conjecture: tuples with nonzero,
distinct coordinates where at least one coordinate is transcendental over `ℚ`. -/
def H3 : Prop :=
  ∀ z : Fin 4 → ℂ, LinearIndependent ℚ z →
    (∀ i : Fin 4, z i ≠ 0) → Function.Injective z →
    (∃ i : Fin 4, ¬ IsAlgebraic ℚ (z i)) →
    ((4 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

theorem main : H1 → H2 → H3 → OMA.R_Transcendental_pi_pow_exp_transcendental_R1.H3 := by
  intro h1 h2 h3 z hz
  obtain ⟨halg_eq, hlin_props⟩ := h1
  by_cases hall : ∀ i : Fin 4, IsAlgebraic ℚ (z i)
  · rw [halg_eq z hall]
    exact h2 z hz hall
  · obtain ⟨hnez, hinj, _⟩ := hlin_props z hz
    have hex : ∃ i : Fin 4, ¬ IsAlgebraic ℚ (z i) := by
      by_contra hno
      apply hall
      intro i
      by_contra hna
      exact hno ⟨i, hna⟩
    exact h3 z hz hnez hinj hex

end OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H3_R1
