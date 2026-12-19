import OMAStatements.S_wp_singular_cardinals_hypothesis

-- Credit: @Oceanswave

/-!
# Bukovský–Hechler Cardinal Power Reduction for the Singular Cardinals Hypothesis at `ℵ_ω`

`wp-singular-cardinals-hypothesis` asks whether, whenever `ℵ_ω` is a strong limit cardinal,
`(2 : Cardinal) ^ aleph ω < aleph (aleph 1).ord`.

Following the classical first step of singular cardinal arithmetic (Bukovský 1965, Hechler;
Jech Ch. 5 & Ch. 24), when a strong limit cardinal `κ ≥ ℵ₀` is a countable sum of strictly
smaller cardinals (such as `ℵ_ω = ∑_{n : ℕ} ℵ_n`), its continuum satisfies `2 ^ κ = κ ^ ℵ₀`.
Combining this with universe descent via `Cardinal.lift` reduces the problem to `Type 0` and
to Shelah's countable-power formulation:
* `H1`: **Bukovský–Hechler Cardinal Power Identity & `ℵ_ω` Countable-Sum Decomposition**:
  1. For every strong limit cardinal `κ : Cardinal.{0}` with `ℵ₀ ≤ κ` that is a countable sum
     of strictly smaller cardinals, `2 ^ κ = κ ^ ℵ₀`.
  2. `ℵ_ω` (in `Cardinal.{0}`) equals the countable sum of strictly smaller cardinals
     `Cardinal.sum (fun n : ℕ => aleph n)`.
* `H2`: **Countable-Power Formulation of SCH at `ℵ_ω` in `Type 0`**:
  `(aleph ω).IsStrongLimit → (aleph ω) ^ ℵ₀ < aleph (aleph 1).ord`.
-/

namespace OMA.R_wp_singular_cardinals_hypothesis_R1

/-- Bukovský–Hechler cardinal power identity for strong limit cardinals expressible as a
countable sum of strictly smaller cardinals, together with the countable-sum decomposition
of `ℵ_ω` in `Cardinal.{0}`. -/
def H1 : Prop :=
  (∀ κ : Cardinal.{0}, κ.IsStrongLimit → Cardinal.aleph0 ≤ κ →
    (∃ f : ℕ → Cardinal.{0}, (∀ n : ℕ, f n < κ) ∧ Cardinal.sum f = κ) →
    (2 : Cardinal.{0}) ^ κ = κ ^ Cardinal.aleph0) ∧
  (∃ f : ℕ → Cardinal.{0},
    (∀ n : ℕ, f n < Cardinal.aleph.{0} Ordinal.omega0.{0}) ∧
    Cardinal.sum f = Cardinal.aleph.{0} Ordinal.omega0.{0})

/-- Countable-power formulation of the Singular Cardinals Hypothesis at `ℵ_ω` in `Type 0`:
if `ℵ_ω` is a strong limit, then `(ℵ_ω) ^ ℵ₀ < ℵ_{ω₁}`. -/
def H2 : Prop :=
  (Cardinal.aleph.{0} Ordinal.omega0.{0}).IsStrongLimit →
  (Cardinal.aleph.{0} Ordinal.omega0.{0}) ^ Cardinal.aleph0 <
    Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord

theorem main : H1 → H2 → type_of% @OMA.S_wp_singular_cardinals_hypothesis.main := by
  intro ⟨hbh, hsum⟩ h2 hsl
  rw [show Cardinal.aleph Ordinal.omega0 =
      Cardinal.lift (Cardinal.aleph.{0} Ordinal.omega0.{0}) by
    rw [Cardinal.lift_aleph, Ordinal.lift_omega0]] at hsl ⊢
  have hsl0 : (Cardinal.aleph.{0} Ordinal.omega0.{0}).IsStrongLimit := by
    refine ⟨fun h0 => hsl.ne_zero (by rw [h0, Cardinal.lift_zero]), fun x hx => ?_⟩
    have hpre : ∀ b < Cardinal.lift (Cardinal.aleph.{0} Ordinal.omega0.{0}),
        (2 : Cardinal) ^ b < Cardinal.lift (Cardinal.aleph.{0} Ordinal.omega0.{0}) :=
      hsl.isStrongPrelimit
    have hlt := hpre _ (Cardinal.lift_lt.mpr hx)
    rw [← Cardinal.lift_two.{_, 0}, ← Cardinal.lift_power, Cardinal.lift_lt] at hlt
    exact hlt
  have hge : Cardinal.aleph0.{0} ≤ Cardinal.aleph.{0} Ordinal.omega0.{0} :=
    Cardinal.aleph0_le_aleph Ordinal.omega0.{0}
  have h0 :
      (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} Ordinal.omega0.{0} <
      Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord := by
    rw [hbh _ hsl0 hge hsum]
    exact h2 hsl0
  rw [← Cardinal.lift_two.{_, 0}, ← Cardinal.lift_power]
  rw [show Cardinal.aleph (Cardinal.aleph 1).ord =
      Cardinal.lift (Cardinal.aleph.{0} (Cardinal.aleph.{0} 1).ord) by
    rw [Cardinal.lift_aleph, Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one]]
  exact Cardinal.lift_lt.mpr h0

end OMA.R_wp_singular_cardinals_hypothesis_R1
