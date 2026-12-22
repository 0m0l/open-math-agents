import OMAReductions.R_wp_types_R1

/-!
# Split of `wp-types.R1.H2` (`ℵ_{ω_1} < 𝔠`) by Regularity of the Continuum

Separates the countable-language type-omitting transfer from `ℵ_{ω_1}` to `𝔠` (when
`ℵ_{ω_1} < 𝔠` and `Γ` contains an infinite partial type) into regular continuum (`H1`) versus
singular continuum (`H2`).
-/

namespace OMA.R_wp_types_R1_H2_R1

/-- Type-omitting transfer from `ℵ_{ω_1}` to `𝔠` when `ℵ_{ω_1} < 𝔠` is regular. -/
def H1 : Prop :=
  Cardinal.aleph (Ordinal.omega 1) < Cardinal.continuum.{0} →
  (Cardinal.continuum.{0}).IsRegular →
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (Γ : Set (OMA.S_wp_types.PartialType L)),
    Γ.Countable →
    (∃ p ∈ Γ, p.2.Infinite) →
    OMA.S_wp_types.HasOmittingModel L T Γ (Cardinal.aleph (Ordinal.omega 1)) →
    OMA.S_wp_types.HasOmittingModel L T Γ Cardinal.continuum

/-- Type-omitting transfer from `ℵ_{ω_1}` to `𝔠` when `ℵ_{ω_1} < 𝔠` is singular. -/
def H2 : Prop :=
  Cardinal.aleph (Ordinal.omega 1) < Cardinal.continuum.{0} →
  ¬ (Cardinal.continuum.{0}).IsRegular →
  ∀ (L : FirstOrder.Language.{0, 0}) [Countable L.Symbols] (T : L.Theory)
    (Γ : Set (OMA.S_wp_types.PartialType L)),
    Γ.Countable →
    (∃ p ∈ Γ, p.2.Infinite) →
    OMA.S_wp_types.HasOmittingModel L T Γ (Cardinal.aleph (Ordinal.omega 1)) →
    OMA.S_wp_types.HasOmittingModel L T Γ Cardinal.continuum

theorem main : H1 → H2 → OMA.R_wp_types_R1.H2 := by
  intro h1 h2 hgt L _ T Γ hcount hinf homit
  by_cases hreg : (Cardinal.continuum.{0}).IsRegular
  · exact h1 hgt hreg L T Γ hcount hinf homit
  · exact h2 hgt hreg L T Γ hcount hinf homit

end OMA.R_wp_types_R1_H2_R1
