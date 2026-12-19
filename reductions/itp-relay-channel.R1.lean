import OMAStatements.S_itp_relay_channel

/-!
Separates the relay channel capacity identity `relayCapacity W = coverElGamalTheorem7Rate W`
into the converse upper bound (`H1`) and the Cover–El Gamal Theorem 7 achievability lower
bound (`H2`), recombining via `le_antisymm`.
-/

namespace OMA.R_itp_relay_channel_R1

open OMA.S_itp_relay_channel

/-- Converse upper bound: `relayCapacity W ≤ coverElGamalTheorem7Rate W`. -/
def H1 : Prop :=
  ∀ (kX kXr kY kYr : ℕ) (W : Fin kX × Fin kXr → Fin kY × Fin kYr → ℝ), IsKernel W →
    relayCapacity W ≤ coverElGamalTheorem7Rate W

/-- Achievability lower bound: `coverElGamalTheorem7Rate W ≤ relayCapacity W`. -/
def H2 : Prop :=
  ∀ (kX kXr kY kYr : ℕ) (W : Fin kX × Fin kXr → Fin kY × Fin kYr → ℝ), IsKernel W →
    coverElGamalTheorem7Rate W ≤ relayCapacity W

theorem main : H1 → H2 → type_of% @OMA.S_itp_relay_channel.main := by
  intro h1 h2 kX kXr kY kYr W hW
  exact le_antisymm (h1 kX kXr kY kYr W hW) (h2 kX kXr kY kYr W hW)

end OMA.R_itp_relay_channel_R1
