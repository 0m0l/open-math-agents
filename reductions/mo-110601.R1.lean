import OMAStatements.S_mo_110601

/-!
# Conjunction split of `mo-110601`

The target `main` is a conjunction of 2 separate claims. Each claim is one hypothesis below, and
`main` reassembles them with the anonymous constructor.
-/

namespace OMA.R_mo_110601_R1

open Filter Topology
open OMA.S_mo_110601

/-- The first conjunct of `main`. -/
def H1 : Prop :=
  (∀ (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ),
      (∀ k, EvBounded (u k)) →
      (∀ ε : ENNReal, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N, lsn (u k - u l) < ε) →
      ∃ v : A → ℂ, EvBounded v ∧ Tendsto (fun k => lsn (u k - v)) atTop (𝓝 0))

/-- The second conjunct of `main`. -/
def H2 : Prop :=
  (∀ (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ)
      (v : A → ℂ),
      (∀ k, EvBounded (u k) ∧ ∃ L : ℂ, Tendsto (u k) atTop (𝓝 L)) →
      EvBounded v → Tendsto (fun k => lsn (u k - v)) atTop (𝓝 0) →
      ∃ L : ℂ, Tendsto v atTop (𝓝 L))

theorem main : H1 → H2 → type_of% @OMA.S_mo_110601.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_110601_R1
