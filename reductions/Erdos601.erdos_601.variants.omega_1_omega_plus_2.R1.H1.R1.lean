import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1

/-!
# Conjunction split of step `Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1.H1`
Credit: @

The step is the conjunction of the two ray-free obstruction statements, `No K_{ℵ₀}` and `No K_{ℵ₀,ℵ₀}`.  The step is a pure conjunction, so it splits into two
independent hypotheses with the same binders and premises; `main` reassembles them.

`H1` is the first conjunct and `H2` the second.
-/

open Ordinal SimpleGraph

namespace OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1_R1

/-- First conjunct of the step. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType, ((¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)))) → ((∀ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType, Function.Injective f →
      ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)))

/-- Second conjunct of the step. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType, ((¬ ∃ f : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)))) → ((∀ f g : ℕ → (ω_ 1 ^ (ω + 2) : Ordinal.{0}).ToType,
      Function.Injective f → Function.Injective g →
      (∀ i j, f i ≠ g j) → ¬ ∀ i j, G.Adj (f i) (g j)))

theorem main : H1 → H2 → OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1.H1 := by
  intro h1 h2 G hG
  exact ⟨h1 G hG, h2 G hG⟩

end OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1_R1
