import Mathlib

/-!
# Sharp small-set expansion in a random sample of a biregular graph

Source: https://mathoverflow.net/questions/371370
Credit: @shingokmg

The right side has Cn vertices and right degree d. Sample n/4 right
vertices uniformly, and restrict the left side to covered vertices.
The statement uses the isolated-star analysis described by
@ihor-sokoliuk in the Left to Solve discussion. Such a star gives a
set of three covered left vertices with just one sampled neighbor,
answering the source's proposed factor of one half.
-/

namespace OMA.S_mo_371370

open Filter

abbrev Edges (C n : ℕ) := Fin n → Fin (C * n) → Bool

def Biregular {C n : ℕ} (d : ℕ) (edge : Edges C n) : Prop :=
  (∀ l, (Finset.univ.filter fun r => edge l r = true).card = C * d) ∧
  (∀ r, (Finset.univ.filter fun l => edge l r = true).card = d)

def covered {C n : ℕ} (edge : Edges C n) (S : Finset (Fin (C * n))) : Finset (Fin n) :=
  Finset.univ.filter fun l => ∃ r ∈ S, edge l r = true

def neighbors {C n : ℕ} (edge : Edges C n)
    (S : Finset (Fin (C * n))) (X : Finset (Fin n)) : Finset (Fin (C * n)) :=
  S.filter fun r => ∃ l ∈ X, edge l r = true

def SharpExpansion {C n : ℕ} (d : ℕ) (edge : Edges C n)
    (S : Finset (Fin (C * n))) : Prop :=
  ∀ k : ℕ, 0 < k →
    (∀ X : Finset (Fin n), X ⊆ covered edge S → X.Nonempty → X.card ≤ k →
      X.card ≤ min k d * (neighbors edge S X).card) ∧
    (∃ X : Finset (Fin n), X ⊆ covered edge S ∧
      X.card = min k d ∧ (neighbors edge S X).card = 1)

noncomputable def successFraction {C n : ℕ} (d : ℕ) (edge : Edges C n) : ℝ := by
  classical
  exact ((Finset.univ.powersetCard (n / 4)).filter
    (fun S => SharpExpansion d edge S)).card / ((C * n).choose (n / 4) : ℝ)

theorem main : ∀ (C d : ℕ), 0 < C → 4 < d → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ (edge : Edges C n), Biregular d edge →
      1 - ε < successFraction d edge := by
  sorry

end OMA.S_mo_371370
