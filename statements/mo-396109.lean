import Mathlib

/-!
# Bimodal Kripke identities for quasistrategies in games on ω

Source: https://mathoverflow.net/q/396109 (question setup and comment [0]).
The question defines the bimodal Kripke frame `(K, →₁, →₂)` of pairs `(Σ, Π)` of
quasistrategies for players 1 and 2 in infinite games on `ω`, with accessibility
relations `(Σ, Π) →₁ (Σ', Π') ↔ Σ' ⊆ Σ ∧ Π' = Π` and
`(Σ, Π) →₂ (Σ', Π') ↔ Σ' = Σ ∧ Π' ⊆ Π`.
Comment [0] observes the bimodal identities for the winning atoms `w` (player 1 wins
all plays compatible with `(Σ, Π)`) and `l` (player 2 wins all plays compatible with
`(Σ, Π)`):
1. `w ↔ □₁□₂ w`,
2. `l ↔ □₁□₂ ¬w`,
3. for the complementary payoff `Aᶜ` (the misère game), the determinacy sentence
   `◇₁ w ∨ ◇₂ l` becomes `◇₁ l ∨ ◇₂ w`.

Conventions:
- A quasistrategy for player 1 (`IsQ1 Σ`) is a set `Σ : Set (List ℕ)` containing `[]`,
  closed under prefixes (`List.IsPrefix`), having at least one continuation `s ++ [n]`
  at every even-length position `s ∈ Σ`, and containing all continuations `s ++ [n]`
  at every odd-length position `s ∈ Σ`.
- `IsQ2 Π` is defined symmetrically (all continuations at even length, at least one
  continuation at odd length).
- A play `x : ℕ → ℕ` is compatible with a tree `T` (`InBody T x`) iff every finite
  prefix `List.ofFn (fun i : Fin k => x i)` lies in `T`.
- `Q1 := {Σ : Set (List ℕ) // IsQ1 Σ}` and `Q2 := {Π : Set (List ℕ) // IsQ2 Π}`.
- `W A (Σ, Π)` means every play compatible with both `Σ` and `Π` lies in `A`;
  `L A (Σ, Π)` means every such play lies in `Aᶜ`.
- `box1`, `box2`, `dia1`, `dia2` are the Kripke modalities for `→₁` and `→₂`.

Not stated here: Borel determinacy itself, modal axiomatizations, or the rest of the
question body after `P = {w, ...}`.

Credit: @yhay81
-/

namespace OMA.S_mo_396109

/-- A quasistrategy for player 1 on `ω` (player 1 moves at even lengths). -/
def IsQ1 (S : Set (List ℕ)) : Prop :=
  [] ∈ S ∧
  (∀ s t : List ℕ, t <+: s → s ∈ S → t ∈ S) ∧
  (∀ s ∈ S, s.length % 2 = 0 → ∃ n : ℕ, s ++ [n] ∈ S) ∧
  (∀ s ∈ S, s.length % 2 = 1 → ∀ n : ℕ, s ++ [n] ∈ S)

/-- A quasistrategy for player 2 on `ω` (player 2 moves at odd lengths). -/
def IsQ2 (P : Set (List ℕ)) : Prop :=
  [] ∈ P ∧
  (∀ s t : List ℕ, t <+: s → s ∈ P → t ∈ P) ∧
  (∀ s ∈ P, s.length % 2 = 0 → ∀ n : ℕ, s ++ [n] ∈ P) ∧
  (∀ s ∈ P, s.length % 2 = 1 → ∃ n : ℕ, s ++ [n] ∈ P)

/-- Type of player 1 quasistrategies. -/
abbrev Q1 : Type := {S : Set (List ℕ) // IsQ1 S}

/-- Type of player 2 quasistrategies. -/
abbrev Q2 : Type := {P : Set (List ℕ) // IsQ2 P}

/-- Infinite play `x : ℕ → ℕ` is compatible with tree `T`. -/
def InBody (T : Set (List ℕ)) (x : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, List.ofFn (fun i : Fin k => x i) ∈ T

/-- Winning atom `w`: player 1 wins every play compatible with `(Σ, Π)`. -/
def W (A : Set (ℕ → ℕ)) (p : Q1 × Q2) : Prop :=
  ∀ x : ℕ → ℕ, InBody p.1.val x → InBody p.2.val x → x ∈ A

/-- Losing atom `l`: player 2 wins every play compatible with `(Σ, Π)`. -/
def L (A : Set (ℕ → ℕ)) (p : Q1 × Q2) : Prop :=
  ∀ x : ℕ → ℕ, InBody p.1.val x → InBody p.2.val x → x ∉ A

/-- Modality `□₁` along `(Σ, Π) →₁ (Σ', Π)`. -/
def box1 (φ : Q1 × Q2 → Prop) (p : Q1 × Q2) : Prop :=
  ∀ S' : Q1, S'.val ⊆ p.1.val → φ (S', p.2)

/-- Modality `□₂` along `(Σ, Π) →₂ (Σ, Π')`. -/
def box2 (φ : Q1 × Q2 → Prop) (p : Q1 × Q2) : Prop :=
  ∀ P' : Q2, P'.val ⊆ p.2.val → φ (p.1, P')

/-- Modality `◇₁` along `(Σ, Π) →₁ (Σ', Π)`. -/
def dia1 (φ : Q1 × Q2 → Prop) (p : Q1 × Q2) : Prop :=
  ∃ S' : Q1, S'.val ⊆ p.1.val ∧ φ (S', p.2)

/-- Modality `◇₂` along `(Σ, Π) →₂ (Σ, Π')`. -/
def dia2 (φ : Q1 × Q2 → Prop) (p : Q1 × Q2) : Prop :=
  ∃ P' : Q2, P'.val ⊆ p.2.val ∧ φ (p.1, P')

/-- For every payoff set `A` and pair of quasistrategies `p = (Σ, Π)`:
`w ↔ □₁□₂ w`, `l ↔ □₁□₂ ¬w`, and `◇₁ w ∨ ◇₂ l` for the complementary payoff `Aᶜ`
is equivalent to `◇₁ l ∨ ◇₂ w` for `A`. -/
theorem main :
    ∀ (A : Set (ℕ → ℕ)) (p : Q1 × Q2),
      (W A p ↔ box1 (box2 (W A)) p) ∧
      (L A p ↔ box1 (box2 (fun q => ¬ W A q)) p) ∧
      ((dia1 (W Aᶜ) p ∨ dia2 (L Aᶜ) p) ↔ (dia1 (L A) p ∨ dia2 (W A) p)) := by
  sorry

end OMA.S_mo_396109
