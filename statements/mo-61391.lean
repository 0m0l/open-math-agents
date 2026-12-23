import Mathlib

/-!
# Zipper action of a discrete group

Source: https://mathoverflow.net/questions/61391
Credit: @lightsmite

Question (Kate Juschenko, MathOverflow 61391, 2011-04-12): "A discrete group `Γ` has zipper action
if there is a set `X` and an action of `Γ` on `X` (say left-action) and a subset `Z ⊆ X` such that
for every `g ∈ Γ`: `|gZ Δ Z| < ∞`; for every `r > 0` the set `{g ∈ Γ : |gZ Δ Z| ≤ r}` is finite.
Is it true that if `Γ` has zipper action then `Γ` is sofic?" (The post refers to Pestov's survey
arXiv:0804.3968 for the definition of sofic groups.) The question has no answers on MathOverflow.

Formalization notes:
* `main` states the affirmative alternative. No `answer(...)` is used.
* "Discrete group" is an arbitrary group `Γ`; `X` is any type with a `MulAction Γ X`, and
  `gZ = g • Z` is the pointwise image. `|gZ Δ Z|` is `Set.ncard` of the symmetric difference, which
  is the true cardinality because the first condition makes that set finite. Since cardinalities
  are natural numbers and the sets `{g : |gZ Δ Z| ≤ r}` grow with `r`, "for every real `r > 0`" is
  equivalent to "for every `r : ℕ`", which is what is written.
* Sofic (the standard definition, as in Pestov's survey, with the map defined on all of `Γ`): for
  every finite `F ⊆ Γ` and every `ε > 0` there are `n` and a map `φ : Γ → Sym(n)` that is
  `ε`-multiplicative on `F` (`d(φ(gh), φ(g)φ(h)) < ε` for `g, h ∈ F`) and `ε`-free on `F`
  (`d(φ(g), 1) > 1 - ε` for `1 ≠ g ∈ F`), where `d` is the normalized Hamming distance
  `d(σ, τ) = #{i : σ i ≠ τ i} / n` on `Equiv.Perm (Fin n)`.
* Groups and the set `X` live in `Type`.
* Sanity check: `ℤ` acting on itself by translation with `Z = ℕ` has `|(g + ℕ) Δ ℕ| = |g|`
  (checked numerically for `|g| ≤ 50`), so it is a zipper action, and `ℤ` is sofic (amenable).
-/

namespace OMA.S_mo_61391

open scoped Pointwise symmDiff

/-- Normalized Hamming distance between two permutations of `Fin n`. -/
noncomputable def permDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n

/-- `Γ` is sofic: every finite subset admits an `ε`-multiplicative, `ε`-free map into a finite
symmetric group, for every `ε > 0`. -/
def IsSofic (Γ : Type*) [Group Γ] : Prop :=
  ∀ (F : Finset Γ) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (φ : Γ → Equiv.Perm (Fin n)),
    (∀ g ∈ F, ∀ h ∈ F, permDist (φ (g * h)) (φ g * φ h) < ε) ∧
    (∀ g ∈ F, g ≠ 1 → 1 - ε < permDist (φ g) 1)

/-- `Γ` has a zipper action: an action on some `X` with a subset `Z` such that every `gZ Δ Z` is
finite and only finitely many `g` have `|gZ Δ Z| ≤ r`, for each `r`. -/
def HasZipperAction (Γ : Type) [Group Γ] : Prop :=
  ∃ (X : Type) (_ : MulAction Γ X) (Z : Set X),
    (∀ g : Γ, ((g • Z) ∆ Z).Finite) ∧
    ∀ r : ℕ, {g : Γ | ((g • Z) ∆ Z).ncard ≤ r}.Finite

theorem main : ∀ (Γ : Type) [Group Γ], HasZipperAction Γ → IsSofic Γ := by
  sorry

end OMA.S_mo_61391
