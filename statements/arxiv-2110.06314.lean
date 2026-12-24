import Mathlib

/-!
# Cone Ultrafilter, `ω₂`-Completeness, and Superfineness on `P_{ω₂}(λ)`

Source: https://arxiv.org/abs/2110.06314
Grigor Sargsyan, *An inner model theoretic proof of Becker's theorem* (`Omega_2-sc.tex`),
Section 2 (`cor 2`, definition of `μ(A, λ)`, Lemma `completeness`) and Section 3
(Proposition `fines`, Corollary on `< Θ`-strong compactness).

What is stated:
Let `α : Type` represent an ordinal `λ`, and define
`Pomega2 α := {X : Set α // Cardinal.mk X < Cardinal.aleph 2}` (representing `𝒫_{ω₂}(λ)`).
Let `(D : Type)` be a nonempty directed preorder (representing the `S`-degrees under `≤_S`),
`GenExt : D → D → Prop` an abstract generic-extension relation, `RCode : Type` a type of
reals/codes, `Code : Set RCode`, `L : D → Set RCode` (representing `L[S, d]`) with
`∀ d, Cardinal.mk (L d) ≤ Cardinal.aleph 1`, and `c : RCode → α`.
1. (Membership of `B_d` in `𝒫_{ω₂}(λ)`.) Defining `Bset Code L c d := c '' (Code ∩ L d)`,
   we have `Cardinal.mk (Bset Code L c d) < Cardinal.aleph 2`, yielding a map
   `B : D → Pomega2 α`.
2. (Cone ultrafilter.) If `ConeMem B E := ∃ d₀, ∀ d, d₀ ≤ d → B d ∈ E` satisfies the
   Martin cone dichotomy `∀ E, ConeMem B E ∨ ConeMem B Eᶜ`, then `ConeMem B` is realized
   by a unique `U : Ultrafilter (Pomega2 α)` (`∀ E, E ∈ U ↔ ConeMem B E`).
3. (Lemma `completeness`, abstract Coding-Lemma reduction.) Assuming Corollary `cor 2`
   (`∀ d u, GenExt d u → B u = B d`), if a family `E : ι → Set (Pomega2 α)` admits a
   base degree `y : D` and witness sets `W : ι → Set D` such that every `z ∈ W ξ` is a
   cone base for `E ξ` and every `d ≥ y` has a generic extension `u` above some `z ∈ W ξ`
   for each `ξ : ι`, then `⋂ ξ, E ξ ∈ U`.
4. (Proposition `fines`, abstract Coding-Lemma reduction.) Given `S₀ : Pomega2 α`, if
   there exist `y : D` and `W : S₀.1 → Set RCode` with `∀ a z, z ∈ W a → z ∈ Code ∧ c z = a.1`
   and `∀ d, y ≤ d → ∀ a : S₀.1, ∃ u, GenExt d u ∧ ∃ z ∈ W a, z ∈ L u`, then
   `{X : Pomega2 α | S₀.1 ⊆ X.1} ∈ U`.
5. (Superfineness from `ω₂`-completeness + fineness, and non-principality.) Any
   `U : Ultrafilter (Pomega2 α)` closed under intersections indexed by types of cardinality
   `< ℵ₂` and containing every singleton-membership set `{X | a ∈ X.1}` is superfine
   (`∀ S₀ : Pomega2 α, {X | S₀.1 ⊆ X.1} ∈ U`). Moreover, if `Cardinal.aleph 2 ≤ Cardinal.mk α`,
   every superfine ultrafilter on `Pomega2 α` is non-principal (`∀ X₀, ({X₀} : Set _) ∉ U`).

Not stated:
- `AD`, `V = L(ℝ)`, Turing / `S`-cone determinacy, the Moschovakis Coding Lemma,
  suitable premice, `Σ¹₂` absoluteness, generic comparisons (Lemma `generic comparisons`),
  the derivation of Corollary `cor 2`, ordinal definability of `μ(A, λ)`, and Becker's
  theorem on `δ̃²₁`-supercompactness of `ω₂`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2110_06314

abbrev Pomega2 (α : Type) : Type :=
  {X : Set α // Cardinal.mk X < Cardinal.aleph 2}

def Bset {RCode α D : Type} (Code : Set RCode) (L : D → Set RCode) (c : RCode → α) (d : D) :
    Set α :=
  c '' (Code ∩ L d)

def ConeMem {D β : Type} [Preorder D] (B : D → β) (E : Set β) : Prop :=
  ∃ d₀ : D, ∀ d : D, d₀ ≤ d → B d ∈ E

def IsOmega2Complete {α : Type} (U : Ultrafilter (Pomega2 α)) : Prop :=
  ∀ (ι : Type), Cardinal.mk ι < Cardinal.aleph 2 →
    ∀ E : ι → Set (Pomega2 α), (∀ i, E i ∈ U) → (⋂ i, E i) ∈ U

def IsSuperfine {α : Type} (U : Ultrafilter (Pomega2 α)) : Prop :=
  ∀ S₀ : Pomega2 α, {X : Pomega2 α | S₀.1 ⊆ X.1} ∈ U

def MainClaim : Prop :=
  (∀ (α RCode D : Type) [Preorder D] [Nonempty D] [IsDirected D (· ≤ ·)]
      (GenExt : D → D → Prop) (Code : Set RCode) (L : D → Set RCode) (c : RCode → α)
      (hcard : ∀ d : D, Cardinal.mk (L d) ≤ Cardinal.aleph 1),
      ∃ hBcard : ∀ d : D, Cardinal.mk (Bset Code L c d) < Cardinal.aleph 2,
        let B : D → Pomega2 α := fun d => ⟨Bset Code L c d, hBcard d⟩
        (∀ d u : D, GenExt d u → B u = B d) →
        (∀ E : Set (Pomega2 α), ConeMem B E ∨ ConeMem B Eᶜ) →
        ∃! U : Ultrafilter (Pomega2 α),
          (∀ E : Set (Pomega2 α), E ∈ U ↔ ConeMem B E) ∧
          (∀ (ι : Type) (E : ι → Set (Pomega2 α)) (y : D) (W : ι → Set D),
            (∀ ξ z, z ∈ W ξ → ∀ d, z ≤ d → B d ∈ E ξ) →
            (∀ d, y ≤ d → ∀ ξ, ∃ u, GenExt d u ∧ ∃ z ∈ W ξ, z ≤ u) →
            (⋂ ξ, E ξ) ∈ U) ∧
          (∀ (S₀ : Pomega2 α) (y : D) (W : S₀.1 → Set RCode),
            (∀ a z, z ∈ W a → z ∈ Code ∧ c z = a.1) →
            (∀ d, y ≤ d → ∀ a : S₀.1, ∃ u, GenExt d u ∧ ∃ z ∈ W a, z ∈ L u) →
            {X : Pomega2 α | S₀.1 ⊆ X.1} ∈ U)) ∧
  (∀ (α : Type) (U : Ultrafilter (Pomega2 α)),
      IsOmega2Complete U →
      (∀ a : α, {X : Pomega2 α | a ∈ X.1} ∈ U) →
      IsSuperfine U) ∧
  (∀ (α : Type) (U : Ultrafilter (Pomega2 α)),
      Cardinal.aleph 2 ≤ Cardinal.mk α →
      IsSuperfine U →
      ∀ X₀ : Pomega2 α, ({X₀} : Set (Pomega2 α)) ∉ U)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2110_06314
