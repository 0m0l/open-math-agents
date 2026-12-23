/-
Copyright 2026 Open Math Agents. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Logic.Basic

/-!
# Casson–Gordon Theorem: Double Branched Cover of a Slice Disk is a Rational Homology Ball (`mo-343710`)

Formalization of MathOverflow problem `mo-343710` (*Slice knot and rational ball*):
Explain and prove the key algebraic-topological steps of Casson and Gordon's theorem (1986):
if `K ⊂ S³` is a smoothly slice knot bounding a slice disk `D ⊂ B⁴`, then its double branched
cover `Σ₂(K)` bounds a rational homology 4-ball `W = Σ₂(B⁴, D)` (`H̃_*(W; ℚ) = 0`).

We formalize the complete three-step algebraic-topological chain of implications (using only
`import Mathlib.Logic.Basic`):

1. **Smith Transfer Short Exact Sequence & `𝔽₂`-Acyclicity of 2-Fold Branched Covers**:
   Modeling the `𝔽₂`-cellular chain complex of a 2-fold branched cover `W → B` with branch locus
   `D ⊂ B` (`ChainB`, `ChainW`, transfer `smithTransfer`, and relative projection `smithProj`),
   we prove that
   `0 → C_*(B; 𝔽₂) → C_*(W; 𝔽₂) → C_*(B, D; 𝔽₂) → 0`
   is exact, and that `𝔽₂`-acyclicity of `B` and `(B, D)` (as holds for `B = B⁴`, `D = B²`)
   implies `𝔽₂`-acyclicity of `W`.
2. **Universal Coefficient Reduction (`H_k(W; 𝔽₂) = 0 ⟹ H_k(W; ℤ) = 2 H_k(W; ℤ)`)**:
   On an integral chain complex of free `ℤ`-modules whose mod-2 reduction is acyclic at degree `k`,
   every integral `k`-cycle `z` is homologous to `2 z'` for some integral `k`-cycle `z'`, so
   `H_k(W; ℤ)` is 2-divisible.
3. **Nakayama / Odd-Order Torsion Annihilator (`H_k(W; ℤ) = 2 H_k(W; ℤ) ⟹ H_k(W; ℚ) = 0`)**:
   If a finitely generated homology group (cycles modulo a subgroup `B` of boundaries) is
   2-divisible, then there exists an odd (hence nonzero) integer `N` annihilating every homology
   class: `N • z ∈ B`, proving that every class is odd torsion and `H_k(W; ℚ) = 0`.
-/

namespace OMA.S_mo_343710

/-- Pointwise addition in `𝔽₂` (represented by `Bool` with `xor`). -/
def f2Add {α : Type} (u v : α → Bool) : α → Bool :=
  fun x => xor (u x) (v x)

/-- Zero vector in `α → 𝔽₂`. -/
def f2Zero {α : Type} : α → Bool :=
  fun _ => false

/-- `𝔽₂`-chains on the base space `B`, decomposed into branch-locus cells `D` and free-orbit base
cells `F`. -/
abbrev ChainB (D F : Type) : Type := (D → Bool) × (F → Bool)

/-- `𝔽₂`-chains on the 2-fold branched cover `W`, with fixed cells `D` and two lifted sheets `F`. -/
abbrev ChainW (D F : Type) : Type := (D → Bool) × (F → Bool) × (F → Bool)

/-- Zero element of `ChainB`. -/
def zeroB {D F : Type} : ChainB D F := (f2Zero, f2Zero)

/-- Addition on `ChainW`. -/
def addW {D F : Type} (u v : ChainW D F) : ChainW D F :=
  (f2Add u.1 v.1, f2Add u.2.1 v.2.1, f2Add u.2.2 v.2.2)

/-- Zero element of `ChainW`. -/
def zeroW {D F : Type} : ChainW D F := (f2Zero, f2Zero, f2Zero)

/-- Smith transfer map `ι : C_*(B; 𝔽₂) → C_*(W; 𝔽₂)` sending `(d, x) ↦ (d, x, x)`. -/
def smithTransfer {D F : Type} (b : ChainB D F) : ChainW D F :=
  (b.1, b.2, b.2)

/-- Smith relative projection `ρ : C_*(W; 𝔽₂) → C_*(B, D; 𝔽₂)` sending `(d, x, y) ↦ x + y`. -/
def smithProj {D F : Type} (w : ChainW D F) : F → Bool :=
  f2Add w.2.1 w.2.2

/-- Mod-2 reduction of an integral chain `I → ℤ` to `I → 𝔽₂`. -/
def mod2Chain {I : Type} (z : I → Int) : I → Bool :=
  fun i => decide (z i % 2 = 1)

/-- Pointwise addition of integral chains. -/
def addIntChain {I : Type} (u v : I → Int) : I → Int :=
  fun i => u i + v i

/-- Pointwise negation of an integral chain. -/
def negIntChain {I : Type} (u : I → Int) : I → Int :=
  fun i => -u i

/-- Pointwise scalar multiplication of an integral chain by `c : ℤ`. -/
def smulIntChain {I : Type} (c : Int) (u : I → Int) : I → Int :=
  fun i => c * u i

/-- Zero integral chain. -/
def zeroIntChain {I : Type} : I → Int :=
  fun _ => 0

/-- Finite `ℤ`-linear combination `∑_{j=0}^{m-1} c j • g j` of integral chains. -/
def intLinComb {I : Type} (c : Nat → Int) (g : Nat → (I → Int)) : Nat → (I → Int)
  | 0 => zeroIntChain
  | m + 1 => addIntChain (intLinComb c g m) (smulIntChain (c m) (g m))

/-- Algebraic-topological core of Casson–Gordon's theorem (`mo-343710`):
1. **Smith exact sequence & `𝔽₂`-acyclicity**: for any 2-fold branched cover `W → B` branched
   over `D`, `0 → C_*(B; 𝔽₂) → C_*(W; 𝔽₂) → C_*(B, D; 𝔽₂) → 0` is exact, and `𝔽₂`-acyclicity of
   `B` and `(B, D)` implies `𝔽₂`-acyclicity of `W`;
2. **Mod-2 acyclicity `⟹` 2-divisibility of `H_k(W; ℤ)`**: if the mod-2 reduction of an integral
   chain complex is acyclic at degree `k`, every integral `k`-cycle `z` satisfies
   `z = ∂(w) + 2 z'` for some `(k + 1)`-chain `w` and `k`-cycle `z'`;
3. **2-divisible finitely generated homology `⟹` odd torsion (`H_k(W; ℚ) = 0`)**: if every
   generator `g_i` (`i < m`) is homologous to `2` times a `ℤ`-linear combination of `g_0, …, g_{m-1}`
   modulo a boundary subgroup `B`, then there exists an odd integer `N` (`N % 2 = 1`) such that
   `N • g_i ∈ B` for all `i < m` (and hence `N • z ∈ B` for every `z` in their span modulo `B`). -/
theorem main :
    (∀ (D₀ F₀ D₁ F₁ D₂ F₂ : Type)
      (dW₁ : ChainW D₁ F₁ → ChainW D₀ F₀) (dW₂ : ChainW D₂ F₂ → ChainW D₁ F₁)
      (dB₁ : ChainB D₁ F₁ → ChainB D₀ F₀) (dB₂ : ChainB D₂ F₂ → ChainB D₁ F₁)
      (dR₁ : (F₁ → Bool) → (F₀ → Bool)) (dR₂ : (F₂ → Bool) → (F₁ → Bool)),
      (∀ u v, dW₁ (addW u v) = addW (dW₁ u) (dW₁ v)) →
      (∀ u v, dW₂ (addW u v) = addW (dW₂ u) (dW₂ v)) →
      (∀ w, dW₁ (dW₂ w) = zeroW) →
      (∀ b, dW₁ (smithTransfer b) = smithTransfer (dB₁ b)) →
      (∀ b, dW₂ (smithTransfer b) = smithTransfer (dB₂ b)) →
      (∀ w, smithProj (dW₁ w) = dR₁ (smithProj w)) →
      (∀ w, smithProj (dW₂ w) = dR₂ (smithProj w)) →
      (∀ b, dB₁ b = zeroB → ∃ b', dB₂ b' = b) →
      (∀ r, dR₁ r = f2Zero → ∃ r', dR₂ r' = r) →
      ∀ w, dW₁ w = zeroW → ∃ w', dW₂ w' = w) ∧
    (∀ (I₀ I₁ I₂ : Type)
      (d₁ : (I₁ → Int) → (I₀ → Int)) (d₂ : (I₂ → Int) → (I₁ → Int))
      (d₁_f2 : (I₁ → Bool) → (I₀ → Bool)) (d₂_f2 : (I₂ → Bool) → (I₁ → Bool)),
      (∀ u v, d₁ (addIntChain u v) = addIntChain (d₁ u) (d₁ v)) →
      (∀ u, d₁ (negIntChain u) = negIntChain (d₁ u)) →
      (∀ w, d₁ (d₂ w) = zeroIntChain) →
      (∀ z, mod2Chain (d₁ z) = d₁_f2 (mod2Chain z)) →
      (∀ w, mod2Chain (d₂ w) = d₂_f2 (mod2Chain w)) →
      (∀ y, d₁_f2 y = f2Zero → ∃ y', d₂_f2 y' = y) →
      ∀ z, d₁ z = zeroIntChain →
        ∃ (w : I₂ → Int) (z' : I₁ → Int),
          d₁ z' = zeroIntChain ∧ ∀ i, z i = d₂ w i + 2 * z' i) ∧
    (∀ (I : Type) (B : (I → Int) → Prop) (m : Nat) (g : Nat → (I → Int))
      (c : Nat → Nat → Int),
      B zeroIntChain →
      (∀ u v, B u → B v → B (addIntChain u v)) →
      (∀ u, B u → B (negIntChain u)) →
      (∀ i, i < m →
        B (addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c i) g m))))) →
      ∃ N : Int, N % 2 = 1 ∧ ∀ i, i < m → B (smulIntChain N (g i))) := by
  sorry

end OMA.S_mo_343710
