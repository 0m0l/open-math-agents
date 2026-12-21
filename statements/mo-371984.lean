import Mathlib

/-!
# Sobolev embedding if $p=3/2$, $n=3$ and $k=2$

Source: https://mathoverflow.net/questions/371984
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## Question
In the critical case $p = 3/2$, $n = 3$, $k = 2$ (so $1/p - k/n = 0$), the asker expects
$W^{2,3/2}(\mathbb{R}^3)$ to embed into something close to $L^\infty$ (as $W^{1,n} \subset BMO$)
and asks what it is exactly.

## Formalization
`ℝ³` is `EuclideanSpace ℝ (Fin 3)` with Lebesgue measure. The Sobolev norm is
$\|u\|_{W^{k,p}} = \sum_{j=0}^{k} \|D^j u\|_{L^p}$, with $D^j u$ the `j`-th Fréchet derivative
(`iteratedFDeriv`), an equivalent norm to the one with all partial derivatives.
A continuous embedding $W^{k,p}(\mathbb{R}^3) \subset X$ is stated as the a priori estimate
$\|u\|_X \le C \|u\|_{W^{k,p}}$ for all $u \in C_c^\infty(\mathbb{R}^3)$: $C_c^\infty$ is dense
in $W^{k,p}(\mathbb{R}^3)$, and by the closed graph theorem a set inclusion
$W^{k,p} \subset L^q$ (or $\subset W^{l,q}$) holds iff such an estimate holds.

The answer stated in `main`:
1. $W^{2,3/2}(\mathbb{R}^3) \subset W^{1,3}(\mathbb{R}^3)$ (hence $\subset BMO$ by the asker's
   own fact $W^{1,3}(\mathbb{R}^3) \subset BMO$);
2. for every $q \in [1, \infty]$: $W^{2,3/2}(\mathbb{R}^3) \subset L^q(\mathbb{R}^3)$ iff
   $3/2 \le q < \infty$. In particular the embedding into $L^\infty$ fails.
-/

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace OMA.S_mo_371984

/-- Euclidean space `ℝ³`; its `volume` is Lebesgue measure. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `u ∈ C_c^∞(ℝ³)`: `u` is smooth and compactly supported. -/
def IsTestFn (u : R3 → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u

/-- The Sobolev norm `‖u‖_{W^{k,p}(ℝ³)} = ∑_{j=0}^{k} ‖D^j u‖_{L^p(ℝ³)}`. -/
noncomputable def sobolevNorm (k : ℕ) (p : ℝ≥0∞) (u : R3 → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), eLpNorm (fun x => iteratedFDeriv ℝ j u x) p volume

/-- Continuous embedding `W^{k,p}(ℝ³) ⊂ W^{l,q}(ℝ³)`, as an estimate on `C_c^∞(ℝ³)`. -/
def SobolevEmbeds (k : ℕ) (p : ℝ≥0∞) (l : ℕ) (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ u : R3 → ℝ, IsTestFn u → sobolevNorm l q u ≤ C * sobolevNorm k p u

/-- Continuous embedding `W^{k,p}(ℝ³) ⊂ L^q(ℝ³)`, as an estimate on `C_c^∞(ℝ³)`. -/
def LebesgueEmbeds (k : ℕ) (p : ℝ≥0∞) (q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ u : R3 → ℝ, IsTestFn u → eLpNorm u q volume ≤ C * sobolevNorm k p u

/-- `W^{2,3/2}(ℝ³) ⊂ W^{1,3}(ℝ³)`, and `W^{2,3/2}(ℝ³) ⊂ L^q(ℝ³)` for `q ∈ [1, ∞]`
exactly when `3/2 ≤ q < ∞` (so not into `L^∞`). -/
theorem main :
    SobolevEmbeds 2 (3 / 2) 1 3 ∧
      ∀ q : ℝ≥0∞, 1 ≤ q → (LebesgueEmbeds 2 (3 / 2) q ↔ (3 / 2 ≤ q ∧ q ≠ ⊤)) := by
  sorry

end OMA.S_mo_371984
