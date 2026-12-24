import Mathlib

/-!
# Good Besicovitch/Kakeya sets in high dimension

Source: https://mathoverflow.net/questions/491104

For dimension `d ≥ 2` and width `δ > 0`, a `δ`-tube in `ℝ^d` is the image `R` of
`[0, 1] × [0, δ]^(d-1)` under an Euclidean isometry `f : ℝ^d ≃ᵢ ℝ^d`, and its
translate `R'` is the image of `[2, 3] × [0, δ]^(d-1)` under the same isometry.
Let `f_d(δ)` denote the infimum of `|⋃_i R_i| / ∑_i |R_i|` over all finite
nonempty collections of `δ`-tubes whose translates `R'_i` are pairwise disjoint.

The question asks for sharp upper bounds on `f_d(δ)` as `δ → 0⁺`, and in
particular whether for every `N` there exists `d` with `f_d(δ) = O(|log δ|^{-N})`.

The accepted answer (resolving the question via arXiv:2607.14824, Theorem 1.4)
gives the upper bound `f_d(δ) ≤ C / (log (1 / δ))^(d - 1)` for every `d ≥ 2`
and all sufficiently small `δ > 0`, which also implies the `∀ N, ∃ d` bound by
taking `d = N + 1`.
-/

open MeasureTheory Set
open scoped BigOperators

namespace OMA.S_mo_491104

/-- Euclidean `d`-space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The standard axis-aligned `δ`-tube `[0, 1] × [0, δ]^(d-1)` in `ℝ^d`. -/
def baseTube (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) : Set (Space d) :=
  {x | x ⟨0, by omega⟩ ∈ Icc (0 : ℝ) 1 ∧
    ∀ j : Fin d, j.val ≠ 0 → x j ∈ Icc (0 : ℝ) δ}

/-- The shifted copy `[2, 3] × [0, δ]^(d-1)` of the standard `δ`-tube. -/
def shiftedBaseTube (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) : Set (Space d) :=
  {x | x ⟨0, by omega⟩ ∈ Icc (2 : ℝ) 3 ∧
    ∀ j : Fin d, j.val ≠ 0 → x j ∈ Icc (0 : ℝ) δ}

/-- A `δ`-tube specified by an isometry of `ℝ^d`. -/
def tubeSet {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (f : Space d ≃ᵢ Space d) : Set (Space d) :=
  f '' baseTube d hd δ

/-- The corresponding translated tube `R' = f([2, 3] × [0, δ]^(d-1))`. -/
def shiftedTubeSet {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (f : Space d ≃ᵢ Space d) : Set (Space d) :=
  f '' shiftedBaseTube d hd δ

/-- For every dimension `d ≥ 2`, there exist `C > 0` and `δ₀ > 0` such that for
every `0 < δ < δ₀` there is a finite nonempty family of `δ`-tubes in `ℝ^d` with
pairwise disjoint translates `R'_i` satisfying
`vol(⋃_i R_i) ≤ (C / (log (1 / δ))^(d - 1)) * ∑_i vol(R_i)`. -/
theorem main :
    ∀ (d : ℕ) (hd : 2 ≤ d),
      ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          ∃ (m : ℕ) (f : Fin m → (Space d ≃ᵢ Space d)),
            0 < m ∧
            (∀ i j : Fin m, i ≠ j →
              Disjoint (shiftedTubeSet hd δ (f i)) (shiftedTubeSet hd δ (f j))) ∧
            volume (⋃ i : Fin m, tubeSet hd δ (f i)) ≤
              ENNReal.ofReal (C / (Real.log (1 / δ)) ^ (d - 1)) *
                ∑ i : Fin m, volume (tubeSet hd δ (f i)) := by
  sorry

end OMA.S_mo_491104
