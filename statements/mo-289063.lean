import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.PathConnected

/-!
# Periodic tilings of ℝ³ with arbitrarily many unique-position tiles in a fundamental domain

Source: https://mathoverflow.net/questions/289063
Related definition of "position": https://mathoverflow.net/questions/288945
Credit: @PianothShaveck

Following the author's definition in MO-288945, two congruent copies of a tile have the same
*position* if one is a translate of the other. In MO-289063, the author asks how many tiles can
occur in a fundamental domain of a periodic monohedral tiling when the fundamental domain contains
only one tile of each position—specifically asking this for ℝ² (comparing against 12) and for ℝ³
(comparing against 48, obtained by subdividing a truncated octahedron).

We formalize the ℝ³ question and show that the number of tiles in such a fundamental domain is
unbounded: for every N ≥ 1, there exists a compact convex rectangular box (brick) T ⊂ ℝ³ with
nonempty interior, a full-rank translation lattice Λ = ℤ v₀ + ℤ v₁ + ℤ v₂, and N Euclidean
isometries Φ₀, …, Φ_{N-1} of ℝ³ such that:
1. the Λ-translates of the N fundamental tiles Φ_m '' T cover ℝ³ and have pairwise disjoint
   interiors;
2. the fundamental domain ⋃ m, Φ_m '' T is path-connected; and
3. no two distinct fundamental tiles Φ_{m₁} '' T and Φ_{m₂} '' T are translates of each other
   (so the fundamental domain contains exactly one tile of each position occurring in the tiling).
-/

open scoped BigOperators

namespace OMA.S_mo_289063

/-- Euclidean 3-space ℝ³ with the standard L² metric. -/
abbrev R3 := WithLp 2 (Fin 3 → ℝ)

/-- Two subsets of ℝ³ have the same position if one is a translate of the other (MO-288945). -/
def SamePosition (A B : Set R3) : Prop :=
  ∃ v : R3, B = (fun x => x + v) '' A

/-- The closed axis-aligned rectangular box [-a/2, a/2] × [-b/2, b/2] × [0, c] in ℝ³. -/
def brick (a b c : ℝ) : Set R3 :=
  {p : R3 | |p 0| ≤ a / 2 ∧ |p 1| ≤ b / 2 ∧ 0 ≤ p 2 ∧ p 2 ≤ c}

/-- For every N ≥ 1, there exists a convex rectangular brick T in ℝ³ and a periodic tiling of ℝ³
by congruent copies of T with a full-rank lattice and a path-connected fundamental domain of N
tiles, all in pairwise distinct positions. -/
theorem main :
    ∀ N : ℕ, 1 ≤ N →
      ∃ (a b c : ℝ) (T : Set R3) (v : Fin 3 → R3) (Φ : Fin N → (R3 ≃ᵢ R3)),
        0 < a ∧ 0 < b ∧ 0 < c ∧
        T = brick a b c ∧
        IsCompact T ∧ Convex ℝ T ∧ (interior T).Nonempty ∧
        LinearIndependent ℝ v ∧
        (∀ x : R3, ∃ (m : Fin N) (z : Fin 3 → ℤ),
          x ∈ (fun p => p + ∑ i : Fin 3, (z i : ℝ) • v i) '' (Φ m '' T)) ∧
        (∀ (m₁ m₂ : Fin N) (z₁ z₂ : Fin 3 → ℤ),
          (interior ((fun p => p + ∑ i : Fin 3, (z₁ i : ℝ) • v i) '' (Φ m₁ '' T)) ∩
           interior ((fun p => p + ∑ i : Fin 3, (z₂ i : ℝ) • v i) '' (Φ m₂ '' T))).Nonempty →
          m₁ = m₂ ∧ z₁ = z₂) ∧
        IsPathConnected (⋃ m : Fin N, Φ m '' T) ∧
        (∀ m₁ m₂ : Fin N, SamePosition (Φ m₁ '' T) (Φ m₂ '' T) → m₁ = m₂) := by
  sorry

end OMA.S_mo_289063
