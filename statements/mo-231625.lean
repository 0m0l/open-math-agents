import Mathlib

/-!
# A critical fixed point in a minimal self-similar structure
Source: https://mathoverflow.net/questions/231625

The edited question asks whether a fixed point can lie in the critical set of a
minimal self-similar structure. The answer is yes. Split the unit right triangle
into four half-scale triangles and bisect the triangle at the origin. Two of
the resulting affine contractions both fix the origin. The statement requires
continuous injective maps, a continuous surjective coding map and the coding
identities. Minimality is expressed by Kigami's Analysis on Fractals,
Theorem 1.3.8 (Mi2), requiring a point in each word image outside all
competing images of that length. Each map has exactly one fixed point, and
one of those points belongs to two distinct first-level images. The page
gives an example without minimality and does not answer the edited question.
-/

namespace OMA.S_mo_231625

def wordMap {X S : Type*} (F : S → X → X) : List S → X → X
  | [] => id
  | i :: w => F i ∘ wordMap F w

def prepend {S : Type*} (i : S) (s : ℕ → S) : ℕ → S
  | 0 => i
  | n + 1 => s n

theorem main :
    ∃ (K : Set (ℝ × ℝ)) (m : ℕ) (F : Fin m → K → K) (π : (ℕ → Fin m) → K),
      IsCompact K ∧
      (∀ i, Continuous (F i) ∧ Function.Injective (F i) ∧ ∃! p, F i p = p) ∧
      Continuous π ∧ Function.Surjective π ∧
      (∀ i s, π (prepend i s) = F i (π s)) ∧
      (∀ w : List (Fin m), ∃ x ∈ Set.range (wordMap F w),
        ∀ v : List (Fin m), v.length = w.length → v ≠ w →
          x ∉ Set.range (wordMap F v)) ∧
      (∃ (i j k : Fin m) (p : K), i ≠ j ∧
        p ∈ Set.range (F i) ∧ p ∈ Set.range (F j) ∧ F k p = p) := by
  sorry

end OMA.S_mo_231625
