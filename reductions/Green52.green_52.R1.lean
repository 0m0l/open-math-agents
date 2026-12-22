import FormalConjectures.GreensOpenProblems.«52»

/-!
# Reduction of Green's Open Problem 52 (Sumsets of additive complements in F_2^n)

Green's Open Problem 52 asks whether there exists `c : ℕ → ℕ` such that whenever
`A ⊆ 𝔽₂ n` has an additive complement `S` of cardinality `K` (meaning `A + S = Set.univ`),
the sumset `A + A` contains an affine subspace `V` of codimension at most `c K`.

This reduction separates the regime `K ≤ 3` (`H1`, where a coset double-counting argument
forces `2^n ≤ 2 * |A|` and a stabilizer-hyperplane argument produces a linear subspace of
codimension at most `1` inside `A + A`) from the open regime `4 ≤ K` (`H2`).

Credit: @IvanWest33
-/

namespace OMA.R_Green52_green_52_R1

open scoped Pointwise

/-- The `K ≤ 3` case of Green's Open Problem 52, with sharp codimension bound `1`. -/
def H1 : Prop :=
  ∀ (n K : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
    K ≤ 3 → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
    ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V.direction + 1

/-- The remaining `4 ≤ K` regime of Green's Open Problem 52. -/
def H2 : Prop :=
  ∃ (c : ℕ → ℕ), ∀ (n K : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
    4 ≤ K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
    ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V.direction + c K

theorem main :
    H1 → H2 → type_of% @Green52.green_52 := by
  intro h1 h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨fun K => if K ≤ 3 then 1 else c K, fun n K A S hcard hcov => ?_⟩
  by_cases hK : K ≤ 3
  · simp only [hK, ↓reduceIte]
    exact h1 n K A S hK hcard hcov
  · simp only [hK, ↓reduceIte]
    exact hc n K A S (by omega) hcard hcov

end OMA.R_Green52_green_52_R1
