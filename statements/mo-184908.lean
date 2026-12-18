import Mathlib

/-!
# Bounds for coloring minimum-distance graphs

Source: https://mathoverflow.net/questions/184908
Credit: @romechenko

Scale the minimum allowed distance to one. The upper bound is one plus
the one-sided kissing number, using an exposed vertex in each remaining
finite configuration. The generalized quadrangle family in Hao Chen's
answer at https://mathoverflow.net/a/17999 gives the explicit lower
bound in the second conjunct. These bounds leave the source's question
about polynomial versus exponential growth open.
-/

namespace OMA.S_mo_184908

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Separated {d n : ℕ} (x : Fin n → Point d) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)

def contactGraph {d n : ℕ} (x : Fin n → Point d) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dist (x i) (x j) = 1
  symm.symm _ _ h := ⟨h.1.symm, (dist_comm _ _).trans h.2⟩
  loopless.irrefl _ h := h.1 rfl

def BoundsHemisphere (d m : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Point d) (u : Point d), u ≠ 0 →
    Separated x → (∀ i, ‖x i‖ = 1 ∧ 0 ≤ ∑ j, u j * x i j) → n ≤ m

theorem main :
    (∀ d m : ℕ, 0 < d → BoundsHemisphere d m →
      ∀ (n : ℕ) (x : Fin n → Point d), Separated x →
        (contactGraph x).Colorable (m + 1)) ∧
    (∀ q : ℕ, IsPrimePow q →
      ∃ x : Fin ((q ^ 3 + 1) * (q + 1)) → Point (q ^ 3 - q ^ 2 + q),
        Separated x ∧
          (contactGraph x).chromaticNumber = ((q ^ 3 + 1 : ℕ) : ℕ∞)) := by
  sorry

end OMA.S_mo_184908
