import Mathlib

/-!
# A rational basis whose simplicial cone contains a pointed closed cone (Hu-Keel Cox ring condition)
Source: https://mathoverflow.net/questions/418655
The asker asks why the Hu-Keel definition of the Cox ring requires a basis `L_1,...,L_k` of
`Pic(X)_Q` such that (the cone spanned by) the `L_i` contains the closure of the effective cone,
and whether such a basis can always be found.  Inside `Pic(X)_R = R^k` (with its rational structure
`Pic(X)_Q = Q^k`), the closure `C` of the effective cone is a closed convex cone containing no
line (for a projective variety).  Claim: for every such cone `C` there is a basis of `R^k`
consisting of rational vectors (so a basis of `Pic(X)_Q`) such that every element of `C` is a
nonnegative combination of the basis vectors.  So the required basis always exists; "affine hull"
has to be read as the cone (nonnegative span) of the basis, the simplicial cone it generates.
-/

namespace OMA.S_mo_418655

theorem main : ∀ (k : ℕ) (C : Set (Fin k → ℝ)), IsClosed C → Convex ℝ C →
    (∀ c : ℝ, 0 ≤ c → ∀ x ∈ C, c • x ∈ C) → (∀ x, x ∈ C → -x ∈ C → x = 0) →
    ∃ b : Fin k → (Fin k → ℝ), LinearIndependent ℝ b ∧ (∀ i j, ∃ q : ℚ, b i j = q) ∧
      ∀ x ∈ C, ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • b i := by
  sorry

end OMA.S_mo_418655
