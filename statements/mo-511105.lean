import Mathlib

/-!
# Whether the following analytic variety is trivial or not
Source: https://mathoverflow.net/questions/511105

The question asks whether the set of complex triples satisfying
`sin (x + y) = z`, `sin (x + z) = y`, and `sin (y + z) = x` is discrete.
The answer is yes. The set in the theorem consists of all such triples, and
Mathlib's `IsDiscrete` means that its induced topology is discrete.

The two comments on the question discuss the tangent space and the Jacobian
determinant. They leave discreteness unresolved. No prior proof of this
specific result was found.
-/

namespace OMA.S_mo_511105

theorem main :
    IsDiscrete {p : ℂ × ℂ × ℂ |
      Complex.sin (p.1 + p.2.1) = p.2.2 ∧
      Complex.sin (p.1 + p.2.2) = p.2.1 ∧
      Complex.sin (p.2.1 + p.2.2) = p.1} := by
  sorry

end OMA.S_mo_511105
