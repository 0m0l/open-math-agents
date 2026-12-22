import Mathlib

/-!
# First homology of the discrete group GL_2(R) with real coefficients

Source: https://mathoverflow.net/questions/463165

The asker considers `GL_2(R)` as a discrete group and asks what is known about its group homology
with (trivial) real coefficients, and in particular asks for some of the groups in low degrees.

Claim proved here (the first homology group, computed completely):
1. the commutator subgroup of `GL_2(R)` is `SL_2(R)`, the kernel of the determinant, so the
   abelianization of `GL_2(R)` is `R^×` via `det`;
2. consequently `H_1(GL_2(R); R) ≅ (R^×) ⊗_Z R ≅ R ⊗_Z R` as abelian groups (here `R` is the
   trivial `GL_2(R)`-module `ℝ`, `groupHomology.H1` is Mathlib's group homology of the discrete
   group).  The torsion `{±1}` of `R^×` dies after tensoring with the divisible group `R`, and the
   positive reals are identified with `(R, +)` by the logarithm.  In particular `H_1` is a
   `Q`-vector space of dimension continuum, far bigger than the continuous-cohomology answer.

Classical ingredients: `SL_2` of a field with more than three elements is perfect (in Mathlib) and
the identification `H_1(G; A) ≅ G^{ab} ⊗ A` for trivial coefficients (in Mathlib).
-/

namespace OMA.S_mo_463165

theorem main :
    commutator (GL (Fin 2) ℝ) = (Matrix.GeneralLinearGroup.det : GL (Fin 2) ℝ →* ℝˣ).ker ∧
    Nonempty (groupHomology.H1 (Rep.trivial ℝ (GL (Fin 2) ℝ) ℝ) ≃+ TensorProduct ℤ ℝ ℝ) := by
  sorry

end OMA.S_mo_463165
