import Mathlib

/-!
# Dedekind zeta on the line of real part one

Source <https://mathoverflow.net/questions/366361>

The concrete estimate proposed in the question is
\(\zeta_K(1+it)=o(\log t)\) for each fixed number field \(K\) as
\(t\) tends to positive infinity. The little-o relation compares the
complex modulus to the real logarithm and permits dependence on \(K\).

The continuation \(Z\) is holomorphic away from \(1\) and agrees with
Mathlib's Dirichlet series on \(\operatorname{Re}(s)>1\). This
identifies the values on the line by analytic continuation. The value
at \(s=1\) is immaterial to the estimate at positive infinity.
-/

namespace OMA.S_mo_366361

open Filter
open scoped Asymptotics

universe u

theorem main :
    ∀ (K : Type u) [Field K] [NumberField K],
      ∃ Z : ℂ → ℂ,
        DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
        (∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
        (fun t : ℝ => Z (1 + (t : ℂ) * Complex.I)) =o[atTop] Real.log := by
  sorry

end OMA.S_mo_366361
