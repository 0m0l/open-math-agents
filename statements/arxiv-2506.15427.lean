import Mathlib

/-!
# The period of a Laurent polynomial after shifting by a constant

Source: https://arxiv.org/abs/2506.15427, Lemma "period after shifting constants" (Yang He and
Artan Sheshmani, "Geography of Landau-Ginzburg models and threefold syzygies"), in the subsection
"Period of Laurent polynomials".

The paper defines the period of a Laurent polynomial f as the formal power series
P_f(t) = Σ_{d ≥ 0} c(f^d) t^d / d!, where c(g) is the constant term of g, and the lemma states:
for every Laurent polynomial f and every a ∈ ℂ, P_{f+a}(t) = e^{at} P_f(t).

Conventions: Laurent polynomials in n variables over ℂ are AddMonoidAlgebra ℂ (Fin n → ℤ)
(exponent vectors in ℤ^n); the constant term of g is its coefficient (g.coeff 0) at the zero exponent;
the constant a is algebraMap ℂ _ a; e^{at} is the power series Σ_i a^i t^i / i!. The statement
holds for every number n of variables.

Credit: @yhay81

Not stated: the regularized period, invariance of the period under mutations, and the paper's
results on Landau-Ginzburg models.
-/

namespace OMA.S_arxiv_2506_15427

/-- The period P_f(t) = Σ_d c(f^d) t^d / d! of a Laurent polynomial f. -/
noncomputable def period {n : ℕ} (f : AddMonoidAlgebra ℂ (Fin n → ℤ)) : PowerSeries ℂ :=
  PowerSeries.mk fun d => (f ^ d).coeff 0 / (d.factorial : ℂ)

theorem main : ∀ (n : ℕ) (f : AddMonoidAlgebra ℂ (Fin n → ℤ)) (a : ℂ),
    period (f + algebraMap ℂ (AddMonoidAlgebra ℂ (Fin n → ℤ)) a) =
      PowerSeries.mk (fun i => a ^ i / (i.factorial : ℂ)) * period f := by
  sorry

end OMA.S_arxiv_2506_15427
