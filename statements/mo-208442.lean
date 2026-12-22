import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Geometric interpretation of Schmidt rank

Source: https://mathoverflow.net/questions/208442 (question body, unanswered).
Credit: @yhay81

While discussing the Schmidt rank of homogeneous polynomials `f ∈ k[x₁, …, xₙ]`, the question
remarks that a form has Schmidt rank 1 iff it is reducible, and notes that binary forms (`n = 2`)
are always reducible over an algebraically closed field.

We state this factorization property for every algebraically closed field `k`, every degree
`d ≥ 2`, and every binary form `f : MvPolynomial (Fin 2) k` that is homogeneous of degree `d`:
`f` splits as `f = u * v` where `u` is a linear form (`u.IsHomogeneous 1`) and `v` is a form of
degree `d - 1` (`v.IsHomogeneous (d - 1)`).

Not stated here: Schmidt rank `h_k(f)` for `n ≥ 3`, generic irreducibility for `n ≥ 3`, or the
open question on a geometric interpretation via Hilbert schemes.
-/

namespace OMA.S_mo_208442

/-- Over an algebraically closed field `k`, every binary form of degree `d ≥ 2` factors as the
product of a linear form and a form of degree `d - 1`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (d : ℕ), 2 ≤ d →
      ∀ f : MvPolynomial (Fin 2) k, f.IsHomogeneous d →
        ∃ u v : MvPolynomial (Fin 2) k,
          u.IsHomogeneous 1 ∧ v.IsHomogeneous (d - 1) ∧ f = u * v := by
  sorry

end OMA.S_mo_208442
