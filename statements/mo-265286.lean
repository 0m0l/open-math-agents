import Mathlib

namespace OMA.S_mo_265286

universe u v

/--
The algebraically closed base field case of Lang's corollary, as asked by
user223794 at https://mathoverflow.net/questions/265286.

Over a function field F in k variables over an algebraically closed field K,
r polynomials in n variables of degrees dᵢ with zero constant term have a common
zero in Fⁿ with at least one nonzero coordinate if n exceeds the sum of dᵢ^k.

In the opening sentence of the corollary, a function field in k variables
over K means a finitely generated field extension of transcendence degree k.
For field extensions, `Algebra.EssFiniteType K F` expresses finite generation
as a field extension.
In the next sentence, Fin r indexes the displayed list of polynomials and
Fin n indexes their variables. Degrees dᵢ are total degrees. The phrase
*of degrees dᵢ* gives each polynomial a natural-number degree, so each is
nonzero. *Without constant term* means that its constant coefficient vanishes.
The conclusion's *non-trivial common zero* means a tuple over F other than
the zero tuple.

Not stated here: The finite-base-field case and its deduction using Chevalley's
theorem, which the post asks about as its second part.

Numerical controls used integer coordinates from −2 to 2 for k = 0.
For x² + y, the degree bound was 1 < 2 and the grid contained nonzero roots.
For the system x = y = 0, the bound was 2 = 2 and the grid had only the origin
as a common zero. For k = 1 and degrees 2 and 1, the bound was 3 < 4.
For the system x₁² + x₂ − t*x₃ = x₃ − x₄ = 0 over ℂ(t), the tuple
(t, t − t², 1, 1) was checked against both equations at integers t from −2 to 2.
-/
theorem main :
    ∀ (K : Type u) (F : Type v) [Field K] [IsAlgClosed K]
    [Field F] [Algebra K F] [Algebra.EssFiniteType K F]
    (k n r : ℕ) (htrdeg : Algebra.trdeg K F = (k : Cardinal))
    (f : Fin r → MvPolynomial (Fin n) F) (d : Fin r → ℕ)
    (hnonzero : ∀ i, f i ≠ 0)
    (hdegree : ∀ i, (f i).totalDegree = d i)
    (hconstant : ∀ i, MvPolynomial.constantCoeff (f i) = 0)
    (hbound : (∑ i, d i ^ k) < n),
    ∃ x : Fin n → F, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 := by
  sorry

end OMA.S_mo_265286
