import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Determinantal hypersurfaces as linear sections

Source: https://mathoverflow.net/questions/390994

Over an algebraically closed field `k` of characteristic `0`, an `n`-tuple `A` of `n × n` matrices
defines a degree-`n` determinantal hypersurface `V(det(∑ i, y_i A_i))` in `ℙ^{n-1}_k`. Pulling
back along an injective linear map `y = G x` (`G : Matrix (Fin n) (Fin r) k` of rank `r < n`)
gives the linear section cut out by `det(∑ j, x_j (∑ i, G_{ij} A_i))` in `ℙ^{r-1}_k`.

The conjecture asks whether, for `2 ≤ r < n`, there exists a fixed `n`-tuple `A` of invertible
`n × n` matrices over `k` such that every non-degenerate `r`-tuple `B` of `n × n` matrices in a
non-empty Zariski open subset gives a determinantal hypersurface arising as a linear section of
that of `A`.
-/

namespace OMA.S_mo_390994

/-- Two polynomials in `r` variables cut out the same projective vanishing locus in `ℙ^{r-1}(k)`. -/
def SameProjVanishingSet {k : Type*} [CommRing k] {r : ℕ}
    (f g : MvPolynomial (Fin r) k) : Prop :=
  ∀ x : Fin r → k, x ≠ 0 → (MvPolynomial.eval x f = 0 ↔ MvPolynomial.eval x g = 0)

/-- The homogeneous determinantal polynomial `det(∑ j, x_j M_j)` associated to an `m`-tuple `M` of
`n × n` matrices over `k`. -/
noncomputable def pencilDetPoly {k : Type*} [CommRing k] {n m : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) k) : MvPolynomial (Fin m) k :=
  (Matrix.of fun p q : Fin n =>
    ∑ j : Fin m, MvPolynomial.C (M j p q) * MvPolynomial.X j).det

/-- The restriction of an `n`-tuple `A` of `n × n` matrices along an `n × r` matrix `G`, giving
the `r`-tuple `j ↦ ∑ i, G_{ij} A_i`. -/
def restrictPencil {k : Type*} [CommRing k] {n r : ℕ}
    (A : Fin n → Matrix (Fin n) (Fin n) k) (G : Matrix (Fin n) (Fin r) k) :
    Fin r → Matrix (Fin n) (Fin n) k :=
  fun j => ∑ i : Fin n, G i j • A i

/-- The determinantal hypersurface of `B` in `ℙ^{r-1}(k)` is a linear section of the determinantal
hypersurface of `A` in `ℙ^{n-1}(k)` via some rank-`r` matrix `G`. -/
def IsDetLinearSection {k : Type*} [Field k] {n r : ℕ}
    (A : Fin n → Matrix (Fin n) (Fin n) k)
    (B : Fin r → Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ G : Matrix (Fin n) (Fin r) k,
    G.rank = r ∧ SameProjVanishingSet (pencilDetPoly B) (pencilDetPoly (restrictPencil A G))

/-- For any algebraically closed field `k` of characteristic `0` and `2 ≤ r < n`, there exists an
`n`-tuple `A` of invertible `n × n` matrices over `k` and a nonzero polynomial `P` in the entries
of an `r`-tuple `B` of `n × n` matrices such that whenever `P(B) ≠ 0` and `pencilDetPoly B ≠ 0`,
the determinantal hypersurface of `B` is a linear section of that of `A`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n r : ℕ),
      2 ≤ r → r < n →
      ∃ A : Fin n → Matrix (Fin n) (Fin n) k,
        (∀ i : Fin n, IsUnit (A i).det) ∧
        ∃ P : MvPolynomial (Fin r × Fin n × Fin n) k,
          P ≠ 0 ∧
          ∀ B : Fin r → Matrix (Fin n) (Fin n) k,
            MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) P ≠ 0 →
            pencilDetPoly B ≠ 0 →
            IsDetLinearSection A B := by
  sorry

end OMA.S_mo_390994
