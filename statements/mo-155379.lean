import Mathlib

/-!
# First Fundamental Theorem for Alternating Group

Source: https://mathoverflow.net/questions/155379
Credit: @bufoproover

Let V be the standard complex n-dimensional permutation representation of the
alternating group A_n, let kV be the direct sum of k copies of V, and let S(kV)
be its symmetric algebra. What generates the invariant algebra S(kV)^{A_n}?
For S_n, polarizations of single-copy generators suffice; for A_n, the source
notes that polarizations generally generate a proper subalgebra. ([mathoverflow.net](https://mathoverflow.net/questions/155379/first-fundamental-theorem-for-alternating-group))

Here n and k range over the natural numbers, with a zero index range taken to
be empty. The variables x_{ij}, for 1 ≤ i ≤ n and 1 ≤ j ≤ k, are indexed in
Lean by Fin n × Fin k, starting at zero. An even permutation σ sends x_{ij}
to x_{σ(i),j}, using the same permutation in every copy.

The generating set consists of one orbit sum for each orbit of monomials of
total degree at most max(n, n(n−1)/2), including degree zero. Each distinct
monomial in an orbit contributes once, with coefficient one. Taking the set
of these sums over all bounded-degree monomials gives the same set as
choosing one representative per orbit. The claim is that their generated
ℂ-subalgebra equals the subalgebra fixed by every even permutation; minimality
is not required.
-/

namespace OMA.S_mo_155379

abbrev Poly (n k : ℕ) := MvPolynomial (Fin n × Fin k) ℂ

noncomputable def rowRename {n k : ℕ} (σ : alternatingGroup (Fin n)) :
    Poly n k →ₐ[ℂ] Poly n k :=
  MvPolynomial.rename (fun ij : Fin n × Fin k => (σ.val ij.1, ij.2))

noncomputable def rowAction (n k : ℕ) :
    MulSemiringAction (alternatingGroup (Fin n)) (Poly n k) where
  smul σ p := rowRename σ p
  one_smul p := by
    change (MvPolynomial.rename (id : Fin n × Fin k → Fin n × Fin k)) p = p
    exact MvPolynomial.rename_id_apply p
  mul_smul σ τ p := by
    change rowRename (σ * τ) p = rowRename σ (rowRename τ p)
    simp only [rowRename, MvPolynomial.rename_rename] <;> rfl
  smul_zero σ := map_zero (rowRename (k := k) σ)
  smul_add σ p q := map_add (rowRename (k := k) σ) p q
  smul_one σ := map_one (rowRename (k := k) σ)
  smul_mul σ p q := map_mul (rowRename (k := k) σ) p q

noncomputable def invariantSubalgebra (n k : ℕ) : Subalgebra ℂ (Poly n k) := by
  letI := rowAction n k
  letI : SMulCommClass (alternatingGroup (Fin n)) ℂ (Poly n k) :=
    ⟨fun σ c p => by
      change rowRename σ (c • p) = c • rowRename σ p
      exact map_smul (rowRename σ) c p⟩
  exact FixedPoints.subalgebra ℂ (Poly n k) (alternatingGroup (Fin n))

noncomputable def orbitSum {n k : ℕ} (d : (Fin n × Fin k) →₀ ℕ) : Poly n k := by
  classical
  letI := Fintype.ofFinite (alternatingGroup (Fin n))
  exact ((Finset.univ : Finset (alternatingGroup (Fin n))).image
    (fun σ => rowRename σ (MvPolynomial.monomial d (1 : ℂ)))).sum id

theorem main :
    ∀ n k : ℕ,
      Algebra.adjoin ℂ
        {p : Poly n k | ∃ d : (Fin n × Fin k) →₀ ℕ,
          (MvPolynomial.monomial d (1 : ℂ)).totalDegree ≤ max n (n.choose 2) ∧
            p = orbitSum d} =
        invariantSubalgebra n k := by
  sorry

end OMA.S_mo_155379
