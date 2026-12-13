import OMAReductions.R_mo_361229_R1

namespace OMA.R_mo_361229_R1_H2_R1

open Polynomial OMA.S_mo_361229

/-- A primitive hypersurface presentation has a geometrically irreducible generic plane section. -/
def H1 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [AlgebraicGeometry.GeometricallyIrreducible
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))]
    {z : K} (hz : Transcendental k z),
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (p : Fin n → Fin 3 → E),
      AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2) ∧
      IntermediateField.adjoin k (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤ ∧
      Irreducible ((Bivariate.equivMvPolynomial E
        (P.map (MvPolynomial.aeval (Fin.cons Polynomial.X fun i => Polynomial.C (p i 2 / p i 0) + Polynomial.C (p i 1 / p i 0) * Polynomial.X)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))

/-- A geometrically irreducible generic plane gives the uniform point estimate for its monic hypersurface. -/
def H2 : Prop := ∀ {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (Fin.cons Polynomial.X fun i => Polynomial.C (p i 2 / p i 0) + Polynomial.C (p i 1 / p i 0) * Polynomial.X)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E))))
    {ε : ℝ} (hε : 0 < ε),
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε

/-- Uniform counts on primitive hypersurface models detect the number of target components in prime characteristic. -/
def H3 : Prop := (∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K]
    [Algebra.EssFiniteType k K] [AlgebraicGeometry.GeometricallyIrreducible
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap k K)))]
    {z : K} (hz : Transcendental k z),
    ∃ (n : ℕ) (t : Fin (n + 1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n + 1)) k)),
      AlgebraicIndependent k t ∧ P.Monic ∧
      (∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f) ∧
      eval₂ (MvPolynomial.aeval t).toRingHom y (derivative P) ≠ 0 ∧
      IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤ ∧
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Fintype F] [Algebra k F],
        M ≤ Nat.card F →
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
          (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε) →
  ∀ (p : ℕ) [Fact p.Prime] (R S : Type) [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R] [CharP R p],
    (profCompl R ≃+* profCompl S) → Nat.card (minimalPrimes S) = 1

theorem main : H1 → H2 → H3 → OMA.R_mo_361229_R1.H2 := by
  intro bertini count transfer
  apply transfer
  intro k K _ _ _ _ _ _ z hz
  obtain ⟨n, t, y, P, ht, hP, hker, hder, hgen, E, hE, hAlg, p, hind, hparams, hirr⟩ :=
    bertini k K hz
  exact ⟨n, t, y, P, ht, hP, hker, hder, hgen, fun ε hε =>
    count P hP p hind hparams hirr hε⟩

end OMA.R_mo_361229_R1_H2_R1
