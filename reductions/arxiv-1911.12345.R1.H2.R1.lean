import OMAReductions.R_arxiv_1911_12345_R1

-- Credit: @RiverMint78

/-!
The sufficiency direction of the stable-set toric ideal conjecture reduces to the
single field with two elements. The quadratic binomials identify pairs of
equal-weight monomials. Their additive congruence on exponent vectors gives
a monoid algebra presentation valid over every field.
-/

namespace OMA.R_arxiv_1911_12345_R1_H2_R1

open OMA.S_arxiv_1911_12345 MvPolynomial

noncomputable section

private abbrev Exponents (σ : Type) := σ →₀ ℕ

private def quad {σ : Type} (a b : σ) : Exponents σ :=
  Finsupp.single a 1 + Finsupp.single b 1

private def quadRelation {σ τ : Type} (w : Exponents σ →+ Exponents τ)
    (u v : Exponents σ) : Prop :=
  w u = w v ∧ ∃ a b c d : σ, u = quad a b ∧ v = quad c d

private def quadCongruence {σ τ : Type} (w : Exponents σ →+ Exponents τ) :
    AddCon (Exponents σ) :=
  addConGen (quadRelation w)

private abbrev monoidMap (K : Type) [Field K] {A B : Type} [AddCommMonoid A]
    [AddCommMonoid B] (w : A →+ B) :=
  AddMonoidAlgebra.mapDomainAlgHom K K w

private theorem monoidMap_single (K : Type) [Field K] {A B : Type}
    [AddCommMonoid A] [AddCommMonoid B] (w : A →+ B) (u : A) :
    monoidMap K w (AddMonoidAlgebra.single u 1) = AddMonoidAlgebra.single (w u) 1 :=
  AddMonoidAlgebra.mapDomain_single

private theorem quad_monomial (K : Type) [Field K] {σ : Type} (a b : σ) :
    (monomial (quad a b) 1 : MvPolynomial σ K) = X a * X b := by
  simp [quad, MvPolynomial.X, monomial_mul]

private abbrev toricKernel (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (monoidMap K w).toRingHom

private def quadraticIdeal (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) : Ideal (MvPolynomial σ K) :=
  Ideal.span {p | p ∈ toricKernel K w ∧ ∃ a b c d : σ,
    p = X a * X b - X c * X d}

/-- An elementary quadratic identification is exactly a relation between
the corresponding monomials of the toric kernel. -/
private theorem quad_binomial_iff (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (u v : Exponents σ) :
    (monomial u 1 - monomial v 1 : MvPolynomial σ K) ∈ toricKernel K w ↔ w u = w v := by
  change monoidMap K w
    (AddMonoidAlgebra.single u 1 - AddMonoidAlgebra.single v 1) = 0 ↔ _
  rw [map_sub, monoidMap_single, monoidMap_single, sub_eq_zero]
  exact (AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : K) ≠ 0)).eq_iff

private theorem quad_span_le_quotient_ker (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) :
    quadraticIdeal K w ≤ RingHom.ker (monoidMap K (quadCongruence w).mk').toRingHom := by
  apply Ideal.span_le.mpr
  rintro p ⟨hp, a, b, c, d, rfl⟩
  rw [← quad_monomial K a b, ← quad_monomial K c d] at hp ⊢
  have hrel : quadCongruence w (quad a b) (quad c d) :=
    AddConGen.Rel.of _ _ ⟨(quad_binomial_iff K w _ _).mp hp, a, b, c, d, rfl, rfl⟩
  have hq : (quadCongruence w).mk' (quad a b) = (quadCongruence w).mk' (quad c d) :=
    (AddCon.eq _).mpr hrel
  change monoidMap K (quadCongruence w).mk'
    (AddMonoidAlgebra.single (quad a b) 1 - AddMonoidAlgebra.single (quad c d) 1) = 0
  rw [map_sub, monoidMap_single, monoidMap_single, hq, sub_self]

/-- Quadratic generation over one field forces every pair of equal-weight
exponents to agree in the same coefficient-free quotient. -/
private theorem all_equal_weights_related (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (h : toricKernel K w = quadraticIdeal K w) :
    AddCon.ker w ≤ quadCongruence w := by
  intro u v huv
  have hp := (quad_binomial_iff K w u v).mpr huv
  rw [h] at hp
  have hq := quad_span_le_quotient_ker K w hp
  change monoidMap K (quadCongruence w).mk'
    (AddMonoidAlgebra.single u 1 - AddMonoidAlgebra.single v 1) = 0 at hq
  rw [map_sub, monoidMap_single, monoidMap_single, sub_eq_zero] at hq
  exact (AddCon.eq _).mp
    (AddMonoidAlgebra.single_left_injective (one_ne_zero : (1 : K) ≠ 0) hq)

private theorem weights_related_imp_generate (K : Type) [Field K] {σ τ : Type}
    (w : Exponents σ →+ Exponents τ) (h : AddCon.ker w ≤ quadCongruence w) :
    toricKernel K w = quadraticIdeal K w := by
  let I := quadraticIdeal K w
  let q : MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⧸ I := Ideal.Quotient.mkₐ K I
  let m : Exponents σ →+ Additive (MvPolynomial σ K ⧸ I) :=
    ((q : MvPolynomial σ K →* MvPolynomial σ K ⧸ I).comp
      (MvPolynomial.monomialOneHom K σ)).toAdditiveRight
  have hm : quadCongruence w ≤ AddCon.ker m := by
    apply AddCon.addConGen_le.mpr
    rintro _ _ ⟨he, a, b, c, d, rfl, rfl⟩
    change q (monomial (quad a b) 1) = q (monomial (quad c d) 1)
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.subset_span
    exact ⟨(quad_binomial_iff K w _ _).mpr he, a, b, c, d,
      by rw [quad_monomial K, quad_monomial K]⟩
  let c := AddCon.ker w
  let μ := c.lift m (h.trans hm)
  let μₐ := AddMonoidAlgebra.lift K (MvPolynomial σ K ⧸ I) c.Quotient
    μ.toMultiplicativeLeft
  have hcomp : μₐ.comp (monoidMap K c.mk') = q := by
    apply MvPolynomial.algHom_ext
    intro a
    change μₐ (monoidMap K c.mk' (AddMonoidAlgebra.single (Finsupp.single a 1) 1)) = q (X a)
    rw [monoidMap_single]
    simp only [μₐ, AddMonoidAlgebra.lift_single, one_smul]
    rfl
  let w' := c.lift w le_rfl
  have hwinj : Function.Injective w' := by
    intro u v huv
    obtain ⟨a, rfl⟩ := c.mk'_surjective u
    obtain ⟨b, rfl⟩ := c.mk'_surjective v
    exact (AddCon.eq _).mpr huv
  have hwcomp : (monoidMap K w').comp (monoidMap K c.mk') = monoidMap K w := by
    rw [← AddMonoidAlgebra.mapDomainAlgHom_comp]
    rfl
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hp => hp.1)
  intro p hp
  have he : monoidMap K w p = 0 := hp
  have hz : monoidMap K c.mk' p = 0 := by
    apply AddMonoidAlgebra.mapDomain_injective hwinj (R := K)
    change (monoidMap K w') ((monoidMap K c.mk') p) = (monoidMap K w') 0
    rw [← AlgHom.comp_apply, hwcomp, he, map_zero]
  have hq : q p = 0 := by
    rw [← hcomp, AlgHom.comp_apply, hz, map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

private def stableWeight {V : Type} (G : SimpleGraph V) (s : StableSet G) :
    Exponents (Option V) :=
  Finsupp.single none 1 + ∑ v ∈ s.1, Finsupp.single (some v) 1

private def stableWeightMap {V : Type} (G : SimpleGraph V) :
    Exponents (StableSet G) →+ Exponents (Option V) :=
  Finsupp.liftAddHom fun s =>
    { toFun := fun n => n • stableWeight G s
      map_zero' := zero_nsmul _
      map_add' := fun m n => add_nsmul (stableWeight G s) m n }

private theorem stable_toricMap (K : Type) [Field K] {V : Type} (G : SimpleGraph V) :
    toricMap K G = monoidMap K (stableWeightMap G) := by
  apply MvPolynomial.algHom_ext
  intro s
  rw [toricMap, aeval_X]
  change X none * ∏ v ∈ s.1, X (some v) =
    monoidMap K (stableWeightMap G) (AddMonoidAlgebra.single (Finsupp.single s 1) 1)
  rw [monoidMap_single]
  have hw : stableWeightMap G (Finsupp.single s 1) = stableWeight G s := by
    simp [stableWeightMap]
  rw [hw]
  change X none * ∏ v ∈ s.1, X (some v) = monomial (stableWeight G s) 1
  have hprod (t : Finset V) :
      (∏ v ∈ t, X (some v) : MvPolynomial (Option V) K) =
        monomial (∑ v ∈ t, Finsupp.single (some v) 1) 1 := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih]
      simp [MvPolynomial.X, monomial_mul]
  rw [hprod]
  simp [stableWeight, MvPolynomial.X, monomial_mul]

end

/-- The bipartite case over the field with two elements. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Colorable 2 →
    IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

/-- The remaining nonbipartite perfect graphs over the field with two elements. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ G.Colorable 2 → IsPerfectGraph G →
    (¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasOddStretcher G) →
      IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G)

theorem main : H1 → H2 → OMA.R_arxiv_1911_12345_R1.H2 := by
  intro bipartite nonbipartite K _ V _ G hperfect hfree
  have h₂ : IsGeneratedByQuadraticBinomials (toricIdeal (ZMod 2) G) := by
    by_cases hG : G.Colorable 2
    · exact bipartite V G hG
    · exact nonbipartite V G hG hperfect hfree
  unfold IsGeneratedByQuadraticBinomials toricIdeal at h₂ ⊢
  rw [stable_toricMap] at h₂ ⊢
  exact weights_related_imp_generate K (stableWeightMap G)
    (all_equal_weights_related (ZMod 2) (stableWeightMap G) h₂)

end OMA.R_arxiv_1911_12345_R1_H2_R1
