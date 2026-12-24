import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy, PR #347653, and B. Adamczewski and C. Faverjon,
-- Mahler's method in several variables and finite automata, Lemma 9.2.
-- Adapted from the separated-variable hypothesis H2 to the diagonal specialization
-- hypothesis H3. Preserved the coefficient and algebraic independence arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bc6918559adca2400bb94beb6d0c2e0ce6bd43b0/proofs/Bugeaud32.adamczewski_faverjon.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.lean
-- Credit: @bigdegenenergy

namespace OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3

open Finsupp MvPowerSeries

private def oneVariable {ι : Type} (i : ι) : Unit ↪ ι :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

private theorem embDomain_unit {ι : Type} (i : ι) (n : Unit →₀ ℕ) :
    embDomain (oneVariable i) n = single i (n ()) := by
  conv_lhs => rw [unique_single n]
  rw [embDomain_single]
  rfl

private theorem coeff_rename_zero {ι R : Type} [CommSemiring R] (i j : ι) (h : j ≠ i)
    (p : MvPowerSeries Unit R) (d : ι →₀ ℕ) (hd : d j ≠ 0) :
    coeff d (rename (oneVariable i) p) = 0 := by
  classical
  apply coeff_rename_eq_zero
  rintro ⟨n, hn⟩
  rw [← embDomain_eq_mapDomain, embDomain_unit] at hn
  exact hd (by rw [← hn, single_eq_of_ne h])

private theorem coeff_prod_rename {ι R : Type} [Fintype ι] [CommSemiring R]
    (f : ι → MvPowerSeries Unit R) (d : ι →₀ ℕ) :
    coeff d (∏ i, rename (oneVariable i) (f i)) =
      ∏ i, coeff (single () (d i)) (f i) := by
  classical
  let u : ι →₀ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i => single i (d i))
  have hu (i : ι) : u i = single i (d i) := rfl
  rw [coeff_prod]
  refine (Finset.sum_eq_single (s := Finset.finsuppAntidiag Finset.univ d)
    (f := fun l => ∏ i, coeff (l i) (rename (oneVariable i) (f i))) u ?_ ?_).trans ?_
  · intro l hl hlu
    contrapose! hlu
    have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
    have hzero (i j : ι) (h : j ≠ i) : l i j = 0 := by
      by_contra hn
      apply hlu
      exact Finset.prod_eq_zero (Finset.mem_univ i) (coeff_rename_zero i j h (f i) (l i) hn)
    apply Finsupp.ext
    intro i
    ext j
    by_cases hji : j = i
    · subst j
      have h := DFunLike.congr_fun hsum i
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i
        (fun j _ hji => hzero j i hji.symm) (by simp)] at h
      simpa [hu] using h
    · rw [hzero i j hji]
      simp [u, single_eq_of_ne hji]
  · intro hnot
    exfalso
    apply hnot
    refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
    ext j
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · simp [hu]
    · intro i _ hij
      exact single_eq_of_ne hij.symm
    · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [show u i = embDomain (oneVariable i) (single () (d i)) by
      rw [embDomain_unit, single_eq_same, hu], coeff_embDomain_rename]


private theorem coefficient_dual {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ]
    (f : σ → MvPowerSeries Unit K) (hf : LinearIndependent K f) (j : σ) :
    ∃ c : (Unit →₀ ℕ) →₀ K, ∀ k, c.sum (fun d w => w * coeff d (f k)) =
      if j = k then 1 else 0 := by
  classical
  let L (d : Unit →₀ ℕ) : (σ → K) →ₗ[K] K :=
    ∑ k, coeff d (f k) • LinearMap.proj k
  have hL (d : Unit →₀ ℕ) (x : σ → K) : L d x = ∑ k, x k * coeff d (f k) := by
    simp [L, mul_comm]
  have hs : (LinearMap.proj j : (σ → K) →ₗ[K] K) ∈ Submodule.span K (Set.range L) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    have hsum : ∑ k, x k • f k = 0 := by
      apply MvPowerSeries.ext
      intro d
      have hd : x ∈ LinearMap.ker (L d) := ((Submodule.mem_iInf _).mp hx) d
      rw [LinearMap.mem_ker, hL] at hd
      simpa using hd
    rw [LinearMap.mem_ker]
    exact Fintype.linearIndependent_iff.mp hf x hsum j
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  refine ⟨c, fun k => ?_⟩
  have hk := DFunLike.congr_fun hc (Pi.single k (1 : K))
  simpa [Finsupp.sum, hL, Pi.single_apply, eq_comm] using hk

private theorem linearIndependent_prod_rename {ι K : Type} [Fintype ι] [Field K]
    {σ : ι → Type} (f : ∀ i, σ i → MvPowerSeries Unit K)
    (hf : ∀ i, LinearIndependent K (f i)) :
    LinearIndependent K (fun p : ∀ i, σ i => ∏ i, rename (oneVariable i) (f i (p i))) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hsum p hp => ?_
  let t (i : ι) := s.image (fun x => x i)
  have ht (x : ∀ i, σ i) (hx : x ∈ s) (i : ι) : x i ∈ t i := Finset.mem_image_of_mem _ hx
  have hx (i : ι) := coefficient_dual (fun k : t i => f i k)
    ((hf i).comp _ Subtype.val_injective) ⟨p i, ht p hp i⟩
  choose w hw using hx
  have hz (d : ι → Unit →₀ ℕ) :
      ∑ x ∈ s, c x * ∏ i, coeff (d i) (f i (x i)) = 0 := by
    let e : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d i ())
    have he (i : ι) : single () (e i) = d i := by
      apply Finsupp.ext
      intro ⟨⟩
      simp [e]
    have h := congrArg (coeff e) hsum
    simpa only [map_sum, map_smul, map_zero, smul_eq_mul, coeff_prod_rename, he] using h
  have hs : ∑ x ∈ s, c x * ∏ i, (w i).sum (fun d a => a * coeff d (f i (x i))) = 0 := by
    simp only [Finsupp.sum, Finset.prod_univ_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro d _
    simp_rw [Finset.prod_mul_distrib, ← mul_assoc, mul_comm (c _), mul_assoc, ← Finset.mul_sum, hz, mul_zero]
  rw [Finset.sum_eq_single p] at hs
  · have hh (i : ι) := hw i (⟨p i, ht p hp i⟩ : t i)
    simp only [if_true] at hh
    simpa only [hh, if_true, Finset.prod_const_one, mul_one] using hs
  · intro x hx hxp
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ p i := by
      by_contra! he
      exact hxp (funext he)
    have hh := hw i (⟨x i, ht x hx i⟩ : t i)
    rw [if_neg (fun e => hi (congrArg (fun z : t i => z.val) e).symm)] at hh
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hh, mul_zero]
  · simp [hp]


private noncomputable def evalMonomial {K σ S : Type} [Field K] [CommRing S] [Algebra K S]
    (f : σ → S) (d : σ →₀ ℕ) : S :=
  MvPolynomial.aeval f (MvPolynomial.monomial d (1 : K))

private theorem evalMonomial_independent_iff {K σ S : Type} [Field K] [CommRing S] [Algebra K S]
    (f : σ → S) : LinearIndependent K (evalMonomial (K := K) f) ↔ AlgebraicIndependent K f := by
  let b := MvPolynomial.basisMonomials σ K
  let e := (MvPolynomial.aeval f : MvPolynomial σ K →ₐ[K] S).toLinearMap
  change LinearIndependent K (e ∘ b) ↔ AlgebraicIndependent K f
  rw [algebraicIndependent_iff_injective_aeval]
  change _ ↔ Function.Injective e
  constructor
  · intro h
    rw [← LinearMap.ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have hsum : linearCombination K (e ∘ b) (b.repr p) = 0 := by
      rw [← apply_linearCombination, b.linearCombination_repr, hp]
    exact b.repr.map_eq_zero_iff.mp (linearIndependent_iff.mp h _ hsum)
  · exact fun h => b.linearIndependent.map' e (LinearMap.ker_eq_bot.mpr h)

private theorem evalMonomial_split {ι K : Type} [Fintype ι] [Field K] {σ : ι → Type}
    (f : ∀ i, σ i → MvPowerSeries Unit K) (d : (Σ i, σ i) →₀ ℕ) :
    evalMonomial (K := K) (fun p : Σ i, σ i => rename (oneVariable p.1) (f p.1 p.2)) d =
      ∏ i, rename (oneVariable i)
        (evalMonomial (K := K) (f i) (sigmaFinsuppEquivPiFinsupp d i)) := by
  classical
  simp only [evalMonomial, MvPolynomial.aeval_monomial, map_one, one_mul]
  let e := sigmaFinsuppEquivPiFinsupp d
  have hd : d = ∑ i, (e i).embDomain (Function.Embedding.sigmaMk i) := by
    ext ⟨i, j⟩
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [show (⟨i, j⟩ : Σ i, σ i) = Function.Embedding.sigmaMk i j from rfl, embDomain_apply_self]
      rfl
    · intro k _ hk
      exact embDomain_of_notMem_range _ _ _ (by rintro ⟨x, hx⟩; exact hk (congrArg Sigma.fst hx))
    · simp
  conv_lhs => rw [hd, ← prod_finsetSum_index (fun _ => pow_zero _) (fun _ => pow_add _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_embDomain]
  simp only [Finsupp.prod, map_prod, map_pow, Function.Embedding.sigmaMk_apply]
  rfl

set_option maxHeartbeats 1200000 in
private theorem joint_independent {ι K : Type} [Fintype ι] [Field K] {σ : ι → Type}
    (f : ∀ i, σ i → MvPowerSeries Unit K) (hf : ∀ i, AlgebraicIndependent K (f i)) :
    AlgebraicIndependent K (fun p : Σ i, σ i => rename (oneVariable p.1) (f p.1 p.2)) := by
  apply (evalMonomial_independent_iff _).mp
  have he := funext (evalMonomial_split f)
  rw [he]
  exact (linearIndependent_prod_rename (fun i => evalMonomial (K := K) (f i)) (fun i =>
    (evalMonomial_independent_iff _).mpr (hf i))).comp _ sigmaFinsuppEquivPiFinsupp.injective

open Algebra

private theorem liftAdjoin_top {K S η : Type} [Field K] [CommRing S] [Algebra K S] (f : η → S) :
    let B := adjoin K (Set.range f)
    let g : η → B := fun t => ⟨f t, subset_adjoin (Set.mem_range_self t)⟩
    adjoin K (Set.range g) = ⊤ := by
  intro B g
  apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
  rfl

private theorem isAlgebraic_map_adjoin {K R S η : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (e : R →ₐ[K] S) (he : Function.Injective e)
    (v : η → R) (T : Subalgebra K S) (hT : ∀ i, e (v i) ∈ T)
    {a : R} (ha : IsAlgebraic (adjoin K (Set.range v)) a) : IsAlgebraic T (e a) := by
  have h : (adjoin K (Set.range v)).map e ≤ T := by
    rw [AlgHom.map_adjoin, ← Set.range_comp, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hT i
  let E := (e.comp (adjoin K (Set.range v)).val).codRestrict T
    (fun x => h ⟨x, x.property, rfl⟩)
  exact ha.ringHom_of_comp_eq E.toRingHom e.toRingHom
    (fun _ _ hx => Subtype.ext (he (congrArg Subtype.val hx))) (by ext x; rfl)

private theorem degree_separate_of_independent {K ι S R : Type} [Field K] [Fintype ι]
    [CommRing R] [IsDomain R] [Algebra K R] [CommRing S] [IsDomain S] [Algebra K S]
    (e : ι → R →ₐ[K] S) (he : ∀ i, Function.Injective (e i))
    (hjoint : ∀ (η : ι → Type) (v : ∀ i, η i → R),
      (∀ i, AlgebraicIndependent K (v i)) →
        AlgebraicIndependent K (fun p : Σ i, η i => e p.1 (v p.1 p.2)))
    {η : ι → Type} (f : ∀ i, η i → R) :
    trdeg K (adjoin K (Set.range (fun p : Σ i, η i => e p.1 (f p.1 p.2)))) =
      Cardinal.sum (fun i => trdeg K (adjoin K (Set.range (f i)))) := by
  let A (i : ι) := adjoin K (Set.range (f i))
  let g := fun p : Σ i, η i => e p.1 (f p.1 p.2)
  let B := adjoin K (Set.range g)
  let gB : (Σ i, η i) → B := fun p => ⟨g p, subset_adjoin (Set.mem_range_self p)⟩
  let eB (i : ι) : A i →ₐ[K] B :=
    ((e i).comp (A i).val).codRestrict B (fun x => by
      have h : (A i).map (e i) ≤ B := by
        rw [AlgHom.map_adjoin, ← Set.range_comp, adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact subset_adjoin (Set.mem_range_self (⟨i, j⟩ : Σ i, η i))
      exact h ⟨x, x.property, rfl⟩)
  have heB (i : ι) : Function.Injective (eB i) :=
    fun _ _ h => Subtype.ext (he i (congrArg Subtype.val h))
  choose t ht using fun i => exists_isTranscendenceBasis K (A i)
  let v (p : Σ i, t i) : B := eB p.1 p.2
  have hv : AlgebraicIndependent K v := by
    apply AlgebraicIndependent.of_comp B.val
    exact hjoint (fun i => ↥(t i)) (fun i j => (j.val.val : R)) (fun i => (ht i).1.map' (f := (A i).val) Subtype.val_injective)
  have hb : IsTranscendenceBasis K v := by
    apply hv.isTranscendenceBasis_iff_isAlgebraic.mpr
    constructor
    intro x
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range gB)
    · rintro y ⟨⟨⟨i, j⟩, rfl⟩, _⟩
      let a : A i := ⟨f i j, subset_adjoin (Set.mem_range_self j)⟩
      change IsAlgebraic (adjoin K (Set.range v)) (eB i a)
      have hA := (ht i).1.isTranscendenceBasis_iff_isAlgebraic.mp (ht i)
      exact isAlgebraic_map_adjoin (eB i) (heB i) (fun u : t i => u.val) _
        (fun u => subset_adjoin (Set.mem_range_self (⟨i, u⟩ : Σ i, t i))) (hA.isAlgebraic a)
    · have htop : adjoin K (Set.range gB) = ⊤ := liftAdjoin_top g
      exact isAlgebraic_algebraMap (⟨x, by rw [htop]; trivial⟩ : adjoin K (Set.range gB))
  change trdeg K B = Cardinal.sum (fun i => trdeg K (A i))
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_sigma]
  exact congrArg Cardinal.sum (funext fun i => (ht i).cardinalMk_eq_trdeg)


private abbrev PS (K ι : Type) := MvPowerSeries ι K
private abbrev PF (K ι : Type) [CommRing K] := FractionRing (PS K ι)
private abbrev RF (K ι : Type) [CommRing K] := FractionRing (MvPolynomial ι K)

private noncomputable def inclusion (K ι : Type) [Field K] :
    MvPolynomial ι K →ₐ[K] PF K ι :=
  (IsScalarTower.toAlgHom K (PS K ι) (PF K ι)).comp (MvPolynomial.coeToMvPowerSeries.algHom K)

private theorem inclusion_injective (K ι : Type) [Field K] :
    Function.Injective (inclusion K ι) :=
  (IsFractionRing.injective (PS K ι) (PF K ι)).comp (MvPolynomial.coe_injective ι K)

private noncomputable def ratInclusion (K ι : Type) [Field K] : RF K ι →ₐ[K] PF K ι :=
  IsFractionRing.liftAlgHom (inclusion_injective K ι)

private noncomputable instance (K ι : Type) [Field K] : Algebra (RF K ι) (PF K ι) :=
  (ratInclusion K ι).toRingHom.toAlgebra

private instance (K ι : Type) [Field K] : IsScalarTower K (RF K ι) (PF K ι) :=
  IsScalarTower.of_algebraMap_eq fun x => ((ratInclusion K ι).commutes x).symm

private noncomputable def functionDegree {K ι η : Type} [Field K] (f : η → PS K ι) : Cardinal :=
  trdeg (RF K ι) (IntermediateField.adjoin (RF K ι)
    (Set.range (fun t => algebraMap (PS K ι) (PF K ι) (f t))))

private theorem rat_mem_field (K ι : Type) [Field K] :
    (ratInclusion K ι).fieldRange =
      IntermediateField.adjoin K
        (Set.range (fun i => algebraMap (PS K ι) (PF K ι) (MvPowerSeries.X i))) := by
  let x (i : ι) := algebraMap (PS K ι) (PF K ι) (MvPowerSeries.X i)
  let E := IntermediateField.adjoin K (Set.range x)
  have hgen (i : ι) : inclusion K ι (MvPolynomial.X i) = x i := by
    simp [inclusion, x, MvPolynomial.coeToMvPowerSeries.algHom]
  have hae : inclusion K ι = MvPolynomial.aeval x := by
    ext i
    rw [MvPolynomial.aeval_X, hgen]
  have hpol (p : MvPolynomial ι K) : inclusion K ι p ∈ E := by
    rw [hae]
    let xE (i : ι) : E := ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
    have hm : E.val.comp (MvPolynomial.aeval xE) = MvPolynomial.aeval x := by
      ext i
      simp [xE]
    rw [← hm]
    exact (MvPolynomial.aeval xE p).property
  have hr (p : MvPolynomial ι K) :
      ratInclusion K ι (algebraMap _ (RF K ι) p) = inclusion K ι p :=
    IsFractionRing.lift_algebraMap (inclusion_injective K ι) p
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι K) r
    change ratInclusion K ι (_ / _) ∈ E
    rw [map_div₀, hr, hr]
    exact E.div_mem (hpol p) (hpol q)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨algebraMap _ _ (MvPolynomial.X i), (hr _).trans (hgen i)⟩

private theorem adjoinField_trdeg {K L : Type} [Field K] [Field L] [Algebra K L]
    (s : Set L) : trdeg K (Algebra.adjoin K s) = trdeg K (IntermediateField.adjoin K s) := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  have h := trdeg_add_eq (A := IntermediateField.adjoin K s) K (Algebra.adjoin K s)
  open scoped IntermediateField.algebraAdjoinAdjoin in
  rw [trdeg_eq_zero (R := Algebra.adjoin K s) (A := IntermediateField.adjoin K s), add_zero] at h
  exact h

private theorem rationalDegree (K ι : Type) [Field K] :
    trdeg K (RF K ι) = Cardinal.mk ι := by
  have h := trdeg_add_eq (A := RF K ι) K (MvPolynomial ι K)
  have hz : trdeg (MvPolynomial ι K) (RF K ι) = 0 := by
    let : Algebra.IsAlgebraic (MvPolynomial ι K) (RF K ι) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (MvPolynomial ι K))
    exact trdeg_eq_zero
  rw [hz, add_zero, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at h
  exact h.symm

set_option synthInstance.maxHeartbeats 160000 in
set_option maxHeartbeats 1200000 in
private theorem degree_with_variables {K ι η : Type} [Field K] (f : η → PS K ι) :
    trdeg K (adjoin K (Set.range (Sum.elim MvPowerSeries.X f : ι ⊕ η → PS K ι))) =
      Cardinal.mk ι + functionDegree f := by
  let s := Set.range (fun t => algebraMap (PS K ι) (PF K ι) (f t))
  let x (i : ι) := algebraMap (PS K ι) (PF K ι) (MvPowerSeries.X i)
  let F := IntermediateField.adjoin (RF K ι) s
  have h := trdeg_add_eq (A := F) K (RF K ι)
  rw [rationalDegree] at h
  change _ = trdeg K (F.restrictScalars K) at h
  change _ = Cardinal.mk ι + trdeg (RF K ι) F
  rw [h]
  let E := (ratInclusion K ι).fieldRange
  have he : F.restrictScalars K = (IntermediateField.adjoin E s).restrictScalars K :=
    IntermediateField.restrictScalars_adjoin_of_algEquiv (ratInclusion K ι).equivFieldRange rfl s
  rw [he, IntermediateField.restrictScalars_adjoin_eq_sup]
  have hE : E = IntermediateField.adjoin K (Set.range x) := rat_mem_field K ι
  rw [hE, ← IntermediateField.adjoin_union, ← adjoinField_trdeg]
  let ϕ := IsScalarTower.toAlgHom K (PS K ι) (PF K ι)
  let T := adjoin K (Set.range (Sum.elim MvPowerSeries.X f : ι ⊕ η → PS K ι))
  have ht : T.map ϕ = adjoin K (Set.range x ∪ s) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl (Set.mem_range_self i)
      · exact Or.inr (Set.mem_range_self j)
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  rw [← ht]
  exact (T.equivMapOfInjective ϕ (IsFractionRing.injective (PS K ι) (PF K ι))).trdeg_eq


private theorem adjoinDegree_finite {K S η : Type} [Field K] [CommRing S] [IsDomain S]
    [Algebra K S] [Finite η] (f : η → S) :
    trdeg K (adjoin K (Set.range f)) < Cardinal.aleph0 := by
  let B := adjoin K (Set.range f)
  let g : η → B := fun j => ⟨f j, subset_adjoin (Set.mem_range_self j)⟩
  have htop : adjoin K (Set.range g) = ⊤ := liftAdjoin_top f
  let : Algebra.IsAlgebraic (adjoin K (Set.range g)) B :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, by rw [htop]; trivial⟩ : adjoin K (Set.range g))⟩
  exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range g)).trans_lt
    (Cardinal.lt_aleph0_iff_set_finite.mpr (Set.finite_range g))

private theorem function_degree_separate {K ι : Type} [Field K] [Fintype ι] (m : ι → ℕ)
    (f : ∀ i, Fin (m i) → PS K Unit) :
    functionDegree (fun p : Σ i, Fin (m i) => MvPowerSeries.rename (oneVariable p.1) (f p.1 p.2)) =
      Cardinal.sum (fun i => functionDegree (f i)) := by
  let : IsDomain (PS K Unit) := (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
    ⟨inferInstance, inferInstance⟩
  let : IsDomain (PS K ι) := (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
    ⟨inferInstance, inferInstance⟩
  let e (i : ι) := MvPowerSeries.rename (R := K) (oneVariable i)
  let g (p : Σ i, Fin (m i)) := e p.1 (f p.1 p.2)
  let u (i : ι) : Unit ⊕ Fin (m i) → PS K Unit := Sum.elim MvPowerSeries.X (f i)
  have hd := degree_separate_of_independent e (fun i => MvPowerSeries.rename_injective (oneVariable i))
    (fun _ v hv => joint_independent v hv) u
  have hr : Set.range (fun p : Σ i, Unit ⊕ Fin (m i) => e p.1 (u p.1 p.2)) =
      Set.range (Sum.elim MvPowerSeries.X g : ι ⊕ (Σ i, Fin (m i)) → PS K ι) := by
    ext z
    constructor
    · rintro ⟨⟨i, j | j⟩, rfl⟩
      · cases j
        exact ⟨Sum.inl i, (MvPowerSeries.rename_X (oneVariable i) ()).symm⟩
      · exact ⟨Sum.inr ⟨i, j⟩, rfl⟩
    · rintro ⟨i | ⟨i, j⟩, rfl⟩
      · exact ⟨⟨i, Sum.inl ()⟩, MvPowerSeries.rename_X (oneVariable i) ()⟩
      · exact ⟨⟨i, Sum.inr j⟩, rfl⟩
  rw [hr, degree_with_variables] at hd
  have hb (i : ι) : trdeg K (adjoin K (Set.range (u i))) = 1 + functionDegree (f i) := by
    simpa [u] using degree_with_variables (f i)
  simp_rw [hb] at hd
  rw [Cardinal.sum_add_distrib', Cardinal.sum_const', mul_one] at hd
  have hfin := adjoinDegree_finite (K := K) (Sum.elim MvPowerSeries.X g : ι ⊕ (Σ i, Fin (m i)) → PS K ι)
  rw [degree_with_variables] at hfin
  have lhs := Cardinal.add_lt_aleph0_iff.mp hfin
  have rhs := Cardinal.add_lt_aleph0_iff.mp (hd ▸ hfin)
  apply (Cardinal.toNat_inj_of_lt_aleph0 lhs.2 rhs.2).mp
  have h := congrArg Cardinal.toNat hd
  rw [Cardinal.toNat_add lhs.1 lhs.2, Cardinal.toNat_add rhs.1 rhs.2] at h
  exact Nat.add_left_cancel h
end OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro ι _ m f
  exact OMA.P_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3.function_degree_separate m f
