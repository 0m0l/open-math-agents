import OMAStatements.S_mo_503638

-- Problem: Localization of completion
-- Credit: @winsid96
/-!
The completion is a quotient of a multivariate power series ring. Localizing
a flat map at corresponding primes preserves flatness. The G-ring condition
supplies the regular closed fiber, so the height formula and a count of
generators prove regularity upstairs.
-/

open scoped TensorProduct
open IsLocalRing Ideal

/-- Present the completion as a quotient of a power series ring. At level n,
evaluate the total-degree truncation at a finite set of generators of I. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/proofs/mo-226660.lean#L52-L135 (via LTS Wiki)
-- Adapted to use Ideal.quotientMap and a single computation on polynomials.
private lemma noetherian_completion (A : Type*) [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) : IsNoetherianRing (AdicCompletion I A) := by
  classical
  obtain ⟨s, rfl⟩ := Ideal.fg_of_isNoetherianRing I
  let J := Ideal.span (s : Set A)
  let φ := (MvPolynomial.aeval (R := A) (Subtype.val : ↥s → A)).toRingHom
  have hv : (MvPolynomial.idealOfVars (↥s) A).map φ = J := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span]
    congr 1
    ext
    simp [φ]
  have hp (n : ℕ) : MvPolynomial.idealOfVars (↥s) A ^ n ≤ (J ^ n).comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hv]
  let f (n : ℕ) := (Ideal.quotientMap (J ^ n) φ (hp n)).comp
    (MvPowerSeries.truncTotalAlgHom (↥s) A n).toRingHom
  let ψ : MvPowerSeries (↥s) A →+* AdicCompletion J A :=
    AdicCompletion.liftRingHom J f (by
      intro m n h
      ext p
      change Ideal.Quotient.factorPow J h
        (Ideal.Quotient.mk (J ^ n) (φ (p.truncTotal n))) =
          Ideal.Quotient.mk (J ^ m) (φ (p.truncTotal m))
      rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
      exact hp m (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p))
  have poly (P : MvPolynomial (↥s) A) :
      ψ P = algebraMap A (AdicCompletion J A) (φ P) := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]
    have hc : MvPowerSeries.truncTotalAlgHom (↥s) A n P = Ideal.Quotient.mk _ P :=
      (MvPowerSeries.truncTotalAlgHom (↥s) A n).commutes P
    change Ideal.quotientMap _ φ (hp n) (MvPowerSeries.truncTotalAlgHom (↥s) A n P) = _
    rw [hc]
    rfl
  let K : Ideal (MvPowerSeries (↥s) A) := Ideal.span (Set.range MvPowerSeries.X)
  have hk : K.map ψ = J.map (algebraMap A (AdicCompletion J A)) := by
    have hx (i : ↥s) : ψ (MvPowerSeries.X i) =
        algebraMap A (AdicCompletion J A) i.val := by simpa [φ] using poly (MvPolynomial.X i)
    dsimp only [K, J]
    rw [Ideal.map_span, Ideal.map_span]
    congr 1
    ext z
    simp [hx]
    rfl
  have haus : IsHausdorff (K.map ψ) (AdicCompletion J A) := by
    rw [hk]
    exact (AdicCompletion.isAdicComplete_self J ⟨s, rfl⟩).toIsHausdorff
  refine isNoetherianRing_of_surjective _ _ ψ
    (surjective_of_mk_map_comp_surjective ψ (I := K) ?_)
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ J y)
  refine ⟨(MvPolynomial.C a : MvPolynomial (↥s) A), ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply, poly]
  rw [Ideal.Quotient.eq, hk, ← AdicCompletion.ker_evalOneₐ_eq_map J ⟨s, rfl⟩,
    RingHom.mem_ker, map_sub]
  change AdicCompletion.evalOneₐ J (algebraMap A (AdicCompletion J A) (φ (MvPolynomial.C a))) -
    AdicCompletion.evalOneₐ J y = 0
  simp [φ, AdicCompletion.algebraMap_apply, AdicCompletion.evalOneₐ_of, ha]
/-- A basis-free upper bound obtained by lifting generators modulo I. -/
private lemma spanFinrank_le_add_map_quotient {B : Type*} [CommRing B] [IsNoetherianRing B]
    {I J : Ideal B} (h : I ≤ J) :
    J.spanFinrank ≤ I.spanFinrank + (J.map (Ideal.Quotient.mk I)).spanFinrank := by
  let q := Ideal.Quotient.mk I
  let lift : (B ⧸ I) → B := Function.surjInv Ideal.Quotient.mk_surjective
  let L := Ideal.span (lift '' (J.map q).generators)
  have hmap : L.map q = J.map q := by
    rw [show L = Ideal.span _ from rfl, Ideal.map_span, Set.image_image,
      show (fun x => q (lift x)) = id from funext (Function.surjInv_eq Ideal.Quotient.mk_surjective),
      Set.image_id]
    exact Submodule.span_generators _
  have hsup : I ⊔ L = J := by
    have eq := congrArg (Ideal.comap q) hmap
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      show Ideal.comap q ⊥ = I from Ideal.mk_ker, sup_eq_left.mpr h, sup_comm] at eq
    exact eq
  rw [← Submodule.FG.spanRank_le_iff J.fg_of_isNoetherianRing, Nat.cast_add,
    ← Submodule.FG.spanRank_eq_spanFinrank I.fg_of_isNoetherianRing,
    ← Submodule.FG.spanRank_eq_spanFinrank (J.map _).fg_of_isNoetherianRing]
  conv =>
    lhs
    rw [← hsup]
  refine Submodule.spanRank_sup_le_sum_spanRank.trans (add_le_add le_rfl ?_)
  exact (Submodule.spanRank_span_le_card _).trans
    (Cardinal.mk_image_le.trans (Submodule.generators_card (J.map q)).le)

/-- For a local map with going down, the maximal ideal's height is additive and
a generating family for the closed fiber lifts modulo the extended ideal. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/proofs/mo-503638.lean#L329-L416 (via LTS Wiki)
-- Use the going-down height formula instead of constructing two prime chains.
private lemma regularLocalRing_of_fiber_and_goingDown
    (A B : Type*) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Algebra.HasGoingDown A B]
    (hA : IsRegularLocalRing A)
    (hF : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    IsRegularLocalRing B := by
  let pB : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have hpB_le : pB ≤ maximalIdeal B :=
    Ideal.map_le_iff_le_comap.mpr (le_of_eq (IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm)
  have hpB_ne_top : pB ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hpB_le
  have : Nontrivial (B ⧸ pB) := Ideal.Quotient.nontrivial_iff.mpr hpB_ne_top
  let r : ℕ := (maximalIdeal A).spanFinrank
  let s : ℕ := (maximalIdeal (B ⧸ pB)).spanFinrank
  have hcomap : (maximalIdeal (B ⧸ pB)).comap (Ideal.Quotient.mk pB) = maximalIdeal B :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hmap : (maximalIdeal B).map (Ideal.Quotient.mk pB) = maximalIdeal (B ⧸ pB) := by
    rw [← hcomap, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hdim : ((r + s : ℕ) : WithBot ℕ∞) = ringKrullDim B := by
    have : (maximalIdeal B).LiesOver (maximalIdeal A) :=
      ⟨(IsLocalRing.maximalIdeal_comap (algebraMap A B)).symm⟩
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal B),
      hmap, WithBot.coe_add, IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hA.spanFinrank_maximalIdeal,
      ← hF.spanFinrank_maximalIdeal, Nat.cast_add]
  have hupper : (maximalIdeal B).spanFinrank ≤ r + s := by
    have h := spanFinrank_le_add_map_quotient hpB_le
    rw [hmap] at h
    exact h.trans (Nat.add_le_add_right
      (Ideal.spanFinrank_map_le_of_fg _ (maximalIdeal A).fg_of_isNoetherianRing) _)
  exact IsRegularLocalRing.of_spanFinrank_maximalIdeal_le B (le_trans (Nat.cast_le.mpr hupper) hdim.le)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/385f48c79da9941970640ee8a9b8c921094c8423/proofs/mo-503638.lean#L418-L496 (via LTS Wiki)
-- Transport the localized fiber along equality of the contracted primes.
theorem OMA.solution : type_of% @OMA.S_mo_503638.main := by
  intro R _ _ _ hExc d hRd
  obtain ⟨_, hG, _⟩ := hExc
  let Rhat := AdicCompletion (IsLocalRing.maximalIdeal R) R
  let S := Localization.Away (algebraMap R Rhat d)
  have : IsNoetherianRing Rhat := noetherian_completion R (IsLocalRing.maximalIdeal R)
  have : IsNoetherianRing S :=
    IsLocalization.isNoetherianRing (Submonoid.powers (algebraMap R Rhat d)) S ‹_›
  rw [isRegularRing_iff]
  intro Q₀ hQ₀
  let Q : Ideal Rhat := Q₀.comap (algebraMap Rhat S)
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hdisj_Q := (IsLocalization.isPrime_iff_isPrime_disjoint
    (Submonoid.powers (algebraMap R Rhat d)) S Q₀).mp hQ₀ |>.2
  let p : Ideal R := Q.comap (algebraMap R Rhat)
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  have hdisj_p : Disjoint (Submonoid.powers d : Set R) p := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    have hmem' : algebraMap R Rhat d ^ n ∈ Q := by simpa [p] using hmem
    exact Set.disjoint_left.mp hdisj_Q ⟨n, rfl⟩ hmem'
  let Rd := Localization.Away d
  let p₀ : Ideal Rd := p.map (algebraMap R Rd)
  have hp₀ : p₀.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers d) Rd p hp hdisj_p
  let A := Localization.AtPrime p
  let B := Localization.AtPrime Q
  have hloc_A : IsLocalization.AtPrime (Localization.AtPrime p₀) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers d) (Localization.AtPrime p₀) p₀
    exact (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers d) Rd hp hdisj_p).symm
  have : IsRegularLocalRing A := IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p₀) A).toRingEquiv
  have hloc_B : IsLocalization.AtPrime (Localization.AtPrime Q₀) Q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (algebraMap R Rhat d)) (Localization.AtPrime Q₀) Q₀
  have hQ_over : Q.LiesOver p := ⟨rfl⟩
  let : Algebra A B := Localization.AtPrime.algebraOfLiesOver p Q
  have : Localization.AtPrime.IsLiesOverAlgebra p Q := ⟨rfl⟩
  have : IsLocalHom (algebraMap A B) := by
    change IsLocalHom (Localization.localRingHom p Q (algebraMap R Rhat) rfl)
    infer_instance
  have : IsRegularRing (p.ResidueField ⊗[p.ResidueField] p.Fiber Rhat) := hG p p.ResidueField
  have : IsRegularRing (p.Fiber Rhat) :=
    IsRegularRing.of_ringEquiv (R := p.ResidueField ⊗[p.ResidueField] p.Fiber Rhat)
      (Algebra.TensorProduct.lid p.ResidueField (p.Fiber Rhat)).toRingEquiv
  let q_F : PrimeSpectrum (p.Fiber Rhat) :=
    PrimeSpectrum.preimageEquivFiber R Rhat ⟨p, hp⟩ ⟨⟨Q, hQ⟩, rfl⟩
  have hqF_comap : q_F.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom = Q := by
    have hinv := (PrimeSpectrum.preimageEquivFiber R Rhat ⟨p, hp⟩).left_inv ⟨⟨Q, hQ⟩, rfl⟩
    exact congr_arg (fun z => z.1.asIdeal) hinv
  have local_fiber (P : Ideal Rhat) [P.IsPrime]
      (e : q_F.asIdeal.comap Algebra.TensorProduct.includeRight.toRingHom = P) :
      IsRegularLocalRing (Localization.AtPrime P ⧸
        (p.map (algebraMap R Rhat)).map (algebraMap Rhat (Localization.AtPrime P))) := by
    subst P
    exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q_F.asIdeal)
      (Ideal.Fiber.algEquivAux₂ p q_F.asIdeal).toRingEquiv
  have hFib_loc : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
    have h : (maximalIdeal A).map (algebraMap A B) =
        (p.map (algebraMap R Rhat)).map (algebraMap Rhat B) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq R A B, ← IsScalarTower.algebraMap_eq R Rhat B]
    rw [h]
    exact local_fiber Q hqF_comap
  have hB_reg : IsRegularLocalRing B := regularLocalRing_of_fiber_and_goingDown A B inferInstance hFib_loc
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv Q.primeCompl B (Localization.AtPrime Q₀)).toRingEquiv
