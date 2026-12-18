import OMAStatements.S_mo_393087

namespace OMA.S_mo_393087

open Function Set

private theorem dim_integral {A B : Type} [CommRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj : Injective (algebraMap A B)) :
    ringKrullDim B = ringKrullDim A := by
  unfold ringKrullDim
  refine le_antisymm (Order.krullDim_le_of_strictMono
    (PrimeSpectrum.comap (algebraMap A B)) ?_) ?_
  · intro P Q h
    exact Ideal.IsIntegral.comap_lt_comap h
  · unfold Order.krullDim
    refine iSup_le fun l => ?_
    let := l.head.isPrime
    obtain ⟨P, hP, hP'⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain l.head.asIdeal
        (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
    let : P.IsPrime := hP
    let : P.LiesOver l.head.asIdeal := ⟨hP'.symm⟩
    obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    exact le_iSup_of_le L (by rw [hL])

private theorem dim_mvpoly (k ι : Type) [Field k] [Finite ι] :
    ringKrullDim (MvPolynomial ι k) = (Nat.card ι : WithBot ℕ∞) := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add]

private theorem dim_trdeg (k A : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim A = ((Algebra.trdeg k A).toNat : WithBot ℕ∞) := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let S := MvPolynomial (Fin n) k
  letI : Algebra S A := g.toRingHom.toAlgebra
  let : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  let : Algebra.IsIntegral S A := algebraMap_isIntegral_iff.mp hint
  let : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).mpr hinj
  let : Algebra.IsAlgebraic S A := ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  have hB := (IsTranscendenceBasis.mvPolynomial (Fin n) k).algebraMap_comp (A := A)
  have hdeg := hB.cardinalMk_eq_trdeg
  rw [dim_integral (A := S) hinj, dim_mvpoly, ← hdeg]
  simp

private theorem finite_projection {k ι : Type} [Field k] [Finite ι]
    (v : ι → PowerSeries k) (hv : LinearIndependent k v) :
    ∃ N : ℕ, LinearIndependent k (PowerSeries.trunc N ∘ v) := by
  classical
  let L := Finsupp.linearCombination k v
  let K : ℕ → Submodule k (ι →₀ k) := fun n => ((PowerSeries.trunc n).comp L).ker
  have anti : Antitone K := by
    intro i j hij a ha
    change PowerSeries.trunc j (L a) = 0 at ha
    change PowerSeries.trunc i (L a) = 0
    rw [← PowerSeries.trunc_trunc_of_le (L a) hij, ha]
    simp
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition anti
  refine ⟨N, linearIndependent_iff_injective_finsuppLinearCombination.mpr ?_⟩
  rw [Finsupp.linearCombination_linear_comp, ← LinearMap.ker_eq_bot]
  change K N = ⊥
  apply le_antisymm _ bot_le
  intro a ha
  change a = 0
  apply (linearIndependent_iff_injective_finsuppLinearCombination.mp hv)
  rw [map_zero]
  ext j
  have ha' : a ∈ K (max N (j + 1)) := hN _ (le_max_left _ _) ▸ ha
  change PowerSeries.trunc (max N (j + 1)) (L a) = 0 at ha'
  have hcoeff := congrArg (Polynomial.coeff · j) ha'
  simpa [PowerSeries.coeff_trunc, show j < max N (j + 1) from
    (Nat.lt_succ_self j).trans_le (le_max_right _ _)] using hcoeff

private theorem coefficientTest_iff {k ι : Type} [Field k] (f : ι → PowerSeries k) :
    passesCoefficientTest f ↔ AlgebraicIndependent k f := by
  let b := MvPolynomial.basisMonomials ι k
  let F := (MvPolynomial.aeval (R := k) f).toLinearMap
  have basis_iff : LinearIndependent k (F ∘ b) ↔ AlgebraicIndependent k f :=
    by
      rw [linearIndependent_iff_injective_finsuppLinearCombination,
        Finsupp.linearCombination_linear_comp, ← b.coe_repr_symm, LinearMap.coe_comp,
        algebraicIndependent_iff_injective_aeval]
      exact Injective.of_comp_iff' F b.repr.symm.bijective
  change (∀ s : Finset (ι →₀ ℕ), ∃ N : ℕ,
    LinearIndependent k (PowerSeries.trunc N ∘ ((F ∘ b) ∘ (Subtype.val : s → _)))) ↔ _
  rw [← basis_iff, linearIndependent_iff_finset_linearIndependent]
  constructor
  · intro h s
    obtain ⟨N, hN⟩ := h s
    exact LinearIndependent.of_comp (PowerSeries.trunc N) hN
  · intro h s
    exact finite_projection _ (h s)

private theorem threshold (k : Type) [Field k] (r : ℕ)
    (f : Fin r → PowerSeries k) (d : ℕ) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (Generated f) ↔
      ∃ s : Set (Generated f), s ⊆ Set.range (generators f) ∧
        d ≤ Nat.card s ∧
        passesCoefficientTest (fun x : s => ((x.val : Generated f) : PowerSeries k)) := by
  let S := Generated f
  let : Algebra.FiniteType k S := Algebra.FiniteType.adjoin_of_finite (Set.finite_range f)
  have htop : Algebra.adjoin k (Set.range (generators f)) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
    rfl
  let : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range (generators f))) S := by
    rw [htop]
    let hintegral := Algebra.isIntegral_of_surjective (R := (⊤ : Subalgebra k S))
      (B := S) (fun y => ⟨⟨y, trivial⟩, rfl⟩)
    exact ⟨fun x => (hintegral.isIntegral x).isAlgebraic⟩
  rw [dim_trdeg k S]
  constructor
  · intro hd
    obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range (generators f))
    refine ⟨s, hs, ?_, (coefficientTest_iff _).mpr (hb.1.map' (f := S.val) Subtype.val_injective)⟩
    rw [← hb.cardinalMk_eq_trdeg] at hd
    exact_mod_cast hd
  · rintro ⟨s, hs, hd, hc⟩
    have hi := (coefficientTest_iff _).mp hc
    have hsub : AlgebraicIndependent k ((↑) : s → S) := hi.of_comp S.val
    have hc' := Cardinal.toNat_le_toNat hsub.cardinalMk_le_trdeg
      (trdeg_lt_aleph0_of_finiteType (R := k) (S := S))
    exact_mod_cast hd.trans hc'

private theorem dim_independent {k ι : Type} [Field k] [Finite ι]
    {f : ι → PowerSeries k} (hf : AlgebraicIndependent k f) :
    ringKrullDim (Generated f) = (Nat.card ι : WithBot ℕ∞) := by
  rw [← ringKrullDim_eq_of_ringEquiv hf.aevalEquiv.toRingEquiv, dim_mvpoly]

private theorem same_prefix (N : ℕ) : ∃ g : PowerSeries ℚ,
    PowerSeries.trunc N g = PowerSeries.trunc N ((PowerSeries.X : PowerSeries ℚ) ^ 2) ∧
    ringKrullDim (Generated ![(PowerSeries.X : PowerSeries ℚ), PowerSeries.X ^ 2]) = 1 ∧
    ringKrullDim (Generated ![(PowerSeries.X : PowerSeries ℚ), g]) = 2 := by
  classical
  let X : PowerSeries ℚ := PowerSeries.X
  let x : Unit → PowerSeries ℚ := fun _ => X
  have hx : AlgebraicIndependent ℚ x := by
    rw [algebraicIndependent_singleton_iff ()]
    apply transcendental_iff_injective.mpr
    have h : Polynomial.aeval (R := ℚ) X = Polynomial.coeToPowerSeries.algHom ℚ := by
      ext
      simp [X]
    rw [h]
    exact Polynomial.coe_injective ℚ
  change ∃ g : PowerSeries ℚ, PowerSeries.trunc N g = PowerSeries.trunc N (X ^ 2) ∧
    ringKrullDim (Generated ![X, X ^ 2]) = 1 ∧ ringKrullDim (Generated ![X, g]) = 2
  have hr : Set.range x = {X} := by
    ext a
    simp [x]
  have : Countable (MvPolynomial Unit ℚ) :=
    (MvPolynomial.basisMonomials Unit ℚ).repr.injective.countable
  let : Countable (Generated x) := hx.aevalEquiv.surjective.countable
  let : Uncountable (Set ℕ) := Cardinal.aleph0_lt_mk_iff.mp
    (by rw [Cardinal.mk_set_nat]; exact Cardinal.aleph0_lt_continuum)
  let v (s : Set ℕ) : PowerSeries ℚ :=
    X ^ 2 + X ^ N * PowerSeries.mk (fun n => if n ∈ s then 1 else 0)
  have hv : Injective v := by
    intro s t h
    have hp := mul_left_cancel₀ (pow_ne_zero N (PowerSeries.X_ne_zero (R := ℚ)))
      (add_left_cancel h)
    ext n
    have hcoeff := congrArg (PowerSeries.coeff n) hp
    simp only [PowerSeries.coeff_mk] at hcoeff
    by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all
  have hex : ∃ s, Transcendental (Generated x) (v s) := by
    by_contra! h
    have : Countable {z : PowerSeries ℚ // IsAlgebraic (Generated x) z} :=
      (Algebraic.countable (Generated x) (PowerSeries ℚ)).to_subtype
    let j (s : Set ℕ) : {z : PowerSeries ℚ // IsAlgebraic (Generated x) z} :=
      ⟨v s, not_not.mp (h s)⟩
    have hj : Injective j := fun _ _ he => hv (congrArg Subtype.val he)
    exact not_countable hj.countable
  obtain ⟨s, hs⟩ := hex
  let g := v s
  refine ⟨g, ?_, ?_, ?_⟩
  · simp [g, v, X, PowerSeries.trunc_X_pow_self_mul]
  · have he : Generated ![X, X ^ 2] = Generated x := by
      change Algebra.adjoin ℚ (Set.range ![X, X ^ 2]) = Algebra.adjoin ℚ (Set.range x)
      rw [Matrix.range_cons_cons_empty, hr]
      apply le_antisymm
      · apply Algebra.adjoin_le
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact Algebra.subset_adjoin (Set.mem_singleton _)
        · obtain rfl : z = X ^ 2 := Set.mem_singleton_iff.mp hz
          exact (Algebra.adjoin ℚ ({X} : Set (PowerSeries ℚ))).pow_mem
            (Algebra.subset_adjoin (Set.mem_singleton _)) 2
      · exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    rw [he, dim_independent hx]
    simp
  · have hi := (hx.option_iff_transcendental g).mpr hs
    let e (i : Fin 2) : Option Unit := if i = 0 then some () else none
    have hei : Injective e := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [e] at *
    have hcomp : (fun o : Option Unit => o.elim g x) ∘ e = ![X, g] := by
      funext i
      fin_cases i <;> simp [e, x]
    have hpair := hi.comp e hei
    rw [hcomp] at hpair
    rw [dim_independent hpair, Nat.card_fin]
    norm_num

end OMA.S_mo_393087

theorem OMA.solution : type_of% @OMA.S_mo_393087.main :=
  ⟨OMA.S_mo_393087.threshold, OMA.S_mo_393087.same_prefix⟩
