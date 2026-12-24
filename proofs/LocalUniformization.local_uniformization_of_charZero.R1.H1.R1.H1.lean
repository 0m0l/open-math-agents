import OMAReductions.R_LocalUniformization_local_uniformization_of_charZero_R1_H1_R1

/-!
# Discrete Rank-1 Characteristic-Zero Local Uniformization (Zero-Dimensional Center)

Proof of `LocalUniformization.local_uniformization_of_charZero.R1.H1.R1.H1`:
Every discrete valuation subring `𝒪` of a finitely generated characteristic-zero field
extension `F / k` with algebraic residue field and `2 ≤ trdeg k F` admits local
uniformization over `k` (Zariski 1940).
-/

-- Step LocalUniformization.local_uniformization_of_charZero.R1.H1.R1.H1
-- Credit: @ordinarybob

namespace LocalUniformizationDVR

open IsLocalRing ValuationSubring Polynomial MvPolynomial Ideal

/- ### Part 1: Algebraic domains and polynomial kernel generators -/

private lemma isField_of_isAlgebraic_domain {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] (halg : Algebra.IsAlgebraic k R) : IsField R := by
  have : Algebra.IsIntegral k R := halg.isIntegral
  exact (Algebra.IsIntegral.isField_iff_isField (R := k) (S := R)
    (RingHom.injective (algebraMap k R))).mp (Field.toIsField k)

private lemma isAlgebraic_of_injective_algHom {k R S : Type*} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (f : R →ₐ[k] S) (hf : Function.Injective f)
    (halg : Algebra.IsAlgebraic k S) : Algebra.IsAlgebraic k R := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp0, hpe⟩ := halg.isAlgebraic (f x)
  refine ⟨p, hp0, hf ?_⟩
  rw [map_zero, ← Polynomial.aeval_algHom_apply f x p]
  exact hpe

private lemma finSuccEquiv_symm_X {L : Type*} [CommRing L] (n : ℕ) :
    (MvPolynomial.finSuccEquiv L n).symm Polynomial.X = MvPolynomial.X 0 := by
  apply (MvPolynomial.finSuccEquiv L n).injective
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_zero]

private lemma finSuccEquiv_symm_C_C {L : Type*} [CommRing L] (n : ℕ) (c : L) :
    (MvPolynomial.finSuccEquiv L n).symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
  apply (MvPolynomial.finSuccEquiv L n).injective
  rw [AlgEquiv.apply_symm_apply]
  exact ((MvPolynomial.finSuccEquiv L n).commutes c).symm

private lemma finSuccEquiv_symm_C_X {L : Type*} [CommRing L] (n : ℕ) (i : Fin n) :
    (MvPolynomial.finSuccEquiv L n).symm (Polynomial.C (MvPolynomial.X i)) =
      MvPolynomial.X i.succ := by
  apply (MvPolynomial.finSuccEquiv L n).injective
  rw [AlgEquiv.apply_symm_apply, MvPolynomial.finSuccEquiv_X_succ]

private lemma ker_mvPolynomial_eval_span_card {L κ : Type*} [Field L] [Field κ] [Algebra L κ]
    (halg : Algebra.IsAlgebraic L κ) :
    ∀ (n : ℕ) (v : Fin n → κ),
      ∃ g : Fin n → MvPolynomial (Fin n) L,
        RingHom.ker (MvPolynomial.aeval v).toRingHom = Ideal.span (Set.range g)
  | 0, v => by
    refine ⟨Fin.elim0, ?_⟩
    rw [Set.range_eq_empty, Ideal.span_empty]
    ext p
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_bot]
    rw [MvPolynomial.eq_C_of_isEmpty p]
    simp only [MvPolynomial.aeval_C, map_eq_zero]
  | n + 1, v => by
    classical
    let v₀ : Fin n → κ := fun i => v i.succ
    obtain ⟨g₀, hg₀⟩ := ker_mvPolynomial_eval_span_card halg n v₀
    let ev₀ : MvPolynomial (Fin n) L →ₐ[L] κ := MvPolynomial.aeval v₀
    let I₀ : Ideal (MvPolynomial (Fin n) L) := RingHom.ker ev₀.toRingHom
    have hI₀_eq : I₀ = Ideal.span (Set.range g₀) := hg₀
    have : I₀.IsPrime := RingHom.ker_isPrime ev₀.toRingHom
    let K₀ := (MvPolynomial (Fin n) L) ⧸ I₀
    let liftK₀ : K₀ →ₐ[L] κ := Ideal.Quotient.liftₐ I₀ ev₀ (fun _ h => h)
    have hliftK₀_inj : Function.Injective liftK₀ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hK₀_alg : Algebra.IsAlgebraic L K₀ :=
      isAlgebraic_of_injective_algHom liftK₀ hliftK₀_inj halg
    have hK₀_field : IsField K₀ := isField_of_isAlgebraic_domain hK₀_alg
    let : Field K₀ := hK₀_field.toField
    let : Algebra K₀ κ := liftK₀.toRingHom.toAlgebra
    have : IsScalarTower L K₀ κ := IsScalarTower.of_algebraMap_eq fun c => by
      change algebraMap L κ c = liftK₀ (algebraMap L K₀ c)
      exact (liftK₀.commutes c).symm
    let P : Polynomial K₀ := minpoly K₀ (v 0)
    obtain ⟨Plift, hPlift⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I₀)
      Ideal.Quotient.mk_surjective P
    let e := MvPolynomial.finSuccEquiv L n
    let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) L :=
      Fin.cases (e.symm Plift) (fun i => e.symm (Polynomial.C (g₀ i)))
    have heval_symm : ∀ q : Polynomial (MvPolynomial (Fin n) L),
        MvPolynomial.aeval v (e.symm q) =
          Polynomial.aeval (v 0) (q.map (Ideal.Quotient.mk I₀)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p q hp hq =>
        simp only [map_add, Polynomial.map_add, hp, hq]
      | monomial m a =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.aeval_C, Polynomial.aeval_X]
        have hC : ∀ b : MvPolynomial (Fin n) L,
            MvPolynomial.aeval v (e.symm (Polynomial.C b)) = ev₀ b := by
          intro b
          induction b using MvPolynomial.induction_on with
          | C c =>
            rw [finSuccEquiv_symm_C_C]; simp [ev₀]
          | add p q hp hq =>
            simp only [map_add, hp, hq]
          | mul_X p i hp =>
            dsimp only [e] at hp ⊢
            rw [map_mul, map_mul, map_mul, map_mul, hp, finSuccEquiv_symm_C_X,
              MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        rw [finSuccEquiv_symm_X, hC a]
        simp only [MvPolynomial.aeval_X]
        rfl
    refine ⟨g, le_antisymm ?_ ?_⟩
    · intro h hh
      simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hh
      set q : Polynomial (MvPolynomial (Fin n) L) := e h
      have hq0 : Polynomial.aeval (v 0) (q.map (Ideal.Quotient.mk I₀)) = 0 := by
        rw [← heval_symm q, AlgEquiv.symm_apply_apply]
        exact hh
      have hdvd : P ∣ q.map (Ideal.Quotient.mk I₀) :=
        minpoly.dvd K₀ (v 0) hq0
      obtain ⟨rbar, hrbar⟩ := hdvd
      obtain ⟨r, hr⟩ := Polynomial.map_surjective (Ideal.Quotient.mk I₀)
        Ideal.Quotient.mk_surjective rbar
      set rem : Polynomial (MvPolynomial (Fin n) L) := q - Plift * r
      have hrem_map : rem.map (Ideal.Quotient.mk I₀) = 0 := by
        simp only [rem, Polynomial.map_sub, Polynomial.map_mul, hPlift, hr, hrbar, sub_self]
      have hrem_coeff : ∀ j : ℕ, rem.coeff j ∈ I₀ := by
        intro j
        have h0 := congrArg (fun p => p.coeff j) hrem_map
        rw [Polynomial.coeff_map, Polynomial.coeff_zero] at h0
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      have hrem_mem : e.symm rem ∈ Ideal.span (Set.range g) := by
        rw [Polynomial.as_sum_support_C_mul_X_pow rem, map_sum]
        refine Ideal.sum_mem _ fun j _ => ?_
        rw [map_mul]
        refine Ideal.mul_mem_right _ _ ?_
        have hcj : rem.coeff j ∈ Ideal.span (Set.range g₀) := hI₀_eq ▸ hrem_coeff j
        have hmem_map : e.symm (Polynomial.C (rem.coeff j)) ∈
            (Ideal.span (Set.range g₀)).map (e.symm.toRingHom.comp Polynomial.C) :=
          Ideal.mem_map_of_mem _ hcj
        rw [Ideal.map_span] at hmem_map
        refine Ideal.span_mono ?_ hmem_map
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i.succ, rfl⟩
      have hq_eq : h = e.symm rem + e.symm Plift * e.symm r := by
        have : rem + Plift * r = q := sub_add_cancel q (Plift * r)
        calc h = e.symm q := (e.symm_apply_apply h).symm
          _ = e.symm (rem + Plift * r) := by rw [this]
          _ = e.symm rem + e.symm Plift * e.symm r := by rw [map_add, map_mul]
      rw [hq_eq]
      exact Ideal.add_mem _ hrem_mem
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      cases i using Fin.cases with
      | zero =>
        change MvPolynomial.aeval v (e.symm Plift) = 0
        rw [heval_symm, hPlift]
        exact minpoly.aeval K₀ (v 0)
      | succ i =>
        change MvPolynomial.aeval v (e.symm (Polynomial.C (g₀ i))) = 0
        rw [heval_symm, Polynomial.map_C, Polynomial.aeval_C]
        have hg_mem : g₀ i ∈ I₀ := hI₀_eq ▸ Ideal.subset_span ⟨i, rfl⟩
        have hq0 : Ideal.Quotient.mk I₀ (g₀ i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg_mem
        rw [hq0, map_zero]

/- ### Part 2: Krull dimension of affine domains at algebraic centers -/

private lemma mvPolynomial_height_eq_card {k : Type*} [Field k] :
    ∀ (n : ℕ) (q : Ideal (MvPolynomial (Fin n) k)) [q.IsPrime],
      Algebra.IsAlgebraic k ((MvPolynomial (Fin n) k) ⧸ q) →
      q.height = (n : ℕ∞)
  | 0, q, hq, _ => by
    have hqbot : q = ⊥ := by
      ext p
      rw [Ideal.mem_bot]
      refine ⟨fun hp => ?_, fun h => h ▸ Ideal.zero_mem q⟩
      by_contra hp0
      rw [MvPolynomial.eq_C_of_isEmpty p] at hp hp0
      have hc0 : MvPolynomial.coeff 0 p ≠ 0 := fun h => hp0 (by rw [h, map_zero])
      have hunit : IsUnit (MvPolynomial.C (MvPolynomial.coeff 0 p) : MvPolynomial (Fin 0) k) :=
        (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C
      exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hp hunit)
    subst hqbot
    simp
  | n + 1, q, _, halg => by
    have hq_field : IsField ((MvPolynomial (Fin (n + 1)) k) ⧸ q) :=
      isField_of_isAlgebraic_domain halg
    have hq_max : q.IsMaximal :=
      (Ideal.Quotient.maximal_ideal_iff_isField_quotient q).mpr hq_field
    let e := MvPolynomial.finSuccEquiv k n
    let Q : Ideal (Polynomial (MvPolynomial (Fin n) k)) := q.map e.toRingHom
    have hQ_max : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e.toRingEquiv
    let p : Ideal (MvPolynomial (Fin n) k) := Q.under (MvPolynomial (Fin n) k)
    have hp_prime : p.IsPrime := Ideal.IsPrime.under _ Q
    have : Q.LiesOver p := ⟨rfl⟩
    let quotMap : (MvPolynomial (Fin n) k ⧸ p) →ₐ[k]
        (Polynomial (MvPolynomial (Fin n) k) ⧸ Q) :=
      Ideal.Quotient.liftₐ p ((Ideal.Quotient.mkₐ k Q).comp (Polynomial.CAlgHom)) (fun a ha => by
        change Ideal.Quotient.mk Q (Polynomial.C a) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    have hquotMap_inj : Function.Injective quotMap := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk Q (Polynomial.C a) = 0 at hx
      have hmem : Polynomial.C a ∈ Q := Ideal.Quotient.eq_zero_iff_mem.mp hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    let eQuot : (Polynomial (MvPolynomial (Fin n) k) ⧸ Q) ≃ₐ[k]
        (MvPolynomial (Fin (n + 1)) k ⧸ q) :=
      (Ideal.quotientEquivAlg q Q e rfl).symm
    have hp_alg : Algebra.IsAlgebraic k ((MvPolynomial (Fin n) k) ⧸ p) :=
      isAlgebraic_of_injective_algHom (eQuot.toAlgHom.comp quotMap)
        (eQuot.injective.comp hquotMap_inj) halg
    have hp_ht : p.height = (n : ℕ∞) := mvPolynomial_height_eq_card n p hp_alg
    have hQ_ht : Q.height = p.height + 1 := Polynomial.height_eq_height_add_one p Q
    rw [← e.toRingEquiv.height_map q]
    change Q.height = ((n + 1 : ℕ) : ℕ∞)
    rw [hQ_ht, hp_ht]
    norm_cast

private lemma height_le_of_hasGoingDown {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    [Q.LiesOver p] : p.height ≤ Q.height := by
  have hp_eq : p.height = Order.height (⟨p, inferInstance⟩ : PrimeSpectrum R) :=
    PrimeSpectrum.height_eq_orderHeight ⟨p, inferInstance⟩
  have hQ_eq : Q.height = Order.height (⟨Q, inferInstance⟩ : PrimeSpectrum S) :=
    PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩
  rw [hp_eq, hQ_eq, Order.height_eq_iSup_last_eq]
  refine iSup₂_le fun l hl => ?_
  have : Q.LiesOver l.last.asIdeal := by rw [hl]; infer_instance
  obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l Q
  rw [← hlen, ← hlast]
  exact Order.length_le_height_last

private lemma mem_intermediateField_adjoin_div_subalg {k F : Type*} [Field k] [Field F]
    [Algebra k F] (S : Set F) {x : F} (hx : x ∈ IntermediateField.adjoin k S) :
    ∃ a b : Algebra.adjoin k S, (b : F) ≠ 0 ∧ x = (a : F) / (b : F) := by
  let R₀ : Subalgebra k F := Algebra.adjoin k S
  let K₀ : IntermediateField k F :=
    { carrier := {z : F | ∃ a b : R₀, (b : F) ≠ 0 ∧ z = (a : F) / (b : F)}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast; field_simp
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast; ring
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : (a : F) = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩; simp [ha]
        · refine ⟨b, a, ha, ?_⟩; simp
      algebraMap_mem' := fun c => ⟨algebraMap k R₀ c, 1, one_ne_zero, by simp⟩ }
  have hle : IntermediateField.adjoin k S ≤ K₀ :=
    IntermediateField.adjoin_le_iff.mpr fun z hz =>
      ⟨⟨z, Algebra.subset_adjoin hz⟩, 1, one_ne_zero, by simp⟩
  exact hle hx

private lemma isFractionRing_of_adjoin_eq_top {k F : Type*} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F) (hgen : IntermediateField.adjoin k (A : Set F) = ⊤) :
    IsFractionRing A F := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy : (y : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    exact isUnit_iff_ne_zero.mpr (fun h0 => hy (Subtype.ext h0))
  · intro x
    have hx : x ∈ IntermediateField.adjoin k (A : Set F) := by rw [hgen]; trivial
    obtain ⟨a, b, hb0, hdiv⟩ := mem_intermediateField_adjoin_div_subalg (A : Set F) hx
    have hA_eq : Algebra.adjoin k (A : Set F) = A := Algebra.adjoin_eq A
    let a' : A := ⟨a.1, (SetLike.ext_iff.mp hA_eq a.1).mp a.2⟩
    let b' : A := ⟨b.1, (SetLike.ext_iff.mp hA_eq b.1).mp b.2⟩
    have hb' : b' ≠ 0 := fun h0 => hb0 (congrArg Subtype.val h0)
    refine ⟨(a', ⟨b', mem_nonZeroDivisors_iff_ne_zero.mpr hb'⟩), ?_⟩
    change x * (b' : F) = (a' : F)
    change x = (a' : F) / (b' : F) at hdiv
    rw [hdiv, div_mul_cancel₀ _ hb0]
  · intro x y hxy
    exact ⟨1, by simpa using Subtype.ext hxy⟩

private lemma isAlgebraic_adjoin_of_isAlgebraic_intermediateField {k F : Type*} [Field k] [Field F]
    [Algebra k F] (S : Set F)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin k S) F) :
    Algebra.IsAlgebraic (Algebra.adjoin k S) F := by
  classical
  let R₀ : Subalgebra k F := Algebra.adjoin k S
  let K₀ : IntermediateField k F := IntermediateField.adjoin k S
  refine ⟨fun x => ?_⟩
  obtain ⟨P, hP0, hPeval⟩ := halg.isAlgebraic x
  have hrep : ∀ j : ℕ, ∃ a b : R₀, (b : F) ≠ 0 ∧ ((P.coeff j : K₀) : F) = (a : F) / (b : F) :=
    fun j => mem_intermediateField_adjoin_div_subalg S (P.coeff j).2
  choose num den hden0 hfrac using hrep
  let Q : R₀ := ∏ j ∈ P.support, den j
  have hQ0 : (Q : F) ≠ 0 := by
    rw [SubmonoidClass.coe_finsetProd]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hden0 j
  let c : ℕ → R₀ := fun j => num j * ∏ i ∈ P.support.erase j, den i
  let P' : Polynomial R₀ := ∑ j ∈ P.support, Polynomial.monomial j (c j)
  have hc_eq : ∀ j ∈ P.support, (c j : F) = (Q : F) * ((P.coeff j : K₀) : F) := by
    intro j hj
    have hQsplit : (Q : F) = (den j : F) * ∏ i ∈ P.support.erase j, (den i : F) := by
      rw [SubmonoidClass.coe_finsetProd,
        ← Finset.mul_prod_erase P.support (fun i => (den i : F)) hj]
    have hcF : (c j : F) = (num j : F) * ∏ i ∈ P.support.erase j, (den i : F) := by
      simp [c]
    rw [hcF, hQsplit, hfrac j]
    field_simp [hden0 j]
  refine ⟨P', ?_, ?_⟩
  · intro hP'0
    apply hP0
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_zero]
    by_cases hj : j ∈ P.support
    · have h0 : P'.coeff j = 0 := by rw [hP'0, Polynomial.coeff_zero]
      have hcoeff : P'.coeff j = c j := by
        simp only [P', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro hnot; exact absurd hj hnot
      rw [hcoeff] at h0
      have h1 : (Q : F) * ((P.coeff j : K₀) : F) = 0 := by
        rw [← hc_eq j hj, h0]; rfl
      have h2 : ((P.coeff j : K₀) : F) = 0 := (mul_eq_zero.mp h1).resolve_left hQ0
      exact Subtype.ext h2
    · exact Polynomial.notMem_support_iff.mp hj
  · have hP'_eval : Polynomial.aeval x P' = (Q : F) * Polynomial.aeval x P := by
      simp only [P', map_sum, Polynomial.aeval_monomial]
      conv_rhs => rw [Polynomial.as_sum_support P]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Polynomial.aeval_monomial]
      change (c j : F) * x ^ j = (Q : F) * (((P.coeff j : K₀) : F) * x ^ j)
      rw [hc_eq j hj, mul_assoc]
    rw [hP'_eval, hPeval, mul_zero]

private lemma ringKrullDim_centerOn_ge_trdeg {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F]
    (hAlg : Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪))
    (A : Subalgebra k F) (hA : ∀ a : A, (a : F) ∈ 𝒪)
    [Algebra.FiniteType k A] [IsFractionRing A F]
    (d : ℕ) (htr : Algebra.trdeg k F = (d : Cardinal)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime (𝒪.centerOn A hA)) := by
  classical
  let m : Ideal A := 𝒪.centerOn A hA
  let resA : A →ₐ[k] IsLocalRing.ResidueField 𝒪 :=
    { toFun := fun a => IsLocalRing.residue 𝒪 ⟨(a : F), hA a⟩
      map_one' := map_one (IsLocalRing.residue 𝒪)
      map_mul' := fun a b => map_mul (IsLocalRing.residue 𝒪) ⟨(a : F), hA a⟩ ⟨(b : F), hA b⟩
      map_zero' := map_zero (IsLocalRing.residue 𝒪)
      map_add' := fun a b => map_add (IsLocalRing.residue 𝒪) ⟨(a : F), hA a⟩ ⟨(b : F), hA b⟩
      commutes' := fun c => by
        have h1 : (⟨((algebraMap k A c : A) : F), hA (algebraMap k A c)⟩ : 𝒪) = algebraMap k 𝒪 c :=
          Subtype.ext (by
            change algebraMap k F c = algebraMap 𝒪 F (algebraMap k 𝒪 c)
            exact IsScalarTower.algebraMap_apply k 𝒪 F c)
        change IsLocalRing.residue 𝒪 ⟨((algebraMap k A c : A) : F), hA (algebraMap k A c)⟩ =
          algebraMap k (IsLocalRing.ResidueField 𝒪) c
        rw [h1]
        rfl }
  have hker_resA : RingHom.ker resA.toRingHom = m := by
    ext a
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, m,
      ValuationSubring.centerOn, Ideal.mem_comap]
    exact IsLocalRing.residue_eq_zero_iff _
  let liftA : (A ⧸ m) →ₐ[k] IsLocalRing.ResidueField 𝒪 :=
    Ideal.Quotient.liftₐ m resA (fun a ha => by rwa [← hker_resA] at ha)
  have hliftA_inj : Function.Injective liftA := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_resA ▸ hx)
  have hm_alg : Algebra.IsAlgebraic k (A ⧸ m) :=
    isAlgebraic_of_injective_algHom liftA hliftA_inj hAlg
  obtain ⟨s, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg k A
  let x : Fin s → F := fun i => (g (MvPolynomial.X i) : F)
  have haeval_x : MvPolynomial.aeval x = A.val.comp g := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [x]
  have hx_indep : AlgebraicIndependent k x := by
    rw [algebraicIndependent_iff_injective_aeval, haeval_x]
    exact Subtype.val_injective.comp hginj
  have hx_alg_K : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range x)) F := by
    let Kx : IntermediateField k F := IntermediateField.adjoin k (Set.range x)
    have hA_in_alg : ∀ a : A, IsAlgebraic Kx (a : F) := by
      intro a
      obtain ⟨P, hPmonic, hPa⟩ := hgint a
      have hmap_in : ∀ p : MvPolynomial (Fin s) k, (g p : F) ∈ Kx := by
        intro p
        rw [show (g p : F) = MvPolynomial.aeval x p from (AlgHom.congr_fun haeval_x p).symm]
        induction p using MvPolynomial.induction_on with
        | C c =>
          rw [MvPolynomial.aeval_C]
          exact IntermediateField.algebraMap_mem Kx c
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p i hp =>
          rw [map_mul, MvPolynomial.aeval_X]
          exact mul_mem hp (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
      let φ : MvPolynomial (Fin s) k →+* Kx :=
        (A.val.comp g).toRingHom.codRestrict Kx.toSubring hmap_in
      refine ⟨P.map φ, (hPmonic.map φ).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap Kx F).comp φ = A.val.toRingHom.comp g.toRingHom := rfl
      rw [hcomp]
      have h2 : Polynomial.eval₂ g.toRingHom a P = 0 := hPa
      have h3 : A.val.toRingHom (Polynomial.eval₂ g.toRingHom a P) = 0 := by rw [h2, map_zero]
      rwa [Polynomial.hom_eval₂] at h3
    refine ⟨fun z => ?_⟩
    obtain ⟨⟨a, b⟩, hzb⟩ := IsLocalization.surj (nonZeroDivisors A) z
    have hb0 : (b : F) ≠ 0 := by
      have hbne : (b : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      exact fun h0 => hbne (Subtype.ext h0)
    have hz_eq : z = (a : F) * (b : F)⁻¹ := by
      have h1 : z * (b : F) = (a : F) := hzb
      rw [← h1, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
    rw [hz_eq]
    exact (hA_in_alg a).mul (hA_in_alg b).inv
  have hx_alg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) F :=
    isAlgebraic_adjoin_of_isAlgebraic_intermediateField (Set.range x) hx_alg_K
  have hx_basis : IsTranscendenceBasis k x :=
    hx_indep.isTranscendenceBasis_iff_isAlgebraic.mpr hx_alg
  have hs_eq_d : s = d := by
    have hcard := hx_basis.cardinalMk_eq_trdeg
    rw [htr, Cardinal.mk_fintype, Fintype.card_fin] at hcard
    exact_mod_cast hcard
  let q : Ideal (MvPolynomial (Fin s) k) := m.comap g.toRingHom
  have hq_prime : q.IsPrime := Ideal.IsPrime.comap g.toRingHom
  let quot_g : ((MvPolynomial (Fin s) k) ⧸ q) →ₐ[k] (A ⧸ m) :=
    Ideal.Quotient.liftₐ q ((Ideal.Quotient.mkₐ k m).comp g) (fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hquot_g_inj : Function.Injective quot_g := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk m (g a) = 0 at hy
    have hmem : g a ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp hy
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hq_alg : Algebra.IsAlgebraic k ((MvPolynomial (Fin s) k) ⧸ q) :=
    isAlgebraic_of_injective_algHom quot_g hquot_g_inj hm_alg
  have hq_ht : q.height = (s : ℕ∞) := mvPolynomial_height_eq_card s q hq_alg
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hginj
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨hgint⟩
  have : m.LiesOver q := ⟨rfl⟩
  have hht_le : q.height ≤ m.height := height_le_of_hasGoingDown q m
  rw [hq_ht, hs_eq_d] at hht_le
  have hloc_dim : ringKrullDim (Localization.AtPrime m) = (m.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  rw [hloc_dim]
  exact WithBot.coe_le_coe.mpr hht_le

/- ### Part 3: Uniformizer, transcendence basis inside `𝒪`, primitive element, and `f₀` -/

private lemma uniformizer_transcendental {k F : Type*} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F]
    [IsDiscreteValuationRing 𝒪] {π : 𝒪} (hπ : Irreducible π) :
    Transcendental k (π : F) := by
  intro ⟨p, hp0, hpeval⟩
  let m := p.natTrailingDegree
  have hcoeff : p.coeff m ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp0
  have hdvd : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h0
    apply hcoeff
    rw [hq]
    have hmul := Polynomial.coeff_X_pow_mul q m 0
    simpa [h0] using hmul
  have hπ_ne : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hqeval : Polynomial.aeval (π : F) q = 0 := by
    rw [hq, map_mul, map_pow, Polynomial.aeval_X] at hpeval
    exact (mul_eq_zero.mp hpeval).resolve_left (pow_ne_zero m hπ_ne)
  have hqeval_O : Polynomial.aeval π q = 0 := by
    apply Subtype.ext
    have hmap : ((Polynomial.aeval π q : 𝒪) : F) = Polynomial.aeval (π : F) q := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      change 𝒪.subtype (Polynomial.eval₂ (algebraMap k 𝒪) π q) = _
      rw [Polynomial.hom_eval₂]
      congr 1
      ext c
      exact (IsScalarTower.algebraMap_apply k 𝒪 F c).symm
    rw [hmap, hqeval]; rfl
  have hqsplit : q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
    rw [add_comm, Polynomial.X_mul_divX_add]
  have h0' : algebraMap k 𝒪 (q.coeff 0) + π * Polynomial.aeval π q.divX = 0 := by
    have := congrArg (Polynomial.aeval π) hqsplit
    rw [hqeval_O, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at this
    exact this.symm
  have hmem : algebraMap k 𝒪 (q.coeff 0) ∈ maximalIdeal 𝒪 := by
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
    refine ⟨-Polynomial.aeval π q.divX, ?_⟩
    linear_combination h0'
  have hunit : IsUnit (algebraMap k 𝒪 (q.coeff 0)) :=
    (isUnit_iff_ne_zero.mpr hq0).map (algebraMap k 𝒪)
  exact (IsLocalRing.notMem_maximalIdeal.mpr hunit) hmem

private lemma isAlgebraic_adjoin_valuationSubring {k F : Type*} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) :
    Algebra.IsAlgebraic (Algebra.adjoin k (𝒪 : Set F)) F := by
  refine ⟨fun x => ?_⟩
  rcases ValuationSubring.mem_or_inv_mem 𝒪 x with hx | hxinv
  · let a : Algebra.adjoin k (𝒪 : Set F) := ⟨x, Algebra.subset_adjoin hx⟩
    refine ⟨Polynomial.X - Polynomial.C a, Polynomial.X_sub_C_ne_zero a, ?_⟩
    simp [a]
  · by_cases hx0 : x = 0
    · subst hx0; exact isAlgebraic_zero
    · let b : Algebra.adjoin k (𝒪 : Set F) := ⟨x⁻¹, Algebra.subset_adjoin hxinv⟩
      refine ⟨Polynomial.C b * Polynomial.X - 1, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p => p.coeff 0) h0
        simp at h1
      · simp [b, inv_mul_cancel₀ hx0]

private lemma finSuccEquiv_symm_derivative {k : Type*} [Field k] (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) k)) :
    MvPolynomial.pderiv (0 : Fin (d + 1)) ((MvPolynomial.finSuccEquiv k d).symm P) =
      (MvPolynomial.finSuccEquiv k d).symm P.derivative := by
  let e := MvPolynomial.finSuccEquiv k d
  have hC_pderiv : ∀ b : MvPolynomial (Fin d) k,
      MvPolynomial.pderiv (0 : Fin (d + 1)) (e.symm (Polynomial.C b)) = 0 := by
    intro b
    induction b using MvPolynomial.induction_on with
    | C c =>
      rw [finSuccEquiv_symm_C_C, MvPolynomial.pderiv_C]
    | add p q hp hq =>
      rw [map_add, map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, map_mul, (MvPolynomial.pderiv 0).leibniz, hp, finSuccEquiv_symm_C_X,
        MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i), smul_zero, smul_zero, add_zero]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial m a =>
    rw [Polynomial.derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      finSuccEquiv_symm_X, (MvPolynomial.pderiv 0).leibniz, hC_pderiv a, smul_zero, add_zero]
    cases m with
    | zero =>
      simp
    | succ m =>
      simp only [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_natCast, map_pow, finSuccEquiv_symm_X, smul_eq_mul, nsmul_eq_mul, mul_one]
      ring

private def zeroFin {d : ℕ} (hd2 : 2 ≤ d) : Fin d :=
  ⟨0, Nat.lt_of_lt_of_le (by decide) hd2⟩

private lemma exists_transcendenceBasis_in_O (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F]
    [IsDiscreteValuationRing 𝒪]
    (htr2 : (2 : Cardinal) ≤ Algebra.trdeg k F) :
    ∃ (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (_ : Irreducible π)
      (u : Fin d → F) (_ : u (zeroFin hd2) = (π : F)) (_ : ∀ i, u i ∈ 𝒪)
      (_ : IsTranscendenceBasis k u), Algebra.trdeg k F = (d : Cardinal) := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  have hπ_trans : Transcendental k (π : F) := uniformizer_transcendental 𝒪 hπ
  have hπ_indep : AlgebraicIndepOn k id ({(π : F)} : Set F) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    intro p q hpq
    let e1 : MvPolynomial ({(π : F)} : Set F) k ≃ₐ[k] Polynomial k :=
      MvPolynomial.uniqueAlgEquiv k ({(π : F)} : Set F)
    have haeval : ∀ r : MvPolynomial ({(π : F)} : Set F) k,
        MvPolynomial.aeval (fun i : ({(π : F)} : Set F) => (i : F)) r =
          Polynomial.aeval (π : F) (e1 r) := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.aeval_C]
        have hC : e1 (MvPolynomial.C c) = Polynomial.C c := by
          change MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.C c) = _
          exact MvPolynomial.eval₂_C _ _ _
        rw [hC, Polynomial.aeval_C]
      | add a b ha hb =>
        rw [map_add, map_add, map_add, ha, hb]
      | mul_X a i ha =>
        have hi : (i : F) = (π : F) := Set.mem_singleton_iff.mp i.2
        have hX : e1 (MvPolynomial.X i) = Polynomial.X := by
          change MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) (MvPolynomial.X i) = _
          exact MvPolynomial.eval₂_X _ _ _
        rw [map_mul, map_mul, map_mul, ha, hX, MvPolynomial.aeval_X, Polynomial.aeval_X, hi]
    apply e1.injective
    apply sub_eq_zero.mp
    by_contra hne
    have h0 : Polynomial.aeval (π : F) (e1 (p - q)) = 0 := by
      rw [← haeval, map_sub]
      exact sub_eq_zero.mpr hpq
    have hne' : e1 (p - q) ≠ 0 := by rwa [map_sub]
    exact hπ_trans ⟨e1 (p - q), hne', h0⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (𝒪 : Set F)) F :=
    isAlgebraic_adjoin_valuationSubring 𝒪
  obtain ⟨B, hπB, hBO, hBbasis⟩ := exists_isTranscendenceBasis_between
    ({(π : F)} : Set F) (𝒪 : Set F) (Set.singleton_subset_iff.mpr π.2) hπ_indep
  have htr_lt : Algebra.trdeg k F < Cardinal.aleph0 := trdeg_lt_aleph0 k F
  have hBcard_eq : Cardinal.mk B = Algebra.trdeg k F := hBbasis.cardinalMk_eq_trdeg
  have hBfin : B.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hBcard_eq.trans_lt htr_lt)
  let d : ℕ := hBfin.toFinset.card
  have hd_trdeg : Algebra.trdeg k F = (d : Cardinal) := by
    have : Finite B := hBfin.to_subtype
    rw [← hBcard_eq, ← Nat.cast_card, Nat.card_eq_card_finite_toFinset hBfin]
  have hd2 : 2 ≤ d := by
    rw [hd_trdeg] at htr2
    exact_mod_cast htr2
  have hπ_mem_fin : (π : F) ∈ hBfin.toFinset := hBfin.mem_toFinset.mpr (hπB rfl)
  let B' : Finset F := hBfin.toFinset.erase (π : F)
  have hB'_card : B'.card = d - 1 := Finset.card_erase_of_mem hπ_mem_fin
  let eB' : Fin (d - 1) ≃ B' :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB'_card])).symm
  let u : Fin d → F := fun i =>
    if h0 : i.val = 0 then (π : F) else (eB' ⟨i.val - 1, by omega⟩).1
  have hu0 : u (zeroFin hd2) = (π : F) := by
    dsimp only [u, zeroFin]
    have h0 : (⟨0, Nat.lt_of_lt_of_le (by decide) hd2⟩ : Fin d).val = 0 := rfl
    rw [dif_pos h0]
  have hu_range : Set.range u = B := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      dsimp only [u]
      split_ifs with h0
      · exact hπB rfl
      · exact hBfin.mem_toFinset.mp (Finset.mem_of_mem_erase (eB' ⟨i.val - 1, by omega⟩).2)
    · intro hx
      by_cases hxπ : x = (π : F)
      · exact ⟨zeroFin hd2, by rw [hu0, hxπ]⟩
      · have hxB' : x ∈ B' := Finset.mem_erase.mpr ⟨hxπ, hBfin.mem_toFinset.mpr hx⟩
        let j := eB'.symm ⟨x, hxB'⟩
        refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        exact congrArg Subtype.val (eB'.apply_symm_apply ⟨x, hxB'⟩)
  have hu_inj : Function.Injective u := by
    intro i j hij
    dsimp only [u] at hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      rw [dif_pos hi, dif_neg hj] at hij
      exact (Finset.mem_erase.mp (eB' ⟨j.val - 1, by omega⟩).2).1 hij.symm
    · exfalso
      rw [dif_neg hi, dif_pos hj] at hij
      exact (Finset.mem_erase.mp (eB' ⟨i.val - 1, by omega⟩).2).1 hij
    · rw [dif_neg hi, dif_neg hj] at hij
      have hsub := eB'.injective (Subtype.ext hij)
      have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hsub
      exact Fin.ext (by omega)
  have hu_mem : ∀ i, u i ∈ 𝒪 := fun i => hBO (hu_range ▸ ⟨i, rfl⟩)
  let eBu : Fin d ≃ B := Equiv.ofBijective (fun i => ⟨u i, hu_range ▸ ⟨i, rfl⟩⟩)
    ⟨fun i j h => hu_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, rfl⟩ := hu_range.symm ▸ hx; exact ⟨i, rfl⟩⟩
  have hu_basis : IsTranscendenceBasis k u := by
    have : u = ((↑) : B → F) ∘ eBu := rfl
    rw [this]
    exact hBbasis.comp_equiv eBu
  exact ⟨d, hd2, π, hπ, u, hu0, hu_mem, hu_basis, hd_trdeg⟩

private lemma exists_primitive_in_O (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] [CharZero k]
    (𝒪 : ValuationSubring F) (d : ℕ) (u : Fin d → F) (hu_basis : IsTranscendenceBasis k u) :
    ∃ (y : F) (_ : y ∈ 𝒪),
      IntermediateField.adjoin k (insert y (Set.range u)) = ⊤ ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range u)) F := by
  classical
  let K₀ : IntermediateField k F := IntermediateField.adjoin k (Set.range u)
  have hK₀_alg : Algebra.IsAlgebraic K₀ F := hu_basis.isAlgebraic_field
  have : Algebra.EssFiniteType K₀ F := Algebra.EssFiniteType.of_comp (R := k) (S := K₀) (T := F)
  have : FiniteDimensional K₀ F := by
    obtain ⟨s, hs⟩ := IntermediateField.fg_top K₀ F
    have hfin : FiniteDimensional K₀ (IntermediateField.adjoin K₀ (s : Set F)) :=
      IntermediateField.finiteDimensional_adjoin fun z _ =>
        (hK₀_alg.isAlgebraic z).isIntegral
    rw [hs] at hfin
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := K₀) (E := F)).toLinearEquiv
  have : CharZero K₀ :=
    ⟨fun m n hmn => Nat.cast_injective (R := k)
      (RingHom.injective (algebraMap k K₀) (by simpa using hmn))⟩
  obtain ⟨y₀, hy₀⟩ := Field.exists_primitive_element K₀ F
  let y : F := if y₀ ∈ 𝒪 then y₀ else y₀⁻¹
  have hy_mem : y ∈ 𝒪 := by
    dsimp only [y]
    split_ifs with h
    · exact h
    · exact (ValuationSubring.mem_or_inv_mem 𝒪 y₀).resolve_left h
  have hy_prim : IntermediateField.adjoin K₀ ({y} : Set F) = ⊤ := by
    dsimp only [y]
    split_ifs with h
    · exact hy₀
    · rw [_root_.eq_top_iff, ← hy₀, IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      have h1 : y₀⁻¹ ∈ IntermediateField.adjoin K₀ ({y₀⁻¹} : Set F) :=
        IntermediateField.subset_adjoin K₀ _ rfl
      have h2 := inv_mem h1
      rwa [inv_inv] at h2
  have htop : IntermediateField.adjoin k (insert y (Set.range u)) = ⊤ := by
    let M : IntermediateField k F := IntermediateField.adjoin k (insert y (Set.range u))
    have hK₀_le : K₀ ≤ M :=
      IntermediateField.adjoin_le_iff.mpr fun a ha =>
        IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem y ha)
    let M' : IntermediateField K₀ F :=
      { M.toSubfield with
        algebraMap_mem' := fun c => hK₀_le c.2 }
    have hle : IntermediateField.adjoin K₀ ({y} : Set F) ≤ M' :=
      IntermediateField.adjoin_le_iff.mpr (by
        rintro _ rfl
        exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
    rw [_root_.eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K₀ ({y} : Set F) := by rw [hy_prim]; trivial
    exact hle hz
  exact ⟨y, hy_mem, htop, hK₀_alg⟩

private lemma exists_separable_poly_of_primitive (k F : Type) [Field k] [Field F] [Algebra k F]
    [CharZero k] (d : ℕ) (u : Fin d → F) (y : F)
    (hK₀_alg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range u)) F) :
    ∃ f₀ : MvPolynomial (Fin (d + 1)) k,
      MvPolynomial.aeval (Fin.cases y u) f₀ = 0 ∧
      MvPolynomial.aeval (Fin.cases y u) (MvPolynomial.pderiv 0 f₀) ≠ 0 := by
  classical
  let K₀ : IntermediateField k F := IntermediateField.adjoin k (Set.range u)
  have : CharZero K₀ :=
    ⟨fun m n hmn => Nat.cast_injective (R := k)
      (RingHom.injective (algebraMap k K₀) (by simpa using hmn))⟩
  let P : Polynomial K₀ := minpoly K₀ y
  have hP_deg : 0 < P.natDegree := minpoly.natDegree_pos (hK₀_alg.isAlgebraic y).isIntegral
  have hP_deriv_ne : P.derivative ≠ 0 := by
    intro h0
    have hdeg0 : P.natDegree = 0 := Polynomial.derivative_eq_zero.mp h0
    omega
  have hP_deriv_eval : Polynomial.aeval y P.derivative ≠ 0 := by
    intro h0
    have hdvd : P ∣ P.derivative := minpoly.dvd K₀ y h0
    have hle : P.natDegree ≤ P.derivative.natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hP_deriv_ne
    have hlt : P.derivative.natDegree < P.natDegree :=
      Polynomial.natDegree_derivative_lt hP_deg.ne'
    omega
  have hrep : ∀ j : ℕ, ∃ a b : MvPolynomial (Fin d) k,
      MvPolynomial.aeval u b ≠ 0 ∧
      ((P.coeff j : K₀) : F) = MvPolynomial.aeval u a / MvPolynomial.aeval u b := by
    intro j
    obtain ⟨a, b, hb0, hdiv⟩ := mem_intermediateField_adjoin_div_subalg (Set.range u) (P.coeff j).2
    have hrange : (MvPolynomial.aeval u : MvPolynomial (Fin d) k →ₐ[k] F).range =
        Algebra.adjoin k (Set.range u) := MvPolynomial.aeval_range u
    have ha_mem : (a : F) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin d) k →ₐ[k] F).range := by
      rw [hrange]; exact a.2
    have hb_mem : (b : F) ∈ (MvPolynomial.aeval u : MvPolynomial (Fin d) k →ₐ[k] F).range := by
      rw [hrange]; exact b.2
    obtain ⟨pa, hpa⟩ := ha_mem
    obtain ⟨pb, hpb⟩ := hb_mem
    exact ⟨pa, pb, hpb.symm ▸ hb0, by rw [hdiv, ← hpa, ← hpb]; rfl⟩
  choose num den hden0 hfrac using hrep
  let Q : MvPolynomial (Fin d) k := ∏ j ∈ P.support, den j
  have hQ0 : MvPolynomial.aeval u Q ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hden0 j
  let c : ℕ → MvPolynomial (Fin d) k := fun j => num j * ∏ i ∈ P.support.erase j, den i
  let f_poly : Polynomial (MvPolynomial (Fin d) k) :=
    ∑ j ∈ P.support, Polynomial.monomial j (c j)
  have hc_eq : ∀ j ∈ P.support,
      MvPolynomial.aeval u (c j) = MvPolynomial.aeval u Q * ((P.coeff j : K₀) : F) := by
    intro j hj
    have hQsplit : MvPolynomial.aeval u Q =
        MvPolynomial.aeval u (den j) * ∏ i ∈ P.support.erase j, MvPolynomial.aeval u (den i) := by
      rw [map_prod, ← Finset.mul_prod_erase P.support (fun i => MvPolynomial.aeval u (den i)) hj]
    have hcF : MvPolynomial.aeval u (c j) =
        MvPolynomial.aeval u (num j) * ∏ i ∈ P.support.erase j, MvPolynomial.aeval u (den i) := by
      simp [c, map_mul, map_prod]
    rw [hcF, hQsplit, hfrac j]
    field_simp [hden0 j]
  have hf_map : f_poly.map (MvPolynomial.aeval u).toRingHom =
      Polynomial.C (MvPolynomial.aeval u Q) * P.map K₀.val.toRingHom := by
    ext j
    simp only [f_poly, Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_C_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hj : j ∈ P.support
    · rw [Finset.sum_eq_single j]
      · simp [hc_eq j hj]
      · intro i _ hij; simp [hij]
      · intro hnot; exact absurd hj hnot
    · rw [Finset.sum_eq_zero (fun i hi => by
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [hij])]
      have h0 : P.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      simp [h0]
  let f₀ : MvPolynomial (Fin (d + 1)) k := (MvPolynomial.finSuccEquiv k d).symm f_poly
  have heval_symm : ∀ q : Polynomial (MvPolynomial (Fin d) k),
      MvPolynomial.aeval (Fin.cases y u) ((MvPolynomial.finSuccEquiv k d).symm q) =
        Polynomial.eval y (q.map (MvPolynomial.aeval u).toRingHom) := by
    intro q
    let e := MvPolynomial.finSuccEquiv k d
    induction q using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, Polynomial.map_add, hp, hq]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        map_mul, map_pow, finSuccEquiv_symm_X]
      have hC : ∀ b : MvPolynomial (Fin d) k,
          MvPolynomial.aeval (Fin.cases y u) (e.symm (Polynomial.C b)) = MvPolynomial.aeval u b := by
        intro b
        induction b using MvPolynomial.induction_on with
        | C c => rw [finSuccEquiv_symm_C_C]; simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          dsimp only [e] at hp ⊢
          rw [map_mul, map_mul, map_mul, map_mul, hp, finSuccEquiv_symm_C_X,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X]
          rfl
      rw [hC a]
      simp
  have hf₀_eval : MvPolynomial.aeval (Fin.cases y u) f₀ = 0 := by
    rw [heval_symm, hf_map, Polynomial.eval_mul, Polynomial.eval_C]
    have hP0 : Polynomial.eval y (P.map K₀.val.toRingHom) = 0 := by
      rw [Polynomial.eval_map]
      exact minpoly.aeval K₀ y
    rw [hP0, mul_zero]
  have hf₀_deriv : MvPolynomial.aeval (Fin.cases y u) (MvPolynomial.pderiv 0 f₀) ≠ 0 := by
    rw [finSuccEquiv_symm_derivative, heval_symm, ← Polynomial.derivative_map, hf_map,
      Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.derivative_map]
    have hPd : Polynomial.eval y (P.derivative.map K₀.val.toRingHom) =
        Polynomial.aeval y P.derivative := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    rw [hPd]
    exact mul_ne_zero hQ0 hP_deriv_eval
  exact ⟨f₀, hf₀_eval, hf₀_deriv⟩

private lemma exists_initial_data (k F : Type) [Field k] [Field F] [Algebra k F]
    [Algebra.EssFiniteType k F] [CharZero k]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F]
    [IsDiscreteValuationRing 𝒪]
    (htr2 : (2 : Cardinal) ≤ Algebra.trdeg k F) :
    ∃ (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (_ : Irreducible π)
      (u : Fin d → F) (_ : u (zeroFin hd2) = (π : F)) (_ : ∀ i, u i ∈ 𝒪)
      (y : F) (_ : y ∈ 𝒪) (_ : Algebra.trdeg k F = (d : Cardinal))
      (_ : IntermediateField.adjoin k (insert y (Set.range u)) = ⊤)
      (f₀ : MvPolynomial (Fin (d + 1)) k),
        MvPolynomial.aeval (Fin.cases y u) f₀ = 0 ∧
        MvPolynomial.aeval (Fin.cases y u) (MvPolynomial.pderiv 0 f₀) ≠ 0 := by
  obtain ⟨d, hd2, π, hπ, u, hu0, hu_mem, hu_basis, hd_trdeg⟩ :=
    exists_transcendenceBasis_in_O k F 𝒪 htr2
  obtain ⟨y, hy_mem, htop, hK₀_alg⟩ :=
    exists_primitive_in_O k F 𝒪 d u hu_basis
  obtain ⟨f₀, hf₀_eval, hf₀_deriv⟩ :=
    exists_separable_poly_of_primitive k F d u y hK₀_alg
  exact ⟨d, hd2, π, hπ, u, hu0, hu_mem, y, hy_mem, hd_trdeg, htop, f₀, hf₀_eval, hf₀_deriv⟩

/- ### Part 4: Ambient localization `W = Localization.Away (X 1)` and derivation `D` -/

private abbrev RPoly (k : Type) [CommSemiring k] (d : ℕ) := MvPolynomial (Fin (d + 1)) k

private noncomputable def t0 (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) : RPoly k d :=
  MvPolynomial.X (zeroFin hd2).succ

private abbrev WLoc (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) :=
  Localization.Away (t0 k d hd2)

private lemma t0_ne_zero (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) : t0 k d hd2 ≠ 0 := by
  rw [t0]
  exact MvPolynomial.X_ne_zero _

private lemma powers_t0_le_nzd (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) :
    Submonoid.powers (t0 k d hd2) ≤ nonZeroDivisors (RPoly k d) := by
  rintro x ⟨n, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n (t0_ne_zero k d hd2))

private lemma pderiv0_t0 (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) :
    MvPolynomial.pderiv (0 : Fin (d + 1)) (t0 k d hd2) = 0 := by
  rw [t0]
  exact MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero _)

private lemma pderiv0_mem_powers_t0 {k : Type} [Field k] {d : ℕ} {hd2 : 2 ≤ d}
    (s : Submonoid.powers (t0 k d hd2)) :
    MvPolynomial.pderiv (0 : Fin (d + 1)) (s : RPoly k d) = 0 := by
  obtain ⟨n, hn⟩ := s.2
  rw [← hn, Derivation.leibniz_pow, pderiv0_t0, smul_zero, smul_zero]

private noncomputable def eval0 (k F : Type) [Field k] [Field F] [Algebra k F]
    (d : ℕ) (u : Fin d → F) (y : F) : RPoly k d →ₐ[k] F :=
  MvPolynomial.aeval (Fin.cases y u)

private lemma eval0_t0 (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F) :
    eval0 k F d u y (t0 k d hd2) = (π : F) := by
  simp only [eval0, t0, MvPolynomial.aeval_X, Fin.cases_succ]
  exact hu0

private noncomputable def ΦMap (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F) : WLoc k d hd2 →ₐ[k] F :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (t0 k d hd2)) (f := eval0 k F d u y)
    (fun s => by
      obtain ⟨n, hn⟩ := s.2
      rw [← hn, map_pow, eval0_t0 k F 𝒪 d hd2 π u hu0 y]
      have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
      exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hπ0))

private noncomputable def DLoc (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) :
    WLoc k d hd2 → WLoc k d hd2 :=
  fun x => Localization.liftOn x
    (fun a s => Localization.mk (MvPolynomial.pderiv (0 : Fin (d + 1)) a) s)
    (fun {a a' b b'} h => by
      rw [Localization.r_iff_exists] at h
      obtain ⟨c, hc⟩ := h
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨c, ?_⟩
      have hderiv := congrArg (MvPolynomial.pderiv (0 : Fin (d + 1))) hc
      simp only [Derivation.leibniz, pderiv0_mem_powers_t0, smul_eq_mul, mul_zero, add_zero] at hderiv
      exact hderiv)

private lemma DLoc_mk (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) (a : RPoly k d)
    (s : Submonoid.powers (t0 k d hd2)) :
    DLoc k d hd2 (Localization.mk a s) =
      Localization.mk (MvPolynomial.pderiv (0 : Fin (d + 1)) a) s := rfl

private lemma DLoc_algebraMap (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) (a : RPoly k d) :
    DLoc k d hd2 (algebraMap (RPoly k d) (WLoc k d hd2) a) =
      algebraMap (RPoly k d) (WLoc k d hd2) (MvPolynomial.pderiv (0 : Fin (d + 1)) a) := by
  rw [← Localization.mk_one_eq_algebraMap, DLoc_mk, Localization.mk_one_eq_algebraMap]

private lemma DLoc_add (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) (x y : WLoc k d hd2) :
    DLoc k d hd2 (x + y) = DLoc k d hd2 x + DLoc k d hd2 y := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, s⟩
      rcases q with ⟨b, r⟩
      rw [Localization.add_mk, DLoc_mk, DLoc_mk, DLoc_mk, Localization.add_mk]
      congr 1
      rw [map_add, Derivation.leibniz, Derivation.leibniz,
        pderiv0_mem_powers_t0, pderiv0_mem_powers_t0, smul_zero, smul_zero, add_zero, add_zero,
        smul_eq_mul, smul_eq_mul]

private lemma DLoc_mul (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) (x y : WLoc k d hd2) :
    DLoc k d hd2 (x * y) = x * DLoc k d hd2 y + y * DLoc k d hd2 x := by
  induction x using Localization.induction_on with
  | H p =>
    induction y using Localization.induction_on with
    | H q =>
      rcases p with ⟨a, s⟩
      rcases q with ⟨b, r⟩
      rw [Localization.mk_mul, DLoc_mk, DLoc_mk, DLoc_mk, Localization.mk_mul,
        Localization.mk_mul, Localization.add_mk]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, Derivation.leibniz, smul_eq_mul]
      ring

private lemma DLoc_C (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) (c : k) :
    DLoc k d hd2 (algebraMap k (WLoc k d hd2) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply k (RPoly k d) (WLoc k d hd2), DLoc_algebraMap,
    MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_C, map_zero]

private noncomputable def tW (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) : WLoc k d hd2 :=
  algebraMap (RPoly k d) (WLoc k d hd2) (t0 k d hd2)

private noncomputable def tWInv (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) : WLoc k d hd2 :=
  Localization.mk 1 ⟨t0 k d hd2, 1, pow_one _⟩

private lemma tW_mul_tWInv (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) :
    tW k d hd2 * tWInv k d hd2 = 1 := by
  rw [tW, tWInv, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
  exact Localization.mk_self (⟨t0 k d hd2, 1, pow_one _⟩ : Submonoid.powers (t0 k d hd2))

private lemma DLoc_tW (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) :
    DLoc k d hd2 (tW k d hd2) = 0 := by
  rw [tW, DLoc_algebraMap, pderiv0_t0, map_zero]

private lemma DLoc_tWInv (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) :
    DLoc k d hd2 (tWInv k d hd2) = 0 := by
  rw [tWInv, DLoc_mk, Derivation.map_one_eq_zero]
  exact Localization.mk_zero _

private lemma DLoc_mul_tWInv (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) (x : WLoc k d hd2) :
    DLoc k d hd2 (x * tWInv k d hd2) = DLoc k d hd2 x * tWInv k d hd2 := by
  rw [DLoc_mul, DLoc_tWInv, mul_zero, zero_add, mul_comm]

private lemma DLoc_tW_pow_mul (k : Type) [Field k] (d : ℕ) (hd2 : 2 ≤ d) (n : ℕ)
    (x : WLoc k d hd2) :
    DLoc k d hd2 (tW k d hd2 ^ n * x) = tW k d hd2 ^ n * DLoc k d hd2 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, DLoc_mul, DLoc_tW, mul_zero, add_zero, ih]
    ring

private lemma ΦMap_tW (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F) :
    ΦMap k F 𝒪 d hd2 π hπ u hu0 y (tW k d hd2) = (π : F) := by
  rw [tW, ΦMap, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  exact eval0_t0 k F 𝒪 d hd2 π u hu0 y

private lemma ΦMap_tWInv (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F) :
    ΦMap k F 𝒪 d hd2 π hπ u hu0 y (tWInv k d hd2) = (π : F)⁻¹ := by
  have h1 := congrArg (ΦMap k F 𝒪 d hd2 π hπ u hu0 y) (tW_mul_tWInv k d hd2)
  rw [map_mul, map_one, ΦMap_tW] at h1
  have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  exact eq_inv_of_mul_eq_one_right h1

/- ### Part 5: Blowup state, initial state, iterative blowup step, and regularity -/

private structure BlowupState (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F) where
  r : ℕ
  S : Subalgebra k (WLoc k d hd2)
  hS0 : (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range ≤ S
  hft : Algebra.FiniteType k S
  hmem : ∀ x : S, ΦMap k F 𝒪 d hd2 π hπ u hu0 y x ∈ 𝒪
  hD : ∀ x : S, tW k d hd2 ^ r * DLoc k d hd2 x ∈ S
  z : Fin d → S
  hp : Ideal.comap
      (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp S.val).toRingHom.codRestrict 𝒪.toSubring hmem)
      (maximalIdeal 𝒪) =
      Ideal.span (insert (⟨tW k d hd2, hS0 ⟨t0 k d hd2, rfl⟩⟩ : S) (Set.range z))
  f : S
  hf0 : ΦMap k F 𝒪 d hd2 π hπ u hu0 y f = 0
  e : ℕ
  u_unit : 𝒪ˣ
  hDf : (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (tW k d hd2 ^ r * DLoc k d hd2 f), hmem ⟨_, hD f⟩⟩ : 𝒪) =
      (u_unit : 𝒪) * π ^ e

private lemma ΦMap_algebraMap (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F) (p : RPoly k d) :
    ΦMap k F 𝒪 d hd2 π hπ u hu0 y (algebraMap (RPoly k d) (WLoc k d hd2) p) =
      MvPolynomial.aeval (Fin.cases y u) p := by
  rw [ΦMap, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

private lemma initial_center_span (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (hAlg : Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪))
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (hu_mem : ∀ i, u i ∈ 𝒪)
    (y : F) (hy_mem : y ∈ 𝒪)
    (hmem : ∀ x : (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range,
      ΦMap k F 𝒪 d hd2 π hπ u hu0 y x ∈ 𝒪) :
    ∃ z : Fin d → (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range,
      Ideal.comap
        (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp
          (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range.val).toRingHom.codRestrict
            𝒪.toSubring hmem)
        (maximalIdeal 𝒪) =
        Ideal.span (insert
          (⟨tW k d hd2, ⟨t0 k d hd2, rfl⟩⟩ :
            (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range)
          (Set.range z)) := by
  classical
  let ι : RPoly k d →ₐ[k] WLoc k d hd2 := IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)
  let S₀ : Subalgebra k (WLoc k d hd2) := ι.range
  have hι_inj : Function.Injective ι :=
    IsLocalization.injective (WLoc k d hd2) (powers_t0_le_nzd k d hd2)
  let eS₀ : RPoly k d ≃ₐ[k] S₀ := AlgEquiv.ofInjective ι hι_inj
  let idx1 : Fin (d + 1) := (zeroFin hd2).succ
  let sw : Fin (d + 1) ≃ Fin (d + 1) := Equiv.swap 0 idx1
  let eSwap : RPoly k d ≃ₐ[k] Polynomial (MvPolynomial (Fin d) k) :=
    (MvPolynomial.renameEquiv k sw).trans (MvPolynomial.finSuccEquiv k d)
  let resVal : Fin (d + 1) → IsLocalRing.ResidueField 𝒪 := fun i =>
    IsLocalRing.residue 𝒪 ⟨Fin.cases y u i, by
      cases i using Fin.cases with
      | zero => exact hy_mem
      | succ j => exact hu_mem j⟩
  have hres_idx1 : resVal idx1 = 0 := by
    change IsLocalRing.residue 𝒪 ⟨u (zeroFin hd2), _⟩ = 0
    have heq : (⟨u (zeroFin hd2), hu_mem (zeroFin hd2)⟩ : 𝒪) = π := Subtype.ext hu0
    rw [heq]
    exact (IsLocalRing.residue_eq_zero_iff π).mpr (by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl)
  let otherVal : Fin d → IsLocalRing.ResidueField 𝒪 := fun i => resVal (sw i.succ)
  obtain ⟨g, hg⟩ := ker_mvPolynomial_eval_span_card hAlg d otherVal
  let z : Fin d → S₀ := fun i => eS₀ (eSwap.symm (Polynomial.C (g i)))
  have heSwap_t0 : eSwap (t0 k d hd2) = Polynomial.X := by
    change MvPolynomial.finSuccEquiv k d (MvPolynomial.rename sw (MvPolynomial.X idx1)) = Polynomial.X
    rw [MvPolynomial.rename_X]
    have hsw : sw idx1 = 0 := Equiv.swap_apply_right 0 idx1
    rw [hsw, MvPolynomial.finSuccEquiv_X_zero]
  have hψ_eval : ∀ q : Polynomial (MvPolynomial (Fin d) k),
      MvPolynomial.aeval resVal (eSwap.symm q) = MvPolynomial.aeval otherVal (q.eval 0) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, Polynomial.eval_add, ha, hb]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hX : eSwap.symm Polynomial.X = t0 k d hd2 := by
        apply eSwap.injective; rw [AlgEquiv.apply_symm_apply, heSwap_t0]
      have hC : ∀ b : MvPolynomial (Fin d) k,
          MvPolynomial.aeval resVal (eSwap.symm (Polynomial.C b)) = MvPolynomial.aeval otherVal b := by
        intro b
        induction b using MvPolynomial.induction_on with
        | C c =>
          have h1 : eSwap.symm (Polynomial.C (MvPolynomial.C c)) = MvPolynomial.C c := by
            apply eSwap.injective
            rw [AlgEquiv.apply_symm_apply]
            exact (eSwap.commutes c).symm
          rw [h1]; simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          have hXi : eSwap.symm (Polynomial.C (MvPolynomial.X i)) = MvPolynomial.X (sw i.succ) := by
            apply eSwap.injective
            rw [AlgEquiv.apply_symm_apply]
            dsimp only [eSwap, sw]
            simp only [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
              Equiv.swap_apply_self, MvPolynomial.finSuccEquiv_X_succ]
          rw [map_mul, map_mul, map_mul, map_mul, hp, hXi, MvPolynomial.aeval_X,
            MvPolynomial.aeval_X]
      rw [hX, hC a]
      cases m with
      | zero => simp
      | succ m =>
        have ht0_res : MvPolynomial.aeval resVal (t0 k d hd2) = 0 := by
          rw [t0, MvPolynomial.aeval_X]; exact hres_idx1
        simp [ht0_res, zero_pow (Nat.succ_ne_zero m)]
  have hres_eS₀ : ∀ p : RPoly k d,
      IsLocalRing.residue 𝒪 ⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (eS₀ p), hmem (eS₀ p)⟩ =
        MvPolynomial.aeval resVal p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (eS₀ (MvPolynomial.C c)),
          hmem (eS₀ (MvPolynomial.C c))⟩ : 𝒪) = algebraMap k 𝒪 c := Subtype.ext (by
        change ΦMap k F 𝒪 d hd2 π hπ u hu0 y (algebraMap (RPoly k d) (WLoc k d hd2) (MvPolynomial.C c)) =
          (algebraMap k 𝒪 c : F)
        rw [ΦMap_algebraMap, MvPolynomial.aeval_C]
        exact IsScalarTower.algebraMap_apply k 𝒪 F c)
      rw [h1, MvPolynomial.aeval_C]
      rfl
    | add a b ha hb =>
      have hadd : (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (eS₀ (a + b)), hmem (eS₀ (a + b))⟩ : 𝒪) =
          ⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (eS₀ a), hmem (eS₀ a)⟩ +
          ⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (eS₀ b), hmem (eS₀ b)⟩ := Subtype.ext (by
        change ΦMap k F 𝒪 d hd2 π hπ u hu0 y (ι (a + b)) =
          ΦMap k F 𝒪 d hd2 π hπ u hu0 y (ι a) + ΦMap k F 𝒪 d hd2 π hπ u hu0 y (ι b)
        rw [map_add, map_add])
      rw [hadd, map_add, ha, hb, map_add]
    | mul_X a i ha =>
      have hmul : (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (eS₀ (a * MvPolynomial.X i)),
          hmem (eS₀ (a * MvPolynomial.X i))⟩ : 𝒪) =
          ⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (eS₀ a), hmem (eS₀ a)⟩ *
          ⟨Fin.cases y u i, by cases i using Fin.cases with | zero => exact hy_mem | succ j => exact hu_mem j⟩ :=
        Subtype.ext (by
          change ΦMap k F 𝒪 d hd2 π hπ u hu0 y (algebraMap (RPoly k d) (WLoc k d hd2) (a * MvPolynomial.X i)) =
            ΦMap k F 𝒪 d hd2 π hπ u hu0 y (algebraMap (RPoly k d) (WLoc k d hd2) a) * Fin.cases y u i
          rw [ΦMap_algebraMap, ΦMap_algebraMap, map_mul, MvPolynomial.aeval_X])
      rw [hmul, map_mul, ha, map_mul, MvPolynomial.aeval_X]
  refine ⟨z, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨p, rfl⟩ := eS₀.surjective x
    have h0 : MvPolynomial.aeval resVal p = 0 := by
      rw [← hres_eS₀ p]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hx
    set q : Polynomial (MvPolynomial (Fin d) k) := eSwap p
    have hq0 : MvPolynomial.aeval otherVal (q.eval 0) = 0 := by
      rw [← hψ_eval q, AlgEquiv.symm_apply_apply]
      exact h0
    have hqeval_mem : q.eval 0 ∈ Ideal.span (Set.range g) := hg ▸ hq0
    have hsplit : q = Polynomial.C (q.eval 0) + Polynomial.X * q.divX := by
      have h0c : q.coeff 0 = q.eval 0 := Polynomial.coeff_zero_eq_eval_zero q
      rw [← h0c, add_comm, Polynomial.X_mul_divX_add]
    have hp_eq : eS₀ p = eS₀ (eSwap.symm (Polynomial.C (q.eval 0))) +
        (⟨tW k d hd2, ⟨t0 k d hd2, rfl⟩⟩ : S₀) * eS₀ (eSwap.symm q.divX) := by
      have h1 : p = eSwap.symm (Polynomial.C (q.eval 0)) + t0 k d hd2 * eSwap.symm q.divX := by
        have hX : eSwap.symm Polynomial.X = t0 k d hd2 := by
          apply eSwap.injective; rw [AlgEquiv.apply_symm_apply, heSwap_t0]
        calc p = eSwap.symm q := (eSwap.symm_apply_apply p).symm
          _ = eSwap.symm (Polynomial.C (q.eval 0) + Polynomial.X * q.divX) := by rw [← hsplit]
          _ = eSwap.symm (Polynomial.C (q.eval 0)) + eSwap.symm Polynomial.X * eSwap.symm q.divX := by
            rw [map_add, map_mul]
          _ = _ := by rw [hX]
      rw [h1, map_add, map_mul]
      rfl
    rw [hp_eq]
    refine Ideal.add_mem _ ?_ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
    have hmap_mem : eS₀ (eSwap.symm (Polynomial.C (q.eval 0))) ∈
        (Ideal.span (Set.range g)).map
          ((eS₀.toRingHom.comp eSwap.symm.toRingHom).comp Polynomial.C) :=
      Ideal.mem_map_of_mem _ hqeval_mem
    rw [Ideal.map_span] at hmap_mem
    refine Ideal.span_mono ?_ hmap_mem
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
  · rw [Ideal.span_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · change (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (tW k d hd2), _⟩ : 𝒪) ∈ maximalIdeal 𝒪
      rw [← IsLocalRing.residue_eq_zero_iff]
      have heq : (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (tW k d hd2), hmem ⟨tW k d hd2, ⟨t0 k d hd2, rfl⟩⟩⟩ : 𝒪) = π :=
        Subtype.ext (ΦMap_tW k F 𝒪 d hd2 π hπ u hu0 y)
      rw [heq]
      exact (IsLocalRing.residue_eq_zero_iff π).mpr (by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl)
    · change (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (z i), _⟩ : 𝒪) ∈ maximalIdeal 𝒪
      rw [← IsLocalRing.residue_eq_zero_iff]
      dsimp only [z]
      rw [hres_eS₀, hψ_eval, Polynomial.eval_C]
      have hgi : g i ∈ RingHom.ker (MvPolynomial.aeval otherVal).toRingHom :=
        hg.symm ▸ Ideal.subset_span ⟨i, rfl⟩
      exact hgi

private lemma build_initial_state (k F : Type) [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (hAlg : Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪))
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (hu_mem : ∀ i, u i ∈ 𝒪)
    (y : F) (hy_mem : y ∈ 𝒪)
    (f₀ : RPoly k d)
    (hf₀ : MvPolynomial.aeval (Fin.cases y u) f₀ = 0)
    (hf₀d : MvPolynomial.aeval (Fin.cases y u) (MvPolynomial.pderiv 0 f₀) ≠ 0) :
    Nonempty (BlowupState k F 𝒪 d hd2 π hπ u hu0 y) := by
  classical
  let ι : RPoly k d →ₐ[k] WLoc k d hd2 := IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)
  let S₀ : Subalgebra k (WLoc k d hd2) := ι.range
  have hι_inj : Function.Injective ι :=
    IsLocalization.injective (WLoc k d hd2) (powers_t0_le_nzd k d hd2)
  let eS₀ : RPoly k d ≃ₐ[k] S₀ := AlgEquiv.ofInjective ι hι_inj
  have hmem : ∀ x : S₀, ΦMap k F 𝒪 d hd2 π hπ u hu0 y x ∈ 𝒪 := by
    rintro ⟨_, p, rfl⟩
    change ΦMap k F 𝒪 d hd2 π hπ u hu0 y (algebraMap (RPoly k d) (WLoc k d hd2) p) ∈ 𝒪
    rw [ΦMap_algebraMap]
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply k 𝒪 F c]
      exact (algebraMap k 𝒪 c).2
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul, MvPolynomial.aeval_X]
      refine mul_mem ha ?_
      cases i using Fin.cases with
      | zero => exact hy_mem
      | succ j => exact hu_mem j
  have hft : Algebra.FiniteType k S₀ := Algebra.FiniteType.of_surjective eS₀.toAlgHom eS₀.surjective
  have hD : ∀ x : S₀, tW k d hd2 ^ 0 * DLoc k d hd2 x ∈ S₀ := by
    rintro ⟨_, p, rfl⟩
    rw [pow_zero, one_mul]
    change DLoc k d hd2 (algebraMap (RPoly k d) (WLoc k d hd2) p) ∈ S₀
    rw [DLoc_algebraMap]
    exact ⟨MvPolynomial.pderiv 0 p, rfl⟩
  obtain ⟨z, hp⟩ := initial_center_span k F 𝒪 hAlg d hd2 π hπ u hu0 hu_mem y hy_mem hmem
  let f : S₀ := eS₀ f₀
  have hf_val : ΦMap k F 𝒪 d hd2 π hπ u hu0 y f = 0 := by
    change ΦMap k F 𝒪 d hd2 π hπ u hu0 y (algebraMap (RPoly k d) (WLoc k d hd2) f₀) = 0
    rw [ΦMap_algebraMap, hf₀]
  have hDf_ne : (⟨ΦMap k F 𝒪 d hd2 π hπ u hu0 y (tW k d hd2 ^ 0 * DLoc k d hd2 f),
      hmem ⟨_, hD f⟩⟩ : 𝒪) ≠ 0 := by
    intro h0
    apply hf₀d
    have h1 := congrArg Subtype.val h0
    simp only [pow_zero, one_mul, ZeroMemClass.coe_zero] at h1
    change ΦMap k F 𝒪 d hd2 π hπ u hu0 y (DLoc k d hd2 (algebraMap (RPoly k d) (WLoc k d hd2) f₀)) = 0 at h1
    rw [DLoc_algebraMap, ΦMap_algebraMap] at h1
    exact h1
  obtain ⟨e, u_unit, hu_eq⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hDf_ne hπ
  exact ⟨{
    r := 0
    S := S₀
    hS0 := le_rfl
    hft := hft
    hmem := hmem
    hD := hD
    z := z
    hp := hp
    f := f
    hf0 := hf_val
    e := e
    u_unit := u_unit
    hDf := hu_eq
  }⟩

private noncomputable def subalgResidue {k F W : Type} [Field k] [Field F] [Algebra k F]
    [CommRing W] [Algebra k W]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F]
    (Φ : W →ₐ[k] F) (S : Subalgebra k W) (hmem : ∀ x : S, Φ x.1 ∈ 𝒪) :
    S →ₐ[k] IsLocalRing.ResidueField 𝒪 where
  toFun a := IsLocalRing.residue 𝒪 ⟨Φ a.1, hmem a⟩
  map_one' := by
    have h1 : (⟨Φ (1 : S).1, hmem 1⟩ : 𝒪) = 1 := Subtype.ext (map_one Φ)
    rw [h1, map_one]
  map_mul' a b := by
    have hm : (⟨Φ (a * b : S).1, hmem (a * b)⟩ : 𝒪) =
        ⟨Φ a.1, hmem a⟩ * ⟨Φ b.1, hmem b⟩ := Subtype.ext (map_mul Φ a.1 b.1)
    rw [hm, map_mul]
  map_zero' := by
    have h0 : (⟨Φ (0 : S).1, hmem 0⟩ : 𝒪) = 0 := Subtype.ext (map_zero Φ)
    rw [h0, map_zero]
  map_add' a b := by
    have ha : (⟨Φ (a + b : S).1, hmem (a + b)⟩ : 𝒪) =
        ⟨Φ a.1, hmem a⟩ + ⟨Φ b.1, hmem b⟩ := Subtype.ext (map_add Φ a.1 b.1)
    rw [ha, map_add]
  commutes' c := by
    have h1 : (⟨Φ (algebraMap k S c).1, hmem (algebraMap k S c)⟩ : 𝒪) = algebraMap k 𝒪 c :=
      Subtype.ext (by
        change Φ (algebraMap k W c) = (algebraMap k 𝒪 c : F)
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k 𝒪 F c]; rfl)
    change IsLocalRing.residue 𝒪 ⟨Φ (algebraMap k S c).1, hmem (algebraMap k S c)⟩ =
      algebraMap k (IsLocalRing.ResidueField 𝒪) c
    rw [h1]
    rfl

private lemma subalgResidue_ker {k F W : Type} [Field k] [Field F] [Algebra k F]
    [CommRing W] [Algebra k W]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F]
    (Φ : W →ₐ[k] F) (S : Subalgebra k W) (hmem : ∀ x : S, Φ x.1 ∈ 𝒪) :
    RingHom.ker (subalgResidue 𝒪 Φ S hmem).toRingHom =
      Ideal.comap ((Φ.comp S.val).toRingHom.codRestrict 𝒪.toSubring hmem) (maximalIdeal 𝒪) := by
  ext a
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Ideal.mem_comap]
  exact IsLocalRing.residue_eq_zero_iff _

private noncomputable def blowupSubalg {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (st : BlowupState k F 𝒪 d hd2 π hπ u hu0 y) : Subalgebra k (WLoc k d hd2) :=
  Algebra.adjoin k
    ((st.S : Set (WLoc k d hd2)) ∪ Set.range fun i : Fin d => (st.z i : WLoc k d hd2) * tWInv k d hd2)

private lemma blowupSubalg_eq {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (st : BlowupState k F 𝒪 d hd2 π hπ u hu0 y) :
    blowupSubalg 𝒪 d hd2 π hπ u hu0 y st =
      Algebra.adjoin k ((st.S : Set (WLoc k d hd2)) ∪
        Set.range fun i : Fin d => (st.z i : WLoc k d hd2) * tWInv k d hd2) := rfl

private lemma surj_aeval_of_adjoin {k W L Q : Type} [Field k] [CommRing W] [Algebra k W]
    [CommRing L] [CommRing Q] [Algebra L Q]
    {d : ℕ} (S S' : Subalgebra k W) (z' : Fin d → W)
    (hS'_eq : S' = Algebra.adjoin k ((S : Set W) ∪ Set.range z'))
    (hS_le : S ≤ S') (hz'_mem : ∀ i, z' i ∈ S')
    (qS : S →+* L) (qS' : S' →+* Q) (hqS'_surj : Function.Surjective qS')
    (hcomm : ∀ a : S, algebraMap L Q (qS a) = qS' (Subalgebra.inclusion hS_le a)) :
    Function.Surjective (MvPolynomial.aeval (R := L) fun i => qS' ⟨z' i, hz'_mem i⟩) := by
  intro q
  obtain ⟨⟨x, hx⟩, rfl⟩ := hqS'_surj q
  rw [hS'_eq] at hx
  let πMap : MvPolynomial (Fin d) L →ₐ[L] Q :=
    MvPolynomial.aeval fun i => qS' ⟨z' i, hz'_mem i⟩
  have hmap : ∀ a : W, ∀ ha : a ∈ Algebra.adjoin k ((S : Set W) ∪ Set.range z'),
      ∃ P : MvPolynomial (Fin d) L, πMap P = qS' ⟨a, hS'_eq.symm ▸ ha⟩ := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro b (hb | ⟨i, rfl⟩)
      · refine ⟨MvPolynomial.C (qS ⟨b, hb⟩), ?_⟩
        rw [MvPolynomial.aeval_C]
        exact hcomm ⟨b, hb⟩
      · refine ⟨MvPolynomial.X i, ?_⟩
        exact MvPolynomial.aeval_X _ i
    · intro c
      refine ⟨MvPolynomial.C (qS (algebraMap k S c)), ?_⟩
      rw [MvPolynomial.aeval_C]
      exact hcomm (algebraMap k S c)
    · rintro b₁ b₂ _ _ ⟨Pa, hPa⟩ ⟨Pb, hPb⟩
      refine ⟨Pa + Pb, ?_⟩
      rw [map_add, hPa, hPb, ← qS'.map_add]
      rfl
    · rintro b₁ b₂ _ _ ⟨Pa, hPa⟩ ⟨Pb, hPb⟩
      refine ⟨Pa * Pb, ?_⟩
      rw [map_mul, hPa, hPb, ← qS'.map_mul]
      rfl
  exact hmap x hx

private lemma ideal_span_insert_of_surj_mvPoly {L κ R' : Type} [Field L] [Field κ] [CommRing R']
    [Algebra L κ] (hAlgL : Algebra.IsAlgebraic L κ)
    {d : ℕ} (t' : R') (res' : R' →+* κ) (ht' : res' t' = 0)
    [Algebra L (R' ⧸ Ideal.span ({t'} : Set R'))]
    (πMap : MvPolynomial (Fin d) L →ₐ[L] (R' ⧸ Ideal.span ({t'} : Set R')))
    (hπMap_surj : Function.Surjective πMap)
    (resQ : (R' ⧸ Ideal.span ({t'} : Set R')) →ₐ[L] κ)
    (hresQ : ∀ x : R', resQ (Ideal.Quotient.mk (Ideal.span ({t'} : Set R')) x) = res' x) :
    ∃ w : Fin d → R', RingHom.ker res' = Ideal.span (insert t' (Set.range w)) := by
  classical
  let v' : Fin d → κ := fun i => resQ (πMap (MvPolynomial.X i))
  have hcomp_ev : resQ.comp πMap = MvPolynomial.aeval v' := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [v']
  obtain ⟨g, hg⟩ := ker_mvPolynomial_eval_span_card hAlgL d v'
  have hlift_g : ∀ i : Fin d, ∃ w : R',
      Ideal.Quotient.mk (Ideal.span ({t'} : Set R')) w = πMap (g i) :=
    fun i => Ideal.Quotient.mk_surjective (πMap (g i))
  choose w hw using hlift_g
  refine ⟨w, le_antisymm ?_ ?_⟩
  · intro x hx
    have hres0 : res' x = 0 := hx
    obtain ⟨P, hP⟩ := hπMap_surj (Ideal.Quotient.mk (Ideal.span ({t'} : Set R')) x)
    have hPker : P ∈ RingHom.ker (MvPolynomial.aeval v').toRingHom := by
      change MvPolynomial.aeval v' P = 0
      rw [← hcomp_ev, AlgHom.comp_apply, hP, hresQ x]
      exact hres0
    rw [hg] at hPker
    have hPmap : πMap P ∈ (Ideal.span (Set.range g)).map πMap.toRingHom :=
      Ideal.mem_map_of_mem _ hPker
    rw [hP, Ideal.map_span] at hPmap
    have hsub : (Ideal.span (πMap '' Set.range g)) ≤
        (Ideal.span (Set.range w)).map (Ideal.Quotient.mk (Ideal.span ({t'} : Set R'))) := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨w i, ⟨i, rfl⟩, hw i⟩
    have hmem_q := hsub hPmap
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hmem_q
    obtain ⟨y', hy'w, hy'eq⟩ := hmem_q
    have hdiff : x - y' ∈ Ideal.span ({t'} : Set R') := Ideal.Quotient.eq.mp hy'eq.symm
    have h1 : x = (x - y') + y' := (sub_add_cancel x y').symm
    rw [h1]
    exact Ideal.add_mem _
      (Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) hdiff)
      (Ideal.span_mono (Set.subset_insert _ _) hy'w)
  · rw [Ideal.span_le]
    rintro x (rfl | ⟨i, rfl⟩)
    · exact ht'
    · change res' (w i) = 0
      rw [← hresQ (w i), hw i]
      have hgi : g i ∈ RingHom.ker (MvPolynomial.aeval v').toRingHom :=
        hg.symm ▸ Ideal.subset_span ⟨i, rfl⟩
      change MvPolynomial.aeval v' (g i) = 0 at hgi
      rw [← hcomp_ev] at hgi
      exact hgi

private lemma blowup_center_span_of_field {k W L κ : Type} [Field k] [CommRing W] [Algebra k W]
    [Field L] [Field κ] [Algebra L κ] (hAlgL : Algebra.IsAlgebraic L κ)
    {d : ℕ} (S S' : Subalgebra k W) (z' : Fin d → W)
    (hS'_eq : S' = Algebra.adjoin k ((S : Set W) ∪ Set.range z'))
    (hS_le : S ≤ S') (hz'_mem : ∀ i, z' i ∈ S')
    (tS' : S') (qS : S →+* L) (hqS_surj : Function.Surjective qS)
    (resS' : S' →+* κ) (hresS'_t : resS' tS' = 0)
    (φL : L →+* (S' ⧸ Ideal.span ({tS'} : Set S')))
    (hφL : ∀ a : S, φL (qS a) = Ideal.Quotient.mk (Ideal.span ({tS'} : Set S')) (Subalgebra.inclusion hS_le a))
    (hcompat : ∀ a : S, resS' (Subalgebra.inclusion hS_le a) = algebraMap L κ (qS a)) :
    ∃ w : Fin d → S', RingHom.ker resS' = Ideal.span (insert tS' (Set.range w)) := by
  let Q := S' ⧸ Ideal.span ({tS'} : Set S')
  let : Algebra L Q := φL.toAlgebra
  let πMap : MvPolynomial (Fin d) L →ₐ[L] Q :=
    MvPolynomial.aeval fun i => Ideal.Quotient.mk (Ideal.span ({tS'} : Set S')) ⟨z' i, hz'_mem i⟩
  have hπMap_surj : Function.Surjective πMap :=
    surj_aeval_of_adjoin S S' z' hS'_eq hS_le hz'_mem qS
      (Ideal.Quotient.mk (Ideal.span ({tS'} : Set S'))) Ideal.Quotient.mk_surjective hφL
  let resQ : Q →ₐ[L] κ :=
    { toRingHom := Ideal.Quotient.lift (Ideal.span ({tS'} : Set S')) resS' (fun a ha => by
        rw [Ideal.mem_span_singleton] at ha
        obtain ⟨b, rfl⟩ := ha
        simp [hresS'_t])
      commutes' := fun c => by
        obtain ⟨a, rfl⟩ := hqS_surj c
        change Ideal.Quotient.lift (Ideal.span ({tS'} : Set S')) resS' _ (φL (qS a)) =
          algebraMap L κ (qS a)
        rw [hφL a, Ideal.Quotient.lift_mk]
        exact hcompat a }
  exact ideal_span_insert_of_surj_mvPoly hAlgL tS' resS' hresS'_t πMap hπMap_surj resQ
    (fun x => Ideal.Quotient.lift_mk (Ideal.span ({tS'} : Set S')) resS' _ (a := x))

private lemma blowup_center_span {k F W : Type} [Field k] [Field F] [Algebra k F]
    [CommRing W] [Algebra k W]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (hAlg : Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪))
    (Φ : W →ₐ[k] F) {d : ℕ} (π : 𝒪) (hπ : Irreducible π)
    (t ti : W) (ht_ti : t * ti = 1) (hΦt : Φ t = (π : F))
    (S S' : Subalgebra k W) (htS : t ∈ S) (z : Fin d → S)
    (hS_le : S ≤ S')
    (hS'_eq : S' = Algebra.adjoin k ((S : Set W) ∪ Set.range fun i : Fin d => (z i : W) * ti))
    (hmem : ∀ x : S, Φ x.1 ∈ 𝒪) (hmem' : ∀ x : S', Φ x.1 ∈ 𝒪)
    (hp : Ideal.comap ((Φ.comp S.val).toRingHom.codRestrict 𝒪.toSubring hmem) (maximalIdeal 𝒪) =
      Ideal.span (insert (⟨t, htS⟩ : S) (Set.range z))) :
    ∃ w : Fin d → S',
      Ideal.comap ((Φ.comp S'.val).toRingHom.codRestrict 𝒪.toSubring hmem') (maximalIdeal 𝒪) =
        Ideal.span (insert (⟨t, hS_le htS⟩ : S') (Set.range w)) := by
  classical
  let z' : Fin d → W := fun i => (z i : W) * ti
  have hz'_mem : ∀ i, z' i ∈ S' := fun i => by
    rw [hS'_eq]
    exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  let p_st : Ideal S := Ideal.comap
    ((Φ.comp S.val).toRingHom.codRestrict 𝒪.toSubring hmem) (maximalIdeal 𝒪)
  let tS' : S' := ⟨t, hS_le htS⟩
  let incl : S →ₐ[k] S' := Subalgebra.inclusion hS_le
  have hp_map_le : p_st.map incl.toRingHom ≤ Ideal.span ({tS'} : Set S') := by
    change (Ideal.comap _ _).map _ ≤ _
    rw [hp, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, (rfl | ⟨i, rfl⟩), rfl⟩
    · exact Ideal.subset_span rfl
    · change incl (z i) ∈ Ideal.span ({tS'} : Set S')
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨z' i, hz'_mem i⟩, Subtype.ext ?_⟩
      change (z i : W) = t * ((z i : W) * ti)
      calc (z i : W) = (z i : W) * (t * ti) := by rw [ht_ti, mul_one]
        _ = t * ((z i : W) * ti) := by ring
  let resS := subalgResidue 𝒪 Φ S hmem
  have hker_resS : RingHom.ker resS.toRingHom = p_st := subalgResidue_ker 𝒪 Φ S hmem
  have : p_st.IsPrime := hker_resS ▸ RingHom.ker_isPrime resS.toRingHom
  let L := S ⧸ p_st
  let liftL : L →ₐ[k] IsLocalRing.ResidueField 𝒪 :=
    Ideal.Quotient.liftₐ p_st resS (fun a ha => by rwa [← hker_resS] at ha)
  have hliftL_inj : Function.Injective liftL := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hker_resS ▸ hx)
  have hL_alg : Algebra.IsAlgebraic k L :=
    isAlgebraic_of_injective_algHom liftL hliftL_inj hAlg
  have hL_field : IsField L := isField_of_isAlgebraic_domain hL_alg
  have : p_st.IsMaximal := Ideal.Quotient.maximal_of_isField p_st hL_field
  let : Field L := Ideal.Quotient.field p_st
  let : Algebra L (IsLocalRing.ResidueField 𝒪) := liftL.toRingHom.toAlgebra
  have : IsScalarTower k L (IsLocalRing.ResidueField 𝒪) :=
    IsScalarTower.of_algebraMap_eq fun c => (liftL.commutes c).symm
  have hAlgL : Algebra.IsAlgebraic L (IsLocalRing.ResidueField 𝒪) :=
    ⟨fun x => (hAlg.isAlgebraic x).tower_top L⟩
  let φL : L →+* (S' ⧸ Ideal.span ({tS'} : Set S')) :=
    Ideal.Quotient.lift p_st ((Ideal.Quotient.mk (Ideal.span ({tS'} : Set S'))).comp incl.toRingHom)
      (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hp_map_le (Ideal.mem_map_of_mem _ ha)))
  let resS' := subalgResidue 𝒪 Φ S' hmem'
  have hresS'_t : resS'.toRingHom tS' = 0 := by
    change IsLocalRing.residue 𝒪 ⟨Φ t, _⟩ = 0
    have heq : (⟨Φ t, hmem' tS'⟩ : 𝒪) = π := Subtype.ext hΦt
    rw [heq]
    exact (IsLocalRing.residue_eq_zero_iff π).mpr (by rw [hπ.maximalIdeal_eq]; exact Ideal.subset_span rfl)
  obtain ⟨w, hw⟩ := blowup_center_span_of_field hAlgL S S' z' hS'_eq hS_le hz'_mem tS'
    (Ideal.Quotient.mk p_st) Ideal.Quotient.mk_surjective
    resS'.toRingHom hresS'_t φL
    (fun a => Ideal.Quotient.lift_mk p_st _ _ (a := a))
    (fun _ => rfl)
  refine ⟨w, ?_⟩
  rw [← subalgResidue_ker 𝒪 Φ S' hmem']
  exact hw

private lemma blowup_finiteType {k W : Type} [Field k] [CommRing W] [Algebra k W]
    {d : ℕ} (S : Subalgebra k W) [Algebra.FiniteType k S] (z' : Fin d → W) :
    Algebra.FiniteType k (Algebra.adjoin k ((S : Set W) ∪ Set.range z')) := by
  let S' : Subalgebra k W := Algebra.adjoin k ((S : Set W) ∪ Set.range z')
  have hS_le : S ≤ S' := fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hz'_mem : ∀ i, z' i ∈ S' := fun i => Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  let : Algebra S S' := (Subalgebra.inclusion hS_le).toRingHom.toAlgebra
  have : IsScalarTower k S S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : MvPolynomial (Fin d) S →ₐ[k] S' :=
    (MvPolynomial.aeval (R := S) fun i => (⟨z' i, hz'_mem i⟩ : S')).restrictScalars k
  refine Algebra.FiniteType.of_surjective φ ?_
  rintro ⟨x, hx⟩
  have hmap : ∀ a : W, ∀ ha : a ∈ Algebra.adjoin k ((S : Set W) ∪ Set.range z'),
      ∃ P : MvPolynomial (Fin d) S, φ P = ⟨a, ha⟩ := by
    intro a ha
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · rintro b (hb | ⟨i, rfl⟩)
      · refine ⟨MvPolynomial.C (⟨b, hb⟩ : S), ?_⟩
        change MvPolynomial.aeval (R := S) _ (MvPolynomial.C (⟨b, hb⟩ : S)) = _
        rw [MvPolynomial.aeval_C]
        rfl
      · refine ⟨MvPolynomial.X i, ?_⟩
        change MvPolynomial.aeval _ (MvPolynomial.X i) = _
        rw [MvPolynomial.aeval_X]
    · intro c
      refine ⟨MvPolynomial.C (algebraMap k S c), ?_⟩
      change MvPolynomial.aeval _ (MvPolynomial.C (algebraMap k S c)) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · rintro b₁ b₂ _ _ ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
      refine ⟨P₁ + P₂, ?_⟩
      rw [map_add, hP₁, hP₂]
      rfl
    · rintro b₁ b₂ _ _ ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩
      refine ⟨P₁ * P₂, ?_⟩
      rw [map_mul, hP₁, hP₂]
      rfl
  exact hmap x hx

private lemma blowup_mem {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (st : BlowupState k F 𝒪 d hd2 π hπ u hu0 y) :
    ∀ x : blowupSubalg 𝒪 d hd2 π hπ u hu0 y st,
      ΦMap k F 𝒪 d hd2 π hπ u hu0 y x ∈ 𝒪 := by
  let Φ := ΦMap k F 𝒪 d hd2 π hπ u hu0 y
  let ti := tWInv k d hd2
  let p_st : Ideal st.S := Ideal.comap
    ((Φ.comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem) (maximalIdeal 𝒪)
  rintro ⟨x, hx⟩
  change x ∈ Algebra.adjoin k _ at hx
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro a (ha | ⟨i, rfl⟩)
    · exact st.hmem ⟨a, ha⟩
    · have hzi_p : st.z i ∈ p_st := by
        dsimp only [p_st, Φ]; rw [st.hp]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      have hzi_m : (⟨Φ (st.z i), st.hmem (st.z i)⟩ : 𝒪) ∈ maximalIdeal 𝒪 := hzi_p
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hzi_m
      obtain ⟨w, hw⟩ := hzi_m
      have hwF : Φ (st.z i) = (π : F) * (w : F) := congrArg Subtype.val hw
      have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
      have hval : Φ ((st.z i : WLoc k d hd2) * ti) = (w : F) := by
        dsimp only [Φ, ti]
        rw [map_mul, ΦMap_tWInv, hwF, mul_comm (π : F), mul_assoc, mul_inv_cancel₀ hπ0, mul_one]
      rw [hval]
      exact w.2
  · intro c
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k 𝒪 F c]
    exact (algebraMap k 𝒪 c).2
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]; exact mul_mem ha hb

private lemma blowup_deriv {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (st : BlowupState k F 𝒪 d hd2 π hπ u hu0 y) :
    ∀ x : blowupSubalg 𝒪 d hd2 π hπ u hu0 y st,
      tW k d hd2 ^ (st.r + 1) * DLoc k d hd2 x ∈ blowupSubalg 𝒪 d hd2 π hπ u hu0 y st := by
  let S' := blowupSubalg 𝒪 d hd2 π hπ u hu0 y st
  let t := tW k d hd2
  let ti := tWInv k d hd2
  have hS_le : st.S ≤ S' := fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hS0' : (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range ≤ S' :=
    st.hS0.trans hS_le
  rintro ⟨x, hx⟩
  change x ∈ Algebra.adjoin k _ at hx
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro a (ha | ⟨i, rfl⟩)
    · have h1 : t ^ (st.r + 1) * DLoc k d hd2 a = t * (t ^ st.r * DLoc k d hd2 a) := by
        rw [pow_succ]; ring
      rw [h1]
      exact S'.mul_mem (hS0' ⟨t0 k d hd2, rfl⟩) (hS_le (st.hD ⟨a, ha⟩))
    · have h1 : t ^ (st.r + 1) * DLoc k d hd2 ((st.z i : WLoc k d hd2) * ti) =
          t ^ st.r * DLoc k d hd2 (st.z i) := by
        dsimp only [t, ti]
        rw [DLoc_mul_tWInv, pow_succ]
        calc tW k d hd2 ^ st.r * tW k d hd2 * (DLoc k d hd2 (st.z i) * tWInv k d hd2)
            = (tW k d hd2 ^ st.r * DLoc k d hd2 (st.z i)) * (tW k d hd2 * tWInv k d hd2) := by ring
          _ = tW k d hd2 ^ st.r * DLoc k d hd2 (st.z i) := by rw [tW_mul_tWInv, mul_one]
      rw [h1]
      exact hS_le (st.hD (st.z i))
  · intro c
    rw [DLoc_C, mul_zero]; exact S'.zero_mem
  · intro a b _ _ ha hb
    rw [DLoc_add, mul_add]; exact S'.add_mem ha hb
  · intro a b haS hbS ha hb
    rw [DLoc_mul, mul_add]
    have h1 : t ^ (st.r + 1) * (a * DLoc k d hd2 b) = a * (t ^ (st.r + 1) * DLoc k d hd2 b) := by ring
    have h2 : t ^ (st.r + 1) * (b * DLoc k d hd2 a) = b * (t ^ (st.r + 1) * DLoc k d hd2 a) := by ring
    rw [h1, h2]
    exact S'.add_mem (S'.mul_mem haS hb) (S'.mul_mem hbS ha)

private lemma blowup_step {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (hAlg : Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪))
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (st : BlowupState k F 𝒪 d hd2 π hπ u hu0 y)
    (hsq : ∃ u₀ : st.S,
      u₀ ∉ Ideal.comap
        (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem)
        (maximalIdeal 𝒪) ∧
      u₀ * st.f ∈ (Ideal.comap
        (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem)
        (maximalIdeal 𝒪)) ^ 2) :
    ∃ st' : BlowupState k F 𝒪 d hd2 π hπ u hu0 y, st'.e + 1 = st.e := by
  classical
  let Φ := ΦMap k F 𝒪 d hd2 π hπ u hu0 y
  let t := tW k d hd2
  let ti := tWInv k d hd2
  let p_st : Ideal st.S := Ideal.comap
    ((Φ.comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem) (maximalIdeal 𝒪)
  obtain ⟨u₀, hu₀_not, hu₀_sq⟩ := hsq
  let z' : Fin d → WLoc k d hd2 := fun i => (st.z i : WLoc k d hd2) * ti
  let S' : Subalgebra k (WLoc k d hd2) := blowupSubalg 𝒪 d hd2 π hπ u hu0 y st
  have hS_le : st.S ≤ S' := fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ hx)
  have hS0' : (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range ≤ S' :=
    st.hS0.trans hS_le
  have hz'_mem : ∀ i, z' i ∈ S' := fun i =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  have : Algebra.FiniteType k st.S := st.hft
  have hft' : Algebra.FiniteType k S' := blowup_finiteType st.S z'
  have hmem' : ∀ x : S', Φ x ∈ 𝒪 := blowup_mem 𝒪 d hd2 π hπ u hu0 y st
  have hD' : ∀ x : S', t ^ (st.r + 1) * DLoc k d hd2 x ∈ S' :=
    blowup_deriv 𝒪 d hd2 π hπ u hu0 y st
  -- Construct global generators of p' = centerIdeal S'
  let tS' : S' := ⟨t, hS0' ⟨t0 k d hd2, rfl⟩⟩
  let incl : st.S →ₐ[k] S' := Subalgebra.inclusion hS_le
  have hp_map_le : p_st.map incl.toRingHom ≤ Ideal.span ({tS'} : Set S') := by
    dsimp only [p_st, Φ]
    rw [st.hp, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, (rfl | ⟨i, rfl⟩), rfl⟩
    · exact Ideal.subset_span rfl
    · change incl (st.z i) ∈ Ideal.span ({tS'} : Set S')
      rw [Ideal.mem_span_singleton]
      refine ⟨⟨z' i, hz'_mem i⟩, Subtype.ext ?_⟩
      change (st.z i : WLoc k d hd2) = t * ((st.z i : WLoc k d hd2) * ti)
      calc (st.z i : WLoc k d hd2) = (st.z i : WLoc k d hd2) * (t * ti) := by
            rw [tW_mul_tWInv, mul_one]
        _ = t * ((st.z i : WLoc k d hd2) * ti) := by ring
  obtain ⟨w, hp'⟩ := blowup_center_span 𝒪 hAlg Φ π hπ t ti (tW_mul_tWInv k d hd2)
    (ΦMap_tW k F 𝒪 d hd2 π hπ u hu0 y) st.S S' (st.hS0 ⟨t0 k d hd2, rfl⟩) st.z hS_le
    (blowupSubalg_eq 𝒪 d hd2 π hπ u hu0 y st) st.hmem hmem' st.hp
  -- Strict transform f' via u₀ * f ∈ p_st ^ 2 ⊆ (tS' ^ 2) in S'
  have hsq_map : incl (u₀ * st.f) ∈ Ideal.span ({tS' ^ 2} : Set S') := by
    have h1 : incl (u₀ * st.f) ∈ (p_st ^ 2).map incl.toRingHom :=
      Ideal.mem_map_of_mem _ hu₀_sq
    rw [Ideal.map_pow] at h1
    have h2 : (p_st.map incl.toRingHom) ^ 2 ≤ (Ideal.span ({tS'} : Set S')) ^ 2 := by
      rw [pow_two, pow_two]
      exact Ideal.mul_mono hp_map_le hp_map_le
    have h3 : (Ideal.span ({tS'} : Set S')) ^ 2 = Ideal.span ({tS' ^ 2} : Set S') := by
      rw [Ideal.span_singleton_pow]
    exact h3 ▸ h2 h1
  rw [Ideal.mem_span_singleton] at hsq_map
  obtain ⟨f', hf'_eq⟩ := hsq_map
  have hf'_W : (u₀ : WLoc k d hd2) * (st.f : WLoc k d hd2) = t ^ 2 * (f' : WLoc k d hd2) :=
    congrArg Subtype.val hf'_eq
  have hf'_zero : Φ f' = 0 := by
    have h1 := congrArg Φ hf'_W
    rw [map_mul, map_mul, map_pow, st.hf0, mul_zero, ΦMap_tW] at h1
    have hπ0 : (π : F) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero 2 hπ0)
  -- Apply D_{r+1} = t^(r+1) * DLoc to u₀ * f = t^2 * f'
  have hderiv_W : t * (t ^ (st.r + 1) * DLoc k d hd2 f') =
      (u₀ : WLoc k d hd2) * (t ^ st.r * DLoc k d hd2 st.f) +
      (st.f : WLoc k d hd2) * (t ^ st.r * DLoc k d hd2 u₀) := by
    have h1 := congrArg (fun x => t ^ (st.r + 1) * DLoc k d hd2 x) hf'_W
    rw [DLoc_mul, DLoc_tW_pow_mul] at h1
    have h2 := congrArg (fun x => x * ti) h1
    have ht_ti : t * ti = 1 := tW_mul_tWInv k d hd2
    have hL : t ^ (st.r + 1) * ((u₀ : WLoc k d hd2) * DLoc k d hd2 st.f +
        (st.f : WLoc k d hd2) * DLoc k d hd2 u₀) * ti =
        (u₀ : WLoc k d hd2) * (t ^ st.r * DLoc k d hd2 st.f) +
        (st.f : WLoc k d hd2) * (t ^ st.r * DLoc k d hd2 u₀) := by
      rw [pow_succ]
      calc (t ^ st.r * t) * ((u₀ : WLoc k d hd2) * DLoc k d hd2 st.f +
              (st.f : WLoc k d hd2) * DLoc k d hd2 u₀) * ti
          = ((u₀ : WLoc k d hd2) * (t ^ st.r * DLoc k d hd2 st.f) +
              (st.f : WLoc k d hd2) * (t ^ st.r * DLoc k d hd2 u₀)) * (t * ti) := by ring
        _ = _ := by rw [ht_ti, mul_one]
    have hR : t ^ (st.r + 1) * (t ^ 2 * DLoc k d hd2 f') * ti =
        t * (t ^ (st.r + 1) * DLoc k d hd2 f') := by
      calc t ^ (st.r + 1) * (t ^ 2 * DLoc k d hd2 f') * ti
          = (t * (t ^ (st.r + 1) * DLoc k d hd2 f')) * (t * ti) := by ring
        _ = _ := by rw [ht_ti, mul_one]
    rw [hL, hR] at h2
    exact h2.symm
  have hderiv_O : π * (⟨Φ (t ^ (st.r + 1) * DLoc k d hd2 f'), hmem' ⟨_, hD' f'⟩⟩ : 𝒪) =
      (⟨Φ u₀, st.hmem u₀⟩ : 𝒪) * ((st.u_unit : 𝒪) * π ^ st.e) := by
    apply Subtype.ext
    have h1 := congrArg Φ hderiv_W
    rw [map_mul Φ t, map_add Φ, map_mul Φ (u₀ : WLoc k d hd2),
      map_mul Φ (st.f : WLoc k d hd2)] at h1
    dsimp only [Φ, t] at h1
    rw [st.hf0, zero_mul, add_zero, ΦMap_tW] at h1
    have h2 : ΦMap k F 𝒪 d hd2 π hπ u hu0 y (tW k d hd2 ^ st.r * DLoc k d hd2 st.f) =
        ((st.u_unit : 𝒪) : F) * ((π : F) ^ st.e) := by
      have := congrArg Subtype.val st.hDf
      simpa using this
    rw [h2] at h1
    exact h1
  have hu₀_unit : IsUnit (⟨Φ u₀, st.hmem u₀⟩ : 𝒪) :=
    IsLocalRing.notMem_maximalIdeal.mp hu₀_not
  let vu : 𝒪ˣ := hu₀_unit.unit * st.u_unit
  have hderiv_O' : π * (⟨Φ (t ^ (st.r + 1) * DLoc k d hd2 f'), hmem' ⟨_, hD' f'⟩⟩ : 𝒪) =
      (vu : 𝒪) * π ^ st.e := by
    rw [hderiv_O]
    simp only [vu, Units.val_mul, IsUnit.unit_spec, mul_assoc]
  cases he : st.e with
  | zero =>
    exfalso
    have hpow : π ^ st.e = 1 := by rw [he, pow_zero]
    rw [hpow, mul_one] at hderiv_O'
    have hdvd : π ∣ (vu : 𝒪) := ⟨_, hderiv_O'.symm⟩
    exact hπ.not_isUnit (isUnit_of_dvd_unit hdvd vu.isUnit)
  | succ e' =>
    have hpow : π ^ st.e = π * π ^ e' := by rw [he, pow_succ']
    rw [hpow] at hderiv_O'
    have hcancel : (⟨Φ (t ^ (st.r + 1) * DLoc k d hd2 f'), hmem' ⟨_, hD' f'⟩⟩ : 𝒪) =
        (vu : 𝒪) * π ^ e' := by
      apply mul_left_cancel₀ hπ.ne_zero
      calc π * (⟨Φ (t ^ (st.r + 1) * DLoc k d hd2 f'), hmem' ⟨_, hD' f'⟩⟩ : 𝒪)
          = (vu : 𝒪) * (π * π ^ e') := hderiv_O'
        _ = π * ((vu : 𝒪) * π ^ e') := by ring
    exact ⟨{
      r := st.r + 1
      S := S'
      hS0 := hS0'
      hft := hft'
      hmem := hmem'
      hD := hD'
      z := w
      hp := hp'
      f := f'
      hf0 := hf'_zero
      e := e'
      u_unit := vu
      hDf := hcancel
    }, rfl⟩

private lemma adjoin_map_eq_top {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F)
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (htop : IntermediateField.adjoin k (insert y (Set.range u)) = ⊤)
    (S : Subalgebra k (WLoc k d hd2))
    (hS0 : (IsScalarTower.toAlgHom k (RPoly k d) (WLoc k d hd2)).range ≤ S) :
    IntermediateField.adjoin k ((S.map (ΦMap k F 𝒪 d hd2 π hπ u hu0 y) : Subalgebra k F) : Set F) = ⊤ := by
  rw [_root_.eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨i, rfl⟩)
  · rw [hx]
    apply IntermediateField.subset_adjoin
    refine ⟨algebraMap (RPoly k d) (WLoc k d hd2) (MvPolynomial.X 0),
      hS0 ⟨MvPolynomial.X 0, rfl⟩, ?_⟩
    exact (ΦMap_algebraMap k F 𝒪 d hd2 π hπ u hu0 y (MvPolynomial.X 0)).trans (by simp)
  · apply IntermediateField.subset_adjoin
    refine ⟨algebraMap (RPoly k d) (WLoc k d hd2) (MvPolynomial.X i.succ),
      hS0 ⟨MvPolynomial.X i.succ, rfl⟩, ?_⟩
    exact (ΦMap_algebraMap k F 𝒪 d hd2 π hπ u hu0 y (MvPolynomial.X i.succ)).trans (by simp)

private lemma regular_of_no_square {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (hAlg : Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪))
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (htr : Algebra.trdeg k F = (d : Cardinal))
    (htop : IntermediateField.adjoin k (insert y (Set.range u)) = ⊤)
    (st : BlowupState k F 𝒪 d hd2 π hπ u hu0 y)
    (hno : ¬ ∃ u₀ : st.S,
      u₀ ∉ Ideal.comap
        (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem)
        (maximalIdeal 𝒪) ∧
      u₀ * st.f ∈ (Ideal.comap
        (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem)
        (maximalIdeal 𝒪)) ^ 2) :
    𝒪.HasLocalUniformization k := by
  classical
  let Φ := ΦMap k F 𝒪 d hd2 π hπ u hu0 y
  let A : Subalgebra k F := st.S.map Φ
  have hA : ∀ a : A, (a : F) ∈ 𝒪 := by
    rintro ⟨_, x, hx, rfl⟩
    exact st.hmem ⟨x, hx⟩
  let φA : st.S →ₐ[k] A :=
    { toFun := fun x => ⟨Φ x, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one Φ)
      map_mul' := fun _ _ => Subtype.ext (map_mul Φ _ _)
      map_zero' := Subtype.ext (map_zero Φ)
      map_add' := fun _ _ => Subtype.ext (map_add Φ _ _)
      commutes' := fun c => Subtype.ext (Φ.commutes c) }
  have hφA_surj : Function.Surjective φA := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have : Algebra.FiniteType k st.S := st.hft
  have hA_ft : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective φA hφA_surj
  have hA_gen : IntermediateField.adjoin k (A : Set F) = ⊤ :=
    adjoin_map_eq_top 𝒪 d hd2 π hπ u hu0 y htop st.S st.hS0
  have hA_frac : IsFractionRing A F := isFractionRing_of_adjoin_eq_top A hA_gen
  let p_st : Ideal st.S := Ideal.comap
    ((Φ.comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem) (maximalIdeal 𝒪)
  let mA : Ideal A := 𝒪.centerOn A hA
  have hp_comap : mA.comap φA.toRingHom = p_st := by
    ext x; rfl
  have : p_st.IsPrime := hp_comap ▸ Ideal.IsPrime.comap φA.toRingHom
  let LS := Localization.AtPrime p_st
  let LA := Localization.AtPrime mA
  let ψ : LS →+* LA := Localization.localRingHom p_st mA φA.toRingHom hp_comap.symm
  have hψ_surj : Function.Surjective ψ := by
    intro x
    induction x using Localization.induction_on with
    | H q =>
      rcases q with ⟨a, ⟨s, hs⟩⟩
      obtain ⟨a₀, rfl⟩ := hφA_surj a
      obtain ⟨s₀, rfl⟩ := hφA_surj s
      have hs₀ : s₀ ∈ p_st.primeCompl := by
        intro hmem; exact hs hmem
      refine ⟨Localization.mk a₀ ⟨s₀, hs₀⟩, ?_⟩
      change Localization.localRingHom p_st mA φA.toRingHom hp_comap.symm
        (Localization.mk a₀ ⟨s₀, hs₀⟩) = Localization.mk (φA a₀) ⟨φA s₀, hs⟩
      rw [Localization.localRingHom_mk]
      rfl
  have hψ_map_max : (maximalIdeal LS).map ψ = maximalIdeal LA := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Localization.AtPrime.map_eq_maximalIdeal,
      Ideal.map_map]
    have hcomp : ψ.comp (algebraMap st.S LS) = (algebraMap A LA).comp φA.toRingHom := by
      ext x
      exact Localization.localRingHom_to_map p_st mA φA.toRingHom hp_comap.symm x
    rw [hcomp, ← Ideal.map_map]
    congr 1
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap, hp_comap]
    · intro a ha
      obtain ⟨x, rfl⟩ := hφA_surj a
      exact Ideal.mem_map_of_mem _ ha
  -- Express algebraMap st.f as a linear combination of the d + 1 generators of maximalIdeal LS
  let gen : Fin (d + 1) → st.S :=
    Fin.cases (⟨tW k d hd2, st.hS0 ⟨t0 k d hd2, rfl⟩⟩ : st.S) st.z
  have hrange_gen : Set.range gen =
      insert (⟨tW k d hd2, st.hS0 ⟨t0 k d hd2, rfl⟩⟩ : st.S) (Set.range st.z) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨j.succ, rfl⟩
  have hp_span : p_st = Ideal.span (Set.range gen) := by
    dsimp only [p_st, Φ]
    rw [st.hp, hrange_gen]
  have hmaxLS_span : maximalIdeal LS =
      Ideal.span (Set.range fun j : Fin (d + 1) => algebraMap st.S LS (gen j)) := by
    calc maximalIdeal LS
        = Ideal.map (algebraMap st.S LS) p_st := Localization.AtPrime.map_eq_maximalIdeal.symm
      _ = Ideal.map (algebraMap st.S LS) (Ideal.span (Set.range gen)) := congrArg (Ideal.map _) hp_span
      _ = Ideal.span (Set.range fun j : Fin (d + 1) => algebraMap st.S LS (gen j)) := by
          rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hf_in_p : st.f ∈ p_st := by
    change (⟨Φ st.f, st.hmem st.f⟩ : 𝒪) ∈ maximalIdeal 𝒪
    have h0 : (⟨Φ st.f, st.hmem st.f⟩ : 𝒪) = 0 := Subtype.ext st.hf0
    rw [h0]
    exact Ideal.zero_mem _
  have hf_in_max : algebraMap st.S LS st.f ∈
      Ideal.span (Set.range fun j : Fin (d + 1) => algebraMap st.S LS (gen j)) := by
    rw [← hmaxLS_span, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hf_in_p
  rw [Ideal.mem_span_range_iff_exists_fun] at hf_in_max
  obtain ⟨c, hc⟩ := hf_in_max
  have hunit_exists : ∃ j₀ : Fin (d + 1), IsUnit (c j₀) := by
    by_contra hall
    push Not at hall
    have hc_max : ∀ j : Fin (d + 1), c j ∈ maximalIdeal LS := fun j => by
      rw [IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff]
      exact hall j
    have hf_sq : algebraMap st.S LS st.f ∈ (maximalIdeal LS) ^ 2 := by
      rw [← hc, pow_two]
      refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hc_max j) ?_
      rw [hmaxLS_span]
      exact Ideal.subset_span ⟨j, rfl⟩
    have hsq_eq : (maximalIdeal LS) ^ 2 = (p_st ^ 2).map (algebraMap st.S LS) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_pow]
    rw [hsq_eq, IsLocalization.mem_map_algebraMap_iff p_st.primeCompl LS] at hf_sq
    obtain ⟨⟨w, s⟩, hws⟩ := hf_sq
    rw [← map_mul, IsLocalization.eq_iff_exists p_st.primeCompl LS] at hws
    obtain ⟨r, hr⟩ := hws
    have hprod_mem : ((r : st.S) * (s : st.S)) * st.f ∈ p_st ^ 2 := by
      have hmul : (r : st.S) * ((s : st.S) * st.f) = (r : st.S) * (w : st.S) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hr
      rw [mul_assoc, hmul]
      exact Ideal.mul_mem_left _ _ w.2
    have hprod_not : (r : st.S) * (s : st.S) ∉ p_st :=
      (p_st.primeCompl).mul_mem r.2 s.2
    exact hno ⟨(r : st.S) * (s : st.S), hprod_not, hprod_mem⟩
  obtain ⟨j₀, hj₀⟩ := hunit_exists
  -- Push the linear relation through ψ to eliminate generator j₀ in LA
  have hrel_A : ∑ j : Fin (d + 1), ψ (c j) * ψ (algebraMap st.S LS (gen j)) = 0 := by
    have h1 : ψ (∑ j : Fin (d + 1), c j * algebraMap st.S LS (gen j)) =
        ψ (algebraMap st.S LS st.f) := by
      simpa only [smul_eq_mul] using congrArg ψ hc
    have hsum : ∀ s : Finset (Fin (d + 1)),
        ψ (∑ j ∈ s, c j * algebraMap st.S LS (gen j)) =
        ∑ j ∈ s, ψ (c j) * ψ (algebraMap st.S LS (gen j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ψ.map_zero
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ψ.map_add, ψ.map_mul, ih]
    have h2 : ψ (algebraMap st.S LS st.f) = 0 := by
      dsimp only [ψ]
      rw [Localization.localRingHom_to_map]
      have hφf : φA.toRingHom st.f = 0 := Subtype.ext st.hf0
      rw [hφf, map_zero]
    rw [← hsum Finset.univ, h1, h2]
  let eA : Fin (d + 1) → LA := fun j => ψ (algebraMap st.S LS (gen j))
  let S_drop : Set LA := Set.range fun i : Fin d => eA (j₀.succAbove i)
  have hj₀_in : eA j₀ ∈ Ideal.span S_drop := by
    have hsplit : ∑ j : Fin (d + 1), ψ (c j) * eA j =
        ψ (c j₀) * eA j₀ + ∑ i : Fin d, ψ (c (j₀.succAbove i)) * eA (j₀.succAbove i) :=
      Fin.sum_univ_succAbove (fun j => ψ (c j) * eA j) j₀
    rw [hsplit] at hrel_A
    obtain ⟨uA, huA⟩ := hj₀.map ψ
    have heq : eA j₀ = -((uA⁻¹ : LAˣ) : LA) * ∑ i : Fin d, ψ (c (j₀.succAbove i)) * eA (j₀.succAbove i) := by
      have h1 : (uA : LA) * eA j₀ = -∑ i : Fin d, ψ (c (j₀.succAbove i)) * eA (j₀.succAbove i) := by
        rw [huA]; exact eq_neg_of_add_eq_zero_left hrel_A
      calc eA j₀ = ((uA⁻¹ : LAˣ) : LA) * ((uA : LA) * eA j₀) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = ((uA⁻¹ : LAˣ) : LA) * (-∑ i : Fin d, ψ (c (j₀.succAbove i)) * eA (j₀.succAbove i)) := by rw [h1]
        _ = _ := by ring
    rw [heq]
    refine Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun i _ => ?_)
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hmaxLA_eq : maximalIdeal LA = Ideal.span S_drop := by
    rw [← hψ_map_max, hmaxLS_span, Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = j₀
      · subst hj; exact hj₀_in
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        exact Ideal.subset_span ⟨i, rfl⟩
    · exact Ideal.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨j₀.succAbove i, rfl⟩)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing LA := IsLocalization.isNoetherianRing mA.primeCompl LA inferInstance
  have hspan_le : ((maximalIdeal LA).spanFinrank : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    let F_drop : Finset LA := Finset.univ.image fun i : Fin d => eA (j₀.succAbove i)
    have hS_eq : S_drop = (F_drop : Set LA) := by
      ext x
      simp [S_drop, F_drop]
    have h1 : (maximalIdeal LA).spanFinrank ≤ F_drop.card := by
      rw [Submodule.spanFinrank_eq_iInf]
      let s0 : {s : Finset LA // Submodule.span LA (s : Set LA) = maximalIdeal LA} :=
        ⟨F_drop, by rw [← hS_eq]; exact hmaxLA_eq.symm⟩
      exact ciInf_le (OrderBot.bddBelow _) s0
    have h2 : F_drop.card ≤ d := by
      calc F_drop.card ≤ Finset.univ.card := Finset.card_image_le
        _ = d := Fintype.card_fin d
    exact_mod_cast h1.trans h2
  have hdim_ge : (d : WithBot ℕ∞) ≤ ringKrullDim LA :=
    ringKrullDim_centerOn_ge_trdeg 𝒪 hAlg A hA d htr
  have hreg : IsRegularLocalRing LA :=
    IsRegularLocalRing.of_spanFinrank_maximalIdeal_le LA (hspan_le.trans hdim_ge)
  exact ⟨A, hA, hA_ft, hA_frac, hreg⟩

private lemma uniformize_of_state {k F : Type} [Field k] [Field F] [Algebra k F]
    (𝒪 : ValuationSubring F) [Algebra k 𝒪] [IsScalarTower k 𝒪 F] [IsDiscreteValuationRing 𝒪]
    (hAlg : Algebra.IsAlgebraic k (IsLocalRing.ResidueField 𝒪))
    (d : ℕ) (hd2 : 2 ≤ d) (π : 𝒪) (hπ : Irreducible π)
    (u : Fin d → F) (hu0 : u (zeroFin hd2) = (π : F)) (y : F)
    (htr : Algebra.trdeg k F = (d : Cardinal))
    (htop : IntermediateField.adjoin k (insert y (Set.range u)) = ⊤) :
    ∀ (n : ℕ) (st : BlowupState k F 𝒪 d hd2 π hπ u hu0 y), st.e = n →
      𝒪.HasLocalUniformization k
  | n, st, hne => by
    by_cases hsq : ∃ u₀ : st.S,
        u₀ ∉ Ideal.comap
          (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem)
          (maximalIdeal 𝒪) ∧
        u₀ * st.f ∈ (Ideal.comap
          (((ΦMap k F 𝒪 d hd2 π hπ u hu0 y).comp st.S.val).toRingHom.codRestrict 𝒪.toSubring st.hmem)
          (maximalIdeal 𝒪)) ^ 2
    · obtain ⟨st', hdrop⟩ := blowup_step 𝒪 hAlg d hd2 π hπ u hu0 y st hsq
      cases n with
      | zero => omega
      | succ m =>
        exact uniformize_of_state 𝒪 hAlg d hd2 π hπ u hu0 y htr htop m st' (by omega)
    · exact regular_of_no_square 𝒪 hAlg d hd2 π hπ u hu0 y htr htop st hsq

theorem prove_H1 : OMA.R_LocalUniformization_local_uniformization_of_charZero_R1_H1_R1.H1 := by
  intro k F _ _ _ _ _ 𝒪 _ _ hDVR hAlg htr2
  have : IsDiscreteValuationRing 𝒪 := hDVR
  obtain ⟨d, hd2, π, hπ, u, hu0, hu_mem, y, hy_mem, htr, htop, f₀, hf₀, hf₀d⟩ :=
    exists_initial_data k F 𝒪 htr2
  obtain ⟨st0⟩ := build_initial_state k F 𝒪 hAlg d hd2 π hπ u hu0 hu_mem y hy_mem f₀ hf₀ hf₀d
  exact uniformize_of_state 𝒪 hAlg d hd2 π hπ u hu0 y htr htop st0.e st0 rfl

end LocalUniformizationDVR

theorem OMA.solution : OMA.R_LocalUniformization_local_uniformization_of_charZero_R1_H1_R1.H1 :=
  LocalUniformizationDVR.prove_H1
