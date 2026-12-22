import OMAStatements.S_mo_418665

namespace M418

open MvPolynomial

universe u

abbrev KK : Type u := ULift.{u} (RatFunc ℂ)

noncomputable abbrev tt : KK.{u} := ULift.up RatFunc.X

lemma curveFF : OMA.S_mo_418665.IsComplexCurveFunctionField KK.{u} := by
  refine ⟨tt, ?_, ?_⟩
  · rintro ⟨p, hp, h⟩
    apply RatFunc.transcendental_X (K := ℂ)
    refine ⟨p, hp, ?_⟩
    have e1 : (tt : KK.{u}) = (ULift.algEquiv (R := ℂ) (A := RatFunc ℂ)).symm.toAlgHom RatFunc.X := rfl
    rw [e1, Polynomial.aeval_algHom_apply] at h
    exact (map_eq_zero_iff _ (ULift.algEquiv (R := ℂ) (A := RatFunc ℂ)).symm.injective).1 h
  · have htop : IntermediateField.adjoin ℂ {(tt : KK.{u})} = ⊤ := by
      have := IntermediateField.adjoin_map (F := ℂ) {(RatFunc.X : RatFunc ℂ)}
        ((ULift.algEquiv (R := ℂ) (A := RatFunc ℂ)).symm.toAlgHom)
      rw [Set.image_singleton] at this
      have e2 : (ULift.algEquiv (R := ℂ) (A := RatFunc ℂ)).symm.toAlgHom RatFunc.X = tt := rfl
      rw [e2, RatFunc.adjoin_X] at this
      rw [← this, eq_top_iff]
      intro y _
      exact ⟨ULift.down y, trivial, rfl⟩
    refine ⟨⟨{1}, ?_⟩⟩
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ IntermediateField.adjoin ℂ {(tt : KK.{u})} := by rw [htop]; trivial
    have : y = (⟨y, hy⟩ : IntermediateField.adjoin ℂ {(tt : KK.{u})}) • (1 : KK.{u}) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

open scoped Classical in
lemma ratfunc_no_pts (a b c : RatFunc ℂ)
    (h : a ^ 4 + RatFunc.X * b ^ 4 + RatFunc.X ^ 2 * c ^ 4 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  set v := RatFunc.inftyValuation ℂ
  have key : ∀ (i j : ℕ) (p q : RatFunc ℂ), i ≠ j → i < 4 → j < 4 →
      v (RatFunc.X ^ i * p ^ 4) = v (RatFunc.X ^ j * q ^ 4) → p = 0 ∧ q = 0 := by
    intro i j p q hij hi hj he
    by_cases hp : p = 0
    · subst hp
      refine ⟨rfl, ?_⟩
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero] at he
      have := (map_eq_zero v).1 he.symm
      simpa [hX] using this
    by_cases hq : q = 0
    · subst hq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero] at he
      have := (map_eq_zero v).1 he
      simp [hp, hX] at this
    exfalso
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply] at he
    unfold RatFunc.inftyValuationDef at he
    rw [if_neg (by simp [hp, hX]), if_neg (by simp [hq, hX])] at he
    have he2 := WithZero.exp_injective he
    rw [RatFunc.intDegree_mul (by simp [hX]) (by simp [hp]),
      RatFunc.intDegree_mul (by simp [hX]) (by simp [hq])] at he2
    have pw : ∀ (z : RatFunc ℂ), z ≠ 0 → ∀ n : ℕ, RatFunc.intDegree (z ^ n) = n * RatFunc.intDegree z := by
      intro z hz n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hz) hz, ih]; push_cast; ring
    rw [pw _ hX, pw _ hX, pw _ hp, pw _ hq, RatFunc.intDegree_X] at he2
    omega
  have e : RatFunc.X ^ 0 * a ^ 4 + (RatFunc.X ^ 1 * b ^ 4 + RatFunc.X ^ 2 * c ^ 4) = 0 := by
    rw [← h]; ring
  by_cases hbc : v (RatFunc.X ^ 1 * b ^ 4) = v (RatFunc.X ^ 2 * c ^ 4)
  · obtain ⟨hb, hc⟩ := key 1 2 b c (by norm_num) (by norm_num) (by norm_num) hbc
    subst hb hc
    refine ⟨?_, rfl, rfl⟩
    simpa [hX] using h
  · have hA : RatFunc.X ^ 0 * a ^ 4 = -(RatFunc.X ^ 1 * b ^ 4 + RatFunc.X ^ 2 * c ^ 4) :=
      eq_neg_of_add_eq_zero_left e
    have hv := Valuation.map_add_of_distinct_val v hbc
    have hv2 : v (RatFunc.X ^ 0 * a ^ 4) = max (v (RatFunc.X ^ 1 * b ^ 4)) (v (RatFunc.X ^ 2 * c ^ 4)) := by
      rw [hA, Valuation.map_neg, hv]
    rcases le_total (v (RatFunc.X ^ 1 * b ^ 4)) (v (RatFunc.X ^ 2 * c ^ 4)) with hle | hle
    · rw [max_eq_right hle] at hv2
      obtain ⟨ha, hc⟩ := key 0 2 a c (by norm_num) (by norm_num) (by norm_num) hv2
      subst ha hc
      refine ⟨rfl, ?_, rfl⟩
      simpa [hX] using h
    · rw [max_eq_left hle] at hv2
      obtain ⟨ha, hb⟩ := key 0 1 a b (by norm_num) (by norm_num) (by norm_num) hv2
      subst ha hb
      refine ⟨rfl, rfl, ?_⟩
      simpa [hX] using h

end M418

namespace M418

open MvPolynomial

noncomputable def FF (L : Type*) [Field L] (t : L) : MvPolynomial (Fin 3) L :=
  X 0 ^ 4 + C t * X 1 ^ 4 + C (t ^ 2) * X 2 ^ 4

lemma eis (L : Type*) [Field L] [CharZero L] (t s : L) (ht : t ≠ 0) (hs : s ^ 4 = -t) :
    Irreducible (Polynomial.X ^ 4 + Polynomial.C
      ((C t * X 0 ^ 4 + C (t ^ 2) * X 1 ^ 4 : MvPolynomial (Fin 2) L))) := by
  set c : MvPolynomial (Fin 2) L := C t * X 0 ^ 4 + C (t ^ 2) * X 1 ^ 4 with hc
  have hs0 : s ≠ 0 := by
    rintro rfl; apply ht; simpa using hs.symm
  let ψ : MvPolynomial (Fin 2) L →ₐ[L] Polynomial L :=
    aeval ![Polynomial.C s * Polynomial.X, Polynomial.X]
  let P : Ideal (MvPolynomial (Fin 2) L) := RingHom.ker ψ
  have hP : P.IsPrime := RingHom.ker_isPrime _
  have hcP : c ∈ P := by
    show ψ c = 0
    simp only [hc, ψ, map_add, map_mul, aeval_C, aeval_X, map_pow]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Polynomial.algebraMap_eq]
    rw [mul_pow, ← Polynomial.C_pow, hs]
    simp only [map_neg, map_pow]
    ring
  let ψ2 : MvPolynomial (Fin 2) L →ₐ[L] DualNumber (Polynomial L) :=
    aeval ![TrivSqZeroExt.inl (Polynomial.C s * Polynomial.X) + DualNumber.eps,
      TrivSqZeroExt.inl Polynomial.X]
  have hfst : ∀ a, TrivSqZeroExt.fst (ψ2 a) = ψ a := by
    intro a
    have : (TrivSqZeroExt.fstHom L (Polynomial L) (Polynomial L)).comp ψ2 = ψ := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [ψ, ψ2]
    exact congrArg (fun f => f a) this
  have hP2 : P ^ 2 ≤ RingHom.ker ψ2 := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    have ha' : TrivSqZeroExt.fst (ψ2 a) = 0 := by rw [hfst]; exact ha
    have hb' : TrivSqZeroExt.fst (ψ2 b) = 0 := by rw [hfst]; exact hb
    show ψ2 (a * b) = 0
    rw [map_mul]
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha', hb']
  have hcP2 : c ∉ P ^ 2 := by
    intro h
    have h2 : ψ2 c = 0 := hP2 h
    have h3 := congrArg TrivSqZeroExt.snd h2
    simp only [hc, ψ2, map_add, map_mul, aeval_C, aeval_X, map_pow] at h3
    simp [TrivSqZeroExt.snd_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.algebraMap_eq_inl] at h3
    have hf1 : TrivSqZeroExt.fst ((algebraMap L (DualNumber (Polynomial L))) t) = Polynomial.C t := rfl
    have hf2 : TrivSqZeroExt.snd ((algebraMap L (DualNumber (Polynomial L))) t) = 0 := rfl
    rw [hf1, hf2] at h3
    have h4 : (Polynomial.C (4 * t * s ^ 3) * Polynomial.X ^ 3 : Polynomial L) = 0 := by
      rw [← h3]; simp only [map_mul, map_pow, map_ofNat]; ring
    simp [ht, hs0] at h4
  have hmon : (Polynomial.X ^ 4 + Polynomial.C c).Monic := Polynomial.monic_X_pow_add_C c (by norm_num)
  have hdeg : (Polynomial.X ^ 4 + Polynomial.C c).degree = 4 := by
    rw [Polynomial.degree_X_pow_add_C (by norm_num)]; rfl
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmon.isPrimitive
  · rw [hmon.leadingCoeff]
    intro h1
    have : ψ 1 = 0 := h1
    simp at this
  · intro n hn
    rw [hdeg] at hn
    have hn' : n < 4 := by exact_mod_cast hn
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simpa using hcP
    · rw [if_neg (by omega), if_neg (by omega), add_zero]; exact P.zero_mem
  · rw [hdeg]; norm_num
  · simpa using hcP2

end M418

namespace M418

open MvPolynomial

lemma irrF (L : Type*) [Field L] [CharZero L] (t s : L) (ht : t ≠ 0) (hs : s ^ 4 = -t) :
    Irreducible (FF L t) := by
  have he : finSuccEquiv L 2 (FF L t) = Polynomial.X ^ 4 + Polynomial.C
      ((C t * X 0 ^ 4 + C (t ^ 2) * X 1 ^ 4 : MvPolynomial (Fin 2) L)) := by
    have e1 : (X 1 : MvPolynomial (Fin 3) L) = X (Fin.succ 0) := rfl
    have e2 : (X 2 : MvPolynomial (Fin 3) L) = X (Fin.succ 1) := rfl
    simp only [FF, e1, e2, map_add, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
      map_add]
    have e3 : finSuccEquiv L 2 (C t) = Polynomial.C (C t) := (finSuccEquiv L 2).commutes t
    rw [e3]
    ring
  rw [← MulEquiv.irreducible_iff (finSuccEquiv L 2), he]
  exact eis L t s ht hs

end M418

namespace M418

open MvPolynomial

lemma FF_hom (L : Type*) [Field L] (t : L) : (FF L t).IsHomogeneous 4 := by
  unfold FF
  refine ((isHomogeneous_X_pow _ 4).add ?_).add ?_
  · exact isHomogeneous_C_mul_X_pow t (1 : Fin 3) 4
  · exact isHomogeneous_C_mul_X_pow (t ^ 2) (2 : Fin 3) 4

lemma homI (L : Type*) [Field L] (t : L) :
    OMA.S_mo_418665.homogeneousIdeal (Ideal.span {FF L t}) := by
  unfold OMA.S_mo_418665.homogeneousIdeal
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 3) L) := MvPolynomial.gradedAlgebra
  apply Ideal.homogeneous_span
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨4, FF_hom L t⟩

lemma baseCh (K L : Type*) [Field K] [Field L] [Algebra K L] (t : K) :
    (Ideal.span {FF K t}).map (MvPolynomial.map (algebraMap K L)) =
      Ideal.span {FF L (algebraMap K L t)} := by
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  simp [FF]

lemma primeI (L : Type*) [Field L] [CharZero L] [IsAlgClosed L] (t : L) (ht : t ≠ 0) :
    (Ideal.span {FF L t}).IsPrime := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-t) (by norm_num : 0 < 4)
  have hirr := irrF L t s ht hs
  rw [Ideal.span_singleton_prime hirr.ne_zero]
  exact UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr

lemma jac (L : Type*) [Field L] [CharZero L] (t : L) (ht : t ≠ 0) (x : Fin 3 → L) (hx : x ≠ 0)
    (hz : OMA.S_mo_418665.coordZeros (Ideal.span {FF L t}) x) :
    Module.finrank L (OMA.S_mo_418665.jacobianSpan (Ideal.span {FF L t}) x) + 2 = 3 := by
  set g : Fin 3 → L := fun i => eval x (pderiv i (FF L t)) with hg
  have hF0 : eval x (FF L t) = 0 := hz _ (Ideal.subset_span rfl)
  have hJ : OMA.S_mo_418665.jacobianSpan (Ideal.span {FF L t}) x = Submodule.span L {g} := by
    apply le_antisymm
    · unfold OMA.S_mo_418665.jacobianSpan
      rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨eval x a, ?_⟩
      funext i
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hF0, hg, Pi.smul_apply]
      ring
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨FF L t, Ideal.subset_span rfl, rfl⟩
  have hg0 : g ≠ 0 := by
    intro h0
    apply hx
    have h0' : ∀ i, g i = 0 := fun i => congrFun h0 i
    have a0 := h0' 0
    have a1 := h0' 1
    have a2 := h0' 2
    simp [hg, FF, pderiv_X] at a0 a1 a2
    funext i
    fin_cases i <;> simp_all
  rw [hJ, finrank_span_singleton hg0]

end M418

namespace M418

open MvPolynomial

lemma finrank_S (L : Type*) [Field L] (m : ℕ) :
    Module.finrank L (homogeneousSubmodule (Fin 3) L m) = (m + 2).choose 2 := by
  have hset : {d : Fin 3 →₀ ℕ | d.degree = m} = ((Finset.univ : Finset (Fin 3)).finsuppAntidiag m : Set (Fin 3 →₀ ℕ)) := by
    ext d
    simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, hset,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := L) (S := L) _).finrank_eq,
    Module.finrank_finsupp_self]
  rw [show Fintype.card ↑((Finset.univ : Finset (Fin 3)).finsuppAntidiag m : Set (Fin 3 →₀ ℕ)) =
    ((Finset.univ : Finset (Fin 3)).finsuppAntidiag m).card from by simp,
    Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [show 3 + m - 1 = m + 2 by omega, Nat.choose_symm_add]

end M418

namespace M418

open MvPolynomial

lemma hc_mul (L : Type*) [Field L] (F a : MvPolynomial (Fin 3) L) (hF : F.IsHomogeneous 4)
    (m : ℕ) (hm : 4 ≤ m) :
    homogeneousComponent m (F * a) = F * homogeneousComponent (m - 4) a := by
  let _ : GradedAlgebra (homogeneousSubmodule (Fin 3) L) := MvPolynomial.gradedAlgebra
  have := DirectSum.coe_decompose_mul_of_left_mem_of_le (homogeneousSubmodule (Fin 3) L)
    (a := F) (b := a) (i := 4) (n := m) hF hm
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact this

lemma hilb (L : Type*) [Field L] (t : L) (ht : t ≠ 0) (m : ℕ) (hm : 4 ≤ m) :
    OMA.S_mo_418665.hilbertFunction (Ideal.span {FF L t}) m + (m - 2).choose 2 = (m + 2).choose 2 := by
  set I := Ideal.span {FF L t}
  set φ := (Ideal.Quotient.mkₐ L I).toLinearMap
  set S := homogeneousSubmodule (Fin 3) L
  have hF := FF_hom L t
  have : ∀ k, FiniteDimensional L (S k) := fun k =>
    Module.Finite.iff_fg.2 (homogeneousSubmodule_fg (Fin 3) L k)
  have hne : FF L t ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval ![(1 : L), 0, 0]) h
    simp [FF] at this
  let μ : S (m - 4) →ₗ[L] S m := (LinearMap.mulLeft L (FF L t)).restrict (fun g hg => by
    have := hF.mul hg
    rw [show 4 + (m - 4) = m by omega] at this
    exact this)
  have hμ : Function.Injective μ := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    exact mul_left_cancel₀ hne this
  have hker : LinearMap.ker (φ.domRestrict (S m)) = LinearMap.range μ := by
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, LinearMap.mem_range]
    constructor
    · intro h0
      have hfI : f ∈ I := (Ideal.Quotient.eq_zero_iff_mem).1 h0
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hfI
      refine ⟨⟨homogeneousComponent (m - 4) a, homogeneousComponent_mem _ _⟩, ?_⟩
      apply Subtype.ext
      show FF L t * homogeneousComponent (m - 4) a = a * FF L t
      rw [← hc_mul L _ _ hF m hm, mul_comm]
      exact homogeneousComponent_of_mem hf |>.trans (if_pos rfl)
    · rintro ⟨g, hg⟩
      have : f = FF L t * g := (congrArg Subtype.val hg).symm
      show Ideal.Quotient.mk I f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h1 := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict (S m))
  rw [LinearMap.range_domRestrict, hker, LinearMap.finrank_range_of_inj hμ, finrank_S, finrank_S] at h1
  unfold OMA.S_mo_418665.hilbertFunction
  rw [show m - 4 + 2 = m - 2 by omega] at h1
  exact h1

lemma choose_id (k : ℕ) : (k + 6).choose 2 = (k + 2).choose 2 + 4 * k + 14 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have a : (k + 6 + 1).choose 2 = (k + 6).choose 1 + (k + 6).choose 2 := Nat.choose_succ_succ (k + 6) 1
    have b : (k + 2 + 1).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 := Nat.choose_succ_succ (k + 2) 1
    rw [Nat.choose_one_right] at a b
    rw [show k + 1 + 6 = (k + 6) + 1 by omega, show k + 1 + 2 = (k + 2) + 1 by omega, a, b, ih]
    omega

end M418

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418665.main) := by
  intro h
  have c1 : CharZero M418.KK := charZero_of_injective_algebraMap (algebraMap ℂ M418.KK).injective
  have c2 : CharZero (AlgebraicClosure M418.KK) :=
    charZero_of_injective_algebraMap (algebraMap M418.KK _).injective
  have htt : (M418.tt : M418.KK) ≠ 0 := fun h0 => RatFunc.X_ne_zero (congrArg ULift.down h0)
  have ht' : algebraMap M418.KK (AlgebraicClosure M418.KK) M418.tt ≠ 0 :=
    (map_ne_zero _).2 htt
  obtain ⟨x, hx0, hxz⟩ := h M418.KK M418.curveFF 3 (Ideal.span {M418.FF M418.KK M418.tt})
    (M418.homI _ _)
    (by
      show (Ideal.map _ _).IsPrime
      rw [M418.baseCh]
      exact M418.primeI _ _ ht')
    (by
      intro y hy hz
      have hz' : OMA.S_mo_418665.coordZeros
          (Ideal.span {M418.FF (AlgebraicClosure M418.KK) (algebraMap _ _ M418.tt)}) y := by
        have := hz
        unfold OMA.S_mo_418665.baseChangeIdeal at this
        rwa [M418.baseCh] at this
      unfold OMA.S_mo_418665.baseChangeIdeal
      rw [M418.baseCh]
      exact M418.jac _ _ ht' y hy hz')
    ⟨4, 3, 4, by norm_num, by norm_num, fun m hm => by
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have h1 := M418.hilb M418.KK M418.tt htt (k + 4) (by omega)
      rw [show k + 4 - 2 = k + 2 by omega, show k + 4 + 2 = k + 6 by omega, M418.choose_id] at h1
      have hH : OMA.S_mo_418665.hilbertFunction (Ideal.span {M418.FF M418.KK M418.tt}) (k + 4)
          = 4 * k + 14 := by omega
      rw [hH]
      push_cast
      ring⟩
  have hF : eval x (M418.FF M418.KK M418.tt) = 0 := hxz _ (Ideal.subset_span rfl)
  have hd := congrArg ULift.down hF
  simp only [M418.FF, map_add, map_mul, map_pow, eval_X, eval_C] at hd
  have hd' : (x 0).down ^ 4 + RatFunc.X * (x 1).down ^ 4 + RatFunc.X ^ 2 * (x 2).down ^ 4 = 0 := by
    simpa using hd
  obtain ⟨a0, a1, a2⟩ := M418.ratfunc_no_pts _ _ _ hd'
  apply hx0
  funext i
  fin_cases i
  · exact congrArg ULift.up a0
  · exact congrArg ULift.up a1
  · exact congrArg ULift.up a2
