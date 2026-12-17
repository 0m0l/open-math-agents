import OMAStatements.S_mo_368474

open OMA.S_mo_368474
open scoped Padic

lemma mo368474_finite_range_of_open_kernel
    (K : Type) [Field K] [CharZero K] {H : Type} [Group H]
    (f : Field.absoluteGaloisGroup K →* H) (hf : IsOpen (f.ker : Set (Field.absoluteGaloisGroup K))) :
    (Set.range f).Finite := by
  let f' : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H := f
  have hf' : IsOpen (f'.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := hf
  obtain ⟨E, hE, hsub⟩ :=
    (krullTopology_mem_nhds_one_iff K (AlgebraicClosure K) _).mp
      (hf'.mem_nhds f'.ker.one_mem)
  letI : FiniteDimensional K E := hE
  haveI : E.fixingSubgroup.FiniteIndex := ⟨by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index (AlgebraicClosure K) E]
    exact Module.finrank_pos.ne'⟩
  haveI : f'.ker.FiniteIndex := Subgroup.finiteIndex_of_le hsub
  haveI : Finite (_ ⧸ f'.ker) := Subgroup.finiteIndex_iff_finite_quotient.mp inferInstance
  exact (Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f').toEquiv :
    Finite f'.range)

lemma mo368474_isOfFinOrder_of_finite_range
    {G H : Type} [Group G] [Group H] (f : G →* H) (h : (Set.range f).Finite) (g : G) :
    IsOfFinOrder (f g) := by
  let R := f.range
  haveI : Finite R := h
  obtain ⟨m, hm, hpow⟩ := (isOfFinOrder_of_finite (⟨f g, ⟨g, rfl⟩⟩ : R)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by simpa using congrArg R.subtype hpow⟩

noncomputable instance mo368474_ratClosureAlgebra : Algebra ℚ (AlgebraicClosure ℚ) :=
  AlgebraicClosure.instAlgebra ℚ

abbrev mo368474_Qbar := AlgebraicClosure ℚ
abbrev mo368474_G := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ


lemma mo368474_normal_closure (K : Type) [Field K] :
    Normal K (AlgebraicClosure K) :=
  IsAlgClosure.normal K (AlgebraicClosure K)

def mo368474_local_conjugates : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :=
  {g | ∃ (p : ℕ) (hp : Fact p.Prime) (a : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
      (b : @Field.absoluteGaloisGroup (@Padic p hp) _),
      a * (show mo368474_G from @restrictAbsoluteGalois ℚ (@Padic p hp) _ _ _ b) * a⁻¹ = g}

open scoped Matrix.Norms.Elementwise

lemma mo368474_sum_norm_le [Fact (Nat.Prime 2)] {ι : Type} (s : Finset ι) (a : ι → ℚ_[2])
    (r : ℝ) (hr : 0 ≤ r) (ha : ∀ i ∈ s, ‖a i‖ ≤ r) :
    ‖∑ i ∈ s, a i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (ha _ (Finset.mem_insert_self _ _))
        (ih fun j hj => ha j (Finset.mem_insert_of_mem hj)))

lemma mo368474_matrix_add_norm_le [Fact (Nat.Prime 2)] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℚ_[2]) :
    ‖A + B‖ ≤ max ‖A‖ ‖B‖ := by
  apply (Matrix.norm_le_iff (le_max_of_le_left (norm_nonneg A))).2
  intro i j
  change ‖A i j + B i j‖ ≤ _
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max
      ((Matrix.norm_le_iff (norm_nonneg A)).1 le_rfl i j)
      ((Matrix.norm_le_iff (norm_nonneg B)).1 le_rfl i j))

lemma mo368474_matrix_mul_norm_le [Fact (Nat.Prime 2)] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℚ_[2]) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hr : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply (Matrix.norm_le_iff hr).2
  intro i j
  rw [Matrix.mul_apply]
  apply mo368474_sum_norm_le _ _ _ hr
  intro k _
  rw [norm_mul]
  exact mul_le_mul
    ((Matrix.norm_le_iff (norm_nonneg A)).1 le_rfl i k)
    ((Matrix.norm_le_iff (norm_nonneg B)).1 le_rfl k j)
    (norm_nonneg _) (norm_nonneg _)

lemma mo368474_matrix_nsmul_norm_le [Fact (Nat.Prime 2)] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ_[2]) (m : ℕ) :
    ‖m • B‖ ≤ ‖B‖ := by
  induction m with
  | zero => simpa using norm_nonneg B
  | succ m ih =>
    rw [succ_nsmul]
    exact (mo368474_matrix_add_norm_le _ _).trans
      (by simp only [max_le_iff, le_refl, ih, and_self])

lemma mo368474_matrix_linearization [Fact (Nat.Prime 2)] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℚ_[2]) (hB : ‖B‖ ≤ 1) (m : ℕ) :
    ‖(1 + B)^m - 1 - m • B‖ ≤ ‖B‖ * ‖B‖ := by
  induction m with
  | zero => simpa using mul_nonneg (norm_nonneg B) (norm_nonneg B)
  | succ m ih =>
    let C := (1 + B)^m - 1 - m • B
    have hc : ‖C‖ ≤ ‖B‖ * ‖B‖ := ih
    have he : (1 + B)^(m + 1) - 1 - (m + 1) • B = C + (m • B) * B + C * B := by
      rw [pow_succ, succ_nsmul]
      dsimp [C]
      noncomm_ring
    rw [he]
    apply (mo368474_matrix_add_norm_le _ _).trans
    refine max_le ((mo368474_matrix_add_norm_le _ _).trans (max_le hc ?_)) ?_
    · exact (mo368474_matrix_mul_norm_le _ _).trans
        (mul_le_mul_of_nonneg_right (mo368474_matrix_nsmul_norm_le B m) (norm_nonneg B))
    · exact (mo368474_matrix_mul_norm_le _ _).trans
        ((mul_le_mul_of_nonneg_right hc (norm_nonneg B)).trans (mul_le_of_le_one_right
          (mul_nonneg (norm_nonneg B) (norm_nonneg B)) hB))

lemma mo368474_padic_norm_odd [Fact (Nat.Prime 2)] {m : ℕ} (hm : ¬ Even m) :
    ‖(m : ℚ_[2])‖ = 1 :=
  Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp hm))

lemma mo368474_matrix_eq_one_of_small_pow [Fact (Nat.Prime 2)] {n : ℕ}
    {m : ℕ} (hm : 0 < m) (A : Matrix (Fin n) (Fin n) ℚ_[2])
    (hA : ‖A - 1‖ < 1 / 2) (hp : A^m = 1) :
    A = 1 := by
  induction m using Nat.strong_induction_on generalizing A with
  | h m ih =>
    by_contra hne
    let B := A - 1
    have hAB : 1 + B = A := by
      dsimp [B]
      abel
    have hpos : 0 < ‖B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hB : ‖B‖ ≤ 1 := by
      change ‖B‖ < 1 / 2 at hA
      linarith
    have hcoeff (k : ℕ) (hk : A^k = 1) : ‖(k : ℚ_[2])‖ ≤ ‖B‖ := by
      have hh := mo368474_matrix_linearization B hB k
      rw [hAB, hk, sub_self, zero_sub, norm_neg] at hh
      rw [← Nat.cast_smul_eq_nsmul ℚ_[2], norm_smul] at hh
      exact le_of_mul_le_mul_right hh hpos
    have hnear (k : ℕ) : ‖A^k - 1‖ ≤ ‖B‖ := by
      let C := (1 + B)^k - 1 - k • B
      have hce : A^k - 1 = C + k • B := by
        dsimp [C]
        rw [hAB, sub_add_cancel]
      rw [hce]
      exact (mo368474_matrix_add_norm_le _ _).trans
        (max_le ((mo368474_matrix_linearization B hB k).trans
          (mul_le_of_le_one_right (norm_nonneg _) hB))
          (mo368474_matrix_nsmul_norm_le B k))
    by_cases he : Even m
    · obtain ⟨k, hk⟩ := he
      have hsq : A^2 = 1 := by
        apply ih k (by omega) (by omega)
        · exact (hnear 2).trans_lt hA
        · rw [← pow_mul, two_mul, ← hk]
          exact hp
      have h := hcoeff 2 hsq
      have ht : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
        simpa using (Padic.norm_p (p := 2))
      rw [show ((2 : ℕ) : ℚ_[2]) = 2 by norm_num, ht] at h
      exact (not_lt_of_ge h) hA
    · have h := hcoeff m hp
      rw [mo368474_padic_norm_odd he] at h
      linarith

lemma mo368474_matrix_torsion_neighborhood [Fact (Nat.Prime 2)] (n : ℕ) :
    ∃ U : Set (GL (Fin n) ℚ_[2]),
      IsOpen U ∧ 1 ∈ U ∧ ∀ x ∈ U, IsOfFinOrder x → x = 1 := by
  refine ⟨{x | ‖(x : Matrix (Fin n) (Fin n) ℚ_[2]) - 1‖ < 1 / 2}, ?_, ?_, ?_⟩
  · apply isOpen_lt _ continuous_const
    fun_prop
  · simp
  · intro x hx ht
    obtain ⟨m, hm, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
    apply Units.ext
    apply mo368474_matrix_eq_one_of_small_pow hm _ hx
    simpa using congrArg (fun y : GL (Fin n) ℚ_[2] => (y : Matrix (Fin n) (Fin n) ℚ_[2])) hp

open IsDedekindDomain NumberField UniformSpace
open scoped NumberField Pointwise

namespace Mo368474

lemma valuation_invariant {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom w.asIdeal = w.asIdeal) :
    ∀ x : L, w.valuation L (σ x) = w.valuation L x := by
  let e := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let M : Ideal (𝓞 L) ≃* Ideal (𝓞 L) :=
    { toFun := Ideal.map e.toRingHom
      invFun := Ideal.map e.symm.toRingHom
      left_inv := by intro I; rw [Ideal.map_map]; simp
      right_inv := by intro I; rw [Ideal.map_map]; simp
      map_mul' := Ideal.map_mul e.toRingHom }
  have hM : M w.asIdeal = w.asIdeal := hσ
  have intAux (z : 𝓞 L) : w.intValuation (e z) = w.intValuation z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [w.intValuation_eq_exp_neg_multiplicity (by simpa using hz),
      w.intValuation_eq_exp_neg_multiplicity hz]
    have hspan : M (Ideal.span {z}) = Ideal.span {e z} := by
      change Ideal.map e.toRingHom (Ideal.span {z}) = _
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    have hmul := multiplicity_map_eq M
      (a := w.asIdeal) (b := Ideal.span {z})
    rw [hM, hspan] at hmul
    rw [hmul]
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 L) x
  have he (z : 𝓞 L) :
      σ (algebraMap (𝓞 L) L z) = algebraMap (𝓞 L) L (e z) := rfl
  rw [map_div₀, he, he, map_div₀, map_div₀]
  simp only [w.valuation_of_algebraMap, intAux]

lemma continuous_of_valuation_eq {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L))
    (e : WithVal (w.valuation L) ≃+* WithVal (w.valuation L))
    (he : ∀ x, w.valuation L ((WithVal.equiv _) (e x)) =
      w.valuation L ((WithVal.equiv _) x)) :
    Continuous e := by
  apply continuous_of_continuousAt_zero e
  change Filter.Tendsto _ _ (nhds (e 0))
  rw [map_zero]
  let basis := Valued.hasBasis_nhds_zero (WithVal (w.valuation L)) (WithZero (Multiplicative ℤ))
  apply (basis.tendsto_iff basis).mpr
  intro γ _
  refine ⟨γ, trivial, fun x hx => ?_⟩
  have hh : Valued.v (e x) = Valued.v x := he x
  change Valued.v.restrict (e x) < ↑γ
  have hr : Valued.v.restrict (e x) = Valued.v.restrict x :=
    (Valuation.restrict_inj _).mpr hh
  rw [hr]
  exact hx

lemma local_conjugate_of_overfield
    (L : IntermediateField ℚ mo368474_Qbar) [FiniteDimensional ℚ L] [Normal ℚ L]
    (σ : L ≃ₐ[ℚ] L) (p : ℕ) [Fact p.Prime]
    (C : Type) [Field C] [IsAlgClosed C] [Algebra ℚ C] [Algebra ℚ_[p] C]
    [IsScalarTower ℚ ℚ_[p] C]
    (i : L →ₐ[ℚ] C) (τ : C ≃ₐ[ℚ_[p]] C)
    (hi : ∀ x : L, τ (i x) = i (σ x)) :
    ∃ (a : mo368474_G) (b : Field.absoluteGaloisGroup ℚ_[p]),
      ∀ x : L,
        (a * (show mo368474_G from restrictAbsoluteGalois ℚ ℚ_[p] b) * a⁻¹)
          (x : mo368474_Qbar) = (σ x : mo368474_Qbar) := by
  letI : Normal ℚ mo368474_Qbar := mo368474_normal_closure ℚ
  let P := AlgebraicClosure ℚ_[p]
  letI : Normal ℚ_[p] P := IsAlgClosure.normal ℚ_[p] (AlgebraicClosure ℚ_[p])
  let k : P →ₐ[ℚ_[p]] C := IsAlgClosed.lift
  letI : Algebra P C := k.toRingHom.toAlgebra
  letI : IsScalarTower ℚ_[p] P C := IsScalarTower.of_algebraMap_eq' k.comp_algebraMap.symm
  let b := τ.restrictNormal P
  let e : mo368474_Qbar →ₐ[ℚ] P := IsAlgClosed.lift
  let j := (k.restrictScalars ℚ).comp e
  let jL := j.comp L.val
  letI : Algebra L C := jL.toRingHom.toAlgebra
  letI : IsScalarTower ℚ L C := IsScalarTower.of_algebraMap_eq' jL.comp_algebraMap.symm
  let c := i.restrictNormal L
  let c' := AlgEquiv.ofBijective c c.bijective
  let a := c'.liftNormal mo368474_Qbar
  have ha (x : L) : j (a (x : mo368474_Qbar)) = i x := by
    have hc := i.restrictNormal_commutes L x
    have hd := c'.liftNormal_commutes mo368474_Qbar x
    change j ((c x : L) : mo368474_Qbar) = i x at hc
    change a (x : mo368474_Qbar) = (c x : mo368474_Qbar) at hd
    rw [hd, hc]
  have hb (x : P) : k (b x) = τ (k x) :=
    τ.restrictNormal_commutes P x
  let b' : Field.absoluteGaloisGroup ℚ_[p] := b
  let r : mo368474_G := restrictAbsoluteGalois ℚ ℚ_[p] b'
  have hres (x : mo368474_Qbar) : e (r x) = b (e x) := by
    letI : Algebra mo368474_Qbar P := e.toRingHom.toAlgebra
    letI : IsScalarTower ℚ mo368474_Qbar P := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
    exact (b.restrictScalars ℚ).restrictNormal_commutes mo368474_Qbar x
  have hres' (x : mo368474_Qbar) : j (r x) = τ (j x) := by
    change k (e (r x)) = τ (k (e x))
    rw [hres, hb]
  refine ⟨a⁻¹, b', fun x => ?_⟩
  apply a.injective
  apply j.injective
  change j (a ((a⁻¹ * r * a) (x : mo368474_Qbar))) = j (a (σ x : mo368474_Qbar))
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply]
  have hcancel (y : mo368474_Qbar) : a ((a⁻¹ : mo368474_G) y) = y := a.apply_symm_apply y
  rw [hcancel, hres', ha, ha, hi]

lemma algebraic_lift_of_prime_stabilizer
    (L : IntermediateField ℚ mo368474_Qbar) [NumberField L] [Normal ℚ L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hσ : Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom w.asIdeal = w.asIdeal) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (a : mo368474_G)
      (b : @Field.absoluteGaloisGroup (@Padic p hp) _),
      ∀ x : L,
        (a * (show mo368474_G from @restrictAbsoluteGalois ℚ (@Padic p hp) _ _ _ b) * a⁻¹) (x : mo368474_Qbar) =
          (σ x : mo368474_Qbar) := by
  let v : HeightOneSpectrum ℤ := w.under ℤ
  let p := (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let hp : Fact p.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
  letI : Fact p.Prime := hp
  haveI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let s := ((WithVal.equiv (w.valuation L)).trans σ.toRingEquiv).trans
    (WithVal.equiv (w.valuation L)).symm
  have hs : Continuous s := continuous_of_valuation_eq w s
    (fun x => valuation_invariant w σ hσ ((WithVal.equiv _) x))
  have hs' : Continuous s.symm := continuous_of_valuation_eq w s.symm (fun x => by
    have hh := valuation_invariant w σ hσ ((WithVal.equiv _) (s.symm x))
    change w.valuation L ((WithVal.equiv _) (s (s.symm x))) =
      w.valuation L ((WithVal.equiv _) (s.symm x)) at hh
    simpa only [s.apply_symm_apply] using hh.symm)
  let F := (w.valuation L).Completion
  let S : F ≃+* F := Completion.mapRingEquiv s hs hs'
  have hS (x : WithVal (w.valuation L)) : S x = (s x : F) :=
    Completion.map_coe (uniformContinuous_of_continuousAt_zero s hs.continuousAt) x
  have hcS : Continuous S := Completion.continuous_map
  let q : WithVal (v.valuation ℚ) →+* WithVal (w.valuation L) := algebraMap _ _
  have hq : Continuous q := (v.uniformContinuous_algebraMap_liesOver ℚ L w).continuous
  let Q : (v.valuation ℚ).Completion →+* F := Completion.mapRingHom q hq
  have hcQ : Continuous Q := Completion.continuous_map
  have hSq (x : (v.valuation ℚ).Completion) : S (Q x) = Q x := by
    refine Completion.induction_on x (isClosed_eq (hcS.comp hcQ) hcQ) ?_
    intro r
    rw [show Q r = (q r : F) from Completion.mapRingHom_coe hq r, hS]
    congr 1
    change (WithVal.equiv _).symm (σ (algebraMap ℚ L ((WithVal.equiv _) r))) =
      (WithVal.equiv _).symm (algebraMap ℚ L ((WithVal.equiv _) r))
    rw [σ.commutes]
  let qPad : ℚ_[p] →+* F :=
    Q.comp ((HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom.comp
      (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingHom)
  letI : Algebra ℚ_[p] F := qPad.toAlgebra
  haveI : IsScalarTower ℚ ℚ_[p] F :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

  let C := AlgebraicClosure F
  let T := IsAlgClosure.equivOfEquiv C C S
  have hT (x : F) : T (algebraMap F C x) = algebraMap F C (S x) :=
    IsAlgClosure.equivOfEquiv_algebraMap C C S x
  let τ : C ≃ₐ[ℚ_[p]] C :=
    { T with
      commutes' := fun r => by
        rw [IsScalarTower.algebraMap_apply ℚ_[p] F C]
        change T (algebraMap F C (algebraMap ℚ_[p] F r)) = _
        rw [hT]
        exact congrArg (algebraMap F C) (hSq _) }
  let i : L →ₐ[ℚ] C := (IsScalarTower.toAlgHom ℚ F C).comp (IsScalarTower.toAlgHom ℚ L F)
  have hi (x : L) : τ (i x) = i (σ x) := by
    change T (algebraMap F C (algebraMap L F x)) =
      algebraMap F C (algebraMap L F (σ x))
    rw [hT]
    exact congrArg (algebraMap F C) (hS ((WithVal.equiv (w.valuation L)).symm x))
  obtain ⟨a, b, hab⟩ := local_conjugate_of_overfield L σ p C i τ hi
  exact ⟨p, hp, a, b, hab⟩

end Mo368474

lemma Mo368474.fixing_of_stabilizing
    (E L : IntermediateField ℚ mo368474_Qbar)
    [NumberField L] [Normal ℚ L] (hEL : E ≤ L)
    (hlocal : ∀ g ∈ mo368474_local_conjugates, g ∈ E.fixingSubgroup → g ∈ L.fixingSubgroup)
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L)
    (hw : Ideal.map (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom w.asIdeal = w.asIdeal)
    (hσ : ∀ x : E, σ (IntermediateField.inclusion hEL x) = IntermediateField.inclusion hEL x) :
    σ = 1 := by
  obtain ⟨p, hp, a, b, hab⟩ := Mo368474.algebraic_lift_of_prime_stabilizer L w σ hw
  let g : mo368474_G := a *
    (show mo368474_G from @restrictAbsoluteGalois ℚ (@Padic p hp) _ _ _ b) * a⁻¹
  have hg : g ∈ mo368474_local_conjugates := ⟨p, hp, a, b, rfl⟩
  have hgE : g ∈ E.fixingSubgroup := by
    intro x
    have hh := hab (IntermediateField.inclusion hEL x)
    exact hh.trans (congrArg Subtype.val (hσ x))
  have hgL := hlocal g hg hgE
  ext x
  exact (hab x).symm.trans (hgL x)

lemma Mo368474.two_lifts_of_trivial_stabilizers
    {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    [IsScalarTower ℚ E L] [FiniteDimensional E L] [IsGalois E L]
    (hd : 1 < Module.finrank E L)
    (ht : ∀ w : HeightOneSpectrum (𝓞 L), MulAction.stabilizer (L ≃ₐ[E] L) w.asIdeal = ⊥)
    (v : HeightOneSpectrum (𝓞 E)) :
    ∃ (w₁ w₂ : HeightOneSpectrum (𝓞 L)), w₁ ≠ w₂ ∧
      Ideal.under (𝓞 E) w₁.asIdeal = v.asIdeal ∧ Ideal.under (𝓞 E) w₂.asIdeal = v.asIdeal ∧
      w₁.asIdeal.absNorm = v.asIdeal.absNorm ∧ w₂.asIdeal.absNorm = v.asIdeal.absNorm := by
  let p := v.asIdeal
  letI : p.IsPrime := v.isPrime
  haveI : p.IsMaximal := v.isMaximal
  let G := L ≃ₐ[E] L
  have hc : Nat.card G = Module.finrank E L := IsGalois.card_aut_eq_finrank E L
  have hnonempty : (p.primesOver (𝓞 L)).Nonempty := by
    exact Set.nonempty_iff_ne_empty.mpr (fun h => IsDedekindDomain.primesOver_ncard_ne_zero p (𝓞 L) (by simp [h]))
  have hprime (P : Ideal (𝓞 L)) (hP : P ∈ p.primesOver (𝓞 L)) :
      P.IsPrime := hP.1
  have hne (P : Ideal (𝓞 L)) (hP : P ∈ p.primesOver (𝓞 L)) : P ≠ ⊥ :=
    Ideal.ne_bot_of_mem_primesOver v.ne_bot hP
  have hstab (P : Ideal (𝓞 L)) (hP : P ∈ p.primesOver (𝓞 L)) :
      Nat.card (MulAction.stabilizer G P) = 1 := by
    rw [ht ⟨P, hprime P hP, hne P hP⟩]
    simp
  obtain ⟨P, hP⟩ := hnonempty
  haveI := hprime P hP
  haveI : P.LiesOver p := hP.2
  have hinertia : Nat.card (Ideal.inertia G P) = 1 := by
    apply (Subgroup.eq_bot_iff_card _).mp
    have hh := ht ⟨P, hprime P hP, hne P hP⟩
    have hle : Ideal.inertia G P ≤ ⊥ := hh ▸ Ideal.inertia_le_stabilizer (M := G) P
    exact le_bot_iff.mp hle
  have hfd : p.inertiaDegIn (𝓞 L) = 1 := by
    have hh := Ideal.card_stabilizer_eq (G := G) p P
    rw [hstab P hP] at hh
    exact Nat.eq_one_of_mul_eq_one_left hh.symm
  have hdeg (Q : Ideal (𝓞 L)) (hQ : Q ∈ p.primesOver (𝓞 L)) : Q.inertiaDeg (𝓞 E) = 1 := by
    letI := hprime Q hQ
    letI : Q.LiesOver p := hQ.2
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg p Q G]
    exact hfd
  have hn := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := G) p P
  rw [hinertia, hdeg P hP, mul_one, mul_one, hc] at hn
  have hex : ∃ Q ∈ p.primesOver (𝓞 L), Q ≠ P := by
    by_contra h
    push Not at h
    have hsub : p.primesOver (𝓞 L) ⊆ {P} := fun Q hQ => h Q hQ
    have h₁ := Set.ncard_le_ncard hsub (Set.finite_singleton P)
    rw [Set.ncard_singleton, hn] at h₁
    omega
  obtain ⟨Q, hQ, hQP⟩ := hex
  have hnorm (Q : Ideal (𝓞 L)) (hQ : Q ∈ p.primesOver (𝓞 L)) :
      Q.absNorm = p.absNorm := by
    letI := hprime Q hQ
    letI : Q.LiesOver p := hQ.2
    letI : Q.IsMaximal := (⟨Q, hprime Q hQ, hne Q hQ⟩ : HeightOneSpectrum (𝓞 L)).isMaximal
    rw [← Ideal.absNorm_relNorm (𝓞 E) (𝓞 L) Q, Ideal.relNorm_eq_pow_of_isMaximal Q p,
      hdeg Q hQ, pow_one]
  refine ⟨⟨P, hprime P hP, hne P hP⟩, ⟨Q, hprime Q hQ, hne Q hQ⟩,
    fun he => hQP (congrArg HeightOneSpectrum.asIdeal he).symm, ?_, ?_, hnorm P hP, hnorm Q hQ⟩
  · exact (Ideal.LiesOver.over (P := P) (p := p)).symm
  · letI : Q.LiesOver p := hQ.2
    exact (Ideal.LiesOver.over (P := Q) (p := p)).symm

lemma Mo368474.zeta_poles_incompatible
    {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (h : ∀ᶠ (s : ℝ) in nhdsWithin 1 (Set.Ioi 1),
      ((NumberField.dedekindZeta E (s : ℂ)).re)^2 ≤ (NumberField.dedekindZeta L (s : ℂ)).re) :
    False := by
  let f := nhdsWithin (1 : ℝ) (Set.Ioi 1)
  have he (K : Type) [Field K] [NumberField K] :
      Filter.Tendsto (fun s : ℝ => (s - 1) * (NumberField.dedekindZeta K (s : ℂ)).re) f
        (nhds (NumberField.dedekindZeta_residue K)) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp
      (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    simpa [Function.comp_def, Complex.mul_re, Complex.sub_re, Complex.sub_im] using hh
  have hz : Filter.Tendsto (fun s : ℝ => s - 1) f (nhds 0) := by
    have hh : Filter.Tendsto (fun s : ℝ => s - 1) (nhds 1) (nhds (1 - 1)) :=
      (continuous_id.sub continuous_const).continuousAt
    simpa [f] using hh.mono_left nhdsWithin_le_nhds
  have hlim := le_of_tendsto_of_tendsto ((he E).pow 2) (hz.mul (he L)) (by
    filter_upwards [h] with s hs
    calc
      ((s - 1) * (NumberField.dedekindZeta E (s : ℂ)).re)^2 =
          (s - 1)^2 * ((NumberField.dedekindZeta E (s : ℂ)).re)^2 := mul_pow _ _ _
      _ ≤ (s - 1)^2 * (NumberField.dedekindZeta L (s : ℂ)).re :=
        mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = (s - 1) * ((s - 1) * (NumberField.dedekindZeta L (s : ℂ)).re) := by ring)
  simpa using (not_le_of_gt (pow_pos (NumberField.dedekindZeta_residue_pos E) 2))
    (hlim.trans_eq (zero_mul _))

open UniqueFactorizationMonoid

lemma Mo368474.norm_embedding_of_prime_map
    {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (j : Sum (HeightOneSpectrum (𝓞 E)) (HeightOneSpectrum (𝓞 E)) → HeightOneSpectrum (𝓞 L))
    (hj : Function.Injective j)
    (hjN : ∀ v, (j v).asIdeal.absNorm = (v.elim id id).asIdeal.absNorm) :
    ∃ F : {I : Ideal (𝓞 E) // I ≠ ⊥} × {I : Ideal (𝓞 E) // I ≠ ⊥} →
      {I : Ideal (𝓞 L) // I ≠ ⊥}, Function.Injective F ∧
        ∀ x, (F x).1.absNorm = x.1.1.absNorm * x.2.1.absNorm := by
  classical
  let facts : {I : Ideal (𝓞 E) // I ≠ ⊥} → Multiset (HeightOneSpectrum (𝓞 E)) :=
    fun I => (normalizedFactors I.1).pmap
      (fun p hp => HeightOneSpectrum.ofPrime (prime_of_normalized_factor p hp))
      (fun _ hp => hp)
  have hfacts (I : {I : Ideal (𝓞 E) // I ≠ ⊥}) :
      ((facts I).map HeightOneSpectrum.asIdeal).prod = I.1 := by
    change ((Multiset.pmap _ _ _).map _).prod = I.1
    rw [Multiset.map_pmap]
    simp only [HeightOneSpectrum.ofPrime_asIdeal, Multiset.pmap_eq_map]
    change ((normalizedFactors I.1).map id).prod = I.1
    rw [Multiset.map_id]
    exact Ideal.prod_normalizedFactors_eq_self I.2
  let combined (x : {I : Ideal (𝓞 E) // I ≠ ⊥} × {I : Ideal (𝓞 E) // I ≠ ⊥}) :=
    ((facts x.1).map Sum.inl + (facts x.2).map Sum.inr).map j
  let F' (x : {I : Ideal (𝓞 E) // I ≠ ⊥} × {I : Ideal (𝓞 E) // I ≠ ⊥}) :=
    ((combined x).map HeightOneSpectrum.asIdeal).prod
  have hn' (s : Multiset (HeightOneSpectrum (𝓞 L))) :
      (s.map HeightOneSpectrum.asIdeal).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro hI
    obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hI
    exact v.ne_bot hv
  let F x := (⟨F' x, hn' (combined x)⟩ : {I : Ideal (𝓞 L) // I ≠ ⊥})
  have hnormfac (s : Multiset (HeightOneSpectrum (𝓞 L))) :
      normalizedFactors ((s.map HeightOneSpectrum.asIdeal).prod) = s.map HeightOneSpectrum.asIdeal := by
    apply normalizedFactors_prod_of_prime
    intro I hI
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hI
    exact v.irreducible.prime
  refine ⟨F, ?_, ?_⟩
  · intro x y heq
    have hh := congrArg (fun I : {I : Ideal (𝓞 L) // I ≠ ⊥} => normalizedFactors I.1) heq
    change normalizedFactors (F' x) = normalizedFactors (F' y) at hh
    dsimp only [F'] at hh
    rw [hnormfac, hnormfac] at hh
    have hjj : Function.Injective (HeightOneSpectrum.asIdeal :
        HeightOneSpectrum (𝓞 L) → Ideal (𝓞 L)) := fun _ _ h => HeightOneSpectrum.ext h
    have hxy := (Multiset.map_injective hj) ((Multiset.map_injective hjj) hh)
    have hleft := congrArg (Multiset.filterMap (Sum.elim some (fun _ => none))) hxy
    have hright := congrArg (Multiset.filterMap (Sum.elim (fun _ => none) some)) hxy
    have hnone (s : Multiset (HeightOneSpectrum (𝓞 E))) :
        s.filterMap (fun _ => (none : Option (HeightOneSpectrum (𝓞 E)))) = 0 := by
      induction s using Multiset.induction_on with
      | empty => rfl
      | cons a t ih => simpa [ih]
    have hf1 : facts x.1 = facts y.1 := by
      simpa [Multiset.filterMap_map, Function.comp_def, hnone] using hleft
    have hf2 : facts x.2 = facts y.2 := by
      simpa [Multiset.filterMap_map, Function.comp_def, hnone] using hright
    apply Prod.ext
    · exact Subtype.ext ((hfacts x.1).symm.trans (hf1 ▸ hfacts y.1))
    · exact Subtype.ext ((hfacts x.2).symm.trans (hf2 ▸ hfacts y.2))
  · intro x
    change Ideal.absNorm (F' x) = _
    rw [← hfacts x.1, ← hfacts x.2]
    simp only [F', combined, Multiset.map_map, Multiset.map_add, Multiset.prod_add, map_mul,
      map_multiset_prod, Function.comp_def, hjN, Sum.elim_inl, Sum.elim_inr, id_eq]

open scoped ENNReal

abbrev Mo368474.NonzeroIdeals (K : Type) [Field K] := {I : Ideal (𝓞 K) // I ≠ ⊥}

lemma Mo368474.zeta_eq_ideal_sum (K : Type) [Field K] [NumberField K]
    (s : ℝ) (hz : NumberField.dedekindZeta K (s : ℂ) ≠ 0) :
    0 ≤ (NumberField.dedekindZeta K (s : ℂ)).re ∧
    ENNReal.ofReal (NumberField.dedekindZeta K (s : ℂ)).re =
      ∑' I : Mo368474.NonzeroIdeals K, ENNReal.ofReal ((I.1.absNorm : ℝ) ^ (-s)) := by
  classical
  let c : ℕ → ℂ := fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ)
  have hc : Summable (LSeries.term c (s : ℂ)) := by
    by_contra h
    exact hz (tsum_eq_zero_of_not_summable h)
  let a : ℕ → ℝ := fun n => (LSeries.term c (s : ℂ) n).re
  have ha (n : ℕ) :
      a n = if n = 0 then 0 else
        (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ) * (n : ℝ) ^ (-s) := by
    by_cases hn : n = 0
    · simp [hn, a, LSeries.term]
    · have hpos : (0 : ℝ) ≤ n := by positivity
      rw [if_neg hn]
      change (LSeries.term c (s : ℂ) n).re = _
      rw [LSeries.term, if_neg hn]
      dsimp only [c]
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow hpos, ← Complex.ofReal_natCast,
        ← Complex.ofReal_div, Complex.ofReal_re, div_eq_mul_inv, Real.rpow_neg hpos]
  have hnonneg (n : ℕ) : 0 ≤ a n := by rw [ha]; split <;> positivity
  have hsum : HasSum a (NumberField.dedekindZeta K (s : ℂ)).re :=
    Complex.reCLM.hasSum hc.hasSum
  refine ⟨hsum.tsum_eq ▸ tsum_nonneg hnonneg, ?_⟩
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnonneg hsum.summable]
  let ι (n : ℕ) := {I : Mo368474.NonzeroIdeals K // I.1.absNorm = n}
  let e : (Σ n, ι n) ≃ Mo368474.NonzeroIdeals K :=
    Equiv.sigmaFiberEquiv (fun I : Mo368474.NonzeroIdeals K => I.1.absNorm)
  rw [← e.tsum_eq]
  rw [ENNReal.tsum_sigma (fun n (I : ι n) => ENNReal.ofReal
    (((e ⟨n, I⟩).1.absNorm : ℝ) ^ (-s)))]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    haveI : IsEmpty (ι 0) := ⟨fun I => I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    simp [ha]
  · let e' : ι n ≃ {I : Ideal (𝓞 K) // I.absNorm = n} :=
      { toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, fun h => hn (by simpa [h] using I.2.symm)⟩, I.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    haveI : Finite {I : Ideal (𝓞 K) // I.absNorm = n} :=
      (Ideal.finite_setOf_absNorm_eq n).to_subtype
    letI := Fintype.ofFinite {I : Ideal (𝓞 K) // I.absNorm = n}
    letI := Fintype.ofEquiv _ e'.symm
    rw [ha, if_neg hn, ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast, Nat.card_eq_fintype_card]
    rw [tsum_fintype]
    simp only [show ∀ I : ι n, (e ⟨n, I⟩).1.absNorm = n from fun I => I.2,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_congr e']

lemma Mo368474.zeta_ge_square_of_norm_embedding
    {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L]
    (F : Mo368474.NonzeroIdeals E × Mo368474.NonzeroIdeals E → Mo368474.NonzeroIdeals L)
    (hi : Function.Injective F)
    (hN : ∀ x, (F x).1.absNorm = x.1.1.absNorm * x.2.1.absNorm) :
    ∀ᶠ (s : ℝ) in nhdsWithin 1 (Set.Ioi 1),
      ((NumberField.dedekindZeta E (s : ℂ)).re)^2 ≤ (NumberField.dedekindZeta L (s : ℂ)).re := by
  have h_eventually (K : Type) [Field K] [NumberField K] :
      ∀ᶠ (s : ℝ) in nhdsWithin 1 (Set.Ioi 1), NumberField.dedekindZeta K (s : ℂ) ≠ 0 := by
    have hne : (↑(NumberField.dedekindZeta_residue K) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero K)
    have h := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually
      (isClosed_singleton.isOpen_compl.mem_nhds (show _ ∈ ({0} : Set ℂ)ᶜ from hne))
    filter_upwards [h] with s hs
    intro hz
    exact hs (by simp [hz])
  filter_upwards [h_eventually E, h_eventually L] with s hsE hsL
  obtain ⟨hnE, hE⟩ := Mo368474.zeta_eq_ideal_sum E s hsE
  obtain ⟨hnL, hL⟩ := Mo368474.zeta_eq_ideal_sum L s hsL
  apply (ENNReal.ofReal_le_ofReal_iff hnL).mp
  rw [ENNReal.ofReal_pow hnE, hE, hL, pow_two]
  let w (I : Mo368474.NonzeroIdeals E) := ENNReal.ofReal ((I.1.absNorm : ℝ) ^ (-s))
  have hp : (∑' I, w I) * (∑' I, w I) =
      ∑' x : Mo368474.NonzeroIdeals E × Mo368474.NonzeroIdeals E, w x.1 * w x.2 := by
    rw [ENNReal.tsum_prod (f := fun x y => w x * w y)]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  change (∑' I, w I) * (∑' I, w I) ≤ _
  rw [hp]
  refine Summable.tsum_le_tsum_of_inj F hi (fun _ _ => zero_le) (fun x => ?_)
    ENNReal.summable ENNReal.summable
  change w x.1 * w x.2 ≤ ENNReal.ofReal ((((F x).1.absNorm : ℕ) : ℝ) ^ (-s))
  rw [hN, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity)]

lemma Mo368474.zeta_no_two_lifts
    {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L]
    (h : ∀ v : HeightOneSpectrum (𝓞 E),
      ∃ (w₁ w₂ : HeightOneSpectrum (𝓞 L)), w₁ ≠ w₂ ∧
        Ideal.under (𝓞 E) w₁.asIdeal = v.asIdeal ∧ Ideal.under (𝓞 E) w₂.asIdeal = v.asIdeal ∧
        w₁.asIdeal.absNorm = v.asIdeal.absNorm ∧ w₂.asIdeal.absNorm = v.asIdeal.absNorm) :
    False := by
  classical
  choose l r hne hl hr hnl hnr using h
  let j : Sum (HeightOneSpectrum (𝓞 E)) (HeightOneSpectrum (𝓞 E)) → HeightOneSpectrum (𝓞 L) :=
    Sum.elim l r
  have hjv (x) : Ideal.under (𝓞 E) (j x).asIdeal = (x.elim id id).asIdeal := by
    cases x with
    | inl v => exact hl v
    | inr v => exact hr v
  have hinj : Function.Injective j := by
    intro x y heq
    have hh := congrArg (fun w : HeightOneSpectrum (𝓞 L) => Ideal.under (𝓞 E) w.asIdeal) heq
    rw [hjv, hjv] at hh
    have hv := HeightOneSpectrum.ext hh
    cases x <;> cases y <;> dsimp at hv
    · exact congrArg Sum.inl hv
    · exact False.elim (hne _ (hv ▸ heq))
    · exact False.elim (hne _ (hv ▸ heq.symm))
    · exact congrArg Sum.inr hv
  obtain ⟨F, hF, hN⟩ := Mo368474.norm_embedding_of_prime_map j hinj (by
    intro v
    cases v with
    | inl w => exact hnl w
    | inr w => exact hnr w)
  exact Mo368474.zeta_poles_incompatible (Mo368474.zeta_ge_square_of_norm_embedding F hF hN)

lemma mo368474_no_trivial_relative_local_action
    (E L : IntermediateField ℚ mo368474_Qbar)
    (hEf : FiniteDimensional ℚ E) (hLf : FiniteDimensional ℚ L)
    (hEn : Normal ℚ E) (hLn : Normal ℚ L) (hEL : E ≤ L)
    (hlocal : ∀ g ∈ mo368474_local_conjugates, g ∈ E.fixingSubgroup → g ∈ L.fixingSubgroup) :
    E = L := by
  apply le_antisymm hEL
  by_contra hn
  letI : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := hEf }
  letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := hLf }
  let incl := IntermediateField.inclusion hEL
  letI : Algebra E L := incl.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq' incl.comp_algebraMap.symm
  haveI : FiniteDimensional E L := FiniteDimensional.right ℚ E L
  haveI : IsGalois ℚ L := { to_normal := hLn, to_isSeparable := inferInstance }
  haveI : IsGalois E L := IsGalois.tower_top_of_isGalois ℚ E L
  have hd : 1 < Module.finrank E L := by
    by_contra! hle
    have hh := Nat.le_antisymm hle (Module.finrank_pos (R := E) (M := L))
    apply hn
    rw [← IntermediateField.relfinrank_eq_one_iff, IntermediateField.relfinrank_eq_finrank_of_le hEL]
    exact hh
  apply Mo368474.zeta_no_two_lifts (E := E) (L := L)
  apply Mo368474.two_lifts_of_trivial_stabilizers hd
  intro w
  apply le_antisymm _ bot_le
  intro σ hσ
  rw [Subgroup.mem_bot]
  rw [MulAction.mem_stabilizer_iff] at hσ
  have hz := Mo368474.fixing_of_stabilizing E L hEL hlocal
    w (σ.restrictScalars ℚ) hσ (fun x => σ.commutes x)
  ext x
  exact congrArg Subtype.val (DFunLike.congr_fun hz x)

lemma mo368474_finite_relative_reduction
    (n : ℕ) [Fact (Nat.Prime 2)] (f : mo368474_G →* GL (Fin n) ℚ_[2])
    (hf : Continuous f)
    (hloc : ∀ g ∈ mo368474_local_conjugates, IsOfFinOrder (f g))
    (hglobal : ∀ E L : IntermediateField ℚ mo368474_Qbar,
      FiniteDimensional ℚ E → FiniteDimensional ℚ L → Normal ℚ E → Normal ℚ L →
      E ≤ L →
      (∀ g ∈ mo368474_local_conjugates, g ∈ E.fixingSubgroup → g ∈ L.fixingSubgroup) →
      E = L) :
    (Set.range f).Finite := by
  obtain ⟨U, hU, h1, ht⟩ := mo368474_matrix_torsion_neighborhood n
  letI : Normal ℚ (AlgebraicClosure ℚ) := mo368474_normal_closure ℚ
  obtain ⟨E, hEf, hEn, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal ℚ mo368474_Qbar _).mp
      ((hU.preimage hf).mem_nhds (by change f 1 ∈ U; rw [map_one]; exact h1))
  apply mo368474_finite_range_of_open_kernel ℚ f
  apply f.ker.isOpen_of_mem_nhds (g := 1)
  apply Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff ℚ mo368474_Qbar _).mpr
    ⟨E, hEf, le_rfl⟩)
  intro x hx
  by_contra hxf
  have hfx : f x ≠ 1 := hxf
  let V : Set mo368474_G := (E.fixingSubgroup : Set mo368474_G) ∩ f ⁻¹' ({f x}ᶜ)
  have hV : V ∈ nhds (1 : mo368474_G) := by
    refine Filter.inter_mem ((krullTopology_mem_nhds_one_iff ℚ mo368474_Qbar _).mpr
      ⟨E, hEf, le_rfl⟩) ?_
    exact (isClosed_singleton.isOpen_compl.preimage hf).mem_nhds (by change f 1 ≠ f x; rw [map_one]; exact hfx.symm)
  obtain ⟨L, hLf, hLn, hLV⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal ℚ mo368474_Qbar _).mp hV
  letI := hEn
  letI := hLn
  haveI : IsGalois ℚ mo368474_Qbar := { to_normal := inferInstance, to_isSeparable := inferInstance }
  have hEnormal := @IsGalois.fixingSubgroup_normal_of_isGalois ℚ mo368474_Qbar _ _ _ E
    inferInstance { to_normal := hEn, to_isSeparable := inferInstance }
  letI : L.fixingSubgroup.Normal := @IsGalois.fixingSubgroup_normal_of_isGalois ℚ mo368474_Qbar _ _ _ L
    inferInstance { to_normal := hLn, to_isSeparable := inferInstance }
  have hnormal := Subgroup.sup_normal L.fixingSubgroup f.ker
  let M := E.fixingSubgroup ⊓ (L.fixingSubgroup ⊔ f.ker)
  haveI : M.Normal := ⟨fun g hg a =>
    ⟨hEnormal.conj_mem g hg.1 a, hnormal.conj_mem g hg.2 a⟩⟩
  have hMle : L.fixingSubgroup ≤ M :=
    le_inf (fun g hg => (hLV hg).1) le_sup_left
  have hxM : x ∉ M := by
    intro hm
    have hm' : x ∈ L.fixingSubgroup ⊔ f.ker := hm.2
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_right.mp hm'
    have hh := (hLV ha).2
    change f a ≠ f x at hh
    exact hh (by rw [← hab, map_mul, show f b = 1 from hb, mul_one])
  have hlocM : ∀ g ∈ mo368474_local_conjugates, g ∈ E.fixingSubgroup → g ∈ M := by
    intro g hg hgn
    have hk : g ∈ f.ker := ht (f g) (hEU hgn) (hloc g hg)
    exact ⟨hgn, (show f.ker ≤ L.fixingSubgroup ⊔ f.ker from le_sup_right) hk⟩
  let L' := IntermediateField.fixedField M
  have hMopen : IsOpen (M : Set mo368474_G) :=
    M.isOpen_of_mem_nhds (g := 1) ((krullTopology_mem_nhds_one_iff ℚ mo368474_Qbar _).mpr
      ⟨L, hLf, fun g hg => hMle hg⟩)
  have hLfix : L'.fixingSubgroup = M :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨M, M.isClosed_of_isOpen hMopen⟩
  have hLL : L' ≤ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L]
    exact IntermediateField.fixedField_antitone hMle
  have hEL : E ≤ L' := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E]
    exact IntermediateField.fixedField_antitone (inf_le_left : M ≤ E.fixingSubgroup)
  letI := hLf
  have hL'f : FiniteDimensional ℚ L' :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hLL).toLinearMap
      (IntermediateField.inclusion hLL).injective
  have hEq := hglobal E L' hEf hL'f hEn
    (IsGalois.of_fixedField_normal_subgroup M).to_normal
    hEL (by simpa only [hLfix] using hlocM)
  apply hxM
  rw [← hLfix, ← hEq]
  exact hx

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368474.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, f, _, hf, hlocal, hinf⟩ := h 2
  let F : mo368474_G →* GL (Fin n) ℚ_[2] := f
  apply hinf
  refine mo368474_finite_relative_reduction n F hf ?_ mo368474_no_trivial_relative_local_action
  rintro g ⟨p, hp, a, b, rfl⟩
  letI : Fact p.Prime := hp
  let r : mo368474_G := restrictAbsoluteGalois ℚ ℚ_[p] b
  have hb := mo368474_isOfFinOrder_of_finite_range
    (f.comp (restrictAbsoluteGalois ℚ ℚ_[p])) (hlocal p) b
  obtain ⟨m, hm, hpow⟩ := hb.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  have hpow' : (F r) ^ m = 1 := hpow
  change (F (a * r * a⁻¹)) ^ m = 1
  rw [map_mul, map_mul, map_inv]
  let c := (MulAut.conj (F a)).toMonoidHom
  change (c (F r)) ^ m = 1
  rw [← map_pow, hpow', map_one]
