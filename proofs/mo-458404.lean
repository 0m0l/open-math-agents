import OMAStatements.S_mo_458404

open OMA.S_mo_458404
open scoped Manifold ContDiff

namespace OMA.P_mo_458404

lemma sign_mul_natAbs_eq (a : ℤ) : a.sign * (a.natAbs : ℤ) = a := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.ofNat_natAbs_of_nonpos h.le]; ring
  · simp
  · rw [Int.sign_eq_one_of_pos h, Int.natAbs_of_nonneg h.le]; ring

lemma signedWords_eq_deriv_eval (P : Polynomial ℤ) :
    signedWords P = P.derivative.eval 2 := by
  have hterm : ∀ n : ℕ,
      (P.coeff n).sign * (Fintype.card (MarkedWord (P.coeff n) n) : ℤ) =
      P.coeff n * (n : ℤ) * 2 ^ (n - 1) := by
    intro n
    simp only [MarkedWord, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, ← mul_assoc, sign_mul_natAbs_eq]
  unfold signedWords
  simp_rw [hterm]
  have hsub : P.support ⊆ Finset.range (P.natDegree + 1) := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp n hn))
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hdeg : P.derivative.natDegree < P.natDegree ∨ P.natDegree = 0 := by
      by_cases h0 : P.natDegree = 0
      · exact Or.inr h0
      · left
        have := Polynomial.natDegree_derivative_le P
        omega
    rcases hdeg with hlt | hzero
    · rw [Polynomial.eval_eq_sum_range' hlt]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative]
      push_cast
      ring
    · rw [hzero, Finset.range_zero, Finset.sum_empty]
      have hconst : P.derivative = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hzero, Polynomial.derivative_C]
      simp [hconst]
  · intro n _ hn
    have hc : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    simp [hc]

lemma deriv_deriv_delta (P : Polynomial ℤ) :
    deriv (deriv (delta P)) 1 / 2 = ((P.derivative.eval 2 : ℤ) : ℝ) := by
  let q : Polynomial ℝ := P.map (Int.castRingHom ℝ)
  let g : ℝ → ℝ := fun t => t + t⁻¹
  have hdelta_eq : delta P = fun t => q.eval (g t) := rfl
  have hg_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt g (1 - t⁻¹ ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht
    exact (h1.fun_add h2).congr_deriv (by rw [inv_pow]; ring)
  have h1_deriv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (delta P) (q.derivative.eval (g t) * (1 - t⁻¹ ^ 2)) t := by
    intro t ht
    rw [hdelta_eq]
    exact (q.hasDerivAt (g t)).comp t (hg_deriv t ht)
  have hev : deriv (delta P) =ᶠ[nhds (1 : ℝ)]
      fun t => q.derivative.eval (g t) * (1 - t⁻¹ ^ 2) := by
    refine Filter.eventually_of_mem (isOpen_ne.mem_nhds one_ne_zero) ?_
    intro t ht
    exact (h1_deriv t ht).deriv
  have hf1 : HasDerivAt (fun t => q.derivative.eval (g t))
      (q.derivative.derivative.eval (g 1) * (1 - (1 : ℝ)⁻¹ ^ 2)) 1 :=
    (q.derivative.hasDerivAt (g 1)).comp 1 (hg_deriv 1 one_ne_zero)
  have hf2 : HasDerivAt (fun t : ℝ => 1 - t⁻¹ ^ 2) 2 1 := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(1 ^ 2)⁻¹) 1 := hasDerivAt_inv one_ne_zero
    have hpow : HasDerivAt (fun t : ℝ => t⁻¹ ^ 2) (2 * ((1 : ℝ)⁻¹) ^ 1 * (-(1 ^ 2)⁻¹)) 1 :=
      hinv.pow 2
    have hsub := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).fun_sub hpow
    exact hsub.congr_deriv (by norm_num)
  have hprod : HasDerivAt (fun t => q.derivative.eval (g t) * (1 - t⁻¹ ^ 2))
      (q.derivative.eval 2 * 2) 1 := by
    have hm := hf1.fun_mul hf2
    exact hm.congr_deriv (by
      have hg1 : g 1 = 2 := by norm_num [g]
      rw [hg1]
      norm_num)
  have hdd : deriv (deriv (delta P)) 1 = q.derivative.eval 2 * 2 := by
    rw [hev.deriv_eq, hprod.deriv]
  rw [hdd]
  have hcast : q.derivative.eval 2 = ((P.derivative.eval 2 : ℤ) : ℝ) := by
    change (P.map (Int.castRingHom ℝ)).derivative.eval ((Int.castRingHom ℝ) 2) =
      (Int.castRingHom ℝ) (P.derivative.eval 2)
    rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
  rw [hcast]
  ring

lemma normalized_unique {I : Ideal (Polynomial ℤ)} {P Q : Polynomial ℤ}
    (hP : Normalized I P) (hQ : Normalized I Q) : P = Q := by
  have hspan : Ideal.span {P} = Ideal.span {Q} := hP.1.trans hQ.1.symm
  have h1 : P ∣ Q := Ideal.span_singleton_le_span_singleton.mp hspan.ge
  have h2 : Q ∣ P := Ideal.span_singleton_le_span_singleton.mp hspan.le
  rcases associated_of_dvd_dvd h1 h2 with ⟨u, hu⟩
  rcases Polynomial.isUnit_iff.mp u.isUnit with ⟨r, hr, hCr⟩
  have hEq : P * Polynomial.C r = Q := by rw [hCr]; exact hu
  rcases Int.isUnit_iff.mp hr with rfl | rfl
  · simpa using hEq
  · have hneg : Q = -P := by simpa using hEq.symm
    have hbad : Q.eval 2 = -1 := by rw [hneg, Polynomial.eval_neg, hP.2]
    have : (1 : ℤ) = -1 := hQ.2.symm.trans hbad
    norm_num at this

lemma alexander_eq_of_normalized {M : Type} [TopologicalSpace M]
    {K : Circle → M} {P : Polynomial ℤ}
    (hP : Normalized (symmetricIdeal K) P) : alexander K = P := by
  unfold alexander
  have h := finsum_eq_single (fun Q : {Q // Normalized (symmetricIdeal K) Q} => Q.val)
    ⟨P, hP⟩ (by
      intro Q hQ
      exact False.elim (hQ (Subtype.ext (normalized_unique Q.2 hP))))
  simpa using h

lemma part2 (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (_ : SameHomologyAsS3 M)
    (K : Circle → M) (_ : SmoothKnot K) :
    cassonKnot K = (signedWords (alexander K) : ℝ) ∧
    ∀ P, Normalized (symmetricIdeal K) P →
      alexander K = P ∧ cassonKnot K = (signedWords P : ℝ) := by
  have hcass : ∀ Q : Polynomial ℤ,
      deriv (deriv (delta Q)) 1 / 2 = (signedWords Q : ℝ) := by
    intro Q
    rw [deriv_deriv_delta Q, signedWords_eq_deriv_eval Q]
  refine ⟨hcass (alexander K), fun P hP => ?_⟩
  have hA : alexander K = P := alexander_eq_of_normalized hP
  refine ⟨hA, ?_⟩
  unfold cassonKnot
  rw [hA, hcass P]

noncomputable def cPlanePairEquiv : CPlanePair ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := by
  let f : CPlanePair →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun p =>
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![p.ofLp.1.re, p.ofLp.1.im, p.ofLp.2.re, p.ofLp.2.im]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp
      map_smul' := fun r p => by
        ext i; fin_cases i <;> simp }
  let g : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] CPlanePair :=
    { toFun := fun v =>
        WithLp.toLp 2 (⟨v.ofLp 0, v.ofLp 1⟩, ⟨v.ofLp 2, v.ofLp 3⟩)
      map_add' := fun v w => by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp))
      map_smul' := fun r v => by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp)) }
  refine
    { toLinearEquiv := LinearEquiv.ofLinear f g ?_ ?_
      norm_map' := ?_ }
  · ext v i; fin_cases i <;> simp [f, g]
  · apply LinearMap.ext; intro p
    apply WithLp.ofLp_injective 2
    exact Prod.ext (Complex.ext (by simp [f, g]) (by simp [f, g]))
      (Complex.ext (by simp [f, g]) (by simp [f, g]))
  · intro p
    have h1 : ‖f p‖ ^ 2 = p.ofLp.1.re ^ 2 + p.ofLp.1.im ^ 2 + p.ofLp.2.re ^ 2 + p.ofLp.2.im ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [f, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    have h2 : ‖p‖ ^ 2 = p.ofLp.1.re ^ 2 + p.ofLp.1.im ^ 2 + p.ofLp.2.re ^ 2 + p.ofLp.2.im ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    change ‖f p‖ = ‖p‖
    nlinarith [norm_nonneg (f p), norm_nonneg p]

lemma finrank_cPlanePair : Module.finrank ℝ CPlanePair = 3 + 1 := by
  rw [cPlanePairEquiv.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]

noncomputable def diagHom : Circle →* SUtwo where
  toFun u :=
    ⟨!![(u : ℂ), 0; 0, ((u⁻¹ : Circle) : ℂ)], by
      refine ⟨?_, by simp [Matrix.det_fin_two]⟩
      change (!![(u : ℂ), 0; 0, ((u⁻¹ : Circle) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.unitaryGroup (Fin 2) ℂ
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Circle.coe_inv_eq_conj, Complex.mul_conj, Circle.norm_coe]⟩
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma trace_diag_exp (θ : ℝ) :
    Matrix.trace (diagHom (Circle.exp θ)).val = (2 * Real.cos θ : ℝ) := by
  simp only [diagHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  rw [← Circle.exp_neg, Circle.coe_exp, Circle.coe_exp]
  push_cast
  have h1 : Complex.exp (↑θ * Complex.I) + Complex.exp (-↑θ * Complex.I) =
      2 * Complex.cos ↑θ := by
    rw [Complex.cos]
    push_cast
    ring
  rw [h1, ← Complex.ofReal_cos]

lemma infinite_repClasses_of_surj {G : Type} [Group G]
    (φ : G →* Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))
    (hφ : Function.Surjective φ) : Infinite (RepClasses G) := by
  have hmem : (2 * Real.pi : ℝ) ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
    AddSubgroup.mem_zmultiples (2 * Real.pi)
  rcases hφ (Multiplicative.ofAdd ⟨2 * Real.pi, hmem⟩) with ⟨g₀, hg₀⟩
  let scaleHom (θ : ℝ) : Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) →* Circle :=
    { toFun := fun a => Circle.exp ((Multiplicative.toAdd a).val * (θ / (2 * Real.pi)))
      map_one' := by simp
      map_mul' := fun a b => by
        change Circle.exp (((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) *
          (θ / (2 * Real.pi))) = _
        rw [add_mul, Circle.exp_add] }
  let rep (n : ℕ) : G →* SUtwo :=
    diagHom.comp ((scaleHom (1 / ((n : ℝ) + 1))).comp φ)
  have htrace : ∀ n : ℕ,
      Matrix.trace (rep n g₀).val = ((2 * Real.cos (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    intro n
    simp only [rep, MonoidHom.comp_apply, hg₀, scaleHom, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hmul : (2 * Real.pi) * (1 / ((n : ℝ) + 1) / (2 * Real.pi)) = 1 / ((n : ℝ) + 1) := by
      field_simp [hpi]
    rw [hmul, trace_diag_exp]
  refine Infinite.of_injective (fun n : ℕ => Quotient.mk (repRel G) (rep n)) ?_
  intro m n hmn
  have hrel : (repRel G).r (rep m) (rep n) := Quotient.exact hmn
  rcases hrel with ⟨u, hu⟩
  have htr_eq : Matrix.trace (rep m g₀).val = Matrix.trace (rep n g₀).val := by
    rw [hu g₀]
    change Matrix.trace (u.val * (rep n g₀).val * (u⁻¹).val) = Matrix.trace (rep n g₀).val
    rw [Matrix.trace_mul_cycle, show (u⁻¹).val * u.val = 1 by
      change (u⁻¹ * u).val = 1; simp, Matrix.one_mul]
  rw [htrace m, htrace n] at htr_eq
  have hreal : Real.cos (1 / ((m : ℝ) + 1)) = Real.cos (1 / ((n : ℝ) + 1)) := by
    have := Complex.ofReal_injective htr_eq
    linarith
  have hm_mem : 1 / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · positivity
    · have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith [Real.pi_gt_three]
  have hn_mem : 1 / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · positivity
    · have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [Real.pi_gt_three]
  have hinj : 1 / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) :=
    Real.strictAntiOn_cos.injOn hm_mem hn_mem hreal
  have hcast : (m : ℝ) + 1 = (n : ℝ) + 1 := by
    have hmpos : (m : ℝ) + 1 ≠ 0 := by positivity
    have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hmpos, hnpos] at hinj
    linarith
  exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))

lemma part1 :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M), SameHomologyAsS3 M ∧
      ∃ K : Circle → M, SmoothKnot K ∧ ∃ x : ExteriorPoints K,
        Infinite (RepClasses (FundamentalGroup (ExteriorPoints K) x)) ∧
        ∀ c : ℤ, ¬ HalfCount (FundamentalGroup (ExteriorPoints K) x) c := by
  haveI : Fact (Module.finrank ℝ CPlanePair = 3 + 1) := ⟨finrank_cPlanePair⟩
  haveI : CompactSpace ThreeSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : CPlanePair) 1)
  haveI : ConnectedSpace ThreeSphere := by
    have hrank : 1 < Module.rank ℝ CPlanePair := by
      have hfin : Module.finrank ℝ CPlanePair = 4 := finrank_cPlanePair
      rw [← Module.finrank_eq_rank, hfin]
      norm_num
    exact isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  let inlL : ℂ →L[ℝ] CPlanePair :=
    (LinearMap.comp (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).symm.toLinearMap
      (LinearMap.inl ℝ ℂ ℂ)).toContinuousLinearMap
  let fstL : CPlanePair →L[ℝ] ℂ :=
    (LinearMap.comp (LinearMap.fst ℝ ℂ ℂ)
      (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).toLinearMap).toContinuousLinearMap
  let sndL : CPlanePair →L[ℝ] ℂ :=
    (LinearMap.comp (LinearMap.snd ℝ ℂ ℂ)
      (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).toLinearMap).toContinuousLinearMap
  let inrL : ℂ →L[ℝ] CPlanePair :=
    (LinearMap.comp (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).symm.toLinearMap
      (LinearMap.inr ℝ ℂ ℂ)).toContinuousLinearMap
  have hK_mem : ∀ z : Circle, inlL (z : ℂ) ∈ ThreeSphere := by
    intro z
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖inlL (z : ℂ)‖ ^ 2 = 1 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [inlL, Circle.norm_coe]
    nlinarith [norm_nonneg (inlL (z : ℂ))]
  let K : Circle → ThreeSphere := Set.codRestrict (fun z : Circle => inlL (z : ℂ)) ThreeSphere hK_mem
  let f : ThreeSphere → ℂ := fun p => fstL (p : CPlanePair)
  have hfK : ∀ z : Circle, f (K z) = (z : ℂ) := by
    intro z
    simp [f, K, fstL, inlL]
  have hf_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f :=
    fstL.contDiff.contMDiff.comp contMDiff_coe_sphere
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hK_smooth : ContMDiff (𝓡 1) (𝓡 3) ∞ K := by
    apply ContMDiff.codRestrict_sphere
    exact inlL.contDiff.contMDiff.comp contMDiff_coe_sphere
  have hK_emb : Topology.IsEmbedding K :=
    Topology.IsEmbedding.of_comp hK_smooth.continuous hf_smooth.continuous
      (by
        have hcomp : f ∘ K = (Subtype.val : Circle → ℂ) := funext hfK
        rw [hcomp]
        exact Topology.IsEmbedding.subtypeVal)
  let x : ExteriorPoints K :=
    ⟨⟨WithLp.toLp 2 (0, 1), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)) : CPlanePair)‖ ^ 2 = 1 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)) : CPlanePair)]⟩, by
      rintro ⟨z, hz⟩
      have h1 : f (K z) = (z : ℂ) := hfK z
      rw [hz] at h1
      have h0 : (z : ℂ) = 0 := by simpa [f, fstL] using h1.symm
      exact z.coe_ne_zero h0⟩
  have hsnd_ne : ∀ p : ExteriorPoints K, (p.val.val.ofLp.2 : ℂ) ≠ 0 := by
    intro p hw
    apply p.property
    have hnorm : ‖p.val.val.ofLp.1‖ = 1 := by
      have hp : ‖p.val.val‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.val.property
      have hsq : ‖p.val.val‖ ^ 2 = ‖p.val.val.ofLp.1‖ ^ 2 + ‖p.val.val.ofLp.2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 p.val.val
      rw [hp, hw, norm_zero] at hsq
      nlinarith [norm_nonneg p.val.val.ofLp.1]
    refine ⟨⟨p.val.val.ofLp.1, mem_sphere_zero_iff_norm.mpr hnorm⟩, ?_⟩
    apply Subtype.ext
    change WithLp.toLp 2 (p.val.val.ofLp.1, (0 : ℂ)) = p.val.val
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl hw.symm
  let proj : C(ExteriorPoints K, Circle) :=
    { toFun := fun p =>
        ⟨p.val.val.ofLp.2 / (‖p.val.val.ofLp.2‖ : ℂ), by
          show p.val.val.ofLp.2 / (‖p.val.val.ofLp.2‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hsnd_ne p))]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hc : Continuous (fun p : ExteriorPoints K => p.val.val.ofLp.2) :=
          sndL.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
        exact hc.div (Complex.continuous_ofReal.comp hc.norm)
          (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hsnd_ne p))) }
  let sect : C(Circle, ExteriorPoints K) :=
    { toFun := fun u =>
        ⟨⟨WithLp.toLp 2 (0, (u : ℂ)), by
          rw [Metric.mem_sphere, dist_zero_right]
          have hsq : ‖(WithLp.toLp 2 ((0 : ℂ), (u : ℂ)) : CPlanePair)‖ ^ 2 = 1 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Circle.norm_coe]
          nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℂ), (u : ℂ)) : CPlanePair)]⟩, by
          rintro ⟨z, hz⟩
          have h1 : f (K z) = (z : ℂ) := hfK z
          rw [hz] at h1
          have h0 : (z : ℂ) = 0 := by simpa [f, fstL] using h1.symm
          exact z.coe_ne_zero h0⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact inrL.continuous.comp continuous_subtype_val }
  have hps : ∀ u : Circle, proj (sect u) = u := by
    intro u
    apply Subtype.ext
    change (u : ℂ) / (‖(u : ℂ)‖ : ℂ) = (u : ℂ)
    simp [Circle.norm_coe]
  have hproj_x : proj x = 1 := by
    apply Subtype.ext
    change (1 : ℂ) / (‖(1 : ℂ)‖ : ℂ) = 1
    simp
  have hsect_1 : sect 1 = x := by
    apply Subtype.ext; apply Subtype.ext; apply WithLp.ofLp_injective 2
    ext <;> simp [sect, x]
  let gmap : FundamentalGroup (ExteriorPoints K) x →* FundamentalGroup Circle 1 :=
    FundamentalGroup.mapOfEq proj hproj_x
  let smap : FundamentalGroup Circle 1 →* FundamentalGroup (ExteriorPoints K) x :=
    FundamentalGroup.mapOfEq sect hsect_1
  have hgs : ∀ γ : FundamentalGroup Circle 1, gmap (smap γ) = γ := by
    intro γ
    rw [show gmap (smap γ) = FundamentalGroup.mapOfEq proj hproj_x
      (FundamentalGroup.mapOfEq sect hsect_1 γ) from rfl]
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    rw [Path.Homotopic.Quotient.map_cast, ← Path.Homotopic.Quotient.map_comp]
    have hid : proj.comp sect = ContinuousMap.id Circle := by
      ext u; exact congrArg Subtype.val (hps u)
    rw [Path.Homotopic.Quotient.cast_cast]
    have hcomp_eq : ∀ (f : C(Circle, Circle)) (hf : f = ContinuousMap.id Circle)
        (h1 : (1 : Circle) = f 1),
        (Path.Homotopic.Quotient.map γ f).cast h1 h1 = γ := by
      rintro _ rfl h1
      have hr : h1 = rfl := Subsingleton.elim _ _
      rw [hr]
      rcases γ; rfl
    exact hcomp_eq (proj.comp sect) hid _
  have hg_surj : Function.Surjective gmap := fun γ => ⟨smap γ, hgs γ⟩
  let cov := Circle.isAddQuotientCoveringMap_exp.toMultiplicative
  let covHom : FundamentalGroup Circle 1 →*
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
    cov.fundamentalGroupToMulOpposite ⟨0, by simp [Circle.exp_zero]⟩
  have hcov_surj : Function.Surjective covHom :=
    cov.fundamentalGroupToMulOpposite_surjective ⟨0, by simp [Circle.exp_zero]⟩
  let unopEquiv : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ ≃*
      Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := MulOpposite.op_unop
      right_inv := MulOpposite.unop_op
      map_mul' := fun a b => by
        rw [MulOpposite.unop_mul]
        exact mul_comm _ _ }
  let φ : FundamentalGroup (ExteriorPoints K) x →*
      Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    (unopEquiv.toMonoidHom.comp covHom).comp gmap
  have hφ_surj : Function.Surjective φ :=
    (unopEquiv.surjective.comp hcov_surj).comp hg_surj
  have hinf : Infinite (RepClasses (FundamentalGroup (ExteriorPoints K) x)) :=
    infinite_repClasses_of_surj φ hφ_surj
  refine ⟨ThreeSphere, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun n => ⟨CategoryTheory.Iso.refl _⟩,
    K, ⟨hK_emb, hK_smooth, f, hf_smooth, hfK⟩, x, hinf, ?_⟩
  intro c hc
  exact @not_finite _ hinf hc.1

end OMA.P_mo_458404

theorem OMA.solution : type_of% @OMA.S_mo_458404.main :=
  ⟨OMA.P_mo_458404.part1, OMA.P_mo_458404.part2⟩
