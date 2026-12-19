import OMAStatements.S_mo_409199

open OMA.S_mo_409199 MeasureTheory MvPolynomial
open scoped Pointwise

lemma poly_null : ∀ (m : ℕ) (q : MvPolynomial (Fin m) ℝ), q ≠ 0 →
    (volume : Measure (Fin m → ℝ)) {x | eval x q = 0} = 0 := by
  intro m
  induction m with
  | zero =>
    intro q hq
    have : {x : Fin 0 → ℝ | eval x q = 0} = ∅ := by
      by_contra hne
      obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
      apply hq
      apply MvPolynomial.funext
      intro x
      have : x = x₀ := Subsingleton.elim _ _
      subst this
      simpa using hx₀
    rw [this]; exact measure_empty
  | succ m ih =>
    intro q hq
    set F := finSuccEquiv ℝ m q with hF
    have hF0 : F ≠ 0 := by
      intro h; exact hq ((map_eq_zero_iff _ (finSuccEquiv ℝ m).injective).1 h)
    have hlc : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hF0
    have hbad : (volume : Measure (Fin m → ℝ)) {s | Polynomial.map (eval s) F = 0} = 0 := by
      apply measure_mono_null _ (ih F.leadingCoeff hlc)
      intro s hs
      simp only [Set.mem_ofPred_eq] at hs ⊢
      have := congrArg (fun p => Polynomial.coeff p F.natDegree) hs
      simpa [Polynomial.coeff_map] using this
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) 0
    let W : Set (ℝ × (Fin m → ℝ)) := {p | eval (Fin.cons p.1 p.2 : Fin (m+1) → ℝ) q = 0}
    have hZ : {x : Fin (m+1) → ℝ | eval x q = 0} = e ⁻¹' W := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, W, e]
      have : (Fin.cons (x 0) (fun j => x (Fin.succAbove 0 j)) : Fin (m+1) → ℝ) = x := by
        funext j
        cases j using Fin.cases <;> simp
      simp [MeasurableEquiv.piFinSuccAbove_apply]
    have hWm : MeasurableSet W := by
      have hc : Continuous fun p : ℝ × (Fin m → ℝ) =>
          eval (Fin.cons p.1 p.2 : Fin (m+1) → ℝ) q :=
        (MvPolynomial.continuous_eval q).comp
          (Continuous.finCons (A := fun _ => ℝ) continuous_fst continuous_snd)
      exact (isClosed_eq hc continuous_const).measurableSet
    rw [hZ, hmp.measure_preimage hWm.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_apply_symm hWm]
    have : (fun s : Fin m → ℝ => (volume : Measure ℝ) ((fun y => (y, s)) ⁻¹' W)) =ᵐ[volume] 0 := by
      have hae : ∀ᵐ s ∂(volume : Measure (Fin m → ℝ)), s ∉ {s | Polynomial.map (eval s) F = 0} :=
        measure_eq_zero_iff_ae_notMem.1 hbad
      filter_upwards [hae] with s hs
      have hs' : Polynomial.map (eval s) F ≠ 0 := hs
      have hfin : ((fun y => (y, s)) ⁻¹' W).Finite := by
        refine (Polynomial.finite_setOfPred_isRoot hs').subset ?_
        intro y hy
        simp only [Set.mem_preimage, W, Set.mem_ofPred_eq] at hy
        simpa [Polynomial.IsRoot, hF, eval_eq_eval_mv_eval'] using hy
      exact hfin.measure_zero _
    rw [lintegral_congr_ae this]; simp


def TT (d n : ℕ) : Finset (Fin d →₀ ℕ) := Finset.finsuppAntidiag Finset.univ n

abbrev Ix (d n : ℕ) := {k : Fin d →₀ ℕ // k ∈ TT d n}

lemma mem_TT {d n : ℕ} (k : Fin d →₀ ℕ) : k ∈ TT d n ↔ k.degree = n := by
  have h : Finset.univ.sum (fun i => k i) = ∑ i ∈ k.support, k i :=
    (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp [TT, Finset.mem_finsuppAntidiag, Finsupp.degree_apply, h]

noncomputable def vv {d : ℕ} (n : ℕ) (c : Fin d → ℝ) : Ix d n → ℝ :=
  fun k => (k.1.multinomial : ℝ) * k.1.prod (fun r m => c r ^ m)

noncomputable def Lam (d n : ℕ) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] (Ix d n → ℝ) :=
  LinearMap.pi (fun k : Ix d n => lcoeff ℝ k.1)

lemma Lam_linPow {d : ℕ} (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) :
    Lam d n (linPow n c) = vv n (fun j => c j) := by
  funext k
  have := coeff_linearCombination_X_pow_of_fintype (R := ℝ) (fun j => c j) k.1 n
  have hk : k.1.sum (fun _ m => m) = n := by
    have := (mem_TT k.1).1 k.2
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  simp only [Lam, linPow, LinearMap.pi_apply, lcoeff_apply, vv]
  rw [this, if_pos hk]

lemma finrank_hom_le (d n : ℕ) :
    Module.finrank ℝ (homogeneousSubmodule (Fin d) ℝ n) ≤ Fintype.card (Ix d n) := by
  have hinj : Function.Injective ((Lam d n).comp (homogeneousSubmodule (Fin d) ℝ n).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    ext m
    by_cases hm : m ∈ TT d n
    · have := congrFun hp ⟨m, hm⟩
      simpa [Lam] using this
    · have hd : m.degree ≠ n := fun h => hm ((mem_TT m).2 h)
      simpa using (mem_homogeneousSubmodule n p.1 |>.1 p.2).coeff_eq_zero hd
  simpa using LinearMap.finrank_le_finrank_of_injective hinj


noncomputable def qpoly {d n : ℕ} (ℓ : (Ix d n → ℝ) →ₗ[ℝ] ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ k : Ix d n, monomial k.1 (ℓ (fun j => if k = j then 1 else 0) * (k.1.multinomial : ℝ))

lemma eval_qpoly {d n : ℕ} (ℓ : (Ix d n → ℝ) →ₗ[ℝ] ℝ) (c : Fin d → ℝ) :
    eval c (qpoly ℓ) = ℓ (vv n c) := by
  rw [LinearMap.pi_apply_eq_sum_univ ℓ (vv n c)]
  simp only [qpoly, map_sum, eval_monomial, vv, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma qpoly_ne {d n : ℕ} (ℓ : (Ix d n → ℝ) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) : qpoly ℓ ≠ 0 := by
  have : ∃ k : Ix d n, ℓ (fun j => if k = j then 1 else 0) ≠ 0 := by
    by_contra h
    push Not at h
    apply hℓ
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ ℓ x]
    simp [h]
  obtain ⟨k, hk⟩ := this
  intro h0
  have := congrArg (coeff k.1) h0
  simp only [qpoly, coeff_sum, coeff_monomial, coeff_zero] at this
  rw [Finset.sum_eq_single k] at this
  · simp only [if_true] at this
    rcases mul_eq_zero.1 this with h | h
    · exact hk h
    · have : (0:ℝ) < k.1.multinomial := by
        have : 0 < k.1.multinomial := by
          rw [Finsupp.multinomial_eq]; exact Nat.multinomial_pos _ _
        exact_mod_cast this
      linarith
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ k) h

lemma vv_smul {d n : ℕ} (t : ℝ) (c : Fin d → ℝ) : vv n (t • c) = t ^ n • vv n c := by
  funext k
  have hk : k.1.sum (fun _ m => m) = n := by
    have := (mem_TT k.1).1 k.2
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  simp only [vv, Pi.smul_apply, smul_eq_mul, Pi.smul_apply]
  rw [Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hk' : ∑ i ∈ k.1.support, k.1 i = n := hk
  rw [hk']
  ring


lemma sphere_null {d n : ℕ} (ℓ : (Ix d n → ℝ) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      {s | ℓ (vv n (fun j => (s : EuclideanSpace ℝ (Fin d)) j)) = 0} = 0 := by
  have hZ : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      {x | ℓ (vv n (fun j => x j)) = 0} = 0 := by
    have h := poly_null d (qpoly ℓ) (qpoly_ne ℓ hℓ)
    have hmp := PiLp.volume_preserving_ofLp (Fin d)
    have hm : MeasurableSet {y : Fin d → ℝ | eval y (qpoly ℓ) = 0} :=
      (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const).measurableSet
    have := hmp.measure_preimage hm.nullMeasurableSet
    rw [h] at this
    convert this using 2
    ext x
    simp [eval_qpoly]
  have hmeas : MeasurableSet {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ℓ (vv n (fun j => (s : EuclideanSpace ℝ (Fin d)) j)) = 0} := by
    have hc : Continuous fun s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        eval (fun j => (s : EuclideanSpace ℝ (Fin d)) j) (qpoly ℓ) :=
      (MvPolynomial.continuous_eval _).comp
        (continuous_pi fun j => (EuclideanSpace.proj j).continuous.comp continuous_subtype_val)
    have := (isClosed_eq hc (continuous_const (y := (0:ℝ)))).measurableSet
    simpa [eval_qpoly] using this
  rw [Measure.toSphere_apply' _ hmeas]
  have hsub : Set.Ioo (0 : ℝ) 1 • ((↑) '' {s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ℓ (vv n (fun j => (s : EuclideanSpace ℝ (Fin d)) j)) = 0}) ⊆
      {x : EuclideanSpace ℝ (Fin d) | ℓ (vv n (fun j => x j)) = 0} := by
    rintro _ ⟨t, ht, _, ⟨s, hs, rfl⟩, rfl⟩
    simp only [Set.mem_ofPred_eq] at hs ⊢
    have : (fun j => (t • (s : EuclideanSpace ℝ (Fin d))) j) =
        t • (fun j => (s : EuclideanSpace ℝ (Fin d)) j) := by
      funext j; simp
    rw [this, vv_smul, map_smul, hs, smul_zero]
  rw [measure_mono_null hsub hZ]
  simp


lemma vv_continuous {d n : ℕ} : Continuous (fun c : Fin d → ℝ => vv n c) := by
  refine continuous_pi fun k => ?_
  unfold vv
  refine continuous_const.mul ?_
  unfold Finsupp.prod
  exact continuous_finsetProd _ fun r _ => (continuous_apply r).pow _

noncomputable def ff {d : ℕ} (n : ℕ) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Ix d n → ℝ := vv n (fun j => (s : EuclideanSpace ℝ (Fin d)) j)

lemma ff_continuous {d n : ℕ} : Continuous (ff (d := d) n) :=
  vv_continuous.comp
    (continuous_pi fun j => (EuclideanSpace.proj j).continuous.comp continuous_subtype_val)

lemma ae_indep {d n : ℕ} (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsFiniteMeasure ν]
    (hν : ∀ ℓ : (Ix d n → ℝ) →ₗ[ℝ] ℝ, ℓ ≠ 0 → ν {s | ℓ (ff n s) = 0} = 0) :
    ∀ k : ℕ, k ≤ Fintype.card (Ix d n) →
      (Measure.pi fun _ : Fin k => ν) {c | ¬ LinearIndependent ℝ (fun i => ff n (c i))} = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    have : {c : Fin 0 → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ¬ LinearIndependent ℝ (fun i => ff n (c i))} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact linearIndependent_empty_type
    rw [this]; exact measure_empty
  | succ k ih =>
    intro hk
    have ih' := ih (by lia)
    set B : Set (Fin (k+1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      {c | ¬ LinearIndependent ℝ (fun i => ff n (c i))} with hB
    have hBm : MeasurableSet B := by
      have hopen : IsOpen {c : Fin (k+1) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          LinearIndependent ℝ (fun i => ff n (c i))} := by
        have h1 := isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := Ix d n → ℝ)
          (ι := Fin (k+1))
        have hc : Continuous fun c : Fin (k+1) → Metric.sphere
            (0 : EuclideanSpace ℝ (Fin d)) 1 => fun i => ff n (c i) :=
          continuous_pi fun i => ff_continuous.comp (continuous_apply i)
        exact h1.preimage hc
      exact hopen.isClosed_compl.measurableSet
    let e := MeasurableEquiv.piFinSuccAbove
      (fun _ : Fin (k+1) => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) 0
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (k+1) => ν) 0
    let W : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ×
        (Fin k → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := e.symm ⁻¹' B
    have hWm : MeasurableSet W := e.symm.measurable hBm
    have hBW : B = e ⁻¹' W := by
      ext c; simp [W]
    rw [hBW, hmp.measure_preimage hWm.nullMeasurableSet]
    rw [Measure.prod_apply_symm hWm]
    have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin k => ν), ν ((fun x => (x, y)) ⁻¹' W) = 0 := by
      have hN := measure_eq_zero_iff_ae_notMem.1 ih'
      filter_upwards [hN] with y hy
      have hy' : LinearIndependent ℝ (fun i => ff n (y i)) := by
        simpa [Set.mem_ofPred_eq] using hy
      set Wsp := Submodule.span ℝ (Set.range fun i => ff n (y i)) with hWsp
      have hlt : Wsp < ⊤ := by
        refine lt_top_iff_ne_top.2 fun htop => ?_
        have h1 : Module.finrank ℝ Wsp ≤ k := by
          simpa [Set.finrank] using finrank_range_le_card (R := ℝ) (fun i : Fin k => ff n (y i))
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
        lia
      obtain ⟨ℓ, hℓ0, hℓ⟩ := Wsp.exists_le_ker_of_lt_top hlt
      refine measure_mono_null ?_ (hν ℓ hℓ0)
      intro x hx
      simp only [Set.mem_preimage, W, B, Set.mem_ofPred_eq, e] at hx
      simp only [Set.mem_ofPred_eq]
      by_contra hne
      apply hx
      have hcons : (fun i => ff n ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (k+1) => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) 0).symm (x, y) i)) =
          Fin.cons (ff n x) (fun i => ff n (y i)) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [hcons, linearIndependent_finCons]
      refine ⟨hy', fun hmem => hne ?_⟩
      exact hℓ hmem
    calc _ = ∫⁻ y, (0 : ENNReal) ∂(Measure.pi fun _ : Fin k => ν) := lintegral_congr_ae hae
      _ = 0 := lintegral_zero

theorem OMA.solution : type_of% @OMA.S_mo_409199.main := by
  intro d n
  have hν : ∀ ℓ : (Ix d n → ℝ) →ₗ[ℝ] ℝ, ℓ ≠ 0 → unif d {s | ℓ (ff n s) = 0} = 0 := by
    intro ℓ hℓ
    have h := sphere_null ℓ hℓ
    unfold unif
    rw [Measure.smul_apply, smul_eq_mul]
    have h' : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere {s | ℓ (ff n s) = 0} = 0 := h
    rw [h', mul_zero]
  have : IsFiniteMeasure (unif d) := by
    unfold unif
    by_cases hc : ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)⁻¹ = ⊤
    · have h0 : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ = 0 :=
        ENNReal.inv_eq_top.1 hc
      have : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere = 0 :=
        Measure.measure_univ_eq_zero.1 h0
      rw [this, smul_zero]
      infer_instance
    · exact Measure.smul_finite _ hc
  have hD := finrank_hom_le d n
  have h := ae_indep (unif d) hν (Module.finrank ℝ (homogeneousSubmodule (Fin d) ℝ n)) hD
  have hae := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [hae] with c hc
  have hli : LinearIndependent ℝ (fun i => ff n (c i)) := by
    simpa [Set.mem_ofPred_eq] using hc
  refine LinearIndependent.of_comp (Lam d n) ?_
  convert hli using 1
  funext i
  exact Lam_linPow n _
