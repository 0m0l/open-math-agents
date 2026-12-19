import OMAStatements.S_mo_278414

/-!
# Disproof for mo-278414 (relation between elliptic curves and hypergeometric functions)

The claim `OMA.S_mo_278414.main` (every `₂F₁(a, b; c; z)` with positive parameters is the real
period of a family `y² = (x - e₁)(x - e₂)(x - e₃)` with `eᵢ` algebraic functions of `z`) fails for
`(a, b, c) = (√2, 1, 1)`, where `₂F₁ = (1 - z)^(-√2)`.

Writing `s = e₁ - e₃`, `d = e₁ - e₂` (algebraic, `0 < d < s`) and `ω` for the period:
* `ω ≥ s^(-1/2)` and `ω ≤ 2 s^(-1/2) ((s/d)^ε / ε + 2)` for `0 < ε < 1/2`;
* a positive algebraic function is `≥ c (1 - z)^N` near `z = 1` (Cauchy's root bound);
hence `(1 - z)^(2√2) ≤ s ≤ C_δ (1 - z)^(2√2 - δ)` near `z = 1` for every `δ > 0`.
A Newton-polygon argument (the exponents `k + 2√2 j` are pairwise distinct) shows that no
nonzero polynomial `P(z, s(z))` can vanish identically under such bounds.
-/

namespace OMA.P278414

open OMA.S_mo_278414 Polynomial Filter Topology

/-! ## The hypergeometric function `₂F₁(√2, 1; 1; z) = (1 - z)^(-√2)` -/

lemma hyp_eq (z : ℝ) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric (Real.sqrt 2) 1 1 z = (1 - z) ^ (-Real.sqrt 2) := by
  have h1 := binomialSeries_eq_ordinaryHypergeometricSeries (𝔸 := ℝ) (a := -Real.sqrt 2)
    (b := (1 : ℝ)) (by intro k; have : (0:ℝ) ≤ k := k.cast_nonneg; intro h; linarith)
  rw [neg_neg] at h1
  have h2 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -Real.sqrt 2)).hasSum
    (y := -z) (by
      simp only [Metric.mem_eball, edist_zero_right]
      rw [enorm_neg]
      have : ‖z‖ₑ = ENNReal.ofReal z := by
        rw [Real.enorm_eq_ofReal_abs, abs_of_pos hz.1]
      rw [this]
      exact ENNReal.ofReal_lt_one.mpr hz.2)
  rw [zero_add, h1] at h2
  have h3 := h2.tsum_eq
  rw [← sub_eq_add_neg] at h3
  rw [← h3, ordinaryHypergeometric, FormalMultilinearSeries.sum]
  refine tsum_congr fun n => ?_
  rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
  congr 1
  funext i
  simp

/-! ## Algebraic functions -/

lemma evalEval_eq (z y : ℝ) (P : Polynomial (Polynomial ℝ)) :
    P.evalEval z y = (P.map (Polynomial.evalRingHom z)).eval y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.evalEval]

abbrev S := Set.Ioo (0 : ℝ) 1 → ℝ

noncomputable def evHom : Polynomial ℝ →+* S := RingHom.pi fun z => Polynomial.evalRingHom (z : ℝ)

noncomputable instance instAlgS : Algebra (Polynomial ℝ) S := evHom.toAlgebra

lemma aeval_apply (g : S) (P : Polynomial (Polynomial ℝ)) (z : Set.Ioo (0 : ℝ) 1) :
    (Polynomial.aeval g P) z = P.evalEval (z : ℝ) (g z) := by
  rw [evalEval_eq, Polynomial.aeval_def, Polynomial.eval_map]
  rw [show (Polynomial.eval₂ (algebraMap (Polynomial ℝ) S) g P) z =
      Pi.evalRingHom (fun _ => ℝ) z (Polynomial.eval₂ (algebraMap (Polynomial ℝ) S) g P) from rfl,
    Polynomial.hom_eval₂]
  rfl

lemma isAlg_iff (f : ℝ → ℝ) :
    IsAlgebraicFunction f ↔ IsAlgebraic (Polynomial ℝ) (fun z : Set.Ioo (0 : ℝ) 1 => f z) := by
  constructor
  · rintro ⟨P, hP, h⟩
    refine ⟨P, hP, ?_⟩
    funext z
    rw [aeval_apply]
    exact h z z.2
  · rintro ⟨P, hP, h⟩
    refine ⟨P, hP, fun z hz => ?_⟩
    have := congrFun h ⟨z, hz⟩
    rw [aeval_apply] at this
    exact this

lemma isAlg_sub {f g : ℝ → ℝ} (hf : IsAlgebraicFunction f) (hg : IsAlgebraicFunction g) :
    IsAlgebraicFunction (fun z => f z - g z) := by
  rw [isAlg_iff] at *
  exact hf.sub hg

lemma isAlg_inv {f : ℝ → ℝ} (hf : IsAlgebraicFunction f)
    (h0 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, f z ≠ 0) :
    IsAlgebraicFunction (fun z => (f z)⁻¹) := by
  obtain ⟨P, hP, h⟩ := hf
  refine ⟨P.reverse, by simpa using hP, fun z hz => ?_⟩
  have hfz := h0 z hz
  let _ : Invertible (f z) := invertibleOfNonzero hfz
  show P.reverse.evalEval z (f z)⁻¹ = 0
  rw [evalEval_eq, Polynomial.eval_map, show (f z)⁻¹ = ⅟(f z) from rfl,
    Polynomial.eval₂_reverse_eq_zero_iff, ← Polynomial.eval_map, ← evalEval_eq]
  exact h z hz


/-! ## Behaviour near `z = 1` -/

lemma poly_near_one (p : Polynomial ℝ) (hp : p ≠ 0) :
    ∃ c > 0, ∃ B : ℝ, ∀ᶠ z in 𝓝[<] (1 : ℝ),
      c * (1 - z) ^ (p.rootMultiplicity 1) ≤ |p.eval z| ∧
      |p.eval z| ≤ B * (1 - z) ^ (p.rootMultiplicity 1) := by
  set k := p.rootMultiplicity 1
  set q := p /ₘ (X - C 1) ^ k
  have hpq : (X - C 1) ^ k * q = p := Polynomial.pow_mul_divByMonic_rootMultiplicity_eq p 1
  have hq1 : q.eval 1 ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hp
  have hcont : ContinuousAt (fun z => |q.eval z|) 1 :=
    (q.continuous.abs).continuousAt
  have hpos : 0 < |q.eval 1| := abs_pos.mpr hq1
  refine ⟨|q.eval 1| / 2, by positivity, |q.eval 1| + 1, ?_⟩
  have e1 : ∀ᶠ z in 𝓝 (1 : ℝ), |q.eval 1| / 2 < |q.eval z| :=
    hcont.eventually (lt_mem_nhds (by linarith))
  have e2 : ∀ᶠ z in 𝓝 (1 : ℝ), |q.eval z| < |q.eval 1| + 1 :=
    hcont.eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ z in 𝓝[<] (1 : ℝ), z < 1 := self_mem_nhdsWithin
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, e3] with z h1 h2 h3
  have hz : |p.eval z| = (1 - z) ^ k * |q.eval z| := by
    rw [← hpq, eval_mul, abs_mul, eval_pow, eval_sub, eval_X, eval_C, abs_pow,
      abs_of_neg (by linarith : z - 1 < 0), neg_sub]
  have hk : 0 ≤ (1 - z) ^ k := pow_nonneg (by linarith) k
  rw [hz]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1.le hk]
  · nlinarith [mul_le_mul_of_nonneg_left h2.le hk]

lemma alg_upper {f : ℝ → ℝ} (hf : IsAlgebraicFunction f) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ᶠ z in 𝓝[<] (1 : ℝ), |f z| ≤ C / (1 - z) ^ N := by
  obtain ⟨P, hP, h⟩ := hf
  set n := P.natDegree
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  obtain ⟨c, hc, B, hev⟩ := poly_near_one _ hlc
  set k := P.leadingCoeff.rootMultiplicity 1
  set M : ℝ := ∑ i ∈ Finset.range n, (|(P.coeff i).eval 1| + 1)
  have hM : ∀ᶠ z in 𝓝[<] (1 : ℝ), ∀ i ∈ Finset.range n, |(P.coeff i).eval z| ≤ M := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hcont : ContinuousAt (fun z => |(P.coeff i).eval z|) 1 :=
      ((P.coeff i).continuous.abs).continuousAt
    have e2 : ∀ᶠ z in 𝓝 (1 : ℝ), |(P.coeff i).eval z| < |(P.coeff i).eval 1| + 1 :=
      hcont.eventually (gt_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds e2] with z hz
    refine hz.le.trans ?_
    exact Finset.single_le_sum (f := fun i => |(P.coeff i).eval 1| + 1)
      (fun j _ => by positivity) hi
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => by positivity)
  have e3 : ∀ᶠ z in 𝓝[<] (1 : ℝ), z ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine ⟨M / c + 1, k, ?_⟩
  filter_upwards [hev, hM, e3] with z h1 h2 h3
  have ht : 0 < 1 - z := by linarith [h3.2]
  have htk : 0 < (1 - z) ^ k := pow_pos ht k
  have htk1 : (1 - z) ^ k ≤ 1 := pow_le_one₀ ht.le (by linarith [h3.1])
  have hlcz : 0 < |P.leadingCoeff.eval z| := lt_of_lt_of_le (by positivity) h1.1
  set Q := P.map (Polynomial.evalRingHom z)
  have hQlc : Q.leadingCoeff = P.leadingCoeff.eval z := by
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
    · rfl
    · simpa using (abs_pos.mp hlcz)
  have hQdeg : Q.natDegree = n := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero]
    simpa using (abs_pos.mp hlcz)
  have hQ0 : Q ≠ 0 := by
    intro hQ; rw [hQ, leadingCoeff_zero] at hQlc; rw [← hQlc] at hlcz; simp at hlcz
  have hroot : Q.IsRoot (f z) := by
    rw [Polynomial.IsRoot.def, ← evalEval_eq]; exact h z h3
  have hcb := Polynomial.IsRoot.norm_lt_cauchyBound hQ0 hroot
  have hsup : (Finset.range Q.natDegree).sup (fun i => ‖Q.coeff i‖₊) ≤ Real.toNNReal M := by
    apply Finset.sup_le
    intro i hi
    rw [hQdeg] at hi
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM0, Polynomial.coeff_map,
      Polynomial.coe_evalRingHom, Real.norm_eq_abs]
    exact h2 i hi
  have key : |f z| < M / |P.leadingCoeff.eval z| + 1 := by
    have h4 : (‖f z‖₊ : ℝ) < (Polynomial.cauchyBound Q : ℝ) := by exact_mod_cast hcb
    rw [coe_nnnorm, Real.norm_eq_abs] at h4
    refine h4.trans_le ?_
    rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, coe_nnnorm, hQlc,
      Real.norm_eq_abs]
    gcongr
    have := (NNReal.coe_le_coe.mpr hsup)
    rwa [Real.coe_toNNReal _ hM0] at this
  have h5 : M / |P.leadingCoeff.eval z| ≤ M / (c * (1 - z) ^ k) :=
    div_le_div_of_nonneg_left hM0 (by positivity) h1.1
  calc |f z| ≤ M / (c * (1 - z) ^ k) + 1 := by linarith
    _ = (M / c) / (1 - z) ^ k + 1 := by rw [div_div]
    _ ≤ (M / c) / (1 - z) ^ k + 1 / (1 - z) ^ k := by
        gcongr; rw [le_div_iff₀ htk]; linarith
    _ = (M / c + 1) / (1 - z) ^ k := by rw [add_div]


lemma alg_lower {f : ℝ → ℝ} (hf : IsAlgebraicFunction f)
    (hpos : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < f z) :
    ∃ c > 0, ∃ N : ℕ, ∀ᶠ z in 𝓝[<] (1 : ℝ), c * (1 - z) ^ N ≤ f z := by
  obtain ⟨C, N, hC⟩ := alg_upper (isAlg_inv hf (fun z hz => (hpos z hz).ne'))
  have e3 : ∀ᶠ z in 𝓝[<] (1 : ℝ), z ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine ⟨1 / max C 1, by positivity, N, ?_⟩
  filter_upwards [hC, e3] with z h1 h3
  have hf0 := hpos z h3
  have ht : 0 < (1 - z) ^ N := pow_pos (by linarith [h3.2]) N
  have hC1 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [abs_of_pos (inv_pos.mpr hf0)] at h1
  have h2 : (f z)⁻¹ ≤ max C 1 / (1 - z) ^ N :=
    h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht.le)
  rw [inv_le_comm₀ hf0 (by positivity), inv_div] at h2
  rw [one_div_mul_eq_div]
  exact h2

/-! ## Newton polygon: an algebraic function cannot behave like `(1 - z)^α`, `α` irrational -/

lemma evalEval_eq_sum (P : Polynomial (Polynomial ℝ)) (z w : ℝ) :
    P.evalEval z w = ∑ j ∈ P.support, (P.coeff j).eval z * w ^ j := by
  conv_lhs => rw [P.as_sum_support]
  rw [Polynomial.evalEval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.evalEval]

lemma newton (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0) (f : ℝ → ℝ)
    (hf : ∀ᶠ z in 𝓝[<] (1 : ℝ), P.evalEval z (f z) = 0)
    (α : ℝ) (hα : Irrational α)
    (hlow : ∃ c > 0, ∀ᶠ z in 𝓝[<] (1 : ℝ), c * (1 - z) ^ α ≤ f z)
    (hup : ∀ δ > 0, ∃ C : ℝ, ∀ᶠ z in 𝓝[<] (1 : ℝ), f z ≤ C * (1 - z) ^ (α - δ)) : False := by
  classical
  set T := P.support
  set n := P.natDegree
  let k : ℕ → ℕ := fun j => (P.coeff j).rootMultiplicity 1
  let μ : ℕ → ℝ := fun j => (k j : ℝ) + α * j
  obtain ⟨j0, hj0T, hj0min⟩ := Finset.exists_min_image T μ (support_nonempty.mpr hP)
  have hne : ∀ j ∈ T, j ≠ j0 → μ j0 < μ j := by
    intro j hj hjj
    refine lt_of_le_of_ne (hj0min j hj) ?_
    intro heq
    simp only [μ] at heq
    have hjr : (j : ℝ) - (j0 : ℝ) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast hjj
    have : α = ((k j0 : ℝ) - (k j : ℝ)) / ((j : ℝ) - (j0 : ℝ)) := by
      field_simp
      linarith
    exact hα ⟨((k j0 : ℚ) - (k j : ℚ)) / ((j : ℚ) - (j0 : ℚ)), by push_cast; exact this.symm⟩
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, ∀ j ∈ T, j ≠ j0 → μ j0 + g ≤ μ j := by
    by_cases hT : (T.erase j0).Nonempty
    · refine ⟨(T.erase j0).inf' hT (fun j => μ j - μ j0), ?_, ?_⟩
      · show 0 < _
        rw [Finset.lt_inf'_iff]
        intro j hj
        have := hne j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
        linarith
      · intro j hj hjj
        have := Finset.inf'_le (fun j => μ j - μ j0) (Finset.mem_erase.mpr ⟨hjj, hj⟩)
        linarith
    · refine ⟨1, one_pos, fun j hj hjj => ?_⟩
      exact absurd ⟨j, Finset.mem_erase.mpr ⟨hjj, hj⟩⟩ hT
  set δ : ℝ := g / (2 * ((n : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hδj : ∀ j ∈ T, δ * j ≤ g / 2 := by
    intro j hj
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨C, hC⟩ := hup δ hδpos
  obtain ⟨c, hc, hcl⟩ := hlow
  set C' := max C 1
  have H : ∀ j ∈ T, ∃ cj > 0, ∃ Bj : ℝ, ∀ᶠ z in 𝓝[<] (1 : ℝ),
      cj * (1 - z) ^ (k j) ≤ |(P.coeff j).eval z| ∧
      |(P.coeff j).eval z| ≤ Bj * (1 - z) ^ (k j) := by
    intro j hj
    exact poly_near_one _ (Polynomial.mem_support_iff.mp hj)
  choose! cj hcj Bj hBj using H
  have hEv : ∀ᶠ z in 𝓝[<] (1 : ℝ), ∀ j ∈ T,
      cj j * (1 - z) ^ (k j) ≤ |(P.coeff j).eval z| ∧
      |(P.coeff j).eval z| ≤ Bj j * (1 - z) ^ (k j) := by
    rw [Filter.eventually_all_finset]; exact hBj
  set A := cj j0 * c ^ j0
  have hA : 0 < A := mul_pos (hcj j0 hj0T) (pow_pos hc j0)
  set K := ∑ j ∈ T.erase j0, |Bj j| * C' ^ j
  have hlim : Tendsto (fun z : ℝ => K * (1 - z) ^ (g / 2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have : ContinuousAt (fun z : ℝ => K * (1 - z) ^ (g / 2)) 1 := by
      apply ContinuousAt.mul continuousAt_const
      apply ContinuousAt.rpow_const (continuousAt_const.sub continuousAt_id)
      right; positivity
    have h2 := this.tendsto
    simp only [sub_self] at h2
    rw [Real.zero_rpow (by positivity), mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ z in 𝓝[<] (1 : ℝ), K * (1 - z) ^ (g / 2) < A :=
    hlim.eventually (gt_mem_nhds hA)
  have e3 : ∀ᶠ z in 𝓝[<] (1 : ℝ), z ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨z, hz0, hzl, hzu, hzp, hzs, hz3⟩ :=
    (hf.and (hcl.and (hC.and (hEv.and (hsmall.and e3))))).exists
  set t := 1 - z with ht_def
  have ht0 : 0 < t := by linarith [hz3.2]
  have ht1 : t ≤ 1 := by linarith [hz3.1]
  have hfpos : 0 < f z := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos ht0 α)) hzl
  have hfup : f z ≤ C' * t ^ (α - δ) :=
    hzu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
  -- the main term
  have hsum := evalEval_eq_sum P z (f z)
  rw [hz0, ← Finset.add_sum_erase T _ hj0T] at hsum
  have hmain : A * t ^ (μ j0) ≤ |(P.coeff j0).eval z * f z ^ j0| := by
    rw [abs_mul, abs_pow, abs_of_pos hfpos]
    have h1 := (hzp j0 hj0T).1
    have h2 : (c * t ^ α) ^ j0 ≤ f z ^ j0 :=
      pow_le_pow_left₀ (by positivity) hzl j0
    have h3 : A * t ^ (μ j0) = (cj j0 * t ^ (k j0)) * (c * t ^ α) ^ j0 := by
      simp only [A, μ]
      rw [Real.rpow_add ht0, Real.rpow_natCast, mul_pow, ← Real.rpow_natCast (t ^ α),
        ← Real.rpow_mul ht0.le]
      ring
    rw [h3]
    exact mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  have hrest : ∀ j ∈ T.erase j0, |(P.coeff j).eval z * f z ^ j| ≤
      |Bj j| * C' ^ j * t ^ (μ j0 + g / 2) := by
    intro j hj
    have hjT := Finset.mem_of_mem_erase hj
    have hjne := Finset.ne_of_mem_erase hj
    rw [abs_mul, abs_pow, abs_of_pos hfpos]
    have h1 : |(P.coeff j).eval z| ≤ |Bj j| * t ^ (k j) :=
      (hzp j hjT).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have h2 : f z ^ j ≤ (C' * t ^ (α - δ)) ^ j := pow_le_pow_left₀ hfpos.le hfup j
    have h3 : |Bj j| * t ^ (k j) * (C' * t ^ (α - δ)) ^ j =
        |Bj j| * C' ^ j * t ^ (μ j - δ * j) := by
      simp only [μ]
      rw [mul_pow, ← Real.rpow_natCast (t ^ (α - δ)), ← Real.rpow_mul ht0.le,
        show (k j : ℝ) + α * j - δ * j = (k j : ℝ) + (α - δ) * j by ring,
        Real.rpow_add ht0, Real.rpow_natCast]
      ring
    have h4 : t ^ (μ j - δ * j) ≤ t ^ (μ j0 + g / 2) := by
      apply Real.rpow_le_rpow_of_exponent_ge ht0 ht1
      have := hgap j hjT hjne
      have := hδj j hjT
      linarith
    calc |(P.coeff j).eval z| * f z ^ j ≤ |Bj j| * t ^ (k j) * (C' * t ^ (α - δ)) ^ j :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = |Bj j| * C' ^ j * t ^ (μ j - δ * j) := h3
      _ ≤ |Bj j| * C' ^ j * t ^ (μ j0 + g / 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have htot : |(P.coeff j0).eval z * f z ^ j0| ≤ K * t ^ (μ j0 + g / 2) := by
    have : (P.coeff j0).eval z * f z ^ j0 =
        -∑ j ∈ T.erase j0, (P.coeff j).eval z * f z ^ j := by linarith
    rw [this, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hrest
  have hfin : A * t ^ (μ j0) ≤ K * t ^ (g / 2) * t ^ (μ j0) := by
    have e : K * t ^ (g / 2) * t ^ (μ j0) = K * t ^ (μ j0 + g / 2) := by
      rw [mul_assoc, ← Real.rpow_add ht0, add_comm (g / 2)]
    rw [e]
    exact hmain.trans htot
  have hpos' : 0 < t ^ (μ j0) := Real.rpow_pos_of_pos ht0 _
  have : A ≤ K * t ^ (g / 2) := le_of_mul_le_mul_right hfin hpos'
  linarith


/-! ## Estimates for the period integral -/

open MeasureTheory Set

lemma period_shift (e₁ e₂ e₃ : ℝ) :
    (∫ x in Ioi e₁, 1 / Real.sqrt ((x - e₁) * (x - e₂) * (x - e₃))) =
      ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt (u * (u + (e₁ - e₂)) * (u + (e₁ - e₃))) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) e₁).setIntegral_preimage_emb
    (measurableEmbedding_addRight e₁)
    (fun x => 1 / Real.sqrt ((x - e₁) * (x - e₂) * (x - e₃))) (Ioi e₁)
  rw [← h, Set.preimage_add_const_Ioi, sub_self]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  congr 3 <;> ring_nf

/-- `1/√X = X^(-1/2)` -/
lemma inv_sqrt_eq {X : ℝ} (hX : 0 < X) : 1 / Real.sqrt X = X ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hX.le, one_div]

lemma period_lower {d s : ℝ} (hd : 0 < d) (hds : d < s)
    (hint : IntegrableOn (fun u => 1 / Real.sqrt (u * (u + d) * (u + s))) (Ioi 0)) :
    (1 / 2) * s ^ (-(1 / 2 : ℝ)) ≤ ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt (u * (u + d) * (u + s)) := by
  have hs : 0 < s := hd.trans hds
  have hpt : ∀ u ∈ Ioi s, (8 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ)) ≤
      1 / Real.sqrt (u * (u + d) * (u + s)) := by
    intro u hu
    have hu : s < u := hu
    have hu0 : 0 < u := hs.trans hu
    have hX : 0 < u * (u + d) * (u + s) := by positivity
    rw [inv_sqrt_eq hX]
    have hle : u * (u + d) * (u + s) ≤ 8 * u ^ 3 := by
      have h1 : u + d ≤ 2 * u := by linarith
      have h2 : u + s ≤ 2 * u := by linarith
      have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
      calc u * (u + d) * (u + s) = u * ((u + d) * (u + s)) := by ring
        _ ≤ u * (2 * u * (2 * u)) := mul_le_mul_of_nonneg_left h3 hu0.le
        _ = 4 * u ^ 3 := by ring
        _ ≤ 8 * u ^ 3 := by nlinarith [pow_pos hu0 3]
    calc (8 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ)) = (8 * u ^ 3) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hu0.le]
          norm_num
      _ ≤ (u * (u + d) * (u + s)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hX hle (by norm_num)
  have hint2 : IntegrableOn (fun u : ℝ => (8 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ))) (Ioi s) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hs).const_mul _
  have h1 : ∫ u in Ioi s, (8 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ)) ≤
      ∫ u in Ioi s, 1 / Real.sqrt (u * (u + d) * (u + s)) :=
    setIntegral_mono_on hint2 (hint.mono_set (Ioi_subset_Ioi hs.le)) measurableSet_Ioi hpt
  have h2 : ∫ u in Ioi s, 1 / Real.sqrt (u * (u + d) * (u + s)) ≤
      ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt (u * (u + d) * (u + s)) := by
    apply setIntegral_mono_set hint
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      positivity
    · exact (Ioi_subset_Ioi hs.le).eventuallyLE
  have h3 : ∫ u in Ioi s, (8 : ℝ) ^ (-(1 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ)) =
      (8 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * s ^ (-(1 / 2 : ℝ))) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs]
    norm_num
    ring
  have h4 : (1 / 2 : ℝ) ≤ (8 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    have : Real.sqrt 8 ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have h5 : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs.le _
  calc (1 / 2) * s ^ (-(1 / 2 : ℝ)) ≤ (8 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 * s ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right h4 h5
    _ = (8 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * s ^ (-(1 / 2 : ℝ))) := by ring
    _ ≤ _ := h3 ▸ h1.trans h2

lemma period_upper {d s ε : ℝ} (hd : 0 < d) (hds : d < s) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hint : IntegrableOn (fun u => 1 / Real.sqrt (u * (u + d) * (u + s))) (Ioi 0)) :
    ∫ u in Ioi (0 : ℝ), 1 / Real.sqrt (u * (u + d) * (u + s)) ≤
      s ^ (-(1 / 2 : ℝ)) * (d ^ (-ε) * s ^ ε / ε + 2) := by
  have hs : 0 < s := hd.trans hds
  have hsplit := setIntegral_union (μ := volume)
    (f := fun u => 1 / Real.sqrt (u * (u + d) * (u + s)))
    (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := s)) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hs.le))
  rw [Ioc_union_Ioi_eq_Ioi hs.le] at hsplit
  rw [hsplit]
  -- piece on (0, s]
  have hpt1 : ∀ u ∈ Ioc (0 : ℝ) s, 1 / Real.sqrt (u * (u + d) * (u + s)) ≤
      s ^ (-(1 / 2 : ℝ)) * d ^ (-ε) * u ^ (ε - 1) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hX : 0 < u * (u + d) * (u + s) := by positivity
    rw [inv_sqrt_eq hX]
    have hamgm : d ^ (2 * ε) * u ^ (1 - 2 * ε) ≤ u + d := by
      have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 * ε) (w₂ := 1 - 2 * ε)
        (p₁ := d) (p₂ := u) (by linarith) (by linarith) hd.le hu0.le (by ring)
      nlinarith
    have hY : 0 < s * d ^ (2 * ε) * u ^ (2 - 2 * ε) := by positivity
    have hle : s * d ^ (2 * ε) * u ^ (2 - 2 * ε) ≤ u * (u + d) * (u + s) := by
      have e : u ^ (2 - 2 * ε) = u * u ^ (1 - 2 * ε) := by
        rw [show (2 : ℝ) - 2 * ε = 1 + (1 - 2 * ε) by ring, Real.rpow_add hu0, Real.rpow_one]
      rw [e]
      have h1 : s ≤ u + s := by linarith
      have h2 : 0 ≤ d ^ (2 * ε) * u ^ (1 - 2 * ε) := by positivity
      calc s * d ^ (2 * ε) * (u * u ^ (1 - 2 * ε)) = u * (d ^ (2 * ε) * u ^ (1 - 2 * ε)) * s := by
            ring
        _ ≤ u * (u + d) * (u + s) := by
            apply mul_le_mul _ h1 hs.le (by positivity)
            exact mul_le_mul_of_nonneg_left hamgm hu0.le
    calc (u * (u + d) * (u + s)) ^ (-(1 / 2 : ℝ)) ≤ (s * d ^ (2 * ε) * u ^ (2 - 2 * ε)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hY hle (by norm_num)
      _ = s ^ (-(1 / 2 : ℝ)) * d ^ (-ε) * u ^ (ε - 1) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd.le,
            ← Real.rpow_mul hu0.le]
          congr 2 <;> ring_nf
  have hint1 : IntegrableOn (fun u : ℝ => s ^ (-(1 / 2 : ℝ)) * d ^ (-ε) * u ^ (ε - 1)) (Ioc 0 s) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s)
      (by linarith : (-1 : ℝ) < ε - 1))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le] at this
    exact this.const_mul _
  have hI1 : ∫ u in Ioc (0 : ℝ) s, 1 / Real.sqrt (u * (u + d) * (u + s)) ≤
      s ^ (-(1 / 2 : ℝ)) * (d ^ (-ε) * s ^ ε / ε) := by
    refine (setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self) hint1 measurableSet_Ioc
      hpt1).trans (le_of_eq ?_)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hs.le,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < ε - 1))]
    rw [show ε - 1 + 1 = ε by ring, Real.zero_rpow hε.ne']
    ring
  -- piece on (s, ∞)
  have hpt2 : ∀ u ∈ Ioi s, 1 / Real.sqrt (u * (u + d) * (u + s)) ≤ u ^ (-(3 / 2 : ℝ)) := by
    intro u hu
    have hu : s < u := hu
    have hu0 : 0 < u := hs.trans hu
    have hX : 0 < u * (u + d) * (u + s) := by positivity
    rw [inv_sqrt_eq hX]
    have hle : u ^ 3 ≤ u * (u + d) * (u + s) := by
      have h1 : u ≤ u + d := by linarith
      have h2 : u ≤ u + s := by linarith
      have h3 := mul_le_mul h1 h2 hu0.le (by positivity)
      calc u ^ 3 = u * (u * u) := by ring
        _ ≤ u * ((u + d) * (u + s)) := mul_le_mul_of_nonneg_left h3 hu0.le
        _ = u * (u + d) * (u + s) := by ring
    calc (u * (u + d) * (u + s)) ^ (-(1 / 2 : ℝ)) ≤ (u ^ 3) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num)
      _ = u ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hI2 : ∫ u in Ioi s, 1 / Real.sqrt (u * (u + d) * (u + s)) ≤ 2 * s ^ (-(1 / 2 : ℝ)) := by
    refine (setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hs.le))
      (integrableOn_Ioi_rpow_of_lt (by norm_num) hs) measurableSet_Ioi hpt2).trans (le_of_eq ?_)
    rw [integral_Ioi_rpow_of_lt (by norm_num) hs]
    norm_num
    ring
  calc _ ≤ s ^ (-(1 / 2 : ℝ)) * (d ^ (-ε) * s ^ ε / ε) + 2 * s ^ (-(1 / 2 : ℝ)) :=
        add_le_add hI1 hI2
    _ = _ := by ring


/-! ## Bookkeeping for the upper bound -/

lemma upper_log {t s d cd ε δ : ℝ} {N : ℕ} (ht0 : 0 < t) (ht1 : t < 1) (hd : 0 < d) (hds : d < s)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 4) (hcd : 0 < cd) (hdl : cd * t ^ N ≤ d)
    (hNε : (N : ℝ) * ε ≤ δ / 4) (hδ : 0 < δ)
    (hI : t ^ (-Real.sqrt 2) ≤ 2 * (s ^ (-(1 / 2 : ℝ)) * (d ^ (-ε) * s ^ ε / ε + 2))) :
    s ≤ Real.exp ((Real.log (2 * (1 / ε + 2)) - ε * Real.log cd) / (1 / 2 - ε)) *
      t ^ (2 * Real.sqrt 2 - δ) := by
  have hs : 0 < s := hd.trans hds
  have hX : 1 ≤ d ^ (-ε) * s ^ ε := by
    rw [Real.rpow_neg hd.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hd ε)]
    exact Real.rpow_le_rpow hd.le hds.le hε.le
  set K1 := 2 * (1 / ε + 2) with hK1
  have hK1pos : 0 < K1 := by positivity
  have h1 : t ^ (-Real.sqrt 2) ≤ K1 * s ^ (-(1 / 2 : ℝ)) * d ^ (-ε) * s ^ ε := by
    refine hI.trans ?_
    have hsp : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs _
    have : d ^ (-ε) * s ^ ε / ε + 2 ≤ (1 / ε + 2) * (d ^ (-ε) * s ^ ε) := by
      rw [div_eq_mul_one_div, add_mul]; nlinarith
    calc 2 * (s ^ (-(1 / 2 : ℝ)) * (d ^ (-ε) * s ^ ε / ε + 2))
        ≤ 2 * (s ^ (-(1 / 2 : ℝ)) * ((1 / ε + 2) * (d ^ (-ε) * s ^ ε))) := by gcongr
      _ = K1 * s ^ (-(1 / 2 : ℝ)) * d ^ (-ε) * s ^ ε := by rw [hK1]; ring
  have hl1 := Real.log_le_log (Real.rpow_pos_of_pos ht0 _) h1
  have hdpos : 0 < d ^ (-ε) := Real.rpow_pos_of_pos hd _
  rw [Real.log_rpow ht0, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hs _).ne',
    Real.log_mul (by positivity) hdpos.ne', Real.log_mul hK1pos.ne' (Real.rpow_pos_of_pos hs _).ne',
    Real.log_rpow hs, Real.log_rpow hd, Real.log_rpow hs] at hl1
  have hl2 := Real.log_le_log (by positivity) hdl
  rw [Real.log_mul hcd.ne' (by positivity), Real.log_pow] at hl2
  have hLt : Real.log t < 0 := Real.log_neg ht0 ht1
  set Ls := Real.log s
  set Lt := Real.log t
  set Ld := Real.log d
  set p := 1 / 2 - ε with hp
  have hppos : 0 < p := by rw [hp]; linarith
  have hp4 : 1 / 4 ≤ p := by rw [hp]; linarith
  set B := Real.log K1 - ε * Real.log cd
  -- p * Ls ≤ B + (√2 - N ε) Lt
  have hmain : p * Ls ≤ B + (Real.sqrt 2 - N * ε) * Lt := by
    have h3 : ε * (Real.log cd + N * Lt) ≤ ε * Ld := mul_le_mul_of_nonneg_left hl2 hε.le
    rw [hp]
    nlinarith
  have hexp : (Real.sqrt 2 - N * ε) * Lt ≤ p * (2 * Real.sqrt 2 - δ) * Lt := by
    apply mul_le_mul_of_nonpos_right _ hLt.le
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have : p * (2 * Real.sqrt 2 - δ) = Real.sqrt 2 - 2 * Real.sqrt 2 * ε - p * δ := by
      rw [hp]; ring
    rw [this]
    nlinarith
  have hfin : Ls ≤ B / p + (2 * Real.sqrt 2 - δ) * Lt := by
    rw [div_add' _ _ _ hppos.ne', le_div_iff₀ hppos]
    nlinarith
  calc s = Real.exp Ls := (Real.exp_log hs).symm
    _ ≤ Real.exp (B / p + (2 * Real.sqrt 2 - δ) * Lt) := Real.exp_le_exp.mpr hfin
    _ = Real.exp (B / p) * t ^ (2 * Real.sqrt 2 - δ) := by
        rw [Real.exp_add, Real.rpow_def_of_pos ht0, mul_comm Lt]

/-! ## The disproof -/

theorem disproof_main : ¬ (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
      ∃ e₁ e₂ e₃ : ℝ → ℝ,
        IsAlgebraicFunction e₁ ∧ IsAlgebraicFunction e₂ ∧ IsAlgebraicFunction e₃ ∧
        ∀ z ∈ Set.Ioo (0 : ℝ) 1,
          e₃ z < e₂ z ∧ e₂ z < e₁ z ∧
          realPeriod (e₁ z) (e₂ z) (e₃ z) = ordinaryHypergeometric a b c z) := by
  intro H
  obtain ⟨e₁, e₂, e₃, h1, h2, h3, h⟩ := H (Real.sqrt 2) 1 1 (by positivity) one_pos one_pos
  set s : ℝ → ℝ := fun z => e₁ z - e₃ z with hs_def
  set d : ℝ → ℝ := fun z => e₁ z - e₂ z with hd_def
  have hs_alg : IsAlgebraicFunction s := isAlg_sub h1 h3
  have hd_alg : IsAlgebraicFunction d := isAlg_sub h1 h2
  have hd_pos : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < d z := fun z hz => by
    have := h z hz; simp only [hd_def]; linarith
  have hds : ∀ z ∈ Ioo (0 : ℝ) 1, d z < s z := fun z hz => by
    have := h z hz; simp only [hd_def, hs_def]; linarith
  have hkey : ∀ z ∈ Ioo (0 : ℝ) 1,
      IntegrableOn (fun u => 1 / Real.sqrt (u * (u + d z) * (u + s z))) (Ioi 0) ∧
      2 * (∫ u in Ioi (0 : ℝ), 1 / Real.sqrt (u * (u + d z) * (u + s z))) =
        (1 - z) ^ (-Real.sqrt 2) := by
    intro z hz
    have e := (h z hz).2.2
    rw [hyp_eq z hz, realPeriod, period_shift] at e
    refine ⟨?_, e⟩
    by_contra hni
    rw [integral_undef hni, mul_zero] at e
    have : 0 < (1 - z) ^ (-Real.sqrt 2) := Real.rpow_pos_of_pos (by linarith [hz.2]) _
    linarith
  have e3 : ∀ᶠ z in 𝓝[<] (1 : ℝ), z ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hlow : ∃ c > 0, ∀ᶠ z in 𝓝[<] (1 : ℝ), c * (1 - z) ^ (2 * Real.sqrt 2) ≤ s z := by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [e3] with z hz
    obtain ⟨hint, heq⟩ := hkey z hz
    have hsz : 0 < s z := (hd_pos z hz).trans (hds z hz)
    have ht : 0 < 1 - z := by linarith [hz.2]
    have hlb := period_lower (hd_pos z hz) (hds z hz) hint
    have hle : s z ^ (-(1 / 2 : ℝ)) ≤ (1 - z) ^ (-Real.sqrt 2) := by linarith
    have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hsz _) hle
      (by norm_num : (-2 : ℝ) ≤ 0)
    rw [← Real.rpow_mul ht.le, ← Real.rpow_mul hsz.le] at this
    rw [one_mul]
    convert this using 2
    · ring
    · norm_num
  have hup : ∀ δ > 0, ∃ C : ℝ, ∀ᶠ z in 𝓝[<] (1 : ℝ),
      s z ≤ C * (1 - z) ^ (2 * Real.sqrt 2 - δ) := by
    intro δ hδ
    obtain ⟨cd, hcd, N, hN⟩ := alg_lower hd_alg hd_pos
    set ε := min (1 / 4) (δ / (4 * ((N : ℝ) + 1))) with hε_def
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε2 : ε ≤ 1 / 4 := min_le_left _ _
    have hNε : (N : ℝ) * ε ≤ δ / 4 := by
      have h' : ε ≤ δ / (4 * ((N : ℝ) + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h'
      have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
      nlinarith
    refine ⟨Real.exp ((Real.log (2 * (1 / ε + 2)) - ε * Real.log cd) / (1 / 2 - ε)), ?_⟩
    filter_upwards [e3, hN] with z hz hdl
    obtain ⟨hint, heq⟩ := hkey z hz
    have hub := period_upper (hd_pos z hz) (hds z hz) hε (by linarith) hint
    exact upper_log (by linarith [hz.2]) (by linarith [hz.1]) (hd_pos z hz) (hds z hz) hε hε2 hcd
      hdl hNε hδ (by rw [← heq]; linarith)
  obtain ⟨P, hP, hPs⟩ := hs_alg
  have hirr : Irrational (2 * Real.sqrt 2) := by
    have := irrational_sqrt_two.natCast_mul (m := 2) two_ne_zero
    simpa using this
  have hPev : ∀ᶠ z in 𝓝[<] (1 : ℝ), P.evalEval z (s z) = 0 := by
    filter_upwards [e3] with z hz
    exact hPs z hz
  exact newton P hP s hPev (2 * Real.sqrt 2) hirr hlow hup

end OMA.P278414

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278414.main) := by
  intro H
  exact OMA.P278414.disproof_main H
