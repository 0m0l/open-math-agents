import OMAStatements.S_arxiv_2206_01697

namespace ARXIV2206_01697

section
open Complex Polynomial
open scoped BigOperators Topology

/-- The target Koebe constant `(1/4) sec^2(pi / m)` matching `OMA.S_arxiv_2206_01697.main`. -/
noncomputable def koebeConst (m : ℕ) : ℝ :=
  1 / 4 * (1 / Real.cos (Real.pi / m) ^ 2)

/-- Real polynomial underlying `OMA.S_arxiv_2206_01697.poly`. -/
noncomputable def realPoly (N : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  Polynomial.X + ∑ j ∈ Finset.Icc 2 N, Polynomial.C (a j) * Polynomial.X ^ j

lemma poly_eq_aeval (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    OMA.S_arxiv_2206_01697.poly N a z = Polynomial.aeval z (realPoly N a) := by
  simp only [OMA.S_arxiv_2206_01697.poly, realPoly, map_add, map_sum, map_mul, map_pow,
    Polynomial.aeval_X, Polynomial.aeval_C]
  rfl

lemma poly_zero (N : ℕ) (a : ℕ → ℝ) :
    OMA.S_arxiv_2206_01697.poly N a 0 = 0 := by
  simp only [OMA.S_arxiv_2206_01697.poly, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj0 : j ≠ 0 := by
    have := (Finset.mem_Icc.mp hj).1
    omega
  simp [zero_pow hj0]

lemma poly_conj (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    OMA.S_arxiv_2206_01697.poly N a (starRingEnd ℂ z) =
      starRingEnd ℂ (OMA.S_arxiv_2206_01697.poly N a z) := by
  simp only [OMA.S_arxiv_2206_01697.poly, map_add, map_sum, map_mul, map_pow, Complex.conj_ofReal]

lemma poly_continuous (N : ℕ) (a : ℕ → ℝ) :
    Continuous (OMA.S_arxiv_2206_01697.poly N a) := by
  unfold OMA.S_arxiv_2206_01697.poly
  fun_prop

lemma hasDerivAt_poly_zero (N : ℕ) (a : ℕ → ℝ) :
    HasDerivAt (OMA.S_arxiv_2206_01697.poly N a) 1 0 := by
  have hsum : HasDerivAt
      (fun z : ℂ => ∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * z ^ j) 0 0 := by
    have h1 : HasDerivAt
        (fun z : ℂ => ∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * z ^ j)
        (∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * ((j : ℂ) * (0 : ℂ) ^ (j - 1))) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact (hasDerivAt_pow j (0 : ℂ)).const_mul (a j : ℂ)
    convert h1 using 1
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j - 1 ≠ 0 := by omega
    simp [zero_pow hjm]
  have h2 : HasDerivAt (OMA.S_arxiv_2206_01697.poly N a) (1 + 0) 0 := by
    change HasDerivAt (fun z : ℂ => z + ∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * z ^ j) (1 + 0) 0
    exact (hasDerivAt_id (0 : ℂ)).fun_add hsum
  simpa using h2

lemma poly_analyticOnNhd (N : ℕ) (a : ℕ → ℝ) :
    AnalyticOnNhd ℂ (OMA.S_arxiv_2206_01697.poly N a) Set.univ := by
  intro z _
  unfold OMA.S_arxiv_2206_01697.poly
  refine analyticAt_id.add ?_
  refine Finset.analyticAt_fun_sum (Finset.Icc 2 N) fun j _ => ?_
  exact analyticAt_const.mul (analyticAt_id.pow j)

lemma poly_isOpenMap (N : ℕ) (a : ℕ → ℝ) :
    IsOpenMap (OMA.S_arxiv_2206_01697.poly N a) := by
  have h := (poly_analyticOnNhd N a).is_constant_or_isOpen isPreconnected_univ
  rcases h with ⟨w, hw⟩ | hopen
  · exfalso
    have hconst : OMA.S_arxiv_2206_01697.poly N a = fun _ => w :=
      funext fun z => hw z (Set.mem_univ z)
    have hd0 : HasDerivAt (OMA.S_arxiv_2206_01697.poly N a) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 w
    have h10 : (1 : ℂ) = 0 := (hasDerivAt_poly_zero N a).unique hd0
    exact one_ne_zero h10
  · intro s hs
    exact hopen s (Set.subset_univ s) hs

/-- Open-mapping + compactness covering principle (replaces Rouche's theorem on any compact
neighborhood `K` of `0` with `interior K ⊆ D`). -/
theorem ball_subset_image_of_norm_ge_on_frontier {N : ℕ} {a : ℕ → ℝ}
    {K : Set ℂ} {r : ℝ}
    (hK_comp : IsCompact K) (h0 : (0 : ℂ) ∈ interior K)
    (hK_sub : interior K ⊆ Metric.ball (0 : ℂ) 1)
    (hbdry : ∀ z ∈ frontier K, r ≤ ‖OMA.S_arxiv_2206_01697.poly N a z‖) :
    Metric.ball (0 : ℂ) r ⊆ OMA.S_arxiv_2206_01697.poly N a '' Metric.ball (0 : ℂ) 1 := by
  intro w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  let U := OMA.S_arxiv_2206_01697.poly N a '' interior K
  have hU_open : IsOpen U := poly_isOpenMap N a (interior K) isOpen_interior
  let seg : ℝ → ℂ := fun t => (t : ℂ) * w
  have hseg_cont : Continuous seg := by fun_prop
  let S : Set ℝ := {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ seg t ∈ U}
  have hS_open : IsOpen (seg ⁻¹' U) := hU_open.preimage hseg_cont
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_refl 0, zero_le_one⟩, ?_⟩
    exact ⟨0, h0, by simp [seg, poly_zero]⟩
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq t hseq ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 :=
      isClosed_Icc.mem_of_tendsto ht (Filter.Eventually.of_forall fun n => (hseq n).1)
    choose z hz_int hz_eq using fun n => (hseq n).2
    have hz_K : ∀ n, z n ∈ K := fun n => interior_subset (hz_int n)
    obtain ⟨zstar, hzstar_K, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact hz_K
    have hp_lim : Filter.Tendsto (fun n => OMA.S_arxiv_2206_01697.poly N a (z (φ n)))
        Filter.atTop (𝓝 (OMA.S_arxiv_2206_01697.poly N a zstar)) :=
      (poly_continuous N a).continuousAt.tendsto.comp hφ_lim
    have hseg_lim : Filter.Tendsto (fun n => seg (seq (φ n)))
        Filter.atTop (𝓝 (seg t)) :=
      hseg_cont.continuousAt.tendsto.comp (ht.comp hφ_mono.tendsto_atTop)
    have heq_seq : (fun n => OMA.S_arxiv_2206_01697.poly N a (z (φ n))) =
        (fun n => seg (seq (φ n))) := funext fun n => hz_eq (φ n)
    rw [heq_seq] at hp_lim
    have hp_eq : OMA.S_arxiv_2206_01697.poly N a zstar = seg t :=
      tendsto_nhds_unique hp_lim hseg_lim
    have hzstar_not_fr : zstar ∉ frontier K := by
      intro hfr
      have hge := hbdry zstar hfr
      rw [hp_eq] at hge
      have hnorm : ‖seg t‖ ≤ ‖w‖ := by
        simp only [seg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ht_icc.1]
        nlinarith [ht_icc.2, norm_nonneg w]
      linarith
    have hzstar_int : zstar ∈ interior K := by
      have hcl : zstar ∈ closure K := subset_closure hzstar_K
      by_contra hni
      exact hzstar_not_fr ⟨hcl, hni⟩
    exact ⟨ht_icc, zstar, hzstar_int, hp_eq⟩
  have hsub_icc : Set.Icc (0 : ℝ) 1 ⊆ seg ⁻¹' U := by
    have hconn := isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨t1, ht1_icc, ht1_not⟩ := hnot
    have hcover : Set.Icc (0 : ℝ) 1 ⊆ (seg ⁻¹' U) ∪ Sᶜ := by
      intro x hx
      by_cases hxU : x ∈ seg ⁻¹' U
      · exact Or.inl hxU
      · exact Or.inr fun h => hxU h.2
    have hne1 : (Set.Icc (0 : ℝ) 1 ∩ (seg ⁻¹' U)).Nonempty := ⟨0, h0_mem.1, h0_mem.2⟩
    have hne2 : (Set.Icc (0 : ℝ) 1 ∩ Sᶜ).Nonempty := ⟨t1, ht1_icc, fun h => ht1_not h.2⟩
    obtain ⟨x, hx_icc, hx1, hx2⟩ := hconn (seg ⁻¹' U) Sᶜ hS_open hS_closed.isOpen_compl
      hcover hne1 hne2
    exact hx2 ⟨hx_icc, hx1⟩
  have h1 : seg 1 ∈ U := hsub_icc ⟨zero_le_one, le_refl 1⟩
  rcases h1 with ⟨z, hz_int, hz_eq⟩
  refine ⟨z, hK_sub hz_int, ?_⟩
  simpa [seg] using hz_eq

/-- Normalized Chebyshev polynomials of the second kind: `e_j(v) = U_j(v/2)`. -/
noncomputable def chebE : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * chebE (n + 1) - chebE n

lemma chebE_zero : chebE 0 = 1 := rfl
lemma chebE_one : chebE 1 = Polynomial.X := rfl
lemma chebE_succ_succ (n : ℕ) :
    chebE (n + 2) = Polynomial.X * chebE (n + 1) - chebE n := rfl

lemma chebE_natDegree_le : ∀ n : ℕ, (chebE n).natDegree ≤ n
  | 0 => by simp [chebE]
  | 1 => by simp [chebE]
  | n + 2 => by
    rw [chebE_succ_succ]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_mul_le) ?_
      have h1 := chebE_natDegree_le (n + 1)
      simp only [Polynomial.natDegree_X]
      omega
    · exact le_trans (chebE_natDegree_le n) (by omega)

lemma chebE_two_cos (t : ℝ) : ∀ n : ℕ,
    (chebE n).eval (2 * Real.cos t) * Real.sin t = Real.sin (((n + 1 : ℕ) : ℝ) * t)
  | 0 => by simp [chebE]
  | 1 => by
    simp only [chebE, Polynomial.eval_X]
    have h := Real.sin_two_mul t
    have h2 : (((1 + 1 : ℕ) : ℝ) * t) = 2 * t := by push_cast; ring
    rw [h2]
    linarith
  | n + 2 => by
    rw [chebE_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    have ih1 := chebE_two_cos t (n + 1)
    have ih0 := chebE_two_cos t n
    have htrig : Real.sin (((n + 3 : ℕ) : ℝ) * t) + Real.sin (((n + 1 : ℕ) : ℝ) * t) =
        2 * Real.cos t * Real.sin (((n + 2 : ℕ) : ℝ) * t) := by
      have hA : (((n + 3 : ℕ) : ℝ) * t) = (((n + 2 : ℕ) : ℝ) * t) + t := by push_cast; ring
      have hB : (((n + 1 : ℕ) : ℝ) * t) = (((n + 2 : ℕ) : ℝ) * t) - t := by push_cast; ring
      rw [hA, hB, Real.sin_add, Real.sin_sub]
      ring
    calc
      (2 * Real.cos t * (chebE (n + 1)).eval (2 * Real.cos t) -
          (chebE n).eval (2 * Real.cos t)) * Real.sin t
        = 2 * Real.cos t * ((chebE (n + 1)).eval (2 * Real.cos t) * Real.sin t) -
            (chebE n).eval (2 * Real.cos t) * Real.sin t := by ring
      _ = 2 * Real.cos t * Real.sin (((n + 2 : ℕ) : ℝ) * t) -
            Real.sin (((n + 1 : ℕ) : ℝ) * t) := by rw [ih1, ih0]
      _ = Real.sin (((n + 3 : ℕ) : ℝ) * t) := by linarith

/-- Associated real polynomial `H(v) = ∑_{j=1}^N a_j e_{j-1}(v)` with `a_1 = 1`. -/
noncomputable def trPoly (N : ℕ) (a : ℕ → ℝ) : Polynomial ℝ :=
  chebE 0 + ∑ j ∈ Finset.Icc 2 N, Polynomial.C (a j) * chebE (j - 1)

lemma trPoly_natDegree_le {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) :
    (trPoly N a).natDegree ≤ N - 1 := by
  unfold trPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · simp [chebE]
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    refine le_trans (Polynomial.natDegree_C_mul_le (a j) (chebE (j - 1))) ?_
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    exact le_trans (chebE_natDegree_le (j - 1)) (by omega)

lemma im_poly_exp_I (N : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    (OMA.S_arxiv_2206_01697.poly N a (Complex.exp (t * Complex.I))).im =
      Real.sin t * (trPoly N a).eval (2 * Real.cos t) := by
  unfold OMA.S_arxiv_2206_01697.poly trPoly
  simp only [Complex.add_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Polynomial.eval_add, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, mul_add, Finset.mul_sum]
  congr 1
  · simp [chebE, Complex.exp_ofReal_mul_I_im]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hexp : (Complex.exp ((t : ℂ) * Complex.I)) ^ j =
        Complex.exp ((((j : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_im]
    have hch := chebE_two_cos t (j - 1)
    have hsub : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by
      have : j - 1 + 1 = j := Nat.sub_add_cancel hj1
      rw [this]
    rw [hsub] at hch
    rw [← hch]
    ring

/-- Every real univalent polynomial in `S(N)` is typically real: `Im p(z) > 0` on the open upper
half-disk. -/
lemma im_poly_pos_of_inS {N : ℕ} {a : ℕ → ℝ} (hS : OMA.S_arxiv_2206_01697.InS N a) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < z.im → 0 < (OMA.S_arxiv_2206_01697.poly N a z).im := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | 0 < z.im}
  have hU_conv : Convex ℝ U := by
    refine (convex_ball (0 : ℂ) 1).inter ?_
    intro x hx y hy s t hs ht hst
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (s • x + t • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases lt_or_eq_of_le hs with hs' | rfl
    · nlinarith
    · have ht1 : t = 1 := by linarith
      rw [ht1]; linarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hne0 : ∀ z ∈ U, (OMA.S_arxiv_2206_01697.poly N a z).im ≠ 0 := by
    intro z hz him0
    have hconj : starRingEnd ℂ (OMA.S_arxiv_2206_01697.poly N a z) =
        OMA.S_arxiv_2206_01697.poly N a z := Complex.conj_eq_iff_im.mpr him0
    have heq : OMA.S_arxiv_2206_01697.poly N a (starRingEnd ℂ z) =
        OMA.S_arxiv_2206_01697.poly N a z := by rw [poly_conj, hconj]
    have hzb : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]
      simpa [Metric.mem_ball, dist_zero_right] using hz.1
    have hz_eq := hS hzb hz.1 heq
    have him_eq : -z.im = z.im := by
      have := congrArg Complex.im hz_eq
      simpa using this
    have hz_im : 0 < z.im := hz.2
    linarith
  -- Near 0 along the positive imaginary axis, Im p(i y) = y + O(y^2) > 0.
  have hpos_ex : ∃ z0 ∈ U, 0 < (OMA.S_arxiv_2206_01697.poly N a z0).im := by
    let M : ℝ := ∑ j ∈ Finset.Icc 2 N, |a j|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    let y0 : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
    have hy0_pos : 0 < y0 := lt_min (by norm_num) (by positivity)
    have hy0_le_half : y0 ≤ 1 / 2 := min_le_left _ _
    have hy0_lt_1 : y0 < 1 := by linarith
    have hy0_le_inv : y0 ≤ 1 / (2 * (M + 1)) := min_le_right _ _
    have hMy0 : M * y0 ≤ 1 / 2 := by
      have h1 : y0 * (2 * (M + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hy0_le_inv
      nlinarith
    have hrem : |∑ j ∈ Finset.Icc 2 N, ((a j : ℂ) * ((y0 : ℂ) * Complex.I) ^ j).im| ≤
        M * y0 ^ 2 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hnorm_im : |((a j : ℂ) * ((y0 : ℂ) * Complex.I) ^ j).im| ≤
          ‖(a j : ℂ) * ((y0 : ℂ) * Complex.I) ^ j‖ := Complex.abs_im_le_norm _
      refine le_trans hnorm_im ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0_pos, Complex.norm_I, mul_one]
      have hpow : y0 ^ j ≤ y0 ^ 2 :=
        pow_le_pow_of_le_one (le_of_lt hy0_pos) (le_of_lt hy0_lt_1) hj2
      nlinarith [abs_nonneg (a j)]
    have him_pos : 0 < (OMA.S_arxiv_2206_01697.poly N a ((y0 : ℂ) * Complex.I)).im := by
      rw [OMA.S_arxiv_2206_01697.poly, Complex.add_im, Complex.im_sum]
      have hyi : ((y0 : ℂ) * Complex.I).im = y0 := by simp
      rw [hyi]
      have habs := (abs_le.mp hrem).1
      nlinarith
    refine ⟨(y0 : ℂ) * Complex.I, ⟨?_, ?_⟩, him_pos⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs, abs_of_pos hy0_pos]
      exact hy0_lt_1
    · change 0 < ((y0 : ℂ) * Complex.I).im
      simpa using hy0_pos
  obtain ⟨z0, hz0_U, hz0_pos⟩ := hpos_ex
  intro z hz_ball hz_im
  have hz_U : z ∈ U := ⟨hz_ball, hz_im⟩
  by_contra hnot
  have hneg : (OMA.S_arxiv_2206_01697.poly N a z).im < 0 :=
    lt_of_le_of_ne (not_lt.mp hnot) (hne0 z hz_U)
  let f : ℂ → ℝ := fun w => (OMA.S_arxiv_2206_01697.poly N a w).im
  have hf_cont : Continuous f := Complex.continuous_im.comp (poly_continuous N a)
  have hcov : U ⊆ f ⁻¹' Set.Ioi 0 ∪ f ⁻¹' Set.Iio 0 := by
    intro w hw
    rcases lt_or_gt_of_ne (hne0 w hw) with hlt | hgt
    · exact Or.inr hlt
    · exact Or.inl hgt
  obtain ⟨w, _, hw1, hw2⟩ := hU_conn (f ⁻¹' Set.Ioi 0) (f ⁻¹' Set.Iio 0)
    (isOpen_Ioi.preimage hf_cont) (isOpen_Iio.preimage hf_cont)
    hcov ⟨z0, hz0_U, hz0_pos⟩ ⟨z, hz_U, hneg⟩
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio] at hw1 hw2
  exact lt_asymm hw1 hw2

/-- Boundary criterion (Gushchin Lemma 1): if `p ∈ S(N)`, then `H(v) ≥ 0` for all `v ∈ [-2, 2]`. -/
theorem trPoly_nonneg_of_inS {N : ℕ} {a : ℕ → ℝ} (hS : OMA.S_arxiv_2206_01697.InS N a) :
    ∀ v ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ (trPoly N a).eval v := by
  have hopen : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, 0 ≤ (trPoly N a).eval (2 * Real.cos t) := by
    intro t ht
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    have hlim : Filter.Tendsto
        (fun r : ℝ => (OMA.S_arxiv_2206_01697.poly N a ((r : ℂ) * Complex.exp (t * Complex.I))).im)
        (𝓝[<] (1 : ℝ))
        (𝓝 ((OMA.S_arxiv_2206_01697.poly N a (Complex.exp (t * Complex.I))).im)) := by
      have hc : Continuous (fun r : ℝ =>
          (OMA.S_arxiv_2206_01697.poly N a ((r : ℂ) * Complex.exp (t * Complex.I))).im) :=
        Complex.continuous_im.comp ((poly_continuous N a).comp
          (Complex.continuous_ofReal.mul continuous_const))
      have hca := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using hca
    have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        0 ≤ (OMA.S_arxiv_2206_01697.poly N a ((r : ℂ) * Complex.exp (t * Complex.I))).im := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
      have hnorm : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2
      have him : 0 < ((r : ℂ) * Complex.exp (t * Complex.I)).im := by
        rw [Complex.exp_mul_I]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
          Complex.sin_ofReal_im, Complex.I_re, mul_zero, zero_add]
        exact mul_pos hr.1 hsin
      exact le_of_lt (im_poly_pos_of_inS hS _ (by simpa [Metric.mem_ball] using hnorm) him)
    have hge : 0 ≤ (OMA.S_arxiv_2206_01697.poly N a (Complex.exp (t * Complex.I))).im :=
      ge_of_tendsto hlim hev
    rw [im_poly_exp_I] at hge
    exact nonneg_of_mul_nonneg_right hge hsin
  intro v hv
  have hmem : v / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcos : 2 * Real.cos (Real.arccos (v / 2)) = v := by
    rw [Real.cos_arccos hmem.1 hmem.2]; ring
  have harc_mem : Real.arccos (v / 2) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_cases h0 : Real.arccos (v / 2) = 0
  · rw [← hcos, h0]
    have hlim : Filter.Tendsto (fun t : ℝ => (trPoly N a).eval (2 * Real.cos t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((trPoly N a).eval (2 * Real.cos 0))) := by
      have hc : Continuous (fun t : ℝ => (trPoly N a).eval (2 * Real.cos t)) :=
        (trPoly N a).continuous.comp (continuous_const.mul Real.continuous_cos)
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    exact hopen t ht
  · by_cases hpi : Real.arccos (v / 2) = Real.pi
    · rw [← hcos, hpi]
      have hlim : Filter.Tendsto (fun t : ℝ => (trPoly N a).eval (2 * Real.cos t))
          (𝓝[<] Real.pi) (𝓝 ((trPoly N a).eval (2 * Real.cos Real.pi))) := by
        have hc : Continuous (fun t : ℝ => (trPoly N a).eval (2 * Real.cos t)) :=
          (trPoly N a).continuous.comp (continuous_const.mul Real.continuous_cos)
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with t ht
      exact hopen t ht
    · rw [← hcos]
      exact hopen _ ⟨lt_of_le_of_ne harc_mem.1 (Ne.symm h0), lt_of_le_of_ne harc_mem.2 hpi⟩

/-- For any univalent `p ∈ S(N)` and any boundary point `ζ` (`‖ζ‖ = 1`), `p(ζ) ∉ p(D)`. -/
lemma not_mem_image_of_inS {N : ℕ} {a : ℕ → ℝ} (hS : OMA.S_arxiv_2206_01697.InS N a)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    OMA.S_arxiv_2206_01697.poly N a ζ ∉ OMA.S_arxiv_2206_01697.poly N a '' Metric.ball (0 : ℂ) 1 := by
  rintro ⟨w, hw_ball, hw_eq⟩
  have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball] using hw_ball
  have hne : w ≠ ζ := by
    intro h; rw [h, hζ] at hw_lt; exact lt_irrefl 1 hw_lt
  let δ : ℝ := min (1 - ‖w‖) (dist w ζ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (half_pos (dist_pos.mpr hne))
  have hBw_sub : Metric.ball w δ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖z - w‖ < 1 - ‖w‖ := by
      have hz' : ‖z - w‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact lt_of_lt_of_le hz' (min_le_left _ _)
    calc
      ‖z‖ = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ < 1 := by linarith
  have hopen : IsOpen (OMA.S_arxiv_2206_01697.poly N a '' Metric.ball w δ) :=
    poly_isOpenMap N a (Metric.ball w δ) Metric.isOpen_ball
  have hmem : OMA.S_arxiv_2206_01697.poly N a ζ ∈
      OMA.S_arxiv_2206_01697.poly N a '' Metric.ball w δ :=
    ⟨w, Metric.mem_ball_self hδ, hw_eq⟩
  have hlim : Filter.Tendsto (fun r : ℝ => OMA.S_arxiv_2206_01697.poly N a ((r : ℂ) * ζ))
      (𝓝[<] (1 : ℝ)) (𝓝 (OMA.S_arxiv_2206_01697.poly N a ζ)) := by
    have hc : Continuous (fun r : ℝ => OMA.S_arxiv_2206_01697.poly N a ((r : ℂ) * ζ)) :=
      (poly_continuous N a).comp (Complex.continuous_ofReal.mul continuous_const)
    have hca := (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simpa using hca
  have hev1 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      OMA.S_arxiv_2206_01697.poly N a ((r : ℂ) * ζ) ∈
        OMA.S_arxiv_2206_01697.poly N a '' Metric.ball w δ :=
    hlim.eventually (hopen.mem_nhds hmem)
  have hev2 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (1 - δ) 1 :=
    Ioo_mem_nhdsLT (show (1 : ℝ) - δ < 1 by linarith)
  have hev3 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)
  obtain ⟨r, hr_im, hr_close, hr_pos⟩ := (hev1.and (hev2.and hev3)).exists
  rcases hr_im with ⟨z, hz_ball, hz_eq⟩
  have hrζ_ball : (r : ℂ) * ζ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr_pos.1, hζ, mul_one]
    exact hr_pos.2
  have hz_eq_rζ := hS (hBw_sub hz_ball) hrζ_ball hz_eq
  have hdist_rζ : dist ((r : ℂ) * ζ) ζ < δ := by
    rw [dist_eq_norm]
    have hsub : (r : ℂ) * ζ - ζ = ((r - 1 : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one,
      abs_of_neg (by linarith [hr_pos.2])]
    linarith [hr_close.1]
  have hdist_wz : dist w ((r : ℂ) * ζ) < δ := by
    rw [← hz_eq_rζ, dist_comm]; exact Metric.mem_ball.mp hz_ball
  have htri : dist w ζ < 2 * δ := by
    have := dist_triangle w ((r : ℂ) * ζ) ζ
    linarith
  have h2δ : 2 * δ ≤ dist w ζ := by
    have := min_le_right (1 - ‖w‖) (dist w ζ / 2)
    linarith
  linarith

/-- Any univalent `p ∈ S(N)` gives an upper bound `koebeRadius N ≤ ‖p(ζ)‖` for any `‖ζ‖ = 1`. -/
theorem koebeRadius_le_of_inS {N : ℕ} {a : ℕ → ℝ} (hS : OMA.S_arxiv_2206_01697.InS N a)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    OMA.S_arxiv_2206_01697.koebeRadius N ≤ ‖OMA.S_arxiv_2206_01697.poly N a ζ‖ := by
  unfold OMA.S_arxiv_2206_01697.koebeRadius
  refine csSup_le ?_ ?_
  · refine ⟨0, le_refl 0, fun _ _ => ?_⟩
    simp [Metric.ball_zero]
  · intro r hr
    by_contra hgt
    push Not at hgt
    have hmem : OMA.S_arxiv_2206_01697.poly N a ζ ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right] using hgt
    exact not_mem_image_of_inS hS hζ (hr.2 a hS hmem)

/-- Lower bound helper for `koebeRadius N`. -/
theorem le_koebeRadius_of_forall {N : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hcov : ∀ a : ℕ → ℝ, OMA.S_arxiv_2206_01697.InS N a →
      Metric.ball (0 : ℂ) r ⊆ OMA.S_arxiv_2206_01697.poly N a '' Metric.ball (0 : ℂ) 1) :
    r ≤ OMA.S_arxiv_2206_01697.koebeRadius N := by
  unfold OMA.S_arxiv_2206_01697.koebeRadius
  refine le_csSup ?_ ⟨hr, hcov⟩
  -- Bounded above by `1` using the identity polynomial `a = 0`.
  refine ⟨1, ?_⟩
  intro s hs
  have hS0 : OMA.S_arxiv_2206_01697.InS N (fun _ => 0) := by
    intro x _ y _ hxy
    simpa [OMA.S_arxiv_2206_01697.poly] using hxy
  have hle := not_mem_image_of_inS hS0 (ζ := (1 : ℂ)) (by simp)
  by_contra hgt
  push Not at hgt
  have h1 : OMA.S_arxiv_2206_01697.poly N (fun _ => 0) 1 ∈ Metric.ball (0 : ℂ) s := by
    simpa [OMA.S_arxiv_2206_01697.poly, Metric.mem_ball] using hgt
  exact hle (hs.2 _ hS0 h1)
end

section
open Complex Polynomial
open scoped BigOperators Topology

/-- Equivalence `koebeConst m = 1 / (2 * (1 + cos(2π/m)))` for `m ≥ 4`. -/
lemma koebeConst_eq_inv_two_one_add_cos {m : ℕ} (hm : 4 ≤ m) :
    koebeConst m = 1 / (2 * (1 + Real.cos (2 * Real.pi / m))) := by
  unfold koebeConst
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2 : 2 * Real.pi / (m : ℝ) = 2 * (Real.pi / (m : ℝ)) := by ring
  rw [h2, Real.cos_two_mul]
  have hcos_pos : 0 < Real.cos (Real.pi / (m : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hdiv_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
    have hm2 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
    exact ⟨by linarith [Real.pi_pos], div_lt_div_of_pos_left Real.pi_pos (by norm_num) hm2⟩
  have hcos_ne : Real.cos (Real.pi / (m : ℝ)) ≠ 0 := ne_of_gt hcos_pos
  field_simp [hcos_ne]
  ring

lemma koebeConst_pos {m : ℕ} (hm : 4 ≤ m) : 0 < koebeConst m := by
  unfold koebeConst
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi / (m : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hdiv_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
    have hm2 : (2 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 < m)
    exact ⟨by linarith [Real.pi_pos], div_lt_div_of_pos_left Real.pi_pos (by norm_num) hm2⟩
  positivity

lemma koebeConst_four : koebeConst 4 = 1 / 2 := by
  unfold koebeConst
  rw [Nat.cast_ofNat, Real.cos_pi_div_four]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsq]
  norm_num

lemma cos_pi_div_five_val : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
  set c : ℝ := Real.cos (Real.pi / 5)
  have hch := chebE_two_cos (Real.pi / 5) 4
  have hsin5 : Real.sin (((4 + 1 : ℕ) : ℝ) * (Real.pi / 5)) = 0 := by
    have : (((4 + 1 : ℕ) : ℝ) * (Real.pi / 5)) = Real.pi := by push_cast; ring
    rw [this, Real.sin_pi]
  rw [hsin5] at hch
  have hsin_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have heval0 : (chebE 4).eval (2 * c) = 0 := by
    rcases mul_eq_zero.mp hch with h | h
    · exact h
    · exact absurd h (ne_of_gt hsin_pos)
  have hcheb4 : (chebE 4).eval (2 * c) = 16 * c ^ 4 - 12 * c ^ 2 + 1 := by
    simp only [chebE, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  rw [hcheb4] at heval0
  have hfac : (4 * c ^ 2 - 2 * c - 1) * (4 * c ^ 2 + 2 * c - 1) = 0 := by linarith
  have hc_gt : 1 / 2 < c := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  have hpos_fac : 0 < 4 * c ^ 2 + 2 * c - 1 := by nlinarith
  have hquad : 4 * c ^ 2 - 2 * c - 1 = 0 := by
    rcases mul_eq_zero.mp hfac with h | h
    · exact h
    · linarith
  have hsq : (4 * c - 1) ^ 2 = 5 := by linarith
  have h4c_pos : 0 ≤ 4 * c - 1 := by linarith
  have hrt : 4 * c - 1 = Real.sqrt 5 := by
    rw [← Real.sqrt_sq h4c_pos, hsq]
  linarith

lemma koebeConst_five : koebeConst 5 = (3 - Real.sqrt 5) / 2 := by
  unfold koebeConst
  rw [Nat.cast_ofNat, cos_pi_div_five_val]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hdenom : ((1 + Real.sqrt 5) / 4) ^ 2 = (3 + Real.sqrt 5) / 8 := by
    nlinarith [hsq5]
  rw [hdenom]
  have hne : (3 : ℝ) + Real.sqrt 5 ≠ 0 := by positivity
  field_simp [hne]
  nlinarith [hsq5]

lemma koebeConst_five_sq_lt : koebeConst 5 ^ 2 < 73 / 500 := by
  rw [koebeConst_five]
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hlb : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  nlinarith [hsq5, hlb]

/-- Lower bound for `N = 2`. -/
theorem koebe_lower_two (a : ℕ → ℝ) (hS : OMA.S_arxiv_2206_01697.InS 2 a) :
    Metric.ball (0 : ℂ) (koebeConst 4) ⊆
      OMA.S_arxiv_2206_01697.poly 2 a '' Metric.ball (0 : ℂ) 1 := by
  have hH := trPoly_nonneg_of_inS hS
  have htr : ∀ v : ℝ, (trPoly 2 a).eval v = 1 + a 2 * v := by
    intro v
    simp [trPoly, chebE]
  have hpos := hH 2 ⟨by norm_num, by norm_num⟩
  have hneg := hH (-2) ⟨by norm_num, by norm_num⟩
  rw [htr] at hpos hneg
  have ha2 : |a 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ball_subset_image_of_norm_ge_on_frontier (K := Metric.closedBall (0 : ℂ) 1)
    (isCompact_closedBall 0 1) ?_ ?_ ?_
  · rw [interior_closedBall (0 : ℂ) one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one
  · rw [interior_closedBall (0 : ℂ) one_ne_zero]
  · intro z hz
    rw [frontier_closedBall (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz
    have hIcc : Finset.Icc 2 2 = {2} := by decide
    have hp : OMA.S_arxiv_2206_01697.poly 2 a z = z * (1 + (a 2 : ℂ) * z) := by
      simp only [OMA.S_arxiv_2206_01697.poly, hIcc, Finset.sum_singleton]
      ring
    rw [koebeConst_four, hp, norm_mul, hz, one_mul]
    have h1 : ‖(1 : ℂ)‖ - ‖(a 2 : ℂ) * z‖ ≤ ‖(1 : ℂ) + (a 2 : ℂ) * z‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-((a 2 : ℂ) * z))
      simpa using this
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one] at h1
    linarith

lemma poly_three_eq (a : ℕ → ℝ) (z : ℂ) :
    OMA.S_arxiv_2206_01697.poly 3 a z = z + (a 2 : ℂ) * z ^ 2 + (a 3 : ℂ) * z ^ 3 := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  simp only [OMA.S_arxiv_2206_01697.poly, hIcc]
  rw [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
  ring

lemma trPoly_three_eval (a : ℕ → ℝ) (x : ℝ) :
    (trPoly 3 a).eval (2 * x) = 1 - a 3 + 2 * a 2 * x + 4 * a 3 * x ^ 2 := by
  have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
  simp only [trPoly, hIcc]
  rw [Finset.sum_pair (by norm_num : (2 : ℕ) ≠ 3)]
  have h1 : (chebE 1).eval (2 * x) = 2 * x := by simp [chebE]
  have h2 : (chebE 2).eval (2 * x) = (2 * x) ^ 2 - 1 := by
    simp [chebE]
    ring
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, chebE_zero,
    Polynomial.eval_one, h1, h2]
  ring

/-- Algebraic squared-modulus identity for `1 + A z + B z^2` on `‖z‖ = r`. -/
lemma norm_sq_one_add_quad (A B r : ℝ) (z : ℂ) (hz : ‖z‖ = r) :
    ‖(1 : ℂ) + (A : ℂ) * z + (B : ℂ) * z ^ 2‖ ^ 2 =
      (1 - B * r ^ 2) ^ 2 + A ^ 2 * r ^ 2 +
        2 * A * (1 + B * r ^ 2) * z.re + 4 * B * z.re ^ 2 := by
  have hxy : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    have hnsq := Complex.normSq_eq_norm_sq z
    rw [hz, Complex.normSq_apply] at hnsq
    nlinarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 : ℂ) + (A : ℂ) * z + (B : ℂ) * z ^ 2).re =
      1 + A * z.re + B * (z.re ^ 2 - z.im ^ 2) := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, sub_zero]
  have him : ((1 : ℂ) + (A : ℂ) * z + (B : ℂ) * z ^ 2).im =
      A * z.im + 2 * B * z.re * z.im := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, sq, zero_mul, add_zero, zero_add]
    ring
  rw [hre, him]
  have hid : (1 + A * z.re + B * (z.re ^ 2 - z.im ^ 2)) *
        (1 + A * z.re + B * (z.re ^ 2 - z.im ^ 2)) +
      (A * z.im + 2 * B * z.re * z.im) * (A * z.im + 2 * B * z.re * z.im) =
      1 + 2 * A * z.re + 2 * B * (2 * z.re ^ 2 - (z.re ^ 2 + z.im ^ 2)) +
        A ^ 2 * (z.re ^ 2 + z.im ^ 2) + 2 * A * B * z.re * (z.re ^ 2 + z.im ^ 2) +
        B ^ 2 * (z.re ^ 2 + z.im ^ 2) ^ 2 := by
    ring
  rw [hid, hxy]
  ring

/-- Algebraic lower bound on the unit circle for `N = 3`, `B ≤ 1/3`. -/
lemma cubic_unit_circle_bound {A B x : ℝ}
    (hA0 : 0 ≤ A) (hB_ge : -1 / 3 ≤ B) (hB13 : B ≤ 1 / 3)
    (h2A_le : 2 * A ≤ 1 + 3 * B) (hA_sq : 1 / 5 ≤ B → A ^ 2 ≤ 4 * B * (1 - B))
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    koebeConst 5 ^ 2 ≤ (1 - B) ^ 2 + A ^ 2 + 2 * A * (1 + B) * x + 4 * B * x ^ 2 := by
  have hc5_pos : 0 < koebeConst 5 := koebeConst_pos (by omega)
  have hc5_sq_lt : koebeConst 5 ^ 2 < 73 / 500 := koebeConst_five_sq_lt
  by_cases hB0 : B ≤ 0
  · have h1BA : (1 - B) / 2 ≤ 1 + B - A := by linarith
    have h25 : (2 / 5 : ℝ) ≤ (1 - B) / 2 := by linarith
    have hxsq : x ^ 2 ≤ 1 := by nlinarith
    have h1 : 4 * B ≤ 4 * B * x ^ 2 := by nlinarith
    have h2A1B : 0 ≤ 2 * A * (1 + B) := by nlinarith
    have h2 : -(2 * A * (1 + B)) ≤ 2 * A * (1 + B) * x := by nlinarith
    have hQge : (1 + B - A) ^ 2 ≤
        (1 - B) ^ 2 + A ^ 2 + 2 * A * (1 + B) * x + 4 * B * x ^ 2 := by
      linarith [show (1 + B - A) ^ 2 = (1 - B) ^ 2 + A ^ 2 - 2 * A * (1 + B) + 4 * B by ring]
    have hsq25 : (4 / 25 : ℝ) ≤ (1 + B - A) ^ 2 := by nlinarith
    linarith
  · push Not at hB0
    by_cases hA_vert : A * (1 + B) ≤ 4 * B
    · have hcomp : (1 - B) ^ 2 * (1 - A ^ 2 / (4 * B)) ≤
          (1 - B) ^ 2 + A ^ 2 + 2 * A * (1 + B) * x + 4 * B * x ^ 2 := by
        have hid : (1 - B) ^ 2 + A ^ 2 + 2 * A * (1 + B) * x + 4 * B * x ^ 2 -
            (1 - B) ^ 2 * (1 - A ^ 2 / (4 * B)) =
            4 * B * (x + A * (1 + B) / (4 * B)) ^ 2 := by
          field_simp [ne_of_gt hB0]
          ring
        have hsq_nn : 0 ≤ 4 * B * (x + A * (1 + B) / (4 * B)) ^ 2 := by positivity
        linarith
      by_cases hB29 : B ≤ 29 / 100
      · have h1B_pos : 0 < 1 + B := by linarith
        have hA_le : A ≤ 4 * B / (1 + B) := (le_div_iff₀ h1B_pos).mpr hA_vert
        have hAsq : A ^ 2 ≤ 16 * B ^ 2 / (1 + B) ^ 2 := by
          have := mul_self_le_mul_self hA0 hA_le
          calc
            A ^ 2 = A * A := sq A
            _ ≤ (4 * B / (1 + B)) * (4 * B / (1 + B)) := this
            _ = (4 * B / (1 + B)) ^ 2 := (sq _).symm
            _ = 16 * B ^ 2 / (1 + B) ^ 2 := by rw [div_pow]; ring
        have h1_sub : (1 - B) ^ 2 / (1 + B) ^ 2 ≤ 1 - A ^ 2 / (4 * B) := by
          have hdiv : A ^ 2 / (4 * B) ≤ 4 * B / (1 + B) ^ 2 := by
            rw [div_le_iff₀ (by positivity : 0 < 4 * B)]
            calc
              A ^ 2 ≤ 16 * B ^ 2 / (1 + B) ^ 2 := hAsq
              _ = 4 * B / (1 + B) ^ 2 * (4 * B) := by ring
          have hid : 1 - 4 * B / (1 + B) ^ 2 = (1 - B) ^ 2 / (1 + B) ^ 2 := by
            field_simp [ne_of_gt h1B_pos]
            ring
          linarith
        have hfrac_ge : (71 / 100 : ℝ) ^ 4 / (129 / 100) ^ 2 ≤ (1 - B) ^ 4 / (1 + B) ^ 2 := by
          have hnum : (71 / 100 : ℝ) ^ 4 ≤ (1 - B) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 4
          have hden : (1 + B) ^ 2 ≤ (129 / 100 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          have h1 := div_le_div_of_nonneg_right hnum (sq_nonneg (129 / 100 : ℝ))
          have h2 := div_le_div_of_nonneg_left (pow_nonneg (by linarith : 0 ≤ 1 - B) 4)
            (sq_pos_of_pos h1B_pos) hden
          exact le_trans h1 h2
        have hprod : (1 - B) ^ 4 / (1 + B) ^ 2 ≤ (1 - B) ^ 2 * (1 - A ^ 2 / (4 * B)) := by
          have := mul_le_mul_of_nonneg_left h1_sub (sq_nonneg (1 - B))
          calc
            (1 - B) ^ 4 / (1 + B) ^ 2 = (1 - B) ^ 2 * ((1 - B) ^ 2 / (1 + B) ^ 2) := by ring
            _ ≤ (1 - B) ^ 2 * (1 - A ^ 2 / (4 * B)) := this
        have hnum_gt : (73 / 500 : ℝ) ≤ (71 / 100 : ℝ) ^ 4 / (129 / 100) ^ 2 := by norm_num
        linarith
      · push Not at hB29
        have hAsq := hA_sq (by linarith)
        have h1_sub : B ≤ 1 - A ^ 2 / (4 * B) := by
          have hdiv : A ^ 2 / (4 * B) ≤ 1 - B := by
            rw [div_le_iff₀ (by positivity : 0 < 4 * B)]
            linarith
          linarith
        have hprod : (1 - B) ^ 2 * B ≤ (1 - B) ^ 2 * (1 - A ^ 2 / (4 * B)) :=
          mul_le_mul_of_nonneg_left h1_sub (sq_nonneg (1 - B))
        have hmono : (71 / 100 : ℝ) ^ 2 * (29 / 100) ≤ (1 - B) ^ 2 * B := by
          have hu : 0 ≤ (1 / 3 : ℝ) - B := by linarith
          have hv : 0 ≤ (1 / 3 : ℝ) - 29 / 100 := by norm_num
          have hdiff : (1 - B) ^ 2 * B - (71 / 100 : ℝ) ^ 2 * (29 / 100) =
              (B - 29 / 100) * ((1 / 3 - B) + (1 / 3 - 29 / 100) +
                (1 / 3 - B) ^ 2 + (1 / 3 - B) * (1 / 3 - 29 / 100) + (1 / 3 - 29 / 100) ^ 2) := by
            ring
          have hfac_nn : 0 ≤ (1 / 3 - B) + (1 / 3 - 29 / 100) +
              (1 / 3 - B) ^ 2 + (1 / 3 - B) * (1 / 3 - 29 / 100) + (1 / 3 - 29 / 100) ^ 2 := by
            positivity
          have hprod_nn : 0 ≤ (B - 29 / 100) * ((1 / 3 - B) + (1 / 3 - 29 / 100) +
              (1 / 3 - B) ^ 2 + (1 / 3 - B) * (1 / 3 - 29 / 100) + (1 / 3 - 29 / 100) ^ 2) :=
            mul_nonneg (by linarith) hfac_nn
          linarith
        have hnum_gt : (73 / 500 : ℝ) ≤ (71 / 100 : ℝ) ^ 2 * (29 / 100) := by norm_num
        linarith
    · push Not at hA_vert
      have hQge : (1 + B - A) ^ 2 ≤
          (1 - B) ^ 2 + A ^ 2 + 2 * A * (1 + B) * x + 4 * B * x ^ 2 := by
        have hid : (1 - B) ^ 2 + A ^ 2 + 2 * A * (1 + B) * x + 4 * B * x ^ 2 -
            (1 + B - A) ^ 2 = (x + 1) * (2 * (A * (1 + B) - 4 * B) + 4 * B * (x + 1)) := by
          ring
        have h1 : 0 ≤ x + 1 := by linarith
        have h2 : 0 ≤ 2 * (A * (1 + B) - 4 * B) + 4 * B * (x + 1) := by
          have : 0 ≤ 4 * B * (x + 1) := mul_nonneg (by linarith) h1
          linarith
        have hnn := mul_nonneg h1 h2
        linarith
      by_cases hB15 : B ≤ 1 / 5
      · have h1BA : (1 - B) / 2 ≤ 1 + B - A := by linarith
        have h25 : (2 / 5 : ℝ) ≤ 1 + B - A := by linarith
        have hsq25 : (4 / 25 : ℝ) ≤ (1 + B - A) ^ 2 := by nlinarith
        linarith
      · push Not at hB15
        have hAsq := hA_sq (le_of_lt hB15)
        have hlin : koebeConst 5 ≤ 1 + B - A := by
          rw [koebeConst_five]
          have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
          have hlb : (2 : ℝ) < Real.sqrt 5 := by
            rw [Real.lt_sqrt (by norm_num)]; norm_num
          have hdiff_nn : 0 ≤ 1 + B - (3 - Real.sqrt 5) / 2 := by linarith
          have hcs : 4 * B * (1 - B) ≤ (1 + B - (3 - Real.sqrt 5) / 2) ^ 2 := by
            have hid : (1 + B - (3 - Real.sqrt 5) / 2) ^ 2 - 4 * B * (1 - B) =
                (Real.sqrt 5 * (2 * B - 1) / 2 + 1 / 2) ^ 2 -
                ((2 * B - 1) ^ 2 / 4 - 1 / 4) * (Real.sqrt 5 ^ 2 - 5) := by
              ring
            rw [hsq5, sub_self, mul_zero, sub_zero] at hid
            have hsq_nn : 0 ≤ (Real.sqrt 5 * (2 * B - 1) / 2 + 1 / 2) ^ 2 := sq_nonneg _
            linarith
          have hA_le_diff : A ≤ 1 + B - (3 - Real.sqrt 5) / 2 := by
            have hAsq_le : A ^ 2 ≤ (1 + B - (3 - Real.sqrt 5) / 2) ^ 2 := le_trans hAsq hcs
            nlinarith only [hAsq_le, hA0, hdiff_nn]
          linarith only [hA_le_diff]
        have hsq_le : koebeConst 5 ^ 2 ≤ (1 + B - A) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hc5_pos) hlin 2
        exact le_trans hsq_le hQge

/-- Core cubic lower bound assuming `0 ≤ a 2` (Gushchin Proposition 2). -/
lemma koebe_lower_three_nonneg (a : ℕ → ℝ) (hS : OMA.S_arxiv_2206_01697.InS 3 a)
    (hA0 : 0 ≤ a 2) :
    Metric.ball (0 : ℂ) (koebeConst 5) ⊆
      OMA.S_arxiv_2206_01697.poly 3 a '' Metric.ball (0 : ℂ) 1 := by
  set A : ℝ := a 2
  set B : ℝ := a 3
  have hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ 1 - B + 2 * A * x + 4 * B * x ^ 2 := by
    intro x hx
    have h2x : 2 * x ∈ Set.Icc (-2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h := trPoly_nonneg_of_inS hS (2 * x) h2x
    rwa [trPoly_three_eval] at h
  have hB_le : B ≤ 1 := by
    have := hf 0 ⟨by norm_num, by norm_num⟩
    linarith
  have h2A_le : 2 * A ≤ 1 + 3 * B := by
    have := hf (-1) ⟨by norm_num, by norm_num⟩
    linarith
  have hB_ge : -1 / 3 ≤ B := by linarith
  have hA_sq_bound : 1 / 5 ≤ B → A ^ 2 ≤ 4 * B * (1 - B) := by
    intro hB15
    have hB_pos : 0 < B := by linarith
    have hA_le_4B : A ≤ 4 * B := by linarith
    have hv_mem : -A / (4 * B) ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ (by positivity : 0 < 4 * B)]; linarith
      · rw [div_le_iff₀ (by positivity : 0 < 4 * B)]; linarith
    have hv := hf (-A / (4 * B)) hv_mem
    have hid : 1 - B + 2 * A * (-A / (4 * B)) + 4 * B * (-A / (4 * B)) ^ 2 =
        1 - B - A ^ 2 / (4 * B) := by
      field_simp [ne_of_gt hB_pos]
      ring
    rw [hid] at hv
    have hle : A ^ 2 / (4 * B) ≤ 1 - B := by linarith
    exact (div_le_iff₀ (by positivity : 0 < 4 * B)).mp hle |>.trans_eq (by ring)
  have hc5_pos : 0 < koebeConst 5 := koebeConst_pos (by omega)
  have hc5_sq_lt : koebeConst 5 ^ 2 < 73 / 500 := koebeConst_five_sq_lt
  by_cases hB13 : B ≤ 1 / 3
  · refine ball_subset_image_of_norm_ge_on_frontier (K := Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall 0 1) ?_ ?_ ?_
    · rw [interior_closedBall (0 : ℂ) one_ne_zero]
      exact Metric.mem_ball_self zero_lt_one
    · rw [interior_closedBall (0 : ℂ) one_ne_zero]
    · intro z hz
      rw [frontier_closedBall (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hz
      have hx1 : -1 ≤ z.re := by
        have := Complex.abs_re_le_norm z; rw [hz] at this; exact (abs_le.mp this).1
      have hx2 : z.re ≤ 1 := by
        have := Complex.abs_re_le_norm z; rw [hz] at this; exact (abs_le.mp this).2
      have hnorm_sq : ‖OMA.S_arxiv_2206_01697.poly 3 a z‖ ^ 2 =
          (1 - B) ^ 2 + A ^ 2 + 2 * A * (1 + B) * z.re + 4 * B * z.re ^ 2 := by
        have hp : OMA.S_arxiv_2206_01697.poly 3 a z = z * (1 + (A : ℂ) * z + (B : ℂ) * z ^ 2) := by
          rw [poly_three_eq]; ring
        rw [hp, norm_mul, hz, one_mul, norm_sq_one_add_quad A B 1 z hz]
        ring
      have hQ := cubic_unit_circle_bound hA0 hB_ge hB13 h2A_le hA_sq_bound hx1 hx2
      rw [← hnorm_sq] at hQ
      nlinarith [norm_nonneg (OMA.S_arxiv_2206_01697.poly 3 a z), hc5_pos]
  · push Not at hB13
    have hB_pos : 0 < B := by linarith
    let r : ℝ := 1 / Real.sqrt (3 * B)
    have hr_pos : 0 < r := by positivity
    have hr_le1 : r ≤ 1 := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (3 * B) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      exact (div_le_one (by positivity)).mpr h1
    have hBr2 : B * r ^ 2 = 1 / 3 := by
      simp only [r, one_div, inv_pow, Real.sq_sqrt (by linarith : 0 ≤ 3 * B)]
      field_simp [ne_of_gt hB_pos]
    have hAsq := hA_sq_bound (by linarith : 1 / 5 ≤ B)
    refine ball_subset_image_of_norm_ge_on_frontier (K := Metric.closedBall (0 : ℂ) r)
      (isCompact_closedBall 0 r) ?_ ?_ ?_
    · rw [interior_closedBall (0 : ℂ) (ne_of_gt hr_pos)]
      exact Metric.mem_ball_self hr_pos
    · rw [interior_closedBall (0 : ℂ) (ne_of_gt hr_pos)]
      exact Metric.ball_subset_ball hr_le1
    · intro z hz
      rw [frontier_closedBall (0 : ℂ) (ne_of_gt hr_pos), Metric.mem_sphere, dist_zero_right] at hz
      have hnorm_sq : ‖OMA.S_arxiv_2206_01697.poly 3 a z‖ ^ 2 =
          r ^ 2 * ((1 - B * r ^ 2) ^ 2 + A ^ 2 * r ^ 2 +
            2 * A * (1 + B * r ^ 2) * z.re + 4 * B * z.re ^ 2) := by
        have hp : OMA.S_arxiv_2206_01697.poly 3 a z = z * (1 + (A : ℂ) * z + (B : ℂ) * z ^ 2) := by
          rw [poly_three_eq]; ring
        rw [hp, norm_mul, hz, mul_pow, norm_sq_one_add_quad A B r z hz]
      have hcomp : B * (1 - B * r ^ 2) ^ 2 ≤
          (1 - B * r ^ 2) ^ 2 + A ^ 2 * r ^ 2 +
            2 * A * (1 + B * r ^ 2) * z.re + 4 * B * z.re ^ 2 := by
        have h1 : (1 - B * r ^ 2) ^ 2 * (1 - A ^ 2 / (4 * B)) ≤
            (1 - B * r ^ 2) ^ 2 + A ^ 2 * r ^ 2 +
              2 * A * (1 + B * r ^ 2) * z.re + 4 * B * z.re ^ 2 := by
          have hid : (1 - B * r ^ 2) ^ 2 + A ^ 2 * r ^ 2 +
              2 * A * (1 + B * r ^ 2) * z.re + 4 * B * z.re ^ 2 -
              (1 - B * r ^ 2) ^ 2 * (1 - A ^ 2 / (4 * B)) =
              4 * B * (z.re + A * (1 + B * r ^ 2) / (4 * B)) ^ 2 := by
            field_simp [ne_of_gt hB_pos]
            ring
          have hsq_nn : 0 ≤ 4 * B * (z.re + A * (1 + B * r ^ 2) / (4 * B)) ^ 2 := by positivity
          linarith
        have h2 : B ≤ 1 - A ^ 2 / (4 * B) := by
          have hdiv : A ^ 2 / (4 * B) ≤ 1 - B := by
            rw [div_le_iff₀ (by positivity : 0 < 4 * B)]
            linarith
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 - B * r ^ 2))
        linarith
      have hge_4_27 : (4 : ℝ) / 27 ≤ ‖OMA.S_arxiv_2206_01697.poly 3 a z‖ ^ 2 := by
        rw [hnorm_sq]
        have hmul := mul_le_mul_of_nonneg_left hcomp (sq_nonneg r)
        have hval : r ^ 2 * (B * (1 - B * r ^ 2) ^ 2) = 4 / 27 := by
          have h1 : r ^ 2 * B = 1 / 3 := by linarith
          calc
            r ^ 2 * (B * (1 - B * r ^ 2) ^ 2) = (r ^ 2 * B) * (1 - B * r ^ 2) ^ 2 := by ring
            _ = (1 / 3) * (1 - 1 / 3) ^ 2 := by rw [h1, hBr2]
            _ = 4 / 27 := by norm_num
        linarith
      have hgt : koebeConst 5 ^ 2 ≤ (4 : ℝ) / 27 := by linarith
      nlinarith [norm_nonneg (OMA.S_arxiv_2206_01697.poly 3 a z), hc5_pos]

/-- Lower bound for `N = 3` (all real `a 2`, reducing to `a 2 ≥ 0` via `-p(-z)`). -/
theorem koebe_lower_three (a : ℕ → ℝ) (hS : OMA.S_arxiv_2206_01697.InS 3 a) :
    Metric.ball (0 : ℂ) (koebeConst 5) ⊆
      OMA.S_arxiv_2206_01697.poly 3 a '' Metric.ball (0 : ℂ) 1 := by
  by_cases hA : 0 ≤ a 2
  · exact koebe_lower_three_nonneg a hS hA
  · let a' : ℕ → ℝ := fun j => if j = 2 then -a 2 else a j
    have hp_rel : ∀ z : ℂ, OMA.S_arxiv_2206_01697.poly 3 a' z =
        -OMA.S_arxiv_2206_01697.poly 3 a (-z) := by
      intro z
      rw [poly_three_eq, poly_three_eq]
      simp only [a', if_true, show (3 : ℕ) ≠ 2 by decide, if_false, Complex.ofReal_neg]
      ring
    have hS' : OMA.S_arxiv_2206_01697.InS 3 a' := by
      intro z hz w hw hzw
      rw [hp_rel, hp_rel, neg_inj] at hzw
      have hz' : -z ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hz
      have hw' : -w ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have := hS hz' hw' hzw
      exact neg_inj.mp this
    have hA' : 0 ≤ a' 2 := by simp only [a', if_true]; linarith
    have hcov' := koebe_lower_three_nonneg a' hS' hA'
    intro w hw
    have hnw : -w ∈ Metric.ball (0 : ℂ) (koebeConst 5) := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    obtain ⟨z, hz, hz_eq⟩ := hcov' hnw
    refine ⟨-z, ?_, ?_⟩
    · simpa [Metric.mem_ball, dist_zero_right] using hz
    · rw [hp_rel] at hz_eq
      exact neg_inj.mp hz_eq
end

section
open Complex Polynomial Matrix
open scoped BigOperators Topology

/-! ### Part 1: The Contour Region `K` and its Frontier `Γ` -/

/-- The contour quantity `‖z + z⁻¹ - a Re z‖`. -/
noncomputable def contourVal (a : ℝ) (z : ℂ) : ℝ :=
  ‖z + z⁻¹ - (a : ℂ) * (z.re : ℂ)‖

/-- Compact neighborhood of `0` inside the closed unit disk bounded by `contourVal a z = k`. -/
def contourRegion (a k : ℝ) : Set ℂ :=
  {z : ℂ | z = 0 ∨ (‖z‖ ≤ 1 ∧ k ≤ contourVal a z)}

lemma contourVal_neg (a : ℝ) (z : ℂ) : contourVal a (-z) = contourVal a z := by
  unfold contourVal
  have h : -z + (-z)⁻¹ - (a : ℂ) * ((-z).re : ℂ) = -(z + z⁻¹ - (a : ℂ) * (z.re : ℂ)) := by
    simp only [inv_neg, Complex.neg_re, Complex.ofReal_neg]
    ring
  rw [h, norm_neg]

lemma contourVal_continuousAt {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (contourVal a) z := by
  unfold contourVal
  have h1 : ContinuousAt (fun w : ℂ => w + w⁻¹ - (a : ℂ) * (w.re : ℂ)) z :=
    (continuousAt_id.add (continuousAt_inv₀ hz)).sub
      (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
        Complex.continuous_re.continuousAt))
  exact continuous_norm.continuousAt.comp h1

/-- Explicit squared formula `q^2 * contourVal a z ^ 2 = x^2 * (1 + c * q)^2 + y^2 * (1 - q)^2`
when `a = 1 - c` and `q = ‖z‖^2`. -/
lemma sq_mul_contourVal_sq {c : ℝ} {z : ℂ} (hz : z ≠ 0) :
    (‖z‖ ^ 2) ^ 2 * contourVal (1 - c) z ^ 2 =
      z.re ^ 2 * (1 + c * ‖z‖ ^ 2) ^ 2 + z.im ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 := by
  let a := 1 - c
  let q := ‖z‖ ^ 2
  have hq_pos : 0 < q := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hinv_re : z⁻¹.re = z.re / q := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hinv_im : z⁻¹.im = -z.im / q := by
    rw [Complex.inv_im, Complex.normSq_eq_norm_sq]
  have hre : (z + z⁻¹ - (a : ℂ) * (z.re : ℂ)).re = z.re * (1 + c * q) / q := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, hinv_re]
    simp only [a]
    field_simp [hq_ne]
    ring
  have him : (z + z⁻¹ - (a : ℂ) * (z.re : ℂ)).im = -z.im * (1 - q) / q := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, hinv_im]
    field_simp [hq_ne]
    ring
  change q ^ 2 * contourVal a z ^ 2 = z.re ^ 2 * (1 + c * q) ^ 2 + z.im ^ 2 * (1 - q) ^ 2
  unfold contourVal
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  field_simp [hq_ne]

/-- On the unit circle `‖z‖ = 1`, `contourVal (1 - c) z = (1 + c) * |z.re|`. -/
lemma contourVal_of_norm_eq_one {c : ℝ} (hc : 0 ≤ 1 + c) {z : ℂ} (hz : ‖z‖ = 1) :
    contourVal (1 - c) z = (1 + c) * |z.re| := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hsq := sq_mul_contourVal_sq (c := c) hz0
  rw [hz] at hsq
  have hsq1 : contourVal (1 - c) z ^ 2 = z.re ^ 2 * (1 + c) ^ 2 := by linarith
  have hl : 0 ≤ contourVal (1 - c) z := norm_nonneg _
  have hr : 0 ≤ (1 + c) * |z.re| := mul_nonneg hc (abs_nonneg _)
  have hsq2 : contourVal (1 - c) z ^ 2 = ((1 + c) * |z.re|) ^ 2 := by
    rw [hsq1, mul_pow, sq_abs]
    ring
  nlinarith

lemma ball_subset_contourRegion {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    Metric.ball (0 : ℂ) (1 / (1 + c + 2)) ⊆ contourRegion (1 - c) (1 + c) := by
  let a := 1 - c
  let k := 1 + c
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · right
    have hk_pos : 0 < k := by dsimp only [k]; linarith
    have ha_le : 0 ≤ a ∧ a ≤ 1 := ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
    have hr_le : 1 / (k + 2) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    refine ⟨le_trans (le_of_lt hz) hr_le, ?_⟩
    have hinv_ge : k + 2 ≤ ‖z⁻¹‖ := by
      rw [norm_inv]
      have h1 : ‖z‖ * (k + 2) < 1 := (lt_div_iff₀ (by linarith : 0 < k + 2)).mp hz
      have h2 : (k + 2) ≤ 1 / ‖z‖ := (le_div_iff₀ hzn_pos).mpr (by linarith)
      simpa [one_div] using h2
    have hsub_le : ‖z - (a : ℂ) * (z.re : ℂ)‖ ≤ 2 := by
      have h1 := norm_sub_le z ((a : ℂ) * (z.re : ℂ))
      have h2 : ‖(a : ℂ) * (z.re : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ha_le.1]
        have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        nlinarith [le_trans (le_of_lt hz) hr_le]
      linarith [le_trans (le_of_lt hz) hr_le]
    have htri : ‖z⁻¹‖ ≤ contourVal a z + ‖z - (a : ℂ) * (z.re : ℂ)‖ := by
      unfold contourVal
      have hrew : z⁻¹ = (z + z⁻¹ - (a : ℂ) * (z.re : ℂ)) - (z - (a : ℂ) * (z.re : ℂ)) := by ring
      calc
        ‖z⁻¹‖ = ‖(z + z⁻¹ - (a : ℂ) * (z.re : ℂ)) - (z - (a : ℂ) * (z.re : ℂ))‖ := by rw [← hrew]
        _ ≤ ‖z + z⁻¹ - (a : ℂ) * (z.re : ℂ)‖ + ‖z - (a : ℂ) * (z.re : ℂ)‖ := norm_sub_le _ _
    linarith

lemma contourRegion_isClosed {c : ℝ} : IsClosed (contourRegion (1 - c) (1 + c)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq z hseq hlim
  by_cases hz0 : z = 0
  · exact Or.inl hz0
  · right
    have hev_ne : ∀ᶠ n in Filter.atTop, seq n ≠ 0 :=
      hlim.eventually (isOpen_ne.mem_nhds hz0)
    have hnorm_lim : Filter.Tendsto (fun n => ‖seq n‖) Filter.atTop (𝓝 ‖z‖) :=
      continuous_norm.continuousAt.tendsto.comp hlim
    have hcv_lim : Filter.Tendsto (fun n => contourVal (1 - c) (seq n)) Filter.atTop
        (𝓝 (contourVal (1 - c) z)) :=
      (contourVal_continuousAt hz0).tendsto.comp hlim
    have hnorm_le : ‖z‖ ≤ 1 := by
      refine le_of_tendsto hnorm_lim ?_
      filter_upwards [hev_ne] with n hn
      exact (hseq n).resolve_left hn |>.1
    have hcv_ge : 1 + c ≤ contourVal (1 - c) z := by
      refine ge_of_tendsto hcv_lim ?_
      filter_upwards [hev_ne] with n hn
      exact (hseq n).resolve_left hn |>.2
    exact ⟨hnorm_le, hcv_ge⟩

lemma contourRegion_isCompact {c : ℝ} : IsCompact (contourRegion (1 - c) (1 + c)) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset contourRegion_isClosed ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hz with rfl | ⟨hle, _⟩
  · simp
  · exact hle

lemma zero_mem_interior_contourRegion {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    (0 : ℂ) ∈ interior (contourRegion (1 - c) (1 + c)) := by
  have hsub := ball_subset_contourRegion hc0 hc1
  exact interior_mono hsub (by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (by positivity))

lemma interior_contourRegion_subset_ball {c : ℝ} :
    interior (contourRegion (1 - c) (1 + c)) ⊆ Metric.ball (0 : ℂ) 1 := by
  have hsub : contourRegion (1 - c) (1 + c) ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hz with rfl | ⟨hle, _⟩
    · simp
    · exact hle
  calc
    interior (contourRegion (1 - c) (1 + c))
      ⊆ interior (Metric.closedBall (0 : ℂ) 1) := interior_mono hsub
    _ = Metric.ball (0 : ℂ) 1 := interior_closedBall (0 : ℂ) one_ne_zero

lemma frontier_contourRegion_subset {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∀ z ∈ frontier (contourRegion (1 - c) (1 + c)),
      z ≠ 0 ∧ ‖z‖ ≤ 1 ∧ contourVal (1 - c) z = 1 + c := by
  intro z hz
  have hz_mem : z ∈ contourRegion (1 - c) (1 + c) := by
    have hcl := hz.1
    rwa [contourRegion_isClosed.closure_eq] at hcl
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; exact hz.2 (zero_mem_interior_contourRegion hc0 hc1)
  have hprop := hz_mem.resolve_left hz0
  refine ⟨hz0, hprop.1, ?_⟩
  by_contra hne
  have hgt : 1 + c < contourVal (1 - c) z := lt_of_le_of_ne hprop.2 (Ne.symm hne)
  have hlt1 : ‖z‖ < 1 := by
    refine lt_of_le_of_ne hprop.1 ?_
    intro h1
    have hcv := contourVal_of_norm_eq_one (c := c) (by linarith) h1
    have habs : |z.re| ≤ 1 := by
      have := Complex.abs_re_le_norm z; rwa [h1] at this
    nlinarith
  have hopen1 : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 :=
    continuous_norm.continuousAt.eventually (Iio_mem_nhds hlt1)
  have hopen2 : ∀ᶠ w in 𝓝 z, 1 + c < contourVal (1 - c) w :=
    (contourVal_continuousAt hz0).eventually (Ioi_mem_nhds hgt)
  have hnhds : contourRegion (1 - c) (1 + c) ∈ 𝓝 z := by
    filter_upwards [hopen1, hopen2] with w hw1 hw2
    exact Or.inr ⟨le_of_lt hw1, le_of_lt hw2⟩
  exact hz.2 (mem_interior_iff_mem_nhds.mpr hnhds)

lemma contour_im_ne_zero {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (hcv : contourVal (1 - c) z = 1 + c) :
    z.im ≠ 0 := by
  intro him
  have hsq := sq_mul_contourVal_sq (c := c) hz0
  rw [hcv, him, zero_pow two_ne_zero, zero_mul, add_zero] at hsq
  have hq_eq : z.re ^ 2 = ‖z‖ ^ 2 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, him, mul_zero, add_zero] at this
    nlinarith
  rw [hq_eq] at hsq
  let q := ‖z‖ ^ 2
  have hq_pos : 0 < q := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hq_lt1 : q < 1 := by dsimp only [q]; nlinarith [norm_nonneg z]
  have hdiff : q * (1 + c * q) ^ 2 - q ^ 2 * (1 + c) ^ 2 =
      q * (1 - q) * (1 - c ^ 2 * q) := by ring
  have hpos : 0 < q * (1 - q) * (1 - c ^ 2 * q) := by
    have hc2q : c ^ 2 * q < 1 := by nlinarith
    positivity
  linarith

/-- Boundary points `1` and `-1` are limits of points in `Γ \ {±1}`. -/
lemma exists_seq_contour_tendsto_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    ∃ seq : ℕ → ℂ, (∀ n, seq n ≠ 0 ∧ ‖seq n‖ < 1 ∧ contourVal (1 - c) (seq n) = 1 + c) ∧
      Filter.Tendsto seq Filter.atTop (𝓝 (1 : ℂ)) := by
  let a := 1 - c
  let k := 1 + c
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  let r0 : ℝ := 1 / (k + 2)
  have hr0_pos : 0 < r0 := by dsimp only [r0]; positivity
  have hr0_lt1 : r0 < 1 := by dsimp only [r0]; rw [div_lt_one (by linarith)]; linarith
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n, 0 < t n := fun n => by dsimp only [t]; positivity
  have ht_lt : ∀ n, t n < Real.pi / 2 := fun n => by
    have h1 : t n ≤ 1 / 2 := by
      simp only [t]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [Real.pi_gt_three]
  have hcos_pos : ∀ n, 0 < Real.cos (t n) := fun n =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht_pos n, Real.pi_pos], ht_lt n⟩
  have hcos_lt1 : ∀ n, Real.cos (t n) < 1 := fun n => by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt (ht_pos n), by linarith [ht_lt n, Real.pi_pos]⟩ (ht_pos n)
  have hex : ∀ n, ∃ r ∈ Set.Icc r0 1, r < 1 ∧
      contourVal a ((r : ℂ) * Complex.exp ((t n : ℂ) * Complex.I)) = k := by
    intro n
    let g : ℝ → ℝ := fun r => contourVal a ((r : ℂ) * Complex.exp ((t n : ℂ) * Complex.I))
    have hg_cont : ContinuousOn g (Set.Icc r0 1) := by
      intro r hr
      have hz0 : (r : ℂ) * Complex.exp ((t n : ℂ) * Complex.I) ≠ 0 := by
        refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le hr0_pos hr.1))
      have hc1' : Continuous (fun s : ℝ => (s : ℂ) * Complex.exp ((t n : ℂ) * Complex.I)) :=
        Complex.continuous_ofReal.mul continuous_const
      have hcomp : ContinuousAt (fun s : ℝ => contourVal a ((s : ℂ) * Complex.exp ((t n : ℂ) * Complex.I))) r :=
        ContinuousAt.comp (f := fun s : ℝ => (s : ℂ) * Complex.exp ((t n : ℂ) * Complex.I))
          (g := contourVal a) (contourVal_continuousAt hz0) (hc1'.continuousAt (x := r))
      exact hcomp.continuousWithinAt
    have hg_r0 : k ≤ g r0 := by
      let z0 := (r0 : ℂ) * Complex.exp ((t n : ℂ) * Complex.I)
      have hz0_norm : ‖z0‖ = r0 := by
        simp only [z0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hinv : ‖z0⁻¹‖ = k + 2 := by
        rw [norm_inv, hz0_norm]; simp [r0]
      have hsub : ‖z0 - (a : ℂ) * (z0.re : ℂ)‖ ≤ 2 := by
        have h1 := norm_sub_le z0 ((a : ℂ) * (z0.re : ℂ))
        have h2 : ‖(a : ℂ) * (z0.re : ℂ)‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (le_of_lt ha_pos)]
          have hre := Complex.abs_re_le_norm z0
          nlinarith [hz0_norm, hr0_lt1]
        linarith [hz0_norm, hr0_lt1]
      have htri : ‖z0⁻¹‖ ≤ g r0 + ‖z0 - (a : ℂ) * (z0.re : ℂ)‖ := by
        change ‖z0⁻¹‖ ≤ contourVal a z0 + ‖z0 - (a : ℂ) * (z0.re : ℂ)‖
        unfold contourVal
        have hrew : z0⁻¹ = (z0 + z0⁻¹ - (a : ℂ) * (z0.re : ℂ)) - (z0 - (a : ℂ) * (z0.re : ℂ)) := by
          ring
        calc
          ‖z0⁻¹‖ = ‖(z0 + z0⁻¹ - (a : ℂ) * (z0.re : ℂ)) - (z0 - (a : ℂ) * (z0.re : ℂ))‖ := by
            rw [← hrew]
          _ ≤ ‖z0 + z0⁻¹ - (a : ℂ) * (z0.re : ℂ)‖ + ‖z0 - (a : ℂ) * (z0.re : ℂ)‖ := norm_sub_le _ _
      linarith
    have hg_1 : g 1 < k := by
      have h1 : g 1 = k * |Real.cos (t n)| := by
        have hn1 : ‖(1 : ℂ) * Complex.exp ((t n : ℂ) * Complex.I)‖ = 1 := by
          simp [Complex.norm_exp_ofReal_mul_I]
        have hcv := contourVal_of_norm_eq_one (c := c) (le_of_lt hk_pos) hn1
        have hre : ((1 : ℂ) * Complex.exp ((t n : ℂ) * Complex.I)).re = Real.cos (t n) := by
          simp [Complex.exp_ofReal_mul_I_re]
        simpa [g, a, k, hre] using hcv
      rw [h1, abs_of_pos (hcos_pos n)]
      nlinarith [hcos_lt1 n]
    have hmem : k ∈ Set.Icc (g 1) (g r0) := ⟨le_of_lt hg_1, hg_r0⟩
    obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc' (le_of_lt hr0_lt1) hg_cont hmem
    have hr_lt1 : r < 1 := by
      refine lt_of_le_of_ne hr_icc.2 ?_
      intro heq; rw [heq] at hr_eq; linarith
    exact ⟨r, hr_icc, hr_lt1, hr_eq⟩
  choose r hr_icc hr_lt1 hr_eq using hex
  refine ⟨fun n => (r n : ℂ) * Complex.exp ((t n : ℂ) * Complex.I), ?_, ?_⟩
  · intro n
    have hr_pos : 0 < r n := lt_of_lt_of_le hr0_pos (hr_icc n).1
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)) (Complex.exp_ne_zero _),
      ?_, hr_eq n⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr_lt1 n
  · have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 (0 : ℝ)) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp h1
      simpa only [t, one_div] using h2
    have hcos_lim : Filter.Tendsto (fun n => Real.cos (t n)) Filter.atTop (𝓝 (1 : ℝ)) := by
      have h1 : Filter.Tendsto (fun n => Real.cos (t n)) Filter.atTop (𝓝 (Real.cos 0)) :=
        (Real.continuous_cos.continuousAt (x := 0)).tendsto.comp ht_lim
      simpa only [Real.cos_zero] using h1
    have hr_lim : Filter.Tendsto r Filter.atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n => 1 - (k / a) * (1 / Real.cos (t n) - 1)) (h := fun _ => (1 : ℝ)) ?_
        tendsto_const_nhds ?_ (fun n => le_of_lt (hr_lt1 n))
      · have hinv : Filter.Tendsto (fun n => (1 : ℝ) / Real.cos (t n)) Filter.atTop (𝓝 ((1 : ℝ) / 1)) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div hcos_lim one_ne_zero
        have hsub : Filter.Tendsto (fun n => 1 - (k / a) * (1 / Real.cos (t n) - 1))
            Filter.atTop (𝓝 (1 - (k / a) * (1 / 1 - 1))) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.mul (hinv.sub tendsto_const_nhds))
        simpa using hsub
      · intro n
        let z := (r n : ℂ) * Complex.exp ((t n : ℂ) * Complex.I)
        have hr_pos : 0 < r n := lt_of_lt_of_le hr0_pos (hr_icc n).1
        have hz_norm : ‖z‖ = r n := by
          simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; linarith
        have hz_re : z.re = r n * Real.cos (t n) := by
          simp [z, Complex.exp_ofReal_mul_I_re]
        have hsq := sq_mul_contourVal_sq (c := c) hz0
        rw [hz_norm, hr_eq n, hz_re] at hsq
        have hbound_sq : (r n * Real.cos (t n) * (1 + c * r n ^ 2)) ^ 2 ≤ (r n ^ 2 * k) ^ 2 := by
          have hnn : 0 ≤ z.im ^ 2 * (1 - r n ^ 2) ^ 2 := by positivity
          nlinarith
        have hlin : r n * Real.cos (t n) * (1 + c * r n ^ 2) ≤ r n ^ 2 * k := by
          have h1 : 0 ≤ r n * Real.cos (t n) * (1 + c * r n ^ 2) := by
            have := hcos_pos n; positivity
          have h2 : 0 ≤ r n ^ 2 * k := by positivity
          nlinarith
        have hlin2 : Real.cos (t n) * (1 + c * r n ^ 2) ≤ r n * k := by
          nlinarith [hr_pos]
        have hlower : r n * (k + a * (1 - r n)) ≤ 1 + c * r n ^ 2 := by
          have : 1 + c * r n ^ 2 - r n * (k + a * (1 - r n)) = (1 - r n) ^ 2 := by
            simp only [a, k]; ring
          nlinarith [sq_nonneg (1 - r n)]
        have hstep : Real.cos (t n) * (k + a * (1 - r n)) ≤ k := by
          have h1 : r n * (Real.cos (t n) * (k + a * (1 - r n))) ≤ r n * k := by
            nlinarith [hcos_pos n, hlower, hlin2]
          nlinarith [hr_pos]
        have hdiv : k + a * (1 - r n) ≤ k / Real.cos (t n) :=
          (le_div_iff₀ (hcos_pos n)).mpr (by linarith)
        have h1mr : 1 - r n ≤ (k / a) * (1 / Real.cos (t n) - 1) := by
          have h2 : a * (1 - r n) ≤ k * (1 / Real.cos (t n) - 1) := by
            have : k / Real.cos (t n) - k = k * (1 / Real.cos (t n) - 1) := by ring
            linarith
          have := (le_div_iff₀ ha_pos).mpr
            (by linarith : (1 - r n) * a ≤ k * (1 / Real.cos (t n) - 1))
          have hrew : k * (1 / Real.cos (t n) - 1) / a = (k / a) * (1 / Real.cos (t n) - 1) := by
            ring
          linarith
        linarith
    have h1 : Filter.Tendsto (fun n => (r n : ℂ)) Filter.atTop (𝓝 ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.comp hr_lim
    have h2 : Filter.Tendsto (fun n => Complex.exp ((t n : ℂ) * Complex.I))
        Filter.atTop (𝓝 (Complex.exp 0)) := by
      have harg : Filter.Tendsto (fun n => (t n : ℂ) * Complex.I) Filter.atTop (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) :=
        ((Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp ht_lim).mul tendsto_const_nhds
      have harg0 : Filter.Tendsto (fun n => (t n : ℂ) * Complex.I) Filter.atTop (𝓝 (0 : ℂ)) := by
        simpa using harg
      exact (Complex.continuous_exp.continuousAt (x := 0)).tendsto.comp harg0
    simpa using h1.mul h2

/-! ### Part 2: Linear Functional `L` and Two Identities -/

/-- Recursive moment sequence `s_j = (z^(j+1) - z̄^(j+1)) / (z - z̄)` defined without division. -/
def recS (x q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * x
  | j + 2 => 2 * x * recS x q (j + 1) - q * recS x q j

lemma recS_step (z : ℂ) : ∀ j : ℕ,
    (recS z.re (‖z‖ ^ 2) j : ℂ) -
      starRingEnd ℂ z * (if j = 0 then 0 else (recS z.re (‖z‖ ^ 2) (j - 1) : ℂ)) = z ^ j
  | 0 => by simp [recS]
  | 1 => by
    simp only [recS, one_ne_zero, if_false, Nat.sub_self, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one, mul_one, pow_one]
    have h2x : (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := by
      have h := Complex.add_conj z; push_cast at h; exact h.symm
    rw [h2x]; ring
  | j + 2 => by
    have ih1 := recS_step z (j + 1)
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at ih1 ⊢
    simp only [recS, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have h2x : (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := by
      have h := Complex.add_conj z; push_cast at h; exact h.symm
    have hq : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rw [h2x, hq]
    calc
      (z + starRingEnd ℂ z) * (recS z.re (‖z‖ ^ 2) (j + 1) : ℂ) -
          z * starRingEnd ℂ z * (recS z.re (‖z‖ ^ 2) j : ℂ) -
          starRingEnd ℂ z * (recS z.re (‖z‖ ^ 2) (j + 1) : ℂ)
        = z * ((recS z.re (‖z‖ ^ 2) (j + 1) : ℂ) -
            starRingEnd ℂ z * (recS z.re (‖z‖ ^ 2) j : ℂ)) := by ring
      _ = z * z ^ (j + 1) := by rw [ih1]
      _ = z ^ (j + 2) := by ring

/-- Table `momentU x q k j = L(X^k * e_j)`. -/
def momentU (x q : ℝ) : ℕ → ℕ → ℝ
  | 0, j => recS x q j
  | k + 1, 0 => momentU x q k 1
  | k + 1, j + 1 => momentU x q k j + momentU x q k (j + 2)

/-- Complex-linear functional `L` on `Polynomial ℂ` uniquely determined by `L(e_j) = s_j`. -/
noncomputable def linL (x q : ℝ) (F : Polynomial ℂ) : ℂ :=
  F.sum fun k c => c * (momentU x q k 0 : ℂ)

lemma linL_zero (x q : ℝ) : linL x q 0 = 0 := by simp [linL]

lemma linL_add (x q : ℝ) (F G : Polynomial ℂ) :
    linL x q (F + G) = linL x q F + linL x q G := by
  unfold linL
  exact Polynomial.sum_add_index F G _ (fun _ => by ring) (fun _ _ _ => by ring)

lemma linL_sub (x q : ℝ) (F G : Polynomial ℂ) :
    linL x q (F - G) = linL x q F - linL x q G := by
  have h := linL_add x q (F - G) G
  rw [sub_add_cancel] at h
  linear_combination -h

lemma linL_C_mul (x q : ℝ) (c : ℂ) (F : Polynomial ℂ) :
    linL x q (Polynomial.C c * F) = c * linL x q F := by
  unfold linL
  rw [← Polynomial.smul_eq_C_mul, Polynomial.sum_smul_index' _ _ _ (fun _ => by ring)]
  simp only [Polynomial.sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma linL_sum {ι : Type*} (x q : ℝ) (s : Finset ι) (f : ι → Polynomial ℂ) :
    linL x q (∑ i ∈ s, f i) = ∑ i ∈ s, linL x q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linL_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, linL_add, ih]

lemma linL_X_pow (x q : ℝ) (k : ℕ) : linL x q (Polynomial.X ^ k) = (momentU x q k 0 : ℂ) := by
  unfold linL
  rw [Polynomial.X_pow_eq_monomial, Polynomial.sum_monomial_index _ _ (by ring)]
  ring

/-- Complexified Chebyshev polynomial `e_j`. -/
noncomputable def chebEC (j : ℕ) : Polynomial ℂ :=
  (chebE j).map (algebraMap ℝ ℂ)

lemma chebEC_zero : chebEC 0 = 1 := by simp [chebEC, chebE]
lemma chebEC_one : chebEC 1 = Polynomial.X := by simp [chebEC, chebE]
lemma chebEC_succ_succ (j : ℕ) :
    chebEC (j + 2) = Polynomial.X * chebEC (j + 1) - chebEC j := by
  simp [chebEC, chebE]

lemma linL_X_pow_mul_chebEC (x q : ℝ) : ∀ j k : ℕ,
    linL x q (Polynomial.X ^ k * chebEC j) = (momentU x q k j : ℂ)
  | 0, k => by rw [chebEC_zero, mul_one, linL_X_pow]
  | 1, k => by
    rw [chebEC_one, ← pow_succ, linL_X_pow]
    rfl
  | j + 2, k => by
    rw [chebEC_succ_succ, mul_sub, ← mul_assoc, ← pow_succ, linL_sub]
    rw [linL_X_pow_mul_chebEC x q (j + 1) (k + 1), linL_X_pow_mul_chebEC x q j k]
    simp only [momentU, Complex.ofReal_add]
    ring

lemma linL_chebEC (x q : ℝ) (j : ℕ) : linL x q (chebEC j) = (recS x q j : ℂ) := by
  have h := linL_X_pow_mul_chebEC x q j 0
  simpa [momentU] using h

lemma linL_X_mul_chebEC (x q : ℝ) (j : ℕ) :
    linL x q (Polynomial.X * chebEC j) =
      if j = 0 then (recS x q 1 : ℂ) else (recS x q (j - 1) : ℂ) + (recS x q (j + 1) : ℂ) := by
  have h := linL_X_pow_mul_chebEC x q j 1
  rw [pow_one] at h
  cases j with
  | zero => simpa [momentU] using h
  | succ m => simpa [momentU, Complex.ofReal_add] using h

/-- First basis identity for `L`: `L((ξ̄ - v) e_j) = (d/q) z^(j+1)`. -/
lemma linL_conj_xi_sub_X_mul_chebEC {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    linL z.re (‖z‖ ^ 2) ((Polynomial.C (starRingEnd ℂ (z + z⁻¹)) - Polynomial.X) * chebEC j) =
      (((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2 : ℝ) : ℂ) * z ^ (j + 1) := by
  let q := ‖z‖ ^ 2
  let d := 1 - q
  let ξ := z + z⁻¹
  have hq_pos : 0 < q := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hq_pos)
  have hq_eq : (q : ℂ) = z * starRingEnd ℂ z := by
    dsimp only [q]
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have h2x : (2 : ℂ) * (z.re : ℂ) = z + starRingEnd ℂ z := by
    have h := Complex.add_conj z; push_cast at h; exact h.symm
  have hbar_xi : starRingEnd ℂ ξ - (2 : ℂ) * (z.re : ℂ) = ((d / q : ℝ) : ℂ) * z := by
    have hzc_ne : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz
    have hξc : starRingEnd ℂ ξ = starRingEnd ℂ z + (starRingEnd ℂ z)⁻¹ := by simp [ξ]
    rw [hξc, h2x, Complex.ofReal_div]
    simp only [d, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hq_eq]
    field_simp [hz, hzc_ne]
    ring
  change linL z.re q ((Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC j) =
      ((d / q : ℝ) : ℂ) * z ^ (j + 1)
  rw [sub_mul, linL_sub, linL_C_mul, linL_chebEC, linL_X_mul_chebEC]
  have hstep := recS_step z j
  cases j with
  | zero =>
    simp only [if_true, recS, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      zero_add, pow_one]
    rw [mul_one]
    exact hbar_xi
  | succ m =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hstep ⊢
    have hrec : (recS z.re q (m + 2) : ℂ) =
        2 * (z.re : ℂ) * (recS z.re q (m + 1) : ℂ) - (q : ℂ) * (recS z.re q m : ℂ) := by
      simp [recS]
    rw [hrec]
    have hstep_c : ((d / q : ℝ) : ℂ) * z *
          ((recS z.re q (m + 1) : ℂ) - starRingEnd ℂ z * (recS z.re q m : ℂ)) =
        ((d / q : ℝ) : ℂ) * z * (recS z.re q (m + 1) : ℂ) -
          (1 - (q : ℂ)) * (recS z.re q m : ℂ) := by
      rw [Complex.ofReal_div]
      simp only [d, Complex.ofReal_sub, Complex.ofReal_one]
      have hdiv : ((1 - (q : ℂ)) / (q : ℂ)) * z * starRingEnd ℂ z = 1 - (q : ℂ) := by
        rw [mul_assoc, ← hq_eq, div_mul_cancel₀ _ hq_ne]
      calc
        (1 - (q : ℂ)) / (q : ℂ) * z *
            ((recS z.re q (m + 1) : ℂ) - starRingEnd ℂ z * (recS z.re q m : ℂ))
          = (1 - (q : ℂ)) / (q : ℂ) * z * (recS z.re q (m + 1) : ℂ) -
              ((1 - (q : ℂ)) / (q : ℂ) * z * starRingEnd ℂ z) * (recS z.re q m : ℂ) := by ring
        _ = (1 - (q : ℂ)) / (q : ℂ) * z * (recS z.re q (m + 1) : ℂ) -
              (1 - (q : ℂ)) * (recS z.re q m : ℂ) := by rw [hdiv]
    calc
      starRingEnd ℂ ξ * (recS z.re q (m + 1) : ℂ) -
          ((recS z.re q m : ℂ) +
            (2 * (z.re : ℂ) * (recS z.re q (m + 1) : ℂ) - (q : ℂ) * (recS z.re q m : ℂ)))
        = (starRingEnd ℂ ξ - 2 * (z.re : ℂ)) * (recS z.re q (m + 1) : ℂ) -
            (1 - (q : ℂ)) * (recS z.re q m : ℂ) := by ring
      _ = ((d / q : ℝ) : ℂ) * z * (recS z.re q (m + 1) : ℂ) -
            (1 - (q : ℂ)) * (recS z.re q m : ℂ) := by rw [hbar_xi]
      _ = ((d / q : ℝ) : ℂ) * z *
            ((recS z.re q (m + 1) : ℂ) - starRingEnd ℂ z * (recS z.re q m : ℂ)) := hstep_c.symm
      _ = ((d / q : ℝ) : ℂ) * z * z ^ (m + 1) := by rw [hstep]
      _ = ((d / q : ℝ) : ℂ) * z ^ (m + 2) := by ring

/-- Second basis identity for `L`: `L(|ξ - v|^2 e_j) = (d/q) * δ_{j,0}`. -/
lemma linL_normSq_xi_sub_X_mul_chebEC {z : ℂ} (hz : z ≠ 0) (j : ℕ) :
    linL z.re (‖z‖ ^ 2) ((Polynomial.C (z + z⁻¹) - Polynomial.X) *
        (Polynomial.C (starRingEnd ℂ (z + z⁻¹)) - Polynomial.X) * chebEC j) =
      if j = 0 then (((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2 : ℝ) : ℂ) else 0 := by
  let ξ := z + z⁻¹
  have h1 := linL_conj_xi_sub_X_mul_chebEC hz
  cases j with
  | zero =>
    simp only [if_true]
    have hrew : (Polynomial.C ξ - Polynomial.X) * (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) *
        chebEC 0 =
        Polynomial.C ξ * ((Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC 0) -
          (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC 1 := by
      rw [chebEC_zero, chebEC_one]; ring
    rw [hrew, linL_sub, linL_C_mul, h1 0, h1 1]
    simp only [ξ]
    field_simp [hz]
    ring
  | succ m =>
    simp only [Nat.succ_ne_zero, if_false]
    have hmul : Polynomial.X * chebEC (m + 1) = chebEC (m + 2) + chebEC m := by
      have := chebEC_succ_succ m; linear_combination -this
    have hrew : (Polynomial.C ξ - Polynomial.X) * (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) *
        chebEC (m + 1) =
        Polynomial.C ξ * ((Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC (m + 1)) -
          (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC (m + 2) -
          (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC m := by
      linear_combination -(Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * hmul
    rw [hrew, linL_sub, linL_sub, linL_C_mul, h1 (m + 1), h1 (m + 2), h1 m]
    simp only [ξ]
    field_simp [hz]
    ring

/-- Gushchin Lemma 2: the two linear functional identities for `H = trPoly N a`. -/
lemma linL_two_identities (N : ℕ) (a : ℕ → ℝ) {z : ℂ} (hz : z ≠ 0) :
    linL z.re (‖z‖ ^ 2) ((Polynomial.C (starRingEnd ℂ (z + z⁻¹)) - Polynomial.X) *
        (trPoly N a).map (algebraMap ℝ ℂ)) =
        (((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2 : ℝ) : ℂ) * OMA.S_arxiv_2206_01697.poly N a z ∧
    linL z.re (‖z‖ ^ 2) ((Polynomial.C (z + z⁻¹) - Polynomial.X) *
        (Polynomial.C (starRingEnd ℂ (z + z⁻¹)) - Polynomial.X) *
        (trPoly N a).map (algebraMap ℝ ℂ)) =
        (((1 - ‖z‖ ^ 2) / ‖z‖ ^ 2 : ℝ) : ℂ) := by
  let q := ‖z‖ ^ 2
  let d := 1 - q
  let ξ := z + z⁻¹
  let HC : Polynomial ℂ := (trPoly N a).map (algebraMap ℝ ℂ)
  have hHC : HC = chebEC 0 + ∑ j ∈ Finset.Icc 2 N, Polynomial.C (a j : ℂ) * chebEC (j - 1) := by
    simp only [HC, trPoly, chebEC, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C]
    rfl
  constructor
  · change linL z.re q ((Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * HC) =
        ((d / q : ℝ) : ℂ) * OMA.S_arxiv_2206_01697.poly N a z
    rw [hHC, mul_add, Finset.mul_sum, linL_add, linL_sum]
    rw [linL_conj_xi_sub_X_mul_chebEC hz 0]
    simp only [OMA.S_arxiv_2206_01697.poly, mul_add, Finset.mul_sum, zero_add, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    have hrew : (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) *
        (Polynomial.C (a j : ℂ) * chebEC (j - 1)) =
        Polynomial.C (a j : ℂ) * ((Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC (j - 1)) := by
      ring
    rw [hrew, linL_C_mul, linL_conj_xi_sub_X_mul_chebEC hz (j - 1), Nat.sub_add_cancel hj1]
    ring
  · change linL z.re q ((Polynomial.C ξ - Polynomial.X) *
        (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * HC) = ((d / q : ℝ) : ℂ)
    rw [hHC, mul_add, Finset.mul_sum, linL_add, linL_sum]
    rw [linL_normSq_xi_sub_X_mul_chebEC hz 0]
    simp only [if_true]
    have hsum0 : ∑ j ∈ Finset.Icc 2 N,
        linL z.re q ((Polynomial.C ξ - Polynomial.X) *
          (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) *
          (Polynomial.C (a j : ℂ) * chebEC (j - 1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j - 1 ≠ 0 := by omega
      have hrew : (Polynomial.C ξ - Polynomial.X) * (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) *
          (Polynomial.C (a j : ℂ) * chebEC (j - 1)) =
          Polynomial.C (a j : ℂ) * ((Polynomial.C ξ - Polynomial.X) *
            (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * chebEC (j - 1)) := by ring
      rw [hrew, linL_C_mul, linL_normSq_xi_sub_X_mul_chebEC hz (j - 1), if_neg hjm, mul_zero]
    rw [hsum0, add_zero]

/-! ### Part 3: Tridiagonal Matrix `T` and Finite Spectral Formula for `L` -/

/-- Entry formula for the symmetric tridiagonal matrix `matT`. -/
noncomputable def matTEntry (N : ℕ) (x d : ℝ) (a b : ℕ) : ℝ :=
  let n := (N + 1) / 2
  let ν : ℝ := ((2 * n - N : ℕ) : ℝ)
  if a = 0 ∧ b = 0 then 2 * x
  else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then Real.sqrt d
  else if a = n ∧ b = n then ν * x
  else if (1 ≤ a ∧ a + 1 = b) ∨ (1 ≤ b ∧ b + 1 = a) then 1
  else 0

lemma matTEntry_symm (N : ℕ) (x d : ℝ) (a b : ℕ) :
    matTEntry N x d a b = matTEntry N x d b a := by
  unfold matTEntry
  have h1 : (a = 0 ∧ b = 0) ↔ (b = 0 ∧ a = 0) := and_comm
  have h2 : ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ↔ ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 0)) := by
    tauto
  have h3 : (a = (N + 1) / 2 ∧ b = (N + 1) / 2) ↔ (b = (N + 1) / 2 ∧ a = (N + 1) / 2) := and_comm
  have h4 : ((1 ≤ a ∧ a + 1 = b) ∨ (1 ≤ b ∧ b + 1 = a)) ↔
      ((1 ≤ b ∧ b + 1 = a) ∨ (1 ≤ a ∧ a + 1 = b)) := or_comm
  simp only [h1, h2, h3, h4]

/-- The `(n + 1) × (n + 1)` real symmetric tridiagonal matrix `T` with `n = (N + 1) / 2`. -/
noncomputable def matT (N : ℕ) (x d : ℝ) :
    Matrix (Fin ((N + 1) / 2 + 1)) (Fin ((N + 1) / 2 + 1)) ℝ :=
  Matrix.of fun i j => matTEntry N x d i.val j.val

lemma matT_isHermitian (N : ℕ) (x d : ℝ) : (matT N x d).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, matT, Matrix.of_apply]
  exact matTEntry_symm N x d j.val i.val

/-- Orthogonal polynomial basis `B_j` for the tridiagonal recurrence. -/
noncomputable def chebB (x q : ℝ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.C ((1 / Real.sqrt (1 - q) : ℝ) : ℂ) * (chebEC 1 - Polynomial.C ((2 * x : ℝ) : ℂ))
  | j + 2 => Polynomial.C ((1 / Real.sqrt (1 - q) : ℝ) : ℂ) *
      (chebEC (j + 2) - Polynomial.C ((2 * x : ℝ) : ℂ) * chebEC (j + 1) +
        Polynomial.C (q : ℂ) * chebEC j)

lemma linL_chebB (x q : ℝ) : ∀ j : ℕ, linL x q (chebB x q j) = if j = 0 then 1 else 0
  | 0 => by
    have h := linL_chebEC x q 0
    simpa [chebB, chebEC_zero, recS] using h
  | 1 => by
    simp only [chebB, one_ne_zero, if_false, linL_C_mul, linL_sub, linL_chebEC]
    have hC : linL x q (Polynomial.C ((2 * x : ℝ) : ℂ)) = ((2 * x : ℝ) : ℂ) := by
      have := linL_C_mul x q ((2 * x : ℝ) : ℂ) 1
      have h1 : linL x q 1 = 1 := by
        have := linL_chebEC x q 0; simpa [chebEC_zero, recS] using this
      rw [mul_one, h1, mul_one] at this
      exact this
    rw [hC]
    simp [recS]
  | j + 2 => by
    simp only [chebB, Nat.succ_ne_zero, if_false, linL_C_mul, linL_add, linL_sub, linL_chebEC]
    simp [recS]

lemma X_mul_chebB {x q : ℝ} (hd : 0 < 1 - q) : ∀ j : ℕ,
    Polynomial.X * chebB x q j =
      match j with
      | 0 => Polynomial.C ((2 * x : ℝ) : ℂ) * chebB x q 0 +
          Polynomial.C ((Real.sqrt (1 - q) : ℝ) : ℂ) * chebB x q 1
      | 1 => Polynomial.C ((Real.sqrt (1 - q) : ℝ) : ℂ) * chebB x q 0 + chebB x q 2
      | m + 2 => chebB x q (m + 1) + chebB x q (m + 3) := by
  have hsd_ne : (Real.sqrt (1 - q) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hd))
  have hsd_sq : ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((Real.sqrt (1 - q) : ℝ) : ℂ) =
      ((1 - q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hd)]
  have hsd_inv : ((Real.sqrt (1 - q) : ℝ) : ℂ) * ((1 / Real.sqrt (1 - q) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]
    exact_mod_cast mul_one_div_cancel (ne_of_gt (Real.sqrt_pos.mpr hd))
  intro j
  cases j with
  | zero =>
    simp only [chebB, chebEC_one, mul_one]
    rw [← mul_assoc, ← map_mul, hsd_inv, map_one, one_mul]
    ring
  | succ m =>
    cases m with
    | zero =>
      simp only [chebB, chebEC_one, chebEC_zero, mul_one]
      have he2 : chebEC 2 = Polynomial.X * Polynomial.X - 1 := by
        rw [chebEC_succ_succ 0, chebEC_one, chebEC_zero]
      rw [he2, chebEC_one]
      have hcoef : ((Real.sqrt (1 - q) : ℝ) : ℂ) =
          ((1 / Real.sqrt (1 - q) : ℝ) : ℂ) * (1 - (q : ℂ)) := by
        rw [Complex.ofReal_div, Complex.ofReal_one]
        have : (1 : ℂ) - (q : ℂ) = ((1 - q : ℝ) : ℂ) := by push_cast; ring
        rw [this, ← hsd_sq]
        field_simp [hsd_ne]
      rw [hcoef, map_mul, map_sub, map_one]
      ring
    | succ k =>
      cases k with
      | zero =>
        simp only [chebB]
        have he2 : chebEC 2 = Polynomial.X * Polynomial.X - 1 := by
          rw [chebEC_succ_succ 0, chebEC_one, chebEC_zero]
        have he3 : chebEC 3 = Polynomial.X * chebEC 2 - Polynomial.X := by
          rw [chebEC_succ_succ 1, chebEC_one]
        rw [chebEC_zero, chebEC_one]
        linear_combination Polynomial.C ((1 / Real.sqrt (1 - q) : ℝ) : ℂ) *
          (Polynomial.C ((2 * x : ℝ) : ℂ) * he2 - he3)
      | succ r =>
        simp only [chebB]
        have h1 : chebEC (r + 4) = Polynomial.X * chebEC (r + 3) - chebEC (r + 2) :=
          chebEC_succ_succ (r + 2)
        have h2 : chebEC (r + 3) = Polynomial.X * chebEC (r + 2) - chebEC (r + 1) :=
          chebEC_succ_succ (r + 1)
        have h3 : chebEC (r + 2) = Polynomial.X * chebEC (r + 1) - chebEC r :=
          chebEC_succ_succ r
        linear_combination Polynomial.C ((1 / Real.sqrt (1 - q) : ℝ) : ℂ) *
          (-h1 + Polynomial.C ((2 * x : ℝ) : ℂ) * h2 - Polynomial.C (q : ℂ) * h3)

/-- Infinite tridiagonal operator `A` acting on sequences `ℕ → ℝ`. -/
noncomputable def astep (x d : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2 * x * v 0 + Real.sqrt d * v 1
  | 1 => Real.sqrt d * v 0 + v 2
  | j + 2 => v (j + 1) + v (j + 3)

/-- `walkW x d k j` is the `j`-th coefficient of `X^k` in the `chebB` basis. -/
noncomputable def walkW (x d : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => astep x d (walkW x d k) j

lemma walkW_eq_zero_of_gt (x d : ℝ) : ∀ k j : ℕ, k < j → walkW x d k j = 0
  | 0, j, hj => by simp [walkW, Nat.ne_of_gt hj]
  | k + 1, 0, hj => by omega
  | k + 1, 1, hj => by
    simp only [walkW, astep]
    rw [walkW_eq_zero_of_gt x d k 0 (by omega), walkW_eq_zero_of_gt x d k 2 (by omega)]
    ring
  | k + 1, j + 2, hj => by
    simp only [walkW, astep]
    rw [walkW_eq_zero_of_gt x d k (j + 1) (by omega), walkW_eq_zero_of_gt x d k (j + 3) (by omega)]
    ring

/-- Expansion `X^k = ∑_{j=0}^k walkW x (1-q) k j * chebB x q j`. -/
lemma X_pow_eq_sum_chebB (x : ℝ) {q : ℝ} (hd : 0 < 1 - q) : ∀ k : ℕ,
    Polynomial.X ^ k = ∑ j ∈ Finset.range (k + 1),
      Polynomial.C ((walkW x (1 - q) k j : ℝ) : ℂ) * chebB x q j
  | 0 => by simp [walkW, chebB]
  | k + 1 => by
    have ih := X_pow_eq_sum_chebB x hd k
    rw [pow_succ', ih, Finset.mul_sum]
    let d := 1 - q
    have hstep : ∀ j ∈ Finset.range (k + 1),
        Polynomial.X * (Polynomial.C ((walkW x d k j : ℝ) : ℂ) * chebB x q j) =
          Polynomial.C ((walkW x d k j : ℝ) : ℂ) * (Polynomial.X * chebB x q j) := by
      intro j _; ring
    rw [Finset.sum_congr rfl hstep]
    have hL : ∀ m : ℕ, m ≥ k + 1 →
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((walkW x d k j : ℝ) : ℂ) * (Polynomial.X * chebB x q j) =
        ∑ j ∈ Finset.range (k + 1),
          Polynomial.C ((walkW x d k j : ℝ) : ℂ) * (Polynomial.X * chebB x q j) := by
      intro m hm
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj_not
      have hgt : k < j := by simp only [Finset.mem_range] at hj_not; omega
      rw [walkW_eq_zero_of_gt x d k j hgt]
      simp
    have hR : ∑ j ∈ Finset.range (k + 2),
          Polynomial.C ((walkW x d (k + 1) j : ℝ) : ℂ) * chebB x q j =
        ∑ j ∈ Finset.range (k + 3),
          Polynomial.C ((walkW x d (k + 1) j : ℝ) : ℂ) * chebB x q j := by
      symm
      rw [Finset.sum_range_succ, walkW_eq_zero_of_gt x d (k + 1) (k + 2) (by omega)]
      simp
    rw [← hL (k + 2) (by omega), hR]
    have hshift : ∀ M : ℕ, ∀ f : ℕ → ℝ, f (M + 2) = 0 → f (M + 3) = 0 →
        ∑ j ∈ Finset.range (M + 3),
          Polynomial.C ((f j : ℝ) : ℂ) * (Polynomial.X * chebB x q j) =
        ∑ j ∈ Finset.range (M + 3),
          Polynomial.C ((astep x d f j : ℝ) : ℂ) * chebB x q j := by
      intro M f hf2 hf3
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, X_mul_chebB hd, astep, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_ofNat, map_add, map_mul]
      have htail :
          ∑ i ∈ Finset.range (M + 1),
            Polynomial.C ((f (i + 2) : ℝ) : ℂ) * (chebB x q (i + 1) + chebB x q (i + 3)) =
          Polynomial.C ((f 2 : ℝ) : ℂ) * chebB x q 1 +
            ∑ i ∈ Finset.range (M + 1),
              Polynomial.C ((f (i + 3) : ℝ) : ℂ) * chebB x q (i + 2) +
            ∑ i ∈ Finset.range (M + 1),
              Polynomial.C ((f (i + 1) : ℝ) : ℂ) * chebB x q (i + 2) -
            Polynomial.C ((f 1 : ℝ) : ℂ) * chebB x q 2 := by
        simp only [mul_add, Finset.sum_add_distrib]
        have hA : ∑ i ∈ Finset.range (M + 1),
              Polynomial.C ((f (i + 2) : ℝ) : ℂ) * chebB x q (i + 1) =
            Polynomial.C ((f 2 : ℝ) : ℂ) * chebB x q 1 +
              ∑ i ∈ Finset.range (M + 1),
                Polynomial.C ((f (i + 3) : ℝ) : ℂ) * chebB x q (i + 2) := by
          rw [Finset.sum_range_succ' (n := M)]
          conv_rhs => rw [Finset.sum_range_succ (n := M)]
          rw [hf3]
          simp only [zero_add, Complex.ofReal_zero, map_zero, zero_mul, add_zero]
          have hidx : ∀ i, i + 1 + 2 = i + 3 ∧ i + 1 + 1 = i + 2 := fun _ => ⟨by omega, by omega⟩
          simp_rw [fun i => (hidx i).1, fun i => (hidx i).2]
          ring
        have hB : ∑ i ∈ Finset.range (M + 1),
              Polynomial.C ((f (i + 2) : ℝ) : ℂ) * chebB x q (i + 3) =
            ∑ i ∈ Finset.range (M + 1),
              Polynomial.C ((f (i + 1) : ℝ) : ℂ) * chebB x q (i + 2) -
            Polynomial.C ((f 1 : ℝ) : ℂ) * chebB x q 2 := by
          rw [Finset.sum_range_succ (n := M)]
          conv_rhs => rw [Finset.sum_range_succ' (n := M)]
          rw [hf2]
          simp only [zero_add, Complex.ofReal_zero, map_zero, zero_mul, add_zero]
          have hidx : ∀ i, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 3 := fun _ => ⟨by omega, by omega⟩
          simp_rw [fun i => (hidx i).1, fun i => (hidx i).2]
          ring
        rw [hA, hB]; ring
      rw [htail]
      have hsum_rhs :
          ∑ i ∈ Finset.range (M + 1),
            (Polynomial.C ((f (i + 1) : ℝ) : ℂ) + Polynomial.C ((f (i + 3) : ℝ) : ℂ)) *
              chebB x q (i + 2) =
          ∑ i ∈ Finset.range (M + 1),
            Polynomial.C ((f (i + 1) : ℝ) : ℂ) * chebB x q (i + 2) +
          ∑ i ∈ Finset.range (M + 1),
            Polynomial.C ((f (i + 3) : ℝ) : ℂ) * chebB x q (i + 2) := by
        simp only [add_mul, Finset.sum_add_distrib]
      rw [hsum_rhs]
      ring
    exact hshift k (walkW x d k) (walkW_eq_zero_of_gt x d k (k + 2) (by omega))
      (walkW_eq_zero_of_gt x d k (k + 3) (by omega))

lemma linL_X_pow_eq_walkW {x q : ℝ} (hd : 0 < 1 - q) (k : ℕ) :
    linL x q (Polynomial.X ^ k) = (walkW x (1 - q) k 0 : ℂ) := by
  rw [X_pow_eq_sum_chebB x hd k, linL_sum]
  rw [Finset.sum_range_succ']
  simp only [linL_C_mul, linL_chebB, if_true, Nat.succ_ne_zero, if_false, mul_one, mul_zero,
    Finset.sum_const_zero, zero_add]

/-- Symmetry of the infinite tridiagonal operator `astep` on finitely supported sequences. -/
lemma astep_symm (x d : ℝ) (M : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ j > M, u j = 0) (hv : ∀ j > M, v j = 0) :
    ∑ j ∈ Finset.range (M + 2), astep x d u j * v j =
      ∑ j ∈ Finset.range (M + 2), u j * astep x d v j := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [zero_add, astep]
  have hL : ∑ i ∈ Finset.range M, (u (i + 1) + u (i + 3)) * v (i + 2) =
      ∑ i ∈ Finset.range M, u (i + 1) * v (i + 2) +
        ∑ i ∈ Finset.range M, u (i + 3) * v (i + 2) := by
    simp only [add_mul, Finset.sum_add_distrib]
  have hR : ∑ i ∈ Finset.range M, u (i + 2) * (v (i + 1) + v (i + 3)) =
      ∑ i ∈ Finset.range M, u (i + 2) * v (i + 1) +
        ∑ i ∈ Finset.range M, u (i + 2) * v (i + 3) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hL, hR]
  have hS1 : u 1 * v 2 + ∑ i ∈ Finset.range M, u (i + 2) * v (i + 3) =
      ∑ i ∈ Finset.range M, u (i + 1) * v (i + 2) := by
    cases M with
    | zero => simp [hv 2 (by omega)]
    | succ m =>
      rw [Finset.sum_range_succ (n := m)]
      conv_rhs => rw [Finset.sum_range_succ' (n := m)]
      rw [hv (m + 3) (by omega), mul_zero, add_zero]
      have hidx : ∀ i, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 3 := fun _ => ⟨by omega, by omega⟩
      simp_rw [fun i => (hidx i).1, fun i => (hidx i).2]
      ring
  have hS2 : u 2 * v 1 + ∑ i ∈ Finset.range M, u (i + 3) * v (i + 2) =
      ∑ i ∈ Finset.range M, u (i + 2) * v (i + 1) := by
    cases M with
    | zero => simp [hu 2 (by omega)]
    | succ m =>
      rw [Finset.sum_range_succ (n := m)]
      conv_rhs => rw [Finset.sum_range_succ' (n := m)]
      rw [hu (m + 3) (by omega), zero_mul, add_zero]
      have hidx : ∀ i, i + 1 + 2 = i + 3 ∧ i + 1 + 1 = i + 2 := fun _ => ⟨by omega, by omega⟩
      simp_rw [fun i => (hidx i).1, fun i => (hidx i).2]
      ring
  linarith

lemma walkW_add_zero (x d : ℝ) : ∀ r s : ℕ,
    walkW x d (r + s) 0 = ∑ j ∈ Finset.range (r + 1), walkW x d r j * walkW x d s j
  | 0, s => by simp [walkW]
  | r + 1, s => by
    have ih := walkW_add_zero x d r (s + 1)
    rw [show r + 1 + s = r + (s + 1) by omega, ih]
    have hsym := astep_symm x d (r + s + 1) (walkW x d r) (walkW x d s)
      (fun j hj => walkW_eq_zero_of_gt x d r j (by omega))
      (fun j hj => walkW_eq_zero_of_gt x d s j (by omega))
    have hL : ∑ j ∈ Finset.range (r + 1), walkW x d r j * walkW x d (s + 1) j =
        ∑ j ∈ Finset.range (r + s + 1 + 2), walkW x d r j * astep x d (walkW x d s) j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj_not
      have hgt : r < j := by simp only [Finset.mem_range] at hj_not; omega
      rw [walkW_eq_zero_of_gt x d r j hgt, zero_mul]
    have hR : ∑ j ∈ Finset.range (r + 1 + 1), walkW x d (r + 1) j * walkW x d s j =
        ∑ j ∈ Finset.range (r + s + 1 + 2), astep x d (walkW x d r) j * walkW x d s j := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro j _ hj_not
      have hgt : r + 1 < j := by simp only [Finset.mem_range] at hj_not; omega
      rw [walkW_eq_zero_of_gt x d (r + 1) j hgt, zero_mul]
    rw [hL, ← hsym, ← hR]

/-- Zero-extended `ℕ → ℝ` view of a vector `v : Fin ((N + 1) / 2 + 1) → ℝ`. -/
def vecPad (N : ℕ) (v : Fin ((N + 1) / 2 + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < (N + 1) / 2 + 1 then v ⟨k, h⟩ else 0

lemma vecPad_val (N : ℕ) (v : Fin ((N + 1) / 2 + 1) → ℝ) (i : Fin ((N + 1) / 2 + 1)) :
    vecPad N v i.val = v i := by
  simp [vecPad, i.isLt]

/-- Entry evaluation helpers for `matTEntry`. -/
lemma matTEntry_zero {N : ℕ} (hN : 4 ≤ N) (x d : ℝ) (b : ℕ) :
    matTEntry N x d 0 b = if b = 0 then 2 * x else if b = 1 then Real.sqrt d else 0 := by
  unfold matTEntry
  dsimp only
  have hn2 : 2 ≤ (N + 1) / 2 := by omega
  by_cases hb0 : b = 0
  · subst hb0; simp
  · rw [if_neg (by omega), if_neg hb0]
    by_cases hb1 : b = 1
    · subst hb1; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hb1]

lemma matTEntry_one {N : ℕ} (hN : 4 ≤ N) (x d : ℝ) (b : ℕ) :
    matTEntry N x d 1 b = if b = 0 then Real.sqrt d else if b = 2 then 1 else 0 := by
  unfold matTEntry
  dsimp only
  have hn2 : 2 ≤ (N + 1) / 2 := by omega
  rw [if_neg (by omega)]
  by_cases hb0 : b = 0
  · subst hb0; simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg hb0]
    by_cases hb2 : b = 2
    · subst hb2; simp
    · rw [if_neg (by omega), if_neg hb2]

lemma matTEntry_top {N : ℕ} (hN : 4 ≤ N) (x d : ℝ) {b : ℕ} (hb : b ≤ (N + 1) / 2) :
    matTEntry N x d ((N + 1) / 2) b =
      if b = (N + 1) / 2 then ((2 * ((N + 1) / 2) - N : ℕ) : ℝ) * x
      else if b = (N + 1) / 2 - 1 then 1
      else 0 := by
  unfold matTEntry
  have hn2 : 2 ≤ (N + 1) / 2 := by omega
  dsimp only
  split_ifs <;> first | rfl | omega

lemma matTEntry_mid {N : ℕ} (x d : ℝ) {a : ℕ}
    (ha2 : 2 ≤ a) (han : a < (N + 1) / 2) (b : ℕ) :
    matTEntry N x d a b = if b = a - 1 ∨ b = a + 1 then 1 else 0 := by
  unfold matTEntry
  dsimp only
  split_ifs <;> first | rfl | omega

/-- Action of `matT N x d` on a vector `v : Fin (n + 1) → ℝ`. -/
lemma matT_mulVec_apply {N : ℕ} (hN : 4 ≤ N) (x d : ℝ)
    (v : Fin ((N + 1) / 2 + 1) → ℝ) (i : Fin ((N + 1) / 2 + 1)) :
    (matT N x d *ᵥ v) i =
      if i.val = (N + 1) / 2 then
        vecPad N v ((N + 1) / 2 - 1) + ((2 * ((N + 1) / 2) - N : ℕ) : ℝ) * x * vecPad N v ((N + 1) / 2)
      else astep x d (vecPad N v) i.val := by
  have hn2 : 2 ≤ (N + 1) / 2 := by omega
  rw [Matrix.mulVec, dotProduct]
  change ∑ j : Fin ((N + 1) / 2 + 1), matTEntry N x d i.val j.val * v j = _
  by_cases hi0 : i.val = 0
  · have hi_ne_n : i.val ≠ (N + 1) / 2 := by omega
    rw [if_neg hi_ne_n, hi0]
    simp only [astep, matTEntry_zero hN]
    let j0 : Fin ((N + 1) / 2 + 1) := ⟨0, by omega⟩
    let j1 : Fin ((N + 1) / 2 + 1) := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    rw [Finset.sum_eq_add j0 j1 hj01]
    · simp only [j0, j1, vecPad, show 0 < (N + 1) / 2 + 1 by omega,
        show 1 < (N + 1) / 2 + 1 by omega, dif_pos, if_true, one_ne_zero, if_false]
    · intro j _ hj
      have hjv0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hjv1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [hjv0, hjv1]
    · intro h; exact absurd (Finset.mem_univ j0) h
    · intro h; exact absurd (Finset.mem_univ j1) h
  · by_cases hi1 : i.val = 1
    · have hi_ne_n : i.val ≠ (N + 1) / 2 := by omega
      rw [if_neg hi_ne_n, hi1]
      simp only [astep, matTEntry_one hN]
      let j0 : Fin ((N + 1) / 2 + 1) := ⟨0, by omega⟩
      let j2 : Fin ((N + 1) / 2 + 1) := ⟨2, by omega⟩
      have hj02 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
      rw [Finset.sum_eq_add j0 j2 hj02]
      · simp only [j0, j2, vecPad, show 0 < (N + 1) / 2 + 1 by omega,
          show 2 < (N + 1) / 2 + 1 by omega, dif_pos, if_true, if_false,
          show (2 : ℕ) ≠ 0 by decide, one_mul]
      · intro j _ hj
        have hjv0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hjv2 : j.val ≠ 2 := fun h => hj.2 (Fin.ext h)
        simp [hjv0, hjv2]
      · intro h; exact absurd (Finset.mem_univ j0) h
      · intro h; exact absurd (Finset.mem_univ j2) h
    · by_cases hin : i.val = (N + 1) / 2
      · rw [if_pos hin, hin]
        have hterm : ∀ j : Fin ((N + 1) / 2 + 1),
            matTEntry N x d ((N + 1) / 2) j.val * v j =
            (if j.val = (N + 1) / 2 then ((2 * ((N + 1) / 2) - N : ℕ) : ℝ) * x
             else if j.val = (N + 1) / 2 - 1 then 1 else 0) * v j :=
          fun j => by rw [matTEntry_top hN x d (Nat.lt_succ_iff.mp j.isLt)]
        simp_rw [hterm]
        let jm : Fin ((N + 1) / 2 + 1) := ⟨(N + 1) / 2 - 1, by omega⟩
        let jn : Fin ((N + 1) / 2 + 1) := ⟨(N + 1) / 2, by omega⟩
        have hjm_ne : jm ≠ jn := by simp [jm, jn, Fin.ext_iff]; omega
        rw [Finset.sum_eq_add jm jn hjm_ne]
        · simp only [jm, jn, vecPad, show (N + 1) / 2 - 1 < (N + 1) / 2 + 1 by omega,
            show (N + 1) / 2 < (N + 1) / 2 + 1 by omega, dif_pos,
            show (N + 1) / 2 - 1 ≠ (N + 1) / 2 by omega, if_false, if_true, one_mul]
        · intro j _ hj
          have hjvm : j.val ≠ (N + 1) / 2 - 1 := fun h => hj.1 (Fin.ext h)
          have hjvn : j.val ≠ (N + 1) / 2 := fun h => hj.2 (Fin.ext h)
          simp [hjvm, hjvn]
        · intro h; exact absurd (Finset.mem_univ jm) h
        · intro h; exact absurd (Finset.mem_univ jn) h
      · rw [if_neg hin]
        have hi_ge2 : 2 ≤ i.val := by omega
        have hi_lt_n : i.val < (N + 1) / 2 := by omega
        simp_rw [matTEntry_mid x d hi_ge2 hi_lt_n]
        let jm : Fin ((N + 1) / 2 + 1) := ⟨i.val - 1, by omega⟩
        let jp : Fin ((N + 1) / 2 + 1) := ⟨i.val + 1, by omega⟩
        have hmp : jm ≠ jp := by simp [jm, jp, Fin.ext_iff]
        rw [Finset.sum_eq_add jm jp hmp]
        · have hrew : i.val = (i.val - 2) + 2 := by omega
          conv_rhs => rw [hrew]
          simp only [astep, show i.val - 2 + 1 = i.val - 1 by omega,
            show i.val - 2 + 3 = i.val + 1 by omega]
          simp only [jm, jp, vecPad, show i.val - 1 < (N + 1) / 2 + 1 by omega,
            show i.val + 1 < (N + 1) / 2 + 1 by omega, dif_pos, true_or, or_true, if_true, one_mul]
        · intro j _ hj
          have hjvm : j.val ≠ i.val - 1 := fun h => hj.1 (Fin.ext h)
          have hjvp : j.val ≠ i.val + 1 := fun h => hj.2 (Fin.ext h)
          simp [hjvm, hjvp]
        · intro h; exact absurd (Finset.mem_univ jm) h
        · intro h; exact absurd (Finset.mem_univ jp) h

lemma matT_pow_col0_eq_walkW {N : ℕ} (hN : 4 ≤ N) (x d : ℝ) :
    ∀ r ≤ (N + 1) / 2, ∀ i : Fin ((N + 1) / 2 + 1),
      (matT N x d ^ r) i 0 = walkW x d r i.val := by
  intro r hr
  induction r with
  | zero =>
    intro i
    rw [pow_zero, Matrix.one_apply]
    simp only [walkW, Fin.ext_iff, Fin.val_zero]
  | succ k ih =>
    intro i
    have hk : k < (N + 1) / 2 := by omega
    have hmul : (matT N x d ^ (k + 1)) i 0 =
        (matT N x d *ᵥ fun j => (matT N x d ^ k) j 0) i := by
      rw [pow_succ', Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hmul, matT_mulVec_apply hN]
    have hv_eq : ∀ m < (N + 1) / 2 + 1,
        vecPad N (fun j => (matT N x d ^ k) j 0) m = walkW x d k m := by
      intro m hm
      simp only [vecPad, dif_pos hm]
      exact ih (by omega) ⟨m, hm⟩
    by_cases hin : i.val = (N + 1) / 2
    · rw [if_pos hin]
      rw [hv_eq ((N + 1) / 2 - 1) (by omega), hv_eq ((N + 1) / 2) (by omega)]
      rw [walkW_eq_zero_of_gt x d k ((N + 1) / 2) hk, mul_zero, add_zero]
      have hn2 : 2 ≤ (N + 1) / 2 := by omega
      have hrew : i.val = ((N + 1) / 2 - 2) + 2 := by omega
      rw [hrew]
      simp only [walkW, astep]
      rw [show (N + 1) / 2 - 2 + 1 = (N + 1) / 2 - 1 by omega,
        show (N + 1) / 2 - 2 + 3 = (N + 1) / 2 + 1 by omega,
        walkW_eq_zero_of_gt x d k ((N + 1) / 2 + 1) (by omega), add_zero]
    · rw [if_neg hin]
      have hi_lt : i.val < (N + 1) / 2 := by omega
      cases hi : i.val with
      | zero =>
        simp only [walkW, astep]
        rw [hv_eq 0 (by omega), hv_eq 1 (by omega)]
      | succ m =>
        cases m with
        | zero =>
          simp only [walkW, astep]
          rw [hv_eq 0 (by omega), hv_eq 2 (by omega)]
        | succ r' =>
          simp only [walkW, astep]
          rw [hv_eq (r' + 1) (by omega), hv_eq (r' + 3) (by omega)]

lemma matT_pow_col0_succ_even {N : ℕ} (hN : 4 ≤ N) (heven : 2 * ((N + 1) / 2) = N)
    (x d : ℝ) (i : Fin ((N + 1) / 2 + 1)) :
    (matT N x d ^ ((N + 1) / 2 + 1)) i 0 = walkW x d ((N + 1) / 2 + 1) i.val := by
  have hn2 : 2 ≤ (N + 1) / 2 := by omega
  have hmul : (matT N x d ^ ((N + 1) / 2 + 1)) i 0 =
      (matT N x d *ᵥ fun j => (matT N x d ^ ((N + 1) / 2)) j 0) i := by
    rw [pow_succ', Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul, matT_mulVec_apply hN]
  have hv_eq : ∀ m < (N + 1) / 2 + 1,
      vecPad N (fun j => (matT N x d ^ ((N + 1) / 2)) j 0) m = walkW x d ((N + 1) / 2) m := by
    intro m hm
    simp only [vecPad, dif_pos hm]
    exact matT_pow_col0_eq_walkW hN x d ((N + 1) / 2) (le_refl _) ⟨m, hm⟩
  by_cases hin : i.val = (N + 1) / 2
  · rw [if_pos hin]
    have hnu : ((2 * ((N + 1) / 2) - N : ℕ) : ℝ) = 0 := by
      have : 2 * ((N + 1) / 2) - N = 0 := by omega
      simp [this]
    rw [hnu, zero_mul, zero_mul, add_zero, hv_eq ((N + 1) / 2 - 1) (by omega)]
    have hrew : i.val = ((N + 1) / 2 - 2) + 2 := by omega
    rw [hrew]
    simp only [walkW, astep]
    rw [show (N + 1) / 2 - 2 + 1 = (N + 1) / 2 - 1 by omega,
      show (N + 1) / 2 - 2 + 3 = (N + 1) / 2 + 1 by omega,
      walkW_eq_zero_of_gt x d ((N + 1) / 2) ((N + 1) / 2 + 1) (by omega), add_zero]
  · rw [if_neg hin]
    have hi_lt : i.val < (N + 1) / 2 := by omega
    cases hi : i.val with
    | zero =>
      simp only [walkW, astep]
      rw [hv_eq 0 (by omega), hv_eq 1 (by omega)]
    | succ m =>
      cases m with
      | zero =>
        simp only [walkW, astep]
        rw [hv_eq 0 (by omega), hv_eq 2 (by omega)]
      | succ r' =>
        simp only [walkW, astep]
        rw [hv_eq (r' + 1) (by omega), hv_eq (r' + 3) (by omega)]

/-- Gushchin Lemma 3 for monomials: `L(X^ℓ) = (T^ℓ) 0 0` for all `ℓ ≤ N + 1`. -/
lemma linL_X_pow_eq_matT_pow {N : ℕ} (hN : 4 ≤ N) {x q : ℝ} (hd : 0 < 1 - q)
    {ℓ : ℕ} (hℓ : ℓ ≤ N + 1) :
    linL x q (Polynomial.X ^ ℓ) = ((matT N x (1 - q) ^ ℓ) 0 0 : ℂ) := by
  let n := (N + 1) / 2
  let T := matT N x (1 - q)
  have hT_symm : ∀ k : ℕ, (T ^ k)ᵀ = T ^ k := by
    intro k
    have h1 : Tᵀ = T := by
      ext i j
      simp only [Matrix.transpose_apply, T, matT, Matrix.of_apply]
      exact matTEntry_symm N x (1 - q) j.val i.val
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.transpose_mul, ih, h1, ← pow_succ', pow_succ]
  rw [linL_X_pow_eq_walkW hd ℓ]
  congr 1
  by_cases h2n : ℓ ≤ 2 * n
  · let r := min ℓ n
    let s := ℓ - r
    have hr : r ≤ n := min_le_right ℓ n
    have hs : s ≤ n := by omega
    have hrs : r + s = ℓ := by omega
    rw [← hrs, walkW_add_zero, pow_add, Matrix.mul_apply]
    have hcol : ∀ i : Fin ((N + 1) / 2 + 1), (matT N x (1 - q) ^ r) 0 i = (matT N x (1 - q) ^ r) i 0 := by
      intro i
      exact congrFun (congrFun (hT_symm r) i) 0
    simp_rw [hcol]
    simp_rw [matT_pow_col0_eq_walkW hN x (1 - q) r hr,
      matT_pow_col0_eq_walkW hN x (1 - q) s hs]
    rw [Fin.sum_univ_eq_sum_range (fun j => walkW x (1 - q) r j * walkW x (1 - q) s j)]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hj_not
    have hgt : r < j := by simp only [Finset.mem_range] at hj_not; omega
    rw [walkW_eq_zero_of_gt x (1 - q) r j hgt, zero_mul]
  · have heven : 2 * ((N + 1) / 2) = N := by omega
    have hℓ_eq : ℓ = (N + 1) / 2 + ((N + 1) / 2 + 1) := by omega
    rw [hℓ_eq, walkW_add_zero, pow_add, Matrix.mul_apply]
    have hcol : ∀ i : Fin ((N + 1) / 2 + 1),
        (matT N x (1 - q) ^ ((N + 1) / 2)) 0 i = (matT N x (1 - q) ^ ((N + 1) / 2)) i 0 := by
      intro i
      exact congrFun (congrFun (hT_symm ((N + 1) / 2)) i) 0
    simp_rw [hcol]
    simp_rw [matT_pow_col0_eq_walkW hN x (1 - q) ((N + 1) / 2) (le_refl _),
      matT_pow_col0_succ_even hN heven x (1 - q)]
    rw [Fin.sum_univ_eq_sum_range
      (fun j => walkW x (1 - q) ((N + 1) / 2) j * walkW x (1 - q) ((N + 1) / 2 + 1) j)]

/-- Spectral formula for `(A ^ ℓ) 0 0` in terms of `eigenvectorBasis` and `eigenvalues`. -/
lemma matT_pow_zero_zero_spectral {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (ℓ : ℕ) :
    (A ^ ℓ) 0 0 = ∑ i : Fin m, ((hA.eigenvectorBasis i).ofLp 0) ^ 2 * hA.eigenvalues i ^ ℓ := by
  let b := hA.eigenvectorBasis
  let ev := hA.eigenvalues
  have hpow_mulVec : ∀ k : ℕ, ∀ i : Fin m,
      (A ^ k).mulVec (b i).ofLp = ev i ^ k • (b i).ofLp := by
    intro k i
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
        hA.mulVec_eigenvectorBasis i, smul_smul, pow_succ]
  let e0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j : Fin m => if j = 0 then 1 else 0)
  have hrepr := b.sum_repr' e0
  have hinner : ∀ i : Fin m, inner ℝ (b i) e0 = (b i).ofLp 0 := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, e0]
    simp [Finset.sum_ite_eq']
  have he0_eq : e0.ofLp = ∑ i : Fin m, (b i).ofLp 0 • (b i).ofLp := by
    have h1 := congrArg WithLp.ofLp hrepr
    rw [← h1]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, hinner]
  have hcol0 : (A ^ ℓ) 0 0 = ((A ^ ℓ).mulVec e0.ofLp) 0 := by
    simp only [Matrix.mulVec, dotProduct, e0]
    simp [Finset.sum_ite_eq']
  rw [hcol0, he0_eq]
  have hmv_sum : (A ^ ℓ).mulVec (∑ i : Fin m, (b i).ofLp 0 • (b i).ofLp) =
      ∑ i : Fin m, (b i).ofLp 0 • ((A ^ ℓ).mulVec (b i).ofLp) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hmv_sum]
  simp only [hpow_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Gushchin's spectral formula `L(F) = ∑_i |u_i(0)|^2 F(v_i)` for `deg F ≤ N + 1`. -/
lemma linL_eq_spectral_sum {N : ℕ} (hN : 4 ≤ N) {x q : ℝ} (hd : 0 < 1 - q)
    {F : Polynomial ℂ} (hdeg : F.natDegree ≤ N + 1) :
    let hT := matT_isHermitian N x (1 - q)
    linL x q F =
      ∑ i : Fin ((N + 1) / 2 + 1),
        ((((hT.eigenvectorBasis i).ofLp 0) ^ 2 : ℝ) : ℂ) * F.eval (hT.eigenvalues i : ℂ) := by
  intro hT
  have hF_sum : F = ∑ k ∈ Finset.range (F.natDegree + 1),
      Polynomial.C (F.coeff k) * Polynomial.X ^ k := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_range F)
  conv_lhs => rw [hF_sum]
  rw [linL_sum]
  have hterm : ∀ k ∈ Finset.range (F.natDegree + 1),
      linL x q (Polynomial.C (F.coeff k) * Polynomial.X ^ k) =
        ∑ i : Fin ((N + 1) / 2 + 1),
          ((((hT.eigenvectorBasis i).ofLp 0) ^ 2 : ℝ) : ℂ) *
            (F.coeff k * (hT.eigenvalues i : ℂ) ^ k) := by
    intro k hk
    have hk_le : k ≤ N + 1 := by
      have := Finset.mem_range.mp hk; omega
    rw [linL_C_mul, linL_X_pow_eq_matT_pow hN hd hk_le,
      matT_pow_zero_zero_spectral hT k, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Polynomial.eval_eq_sum_range]

/-! ### Part 4: Spectral Bounds on `T` (Gushchin Lemma 4) -/

/-- Determinant inequality `k * (1 - x^2) / 2 ≥ d` on the contour for `c ≥ 1/2`. -/
lemma contour_det_ineq {c : ℝ} (hc_ge : 1 / 2 ≤ c) (hc_lt : c < 1)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) (hcv : contourVal (1 - c) z = 1 + c) :
    1 - ‖z‖ ^ 2 ≤ (1 + c) * (1 - z.re ^ 2) / 2 := by
  let a := 1 - c
  let k := 1 + c
  let q := ‖z‖ ^ 2
  let d := 1 - q
  let x := z.re
  have hq_pos : 0 < q := sq_pos_of_pos (norm_pos_iff.mpr hz0)
  have hq_lt1 : q < 1 := by dsimp only [q]; nlinarith [norm_nonneg z]
  have hy2 : z.im ^ 2 = q - x ^ 2 := by
    have := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at this
    dsimp only [q, x]; nlinarith
  have hsq := sq_mul_contourVal_sq (c := c) hz0
  rw [hcv, hy2] at hsq
  have hcont : k ^ 2 * q = d ^ 2 + k * (2 - a * q) * x ^ 2 := by
    have hq_eq : q * (k ^ 2 * q - (d ^ 2 + k * (2 - a * q) * x ^ 2)) = 0 := by
      have hid : q * (k ^ 2 * q - (d ^ 2 + k * (2 - a * q) * x ^ 2)) =
          q ^ 2 * k ^ 2 - (x ^ 2 * (1 + c * q) ^ 2 + (q - x ^ 2) * (1 - q) ^ 2) := by
        dsimp only [a, k, d]; ring
      linarith
    rcases mul_eq_zero.mp hq_eq with h | h
    · linarith
    · linarith
  have h2aq_pos : 0 < 2 - a * q := by dsimp only [a]; nlinarith
  have hid2 : 2 * (2 - a * q) * (k * (1 - x ^ 2) / 2 - d) = (2 * c - 1) * d ^ 2 := by
    have hrew : 2 * (2 - a * q) * (k * (1 - x ^ 2) / 2 - d) - (2 * c - 1) * d ^ 2 =
        (k ^ 2 * q - (d ^ 2 + k * (2 - a * q) * x ^ 2)) := by
      dsimp only [a, k, d]; ring
    linarith
  have hrhs_nn : 0 ≤ (2 * c - 1) * d ^ 2 := by nlinarith [sq_nonneg d]
  nlinarith

/-- Explicit quadratic form of `matT N x d`. -/
lemma matT_quadForm_eq {N : ℕ} (hN : 4 ≤ N) (x d : ℝ)
    (v : Fin ((N + 1) / 2 + 1) → ℝ) :
    v ⬝ᵥ (matT N x d *ᵥ v) =
      2 * x * vecPad N v 0 ^ 2 + 2 * Real.sqrt d * vecPad N v 0 * vecPad N v 1 +
        2 * (∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1), vecPad N v j * vecPad N v (j + 1)) +
        ((2 * ((N + 1) / 2) - N : ℕ) : ℝ) * x * vecPad N v ((N + 1) / 2) ^ 2 := by
  let n := (N + 1) / 2
  let ν : ℝ := ((2 * n - N : ℕ) : ℝ)
  let f := vecPad N v
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  simp only [dotProduct]
  have hrewrite : ∑ i : Fin ((N + 1) / 2 + 1), v i * (matT N x d *ᵥ v) i =
      ∑ i : Fin ((N + 1) / 2 + 1),
        f i.val * (if i.val = n then f (n - 1) + ν * x * f n else astep x d f i.val) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← vecPad_val N v i, matT_mulVec_apply hN]
  rw [hrewrite]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    f i * (if i = n then f (n - 1) + ν * x * f n else astep x d f i))]
  rw [Finset.sum_range_succ, if_pos rfl]
  have hlt_n : ∀ i ∈ Finset.range n,
      f i * (if i = n then f (n - 1) + ν * x * f n else astep x d f i) =
      f i * astep x d f i := by
    intro i hi
    rw [if_neg (ne_of_lt (Finset.mem_range.mp hi))]
  rw [Finset.sum_congr rfl hlt_n]
  have hn_eq : n = (n - 2) + 2 := by omega
  have hsum_peel : ∑ i ∈ Finset.range n, f i * astep x d f i =
      (∑ i ∈ Finset.range (n - 2), f (i + 2) * (f (i + 1) + f (i + 3))) +
        f 1 * (Real.sqrt d * f 0 + f 2) + f 0 * (2 * x * f 0 + Real.sqrt d * f 1) := by
    conv_lhs => rw [hn_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, astep]
  rw [hsum_peel]
  have htail : ∑ i ∈ Finset.range (n - 2), f (i + 2) * (f (i + 1) + f (i + 3)) =
      ∑ i ∈ Finset.range (n - 2), f (i + 1) * f (i + 2) +
        ∑ i ∈ Finset.range (n - 2), f (i + 2) * f (i + 3) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [htail]
  have hIcc : ∑ j ∈ Finset.Icc 1 (n - 1), f j * f (j + 1) =
      ∑ i ∈ Finset.range (n - 1), f (i + 1) * f (i + 2) := by
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj
      rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
  change _ = 2 * x * f 0 ^ 2 + 2 * Real.sqrt d * f 0 * f 1 +
      2 * (∑ j ∈ Finset.Icc 1 (n - 1), f j * f (j + 1)) + ν * x * f n ^ 2
  rw [hIcc]
  have h1 : f 1 * f 2 + ∑ i ∈ Finset.range (n - 2), f (i + 2) * f (i + 3) =
      ∑ i ∈ Finset.range (n - 1), f (i + 1) * f (i + 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ']
    have hidx : ∀ i, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 3 := fun _ => ⟨by omega, by omega⟩
    simp_rw [fun i => (hidx i).1, fun i => (hidx i).2]
    ring
  have h2 : ∑ i ∈ Finset.range (n - 2), f (i + 1) * f (i + 2) + f n * f (n - 1) =
      ∑ i ∈ Finset.range (n - 1), f (i + 1) * f (i + 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ]
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega]
    ring
  linarith

/-- Positive semidefiniteness `(k + a * x) I - T ⪰ 0` (upper half of Gushchin Lemma 4). -/
lemma matT_upper_quadForm {N : ℕ} (hN : 4 ≤ N) {x d : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ 1) (hd_pos : 0 < d)
    (hdet : d ≤ (1 + Real.cos (2 * Real.pi / (N + 2))) * (1 - x ^ 2) / 2)
    (v : Fin ((N + 1) / 2 + 1) → ℝ) :
    v ⬝ᵥ (matT N x d *ᵥ v) ≤
      ((1 + Real.cos (2 * Real.pi / (N + 2))) + (1 - Real.cos (2 * Real.pi / (N + 2))) * x) *
        (v ⬝ᵥ v) := by
  let c := Real.cos (2 * Real.pi / (N + 2))
  let a := 1 - c
  let k := 1 + c
  let n := (N + 1) / 2
  let ν : ℝ := ((2 * n - N : ℕ) : ℝ)
  let f := vecPad N v
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  have hnu_le1 : ν ≤ 1 := by
    dsimp only [ν]
    have h : 2 * n - N ≤ 1 := by dsimp only [n]; omega
    exact_mod_cast h
  have hc_pos : 0 < k := by
    have hθ_pos : 0 < 2 * Real.pi / (N + 2) := by positivity
    have hθ_le : 2 * Real.pi / (N + 2) ≤ Real.pi / 3 := by
      have hN6 : (6 : ℝ) ≤ (N + 2 : ℝ) := by exact_mod_cast (by omega : 6 ≤ N + 2)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hc_ge : 1 / 2 ≤ c := by
      dsimp only [c]
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
    dsimp only [k]; linarith
  -- Step 1: 2x2 block M ⪰ 0.
  let QM : ℝ := k * (1 - x) * f 0 ^ 2 - 2 * Real.sqrt d * f 0 * f 1 + (1 + x) / 2 * f 1 ^ 2
  have hQM_nn : 0 ≤ QM := by
    by_cases hx_eq1 : x = 1
    · have hd0 : d ≤ 0 := by rw [hx_eq1] at hdet; norm_num at hdet; linarith
      linarith
    · have h1mx : 0 < 1 - x := lt_of_le_of_ne (by linarith) (fun h => hx_eq1 (by linarith))
      have hk1mx : 0 < k * (1 - x) := mul_pos hc_pos h1mx
      have hid : QM = k * (1 - x) * (f 0 - Real.sqrt d / (k * (1 - x)) * f 1) ^ 2 +
          ((1 + x) / 2 - d / (k * (1 - x))) * f 1 ^ 2 := by
        have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt (le_of_lt hd_pos)
        dsimp only [QM]
        field_simp [ne_of_gt hk1mx]
        linear_combination -2 * f 1 ^ 2 * hsd
      rw [hid]
      have hrem : 0 ≤ (1 + x) / 2 - d / (k * (1 - x)) := by
        rw [sub_nonneg, div_le_iff₀ hk1mx]
        have : (1 + x) / 2 * (k * (1 - x)) = k * (1 - x ^ 2) / 2 := by ring
        linarith
      positivity
  -- Step 2: Endpoint D(1) ⪰ 0.
  let Splus : ℝ := ∑ j ∈ Finset.Icc 1 (n - 1), (f j - f (j + 1)) ^ 2 + (1 - ν) * f n ^ 2
  have hSplus_nn : 0 ≤ Splus := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hSplus_eq : Splus =
      2 * (∑ j ∈ Finset.Icc 1 n, f j ^ 2) - f 1 ^ 2 - ν * f n ^ 2 -
        2 * (∑ j ∈ Finset.Icc 1 (n - 1), f j * f (j + 1)) := by
    have hexp : ∑ j ∈ Finset.Icc 1 (n - 1), (f j - f (j + 1)) ^ 2 =
        (∑ j ∈ Finset.Icc 1 (n - 1), f j ^ 2) +
        (∑ j ∈ Finset.Icc 1 (n - 1), f (j + 1) ^ 2) -
        2 * (∑ j ∈ Finset.Icc 1 (n - 1), f j * f (j + 1)) := by
      have h1 : ∀ j, (f j - f (j + 1)) ^ 2 = f j ^ 2 + f (j + 1) ^ 2 - 2 * (f j * f (j + 1)) :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hA : ∑ j ∈ Finset.Icc 1 (n - 1), f j ^ 2 + f n ^ 2 = ∑ j ∈ Finset.Icc 1 n, f j ^ 2 := by
      have hU : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hU, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    have hB : f 1 ^ 2 + ∑ j ∈ Finset.Icc 1 (n - 1), f (j + 1) ^ 2 =
        ∑ j ∈ Finset.Icc 1 n, f j ^ 2 := by
      have hshift : ∑ j ∈ Finset.Icc 1 (n - 1), f (j + 1) ^ 2 = ∑ j ∈ Finset.Icc 2 n, f j ^ 2 := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 _ j2 _ h; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rfl
      rw [hshift]
      have hU : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hU, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    dsimp only [Splus]
    rw [hexp]
    linarith
  -- Step 3: Endpoint D(-1) ⪰ 0 via g_j = sin(2π j / (N + 2)).
  let g : ℕ → ℝ := fun j => Real.sin (2 * Real.pi * (j : ℝ) / ((N + 2 : ℕ) : ℝ))
  have hg_pos : ∀ j ∈ Finset.Icc 1 n, 0 < g j := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    apply Real.sin_pos_of_pos_of_lt_pi
    · have hj1 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 2 : ℕ) : ℝ))]
      have h2j : (2 * j : ℝ) < (N + 2 : ℝ) := by exact_mod_cast (by omega : 2 * j < N + 2)
      have hN2 : ((N + 2 : ℕ) : ℝ) = (N : ℝ) + 2 := by push_cast; ring
      rw [hN2]
      nlinarith [Real.pi_pos]
  have hg_0 : g 0 = 0 := by simp [g]
  have hg_rec : ∀ j : ℕ, 1 ≤ j → g (j - 1) + g (j + 1) = 2 * c * g j := by
    intro j hj
    let θ : ℝ := 2 * Real.pi / ((N + 2 : ℕ) : ℝ)
    have hθ : c = Real.cos θ := by simp only [c, θ]; push_cast; rfl
    have h1 : 2 * Real.pi * ((j - 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) = (j : ℝ) * θ - θ := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hj, Nat.cast_one]
      rw [hcast]; dsimp only [θ]; ring
    have h2 : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) = (j : ℝ) * θ + θ := by
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast]; dsimp only [θ]; ring
    have h3 : 2 * Real.pi * (j : ℝ) / ((N + 2 : ℕ) : ℝ) = (j : ℝ) * θ := by
      dsimp only [θ]; ring
    simp only [g, h1, h2, h3, hθ, Real.sin_sub, Real.sin_add]
    ring
  have hg_top : g (n + 1) = -ν * g n := by
    by_cases heven : 2 * n = N
    · have hnu0 : ν = 0 := by
        have : 2 * n - N = 0 := by omega
        simp [ν, this]
      rw [hnu0, neg_zero, zero_mul]
      have harg : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) = Real.pi := by
        have hN_eq : ((N + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N + 2 = 2 * (n + 1))
        rw [hN_eq]
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      simp only [g, harg, Real.sin_pi]
    · have hodd : 2 * n = N + 1 := by omega
      have hnu1 : ν = 1 := by
        have : 2 * n - N = 1 := by omega
        simp [ν, this]
      rw [hnu1]
      have harg : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) =
          2 * Real.pi - 2 * Real.pi * (n : ℝ) / ((N + 2 : ℕ) : ℝ) := by
        have hN_eq : ((N + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + (n : ℝ) := by
          exact_mod_cast (by omega : N + 2 = (n + 1) + n)
        have hne : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
        linarith
      simp only [g, harg, Real.sin_two_pi_sub]
      ring
  let Sminus : ℝ := ∑ j ∈ Finset.Icc 1 (n - 1),
      g j * g (j + 1) * (f j / g j - f (j + 1) / g (j + 1)) ^ 2
  have hSminus_nn : 0 ≤ Sminus := by
    refine Finset.sum_nonneg fun j hj => ?_
    simp only [Finset.mem_Icc] at hj
    have hgj := hg_pos j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
    have hgj1 := hg_pos (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    positivity
  have hSminus_eq : Sminus =
      2 * c * (∑ j ∈ Finset.Icc 1 n, f j ^ 2) + ν * f n ^ 2 -
        2 * (∑ j ∈ Finset.Icc 1 (n - 1), f j * f (j + 1)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 (n - 1),
        g j * g (j + 1) * (f j / g j - f (j + 1) / g (j + 1)) ^ 2 =
        (g (j + 1) / g j) * f j ^ 2 + (g j / g (j + 1)) * f (j + 1) ^ 2 -
          2 * (f j * f (j + 1)) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hgj : g j ≠ 0 := ne_of_gt (hg_pos j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩))
      have hgj1 : g (j + 1) ≠ 0 := ne_of_gt (hg_pos (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      field_simp [hgj, hgj1]
      ring
    dsimp only [Sminus]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hshift : ∑ j ∈ Finset.Icc 1 (n - 1), (g j / g (j + 1)) * f (j + 1) ^ 2 =
        ∑ j ∈ Finset.Icc 2 n, (g (j - 1) / g j) * f j ^ 2 := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro j1 _ j2 _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; simp
    rw [hshift]
    have hU1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hU2 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum_comb :
        (∑ j ∈ Finset.Icc 1 (n - 1), (g (j + 1) / g j) * f j ^ 2) +
          (∑ j ∈ Finset.Icc 2 n, (g (j - 1) / g j) * f j ^ 2) =
        2 * c * (∑ j ∈ Finset.Icc 1 n, f j ^ 2) + ν * f n ^ 2 := by
      have hExt1 : ∑ j ∈ Finset.Icc 1 (n - 1), (g (j + 1) / g j) * f j ^ 2 =
          (∑ j ∈ Finset.Icc 1 n, (g (j + 1) / g j) * f j ^ 2) + ν * f n ^ 2 := by
        rw [hU1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hgn : g n ≠ 0 := ne_of_gt (hg_pos n (Finset.mem_Icc.mpr ⟨by omega, le_refl n⟩))
        rw [hg_top]
        field_simp [hgn]
        ring
      have hExt2 : ∑ j ∈ Finset.Icc 2 n, (g (j - 1) / g j) * f j ^ 2 =
          ∑ j ∈ Finset.Icc 1 n, (g (j - 1) / g j) * f j ^ 2 := by
        rw [hU2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        simp [hg_0]
      rw [hExt1, hExt2]
      have hadd : (∑ j ∈ Finset.Icc 1 n, (g (j + 1) / g j) * f j ^ 2) +
          (∑ j ∈ Finset.Icc 1 n, (g (j - 1) / g j) * f j ^ 2) =
          2 * c * (∑ j ∈ Finset.Icc 1 n, f j ^ 2) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hgj : g j ≠ 0 := ne_of_gt (hg_pos j hj)
        have hrec := hg_rec j (Finset.mem_Icc.mp hj).1
        field_simp [hgj]
        linear_combination f j ^ 2 * hrec
      linarith
    linarith
  -- Step 4: Combine QM + ((1+x)/2)*Splus + ((1-x)/2)*Sminus = (k+ax)*(v⬝v) - v⬝(Tv).
  have hv_sq : v ⬝ᵥ v = f 0 ^ 2 + ∑ j ∈ Finset.Icc 1 n, f j ^ 2 := by
    simp only [dotProduct]
    have hrew : ∑ i : Fin ((N + 1) / 2 + 1), v i * v i =
        ∑ i : Fin ((N + 1) / 2 + 1), f i.val * f i.val :=
      Finset.sum_congr rfl fun i _ => by dsimp only [f]; rw [vecPad_val]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun j => f j * f j), Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range n, f (i + 1) * f (i + 1) =
        ∑ j ∈ Finset.Icc 1 n, f j ^ 2 := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro i1 _ i2 _ h; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; ring
    rw [hshift]; ring
  have hT_qf := matT_quadForm_eq hN x d v
  have hcomb_nn : 0 ≤ QM + (1 + x) / 2 * Splus + (1 - x) / 2 * Sminus := by
    have h1 : 0 ≤ (1 + x) / 2 * Splus := mul_nonneg (by linarith) hSplus_nn
    have h2 : 0 ≤ (1 - x) / 2 * Sminus := mul_nonneg (by linarith) hSminus_nn
    linarith
  have hcomb_eq : QM + (1 + x) / 2 * Splus + (1 - x) / 2 * Sminus =
      (k + a * x) * (v ⬝ᵥ v) - v ⬝ᵥ (matT N x d *ᵥ v) := by
    rw [hv_sq, hT_qf, hSplus_eq, hSminus_eq]
    dsimp only [QM, a, k, n, ν, f]
    ring
  change v ⬝ᵥ (matT N x d *ᵥ v) ≤ (k + a * x) * (v ⬝ᵥ v)
  linarith

/-- Gushchin Lemma 4: every eigenvalue of `T` lies in `[a*x - k, a*x + k] ⊆ [-2, 2]`. -/
lemma matT_eigenvalues_mem_Icc {N : ℕ} (hN : 4 ≤ N) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1)
    (hcv : contourVal (1 - Real.cos (2 * Real.pi / (N + 2))) z =
      1 + Real.cos (2 * Real.pi / (N + 2))) :
    let c := Real.cos (2 * Real.pi / (N + 2))
    let a := 1 - c
    let k := 1 + c
    let hT := matT_isHermitian N z.re (1 - ‖z‖ ^ 2)
    ∀ i : Fin ((N + 1) / 2 + 1),
      a * z.re - k ≤ hT.eigenvalues i ∧ hT.eigenvalues i ≤ a * z.re + k ∧
      hT.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2 := by
  intro c a k hT i
  have hθ_pos : 0 < 2 * Real.pi / (N + 2) := by positivity
  have hθ_le : 2 * Real.pi / (N + 2) ≤ Real.pi / 3 := by
    have hN6 : (6 : ℝ) ≤ (N + 2 : ℝ) := by exact_mod_cast (by omega : 6 ≤ N + 2)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hc_ge : 1 / 2 ≤ c := by
    dsimp only [c]
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
  have hc_lt : c < 1 := by
    dsimp only [c]
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩ hθ_pos
  have hx_abs : |z.re| ≤ 1 := by
    have := Complex.abs_re_le_norm z; linarith
  have hx1 : -1 ≤ z.re := (abs_le.mp hx_abs).1
  have hx2 : z.re ≤ 1 := (abs_le.mp hx_abs).2
  have hd_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hdet := contour_det_ineq hc_ge hc_lt hz0 hz1 hcv
  let v := (hT.eigenvectorBasis i).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 := hT.eigenvectorBasis.orthonormal.1 i
    have h2 : inner ℝ (hT.eigenvectorBasis i) (hT.eigenvectorBasis i) = 1 := by
      rw [real_inner_self_eq_norm_sq, h1, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [v] using h2
  have hev_eq : hT.eigenvalues i = v ⬝ᵥ (matT N z.re (1 - ‖z‖ ^ 2) *ᵥ v) := by
    simpa [v] using hT.eigenvalues_eq i
  have hup : hT.eigenvalues i ≤ a * z.re + k := by
    have hq := matT_upper_quadForm hN hx1 hx2 hd_pos hdet v
    rw [hv_norm, mul_one, ← hev_eq] at hq
    dsimp only [a, k, c]; linarith
  have hlo : a * z.re - k ≤ hT.eigenvalues i := by
    let u : Fin ((N + 1) / 2 + 1) → ℝ := fun j => (-1 : ℝ) ^ j.val * v j
    have hu_norm : u ⬝ᵥ u = 1 := by
      have : u ⬝ᵥ u = v ⬝ᵥ v := by
        simp only [dotProduct, u]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsq : ((-1 : ℝ) ^ j.val) * ((-1 : ℝ) ^ j.val) = 1 := by
          rw [← mul_pow]; norm_num
        calc
          (-1 : ℝ) ^ j.val * v j * ((-1 : ℝ) ^ j.val * v j)
            = ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) * (v j * v j) := by ring
          _ = v j * v j := by rw [hsq, one_mul]
      rw [this, hv_norm]
    have hdet_neg : 1 - ‖z‖ ^ 2 ≤
        (1 + Real.cos (2 * Real.pi / (N + 2))) * (1 - (-z.re) ^ 2) / 2 := by
      simpa using hdet
    have hq_neg := matT_upper_quadForm hN (x := -z.re) (by linarith) (by linarith) hd_pos hdet_neg u
    have hu_qf : u ⬝ᵥ (matT N (-z.re) (1 - ‖z‖ ^ 2) *ᵥ u) =
        -(v ⬝ᵥ (matT N z.re (1 - ‖z‖ ^ 2) *ᵥ v)) := by
      rw [matT_quadForm_eq hN, matT_quadForm_eq hN]
      have hfu : ∀ j, vecPad N u j = (-1 : ℝ) ^ j * vecPad N v j := by
        intro j
        unfold vecPad
        split_ifs with h
        · rfl
        · ring
      have hsq1 : ∀ j : ℕ, ((-1 : ℝ) ^ j) ^ 2 = 1 := fun j => by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hneg1 : ∀ j : ℕ, (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := fun j => by
        rw [pow_succ]; nlinarith [hsq1 j]
      rw [hfu 0, hfu 1, hfu ((N + 1) / 2)]
      have hsum : ∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1), vecPad N u j * vecPad N u (j + 1) =
          -∑ j ∈ Finset.Icc 1 ((N + 1) / 2 - 1), vecPad N v j * vecPad N v (j + 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hfu j, hfu (j + 1)]
        have := hneg1 j
        calc
          (-1 : ℝ) ^ j * vecPad N v j * ((-1 : ℝ) ^ (j + 1) * vecPad N v (j + 1))
            = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1)) * (vecPad N v j * vecPad N v (j + 1)) := by ring
          _ = -(vecPad N v j * vecPad N v (j + 1)) := by rw [this]; ring
      rw [hsum]
      have hsn := hsq1 ((N + 1) / 2)
      have hs0 : (-1 : ℝ) ^ 0 = 1 := by norm_num
      have hs1 : (-1 : ℝ) ^ 1 = -1 := by norm_num
      simp_rw [mul_pow]
      rw [hs0, hs1, hsn]
      ring
    rw [hu_qf, hu_norm, mul_one, ← hev_eq] at hq_neg
    dsimp only [a, k, c]; linarith
  have hmem : hT.eigenvalues i ∈ Set.Icc (-2 : ℝ) 2 := by
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hak : a + k = 2 := by dsimp only [a, k]; ring
    constructor <;> nlinarith
  exact ⟨hlo, hup, hmem⟩

/-! ### Part 5: Half-Plane Estimate and Covering Principle (`N ≥ 4`) -/

lemma halfplane_re_bound {A : ℂ} {b k : ℝ} (hA : ‖A‖ = k) (hb : |b| ≤ k) (hAb : A - (b : ℂ) ≠ 0) :
    1 ≤ 2 * (A / (A - (b : ℂ))).re := by
  have hnorm_pos : 0 < ‖A - (b : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAb)
  have hre : 2 * (A / (A - (b : ℂ))).re =
      1 + (‖A‖ ^ 2 - b ^ 2) / ‖A - (b : ℂ)‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    have h1 : ‖A - (b : ℂ)‖ ^ 2 = (A.re - b) ^ 2 + A.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have h2 : ‖A‖ ^ 2 = A.re ^ 2 + A.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    field_simp [ne_of_gt hnorm_pos]
    linarith [h1, h2]
  rw [hre, hA]
  have hnum : 0 ≤ k ^ 2 - b ^ 2 := by
    have hk : 0 ≤ k := hA ▸ norm_nonneg A
    nlinarith [abs_le.mp hb]
  have hdiv : 0 ≤ (k ^ 2 - b ^ 2) / ‖A - (b : ℂ)‖ ^ 2 := div_nonneg hnum (le_of_lt hnorm_pos)
  linarith

/-- Gushchin Proposition 1: for `N ≥ 4` and `p ∈ S(N)`, `ball 0 (koebeConst (N + 2)) ⊆ p(D)`. -/
theorem koebe_lower_ge_four {N : ℕ} (hN : 4 ≤ N) (a : ℕ → ℝ)
    (hS : OMA.S_arxiv_2206_01697.InS N a) :
    Metric.ball (0 : ℂ) (koebeConst (N + 2)) ⊆
      OMA.S_arxiv_2206_01697.poly N a '' Metric.ball (0 : ℂ) 1 := by
  let c : ℝ := Real.cos (2 * Real.pi / (N + 2))
  let ac : ℝ := 1 - c
  let k : ℝ := 1 + c
  have hθ_pos : 0 < 2 * Real.pi / (N + 2) := by positivity
  have hθ_le : 2 * Real.pi / (N + 2) ≤ Real.pi / 3 := by
    have hN6 : (6 : ℝ) ≤ (N + 2 : ℝ) := by exact_mod_cast (by omega : 6 ≤ N + 2)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hc_ge : 1 / 2 ≤ c := by
    dsimp only [c]
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_le
  have hc_lt : c < 1 := by
    dsimp only [c]
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt hθ_pos, by linarith [Real.pi_pos]⟩ hθ_pos
  have hc0 : 0 ≤ c := by linarith
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  have hconst_eq : koebeConst (N + 2) = 1 / (2 * k) := by
    have h := koebeConst_eq_inv_two_one_add_cos (m := N + 2) (by omega)
    simpa [c, k, Nat.cast_add, Nat.cast_ofNat] using h
  -- Main estimate on `Γ \ {±1}`: `1 / (2 * k) ≤ ‖poly N a z‖`.
  have hGamma_strict : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → contourVal ac z = k →
      1 / (2 * k) ≤ ‖OMA.S_arxiv_2206_01697.poly N a z‖ := by
    intro z hz0 hz1 hcv
    let q := ‖z‖ ^ 2
    let d := 1 - q
    let ξ := z + z⁻¹
    have hq_pos : 0 < q := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hd_pos : 0 < d := by dsimp only [d, q]; nlinarith [norm_nonneg z]
    have hzim : z.im ≠ 0 := contour_im_ne_zero hc0 hc_lt hz0 hz1 hcv
    have hξ_im : ξ.im ≠ 0 := by
      have him : ξ.im = z.im * (1 - 1 / q) := by
        simp only [ξ, Complex.add_im, Complex.inv_im, Complex.normSq_eq_norm_sq, q]
        ring
      rw [him]
      have h1q : 1 - 1 / q ≠ 0 := by
        intro h
        have : 1 / q = 1 := by linarith
        have hq1 : q = 1 := by
          have := (div_eq_iff (ne_of_gt hq_pos)).mp this; linarith
        dsimp only [d] at hd_pos; linarith
      exact mul_ne_zero hzim h1q
    have hξ_ne_real : ∀ v : ℝ, ξ - (v : ℂ) ≠ 0 := by
      intro v h
      have := congrArg Complex.im h
      simp at this
      exact hξ_im this
    let HC : Polynomial ℂ := (trPoly N a).map (algebraMap ℝ ℂ)
    have hHC_deg : HC.natDegree ≤ N - 1 :=
      le_trans Polynomial.natDegree_map_le (trPoly_natDegree_le (by omega) a)
    have hid := linL_two_identities N a hz0
    let F1 := (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * HC
    let F2 := (Polynomial.C ξ - Polynomial.X) * (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X) * HC
    have hF1_deg : F1.natDegree ≤ N + 1 := by
      have hlin : (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_) <;> simp
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    have hF2_deg : F2.natDegree ≤ N + 1 := by
      have hlin1 : (Polynomial.C ξ - Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_) <;> simp
      have hlin2 : (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_) <;> simp
      have hq2 : ((Polynomial.C ξ - Polynomial.X) *
          (Polynomial.C (starRingEnd ℂ ξ) - Polynomial.X)).natDegree ≤ 2 :=
        le_trans Polynomial.natDegree_mul_le (by omega)
      exact le_trans Polynomial.natDegree_mul_le (by omega)
    let hT := matT_isHermitian N z.re d
    have hspec1 := linL_eq_spectral_sum (x := z.re) hN hd_pos hF1_deg
    have hspec2 := linL_eq_spectral_sum (x := z.re) hN hd_pos hF2_deg
    dsimp only at hspec1 hspec2
    change linL z.re q F1 = ((d / q : ℝ) : ℂ) * OMA.S_arxiv_2206_01697.poly N a z ∧
      linL z.re q F2 = ((d / q : ℝ) : ℂ) at hid
    rw [hid.1] at hspec1
    rw [hid.2] at hspec2
    have hev_mem := matT_eigenvalues_mem_Icc hN hz0 hz1 hcv
    dsimp only at hev_mem
    have hH_eval : ∀ v : ℝ, HC.eval (v : ℂ) = (((trPoly N a).eval v : ℝ) : ℂ) := by
      intro v
      dsimp only [HC]
      induction (trPoly N a) using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | monomial k r => simp
    let α : Fin ((N + 1) / 2 + 1) → ℝ := fun i =>
      (q / d) * ((hT.eigenvectorBasis i).ofLp 0) ^ 2 *
        ‖ξ - (hT.eigenvalues i : ℂ)‖ ^ 2 * (trPoly N a).eval (hT.eigenvalues i)
    have hα_nn : ∀ i, 0 ≤ α i := by
      intro i
      have hH_nn : 0 ≤ (trPoly N a).eval (hT.eigenvalues i) :=
        trPoly_nonneg_of_inS hS _ (hev_mem i).2.2
      dsimp only [α]
      positivity
    have hα_sum : ∑ i, α i = 1 := by
      have hsum_C : ((∑ i, α i : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        have hterm : ∀ i, (α i : ℂ) = ((q / d : ℝ) : ℂ) *
            ((((hT.eigenvectorBasis i).ofLp 0) ^ 2 : ℝ) : ℂ) *
            F2.eval (hT.eigenvalues i : ℂ) := by
          intro i
          simp only [α, F2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
            Polynomial.eval_X, hH_eval]
          have hnsq : ((‖ξ - (hT.eigenvalues i : ℂ)‖ ^ 2 : ℝ) : ℂ) =
              (ξ - (hT.eigenvalues i : ℂ)) * (starRingEnd ℂ ξ - (hT.eigenvalues i : ℂ)) := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            simp
          simp only [Complex.ofReal_mul, hnsq]
          ring
        simp_rw [hterm, mul_assoc, ← Finset.mul_sum, ← hspec2]
        rw [← Complex.ofReal_mul]
        have hqd : (q / d) * (d / q) = 1 := by field_simp [ne_of_gt hq_pos, ne_of_gt hd_pos]
        simp [hqd]
      exact Complex.ofReal_injective (by simpa using hsum_C)
    have hp_rep : OMA.S_arxiv_2206_01697.poly N a z =
        ∑ i, (α i : ℂ) / (ξ - (hT.eigenvalues i : ℂ)) := by
      have hdq_ne : ((d / q : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (div_pos hd_pos hq_pos))
      apply mul_left_cancel₀ hdq_ne
      rw [hspec1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [α, F1, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, hH_eval]
      have hne := hξ_ne_real (hT.eigenvalues i)
      have hnsq : ((‖ξ - (hT.eigenvalues i : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          (ξ - (hT.eigenvalues i : ℂ)) * (starRingEnd ℂ ξ - (hT.eigenvalues i : ℂ)) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp
      have hqd_C : ((d / q : ℝ) : ℂ) * ((q / d : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have : (d / q) * (q / d) = 1 := by field_simp [ne_of_gt hq_pos, ne_of_gt hd_pos]
        simp [this]
      simp only [Complex.ofReal_mul, hnsq]
      field_simp [hne]
      linear_combination -((((hT.eigenvectorBasis i).ofLp 0) ^ 2 : ℝ) : ℂ) *
        ((((trPoly N a).eval (hT.eigenvalues i) : ℝ) : ℂ)) *
        (starRingEnd ℂ ξ - (hT.eigenvalues i : ℂ)) * hqd_C
    let A : ℂ := ξ - (ac : ℂ) * (z.re : ℂ)
    have hA_norm : ‖A‖ = k := hcv
    have hre_ge : 1 ≤ 2 * (A * OMA.S_arxiv_2206_01697.poly N a z).re := by
      rw [hp_rep, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      have hterm : ∀ i, α i ≤ 2 * (A * ((α i : ℂ) / (ξ - (hT.eigenvalues i : ℂ)))).re := by
        intro i
        have hrew : A * ((α i : ℂ) / (ξ - (hT.eigenvalues i : ℂ))) =
            (α i : ℂ) * (A / (A - ((hT.eigenvalues i - ac * z.re : ℝ) : ℂ))) := by
          have hsub : A - ((hT.eigenvalues i - ac * z.re : ℝ) : ℂ) =
              ξ - (hT.eigenvalues i : ℂ) := by
            simp only [A, Complex.ofReal_sub, Complex.ofReal_mul]; ring
          rw [hsub]; ring
        rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hb : |hT.eigenvalues i - ac * z.re| ≤ k := by
          rw [abs_le]
          exact ⟨by linarith [(hev_mem i).1], by linarith [(hev_mem i).2.1]⟩
        have hAb : A - ((hT.eigenvalues i - ac * z.re : ℝ) : ℂ) ≠ 0 := by
          have hsub : A - ((hT.eigenvalues i - ac * z.re : ℝ) : ℂ) =
              ξ - (hT.eigenvalues i : ℂ) := by
            simp only [A, Complex.ofReal_sub, Complex.ofReal_mul]; ring
          rw [hsub]; exact hξ_ne_real (hT.eigenvalues i)
        have hhp := halfplane_re_bound hA_norm hb hAb
        nlinarith [hα_nn i]
      calc
        1 = ∑ i, α i := hα_sum.symm
        _ ≤ ∑ i, 2 * (A * ((α i : ℂ) / (ξ - (hT.eigenvalues i : ℂ)))).re :=
            Finset.sum_le_sum fun i _ => hterm i
    have hre_le : (A * OMA.S_arxiv_2206_01697.poly N a z).re ≤
        k * ‖OMA.S_arxiv_2206_01697.poly N a z‖ := by
      calc
        (A * OMA.S_arxiv_2206_01697.poly N a z).re
          ≤ ‖A * OMA.S_arxiv_2206_01697.poly N a z‖ := Complex.re_le_norm _
        _ = ‖A‖ * ‖OMA.S_arxiv_2206_01697.poly N a z‖ := norm_mul _ _
        _ = k * ‖OMA.S_arxiv_2206_01697.poly N a z‖ := by rw [hA_norm]
    rw [div_le_iff₀ (by positivity : 0 < 2 * k)]
    nlinarith
  obtain ⟨seq, hseq_prop, hseq_lim⟩ := exists_seq_contour_tendsto_one hc0 hc_lt
  have hnorm_one : 1 / (2 * k) ≤ ‖OMA.S_arxiv_2206_01697.poly N a 1‖ := by
    have hlim : Filter.Tendsto (fun n => ‖OMA.S_arxiv_2206_01697.poly N a (seq n)‖)
        Filter.atTop (𝓝 ‖OMA.S_arxiv_2206_01697.poly N a 1‖) :=
      (continuous_norm.comp (poly_continuous N a)).continuousAt.tendsto.comp hseq_lim
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
      hGamma_strict (seq n) (hseq_prop n).1 (hseq_prop n).2.1 (hseq_prop n).2.2)
  have hnorm_neg_one : 1 / (2 * k) ≤ ‖OMA.S_arxiv_2206_01697.poly N a (-1)‖ := by
    have hlim : Filter.Tendsto (fun n => ‖OMA.S_arxiv_2206_01697.poly N a (-seq n)‖)
        Filter.atTop (𝓝 ‖OMA.S_arxiv_2206_01697.poly N a (-1)‖) :=
      (continuous_norm.comp (poly_continuous N a)).continuousAt.tendsto.comp hseq_lim.neg
    refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
    refine hGamma_strict (-seq n) (neg_ne_zero.mpr (hseq_prop n).1) ?_ ?_
    · rw [norm_neg]; exact (hseq_prop n).2.1
    · rw [contourVal_neg]; exact (hseq_prop n).2.2
  rw [hconst_eq]
  refine ball_subset_image_of_norm_ge_on_frontier (K := contourRegion ac k)
    contourRegion_isCompact (zero_mem_interior_contourRegion hc0 hc_lt)
    interior_contourRegion_subset_ball ?_
  intro z hz
  obtain ⟨hz0, hz_le1, hz_cv⟩ := frontier_contourRegion_subset hc0 hc_lt z hz
  rcases lt_or_eq_of_le hz_le1 with hz_lt1 | hz_eq1
  · exact hGamma_strict z hz0 hz_lt1 hz_cv
  · have hcv1 := contourVal_of_norm_eq_one (c := c) (le_of_lt hk_pos) hz_eq1
    have habs : |z.re| = 1 := by nlinarith [hz_cv, hcv1, hk_pos]
    have him0 : z.im = 0 := by
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [hz_eq1, one_pow, Complex.normSq_apply] at this; nlinarith
      have hre2 : z.re ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
      nlinarith
    rcases eq_or_eq_neg_of_abs_eq habs with hre1 | hre_neg1
    · have hz_one : z = 1 := Complex.ext hre1 him0
      rwa [hz_one]
    · have hz_neg_one : z = -1 := Complex.ext hre_neg1 (by simpa using him0)
      rwa [hz_neg_one]

/-- Combined lower bound for all `N ≥ 2`: `koebeConst (N + 2) ≤ koebeRadius N`. -/
theorem koebeRadius_ge (N : ℕ) (hN : 2 ≤ N) :
    koebeConst (N + 2) ≤ OMA.S_arxiv_2206_01697.koebeRadius N := by
  refine le_koebeRadius_of_forall (le_of_lt (koebeConst_pos (by omega))) ?_
  intro a hS
  by_cases h2 : N = 2
  · subst h2; exact koebe_lower_two a hS
  · by_cases h3 : N = 3
    · subst h3; exact koebe_lower_three a hS
    · exact koebe_lower_ge_four (by omega) a hS
end

section
open Complex Polynomial
open scoped BigOperators Topology

/-! ### Small Trigonometric & Derivative Helpers -/

lemma exp_ofReal_mul_I_add_inv (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      2 * (Real.cos θ : ℂ) := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

lemma exp_ofReal_mul_I_sub_inv (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) - (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      2 * Complex.I * (Real.sin θ : ℂ) := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_sin]
  ring

lemma one_sub_cos_two_mul (θ : ℝ) : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
  have h1 := Real.cos_two_mul' θ
  have h2 := Real.sin_sq_add_cos_sq θ
  linarith

lemma sin_nat_mul_two_pi (k : ℕ) : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
  rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi]

lemma hasDerivAt_sin_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sin (k * s)) (Real.cos (k * t) * k) t := by
  have h1 : HasDerivAt (fun s : ℝ => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  exact HasDerivAt.comp t (Real.hasDerivAt_sin (k * t)) h1

lemma hasDerivAt_cos_mul (k t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (k * s)) (-Real.sin (k * t) * k) t := by
  have h1 : HasDerivAt (fun s : ℝ => k * s) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  exact HasDerivAt.comp t (Real.hasDerivAt_cos (k * t)) h1

/-! ### Part 1: Upper Bound for `N = 2` -/

theorem koebe_upper_two : OMA.S_arxiv_2206_01697.koebeRadius 2 ≤ koebeConst 4 := by
  let a : ℕ → ℝ := fun _ => 1 / 2
  have hpoly : ∀ z : ℂ, OMA.S_arxiv_2206_01697.poly 2 a z = z + (1 / 2 : ℂ) * z ^ 2 := by
    intro z
    simp [OMA.S_arxiv_2206_01697.poly, a]
  have hS : OMA.S_arxiv_2206_01697.InS 2 a := by
    intro z hz w hw hzw
    rw [hpoly, hpoly] at hzw
    have hfac : (z - w) * (1 + (1 / 2 : ℂ) * (z + w)) = 0 := by linear_combination hzw
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact sub_eq_zero.mp h0
    · exfalso
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hlt : ‖(1 / 2 : ℂ) * (z + w)‖ < 1 := by
        calc
          ‖(1 / 2 : ℂ) * (z + w)‖ = (1 / 2 : ℝ) * ‖z + w‖ := by
            rw [norm_mul]; norm_num
          _ ≤ (1 / 2 : ℝ) * (‖z‖ + ‖w‖) := by
            gcongr; exact norm_add_le z w
          _ < 1 := by linarith
      have heq : (1 / 2 : ℂ) * (z + w) = -1 := by linear_combination h1
      rw [heq, norm_neg, norm_one] at hlt
      exact lt_irrefl 1 hlt
  have hle := koebeRadius_le_of_inS hS (ζ := (-1 : ℂ)) (by simp)
  rw [hpoly] at hle
  rw [koebeConst_four]
  have hval : (-1 : ℂ) + (1 / 2 : ℂ) * (-1 : ℂ) ^ 2 = -(1 / 2 : ℂ) := by ring
  rw [hval, norm_neg] at hle
  simpa using hle

/-! ### Part 2: Extremal Polynomial `P_N` (`N ≥ 3`) and Exact Rational Identity -/

/-- Coefficients of the extremal univalent polynomial `P_N` for `N ≥ 3` (`m = N + 2`, `h = π/m`). -/
noncomputable def extremalCoeffs (N : ℕ) (j : ℕ) : ℝ :=
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let h : ℝ := Real.pi / m
  ((m - (j : ℝ)) / m) * (Real.sin (2 * (j : ℝ) * h) / Real.sin (2 * h)) +
    (1 / m) * (Real.sin ((j : ℝ) * h) / Real.sin h) ^ 2

lemma extremalCoeffs_zero (N : ℕ) : extremalCoeffs N 0 = 0 := by
  simp [extremalCoeffs]

lemma extremalCoeffs_one {N : ℕ} (hN : 3 ≤ N) : extremalCoeffs N 1 = 1 := by
  unfold extremalCoeffs
  dsimp only
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let h : ℝ := Real.pi / m
  have hm_pos : 0 < m := by positivity
  have hm5 : (5 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 5 ≤ N + 2)
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h2h_lt : 2 * h < Real.pi := by
    rw [show 2 * h = 2 * Real.pi / m by dsimp only [h]; ring, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hsin_h : Real.sin h ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith))
  have hsin_2h : Real.sin (2 * h) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) h2h_lt)
  change ((m - (1 : ℕ)) / m) * (Real.sin (2 * (1 : ℕ) * h) / Real.sin (2 * h)) +
      (1 / m) * (Real.sin ((1 : ℕ) * h) / Real.sin h) ^ 2 = 1
  rw [Nat.cast_one, mul_one, one_mul, div_self hsin_2h, div_self hsin_h, one_pow]
  field_simp [ne_of_gt hm_pos]
  ring

lemma extremalCoeffs_succ_N {N : ℕ} (hN : 3 ≤ N) : extremalCoeffs N (N + 1) = 0 := by
  unfold extremalCoeffs
  dsimp only
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let h : ℝ := Real.pi / m
  have hm_pos : 0 < m := by positivity
  have hm5 : (5 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 5 ≤ N + 2)
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h2h_lt : 2 * h < Real.pi := by
    rw [show 2 * h = 2 * Real.pi / m by dsimp only [h]; ring, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hsin_h : Real.sin h ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith))
  have hsin_2h : Real.sin (2 * h) ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) h2h_lt)
  have hcast : ((N + 1 : ℕ) : ℝ) = m - 1 := by dsimp only [m]; push_cast; ring
  have harg1 : ((N + 1 : ℕ) : ℝ) * h = Real.pi - h := by
    rw [hcast]; dsimp only [h]; field_simp [ne_of_gt hm_pos]
  have harg2 : 2 * ((N + 1 : ℕ) : ℝ) * h = 2 * Real.pi - 2 * h := by
    rw [hcast]; dsimp only [h]; field_simp [ne_of_gt hm_pos]
  change ((m - ((N + 1 : ℕ) : ℝ)) / m) * (Real.sin (2 * ((N + 1 : ℕ) : ℝ) * h) / Real.sin (2 * h)) +
      (1 / m) * (Real.sin (((N + 1 : ℕ) : ℝ) * h) / Real.sin h) ^ 2 = 0
  rw [harg1, harg2, Real.sin_pi_sub, Real.sin_two_pi_sub, hcast]
  have hdiv2 : -Real.sin (2 * h) / Real.sin (2 * h) = -1 := by
    rw [neg_div, div_self hsin_2h]
  rw [hdiv2, div_self hsin_h]
  field_simp [ne_of_gt hm_pos]
  ring

/-- Positivity of `extremalCoeffs N j` for `1 ≤ j ≤ N` (`N ≥ 3`). -/
lemma extremalCoeffs_pos {N : ℕ} (hN : 3 ≤ N) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    0 < extremalCoeffs N j := by
  unfold extremalCoeffs
  dsimp only
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let h : ℝ := Real.pi / m
  have hm_pos : 0 < m := by positivity
  have hm5 : (5 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 5 ≤ N + 2)
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have hh_lt_pi2 : h < Real.pi / 2 := by
    dsimp only [h]; rw [div_lt_div_iff₀ hm_pos (by norm_num)]; nlinarith [Real.pi_pos]
  have h2h_lt : 2 * h < Real.pi := by linarith
  have hsin_h : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith)
  have hcos_h : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh_lt_pi2⟩
  have hsin_jh : 0 < Real.sin ((j : ℝ) * h) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    · have hjm : (j : ℝ) < m := by dsimp only [m]; exact_mod_cast (by omega : j < N + 2)
      dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
  change 0 < ((m - (j : ℝ)) / m) * (Real.sin (2 * (j : ℝ) * h) / Real.sin (2 * h)) +
      (1 / m) * (Real.sin ((j : ℝ) * h) / Real.sin h) ^ 2
  have hcomb : ((m - (j : ℝ)) / m) * (Real.sin (2 * (j : ℝ) * h) / Real.sin (2 * h)) +
      (1 / m) * (Real.sin ((j : ℝ) * h) / Real.sin h) ^ 2 =
      Real.sin ((j : ℝ) * h) *
        ((m - (j : ℝ)) * Real.cos ((j : ℝ) * h) * Real.sin h +
          Real.sin ((j : ℝ) * h) * Real.cos h) /
      (m * Real.sin h ^ 2 * Real.cos h) := by
    have hs2h : Real.sin (2 * h) = 2 * Real.sin h * Real.cos h := Real.sin_two_mul h
    have hs2jh : Real.sin (2 * (j : ℝ) * h) =
        2 * Real.sin ((j : ℝ) * h) * Real.cos ((j : ℝ) * h) := by
      rw [show 2 * (j : ℝ) * h = 2 * ((j : ℝ) * h) by ring, Real.sin_two_mul]
    rw [hs2h, hs2jh]
    field_simp [ne_of_gt hm_pos, ne_of_gt hsin_h, ne_of_gt hcos_h]
  rw [hcomb]
  refine div_pos (mul_pos hsin_jh ?_) (by positivity)
  let k : ℕ := N + 2 - j
  have hk2 : 2 ≤ k := by dsimp only [k]; omega
  have hkm : (k : ℝ) = m - (j : ℝ) := by
    dsimp only [k, m]
    have hle : j ≤ N + 2 := by omega
    rw [Nat.cast_sub hle]
  have harg : (j : ℝ) * h = Real.pi - (k : ℝ) * h := by
    have : (j : ℝ) = m - (k : ℝ) := by linarith
    rw [this]; dsimp only [h]; field_simp [ne_of_gt hm_pos]
  rw [harg, Real.sin_pi_sub, Real.cos_pi_sub, ← hkm]
  let f : ℝ → ℝ := fun t => Real.sin ((k : ℝ) * t) * Real.cos t -
    (k : ℝ) * Real.cos ((k : ℝ) * t) * Real.sin t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (((k : ℝ) ^ 2 - 1) * Real.sin ((k : ℝ) * t) * Real.sin t) t := by
    intro t
    have hA := (hasDerivAt_sin_mul (k : ℝ) t).fun_mul (Real.hasDerivAt_cos t)
    have hB := ((hasDerivAt_cos_mul (k : ℝ) t).const_mul (k : ℝ)).fun_mul (Real.hasDerivAt_sin t)
    exact (hA.fun_sub hB).congr_deriv (by ring)
  have hf_mono : StrictMonoOn f (Set.Icc 0 h) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 h) ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t).deriv]
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hkt_pos : 0 < (k : ℝ) * t := mul_pos (by linarith) ht.1
      have hkt_lt : (k : ℝ) * t < Real.pi := by
        have hkm_lt : (k : ℝ) < m := by dsimp only [k, m]; exact_mod_cast (by omega : N + 2 - j < N + 2)
        have h1 : (k : ℝ) * t < (k : ℝ) * h := mul_lt_mul_of_pos_left ht.2 (by linarith)
        have h2 : (k : ℝ) * h < Real.pi := by
          dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
        linarith
      have hs1 : 0 < Real.sin ((k : ℝ) * t) := Real.sin_pos_of_pos_of_lt_pi hkt_pos hkt_lt
      have hs2 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
      have hk2_pos : 0 < (k : ℝ) ^ 2 - 1 := by nlinarith
      positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hf_pos : 0 < f h := by
    rw [← hf0]
    exact hf_mono ⟨le_refl 0, le_of_lt hh_pos⟩ ⟨le_of_lt hh_pos, le_refl h⟩ hh_pos
  have hgoal_eq : (k : ℝ) * -Real.cos ((k : ℝ) * h) * Real.sin h +
      Real.sin ((k : ℝ) * h) * Real.cos h = f h := by
    dsimp only [f]; ring
  linarith

/-- Finite geometric sum `(1 - r) * ∑_{j=0}^{m-1} r^j = 1 - r^m`. -/
lemma one_sub_mul_geom_sum (r : ℂ) (m : ℕ) :
    (1 - r) * ∑ j ∈ Finset.range m, r ^ j = 1 - r ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Finite arithmetic-geometric sum `(1 - r)^2 * ∑_{j=0}^{m-1} (m - j) * r^j = m * (1 - r) - r * (1 - r^m)`. -/
lemma one_sub_sq_mul_weighted_sum (r : ℂ) (m : ℕ) :
    (1 - r) ^ 2 * ∑ j ∈ Finset.range m, (((m : ℂ) - (j : ℂ)) * r ^ j) =
      (m : ℂ) * (1 - r) - r * (1 - r ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k, (((k + 1 : ℕ) : ℂ) - (j : ℂ)) * r ^ j =
        (∑ j ∈ Finset.range k, ((k : ℂ) - (j : ℂ)) * r ^ j) + ∑ j ∈ Finset.range k, r ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    have htop : (((k + 1 : ℕ) : ℂ) - (k : ℂ)) * r ^ k = r ^ k := by push_cast; ring
    rw [hsplit, htop, mul_add, mul_add, ih]
    have hgeom : (1 - r) ^ 2 * ∑ j ∈ Finset.range k, r ^ j = (1 - r) * (1 - r ^ k) := by
      rw [sq, mul_assoc, one_sub_mul_geom_sum]
    rw [hgeom]
    push_cast
    ring

/-- Exact rational identity for `P_N(z)` (valid for all `z : ℂ` and `N ≥ 3`). -/
theorem extremalPoly_rational_id {N : ℕ} (hN : 3 ≤ N) (z : ℂ) :
    let m : ℕ := N + 2
    let h : ℝ := Real.pi / (m : ℝ)
    let c : ℝ := Real.cos (2 * h)
    let u : ℝ := 1 - c
    (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2 * OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) z =
      z * (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) -
        ((2 * u / (m : ℝ) : ℝ) : ℂ) * z ^ 2 * (z + 1) * (1 - z ^ m) := by
  intro m h c u
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 5 ≤ m)
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h2h_lt : 2 * h < Real.pi := by
    dsimp only [h]; rw [show 2 * (Real.pi / (m : ℝ)) = 2 * Real.pi / (m : ℝ) by ring,
      div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
  have hpoly_sum : OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) z =
      ∑ j ∈ Finset.range m, (extremalCoeffs N j : ℂ) * z ^ j := by
    have hm_eq : m = (N + 1) + 1 := rfl
    rw [hm_eq, Finset.sum_range_succ, extremalCoeffs_succ_N hN, Complex.ofReal_zero, zero_mul, add_zero]
    have hsplit : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      extremalCoeffs_zero, extremalCoeffs_one hN]
    simp [OMA.S_arxiv_2206_01697.poly]
  rw [hpoly_sum]
  let ω : ℂ := Complex.exp (((2 * h : ℝ) : ℂ) * Complex.I)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_pow_m : ω ^ m = 1 := by
    simp only [ω, ← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (((2 * h : ℝ) : ℂ) * Complex.I) = (2 * Real.pi : ℂ) * Complex.I := by
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hreal : ((m : ℝ) : ℂ) = (m : ℂ) := by simp
      dsimp only [h]
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, hreal]
      field_simp [hmC]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hω_add : ω + ω⁻¹ = 2 * (c : ℂ) := exp_ofReal_mul_I_add_inv (2 * h)
  have hω_sub : ω - ω⁻¹ = 2 * Complex.I * (Real.sin (2 * h) : ℂ) :=
    exp_ofReal_mul_I_sub_inv (2 * h)
  have hsin2h_pos : 0 < Real.sin (2 * h) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2h_lt
  have hsinh_pos : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith)
  have hu_real : u = 2 * Real.sin h ^ 2 := one_sub_cos_two_mul h
  have hu_eq : (u : ℂ) = 2 * (Real.sin h : ℂ) ^ 2 := by exact_mod_cast hu_real
  have hu_pos : 0 < u := by rw [hu_real]; positivity
  have hω_sub_ne : ω - ω⁻¹ ≠ 0 := by
    rw [hω_sub]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hsin2h_pos))
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hu_pos)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoef_C : ∀ j : ℕ, (extremalCoeffs N j : ℂ) =
      (((m : ℂ) - (j : ℂ)) / ((m : ℂ) * (ω - ω⁻¹))) * (ω ^ j - (ω⁻¹) ^ j) +
      (1 / (2 * (m : ℂ) * (u : ℂ))) * (2 - ω ^ j - (ω⁻¹) ^ j) := by
    intro j
    have hωj : ω ^ j = Complex.exp ((((2 * (j : ℝ) * h : ℝ) : ℂ)) * Complex.I) := by
      simp only [ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hωj_sub : ω ^ j - (ω⁻¹) ^ j = 2 * Complex.I * (Real.sin (2 * (j : ℝ) * h) : ℂ) := by
      rw [inv_pow, hωj]; exact exp_ofReal_mul_I_sub_inv (2 * (j : ℝ) * h)
    have hωj_add : ω ^ j + (ω⁻¹) ^ j = 2 * (Real.cos (2 * (j : ℝ) * h) : ℂ) := by
      rw [inv_pow, hωj]; exact exp_ofReal_mul_I_add_inv (2 * (j : ℝ) * h)
    have hsin_ratio : ((Real.sin (2 * (j : ℝ) * h) / Real.sin (2 * h) : ℝ) : ℂ) =
        (ω ^ j - (ω⁻¹) ^ j) / (ω - ω⁻¹) := by
      rw [hωj_sub, hω_sub, Complex.ofReal_div]
      have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hs : (Real.sin (2 * h) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsin2h_pos)
      field_simp [h2i, hs]
    have hsin_sq_ratio : (((Real.sin ((j : ℝ) * h) / Real.sin h) ^ 2 : ℝ) : ℂ) =
        (2 - ω ^ j - (ω⁻¹) ^ j) / (2 * (u : ℂ)) := by
      have hnum : (2 : ℂ) - ω ^ j - (ω⁻¹) ^ j = 4 * (Real.sin ((j : ℝ) * h) : ℂ) ^ 2 := by
        have hsub : (2 : ℂ) - ω ^ j - (ω⁻¹) ^ j = 2 - (ω ^ j + (ω⁻¹) ^ j) := by ring
        rw [hsub, hωj_add]
        have hr : 2 - 2 * Real.cos (2 * (j : ℝ) * h) = 4 * Real.sin ((j : ℝ) * h) ^ 2 := by
          have := one_sub_cos_two_mul ((j : ℝ) * h)
          rw [show 2 * ((j : ℝ) * h) = 2 * (j : ℝ) * h by ring] at this
          linarith
        exact_mod_cast hr
      rw [hnum, hu_eq, Complex.ofReal_pow, Complex.ofReal_div]
      have hs : (Real.sin h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsinh_pos)
      field_simp [hs]
      ring
    have hcast_ext : (extremalCoeffs N j : ℂ) =
        ((((m : ℝ) - (j : ℝ)) / (m : ℝ) : ℝ) : ℂ) *
          ((Real.sin (2 * (j : ℝ) * h) / Real.sin (2 * h) : ℝ) : ℂ) +
        ((1 / (m : ℝ) : ℝ) : ℂ) * (((Real.sin ((j : ℝ) * h) / Real.sin h) ^ 2 : ℝ) : ℂ) := by
      unfold extremalCoeffs
      dsimp only [m, h]
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [hcast_ext, hsin_ratio, hsin_sq_ratio]
    have hm1 : ((((m : ℝ) - (j : ℝ)) / (m : ℝ) : ℝ) : ℂ) = ((m : ℂ) - (j : ℂ)) / (m : ℂ) := by
      push_cast; rfl
    have hm2 : ((1 / (m : ℝ) : ℝ) : ℂ) = 1 / (m : ℂ) := by push_cast; rfl
    rw [hm1, hm2]
    field_simp [hm_ne, hω_sub_ne, hu_ne]
  simp_rw [hcoef_C]
  let S_lin : ℂ → ℂ := fun r => ∑ j ∈ Finset.range m, (((m : ℂ) - (j : ℂ)) * r ^ j)
  let S_geo : ℂ → ℂ := fun r => ∑ j ∈ Finset.range m, r ^ j
  have hsum_split :
      ∑ j ∈ Finset.range m,
        ((((m : ℂ) - (j : ℂ)) / ((m : ℂ) * (ω - ω⁻¹))) * (ω ^ j - (ω⁻¹) ^ j) +
          (1 / (2 * (m : ℂ) * (u : ℂ))) * (2 - ω ^ j - (ω⁻¹) ^ j)) * z ^ j =
      (1 / ((m : ℂ) * (ω - ω⁻¹))) * (S_lin (ω * z) - S_lin (ω⁻¹ * z)) +
      (1 / (2 * (m : ℂ) * (u : ℂ))) * (2 * S_geo z - S_geo (ω * z) - S_geo (ω⁻¹ * z)) := by
    simp only [S_lin, S_geo, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow]
    ring
  rw [hsum_split]
  have hquad : z ^ 2 - 2 * (c : ℂ) * z + 1 = (1 - ω * z) * (1 - ω⁻¹ * z) := by
    have hinv_mul : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω_ne
    linear_combination z * hω_add - z ^ 2 * hinv_mul
  have hωz_m : (ω * z) ^ m = z ^ m := by rw [mul_pow, hω_pow_m, one_mul]
  have hωiz_m : (ω⁻¹ * z) ^ m = z ^ m := by
    rw [mul_pow, inv_pow, hω_pow_m, inv_one, one_mul]
  have hL1 : (1 - ω * z) ^ 2 * S_lin (ω * z) = (m : ℂ) * (1 - ω * z) - ω * z * (1 - z ^ m) := by
    simpa [S_lin, hωz_m] using one_sub_sq_mul_weighted_sum (ω * z) m
  have hL2 : (1 - ω⁻¹ * z) ^ 2 * S_lin (ω⁻¹ * z) =
      (m : ℂ) * (1 - ω⁻¹ * z) - ω⁻¹ * z * (1 - z ^ m) := by
    simpa [S_lin, hωiz_m] using one_sub_sq_mul_weighted_sum (ω⁻¹ * z) m
  have hG0 : (1 - z) * S_geo z = 1 - z ^ m := one_sub_mul_geom_sum z m
  have hG1 : (1 - ω * z) * S_geo (ω * z) = 1 - z ^ m := by
    simpa [S_geo, hωz_m] using one_sub_mul_geom_sum (ω * z) m
  have hG2 : (1 - ω⁻¹ * z) * S_geo (ω⁻¹ * z) = 1 - z ^ m := by
    simpa [S_geo, hωiz_m] using one_sub_mul_geom_sum (ω⁻¹ * z) m
  rw [hquad, mul_pow]
  have hLHS :
      (z - 1) * ((1 - ω * z) ^ 2 * (1 - ω⁻¹ * z) ^ 2) *
        ((1 / ((m : ℂ) * (ω - ω⁻¹))) * (S_lin (ω * z) - S_lin (ω⁻¹ * z)) +
          (1 / (2 * (m : ℂ) * (u : ℂ))) * (2 * S_geo z - S_geo (ω * z) - S_geo (ω⁻¹ * z))) =
      (1 / ((m : ℂ) * (ω - ω⁻¹))) *
        ((z - 1) * (1 - ω⁻¹ * z) ^ 2 * ((1 - ω * z) ^ 2 * S_lin (ω * z)) -
          (z - 1) * (1 - ω * z) ^ 2 * ((1 - ω⁻¹ * z) ^ 2 * S_lin (ω⁻¹ * z))) +
      (1 / (2 * (m : ℂ) * (u : ℂ))) *
        (-2 * (1 - ω * z) ^ 2 * (1 - ω⁻¹ * z) ^ 2 * ((1 - z) * S_geo z) -
          (z - 1) * (1 - ω * z) * (1 - ω⁻¹ * z) ^ 2 * ((1 - ω * z) * S_geo (ω * z)) -
          (z - 1) * (1 - ω * z) ^ 2 * (1 - ω⁻¹ * z) * ((1 - ω⁻¹ * z) * S_geo (ω⁻¹ * z))) := by
    ring
  rw [hLHS, hL1, hL2, hG0, hG1, hG2]
  have hu_ω : 2 * (u : ℂ) = 2 - (ω + ω⁻¹) := by
    rw [hω_add]; simp only [u, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have h2u_C : ((2 * u / (m : ℝ) : ℝ) : ℂ) = (2 - (ω + ω⁻¹)) / (m : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hu_ω, Complex.ofReal_natCast]
  rw [h2u_C]
  have h2u_ne : (2 : ℂ) - (ω + ω⁻¹) ≠ 0 := by rw [← hu_ω]; exact mul_ne_zero two_ne_zero hu_ne
  have hsub_u : (u : ℂ) = (2 - (ω + ω⁻¹)) / 2 := by rw [← hu_ω]; ring
  have hω2_ne : ω ^ 2 - 1 ≠ 0 := by
    intro h0
    apply hω_sub_ne
    have hmul : ω * (ω - ω⁻¹) = ω ^ 2 - 1 := by
      have : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω_ne
      linear_combination -this
    have : ω * (ω - ω⁻¹) = 0 := by rw [hmul, h0]
    exact (mul_eq_zero.mp this).resolve_left hω_ne
  have hω1_ne : ω * 2 - (ω ^ 2 + 1) ≠ 0 := by
    intro h0
    apply h2u_ne
    have hmul : ω * (2 - (ω + ω⁻¹)) = ω * 2 - (ω ^ 2 + 1) := by
      have : ω * ω⁻¹ = 1 := mul_inv_cancel₀ hω_ne
      linear_combination -this
    have : ω * (2 - (ω + ω⁻¹)) = 0 := by rw [hmul, h0]
    exact (mul_eq_zero.mp this).resolve_left hω_ne
  rw [hsub_u]
  field_simp [hm_ne, hω_sub_ne, h2u_ne, hω_ne, hω2_ne, hω1_ne]
  ring

/-- Value of `P_N` at `-1`: `P_N(-1) = -koebeConst (N + 2)`. -/
lemma extremalPoly_neg_one {N : ℕ} (hN : 3 ≤ N) :
    OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) (-1) = -(koebeConst (N + 2) : ℂ) := by
  have hid := extremalPoly_rational_id hN (-1)
  dsimp only at hid
  let c : ℝ := Real.cos (2 * (Real.pi / ((N + 2 : ℕ) : ℝ)))
  have hc_pos : 0 < 1 + c := by
    have hm5 : (5 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ N + 2)
    have hθ_pos : 0 < 2 * (Real.pi / ((N + 2 : ℕ) : ℝ)) := by positivity
    have hθ_lt : 2 * (Real.pi / ((N + 2 : ℕ) : ℝ)) < Real.pi / 2 := by
      rw [show 2 * (Real.pi / ((N + 2 : ℕ) : ℝ)) = 2 * Real.pi / ((N + 2 : ℕ) : ℝ) by ring,
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩
    linarith
  have hkc : koebeConst (N + 2) = 1 / (2 * (1 + c)) := by
    have h := koebeConst_eq_inv_two_one_add_cos (m := N + 2) (by omega)
    rw [show 2 * Real.pi / ((N + 2 : ℕ) : ℝ) = 2 * (Real.pi / ((N + 2 : ℕ) : ℝ)) by ring] at h
    exact h
  have hneg_zero : (-1 : ℂ) + 1 = 0 := by ring
  rw [hneg_zero, mul_zero, zero_mul, sub_zero] at hid
  have h1c_ne : (1 : ℂ) + (c : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hc_pos
  have hfac : (-8 : ℂ) * (1 + (c : ℂ)) ^ 2 * OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) (-1) =
      4 * (1 + (c : ℂ)) := by
    linear_combination hid
  rw [hkc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_one]
  apply mul_left_cancel₀ (show (-8 : ℂ) * (1 + (c : ℂ)) ^ 2 ≠ 0 by
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h1c_ne))
  rw [hfac]
  field_simp [h1c_ne]
  ring

/-! ### Part 3: Boundary Parametrization `X(t), Y(t)` and Geometry (Gushchin Lemma 4 Steps 1–3) -/

/-- Real part `X(t) = Re P_N(e^{it})`. -/
noncomputable def extX (N : ℕ) (t : ℝ) : ℝ :=
  (OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) (Complex.exp ((t : ℂ) * Complex.I))).re

/-- Imaginary part `Y(t) = Im P_N(e^{it})`. -/
noncomputable def extY (N : ℕ) (t : ℝ) : ℝ :=
  (OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) (Complex.exp ((t : ℂ) * Complex.I))).im

/-- Auxiliary amplitude `B(t) = u * cot(t/2) / (2 m (cos t - c)^2)`. -/
noncomputable def extB (N : ℕ) (t : ℝ) : ℝ :=
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let h : ℝ := Real.pi / m
  let c : ℝ := Real.cos (2 * h)
  let u : ℝ := 1 - c
  u * (Real.cos (t / 2) / Real.sin (t / 2)) / (2 * m * (Real.cos t - c) ^ 2)

lemma extX_continuous (N : ℕ) : Continuous (extX N) := by
  unfold extX
  exact Complex.continuous_re.comp ((poly_continuous N _).comp
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))

lemma extY_continuous (N : ℕ) : Continuous (extY N) := by
  unfold extY
  exact Complex.continuous_im.comp ((poly_continuous N _).comp
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))

lemma extX_neg (N : ℕ) (t : ℝ) : extX N (-t) = extX N t := by
  unfold extX
  have h : Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_neg, neg_mul, ← Complex.exp_conj]
    simp
  rw [h, poly_conj, Complex.conj_re]

lemma extY_neg (N : ℕ) (t : ℝ) : extY N (-t) = -extY N t := by
  unfold extY
  have h : Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
      starRingEnd ℂ (Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_neg, neg_mul, ← Complex.exp_conj]
    simp
  rw [h, poly_conj, Complex.conj_im]

lemma extY_zero (N : ℕ) : extY N 0 = 0 := by
  unfold extY
  rw [im_poly_exp_I, Real.sin_zero, zero_mul]

lemma extY_pi (N : ℕ) : extY N Real.pi = 0 := by
  unfold extY
  rw [im_poly_exp_I, Real.sin_pi, zero_mul]

lemma extX_pi {N : ℕ} (hN : 3 ≤ N) : extX N Real.pi = -koebeConst (N + 2) := by
  unfold extX
  rw [Complex.exp_pi_mul_I, extremalPoly_neg_one hN]
  simp

/-- Explicit boundary formulas for `extX` and `extY` for `t ∈ (0, π)` with `t ≠ 2 * π / (N + 2)`. -/
lemma extXY_boundary_formula {N : ℕ} (hN : 3 ≤ N) {t : ℝ}
    (ht0 : 0 < t) (htpi : t < Real.pi) (ht2h : t ≠ 2 * (Real.pi / ((N + 2 : ℕ) : ℝ))) :
    let m : ℝ := ((N + 2 : ℕ) : ℝ)
    let h : ℝ := Real.pi / m
    let c : ℝ := Real.cos (2 * h)
    extX N t = 1 / (2 * (Real.cos t - c)) + extB N t * Real.sin (m * t) ∧
    extY N t = extB N t * (1 - Real.cos (m * t)) := by
  intro m h c
  let u : ℝ := 1 - c
  let z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hm_pos : 0 < m := by positivity
  have hm5 : (5 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 5 ≤ N + 2)
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h2h_lt : 2 * h < Real.pi := by
    dsimp only [h]; rw [show 2 * (Real.pi / m) = 2 * Real.pi / m by ring, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hd_ne : Real.cos t - c ≠ 0 := by
    intro hd0
    have hcos_eq : Real.cos t = Real.cos (2 * h) := sub_eq_zero.mp hd0
    exact ht2h (Real.strictAntiOn_cos.injOn ⟨le_of_lt ht0, le_of_lt htpi⟩
      ⟨by linarith, le_of_lt h2h_lt⟩ hcos_eq)
  have hsin_half_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin_half_ne : Real.sin (t / 2) ≠ 0 := ne_of_gt hsin_half_pos
  have hquad : z ^ 2 - 2 * (c : ℂ) * z + 1 = 2 * z * ((Real.cos t - c : ℝ) : ℂ) := by
    have hz_add : z + z⁻¹ = 2 * (Real.cos t : ℂ) := exp_ofReal_mul_I_add_inv t
    have hz_mul : z * z⁻¹ = 1 := mul_inv_cancel₀ hz_ne
    simp only [Complex.ofReal_sub]
    linear_combination z * hz_add - hz_mul
  have hquad_ne : z ^ 2 - 2 * (c : ℂ) * z + 1 ≠ 0 := by
    rw [hquad]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hz_ne) (Complex.ofReal_ne_zero.mpr hd_ne)
  have hz_sub_one : z - 1 = Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
      (2 * Complex.I * (Real.sin (t / 2) : ℂ)) := by
    have he1 : z = Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; simp only [z]; congr 1; push_cast; ring
    have he2 : (1 : ℂ) = Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I))⁻¹ :=
      (mul_inv_cancel₀ (Complex.exp_ne_zero _)).symm
    conv_lhs => rw [he1, he2]
    rw [← mul_sub, exp_ofReal_mul_I_sub_inv (t / 2)]
  have hz_add_one : z + 1 = Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
      (2 * (Real.cos (t / 2) : ℂ)) := by
    have he1 : z = Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; simp only [z]; congr 1; push_cast; ring
    have he2 : (1 : ℂ) = Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I))⁻¹ :=
      (mul_inv_cancel₀ (Complex.exp_ne_zero _)).symm
    conv_lhs => rw [he1, he2]
    rw [← mul_add, exp_ofReal_mul_I_add_inv (t / 2)]
  have hz1_ne : z - 1 ≠ 0 := by
    rw [hz_sub_one]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hsin_half_ne))
  have hcot : (z + 1) / (z - 1) = -Complex.I * ((Real.cos (t / 2) / Real.sin (t / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div (Real.cos (t / 2)) (Real.sin (t / 2)), hz_add_one, hz_sub_one]
    have hexp_ne : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hsC : (Real.sin (t / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_half_ne
    field_simp [hexp_ne, hsC, Complex.I_ne_zero]
    rw [Complex.I_sq]
    ring
  have hid := extremalPoly_rational_id hN z
  dsimp only at hid
  have hP_eq : OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) z =
      ((1 / (2 * (Real.cos t - c)) : ℝ) : ℂ) +
        Complex.I * (extB N t : ℂ) * (1 - z ^ (N + 2)) := by
    have hden_ne : (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2 ≠ 0 :=
      mul_ne_zero hz1_ne (pow_ne_zero 2 hquad_ne)
    apply mul_left_cancel₀ hden_ne
    have hzm_div : z ^ 2 * (z + 1) / ((z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2) =
        -Complex.I * ((Real.cos (t / 2) / Real.sin (t / 2) : ℝ) : ℂ) /
          (4 * ((Real.cos t - c : ℝ) : ℂ) ^ 2) := by
      rw [hquad]
      have hdC : ((Real.cos t - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
      calc
        z ^ 2 * (z + 1) / ((z - 1) * (2 * z * ((Real.cos t - c : ℝ) : ℂ)) ^ 2)
          = ((z + 1) / (z - 1)) / (4 * ((Real.cos t - c : ℝ) : ℂ) ^ 2) := by
              field_simp [hz_ne, hz1_ne, hdC]; ring
        _ = -Complex.I * ((Real.cos (t / 2) / Real.sin (t / 2) : ℝ) : ℂ) /
              (4 * ((Real.cos t - c : ℝ) : ℂ) ^ 2) := by rw [hcot]
    have hB_real : extB N t = (2 * u / m) * (Real.cos (t / 2) / Real.sin (t / 2)) /
        (4 * (Real.cos t - c) ^ 2) := by
      unfold extB
      dsimp only [m, h, c, u]
      field_simp [ne_of_gt hm_pos, hd_ne, hsin_half_ne]
      ring
    have hB_C : (extB N t : ℂ) = ((2 * u / m : ℝ) : ℂ) *
        ((Real.cos (t / 2) / Real.sin (t / 2) : ℝ) : ℂ) /
        (4 * ((Real.cos t - c : ℝ) : ℂ) ^ 2) := by
      rw [hB_real]
      push_cast
      rfl
    have hpart1 : (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2 *
        ((1 / (2 * (Real.cos t - c)) : ℝ) : ℂ) =
        z * (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) := by
      rw [hquad]
      have hdC : ((Real.cos t - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_ne
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [hdC]
    have hpart2 : (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2 *
        (Complex.I * (extB N t : ℂ) * (1 - z ^ (N + 2))) =
        -((2 * u / m : ℝ) : ℂ) * z ^ 2 * (z + 1) * (1 - z ^ (N + 2)) := by
      have hratio : Complex.I * (extB N t : ℂ) =
          -((2 * u / m : ℝ) : ℂ) *
            (z ^ 2 * (z + 1) / ((z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2)) := by
        rw [hzm_div, hB_C]
        ring
      calc
        (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2 *
            (Complex.I * (extB N t : ℂ) * (1 - z ^ (N + 2)))
          = ((z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2) *
              (-((2 * u / m : ℝ) : ℂ) *
                (z ^ 2 * (z + 1) / ((z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2))) *
              (1 - z ^ (N + 2)) := by rw [hratio]; ring
        _ = -((2 * u / m : ℝ) : ℂ) *
              (((z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2) *
                (z ^ 2 * (z + 1) / ((z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2))) *
              (1 - z ^ (N + 2)) := by ring
        _ = -((2 * u / m : ℝ) : ℂ) * (z ^ 2 * (z + 1)) * (1 - z ^ (N + 2)) := by
              rw [mul_div_cancel₀ _ hden_ne]
        _ = -((2 * u / m : ℝ) : ℂ) * z ^ 2 * (z + 1) * (1 - z ^ (N + 2)) := by ring
    change (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2 *
        OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) z =
        z * (z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) -
          ((2 * u / m : ℝ) : ℂ) * z ^ 2 * (z + 1) * (1 - z ^ (N + 2)) at hid
    rw [hid]
    rw [mul_add ((z - 1) * (z ^ 2 - 2 * (c : ℂ) * z + 1) ^ 2), hpart1, hpart2]
    ring
  have hzm : z ^ (N + 2) = Complex.exp (((m * t : ℝ) : ℂ) * Complex.I) := by
    simp only [z, ← Complex.exp_nat_mul, m]; congr 1; push_cast; ring
  rw [hzm] at hP_eq
  have h1mz_re : (1 - Complex.exp (((m * t : ℝ) : ℂ) * Complex.I)).re = 1 - Real.cos (m * t) := by
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have h1mz_im : (1 - Complex.exp (((m * t : ℝ) : ℂ) * Complex.I)).im = -Real.sin (m * t) := by
    rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
  have hIB_re : (Complex.I * (extB N t : ℂ)).re = 0 := by simp
  have hIB_im : (Complex.I * (extB N t : ℂ)).im = extB N t := by simp
  constructor
  · change (OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) z).re = _
    rw [hP_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, hIB_re, hIB_im, h1mz_re, h1mz_im]
    ring
  · change (OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) z).im = _
    rw [hP_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, hIB_re, hIB_im, h1mz_re, h1mz_im]
    ring

lemma extB_pos {N : ℕ} (hN : 3 ≤ N) {t : ℝ}
    (ht0 : 0 < t) (htpi : t < Real.pi) (ht2h : t ≠ 2 * (Real.pi / ((N + 2 : ℕ) : ℝ))) :
    0 < extB N t := by
  unfold extB
  dsimp only
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let h : ℝ := Real.pi / m
  have hm_pos : 0 < m := by positivity
  have hm5 : (5 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 5 ≤ N + 2)
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h2h_lt : 2 * h < Real.pi := by
    dsimp only [h]; rw [show 2 * (Real.pi / m) = 2 * Real.pi / m by ring, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hu_pos : 0 < 1 - Real.cos (2 * h) := by
    have hlt : Real.cos (2 * h) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨by linarith, le_of_lt h2h_lt⟩ (by linarith)
    linarith
  have hsin_half : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_half : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hd_ne : Real.cos t - Real.cos (2 * h) ≠ 0 := by
    intro hd0
    exact ht2h (Real.strictAntiOn_cos.injOn ⟨le_of_lt ht0, le_of_lt htpi⟩
      ⟨by linarith, le_of_lt h2h_lt⟩ (sub_eq_zero.mp hd0))
  have hd_sq : 0 < (Real.cos t - Real.cos (2 * h)) ^ 2 := sq_pos_of_ne_zero hd_ne
  positivity

lemma extY_nonneg_on_Icc {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    0 ≤ extY N t := by
  let h : ℝ := Real.pi / ((N + 2 : ℕ) : ℝ)
  have hopen : ∀ s ∈ Set.Ioo (0 : ℝ) Real.pi, s ≠ 2 * h → 0 ≤ extY N s := by
    intro s hs hs2h
    rw [(extXY_boundary_formula hN hs.1 hs.2 hs2h).2]
    have hB := le_of_lt (extB_pos hN hs.1 hs.2 hs2h)
    have h1c : 0 ≤ 1 - Real.cos (((N + 2 : ℕ) : ℝ) * s) := by
      linarith [Real.cos_le_one (((N + 2 : ℕ) : ℝ) * s)]
    exact mul_nonneg hB h1c
  by_cases ht0 : t = 0
  · rw [ht0, extY_zero]
  · by_cases htpi : t = Real.pi
    · rw [htpi, extY_pi]
    · by_cases ht2h : t = 2 * h
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have ht_lt : t < Real.pi := lt_of_le_of_ne ht.2 htpi
        have hlim : Filter.Tendsto (extY N) (𝓝[>] t) (𝓝 (extY N t)) :=
          (extY_continuous N).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto hlim ?_
        filter_upwards [Ioo_mem_nhdsGT ht_lt] with s hs
        exact hopen s ⟨lt_trans ht_pos hs.1, hs.2⟩ (by linarith [hs.1])
      · exact hopen t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htpi⟩ ht2h

lemma extY_nonpos_on_neg_Icc {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) 0) :
    extY N t ≤ 0 := by
  have h := extY_nonneg_on_Icc hN (t := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [extY_neg] at h
  linarith

/-! ### Step 1: Factorization and Unimodality of `extY` on `(0, 4h)` -/

/-- Exact cosine-root factorization of `extY` (Gushchin eq. (436)). -/
lemma extY_factorization {N : ℕ} (hN : 3 ≤ N) :
    let m : ℕ := N + 2
    let h : ℝ := Real.pi / (m : ℝ)
    let J : ℕ := (m - 1) / 2
    ∃ K0 : ℝ, 0 < K0 ∧ ∀ t : ℝ,
      extY N t = K0 * Real.sin t * (if Even m then 1 + Real.cos t else 1) *
        ∏ j ∈ Finset.Icc 2 J, (Real.cos t - Real.cos (2 * (j : ℝ) * h)) ^ 2 := by
  intro m h J
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  let Q : Polynomial ℝ := (trPoly N (extremalCoeffs N)).comp (Polynomial.C 2 * Polynomial.X)
  have hQ_eval : ∀ t : ℝ, extY N t = Real.sin t * Q.eval (Real.cos t) := by
    intro t
    have h1 := im_poly_exp_I N (extremalCoeffs N) t
    simpa [extY, Q, Polynomial.eval_comp] using h1
  have hQ_deg : Q.natDegree ≤ N - 1 := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have h1 : (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_C_mul_le 2 Polynomial.X) ?_; simp
    have h2 := trPoly_natDegree_le (by omega : 1 ≤ N) (extremalCoeffs N)
    nlinarith
  have hdiv_sq : ∀ j ∈ Finset.Icc 2 J,
      (Polynomial.X - Polynomial.C (Real.cos (2 * (j : ℝ) * h))) ^ 2 ∣ Q := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    let θ : ℝ := 2 * (j : ℝ) * h
    have hθ_pos : 0 < θ := by
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      positivity
    have hθ_lt : θ < Real.pi := by
      have h2j : (2 * j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * j < m)
      dsimp only [θ, h]
      rw [show 2 * (j : ℝ) * (Real.pi / (m : ℝ)) = (2 * (j : ℝ)) * Real.pi / (m : ℝ) by ring,
        div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    have hθ_ne : θ ≠ 2 * h := by
      intro heq
      have hj1 : (j : ℝ) = 1 := by nlinarith [heq, hh_pos]
      have : j = 1 := by exact_mod_cast hj1
      omega
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hYθ : extY N θ = 0 := by
      rw [(extXY_boundary_formula hN hθ_pos hθ_lt hθ_ne).2]
      have hmθ : ((N + 2 : ℕ) : ℝ) * θ = (j : ℝ) * (2 * Real.pi) := by
        dsimp only [θ, h, m]; field_simp [ne_of_gt hm_pos]
      rw [hmθ, Real.cos_nat_mul_two_pi, sub_self, mul_zero]
    have hQ0 : Q.eval (Real.cos θ) = 0 := by
      have := hQ_eval θ
      rw [hYθ] at this
      exact (mul_eq_zero.mp this.symm).resolve_left (ne_of_gt hsinθ)
    have hQ_nonneg : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ Q.eval x := by
      intro x hx
      let t := Real.arccos x
      have ht_pos : 0 < t := Real.arccos_pos.mpr hx.2
      have ht_lt : t < Real.pi := Real.arccos_lt_pi.mpr hx.1
      have hcost : Real.cos t = x := Real.cos_arccos (le_of_lt hx.1) (le_of_lt hx.2)
      have hY := extY_nonneg_on_Icc hN ⟨le_of_lt ht_pos, le_of_lt ht_lt⟩
      rw [hQ_eval, hcost] at hY
      exact nonneg_of_mul_nonneg_right hY (Real.sin_pos_of_pos_of_lt_pi ht_pos ht_lt)
    have hcos_mem : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
      have h1 : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt hθ_pos, le_of_lt hθ_lt⟩ hθ_pos
      have h2 : -1 < Real.cos θ := by
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨le_of_lt hθ_pos, le_of_lt hθ_lt⟩
          ⟨le_of_lt Real.pi_pos, le_refl _⟩ hθ_lt
      exact ⟨h2, h1⟩
    have hmin : IsLocalMin (fun x => Q.eval x) (Real.cos θ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hcos_mem] with x hx
      rw [hQ0]; exact hQ_nonneg x hx
    have hderiv0 : Q.derivative.eval (Real.cos θ) = 0 :=
      hmin.hasDerivAt_eq_zero (Polynomial.hasDerivAt Q (Real.cos θ))
    obtain ⟨Q1, hQ1⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
    have hQ1_root : Q1.eval (Real.cos θ) = 0 := by
      have hd := congrArg Polynomial.derivative hQ1
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul] at hd
      have hev := congrArg (Polynomial.eval (Real.cos θ)) hd
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      linarith
    obtain ⟨Q2, hQ2⟩ := Polynomial.dvd_iff_isRoot.mpr hQ1_root
    refine ⟨Q2, ?_⟩
    rw [hQ1, hQ2]; ring
  have hdiv_neg1 : Even m → (Polynomial.X + 1) ∣ Q := by
    intro heven
    obtain ⟨k, hk⟩ := heven
    suffices hQ_neg1 : Q.eval (-1) = 0 by
      have h1 : (Polynomial.X - Polynomial.C (-1 : ℝ)) ∣ Q :=
        Polynomial.dvd_iff_isRoot.mpr hQ_neg1
      simpa [sub_neg_eq_add] using h1
    have hlim_L : Filter.Tendsto (fun t : ℝ => Q.eval (Real.cos t)) (𝓝[<] Real.pi)
        (𝓝 (Q.eval (-1))) := by
      have hc : Continuous (fun t : ℝ => Q.eval (Real.cos t)) := Q.continuous.comp Real.continuous_cos
      have hca := (hc.continuousAt (x := Real.pi)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
      simpa [Real.cos_pi] using hca
    have hlim_R : Filter.Tendsto (fun t : ℝ =>
        (1 - Real.cos (2 * h)) * (1 - Real.cos ((m : ℝ) * t)) /
          (4 * (m : ℝ) * Real.sin (t / 2) ^ 2 * (Real.cos t - Real.cos (2 * h)) ^ 2))
        (𝓝[<] Real.pi) (𝓝 0) := by
      have hnum : Filter.Tendsto (fun t : ℝ => (1 - Real.cos (2 * h)) * (1 - Real.cos ((m : ℝ) * t)))
          (𝓝[<] Real.pi) (𝓝 ((1 - Real.cos (2 * h)) * (1 - Real.cos ((m : ℝ) * Real.pi)))) := by
        have hc : Continuous (fun t : ℝ => (1 - Real.cos (2 * h)) * (1 - Real.cos ((m : ℝ) * t))) := by
          fun_prop
        exact (hc.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
      have hcos_mpi : Real.cos ((m : ℝ) * Real.pi) = 1 := by
        have hm2k : (m : ℝ) * Real.pi = (k : ℝ) * (2 * Real.pi) := by
          have : m = 2 * k := by omega
          rw [this]; push_cast; ring
        rw [hm2k, Real.cos_nat_mul_two_pi]
      rw [hcos_mpi, sub_self, mul_zero] at hnum
      have hden : Filter.Tendsto (fun t : ℝ =>
          4 * (m : ℝ) * Real.sin (t / 2) ^ 2 * (Real.cos t - Real.cos (2 * h)) ^ 2)
          (𝓝[<] Real.pi) (𝓝 (4 * (m : ℝ) * Real.sin (Real.pi / 2) ^ 2 * (-1 - Real.cos (2 * h)) ^ 2)) := by
        have hc : Continuous (fun t : ℝ =>
            4 * (m : ℝ) * Real.sin (t / 2) ^ 2 * (Real.cos t - Real.cos (2 * h)) ^ 2) := by
          fun_prop
        have hca := (hc.continuousAt (x := Real.pi)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
        simpa [Real.cos_pi] using hca
      have hden_ne : 4 * (m : ℝ) * Real.sin (Real.pi / 2) ^ 2 * (-1 - Real.cos (2 * h)) ^ 2 ≠ 0 := by
        rw [Real.sin_pi_div_two, one_pow, mul_one]
        have h2h_lt : 2 * h < Real.pi := by
          dsimp only [h]; rw [show 2 * (Real.pi / (m : ℝ)) = 2 * Real.pi / (m : ℝ) by ring,
            div_lt_iff₀ hm_pos]
          have hm5' : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
          nlinarith [Real.pi_pos]
        have hcos_gt : -1 < Real.cos (2 * h) := by
          rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨by linarith, le_of_lt h2h_lt⟩
            ⟨le_of_lt Real.pi_pos, le_refl _⟩ h2h_lt
        have hsq : (-1 - Real.cos (2 * h)) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
        exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hm_pos)) hsq
      have hdiv := hnum.div hden hden_ne
      rw [zero_div] at hdiv
      exact hdiv
    have hev_eq : (fun t : ℝ => Q.eval (Real.cos t)) =ᶠ[𝓝[<] Real.pi]
        (fun t : ℝ => (1 - Real.cos (2 * h)) * (1 - Real.cos ((m : ℝ) * t)) /
          (4 * (m : ℝ) * Real.sin (t / 2) ^ 2 * (Real.cos t - Real.cos (2 * h)) ^ 2)) := by
      have h2h_lt : 2 * h < Real.pi := by
        dsimp only [h]; rw [show 2 * (Real.pi / (m : ℝ)) = 2 * Real.pi / (m : ℝ) by ring,
          div_lt_iff₀ hm_pos]
        have hm5' : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
        nlinarith [Real.pi_pos]
      filter_upwards [Ioo_mem_nhdsLT h2h_lt] with t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht.2
      have h1 := hQ_eval t
      have h2 := (extXY_boundary_formula hN ht_pos ht.2 (ne_of_gt ht.1)).2
      rw [h1] at h2
      have hsin_eq : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
      have hsin_half : Real.sin (t / 2) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2]))
      have hcos_half : Real.cos (t / 2) ≠ 0 :=
        ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [ht.2]⟩)
      have hd_ne : Real.cos t - Real.cos (2 * h) ≠ 0 := by
        intro hd0
        exact ne_of_gt ht.1 (Real.strictAntiOn_cos.injOn ⟨le_of_lt ht_pos, le_of_lt ht.2⟩
          ⟨by linarith, le_of_lt h2h_lt⟩ (sub_eq_zero.mp hd0))
      apply mul_left_cancel₀ (ne_of_gt hsin_pos)
      rw [h2]
      unfold extB
      dsimp only [m, h]
      rw [hsin_eq]
      field_simp [ne_of_gt hm_pos, hsin_half, hcos_half, hd_ne]
      ring
    exact tendsto_nhds_unique (hlim_L.congr' hev_eq) hlim_R
  let fac : ℕ → Polynomial ℝ := fun j =>
    (Polynomial.X - Polynomial.C (Real.cos (2 * (j : ℝ) * h))) ^ 2
  let D : Polynomial ℝ := (if Even m then Polynomial.X + 1 else 1) * ∏ j ∈ Finset.Icc 2 J, fac j
  have hcoprime_fac : ∀ j₁ ∈ Finset.Icc 2 J, ∀ j₂ ∈ Finset.Icc 2 J, j₁ ≠ j₂ →
      IsCoprime (fac j₁) (fac j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    simp only [Finset.mem_Icc] at hj₁ hj₂
    have hcos_ne : Real.cos (2 * (j₁ : ℝ) * h) ≠ Real.cos (2 * (j₂ : ℝ) * h) := by
      intro heq
      have h1 : 2 * (j₁ : ℝ) * h ∈ Set.Icc (0 : ℝ) Real.pi := by
        constructor
        · positivity
        · have : (2 * j₁ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * j₁ ≤ m)
          dsimp only [h]; rw [show 2 * (j₁ : ℝ) * (Real.pi / (m : ℝ)) = (2 * (j₁ : ℝ)) * Real.pi / (m : ℝ) by ring,
            div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have h2 : 2 * (j₂ : ℝ) * h ∈ Set.Icc (0 : ℝ) Real.pi := by
        constructor
        · positivity
        · have : (2 * j₂ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * j₂ ≤ m)
          dsimp only [h]; rw [show 2 * (j₂ : ℝ) * (Real.pi / (m : ℝ)) = (2 * (j₂ : ℝ)) * Real.pi / (m : ℝ) by ring,
            div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have harg := Real.strictAntiOn_cos.injOn h1 h2 heq
      have hj_eq : (j₁ : ℝ) = (j₂ : ℝ) := by nlinarith [hh_pos]
      exact hne (by exact_mod_cast hj_eq)
    have hlin : IsCoprime (Polynomial.X - Polynomial.C (Real.cos (2 * (j₁ : ℝ) * h)))
        (Polynomial.X - Polynomial.C (Real.cos (2 * (j₂ : ℝ) * h))) := by
      refine ⟨Polynomial.C ((Real.cos (2 * (j₂ : ℝ) * h) - Real.cos (2 * (j₁ : ℝ) * h))⁻¹),
        -Polynomial.C ((Real.cos (2 * (j₂ : ℝ) * h) - Real.cos (2 * (j₁ : ℝ) * h))⁻¹), ?_⟩
      have hne' : Real.cos (2 * (j₂ : ℝ) * h) - Real.cos (2 * (j₁ : ℝ) * h) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm hcos_ne)
      have hrew : Polynomial.C ((Real.cos (2 * (j₂ : ℝ) * h) - Real.cos (2 * (j₁ : ℝ) * h))⁻¹) *
            (Polynomial.X - Polynomial.C (Real.cos (2 * (j₁ : ℝ) * h))) +
          -Polynomial.C ((Real.cos (2 * (j₂ : ℝ) * h) - Real.cos (2 * (j₁ : ℝ) * h))⁻¹) *
            (Polynomial.X - Polynomial.C (Real.cos (2 * (j₂ : ℝ) * h))) =
          Polynomial.C ((Real.cos (2 * (j₂ : ℝ) * h) - Real.cos (2 * (j₁ : ℝ) * h))⁻¹ *
            (Real.cos (2 * (j₂ : ℝ) * h) - Real.cos (2 * (j₁ : ℝ) * h))) := by
        rw [map_mul, map_sub]; ring
      rw [hrew, inv_mul_cancel₀ hne', map_one]
    exact (hlin.pow_left (m := 2)).pow_right (n := 2)
  have hprod_dvd : (∏ j ∈ Finset.Icc 2 J, fac j) ∣ Q :=
    Finset.prod_dvd_of_coprime (fun i hi j hj hij => hcoprime_fac i hi j hj hij) hdiv_sq
  have hD_dvd : D ∣ Q := by
    by_cases heven : Even m
    · simp only [D, if_pos heven]
      refine IsCoprime.mul_dvd ?_ (hdiv_neg1 heven) hprod_dvd
      refine IsCoprime.prod_right fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      have hcos_gt : -1 < Real.cos (2 * (j : ℝ) * h) := by
        have hlt : 2 * (j : ℝ) * h < Real.pi := by
          have : (2 * j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * j < m)
          dsimp only [h]; rw [show 2 * (j : ℝ) * (Real.pi / (m : ℝ)) = (2 * (j : ℝ)) * Real.pi / (m : ℝ) by ring,
            div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
        rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨by positivity, le_of_lt hlt⟩
          ⟨le_of_lt Real.pi_pos, le_refl _⟩ hlt
      have hlin : IsCoprime (Polynomial.X + 1)
          (Polynomial.X - Polynomial.C (Real.cos (2 * (j : ℝ) * h))) := by
        refine ⟨Polynomial.C ((1 + Real.cos (2 * (j : ℝ) * h))⁻¹),
          -Polynomial.C ((1 + Real.cos (2 * (j : ℝ) * h))⁻¹), ?_⟩
        have hne' : 1 + Real.cos (2 * (j : ℝ) * h) ≠ 0 := by linarith
        have hrew : Polynomial.C ((1 + Real.cos (2 * (j : ℝ) * h))⁻¹) * (Polynomial.X + 1) +
            -Polynomial.C ((1 + Real.cos (2 * (j : ℝ) * h))⁻¹) *
              (Polynomial.X - Polynomial.C (Real.cos (2 * (j : ℝ) * h))) =
            Polynomial.C ((1 + Real.cos (2 * (j : ℝ) * h))⁻¹ *
              (1 + Real.cos (2 * (j : ℝ) * h))) := by
          rw [map_mul, map_add, map_one]; ring
        rw [hrew, inv_mul_cancel₀ hne', map_one]
      exact hlin.pow_right (n := 2)
    · simp only [D, if_neg heven, one_mul]
      exact hprod_dvd
  have hfac_monic : ∀ j, (fac j).Monic := fun j => (Polynomial.monic_X_sub_C _).pow 2
  have hD_monic : D.Monic := by
    refine Polynomial.Monic.mul ?_ (Polynomial.monic_prod_of_monic _ _ fun j _ => hfac_monic j)
    split_ifs
    · simpa [sub_neg_eq_add] using (Polynomial.monic_X_sub_C (-1 : ℝ))
    · exact Polynomial.monic_one
  have hD_deg : D.natDegree = N - 1 := by
    have hprod_deg : (∏ j ∈ Finset.Icc 2 J, fac j).natDegree = 2 * (J - 1) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => hfac_monic j]
      have hterm : ∀ j ∈ Finset.Icc 2 J, (fac j).natDegree = 2 := fun j _ => by
        simp [fac, Polynomial.natDegree_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      omega
    have h1_monic : (if Even m then Polynomial.X + 1 else (1 : Polynomial ℝ)).Monic := by
      split_ifs
      · simpa [sub_neg_eq_add] using (Polynomial.monic_X_sub_C (-1 : ℝ))
      · exact Polynomial.monic_one
    rw [Polynomial.Monic.natDegree_mul h1_monic
      (Polynomial.monic_prod_of_monic _ _ fun j _ => hfac_monic j), hprod_deg]
    by_cases heven : Even m
    · rw [if_pos heven]
      have hdeg1 : (Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 := by
        simpa [sub_neg_eq_add] using Polynomial.natDegree_X_sub_C (-1 : ℝ)
      rw [hdeg1]
      obtain ⟨k, hk⟩ := heven
      omega
    · rw [if_neg heven, Polynomial.natDegree_one, zero_add]
      have hodd : m % 2 = 1 := by
        rcases Nat.even_or_odd m with he | ⟨k, hk⟩
        · exact absurd he heven
        · omega
      omega
  obtain ⟨R, hQR⟩ := hD_dvd
  have hh_lt : h < Real.pi := by
    dsimp only [h]; rw [div_lt_iff₀ hm_pos]
    have hm5' : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    nlinarith [Real.pi_pos]
  have hYh_pos : 0 < extY N h := by
    rw [(extXY_boundary_formula hN hh_pos hh_lt (by linarith)).2]
    have hmh : ((N + 2 : ℕ) : ℝ) * h = Real.pi := by
      dsimp only [h, m]; field_simp [ne_of_gt hm_pos]
    rw [hmh, Real.cos_pi]
    have hB := extB_pos hN hh_pos hh_lt (by linarith)
    linarith
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have := hQ_eval h
    rw [h0, Polynomial.eval_zero, mul_zero] at this
    linarith
  have hR_ne : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hQR; exact hQ_ne hQR
  have hR_deg : R.natDegree = 0 := by
    have hdeg_mul : Q.natDegree = D.natDegree + R.natDegree := by
      rw [hQR, Polynomial.natDegree_mul hD_monic.ne_zero hR_ne]
    omega
  let K0 : ℝ := R.coeff 0
  have hR_eq : R = Polynomial.C K0 := Polynomial.eq_C_of_natDegree_eq_zero hR_deg
  have hD_eval : ∀ t : ℝ, D.eval (Real.cos t) =
      (if Even m then 1 + Real.cos t else 1) *
        ∏ j ∈ Finset.Icc 2 J, (Real.cos t - Real.cos (2 * (j : ℝ) * h)) ^ 2 := by
    intro t
    simp only [D, Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    · split_ifs <;> simp [add_comm]
    · refine Finset.prod_congr rfl fun j _ => by simp [fac]
  have hY_formula : ∀ t : ℝ, extY N t = K0 * Real.sin t *
      (if Even m then 1 + Real.cos t else 1) *
        ∏ j ∈ Finset.Icc 2 J, (Real.cos t - Real.cos (2 * (j : ℝ) * h)) ^ 2 := by
    intro t
    rw [hQ_eval t, hQR, hR_eq, Polynomial.eval_mul, Polynomial.eval_C, hD_eval t]
    ring
  have hK0_pos : 0 < K0 := by
    have h1 := hY_formula h
    have hsinh : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hh_pos hh_lt
    have hcos_pos : 0 < (if Even m then 1 + Real.cos h else 1) := by
      split_ifs
      · have hgt : -1 < Real.cos h := by
          rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨le_of_lt hh_pos, le_of_lt hh_lt⟩
            ⟨le_of_lt Real.pi_pos, le_refl _⟩ hh_lt
        linarith
      · norm_num
    have hprod_pos : 0 < ∏ j ∈ Finset.Icc 2 J, (Real.cos h - Real.cos (2 * (j : ℝ) * h)) ^ 2 := by
      refine Finset.prod_pos fun j hj => sq_pos_of_ne_zero ?_
      simp only [Finset.mem_Icc] at hj
      have h2jh_lt : 2 * (j : ℝ) * h < Real.pi := by
        have : (2 * j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * j < m)
        dsimp only [h]; rw [show 2 * (j : ℝ) * (Real.pi / (m : ℝ)) = (2 * (j : ℝ)) * Real.pi / (m : ℝ) by ring,
          div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have hgt : h < 2 * (j : ℝ) * h := by
        have : (1 : ℝ) < 2 * (j : ℝ) := by exact_mod_cast (by omega : 1 < 2 * j)
        nlinarith [hh_pos]
      have hlt_cos := Real.strictAntiOn_cos ⟨le_of_lt hh_pos, le_of_lt hh_lt⟩
        ⟨by positivity, le_of_lt h2jh_lt⟩ hgt
      linarith
    have hfac_pos : 0 < Real.sin h * (if Even m then 1 + Real.cos h else 1) *
        ∏ j ∈ Finset.Icc 2 J, (Real.cos h - Real.cos (2 * (j : ℝ) * h)) ^ 2 := by
      positivity
    have hrew : extY N h = K0 * (Real.sin h * (if Even m then 1 + Real.cos h else 1) *
        ∏ j ∈ Finset.Icc 2 J, (Real.cos h - Real.cos (2 * (j : ℝ) * h)) ^ 2) := by
      rw [h1]; ring
    rw [hrew] at hYh_pos
    exact pos_of_mul_pos_left hYh_pos (le_of_lt hfac_pos)
  exact ⟨K0, hK0_pos, hY_formula⟩

lemma strictAntiOn_cot_Ioo : StrictAntiOn (fun s => Real.cos s / Real.sin s) (Set.Ioo 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) ?_ ?_
  · intro s hs
    exact (Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt
      (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2))).continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have hd : HasDerivAt (fun x => Real.cos x / Real.sin x) (-1 / Real.sin s ^ 2) s := by
      refine ((Real.hasDerivAt_cos s).fun_div (Real.hasDerivAt_sin s) (ne_of_gt hsin)).congr_deriv ?_
      have hsq := Real.sin_sq_add_cos_sq s
      have hne : Real.sin s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsin)
      field_simp [hne]
      linarith
    rw [hd.deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hsin)

lemma strictMonoOn_tan_Ioo : StrictMonoOn (fun s => Real.sin s / Real.cos s) (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · intro s hs
    have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    exact (Real.continuous_sin.continuousAt.div Real.continuous_cos.continuousAt
      (ne_of_gt hcos)).continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hd : HasDerivAt (fun x => Real.sin x / Real.cos x) (1 / Real.cos s ^ 2) s := by
      refine ((Real.hasDerivAt_sin s).fun_div (Real.hasDerivAt_cos s) (ne_of_gt hcos)).congr_deriv ?_
      have hsq := Real.sin_sq_add_cos_sq s
      have hne : Real.cos s ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hcos)
      field_simp [hne]
      linarith
    rw [hd.deriv]
    exact div_pos one_pos (sq_pos_of_pos hcos)

/-- Unimodality of `extY N` on `[0, 4 * h]` (Gushchin Lemma 4 Step 1). -/
theorem extY_unimodal {N : ℕ} (hN : 3 ≤ N) :
    let h : ℝ := Real.pi / ((N + 2 : ℕ) : ℝ)
    (∀ t ∈ Set.Ioo (0 : ℝ) (4 * h), 0 < extY N t) ∧
    extY N (4 * h) = 0 ∧
    ∃ tmax ∈ Set.Ioo (0 : ℝ) (4 * h),
      StrictMonoOn (extY N) (Set.Icc 0 tmax) ∧
      StrictAntiOn (extY N) (Set.Icc tmax (4 * h)) := by
  intro h
  let m : ℕ := N + 2
  let J : ℕ := (m - 1) / 2
  have hm5 : 5 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h4h_lt : 4 * h < Real.pi := by
    dsimp only [h]; rw [show 4 * (Real.pi / (m : ℝ)) = 4 * Real.pi / (m : ℝ) by ring,
      div_lt_iff₀ hm_pos]
    have hm5' : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    nlinarith [Real.pi_pos]
  obtain ⟨K0, hK0_pos, hY_fac⟩ := extY_factorization hN
  have hY4h : extY N (4 * h) = 0 := by
    rw [(extXY_boundary_formula hN (by linarith) h4h_lt (by linarith)).2]
    have hm4h : ((N + 2 : ℕ) : ℝ) * (4 * h) = ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp only [h]; field_simp [ne_of_gt hm_pos]; ring
    rw [hm4h, Real.cos_nat_mul_two_pi, sub_self, mul_zero]
  have hY_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (4 * h), 0 < extY N t := by
    intro t ht
    rw [hY_fac t]
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
    have hev : 0 < (if Even m then 1 + Real.cos t else 1) := by
      split_ifs
      · have hgt : -1 < Real.cos t := by
          rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨le_of_lt ht.1, by linarith [ht.2]⟩
            ⟨le_of_lt Real.pi_pos, le_refl _⟩ (by linarith [ht.2])
        linarith
      · norm_num
    have hprod : 0 < ∏ j ∈ Finset.Icc 2 J, (Real.cos t - Real.cos (2 * (j : ℝ) * h)) ^ 2 := by
      refine Finset.prod_pos fun j hj => sq_pos_of_ne_zero ?_
      simp only [Finset.mem_Icc] at hj
      have h2jh_lt : 2 * (j : ℝ) * h < Real.pi := by
        have : (2 * j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * j < m)
        dsimp only [h]; rw [show 2 * (j : ℝ) * (Real.pi / (m : ℝ)) = (2 * (j : ℝ)) * Real.pi / (m : ℝ) by ring,
          div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
      have ht_lt_2jh : t < 2 * (j : ℝ) * h := by
        have : (4 : ℝ) ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * j)
        nlinarith [ht.2, hh_pos]
      have hcos_lt := Real.strictAntiOn_cos ⟨le_of_lt ht.1, by linarith [ht.2]⟩
        ⟨by positivity, le_of_lt h2jh_lt⟩ ht_lt_2jh
      linarith
    positivity
  have harg_in : ∀ j ∈ Finset.Icc 2 J, ∀ t ∈ Set.Ioo (0 : ℝ) (4 * h),
      (j : ℝ) * h + t / 2 ∈ Set.Ioo (0 : ℝ) Real.pi ∧
      (j : ℝ) * h - t / 2 ∈ Set.Ioo (0 : ℝ) Real.pi := by
    intro j hj t ht
    simp only [Finset.mem_Icc] at hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    constructor
    · refine ⟨by linarith [mul_pos hj_pos hh_pos, ht.1], ?_⟩
      have h2j : (2 * j : ℝ) ≤ (m : ℝ) - 1 := by
        have h1 : 2 * j + 1 ≤ m := by omega
        have h2 : (2 * j + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
        linarith
      have hm5' : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
      have h3 : (j : ℝ) + 2 ≤ ((m : ℝ) + 3) / 2 := by linarith
      have h4 : ((m : ℝ) + 3) / 2 * h < Real.pi := by
        dsimp only [h]; rw [show ((m : ℝ) + 3) / 2 * (Real.pi / (m : ℝ)) =
          ((m : ℝ) + 3) * Real.pi / (2 * (m : ℝ)) by ring,
          div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ))]
        nlinarith [Real.pi_pos]
      nlinarith [ht.2, hh_pos]
    · constructor
      · have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
        nlinarith [ht.2, hh_pos]
      · have h2jh_lt : 2 * ((j : ℝ) * h) < Real.pi := by
          have : (2 * j : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 2 * j < m)
          dsimp only [h]; rw [show 2 * ((j : ℝ) * (Real.pi / (m : ℝ))) =
            (2 * (j : ℝ)) * Real.pi / (m : ℝ) by ring, div_lt_iff₀ hm_pos]
          nlinarith [Real.pi_pos]
        linarith [ht.1, mul_pos hj_pos hh_pos]
  let L : ℝ → ℝ := fun t =>
    Real.cos t / Real.sin t -
      (if Even m then Real.sin (t / 2) / Real.cos (t / 2) else 0) +
      ∑ j ∈ Finset.Icc 2 J,
        (Real.cos ((j : ℝ) * h + t / 2) / Real.sin ((j : ℝ) * h + t / 2) -
          Real.cos ((j : ℝ) * h - t / 2) / Real.sin ((j : ℝ) * h - t / 2))
  have hY_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (4 * h), HasDerivAt (extY N) (extY N t * L t) t := by
    intro t ht
    have hfun_eq : extY N = fun s => K0 * Real.sin s * (if Even m then 1 + Real.cos s else 1) *
        ∏ j ∈ Finset.Icc 2 J, (Real.cos s - Real.cos (2 * (j : ℝ) * h)) ^ 2 :=
      funext hY_fac
    rw [hfun_eq]
    have hsin_ne : Real.sin t ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2]))
    have hcos_half_ne : Real.cos (t / 2) ≠ 0 :=
      ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩)
    have h1cos : 1 + Real.cos t = 2 * Real.cos (t / 2) ^ 2 := by
      have := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at this; linarith
    have hA : HasDerivAt (fun s => K0 * Real.sin s) (K0 * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul K0
    have hB : HasDerivAt (fun s => if Even m then 1 + Real.cos s else 1)
        (if Even m then -Real.sin t else 0) t := by
      split_ifs
      · exact ((hasDerivAt_const t (1 : ℝ)).fun_add (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      · exact hasDerivAt_const t 1
    have hP : HasDerivAt
        (fun s => ∏ j ∈ Finset.Icc 2 J, (Real.cos s - Real.cos (2 * (j : ℝ) * h)) ^ 2)
        (∑ j ∈ Finset.Icc 2 J,
          (∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2) *
            (2 * (Real.cos t - Real.cos (2 * (j : ℝ) * h)) * (-Real.sin t))) t := by
      have h1 := HasDerivAt.fun_finsetProd (u := Finset.Icc 2 J) (x := t)
        (f := fun j s => (Real.cos s - Real.cos (2 * (j : ℝ) * h)) ^ 2)
        (f' := fun j => 2 * (Real.cos t - Real.cos (2 * (j : ℝ) * h)) * (-Real.sin t))
        (fun j _ => by
          have hd : HasDerivAt (fun s => Real.cos s - Real.cos (2 * (j : ℝ) * h)) (-Real.sin t) t :=
            ((Real.hasDerivAt_cos t).fun_sub (hasDerivAt_const t _)).congr_deriv (by ring)
          have hsq : (fun s => (Real.cos s - Real.cos (2 * (j : ℝ) * h)) ^ 2) =
              fun s => (Real.cos s - Real.cos (2 * (j : ℝ) * h)) *
                (Real.cos s - Real.cos (2 * (j : ℝ) * h)) := funext fun _ => sq _
          rw [hsq]
          exact (hd.fun_mul hd).congr_deriv (by ring))
      exact h1.congr_deriv (by simp only [smul_eq_mul])
    have hFull := (hA.fun_mul hB).fun_mul hP
    refine hFull.congr_deriv ?_
    let Pval := ∏ j ∈ Finset.Icc 2 J, (Real.cos t - Real.cos (2 * (j : ℝ) * h)) ^ 2
    have hP_sum : ∑ j ∈ Finset.Icc 2 J,
        (∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2) *
          (2 * (Real.cos t - Real.cos (2 * (j : ℝ) * h)) * (-Real.sin t)) =
        Pval * ∑ j ∈ Finset.Icc 2 J,
          (Real.cos ((j : ℝ) * h + t / 2) / Real.sin ((j : ℝ) * h + t / 2) -
            Real.cos ((j : ℝ) * h - t / 2) / Real.sin ((j : ℝ) * h - t / 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hmul_erase : Pval = (Real.cos t - Real.cos (2 * (j : ℝ) * h)) ^ 2 *
          ∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2 :=
        (Finset.mul_prod_erase _ _ hj).symm
      rw [hmul_erase]
      have hcot_id : (Real.cos t - Real.cos (2 * (j : ℝ) * h)) *
          (Real.cos ((j : ℝ) * h + t / 2) / Real.sin ((j : ℝ) * h + t / 2) -
            Real.cos ((j : ℝ) * h - t / 2) / Real.sin ((j : ℝ) * h - t / 2)) =
          -2 * Real.sin t := by
        let α := (j : ℝ) * h
        have hin := harg_in j hj t ht
        have hs1 : Real.sin (α + t / 2) ≠ 0 :=
          ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hin.1.1 hin.1.2)
        have hs2 : Real.sin (α - t / 2) ≠ 0 :=
          ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hin.2.1 hin.2.2)
        have hprod_sin : Real.cos t - Real.cos (2 * α) =
            2 * Real.sin (α + t / 2) * Real.sin (α - t / 2) := by
          have hc1 := Real.cos_sub (α + t / 2) (α - t / 2)
          have hc2 := Real.cos_add (α + t / 2) (α - t / 2)
          rw [show (α + t / 2) - (α - t / 2) = t by ring] at hc1
          rw [show (α + t / 2) + (α - t / 2) = 2 * α by ring] at hc2
          linarith
        have hnum_sin : Real.sin (α - t / 2) * Real.cos (α + t / 2) -
            Real.cos (α - t / 2) * Real.sin (α + t / 2) = -Real.sin t := by
          have hsub := Real.sin_sub (α - t / 2) (α + t / 2)
          rw [show (α - t / 2) - (α + t / 2) = -t by ring, Real.sin_neg] at hsub
          linarith
        change (Real.cos t - Real.cos (2 * (j : ℝ) * h)) *
            (Real.cos (α + t / 2) / Real.sin (α + t / 2) -
              Real.cos (α - t / 2) / Real.sin (α - t / 2)) = -2 * Real.sin t
        rw [show 2 * (j : ℝ) * h = 2 * α by dsimp only [α]; ring, hprod_sin]
        have hmul_div : 2 * Real.sin (α + t / 2) * Real.sin (α - t / 2) *
            (Real.cos (α + t / 2) / Real.sin (α + t / 2) -
              Real.cos (α - t / 2) / Real.sin (α - t / 2)) =
            2 * (Real.sin (α - t / 2) * Real.cos (α + t / 2) -
              Real.cos (α - t / 2) * Real.sin (α + t / 2)) := by
          generalize Real.sin (α + t / 2) = s1 at hs1 ⊢
          generalize Real.sin (α - t / 2) = s2 at hs2 ⊢
          field_simp [hs1, hs2]
        rw [hmul_div, hnum_sin]; ring
      calc
        (∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2) *
            (2 * (Real.cos t - Real.cos (2 * (j : ℝ) * h)) * -Real.sin t)
          = (∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2) *
              ((Real.cos t - Real.cos (2 * (j : ℝ) * h)) * (-2 * Real.sin t)) := by ring
        _ = (∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2) *
              ((Real.cos t - Real.cos (2 * (j : ℝ) * h)) *
                ((Real.cos t - Real.cos (2 * (j : ℝ) * h)) *
                  (Real.cos ((j : ℝ) * h + t / 2) / Real.sin ((j : ℝ) * h + t / 2) -
                    Real.cos ((j : ℝ) * h - t / 2) / Real.sin ((j : ℝ) * h - t / 2)))) := by
            rw [hcot_id]
        _ = (Real.cos t - Real.cos (2 * (j : ℝ) * h)) ^ 2 *
              (∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2) *
              (Real.cos ((j : ℝ) * h + t / 2) / Real.sin ((j : ℝ) * h + t / 2) -
                Real.cos ((j : ℝ) * h - t / 2) / Real.sin ((j : ℝ) * h - t / 2)) := by ring
    change ((K0 * Real.cos t * (if Even m then 1 + Real.cos t else 1) +
        K0 * Real.sin t * (if Even m then -Real.sin t else 0)) * Pval +
        K0 * Real.sin t * (if Even m then 1 + Real.cos t else 1) *
          ∑ j ∈ Finset.Icc 2 J,
            (∏ k ∈ (Finset.Icc 2 J).erase j, (Real.cos t - Real.cos (2 * (k : ℝ) * h)) ^ 2) *
              (2 * (Real.cos t - Real.cos (2 * (j : ℝ) * h)) * -Real.sin t)) =
      K0 * Real.sin t * (if Even m then 1 + Real.cos t else 1) * Pval * L t
    rw [hP_sum]
    have htan_id : (1 + Real.cos t) * (Real.sin (t / 2) / Real.cos (t / 2)) = Real.sin t := by
      rw [h1cos]
      have hs : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
      rw [hs]; field_simp [hcos_half_ne]
    dsimp only [L]
    generalize (∑ j ∈ Finset.Icc 2 J,
      (Real.cos ((j : ℝ) * h + t / 2) / Real.sin ((j : ℝ) * h + t / 2) -
        Real.cos ((j : ℝ) * h - t / 2) / Real.sin ((j : ℝ) * h - t / 2))) = S
    have hcot_mul : Real.sin t * (Real.cos t / Real.sin t) = Real.cos t :=
      mul_div_cancel₀ _ hsin_ne
    split_ifs
    · linear_combination K0 * (1 + Real.cos t) * Pval * hcot_mul.symm -
        K0 * Real.sin t * Pval * htan_id.symm
    · linear_combination K0 * Pval * hcot_mul.symm
  have hL_anti : StrictAntiOn L (Set.Ioo (0 : ℝ) (4 * h)) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp only [L]
    have h1 : Real.cos t₂ / Real.sin t₂ < Real.cos t₁ / Real.sin t₁ :=
      strictAntiOn_cot_Ioo ⟨ht₁.1, by linarith [ht₁.2]⟩ ⟨ht₂.1, by linarith [ht₂.2]⟩ hlt
    have h2 : (if Even m then Real.sin (t₁ / 2) / Real.cos (t₁ / 2) else 0) ≤
        (if Even m then Real.sin (t₂ / 2) / Real.cos (t₂ / 2) else 0) := by
      split_ifs
      · exact le_of_lt (strictMonoOn_tan_Ioo ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
          ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ (by linarith))
      · exact le_refl 0
    have h3 : ∑ j ∈ Finset.Icc 2 J,
          (Real.cos ((j : ℝ) * h + t₂ / 2) / Real.sin ((j : ℝ) * h + t₂ / 2) -
            Real.cos ((j : ℝ) * h - t₂ / 2) / Real.sin ((j : ℝ) * h - t₂ / 2)) ≤
        ∑ j ∈ Finset.Icc 2 J,
          (Real.cos ((j : ℝ) * h + t₁ / 2) / Real.sin ((j : ℝ) * h + t₁ / 2) -
            Real.cos ((j : ℝ) * h - t₁ / 2) / Real.sin ((j : ℝ) * h - t₁ / 2)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have ha := strictAntiOn_cot_Ioo (harg_in j hj t₁ ht₁).1 (harg_in j hj t₂ ht₂).1 (by linarith)
      have hb := strictAntiOn_cot_Ioo (harg_in j hj t₂ ht₂).2 (harg_in j hj t₁ ht₁).2 (by linarith)
      linarith
    linarith
  obtain ⟨tmax, htmax_icc, htmax_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ 4 * h))
      (extY_continuous N).continuousOn
  have htmax_pos : 0 < tmax := by
    refine lt_of_le_of_ne htmax_icc.1 ?_
    intro h0
    have h1 := hY_pos (2 * h) ⟨by linarith, by linarith⟩
    have h2 : extY N (2 * h) ≤ extY N tmax := htmax_max ⟨by linarith, by linarith⟩
    rw [← h0, extY_zero] at h2
    linarith
  have htmax_lt : tmax < 4 * h := by
    refine lt_of_le_of_ne htmax_icc.2 ?_
    intro h4
    have h1 := hY_pos (2 * h) ⟨by linarith, by linarith⟩
    have h2 : extY N (2 * h) ≤ extY N tmax := htmax_max ⟨by linarith, by linarith⟩
    rw [h4, hY4h] at h2
    linarith
  have htmax_ioo : tmax ∈ Set.Ioo (0 : ℝ) (4 * h) := ⟨htmax_pos, htmax_lt⟩
  have hL_tmax : L tmax = 0 := by
    have hloc : IsLocalMax (extY N) tmax :=
      htmax_max.isLocalMax (Icc_mem_nhds htmax_pos htmax_lt)
    have hd0 := hloc.hasDerivAt_eq_zero (hY_deriv tmax htmax_ioo)
    exact (mul_eq_zero.mp hd0).resolve_left (ne_of_gt (hY_pos tmax htmax_ioo))
  refine ⟨hY_pos, hY4h, tmax, htmax_ioo, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 tmax) (extY_continuous N).continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) (4 * h) := ⟨ht.1, lt_trans ht.2 htmax_lt⟩
    rw [(hY_deriv t ht_ioo).deriv]
    have hL_pos : 0 < L t := by
      rw [← hL_tmax]; exact hL_anti ht_ioo htmax_ioo ht.2
    exact mul_pos (hY_pos t ht_ioo) hL_pos
  · refine strictAntiOn_of_deriv_neg (convex_Icc tmax (4 * h)) (extY_continuous N).continuousOn ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht_ioo : t ∈ Set.Ioo (0 : ℝ) (4 * h) := ⟨lt_trans htmax_pos ht.1, ht.2⟩
    rw [(hY_deriv t ht_ioo).deriv]
    have hL_neg : L t < 0 := by
      rw [← hL_tmax]; exact hL_anti htmax_ioo ht_ioo ht.1
    exact mul_neg_of_pos_of_neg (hY_pos t ht_ioo) hL_neg

/-! ### Step 2: Strict Monotonicity of `extX` on `[4h, π]` (Gushchin Lemma 4 Step 2) -/

lemma abs_sin_nat_mul_le (m : ℕ) {t : ℝ} (ht : 0 ≤ Real.sin t) :
    |Real.sin ((m : ℝ) * t)| ≤ (m : ℝ) * Real.sin t := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc
      |Real.sin ((k : ℝ) * t) * Real.cos t + Real.cos ((k : ℝ) * t) * Real.sin t|
        ≤ |Real.sin ((k : ℝ) * t) * Real.cos t| + |Real.cos ((k : ℝ) * t) * Real.sin t| :=
          abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * t)| * |Real.cos t| + |Real.cos ((k : ℝ) * t)| * |Real.sin t| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * t)| * 1 + 1 * Real.sin t := by
          rw [abs_of_nonneg ht]
          have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t)
            (abs_nonneg (Real.sin ((k : ℝ) * t)))
          have h2 := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one ((k : ℝ) * t)) ht
          linarith
      _ ≤ (k : ℝ) * Real.sin t + Real.sin t := by linarith
      _ = ((k : ℝ) + 1) * Real.sin t := by ring

lemma mul_cos_le_sin {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ Real.pi / 2) :
    s * Real.cos s ≤ Real.sin s := by
  let f : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hderiv : ∀ x : ℝ, HasDerivAt f (x * Real.sin x) x := by
    intro x
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x)
    exact (h1.fun_sub h2).congr_deriv (by dsimp; ring)
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) (by fun_prop) ?_ ?_
    · exact fun x _ => (hderiv x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x).deriv]
      exact mul_nonneg (le_of_lt hx.1)
        (le_of_lt (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])))
  have h0 : f 0 ≤ f s := hmono ⟨le_refl 0, by linarith [Real.pi_pos]⟩ ⟨hs0, hs1⟩ hs0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

theorem extX_strictMono_tail {N : ℕ} (hN : 3 ≤ N) :
    let h : ℝ := Real.pi / ((N + 2 : ℕ) : ℝ)
    StrictMonoOn (extX N) (Set.Icc (4 * h) Real.pi) := by
  intro h
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let c : ℝ := Real.cos (2 * h)
  let u : ℝ := 1 - c
  have hm5 : (5 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 5 ≤ N + 2)
  have hm_pos : 0 < m := by linarith
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h4h_lt : 4 * h < Real.pi := by
    dsimp only [h]; rw [show 4 * (Real.pi / m) = 4 * Real.pi / m by ring, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  refine strictMonoOn_of_deriv_pos (convex_Icc (4 * h) Real.pi)
    (extX_continuous N).continuousOn ?_
  intro t ht
  rw [interior_Icc] at ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht.2
  have hsin_half : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])
  have hcos_half : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [ht.2]⟩
  have hK_pos : 0 < c - Real.cos t := by
    have hlt : Real.cos t < Real.cos (2 * h) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨le_of_lt ht_pos, le_of_lt ht.2⟩
        (by linarith [ht.1])
    dsimp only [c]; linarith
  have hu_pos : 0 < u := by
    have hlt : Real.cos (2 * h) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    dsimp only [u, c]; linarith
  let K : ℝ := c - Real.cos t
  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
  let g : ℝ := u / (1 - Real.cos t)
  have h1mcos_pos : 0 < 1 - Real.cos t := by
    have hlt : Real.cos t < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨le_of_lt ht_pos, le_of_lt ht.2⟩ ht_pos
    linarith
  have hK_eq : K = (1 - Real.cos t) * (1 - g) := by
    dsimp only [K, g, u]; field_simp [ne_of_gt h1mcos_pos]; ring
  have hev_eq : extX N =ᶠ[𝓝 t] fun s =>
      1 / (2 * (Real.cos s - c)) + extB N s * Real.sin (m * s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (extXY_boundary_formula hN (by linarith [hs.1]) hs.2 (by linarith [hs.1])).1
  have hB_deriv : HasDerivAt (extB N) (extB N t * (-1 / Real.sin t - 2 * Real.sin t / K)) t := by
    have hcot_d : HasDerivAt (fun s => Real.cos (s / 2) / Real.sin (s / 2))
        (-1 / (2 * Real.sin (t / 2) ^ 2)) t := by
      have hc' : HasDerivAt (fun s => Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
        simpa [div_eq_mul_inv, mul_comm] using hasDerivAt_cos_mul (1 / 2) t
      have hs' : HasDerivAt (fun s => Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
        simpa [div_eq_mul_inv, mul_comm] using hasDerivAt_sin_mul (1 / 2) t
      refine (hc'.fun_div hs' (ne_of_gt hsin_half)).congr_deriv ?_
      have hsq := Real.sin_sq_add_cos_sq (t / 2)
      have hne : Real.sin (t / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsin_half)
      field_simp [hne]
      linarith
    have hden_d : HasDerivAt (fun s => 2 * m * (Real.cos s - c) ^ 2)
        (2 * m * (2 * (Real.cos t - c) * (-Real.sin t))) t := by
      have h1 : HasDerivAt (fun s => Real.cos s - c) (-Real.sin t) t :=
        ((Real.hasDerivAt_cos t).fun_sub (hasDerivAt_const t c)).congr_deriv (by ring)
      simpa [pow_one] using (h1.pow 2).const_mul (2 * m)
    have hB_fun : extB N = fun s => u * (Real.cos (s / 2) / Real.sin (s / 2)) /
        (2 * m * (Real.cos s - c) ^ 2) := rfl
    rw [hB_fun]
    have hB_full := (hcot_d.const_mul u).fun_div hden_d (by
      have hne : Real.cos t - c ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hm_pos)) (pow_ne_zero 2 hne))
    refine hB_full.congr_deriv ?_
    dsimp only
    have hs_eq : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
    have hKc : Real.cos t - c = -K := by dsimp only [K]; ring
    rw [hKc, hs_eq]
    field_simp [ne_of_gt hm_pos, ne_of_gt hsin_half, ne_of_gt hcos_half, hK_ne]
  have hX_deriv : HasDerivAt (extX N)
      (Real.sin t / (2 * K ^ 2) +
        extB N t * (-1 / Real.sin t - 2 * Real.sin t / K) * Real.sin (m * t) +
        extB N t * (Real.cos (m * t) * m)) t := by
    have h1 : HasDerivAt (fun s => 1 / (2 * (Real.cos s - c))) (Real.sin t / (2 * K ^ 2)) t := by
      have hden : HasDerivAt (fun s => 2 * (Real.cos s - c)) (2 * (-Real.sin t)) t :=
        (((Real.hasDerivAt_cos t).fun_sub (hasDerivAt_const t c)).congr_deriv (by ring)).const_mul 2
      refine ((hasDerivAt_const t (1 : ℝ)).fun_div hden (by linarith)).congr_deriv ?_
      have hKc : Real.cos t - c = -K := by dsimp only [K]; ring
      rw [hKc]; field_simp [hK_ne]; ring
    have h2 := hB_deriv.fun_mul (hasDerivAt_sin_mul m t)
    exact ((h1.fun_add h2).congr_of_eventuallyEq hev_eq).congr_deriv (by ring)
  rw [hX_deriv.deriv]
  have hBm : 2 * K ^ 2 * m * extB N t / Real.sin t = g := by
    unfold extB
    dsimp only [m, h, c, u, g]
    have hKc : Real.cos t - c = -K := by dsimp only [K]; ring
    have hs_eq : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
      have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
    have h1c_eq : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have := one_sub_cos_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
    change 2 * K ^ 2 * m * (u * (Real.cos (t / 2) / Real.sin (t / 2)) / (2 * m * (Real.cos t - c) ^ 2)) /
        Real.sin t = u / (1 - Real.cos t)
    rw [hKc, neg_sq, hs_eq, h1c_eq]
    field_simp [ne_of_gt hm_pos, ne_of_gt hsin_half, ne_of_gt hcos_half, hK_ne]
  have hmain : (2 * K ^ 2 / Real.sin t) *
      (Real.sin t / (2 * K ^ 2) +
        extB N t * (-1 / Real.sin t - 2 * Real.sin t / K) * Real.sin (m * t) +
        extB N t * (Real.cos (m * t) * m)) =
      1 + g * Real.cos (m * t) -
        (g / m) * (1 / Real.sin t + 2 * Real.sin t / K) * Real.sin (m * t) := by
    have hB_eq : extB N t = g * Real.sin t / (2 * K ^ 2 * m) := by
      rw [← hBm]; field_simp [ne_of_gt hm_pos, hK_ne, ne_of_gt hsin_pos]
    rw [hB_eq]
    field_simp [ne_of_gt hm_pos, hK_ne, ne_of_gt hsin_pos]
    ring
  have hg_pos : 0 < g := div_pos hu_pos h1mcos_pos
  have hg_lt_1 : g < 1 := by
    have : 0 < 1 - g := by nlinarith [hK_eq, hK_pos, h1mcos_pos]
    linarith
  have hg_bound : g < 382 / 1000 := by
    have h1mcos_ge : 1 - Real.cos (4 * h) ≤ 1 - Real.cos t := by
      have hlt : Real.cos t < Real.cos (4 * h) :=
        Real.strictAntiOn_cos ⟨by linarith, le_of_lt h4h_lt⟩ ⟨le_of_lt ht_pos, le_of_lt ht.2⟩ ht.1
      linarith
    have h1m4h_pos : 0 < 1 - Real.cos (4 * h) := by
      have hlt : Real.cos (4 * h) < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨by linarith, le_of_lt h4h_lt⟩ (by linarith)
      linarith
    have hg_le1 : g ≤ u / (1 - Real.cos (4 * h)) :=
      div_le_div_of_nonneg_left (le_of_lt hu_pos) h1m4h_pos h1mcos_ge
    have hu_rat : u / (1 - Real.cos (4 * h)) = koebeConst (N + 2) := by
      have h1 : u = 2 * Real.sin h ^ 2 := one_sub_cos_two_mul h
      have h2 : 1 - Real.cos (4 * h) = 8 * Real.sin h ^ 2 * Real.cos h ^ 2 := by
        have ha : 1 - Real.cos (4 * h) = 2 * Real.sin (2 * h) ^ 2 := by
          have := one_sub_cos_two_mul (2 * h); rwa [show 2 * (2 * h) = 4 * h by ring] at this
        rw [ha, Real.sin_two_mul]
        ring
      have hsinh_ne : Real.sin h ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hh_pos (by linarith))
      have hcosh_ne : Real.cos h ≠ 0 :=
        ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
      rw [h1, h2]
      unfold koebeConst
      change 2 * Real.sin h ^ 2 / (8 * Real.sin h ^ 2 * Real.cos h ^ 2) =
        1 / 4 * (1 / Real.cos h ^ 2)
      field_simp [hsinh_ne, hcosh_ne]
      ring
    have hkc_le : koebeConst (N + 2) ≤ koebeConst 5 := by
      unfold koebeConst
      have hcos_ge : Real.cos (Real.pi / 5) ≤ Real.cos h := by
        have hh_le : h ≤ Real.pi / 5 := by
          dsimp only [h]; exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) hm5
        exact Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hh_pos, by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hh_le
      have hcos5_pos : 0 < Real.cos (Real.pi / 5) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsq_le : Real.cos (Real.pi / 5) ^ 2 ≤ Real.cos h ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hcos5_pos) hcos_ge 2
      have hdiv := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hcos5_pos) hsq_le
      change 1 / 4 * (1 / Real.cos h ^ 2) ≤ 1 / 4 * (1 / Real.cos (Real.pi / 5) ^ 2)
      linarith
    have hkc5_lt : koebeConst 5 < 382 / 1000 := by
      rw [koebeConst_five]
      have hlb : (2236 : ℝ) / 1000 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    linarith
  have ht1 : -g ≤ g * Real.cos (m * t) := by
    have := Real.neg_one_le_cos (m * t); nlinarith
  have ht2 : (g / m) * (1 / Real.sin t) * Real.sin (m * t) ≤ g := by
    have habs : |Real.sin (m * t)| ≤ m * Real.sin t :=
      abs_sin_nat_mul_le (N + 2) (le_of_lt hsin_pos)
    have hsin_le : Real.sin (m * t) ≤ m * Real.sin t := (abs_le.mp habs).2
    have hcoef_nn : 0 ≤ (g / m) * (1 / Real.sin t) := by positivity
    calc
      (g / m) * (1 / Real.sin t) * Real.sin (m * t)
        ≤ (g / m) * (1 / Real.sin t) * (m * Real.sin t) :=
          mul_le_mul_of_nonneg_left hsin_le hcoef_nn
      _ = g := by field_simp [ne_of_gt hm_pos, ne_of_gt hsin_pos]
  have ht3 : (g / m) * (2 * Real.sin t / K) * Real.sin (m * t) ≤ g / (3 * (1 - g)) := by
    have hsin_le1 : Real.sin (m * t) ≤ 1 := Real.sin_le_one _
    have hcot_le : Real.cos (t / 2) / Real.sin (t / 2) ≤ 2 / t := by
      have hle := mul_cos_le_sin (s := t / 2) (by linarith) (by linarith [ht.2])
      rw [div_le_div_iff₀ hsin_half ht_pos]
      linarith
    have hsinK : Real.sin t / K ≤ 2 / (t * (1 - g)) := by
      have hrew : Real.sin t / K = (Real.cos (t / 2) / Real.sin (t / 2)) / (1 - g) := by
        rw [hK_eq]
        have hs_eq : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
          have := Real.sin_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
        have h1c_eq : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
          have := one_sub_cos_two_mul (t / 2); rwa [show 2 * (t / 2) = t by ring] at this
        rw [hs_eq, h1c_eq]
        field_simp [ne_of_gt hsin_half, ne_of_gt hcos_half, show 1 - g ≠ 0 by linarith]
      rw [hrew]
      have hdiv := div_le_div_of_nonneg_right hcot_le (show 0 ≤ 1 - g by linarith)
      simpa [div_div] using hdiv
    have hmt_gt : 12 < m * t := by
      have h1 : 4 * Real.pi < m * t := by
        have : m * (4 * h) < m * t := mul_lt_mul_of_pos_left ht.1 hm_pos
        have hmh : m * h = Real.pi := by dsimp only [m, h]; exact mul_div_cancel₀ _ (by positivity)
        have hm4 : m * (4 * h) = 4 * Real.pi := by linear_combination 4 * hmh
        linarith
      linarith [Real.pi_gt_three]
    have hstep1 : (g / m) * (2 * Real.sin t / K) * Real.sin (m * t) ≤
        (g / m) * (2 * (2 / (t * (1 - g)))) := by
      have hnn1 : 0 ≤ (g / m) * (2 * Real.sin t / K) := by positivity
      have h1 : (g / m) * (2 * Real.sin t / K) * Real.sin (m * t) ≤
          (g / m) * (2 * Real.sin t / K) * 1 := mul_le_mul_of_nonneg_left hsin_le1 hnn1
      rw [mul_one] at h1
      have h2 : 2 * Real.sin t / K ≤ 2 * (2 / (t * (1 - g))) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsinK (by norm_num)
      exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hstep2 : (g / m) * (2 * (2 / (t * (1 - g)))) ≤ g / (3 * (1 - g)) := by
      have h1mg : 0 < 1 - g := by linarith
      have hrew : (g / m) * (2 * (2 / (t * (1 - g)))) = 4 * g / (m * t * (1 - g)) := by
        field_simp [ne_of_gt hm_pos, ne_of_gt ht_pos, ne_of_gt h1mg]; ring
      rw [hrew, div_le_div_iff₀ (by positivity : 0 < m * t * (1 - g)) (by linarith)]
      have hprod : 0 < g * (1 - g) := mul_pos hg_pos h1mg
      nlinarith
    exact le_trans hstep1 hstep2
  have hrhs_pos : 0 < 1 + g * Real.cos (m * t) -
      (g / m) * (1 / Real.sin t + 2 * Real.sin t / K) * Real.sin (m * t) := by
    have hcomb : 1 - 2 * g - g / (3 * (1 - g)) ≤
        1 + g * Real.cos (m * t) -
          (g / m) * (1 / Real.sin t + 2 * Real.sin t / K) * Real.sin (m * t) := by
      have hexp : (g / m) * (1 / Real.sin t + 2 * Real.sin t / K) * Real.sin (m * t) =
          (g / m) * (1 / Real.sin t) * Real.sin (m * t) +
            (g / m) * (2 * Real.sin t / K) * Real.sin (m * t) := by ring
      linarith
    have h1mg_pos : 0 < 1 - g := by linarith
    have hnum_pos : 0 < 1 - 2 * g - g / (3 * (1 - g)) := by
      have hrew : 1 - 2 * g - g / (3 * (1 - g)) = (6 * g ^ 2 - 10 * g + 3) / (3 * (1 - g)) := by
        field_simp [ne_of_gt h1mg_pos]; ring
      rw [hrew]
      refine div_pos ?_ (by linarith)
      have hdiff : (6 * g ^ 2 - 10 * g + 3) - (6 * (382 / 1000 : ℝ) ^ 2 - 10 * (382 / 1000) + 3) =
          (382 / 1000 - g) * (10 - 6 * (g + 382 / 1000)) := by ring
      have hval : (0 : ℝ) < 6 * (382 / 1000 : ℝ) ^ 2 - 10 * (382 / 1000) + 3 := by norm_num
      have hprod_pos : 0 < (382 / 1000 - g) * (10 - 6 * (g + 382 / 1000)) :=
        mul_pos (by linarith) (by linarith)
      linarith
    linarith
  rw [← hmain] at hrhs_pos
  exact pos_of_mul_pos_right hrhs_pos (by positivity)

/-! ### Step 3: Separation Inequalities for Winding Number Bound -/

/-- Upper height threshold `M0 = 2 * extB N (4 * h)` separating the tail `[4h, π]` from `[h, 3h]`. -/
noncomputable def extM0 (N : ℕ) : ℝ :=
  2 * extB N (4 * (Real.pi / ((N + 2 : ℕ) : ℝ)))

theorem ext_separation_bounds {N : ℕ} (hN : 3 ≤ N) :
    let h : ℝ := Real.pi / ((N + 2 : ℕ) : ℝ)
    (∀ t ∈ Set.Icc (4 * h) Real.pi, extY N t ≤ extM0 N) ∧
    (∀ t ∈ Set.Icc h (3 * h), extM0 N < extY N t) ∧
    (0 < extX N h ∧ ∀ t ∈ Set.Icc (0 : ℝ) h, extX N h ≤ extX N t) ∧
    ((∀ t ∈ Set.Ico (3 * h) (4 * h), extX N t < extX N (4 * h)) ∧
      extX N (4 * h) < extX N Real.pi ∧ extX N Real.pi < 0) := by
  intro h
  let m : ℝ := ((N + 2 : ℕ) : ℝ)
  let c : ℝ := Real.cos (2 * h)
  let u : ℝ := 1 - c
  have hm5 : (5 : ℝ) ≤ m := by dsimp only [m]; exact_mod_cast (by omega : 5 ≤ N + 2)
  have hm_pos : 0 < m := by linarith
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h4h_lt : 4 * h < Real.pi := by
    dsimp only [h]; rw [show 4 * (Real.pi / m) = 4 * Real.pi / m by ring, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hu_pos : 0 < u := by
    have hlt : Real.cos (2 * h) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨by linarith, by linarith⟩
        (by linarith)
    dsimp only [u, c]; linarith
  have hB_anti : StrictAntiOn (extB N) (Set.Ioo (2 * h) Real.pi) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    unfold extB
    dsimp only
    have hcot := strictAntiOn_cot_Ioo ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
      ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩ (by linarith : t₁ / 2 < t₂ / 2)
    have hcot2_pos : 0 < Real.cos (t₂ / 2) / Real.sin (t₂ / 2) :=
      div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht₂.1, Real.pi_pos], by linarith [ht₂.2]⟩)
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₂.1]) (by linarith [ht₂.2]))
    have hd1 : 0 < c - Real.cos t₁ := by
      have hlt' : Real.cos t₁ < Real.cos (2 * h) :=
        Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [ht₁.1], le_of_lt ht₁.2⟩ ht₁.1
      dsimp only [c]; linarith
    have hd12 : c - Real.cos t₁ < c - Real.cos t₂ := by
      have hlt' : Real.cos t₂ < Real.cos t₁ :=
        Real.strictAntiOn_cos ⟨by linarith [ht₁.1], le_of_lt ht₁.2⟩
          ⟨by linarith [ht₂.1], le_of_lt ht₂.2⟩ hlt
      linarith
    have hsq1_pos : 0 < (Real.cos t₁ - c) ^ 2 := by nlinarith
    have hsq2_pos : 0 < (Real.cos t₂ - c) ^ 2 := by nlinarith
    have hsq_lt : (Real.cos t₁ - c) ^ 2 < (Real.cos t₂ - c) ^ 2 := by nlinarith
    have hnum_lt : u * (Real.cos (t₂ / 2) / Real.sin (t₂ / 2)) <
        u * (Real.cos (t₁ / 2) / Real.sin (t₁ / 2)) := mul_lt_mul_of_pos_left hcot hu_pos
    have hden_lt : 2 * m * (Real.cos t₁ - c) ^ 2 < 2 * m * (Real.cos t₂ - c) ^ 2 := by nlinarith
    have h1 := div_lt_div_of_pos_right hnum_lt (show 0 < 2 * m * (Real.cos t₂ - c) ^ 2 by positivity)
    have h2 := div_lt_div_of_pos_left (mul_pos hu_pos (lt_trans hcot2_pos hcot))
      (show 0 < 2 * m * (Real.cos t₁ - c) ^ 2 by positivity) hden_lt
    exact lt_trans h1 h2
  have h1 : ∀ t ∈ Set.Icc (4 * h) Real.pi, extY N t ≤ extM0 N := by
    intro t ht
    by_cases htpi : t = Real.pi
    · rw [htpi, extY_pi]
      exact mul_nonneg zero_le_two (le_of_lt (extB_pos hN (by linarith) h4h_lt (by linarith)))
    · have ht_lt : t < Real.pi := lt_of_le_of_ne ht.2 htpi
      rw [(extXY_boundary_formula hN (by linarith [ht.1]) ht_lt (by linarith [ht.1])).2]
      have hB_le : extB N t ≤ extB N (4 * h) := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · exact le_refl _
        · exact le_of_lt (hB_anti ⟨by linarith, h4h_lt⟩ ⟨by linarith, ht_lt⟩ hgt)
      have h1mc : 1 - Real.cos (m * t) ≤ 2 := by linarith [Real.neg_one_le_cos (m * t)]
      have hB_nn : 0 ≤ extB N t :=
        le_of_lt (extB_pos hN (by linarith [ht.1]) ht_lt (by linarith [ht.1]))
      dsimp only [extM0]
      nlinarith
  have h2 : ∀ t ∈ Set.Icc h (3 * h), extM0 N < extY N t := by
    have hY3h : extY N (3 * h) = 2 * extB N (3 * h) := by
      rw [(extXY_boundary_formula hN (by linarith) (by linarith) (by linarith)).2]
      have hm3 : m * (3 * h) = Real.pi + 2 * Real.pi := by
        dsimp only [h]; field_simp [ne_of_gt hm_pos]; ring
      change extB N (3 * h) * (1 - Real.cos (m * (3 * h))) = 2 * extB N (3 * h)
      rw [hm3, Real.cos_add_two_pi, Real.cos_pi]; ring
    have hYh : extY N h = 2 * extB N h := by
      rw [(extXY_boundary_formula hN hh_pos (by linarith) (by linarith)).2]
      have hm1 : m * h = Real.pi := by dsimp only [m, h]; exact mul_div_cancel₀ _ (by positivity)
      change extB N h * (1 - Real.cos (m * h)) = 2 * extB N h
      rw [hm1, Real.cos_pi]; ring
    have hM_lt_3h : extM0 N < extY N (3 * h) := by
      rw [hY3h]; dsimp only [extM0]
      have := hB_anti ⟨by linarith, by linarith⟩ ⟨by linarith, h4h_lt⟩ (by linarith : 3 * h < 4 * h)
      linarith
    have h3h_lt_h : extY N (3 * h) < extY N h := by
      rw [hY3h, hYh]
      suffices extB N (3 * h) < extB N h by linarith
      unfold extB
      dsimp only
      have hcot := strictAntiOn_cot_Ioo ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (by linarith : h / 2 < 3 * h / 2)
      have hcot3_pos : 0 < Real.cos (3 * h / 2) / Real.sin (3 * h / 2) :=
        div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
      have hd_h_pos : 0 < Real.cos h - c := by
        have hlt' : Real.cos (2 * h) < Real.cos h :=
          Real.strictAntiOn_cos ⟨le_of_lt hh_pos, by linarith⟩ ⟨by linarith, by linarith⟩
            (by linarith : h < 2 * h)
        dsimp only [c]; linarith
      have hcos_id : Real.cos h + Real.cos (3 * h) = 2 * c * Real.cos h := by
        have hc1 := Real.cos_sub (2 * h) h
        have hc2 := Real.cos_add (2 * h) h
        rw [show 2 * h - h = h by ring] at hc1
        rw [show 2 * h + h = 3 * h by ring] at hc2
        dsimp only [c]; linarith
      have hc_pos : 0 < c := by
        have h2h_lt2 : 2 * h < Real.pi / 2 := by
          dsimp only [h]; rw [show 2 * (Real.pi / m) = 2 * Real.pi / m by ring,
            div_lt_div_iff₀ hm_pos (by norm_num)]
          nlinarith [Real.pi_pos]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2h_lt2⟩
      have hcosh_lt1 : Real.cos h < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt hh_pos, by linarith⟩ hh_pos
      have hd_lt : Real.cos h - c < c - Real.cos (3 * h) := by nlinarith
      have hsq_h_pos : 0 < (Real.cos h - c) ^ 2 := by nlinarith
      have hsq_3h_pos : 0 < (Real.cos (3 * h) - c) ^ 2 := by nlinarith
      have hsq_lt : (Real.cos h - c) ^ 2 < (Real.cos (3 * h) - c) ^ 2 := by nlinarith
      have hnum_lt : u * (Real.cos (3 * h / 2) / Real.sin (3 * h / 2)) <
          u * (Real.cos (h / 2) / Real.sin (h / 2)) := mul_lt_mul_of_pos_left hcot hu_pos
      have hden_lt : 2 * m * (Real.cos h - c) ^ 2 < 2 * m * (Real.cos (3 * h) - c) ^ 2 := by nlinarith
      have ha := div_lt_div_of_pos_right hnum_lt
        (show 0 < 2 * m * (Real.cos (3 * h) - c) ^ 2 by positivity)
      have hb := div_lt_div_of_pos_left (mul_pos hu_pos (lt_trans hcot3_pos hcot))
        (show 0 < 2 * m * (Real.cos h - c) ^ 2 by positivity) hden_lt
      exact lt_trans ha hb
    obtain ⟨_, _, tmax, htmax_ioo, hmono, hanti⟩ := extY_unimodal hN
    intro t ht
    by_cases ht_le : t ≤ tmax
    · have hle : extY N h ≤ extY N t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · exact le_refl _
        · exact le_of_lt (hmono ⟨le_of_lt hh_pos, le_trans ht.1 ht_le⟩ ⟨by linarith [ht.1], ht_le⟩ hgt)
      linarith
    · push Not at ht_le
      have hle : extY N (3 * h) ≤ extY N t := by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact le_refl _
        · exact le_of_lt (hanti ⟨le_of_lt ht_le, by linarith [ht.2]⟩
            ⟨le_trans (le_of_lt ht_le) ht.2, by linarith⟩ hlt)
      linarith
  have h3 : 0 < extX N h ∧ ∀ t ∈ Set.Icc (0 : ℝ) h, extX N h ≤ extX N t := by
    have hXh_pos : 0 < extX N h := by
      rw [(extXY_boundary_formula hN hh_pos (by linarith) (by linarith)).1]
      have hm1 : m * h = Real.pi := by dsimp only [m, h]; exact mul_div_cancel₀ _ (by positivity)
      change 0 < 1 / (2 * (Real.cos h - c)) + extB N h * Real.sin (m * h)
      rw [hm1, Real.sin_pi, mul_zero, add_zero]
      have hdh : 0 < Real.cos h - c := by
        have hlt' : Real.cos (2 * h) < Real.cos h :=
          Real.strictAntiOn_cos ⟨le_of_lt hh_pos, by linarith⟩ ⟨by linarith, by linarith⟩
            (by linarith : h < 2 * h)
        dsimp only [c]; linarith
      positivity
    refine ⟨hXh_pos, ?_⟩
    have hX_sum : ∀ t : ℝ, extX N t =
        Real.cos t + ∑ j ∈ Finset.Icc 2 N, extremalCoeffs N j * Real.cos ((j : ℝ) * t) := by
      intro t
      unfold extX OMA.S_arxiv_2206_01697.poly
      simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : (Complex.exp ((t : ℂ) * Complex.I)) ^ j =
          Complex.exp ((((j : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    have hX_deriv : ∀ t : ℝ, HasDerivAt (extX N)
        (-Real.sin t + ∑ j ∈ Finset.Icc 2 N,
          extremalCoeffs N j * (-Real.sin ((j : ℝ) * t) * (j : ℝ))) t := by
      intro t
      have hfun : extX N = fun s =>
          Real.cos s + ∑ j ∈ Finset.Icc 2 N, extremalCoeffs N j * Real.cos ((j : ℝ) * s) :=
        funext hX_sum
      rw [hfun]
      refine (Real.hasDerivAt_cos t).fun_add (HasDerivAt.fun_sum fun j _ => ?_)
      exact (hasDerivAt_cos_mul (j : ℝ) t).const_mul (extremalCoeffs N j)
    have hX_anti : AntitoneOn (extX N) (Set.Icc 0 h) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h) (extX_continuous N).continuousOn
        (fun t _ => (hX_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hX_deriv t).deriv]
      have hs0 : 0 ≤ Real.sin t := le_of_lt (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2]))
      have hsum_np : ∑ j ∈ Finset.Icc 2 N,
          extremalCoeffs N j * (-Real.sin ((j : ℝ) * t) * (j : ℝ)) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        have ha := le_of_lt (extremalCoeffs_pos hN (by omega) hj.2)
        have hjt_pos : 0 < (j : ℝ) * t := mul_pos (by exact_mod_cast (by omega : 0 < j)) ht.1
        have hjt_lt : (j : ℝ) * t < Real.pi := by
          have hjN : (j : ℝ) < m := by dsimp only [m]; exact_mod_cast (by omega : j < N + 2)
          have h1 : (j : ℝ) * t < (j : ℝ) * h :=
            mul_lt_mul_of_pos_left ht.2 (by exact_mod_cast (by omega : 0 < j))
          have h2 : (j : ℝ) * h < Real.pi := by
            dsimp only [h]; rw [mul_div_assoc', div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
          linarith
        have hsin_jt := le_of_lt (Real.sin_pos_of_pos_of_lt_pi hjt_pos hjt_lt)
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hpos_prod : 0 ≤ extremalCoeffs N j * (Real.sin ((j : ℝ) * t) * (j : ℝ)) := by positivity
        linarith
      linarith
    intro t ht
    exact hX_anti ht ⟨le_of_lt hh_pos, le_refl h⟩ ht.2
  have h4 : (∀ t ∈ Set.Ico (3 * h) (4 * h), extX N t < extX N (4 * h)) ∧
      extX N (4 * h) < extX N Real.pi ∧ extX N Real.pi < 0 := by
    have hX4h : extX N (4 * h) = 1 / (2 * (Real.cos (4 * h) - c)) := by
      rw [(extXY_boundary_formula hN (by linarith) h4h_lt (by linarith)).1]
      have hm4 : m * (4 * h) = ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
        dsimp only [h]; field_simp [ne_of_gt hm_pos]; ring
      change 1 / (2 * (Real.cos (4 * h) - c)) + extB N (4 * h) * Real.sin (m * (4 * h)) = _
      rw [hm4, sin_nat_mul_two_pi, mul_zero, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      rw [(extXY_boundary_formula hN (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])).1,
        hX4h]
      have hsin_np : Real.sin (m * t) ≤ 0 := by
        have hmh : m * h = Real.pi := by dsimp only [m, h]; exact mul_div_cancel₀ _ (by positivity)
        have h1 : 3 * Real.pi ≤ m * t := by
          have : m * (3 * h) ≤ m * t := mul_le_mul_of_nonneg_left ht.1 (le_of_lt hm_pos)
          have hm3 : m * (3 * h) = 3 * Real.pi := by linear_combination 3 * hmh
          linarith
        have h2 : m * t < 4 * Real.pi := by
          have : m * t < m * (4 * h) := mul_lt_mul_of_pos_left ht.2 hm_pos
          have hm4 : m * (4 * h) = 4 * Real.pi := by linear_combination 4 * hmh
          linarith
        have hshift : Real.sin (m * t) = -Real.sin (m * t - 3 * Real.pi) := by
          have := Real.sin_add_pi (m * t - 3 * Real.pi)
          have hrew : (m * t - 3 * Real.pi) + Real.pi = m * t - 2 * Real.pi := by ring
          rw [hrew, Real.sin_sub_two_pi] at this
          linarith
        rw [hshift]
        have hnn : 0 ≤ Real.sin (m * t - 3 * Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      have hB_nn : 0 ≤ extB N t :=
        le_of_lt (extB_pos hN (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1]))
      have hprod_np : extB N t * Real.sin (m * t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hB_nn hsin_np
      have hd1 : Real.cos t - c < 0 := by
        have hlt' : Real.cos t < Real.cos (2 * h) :=
          Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
            (by linarith [ht.1])
        dsimp only [c]; linarith
      have hd2 : Real.cos (4 * h) - c < Real.cos t - c := by
        have hlt' : Real.cos (4 * h) < Real.cos t :=
          Real.strictAntiOn_cos ⟨by linarith [ht.1], by linarith [ht.2]⟩
            ⟨by linarith, le_of_lt h4h_lt⟩ ht.2
        linarith
      have hfrac : 1 / (2 * (Real.cos t - c)) < 1 / (2 * (Real.cos (4 * h) - c)) := by
        have hpos1 : 0 < c - Real.cos t := by linarith
        have hpos2 : c - Real.cos t < c - Real.cos (4 * h) := by linarith
        have h1 : 1 / (2 * (c - Real.cos (4 * h))) < 1 / (2 * (c - Real.cos t)) :=
          div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
        have hr1 : 1 / (2 * (Real.cos t - c)) = -(1 / (2 * (c - Real.cos t))) := by
          field_simp [ne_of_lt hd1, ne_of_gt hpos1]; ring
        have hr2 : 1 / (2 * (Real.cos (4 * h) - c)) = -(1 / (2 * (c - Real.cos (4 * h)))) := by
          field_simp [show Real.cos (4 * h) - c ≠ 0 by linarith, show c - Real.cos (4 * h) ≠ 0 by linarith]; ring
        linarith
      linarith
    · exact extX_strictMono_tail hN ⟨le_refl _, le_of_lt h4h_lt⟩ ⟨le_of_lt h4h_lt, le_refl _⟩ h4h_lt
    · rw [extX_pi hN]
      linarith [koebeConst_pos (m := N + 2) (by omega)]
  exact ⟨h1, h2, h3, h4⟩
end

section
open scoped BigOperators

/-! ### Part 1: Complex Derivative & Elementary Argument Principle -/

lemma hasDerivAt_comp_real_complex {g : ℂ → ℂ} {f : ℝ → ℂ} {g' f' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' (f t)) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => g (f s)) (f' * g') t := by
  have h := ((hg.hasFDerivAt.restrictScalars ℝ).comp t hf.hasFDerivAt).hasDerivAt
  exact h.congr_deriv (by simp [ContinuousLinearMap.comp_apply])

lemma hasDerivAt_exp_ofReal_mul_I (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasDerivAt
    simpa using h0.mul_const Complex.I
  exact (hasDerivAt_comp_real_complex (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)) h1)

lemma hasDerivAt_exp_neg_ofReal_mul_I (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (((-s : ℝ) : ℂ) * Complex.I))
      (-Complex.I * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((-s : ℝ) : ℂ) * Complex.I) (-Complex.I) t := by
    have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasDerivAt
    have hneg : HasDerivAt (fun s : ℝ => ((-s : ℝ) : ℂ)) (-1 : ℂ) t := by
      have h' : HasDerivAt (fun s : ℝ => -(s : ℂ)) (-1 : ℂ) t := h0.fun_neg
      simpa [Complex.ofReal_neg] using h'
    simpa using hneg.mul_const Complex.I
  exact hasDerivAt_comp_real_complex (Complex.hasDerivAt_exp (((-t : ℝ) : ℂ) * Complex.I)) h1

lemma exp_pi_mul_I_eq : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 :=
  Complex.exp_pi_mul_I

lemma exp_neg_pi_mul_I_eq : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma single_root_winding_lt {r : ℂ} (hr : ‖r‖ < 1) :
    ∫ t in (-Real.pi)..Real.pi,
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
        (Complex.exp ((t : ℂ) * Complex.I) - r) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let G : ℝ → ℂ := fun t =>
    Complex.I * (t : ℂ) + Complex.log (1 - r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I))
  have hne : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) - r ≠ 0 := by
    intro t heq
    have h1 : Complex.exp ((t : ℂ) * Complex.I) = r := sub_eq_zero.mp heq
    have h2 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [h1] at h2
    linarith
  have hderiv : ∀ t : ℝ, HasDerivAt G
      ((Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
        (Complex.exp ((t : ℂ) * Complex.I) - r)) t := by
    intro t
    have hre : 0 < (1 - r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).re := by
      have hnorm : ‖r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)‖ < 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr
      have hre_le : (r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)).re ≤
          ‖r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)‖ := Complex.re_le_norm _
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
      simpa using h0.const_mul Complex.I
    have h2 : HasDerivAt (fun s : ℝ => 1 - r * Complex.exp (((-s : ℝ) : ℂ) * Complex.I))
        (Complex.I * r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) t := by
      have hm := (hasDerivAt_exp_neg_ofReal_mul_I t).const_mul r
      exact ((hasDerivAt_const t (1 : ℂ)).fun_sub hm).congr_deriv (by ring)
    have h3 : HasDerivAt
        (fun s : ℝ => Complex.log (1 - r * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)))
        ((Complex.I * r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) *
          (1 - r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I))⁻¹) t :=
      hasDerivAt_comp_real_complex (Complex.hasDerivAt_log (Or.inl hre)) h2
    refine (h1.fun_add h3).congr_deriv ?_
    have hexp_mul : Complex.exp ((t : ℂ) * Complex.I) *
        Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp [Complex.ofReal_neg]
    have hfac : Complex.exp ((t : ℂ) * Complex.I) *
        (1 - r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((t : ℂ) * Complex.I) - r := by
      calc
        Complex.exp ((t : ℂ) * Complex.I) * (1 - r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I))
          = Complex.exp ((t : ℂ) * Complex.I) -
              r * (Complex.exp ((t : ℂ) * Complex.I) *
                Complex.exp (((-t : ℝ) : ℂ) * Complex.I)) := by ring
        _ = Complex.exp ((t : ℂ) * Complex.I) - r := by rw [hexp_mul, mul_one]
    have h1mr_ne : 1 - r * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac
      exact hne t hfac.symm
    have hden_ne := hne t
    rw [← hfac]
    have hexp_ne : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    generalize Complex.exp (((-t : ℝ) : ℂ) * Complex.I) = w at h1mr_ne ⊢
    field_simp [h1mr_ne, hexp_ne]
    ring
  have hcont : Continuous (fun t : ℝ =>
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
        (Complex.exp ((t : ℂ) * Complex.I) - r)) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).div
      ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  dsimp only [G]
  rw [neg_neg, exp_neg_pi_mul_I_eq, exp_pi_mul_I_eq, Complex.ofReal_neg]
  ring

lemma single_root_winding_gt {r : ℂ} (hr : 1 < ‖r‖) :
    ∫ t in (-Real.pi)..Real.pi,
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
        (Complex.exp ((t : ℂ) * Complex.I) - r) = 0 := by
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hr; linarith
  let F : ℝ → ℂ := fun t => Complex.log (1 - Complex.exp ((t : ℂ) * Complex.I) / r)
  have hne : ∀ t : ℝ, Complex.exp ((t : ℂ) * Complex.I) - r ≠ 0 := by
    intro t heq
    have h1 : Complex.exp ((t : ℂ) * Complex.I) = r := sub_eq_zero.mp heq
    have h2 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [h1] at h2
    linarith
  have hderiv : ∀ t : ℝ, HasDerivAt F
      ((Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
        (Complex.exp ((t : ℂ) * Complex.I) - r)) t := by
    intro t
    have hre : 0 < (1 - Complex.exp ((t : ℂ) * Complex.I) / r).re := by
      have hnorm : ‖Complex.exp ((t : ℂ) * Complex.I) / r‖ < 1 := by
        rw [norm_div, Complex.norm_exp_ofReal_mul_I, div_lt_one (by linarith)]
        exact hr
      have hre_le : (Complex.exp ((t : ℂ) * Complex.I) / r).re ≤
          ‖Complex.exp ((t : ℂ) * Complex.I) / r‖ := Complex.re_le_norm _
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 - Complex.exp ((s : ℂ) * Complex.I) / r)
        (-(Complex.I * Complex.exp ((t : ℂ) * Complex.I) / r)) t := by
      have hd := (hasDerivAt_exp_ofReal_mul_I t).div_const r
      exact ((hasDerivAt_const t (1 : ℂ)).fun_sub hd).congr_deriv (by ring)
    have h2 : HasDerivAt F
        ((-(Complex.I * Complex.exp ((t : ℂ) * Complex.I) / r)) *
          (1 - Complex.exp ((t : ℂ) * Complex.I) / r)⁻¹) t :=
      hasDerivAt_comp_real_complex (Complex.hasDerivAt_log (Or.inl hre)) h1
    refine h2.congr_deriv ?_
    have h1m_ne : 1 - Complex.exp ((t : ℂ) * Complex.I) / r ≠ 0 := by
      intro h0
      have hre0 : (1 - Complex.exp ((t : ℂ) * Complex.I) / r).re = 0 := by rw [h0]; rfl
      linarith
    have hden_ne := hne t
    generalize Complex.exp ((t : ℂ) * Complex.I) = z at h1m_ne hden_ne ⊢
    have hrew : 1 - z / r = -(z - r) / r := by field_simp [hr_ne]; ring
    rw [hrew]
    field_simp [hr_ne, hden_ne]
  have hcont : Continuous (fun t : ℝ =>
      (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
        (Complex.exp ((t : ℂ) * Complex.I) - r)) :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).div
      ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  simp only [F, exp_pi_mul_I_eq, exp_neg_pi_mul_I_eq, sub_self]

lemma poly_factor_roots : ∀ (n : ℕ) (q : Polynomial ℂ), q ≠ 0 → q.natDegree ≤ n →
    ∃ (a : ℂ) (s : Multiset ℂ), a ≠ 0 ∧
      q = Polynomial.C a * (s.map (fun r => Polynomial.X - Polynomial.C r)).prod
  | 0, q, hq, hdeg => by
    have hdeg0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    refine ⟨q.coeff 0, 0, ?_, ?_⟩
    · intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
    · conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      simp
  | n + 1, q, hq, hdeg => by
    by_cases h0 : q.natDegree = 0
    · exact poly_factor_roots 0 q hq (le_of_eq h0)
    · have hdeg_ne : q.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hq]
        exact_mod_cast h0
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_ne
      obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hr
      have hq₁_ne : q₁ ≠ 0 := by
        intro hz; rw [hz, mul_zero] at hq₁; exact hq hq₁
      have hlin_ne : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero r
      have hdeg_eq : q.natDegree = 1 + q₁.natDegree := by
        rw [hq₁, Polynomial.natDegree_mul hlin_ne hq₁_ne, Polynomial.natDegree_X_sub_C]
      obtain ⟨a, s, ha, hfac⟩ := poly_factor_roots n q₁ hq₁_ne (by omega)
      refine ⟨a, r ::ₘ s, ha, ?_⟩
      rw [hq₁, hfac, Multiset.map_cons, Multiset.prod_cons]
      ring

lemma poly_logDeriv_eq_sum (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    ∀ (s : Multiset ℂ), (∀ r ∈ s, z ≠ r) →
      let q := Polynomial.C a * (s.map (fun r => Polynomial.X - Polynomial.C r)).prod
      q.eval z ≠ 0 ∧
        (Polynomial.derivative q).eval z / q.eval z = (s.map (fun r => (z - r)⁻¹)).sum := by
  intro s
  induction s using Multiset.induction with
  | empty =>
    intro _
    simp [ha]
  | cons r s ih =>
    intro hne
    have hzr : z - r ≠ 0 := sub_ne_zero.mpr (hne r (Multiset.mem_cons_self r s))
    have ih' := ih (fun c hc => hne c (Multiset.mem_cons_of_mem hc))
    dsimp only at ih' ⊢
    set q₀ := Polynomial.C a * (s.map (fun c => Polynomial.X - Polynomial.C c)).prod
    have hq_eq : Polynomial.C a * ((r ::ₘ s).map (fun c => Polynomial.X - Polynomial.C c)).prod =
        (Polynomial.X - Polynomial.C r) * q₀ := by
      simp only [q₀, Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hq_eq]
    have heval : ((Polynomial.X - Polynomial.C r) * q₀).eval z = (z - r) * q₀.eval z := by
      simp
    have hne_prod : ((Polynomial.X - Polynomial.C r) * q₀).eval z ≠ 0 := by
      rw [heval]
      exact mul_ne_zero hzr ih'.1
    refine ⟨hne_prod, ?_⟩
    have hder : (Polynomial.derivative ((Polynomial.X - Polynomial.C r) * q₀)).eval z =
        q₀.eval z + (z - r) * (Polynomial.derivative q₀).eval z := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
      simp
    rw [hder, heval, Multiset.map_cons, Multiset.sum_cons, ← ih'.2]
    have hq0_ne : q₀.eval z ≠ 0 := ih'.1
    field_simp [hzr, hq0_ne]

lemma poly_winding_eq_card_roots {p : Polynomial ℂ} {w a : ℂ} {s : Multiset ℂ}
    (ha : a ≠ 0)
    (hfac : p - Polynomial.C w =
      Polynomial.C a * (s.map (fun r => Polynomial.X - Polynomial.C r)).prod)
    (hw : ∀ t : ℝ, p.eval (Complex.exp ((t : ℂ) * Complex.I)) - w ≠ 0) :
    let γ : ℝ → ℂ := fun t => p.eval (Complex.exp ((t : ℂ) * Complex.I)) - w
    let γ' : ℝ → ℂ := fun t => Complex.I * Complex.exp ((t : ℂ) * Complex.I) *
      (Polynomial.derivative p).eval (Complex.exp ((t : ℂ) * Complex.I))
    (∫ t in (-Real.pi)..Real.pi, γ' t / γ t).im =
      ((s.filter (fun r => ‖r‖ < 1)).card : ℝ) * (2 * Real.pi) := by
  intro γ γ'
  have hnorm_ne : ∀ r ∈ s, ‖r‖ ≠ 1 := by
    intro r hr h1
    have hr_ne : r ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; norm_num at h1
    have hr_exp : r = Complex.exp ((r.arg : ℂ) * Complex.I) := by
      have hre : r.re = Real.cos r.arg := by
        have := Complex.cos_arg hr_ne; rw [h1, div_one] at this; exact this.symm
      have him : r.im = Real.sin r.arg := by
        have := Complex.sin_arg r; rw [h1, div_one] at this; exact this.symm
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, hre]
      · rw [Complex.exp_ofReal_mul_I_im, him]
    have hzero : (p - Polynomial.C w).eval r = 0 := by
      rw [hfac, Polynomial.eval_mul, Polynomial.eval_multiset_prod]
      have hmem : (0 : ℂ) ∈ (s.map (fun c => Polynomial.X - Polynomial.C c)).map
          (Polynomial.eval r) := by
        rw [Multiset.mem_map]
        refine ⟨Polynomial.X - Polynomial.C r, Multiset.mem_map_of_mem _ hr, by simp⟩
      rw [Multiset.prod_eq_zero hmem, mul_zero]
    rw [Polynomial.eval_sub, Polynomial.eval_C, hr_exp] at hzero
    exact hw r.arg hzero
  have hintegrand : ∀ t : ℝ,
      γ' t / γ t = (s.map (fun r =>
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
          (Complex.exp ((t : ℂ) * Complex.I) - r))).sum := by
    intro t
    have hz_ne : ∀ r ∈ s, Complex.exp ((t : ℂ) * Complex.I) ≠ r := by
      intro r hr heq
      have := hnorm_ne r hr
      rw [← heq, Complex.norm_exp_ofReal_mul_I] at this
      exact this rfl
    have hlog := (poly_logDeriv_eq_sum a ha (Complex.exp ((t : ℂ) * Complex.I)) s hz_ne).2
    rw [← hfac] at hlog
    have hder_eq : Polynomial.derivative (p - Polynomial.C w) = Polynomial.derivative p := by
      simp
    rw [hder_eq, Polynomial.eval_sub, Polynomial.eval_C] at hlog
    change (Complex.I * Complex.exp ((t : ℂ) * Complex.I) *
        (Polynomial.derivative p).eval (Complex.exp ((t : ℂ) * Complex.I))) /
        (p.eval (Complex.exp ((t : ℂ) * Complex.I)) - w) = _
    have hmul_sum : ∀ (c : ℂ) (m : Multiset ℂ), c * m.sum = (m.map (fun x => c * x)).sum := by
      intro c m
      induction m using Multiset.induction with
      | empty => simp
      | cons x m ihm => simp [mul_add, ihm]
    rw [mul_div_assoc, hlog, hmul_sum]
    congr 1
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [div_eq_mul_inv]
  have hint_sum : ∀ (u : Multiset ℂ), (∀ r ∈ u, ‖r‖ ≠ 1) →
      ∫ t in (-Real.pi)..Real.pi,
        (u.map (fun r =>
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
            (Complex.exp ((t : ℂ) * Complex.I) - r))).sum =
      ((u.filter (fun r => ‖r‖ < 1)).card : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    intro u
    induction u using Multiset.induction with
    | empty =>
      intro _
      simp
    | cons r u ih =>
      intro hne_u
      have hr_ne1 : ‖r‖ ≠ 1 := hne_u r (Multiset.mem_cons_self r u)
      have hu_ne1 : ∀ c ∈ u, ‖c‖ ≠ 1 := fun c hc => hne_u c (Multiset.mem_cons_of_mem hc)
      have hcont_term : ∀ c : ℂ, ‖c‖ ≠ 1 →
          Continuous (fun t : ℝ =>
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
              (Complex.exp ((t : ℂ) * Complex.I) - c)) := by
        intro c hc
        refine (continuous_const.mul (Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const))).div
          ((Complex.continuous_exp.comp
            (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const) ?_
        intro t heq
        have h1 : Complex.exp ((t : ℂ) * Complex.I) = c := sub_eq_zero.mp heq
        have h2 : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
        rw [h1] at h2
        exact hc h2
      have hcont_sum : ∀ (v : Multiset ℂ), (∀ c ∈ v, ‖c‖ ≠ 1) →
          Continuous (fun t : ℝ =>
            (v.map (fun c =>
              (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
                (Complex.exp ((t : ℂ) * Complex.I) - c))).sum) := by
        intro v
        induction v using Multiset.induction with
        | empty => intro _; simpa using continuous_const
        | cons c v ihv =>
          intro hv
          have h1 := hcont_term c (hv c (Multiset.mem_cons_self c v))
          have h2 := ihv (fun d hd => hv d (Multiset.mem_cons_of_mem hd))
          have hfun : (fun t : ℝ =>
              ((c ::ₘ v).map (fun d =>
                (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
                  (Complex.exp ((t : ℂ) * Complex.I) - d))).sum) =
              fun t : ℝ =>
                ((Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
                  (Complex.exp ((t : ℂ) * Complex.I) - c)) +
                (v.map (fun d =>
                  (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
                    (Complex.exp ((t : ℂ) * Complex.I) - d))).sum := by
            funext t; simp [Multiset.map_cons, Multiset.sum_cons]
          rw [hfun]
          exact h1.add h2
      have hsplit : (fun t : ℝ =>
          ((r ::ₘ u).map (fun c =>
            (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
              (Complex.exp ((t : ℂ) * Complex.I) - c))).sum) =
          fun t : ℝ =>
            ((Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
              (Complex.exp ((t : ℂ) * Complex.I) - r)) +
            (u.map (fun c =>
              (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
                (Complex.exp ((t : ℂ) * Complex.I) - c))).sum := by
        funext t
        simp [Multiset.map_cons, Multiset.sum_cons]
      rw [hsplit, intervalIntegral.integral_add
        ((hcont_term r hr_ne1).intervalIntegrable _ _)
        ((hcont_sum u hu_ne1).intervalIntegrable _ _), ih hu_ne1]
      rcases lt_or_gt_of_ne hr_ne1 with hlt | hgt
      · rw [single_root_winding_lt hlt]
        simp only [Multiset.filter_cons, hlt, if_true, Multiset.card_add, Multiset.card_singleton]
        push_cast
        ring
      · have hnot : ¬ (‖r‖ < 1) := not_lt.mpr (le_of_lt hgt)
        rw [single_root_winding_gt hgt]
        simp only [Multiset.filter_cons, hnot, if_false, zero_add]
  have hint_eq : ∫ t in (-Real.pi)..Real.pi, γ' t / γ t =
      ((s.filter (fun r => ‖r‖ < 1)).card : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [show (fun t : ℝ => γ' t / γ t) = (fun t : ℝ =>
      (s.map (fun r =>
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) /
          (Complex.exp ((t : ℂ) * Complex.I) - r))).sum) from funext hintegrand]
    exact hint_sum s hnorm_ne
  rw [hint_eq]
  simp [mul_assoc]

/-! ### Part 2: Complex Argument Shifts & Open-Half-Plane Winding Delta Lemmas -/

lemma arg_eq_of_eq_norm_mul_exp {z : ℂ} (hz : z ≠ 0) {θ : ℝ}
    (hθ1 : -Real.pi < θ) (hθ2 : θ ≤ Real.pi)
    (heq : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    z.arg = θ := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hcos_z : Real.cos z.arg = z.re / ‖z‖ := Complex.cos_arg hz
  have hsin_z : Real.sin z.arg = z.im / ‖z‖ := Complex.sin_arg z
  have hcos_θ : Real.cos θ = z.re / ‖z‖ := by
    have hre := congrArg Complex.re heq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re] at hre
    rw [hre]; field_simp [ne_of_gt hnorm_pos]
  have hsin_θ : Real.sin θ = z.im / ‖z‖ := by
    have him := congrArg Complex.im heq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im] at him
    rw [him]; field_simp [ne_of_gt hnorm_pos]
  have hcos_diff : Real.cos (z.arg - θ) = 1 := by
    rw [Real.cos_sub, hcos_z, hcos_θ, hsin_z, hsin_θ]
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    field_simp [ne_of_gt hnorm_pos]
    linarith
  have hlt1 : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have hle2 : z.arg ≤ Real.pi := Complex.arg_le_pi z
  have hlt_2pi : |z.arg - θ| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcos_lt_one : ∀ x : ℝ, 0 < x → x < 2 * Real.pi → Real.cos x < 1 := by
    intro x hx0 hx2
    by_cases hpi : x ≤ Real.pi
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hx0, hpi⟩ hx0
    · push Not at hpi
      have hrew : Real.cos x = Real.cos (2 * Real.pi - x) := by
        rw [Real.cos_two_pi_sub]
      rw [hrew, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, le_of_lt Real.pi_pos⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  by_contra hne
  have habs_pos : 0 < |z.arg - θ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hcos_abs : Real.cos |z.arg - θ| = 1 := by
    rcases le_or_gt 0 (z.arg - θ) with hnn | hneg
    · rw [abs_of_nonneg hnn]; exact hcos_diff
    · rw [abs_of_neg hneg, Real.cos_neg]; exact hcos_diff
  linarith [hcos_lt_one |z.arg - θ| habs_pos hlt_2pi]

lemma eq_norm_mul_exp_arg (z : ℂ) :
    z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Complex.cos_arg hz]
      field_simp [ne_of_gt hnorm_pos]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Complex.sin_arg]
      field_simp [ne_of_gt hnorm_pos]

lemma arg_pos_and_lt_pi_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    0 < u.arg ∧ u.arg < Real.pi := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hu; linarith
  have hsin : 0 < Real.sin u.arg := by
    rw [Complex.sin_arg]; exact div_pos hu (norm_pos_iff.mpr hu_ne)
  have hlt1 := Complex.neg_pi_lt_arg u
  have hle2 := Complex.arg_le_pi u
  constructor
  · by_contra hle
    push Not at hle
    have hnp : Real.sin u.arg ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -u.arg) (by linarith)
      rw [Real.sin_neg] at this; linarith
    linarith
  · by_contra hge
    push Not at hge
    have heq : u.arg = Real.pi := le_antisymm hle2 hge
    rw [heq, Real.sin_pi] at hsin
    linarith

lemma arg_neg_of_im_neg {u : ℂ} (hu : u.im < 0) :
    -Real.pi < u.arg ∧ u.arg < 0 := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hu; linarith
  have hsin : Real.sin u.arg < 0 := by
    rw [Complex.sin_arg]; exact div_neg_of_neg_of_pos hu (norm_pos_iff.mpr hu_ne)
  have hlt1 := Complex.neg_pi_lt_arg u
  have hle2 := Complex.arg_le_pi u
  refine ⟨hlt1, ?_⟩
  by_contra hge
  push Not at hge
  have hnn : 0 ≤ Real.sin u.arg := Real.sin_nonneg_of_nonneg_of_le_pi hge hle2
  linarith

lemma arg_neg_I_mul_of_im_pos {u : ℂ} (hu : 0 < u.im) :
    (-Complex.I * u).arg = u.arg - Real.pi / 2 := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hu; linarith
  have hbounds := arg_pos_and_lt_pi_of_im_pos hu
  refine arg_eq_of_eq_norm_mul_exp (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hu_ne)
    (by linarith) (by linarith) ?_
  have hnorm : ‖-Complex.I * u‖ = ‖u‖ := by simp
  rw [hnorm]
  have hexp_half : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I]
    simp
  calc
    -Complex.I * u
      = -Complex.I * ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) := by
          conv_lhs => rw [eq_norm_mul_exp_arg u]
    _ = (‖u‖ : ℂ) * (Complex.exp ((u.arg : ℂ) * Complex.I) *
          Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)) := by
          rw [hexp_half]; ring
    _ = (‖u‖ : ℂ) * Complex.exp (((u.arg - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring

lemma arg_I_mul_of_im_neg {u : ℂ} (hu : u.im < 0) :
    (Complex.I * u).arg = u.arg + Real.pi / 2 := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at hu; linarith
  have hbounds := arg_neg_of_im_neg hu
  refine arg_eq_of_eq_norm_mul_exp (mul_ne_zero Complex.I_ne_zero hu_ne)
    (by linarith) (by linarith) ?_
  have hnorm : ‖Complex.I * u‖ = ‖u‖ := by simp
  rw [hnorm]
  have hexp_half : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    simp
  calc
    Complex.I * u
      = Complex.I * ((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) := by
          conv_lhs => rw [eq_norm_mul_exp_arg u]
    _ = (‖u‖ : ℂ) * (Complex.exp ((u.arg : ℂ) * Complex.I) *
          Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
          rw [hexp_half]; ring
    _ = (‖u‖ : ℂ) * Complex.exp (((u.arg + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring

lemma arg_neg_of_re_neg_im_pos {u : ℂ} (hre : u.re < 0) (him : 0 < u.im) :
    (-u).arg = u.arg - Real.pi := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at him; linarith
  have hbounds := arg_pos_and_lt_pi_of_im_pos him
  have hcos : Real.cos u.arg < 0 := by
    rw [Complex.cos_arg hu_ne]; exact div_neg_of_neg_of_pos hre (norm_pos_iff.mpr hu_ne)
  have hgt_half : Real.pi / 2 < u.arg := by
    by_contra hle; push Not at hle
    have := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hbounds.1, Real.pi_pos], hle⟩
    linarith
  refine arg_eq_of_eq_norm_mul_exp (neg_ne_zero.mpr hu_ne) (by linarith) (by linarith) ?_
  rw [norm_neg]
  calc
    -u = -((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) := by
          conv_lhs => rw [eq_norm_mul_exp_arg u]
    _ = (‖u‖ : ℂ) * (Complex.exp ((u.arg : ℂ) * Complex.I) *
          Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I)) := by
          rw [exp_neg_pi_mul_I_eq]; ring
    _ = (‖u‖ : ℂ) * Complex.exp (((u.arg - Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring

lemma arg_neg_of_re_neg_im_neg {u : ℂ} (hre : u.re < 0) (him : u.im < 0) :
    (-u).arg = u.arg + Real.pi := by
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, Complex.zero_im] at him; linarith
  have hbounds := arg_neg_of_im_neg him
  have hcos : Real.cos u.arg < 0 := by
    rw [Complex.cos_arg hu_ne]; exact div_neg_of_neg_of_pos hre (norm_pos_iff.mpr hu_ne)
  have hlt_neg_half : u.arg < -(Real.pi / 2) := by
    by_contra hge; push Not at hge
    have := Real.cos_nonneg_of_mem_Icc ⟨hge, by linarith [hbounds.2, Real.pi_pos]⟩
    linarith
  refine arg_eq_of_eq_norm_mul_exp (neg_ne_zero.mpr hu_ne) (by linarith) (by linarith) ?_
  rw [norm_neg]
  calc
    -u = -((‖u‖ : ℂ) * Complex.exp ((u.arg : ℂ) * Complex.I)) := by
          conv_lhs => rw [eq_norm_mul_exp_arg u]
    _ = (‖u‖ : ℂ) * (Complex.exp ((u.arg : ℂ) * Complex.I) *
          Complex.exp ((Real.pi : ℂ) * Complex.I)) := by
          rw [exp_pi_mul_I_eq]; ring
    _ = (‖u‖ : ℂ) * Complex.exp (((u.arg + Real.pi : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Net winding jump over `[a, b]` beyond the principal-argument difference `arg(γ b) - arg(γ a)`. -/
noncomputable def windDelta (γ γ' : ℝ → ℂ) (a b : ℝ) : ℝ :=
  (∫ t in a..b, γ' t / γ t).im - ((γ b).arg - (γ a).arg)

lemma windDelta_add {γ γ' : ℝ → ℂ} {a b c : ℝ}
    (h1 : IntervalIntegrable (fun t => γ' t / γ t) MeasureTheory.volume a b)
    (h2 : IntervalIntegrable (fun t => γ' t / γ t) MeasureTheory.volume b c) :
    windDelta γ γ' a b + windDelta γ γ' b c = windDelta γ γ' a c := by
  unfold windDelta
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have him := congrArg Complex.im hadd
  rw [Complex.add_im] at him
  linarith

lemma windDelta_eq_of_mul_re_pos {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (c : ℂ) (hc : c ≠ 0)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < (c * γ t).re) :
    (∫ t in a..b, γ' t / γ t).im = (c * γ b).arg - (c * γ a).arg := by
  have huicc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hγ_ne : ∀ t ∈ Set.Icc a b, γ t ≠ 0 := by
    intro t ht h0
    have := hpos t ht
    rw [h0, mul_zero, Complex.zero_re] at this
    linarith
  have hcontγ : ContinuousOn γ (Set.Icc a b) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t => γ' t / γ t) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huicc]
    exact hcont'.div hcontγ hγ_ne
  have hlog_deriv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s => Complex.log (c * γ s)) (γ' t / γ t) t := by
    intro t ht
    rw [huicc] at ht
    have hmul : HasDerivAt (fun s => c * γ s) (c * γ' t) t := (hderiv t ht).const_mul c
    have hlog := hasDerivAt_comp_real_complex (g := Complex.log) (f := fun s => c * γ s)
      (Complex.hasDerivAt_log (z := c * γ t) (Or.inl (hpos t ht))) hmul
    refine hlog.congr_deriv ?_
    have hne := hγ_ne t ht
    field_simp [hc, hne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_deriv hint
  have him := congrArg Complex.im hftc
  rw [Complex.sub_im, Complex.log_im, Complex.log_im] at him
  exact him

lemma windDelta_eq_zero_of_re_pos {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < (γ t).re) :
    windDelta γ γ' a b = 0 := by
  have h := windDelta_eq_of_mul_re_pos hab (1 : ℂ) one_ne_zero hderiv hcont' (by simpa using hpos)
  simp only [one_mul] at h
  unfold windDelta; linarith

lemma windDelta_eq_zero_of_im_pos {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hpos : ∀ t ∈ Set.Icc a b, 0 < (γ t).im) :
    windDelta γ γ' a b = 0 := by
  have hmul_pos : ∀ t ∈ Set.Icc a b, 0 < (-Complex.I * γ t).re := by
    intro t ht; simpa using hpos t ht
  have h := windDelta_eq_of_mul_re_pos hab (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
    hderiv hcont' hmul_pos
  rw [arg_neg_I_mul_of_im_pos (hpos b ⟨hab, le_refl b⟩),
    arg_neg_I_mul_of_im_pos (hpos a ⟨le_refl a, hab⟩)] at h
  unfold windDelta; linarith

lemma windDelta_eq_zero_of_im_neg {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Icc a b, (γ t).im < 0) :
    windDelta γ γ' a b = 0 := by
  have hmul_pos : ∀ t ∈ Set.Icc a b, 0 < (Complex.I * γ t).re := by
    intro t ht; simp; linarith [hneg t ht]
  have h := windDelta_eq_of_mul_re_pos hab Complex.I Complex.I_ne_zero hderiv hcont' hmul_pos
  rw [arg_I_mul_of_im_neg (hneg b ⟨hab, le_refl b⟩),
    arg_I_mul_of_im_neg (hneg a ⟨le_refl a, hab⟩)] at h
  unfold windDelta; linarith

lemma windDelta_le_two_pi_of_re_neg {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Icc a b, (γ t).re < 0)
    (ha_im : (γ a).im ≠ 0) (hb_im : (γ b).im ≠ 0) :
    windDelta γ γ' a b ≤ 2 * Real.pi := by
  have hmul_pos : ∀ t ∈ Set.Icc a b, 0 < ((-1 : ℂ) * γ t).re := by
    intro t ht; simp; linarith [hneg t ht]
  have h := windDelta_eq_of_mul_re_pos hab (-1 : ℂ) (by norm_num) hderiv hcont' hmul_pos
  simp only [neg_one_mul] at h
  unfold windDelta
  rcases lt_or_gt_of_ne ha_im with ha1 | ha2 <;> rcases lt_or_gt_of_ne hb_im with hb1 | hb2
  · rw [arg_neg_of_re_neg_im_neg (hneg b ⟨hab, le_refl b⟩) hb1,
      arg_neg_of_re_neg_im_neg (hneg a ⟨le_refl a, hab⟩) ha1] at h
    linarith [Real.pi_pos]
  · rw [arg_neg_of_re_neg_im_pos (hneg b ⟨hab, le_refl b⟩) hb2,
      arg_neg_of_re_neg_im_neg (hneg a ⟨le_refl a, hab⟩) ha1] at h
    linarith [Real.pi_pos]
  · rw [arg_neg_of_re_neg_im_neg (hneg b ⟨hab, le_refl b⟩) hb1,
      arg_neg_of_re_neg_im_pos (hneg a ⟨le_refl a, hab⟩) ha2] at h
    linarith [Real.pi_pos]
  · rw [arg_neg_of_re_neg_im_pos (hneg b ⟨hab, le_refl b⟩) hb2,
      arg_neg_of_re_neg_im_pos (hneg a ⟨le_refl a, hab⟩) ha2] at h
    linarith [Real.pi_pos]

lemma windDelta_le_zero_of_re_neg_of_im_neg_left {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hneg : ∀ t ∈ Set.Icc a b, (γ t).re < 0)
    (ha_im : (γ a).im < 0) (hb_im : (γ b).im ≠ 0) :
    windDelta γ γ' a b ≤ 0 := by
  have hmul_pos : ∀ t ∈ Set.Icc a b, 0 < ((-1 : ℂ) * γ t).re := by
    intro t ht; simp; linarith [hneg t ht]
  have h := windDelta_eq_of_mul_re_pos hab (-1 : ℂ) (by norm_num) hderiv hcont' hmul_pos
  simp only [neg_one_mul] at h
  unfold windDelta
  rcases lt_or_gt_of_ne hb_im with hb1 | hb2
  · rw [arg_neg_of_re_neg_im_neg (hneg b ⟨hab, le_refl b⟩) hb1,
      arg_neg_of_re_neg_im_neg (hneg a ⟨le_refl a, hab⟩) ha_im] at h
    linarith
  · rw [arg_neg_of_re_neg_im_pos (hneg b ⟨hab, le_refl b⟩) hb2,
      arg_neg_of_re_neg_im_neg (hneg a ⟨le_refl a, hab⟩) ha_im] at h
    linarith [Real.pi_pos]

lemma const_sign_of_continuousOn_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hne : ∀ t ∈ Set.Icc a b, f t ≠ 0) :
    (∀ t ∈ Set.Icc a b, 0 < f t) ∨ (∀ t ∈ Set.Icc a b, f t < 0) := by
  rcases lt_or_gt_of_ne (hne a ⟨le_refl a, hab⟩) with hlt | hgt
  · right
    intro t ht
    by_contra hge; push Not at hge
    have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f t) := ⟨le_of_lt hlt, hge⟩
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc ht.1 (hcont.mono hsub) hmem
    exact hne c (hsub hc) hfc
  · left
    intro t ht
    by_contra hle; push Not at hle
    have hmem : (0 : ℝ) ∈ Set.Icc (f t) (f a) := ⟨hle, le_of_lt hgt⟩
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc_right ht.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' ht.1 (hcont.mono hsub) hmem
    exact hne c (hsub hc) hfc

lemma windDelta_le_zero_of_re_ne_of_im_neg_left {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, (γ t).re ≠ 0)
    (ha_im : (γ a).im < 0) (hb_im : (γ b).im ≠ 0) :
    windDelta γ γ' a b ≤ 0 := by
  have hcont_re : ContinuousOn (fun t => (γ t).re) (Set.Icc a b) :=
    Complex.continuous_re.comp_continuousOn
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
  rcases const_sign_of_continuousOn_ne_zero hab hcont_re hne with hpos | hneg
  · rw [windDelta_eq_zero_of_re_pos hab hderiv hcont' hpos]
  · exact windDelta_le_zero_of_re_neg_of_im_neg_left hab hderiv hcont' hneg ha_im hb_im

lemma windDelta_le_two_pi_of_re_ne {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, (γ t).re ≠ 0)
    (ha_im : (γ a).im ≠ 0) (hb_im : (γ b).im ≠ 0) :
    windDelta γ γ' a b ≤ 2 * Real.pi := by
  have hcont_re : ContinuousOn (fun t => (γ t).re) (Set.Icc a b) :=
    Complex.continuous_re.comp_continuousOn
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
  rcases const_sign_of_continuousOn_ne_zero hab hcont_re hne with hpos | hneg
  · rw [windDelta_eq_zero_of_re_pos hab hderiv hcont' hpos]; linarith [Real.pi_pos]
  · exact windDelta_le_two_pi_of_re_neg hab hderiv hcont' hneg ha_im hb_im

lemma windDelta_eq_zero_of_im_ne {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t)
    (hcont' : ContinuousOn γ' (Set.Icc a b))
    (hne : ∀ t ∈ Set.Icc a b, (γ t).im ≠ 0) :
    windDelta γ γ' a b = 0 := by
  have hcont_im : ContinuousOn (fun t => (γ t).im) (Set.Icc a b) :=
    Complex.continuous_im.comp_continuousOn
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
  rcases const_sign_of_continuousOn_ne_zero hab hcont_im hne with hpos | hneg
  · exact windDelta_eq_zero_of_im_pos hab hderiv hcont' hpos
  · exact windDelta_eq_zero_of_im_neg hab hderiv hcont' hneg

/-! ### Part 3: 6-Case Winding Bound for `P_N` in the Upper Half-Plane -/

lemma exists_delta_of_continuous_ne {f : ℝ → ℝ} (hf : Continuous f) {t₀ a b : ℝ}
    (ha : a < t₀) (hb : t₀ < b) (hne : f t₀ ≠ 0) :
    ∃ δ > 0, a < t₀ - δ ∧ t₀ + δ < b ∧ ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), f t ≠ 0 := by
  have hopen : IsOpen {t : ℝ | f t ≠ 0} := isOpen_ne_fun hf continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ hne
  let δ := min (min (t₀ - a) (b - t₀)) ε / 2
  have hδ : 0 < δ := by
    have h1 : 0 < t₀ - a := by linarith
    have h2 : 0 < b - t₀ := by linarith
    have h3 : 0 < min (t₀ - a) (b - t₀) := lt_min h1 h2
    have h4 : 0 < min (min (t₀ - a) (b - t₀)) ε := lt_min h3 hε
    dsimp only [δ]; linarith
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · have : δ < t₀ - a := by
      have h1 : min (min (t₀ - a) (b - t₀)) ε ≤ t₀ - a :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp only [δ]; linarith
    linarith
  · have : δ < b - t₀ := by
      have h1 : min (min (t₀ - a) (b - t₀)) ε ≤ b - t₀ :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp only [δ]; linarith
    linarith
  · intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδε : δ < ε := by
      have h1 : min (min (t₀ - a) (b - t₀)) ε ≤ ε := min_le_right _ _
      dsimp only [δ]; linarith
    constructor <;> linarith [ht.1, ht.2]

lemma exists_delta_left_lt {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hfb : f b < c) :
    ∃ δ > 0, a < b - δ ∧ ∀ t ∈ Set.Icc (b - δ) b, f t < c := by
  have hopen : IsOpen {t : ℝ | f t < c} := isOpen_lt hf continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen b hfb
  let δ := min (b - a) ε / 2
  have hδ : 0 < δ := by
    have h1 : 0 < min (b - a) ε := lt_min (by linarith) hε
    dsimp only [δ]; linarith
  refine ⟨δ, hδ, ?_, ?_⟩
  · have : δ < b - a := by have := min_le_left (b - a) ε; dsimp only [δ]; linarith
    linarith
  · intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδε : δ < ε := by have := min_le_right (b - a) ε; dsimp only [δ]; linarith
    constructor <;> linarith [ht.1, ht.2]

lemma exists_delta_right_lt {f : ℝ → ℝ} (hf : Continuous f) {a b c : ℝ}
    (hab : a < b) (hfa : f a < c) :
    ∃ δ > 0, a + δ < b ∧ ∀ t ∈ Set.Icc a (a + δ), f t < c := by
  have hopen : IsOpen {t : ℝ | f t < c} := isOpen_lt hf continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen a hfa
  let δ := min (b - a) ε / 2
  have hδ : 0 < δ := by
    have h1 : 0 < min (b - a) ε := lt_min (by linarith) hε
    dsimp only [δ]; linarith
  refine ⟨δ, hδ, ?_, ?_⟩
  · have : δ < b - a := by have := min_le_left (b - a) ε; dsimp only [δ]; linarith
    linarith
  · intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hδε : δ < ε := by have := min_le_right (b - a) ε; dsimp only [δ]; linarith
    constructor <;> linarith [ht.1, ht.2]

theorem ext_winding_le_two_pi {N : ℕ} (hN : 3 ≤ N) {w : ℂ}
    (hw_im : 0 < w.im)
    (hw_bd : ∀ t : ℝ, OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N)
      (Complex.exp ((t : ℂ) * Complex.I)) ≠ w) :
    let p := (realPoly N (extremalCoeffs N)).map (algebraMap ℝ ℂ)
    let γ : ℝ → ℂ := fun t => p.eval (Complex.exp ((t : ℂ) * Complex.I)) - w
    let γ' : ℝ → ℂ := fun t => Complex.I * Complex.exp ((t : ℂ) * Complex.I) *
      (Polynomial.derivative p).eval (Complex.exp ((t : ℂ) * Complex.I))
    (∫ t in (-Real.pi)..Real.pi, γ' t / γ t).im ≤ 2 * Real.pi := by
  intro p γ γ'
  have hp_eq : ∀ z : ℂ, p.eval z = OMA.S_arxiv_2206_01697.poly N (extremalCoeffs N) z := by
    intro z
    rw [poly_eq_aeval]
    exact (Polynomial.eval_map (algebraMap ℝ ℂ) z).trans
      (Polynomial.aeval_def z (realPoly N (extremalCoeffs N))).symm
  have hγ_re : ∀ t : ℝ, (γ t).re = extX N t - w.re := by
    intro t; simp only [γ, hp_eq, Complex.sub_re, extX]
  have hγ_im : ∀ t : ℝ, (γ t).im = extY N t - w.im := by
    intro t; simp only [γ, hp_eq, Complex.sub_im, extY]
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := by
    intro t; dsimp only [γ]; rw [hp_eq]; exact sub_ne_zero.mpr (hw_bd t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
    intro t
    have h1 := hasDerivAt_comp_real_complex (p.hasDerivAt (Complex.exp ((t : ℂ) * Complex.I)))
      (hasDerivAt_exp_ofReal_mul_I t)
    exact (h1.fun_sub (hasDerivAt_const t w)).congr_deriv (by ring)
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
  have hγ'_cont : Continuous γ' :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).mul
      ((Polynomial.derivative p).continuous.comp
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun t => γ' t / γ t) MeasureTheory.volume a b :=
    fun a b => (hγ'_cont.div hγ_cont hγ_ne).intervalIntegrable a b
  have hperiod : γ (-Real.pi) = γ Real.pi := by
    dsimp only [γ]; rw [exp_neg_pi_mul_I_eq, exp_pi_mul_I_eq]
  have hint_eq_delta : (∫ t in (-Real.pi)..Real.pi, γ' t / γ t).im =
      windDelta γ γ' (-Real.pi) Real.pi := by
    unfold windDelta; rw [hperiod, sub_self, sub_zero]
  rw [hint_eq_delta]
  let h : ℝ := Real.pi / ((N + 2 : ℕ) : ℝ)
  have hm5 : (5 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ N + 2)
  have hm_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by linarith
  have hh_pos : 0 < h := div_pos Real.pi_pos hm_pos
  have h4h_lt : 4 * h < Real.pi := by
    dsimp only [h]; rw [show 4 * (Real.pi / ((N + 2 : ℕ) : ℝ)) =
      4 * Real.pi / ((N + 2 : ℕ) : ℝ) by ring, div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  obtain ⟨hY_pos, hY4h, tmax, htmax_ioo, hY_mono, hY_anti⟩ := extY_unimodal hN
  obtain ⟨hsep1, hsep2, hsep3, hsep4⟩ := ext_separation_bounds hN
  have hX_tail := extX_strictMono_tail hN
  dsimp only at hY_pos hY4h htmax_ioo hY_mono hY_anti hsep1 hsep2 hsep3 hsep4 hX_tail
  have hY_le_tmax : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, extY N t ≤ extY N tmax := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · have h1 : extY N t ≤ 0 := extY_nonpos_on_neg_Icc hN ⟨ht.1, ht0⟩
      have h2 : 0 < extY N tmax := hY_pos tmax htmax_ioo
      linarith
    · push Not at ht0
      by_cases ht4 : t ≤ 4 * h
      · by_cases htm : t ≤ tmax
        · rcases eq_or_lt_of_le htm with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (hY_mono ⟨le_of_lt ht0, htm⟩ ⟨le_of_lt htmax_ioo.1, le_refl _⟩ hlt)
        · push Not at htm
          exact le_of_lt (hY_anti ⟨le_refl _, le_of_lt htmax_ioo.2⟩ ⟨le_of_lt htm, ht4⟩ htm)
      · push Not at ht4
        have h1 : extY N t ≤ extM0 N := hsep1 t ⟨le_of_lt ht4, ht.2⟩
        have h2 : extM0 N < extY N h := hsep2 h ⟨le_refl h, by linarith⟩
        have h3 : extY N h ≤ extY N tmax := by
          by_cases htm : h ≤ tmax
          · rcases eq_or_lt_of_le htm with rfl | hlt
            · exact le_refl _
            · exact le_of_lt (hY_mono ⟨le_of_lt hh_pos, htm⟩ ⟨le_of_lt htmax_ioo.1, le_refl _⟩ hlt)
          · push Not at htm
            exact le_of_lt (hY_anti ⟨le_refl _, le_of_lt htmax_ioo.2⟩
              ⟨le_of_lt htm, by linarith⟩ htm)
        linarith
  have hM0_lt_tmax : extM0 N < extY N tmax := by
    have h1 := hsep2 h ⟨le_refl h, by linarith⟩
    have h2 := hY_le_tmax h ⟨by linarith [Real.pi_pos], by linarith⟩
    linarith
  have hY_lt_tmax_of_ne : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, t ≠ tmax → extY N t < extY N tmax := by
    intro t ht hne
    by_cases ht0 : t ≤ 0
    · linarith [extY_nonpos_on_neg_Icc hN ⟨ht.1, ht0⟩, hY_pos tmax htmax_ioo]
    · push Not at ht0
      by_cases ht4 : t ≤ 4 * h
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hY_mono ⟨le_of_lt ht0, le_of_lt hlt⟩ ⟨le_of_lt htmax_ioo.1, le_refl _⟩ hlt
        · exact hY_anti ⟨le_refl _, le_of_lt htmax_ioo.2⟩ ⟨le_of_lt hgt, ht4⟩ hgt
      · push Not at ht4
        linarith [hsep1 t ⟨le_of_lt ht4, ht.2⟩, hM0_lt_tmax]
  -- Case split on `w.im` relative to `extY N tmax` and `extM0 N`.
  rcases lt_trichotomy (extY N tmax) w.im with hcase1 | hcase2 | hcase34
  · -- Case 1: `extY N tmax < w.im`
    have him : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, (γ t).im < 0 := by
      intro t ht; rw [hγ_im]; linarith [hY_le_tmax t ht]
    rw [windDelta_eq_zero_of_im_neg (by linarith [Real.pi_pos])
      (fun t _ => hγ_deriv t) hγ'_cont.continuousOn him]
    linarith [Real.pi_pos]
  · -- Case 2: `w.im = extY N tmax`
    have hre_ne : extX N tmax - w.re ≠ 0 := by
      intro heq
      have h0 : γ tmax = 0 := by
        apply Complex.ext
        · rw [hγ_re, heq]; rfl
        · rw [hγ_im, hcase2]; simp
      exact hγ_ne tmax h0
    obtain ⟨δ, hδ, hlo, hhi, hre_nbhd⟩ := exists_delta_of_continuous_ne
      ((extX_continuous N).sub continuous_const)
      (by linarith [htmax_ioo.1, Real.pi_pos] : -Real.pi < tmax)
      (by linarith [htmax_ioo.2, h4h_lt] : tmax < Real.pi) hre_ne
    have h1 : windDelta γ γ' (-Real.pi) (tmax - δ) = 0 :=
      windDelta_eq_zero_of_im_neg (le_of_lt hlo) (fun t _ => hγ_deriv t) hγ'_cont.continuousOn
        (fun t ht => by
          rw [hγ_im, ← hcase2]
          linarith [hY_lt_tmax_of_ne t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])])
    have h2 : windDelta γ γ' (tmax - δ) (tmax + δ) ≤ 0 :=
      windDelta_le_zero_of_re_ne_of_im_neg_left (by linarith)
        (fun t _ => hγ_deriv t) hγ'_cont.continuousOn
        (fun t ht => by rw [hγ_re]; exact hre_nbhd t ht)
        (by rw [hγ_im, ← hcase2]
            linarith [hY_lt_tmax_of_ne (tmax - δ) ⟨le_of_lt hlo, by linarith⟩ (by linarith)])
        (by rw [hγ_im, ← hcase2]
            exact ne_of_lt (by
              linarith [hY_lt_tmax_of_ne (tmax + δ) ⟨by linarith, le_of_lt hhi⟩ (by linarith)]))
    have h3 : windDelta γ γ' (tmax + δ) Real.pi = 0 :=
      windDelta_eq_zero_of_im_neg (le_of_lt hhi) (fun t _ => hγ_deriv t) hγ'_cont.continuousOn
        (fun t ht => by
          rw [hγ_im, ← hcase2]
          linarith [hY_lt_tmax_of_ne t ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])])
    have htot := windDelta_add (hint_all (-Real.pi) (tmax - δ)) (hint_all (tmax - δ) Real.pi)
    have htot2 := windDelta_add (hint_all (tmax - δ) (tmax + δ)) (hint_all (tmax + δ) Real.pi)
    linarith [Real.pi_pos]
  · -- `w.im < extY N tmax`
    -- In all remaining cases (`0 < w.im < extY N tmax`), there are unique `t₁ ∈ (0, tmax)`
    -- and `t₂ ∈ (tmax, 4*h)` with `extY N t₁ = w.im` and `extY N t₂ = w.im`.
    have hmem1 : w.im ∈ Set.Icc (extY N 0) (extY N tmax) := by
      rw [extY_zero]; exact ⟨le_of_lt hw_im, le_of_lt hcase34⟩
    obtain ⟨t₁, ht₁_icc, ht₁_eq⟩ := intermediate_value_Icc (le_of_lt htmax_ioo.1)
      (extY_continuous N).continuousOn hmem1
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_icc.1 with rfl | hlt
      · rw [extY_zero] at ht₁_eq; linarith
      · exact hlt
    have ht₁_lt : t₁ < tmax := by
      rcases eq_or_lt_of_le ht₁_icc.2 with rfl | hlt
      · linarith
      · exact hlt
    have hmem2 : w.im ∈ Set.Icc (extY N (4 * h)) (extY N tmax) := by
      rw [hY4h]; exact ⟨le_of_lt hw_im, le_of_lt hcase34⟩
    obtain ⟨t₂, ht₂_icc, ht₂_eq⟩ := intermediate_value_Icc' (le_of_lt htmax_ioo.2)
      (extY_continuous N).continuousOn hmem2
    have ht₂_gt : tmax < t₂ := by
      rcases eq_or_lt_of_le ht₂_icc.1 with rfl | hgt
      · linarith
      · exact hgt
    have ht₂_lt : t₂ < 4 * h := by
      rcases eq_or_lt_of_le ht₂_icc.2 with rfl | hlt
      · rw [hY4h] at ht₂_eq; linarith
      · exact hlt
    have hre_t1_ne : extX N t₁ - w.re ≠ 0 := by
      intro heq
      exact hγ_ne t₁ (Complex.ext (by rw [hγ_re, heq]; rfl) (by rw [hγ_im, ht₁_eq]; simp))
    have hre_t2_ne : extX N t₂ - w.re ≠ 0 := by
      intro heq
      exact hγ_ne t₂ (Complex.ext (by rw [hγ_re, heq]; rfl) (by rw [hγ_im, ht₂_eq]; simp))
    by_cases hcase3 : extM0 N < w.im
    · -- Case 3: `extM0 N < w.im < extY N tmax`
      obtain ⟨δ₁, hδ₁, h1lo, h1hi, hre1⟩ := exists_delta_of_continuous_ne
        ((extX_continuous N).sub continuous_const) ht₁_pos ht₁_lt hre_t1_ne
      obtain ⟨δ₂, hδ₂, h2lo, h2hi, hre2⟩ := exists_delta_of_continuous_ne
        ((extX_continuous N).sub continuous_const) ht₂_gt ht₂_lt hre_t2_ne
      have him_below1 : ∀ t ∈ Set.Icc (-Real.pi) (t₁ - δ₁), (γ t).im < 0 := by
        intro t ht
        rw [hγ_im]
        by_cases ht0 : t ≤ 0
        · linarith [extY_nonpos_on_neg_Icc hN ⟨ht.1, ht0⟩]
        · push Not at ht0
          have := hY_mono ⟨le_of_lt ht0, by linarith [ht.2]⟩ ⟨le_of_lt ht₁_pos, le_of_lt ht₁_lt⟩
            (by linarith [ht.2] : t < t₁)
          linarith
      have him_mid : ∀ t ∈ Set.Icc (t₁ + δ₁) (t₂ - δ₂), 0 < (γ t).im := by
        intro t ht
        rw [hγ_im]
        by_cases htm : t ≤ tmax
        · have := hY_mono ⟨le_of_lt ht₁_pos, le_of_lt ht₁_lt⟩ ⟨by linarith [ht.1], htm⟩
            (by linarith [ht.1] : t₁ < t)
          linarith
        · push Not at htm
          have := hY_anti ⟨le_of_lt htm, by linarith [ht.2]⟩ ⟨le_of_lt ht₂_gt, le_of_lt ht₂_lt⟩
            (by linarith [ht.2] : t < t₂)
          linarith
      have him_above2 : ∀ t ∈ Set.Icc (t₂ + δ₂) Real.pi, (γ t).im < 0 := by
        intro t ht
        rw [hγ_im]
        by_cases ht4 : t ≤ 4 * h
        · have := hY_anti ⟨le_of_lt ht₂_gt, le_of_lt ht₂_lt⟩ ⟨by linarith [ht.1], ht4⟩
            (by linarith [ht.1] : t₂ < t)
          linarith
        · push Not at ht4
          linarith [hsep1 t ⟨le_of_lt ht4, ht.2⟩]
      have hd1 : windDelta γ γ' (-Real.pi) (t₁ - δ₁) = 0 :=
        windDelta_eq_zero_of_im_neg (by linarith [Real.pi_pos]) (fun t _ => hγ_deriv t)
          hγ'_cont.continuousOn him_below1
      have hd2 : windDelta γ γ' (t₁ - δ₁) (t₁ + δ₁) ≤ 0 :=
        windDelta_le_zero_of_re_ne_of_im_neg_left (by linarith) (fun t _ => hγ_deriv t)
          hγ'_cont.continuousOn (fun t ht => by rw [hγ_re]; exact hre1 t ht)
          (him_below1 (t₁ - δ₁) ⟨by linarith [Real.pi_pos], le_refl _⟩)
          (ne_of_gt (him_mid (t₁ + δ₁) ⟨le_refl _, by linarith⟩))
      have hd3 : windDelta γ γ' (t₁ + δ₁) (t₂ - δ₂) = 0 :=
        windDelta_eq_zero_of_im_pos (by linarith) (fun t _ => hγ_deriv t)
          hγ'_cont.continuousOn him_mid
      have hd4 : windDelta γ γ' (t₂ - δ₂) (t₂ + δ₂) ≤ 2 * Real.pi :=
        windDelta_le_two_pi_of_re_ne (by linarith) (fun t _ => hγ_deriv t)
          hγ'_cont.continuousOn (fun t ht => by rw [hγ_re]; exact hre2 t ht)
          (ne_of_gt (him_mid (t₂ - δ₂) ⟨by linarith, le_refl _⟩))
          (ne_of_lt (him_above2 (t₂ + δ₂) ⟨le_refl _, by linarith⟩))
      have hd5 : windDelta γ γ' (t₂ + δ₂) Real.pi = 0 :=
        windDelta_eq_zero_of_im_neg (by linarith) (fun t _ => hγ_deriv t)
          hγ'_cont.continuousOn him_above2
      have hs1 := windDelta_add (hint_all (-Real.pi) (t₁ - δ₁)) (hint_all (t₁ - δ₁) Real.pi)
      have hs2 := windDelta_add (hint_all (t₁ - δ₁) (t₁ + δ₁)) (hint_all (t₁ + δ₁) Real.pi)
      have hs3 := windDelta_add (hint_all (t₁ + δ₁) (t₂ - δ₂)) (hint_all (t₂ - δ₂) Real.pi)
      have hs4 := windDelta_add (hint_all (t₂ - δ₂) (t₂ + δ₂)) (hint_all (t₂ + δ₂) Real.pi)
      linarith
    · -- Case 4: `0 < w.im ≤ extM0 N`
      push Not at hcase3
      -- Show `t₁ < h` and `3 * h < t₂` unconditionally (without assuming where `tmax` sits).
      have ht₁_lt_h : t₁ < h := by
        by_contra hge; push Not at hge
        have hY_h : extM0 N < extY N h := hsep2 h ⟨le_refl h, by linarith⟩
        have hle : extY N h ≤ extY N t₁ := by
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (hY_mono ⟨le_of_lt hh_pos, by linarith⟩ ⟨le_of_lt ht₁_pos, le_of_lt ht₁_lt⟩ hlt)
        linarith
      have h3h_lt_t₂ : 3 * h < t₂ := by
        by_contra hle; push Not at hle
        have hY_3h : extM0 N < extY N (3 * h) := hsep2 (3 * h) ⟨by linarith, le_refl _⟩
        have hle' : extY N (3 * h) ≤ extY N t₂ := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_refl _
          · exact le_of_lt (hY_anti ⟨le_of_lt ht₂_gt, le_of_lt ht₂_lt⟩ ⟨by linarith, by linarith⟩ hlt)
        linarith
      by_cases h4a : extX N Real.pi ≤ w.re
      · -- Case 4a: `extX N π ≤ w.re`
        obtain ⟨δ₁, hδ₁, h1lo, h1hi, hre1⟩ := exists_delta_of_continuous_ne
          ((extX_continuous N).sub continuous_const) ht₁_pos ht₁_lt_h hre_t1_ne
        obtain ⟨δ₂, hδ₂, h2lo, hY_near_pi⟩ := exists_delta_left_lt (extY_continuous N) h4h_lt
          (by rw [extY_pi]; exact hw_im)
        have him_pre : ∀ t ∈ Set.Icc (-Real.pi) (t₁ - δ₁), (γ t).im < 0 := by
          intro t ht
          rw [hγ_im]
          by_cases ht0 : t ≤ 0
          · linarith [extY_nonpos_on_neg_Icc hN ⟨ht.1, ht0⟩]
          · push Not at ht0
            have := hY_mono ⟨le_of_lt ht0, by linarith [ht.2]⟩ ⟨le_of_lt ht₁_pos, le_of_lt ht₁_lt⟩
              (by linarith [ht.2] : t < t₁)
            linarith
        have him_mid : ∀ t ∈ Set.Icc (t₁ + δ₁) (3 * h), 0 < (γ t).im := by
          intro t ht
          rw [hγ_im]
          by_cases hth : t ≤ h
          · by_cases htm : t ≤ tmax
            · have := hY_mono ⟨le_of_lt ht₁_pos, le_of_lt ht₁_lt⟩ ⟨by linarith [ht.1], htm⟩
                (by linarith [ht.1] : t₁ < t)
              linarith
            · push Not at htm
              have hle : extY N h ≤ extY N t := by
                rcases eq_or_lt_of_le hth with rfl | hlt
                · exact le_refl _
                · exact le_of_lt (hY_anti ⟨le_of_lt htm, by linarith⟩ ⟨by linarith, by linarith⟩ hlt)
              linarith [hsep2 h ⟨le_refl h, by linarith⟩]
          · push Not at hth
            linarith [hsep2 t ⟨le_of_lt hth, ht.2⟩]
        have hre_left : ∀ t ∈ Set.Icc (3 * h) (Real.pi - δ₂), (γ t).re < 0 := by
          intro t ht
          rw [hγ_re]
          by_cases ht4 : t < 4 * h
          · linarith [hsep4.1 t ⟨ht.1, ht4⟩, hsep4.2.1]
          · push Not at ht4
            have := hX_tail ⟨ht4, by linarith [ht.2]⟩ ⟨le_of_lt h4h_lt, le_refl _⟩
              (by linarith [ht.2] : t < Real.pi)
            linarith
        have him_post : ∀ t ∈ Set.Icc (Real.pi - δ₂) Real.pi, (γ t).im < 0 := by
          intro t ht; rw [hγ_im]; linarith [hY_near_pi t ht]
        have hd1 : windDelta γ γ' (-Real.pi) (t₁ - δ₁) = 0 :=
          windDelta_eq_zero_of_im_neg (by linarith [Real.pi_pos]) (fun t _ => hγ_deriv t)
            hγ'_cont.continuousOn him_pre
        have hd2 : windDelta γ γ' (t₁ - δ₁) (t₁ + δ₁) ≤ 0 :=
          windDelta_le_zero_of_re_ne_of_im_neg_left (by linarith) (fun t _ => hγ_deriv t)
            hγ'_cont.continuousOn (fun t ht => by rw [hγ_re]; exact hre1 t ht)
            (him_pre (t₁ - δ₁) ⟨by linarith [Real.pi_pos], le_refl _⟩)
            (ne_of_gt (him_mid (t₁ + δ₁) ⟨le_refl _, by linarith⟩))
        have hd3 : windDelta γ γ' (t₁ + δ₁) (3 * h) = 0 :=
          windDelta_eq_zero_of_im_pos (by linarith) (fun t _ => hγ_deriv t)
            hγ'_cont.continuousOn him_mid
        have hd4 : windDelta γ γ' (3 * h) (Real.pi - δ₂) ≤ 2 * Real.pi :=
          windDelta_le_two_pi_of_re_neg (by linarith) (fun t _ => hγ_deriv t)
            hγ'_cont.continuousOn hre_left
            (ne_of_gt (him_mid (3 * h) ⟨by linarith, le_refl _⟩))
            (ne_of_lt (him_post (Real.pi - δ₂) ⟨le_refl _, by linarith⟩))
        have hd5 : windDelta γ γ' (Real.pi - δ₂) Real.pi = 0 :=
          windDelta_eq_zero_of_im_neg (by linarith) (fun t _ => hγ_deriv t)
            hγ'_cont.continuousOn him_post
        have hs1 := windDelta_add (hint_all (-Real.pi) (t₁ - δ₁)) (hint_all (t₁ - δ₁) Real.pi)
        have hs2 := windDelta_add (hint_all (t₁ - δ₁) (t₁ + δ₁)) (hint_all (t₁ + δ₁) Real.pi)
        have hs3 := windDelta_add (hint_all (t₁ + δ₁) (3 * h)) (hint_all (3 * h) Real.pi)
        have hs4 := windDelta_add (hint_all (3 * h) (Real.pi - δ₂)) (hint_all (Real.pi - δ₂) Real.pi)
        linarith
      · push Not at h4a
        by_cases h4b : w.re ≤ extX N (4 * h)
        · -- Case 4b: `w.re ≤ extX N (4 * h)`
          obtain ⟨δ₁, hδ₁, h1lo, h1hi, hre2⟩ := exists_delta_of_continuous_ne
            ((extX_continuous N).sub continuous_const) h3h_lt_t₂ ht₂_lt hre_t2_ne
          obtain ⟨δ₂, hδ₂, h2hi, hY_near_4h⟩ := exists_delta_right_lt (extY_continuous N) h4h_lt
            (by rw [hY4h]; exact hw_im)
          have him_neg_pi_0 : ∀ t ∈ Set.Icc (-Real.pi) 0, (γ t).im < 0 := by
            intro t ht; rw [hγ_im]; linarith [extY_nonpos_on_neg_Icc hN ht]
          have hre_0_h : ∀ t ∈ Set.Icc 0 h, 0 < (γ t).re := by
            intro t ht; rw [hγ_re]; linarith [hsep3.1, hsep3.2 t ht, hsep4.2.1, hsep4.2.2]
          have him_h_t2 : ∀ t ∈ Set.Icc h (t₂ - δ₁), 0 < (γ t).im := by
            intro t ht
            rw [hγ_im]
            by_cases ht3 : t ≤ 3 * h
            · linarith [hsep2 t ⟨ht.1, ht3⟩]
            · push Not at ht3
              by_cases htm : t ≤ tmax
              · have h1 := hY_mono ⟨by linarith, by linarith⟩ ⟨by linarith, htm⟩ ht3
                linarith [hsep2 (3 * h) ⟨by linarith, le_refl _⟩]
              · push Not at htm
                have := hY_anti ⟨le_of_lt htm, by linarith [ht.2]⟩
                  ⟨le_of_lt ht₂_gt, le_of_lt ht₂_lt⟩ (by linarith [ht.2] : t < t₂)
                linarith
          have him_t2_4h : ∀ t ∈ Set.Icc (t₂ + δ₁) (4 * h + δ₂), (γ t).im < 0 := by
            intro t ht
            rw [hγ_im]
            by_cases ht4 : t ≤ 4 * h
            · have := hY_anti ⟨le_of_lt ht₂_gt, le_of_lt ht₂_lt⟩ ⟨by linarith [ht.1], ht4⟩
                (by linarith [ht.1] : t₂ < t)
              linarith
            · push Not at ht4
              linarith [hY_near_4h t ⟨le_of_lt ht4, ht.2⟩]
          have hre_tail : ∀ t ∈ Set.Icc (4 * h + δ₂) Real.pi, 0 < (γ t).re := by
            intro t ht
            rw [hγ_re]
            have := hX_tail ⟨le_refl _, le_of_lt h4h_lt⟩ ⟨by linarith [ht.1], ht.2⟩
              (by linarith [ht.1] : 4 * h < t)
            linarith
          have hd1 : windDelta γ γ' (-Real.pi) 0 = 0 :=
            windDelta_eq_zero_of_im_neg (by linarith [Real.pi_pos]) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn him_neg_pi_0
          have hd2 : windDelta γ γ' 0 h = 0 :=
            windDelta_eq_zero_of_re_pos (le_of_lt hh_pos) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn hre_0_h
          have hd3 : windDelta γ γ' h (t₂ - δ₁) = 0 :=
            windDelta_eq_zero_of_im_pos (by linarith) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn him_h_t2
          have hd4 : windDelta γ γ' (t₂ - δ₁) (t₂ + δ₁) ≤ 2 * Real.pi :=
            windDelta_le_two_pi_of_re_ne (by linarith) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn (fun t ht => by rw [hγ_re]; exact hre2 t ht)
              (ne_of_gt (him_h_t2 (t₂ - δ₁) ⟨by linarith, le_refl _⟩))
              (ne_of_lt (him_t2_4h (t₂ + δ₁) ⟨le_refl _, by linarith⟩))
          have hd5 : windDelta γ γ' (t₂ + δ₁) (4 * h + δ₂) = 0 :=
            windDelta_eq_zero_of_im_neg (by linarith) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn him_t2_4h
          have hd6 : windDelta γ γ' (4 * h + δ₂) Real.pi = 0 :=
            windDelta_eq_zero_of_re_pos (le_of_lt h2hi) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn hre_tail
          have hs1 := windDelta_add (hint_all (-Real.pi) 0) (hint_all 0 Real.pi)
          have hs2 := windDelta_add (hint_all 0 h) (hint_all h Real.pi)
          have hs3 := windDelta_add (hint_all h (t₂ - δ₁)) (hint_all (t₂ - δ₁) Real.pi)
          have hs4 := windDelta_add (hint_all (t₂ - δ₁) (t₂ + δ₁)) (hint_all (t₂ + δ₁) Real.pi)
          have hs5 := windDelta_add (hint_all (t₂ + δ₁) (4 * h + δ₂)) (hint_all (4 * h + δ₂) Real.pi)
          linarith
        · -- Case 4c: `extX N (4 * h) < w.re < extX N π`
          push Not at h4b
          obtain ⟨tstar, htstar_icc, htstar_eq⟩ := intermediate_value_Icc (le_of_lt h4h_lt)
            (extX_continuous N).continuousOn ⟨le_of_lt h4b, le_of_lt h4a⟩
          have htstar_gt : 4 * h < tstar := by
            rcases eq_or_lt_of_le htstar_icc.1 with rfl | hgt
            · linarith
            · exact hgt
          have htstar_lt : tstar < Real.pi := by
            rcases eq_or_lt_of_le htstar_icc.2 with rfl | hlt
            · linarith
            · exact hlt
          have him_tstar_ne : extY N tstar - w.im ≠ 0 := by
            intro heq
            exact hγ_ne tstar (Complex.ext (by rw [hγ_re, htstar_eq]; simp) (by rw [hγ_im, heq]; rfl))
          obtain ⟨δ, hδ, hlo, hhi, him_nbhd⟩ := exists_delta_of_continuous_ne
            ((extY_continuous N).sub continuous_const) htstar_gt htstar_lt him_tstar_ne
          have him_neg_pi_0 : ∀ t ∈ Set.Icc (-Real.pi) 0, (γ t).im < 0 := by
            intro t ht; rw [hγ_im]; linarith [extY_nonpos_on_neg_Icc hN ht]
          have hre_0_h : ∀ t ∈ Set.Icc 0 h, 0 < (γ t).re := by
            intro t ht; rw [hγ_re]; linarith [hsep3.1, hsep3.2 t ht, hsep4.2.2]
          have him_h_3h : ∀ t ∈ Set.Icc h (3 * h), 0 < (γ t).im := by
            intro t ht; rw [hγ_im]; linarith [hsep2 t ht]
          have hre_3h_lo : ∀ t ∈ Set.Icc (3 * h) (tstar - δ), (γ t).re < 0 := by
            intro t ht
            rw [hγ_re]
            by_cases ht4 : t < 4 * h
            · linarith [hsep4.1 t ⟨ht.1, ht4⟩]
            · push Not at ht4
              have := hX_tail ⟨ht4, by linarith [ht.2]⟩ ⟨le_of_lt htstar_gt, le_of_lt htstar_lt⟩
                (by linarith [ht.2] : t < tstar)
              linarith
          have hre_hi_pi : ∀ t ∈ Set.Icc (tstar + δ) Real.pi, 0 < (γ t).re := by
            intro t ht
            rw [hγ_re]
            have := hX_tail ⟨le_of_lt htstar_gt, le_of_lt htstar_lt⟩ ⟨by linarith [ht.1], ht.2⟩
              (by linarith [ht.1] : tstar < t)
            linarith
          have hd1 : windDelta γ γ' (-Real.pi) 0 = 0 :=
            windDelta_eq_zero_of_im_neg (by linarith [Real.pi_pos]) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn him_neg_pi_0
          have hd2 : windDelta γ γ' 0 h = 0 :=
            windDelta_eq_zero_of_re_pos (le_of_lt hh_pos) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn hre_0_h
          have hd3 : windDelta γ γ' h (3 * h) = 0 :=
            windDelta_eq_zero_of_im_pos (by linarith) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn him_h_3h
          have hd4 : windDelta γ γ' (3 * h) (tstar - δ) ≤ 2 * Real.pi :=
            windDelta_le_two_pi_of_re_neg (by linarith) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn hre_3h_lo
              (ne_of_gt (him_h_3h (3 * h) ⟨by linarith, le_refl _⟩))
              (by rw [hγ_im]; exact him_nbhd (tstar - δ) ⟨le_refl _, by linarith⟩)
          have hd5 : windDelta γ γ' (tstar - δ) (tstar + δ) = 0 :=
            windDelta_eq_zero_of_im_ne (by linarith) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn (fun t ht => by rw [hγ_im]; exact him_nbhd t ht)
          have hd6 : windDelta γ γ' (tstar + δ) Real.pi = 0 :=
            windDelta_eq_zero_of_re_pos (le_of_lt hhi) (fun t _ => hγ_deriv t)
              hγ'_cont.continuousOn hre_hi_pi
          have hs1 := windDelta_add (hint_all (-Real.pi) 0) (hint_all 0 Real.pi)
          have hs2 := windDelta_add (hint_all 0 h) (hint_all h Real.pi)
          have hs3 := windDelta_add (hint_all h (3 * h)) (hint_all (3 * h) Real.pi)
          have hs4 := windDelta_add (hint_all (3 * h) (tstar - δ)) (hint_all (tstar - δ) Real.pi)
          have hs5 := windDelta_add (hint_all (tstar - δ) (tstar + δ)) (hint_all (tstar + δ) Real.pi)
          linarith

/-! ### Part 4: Univalence of `extremalCoeffs N` and Upper Bound for All `N ≥ 2` -/

lemma ext_vertical_slice_finite {N : ℕ} (hN : 3 ≤ N) (x₀ : ℝ) :
    Set.Finite {y : ℝ | ∃ t : ℝ, extX N t = x₀ ∧ extY N t = y} := by
  let a := extremalCoeffs N
  let Q : Polynomial ℂ :=
    (Polynomial.X ^ (N + 1) + Polynomial.X ^ (N - 1)) +
      (∑ j ∈ Finset.Icc 2 N, Polynomial.C (a j : ℂ) *
        (Polynomial.X ^ (N + j) + Polynomial.X ^ (N - j))) -
      Polynomial.C ((2 * x₀ : ℝ) : ℂ) * Polynomial.X ^ N
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial ℂ => q.coeff (N + 1)) h0
    simp only [Q, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, ite_true] at hc
    have h2 : (if N + 1 = N - 1 then (1 : ℂ) else 0) = 0 := if_neg (by omega)
    have h3 : (if N + 1 = N then (1 : ℂ) else 0) = 0 := if_neg (by omega)
    have hsum : ∑ j ∈ Finset.Icc 2 N, (a j : ℂ) *
        ((if N + 1 = N + j then (1 : ℂ) else 0) + (if N + 1 = N - j then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      rw [if_neg (by omega), if_neg (by omega), add_zero, mul_zero]
    rw [h2, h3, hsum] at hc
    norm_num at hc
  have hQ_eval : ∀ t : ℝ, extX N t = x₀ →
      Q.eval (Complex.exp ((t : ℂ) * Complex.I)) = 0 := by
    intro t ht
    let z := Complex.exp ((t : ℂ) * Complex.I)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_conj : starRingEnd ℂ z = z⁻¹ := by
      dsimp only [z]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        Complex.exp_neg]
    have hpow_sub : ∀ j ≤ N, z ^ (N - j) = z ^ N * (starRingEnd ℂ z) ^ j := by
      intro j hj
      rw [hz_conj, inv_pow]
      have h1 : z ^ (N - j) * z ^ j = z ^ N := by rw [← pow_add, Nat.sub_add_cancel hj]
      have h2 : z ^ j ≠ 0 := pow_ne_zero j hz_ne
      field_simp [h2]
      exact h1
    have hev : Q.eval z = z ^ N * (OMA.S_arxiv_2206_01697.poly N a z +
        OMA.S_arxiv_2206_01697.poly N a (starRingEnd ℂ z) - ((2 * x₀ : ℝ) : ℂ)) := by
      simp only [Q, OMA.S_arxiv_2206_01697.poly, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_finsetSum]
      rw [hpow_sub 1 (by omega), pow_one, show z ^ (N + 1) = z ^ N * z by rw [pow_succ]]
      have hsum_eq : ∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * (z ^ (N + j) + z ^ (N - j)) =
          z ^ N * ((∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * z ^ j) +
            (∑ j ∈ Finset.Icc 2 N, (a j : ℂ) * (starRingEnd ℂ z) ^ j)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        rw [pow_add, hpow_sub j hj.2]
        ring
      rw [hsum_eq]
      ring
    have hadd_conj : OMA.S_arxiv_2206_01697.poly N a z +
        OMA.S_arxiv_2206_01697.poly N a (starRingEnd ℂ z) = ((2 * extX N t : ℝ) : ℂ) := by
      rw [poly_conj, Complex.add_conj]
      simp [extX, z, a]
    rw [hev, hadd_conj, ht, sub_self, mul_zero]
  refine ((Q.roots.toFinset.image (fun z => (OMA.S_arxiv_2206_01697.poly N a z).im)).finite_toSet).subset ?_
  intro y hy
  rcases hy with ⟨t, hxt, hyt⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset]
  refine ⟨Complex.exp ((t : ℂ) * Complex.I), ?_, hyt⟩
  rw [Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
  exact hQ_eval t hxt

theorem extremalCoeffs_inS {N : ℕ} (hN : 3 ≤ N) :
    OMA.S_arxiv_2206_01697.InS N (extremalCoeffs N) := by
  let a := extremalCoeffs N
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  -- Ensure `(poly N a z₁).im ≥ 0` by replacing `(z₁, z₂)` with conjugates if negative.
  have hex : ∃ (u₁ u₂ : ℂ), u₁ ∈ Metric.ball (0 : ℂ) 1 ∧ u₂ ∈ Metric.ball (0 : ℂ) 1 ∧
      u₁ ≠ u₂ ∧ OMA.S_arxiv_2206_01697.poly N a u₁ = OMA.S_arxiv_2206_01697.poly N a u₂ ∧
      0 ≤ (OMA.S_arxiv_2206_01697.poly N a u₁).im := by
    by_cases him : 0 ≤ (OMA.S_arxiv_2206_01697.poly N a z₁).im
    · exact ⟨z₁, z₂, hz₁, hz₂, hne, heq, him⟩
    · push Not at him
      refine ⟨starRingEnd ℂ z₁, starRingEnd ℂ z₂, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [Metric.mem_ball, dist_zero_right] using hz₁
      · simpa [Metric.mem_ball, dist_zero_right] using hz₂
      · intro hc; exact hne ((starRingEnd ℂ).injective hc)
      · rw [poly_conj, poly_conj, heq]
      · rw [poly_conj, Complex.conj_im]; linarith
  obtain ⟨u₁, u₂, hu₁, hu₂, hu_ne, hu_eq, hu_im⟩ := hex
  have h1_lt : ‖u₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu₁
  have h2_lt : ‖u₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu₂
  have hdist_pos : 0 < dist u₁ u₂ := dist_pos.mpr hu_ne
  let r := min (min (1 - ‖u₁‖) (1 - ‖u₂‖)) (dist u₁ u₂ / 2)
  have hr_pos : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  have hB1_sub : Metric.ball u₁ r ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hle : r ≤ 1 - ‖u₁‖ := le_trans (min_le_left _ _) (min_le_left _ _)
    have htri : ‖z‖ ≤ ‖u₁‖ + ‖z - u₁‖ := norm_le_insert' z u₁
    have hdist : ‖z - u₁‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    linarith
  have hB2_sub : Metric.ball u₂ r ⊆ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hle : r ≤ 1 - ‖u₂‖ := le_trans (min_le_left _ _) (min_le_right _ _)
    have htri : ‖z‖ ≤ ‖u₂‖ + ‖z - u₂‖ := norm_le_insert' z u₂
    have hdist : ‖z - u₂‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    linarith
  have hdisj : Disjoint (Metric.ball u₁ r) (Metric.ball u₂ r) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hle : r ≤ dist u₁ u₂ / 2 := min_le_right _ _
    have h1 : dist u₁ z < r := by rw [dist_comm]; exact hz1
    have h2 : dist z u₂ < r := hz2
    have htri := dist_triangle u₁ z u₂
    linarith
  have hopen1 : IsOpen (OMA.S_arxiv_2206_01697.poly N a '' Metric.ball u₁ r) :=
    poly_isOpenMap N a _ Metric.isOpen_ball
  have hopen2 : IsOpen (OMA.S_arxiv_2206_01697.poly N a '' Metric.ball u₂ r) :=
    poly_isOpenMap N a _ Metric.isOpen_ball
  let U := (OMA.S_arxiv_2206_01697.poly N a '' Metric.ball u₁ r) ∩
      (OMA.S_arxiv_2206_01697.poly N a '' Metric.ball u₂ r)
  have hU_open : IsOpen U := hopen1.inter hopen2
  have hw0_mem : OMA.S_arxiv_2206_01697.poly N a u₁ ∈ U :=
    ⟨⟨u₁, Metric.mem_ball_self hr_pos, rfl⟩, ⟨u₂, Metric.mem_ball_self hr_pos, hu_eq.symm⟩⟩
  obtain ⟨ε, hε_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open _ hw0_mem
  let w₁ : ℂ := OMA.S_arxiv_2206_01697.poly N a u₁ + ((ε / 2 : ℝ) : ℂ) * Complex.I
  have hw1_mem : w₁ ∈ U := by
    apply hball_U
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w₁ - OMA.S_arxiv_2206_01697.poly N a u₁ = ((ε / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [w₁]; ring
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hw1_im : 0 < w₁.im := by
    dsimp only [w₁]; simp; linarith
  obtain ⟨ρ₀, hρ₀_pos, hball1_U⟩ := Metric.isOpen_iff.mp hU_open w₁ hw1_mem
  let ρ := min ρ₀ w₁.im
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos hw1_im
  have hfin : Set.Finite {y : ℝ | ∃ t : ℝ, extX N t = w₁.re ∧ extY N t = y} :=
    ext_vertical_slice_finite hN w₁.re
  have hinf : (Set.Ioo (w₁.im - ρ) (w₁.im + ρ)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨y₀, hy₀_ioo, hy₀_not⟩ := (hinf.sdiff hfin).nonempty
  let w : ℂ := (w₁.re : ℂ) + (y₀ : ℂ) * Complex.I
  have hw_re : w.re = w₁.re := by simp [w]
  have hw_im_eq : w.im = y₀ := by simp [w]
  have hw_im_pos : 0 < w.im := by
    rw [hw_im_eq]
    have : ρ ≤ w₁.im := min_le_right _ _
    linarith [hy₀_ioo.1]
  have hw_mem_U : w ∈ U := by
    apply hball1_U
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w - w₁ = ((y₀ - w₁.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [w]
      · simp [w]
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_lt]
    have hle : ρ ≤ ρ₀ := min_le_left _ _
    constructor <;> linarith [hy₀_ioo.1, hy₀_ioo.2]
  have hw_bd : ∀ t : ℝ, OMA.S_arxiv_2206_01697.poly N a (Complex.exp ((t : ℂ) * Complex.I)) ≠ w := by
    intro t hteq
    apply hy₀_not
    refine ⟨t, ?_, ?_⟩
    · change (OMA.S_arxiv_2206_01697.poly N a (Complex.exp ((t : ℂ) * Complex.I))).re = w₁.re
      rw [hteq, hw_re]
    · change (OMA.S_arxiv_2206_01697.poly N a (Complex.exp ((t : ℂ) * Complex.I))).im = y₀
      rw [hteq, hw_im_eq]
  -- Extract two distinct roots of `p - C w` in `Metric.ball 0 1`.
  obtain ⟨⟨v₁, hv₁_B1, hv₁_eq⟩, ⟨v₂, hv₂_B2, hv₂_eq⟩⟩ := hw_mem_U
  have hv_ne : v₁ ≠ v₂ := fun h => Set.disjoint_left.mp hdisj hv₁_B1 (h ▸ hv₂_B2)
  have hv1_norm : ‖v₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hB1_sub hv₁_B1
  have hv2_norm : ‖v₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hB2_sub hv₂_B2
  let p := (realPoly N a).map (algebraMap ℝ ℂ)
  have hp_eq : ∀ z : ℂ, p.eval z = OMA.S_arxiv_2206_01697.poly N a z := by
    intro z
    rw [poly_eq_aeval]
    exact (Polynomial.eval_map (algebraMap ℝ ℂ) z).trans
      (Polynomial.aeval_def z (realPoly N a)).symm
  have hpw_ne : p - Polynomial.C w ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 : ℂ)) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, hp_eq] at hev
    have h1 := hw_bd 0
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
    exact h1 (sub_eq_zero.mp hev)
  obtain ⟨c₀, s, hc₀_ne, hfac⟩ := poly_factor_roots (p - Polynomial.C w).natDegree
    (p - Polynomial.C w) hpw_ne (le_refl _)
  have hmem_s : ∀ v : ℂ, OMA.S_arxiv_2206_01697.poly N a v = w → v ∈ s := by
    intro v hv
    have h0 : (p - Polynomial.C w).eval v = 0 := by
      rw [Polynomial.eval_sub, Polynomial.eval_C, hp_eq, hv, sub_self]
    rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 hc₀_ne
    · rw [Multiset.prod_eq_zero_iff] at h2
      obtain ⟨q, hq, hqv⟩ := Multiset.mem_map.mp h2
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hq
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hqv
      have hvr : v = r := sub_eq_zero.mp hqv
      exact hvr ▸ hr
  have hv1_f : v₁ ∈ s.filter (fun r => ‖r‖ < 1) :=
    Multiset.mem_filter.mpr ⟨hmem_s v₁ hv₁_eq, hv1_norm⟩
  have hv2_f : v₂ ∈ s.filter (fun r => ‖r‖ < 1) :=
    Multiset.mem_filter.mpr ⟨hmem_s v₂ hv₂_eq, hv2_norm⟩
  have hcard_ge2 : 2 ≤ (s.filter (fun r => ‖r‖ < 1)).card := by
    have hsub : ({v₁, v₂} : Finset ℂ) ⊆ (s.filter (fun r => ‖r‖ < 1)).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Multiset.mem_toFinset]
      rcases hx with rfl | rfl <;> assumption
    have h1 : 2 = ({v₁, v₂} : Finset ℂ).card := (Finset.card_pair hv_ne).symm
    have h2 : ({v₁, v₂} : Finset ℂ).card ≤ (s.filter (fun r => ‖r‖ < 1)).toFinset.card :=
      Finset.card_le_card hsub
    have h3 : (s.filter (fun r => ‖r‖ < 1)).toFinset.card ≤ (s.filter (fun r => ‖r‖ < 1)).card :=
      Multiset.toFinset_card_le _
    omega
  have hwind_eq := poly_winding_eq_card_roots hc₀_ne hfac
    (fun t => by rw [hp_eq]; exact sub_ne_zero.mpr (hw_bd t))
  have hwind_le := ext_winding_le_two_pi hN hw_im_pos hw_bd
  dsimp only at hwind_eq hwind_le
  have hcard_le1 : ((s.filter (fun r => ‖r‖ < 1)).card : ℝ) ≤ 1 := by
    nlinarith [Real.pi_pos]
  have hcard_ge2_R : (2 : ℝ) ≤ ((s.filter (fun r => ‖r‖ < 1)).card : ℝ) := by exact_mod_cast hcard_ge2
  linarith

theorem koebeRadius_le (N : ℕ) (hN : 2 ≤ N) :
    OMA.S_arxiv_2206_01697.koebeRadius N ≤ koebeConst (N + 2) := by
  by_cases h2 : N = 2
  · subst h2; exact koebe_upper_two
  · have h3 : 3 ≤ N := by omega
    have hle := koebeRadius_le_of_inS (extremalCoeffs_inS h3) (ζ := (-1 : ℂ)) (by simp)
    rw [extremalPoly_neg_one h3, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (koebeConst_pos (m := N + 2) (by omega))] at hle
    exact hle
end

section
theorem main_proof : ∀ N : ℕ, 2 ≤ N →
    OMA.S_arxiv_2206_01697.koebeRadius N =
      1 / 4 * (1 / Real.cos (Real.pi / (N + 2)) ^ 2) := by
  intro N hN
  have hge := koebeRadius_ge N hN
  have hle := koebeRadius_le N hN
  have heq : OMA.S_arxiv_2206_01697.koebeRadius N = koebeConst (N + 2) :=
    le_antisymm hle hge
  rw [heq]
  unfold koebeConst
  push_cast
  rfl
end

end ARXIV2206_01697

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_01697.main :=
  ARXIV2206_01697.main_proof
