import OMAReductions.R_wpc_crouzeix_conjecture_R1
open Algebra renaming algebraMap_eq_smul_one → 𝓓
open Complex renaming exp → 𝒞,continuous_ofReal → 𝒦,star_def → 𝒯,norm_real → 𝒰,continuous_re → 𝒱,norm_exp_ofReal_mul_I → 𝒲,conj_ofReal → 𝒵,ofReal_re → 𝒶,continuous_exp → 𝒸,exp_add → 𝒽,exp_two_pi_mul_I → 𝓀,add_re → 𝓃,normSq_eq_norm_sq → 𝓅,ofReal_im → 𝓆,ofRealCLM → 𝓊,sub_re → 𝓋,re_le_norm → 𝓏,mul_re → 𝓐,conj_re → 𝓔,real_smul → 𝓘,mul_conj → 𝓚,exp_mul_I → 𝓥,exp_conj → 𝓧,conjCLE → 𝓫,mul_im → 𝓭,abs_re_le_norm → 𝓱,exp_int_mul → 𝓳,ofReal_pow → 𝓴,exp_sub → 𝓷,norm_I → 𝓹,neg_im → 𝓺,add_im → 𝓻,sin_neg → 𝔑,reCLM → 𝔒,re → 𝔓,ofReal_zero → 𝔔,ofReal_sin → 𝔖,ofReal_neg → 𝔗,ofReal_cos → 𝔘,norm_mul_exp_arg_mul_I → 𝔙,normSq_sub → 𝔚,normSq → 𝔛,neg_re → 𝔜,ext → 𝔞,exp_zero → 𝔟,exp_pi_mul_I → 𝔡,exp_neg → 𝔢,cos_neg → 𝔣,I_sq → 𝔤,I_re → 𝔥,I_im → 𝔦
open Filter renaming Tendsto → 𝒻,atTop → 𝓑,eventually_of_mem → 𝓮,eventually_atTop → 𝓰,univ_mem → 𝔮,prod_mem_prod → 𝔯
open Filter.Eventually renaming of_forall → 𝒹
open Finset renaming range → 𝓂,sum_range_succ → 𝔧,sum_range_sub' → 𝔨,sum_neg_distrib → 𝔩,sum_mul → 𝔪,sum_le_sum → 𝔫,sum_congr → 𝔬,mul_sum → 𝔭
open Function renaming Periodic → 𝒬,comp_def → 𝓁,Injective → 𝓲,Surjective → 𝔐
open Int renaming lt_floor_add_one → 𝓶,floor_le → 𝔀
open Matrix renaming toEuclideanCLM → 𝒪,l2_opNorm_toEuclideanCLM → 𝓨
open MeasureTheory renaming volume → 𝒢,AEStronglyMeasurable → 𝓌
open Polynomial renaming aeval → 𝒴,derivative → 𝒾,induction_on' → 𝓖,eval_monomial → 𝓗,monomial → 𝓛,eval_add → 𝓜,aeval_monomial → 𝓬,monomial_zero_left → 𝔁,eval_zero → 𝔂,eval_pow → 𝔃,eval_mul → 𝔄,eval_C → 𝔅,derivative_monomial → 𝔇,derivative_add → 𝔈,derivative_C → 𝔉,aeval_mul → 𝔊,aeval_algHom_apply → 𝔍,aeval_C → 𝔎,C → 𝔏
open Real renaming cos → 𝒩,sin → 𝒳,norm_of_nonneg → 𝒿,pi_pos → 𝓇,hasDerivAt_sin → 𝓈,hasDerivAt_cos → 𝓉,cos_add_two_pi → 𝓎,strictAntiOn_cos → 𝓠,sin_add_two_pi → 𝓢,neg_one_le_cos → 𝓣,sin_nonneg_of_nonneg_of_le_pi → 𝓦,dist_eq → 𝓩,norm_eq_abs → 𝓼,sin_neg → 𝓾,cos_abs → 𝓿,cos_nonneg_of_mem_Icc → 𝔲,cos_neg → 𝔳
open Ring renaming inverse → 𝒥,inverse_unit → 𝓸,mul_inverse_cancel → 𝔰,inverse_mul_cancel → 𝔱
open Set renaming uIcc → 𝓍,Ioc_subset_Icc_self → 𝓒,univ → 𝓙,mem_univ → 𝓪,uIoc → 𝓯


-- Step wpc-crouzeix-conjecture.R1.H2: hypothesis H2 of reduction wpc-crouzeix-conjecture.R1
-- Credit: @rongou
-- Formalization of Lorist and Schwenninger (2026, arXiv:2608.03841) via smooth support-function
-- double-layer potentials and an integral-form Lemma 1 in finite dimensions.

open OMA.S_wpc_crouzeix_conjecture
open scoped Matrix.Norms.L2Operator BigOperators

namespace OMA.P_wpc_crouzeix_conjecture_R1_H2

abbrev H (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-! ### Part 1: Basic geometry of the numerical range (compactness, convexity, neighborhood bound) -/

private lemma numericalRange_eq_clm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    numericalRange A =
      {z | ∃ u : H n, ‖u‖ = 1 ∧ inner ℂ u (𝒪                     (n := Fin n) (𝕜 := ℂ) A u) = z} :=
  rfl

private lemma numericalRange_nonempty {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (numericalRange A).Nonempty := by
  let e : H n := PiLp.single 2 ⟨0, hn⟩ (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  exact ⟨inner ℂ e (𝒪                     (n := Fin n) (𝕜 := ℂ) A e), e, he, rfl⟩

private lemma numericalRange_isCompact {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (numericalRange A) := by
  let L := 𝒪                     (n := Fin n) (𝕜 := ℂ) A
  have hS : IsCompact (Metric.sphere (0 : H n) 1) := isCompact_sphere (0 : H n) 1
  have hcont : Continuous (fun u : H n => inner ℂ u (L u)) :=
    continuous_id.inner L.continuous
  have hEq : numericalRange A = (fun u : H n => inner ℂ u (L u)) '' Metric.sphere (0 : H n) 1 := by
    ext z
    simp [numericalRange, L]
  rw [hEq]
  exact hS.image hcont

private lemma numericalRange_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {z : ℂ} (hz : z ∈ numericalRange A) : ‖z‖ ≤ ‖A‖ := by
  rcases hz with ⟨u, hu, rfl⟩
  have hop := (𝒪                     (n := Fin n) (𝕜 := ℂ) A).le_opNorm u
  rw [hu, mul_one, 𝓨                              ] at hop
  calc ‖inner ℂ u (𝒪                     (n := Fin n) (𝕜 := ℂ) A u)‖
      ≤ ‖u‖ * ‖𝒪                     (n := Fin n) (𝕜 := ℂ) A u‖ := norm_inner_le_norm _ _
    _ = ‖𝒪                     (n := Fin n) (𝕜 := ℂ) A u‖ := by rw [hu, one_mul]
    _ ≤ ‖A‖ := hop

/-- Toeplitz-Hausdorff theorem: the numerical range of a complex matrix is convex. -/
private lemma numericalRange_convex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Convex ℝ (numericalRange A) := by
  let L0 := 𝒪                     (n := Fin n) (𝕜 := ℂ) A
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rcases hz₁ with ⟨u, hu, rfl⟩
  rcases hz₂ with ⟨v, hv, rfl⟩
  set z1 : ℂ := inner ℂ u (L0 u)
  set z2 : ℂ := inner ℂ v (L0 v)
  by_cases hzz : z1 = z2
  · refine ⟨u, hu, ?_⟩
    rw [← hzz, ← add_smul, hab, one_smul]
  · have hdiff : z2 - z1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hzz)
    let L : H n →L[ℂ] H n :=
      (z2 - z1)⁻¹ • (L0 - z1 • ContinuousLinearMap.id ℂ (H n))
    have hL_inner : ∀ w : H n, ‖w‖ = 1 →
        inner ℂ w (L w) = (z2 - z1)⁻¹ * (inner ℂ w (L0 w) - z1) := by
      intro w hw
      simp [L, hw]
    have hLu : inner ℂ u (L u) = 0 := by
      rw [hL_inner u hu]
      simp [z1]
    have hLv : inner ℂ v (L v) = 1 := by
      rw [hL_inner v hv]
      exact inv_mul_cancel₀ hdiff
    let g : ℝ → ℝ := fun θ =>
      (𝒞           (↑θ * Complex.I) * inner ℂ u (L v) +
        𝒞           (-(↑θ * Complex.I)) * inner ℂ v (L u)).im
    have hg_cont : Continuous g := by
      fun_prop
    have hg_pi : g Real.pi = -g 0 := by
      simp only [g, 𝔔                  , zero_mul, 𝔟               , one_mul,
        𝔡                   , 𝔢              , inv_neg, inv_one, neg_mul]
      have h1 : (-inner ℂ u (L v) + -inner ℂ v (L u)) = -(inner ℂ u (L v) + inner ℂ v (L u)) := by
        ring
      rw [h1, 𝓺             ]
    have hθ_ex : ∃ θ₀ : ℝ, g θ₀ = 0 := by
      by_cases h0 : 0 ≤ g 0
      · have hmem : (0 : ℝ) ∈ Set.Icc (g Real.pi) (g 0) := ⟨by linarith [hg_pi], h0⟩
        rcases intermediate_value_Icc' 𝓇.le           hg_cont.continuousOn hmem with ⟨θ₀, _, hθ₀⟩
        exact ⟨θ₀, hθ₀⟩
      · have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g Real.pi) := ⟨by linarith, by linarith [hg_pi]⟩
        rcases intermediate_value_Icc 𝓇.le           hg_cont.continuousOn hmem with ⟨θ₀, _, hθ₀⟩
        exact ⟨θ₀, hθ₀⟩
    rcases hθ_ex with ⟨θ₀, hθ₀⟩
    let eθ : ℂ := 𝒞           (↑θ₀ * Complex.I)
    have heθ_norm : ‖eθ‖ = 1 := 𝒲                             θ₀
    have heθ_conj : star eθ = 𝒞           (-(↑θ₀ * Complex.I)) := by
      simp [eθ, ← 𝓧               ]
    let x : ℝ → H n := fun s => ((1 - s : ℝ) : ℂ) • u + (s : ℂ) • (eθ • v)
    have hx_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, x s ≠ 0 := by
      intro s hs hxs
      by_cases hs0 : s = 0
      · simp [x, hs0] at hxs
        rw [hxs, norm_zero] at hu
        norm_num at hu
      · by_cases hs1 : s = 1
        · simp [x, hs1] at hxs
          have heθ_ne : eθ ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at heθ_norm
            norm_num at heθ_norm
          rcases hxs with h0 | hv0
          · exact heθ_ne h0
          · rw [hv0, norm_zero] at hv
            norm_num at hv
        · have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
          have heθ_ne : eθ ≠ 0 := by
            intro h0
            rw [h0, norm_zero] at heθ_norm
            norm_num at heθ_norm
          let c : ℂ := -(((1 - s : ℝ) : ℂ) / ((s : ℂ) * eθ))
          have hv_eq : v = c • u := by
            have h1 : ((s : ℂ) * eθ) • v = -(((1 - s : ℝ) : ℂ) • u) := by
              rw [mul_smul]
              exact eq_neg_of_add_eq_zero_right hxs
            have h2 := congrArg (fun w : H n => ((s : ℂ) * eθ)⁻¹ • w) h1
            simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero hs_ne heθ_ne), one_smul,
              smul_neg] at h2
            simpa [c, div_eq_inv_mul, neg_smul] using h2
          have hLv' : inner ℂ v (L v) = 0 := by
            rw [hv_eq, map_smul, inner_smul_left, inner_smul_right, hLu, mul_zero, mul_zero]
          rw [hLv] at hLv'
          exact one_ne_zero hLv'
    have hx_im : ∀ s : ℝ, (inner ℂ (x s) (L (x s))).im = 0 := by
      intro s
      have h1 : inner ℂ (x s) (L (x s)) =
          ((1 - s : ℝ) : ℂ) * ((1 - s : ℝ) : ℂ) * inner ℂ u (L u) +
          ((1 - s : ℝ) : ℂ) * (s : ℂ) * (eθ * inner ℂ u (L v)) +
          (s : ℂ) * ((1 - s : ℝ) : ℂ) * (star eθ * inner ℂ v (L u)) +
          (s : ℂ) * (s : ℂ) * (star eθ * eθ * inner ℂ v (L v)) := by
        simp only [x, map_add, map_smul, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, 𝒵                  , ← 𝒯               ]
        ring
      have hse : star eθ * eθ = 1 := by
        rw [heθ_conj, ← 𝒽              ]
        simp
      rw [h1, hLu, hLv, hse, mul_zero, zero_add, mul_one, mul_one, heθ_conj]
      have h2 : ((1 - s : ℝ) : ℂ) * (s : ℂ) * (eθ * inner ℂ u (L v)) +
          (s : ℂ) * ((1 - s : ℝ) : ℂ) * (𝒞           (-(↑θ₀ * Complex.I)) * inner ℂ v (L u)) +
          (s : ℂ) * (s : ℂ) =
          (((1 - s) * s : ℝ) : ℂ) *
            (𝒞           (↑θ₀ * Complex.I) * inner ℂ u (L v) +
              𝒞           (-(↑θ₀ * Complex.I)) * inner ℂ v (L u)) +
          ((s * s : ℝ) : ℂ) := by
        push_cast [eθ]
        ring
      rw [h2, 𝓻             , 𝓆                , add_zero, 𝓭             ,
        𝓆                , zero_mul, add_zero, 𝒶                ]
      change ((1 - s) * s) * g θ₀ = 0
      rw [hθ₀, mul_zero]
    let y : ℝ → H n := fun s => ((‖x s‖ : ℂ)⁻¹) • x s
    let r : ℝ → ℝ := fun s => (inner ℂ (y s) (L (y s))).re
    have hx_cont : Continuous x := by fun_prop
    have hy_contOn : ContinuousOn y (Set.Icc 0 1) := by
      have hc : ContinuousOn (fun s : ℝ => ((‖x s‖ : ℂ)⁻¹)) (Set.Icc 0 1) := by
        refine ContinuousOn.inv₀ (𝒦.comp                         hx_cont.norm).continuousOn ?_
        intro s hs
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hx_ne s hs))
      exact hc.smul hx_cont.continuousOn
    have hr_contOn : ContinuousOn r (Set.Icc 0 1) := by
      refine 𝒱.comp_continuousOn                     ?_
      exact hy_contOn.inner (L.continuous.comp_continuousOn hy_contOn)
    have hr0 : r 0 = 0 := by
      have hx0 : x 0 = u := by simp [x]
      have hy0 : y 0 = u := by simp [y, hx0, hu]
      simp [r, hy0, hLu]
    have hr1 : r 1 = 1 := by
      have hx1 : x 1 = eθ • v := by simp [x]
      have hnx1 : ‖x 1‖ = 1 := by rw [hx1, norm_smul, heθ_norm, hv, mul_one]
      have hy1 : y 1 = eθ • v := by
        simp only [y]
        rw [hnx1, hx1]
        simp
      have hse : star eθ * eθ = 1 := by
        rw [heθ_conj, ← 𝒽              ]
        simp
      have hinner1 : inner ℂ (y 1) (L (y 1)) = 1 := by
        rw [hy1, map_smul, inner_smul_left, inner_smul_right, ← 𝒯               , ← mul_assoc,
          hse, one_mul, hLv]
      simp [r, hinner1]
    have hb_mem : b ∈ Set.Icc (r 0) (r 1) := by
      rw [hr0, hr1]
      exact ⟨hb, by linarith⟩
    rcases intermediate_value_Icc zero_le_one hr_contOn hb_mem with ⟨s, hs, hrs⟩
    have hy_norm : ‖y s‖ = 1 := by
      have hpos : 0 < ‖x s‖ := norm_pos_iff.mpr (hx_ne s hs)
      simp [y, norm_smul, 𝒰                , inv_mul_cancel₀ hpos.ne']
    have hy_im : (inner ℂ (y s) (L (y s))).im = 0 := by
      have h1 : inner ℂ (y s) (L (y s)) =
          ((‖x s‖⁻¹ * ‖x s‖⁻¹ : ℝ) : ℂ) * inner ℂ (x s) (L (x s)) := by
        simp only [y, map_smul, inner_smul_left, inner_smul_right, map_inv₀, 𝒵                  ]
        push_cast
        ring
      rw [h1, 𝓭             , 𝓆                , zero_mul, add_zero, hx_im s, mul_zero]
    have hy_val : inner ℂ (y s) (L (y s)) = (b : ℂ) := by
      apply 𝔞          
      · simpa [r] using hrs
      · simpa using hy_im
    refine ⟨y s, hy_norm, ?_⟩
    have hL_y := hL_inner (y s) hy_norm
    rw [hy_val] at hL_y
    have hsolve : inner ℂ (y s) (L0 (y s)) - z1 = (z2 - z1) * (b : ℂ) := by
      have hmul := congrArg (fun w : ℂ => (z2 - z1) * w) hL_y.symm
      simpa [mul_assoc, mul_inv_cancel_left₀ hdiff] using hmul
    have ha_eq : a = 1 - b := by linarith
    have htarget : a • z1 + b • z2 = z1 + (z2 - z1) * (b : ℂ) := by
      rw [ha_eq, 𝓘                , 𝓘                ]
      push_cast
      ring
    rw [htarget]
    exact eq_add_of_sub_eq' hsolve

/-- Uniform polynomial bound on a small neighborhood of the compact numerical range. -/
private lemma exists_nhd_poly_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Polynomial ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ z : ℂ, (∃ w ∈ numericalRange A, ‖z - w‖ ≤ η) →
        ‖p.eval z‖ ≤ sSup ((fun w : ℂ => ‖p.eval w‖) '' numericalRange A) + δ := by
  have hK : IsCompact (numericalRange A) := numericalRange_isCompact A
  have hBdd : BddAbove ((fun w : ℂ => ‖p.eval w‖) '' numericalRange A) :=
    hK.bddAbove_image p.continuous.norm.continuousOn
  have hK1 : IsCompact (Metric.closedBall (0 : ℂ) (‖A‖ + 1)) :=
    isCompact_closedBall (0 : ℂ) (‖A‖ + 1)
  have huc : UniformContinuousOn (fun z : ℂ => p.eval z) (Metric.closedBall (0 : ℂ) (‖A‖ + 1)) :=
    hK1.uniformContinuousOn_of_continuous p.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rcases huc δ hδ with ⟨r, hr_pos, hr⟩
  let η : ℝ := min (r / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (by norm_num)
  refine ⟨η, hη_pos, ?_⟩
  intro z ⟨w, hw, hzw⟩
  have hw_ball : w ∈ Metric.closedBall (0 : ℂ) (‖A‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [numericalRange_norm_le A hw]
  have hz_ball : z ∈ Metric.closedBall (0 : ℂ) (‖A‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ η + ‖A‖ := add_le_add hzw (numericalRange_norm_le A hw)
      _ ≤ 1 / 2 + ‖A‖ := by linarith [min_le_right (r / 2) (1 / 2)]
      _ ≤ ‖A‖ + 1 := by linarith
  have hdist : dist z w < r := by
    rw [dist_eq_norm]
    calc ‖z - w‖ ≤ η := hzw
      _ ≤ r / 2 := min_le_left _ _
      _ < r := half_lt_self hr_pos
  have hdiff : dist (p.eval z) (p.eval w) < δ := hr z hz_ball w hw_ball hdist
  rw [dist_eq_norm] at hdiff
  have hw_le : ‖p.eval w‖ ≤ sSup ((fun u : ℂ => ‖p.eval u‖) '' numericalRange A) :=
    le_csSup hBdd ⟨w, hw, rfl⟩
  have htri : ‖p.eval z‖ - ‖p.eval w‖ ≤ ‖p.eval z - p.eval w‖ := norm_sub_norm_le _ _
  linarith

/-! ### Part 2: Smooth strictly convex support function and boundary curve -/

private noncomputable def supportFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) : ℝ :=
  sSup ((fun z : ℂ => (𝒞           (-(↑θ * Complex.I)) * z).re) '' numericalRange A)

private lemma supportFun_bddAbove {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    BddAbove ((fun z : ℂ => (𝒞           (-(↑θ * Complex.I)) * z).re) '' numericalRange A) := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨z, hz, rfl⟩
  calc (𝒞           (-(↑θ * Complex.I)) * z).re
      ≤ ‖𝒞           (-(↑θ * Complex.I)) * z‖ := 𝓏                  _
    _ = ‖𝒞           (-(↑θ * Complex.I))‖ * ‖z‖ := norm_mul _ _
    _ = ‖z‖ := by
        have h : ‖𝒞           (-(↑θ * Complex.I))‖ = 1 := by
          simpa [neg_mul] using 𝒲                             (-θ)
        rw [h, one_mul]
    _ ≤ ‖A‖ := numericalRange_norm_le A hz

private lemma re_exp_mul_le_supportFun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℝ) {z : ℂ} (hz : z ∈ numericalRange A) :
    (𝒞           (-(↑θ * Complex.I)) * z).re ≤ supportFun A θ :=
  le_csSup (supportFun_bddAbove A θ) ⟨z, hz, rfl⟩

private lemma exists_mem_eq_supportFun {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℝ) :
    ∃ z ∈ numericalRange A, (𝒞           (-(↑θ * Complex.I)) * z).re = supportFun A θ := by
  have hK := numericalRange_isCompact A
  have hne := numericalRange_nonempty hn A
  have hcont : Continuous (fun z : ℂ => (𝒞           (-(↑θ * Complex.I)) * z).re) := by fun_prop
  rcases hK.exists_isMaxOn hne hcont.continuousOn with ⟨z, hz, hmax⟩
  refine ⟨z, hz, le_antisymm (re_exp_mul_le_supportFun A θ hz) ?_⟩
  refine csSup_le (hne.image _) ?_
  rintro r ⟨w, hw, rfl⟩
  exact hmax hw

private lemma supportFun_periodic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    𝒬                 (supportFun A) (2 * Real.pi) := by
  intro θ
  simp only [supportFun]
  congr 1
  ext r
  constructor <;> rintro ⟨z, hz, rfl⟩ <;> refine ⟨z, hz, ?_⟩
  · have h : -(↑(θ + 2 * Real.pi) * Complex.I) = -(↑θ * Complex.I) - 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [h, 𝓷              , 𝓀                       , div_one]
  · have h : -(↑(θ + 2 * Real.pi) * Complex.I) = -(↑θ * Complex.I) - 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [h, 𝓷              , 𝓀                       , div_one]

private lemma supportFun_abs_le {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    |supportFun A θ| ≤ ‖A‖ := by
  rcases exists_mem_eq_supportFun hn A θ with ⟨z, hz, hzeq⟩
  rw [← hzeq]
  calc |(𝒞           (-(↑θ * Complex.I)) * z).re|
      ≤ ‖𝒞           (-(↑θ * Complex.I)) * z‖ := 𝓱                      _
    _ = ‖𝒞           (-(↑θ * Complex.I))‖ * ‖z‖ := norm_mul _ _
    _ = ‖z‖ := by
        have h : ‖𝒞           (-(↑θ * Complex.I))‖ = 1 := by
          simpa [neg_mul] using 𝒲                             (-θ)
        rw [h, one_mul]
    _ ≤ ‖A‖ := numericalRange_norm_le A hz

private lemma norm_exp_I_sub_le (u v : ℝ) :
    ‖𝒞           (-(↑u * Complex.I)) - 𝒞           (-(↑v * Complex.I))‖ ≤ |u - v| := by
  let f : ℝ → ℂ := fun t => 𝒞           (-(↑t * Complex.I))
  have hderiv : ∀ t : ℝ, HasDerivAt f (-Complex.I * f t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => -(↑x * Complex.I)) (-Complex.I) t := by
      change HasDerivAt (-fun y : ℝ => (↑y : ℂ) * Complex.I) (-Complex.I) t
      simpa using ((𝓊.hasDerivAt                 (x := t)).mul_const Complex.I).neg
    have h2 := h1.cexp
    simpa [f, mul_comm] using h2
  have hnorm : ∀ t : ℝ, ‖-Complex.I * f t‖ ≤ 1 := by
    intro t
    rw [norm_mul, norm_neg, 𝓹             , one_mul]
    have h : ‖f t‖ = 1 := by
      simpa [f, neg_mul] using 𝒲                             (-t)
    rw [h]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) (fun t _ => hnorm t) convex_univ
    (𝓪            v) (𝓪            u)
  simpa [f, one_mul, 𝓼               ] using hlip

private lemma supportFun_lip {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) (u v : ℝ) :
    |supportFun A u - supportFun A v| ≤ ‖A‖ * |u - v| := by
  have hstep : ∀ a b : ℝ, supportFun A a - supportFun A b ≤ ‖A‖ * |a - b| := by
    intro a b
    rcases exists_mem_eq_supportFun hn A a with ⟨z, hz, hza⟩
    have hzb := re_exp_mul_le_supportFun A b hz
    have hsub : (𝒞           (-(↑a * Complex.I)) * z).re -
        (𝒞           (-(↑b * Complex.I)) * z).re =
        ((𝒞           (-(↑a * Complex.I)) - 𝒞           (-(↑b * Complex.I))) * z).re := by
      rw [sub_mul, 𝓋             ]
    calc supportFun A a - supportFun A b
        ≤ (𝒞           (-(↑a * Complex.I)) * z).re - (𝒞           (-(↑b * Complex.I)) * z).re := by
          linarith
      _ = ((𝒞           (-(↑a * Complex.I)) - 𝒞           (-(↑b * Complex.I))) * z).re := hsub
      _ ≤ ‖(𝒞           (-(↑a * Complex.I)) - 𝒞           (-(↑b * Complex.I))) * z‖ :=
          𝓏                  _
      _ = ‖𝒞           (-(↑a * Complex.I)) - 𝒞           (-(↑b * Complex.I))‖ * ‖z‖ := norm_mul _ _
      _ ≤ |a - b| * ‖A‖ :=
          mul_le_mul (norm_exp_I_sub_le a b) (numericalRange_norm_le A hz) (norm_nonneg _)
            (abs_nonneg _)
      _ = ‖A‖ * |a - b| := mul_comm _ _
  rw [abs_le]
  refine ⟨?_, hstep u v⟩
  have := hstep v u
  rw [abs_sub_comm] at this
  linarith

private lemma supportFun_continuous {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Continuous (supportFun A) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / (‖A‖ + 1), div_pos hε (by linarith [norm_nonneg A]), ?_⟩
  intro v hv
  rw [𝓩           ] at hv ⊢
  calc |supportFun A v - supportFun A u|
      ≤ ‖A‖ * |v - u| := supportFun_lip hn A v u
    _ ≤ (‖A‖ + 1) * |v - u| := by nlinarith [abs_nonneg (v - u)]
    _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) :=
        mul_lt_mul_of_pos_left hv (by linarith [norm_nonneg A])
    _ = ε := mul_div_cancel₀ ε (by linarith [norm_nonneg A])

private lemma supportFun_second_diff_nonneg {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (u δ : ℝ) :
    0 ≤ supportFun A (u + δ) + supportFun A (u - δ) - 2 * 𝒩        δ * supportFun A u := by
  rcases exists_mem_eq_supportFun hn A u with ⟨z, hz, hzu⟩
  have h1 := re_exp_mul_le_supportFun A (u + δ) hz
  have h2 := re_exp_mul_le_supportFun A (u - δ) hz
  have hexp :
      𝒞           (-(↑(u + δ) * Complex.I)) + 𝒞           (-(↑(u - δ) * Complex.I)) =
      ((2 * 𝒩        δ : ℝ) : ℂ) * 𝒞           (-(↑u * Complex.I)) := by
    have ha : -(↑(u + δ) * Complex.I) = -(↑u * Complex.I) + (-(↑δ * Complex.I)) := by
      push_cast; ring
    have hb : -(↑(u - δ) * Complex.I) = -(↑u * Complex.I) + (↑δ * Complex.I) := by
      push_cast; ring
    rw [ha, hb, 𝒽              , 𝒽              , ← mul_add]
    have hcos : 𝒞           (-(↑δ * Complex.I)) + 𝒞           (↑δ * Complex.I) =
        ((2 * 𝒩        δ : ℝ) : ℂ) := by
      have hneg : -(↑δ * Complex.I) = ↑(-δ) * Complex.I := by push_cast; ring
      rw [hneg, 𝓥                , 𝓥                ]
      simp [𝔣              , 𝔑              ]
      ring
    rw [hcos, mul_comm]
  have hsum :
      (𝒞           (-(↑(u + δ) * Complex.I)) * z).re +
        (𝒞           (-(↑(u - δ) * Complex.I)) * z).re =
      2 * 𝒩        δ * (𝒞           (-(↑u * Complex.I)) * z).re := by
    rw [← 𝓃             , ← add_mul, hexp, mul_assoc, 𝓐             ,
      𝒶                , 𝓆                , zero_mul, sub_zero]
  rw [hzu] at hsum
  linarith

/-- Trigonometric smoothing kernel `phi m t = ((1 + cos t) / 2)^m`. -/
private noncomputable def trigKernel (m : ℕ) (t : ℝ) : ℝ :=
  ((1 + 𝒩        t) / 2) ^ m

private lemma trigKernel_nonneg (m : ℕ) (t : ℝ) : 0 ≤ trigKernel m t := by
  unfold trigKernel
  exact pow_nonneg (by linarith [𝓣                   t]) m

private lemma trigKernel_periodic (m : ℕ) : 𝒬                 (trigKernel m) (2 * Real.pi) := by
  intro t
  simp [trigKernel, 𝓎                  ]

private lemma trigKernel_continuous (m : ℕ) : Continuous (trigKernel m) := by
  unfold trigKernel
  fun_prop

private lemma trigKernel_deriv2 (m : ℕ) :
    ∃ d1 d2 : ℝ → ℝ, Continuous d1 ∧ Continuous d2 ∧
      𝒬                 d1 (2 * Real.pi) ∧ 𝒬                 d2 (2 * Real.pi) ∧
      (∀ t : ℝ, HasDerivAt (trigKernel m) (d1 t) t) ∧
      (∀ t : ℝ, HasDerivAt d1 (d2 t) t) := by
  cases m with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const,
      fun _ => rfl, fun _ => rfl, ?_, fun t => hasDerivAt_const t 0⟩
    intro t
    have hfun : trigKernel 0 = fun _ => (1 : ℝ) := by ext x; simp [trigKernel]
    rw [hfun]
    exact hasDerivAt_const t (1 : ℝ)
  | succ k =>
    let d1 : ℝ → ℝ := fun t =>
      ((k + 1 : ℕ) : ℝ) * ((1 + 𝒩        t) / 2) ^ k * (-𝒳        t / 2)
    have hd1_cont : Continuous d1 := by fun_prop
    have hd1_per : 𝒬                 d1 (2 * Real.pi) := fun t => by
      simp [d1, 𝓎                  , 𝓢                  ]
    have hd1_has : ∀ t : ℝ, HasDerivAt (trigKernel (k + 1)) (d1 t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => (1 + 𝒩        x) / 2) (-𝒳        t / 2) t := by
        simpa using ((𝓉                   t).const_add 1).div_const 2
      have hfun : trigKernel (k + 1) = (fun x : ℝ => (1 + 𝒩        x) / 2) ^ (k + 1) := rfl
      rw [hfun]
      exact h1.pow (k + 1)
    cases k with
    | zero =>
      let d2 : ℝ → ℝ := fun t => -𝒩        t / 2
      refine ⟨d1, d2, hd1_cont, by fun_prop, hd1_per,
        fun t => by simp [d2, 𝓎                  ], hd1_has, ?_⟩
      intro t
      have h1 : HasDerivAt (fun x : ℝ => -𝒳        x / 2) (-𝒩        t / 2) t := by
        simpa using (𝓈                   t).neg.div_const 2
      have hd1_eq : d1 = fun x : ℝ => -𝒳        x / 2 := by ext x; simp [d1]
      rw [hd1_eq]
      exact h1
    | succ j =>
      let d2 : ℝ → ℝ := fun t =>
        (((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * ((1 + 𝒩        t) / 2) ^ j * (-𝒳        t / 2))) *
          (-𝒳        t / 2) +
        (((j + 2 : ℕ) : ℝ) * ((1 + 𝒩        t) / 2) ^ (j + 1)) * (-𝒩        t / 2)
      refine ⟨d1, d2, hd1_cont, by fun_prop, hd1_per,
        fun t => by simp [d2, 𝓎                  , 𝓢                  ], hd1_has, ?_⟩
      intro t
      have ha : HasDerivAt (fun x : ℝ => (1 + 𝒩        x) / 2) (-𝒳        t / 2) t := by
        simpa using ((𝓉                   t).const_add 1).div_const 2
      have hb : HasDerivAt (fun x : ℝ => ((j + 2 : ℕ) : ℝ) * ((1 + 𝒩        x) / 2) ^ (j + 1))
          (((j + 2 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * ((1 + 𝒩        t) / 2) ^ j * (-𝒳        t / 2))) t :=
        (ha.pow (j + 1)).const_mul ((j + 2 : ℕ) : ℝ)
      have hc : HasDerivAt (fun x : ℝ => -𝒳        x / 2) (-𝒩        t / 2) t := by
        simpa using (𝓈                   t).neg.div_const 2
      have hd1_eq : d1 = (fun x : ℝ => ((j + 2 : ℕ) : ℝ) * ((1 + 𝒩        x) / 2) ^ (j + 1)) *
          (fun x : ℝ => -𝒳        x / 2) := rfl
      rw [hd1_eq]
      exact hb.mul hc

private noncomputable def trigNormConst (m : ℕ) : ℝ :=
  ∫ t in (-Real.pi)..Real.pi, trigKernel m t

private lemma trigNormConst_pos (m : ℕ) : 0 < trigNormConst m := by
  unfold trigNormConst
  have hcont : Continuous (trigKernel m) := trigKernel_continuous m
  have hle : -Real.pi ≤ Real.pi := by linarith [𝓇          ]
  have hsub : Set.Icc (-Real.pi / 2) (Real.pi / 2) ⊆ Set.Icc (-Real.pi) Real.pi := by
    intro t ht
    exact ⟨by linarith [ht.1, 𝓇          ], by linarith [ht.2, 𝓇          ]⟩
  have h1 : ∫ _t in (-Real.pi / 2)..(Real.pi / 2), (1 / 2 : ℝ) ^ m ≤
      ∫ t in (-Real.pi / 2)..(Real.pi / 2), trigKernel m t := by
    refine intervalIntegral.integral_mono_on (by linarith [𝓇          ])
      (continuous_const.intervalIntegrable (μ := 𝒢                   ) _ _)
      (hcont.intervalIntegrable (μ := 𝒢                   ) _ _) ?_
    intro t ht
    have hcos : 0 ≤ 𝒩        t :=
      𝔲                          ⟨by linarith [ht.1], by linarith [ht.2]⟩
    unfold trigKernel
    exact pow_le_pow_left₀ (by norm_num) (by linarith) m
  have h2 : ∫ t in (-Real.pi / 2)..(Real.pi / 2), trigKernel m t ≤
      ∫ t in (-Real.pi)..Real.pi, trigKernel m t := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
      (hcont.intervalIntegrable (-Real.pi) (-Real.pi / 2))
      (hcont.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
      (hcont.intervalIntegrable (-Real.pi) (Real.pi / 2))
      (hcont.intervalIntegrable (Real.pi / 2) Real.pi)
    have hleft : 0 ≤ ∫ t in (-Real.pi)..(-Real.pi / 2), trigKernel m t :=
      intervalIntegral.integral_nonneg (by linarith [𝓇          ]) (fun t _ => trigKernel_nonneg m t)
    have hright : 0 ≤ ∫ t in (Real.pi / 2)..Real.pi, trigKernel m t :=
      intervalIntegral.integral_nonneg (by linarith [𝓇          ]) (fun t _ => trigKernel_nonneg m t)
    linarith
  have hval : ∫ t in (-Real.pi / 2)..(Real.pi / 2), (1 / 2 : ℝ) ^ m =
      Real.pi * (1 / 2 : ℝ) ^ m := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hpos : 0 < Real.pi * (1 / 2 : ℝ) ^ m := by positivity
  linarith

private lemma trigNormConst_eq_zero_two_pi (m : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), trigKernel m t = trigNormConst m := by
  have hper := (trigKernel_periodic m).intervalIntegral_add_eq (0 : ℝ) (-Real.pi)
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := zero_add _
  rw [h1, h2] at hper
  exact hper

/-- Helper: differentiate an interval integral with continuous partial derivative on a closed ball. -/
private lemma hasDerivAt_intervalIntegral_of_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} {F F' : ℝ → ℝ → E} {x₀ r : ℝ} (hr : 0 < r)
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Metric.closedBall x₀ r ×ˢ 𝓍        a b))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Metric.closedBall x₀ r ×ˢ 𝓍        a b))
    (hderiv : ∀ x ∈ Metric.ball x₀ r, ∀ t ∈ 𝓍        a b, HasDerivAt (fun u => F u t) (F' x t) x) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Metric.closedBall x₀ r ×ˢ 𝓍        a b) :=
    (isCompact_closedBall x₀ r).prod isCompact_uIcc
  have hbdd : BddAbove ((fun p : ℝ × ℝ => ‖F' p.1 p.2‖) '' (Metric.closedBall x₀ r ×ˢ 𝓍        a b)) :=
    hcomp.bddAbove_image hF'_cont.norm
  obtain ⟨M, hM⟩ := hbdd
  have hM_bound : ∀ x ∈ Metric.ball x₀ r, ∀ t ∈ 𝓍        a b, ‖F' x t‖ ≤ max M 0 := by
    intro x hx t ht
    have hmem : (x, t) ∈ Metric.closedBall x₀ r ×ˢ 𝓍        a b :=
      ⟨Metric.ball_subset_closedBall hx, ht⟩
    exact le_trans (hM ⟨(x, t), hmem, rfl⟩) (le_max_left M 0)
  have hF_meas : ∀ᶠ x in nhds x₀,
      𝓌                                  (F x) (𝒢.restrict                    (𝓯        a b)) := by
    refine 𝓮                        (Metric.ball_mem_nhds x₀ hr) ?_
    intro x hx
    have hcx : ContinuousOn (F x) (𝓍        a b) := by
      have : ContinuousOn (fun t => (x, t)) (𝓍        a b) :=
        continuousOn_const.prodMk continuousOn_id
      exact hF_cont.comp this (fun t ht => ⟨Metric.ball_subset_closedBall hx, ht⟩)
    exact (hcx.mono 𝓒                      ).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (F x₀) 𝒢                    a b := by
    have hc : ContinuousOn (F x₀) (𝓍        a b) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨Metric.mem_closedBall_self hr.le, ht⟩)
    exact hc.intervalIntegrable
  have hF'_meas :
      𝓌                                  (F' x₀) (𝒢.restrict                    (𝓯        a b)) := by
    have hc : ContinuousOn (F' x₀) (𝓍        a b) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨Metric.mem_closedBall_self hr.le, ht⟩)
    exact (hc.mono 𝓒                      ).aestronglyMeasurable measurableSet_Ioc
  have hdom : ∀ᵐ t ∂𝒢                   , t ∈ 𝓯        a b →
      ∀ x ∈ Metric.ball x₀ r, ‖F' x t‖ ≤ max M 0 :=
    𝒹                           (fun t ht x hx => hM_bound x hx t (𝓒                       ht))
  have hder : ∀ᵐ t ∂𝒢                   , t ∈ 𝓯        a b →
      ∀ x ∈ Metric.ball x₀ r, HasDerivAt (fun u => F u t) (F' x t) x :=
    𝒹                           (fun t ht x hx => hderiv x hx t (𝓒                       ht))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ hr) hF_meas hF_int hF'_meas hdom
    intervalIntegrable_const hder).2

/-- A `C^2` function `F >= 0` with `F 0 = 0` and `F' 0 = 0` satisfies `0 <= F'' 0`. -/
private lemma second_deriv_nonneg_of_min_zero {F F' : ℝ → ℝ} {c : ℝ}
    (hF_nn : ∀ t : ℝ, 0 ≤ F t) (hF0 : F 0 = 0) (hF'0 : F' 0 = 0)
    (h1 : ∀ t : ℝ, HasDerivAt F (F' t) t) (h2 : HasDerivAt F' c 0) :
    0 ≤ c := by
  by_contra hc
  push Not at hc
  have hslope : 𝒻              (fun t : ℝ => (F' t - F' 0) / (t - 0)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds c) := by
    have hne : 𝒻              (slope F' 0) (nhdsWithin 0 {0}ᶜ) (nhds c) :=
      hasDerivAt_iff_tendsto_slope.mp h2
    have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
      nhdsWithin_mono 0 (fun t ht => ne_of_gt ht)
    have hm := hne.mono_left hsub
    have heq : (fun t : ℝ => (F' t - F' 0) / (t - 0)) = slope F' 0 := by
      ext t
      rw [slope_def_field]
    rwa [heq]
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (F' t - F' 0) / (t - 0) < 0 :=
    hslope.eventually (gt_mem_nhds hc)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ_pos, hδ⟩
  have hneg : ∀ t ∈ Set.Ioo (0 : ℝ) δ, F' t < 0 := by
    intro t ht
    have hlt := hδ (by rw [𝓩           , sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1
    rw [hF'0, sub_zero, sub_zero] at hlt
    by_contra hnn
    push Not at hnn
    linarith [div_nonneg hnn ht.1.le]
  have hmvt := exists_hasDerivAt_eq_slope F F' (half_pos hδ_pos)
    (fun t _ => (h1 t).continuousAt.continuousWithinAt)
    (fun t _ => h1 t)
  rcases hmvt with ⟨ξ, hξ, hξeq⟩
  have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) δ := ⟨hξ.1, lt_trans hξ.2 (half_lt_self hδ_pos)⟩
  have hF'ξ : F' ξ < 0 := hneg ξ hξ_mem
  have hFpos : 0 ≤ F (δ / 2) := hF_nn (δ / 2)
  have hslope_nn : 0 ≤ (F (δ / 2) - F 0) / (δ / 2 - 0) := by
    rw [hF0, sub_zero, sub_zero]
    exact div_nonneg hFpos (half_pos hδ_pos).le
  linarith

/-- Smooth strictly convex approximation of the support function of `numericalRange A`. -/
private lemma exists_smooth_support {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (h h' h'' : ℝ → ℝ),
      Continuous h ∧ Continuous h' ∧ Continuous h'' ∧
      𝒬                 h (2 * Real.pi) ∧
      𝒬                 h' (2 * Real.pi) ∧
      𝒬                 h'' (2 * Real.pi) ∧
      (∀ θ : ℝ, HasDerivAt h (h' θ) θ) ∧
      (∀ θ : ℝ, HasDerivAt h' (h'' θ) θ) ∧
      (∀ θ : ℝ, supportFun A θ + η / 4 ≤ h θ) ∧
      (∀ θ : ℝ, h θ ≤ supportFun A θ + η) ∧
      (∀ θ : ℝ, η / 2 ≤ h θ + h'' θ) := by
  let δ : ℝ := min (Real.pi / 4) (η / (8 * (‖A‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hη (by linarith [norm_nonneg A]))
  have hδ_lt_pi : δ < Real.pi :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [𝓇          ])
  have hδ_half_lt : δ / 2 < δ := half_lt_self hδ_pos
  have hcos_lt : 𝒩        δ < 𝒩        (δ / 2) :=
    𝓠                     ⟨(half_pos hδ_pos).le, (lt_trans hδ_half_lt hδ_lt_pi).le⟩
      ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_half_lt
  let r0 : ℝ := (1 + 𝒩        (δ / 2)) / 2
  let r1 : ℝ := (1 + 𝒩        δ) / 2
  have hr1_lt_r0 : r1 < r0 := by
    dsimp only [r0, r1]; linarith
  have hr1_nn : 0 ≤ r1 := by
    dsimp only [r1]; linarith [𝓣                   δ]
  have hr0_pos : 0 < r0 := lt_of_le_of_lt hr1_nn hr1_lt_r0
  have hq_lt : r1 / r0 < 1 := (div_lt_one hr0_pos).mpr hr1_lt_r0
  have hq_nn : 0 ≤ r1 / r0 := div_nonneg hr1_nn hr0_pos.le
  have htend : 𝒻              (fun m : ℕ => (r1 / r0) ^ m) 𝓑            (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  let B : ℝ := 2 * (‖A‖ + 1) * (2 * Real.pi / δ)
  have hB_pos : 0 < B := by
    dsimp only [B]
    have h1 : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
    positivity
  have hev := htend.eventually (gt_mem_nhds (div_pos (show 0 < η / 8 by positivity) hB_pos))
  rw [𝓰                      ] at hev
  rcases hev with ⟨m, hm⟩
  have hm_bound : B * (r1 / r0) ^ m < η / 8 := by
    have h := hm m le_rfl
    exact (lt_div_iff₀' hB_pos).mp h
  let c : ℝ := trigNormConst m
  have hc_pos : 0 < c := trigNormConst_pos m
  rcases trigKernel_deriv2 m with ⟨d1, d2, hd1_c, hd2_c, hd1_p, hd2_p, hd1_h, hd2_h⟩
  let g : ℝ → ℝ := fun θ => c⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), supportFun A s * trigKernel m (θ - s)
  let g' : ℝ → ℝ := fun θ => c⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), supportFun A s * d1 (θ - s)
  let g'' : ℝ → ℝ := fun θ => c⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), supportFun A s * d2 (θ - s)
  let h : ℝ → ℝ := fun θ => g θ + η / 2
  have hsf_cont : Continuous (supportFun A) := supportFun_continuous hn A
  have htk_cont : Continuous (trigKernel m) := trigKernel_continuous m
  have hg_deriv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := by
    intro θ
    have hder := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := 2 * Real.pi)
      (x₀ := θ) (r := 1) zero_lt_one
      (F := fun u s => supportFun A s * trigKernel m (u - s))
      (F' := fun u s => supportFun A s * d1 (u - s))
      ((hsf_cont.comp continuous_snd).mul
        (htk_cont.comp (continuous_fst.sub continuous_snd))).continuousOn
      ((hsf_cont.comp continuous_snd).mul
        (hd1_c.comp (continuous_fst.sub continuous_snd))).continuousOn
      (fun u _ s _ => by
        have hcomp := (hd1_h (u - s)).comp u ((hasDerivAt_id u).sub_const s)
        simpa [𝓁                ] using hcomp.const_mul (supportFun A s))
    simpa [g, g'] using hder.const_mul c⁻¹
  have hg'_deriv : ∀ θ : ℝ, HasDerivAt g' (g'' θ) θ := by
    intro θ
    have hder := hasDerivAt_intervalIntegral_of_continuous (a := 0) (b := 2 * Real.pi)
      (x₀ := θ) (r := 1) zero_lt_one
      (F := fun u s => supportFun A s * d1 (u - s))
      (F' := fun u s => supportFun A s * d2 (u - s))
      ((hsf_cont.comp continuous_snd).mul
        (hd1_c.comp (continuous_fst.sub continuous_snd))).continuousOn
      ((hsf_cont.comp continuous_snd).mul
        (hd2_c.comp (continuous_fst.sub continuous_snd))).continuousOn
      (fun u _ s _ => by
        have hcomp := (hd2_h (u - s)).comp u ((hasDerivAt_id u).sub_const s)
        simpa [𝓁                ] using hcomp.const_mul (supportFun A s))
    simpa [g', g''] using hder.const_mul c⁻¹
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr (fun θ => (hg_deriv θ).continuousAt)
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr (fun θ => (hg'_deriv θ).continuousAt)
  have hg''_cont : Continuous g'' := by
    have hF : Continuous (fun p : ℝ × ℝ => supportFun A p.2 * d2 (p.1 - p.2)) := by fun_prop
    have hint : Continuous (fun θ : ℝ => ∫ s in (0 : ℝ)..(2 * Real.pi), supportFun A s * d2 (θ - s)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 (2 * Real.pi)
    exact continuous_const.mul hint
  have hg_per : 𝒬                 g (2 * Real.pi) := by
    intro θ
    simp only [g]
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have : θ + 2 * Real.pi - s = (θ - s) + 2 * Real.pi := by ring
    rw [this, trigKernel_periodic m]
  have hg'_per : 𝒬                 g' (2 * Real.pi) := by
    intro θ
    simp only [g']
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have : θ + 2 * Real.pi - s = (θ - s) + 2 * Real.pi := by ring
    rw [this, hd1_p]
  have hg''_per : 𝒬                 g'' (2 * Real.pi) := by
    intro θ
    simp only [g'']
    congr 1
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have : θ + 2 * Real.pi - s = (θ - s) + 2 * Real.pi := by ring
    rw [this, hd2_p]
  -- Change of variables: g θ = c⁻¹ * ∫ t in (-π)..π, supportFun A (θ - t) * trigKernel m t
  have hg_conv : ∀ θ : ℝ,
      g θ = c⁻¹ * ∫ t in (-Real.pi)..Real.pi, supportFun A (θ - t) * trigKernel m t := by
    intro θ
    simp only [g]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t => supportFun A (θ - t) * trigKernel m t) θ (a := 0) (b := 2 * Real.pi)
    have hsimp : (∫ s in (0 : ℝ)..(2 * Real.pi), supportFun A (θ - (θ - s)) * trigKernel m (θ - s)) =
        ∫ s in (0 : ℝ)..(2 * Real.pi), supportFun A s * trigKernel m (θ - s) := by
      refine intervalIntegral.integral_congr (fun s _ => by ring_nf)
    rw [← hsimp, hsub]
    have hper : 𝒬                 (fun t => supportFun A (θ - t) * trigKernel m t) (2 * Real.pi) := by
      intro t
      dsimp only
      have h1 : θ - (t + 2 * Real.pi) = (θ - t) - 2 * Real.pi := by ring
      rw [h1, (supportFun_periodic A).sub_eq, trigKernel_periodic m]
    have hshift := hper.intervalIntegral_add_eq (θ - 2 * Real.pi) (-Real.pi)
    have h1 : θ - 2 * Real.pi + 2 * Real.pi = θ := by ring
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [h1, h2] at hshift
    rw [sub_zero]
    exact hshift
  -- Curvature: g θ + g'' θ >= 0 for all θ
  have hg_curv : ∀ θ : ℝ, 0 ≤ g θ + g'' θ := by
    intro θ
    let F : ℝ → ℝ := fun u => g (θ + u) + g (θ - u) - 2 * 𝒩        u * g θ
    let F' : ℝ → ℝ := fun u => g' (θ + u) - g' (θ - u) + 2 * 𝒳        u * g θ
    have hF_nn : ∀ u : ℝ, 0 ≤ F u := by
      intro u
      simp only [F, hg_conv]
      have hint1 : IntervalIntegrable (fun t => supportFun A (θ + u - t) * trigKernel m t)
          𝒢                    (-Real.pi) Real.pi :=
        ((hsf_cont.comp (continuous_const.sub continuous_id)).mul htk_cont).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun t => supportFun A (θ - u - t) * trigKernel m t)
          𝒢                    (-Real.pi) Real.pi :=
        ((hsf_cont.comp (continuous_const.sub continuous_id)).mul htk_cont).intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun t => (2 * 𝒩        u * supportFun A (θ - t)) * trigKernel m t)
          𝒢                    (-Real.pi) Real.pi :=
        ((continuous_const.mul (hsf_cont.comp (continuous_const.sub continuous_id))).mul
          htk_cont).intervalIntegrable _ _
      have h3 : 2 * 𝒩        u * (c⁻¹ * (∫ t in (-Real.pi)..Real.pi, supportFun A (θ - t) * trigKernel m t)) =
          c⁻¹ * (∫ t in (-Real.pi)..Real.pi,
            (2 * 𝒩        u * supportFun A (θ - t)) * trigKernel m t) := by
        have hpull : 2 * 𝒩        u * (∫ t in (-Real.pi)..Real.pi, supportFun A (θ - t) * trigKernel m t) =
            ∫ t in (-Real.pi)..Real.pi, (2 * 𝒩        u * supportFun A (θ - t)) * trigKernel m t := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr (fun t _ => by ring)
        calc 2 * 𝒩        u * (c⁻¹ * (∫ t in (-Real.pi)..Real.pi, supportFun A (θ - t) * trigKernel m t))
            = c⁻¹ * (2 * 𝒩        u * (∫ t in (-Real.pi)..Real.pi, supportFun A (θ - t) * trigKernel m t)) := by
              ring
          _ = c⁻¹ * (∫ t in (-Real.pi)..Real.pi, (2 * 𝒩        u * supportFun A (θ - t)) * trigKernel m t) := by
              rw [hpull]
      have hcomb :
          c⁻¹ * (∫ t in (-Real.pi)..Real.pi, supportFun A (θ + u - t) * trigKernel m t) +
          c⁻¹ * (∫ t in (-Real.pi)..Real.pi, supportFun A (θ - u - t) * trigKernel m t) -
          2 * 𝒩        u * (c⁻¹ * (∫ t in (-Real.pi)..Real.pi, supportFun A (θ - t) * trigKernel m t)) =
          c⁻¹ * (∫ t in (-Real.pi)..Real.pi,
            (supportFun A (θ - t + u) + supportFun A (θ - t - u) -
              2 * 𝒩        u * supportFun A (θ - t)) * trigKernel m t) := by
        rw [h3, ← mul_add, ← mul_sub, ← intervalIntegral.integral_add hint1 hint2,
          ← intervalIntegral.integral_sub (hint1.add hint2) hint3]
        congr 1
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        have ha : θ + u - t = θ - t + u := by ring
        have hb : θ - u - t = θ - t - u := by ring
        rw [ha, hb]
        ring
      rw [hcomb]
      refine mul_nonneg (inv_nonneg.mpr hc_pos.le) ?_
      refine intervalIntegral.integral_nonneg (by linarith [𝓇          ]) (fun t _ => ?_)
      exact mul_nonneg (supportFun_second_diff_nonneg hn A (θ - t) u) (trigKernel_nonneg m t)
    have hF0 : F 0 = 0 := by simp [F]; ring
    have hF'0 : F' 0 = 0 := by simp [F']
    have h1 : ∀ u : ℝ, HasDerivAt F (F' u) u := by
      intro u
      have ha : HasDerivAt (fun x => g (θ + x)) (g' (θ + u)) u := by
        simpa [𝓁                ] using (hg_deriv (θ + u)).comp u ((hasDerivAt_id u).const_add θ)
      have hb : HasDerivAt (fun x => g (θ - x)) (-g' (θ - u)) u := by
        simpa [𝓁                ] using (hg_deriv (θ - u)).comp u ((hasDerivAt_id u).const_sub θ)
      have hc' : HasDerivAt (fun x => 2 * 𝒩        x * g θ) (-2 * 𝒳        u * g θ) u := by
        have := ((𝓉                   u).const_mul 2).mul_const (g θ)
        simpa [mul_assoc, neg_mul] using this
      have htot := (ha.add hb).sub hc'
      have heq : g' (θ + u) + -g' (θ - u) - -2 * 𝒳        u * g θ = F' u := by
        dsimp only [F']; ring
      rwa [heq] at htot
    have h2 : HasDerivAt F' (2 * (g θ + g'' θ)) 0 := by
      have ha : HasDerivAt (fun x => g' (θ + x)) (g'' (θ + 0)) 0 := by
        simpa [𝓁                ] using (hg'_deriv (θ + 0)).comp 0 ((hasDerivAt_id 0).const_add θ)
      have hb : HasDerivAt (fun x => g' (θ - x)) (-g'' (θ - 0)) 0 := by
        simpa [𝓁                ] using (hg'_deriv (θ - 0)).comp 0 ((hasDerivAt_id 0).const_sub θ)
      have hc' : HasDerivAt (fun x => 2 * 𝒳        x * g θ) (2 * 𝒩        0 * g θ) 0 := by
        simpa [mul_assoc] using ((𝓈                   0).const_mul 2).mul_const (g θ)
      have htot := (ha.sub hb).add hc'
      have heq : g'' (θ + 0) - -g'' (θ - 0) + 2 * 𝒩        0 * g θ = 2 * (g θ + g'' θ) := by
        simp; ring
      rwa [heq] at htot
    have hnn := second_deriv_nonneg_of_min_zero hF_nn hF0 hF'0 h1 h2
    linarith
  -- Uniform approximation: |g θ - supportFun A θ| <= η / 4
  have hg_approx : ∀ θ : ℝ, |g θ - supportFun A θ| ≤ η / 4 := by
    intro θ
    have hdiff : g θ - supportFun A θ =
        c⁻¹ * (∫ t in (-Real.pi)..Real.pi, (supportFun A (θ - t) - supportFun A θ) * trigKernel m t) := by
      rw [hg_conv θ]
      have h1 : supportFun A θ =
          c⁻¹ * (∫ t in (-Real.pi)..Real.pi, supportFun A θ * trigKernel m t) := by
        rw [intervalIntegral.integral_const_mul]
        change supportFun A θ = c⁻¹ * (supportFun A θ * c)
        field_simp [hc_pos.ne']
      have hintA : IntervalIntegrable (fun t => supportFun A (θ - t) * trigKernel m t)
          𝒢                    (-Real.pi) Real.pi :=
        ((hsf_cont.comp (continuous_const.sub continuous_id)).mul htk_cont).intervalIntegrable _ _
      have hintB : IntervalIntegrable (fun t => supportFun A θ * trigKernel m t)
          𝒢                    (-Real.pi) Real.pi :=
        (continuous_const.mul htk_cont).intervalIntegrable _ _
      nth_rw 1 [h1]
      rw [← mul_sub, ← intervalIntegral.integral_sub hintA hintB]
      congr 1
      refine intervalIntegral.integral_congr (fun t _ => by ring)
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
    -- Lower bound on c >= δ * r0^m
    have hc_ge : δ * r0 ^ m ≤ c := by
      have hsub1 : ∫ _t in (-δ / 2)..(δ / 2), r0 ^ m ≤
          ∫ t in (-δ / 2)..(δ / 2), trigKernel m t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (continuous_const.intervalIntegrable (μ := 𝒢                   ) _ _)
          ((trigKernel_continuous m).intervalIntegrable (μ := 𝒢                   ) _ _) ?_
        intro t ht
        have habs : |t| ≤ δ / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        have hcos : 𝒩        (δ / 2) ≤ 𝒩        t := by
          rw [← 𝓿            t]
          exact 𝓠.antitoneOn                     ⟨abs_nonneg t, by linarith⟩
            ⟨(half_pos hδ_pos).le, by linarith⟩ habs
        exact pow_le_pow_left₀ hr0_pos.le (by dsimp only [r0]; linarith) m
      have hval : ∫ t in (-δ / 2)..(δ / 2), r0 ^ m = δ * r0 ^ m := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hsub2 : ∫ t in (-δ / 2)..(δ / 2), trigKernel m t ≤ c := by
        have hcont := trigKernel_continuous m
        have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
          (hcont.intervalIntegrable (-Real.pi) (-δ / 2))
          (hcont.intervalIntegrable (-δ / 2) (δ / 2))
        have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
          (hcont.intervalIntegrable (-Real.pi) (δ / 2))
          (hcont.intervalIntegrable (δ / 2) Real.pi)
        have hL : 0 ≤ ∫ t in (-Real.pi)..(-δ / 2), trigKernel m t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => trigKernel_nonneg m t)
        have hR : 0 ≤ ∫ t in (δ / 2)..Real.pi, trigKernel m t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => trigKernel_nonneg m t)
        dsimp only [c, trigNormConst]
        linarith
      linarith
    -- Split integral into [-π, -δ], [-δ, δ], [δ, π]
    let f : ℝ → ℝ := fun t => (supportFun A (θ - t) - supportFun A θ) * trigKernel m t
    have hf_cont : Continuous f :=
      ((hsf_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).mul htk_cont
    have hf_abs : |∫ t in (-Real.pi)..Real.pi, f t| ≤
        ∫ t in (-Real.pi)..Real.pi, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs (by linarith [𝓇          ])
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
      (hf_cont.abs.intervalIntegrable (-Real.pi) (-δ))
      (hf_cont.abs.intervalIntegrable (-δ) δ)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
      (hf_cont.abs.intervalIntegrable (-Real.pi) δ)
      (hf_cont.abs.intervalIntegrable δ Real.pi)
    -- Middle part [-δ, δ]
    have hmid : ∫ t in (-δ)..δ, |f t| ≤ (η / 8) * c := by
      have h1 : ∫ t in (-δ)..δ, |f t| ≤ ∫ t in (-δ)..δ, (η / 8) * trigKernel m t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (hf_cont.abs.intervalIntegrable _ _)
          (((trigKernel_continuous m).const_mul (η / 8)).intervalIntegrable _ _) ?_
        intro t ht
        simp only [f, abs_mul, abs_of_nonneg (trigKernel_nonneg m t)]
        refine mul_le_mul_of_nonneg_right ?_ (trigKernel_nonneg m t)
        have hlip := supportFun_lip hn A (θ - t) θ
        have hsub : θ - t - θ = -t := by ring
        rw [hsub, abs_neg] at hlip
        have ht_le : |t| ≤ δ := abs_le.mpr ⟨ht.1, ht.2⟩
        have hδ_le : δ ≤ η / (8 * (‖A‖ + 1)) := min_le_right _ _
        have hA_pos : 0 < ‖A‖ + 1 := by linarith [norm_nonneg A]
        calc |supportFun A (θ - t) - supportFun A θ|
            ≤ ‖A‖ * |t| := hlip
          _ ≤ (‖A‖ + 1) * δ := by nlinarith [norm_nonneg A, abs_nonneg t]
          _ ≤ (‖A‖ + 1) * (η / (8 * (‖A‖ + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le hA_pos.le
          _ = η / 8 := by field_simp [hA_pos.ne']
      have h2 : ∫ t in (-δ)..δ, trigKernel m t ≤ c := by
        have hcont := trigKernel_continuous m
        have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
          (hcont.intervalIntegrable (-Real.pi) (-δ))
          (hcont.intervalIntegrable (-δ) δ)
        have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := 𝒢                   )
          (hcont.intervalIntegrable (-Real.pi) δ)
          (hcont.intervalIntegrable δ Real.pi)
        have hL : 0 ≤ ∫ t in (-Real.pi)..(-δ), trigKernel m t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => trigKernel_nonneg m t)
        have hR : 0 ≤ ∫ t in δ..Real.pi, trigKernel m t :=
          intervalIntegral.integral_nonneg (by linarith) (fun t _ => trigKernel_nonneg m t)
        dsimp only [c, trigNormConst]
        linarith
      rw [intervalIntegral.integral_const_mul] at h1
      nlinarith
    -- Tail bound helper for |t| ∈ [δ, π]
    have htail_pt : ∀ t : ℝ, δ ≤ |t| → |t| ≤ Real.pi → |f t| ≤ 2 * (‖A‖ + 1) * r1 ^ m := by
      intro t hlo hhi
      simp only [f, abs_mul, abs_of_nonneg (trigKernel_nonneg m t)]
      have hsf_diff : |supportFun A (θ - t) - supportFun A θ| ≤ 2 * (‖A‖ + 1) := by
        have h1 := supportFun_abs_le hn A (θ - t)
        have h2 := supportFun_abs_le hn A θ
        have htri := abs_sub (supportFun A (θ - t)) (supportFun A θ)
        linarith
      have hker : trigKernel m t ≤ r1 ^ m := by
        have hcos : 𝒩        t ≤ 𝒩        δ := by
          rw [← 𝓿            t]
          exact 𝓠.antitoneOn                     ⟨hδ_pos.le, hδ_lt_pi.le⟩
            ⟨abs_nonneg t, hhi⟩ hlo
        unfold trigKernel
        exact pow_le_pow_left₀ (by linarith [𝓣                   t]) (by dsimp only [r1]; linarith) m
      exact mul_le_mul hsf_diff hker (trigKernel_nonneg m t) (by linarith [norm_nonneg A])
    have hleft_tail : ∫ t in (-Real.pi)..(-δ), |f t| ≤
        (Real.pi - δ) * (2 * (‖A‖ + 1) * r1 ^ m) := by
      have h1 : ∫ t in (-Real.pi)..(-δ), |f t| ≤
          ∫ _t in (-Real.pi)..(-δ), (2 * (‖A‖ + 1) * r1 ^ m) :=
        intervalIntegral.integral_mono_on (by linarith) (hf_cont.abs.intervalIntegrable _ _)
          intervalIntegrable_const (fun t ht => htail_pt t
            (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
            (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have hright_tail : ∫ t in δ..Real.pi, |f t| ≤
        (Real.pi - δ) * (2 * (‖A‖ + 1) * r1 ^ m) := by
      have h1 : ∫ t in δ..Real.pi, |f t| ≤
          ∫ _t in δ..Real.pi, (2 * (‖A‖ + 1) * r1 ^ m) :=
        intervalIntegral.integral_mono_on (by linarith) (hf_cont.abs.intervalIntegrable _ _)
          intervalIntegrable_const (fun t ht => htail_pt t
            (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
            (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.2))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith
    have htails : (∫ t in (-Real.pi)..(-δ), |f t|) + (∫ t in δ..Real.pi, |f t|) ≤ (η / 8) * c := by
      have h1 : (Real.pi - δ) * (2 * (‖A‖ + 1) * r1 ^ m) +
          (Real.pi - δ) * (2 * (‖A‖ + 1) * r1 ^ m) ≤
          2 * Real.pi * (2 * (‖A‖ + 1) * r1 ^ m) := by
        have hnn : 0 ≤ 2 * (‖A‖ + 1) * r1 ^ m := by
          have : 0 ≤ ‖A‖ + 1 := by linarith [norm_nonneg A]
          positivity
        nlinarith
      have h2 : 2 * Real.pi * (2 * (‖A‖ + 1) * r1 ^ m) = B * (r1 / r0) ^ m * (δ * r0 ^ m) := by
        have hr0m : r0 ^ m ≠ 0 := (pow_pos hr0_pos m).ne'
        have hr : (r1 / r0) ^ m * r0 ^ m = r1 ^ m := by
          rw [div_pow, div_mul_cancel₀ _ hr0m]
        have hd : 2 * Real.pi / δ * δ = 2 * Real.pi := div_mul_cancel₀ _ hδ_pos.ne'
        calc 2 * Real.pi * (2 * (‖A‖ + 1) * r1 ^ m)
            = (2 * Real.pi / δ * δ) * (2 * (‖A‖ + 1) * ((r1 / r0) ^ m * r0 ^ m)) := by
              rw [hd, hr]
          _ = B * (r1 / r0) ^ m * (δ * r0 ^ m) := by
              dsimp only [B]; ring
      have h3 : B * (r1 / r0) ^ m * (δ * r0 ^ m) ≤ (η / 8) * c := by
        have hpos1 : 0 ≤ δ * r0 ^ m := by positivity
        calc B * (r1 / r0) ^ m * (δ * r0 ^ m)
            ≤ (η / 8) * (δ * r0 ^ m) := mul_le_mul_of_nonneg_right hm_bound.le hpos1
          _ ≤ (η / 8) * c := mul_le_mul_of_nonneg_left hc_ge (by positivity)
      linarith
    have htot : ∫ t in (-Real.pi)..Real.pi, |f t| ≤ (η / 4) * c := by
      linarith
    calc c⁻¹ * |∫ t in (-Real.pi)..Real.pi, f t|
        ≤ c⁻¹ * ∫ t in (-Real.pi)..Real.pi, |f t| :=
          mul_le_mul_of_nonneg_left hf_abs (inv_nonneg.mpr hc_pos.le)
      _ ≤ c⁻¹ * ((η / 4) * c) := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hc_pos.le)
      _ = η / 4 := by field_simp [hc_pos.ne']
  refine ⟨h, g', g'', hg_cont.add continuous_const, hg'_cont, hg''_cont,
    fun θ => by simp [h, hg_per θ], hg'_per, hg''_per,
    fun θ => by simpa [h] using (hg_deriv θ).add_const (η / 2),
    hg'_deriv, ?_, ?_, ?_⟩
  · intro θ
    have := (abs_le.mp (hg_approx θ)).1
    dsimp only [h]; linarith
  · intro θ
    have := (abs_le.mp (hg_approx θ)).2
    dsimp only [h]; linarith
  · intro θ
    dsimp only [h]
    linarith [hg_curv θ]

/-- ODE support-function inequality: if `h + h'' >= 0`, then `Re(e^{-i φ} σ(θ)) <= h(φ)`. -/
private lemma re_exp_mul_curve_le {h h' h'' : ℝ → ℝ}
    (hh_per : 𝒬                 h (2 * Real.pi))
    (hh''_cont : Continuous h'')
    (hd1 : ∀ t : ℝ, HasDerivAt h (h' t) t)
    (hd2 : ∀ t : ℝ, HasDerivAt h' (h'' t) t)
    (hcurv : ∀ t : ℝ, 0 ≤ h t + h'' t) (θ φ : ℝ) :
    (𝒞           (-(↑φ * Complex.I)) *
      (𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ)))).re ≤ h φ := by
  let g : ℝ → ℝ := fun u => h u - (𝒩        (u - θ) * h θ + 𝒳        (u - θ) * h' θ)
  let g' : ℝ → ℝ := fun u => h' u - (-𝒳        (u - θ) * h θ + 𝒩        (u - θ) * h' θ)
  have hre : (𝒞           (-(↑φ * Complex.I)) *
      (𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ)))).re =
      𝒩        (φ - θ) * h θ + 𝒳        (φ - θ) * h' θ := by
    rw [← mul_assoc, ← 𝒽              ]
    have harg : -(↑φ * Complex.I) + ↑θ * Complex.I = (↑(θ - φ) : ℂ) * Complex.I := by
      push_cast; ring
    have hcos : 𝒩        (θ - φ) = 𝒩        (φ - θ) := by
      rw [← 𝔳           ]; congr 1; ring
    have hsin : 𝒳        (θ - φ) = -𝒳        (φ - θ) := by
      rw [← 𝓾           ]; congr 1; ring
    rw [harg, 𝓥                , ← 𝔘                 , ← 𝔖                 , hcos, hsin]
    simp only [𝓐             , 𝓭             , 𝓃             , 𝓻             ,
      𝒶                , 𝓆                , 𝔥           , 𝔦           ,
      𝔜             , 𝓺             , 𝔗                 ]
    ring
  rw [hre]
  suffices hnn : 0 ≤ g φ by dsimp only [g] at hnn; linarith
  have hg_per : 𝒬                 g (2 * Real.pi) := by
    intro u
    have h1 : u + 2 * Real.pi - θ = (u - θ) + 2 * Real.pi := by ring
    simp [g, hh_per u, h1, 𝓎                  , 𝓢                  ]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hsub : HasDerivAt (fun x : ℝ => x - θ) 1 t := (hasDerivAt_id t).sub_const θ
    have hc : HasDerivAt (fun x : ℝ => 𝒩        (x - θ) * h θ) (-𝒳        (t - θ) * h θ) t := by
      simpa using ((𝓉                   (t - θ)).comp t hsub).mul_const (h θ)
    have hs : HasDerivAt (fun x : ℝ => 𝒳        (x - θ) * h' θ) (𝒩        (t - θ) * h' θ) t := by
      simpa using ((𝓈                   (t - θ)).comp t hsub).mul_const (h' θ)
    exact (hd1 t).sub (hc.add hs)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (h'' t + (h t - g t)) t := by
    intro t
    have hsub : HasDerivAt (fun x : ℝ => x - θ) 1 t := (hasDerivAt_id t).sub_const θ
    have hs : HasDerivAt (fun x : ℝ => -𝒳        (x - θ) * h θ) (-𝒩        (t - θ) * h θ) t := by
      simpa using ((𝓈                   (t - θ)).comp t hsub).neg.mul_const (h θ)
    have hc : HasDerivAt (fun x : ℝ => 𝒩        (x - θ) * h' θ) (-𝒳        (t - θ) * h' θ) t := by
      simpa using ((𝓉                   (t - θ)).comp t hsub).mul_const (h' θ)
    have htot := (hd2 t).sub (hs.add hc)
    have heq : h'' t - (-𝒩        (t - θ) * h θ + -𝒳        (t - θ) * h' θ) =
        h'' t + (h t - g t) := by
      dsimp only [g]; ring
    rwa [heq] at htot
  have hg_int : ∀ u : ℝ, g u = ∫ t in θ..u, 𝒳        (u - t) * (h t + h'' t) := by
    intro u
    let F : ℝ → ℝ := fun t => 𝒳        (u - t) * g' t + 𝒩        (u - t) * g t
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (𝒳        (u - t) * (h t + h'' t)) t := by
      intro t
      have hsub : HasDerivAt (fun x : ℝ => u - x) (-1) t := (hasDerivAt_id t).const_sub u
      have h1 : HasDerivAt (fun x : ℝ => 𝒳        (u - x)) (-𝒩        (u - t)) t := by
        simpa [𝓁                ] using (𝓈                   (u - t)).comp t hsub
      have h2 : HasDerivAt (fun x : ℝ => 𝒩        (u - x)) (𝒳        (u - t)) t := by
        simpa [𝓁                ] using (𝓉                   (u - t)).comp t hsub
      have htot := (h1.mul (hg'_deriv t)).add (h2.mul (hg_deriv t))
      have heq : -𝒩        (u - t) * g' t + 𝒳        (u - t) * (h'' t + (h t - g t)) +
          (𝒳        (u - t) * g t + 𝒩        (u - t) * g' t) =
          𝒳        (u - t) * (h t + h'' t) := by ring
      rwa [heq] at htot
    have hh_cont : Continuous h := continuous_iff_continuousAt.mpr (fun t => (hd1 t).continuousAt)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := θ) (b := u)
      (fun t _ => hF_deriv t)
      ((by fun_prop : Continuous (fun t => 𝒳        (u - t) * (h t + h'' t))).intervalIntegrable θ u)
    have hFu : F u = g u := by simp [F]
    have hFθ : F θ = 0 := by simp [F, g, g']
    linarith
  -- Shift φ by integer multiple of 2π into [θ - π, θ + π]
  let k : ℤ := ⌊(φ - (θ - Real.pi)) / (2 * Real.pi)⌋
  let u : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  have hu_ge : θ - Real.pi ≤ u := by
    have hk : (k : ℝ) ≤ (φ - (θ - Real.pi)) / (2 * Real.pi) := 𝔀            _
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk
    dsimp only [u]; linarith
  have hu_le : u ≤ θ + Real.pi := by
    have hk : (φ - (θ - Real.pi)) / (2 * Real.pi) < (k : ℝ) + 1 := 𝓶                    _
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk
    dsimp only [u]; linarith
  have hgu : g φ = g u := by
    have hφ : φ = u + (k : ℝ) * (2 * Real.pi) := by dsimp only [u]; ring
    rw [hφ, hg_per.int_mul k u]
  rw [hgu, hg_int u]
  by_cases hθu : θ ≤ u
  · refine intervalIntegral.integral_nonneg hθu (fun t ht => ?_)
    exact mul_nonneg (𝓦                                  (by linarith [ht.2]) (by linarith [ht.1]))
      (hcurv t)
  · rw [intervalIntegral.integral_symm]
    have hneg : -(∫ t in u..θ, 𝒳        (u - t) * (h t + h'' t)) =
        ∫ t in u..θ, 𝒳        (t - u) * (h t + h'' t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      have : u - t = -(t - u) := by ring
      rw [this, 𝓾           ]; ring
    rw [hneg]
    refine intervalIntegral.integral_nonneg (le_of_not_ge hθu) (fun t ht => ?_)
    exact mul_nonneg (𝓦                                  (by linarith [ht.1]) (by linarith [ht.2]))
      (hcurv t)

/-- If `Re(e^{-i φ} z) <= supportFun A φ + η` for all `φ`, then `dist(z, numericalRange A) <= η`. -/
private lemma exists_mem_numericalRange_dist_le {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) {z : ℂ} {η : ℝ} (hη : 0 ≤ η)
    (hbound : ∀ φ : ℝ, (𝒞           (-(↑φ * Complex.I)) * z).re ≤ supportFun A φ + η) :
    ∃ w ∈ numericalRange A, ‖z - w‖ ≤ η := by
  have hK := numericalRange_isCompact A
  have hne := numericalRange_nonempty hn A
  have hconv := numericalRange_convex A
  have hcont : Continuous (fun w : ℂ => ‖z - w‖) := by fun_prop
  rcases hK.exists_isMinOn hne hcont.continuousOn with ⟨w, hw, hmin⟩
  refine ⟨w, hw, ?_⟩
  by_cases hzw : z = w
  · simp [hzw, hη]
  · set d : ℝ := ‖z - w‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    let φ : ℝ := (z - w).arg
    have hpolar : (d : ℂ) * 𝒞           (↑φ * Complex.I) = z - w :=
      𝔙                              (z - w)
    have hhalf : ∀ u ∈ numericalRange A,
        (𝒞           (-(↑φ * Complex.I)) * (u - w)).re ≤ 0 := by
      intro u hu
      by_contra hpos
      push Not at hpos
      set a : ℝ := (𝒞           (-(↑φ * Complex.I)) * (u - w)).re
      have hre_conj : ((star (z - w)) * (u - w)).re = d * a := by
        have hst : star (z - w) = (d : ℂ) * 𝒞           (-(↑φ * Complex.I)) := by
          rw [← hpolar, star_mul, 𝒯               , 𝒵                  , ← 𝓧               ]
          simp [mul_comm]
        rw [hst, mul_assoc, 𝓐             , 𝒶                , 𝓆                , zero_mul, sub_zero]
      let t : ℝ := min 1 ((d * a) / (‖u - w‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (mul_pos hd_pos hpos) (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have hwt_mem : (1 - t) • w + t • u ∈ numericalRange A :=
        hconv hw hu (by linarith) ht_pos.le (by ring)
      have hmin_t : d ≤ ‖z - ((1 - t) • w + t • u)‖ := hmin hwt_mem
      have hvec : z - ((1 - t) • w + t • u) = (z - w) - (t : ℂ) * (u - w) := by
        rw [𝓘                , 𝓘                ]
        push_cast; ring
      have hsq_le : d ^ 2 ≤ ‖(z - w) - (t : ℂ) * (u - w)‖ ^ 2 := by
        rw [← hvec]
        exact pow_le_pow_left₀ hd_pos.le hmin_t 2
      have hsq_exp : ‖(z - w) - (t : ℂ) * (u - w)‖ ^ 2 =
          d ^ 2 - 2 * t * (d * a) + t ^ 2 * ‖u - w‖ ^ 2 := by
        have hns : ∀ ξ : ℂ, ‖ξ‖ ^ 2 = 𝔛              ξ := fun ξ => (𝓅                         ξ).symm
        rw [hns, 𝔚                 , ← hns, ← hns, norm_mul, 𝒰                ,
          𝒿                   ht_pos.le, mul_pow]
        have hinner : (z - w) * star ((t : ℂ) * (u - w)) =
            (t : ℂ) * ((z - w) * star (u - w)) := by
          rw [star_mul, 𝒯               , 𝒵                  ]; ring
        have hre2 : ((z - w) * star ((t : ℂ) * (u - w))).re = t * (d * a) := by
          rw [hinner, 𝓐             , 𝒶                , 𝓆                , zero_mul, sub_zero]
          have hst : ((z - w) * star (u - w)).re = (star (z - w) * (u - w)).re := by
            have := 𝓔               ((z - w) * star (u - w))
            rw [← 𝒯               , star_mul, star_star, mul_comm] at this
            exact this.symm
          rw [hst, hre_conj]
        have hre3 : 𝔓          ((z - w) * (starRingEnd ℂ) ((t : ℂ) * (u - w))) = t * (d * a) := by
          simpa [𝒯               ] using hre2
        dsimp only [d]
        rw [hre3]
        ring
      have hlt : t * ‖u - w‖ ^ 2 < 2 * (d * a) := by
        have ht_le : t ≤ (d * a) / (‖u - w‖ ^ 2 + 1) := min_le_right _ _
        have hden : 0 < ‖u - w‖ ^ 2 + 1 := by positivity
        have h1 : t * (‖u - w‖ ^ 2 + 1) ≤ d * a := (le_div_iff₀ hden).mp ht_le
        have h2 : 0 < d * a := mul_pos hd_pos hpos
        nlinarith
      nlinarith
    have hsf_le : supportFun A φ ≤ (𝒞           (-(↑φ * Complex.I)) * w).re := by
      refine csSup_le (hne.image _) ?_
      rintro r ⟨u, hu, rfl⟩
      have h := hhalf u hu
      rw [mul_sub, 𝓋             ] at h
      linarith
    have hz_val : (𝒞           (-(↑φ * Complex.I)) * z).re =
        (𝒞           (-(↑φ * Complex.I)) * w).re + d := by
      have h1 : z = w + (d : ℂ) * 𝒞           (↑φ * Complex.I) := by
        rw [hpolar]; ring
      rw [h1, mul_add, 𝓃             ]
      have h2 : 𝒞           (-(↑φ * Complex.I)) * ((d : ℂ) * 𝒞           (↑φ * Complex.I)) =
          (d : ℂ) := by
        rw [mul_left_comm, ← 𝒽              ]
        simp
      rw [h2, 𝒶                ]
    linarith [hbound φ]

/-! ### Part 3: Operator calculus, Cauchy homotopy, and the double-layer kernel -/

/-- A CLM on finite-dimensional `H n` bounded below by `c > 0` is a unit with inverse norm `<= c⁻¹`. -/
private lemma clm_isUnit_of_lower_bound {n : ℕ} {M : H n →L[ℂ] H n} {c : ℝ}
    (hc : 0 < c) (hlow : ∀ x : H n, c * ‖x‖ ≤ ‖M x‖) :
    IsUnit M ∧ ‖𝒥            M‖ ≤ c⁻¹ := by
  have hinj : 𝓲                  M := by
    intro x y hxy
    have h0 : ‖M (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    have hle : c * ‖x - y‖ ≤ 0 := h0 ▸ hlow (x - y)
    have hn0 : ‖x - y‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn0)
  have hsurj : 𝔐                   M :=
    LinearMap.injective_iff_surjective.mp (show 𝓲                  M.toLinearMap from hinj)
  let e : H n ≃L[ℂ] H n := ContinuousLinearEquiv.ofBijective M
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  let u : (H n →L[ℂ] H n)ˣ :=
    { val := M
      inv := e.symm.toContinuousLinearMap
      val_inv := by
        ext x
        exact congrArg (fun v : H n => v.ofLp _) (e.apply_symm_apply x)
      inv_val := by
        ext x
        exact congrArg (fun v : H n => v.ofLp _) (e.symm_apply_apply x) }
  have hu : IsUnit M := ⟨u, rfl⟩
  have hinv : 𝒥            M = e.symm.toContinuousLinearMap := by
    change 𝒥            (u : H n →L[ℂ] H n) = (↑u⁻¹ : H n →L[ℂ] H n)
    exact 𝓸                 u
  refine ⟨hu, ?_⟩
  rw [hinv]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) (fun y => ?_)
  have h1 := hlow (e.symm y)
  have h2 : M (e.symm y) = y := e.apply_symm_apply y
  rw [h2] at h1
  calc ‖e.symm.toContinuousLinearMap y‖ = c⁻¹ * (c * ‖e.symm y‖) := by
        change ‖e.symm y‖ = c⁻¹ * (c * ‖e.symm y‖)
        field_simp [hc.ne']
    _ ≤ c⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)

private lemma clm_mul_ringInverse {n : ℕ} {M : H n →L[ℂ] H n} (hM : IsUnit M) :
    M * 𝒥            M = 1 :=
  𝔰                       M hM

private lemma clm_ringInverse_mul {n : ℕ} {M : H n →L[ℂ] H n} (hM : IsUnit M) :
    𝒥            M * M = 1 :=
  𝔱                       M hM

private lemma clm_ringInverse_sub {n : ℕ} {A B : H n →L[ℂ] H n}
    (hA : IsUnit A) (hB : IsUnit B) :
    𝒥            A - 𝒥            B = -(𝒥            A * (A - B) * 𝒥            B) := by
  calc 𝒥            A - 𝒥            B
      = 𝒥            A * 1 - 1 * 𝒥            B := by rw [mul_one, one_mul]
    _ = 𝒥            A * (B * 𝒥            B) - (𝒥            A * A) * 𝒥            B := by
        rw [clm_mul_ringInverse hB, clm_ringInverse_mul hA]
    _ = -(𝒥            A * (A - B) * 𝒥            B) := by
        rw [mul_sub, sub_mul, neg_sub, mul_assoc, mul_assoc]

private lemma clm_ringInverse_continuousOn' {X : Type*} [TopologicalSpace X] {n : ℕ}
    {U : X → (H n →L[ℂ] H n)} {S : Set X} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ContinuousOn U S)
    (hunit : ∀ x ∈ S, IsUnit (U x) ∧ ‖𝒥            (U x)‖ ≤ C) :
    ContinuousOn (fun x => 𝒥            (U x)) S := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (C * C + 1) := div_pos hε (by positivity)
  have hU := Metric.tendsto_nhds.mp (hcont x₀ hx₀) (ε / (C * C + 1)) hδ
  have hev : ∀ᶠ x in nhdsWithin x₀ S, x ∈ S ∧ dist (U x) (U x₀) < ε / (C * C + 1) :=
    eventually_nhdsWithin_of_forall (fun _ hx => hx) |>.and hU
  refine hev.mono (fun x ⟨hxS, hdist⟩ => ?_)
  rw [dist_eq_norm] at hdist ⊢
  rw [clm_ringInverse_sub (hunit x hxS).1 (hunit x₀ hx₀).1, norm_neg]
  have h1 : ‖𝒥            (U x) * (U x - U x₀) * 𝒥            (U x₀)‖ ≤
      C * ‖U x - U x₀‖ * C := by
    calc ‖𝒥            (U x) * (U x - U x₀) * 𝒥            (U x₀)‖
        ≤ ‖𝒥            (U x) * (U x - U x₀)‖ * ‖𝒥            (U x₀)‖ := norm_mul_le _ _
      _ ≤ (‖𝒥            (U x)‖ * ‖U x - U x₀‖) * ‖𝒥            (U x₀)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (C * ‖U x - U x₀‖) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hunit x hxS).2 (norm_nonneg _))
            (hunit x₀ hx₀).2 (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
  have hden : 0 < C * C + 1 := by positivity
  calc ‖𝒥            (U x) * (U x - U x₀) * 𝒥            (U x₀)‖
      ≤ C * ‖U x - U x₀‖ * C := h1
    _ = (C * C) * ‖U x - U x₀‖ := by ring
    _ ≤ (C * C + 1) * ‖U x - U x₀‖ := by nlinarith [norm_nonneg (U x - U x₀)]
    _ < (C * C + 1) * (ε / (C * C + 1)) := mul_lt_mul_of_pos_left hdist hden
    _ = ε := mul_div_cancel₀ ε hden.ne'

private lemma clm_hasDerivAt_ringInverse {n : ℕ} {U : ℝ → (H n →L[ℂ] H n)}
    {U' : H n →L[ℂ] H n} {t₀ : ℝ}
    (hU : HasDerivAt U U' t₀)
    (hunit0 : IsUnit (U t₀))
    (hunit_ev : ∀ᶠ t in nhds t₀, IsUnit (U t))
    (hR_cont : ContinuousAt (fun t => 𝒥            (U t)) t₀) :
    HasDerivAt (fun t => 𝒥            (U t))
      (-(𝒥            (U t₀) * U' * 𝒥            (U t₀))) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslopeU : 𝒻              (slope U t₀) (nhdsWithin t₀ {t₀}ᶜ) (nhds U') :=
    hasDerivAt_iff_tendsto_slope.mp hU
  have hR_t : 𝒻              (fun t => 𝒥            (U t)) (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (𝒥            (U t₀))) :=
    hR_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod : 𝒻             
      (fun t => -(𝒥            (U t) * slope U t₀ t * 𝒥            (U t₀)))
      (nhdsWithin t₀ {t₀}ᶜ)
      (nhds (-(𝒥            (U t₀) * U' * 𝒥            (U t₀)))) :=
    ((hR_t.mul hslopeU).mul tendsto_const_nhds).neg
  refine hprod.congr' ?_
  have hev : ∀ᶠ t in nhdsWithin t₀ {t₀}ᶜ, IsUnit (U t) :=
    hunit_ev.filter_mono nhdsWithin_le_nhds
  refine hev.mono (fun t ht => ?_)
  dsimp only
  simp only [slope_def_module]
  rw [clm_ringInverse_sub ht hunit0, smul_neg, mul_smul_comm, smul_mul_assoc]

/-- Real-linear continuous adjoint map on `H n →L[ℂ] H n`. -/
private noncomputable def starCLM (n : ℕ) : (H n →L[ℂ] H n) →L[ℝ] (H n →L[ℂ] H n) :=
  LinearMap.mkContinuous
    { toFun := fun T => star T
      map_add' := fun A B => star_add A B
      map_smul' := fun r A => by
        change star (r • A) = r • star A
        have h1 : r • A = (r : ℂ) • A := (IsScalarTower.algebraMap_smul ℂ r A).symm
        have h2 : r • star A = (r : ℂ) • star A := (IsScalarTower.algebraMap_smul ℂ r (star A)).symm
        rw [h1, h2, star_smul, 𝒯               , 𝒵                  ] }
    1 (fun T => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, ContinuousLinearMap.star_eq_adjoint]
      exact (ContinuousLinearMap.adjoint.norm_map T).le)

private lemma star_intervalIntegral {n : ℕ} {a b : ℝ} {F : ℝ → (H n →L[ℂ] H n)}
    (hF : IntervalIntegrable F 𝒢                    a b) :
    star (∫ t in a..b, F t) = ∫ t in a..b, star (F t) :=
  ((starCLM n).intervalIntegral_comp_comm hF).symm

private lemma mul_left_intervalIntegral {n : ℕ} (A : H n →L[ℂ] H n) {a b : ℝ}
    {F : ℝ → (H n →L[ℂ] H n)} (hF : IntervalIntegrable F 𝒢                    a b) :
    A * (∫ t in a..b, F t) = ∫ t in a..b, A * F t :=
  ((ContinuousLinearMap.mul ℂ (H n →L[ℂ] H n) A).intervalIntegral_comp_comm hF).symm

private lemma mul_right_intervalIntegral {n : ℕ} (A : H n →L[ℂ] H n) {a b : ℝ}
    {F : ℝ → (H n →L[ℂ] H n)} (hF : IntervalIntegrable F 𝒢                    a b) :
    (∫ t in a..b, F t) * A = ∫ t in a..b, F t * A :=
  (((ContinuousLinearMap.mul ℂ (H n →L[ℂ] H n)).flip A).intervalIntegral_comp_comm hF).symm

private lemma apply_intervalIntegral {n : ℕ} (v : H n) {a b : ℝ}
    {F : ℝ → (H n →L[ℂ] H n)} (hF : IntervalIntegrable F 𝒢                    a b) :
    (∫ t in a..b, F t) v = ∫ t in a..b, F t v :=
  ((ContinuousLinearMap.apply ℂ (H n) v).intervalIntegral_comp_comm hF).symm

private lemma inner_intervalIntegral_right {n : ℕ} (u : H n) {a b : ℝ}
    {f : ℝ → H n} (hf : IntervalIntegrable f 𝒢                    a b) :
    inner ℂ u (∫ t in a..b, f t) = ∫ t in a..b, inner ℂ u (f t) :=
  ((innerSL ℂ u).intervalIntegral_comp_comm hf).symm

private lemma re_intervalIntegral {a b : ℝ} {f : ℝ → ℂ}
    (hf : IntervalIntegrable f 𝒢                    a b) :
    (∫ t in a..b, f t).re = ∫ t in a..b, (f t).re :=
  (𝔒.intervalIntegral_comp_comm             hf).symm

/-- Neumann geometric series for a strict contraction in `H n →L[ℂ] H n`. -/
private lemma hasSum_geom_clm {n : ℕ} {T : H n →L[ℂ] H n} (hT : ‖T‖ < 1) :
    HasSum (fun k : ℕ => T ^ k) (𝒥            (1 - T)) := by
  have h1sub : IsUnit (1 - T) := by
    refine (clm_isUnit_of_lower_bound (c := 1 - ‖T‖) (by linarith) ?_).1
    intro x
    have htri : ‖x‖ - ‖T x‖ ≤ ‖x - T x‖ := norm_sub_norm_le x (T x)
    have hTx : ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    change (1 - ‖T‖) * ‖x‖ ≤ ‖x - T x‖
    nlinarith
  have hpow_le : ∀ k : ℕ, ‖T ^ k‖ ≤ ‖T‖ ^ k := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg T))
  have hsum : Summable (fun k : ℕ => T ^ k) :=
    Summable.of_norm_bounded (g := fun k : ℕ => ‖T‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg T) hT) hpow_le
  have htel : ∀ N : ℕ, (1 - T) * (∑ k ∈ 𝓂            N, T ^ k) = 1 - T ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [𝔧                    , mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have hR_eq : ∀ N : ℕ,
      ∑ k ∈ 𝓂            N, T ^ k = 𝒥            (1 - T) - 𝒥            (1 - T) * T ^ N := by
    intro N
    have h := congrArg (fun M => 𝒥            (1 - T) * M) (htel N)
    rw [← mul_assoc, clm_ringInverse_mul h1sub, one_mul, mul_sub, mul_one] at h
    exact h
  have htend_zero : 𝒻              (fun N : ℕ => T ^ N) 𝓑            (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hpow_le
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hT)
  have htend_R : 𝒻              (fun N : ℕ => ∑ k ∈ 𝓂            N, T ^ k) 𝓑           
      (nhds (𝒥            (1 - T))) := by
    simp_rw [hR_eq]
    have hmul : 𝒻              (fun N : ℕ => 𝒥            (1 - T) * T ^ N) 𝓑           
        (nhds (𝒥            (1 - T) * 0)) :=
      tendsto_const_nhds.mul htend_zero
    have hsub : 𝒻             
        (fun N : ℕ => 𝒥            (1 - T) - 𝒥            (1 - T) * T ^ N) 𝓑           
        (nhds (𝒥            (1 - T) - 𝒥            (1 - T) * 0)) :=
      tendsto_const_nhds.sub hmul
    simpa [mul_zero, sub_zero] using hsub
  have htsum : 𝒻              (fun N : ℕ => ∑ k ∈ 𝓂            N, T ^ k) 𝓑           
      (nhds (∑' k : ℕ, T ^ k)) :=
    hsum.hasSum.tendsto_sum_nat
  have heq : ∑' k : ℕ, T ^ k = 𝒥            (1 - T) := tendsto_nhds_unique htsum htend_R
  rw [← heq]
  exact hsum.hasSum

/-- Orthogonality integral of `exp(m * θ * I)` over `[0, 2π]`. -/
private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), 𝒞           ((m : ℂ) * ↑θ * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · simp only [if_neg hm]
    let c : ℂ := (m : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ => c⁻¹ * 𝒞           ((m : ℂ) * ↑θ * Complex.I)
    have hderiv : ∀ θ : ℝ, HasDerivAt F (𝒞           ((m : ℂ) * ↑θ * Complex.I)) θ := by
      intro θ
      have h1 : HasDerivAt (fun x : ℝ => (m : ℂ) * ↑x * Complex.I) c θ := by
        have h0 := ((𝓊.hasDerivAt                 (x := θ)).const_mul (m : ℂ)).mul_const Complex.I
        have hval : (m : ℂ) * 1 * Complex.I = c := by dsimp only [c]; ring
        simpa [hval] using h0
      have h2 := h1.cexp.const_mul c⁻¹
      have hval2 : c⁻¹ * (𝒞           ((m : ℂ) * ↑θ * Complex.I) * c) =
          𝒞           ((m : ℂ) * ↑θ * Complex.I) := by
        field_simp [hc_ne]
      simpa [F, hval2] using h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
      (fun θ _ => hderiv θ) ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))
    rw [hftc]
    have h2pi : 𝒞           ((m : ℂ) * ↑(2 * Real.pi) * Complex.I) = 1 := by
      have harg : (m : ℂ) * ↑(2 * Real.pi) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, 𝓳                  , 𝓀                       , one_zpow]
    dsimp only [F]
    rw [h2pi]
    simp

/-- Cauchy integral formula on a large circle `R e^{i θ}` (`R = ‖L‖ + 2`) for any polynomial `g`. -/
private lemma cauchy_circle_poly {n : ℕ} (L : H n →L[ℂ] H n) (g : Polynomial ℂ) :
    let R : ℝ := ‖L‖ + 2
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (g.eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
        (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
        𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L) =
      (2 * Real.pi * Complex.I) • 𝒴                L g := by
  intro R
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg L]
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  have hLR : ‖L‖ / R < 1 := by
    rw [div_lt_one hR_pos]
    dsimp only [R]; linarith
  -- First check continuity of the resolvent on the circle
  have hres_unit : ∀ θ : ℝ,
      IsUnit (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L) ∧
      ‖𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L)‖ ≤ 1 := by
    intro θ
    have hlow : ∀ x : H n, (1 : ℝ) * ‖x‖ ≤
        ‖((((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L) x)‖ := by
      intro x
      have htri := norm_sub_norm_le (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • x) (L x)
      have hnorm : ‖((R : ℂ) * 𝒞           (↑θ * Complex.I)) • x‖ = R * ‖x‖ := by
        rw [norm_smul, norm_mul, 𝒰                , 𝒿                   hR_pos.le,
          𝒲                            , mul_one]
      have hLx : ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
      change 1 * ‖x‖ ≤ ‖((R : ℂ) * 𝒞           (↑θ * Complex.I)) • x - L x‖
      dsimp only [R] at hnorm ⊢
      nlinarith [norm_nonneg x]
    simpa using clm_isUnit_of_lower_bound (c := 1) zero_lt_one hlow
  have hres_cont : Continuous (fun θ : ℝ =>
      𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L)) := by
    rw [← continuousOn_univ]
    refine clm_ringInverse_continuousOn' (C := 1) zero_le_one ?_ (fun θ _ => hres_unit θ)
    have h1 : Continuous (fun θ : ℝ => (R : ℂ) * 𝒞           (↑θ * Complex.I)) := by fun_prop
    exact ((h1.smul continuous_const).sub continuous_const).continuousOn
  -- Prove for monomials X^d via Neumann series
  have hmon : ∀ d : ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (((R : ℂ) * 𝒞           (↑θ * Complex.I)) ^ d *
          (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
          𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L) =
        (2 * Real.pi * Complex.I) • L ^ d := by
    intro d
    let F : ℕ → ℝ → (H n →L[ℂ] H n) := fun k θ =>
      (Complex.I * (R : ℂ) ^ ((d : ℤ) - (k : ℤ)) *
        𝒞           ((((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I)) • L ^ k
    let bound : ℕ → ℝ → ℝ := fun k _ => R ^ d * (‖L‖ / R) ^ k
    have hF_meas : ∀ k : ℕ, 𝓌                                  (F k)
        (𝒢.restrict                    (𝓯        0 (2 * Real.pi))) := by
      intro k
      have hc : Continuous (F k) := (by fun_prop : Continuous (fun θ : ℝ =>
        Complex.I * (R : ℂ) ^ ((d : ℤ) - (k : ℤ)) *
          𝒞           ((((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I))).smul continuous_const
      exact hc.aestronglyMeasurable
    have hF_bound : ∀ k : ℕ, ∀ θ : ℝ, ‖F k θ‖ ≤ bound k θ := by
      intro k θ
      dsimp only [F, bound]
      rw [norm_smul, norm_mul, norm_mul, 𝓹             , one_mul, norm_zpow,
        𝒰                , 𝒿                   hR_pos.le]
      have hexp : ‖𝒞           ((((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I)‖ = 1 := by
        have h : (((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I = ↑(((d : ℤ) - (k : ℤ) : ℝ) * θ) * Complex.I := by
          push_cast; ring
        rw [h]
        exact 𝒲                             _
      rw [hexp, mul_one]
      have hpowL : ∀ j : ℕ, ‖L ^ j‖ ≤ ‖L‖ ^ j := by
        intro j
        induction j with
        | zero =>
          rw [pow_zero, pow_zero]
          exact ContinuousLinearMap.norm_id_le
        | succ j ih =>
          rw [pow_succ, pow_succ]
          exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right ih (norm_nonneg L))
      have hRz : R ^ ((d : ℤ) - (k : ℤ)) = R ^ d / R ^ k := by
        rw [zpow_sub₀ hR_pos.ne', zpow_natCast, zpow_natCast]
      rw [hRz, div_pow]
      calc (R ^ d / R ^ k) * ‖L ^ k‖
          ≤ (R ^ d / R ^ k) * ‖L‖ ^ k := mul_le_mul_of_nonneg_left (hpowL k) (by positivity)
        _ = R ^ d * (‖L‖ ^ k / R ^ k) := by ring
    have hbound_sum : Summable (fun k : ℕ => R ^ d * (‖L‖ / R) ^ k) :=
      (summable_geometric_of_lt_one (div_nonneg (norm_nonneg L) hR_pos.le) hLR).mul_left (R ^ d)
    have hF_hasSum : ∀ θ : ℝ, HasSum (fun k : ℕ => F k θ)
        ((((R : ℂ) * 𝒞           (↑θ * Complex.I)) ^ d *
          (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
          𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L)) := by
      intro θ
      set ζ : ℂ := (R : ℂ) * 𝒞           (↑θ * Complex.I)
      have hζ_norm : ‖ζ‖ = R := by
        rw [norm_mul, 𝒰                , 𝒿                   hR_pos.le,
          𝒲                            , mul_one]
      have hζ_ne : ζ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hζ_norm; linarith
      let T : H n →L[ℂ] H n := ζ⁻¹ • L
      have hT_lt : ‖T‖ < 1 := by
        rw [norm_smul, norm_inv, hζ_norm, inv_mul_eq_div]
        exact hLR
      have hgeom := hasSum_geom_clm hT_lt
      have hfac : ζ • (1 : H n →L[ℂ] H n) - L = ζ • (1 - T) := by
        simp [T, smul_sub, smul_smul, mul_inv_cancel₀ hζ_ne]
      have hinv_eq : 𝒥            (ζ • (1 : H n →L[ℂ] H n) - L) =
          ζ⁻¹ • 𝒥            (1 - T) := by
        rw [hfac]
        have hu1 : IsUnit (1 - T) := by
          refine (clm_isUnit_of_lower_bound (c := 1 - ‖T‖) (by linarith) ?_).1
          intro x
          have htri := norm_sub_norm_le x (T x)
          have hTx := T.le_opNorm x
          change (1 - ‖T‖) * ‖x‖ ≤ ‖x - T x‖
          nlinarith
        have hmul : (ζ • (1 - T)) * (ζ⁻¹ • 𝒥            (1 - T)) = 1 := by
          rw [smul_mul_smul_comm, mul_inv_cancel₀ hζ_ne, one_smul, clm_mul_ringInverse hu1]
        have hmul' : (ζ⁻¹ • 𝒥            (1 - T)) * (ζ • (1 - T)) = 1 := by
          rw [smul_mul_smul_comm, inv_mul_cancel₀ hζ_ne, one_smul, clm_ringInverse_mul hu1]
        let u : (H n →L[ℂ] H n)ˣ := ⟨ζ • (1 - T), ζ⁻¹ • 𝒥            (1 - T), hmul, hmul'⟩
        change 𝒥            (u : H n →L[ℂ] H n) = (↑u⁻¹ : H n →L[ℂ] H n)
        exact 𝓸                 u
      rw [hinv_eq, smul_smul]
      have hscal : ζ ^ d * (Complex.I * ζ) * ζ⁻¹ = Complex.I * ζ ^ d := by
        field_simp [hζ_ne]
      have hscal2 : ζ ^ d * (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I)) * ζ⁻¹ =
          Complex.I * ζ ^ d := by
        have : Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I) = Complex.I * ζ := by
          dsimp only [ζ]; ring
        rw [this, hscal]
      rw [hscal2]
      have hsmul := hgeom.const_smul (Complex.I * ζ ^ d)
      refine hsmul.congr_fun (fun k => ?_)
      simp only [T, smul_pow, smul_smul, F]
      congr 1
      have hζpow : ζ ^ d * (ζ⁻¹) ^ k =
          (R : ℂ) ^ ((d : ℤ) - (k : ℤ)) * 𝒞           ((((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I) := by
        rw [← zpow_natCast ζ d, ← zpow_natCast ζ⁻¹ k, inv_zpow, ← zpow_neg,
          ← zpow_add₀ hζ_ne, ← sub_eq_add_neg]
        dsimp only [ζ]
        rw [mul_zpow, ← 𝓳                  ]
        congr 1
        congr 1
        push_cast; ring
      rw [mul_assoc, ← hζpow, ← mul_assoc]
    have hbi : IntervalIntegrable (fun t : ℝ => ∑' k : ℕ, bound k t)
        𝒢                    0 (2 * Real.pi) :=
      (continuous_const (y := ∑' k : ℕ, R ^ d * (‖L‖ / R) ^ k)).intervalIntegrable 0 (2 * Real.pi)
    have hint_hasSum := intervalIntegral.hasSum_integral_of_dominated_convergence bound
      hF_meas
      (fun k => 𝒹                           (fun θ _ => hF_bound k θ))
      (𝒹                           (fun _ _ => hbound_sum))
      hbi
      (𝒹                           (fun θ _ => hF_hasSum θ))
    have hterm : ∀ k : ℕ,
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F k θ =
          if k = d then (2 * Real.pi * Complex.I) • L ^ d else 0 := by
      intro k
      dsimp only [F]
      have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.I * (R : ℂ) ^ ((d : ℤ) - (k : ℤ)) *
            𝒞           ((((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I)) • L ^ k) =
          ((Complex.I * (R : ℂ) ^ ((d : ℤ) - (k : ℤ))) *
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              𝒞           ((((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I))) • L ^ k := by
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
      have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          𝒞           ((((d : ℤ) - (k : ℤ)) : ℂ) * ↑θ * Complex.I)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            𝒞           ((((d : ℤ) - (k : ℤ) : ℤ) : ℂ) * ↑θ * Complex.I) := by
        refine intervalIntegral.integral_congr (fun θ _ => by push_cast; rfl)
      rw [hpull, hint_eq, integral_exp_int_mul_I ((d : ℤ) - (k : ℤ))]
      by_cases hkd : k = d
      · subst hkd
        simp only [sub_self, ↓reduceIte, zpow_zero, mul_one]
        congr 1; ring
      · have hne : (d : ℤ) - (k : ℤ) ≠ 0 := by omega
        rw [if_neg hkd, if_neg hne, mul_zero]
        exact zero_smul ℂ (L ^ k)
    have hite : HasSum (fun k : ℕ => if k = d then (2 * Real.pi * Complex.I) • L ^ d else 0)
        ((2 * Real.pi * Complex.I) • L ^ d) :=
      hasSum_ite_eq d ((2 * Real.pi * Complex.I) • L ^ d)
    exact (hint_hasSum.congr_fun (fun k => (hterm k).symm)).unique hite
  -- Extend from monomials to arbitrary polynomials by induction
  refine 𝓖                        g ?_ ?_
  · intro p q hp hq
    have hint_p : IntervalIntegrable
        (fun θ : ℝ => (p.eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
          (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
          𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L))
        𝒢                    0 (2 * Real.pi) :=
      (((p.continuous.comp (by fun_prop)).mul (by fun_prop)).smul hres_cont).intervalIntegrable _ _
    have hint_q : IntervalIntegrable
        (fun θ : ℝ => (q.eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
          (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
          𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L))
        𝒢                    0 (2 * Real.pi) :=
      (((q.continuous.comp (by fun_prop)).mul (by fun_prop)).smul hres_cont).intervalIntegrable _ _
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((p + q).eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
            (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
            𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L)) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (p.eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
            (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
            𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L)) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (q.eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
            (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
            𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L)) := by
      rw [← intervalIntegral.integral_add hint_p hint_q]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      ext v
      simp [𝓜                  , add_mul, add_smul]
    rw [hcongr, hp, hq, map_add, smul_add]
  · intro d a
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((𝓛                   d a).eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
            (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
            𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L)) =
        a • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (((R : ℂ) * 𝒞           (↑θ * Complex.I)) ^ d *
            (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
            𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L) := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      rw [𝓗                       , smul_smul]
      congr 1; ring
    rw [hcongr, hmon d, 𝓬                        , 𝓓                             , smul_mul_assoc,
      one_mul, smul_comm]

/-- Derivative of a complex polynomial evaluated along a differentiable real-variable curve. -/
private lemma hasDerivAt_poly_eval_comp (g : Polynomial ℂ) {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun x => g.eval (γ x)) ((𝒾                     g).eval (γ t) * γ') t := by
  refine 𝓖                        g ?_ ?_
  · intro p q hp hq
    have hadd := hp.add hq
    have hfun : (fun x => (p + q).eval (γ x)) = (fun x => p.eval (γ x) + q.eval (γ x)) := by
      ext x; exact 𝓜                  
    rw [hfun, 𝔈                        , 𝓜                  , add_mul]
    exact hadd
  · intro d a
    have hfun : (fun x => (𝓛                   d a).eval (γ x)) = (fun x => a * (γ x) ^ d) := by
      ext x; exact 𝓗                       
    rw [hfun]
    cases d with
    | zero =>
      simp only [pow_zero, mul_one, 𝔁                            , 𝔉                      ,
        𝔂                   , zero_mul]
      exact hasDerivAt_const t a
    | succ k =>
      have hd := (hγ.pow (k + 1)).const_mul a
      have hder : (𝒾                     (𝓛                   (k + 1) a)).eval (γ t) * γ' =
          a * (((k + 1 : ℕ) : ℂ) * γ t ^ k * γ') := by
        rw [𝔇                             , 𝓗                       ]
        push_cast; ring
      rw [hder]
      exact hd

/-- Abstract exact-derivative homotopy: if `∂_s A = ∂_θ B = D` and `B(s, b) = B(s, a)`,
then `∫_a^b A(0, θ) = ∫_a^b A(1, θ)`. -/
private lemma integral_eq_of_exact_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {Aint Bint Dint : ℝ → ℝ → E}
    (hA_c : ContinuousOn (fun p : ℝ × ℝ => Aint p.1 p.2) (Set.Icc (-δ₁) (1 + δ₁) ×ˢ 𝓙       ))
    (hD_c : ContinuousOn (fun p : ℝ × ℝ => Dint p.1 p.2) (Set.Icc (-δ₁) (1 + δ₁) ×ˢ 𝓙       ))
    (hA_d : ∀ s ∈ Set.Ioo (-δ₁) (1 + δ₁), ∀ θ : ℝ, HasDerivAt (fun u => Aint u θ) (Dint s θ) s)
    (hB_d : ∀ s ∈ Set.Icc (-δ₁) (1 + δ₁), ∀ θ : ℝ, HasDerivAt (fun t => Bint s t) (Dint s θ) θ)
    (hB_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, Bint s b = Bint s a) :
    ∫ θ in a..b, Aint 0 θ = ∫ θ in a..b, Aint 1 θ := by
  let F : ℝ → E := fun s => ∫ θ in a..b, Aint s θ
  have hF_deriv : ∀ s ∈ 𝓍        (0 : ℝ) 1, HasDerivAt F 0 s := by
    intro s hs
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one] at hs
    have hsub : Metric.closedBall s (δ₁ / 2) ×ˢ 𝓍        a b ⊆
        Set.Icc (-δ₁) (1 + δ₁) ×ˢ 𝓙        := by
      intro p hp
      have hdist : |p.1 - s| ≤ δ₁ / 2 := by
        simpa [Metric.mem_closedBall, 𝓩           ] using hp.1
      rw [abs_le] at hdist
      exact ⟨⟨by linarith [hs01.1], by linarith [hs01.2]⟩, 𝓪            _⟩
    have hder := hasDerivAt_intervalIntegral_of_continuous (a := a) (b := b)
      (x₀ := s) (r := δ₁ / 2) (half_pos hδ₁)
      (hA_c.mono hsub) (hD_c.mono hsub)
      (fun u hu t _ => by
        have hdist : |u - s| < δ₁ / 2 := by simpa [Metric.mem_ball, 𝓩           ] using hu
        rw [abs_lt] at hdist
        exact hA_d u ⟨by linarith [hs01.1], by linarith [hs01.2]⟩ t)
    have hD_int : IntervalIntegrable (fun t => Dint s t) 𝒢                    a b := by
      have hc : Continuous (fun t => Dint s t) := by
        refine continuousOn_univ.mp (hD_c.comp (continuous_const.prodMk continuous_id).continuousOn ?_)
        intro t _
        exact ⟨⟨by linarith [hs01.1], by linarith [hs01.2]⟩, 𝓪            t⟩
      exact hc.intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun t _ => hB_d s ⟨by linarith [hs01.1], by linarith [hs01.2]⟩ t) hD_int
    rw [hB_eq s hs01, sub_self] at hftc
    rwa [hftc] at hder
  have hF01 : F 1 - F 0 = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      hF_deriv (continuous_const.intervalIntegrable (μ := 𝒢                   ) 0 1)
    simpa using hftc.symm
  exact (sub_eq_zero.mp hF01).symm

/-- Abstract 1D homotopy lemma for Cauchy integrals between two periodic `C^1` curves. -/
private lemma cauchy_homotopy_eq {n : ℕ} (L : H n →L[ℂ] H n)
    (σ σ' : ℝ → ℂ) (R δ₀ : ℝ) (hδ₀ : 0 < δ₀) (g : Polynomial ℂ)
    (hσ_c : Continuous σ) (hσ'_c : Continuous σ')
    (hσ_p : 𝒬                 σ (2 * Real.pi))
    (hσ_d : ∀ θ : ℝ, HasDerivAt σ (σ' θ) θ)
    (hlow01 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ x : H n,
      δ₀ * ‖x‖ ≤ ‖((((1 - s : ℝ) : ℂ) * σ θ + (s : ℂ) * ((R : ℂ) * 𝒞           (↑θ * Complex.I))) •
        (1 : H n →L[ℂ] H n) - L) x‖) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (g.eval (σ θ) * σ' θ) • 𝒥            (σ θ • (1 : H n →L[ℂ] H n) - L) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (g.eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
        (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
        𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L) := by
  have hexp_per : ∀ t : ℝ, 𝒞           (↑(t + 2 * Real.pi) * Complex.I) = 𝒞           (↑t * Complex.I) := by
    intro t
    have : ↑(t + 2 * Real.pi) * Complex.I = ↑t * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, 𝒽              , 𝓀                       , mul_one]
  let γ_s : ℝ → ℂ := fun θ => (R : ℂ) * 𝒞           (↑θ * Complex.I) - σ θ
  have hγ_s_c : Continuous γ_s :=
    (continuous_const.mul
      (𝒸.comp                      (𝒦.mul                         continuous_const))).sub hσ_c
  -- Uniform bound on ‖γ_s θ‖
  have hdiff_bdd : ∃ M : ℝ, 0 < M ∧ ∀ θ : ℝ, ‖γ_s θ‖ ≤ M := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hγ_s_c.norm.continuousOn (s := Set.Icc 0 (2 * Real.pi)))
    refine ⟨max B 0 + 1, by positivity, fun θ => ?_⟩
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let u : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hu_mem : u ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ h2pi).mp (𝔀            (θ / (2 * Real.pi))); dsimp only [u]; linarith,
       by have := (div_lt_iff₀ h2pi).mp (𝓶                    (θ / (2 * Real.pi))); dsimp only [u]; linarith⟩
    have hper : 𝒬                 (fun t => ‖γ_s t‖) (2 * Real.pi) := fun t => by
      dsimp only [γ_s]; rw [hexp_per t, hσ_p t]
    have hθ : θ = u + (k : ℝ) * (2 * Real.pi) := by dsimp only [u]; ring
    have heq : ‖γ_s θ‖ = ‖γ_s u‖ := by
      change (fun t => ‖γ_s t‖) θ = (fun t => ‖γ_s t‖) u
      rw [hθ, hper.int_mul k u]
    rw [heq]
    linarith [hB ⟨u, hu_mem, rfl⟩, le_max_left B 0]
  rcases hdiff_bdd with ⟨Mdiff, hMdiff_pos, hMdiff⟩
  let δ₁ : ℝ := δ₀ / (2 * Mdiff)
  have hδ₁_pos : 0 < δ₁ := div_pos hδ₀ (by positivity)
  let γ : ℝ → ℝ → ℂ := fun s θ =>
    ((1 - s : ℝ) : ℂ) * σ θ + (s : ℂ) * ((R : ℂ) * 𝒞           (↑θ * Complex.I))
  let γ_θ : ℝ → ℝ → ℂ := fun s θ =>
    ((1 - s : ℝ) : ℂ) * σ' θ + (s : ℂ) * (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))
  let γ_sθ : ℝ → ℂ := fun θ => Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I) - σ' θ
  let Op : ℝ → ℝ → (H n →L[ℂ] H n) := fun s θ => γ s θ • (1 : H n →L[ℂ] H n) - L
  have hOp_unit : ∀ s ∈ Set.Icc (-δ₁) (1 + δ₁), ∀ θ : ℝ,
      IsUnit (Op s θ) ∧ ‖𝒥            (Op s θ)‖ ≤ (δ₀ / 2)⁻¹ := by
    intro s hs θ
    refine clm_isUnit_of_lower_bound (c := δ₀ / 2) (half_pos hδ₀) (fun x => ?_)
    let s₀ : ℝ := max 0 (min 1 s)
    have hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hss₀ : |s - s₀| ≤ δ₁ := by
      dsimp only [s₀]
      rw [abs_le]
      constructor
      · by_cases h1 : s ≤ 1
        · rw [min_eq_right h1]
          by_cases h0 : 0 ≤ s
          · rw [max_eq_right h0]; linarith
          · rw [max_eq_left (le_of_not_ge h0)]; linarith [hs.1]
        · rw [min_eq_left (le_of_not_ge h1), max_eq_right zero_le_one]; linarith
      · by_cases h1 : s ≤ 1
        · rw [min_eq_right h1]
          by_cases h0 : 0 ≤ s
          · rw [max_eq_right h0]; linarith
          · rw [max_eq_left (le_of_not_ge h0)]; linarith
        · rw [min_eq_left (le_of_not_ge h1), max_eq_right zero_le_one]; linarith [hs.2]
    have hdiff_Op : Op s θ x - Op s₀ θ x = (((s - s₀ : ℝ) : ℂ) * γ_s θ) • x := by
      have h1 : Op s θ x = γ s θ • x - L x := rfl
      have h2 : Op s₀ θ x = γ s₀ θ • x - L x := rfl
      rw [h1, h2]
      have h3 : (γ s θ • x - L x) - (γ s₀ θ • x - L x) = (γ s θ - γ s₀ θ) • x := by
        rw [sub_smul]; abel
      rw [h3]
      congr 1
      dsimp only [γ, γ_s]
      push_cast; ring
    have hdiff_norm : ‖Op s θ x - Op s₀ θ x‖ ≤ (δ₀ / 2) * ‖x‖ := by
      rw [hdiff_Op, norm_smul, norm_mul, 𝒰                , 𝓼               ]
      have h1 : |s - s₀| * ‖γ_s θ‖ ≤ δ₁ * Mdiff :=
        mul_le_mul hss₀ (hMdiff θ) (norm_nonneg _) hδ₁_pos.le
      have h2 : δ₁ * Mdiff = δ₀ / 2 := by dsimp only [δ₁]; field_simp [hMdiff_pos.ne']
      rw [h2] at h1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
    have hlow := hlow01 s₀ hs₀ θ x
    have htri : ‖Op s₀ θ x‖ - ‖Op s θ x - Op s₀ θ x‖ ≤ ‖Op s θ x‖ := by
      have := norm_sub_norm_le (Op s₀ θ x) (Op s₀ θ x - Op s θ x)
      rw [sub_sub_cancel, norm_sub_rev] at this
      exact this
    linarith
  let Rhom : ℝ → ℝ → (H n →L[ℂ] H n) := fun s θ => 𝒥            (Op s θ)
  have hγ_c : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) :=
    ((𝒦.comp                         (continuous_const.sub continuous_fst)).mul
        (hσ_c.comp continuous_snd)).add
      ((𝒦.comp                         continuous_fst).mul
        (continuous_const.mul (𝒸.comp                     
          ((𝒦.comp                         continuous_snd).mul continuous_const))))
  have hγ_θ_c : Continuous (fun p : ℝ × ℝ => γ_θ p.1 p.2) :=
    ((𝒦.comp                         (continuous_const.sub continuous_fst)).mul
        (hσ'_c.comp continuous_snd)).add
      ((𝒦.comp                         continuous_fst).mul
        (continuous_const.mul (𝒸.comp                     
          ((𝒦.comp                         continuous_snd).mul continuous_const))))
  have hγ_sθ_c : Continuous γ_sθ :=
    (continuous_const.mul
      (𝒸.comp                      (𝒦.mul                         continuous_const))).sub hσ'_c
  have hOp_cont : Continuous (fun p : ℝ × ℝ => Op p.1 p.2) :=
    (hγ_c.smul continuous_const).sub continuous_const
  have hRhom_contOn : ContinuousOn (fun p : ℝ × ℝ => Rhom p.1 p.2)
      (Set.Icc (-δ₁) (1 + δ₁) ×ˢ 𝓙       ) :=
    clm_ringInverse_continuousOn' (C := (δ₀ / 2)⁻¹) (inv_nonneg.mpr (half_pos hδ₀).le)
      hOp_cont.continuousOn (fun p hp => hOp_unit p.1 hp.1 p.2)
  have hexp_d : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => 𝒞           (↑t * Complex.I))
      (Complex.I * 𝒞           (↑θ * Complex.I)) θ := by
    intro θ
    have h0 : HasDerivAt (fun t : ℝ => (↑t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (𝓊.hasDerivAt                 (x := θ)).mul_const Complex.I
    simpa [mul_comm] using h0.cexp
  have hγ_deriv_s : ∀ s θ : ℝ, HasDerivAt (fun u => γ u θ) (γ_s θ) s := by
    intro s θ
    have h1 : HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ) * σ θ) (-(σ θ)) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).ofReal_comp).mul_const (σ θ)
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * ((R : ℂ) * 𝒞           (↑θ * Complex.I)))
        ((R : ℂ) * 𝒞           (↑θ * Complex.I)) s := by
      simpa using (𝓊.hasDerivAt                 (x := s)).mul_const ((R : ℂ) * 𝒞           (↑θ * Complex.I))
    have hadd := h1.add h2
    have hval : -(σ θ) + (R : ℂ) * 𝒞           (↑θ * Complex.I) = γ_s θ := by
      dsimp only [γ_s]; ring
    rwa [hval] at hadd
  have hγ_deriv_θ : ∀ s θ : ℝ, HasDerivAt (fun t => γ s t) (γ_θ s θ) θ := by
    intro s θ
    have h1 := (hσ_d θ).const_mul ((1 - s : ℝ) : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => (s : ℂ) * ((R : ℂ) * 𝒞           (↑t * Complex.I)))
        ((s : ℂ) * (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) θ := by
      have h0 := ((hexp_d θ).const_mul (R : ℂ)).const_mul (s : ℂ)
      have hval : (s : ℂ) * ((R : ℂ) * (Complex.I * 𝒞           (↑θ * Complex.I))) =
          (s : ℂ) * (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I)) := by ring
      rwa [hval] at h0
    exact h1.add h2
  have hγ_θ_deriv_s : ∀ s θ : ℝ, HasDerivAt (fun u => γ_θ u θ) (γ_sθ θ) s := by
    intro s θ
    have h1 : HasDerivAt (fun u : ℝ => ((1 - u : ℝ) : ℂ) * σ' θ) (-(σ' θ)) s := by
      simpa using (((hasDerivAt_id s).const_sub 1).ofReal_comp).mul_const (σ' θ)
    have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I)))
        (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I)) s := by
      simpa using (𝓊.hasDerivAt                 (x := s)).mul_const
        (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))
    have hadd := h1.add h2
    have hval : -(σ' θ) + Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I) = γ_sθ θ := by
      dsimp only [γ_sθ]; ring
    rwa [hval] at hadd
  have hγ_s_deriv_θ : ∀ θ : ℝ, HasDerivAt γ_s (γ_sθ θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ => (R : ℂ) * 𝒞           (↑t * Complex.I))
        (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I)) θ := by
      have h0 := (hexp_d θ).const_mul (R : ℂ)
      have hval : (R : ℂ) * (Complex.I * 𝒞           (↑θ * Complex.I)) =
          Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I) := by ring
      rwa [hval] at h0
    exact h1.sub (hσ_d θ)
  have hRhom_deriv_s : ∀ s ∈ Set.Ioo (-δ₁) (1 + δ₁), ∀ θ : ℝ,
      HasDerivAt (fun u => Rhom u θ) (-(γ_s θ • (Rhom s θ * Rhom s θ))) s := by
    intro s hs θ
    have hOp_d : HasDerivAt (fun u => Op u θ) (γ_s θ • (1 : H n →L[ℂ] H n)) s :=
      ((hγ_deriv_s s θ).smul_const (1 : H n →L[ℂ] H n)).sub_const L
    have hev : ∀ᶠ u in nhds s, IsUnit (Op u θ) :=
      𝓮                        (Ioo_mem_nhds hs.1 hs.2)
        (fun u hu => (hOp_unit u ⟨hu.1.le, hu.2.le⟩ θ).1)
    have hRc : ContinuousAt (fun u => Rhom u θ) s := by
      have hmem : Set.Icc (-δ₁) (1 + δ₁) ×ˢ 𝓙        ∈ nhds (s, θ) := by
        rw [nhds_prod_eq]
        exact 𝔯                    (Icc_mem_nhds hs.1 hs.2) 𝔮              
      have hca : ContinuousAt (fun p : ℝ × ℝ => Rhom p.1 p.2) (s, θ) :=
        hRhom_contOn.continuousAt hmem
      have hpair : ContinuousAt (fun u : ℝ => (u, θ)) s :=
        (continuous_id.prodMk continuous_const).continuousAt
      exact ContinuousAt.comp (g := fun p : ℝ × ℝ => Rhom p.1 p.2) (f := fun u : ℝ => (u, θ))
        hca hpair
    have hd := clm_hasDerivAt_ringInverse hOp_d (hOp_unit s ⟨hs.1.le, hs.2.le⟩ θ).1 hev hRc
    have hval : -(𝒥            (Op s θ) * (γ_s θ • (1 : H n →L[ℂ] H n)) * 𝒥            (Op s θ)) =
        -(γ_s θ • (Rhom s θ * Rhom s θ)) := by
      dsimp only [Rhom]
      rw [mul_smul_comm, mul_one, smul_mul_assoc]
    rwa [hval] at hd
  have hRhom_deriv_θ : ∀ s ∈ Set.Icc (-δ₁) (1 + δ₁), ∀ θ : ℝ,
      HasDerivAt (fun t => Rhom s t) (-(γ_θ s θ • (Rhom s θ * Rhom s θ))) θ := by
    intro s hs θ
    have hOp_d : HasDerivAt (fun t => Op s t) (γ_θ s θ • (1 : H n →L[ℂ] H n)) θ :=
      ((hγ_deriv_θ s θ).smul_const (1 : H n →L[ℂ] H n)).sub_const L
    have hev : ∀ᶠ t in nhds θ, IsUnit (Op s t) :=
      𝒹                           (fun t => (hOp_unit s hs t).1)
    have hRc : ContinuousAt (fun t => Rhom s t) θ := by
      have hcont_t : Continuous (fun t => Rhom s t) := by
        have h1 : ContinuousOn (fun t => Op s t) 𝓙        :=
          (hOp_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        have h2 := clm_ringInverse_continuousOn' (C := (δ₀ / 2)⁻¹)
          (inv_nonneg.mpr (half_pos hδ₀).le) h1 (fun t _ => hOp_unit s hs t)
        exact continuousOn_univ.mp h2
      exact hcont_t.continuousAt
    have hd := clm_hasDerivAt_ringInverse hOp_d (hOp_unit s hs θ).1 hev hRc
    have hval : -(𝒥            (Op s θ) * (γ_θ s θ • (1 : H n →L[ℂ] H n)) * 𝒥            (Op s θ)) =
        -(γ_θ s θ • (Rhom s θ * Rhom s θ)) := by
      dsimp only [Rhom]
      rw [mul_smul_comm, mul_one, smul_mul_assoc]
    rwa [hval] at hd
  let Aint : ℝ → ℝ → (H n →L[ℂ] H n) := fun s θ => (g.eval (γ s θ) * γ_θ s θ) • Rhom s θ
  let Bint : ℝ → ℝ → (H n →L[ℂ] H n) := fun s θ => (g.eval (γ s θ) * γ_s θ) • Rhom s θ
  let Dint : ℝ → ℝ → (H n →L[ℂ] H n) := fun s θ =>
    (((𝒾                     g).eval (γ s θ) * γ_s θ * γ_θ s θ +
      g.eval (γ s θ) * γ_sθ θ) • Rhom s θ) -
    ((g.eval (γ s θ) * γ_θ s θ * γ_s θ) • (Rhom s θ * Rhom s θ))
  have hA_deriv_s : ∀ s ∈ Set.Ioo (-δ₁) (1 + δ₁), ∀ θ : ℝ,
      HasDerivAt (fun u => Aint u θ) (Dint s θ) s := by
    intro s hs θ
    have hg_d := hasDerivAt_poly_eval_comp g (hγ_deriv_s s θ)
    have hscal_d := hg_d.mul (hγ_θ_deriv_s s θ)
    have htot := hscal_d.smul (hRhom_deriv_s s hs θ)
    have hval : (g.eval (γ s θ) * γ_θ s θ) • -(γ_s θ • (Rhom s θ * Rhom s θ)) +
        ((𝒾                     g).eval (γ s θ) * γ_s θ * γ_θ s θ +
        g.eval (γ s θ) * γ_sθ θ) • Rhom s θ = Dint s θ := by
      dsimp only [Dint]
      rw [smul_neg, smul_smul, add_comm, ← sub_eq_add_neg]
    change HasDerivAt (fun u => Aint u θ) _ s at htot
    dsimp only [Pi.mul_apply] at htot
    rwa [hval] at htot
  have hB_deriv_θ : ∀ s ∈ Set.Icc (-δ₁) (1 + δ₁), ∀ θ : ℝ,
      HasDerivAt (fun t => Bint s t) (Dint s θ) θ := by
    intro s hs θ
    have hg_d := hasDerivAt_poly_eval_comp g (hγ_deriv_θ s θ)
    have hscal_d := hg_d.mul (hγ_s_deriv_θ θ)
    have htot := hscal_d.smul (hRhom_deriv_θ s hs θ)
    have hval : (g.eval (γ s θ) * γ_s θ) • -(γ_θ s θ • (Rhom s θ * Rhom s θ)) +
        ((𝒾                     g).eval (γ s θ) * γ_θ s θ * γ_s θ +
        g.eval (γ s θ) * γ_sθ θ) • Rhom s θ = Dint s θ := by
      dsimp only [Dint]
      rw [smul_neg, smul_smul, add_comm, ← sub_eq_add_neg]
      congr 1
      · congr 1; ring
      · congr 1; ring
    change HasDerivAt (fun t => Bint s t) _ θ at htot
    dsimp only [Pi.mul_apply] at htot
    rwa [hval] at htot
  have hA_contOn : ContinuousOn (fun p : ℝ × ℝ => Aint p.1 p.2)
      (Set.Icc (-δ₁) (1 + δ₁) ×ˢ 𝓙       ) :=
    (((g.continuous.comp hγ_c).mul hγ_θ_c).continuousOn).smul hRhom_contOn
  have hD_contOn : ContinuousOn (fun p : ℝ × ℝ => Dint p.1 p.2)
      (Set.Icc (-δ₁) (1 + δ₁) ×ˢ 𝓙       ) := by
    have h1 : Continuous (fun p : ℝ × ℝ =>
        (𝒾                     g).eval (γ p.1 p.2) * γ_s p.2 * γ_θ p.1 p.2 +
          g.eval (γ p.1 p.2) * γ_sθ p.2) :=
      ((((𝒾                     g).continuous.comp hγ_c).mul (hγ_s_c.comp continuous_snd)).mul hγ_θ_c).add
        ((g.continuous.comp hγ_c).mul (hγ_sθ_c.comp continuous_snd))
    have h2 : Continuous (fun p : ℝ × ℝ => g.eval (γ p.1 p.2) * γ_θ p.1 p.2 * γ_s p.2) :=
      ((g.continuous.comp hγ_c).mul hγ_θ_c).mul (hγ_s_c.comp continuous_snd)
    exact (h1.continuousOn.smul hRhom_contOn).sub
      (h2.continuousOn.smul (hRhom_contOn.mul hRhom_contOn))
  have hB_per : ∀ s ∈ Set.Icc (0 : ℝ) 1, Bint s (2 * Real.pi) = Bint s 0 := by
    intro s _
    have hexp0 : 𝒞           (↑(2 * Real.pi) * Complex.I) = 𝒞           (↑(0 : ℝ) * Complex.I) := by
      simp [𝓀                       ]
    have hσ2 : σ (2 * Real.pi) = σ 0 := by simpa using hσ_p 0
    simp only [Bint, γ, γ_s, Rhom, Op, hexp0, hσ2]
  have hFeq := integral_eq_of_exact_deriv (a := 0) (b := 2 * Real.pi) hδ₁_pos
    hA_contOn hD_contOn hA_deriv_s hB_deriv_θ hB_per
  have hF0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Aint 0 θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (g.eval (σ θ) * σ' θ) • 𝒥            (σ θ • (1 : H n →L[ℂ] H n) - L) := by
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp [Aint, γ, γ_θ, Rhom, Op]
  have hF1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Aint 1 θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (g.eval ((R : ℂ) * 𝒞           (↑θ * Complex.I)) *
        (Complex.I * (R : ℂ) * 𝒞           (↑θ * Complex.I))) •
        𝒥            (((R : ℂ) * 𝒞           (↑θ * Complex.I)) • (1 : H n →L[ℂ] H n) - L) := by
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    simp [Aint, γ, γ_θ, Rhom, Op]
  rw [← hF0, hFeq, hF1]

/-- 1D homotopy Cauchy integral formula on the smooth strictly convex support curve `σ`. -/
private lemma cauchy_smooth_curve_poly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {h h' h'' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh_c : Continuous h) (hh'_c : Continuous h') (hh''_c : Continuous h'')
    (hh_p : 𝒬                 h (2 * Real.pi))
    (hh'_p : 𝒬                 h' (2 * Real.pi))
    (hd1 : ∀ θ : ℝ, HasDerivAt h (h' θ) θ)
    (hd2 : ∀ θ : ℝ, HasDerivAt h' (h'' θ) θ)
    (hsupp : ∀ θ : ℝ, supportFun A θ + ε ≤ h θ)
    (g : Polynomial ℂ) :
    let L := 𝒪                     (n := Fin n) (𝕜 := ℂ) A
    let σ : ℝ → ℂ := fun θ => 𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ))
    let K : ℝ → (H n →L[ℂ] H n) := fun θ =>
      (((2 * Real.pi)⁻¹ * (h θ + h'' θ) : ℝ) : ℂ) •
        (𝒞           (↑θ * Complex.I) • 𝒥            (σ θ • (1 : H n →L[ℂ] H n) - L))
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g.eval (σ θ) • K θ = 𝒴                L g := by
  intro L σ K
  let R : ℝ := ‖L‖ + 2
  let σ' : ℝ → ℂ := fun θ => Complex.I * 𝒞           (↑θ * Complex.I) * ↑(h θ + h'' θ)
  have hσ_deriv : ∀ θ : ℝ, HasDerivAt σ (σ' θ) θ := by
    intro θ
    have he : HasDerivAt (fun t : ℝ => 𝒞           (↑t * Complex.I))
        (Complex.I * 𝒞           (↑θ * Complex.I)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => (↑t : ℂ) * Complex.I) Complex.I θ := by
        simpa using (𝓊.hasDerivAt                 (x := θ)).mul_const Complex.I
      simpa [mul_comm] using h1.cexp
    have hf : HasDerivAt (fun t : ℝ => (↑(h t) : ℂ) + Complex.I * ↑(h' t))
        (↑(h' θ) + Complex.I * ↑(h'' θ)) θ :=
      ((hd1 θ).ofReal_comp).add ((hd2 θ).ofReal_comp.const_mul Complex.I)
    have hprod := he.mul hf
    have hval : Complex.I * 𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ)) +
        𝒞           (↑θ * Complex.I) * (↑(h' θ) + Complex.I * ↑(h'' θ)) = σ' θ := by
      dsimp only [σ']
      push_cast
      ring_nf
      simp [𝔤           ]
    rwa [hval] at hprod
  have hσ_cont : Continuous σ :=
    (𝒸.comp                      (𝒦.mul                         continuous_const)).mul
      ((𝒦.comp                         hh_c).add
        (continuous_const.mul (𝒦.comp                         hh'_c)))
  have hσ'_cont : Continuous σ' :=
    (continuous_const.mul
      (𝒸.comp                      (𝒦.mul                         continuous_const))).mul
      (𝒦.comp                         (hh_c.add hh''_c))
  have hσ_per : 𝒬                 σ (2 * Real.pi) := by
    intro θ
    dsimp only [σ]
    have hexp : 𝒞           (↑(θ + 2 * Real.pi) * Complex.I) = 𝒞           (↑θ * Complex.I) := by
      have : ↑(θ + 2 * Real.pi) * Complex.I = ↑θ * Complex.I + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, 𝒽              , 𝓀                       , mul_one]
    rw [hexp, hh_p θ, hh'_p θ]
  let δ₀ : ℝ := min ε 2
  have hδ₀_pos : 0 < δ₀ := lt_min hε (by norm_num)
  have hlow01 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ x : H n,
      δ₀ * ‖x‖ ≤ ‖((((1 - s : ℝ) : ℂ) * σ θ + (s : ℂ) * ((R : ℂ) * 𝒞           (↑θ * Complex.I))) •
        (1 : H n →L[ℂ] H n) - L) x‖ := by
    intro s hs θ x
    set γv : ℂ := ((1 - s : ℝ) : ℂ) * σ θ + (s : ℂ) * ((R : ℂ) * 𝒞           (↑θ * Complex.I))
    by_cases hx : x = 0
    · simp [hx]
    · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : H n := ((‖x‖ : ℂ)⁻¹) • x
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, 𝒰                , inv_mul_cancel₀ hnx_pos.ne']
      have hu_mem : inner ℂ u (L u) ∈ numericalRange A := ⟨u, hu_norm, rfl⟩
      have hre_Lu : (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re ≤ supportFun A θ :=
        re_exp_mul_le_supportFun A θ hu_mem
      have hre_Lu_R : (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re ≤ ‖L‖ := by
        have hLu_le : ‖L u‖ ≤ ‖L‖ := by
          have := L.le_opNorm u
          rwa [hu_norm, mul_one] at this
        calc (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re
            ≤ ‖𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)‖ := 𝓏                  _
          _ = ‖inner ℂ u (L u)‖ := by
              rw [norm_mul]
              have h1 : ‖𝒞           (-(↑θ * Complex.I))‖ = 1 := by
                simpa [neg_mul] using 𝒲                             (-θ)
              rw [h1, one_mul]
          _ ≤ ‖u‖ * ‖L u‖ := norm_inner_le_norm _ _
          _ = ‖L u‖ := by rw [hu_norm, one_mul]
          _ ≤ ‖L‖ := hLu_le
      have hre_σ : (𝒞           (-(↑θ * Complex.I)) * σ θ).re = h θ := by
        dsimp only [σ]
        rw [← mul_assoc, ← 𝒽              ]
        simp [𝓃             , 𝓐             ]
      have hre_R : (𝒞           (-(↑θ * Complex.I)) * ((R : ℂ) * 𝒞           (↑θ * Complex.I))).re = R := by
        have h1 : 𝒞           (-(↑θ * Complex.I)) * ((R : ℂ) * 𝒞           (↑θ * Complex.I)) = (R : ℂ) := by
          rw [mul_left_comm, ← 𝒽              ]; simp
        rw [h1, 𝒶                ]
      have hre_γ : (𝒞           (-(↑θ * Complex.I)) * γv).re = (1 - s) * h θ + s * R := by
        have hrm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
        have hsplit : 𝒞           (-(↑θ * Complex.I)) * γv =
            ((1 - s : ℝ) : ℂ) * (𝒞           (-(↑θ * Complex.I)) * σ θ) +
            (s : ℂ) * (𝒞           (-(↑θ * Complex.I)) * ((R : ℂ) * 𝒞           (↑θ * Complex.I))) := by
          dsimp only [γv]; ring
        rw [hsplit, 𝓃             , hrm, hrm, hre_σ, hre_R]
      have hinner_u : inner ℂ u ((γv • (1 : H n →L[ℂ] H n) - L) u) = γv - inner ℂ u (L u) := by
        have huu : inner ℂ u u = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
        change inner ℂ u (γv • u - L u) = γv - inner ℂ u (L u)
        rw [inner_sub_right, inner_smul_right, huu, mul_one]
      have hre_Op : δ₀ ≤ (𝒞           (-(↑θ * Complex.I)) * inner ℂ u ((γv • (1 : H n →L[ℂ] H n) - L) u)).re := by
        rw [hinner_u, mul_sub, 𝓋             , hre_γ]
        have h1 : ε ≤ h θ - (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re := by
          linarith [hsupp θ]
        have h2 : 2 ≤ R - (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re := by
          dsimp only [R]; linarith
        have h3 : (1 - s) * h θ + s * R - (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re =
            (1 - s) * (h θ - (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re) +
            s * (R - (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re) := by ring
        rw [h3]
        have h4 : (1 - s) * δ₀ ≤ (1 - s) * (h θ - (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_left _ _) h1) (by linarith [hs.2])
        have h5 : s * δ₀ ≤ s * (R - (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re) :=
          mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) h2) hs.1
        linarith
      have hnorm_Opu : δ₀ ≤ ‖(γv • (1 : H n →L[ℂ] H n) - L) u‖ := by
        calc δ₀ ≤ (𝒞           (-(↑θ * Complex.I)) * inner ℂ u ((γv • (1 : H n →L[ℂ] H n) - L) u)).re := hre_Op
          _ ≤ ‖𝒞           (-(↑θ * Complex.I)) * inner ℂ u ((γv • (1 : H n →L[ℂ] H n) - L) u)‖ := 𝓏                  _
          _ = ‖inner ℂ u ((γv • (1 : H n →L[ℂ] H n) - L) u)‖ := by
              rw [norm_mul]
              have h1 : ‖𝒞           (-(↑θ * Complex.I))‖ = 1 := by
                simpa [neg_mul] using 𝒲                             (-θ)
              rw [h1, one_mul]
          _ ≤ ‖u‖ * ‖(γv • (1 : H n →L[ℂ] H n) - L) u‖ := norm_inner_le_norm _ _
          _ = ‖(γv • (1 : H n →L[ℂ] H n) - L) u‖ := by rw [hu_norm, one_mul]
      have hscale : ‖(γv • (1 : H n →L[ℂ] H n) - L) u‖ = ‖x‖⁻¹ * ‖(γv • (1 : H n →L[ℂ] H n) - L) x‖ := by
        simp [u, map_smul, norm_smul, 𝒰                ]
      rw [hscale] at hnorm_Opu
      calc δ₀ * ‖x‖ ≤ (‖x‖⁻¹ * ‖(γv • (1 : H n →L[ℂ] H n) - L) x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hnorm_Opu hnx_pos.le
        _ = ‖(γv • (1 : H n →L[ℂ] H n) - L) x‖ := by field_simp [hnx_pos.ne']
  have hhom := cauchy_homotopy_eq L σ σ' R δ₀ hδ₀_pos g hσ_cont hσ'_cont hσ_per hσ_deriv hlow01
  have hcirc := cauchy_circle_poly L g
  have hF0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (g.eval (σ θ) * σ' θ) • 𝒥            (σ θ • (1 : H n →L[ℂ] H n) - L)) =
      (2 * Real.pi * Complex.I) • ∫ θ in (0 : ℝ)..(2 * Real.pi), g.eval (σ θ) • K θ := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    dsimp only [K, σ']
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  have h2piI : ((2 : ℂ) * ↑Real.pi * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hcomb : ((2 : ℂ) * ↑Real.pi * Complex.I) • ∫ θ in (0 : ℝ)..(2 * Real.pi), g.eval (σ θ) • K θ =
      ((2 : ℂ) * ↑Real.pi * Complex.I) • 𝒴                L g := by
    rw [← hF0, hhom]
    simpa [R] using hcirc
  have hcancel := congrArg (fun M : H n →L[ℂ] H n => ((2 : ℂ) * ↑Real.pi * Complex.I)⁻¹ • M) hcomb
  rw [smul_smul, inv_mul_cancel₀ h2piI, one_smul, smul_smul, inv_mul_cancel₀ h2piI, one_smul] at hcancel
  exact hcancel

/-! ### Part 4: Double-layer kernel properties, integral-form Lemma 1, and Crouzeix's theorem -/

/-- On finite-dimensional `H n` (`n > 0`), every operator attains its norm on the unit sphere. -/
private lemma exists_unit_norm_apply_eq_opNorm {n : ℕ} (hn : 0 < n) (T : H n →L[ℂ] H n) :
    ∃ x : H n, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  have hS : IsCompact (Metric.sphere (0 : H n) 1) := isCompact_sphere (0 : H n) 1
  let e : H n := PiLp.single 2 ⟨0, hn⟩ (1 : ℂ)
  have he : e ∈ Metric.sphere (0 : H n) 1 := by simp [e, PiLp.norm_single]
  have hcont : Continuous (fun u : H n => ‖T u‖) := T.continuous.norm
  rcases hS.exists_isMaxOn ⟨e, he⟩ hcont.continuousOn with ⟨x, hx, hmax⟩
  have hx_norm : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  refine ⟨x, hx_norm, le_antisymm ?_ ?_⟩
  · have h := T.le_opNorm x
    rwa [hx_norm, mul_one] at h
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (T x)) (fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : H n := ((‖v‖ : ℂ)⁻¹) • v
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, 𝒰                , inv_mul_cancel₀ hnv.ne']
      have hu_mem : u ∈ Metric.sphere (0 : H n) 1 := by simpa [Metric.mem_sphere] using hu_norm
      have hTu : ‖T u‖ ≤ ‖T x‖ := hmax hu_mem
      have hscale : ‖T u‖ = ‖v‖⁻¹ * ‖T v‖ := by
        simp [u, map_smul, norm_smul, 𝒰                ]
      rw [hscale] at hTu
      calc ‖T v‖ = ‖v‖ * (‖v‖⁻¹ * ‖T v‖) := by field_simp [hnv.ne']
        _ ≤ ‖v‖ * ‖T x‖ := mul_le_mul_of_nonneg_left hTu hnv.le
        _ = ‖T x‖ * ‖v‖ := mul_comm _ _

/-- A norm-attaining unit vector `x` for `T` satisfies `(star T * T) x = ‖T‖^2 • x`. -/
private lemma star_mul_self_apply_eq {n : ℕ} (T : H n →L[ℂ] H n) {x : H n}
    (hx : ‖x‖ = 1) (hTx : ‖T x‖ = ‖T‖) :
    (star T * T) x = ((‖T‖ ^ 2 : ℝ) : ℂ) • x := by
  set κ : ℝ := ‖T‖
  have hκ_nn : 0 ≤ κ := norm_nonneg T
  let a : H n := (star T * T) x
  let b : H n := ((κ ^ 2 : ℝ) : ℂ) • x
  have ha_norm : ‖a‖ ≤ κ ^ 2 := by
    have hst : ‖star T‖ = κ := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact ContinuousLinearMap.adjoint.norm_map T
    calc ‖(star T) (T x)‖ ≤ ‖star T‖ * ‖T x‖ := (star T).le_opNorm (T x)
      _ = κ * κ := by rw [hst, hTx]
      _ = κ ^ 2 := (sq κ).symm
  have hb_norm : ‖b‖ = κ ^ 2 := by
    simp [b, norm_smul, 𝒿                   (sq_nonneg κ), hx]
  have hab_re : (inner ℂ a b).re = κ ^ 4 := by
    have hinner : inner ℂ a b = ((κ ^ 2 : ℝ) : ℂ) * inner ℂ (star T (T x)) x := by
      simp [a, b]
    have hadj : inner ℂ (star T (T x)) x = inner ℂ (T x) (T x) := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact ContinuousLinearMap.adjoint_inner_left T x (T x)
    have hTx2 : inner ℂ (T x) (T x) = ((κ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hTx]
      simp [κ]
    rw [hinner, hadj, hTx2]
    push_cast
    have : ((κ : ℂ) ^ 2 * (κ : ℂ) ^ 2).re = ((κ ^ 4 : ℝ) : ℂ).re := by
      congr 1; push_cast; ring
    rw [this, 𝒶                ]
  have hsub_sq : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (inner ℂ a b).re + ‖b‖ ^ 2 := by
    have h := @norm_sub_sq ℂ (H n) _ _ _ a b
    simpa [RCLike.re_to_complex, sq] using h
  have ha_sq : ‖a‖ ^ 2 ≤ κ ^ 4 := by
    calc ‖a‖ ^ 2 ≤ (κ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha_norm 2
      _ = κ ^ 4 := by ring
  have hzero : ‖a - b‖ ^ 2 ≤ 0 := by
    rw [hsub_sq, hab_re, hb_norm]
    nlinarith
  have hnorm0 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- The resolvent `(ζ • 1 - L)⁻¹` commutes with every polynomial `Polynomial.aeval L q`. -/
private lemma ringInverse_commute_aeval {n : ℕ} (L : H n →L[ℂ] H n) (ζ : ℂ)
    (hU : IsUnit (ζ • (1 : H n →L[ℂ] H n) - L)) (q : Polynomial ℂ) :
    𝒥            (ζ • (1 : H n →L[ℂ] H n) - L) * 𝒴                L q =
      𝒴                L q * 𝒥            (ζ • (1 : H n →L[ℂ] H n) - L) := by
  set M : H n →L[ℂ] H n := ζ • (1 : H n →L[ℂ] H n) - L
  set R : H n →L[ℂ] H n := 𝒥            M
  have hML : M * L = L * M := by
    dsimp only [M]
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hRL : Commute R L := by
    change R * L = L * R
    calc R * L = R * (L * (M * R)) := by rw [clm_mul_ringInverse hU, mul_one]
      _ = R * ((L * M) * R) := by rw [mul_assoc]
      _ = R * ((M * L) * R) := by rw [hML]
      _ = (R * M) * (L * R) := by simp only [mul_assoc]
      _ = L * R := by rw [clm_ringInverse_mul hU, one_mul]
  refine 𝓖                        q ?_ ?_
  · intro p₁ p₂ h₁ h₂
    rw [map_add, mul_add, add_mul, h₁, h₂]
  · intro d c
    rw [𝓬                        , 𝓓                             , smul_mul_assoc, one_mul,
      mul_smul_comm, smul_mul_assoc]
    congr 1
    exact hRL.pow_right d

/-- Pointwise Hermitian PSD Cauchy-Schwarz / AM-GM bound without square roots:
if `P` is Hermitian PSD, then `‖inner u (P v)‖ <= (1/2) (Re⟨u, P u⟩ + Re⟨v, P v⟩)`. -/
private lemma norm_inner_psd_le_avg {n : ℕ} {P : H n →L[ℂ] H n}
    (hself : star P = P) (hpsd : ∀ w : H n, 0 ≤ (inner ℂ w (P w)).re) (u v : H n) :
    ‖inner ℂ u (P v)‖ ≤ ((inner ℂ u (P u)).re + (inner ℂ v (P v)).re) / 2 := by
  set z : ℂ := inner ℂ u (P v)
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    linarith [hpsd u, hpsd v]
  · have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let ω : ℂ := star z / (‖z‖ : ℂ)
    have hω_norm : ‖ω‖ = 1 := by
      simp [ω, 𝒰                , div_self hnz.ne']
    have hωz : ω * z = (‖z‖ : ℂ) := by
      dsimp only [ω]
      rw [div_mul_eq_mul_div]
      have hst : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [𝒯               , mul_comm, 𝓚               , 𝓅                        ]
      rw [hst]
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnz.ne'
      push_cast
      field_simp [hne]
    have hnn := hpsd (u - ω • v)
    have hcross : inner ℂ (ω • v) (P u) = star (ω * z) := by
      rw [inner_smul_left, star_mul, ← 𝒯               , mul_comm]
      congr 1
      have h1 : inner ℂ v (P u) = inner ℂ (P v) u := by
        have := ContinuousLinearMap.adjoint_inner_right P v u
        rw [← ContinuousLinearMap.star_eq_adjoint, hself] at this
        exact this
      rw [h1, ← inner_conj_symm, 𝒯               ]
    have hexp : inner ℂ (u - ω • v) (P (u - ω • v)) =
        inner ℂ u (P u) + inner ℂ v (P v) - ω * z - star (ω * z) := by
      have hω2 : star ω * ω = 1 := by
        rw [𝒯               , mul_comm, 𝓚               , 𝓅                        , hω_norm]
        simp
      have h1 : inner ℂ (u - ω • v) (P (u - ω • v)) =
          inner ℂ u (P u) - ω * inner ℂ u (P v) - inner ℂ (ω • v) (P u) +
          (star ω * ω) * inner ℂ v (P v) := by
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, ← 𝒯               ]
        ring
      rw [h1, hω2, one_mul, hcross]
      dsimp only [z]
      ring
    rw [hexp, hωz] at hnn
    have hre : (inner ℂ u (P u) + inner ℂ v (P v) - (‖z‖ : ℂ) - star (‖z‖ : ℂ)).re =
        (inner ℂ u (P u)).re + (inner ℂ v (P v)).re - 2 * ‖z‖ := by
      simp
      ring
    rw [hre] at hnn
    linarith

/-- Pure real telescoping contradiction in Lorist and Schwenninger (2026) Lemma 1. -/
private lemma telescoping_contradiction {κ U M : ℝ} {m : ℕ → ℝ}
    (hgt : 2 < κ) (hU_nn : 0 ≤ U)
    (hm_bdd : ∀ k : ℕ, |m k| ≤ M)
    (hU_upper : U ≤ 2 * κ ^ 2 - κ ^ 3 - κ * m 1)
    (hstep : ∀ k : ℕ, -U / (κ * (κ - 1)) ≤ κ * m k - m (k + 1)) :
    False := by
  have hκ_pos : 0 < κ := by linarith
  have hκ1_pos : 0 < κ - 1 := by linarith
  have htel_N : ∀ N : ℕ, -U / (κ - 1) ^ 2 ≤ κ * m 1 - κ * (κ⁻¹) ^ N * m (N + 1) := by
    intro N
    have hterm : ∀ j : ℕ,
        -((κ⁻¹) ^ (j + 1) * (U / (κ * (κ - 1)))) ≤
        (κ⁻¹) ^ j * m (j + 1) - (κ⁻¹) ^ (j + 1) * m (j + 2) := by
      intro j
      have h1 := hstep (j + 1)
      have hpos : 0 ≤ (κ⁻¹) ^ (j + 1) := pow_nonneg (inv_nonneg.mpr hκ_pos.le) (j + 1)
      have h2 := mul_le_mul_of_nonneg_left h1 hpos
      have hRHS : (κ⁻¹) ^ (j + 1) * (κ * m (j + 1) - m (j + 2)) =
          (κ⁻¹) ^ j * m (j + 1) - (κ⁻¹) ^ (j + 1) * m (j + 2) := by
        rw [pow_succ, mul_sub]
        congr 1
        field_simp [hκ_pos.ne']
      rw [hRHS] at h2
      have hLHS : (κ⁻¹) ^ (j + 1) * (-U / (κ * (κ - 1))) =
          -((κ⁻¹) ^ (j + 1) * (U / (κ * (κ - 1)))) := by ring
      rwa [hLHS] at h2
    have hsum := 𝔫                 (s := 𝓂            N) (fun j _ => hterm j)
    have htel : ∑ j ∈ 𝓂            N, ((κ⁻¹) ^ j * m (j + 1) - (κ⁻¹) ^ (j + 1) * m (j + 2)) =
        m 1 - (κ⁻¹) ^ N * m (N + 1) := by
      have h := 𝔨                     (fun j => (κ⁻¹) ^ j * m (j + 1)) N
      simp only [pow_zero, one_mul, zero_add] at h
      exact h
    have hgeom : ∑ j ∈ 𝓂            N, (κ⁻¹) ^ (j + 1) ≤ 1 / (κ - 1) := by
      have h1 : ∑ j ∈ 𝓂            N, (κ⁻¹) ^ (j + 1) =
          κ⁻¹ * ∑ j ∈ 𝓂            N, (κ⁻¹) ^ j := by
        rw [𝔭             ]
        refine 𝔬                rfl (fun j _ => by rw [pow_succ'])
      have h2 : ∑ j ∈ 𝓂            N, (κ⁻¹) ^ j = (1 - (κ⁻¹) ^ N) / (1 - κ⁻¹) := by
        have hne : κ⁻¹ ≠ 1 := by
          intro h; have : κ = 1 := by field_simp [hκ_pos.ne'] at h; linarith
          linarith
        rw [geom_sum_eq hne N, ← neg_sub 1 ((κ⁻¹) ^ N), ← neg_sub 1 κ⁻¹, neg_div_neg_eq]
      rw [h1, h2]
      have h3 : κ⁻¹ * ((1 - (κ⁻¹) ^ N) / (1 - κ⁻¹)) = (1 - (κ⁻¹) ^ N) / (κ - 1) := by
        have hne : 1 - κ⁻¹ ≠ 0 := by
          intro h
          have : κ⁻¹ = 1 := by linarith
          have : κ = 1 := by field_simp [hκ_pos.ne'] at this; linarith
          linarith
        field_simp [hκ_pos.ne', hκ1_pos.ne', hne]
      rw [h3]
      have hpow_nn : 0 ≤ (κ⁻¹) ^ N := pow_nonneg (inv_nonneg.mpr hκ_pos.le) N
      exact div_le_div_of_nonneg_right (by linarith) hκ1_pos.le
    rw [htel, 𝔩                     , ← 𝔪             ] at hsum
    have hU_fac : 0 ≤ U / (κ * (κ - 1)) := div_nonneg hU_nn (mul_pos hκ_pos hκ1_pos).le
    have hbound_sum : (∑ j ∈ 𝓂            N, (κ⁻¹) ^ (j + 1)) * (U / (κ * (κ - 1))) ≤
        (1 / (κ - 1)) * (U / (κ * (κ - 1))) :=
      mul_le_mul_of_nonneg_right hgeom hU_fac
    have hmulκ := mul_le_mul_of_nonneg_left (le_trans (neg_le_neg hbound_sum) hsum) hκ_pos.le
    have hL : κ * -((1 / (κ - 1)) * (U / (κ * (κ - 1)))) = -U / (κ - 1) ^ 2 := by
      field_simp [hκ_pos.ne', hκ1_pos.ne']
    rw [hL] at hmulκ
    linarith
  have hm1_low : -U / (κ - 1) ^ 2 ≤ κ * m 1 := by
    have hrem : ∀ N : ℕ, -U / (κ - 1) ^ 2 - κ * m 1 ≤ κ * M * (κ⁻¹) ^ N := by
      intro N
      have h1 := htel_N N
      have h2 := (abs_le.mp (hm_bdd (N + 1))).1
      have h3 : 0 ≤ κ * (κ⁻¹) ^ N := mul_nonneg hκ_pos.le (pow_nonneg (inv_nonneg.mpr hκ_pos.le) N)
      have h4 : -M * (κ * (κ⁻¹) ^ N) ≤ m (N + 1) * (κ * (κ⁻¹) ^ N) :=
        mul_le_mul_of_nonneg_right h2 h3
      linarith
    by_contra hlt
    push Not at hlt
    have hgap : 0 < -U / (κ - 1) ^ 2 - κ * m 1 := by linarith
    have hinv_lt : κ⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
    have htend : 𝒻              (fun N : ℕ => κ * M * (κ⁻¹) ^ N) 𝓑            (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hκ_pos.le) hinv_lt).const_mul (κ * M)
      simpa using h
    have hev := htend.eventually (gt_mem_nhds hgap)
    rw [𝓰                      ] at hev
    rcases hev with ⟨N, hN⟩
    linarith [hrem N, hN N le_rfl]
  have h1 : U * (1 - 1 / (κ - 1) ^ 2) ≤ κ ^ 2 * (2 - κ) := by
    rw [neg_div] at hm1_low
    have hcomb : U - U / (κ - 1) ^ 2 ≤ 2 * κ ^ 2 - κ ^ 3 := by linarith
    have hL : U * (1 - 1 / (κ - 1) ^ 2) = U - U / (κ - 1) ^ 2 := by ring
    have hR : κ ^ 2 * (2 - κ) = 2 * κ ^ 2 - κ ^ 3 := by ring
    linarith
  have hden : 1 < (κ - 1) ^ 2 := by nlinarith
  have hfac_pos : 0 < 1 - 1 / (κ - 1) ^ 2 := by
    have : 1 / (κ - 1) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hden
    linarith
  have hLHS : 0 ≤ U * (1 - 1 / (κ - 1) ^ 2) := mul_nonneg hU_nn hfac_pos.le
  have hRHS : κ ^ 2 * (2 - κ) < 0 := by nlinarith
  linarith

/-- Single-step lower bound in integral-form Lemma 1: `-U / (κ(κ - 1)) <= κ m k - m (k + 1)`. -/
private lemma integral_lemma1_step {n : ℕ}
    (T : H n →L[ℂ] H n) (P : ℝ → (H n →L[ℂ] H n)) (qσ : ℝ → ℂ)
    (Φ E : ℕ → (H n →L[ℂ] H n)) (x : H n) (κ : ℝ)
    (hgt : 2 < κ)
    (heig : (star T * T) x = ((κ ^ 2 : ℝ) : ℂ) • x)
    (hP_c : Continuous P) (hqσ_c : Continuous qσ)
    (hP_self : ∀ θ : ℝ, star (P θ) = P θ)
    (hP_psd : ∀ θ : ℝ, ∀ v : H n, 0 ≤ (inner ℂ v (P θ v)).re)
    (hP_inner : ∀ a b : H n,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (inner ℂ a (P θ b)).re = (inner ℂ a b).re)
    (hqσ_le : ∀ θ : ℝ, ‖qσ θ‖ ≤ 1)
    (hΦ_star : ∀ k : ℕ, star (Φ k) = ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (qσ θ) ^ k) • P θ)
    (hE_eq : ∀ k : ℕ, E k = ((2 : ℝ) : ℂ) • star (Φ k) - (star T) ^ k)
    (hE_comm : ∀ k : ℕ, E k * T = T * E k)
    (k : ℕ) :
    let w : ℝ → H n := fun θ => star (qσ θ) • (T x) - (κ : ℂ) • x;
    let U : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), (inner ℂ (w θ) (P θ (w θ))).re;
    (-U) / (κ * (κ - 1)) ≤
      κ * (inner ℂ x ((T ^ k * E k) x)).re - (inner ℂ x ((T ^ (k + 1) * E (k + 1)) x)).re := by
  intro w U
  have hκ_pos : 0 < κ := by linarith
  have hκ1_pos : 0 < κ - 1 := by linarith
  have hqσ_star_c : Continuous (fun θ => star (qσ θ)) := 𝓫.continuous.comp               hqσ_c
  have hw_c : Continuous w := (hqσ_star_c.smul continuous_const).sub continuous_const
  have hPw_c : Continuous (fun θ => P θ (w θ)) :=
    (ContinuousLinearMap.apply ℂ (H n)).continuous₂.comp (hw_c.prodMk hP_c)
  have hU_c : Continuous (fun θ => (inner ℂ (w θ) (P θ (w θ))).re) :=
    𝒱.comp                     (hw_c.inner hPw_c)
  let y : H n := ((star T) ^ k) x
  have hmk : (inner ℂ x ((T ^ k * E k) x)).re = (inner ℂ y (E k x)).re := by
    dsimp only [y]
    have h1 : inner ℂ (((star T) ^ k) x) (E k x) = inner ℂ x ((T ^ k) (E k x)) := by
      have hst : star ((star T) ^ k) = T ^ k := by rw [star_pow, star_star]
      have := ContinuousLinearMap.adjoint_inner_right ((star T) ^ k) x (E k x)
      rw [← ContinuousLinearMap.star_eq_adjoint, hst] at this
      exact this.symm
    rw [h1]
    rfl
  have hmk1 : (inner ℂ x ((T ^ (k + 1) * E (k + 1)) x)).re = (inner ℂ y (E (k + 1) (T x))).re := by
    dsimp only [y]
    have hcomm : T ^ (k + 1) * E (k + 1) = T ^ k * (E (k + 1) * T) := by
      rw [pow_succ, mul_assoc, hE_comm (k + 1)]
    rw [hcomm]
    have h1 : inner ℂ (((star T) ^ k) x) (E (k + 1) (T x)) =
        inner ℂ x ((T ^ k) (E (k + 1) (T x))) := by
      have hst : star ((star T) ^ k) = T ^ k := by rw [star_pow, star_star]
      have := ContinuousLinearMap.adjoint_inner_right ((star T) ^ k) x (E (k + 1) (T x))
      rw [← ContinuousLinearMap.star_eq_adjoint, hst] at this
      exact this.symm
    rw [h1]
    rfl
  have hcomb_vec : (κ : ℂ) • E k x - E (k + 1) (T x) =
      (((κ * (κ - 1) : ℝ) : ℂ) • y) -
      ((2 : ℝ) : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (qσ θ) ^ k) • P θ (w θ) := by
    have hEk := hE_eq k
    have hEk1 := hE_eq (k + 1)
    have hpow_eig : ((star T) ^ (k + 1)) (T x) = ((κ ^ 2 : ℝ) : ℂ) • y := by
      rw [pow_succ]
      change ((star T) ^ k) ((star T * T) x) = _
      rw [heig, map_smul]
    have hΦ_diff : (κ : ℂ) • (((2 : ℝ) : ℂ) • star (Φ k)) x -
        (((2 : ℝ) : ℂ) • star (Φ (k + 1))) (T x) =
        -(((2 : ℝ) : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (star (qσ θ) ^ k) • P θ (w θ)) := by
      have hintk : IntervalIntegrable (fun θ => (star (qσ θ) ^ k) • P θ)
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_star_c.pow k).smul hP_c).intervalIntegrable _ _
      have hintk1 : IntervalIntegrable (fun θ => (star (qσ θ) ^ (k + 1)) • P θ)
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_star_c.pow (k + 1)).smul hP_c).intervalIntegrable _ _
      have hIx : star (Φ k) x = ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (qσ θ) ^ k) • P θ x := by
        rw [hΦ_star k, apply_intervalIntegral x hintk]
        rfl
      have hITx : star (Φ (k + 1)) (T x) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (qσ θ) ^ (k + 1)) • P θ (T x) := by
        rw [hΦ_star (k + 1), apply_intervalIntegral (T x) hintk1]
        rfl
      have h1 : (κ : ℂ) • (((2 : ℝ) : ℂ) • star (Φ k)) x -
          (((2 : ℝ) : ℂ) • star (Φ (k + 1))) (T x) =
          ((2 : ℝ) : ℂ) • ((κ : ℂ) • star (Φ k) x - star (Φ (k + 1)) (T x)) := by
        change (κ : ℂ) • (((2 : ℝ) : ℂ) • star (Φ k) x) - ((2 : ℝ) : ℂ) • star (Φ (k + 1)) (T x) = _
        rw [smul_comm (κ : ℂ) ((2 : ℝ) : ℂ), ← smul_sub]
      have hintA : IntervalIntegrable (fun θ => (κ : ℂ) • ((star (qσ θ) ^ k) • P θ x))
          𝒢                    0 (2 * Real.pi) :=
        ((continuous_const (y := (κ : ℂ))).smul ((hqσ_star_c.pow k).smul
          ((ContinuousLinearMap.apply ℂ (H n) x).continuous.comp hP_c))).intervalIntegrable _ _
      have hintB : IntervalIntegrable (fun θ => (star (qσ θ) ^ (k + 1)) • P θ (T x))
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_star_c.pow (k + 1)).smul
          ((ContinuousLinearMap.apply ℂ (H n) (T x)).continuous.comp hP_c)).intervalIntegrable _ _
      rw [h1, hIx, hITx, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_sub hintA hintB,
        ← smul_neg, ← intervalIntegral.integral_neg]
      congr 1
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      dsimp only [w]
      rw [map_sub, map_smul, map_smul, smul_sub, smul_smul, smul_smul, smul_smul,
        pow_succ, neg_sub]
      congr 1
      congr 1; ring
    have hLHS : (κ : ℂ) • E k x - E (k + 1) (T x) =
        ((κ : ℂ) • (((2 : ℝ) : ℂ) • star (Φ k)) x - (((2 : ℝ) : ℂ) • star (Φ (k + 1))) (T x)) +
        (((star T) ^ (k + 1)) (T x) - (κ : ℂ) • ((star T) ^ k) x) := by
      rw [hEk, hEk1]
      change (κ : ℂ) • ((((2 : ℝ) : ℂ) • star (Φ k)) x - ((star T) ^ k) x) -
        ((((2 : ℝ) : ℂ) • star (Φ (k + 1))) (T x) - ((star T) ^ (k + 1)) (T x)) = _
      rw [smul_sub]
      abel
    rw [hLHS, hΦ_diff, hpow_eig]
    have hy_coeff : ((κ ^ 2 : ℝ) : ℂ) • y - (κ : ℂ) • y = (((κ * (κ - 1) : ℝ) : ℂ) • y) := by
      rw [← sub_smul]
      congr 1
      push_cast; ring
    rw [hy_coeff, add_comm, ← sub_eq_add_neg]
  let c₀ : ℝ := κ * (κ - 1)
  have hc₀_pos : 0 < c₀ := mul_pos hκ_pos hκ1_pos
  have hdiff_eq : κ * (inner ℂ x ((T ^ k * E k) x)).re -
      (inner ℂ x ((T ^ (k + 1) * E (k + 1)) x)).re =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (c₀ * (inner ℂ y (P θ y)).re -
          2 * (inner ℂ y ((star (qσ θ) ^ k) • P θ (w θ))).re) := by
    have h1 : κ * (inner ℂ x ((T ^ k * E k) x)).re -
        (inner ℂ x ((T ^ (k + 1) * E (k + 1)) x)).re =
        (inner ℂ y ((κ : ℂ) • E k x - E (k + 1) (T x))).re := by
      rw [hmk, hmk1, inner_sub_right, inner_smul_right]
      simp
    rw [h1, hcomb_vec, inner_sub_right, inner_smul_right, inner_smul_right]
    have hint_w : IntervalIntegrable (fun θ => (star (qσ θ) ^ k) • P θ (w θ))
        𝒢                    0 (2 * Real.pi) :=
      ((hqσ_star_c.pow k).smul hPw_c).intervalIntegrable _ _
    have hint_in : IntervalIntegrable (fun θ => inner ℂ y ((star (qσ θ) ^ k) • P θ (w θ)))
        𝒢                    0 (2 * Real.pi) :=
      (continuous_const.inner ((hqσ_star_c.pow k).smul hPw_c)).intervalIntegrable _ _
    rw [inner_intervalIntegral_right y hint_w]
    have hrm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
    rw [𝓋             , hrm, hrm, re_intervalIntegral hint_in, ← hP_inner y y,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hint1 : IntervalIntegrable (fun θ => c₀ * (inner ℂ y (P θ y)).re)
        𝒢                    0 (2 * Real.pi) :=
      (continuous_const.mul (𝒱.comp                     (continuous_const.inner
        ((ContinuousLinearMap.apply ℂ (H n) y).continuous.comp hP_c)))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun θ => 2 * (inner ℂ y ((star (qσ θ) ^ k) • P θ (w θ))).re)
        𝒢                    0 (2 * Real.pi) :=
      (continuous_const.mul (𝒱.comp                    
        (continuous_const.inner ((hqσ_star_c.pow k).smul hPw_c)))).intervalIntegrable _ _
    exact (intervalIntegral.integral_sub hint1 hint2).symm
  have hpt_low : ∀ θ : ℝ,
      -((inner ℂ (w θ) (P θ (w θ))).re / c₀) ≤
      c₀ * (inner ℂ y (P θ y)).re -
        2 * (inner ℂ y ((star (qσ θ) ^ k) • P θ (w θ))).re := by
    intro θ
    set z : ℂ := star (qσ θ) ^ k
    have hz1 : ‖z‖ ^ 2 ≤ 1 := by
      have : ‖z‖ ≤ 1 := by
        dsimp only [z]
        rw [norm_pow, norm_star]
        exact pow_le_one₀ (norm_nonneg _) (hqσ_le θ)
      nlinarith [norm_nonneg z]
    have hnn := hP_psd θ ((c₀ : ℂ) • y - z • w θ)
    have hcross : inner ℂ (z • w θ) (P θ ((c₀ : ℂ) • y)) =
        star ((c₀ : ℂ) * inner ℂ y (z • P θ (w θ))) := by
      rw [map_smul, inner_smul_left, inner_smul_right, inner_smul_right, star_mul, star_mul,
        ← 𝒯               , 𝒯               , 𝒵                  ]
      have h1 : inner ℂ (w θ) (P θ y) = inner ℂ (P θ (w θ)) y := by
        have := ContinuousLinearMap.adjoint_inner_right (P θ) (w θ) y
        rw [← ContinuousLinearMap.star_eq_adjoint, hP_self θ] at this
        exact this
      rw [h1, ← inner_conj_symm]
      ring
    have hexp : inner ℂ ((c₀ : ℂ) • y - z • w θ) (P θ ((c₀ : ℂ) • y - z • w θ)) =
        ((c₀ ^ 2 : ℝ) : ℂ) * inner ℂ y (P θ y) +
        ((‖z‖ ^ 2 : ℝ) : ℂ) * inner ℂ (w θ) (P θ (w θ)) -
        (c₀ : ℂ) * inner ℂ y (z • P θ (w θ)) -
        star ((c₀ : ℂ) * inner ℂ y (z • P θ (w θ))) := by
      have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [𝒯               , mul_comm, 𝓚               , 𝓅                        ]
      have h1 : inner ℂ ((c₀ : ℂ) • y - z • w θ) (P θ ((c₀ : ℂ) • y - z • w θ)) =
          ((c₀ : ℂ) * (c₀ : ℂ)) * inner ℂ y (P θ y) -
          (c₀ : ℂ) * inner ℂ y (z • P θ (w θ)) -
          inner ℂ (z • w θ) (P θ ((c₀ : ℂ) • y)) +
          (star z * z) * inner ℂ (w θ) (P θ (w θ)) := by
        simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, 𝒵                  , ← 𝒯               ]
        ring
      rw [h1, hzz, hcross]
      push_cast; ring
    rw [hexp] at hnn
    have hrm : ∀ (r : ℝ) (ξ : ℂ), ((r : ℂ) * ξ).re = r * ξ.re := fun r ξ => by simp
    simp only [𝓋             , 𝓃             , hrm, 𝒯               , 𝓔              ] at hnn
    have hquad : 0 ≤ c₀ * (c₀ * (inner ℂ y (P θ y)).re -
        2 * (inner ℂ y (z • P θ (w θ))).re) + (inner ℂ (w θ) (P θ (w θ))).re := by
      have hzw : ‖z‖ ^ 2 * (inner ℂ (w θ) (P θ (w θ))).re ≤ (inner ℂ (w θ) (P θ (w θ))).re := by
        nlinarith [hP_psd θ (w θ)]
      nlinarith
    have hdiv := div_nonneg hquad hc₀_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hc₀_pos.ne'] at hdiv
    linarith
  rw [hdiff_eq]
  have hL : -U / c₀ = ∫ θ in (0 : ℝ)..(2 * Real.pi), -((inner ℂ (w θ) (P θ (w θ))).re / c₀) := by
    dsimp only [U]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_div, neg_div]
  rw [hL]
  have hint1 : IntervalIntegrable (fun θ => -((inner ℂ (w θ) (P θ (w θ))).re / c₀))
      𝒢                    0 (2 * Real.pi) :=
    (hU_c.div_const c₀).neg.intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun θ => c₀ * (inner ℂ y (P θ y)).re -
        2 * (inner ℂ y ((star (qσ θ) ^ k) • P θ (w θ))).re)
      𝒢                    0 (2 * Real.pi) :=
    ((continuous_const.mul (𝒱.comp                     (continuous_const.inner
      ((ContinuousLinearMap.apply ℂ (H n) y).continuous.comp hP_c)))).sub
      (continuous_const.mul (𝒱.comp                    
        (continuous_const.inner ((hqσ_star_c.pow k).smul hPw_c))))).intervalIntegrable _ _
  exact intervalIntegral.integral_mono_on (by positivity) hint1 hint2 (fun θ _ => hpt_low θ)

/-- Integral-form Lemma 1 of Lorist and Schwenninger (2026):
given an operator `T`, a Hermitian PSD unital kernel `P` on `[0, 2π]`, a continuous function
`|qσ(θ)| <= 1`, operators `Φ k` with `‖Φ k‖ <= 1` and `star (Φ k) = ∫ star(qσ)^k • P`,
and uniformly bounded operators `E k = 2 • star (Φ k) - (star T)^k` commuting with `T`,
we must have `‖T‖ <= 2`. -/
private lemma integral_lemma1 {n : ℕ} (hn : 0 < n)
    (T : H n →L[ℂ] H n) (P : ℝ → (H n →L[ℂ] H n)) (qσ : ℝ → ℂ)
    (Φ E : ℕ → (H n →L[ℂ] H n)) (C : ℝ) (hC_nn : 0 ≤ C)
    (hP_c : Continuous P) (hqσ_c : Continuous qσ)
    (hP_self : ∀ θ : ℝ, star (P θ) = P θ)
    (hP_psd : ∀ θ : ℝ, ∀ v : H n, 0 ≤ (inner ℂ v (P θ v)).re)
    (hP_unital : ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ = 1)
    (hqσ_le : ∀ θ : ℝ, ‖qσ θ‖ ≤ 1)
    (hΦ_star : ∀ k : ℕ, star (Φ k) = ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (qσ θ) ^ k) • P θ)
    (hE_eq : ∀ k : ℕ, E k = ((2 : ℝ) : ℂ) • star (Φ k) - (star T) ^ k)
    (hE_comm : ∀ k : ℕ, E k * T = T * E k)
    (hE_le : ∀ k : ℕ, ‖E k‖ ≤ C)
    (hΦ_norm : ∀ k : ℕ, ‖Φ k‖ ≤ 1) :
    ‖T‖ ≤ 2 := by
  have hqσ_star_c : Continuous (fun θ => star (qσ θ)) := 𝓫.continuous.comp               hqσ_c
  -- Uniform power bound ‖T^k‖ <= 2 + C
  have hTpow_le : ∀ k : ℕ, ‖T ^ k‖ ≤ 2 + C := by
    intro k
    have h1 : T ^ k = ((2 : ℝ) : ℂ) • Φ k - star (E k) := by
      have h := congrArg star (hE_eq k)
      rw [ContinuousLinearMap.star_eq_adjoint (E k), ContinuousLinearMap.star_eq_adjoint,
        map_sub, map_smulₛₗ, 𝒵                  ,
        ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, star_pow, star_star, star_star] at h
      have h2 : ((2 : ℝ) : ℂ) • Φ k = star (E k) + T ^ k := eq_add_of_sub_eq h.symm
      exact eq_sub_of_add_eq (by rw [add_comm]; exact h2.symm)
    rw [h1]
    have hstE : ‖star (E k)‖ = ‖E k‖ := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      exact ContinuousLinearMap.adjoint.norm_map (E k)
    calc ‖((2 : ℝ) : ℂ) • Φ k - star (E k)‖
        ≤ ‖((2 : ℝ) : ℂ) • Φ k‖ + ‖star (E k)‖ := norm_sub_le _ _
      _ = 2 * ‖Φ k‖ + ‖E k‖ := by rw [norm_smul, 𝒰                , hstE]; norm_num
      _ ≤ 2 * 1 + C := by linarith [hΦ_norm k, hE_le k]
      _ = 2 + C := by ring
  by_contra hgt
  push Not at hgt
  set κ : ℝ := ‖T‖
  have hκ_pos : 0 < κ := by linarith
  have hκ1_pos : 0 < κ - 1 := by linarith
  rcases exists_unit_norm_apply_eq_opNorm hn T with ⟨x, hx_norm, hTx_norm⟩
  have heig : (star T * T) x = ((κ ^ 2 : ℝ) : ℂ) • x := star_mul_self_apply_eq T hx_norm hTx_norm
  let m : ℕ → ℝ := fun k => (inner ℂ x ((T ^ k * E k) x)).re
  have hm_bdd : ∀ k : ℕ, |m k| ≤ (2 + C) * C := by
    intro k
    dsimp only [m]
    calc |(inner ℂ x ((T ^ k * E k) x)).re|
        ≤ ‖inner ℂ x ((T ^ k * E k) x)‖ := 𝓱                      _
      _ ≤ ‖x‖ * ‖(T ^ k * E k) x‖ := norm_inner_le_norm _ _
      _ = ‖(T ^ k * E k) x‖ := by rw [hx_norm, one_mul]
      _ ≤ ‖T ^ k * E k‖ * ‖x‖ := (T ^ k * E k).le_opNorm x
      _ = ‖T ^ k * E k‖ := by rw [hx_norm, mul_one]
      _ ≤ ‖T ^ k‖ * ‖E k‖ := norm_mul_le _ _
      _ ≤ (2 + C) * C := mul_le_mul (hTpow_le k) (hE_le k) (norm_nonneg _) (by linarith)
  -- Helper: ∫_0^{2π} Re⟨a, P θ b⟩ = Re⟨a, b⟩
  have hP_inner : ∀ a b : H n,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (inner ℂ a (P θ b)).re = (inner ℂ a b).re := by
    intro a b
    have hintP : IntervalIntegrable P 𝒢                    0 (2 * Real.pi) :=
      hP_c.intervalIntegrable _ _
    have hintPb : IntervalIntegrable (fun θ => P θ b) 𝒢                    0 (2 * Real.pi) :=
      ((ContinuousLinearMap.apply ℂ (H n) b).continuous.comp hP_c).intervalIntegrable _ _
    have hintPin : IntervalIntegrable (fun θ => inner ℂ a (P θ b)) 𝒢                    0 (2 * Real.pi) :=
      (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) b).continuous.comp hP_c)).intervalIntegrable _ _
    rw [← re_intervalIntegral hintPin, ← inner_intervalIntegral_right a hintPb,
      ← apply_intervalIntegral b hintP, hP_unital]
    rfl
  let w : ℝ → H n := fun θ => star (qσ θ) • (T x) - (κ : ℂ) • x
  have hw_c : Continuous w := (hqσ_star_c.smul continuous_const).sub continuous_const
  have hPw_c : Continuous (fun θ => P θ (w θ)) :=
    (ContinuousLinearMap.apply ℂ (H n)).continuous₂.comp (hw_c.prodMk hP_c)
  have hU_c : Continuous (fun θ => (inner ℂ (w θ) (P θ (w θ))).re) :=
    𝒱.comp                     (hw_c.inner hPw_c)
  let U : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), (inner ℂ (w θ) (P θ (w θ))).re
  have hU_nn : 0 ≤ U :=
    intervalIntegral.integral_nonneg (by positivity) (fun θ _ => hP_psd θ (w θ))
  -- Upper bound: U <= 2 κ^2 - κ^3 - κ m(1)
  have hU_upper : U ≤ 2 * κ ^ 2 - κ ^ 3 - κ * m 1 := by
    have hpt : ∀ θ : ℝ, (inner ℂ (w θ) (P θ (w θ))).re ≤
        (inner ℂ (T x) (P θ (T x))).re + κ ^ 2 * (inner ℂ x (P θ x)).re -
          2 * κ * (inner ℂ x ((star (qσ θ) • P θ) (T x))).re := by
      intro θ
      set c : ℂ := star (qσ θ)
      have hcross : inner ℂ (c • (T x)) (P θ ((κ : ℂ) • x)) =
          star ((κ : ℂ) * c * inner ℂ x (P θ (T x))) := by
        rw [map_smul, inner_smul_left, inner_smul_right, star_mul, star_mul,
          ← 𝒯               , 𝒯               , 𝒵                  ]
        have h1 : inner ℂ (T x) (P θ x) = inner ℂ (P θ (T x)) x := by
          have := ContinuousLinearMap.adjoint_inner_right (P θ) (T x) x
          rw [← ContinuousLinearMap.star_eq_adjoint, hP_self θ] at this
          exact this
        rw [h1, ← inner_conj_symm]
        ring
      have hexp : inner ℂ (w θ) (P θ (w θ)) =
          ((‖c‖ ^ 2 : ℝ) : ℂ) * inner ℂ (T x) (P θ (T x)) +
          ((κ ^ 2 : ℝ) : ℂ) * inner ℂ x (P θ x) -
          (κ : ℂ) * c * inner ℂ x (P θ (T x)) -
          star ((κ : ℂ) * c * inner ℂ x (P θ (T x))) := by
        have hcc : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [𝒯               , mul_comm, 𝓚               , 𝓅                        ]
        have h1 : inner ℂ (w θ) (P θ (w θ)) =
            (star c * c) * inner ℂ (T x) (P θ (T x)) -
            inner ℂ (c • (T x)) (P θ ((κ : ℂ) • x)) -
            (κ : ℂ) * c * inner ℂ x (P θ (T x)) +
            ((κ : ℂ) * (κ : ℂ)) * inner ℂ x (P θ x) := by
          dsimp only [w]
          simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
            inner_smul_left, inner_smul_right, 𝒵                  , ← 𝒯               ]
          ring
        rw [h1, hcc, hcross]
        push_cast; ring
      have hre : (inner ℂ (w θ) (P θ (w θ))).re =
          ‖c‖ ^ 2 * (inner ℂ (T x) (P θ (T x))).re +
          κ ^ 2 * (inner ℂ x (P θ x)).re -
          2 * κ * (c * inner ℂ x (P θ (T x))).re := by
        rw [hexp]
        have hrm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
        simp only [𝓋             , 𝓃             , hrm, 𝒯               , 𝓔              ]
        rw [mul_assoc, hrm]
        ring
      rw [hre]
      have hc1 : ‖c‖ ^ 2 ≤ 1 := by
        have : ‖c‖ ≤ 1 := by simpa [c, norm_star] using hqσ_le θ
        nlinarith [norm_nonneg c]
      have h1 : ‖c‖ ^ 2 * (inner ℂ (T x) (P θ (T x))).re ≤ (inner ℂ (T x) (P θ (T x))).re := by
        nlinarith [hP_psd θ (T x)]
      have h2 : (c * inner ℂ x (P θ (T x))).re = (inner ℂ x ((c • P θ) (T x))).re := by
        change _ = (inner ℂ x (c • P θ (T x))).re
        rw [inner_smul_right]
      rw [h2]
      linarith
    have hintA : IntervalIntegrable (fun θ => (inner ℂ (T x) (P θ (T x))).re)
        𝒢                    0 (2 * Real.pi) :=
      (𝒱.comp                     (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) (T x)).continuous.comp hP_c))).intervalIntegrable _ _
    have hintB : IntervalIntegrable (fun θ => κ ^ 2 * (inner ℂ x (P θ x)).re)
        𝒢                    0 (2 * Real.pi) :=
      (continuous_const.mul (𝒱.comp                     (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) x).continuous.comp hP_c)))).intervalIntegrable _ _
    have hintC : IntervalIntegrable (fun θ => 2 * κ * (inner ℂ x ((star (qσ θ) • P θ) (T x))).re)
        𝒢                    0 (2 * Real.pi) :=
      (continuous_const.mul (𝒱.comp                     (continuous_const.inner
        ((ContinuousLinearMap.apply ℂ (H n) (T x)).continuous.comp (hqσ_star_c.smul hP_c))))).intervalIntegrable _ _
    have hmono : U ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((inner ℂ (T x) (P θ (T x))).re + κ ^ 2 * (inner ℂ x (P θ x)).re -
          2 * κ * (inner ℂ x ((star (qσ θ) • P θ) (T x))).re) :=
      intervalIntegral.integral_mono_on (by positivity)
        (hU_c.intervalIntegrable (μ := 𝒢                   ) _ _)
        ((hintA.add hintB).sub hintC) (fun θ _ => hpt θ)
    rw [intervalIntegral.integral_sub (hintA.add hintB) hintC,
      intervalIntegral.integral_add hintA hintB,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hP_inner (T x) (T x), hP_inner x x] at hmono
    have hTx_re : (inner ℂ (T x) (T x)).re = κ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, hTx_norm]
      change ((κ : ℂ) ^ 2).re = κ ^ 2
      rw [← 𝓴                 , 𝒶                ]
    have hx_re : (inner ℂ x x).re = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hx_norm]; simp
    have hΦ1_re : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (inner ℂ x ((star (qσ θ) • P θ) (T x))).re = (inner ℂ x (star (Φ 1) (T x))).re := by
      have hint1 : IntervalIntegrable (fun θ => (star (qσ θ) ^ 1) • P θ)
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_star_c.pow 1).smul hP_c).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ => ((star (qσ θ) ^ 1) • P θ) (T x))
          𝒢                    0 (2 * Real.pi) :=
        ((ContinuousLinearMap.apply ℂ (H n) (T x)).continuous.comp ((hqσ_star_c.pow 1).smul hP_c)).intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun θ => inner ℂ x (((star (qσ θ) ^ 1) • P θ) (T x)))
          𝒢                    0 (2 * Real.pi) :=
        (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) (T x)).continuous.comp ((hqσ_star_c.pow 1).smul hP_c))).intervalIntegrable _ _
      rw [hΦ_star 1, apply_intervalIntegral (T x) hint1,
        inner_intervalIntegral_right x hint2, re_intervalIntegral hint3]
      refine intervalIntegral.integral_congr (fun θ _ => by simp)
    have h2Φ1 : 2 * (inner ℂ x (star (Φ 1) (T x))).re = κ ^ 2 + m 1 := by
      have h1 : ((2 : ℝ) : ℂ) • star (Φ 1) = star T + E 1 := by
        have h := hE_eq 1
        simp only [pow_one] at h
        have h' := eq_add_of_sub_eq h.symm
        rw [add_comm] at h'
        exact h'
      have h2 : inner ℂ x ((((2 : ℝ) : ℂ) • star (Φ 1)) (T x)) =
          inner ℂ x ((star T * T) x) + inner ℂ x ((E 1 * T) x) := by
        rw [h1]
        change inner ℂ x (star T (T x) + E 1 (T x)) = _
        rw [inner_add_right]
        rfl
      have h3 : (inner ℂ x ((((2 : ℝ) : ℂ) • star (Φ 1)) (T x))).re =
          2 * (inner ℂ x (star (Φ 1) (T x))).re := by
        change (inner ℂ x (((2 : ℝ) : ℂ) • star (Φ 1) (T x))).re = _
        rw [inner_smul_right]
        simp
      have h4 : (inner ℂ x ((star T * T) x)).re = κ ^ 2 := by
        rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hx_norm]
        change (((κ ^ 2 : ℝ) : ℂ) * ((1 : ℂ) ^ 2)).re = κ ^ 2
        rw [one_pow, mul_one, 𝒶                ]
      have h5 : (inner ℂ x ((E 1 * T) x)).re = m 1 := by
        rw [hE_comm 1]
        simp [m]
      rw [← h3, h2, 𝓃             , h4, h5]
    rw [hTx_re, hx_re, hΦ1_re] at hmono
    nlinarith
  have hstep : ∀ k : ℕ, -U / (κ * (κ - 1)) ≤ κ * m k - m (k + 1) :=
    fun k => integral_lemma1_step T P qσ Φ E x κ hgt heig hP_c hqσ_c hP_self hP_psd
      hP_inner hqσ_le hΦ_star hE_eq hE_comm k
  exact telescoping_contradiction hgt hU_nn hm_bdd hU_upper hstep

/-- Core Lorist-Schwenninger (2026) theorem in integral form:
if `|q(σ(θ))| <= 1` on a smooth strictly convex support curve surrounding `W(A)`,
then `‖q(A)‖ <= 2`. -/
private lemma crouzeix_unit_bound {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    {h h' h'' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh_c : Continuous h) (hh'_c : Continuous h') (hh''_c : Continuous h'')
    (hh_p : 𝒬                 h (2 * Real.pi))
    (hh'_p : 𝒬                 h' (2 * Real.pi))
    (hd1 : ∀ θ : ℝ, HasDerivAt h (h' θ) θ)
    (hd2 : ∀ θ : ℝ, HasDerivAt h' (h'' θ) θ)
    (hsupp : ∀ θ : ℝ, supportFun A θ + ε ≤ h θ)
    (hcurv : ∀ θ : ℝ, 0 ≤ h θ + h'' θ)
    (q : Polynomial ℂ)
    (hq : ∀ θ : ℝ, ‖q.eval (𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ)))‖ ≤ 1) :
    ‖𝒴                (𝒪                     (n := Fin n) (𝕜 := ℂ) A) q‖ ≤ 2 := by
  let L : H n →L[ℂ] H n := 𝒪                     (n := Fin n) (𝕜 := ℂ) A
  let σ : ℝ → ℂ := fun θ => 𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ))
  let R₀ : ℝ → (H n →L[ℂ] H n) := fun θ => 𝒥            (σ θ • (1 : H n →L[ℂ] H n) - L)
  let K : ℝ → (H n →L[ℂ] H n) := fun θ =>
    (((2 * Real.pi)⁻¹ * (h θ + h'' θ) : ℝ) : ℂ) • (𝒞           (↑θ * Complex.I) • R₀ θ)
  let P : ℝ → (H n →L[ℂ] H n) := fun θ => ((1 / 2 : ℝ) : ℂ) • (K θ + star (K θ))
  let T : H n →L[ℂ] H n := 𝒴                L q
  have hσ_c : Continuous σ :=
    (𝒸.comp                      (𝒦.mul                         continuous_const)).mul
      ((𝒦.comp                         hh_c).add
        (continuous_const.mul (𝒦.comp                         hh'_c)))
  -- Lower bound & invertibility on σ θ • 1 - L
  have hOp_re : ∀ θ : ℝ, ∀ y : H n,
      ε * ‖y‖ ^ 2 ≤ (𝒞           (-(↑θ * Complex.I)) * inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y)).re := by
    intro θ y
    by_cases hy : y = 0
    · simp [hy]
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let u : H n := ((‖y‖ : ℂ)⁻¹) • y
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, 𝒰                , inv_mul_cancel₀ hny.ne']
      have hre_Lu : (𝒞           (-(↑θ * Complex.I)) * inner ℂ u (L u)).re ≤ supportFun A θ :=
        re_exp_mul_le_supportFun A θ ⟨u, hu_norm, rfl⟩
      have hre_σ : (𝒞           (-(↑θ * Complex.I)) * σ θ).re = h θ := by
        dsimp only [σ]
        rw [← mul_assoc, ← 𝒽              ]
        simp [𝓃             , 𝓐             ]
      have hinner_u : inner ℂ u ((σ θ • (1 : H n →L[ℂ] H n) - L) u) = σ θ - inner ℂ u (L u) := by
        have huu : inner ℂ u u = 1 := by rw [inner_self_eq_norm_sq_to_K, hu_norm]; simp
        change inner ℂ u (σ θ • u - L u) = σ θ - inner ℂ u (L u)
        rw [inner_sub_right, inner_smul_right, huu, mul_one]
      have hre_u : ε ≤ (𝒞           (-(↑θ * Complex.I)) * inner ℂ u ((σ θ • (1 : H n →L[ℂ] H n) - L) u)).re := by
        rw [hinner_u, mul_sub, 𝓋             , hre_σ]
        linarith [hsupp θ]
      have hscale : inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y) =
          ((‖y‖ ^ 2 : ℝ) : ℂ) * inner ℂ u ((σ θ • (1 : H n →L[ℂ] H n) - L) u) := by
        have hyu : y = (‖y‖ : ℂ) • u := by
          simp [u, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hny.ne')]
        conv_lhs => rw [hyu]
        simp only [map_smul, inner_smul_left, inner_smul_right, 𝒵                  ]
        push_cast; ring
      rw [hscale, mul_left_comm]
      have hrm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
      rw [hrm]
      nlinarith [sq_nonneg ‖y‖]
  have hOp_unit : ∀ θ : ℝ, IsUnit (σ θ • (1 : H n →L[ℂ] H n) - L) ∧ ‖R₀ θ‖ ≤ ε⁻¹ := by
    intro θ
    refine clm_isUnit_of_lower_bound hε (fun y => ?_)
    by_cases hy : y = 0
    · simp [hy]
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have h1 := hOp_re θ y
      have h2 : (𝒞           (-(↑θ * Complex.I)) * inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y)).re ≤
          ‖y‖ * ‖(σ θ • (1 : H n →L[ℂ] H n) - L) y‖ := by
        calc (𝒞           (-(↑θ * Complex.I)) * inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y)).re
            ≤ ‖𝒞           (-(↑θ * Complex.I)) * inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y)‖ :=
              𝓏                  _
          _ = ‖inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y)‖ := by
              rw [norm_mul]
              have : ‖𝒞           (-(↑θ * Complex.I))‖ = 1 := by
                simpa [neg_mul] using 𝒲                             (-θ)
              rw [this, one_mul]
          _ ≤ ‖y‖ * ‖(σ θ • (1 : H n →L[ℂ] H n) - L) y‖ := norm_inner_le_norm _ _
      nlinarith
  have hR₀_c : Continuous R₀ := by
    have h1 := clm_ringInverse_continuousOn' (S := 𝓙       ) (C := ε⁻¹) (inv_nonneg.mpr hε.le)
      ((hσ_c.smul continuous_const).sub continuous_const).continuousOn
      (fun θ _ => hOp_unit θ)
    exact continuousOn_univ.mp h1
  have hK_c : Continuous K :=
    (𝒦.comp                         (continuous_const.mul (hh_c.add hh''_c))).smul
      ((𝒸.comp                      (𝒦.mul                         continuous_const)).smul hR₀_c)
  have hKstar_c : Continuous (fun θ => star (K θ)) := (starCLM n).continuous.comp hK_c
  have hP_c : Continuous P :=
    (continuous_const (y := ((1 / 2 : ℝ) : ℂ))).smul (hK_c.add hKstar_c)
  have hP_self : ∀ θ : ℝ, star (P θ) = P θ := by
    intro θ
    dsimp only [P]
    have hhalf : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
    have hsum : star (K θ + star (K θ)) = K θ + star (K θ) := by
      rw [ContinuousLinearMap.star_eq_adjoint, map_add, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, star_star, add_comm]
    rw [star_smul, hhalf, hsum]
  have hP_psd : ∀ θ : ℝ, ∀ v : H n, 0 ≤ (inner ℂ v (P θ v)).re := by
    intro θ v
    have hre_eq : (inner ℂ v (P θ v)).re = (inner ℂ v (K θ v)).re := by
      have h1 : inner ℂ v (P θ v) =
          ((1 / 2 : ℝ) : ℂ) * (inner ℂ v (K θ v) + inner ℂ v (star (K θ) v)) := by
        change inner ℂ v (((1 / 2 : ℝ) : ℂ) • (K θ v + star (K θ) v)) = _
        rw [inner_smul_right, inner_add_right]
      have h2 : (inner ℂ v (star (K θ) v)).re = (inner ℂ v (K θ v)).re := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
          ← inner_conj_symm, 𝓔              ]
      rw [h1]
      simp [h2]
      ring
    rw [hre_eq]
    let y : H n := R₀ θ v
    have hv_eq : (σ θ • (1 : H n →L[ℂ] H n) - L) y = v := by
      change ((σ θ • (1 : H n →L[ℂ] H n) - L) * R₀ θ) v = v
      rw [clm_mul_ringInverse (hOp_unit θ).1]
      rfl
    have hK_re : (inner ℂ v (K θ v)).re =
        ((2 * Real.pi)⁻¹ * (h θ + h'' θ)) *
          (𝒞           (-(↑θ * Complex.I)) * inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y)).re := by
      have h1 : inner ℂ v (K θ v) =
          (((2 * Real.pi)⁻¹ * (h θ + h'' θ) : ℝ) : ℂ) *
            (𝒞           (↑θ * Complex.I) * inner ℂ ((σ θ • (1 : H n →L[ℂ] H n) - L) y) y) := by
        change inner ℂ v ((((2 * Real.pi)⁻¹ * (h θ + h'' θ) : ℝ) : ℂ) •
          (𝒞           (↑θ * Complex.I) • y)) = _
        rw [inner_smul_right, inner_smul_right]
        conv_lhs => rw [← hv_eq]
      have hconj : (𝒞           (↑θ * Complex.I) * inner ℂ ((σ θ • (1 : H n →L[ℂ] H n) - L) y) y).re =
          (𝒞           (-(↑θ * Complex.I)) * inner ℂ y ((σ θ • (1 : H n →L[ℂ] H n) - L) y)).re := by
        rw [← 𝓔              ]
        congr 1
        rw [map_mul, ← 𝓧               , inner_conj_symm]
        congr 1
        simp [mul_neg]
      rw [h1]
      have hrm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re := fun r z => by simp
      rw [hrm, hconj]
    rw [hK_re]
    have hfac : 0 ≤ (2 * Real.pi)⁻¹ * (h θ + h'' θ) :=
      mul_nonneg (inv_nonneg.mpr (by positivity)) (hcurv θ)
    exact mul_nonneg hfac (le_trans (by positivity) (hOp_re θ y))
  -- Cauchy formula for every polynomial g
  have hcauchy : ∀ g : Polynomial ℂ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g.eval (σ θ) • K θ = 𝒴                L g :=
    fun g => cauchy_smooth_curve_poly A hε hh_c hh'_c hh''_c hh_p hh'_p hd1 hd2 hsupp g
  have hP_unital : ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ = 1 := by
    have hK1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), K θ = 1 := by
      have h := hcauchy 1
      simpa using h
    have hKs1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), star (K θ) = 1 := by
      rw [← star_intervalIntegral (hK_c.intervalIntegrable _ _), hK1, star_one]
    have hPeq : ∫ θ in (0 : ℝ)..(2 * Real.pi), P θ =
        ((1 / 2 : ℝ) : ℂ) • ((∫ θ in (0 : ℝ)..(2 * Real.pi), K θ) +
          (∫ θ in (0 : ℝ)..(2 * Real.pi), star (K θ))) := by
      dsimp only [P]
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_add (hK_c.intervalIntegrable _ _) (hKstar_c.intervalIntegrable _ _)]
    rw [hPeq, hK1, hKs1, ← two_smul ℂ (1 : H n →L[ℂ] H n), smul_smul]
    norm_num
  -- Define Φ_k and E_k
  let Φ : ℕ → (H n →L[ℂ] H n) := fun k =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (q.eval (σ θ) ^ k) • P θ
  let E : ℕ → (H n →L[ℂ] H n) := fun k =>
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (q.eval (σ θ)) ^ k) • K θ
  have hqσ_c : Continuous (fun θ => q.eval (σ θ)) := q.continuous.comp hσ_c
  have hqσ_star_c : Continuous (fun θ => star (q.eval (σ θ))) :=
    (𝓫.continuous              ).comp hqσ_c
  have hΦ_star : ∀ k : ℕ, star (Φ k) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (q.eval (σ θ)) ^ k) • P θ := by
    intro k
    have hint : IntervalIntegrable (fun θ => (q.eval (σ θ) ^ k) • P θ)
        𝒢                    0 (2 * Real.pi) :=
      ((hqσ_c.pow k).smul hP_c).intervalIntegrable _ _
    dsimp only [Φ]
    rw [star_intervalIntegral hint]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    rw [star_smul, star_pow, hP_self θ]
  have hE_eq : ∀ k : ℕ, E k = ((2 : ℝ) : ℂ) • star (Φ k) - (star T) ^ k := by
    intro k
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (q.eval (σ θ) ^ k) • K θ = T ^ k := by
      have h := hcauchy (q ^ k)
      simpa [T, 𝔃                  , map_pow] using h
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (star (q.eval (σ θ)) ^ k) • star (K θ) = (star T) ^ k := by
      have hint : IntervalIntegrable (fun θ => (q.eval (σ θ) ^ k) • K θ)
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_c.pow k).smul hK_c).intervalIntegrable _ _
      have hst := star_intervalIntegral hint
      rw [h1, star_pow] at hst
      rw [hst]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      rw [← star_pow, ← star_smul]
    have h3 : ((2 : ℝ) : ℂ) • star (Φ k) = E k + (star T) ^ k := by
      rw [hΦ_star k, ← intervalIntegral.integral_smul]
      have hintE : IntervalIntegrable (fun θ => (star (q.eval (σ θ)) ^ k) • K θ)
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_star_c.pow k).smul hK_c).intervalIntegrable _ _
      have hintEs : IntervalIntegrable (fun θ => (star (q.eval (σ θ)) ^ k) • star (K θ))
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_star_c.pow k).smul hKstar_c).intervalIntegrable _ _
      rw [← h2]
      dsimp only [E]
      rw [← intervalIntegral.integral_add hintE hintEs]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      dsimp only [P]
      rw [smul_smul, smul_smul]
      have hscal : ((2 : ℝ) : ℂ) * star (q.eval (σ θ)) ^ k * ((1 / 2 : ℝ) : ℂ) =
          star (q.eval (σ θ)) ^ k := by push_cast; ring
      rw [hscal, smul_add]
    exact eq_sub_of_add_eq h3.symm
  have hE_comm : ∀ k : ℕ, E k * T = T * E k := by
    intro k
    have hint : IntervalIntegrable (fun θ => (star (q.eval (σ θ)) ^ k) • K θ)
        𝒢                    0 (2 * Real.pi) :=
      ((hqσ_star_c.pow k).smul hK_c).intervalIntegrable _ _
    dsimp only [E]
    rw [mul_right_intervalIntegral T hint, mul_left_intervalIntegral T hint]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    dsimp only [K, R₀, T]
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, mul_smul_comm,
      ringInverse_commute_aeval L (σ θ) (hOp_unit θ).1 q]
  -- Uniform bound on ‖E k‖
  have hE_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖E k‖ ≤ C := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      (hK_c.norm.continuousOn (s := Set.Icc (0 : ℝ) (2 * Real.pi)))
    let M : ℝ := max B 0
    have hM_nn : 0 ≤ M := le_max_right B 0
    refine ⟨M * (2 * Real.pi), by positivity, fun k => ?_⟩
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (C := M) (f := fun θ => (star (q.eval (σ θ)) ^ k) • K θ) (fun θ hθ => ?_)
    · have h2pi : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [h2pi] at hle
      exact hle
    · have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        rw [Set.uIoc_of_le (by positivity)] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      rw [norm_smul, norm_pow, norm_star]
      have hq1 : ‖q.eval (σ θ)‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) (hq θ)
      have hK1 : ‖K θ‖ ≤ M := le_trans (hB ⟨θ, hθ', rfl⟩) (le_max_left B 0)
      calc ‖q.eval (σ θ)‖ ^ k * ‖K θ‖ ≤ 1 * M :=
            mul_le_mul hq1 hK1 (norm_nonneg _) zero_le_one
        _ = M := one_mul M
  rcases hE_bdd with ⟨C, hC_nn, hE_le⟩
  -- Contraction bound ‖Φ k‖ <= 1
  have hΦ_norm : ∀ k : ℕ, ‖Φ k‖ ≤ 1 := by
    intro k
    have hinner_le : ∀ u v : H n, ‖u‖ = 1 → ‖v‖ = 1 → ‖inner ℂ u (Φ k v)‖ ≤ 1 := by
      intro u v hu hv
      have hint1 : IntervalIntegrable (fun θ => (q.eval (σ θ) ^ k) • P θ)
          𝒢                    0 (2 * Real.pi) :=
        ((hqσ_c.pow k).smul hP_c).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun θ => ((q.eval (σ θ) ^ k) • P θ) v)
          𝒢                    0 (2 * Real.pi) :=
        ((ContinuousLinearMap.apply ℂ (H n) v).continuous.comp ((hqσ_c.pow k).smul hP_c)).intervalIntegrable _ _
      have hpull : inner ℂ u (Φ k v) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), q.eval (σ θ) ^ k * inner ℂ u (P θ v) := by
        dsimp only [Φ]
        rw [apply_intervalIntegral v hint1, inner_intervalIntegral_right u hint2]
        refine intervalIntegral.integral_congr (fun θ _ => ?_)
        change inner ℂ u (q.eval (σ θ) ^ k • P θ v) = _
        rw [inner_smul_right]
      rw [hpull]
      have hnorm_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), q.eval (σ θ) ^ k * inner ℂ u (P θ v)‖ ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖q.eval (σ θ) ^ k * inner ℂ u (P θ v)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by positivity)
      have havg_c : Continuous (fun θ => ((inner ℂ u (P θ u)).re + (inner ℂ v (P θ v)).re) / 2) :=
        ((𝒱.comp                     (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) u).continuous.comp hP_c))).add
          (𝒱.comp                     (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) v).continuous.comp hP_c)))).div_const 2
      have hpt_c : Continuous (fun θ => ‖q.eval (σ θ) ^ k * inner ℂ u (P θ v)‖) :=
        ((hqσ_c.pow k).mul (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) v).continuous.comp hP_c))).norm
      have hmono : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖q.eval (σ θ) ^ k * inner ℂ u (P θ v)‖ ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ((inner ℂ u (P θ u)).re + (inner ℂ v (P θ v)).re) / 2 := by
        refine intervalIntegral.integral_mono_on (by positivity)
          (hpt_c.intervalIntegrable (μ := 𝒢                   ) _ _)
          (havg_c.intervalIntegrable (μ := 𝒢                   ) _ _) (fun θ _ => ?_)
        rw [norm_mul, norm_pow]
        calc ‖q.eval (σ θ)‖ ^ k * ‖inner ℂ u (P θ v)‖
            ≤ 1 * ‖inner ℂ u (P θ v)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hq θ)) (norm_nonneg _)
          _ = ‖inner ℂ u (P θ v)‖ := one_mul _
          _ ≤ ((inner ℂ u (P θ u)).re + (inner ℂ v (P θ v)).re) / 2 :=
              norm_inner_psd_le_avg (hP_self θ) (hP_psd θ) u v
      have hP_eval : ∀ w : H n, ∫ θ in (0 : ℝ)..(2 * Real.pi), (inner ℂ w (P θ w)).re = ‖w‖ ^ 2 := by
        intro w
        have hintP : IntervalIntegrable P 𝒢                    0 (2 * Real.pi) :=
          hP_c.intervalIntegrable _ _
        have hintPw : IntervalIntegrable (fun θ => P θ w) 𝒢                    0 (2 * Real.pi) :=
          ((ContinuousLinearMap.apply ℂ (H n) w).continuous.comp hP_c).intervalIntegrable _ _
        have hintPin : IntervalIntegrable (fun θ => inner ℂ w (P θ w)) 𝒢                    0 (2 * Real.pi) :=
          (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) w).continuous.comp hP_c)).intervalIntegrable _ _
        rw [← re_intervalIntegral hintPin, ← inner_intervalIntegral_right w hintPw,
          ← apply_intervalIntegral w hintP, hP_unital]
        change (inner ℂ w w).re = ‖w‖ ^ 2
        rw [inner_self_eq_norm_sq_to_K]
        change ((‖w‖ : ℂ) ^ 2).re = ‖w‖ ^ 2
        rw [← 𝓴                 , 𝒶                ]
      have havg_val : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((inner ℂ u (P θ u)).re + (inner ℂ v (P θ v)).re) / 2 = 1 := by
        have hintU : IntervalIntegrable (fun θ => (inner ℂ u (P θ u)).re) 𝒢                    0 (2 * Real.pi) :=
          (𝒱.comp                     (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) u).continuous.comp hP_c))).intervalIntegrable _ _
        have hintV : IntervalIntegrable (fun θ => (inner ℂ v (P θ v)).re) 𝒢                    0 (2 * Real.pi) :=
          (𝒱.comp                     (continuous_const.inner ((ContinuousLinearMap.apply ℂ (H n) v).continuous.comp hP_c))).intervalIntegrable _ _
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add hintU hintV,
          hP_eval u, hP_eval v, hu, hv]
        norm_num
      linarith
    refine ContinuousLinearMap.opNorm_le_bound (Φ k) zero_le_one (fun v => ?_)
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v₁ : H n := ((‖v‖ : ℂ)⁻¹) • v
      have hv₁ : ‖v₁‖ = 1 := by simp [v₁, norm_smul, 𝒰                , inv_mul_cancel₀ hnv.ne']
      have hΦv₁ : ‖Φ k v₁‖ ≤ 1 := by
        by_cases h0 : Φ k v₁ = 0
        · simp [h0]
        · have hpos : 0 < ‖Φ k v₁‖ := norm_pos_iff.mpr h0
          let u : H n := ((‖Φ k v₁‖ : ℂ)⁻¹) • (Φ k v₁)
          have hu : ‖u‖ = 1 := by simp [u, norm_smul, 𝒰                , inv_mul_cancel₀ hpos.ne']
          have h1 := hinner_le u v₁ hu hv₁
          have h2 : inner ℂ u (Φ k v₁) = (‖Φ k v₁‖ : ℂ) := by
            simp only [u, inner_smul_left, map_inv₀, 𝒵                  , inner_self_eq_norm_sq_to_K]
            change ((‖Φ k v₁‖ : ℂ)⁻¹) * ((‖Φ k v₁‖ : ℂ) ^ 2) = (‖Φ k v₁‖ : ℂ)
            have hne : (‖Φ k v₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
            rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          rw [h2, 𝒰                , 𝒿                   hpos.le] at h1
          exact h1
      have hscale : ‖Φ k v₁‖ = ‖v‖⁻¹ * ‖Φ k v‖ := by
        simp [v₁, map_smul, norm_smul, 𝒰                ]
      rw [hscale] at hΦv₁
      calc ‖Φ k v‖ = ‖v‖ * (‖v‖⁻¹ * ‖Φ k v‖) := by field_simp [hnv.ne']
        _ ≤ ‖v‖ * 1 := mul_le_mul_of_nonneg_left hΦv₁ hnv.le
        _ = 1 * ‖v‖ := by ring
  exact integral_lemma1 hn T P (fun θ => q.eval (σ θ)) Φ E C hC_nn
    hP_c hqσ_c hP_self hP_psd hP_unital hq hΦ_star hE_eq hE_comm hE_le hΦ_norm

/-- Crouzeix's conjecture for all matrix dimensions `n > 0` and all complex polynomials `p`. -/
private theorem crouzeix_general {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (p : Polynomial ℂ) :
    ‖𝒴                A p‖ ≤ 2 * sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A) := by
  set M : ℝ := sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A)
  have hM_nn : 0 ≤ M := by
    rcases numericalRange_nonempty hn A with ⟨z, hz⟩
    have hbdd : BddAbove ((fun w : ℂ => ‖p.eval w‖) '' numericalRange A) :=
      (numericalRange_isCompact A).bddAbove_image p.continuous.norm.continuousOn
    exact le_trans (norm_nonneg (p.eval z)) (le_csSup hbdd ⟨z, hz, rfl⟩)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hMδ_pos : 0 < M + δ := by linarith
  rcases exists_nhd_poly_le A p hδ with ⟨η, hη, hnhd⟩
  rcases exists_smooth_support hn A hη with
    ⟨h, h', h'', hh_c, hh'_c, hh''_c, hh_p, hh'_p, _, hd1, hd2, hlow, hhigh, hcurv⟩
  let q : Polynomial ℂ := 𝔏            (((M + δ)⁻¹ : ℝ) : ℂ) * p
  have hq_bound : ∀ θ : ℝ,
      ‖q.eval (𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ)))‖ ≤ 1 := by
    intro θ
    set z : ℂ := 𝒞           (↑θ * Complex.I) * (↑(h θ) + Complex.I * ↑(h' θ))
    have hre : ∀ φ : ℝ, (𝒞           (-(↑φ * Complex.I)) * z).re ≤ supportFun A φ + η := by
      intro φ
      exact le_trans
        (re_exp_mul_curve_le hh_p hh''_c hd1 hd2 (fun t => le_trans (by positivity) (hcurv t)) θ φ)
        (hhigh φ)
    have hdist := exists_mem_numericalRange_dist_le hn A hη.le hre
    have hpz : ‖p.eval z‖ ≤ M + δ := hnhd z hdist
    simp only [q, 𝔄                  , 𝔅                , norm_mul, 𝒰                ,
      𝒿                   (inv_nonneg.mpr hMδ_pos.le)]
    calc (M + δ)⁻¹ * ‖p.eval z‖ ≤ (M + δ)⁻¹ * (M + δ) :=
          mul_le_mul_of_nonneg_left hpz (inv_nonneg.mpr hMδ_pos.le)
      _ = 1 := inv_mul_cancel₀ hMδ_pos.ne'
  have hunit := crouzeix_unit_bound hn A (ε := η / 4) (by positivity)
    hh_c hh'_c hh''_c hh_p hh'_p hd1 hd2 hlow (fun t => le_trans (by positivity) (hcurv t))
    q hq_bound
  have haeval_q : 𝒴                (𝒪                     (n := Fin n) (𝕜 := ℂ) A) q =
      (((M + δ)⁻¹ : ℝ) : ℂ) • 𝒴                (𝒪                     (n := Fin n) (𝕜 := ℂ) A) p := by
    simp [q, 𝔊                   , 𝔎                 , 𝓓                             ]
  rw [haeval_q, norm_smul, 𝒰                , 𝒿                   (inv_nonneg.mpr hMδ_pos.le)] at hunit
  have hnorm_eq : ‖𝒴                (𝒪                     (n := Fin n) (𝕜 := ℂ) A) p‖ =
      ‖𝒴                A p‖ := by
    have hmap : 𝒪                     (n := Fin n) (𝕜 := ℂ) (𝒴                A p) =
        𝒴                (𝒪                     (n := Fin n) (𝕜 := ℂ) A) p :=
      (𝔍                            
        (𝒪                     (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toAlgHom A p).symm
    rw [← hmap, 𝓨                              ]
  rw [hnorm_eq] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit hMδ_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hMδ_pos.ne', one_mul] at hmul
  dsimp only [δ] at hmul
  linarith

end OMA.P_wpc_crouzeix_conjecture_R1_H2

theorem OMA.solution : OMA.R_wpc_crouzeix_conjecture_R1.H2 := by
  intro n hn A p _ _
  exact OMA.P_wpc_crouzeix_conjecture_R1_H2.crouzeix_general (by omega) A p
