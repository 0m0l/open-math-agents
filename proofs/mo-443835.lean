import OMAStatements.S_mo_443835
import Mathlib

/-!
Solution to MathOverflow 443835 (Weak maximum principle for the |x|²-weighted Laplacian):
Introduce the singular barrier `barrier x = (weight x)^(-1/4)` (`|x|^(-1/2)`). For every
`n ≥ 1` and `x ≠ 0`, `∑_i ∂_i (|x|² ∂_i (|x|^(-1/2))) = -((2n - 1)/4) |x|^(-1/2) < 0`.
Perturbing `w_δ = u - δ * barrier` (`δ > 0`) repels interior maxima away from `x = 0` and
`frontier Ω`, and a 1D weighted-flux mean-value test along coordinate lines yields a
contradiction if `u > 0` on `Ω \ {0}`. Continuity extends `u ≤ 0` to `x = 0 ∈ Ω`.
-/

section Proof

open OMA.S_mo_443835 Set Filter Topology

private lemma weight_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ weight x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma weight_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
  have hle := weight_nonneg x
  refine lt_of_le_of_ne hle (fun h0 => hx ?_)
  funext i
  have hsq : x i ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp h0.symm i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

private lemma continuous_weight (n : ℕ) : Continuous (weight (n := n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

private lemma hasDerivAt_coordLine_weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (coordLine weight x i) (2 * t) t := by
  have heq : coordLine weight x i =
      fun s => s ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
    funext s
    unfold coordLine weight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  simpa using ((hasDerivAt_pow 2 t).add_const (∑ j ∈ Finset.univ.erase i, x j ^ 2))

private noncomputable def barrier {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (weight x) ^ (-(1 / 4 : ℝ))

private lemma hasDerivAt_coordLine_barrier {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i : Fin n) :
    HasDerivAt (coordLine barrier x i) (-(1 / 2 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i) (x i) := by
  have hw_pos : 0 < weight x := weight_pos_of_ne_zero hx
  have hw_eq : coordLine weight x i (x i) = weight x := by simp [coordLine]
  have hd := (hasDerivAt_coordLine_weight x i (x i)).rpow_const (p := -(1 / 4 : ℝ))
    (Or.inl (hw_eq.symm ▸ hw_pos.ne'))
  have hfun : (fun t => (coordLine weight x i t) ^ (-(1 / 4 : ℝ))) = coordLine barrier x i := rfl
  have hval : 2 * x i * -(1 / 4 : ℝ) * coordLine weight x i (x i) ^ (-(1 / 4 : ℝ) - 1) =
      -(1 / 2 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i := by
    rw [hw_eq, show (-(1 / 4 : ℝ)) - 1 = -(5 / 4 : ℝ) by norm_num]
    ring
  rwa [hfun, hval] at hd

private lemma rpow_mul_neg54 {w : ℝ} (hw : 0 < w) :
    w * w ^ (-(5 / 4 : ℝ)) = w ^ (-(1 / 4 : ℝ)) := by
  have h := Real.rpow_add hw 1 (-(5 / 4 : ℝ))
  rw [Real.rpow_one] at h
  rw [← h]
  norm_num

private lemma flux_barrier_eq {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) (i : Fin n) :
    flux barrier i y = -(1 / 2 : ℝ) * (weight y) ^ (-(1 / 4 : ℝ)) * y i := by
  have hw_pos : 0 < weight y := weight_pos_of_ne_zero hy
  unfold flux
  rw [(hasDerivAt_coordLine_barrier hy i).deriv]
  calc
    weight y * (-(1 / 2 : ℝ) * weight y ^ (-(5 / 4 : ℝ)) * y i) =
        -(1 / 2 : ℝ) * (weight y * weight y ^ (-(5 / 4 : ℝ))) * y i := by ring
    _ = -(1 / 2 : ℝ) * weight y ^ (-(1 / 4 : ℝ)) * y i := by rw [rpow_mul_neg54 hw_pos]

private lemma continuous_coordUpdate {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    Continuous (fun t : ℝ => Function.update x i t) :=
  continuous_pi fun j => by
    by_cases hj : j = i
    · subst hj
      have h : (fun t : ℝ => Function.update x j t j) = fun t => t := by
        funext t; simp
      rw [h]; exact continuous_id
    · have h : (fun t : ℝ => Function.update x i t j) = fun _ => x j := by
        funext t; exact Function.update_of_ne hj _ _
      rw [h]; exact continuous_const

private lemma hasDerivAt_coordLine_flux_barrier {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i : Fin n) :
    HasDerivAt (coordLine (flux barrier i) x i)
      (-(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ)) +
        (1 / 4 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i ^ 2) (x i) := by
  have hw_pos : 0 < weight x := weight_pos_of_ne_zero hx
  have hev_ne : ∀ᶠ t in 𝓝 (x i), Function.update x i t ≠ 0 := by
    have hopen : IsOpen ({0}ᶜ : Set (Fin n → ℝ)) := isOpen_compl_singleton
    have hmem : Function.update x i (x i) ∈ ({0}ᶜ : Set (Fin n → ℝ)) := by simpa using hx
    exact (continuous_coordUpdate x i).continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  let g : ℝ → ℝ := fun t => (-(1 / 2 : ℝ) * (coordLine weight x i t) ^ (-(1 / 4 : ℝ))) * t
  have heq : coordLine (flux barrier i) x i =ᶠ[𝓝 (x i)] g := by
    filter_upwards [hev_ne] with t ht
    unfold coordLine
    rw [flux_barrier_eq ht i]
    simp [g, coordLine]
  have hw_eq : coordLine weight x i (x i) = weight x := by simp [coordLine]
  have hd_pow := (hasDerivAt_coordLine_weight x i (x i)).rpow_const (p := -(1 / 4 : ℝ))
    (Or.inl (hw_eq.symm ▸ hw_pos.ne'))
  have hd_id : HasDerivAt (fun t : ℝ => t) 1 (x i) := hasDerivAt_id (x i)
  have hd_g := (hd_pow.const_mul (-(1 / 2 : ℝ))).mul hd_id
  have hval : (-(1 / 2 : ℝ) * (2 * x i * -(1 / 4 : ℝ) *
        coordLine weight x i (x i) ^ (-(1 / 4 : ℝ) - 1))) * x i +
      (-(1 / 2 : ℝ) * coordLine weight x i (x i) ^ (-(1 / 4 : ℝ))) * 1 =
      -(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ)) +
        (1 / 4 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i ^ 2 := by
    rw [hw_eq, show (-(1 / 4 : ℝ)) - 1 = -(5 / 4 : ℝ) by norm_num]
    ring
  change HasDerivAt g _ (x i) at hd_g
  rw [hval] at hd_g
  exact hd_g.congr_of_eventuallyEq heq

private lemma sum_deriv_flux_barrier {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < -∑ i : Fin n, deriv (coordLine (flux barrier i) x i) (x i) := by
  have hw_pos : 0 < weight x := weight_pos_of_ne_zero hx
  have hsum : (∑ i : Fin n, deriv (coordLine (flux barrier i) x i) (x i)) =
      -((2 * (n : ℝ) - 1) / 4) * (weight x) ^ (-(1 / 4 : ℝ)) := by
    have hd : ∀ i : Fin n, deriv (coordLine (flux barrier i) x i) (x i) =
        -(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ)) +
          (1 / 4 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i ^ 2 :=
      fun i => (hasDerivAt_coordLine_flux_barrier hx i).deriv
    simp_rw [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    change (n : ℝ) * (-(1 / 2 : ℝ) * weight x ^ (-(1 / 4 : ℝ))) +
        (1 / 4 : ℝ) * weight x ^ (-(5 / 4 : ℝ)) * weight x = _
    calc
      (n : ℝ) * (-(1 / 2 : ℝ) * weight x ^ (-(1 / 4 : ℝ))) +
          (1 / 4 : ℝ) * weight x ^ (-(5 / 4 : ℝ)) * weight x =
          (n : ℝ) * (-(1 / 2 : ℝ) * weight x ^ (-(1 / 4 : ℝ))) +
            (1 / 4 : ℝ) * (weight x * weight x ^ (-(5 / 4 : ℝ))) := by ring
      _ = (n : ℝ) * (-(1 / 2 : ℝ) * weight x ^ (-(1 / 4 : ℝ))) +
            (1 / 4 : ℝ) * weight x ^ (-(1 / 4 : ℝ)) := by rw [rpow_mul_neg54 hw_pos]
      _ = -((2 * (n : ℝ) - 1) / 4) * weight x ^ (-(1 / 4 : ℝ)) := by ring
  rw [hsum]
  have hn : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
  have hrp : 0 < (weight x) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hw_pos _
  nlinarith

private lemma deriv_weighted_flux_nonpos {g W F : ℝ → ℝ} {t₀ : ℝ}
    (hmax : IsLocalMax g t₀)
    (hW_pos : ∀ᶠ t in 𝓝 t₀, 0 < W t)
    (hg_diff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ g t)
    (hF_eq : ∀ᶠ t in 𝓝 t₀, F t = W t * deriv g t)
    (hF_diff : DifferentiableAt ℝ F t₀) :
    deriv F t₀ ≤ 0 := by
  by_contra hlt
  have hpos : 0 < deriv F t₀ := lt_of_not_ge hlt
  have hg0 : deriv g t₀ = 0 := hmax.deriv_eq_zero
  have hF0 : F t₀ = 0 := by
    rw [hF_eq.self_of_nhds, hg0, mul_zero]
  have htend := hF_diff.hasDerivAt.tendsto_slope_zero_right
  have hev_slope : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h⁻¹ • (F (t₀ + h) - F t₀) :=
    htend.eventually (lt_mem_nhds hpos)
  have hall_nhds : ∀ᶠ t in 𝓝 t₀, g t ≤ g t₀ ∧ 0 < W t ∧ DifferentiableAt ℝ g t ∧
      F t = W t * deriv g t := by
    filter_upwards [hmax, hW_pos, hg_diff, hF_eq] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  rw [Metric.eventually_nhds_iff] at hall_nhds
  obtain ⟨ε₁, hε₁_pos, hball⟩ := hall_nhds
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope
  obtain ⟨ε₂, hε₂_pos, hslope_ball⟩ := hev_slope
  let η := min (ε₁ / 2) (ε₂ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε₁_pos) (half_pos hε₂_pos)
  have hsub1 : ∀ t ∈ Icc t₀ (t₀ + η), dist t t₀ < ε₁ := by
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have : η ≤ ε₁ / 2 := min_le_left _ _
    linarith [ht.2]
  have hcont_Icc : ContinuousOn g (Icc t₀ (t₀ + η)) :=
    fun t ht => (hball (hsub1 t ht)).2.2.1.continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ g (Ioo t₀ (t₀ + η)) :=
    fun t ht => (hball (hsub1 t (Ioo_subset_Icc_self ht))).2.2.1.differentiableWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope g (lt_add_of_pos_right t₀ hη_pos)
    hcont_Icc hdiff_Ioo
  have hξ_b1 := hball (hsub1 ξ (Ioo_subset_Icc_self hξ_mem))
  let h := ξ - t₀
  have hh_pos : 0 < h := sub_pos.mpr hξ_mem.1
  have hh_d2 : dist h 0 < ε₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    have : η ≤ ε₂ / 2 := min_le_right _ _
    dsimp [h]
    linarith [hξ_mem.2]
  have hFξ : 0 < h⁻¹ • (F (t₀ + h) - F t₀) := hslope_ball hh_d2 hh_pos
  have ht0h : t₀ + h = ξ := by dsimp [h]; ring
  rw [ht0h, hF0, sub_zero, smul_eq_mul, hξ_b1.2.2.2] at hFξ
  have hF_pos : 0 < W ξ * deriv g ξ := pos_of_mul_pos_right hFξ (inv_pos.mpr hh_pos).le
  have hdg_pos : 0 < deriv g ξ := pos_of_mul_pos_right hF_pos hξ_b1.2.1.le
  have htop_le : g (t₀ + η) ≤ g t₀ :=
    (hball (hsub1 (t₀ + η) (right_mem_Icc.mpr (le_add_of_nonneg_right hη_pos.le)))).1
  have hslope_nonpos : (g (t₀ + η) - g t₀) / (t₀ + η - t₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htop_le) (by linarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  intro n _ Ω u hΩ_open hΩ_bdd hu_cont hu_diff hu_sub hu_bdry
  have h_away : ∀ x ∈ Ω, x ≠ 0 → u x ≤ 0 := by
    intro xstar hxstar_mem hxstar_ne
    by_contra h_not_le
    have hux_pos : 0 < u xstar := lt_of_not_ge h_not_le
    have hw_star : 0 < weight xstar := weight_pos_of_ne_zero hxstar_ne
    have hbar_star : 0 < barrier xstar := Real.rpow_pos_of_pos hw_star _
    let δ : ℝ := u xstar / (2 * barrier xstar)
    have hδ_pos : 0 < δ := div_pos hux_pos (by linarith)
    let w : (Fin n → ℝ) → ℝ := fun y => u y - δ * barrier y
    have hw_xstar : 0 < w xstar := by
      dsimp [w, δ]
      have hne : barrier xstar ≠ 0 := hbar_star.ne'
      have : u xstar - u xstar / (2 * barrier xstar) * barrier xstar = u xstar / 2 := by
        field_simp [hne]; ring
      linarith
    have hK_compact : IsCompact (closure Ω) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure
    have hK_ne : (closure Ω).Nonempty := ⟨xstar, subset_closure hxstar_mem⟩
    obtain ⟨yM, hyM_mem, hyM_max⟩ := hK_compact.exists_isMaxOn hK_ne hu_cont
    let M : ℝ := max 1 (u yM)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hu_le_M : ∀ y ∈ closure Ω, u y ≤ M := fun y hy =>
      (hyM_max hy).trans (le_max_right _ _)
    let B : ℝ := M / δ + 1
    have hB_pos : 0 < B := by positivity
    let r : ℝ := min (weight xstar / 2) (B ^ (-4 : ℝ))
    have hr_pos : 0 < r := lt_min (half_pos hw_star) (Real.rpow_pos_of_pos hB_pos _)
    have hr_le_B : r ≤ B ^ (-4 : ℝ) := min_le_right _ _
    have hsmall_neg : ∀ y ∈ closure Ω, 0 < weight y → weight y ≤ B ^ (-4 : ℝ) → w y < 0 := by
      intro y hy hwy_pos hwy_le
      have h1 : (B ^ (-4 : ℝ)) ^ (-(1 / 4 : ℝ)) ≤ (weight y) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hwy_pos hwy_le (by norm_num)
      have hB_eq : (B ^ (-4 : ℝ)) ^ (-(1 / 4 : ℝ)) = B := by
        rw [← Real.rpow_mul hB_pos.le]
        norm_num
      rw [hB_eq] at h1
      have hbar_ge : B ≤ barrier y := h1
      have huy : u y ≤ M := hu_le_M y hy
      have hδB : M < δ * B := by
        dsimp [B]
        have : δ * (M / δ + 1) = M + δ := by field_simp [hδ_pos.ne']
        linarith
      dsimp [w]
      nlinarith
    let Kr : Set (Fin n → ℝ) := closure Ω ∩ {y | r ≤ weight y}
    have hKr_compact : IsCompact Kr :=
      hK_compact.inter_right (isClosed_le continuous_const (continuous_weight n))
    have hxstar_Kr : xstar ∈ Kr := ⟨subset_closure hxstar_mem, by
      dsimp [r]; exact (min_le_left _ _).trans (by linarith)⟩
    have hw_cont_Kr : ContinuousOn w Kr := by
      refine hu_cont.mono inter_subset_left |>.sub (continuousOn_const.mul ?_)
      intro y hy
      have hwy : 0 < weight y := lt_of_lt_of_le hr_pos hy.2
      exact ((continuous_weight n).continuousAt.rpow_const (Or.inl hwy.ne')).continuousWithinAt
    obtain ⟨x₀, hx₀_Kr, hx₀_max⟩ := hKr_compact.exists_isMaxOn ⟨xstar, hxstar_Kr⟩ hw_cont_Kr
    have hwx₀_pos : 0 < w x₀ := lt_of_lt_of_le hw_xstar (hx₀_max hxstar_Kr)
    have hw_x₀_pos : 0 < weight x₀ := lt_of_lt_of_le hr_pos hx₀_Kr.2
    have hx₀_ne : x₀ ≠ 0 := fun h0 => by simp [h0, weight] at hw_x₀_pos
    have hx₀_not_fr : x₀ ∉ frontier Ω := by
      intro hfr
      have hu0 : u x₀ = 0 := hu_bdry x₀ hfr
      have hbar0 : 0 < barrier x₀ := Real.rpow_pos_of_pos hw_x₀_pos _
      have : w x₀ < 0 := by dsimp [w]; rw [hu0]; nlinarith
      linarith
    have hx₀_mem : x₀ ∈ Ω := by
      have hcl : closure Ω = interior Ω ∪ frontier Ω := closure_eq_interior_union_frontier (s := Ω)
      rcases (hcl ▸ hx₀_Kr.1) with hint | hfr
      · rwa [hΩ_open.interior_eq] at hint
      · exact False.elim (hx₀_not_fr hfr)
    have hw_x₀_gt_B : B ^ (-4 : ℝ) < weight x₀ := by
      by_contra hle
      exact absurd hwx₀_pos (not_lt.mpr (hsmall_neg x₀ hx₀_Kr.1 hw_x₀_pos (not_lt.mp hle)).le)
    have hr_lt_wx₀ : r < weight x₀ := lt_of_le_of_lt hr_le_B hw_x₀_gt_B
    have hloc_max : ∀ᶠ y in 𝓝 x₀, w y ≤ w x₀ := by
      have hopen_U : IsOpen (Ω ∩ {y | r < weight y}) :=
        hΩ_open.inter (isOpen_lt continuous_const (continuous_weight n))
      filter_upwards [hopen_U.mem_nhds ⟨hx₀_mem, hr_lt_wx₀⟩] with y hy
      exact hx₀_max ⟨subset_closure hy.1, le_of_lt (show r < weight y from hy.2)⟩
    -- Apply 1D weighted flux test along every coordinate i!
    have hcoord_nonpos : ∀ i : Fin n,
        deriv (coordLine (flux u i) x₀ i) (x₀ i) -
          δ * deriv (coordLine (flux barrier i) x₀ i) (x₀ i) ≤ 0 := by
      intro i
      let g : ℝ → ℝ := fun t => coordLine u x₀ i t - δ * coordLine barrier x₀ i t
      let Wline : ℝ → ℝ := coordLine weight x₀ i
      let F : ℝ → ℝ := fun t => coordLine (flux u i) x₀ i t - δ * coordLine (flux barrier i) x₀ i t
      have hopen_dom : IsOpen (Ω ∩ ({0}ᶜ : Set (Fin n → ℝ))) :=
        hΩ_open.inter isOpen_compl_singleton
      have hmem_dom : Function.update x₀ i (x₀ i) ∈ Ω ∩ ({0}ᶜ : Set (Fin n → ℝ)) := by
        simpa using ⟨hx₀_mem, hx₀_ne⟩
      have hev_dom : ∀ᶠ t in 𝓝 (x₀ i), Function.update x₀ i t ∈ Ω ∧ Function.update x₀ i t ≠ 0 :=
        (continuous_coordUpdate x₀ i).continuousAt.preimage_mem_nhds (hopen_dom.mem_nhds hmem_dom)
      have hmax_g : IsLocalMax g (x₀ i) := by
        have hupd0 : Function.update x₀ i (x₀ i) = x₀ := by simp
        have hev := (continuous_coordUpdate x₀ i).continuousAt.tendsto.eventually (hupd0.symm ▸ hloc_max)
        filter_upwards [hev] with t ht
        simpa [g, w, coordLine] using ht
      have hW_pos : ∀ᶠ t in 𝓝 (x₀ i), 0 < Wline t := by
        filter_upwards [hev_dom] with t ht
        exact weight_pos_of_ne_zero ht.2
      have hg_diff : ∀ᶠ t in 𝓝 (x₀ i), DifferentiableAt ℝ g t := by
        filter_upwards [hev_dom] with t ht
        have hu_t : DifferentiableAt ℝ (coordLine u x₀ i) t := by
          have h := (hu_diff (Function.update x₀ i t) ht.1 ht.2 i).1
          have heq_cl : coordLine u (Function.update x₀ i t) i = coordLine u x₀ i := by
            funext s; simp [coordLine]
          simpa [heq_cl] using h
        have hb_t : DifferentiableAt ℝ (coordLine barrier x₀ i) t := by
          have h := (hasDerivAt_coordLine_barrier ht.2 i).differentiableAt
          have heq_cl : coordLine barrier (Function.update x₀ i t) i = coordLine barrier x₀ i := by
            funext s; simp [coordLine]
          simpa [heq_cl] using h
        exact hu_t.sub (hb_t.const_mul δ)
      have hF_eq : ∀ᶠ t in 𝓝 (x₀ i), F t = Wline t * deriv g t := by
        filter_upwards [hev_dom] with t ht
        have hu_t : DifferentiableAt ℝ (coordLine u x₀ i) t := by
          have h := (hu_diff (Function.update x₀ i t) ht.1 ht.2 i).1
          have heq_cl : coordLine u (Function.update x₀ i t) i = coordLine u x₀ i := by
            funext s; simp [coordLine]
          simpa [heq_cl] using h
        have hb_t : DifferentiableAt ℝ (coordLine barrier x₀ i) t := by
          have h := (hasDerivAt_coordLine_barrier ht.2 i).differentiableAt
          have heq_cl : coordLine barrier (Function.update x₀ i t) i = coordLine barrier x₀ i := by
            funext s; simp [coordLine]
          simpa [heq_cl] using h
        have hd_g : deriv g t = deriv (coordLine u x₀ i) t - δ * deriv (coordLine barrier x₀ i) t :=
          (hu_t.hasDerivAt.sub (hb_t.hasDerivAt.const_mul δ)).deriv
        have hfu : coordLine (flux u i) x₀ i t = Wline t * deriv (coordLine u x₀ i) t := by
          have heq_cl : coordLine u (Function.update x₀ i t) i = coordLine u x₀ i := by
            funext s; simp [coordLine]
          change flux u i (Function.update x₀ i t) = weight (Function.update x₀ i t) * _
          unfold flux
          rw [heq_cl]
          simp
        have hfb : coordLine (flux barrier i) x₀ i t = Wline t * deriv (coordLine barrier x₀ i) t := by
          have heq_cl : coordLine barrier (Function.update x₀ i t) i = coordLine barrier x₀ i := by
            funext s; simp [coordLine]
          change flux barrier i (Function.update x₀ i t) = weight (Function.update x₀ i t) * _
          unfold flux
          rw [heq_cl]
          simp
        dsimp [F]
        rw [hfu, hfb, hd_g]
        ring
      have hdu_f := (hu_diff x₀ hx₀_mem hx₀_ne i).2
      have hdb_f := (hasDerivAt_coordLine_flux_barrier hx₀_ne i).differentiableAt
      have hF_diff : DifferentiableAt ℝ F (x₀ i) := hdu_f.sub (hdb_f.const_mul δ)
      have hle := deriv_weighted_flux_nonpos hmax_g hW_pos hg_diff hF_eq hF_diff
      have hdF : deriv F (x₀ i) = deriv (coordLine (flux u i) x₀ i) (x₀ i) -
          δ * deriv (coordLine (flux barrier i) x₀ i) (x₀ i) :=
        (hdu_f.hasDerivAt.sub (hdb_f.hasDerivAt.const_mul δ)).deriv
      linarith
    have hsum_le : ∑ i : Fin n, (deriv (coordLine (flux u i) x₀ i) (x₀ i) -
        δ * deriv (coordLine (flux barrier i) x₀ i) (x₀ i)) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hcoord_nonpos i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
    have hsub_u : 0 ≤ ∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i) := by
      have h := mul_nonpos_of_nonpos_of_nonneg (hu_sub x₀ hx₀_mem hx₀_ne) hw_x₀_pos.le
      rw [div_mul_cancel₀ _ hw_x₀_pos.ne'] at h
      linarith
    have hbar_strict : 0 < -∑ i : Fin n, deriv (coordLine (flux barrier i) x₀ i) (x₀ i) :=
      sum_deriv_flux_barrier hx₀_ne
    nlinarith
  intro x hx
  by_cases hx_ne : x ≠ 0
  · exact h_away x hx hx_ne
  · push Not at hx_ne
    subst hx_ne
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have hcont0 : ContinuousAt u 0 :=
      hu_cont.continuousAt (hΩ_open.mem_nhds hx |> fun h => Filter.mem_of_superset h subset_closure)
    have hseq_tend : Tendsto (fun k : ℕ => Function.update (0 : Fin n → ℝ) i₀ (((k : ℝ) + 1)⁻¹))
        atTop (𝓝 0) := by
      have ht : Tendsto (fun k : ℕ => (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hc : ContinuousAt (fun t : ℝ => Function.update (0 : Fin n → ℝ) i₀ t) 0 :=
        (continuous_coordUpdate (0 : Fin n → ℝ) i₀).continuousAt
      have h00 : Function.update (0 : Fin n → ℝ) i₀ 0 = 0 := by simp
      have htend_upd : Tendsto (fun t : ℝ => Function.update (0 : Fin n → ℝ) i₀ t) (𝓝 0) (𝓝 0) := by
        simpa [h00] using hc.tendsto
      exact htend_upd.comp ht
    have hev_mem : ∀ᶠ k : ℕ in atTop,
        Function.update (0 : Fin n → ℝ) i₀ (((k : ℝ) + 1)⁻¹) ∈ Ω :=
      hseq_tend.eventually (hΩ_open.mem_nhds hx)
    have hev_le : ∀ᶠ k : ℕ in atTop,
        u (Function.update (0 : Fin n → ℝ) i₀ (((k : ℝ) + 1)⁻¹)) ≤ 0 := by
      filter_upwards [hev_mem] with k hk
      refine h_away _ hk (fun h0 => ?_)
      have hval : Function.update (0 : Fin n → ℝ) i₀ (((k : ℝ) + 1)⁻¹) i₀ = 0 :=
        congrFun h0 i₀
      simp at hval
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact le_of_tendsto (hcont0.tendsto.comp hseq_tend) hev_le

end Proof
