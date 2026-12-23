import OMAStatements.S_mo_327007
import Mathlib

namespace OMA.Disproof_mo_327007

open MeasureTheory Filter Topology

abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
noncomputable def e1 : E1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, Fin.sum_univ_one, sq_abs, Real.sqrt_sq_eq_abs]
    rfl

lemma e1_measurePreserving : MeasurePreserving e1 volume volume := by
  have h1 : MeasurePreserving (WithLp.ofLp : E1 → (Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  exact h2.comp h1

lemma e1_preimage_Ioo : e1 ⁻¹' Set.Ioo (-1 : ℝ) 1 = Metric.ball (0 : E1) 1 := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ioo, Metric.mem_ball, dist_zero_right]
  rw [← e1.norm_map x, Real.norm_eq_abs, abs_lt]

lemma e1_measurePreserving_restrict :
    MeasurePreserving e1 (volume.restrict (Metric.ball (0 : E1) 1))
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  have h := e1_measurePreserving.restrict_preimage (s := Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo
  rwa [e1_preimage_Ioo] at h

/-- Fixed smooth bump function on `ℝ` equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, by norm_num⟩

lemma bump_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump : ℝ → ℝ) :=
  bump.contDiff

lemma bump_contDiff_two : ContDiff ℝ 2 (bump : ℝ → ℝ) :=
  bump_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)

lemma bump_contDiff_one : ContDiff ℝ 1 (bump : ℝ → ℝ) :=
  bump_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)

lemma bump_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : bump x = 1 := by
  apply bump.one_of_mem_closedBall
  simpa [bump, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx

lemma bump_zero_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : bump x = 0 := by
  apply bump.zero_of_le_dist
  simpa [bump, dist_zero_right, Real.norm_eq_abs] using hx

lemma bump_deriv_bound : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x : ℝ, |deriv bump x| ≤ M₁ := by
  have hcs : HasCompactSupport (deriv bump) := bump.hasCompactSupport.deriv
  have hcont : Continuous (deriv bump) := bump_contDiff_one.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcont
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hx : |deriv bump x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
  exact hx.trans (le_max_left _ _)

lemma bump_deriv2_bound : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x : ℝ, |deriv (deriv bump) x| ≤ M₂ := by
  have hcs : HasCompactSupport (deriv (deriv bump)) := bump.hasCompactSupport.deriv.deriv
  have h1 : ContDiff ℝ 1 (deriv bump) := (contDiff_succ_iff_deriv.mp bump_contDiff_two).2.2
  have hcont : Continuous (deriv (deriv bump)) := h1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcont
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  have hx : |deriv (deriv bump) x| ≤ M := by simpa [Real.norm_eq_abs] using hM x
  exact hx.trans (le_max_left _ _)

/-- The counterexample profile on `ℝ`: `(1 - t^2)^(7/4)` on `(-1, 1)` and `0` outside. -/
noncomputable def f (t : ℝ) : ℝ :=
  (max (0 : ℝ) (1 - t ^ 2)) ^ (7 / 4 : ℝ)

noncomputable def f₁ (t : ℝ) : ℝ :=
  if |t| < 1 then -(7 / 2 : ℝ) * t * (1 - t ^ 2) ^ (3 / 4 : ℝ) else 0

noncomputable def f₂ (t : ℝ) : ℝ :=
  if |t| < 1 then
    (21 / 4 : ℝ) * t ^ 2 * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) -
      (7 / 2 : ℝ) * (1 - t ^ 2) ^ (3 / 4 : ℝ)
  else 0

lemma f_continuous : Continuous f := by
  unfold f
  exact (continuous_const.max (continuous_const.sub (continuous_pow 2))).rpow_const
    (fun _ => Or.inr (by norm_num))

lemma one_sub_sq_pos {t : ℝ} (ht : |t| < 1) : 0 < 1 - t ^ 2 := by
  have h1 : t ^ 2 < 1 := by
    have := sq_lt_sq.mpr (by simpa using ht : |t| < |(1 : ℝ)|)
    simpa using this
  linarith

lemma one_sub_sq_le_one (t : ℝ) : 1 - t ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg t]

lemma f_eq_on_Ioo {t : ℝ} (ht : |t| < 1) : f t = (1 - t ^ 2) ^ (7 / 4 : ℝ) := by
  unfold f
  rw [max_eq_right (le_of_lt (one_sub_sq_pos ht))]

lemma hasDerivAt_one_sub_sq (t : ℝ) : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * t) t := by
  have h : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (0 - (2 : ℕ) * t ^ (2 - 1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
  have hd : (0 : ℝ) - (2 : ℕ) * t ^ (2 - 1) = -2 * t := by norm_num
  rwa [hd] at h

lemma hasDerivAt_f {t : ℝ} (ht : |t| < 1) : HasDerivAt f (f₁ t) t := by
  have hs : 0 < 1 - t ^ 2 := one_sub_sq_pos ht
  have heq : f =ᶠ[𝓝 t] fun x => (1 - x ^ 2) ^ (7 / 4 : ℝ) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
    filter_upwards [hmem] with x hx
    exact f_eq_on_Ioo (abs_lt.mpr hx)
  have hrpow := (hasDerivAt_one_sub_sq t).rpow_const (p := (7 / 4 : ℝ)) (Or.inl (ne_of_gt hs))
  have hval : (-2 * t) * (7 / 4 : ℝ) * (1 - t ^ 2) ^ ((7 / 4 : ℝ) - 1) = f₁ t := by
    unfold f₁
    rw [if_pos ht]
    have hexp : (7 / 4 : ℝ) - 1 = 3 / 4 := by norm_num
    rw [hexp]
    ring
  rw [hval] at hrpow
  exact hrpow.congr_of_eventuallyEq heq

lemma hasDerivAt_f₁ {t : ℝ} (ht : |t| < 1) : HasDerivAt f₁ (f₂ t) t := by
  have hs : 0 < 1 - t ^ 2 := one_sub_sq_pos ht
  have heq : f₁ =ᶠ[𝓝 t] fun x => -(7 / 2 : ℝ) * x * (1 - x ^ 2) ^ (3 / 4 : ℝ) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
    filter_upwards [hmem] with x hx
    unfold f₁
    exact if_pos (abs_lt.mpr hx)
  have h1 : HasDerivAt (fun x : ℝ => -(7 / 2 : ℝ) * x) (-(7 / 2 : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(7 / 2 : ℝ))
  have h2 := (hasDerivAt_one_sub_sq t).rpow_const (p := (3 / 4 : ℝ)) (Or.inl (ne_of_gt hs))
  have hprod : HasDerivAt (fun x : ℝ => -(7 / 2 : ℝ) * x * (1 - x ^ 2) ^ (3 / 4 : ℝ))
      (-(7 / 2 : ℝ) * (1 - t ^ 2) ^ (3 / 4 : ℝ) +
        -(7 / 2 : ℝ) * t * ((-2 * t) * (3 / 4 : ℝ) * (1 - t ^ 2) ^ ((3 / 4 : ℝ) - 1))) t :=
    h1.mul h2
  have hval :
      -(7 / 2 : ℝ) * (1 - t ^ 2) ^ (3 / 4 : ℝ) +
        -(7 / 2 : ℝ) * t * ((-2 * t) * (3 / 4 : ℝ) * (1 - t ^ 2) ^ ((3 / 4 : ℝ) - 1)) = f₂ t := by
    unfold f₂
    rw [if_pos ht]
    have hexp : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
    rw [hexp]
    ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq heq

/-- Smooth cutoff `χ ε` equal to `1` when `1 - t^2 ≥ 2ε` and `0` when `1 - t^2 ≤ ε` or `|t| ≥ 1`. -/
noncomputable def chi (ε : ℝ) (t : ℝ) : ℝ :=
  if |t| < 1 then 1 - bump ((1 - t ^ 2) / ε) else 0

/-- Smooth compactly supported approximant `φ ε t = χ ε t * f t`. -/
noncomputable def phi (ε : ℝ) (t : ℝ) : ℝ :=
  chi ε t * f t

lemma chi_eq_zero_of_rad {ε t : ℝ} (hε : 0 < ε) (ht : 1 - ε ≤ t ^ 2) : chi ε t = 0 := by
  unfold chi
  split_ifs with h
  · have hpos : 0 < 1 - t ^ 2 := one_sub_sq_pos h
    have hle : (1 - t ^ 2) / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
    have habs : |(1 - t ^ 2) / ε| ≤ 1 := by
      rw [abs_of_pos (div_pos hpos hε)]
      exact hle
    rw [bump_one_of_abs_le_one habs, sub_self]
  · rfl

lemma phi_eq_zero_of_rad {ε t : ℝ} (hε : 0 < ε) (ht : 1 - ε ≤ t ^ 2) : phi ε t = 0 := by
  unfold phi
  rw [chi_eq_zero_of_rad hε ht, zero_mul]

lemma phi_tsupport_subset {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    tsupport (phi ε) ⊆ Set.Ioo (-1 : ℝ) 1 := by
  set r := Real.sqrt (1 - ε)
  have h1m : 0 < 1 - ε := by linarith
  have hr_lt : r < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsupp : Function.support (phi ε) ⊆ Set.Icc (-r) r := by
    intro t ht
    by_contra hnot
    apply ht
    apply phi_eq_zero_of_rad hε
    have habs : r < |t| := by
      by_contra hle
      push Not at hle
      exact hnot (abs_le.mp hle)
    have hsq : r ^ 2 < |t| ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - ε)]) habs
    rw [Real.sq_sqrt (le_of_lt h1m), sq_abs] at hsq
    exact le_of_lt hsq
  have hts : tsupport (phi ε) ⊆ Set.Icc (-r) r :=
    closure_minimal hsupp isClosed_Icc
  intro t ht
  have ⟨h1, h2⟩ := hts ht
  exact ⟨by linarith, by linarith⟩

lemma phi_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    HasCompactSupport (phi ε) := by
  set r := Real.sqrt (1 - ε)
  have h1m : 0 < 1 - ε := by linarith
  have hsupp : Function.support (phi ε) ⊆ Set.Icc (-r) r := by
    intro t ht
    by_contra hnot
    apply ht
    apply phi_eq_zero_of_rad hε
    have habs : r < |t| := by
      by_contra hle
      push Not at hle
      exact hnot (abs_le.mp hle)
    have hsq : r ^ 2 < |t| ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - ε)]) habs
    rw [Real.sq_sqrt (le_of_lt h1m), sq_abs] at hsq
    exact le_of_lt hsq
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp

lemma phi_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (phi ε) := by
  rw [contDiff_iff_contDiffAt]
  intro t₀
  by_cases ht₀ : |t₀| < 1
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds (abs_lt.mp ht₀)
    have heq : phi ε =ᶠ[𝓝 t₀]
        fun t => (1 - bump ((1 - t ^ 2) / ε)) * (1 - t ^ 2) ^ (7 / 4 : ℝ) := by
      filter_upwards [hmem] with t ht
      have habs : |t| < 1 := abs_lt.mpr ht
      unfold phi chi
      rw [if_pos habs, f_eq_on_Ioo habs]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hpoly : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => 1 - t ^ 2) t₀ :=
      contDiffAt_const.sub (contDiffAt_id.pow 2)
    have hchi : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => 1 - bump ((1 - t ^ 2) / ε)) t₀ :=
      contDiffAt_const.sub
        (bump_contDiff.contDiffAt.comp t₀ (hpoly.div_const ε))
    have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun t : ℝ => (1 - t ^ 2) ^ (7 / 4 : ℝ)) t₀ :=
      hpoly.rpow_const_of_ne (ne_of_gt (one_sub_sq_pos ht₀))
    exact hchi.mul hf
  · push Not at ht₀
    have hr : 1 - ε < t₀ ^ 2 := by
      have : 1 ≤ t₀ ^ 2 := by
        have := sq_le_sq.mpr (by simpa using ht₀ : |(1 : ℝ)| ≤ |t₀|)
        simpa using this
      linarith
    have hopen : IsOpen {t : ℝ | 1 - ε < t ^ 2} :=
      isOpen_lt continuous_const (continuous_pow 2)
    have hmem : {t : ℝ | 1 - ε < t ^ 2} ∈ 𝓝 t₀ := hopen.mem_nhds hr
    have heq : phi ε =ᶠ[𝓝 t₀] (fun _ => (0 : ℝ)) := by
      filter_upwards [hmem] with t ht
      exact phi_eq_zero_of_rad hε (le_of_lt ht)
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- Explicit first and second derivatives of `χ ε` on `(-1, 1)`. -/
lemma hasDerivAt_chi {ε t : ℝ} (_hε : 0 < ε) (ht : |t| < 1) :
    HasDerivAt (chi ε) ((2 * t / ε) * deriv bump ((1 - t ^ 2) / ε)) t := by
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
  have heq : chi ε =ᶠ[𝓝 t] fun x => 1 - bump ((1 - x ^ 2) / ε) := by
    filter_upwards [hmem] with x hx
    unfold chi
    exact if_pos (abs_lt.mpr hx)
  have hinner : HasDerivAt (fun x : ℝ => (1 - x ^ 2) / ε) ((-2 * t) / ε) t :=
    (hasDerivAt_one_sub_sq t).div_const ε
  have hbump : HasDerivAt (bump : ℝ → ℝ) (deriv bump ((1 - t ^ 2) / ε)) ((1 - t ^ 2) / ε) :=
    (bump_contDiff_one.differentiable one_ne_zero _).hasDerivAt
  have hcomp0 := HasDerivAt.comp t hbump hinner
  have hcomp : HasDerivAt (fun x : ℝ => 1 - bump ((1 - x ^ 2) / ε))
      (0 - deriv bump ((1 - t ^ 2) / ε) * ((-2 * t) / ε)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hcomp0
  have hval : 0 - deriv bump ((1 - t ^ 2) / ε) * ((-2 * t) / ε) =
      (2 * t / ε) * deriv bump ((1 - t ^ 2) / ε) := by ring
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq heq

lemma hasDerivAt_deriv_chi {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) :
    HasDerivAt (deriv (chi ε))
      ((2 / ε) * deriv bump ((1 - t ^ 2) / ε) -
        (4 * t ^ 2 / ε ^ 2) * deriv (deriv bump) ((1 - t ^ 2) / ε)) t := by
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
  have heq : deriv (chi ε) =ᶠ[𝓝 t] fun x => (2 * x / ε) * deriv bump ((1 - x ^ 2) / ε) := by
    filter_upwards [hmem] with x hx
    exact (hasDerivAt_chi hε (abs_lt.mpr hx)).deriv
  have h1 : HasDerivAt (fun x : ℝ => 2 * x / ε) (2 / ε) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const ε
  have hinner : HasDerivAt (fun x : ℝ => (1 - x ^ 2) / ε) ((-2 * t) / ε) t :=
    (hasDerivAt_one_sub_sq t).div_const ε
  have hd2 : HasDerivAt (deriv bump) (deriv (deriv bump) ((1 - t ^ 2) / ε)) ((1 - t ^ 2) / ε) := by
    have h1' : ContDiff ℝ 1 (deriv bump) := (contDiff_succ_iff_deriv.mp bump_contDiff_two).2.2
    exact (h1'.differentiable one_ne_zero _).hasDerivAt
  have h2 := HasDerivAt.comp t hd2 hinner
  have hprod : HasDerivAt (fun x : ℝ => (2 * x / ε) * deriv bump ((1 - x ^ 2) / ε))
      ((2 / ε) * deriv bump ((1 - t ^ 2) / ε) +
        (2 * t / ε) * (deriv (deriv bump) ((1 - t ^ 2) / ε) * ((-2 * t) / ε))) t :=
    h1.mul h2
  have hval :
      (2 / ε) * deriv bump ((1 - t ^ 2) / ε) +
        (2 * t / ε) * (deriv (deriv bump) ((1 - t ^ 2) / ε) * ((-2 * t) / ε)) =
      (2 / ε) * deriv bump ((1 - t ^ 2) / ε) -
        (4 * t ^ 2 / ε ^ 2) * deriv (deriv bump) ((1 - t ^ 2) / ε) := by ring
  rw [hval] at hprod
  exact hprod.congr_of_eventuallyEq heq

lemma deriv_phi_eq {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) :
    deriv (phi ε) t = deriv (chi ε) t * f t + chi ε t * f₁ t := by
  have hc := hasDerivAt_chi hε ht
  have hf := hasDerivAt_f ht
  have h : HasDerivAt (phi ε) ((2 * t / ε) * deriv bump ((1 - t ^ 2) / ε) * f t + chi ε t * f₁ t) t :=
    hc.mul hf
  rw [h.deriv, hc.deriv]

lemma deriv2_phi_eq {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) :
    deriv (deriv (phi ε)) t =
      deriv (deriv (chi ε)) t * f t +
        2 * deriv (chi ε) t * f₁ t +
        chi ε t * f₂ t := by
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds (abs_lt.mp ht)
  have heq : deriv (phi ε) =ᶠ[𝓝 t] fun x => deriv (chi ε) x * f x + chi ε x * f₁ x := by
    filter_upwards [hmem] with x hx
    exact deriv_phi_eq hε (abs_lt.mpr hx)
  have hc1 := hasDerivAt_chi hε ht
  have hc2 := hasDerivAt_deriv_chi hε ht
  have hf1 := hasDerivAt_f ht
  have hf2 := hasDerivAt_f₁ ht
  have hsum : HasDerivAt (fun x => deriv (chi ε) x * f x + chi ε x * f₁ x)
      (((2 / ε) * deriv bump ((1 - t ^ 2) / ε) -
          (4 * t ^ 2 / ε ^ 2) * deriv (deriv bump) ((1 - t ^ 2) / ε)) * f t +
          deriv (chi ε) t * f₁ t +
        ((2 * t / ε) * deriv bump ((1 - t ^ 2) / ε) * f₁ t + chi ε t * f₂ t)) t :=
    (hc2.mul hf1).add (hc1.mul hf2)
  have hderiv := (hsum.congr_of_eventuallyEq heq).deriv
  rw [hc1.deriv] at hderiv
  rw [hc1.deriv, hc2.deriv]
  linarith

/-- When `2ε < 1 - t^2`, `phi ε` agrees with `f` near `t`, so all derivatives agree. -/
lemma phi_eventually_eq_f {ε t : ℝ} (hε : 0 < ε) (ht : |t| < 1) (h2ε : 2 * ε < 1 - t ^ 2) :
    phi ε =ᶠ[𝓝 t] f := by
  have hopen : IsOpen {x : ℝ | |x| < 1 ∧ 2 * ε < 1 - x ^ 2} :=
    (isOpen_lt continuous_abs continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.sub (continuous_pow 2)))
  have hmem : {x : ℝ | |x| < 1 ∧ 2 * ε < 1 - x ^ 2} ∈ 𝓝 t := hopen.mem_nhds ⟨ht, h2ε⟩
  filter_upwards [hmem] with x ⟨hx, hx2⟩
  have hge : 2 ≤ |(1 - x ^ 2) / ε| := by
    rw [abs_of_pos (div_pos (one_sub_sq_pos hx) hε)]
    exact (le_div_iff₀ hε).mpr (le_of_lt hx2)
  unfold phi chi
  rw [if_pos hx, bump_zero_of_two_le_abs hge, sub_zero, one_mul]

/-- When `1 - t^2 < ε`, `phi ε` vanishes near `t`, so all derivatives vanish. -/
lemma phi_eventually_eq_zero {ε t : ℝ} (hε : 0 < ε) (hεs : 1 - t ^ 2 < ε) :
    phi ε =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
  have hopen : IsOpen {x : ℝ | 1 - x ^ 2 < ε} :=
    isOpen_lt (continuous_const.sub (continuous_pow 2)) continuous_const
  have hmem : {x : ℝ | 1 - x ^ 2 < ε} ∈ 𝓝 t := hopen.mem_nhds hεs
  filter_upwards [hmem] with x hx
  exact phi_eq_zero_of_rad hε (by linarith)

/-- Pointwise bounds on `f`, `f₁`, `f₂` on `(-1, 1)`. -/
lemma abs_f_le {t : ℝ} (ht : |t| < 1) : |f t| ≤ (1 - t ^ 2) ^ (7 / 4 : ℝ) := by
  rw [f_eq_on_Ioo ht, abs_of_nonneg (Real.rpow_nonneg (le_of_lt (one_sub_sq_pos ht)) _)]

lemma abs_f₁_le {t : ℝ} (ht : |t| < 1) : |f₁ t| ≤ (7 / 2 : ℝ) * (1 - t ^ 2) ^ (3 / 4 : ℝ) := by
  unfold f₁
  rw [if_pos ht]
  have hs := le_of_lt (one_sub_sq_pos ht)
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 2),
    abs_of_nonneg (Real.rpow_nonneg hs _)]
  have h1 : (7 / 2 : ℝ) * |t| ≤ 7 / 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs _)

lemma abs_f₂_le {t : ℝ} (ht : |t| < 1) : |f₂ t| ≤ 9 * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
  unfold f₂
  rw [if_pos ht]
  set s := 1 - t ^ 2
  have hs : 0 < s := one_sub_sq_pos ht
  have hs1 : s ≤ 1 := one_sub_sq_le_one t
  have hsq : t ^ 2 ≤ 1 := by linarith
  have h34_le : s ^ (3 / 4 : ℝ) ≤ s ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
  calc
    |(21 / 4 : ℝ) * t ^ 2 * s ^ (-(1 / 4 : ℝ)) - (7 / 2 : ℝ) * s ^ (3 / 4 : ℝ)|
      ≤ |(21 / 4 : ℝ) * t ^ 2 * s ^ (-(1 / 4 : ℝ))| + |(7 / 2 : ℝ) * s ^ (3 / 4 : ℝ)| :=
        abs_sub _ _
    _ = (21 / 4 : ℝ) * t ^ 2 * s ^ (-(1 / 4 : ℝ)) + (7 / 2 : ℝ) * s ^ (3 / 4 : ℝ) := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (21 / 4 : ℝ) * 1 * s ^ (-(1 / 4 : ℝ)) + (7 / 2 : ℝ) * s ^ (-(1 / 4 : ℝ)) := by
        gcongr
    _ ≤ 9 * s ^ (-(1 / 4 : ℝ)) := by
        have : (0 : ℝ) ≤ s ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (le_of_lt hs) _
        linarith

/-- Uniform bounds on the differences `φ ε - f`, `φ' ε - f₁`, `φ'' ε - f₂` on `(-1, 1)`. -/
lemma diff0_bound {ε t : ℝ} (ht : |t| < 1) : |phi ε t - f t| ≤ 1 := by
  have hs : 0 < 1 - t ^ 2 := one_sub_sq_pos ht
  have hs1 : 1 - t ^ 2 ≤ 1 := one_sub_sq_le_one t
  unfold phi chi
  rw [if_pos ht]
  have hfactor : (1 - bump ((1 - t ^ 2) / ε)) * f t - f t = -bump ((1 - t ^ 2) / ε) * f t := by ring
  rw [hfactor, abs_mul, abs_neg, abs_of_nonneg (bump.nonneg)]
  have hf1 : |f t| ≤ 1 := by
    calc |f t| ≤ (1 - t ^ 2) ^ (7 / 4 : ℝ) := abs_f_le ht
      _ ≤ 1 ^ (7 / 4 : ℝ) := Real.rpow_le_rpow (le_of_lt hs) hs1 (by norm_num)
      _ = 1 := Real.one_rpow _
  nlinarith [bump.le_one (x := (1 - t ^ 2) / ε), bump.nonneg (x := (1 - t ^ 2) / ε), abs_nonneg (f t)]

lemma diff1_bound {ε t M₁ : ℝ} (hε : 0 < ε) (ht : |t| < 1)
    (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x, |deriv bump x| ≤ M₁) :
    |deriv (phi ε) t - f₁ t| ≤ 4 * M₁ + 7 / 2 := by
  set s := 1 - t ^ 2
  have hs : 0 < s := one_sub_sq_pos ht
  have hs1 : s ≤ 1 := one_sub_sq_le_one t
  by_cases hA : 2 * ε < s
  · have heq := phi_eventually_eq_f hε ht hA
    have hd : deriv (phi ε) t = f₁ t := by
      rw [heq.deriv_eq, (hasDerivAt_f ht).deriv]
    rw [hd, sub_self, abs_zero]
    linarith
  · by_cases hB : s < ε
    · have heq := phi_eventually_eq_zero hε hB
      have hd : deriv (phi ε) t = 0 := by
        rw [heq.deriv_eq, deriv_const]
      rw [hd, zero_sub, abs_neg]
      have h34 : s ^ (3 / 4 : ℝ) ≤ 1 := by
        calc s ^ (3 / 4 : ℝ) ≤ 1 ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (le_of_lt hs) hs1 (by norm_num)
          _ = 1 := Real.one_rpow _
      calc |f₁ t| ≤ (7 / 2 : ℝ) * s ^ (3 / 4 : ℝ) := abs_f₁_le ht
        _ ≤ 7 / 2 := by nlinarith
        _ ≤ 4 * M₁ + 7 / 2 := by linarith
    · push Not at hA hB
      have hinv : 1 / ε ≤ 2 / s := by
        rw [div_le_div_iff₀ hε hs]
        linarith
      rw [deriv_phi_eq hε ht]
      have hrew : deriv (chi ε) t * f t + chi ε t * f₁ t - f₁ t =
          deriv (chi ε) t * f t + (chi ε t - 1) * f₁ t := by ring
      rw [hrew]
      have hc1 : |deriv (chi ε) t| ≤ 4 * M₁ / s := by
        rw [(hasDerivAt_chi hε ht).deriv, abs_mul, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε]
        calc 2 * |t| / ε * |deriv bump (s / ε)|
            ≤ 2 * 1 / ε * M₁ := by
              have h1 : 2 * |t| / ε ≤ 2 * 1 / ε :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)
              exact mul_le_mul h1 (hM₁ _) (abs_nonneg _) (by positivity)
          _ = 2 * M₁ * (1 / ε) := by ring
          _ ≤ 2 * M₁ * (2 / s) := by gcongr
          _ = 4 * M₁ / s := by ring
      have hc0 : |chi ε t - 1| ≤ 1 := by
        unfold chi
        rw [if_pos ht]
        have : 1 - bump (s / ε) - 1 = -bump (s / ε) := by ring
        rw [this, abs_neg, abs_of_nonneg bump.nonneg]
        exact bump.le_one
      have hterm1 : |deriv (chi ε) t * f t| ≤ 4 * M₁ := by
        rw [abs_mul]
        have hpow : s ^ (7 / 4 : ℝ) / s = s ^ (3 / 4 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs]
          norm_num
        have h34 : s ^ (3 / 4 : ℝ) ≤ 1 := by
          calc s ^ (3 / 4 : ℝ) ≤ 1 ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (le_of_lt hs) hs1 (by norm_num)
            _ = 1 := Real.one_rpow _
        calc |deriv (chi ε) t| * |f t|
            ≤ (4 * M₁ / s) * s ^ (7 / 4 : ℝ) :=
              mul_le_mul hc1 (abs_f_le ht) (abs_nonneg _) (by positivity)
          _ = 4 * M₁ * (s ^ (7 / 4 : ℝ) / s) := by ring
          _ = 4 * M₁ * s ^ (3 / 4 : ℝ) := by rw [hpow]
          _ ≤ 4 * M₁ * 1 := by gcongr
          _ = 4 * M₁ := mul_one _
      have hterm2 : |(chi ε t - 1) * f₁ t| ≤ 7 / 2 := by
        rw [abs_mul]
        have h34 : s ^ (3 / 4 : ℝ) ≤ 1 := by
          calc s ^ (3 / 4 : ℝ) ≤ 1 ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (le_of_lt hs) hs1 (by norm_num)
            _ = 1 := Real.one_rpow _
        calc |chi ε t - 1| * |f₁ t|
            ≤ 1 * ((7 / 2 : ℝ) * s ^ (3 / 4 : ℝ)) :=
              mul_le_mul hc0 (abs_f₁_le ht) (abs_nonneg _) zero_le_one
          _ ≤ 7 / 2 := by nlinarith
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

lemma diff2_bound {ε t M₁ M₂ : ℝ} (hε : 0 < ε) (ht : |t| < 1)
    (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x, |deriv bump x| ≤ M₁)
    (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ x, |deriv (deriv bump) x| ≤ M₂) :
    |deriv (deriv (phi ε)) t - f₂ t| ≤
      (32 * M₁ + 16 * M₂ + 9) * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
  set s := 1 - t ^ 2
  have hs : 0 < s := one_sub_sq_pos ht
  have hs1 : s ≤ 1 := one_sub_sq_le_one t
  have hsn : 0 ≤ s ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (le_of_lt hs) _
  by_cases hA : 2 * ε < s
  · have heq' : deriv (phi ε) =ᶠ[𝓝 t] f₁ := by
      have hopen : IsOpen {x : ℝ | |x| < 1 ∧ 2 * ε < 1 - x ^ 2} :=
        (isOpen_lt continuous_abs continuous_const).inter
          (isOpen_lt continuous_const (continuous_const.sub (continuous_pow 2)))
      have hmem : {x : ℝ | |x| < 1 ∧ 2 * ε < 1 - x ^ 2} ∈ 𝓝 t := hopen.mem_nhds ⟨ht, hA⟩
      filter_upwards [hmem] with x ⟨hx, hx2⟩
      rw [(phi_eventually_eq_f hε hx hx2).deriv_eq, (hasDerivAt_f hx).deriv]
    have hd2 : deriv (deriv (phi ε)) t = f₂ t := by
      rw [heq'.deriv_eq, (hasDerivAt_f₁ ht).deriv]
    rw [hd2, sub_self, abs_zero]
    positivity
  · by_cases hB : s < ε
    · have heq' : deriv (phi ε) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        have hopen : IsOpen {x : ℝ | 1 - x ^ 2 < ε} :=
          isOpen_lt (continuous_const.sub (continuous_pow 2)) continuous_const
        have hmem : {x : ℝ | 1 - x ^ 2 < ε} ∈ 𝓝 t := hopen.mem_nhds hB
        filter_upwards [hmem] with x hx
        rw [(phi_eventually_eq_zero hε hx).deriv_eq, deriv_const]
      have hd2 : deriv (deriv (phi ε)) t = 0 := by
        rw [heq'.deriv_eq, deriv_const]
      rw [hd2, zero_sub, abs_neg]
      calc |f₂ t| ≤ 9 * s ^ (-(1 / 4 : ℝ)) := abs_f₂_le ht
        _ ≤ (32 * M₁ + 16 * M₂ + 9) * s ^ (-(1 / 4 : ℝ)) := by nlinarith
    · push Not at hA hB
      have hinv : 1 / ε ≤ 2 / s := by
        rw [div_le_div_iff₀ hε hs]
        linarith
      have hinv2 : 1 / ε ^ 2 ≤ 4 / s ^ 2 := by
        have h1 : (1 / ε) ^ 2 ≤ (2 / s) ^ 2 := sq_le_sq' (by linarith [div_pos zero_lt_one hε]) hinv
        have h2 : (1 / ε) ^ 2 = 1 / ε ^ 2 := by rw [div_pow, one_pow]
        have h3 : (2 / s) ^ 2 = 4 / s ^ 2 := by rw [div_pow]; norm_num
        linarith
      have h1s_le : 1 / s ≤ 1 / s ^ 2 := by
        rw [div_le_div_iff₀ hs (sq_pos_of_pos hs)]
        nlinarith
      rw [deriv2_phi_eq hε ht]
      have hrew : deriv (deriv (chi ε)) t * f t + 2 * deriv (chi ε) t * f₁ t + chi ε t * f₂ t - f₂ t =
          deriv (deriv (chi ε)) t * f t + (2 * deriv (chi ε) t * f₁ t + (chi ε t - 1) * f₂ t) := by ring
      rw [hrew]
      have hc1 : |deriv (chi ε) t| ≤ 4 * M₁ / s := by
        rw [(hasDerivAt_chi hε ht).deriv, abs_mul, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε]
        calc 2 * |t| / ε * |deriv bump (s / ε)|
            ≤ 2 * 1 / ε * M₁ := by
              have h1 : 2 * |t| / ε ≤ 2 * 1 / ε :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt hε)
              exact mul_le_mul h1 (hM₁ _) (abs_nonneg _) (by positivity)
          _ = 2 * M₁ * (1 / ε) := by ring
          _ ≤ 2 * M₁ * (2 / s) := by gcongr
          _ = 4 * M₁ / s := by ring
      have hc2 : |deriv (deriv (chi ε)) t| ≤ (4 * M₁ + 16 * M₂) / s ^ 2 := by
        rw [(hasDerivAt_deriv_chi hε ht).deriv]
        have ht2 : t ^ 2 ≤ 1 := by linarith
        have ha : |(2 / ε) * deriv bump (s / ε)| ≤ 4 * M₁ / s ^ 2 := by
          rw [abs_mul, abs_of_pos (div_pos (by norm_num) hε)]
          calc (2 / ε) * |deriv bump (s / ε)|
              ≤ (2 / ε) * M₁ := by gcongr; exact hM₁ _
            _ = 2 * M₁ * (1 / ε) := by ring
            _ ≤ 2 * M₁ * (2 / s) := by gcongr
            _ = 4 * M₁ * (1 / s) := by ring
            _ ≤ 4 * M₁ * (1 / s ^ 2) := by gcongr
            _ = 4 * M₁ / s ^ 2 := by ring
        have hb : |(4 * t ^ 2 / ε ^ 2) * deriv (deriv bump) (s / ε)| ≤ 16 * M₂ / s ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (4 * t ^ 2 / ε ^ 2) * |deriv (deriv bump) (s / ε)|
              ≤ (4 * 1 / ε ^ 2) * M₂ := by
                have h1 : 4 * t ^ 2 / ε ^ 2 ≤ 4 * 1 / ε ^ 2 :=
                  div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
                exact mul_le_mul h1 (hM₂ _) (abs_nonneg _) (by positivity)
            _ = 4 * M₂ * (1 / ε ^ 2) := by ring
            _ ≤ 4 * M₂ * (4 / s ^ 2) := by gcongr
            _ = 16 * M₂ / s ^ 2 := by ring
        calc |(2 / ε) * deriv bump (s / ε) - (4 * t ^ 2 / ε ^ 2) * deriv (deriv bump) (s / ε)|
            ≤ |(2 / ε) * deriv bump (s / ε)| + |(4 * t ^ 2 / ε ^ 2) * deriv (deriv bump) (s / ε)| :=
              abs_sub _ _
          _ ≤ 4 * M₁ / s ^ 2 + 16 * M₂ / s ^ 2 := add_le_add ha hb
          _ = (4 * M₁ + 16 * M₂) / s ^ 2 := by ring
      have hc0 : |chi ε t - 1| ≤ 1 := by
        unfold chi
        rw [if_pos ht]
        have : 1 - bump (s / ε) - 1 = -bump (s / ε) := by ring
        rw [this, abs_neg, abs_of_nonneg bump.nonneg]
        exact bump.le_one
      have hpow1 : s ^ (7 / 4 : ℝ) / s ^ 2 = s ^ (-(1 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, show s ^ 2 = s ^ (2 : ℝ) by norm_cast, ← Real.rpow_neg (le_of_lt hs),
          ← Real.rpow_add hs]
        norm_num
      have hpow2 : s ^ (3 / 4 : ℝ) / s = s ^ (-(1 / 4 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one s, ← Real.rpow_add hs]
        norm_num
      have ht1 : |deriv (deriv (chi ε)) t * f t| ≤ (4 * M₁ + 16 * M₂) * s ^ (-(1 / 4 : ℝ)) := by
        rw [abs_mul]
        calc |deriv (deriv (chi ε)) t| * |f t|
            ≤ ((4 * M₁ + 16 * M₂) / s ^ 2) * s ^ (7 / 4 : ℝ) :=
              mul_le_mul hc2 (abs_f_le ht) (abs_nonneg _) (by positivity)
          _ = (4 * M₁ + 16 * M₂) * (s ^ (7 / 4 : ℝ) / s ^ 2) := by ring
          _ = (4 * M₁ + 16 * M₂) * s ^ (-(1 / 4 : ℝ)) := by rw [hpow1]
      have ht2 : |2 * deriv (chi ε) t * f₁ t| ≤ 28 * M₁ * s ^ (-(1 / 4 : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |deriv (chi ε) t| * |f₁ t|
            ≤ 2 * (4 * M₁ / s) * ((7 / 2 : ℝ) * s ^ (3 / 4 : ℝ)) := by
              have h1 : 2 * |deriv (chi ε) t| ≤ 2 * (4 * M₁ / s) := by linarith
              exact mul_le_mul h1 (abs_f₁_le ht) (abs_nonneg _) (by positivity)
          _ = 28 * M₁ * (s ^ (3 / 4 : ℝ) / s) := by ring
          _ = 28 * M₁ * s ^ (-(1 / 4 : ℝ)) := by rw [hpow2]
      have ht3 : |(chi ε t - 1) * f₂ t| ≤ 9 * s ^ (-(1 / 4 : ℝ)) := by
        rw [abs_mul]
        calc |chi ε t - 1| * |f₂ t|
            ≤ 1 * (9 * s ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul hc0 (abs_f₂_le ht) (abs_nonneg _) zero_le_one
          _ = 9 * s ^ (-(1 / 4 : ℝ)) := one_mul _
      calc |deriv (deriv (chi ε)) t * f t + (2 * deriv (chi ε) t * f₁ t + (chi ε t - 1) * f₂ t)|
          ≤ |deriv (deriv (chi ε)) t * f t| +
              (|2 * deriv (chi ε) t * f₁ t| + |(chi ε t - 1) * f₂ t|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ (4 * M₁ + 16 * M₂) * s ^ (-(1 / 4 : ℝ)) +
              (28 * M₁ * s ^ (-(1 / 4 : ℝ)) + 9 * s ^ (-(1 / 4 : ℝ))) :=
            add_le_add ht1 (add_le_add ht2 ht3)
        _ = (32 * M₁ + 16 * M₂ + 9) * s ^ (-(1 / 4 : ℝ)) := by ring

/-- Integrability of `(1 - t^2)^(-1/2)` on `(-1, 1)`. -/
lemma integrableOn_inv_sqrt :
    IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1 : ℝ) 1) volume := by
  have h1 : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1 : ℝ) 1) volume := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume (1 - 1) (1 - (-1)) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcomp : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
      simpa using (hi.comp_sub_left 1).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hcomp
  have h2 : IntegrableOn (fun t : ℝ => (1 + t) ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1 : ℝ) 1) volume := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) volume ((-1) + 1) (1 + 1) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hcomp : IntervalIntegrable (fun t : ℝ => (t + 1) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
      simpa using hi.comp_add_right 1
    have hcomp' : IntervalIntegrable (fun t : ℝ => (1 + t) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
      simpa [add_comm] using hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hcomp'
  have hsum : IntegrableOn
      (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ)) + (1 + t) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (-1 : ℝ) 1) volume := h1.add h2
  refine hsum.mono' ?_ ?_
  · exact ((continuous_const.sub (continuous_pow 2)).measurable.pow_const _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hs) _)]
    have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    by_cases h0 : 0 ≤ t
    · have hle : 1 - t ≤ 1 - t ^ 2 := by rw [hfac]; nlinarith
      have hpow : (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h1mt hle (by norm_num)
      linarith [Real.rpow_nonneg (le_of_lt h1pt) (-(1 / 2 : ℝ))]
    · have hle : 1 + t ≤ 1 - t ^ 2 := by rw [hfac]; nlinarith
      have hpow : (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (1 + t) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos h1pt hle (by norm_num)
      linarith [Real.rpow_nonneg (le_of_lt h1mt) (-(1 / 2 : ℝ))]

lemma integrableOn_dom_sq (C : ℝ) :
    IntegrableOn (fun t : ℝ => (C * (1 - t ^ 2) ^ (-(1 / 4 : ℝ))) ^ 2)
      (Set.Ioo (-1 : ℝ) 1) volume := by
  have heq : Set.EqOn
      (fun t : ℝ => (C * (1 - t ^ 2) ^ (-(1 / 4 : ℝ))) ^ 2)
      (fun t : ℝ => C ^ 2 * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (-1 : ℝ) 1) := by
    intro t ht
    dsimp only
    have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [mul_pow, ← Real.rpow_natCast ((1 - t ^ 2) ^ (-(1 / 4 : ℝ))) 2,
      ← Real.rpow_mul (le_of_lt hs)]
    norm_num
  have hbase : IntegrableOn (fun t : ℝ => C ^ 2 * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (-1 : ℝ) 1) volume := integrableOn_inv_sqrt.const_mul (C ^ 2)
  exact hbase.congr_fun heq.symm measurableSet_Ioo

/-- Dominated convergence helper for `eLpNorm · 2 (volume.restrict (-1, 1)) → 0`. -/
lemma tendsto_eLpNorm_two_zero
    {g : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (hg_meas : ∀ k, Measurable (g k))
    (hb_nn : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ b t)
    (hb_bound : ∀ k, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, |g k t| ≤ b t)
    (hb_int : IntegrableOn (fun t => b t ^ 2) (Set.Ioo (-1 : ℝ) 1) volume)
    (hg_pt : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, ∀ᶠ k in atTop, g k t = 0) :
    Tendsto (fun k => eLpNorm (g k) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
      atTop (nhds 0) := by
  set μ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have hlint : Tendsto (fun k => ∫⁻ t, ‖g k t‖ₑ ^ (2 : ℝ) ∂μ) atTop (nhds 0) := by
    have h0 : (∫⁻ _ : ℝ, (0 : ENNReal) ∂μ) = 0 := lintegral_zero
    rw [← h0]
    refine tendsto_lintegral_of_dominated_convergence
      (fun t => ENNReal.ofReal (b t ^ 2)) ?_ ?_ ?_ ?_
    · intro k
      exact ((hg_meas k).enorm).pow_const (2 : ℝ)
    · intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1 : ‖g k t‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (|g k t| ^ 2) := by
        rw [Real.enorm_eq_ofReal_abs, ← Real.rpow_two |g k t|,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      rw [h1]
      apply ENNReal.ofReal_le_ofReal
      exact sq_le_sq' (by linarith [hb_nn t ht, abs_nonneg (g k t)]) (hb_bound k t ht)
    · have hfin : (∫⁻ t, ‖b t ^ 2‖ₑ ∂μ) < ⊤ := hb_int.2
      have hsame : (∫⁻ t, ENNReal.ofReal (b t ^ 2) ∂μ) = ∫⁻ t, ‖b t ^ 2‖ₑ ∂μ := by
        refine lintegral_congr fun t => ?_
        rw [Real.enorm_eq_ofReal (sq_nonneg (b t))]
      rw [hsame]
      exact ne_of_lt hfin
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hg_pt t ht] with k hk
      simp [hk]
  have hcont : ContinuousAt (fun x : ENNReal => x ^ ((1 : ℝ) / 2)) 0 :=
    (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).continuousAt
  have hres := hcont.tendsto.comp hlint
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hres
  refine hres.congr fun k => ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  norm_num

/-- Sequence `ε_k = 1 / (4 * (k + 1))`. -/
noncomputable def epsSeq (k : ℕ) : ℝ := 1 / (4 * ((k : ℝ) + 1))

lemma epsSeq_pos (k : ℕ) : 0 < epsSeq k := by
  unfold epsSeq
  positivity

lemma epsSeq_le (k : ℕ) : epsSeq k ≤ 1 / 4 := by
  unfold epsSeq
  have h1 : (4 : ℝ) ≤ 4 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (by norm_num) h1

lemma epsSeq_tendsto_zero : Tendsto epsSeq atTop (nhds 0) := by
  unfold epsSeq
  have h1 : Tendsto (fun k : ℕ => (4 : ℝ) * ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop h1

/-- Linear map `L₁ : E1 →L[ℝ] ℝ` and bilinear `L₂ : E1 →L[ℝ] (E1 →L[ℝ] ℝ)`. -/
noncomputable def L₁ : E1 →L[ℝ] ℝ := e1.toContinuousLinearMap

noncomputable def L₂ : E1 →L[ℝ] (E1 →L[ℝ] ℝ) := L₁.smulRight L₁

lemma fderiv_comp_e1 {g : ℝ → ℝ} (hg : Differentiable ℝ g) (x : E1) :
    fderiv ℝ (fun y => g (e1 y)) x = (deriv g (e1 x)) • L₁ := by
  have h1 : HasDerivAt g (deriv g (e1 x)) (e1 x) := (hg (e1 x)).hasDerivAt
  have h2 : HasFDerivAt (fun y : E1 => e1 y) L₁ x := L₁.hasFDerivAt
  exact (h1.comp_hasFDerivAt x h2).fderiv

lemma fderiv2_comp_e1 {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g)) (x : E1) :
    fderiv ℝ (fderiv ℝ (fun y => g (e1 y))) x = (deriv (deriv g) (e1 x)) • L₂ := by
  have heq : fderiv ℝ (fun y => g (e1 y)) = fun y => (deriv g (e1 y)) • L₁ :=
    funext (fderiv_comp_e1 hg)
  rw [heq]
  have h1 : HasDerivAt (deriv g) (deriv (deriv g) (e1 x)) (e1 x) := (hg' (e1 x)).hasDerivAt
  have h2 : HasFDerivAt (fun y : E1 => e1 y) L₁ x := L₁.hasFDerivAt
  have h3 : HasFDerivAt (fun y => deriv g (e1 y)) ((deriv (deriv g) (e1 x)) • L₁) x :=
    h1.comp_hasFDerivAt x h2
  have h4 := h3.smul_const L₁
  rw [h4.fderiv]
  ext v w
  simp [L₂, mul_assoc]

lemma eLpNorm_smul_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (L : F) :
    eLpNorm (fun x : E1 => (h (e1 x)) • L) 2 (volume.restrict (Metric.ball (0 : E1) 1)) ≤
      ‖L‖ₑ * eLpNorm h 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  calc
    eLpNorm (fun x : E1 => (h (e1 x)) • L) 2 (volume.restrict (Metric.ball (0 : E1) 1))
      ≤ eLpNorm (‖L‖ • fun x : E1 => h (e1 x)) 2 (volume.restrict (Metric.ball (0 : E1) 1)) := by
        refine eLpNorm_mono_ae ?_
        filter_upwards with x
        change ‖h (e1 x) • L‖ ≤ ‖‖L‖ * h (e1 x)‖
        rw [norm_smul, norm_mul, norm_norm, mul_comm]
    _ = ‖L‖ₑ *
          eLpNorm (fun x : E1 => h (e1 x)) 2 (volume.restrict (Metric.ball (0 : E1) 1)) := by
        simpa [enorm_norm] using eLpNorm_const_smul (c := ‖L‖) (f := fun x : E1 => h (e1 x))
          (p := 2) (μ := volume.restrict (Metric.ball (0 : E1) 1))
    _ = ‖L‖ₑ * eLpNorm h 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
        congr 1
        exact eLpNorm_comp_measurePreserving hh_meas e1_measurePreserving_restrict

lemma eLpNorm_smul_tendsto_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℕ → ℝ → ℝ} (L : F)
    (hg_meas : ∀ k, Measurable (g k))
    (hg_tendsto : Tendsto (fun k => eLpNorm (g k) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
      atTop (nhds 0)) :
    Tendsto
      (fun k => eLpNorm (fun x : E1 => (g k (e1 x)) • L) 2
        (volume.restrict (Metric.ball (0 : E1) 1)))
      atTop (nhds 0) := by
  have hmul : Tendsto
      (fun k => ‖L‖ₑ * eLpNorm (g k) 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
      atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.const_mul hg_tendsto (Or.inr enorm_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => bot_le) (fun k => eLpNorm_smul_le (hg_meas k).aestronglyMeasurable L)

lemma memLp_smul_e1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1))) (L : F) :
    MemLp (fun x : E1 => (h (e1 x)) • L) 2 (volume.restrict (Metric.ball (0 : E1) 1)) := by
  have hcomp : MemLp (fun x : E1 => h (e1 x)) 2 (volume.restrict (Metric.ball (0 : E1) 1)) :=
    hh.comp_measurePreserving e1_measurePreserving_restrict
  refine ⟨hcomp.1.smul_const L, ?_⟩
  exact lt_of_le_of_lt (eLpNorm_smul_le hh.1 L) (ENNReal.mul_lt_top enorm_lt_top hh.2)

lemma f_memLp : MemLp f 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq f_continuous.aestronglyMeasurable]
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).mono'
    (f_continuous.pow 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs : |t| < 1 := abs_lt.mpr ht
  have hs := one_sub_sq_pos habs
  have hs1 := one_sub_sq_le_one t
  have h1 : |f t| ≤ 1 := by
    calc |f t| ≤ (1 - t ^ 2) ^ (7 / 4 : ℝ) := abs_f_le habs
      _ ≤ 1 ^ (7 / 4 : ℝ) := Real.rpow_le_rpow (le_of_lt hs) hs1 (by norm_num)
      _ = 1 := Real.one_rpow _
  nlinarith [sq_abs (f t), abs_nonneg (f t)]

lemma f₁_measurable : Measurable f₁ := by
  unfold f₁
  refine Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet ?_ measurable_const
  exact ((measurable_const.mul measurable_id).mul
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _))

lemma f₂_measurable : Measurable f₂ := by
  unfold f₂
  refine Measurable.ite (isOpen_lt continuous_abs continuous_const).measurableSet ?_ measurable_const
  exact (((measurable_const.mul (measurable_id.pow_const 2)).mul
    ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).sub
    (measurable_const.mul ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)))

lemma f₁_memLp : MemLp f₁ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq f₁_measurable.aestronglyMeasurable]
  refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (49 / 4 : ℝ))).mono'
    (f₁_measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs : |t| < 1 := abs_lt.mpr ht
  have hs := one_sub_sq_pos habs
  have hs1 := one_sub_sq_le_one t
  have h34 : (1 - t ^ 2) ^ (3 / 4 : ℝ) ≤ 1 := by
    calc (1 - t ^ 2) ^ (3 / 4 : ℝ) ≤ 1 ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hs) hs1 (by norm_num)
      _ = 1 := Real.one_rpow _
  have h1 : |f₁ t| ≤ 7 / 2 := (abs_f₁_le habs).trans (by nlinarith)
  nlinarith [sq_abs (f₁ t), abs_nonneg (f₁ t)]

lemma f₂_memLp : MemLp f₂ 2 (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
  rw [memLp_two_iff_integrable_sq f₂_measurable.aestronglyMeasurable]
  refine (integrableOn_dom_sq 9).mono' (f₂_measurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have habs : |t| < 1 := abs_lt.mpr ht
  have h1 := abs_f₂_le habs
  have hnn : 0 ≤ 9 * (1 - t ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have := Real.rpow_nonneg (le_of_lt (one_sub_sq_pos habs)) (-(1 / 4 : ℝ))
    positivity
  have := sq_le_sq' (by linarith [abs_nonneg (f₂ t)]) h1
  simpa [sq_abs] using this

/-- The counterexample `u = f ∘ e1` belongs to `H^2_0(ball 0 1)`. -/
lemma counterexample_inH20 :
    OMA.S_mo_327007.InH20 (Metric.ball (0 : E1) 1) (fun x => f (e1 x)) := by
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := bump_deriv_bound
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := bump_deriv2_bound
  refine ⟨fun x => (f₁ (e1 x)) • L₁, fun x => (f₂ (e1 x)) • L₂,
    fun k x => phi (epsSeq k) (e1 x), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact f_memLp.comp_measurePreserving e1_measurePreserving_restrict
  · exact memLp_smul_e1 f₁_memLp L₁
  · exact memLp_smul_e1 f₂_memLp L₂
  · intro k
    exact (phi_contDiff (epsSeq_pos k)).comp L₁.contDiff
  · intro k
    have hcs := phi_hasCompactSupport (epsSeq_pos k) (epsSeq_le k)
    exact hcs.comp_homeomorph e1.toHomeomorph
  · intro k
    have hts : tsupport (fun x : E1 => phi (epsSeq k) (e1 x)) = e1 ⁻¹' tsupport (phi (epsSeq k)) :=
      tsupport_comp_eq_preimage (phi (epsSeq k)) e1.toHomeomorph
    rw [hts, ← e1_preimage_Ioo]
    exact Set.preimage_mono (phi_tsupport_subset (epsSeq_pos k) (epsSeq_le k))
  · -- L^2 convergence of φ_k - u
    have h1d : Tendsto
        (fun k => eLpNorm (fun t => phi (epsSeq k) t - f t) 2
          (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
        atTop (nhds 0) := by
      refine tendsto_eLpNorm_two_zero (b := fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_ ?_
      · intro k
        exact ((phi_contDiff (epsSeq_pos k)).continuous.sub f_continuous).measurable
      · intro _ _; norm_num
      · intro k t ht; exact diff0_bound (abs_lt.mpr ht)
      · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
      · intro t ht
        have habs : |t| < 1 := abs_lt.mpr ht
        have hs : 0 < 1 - t ^ 2 := one_sub_sq_pos habs
        have hev : ∀ᶠ k in atTop, epsSeq k < (1 - t ^ 2) / 2 :=
          epsSeq_tendsto_zero.eventually (gt_mem_nhds (by linarith))
        filter_upwards [hev] with k hk
        have heq := (phi_eventually_eq_f (epsSeq_pos k) habs (by linarith)).eq_of_nhds
        linarith
    refine h1d.congr fun k => ?_
    exact (eLpNorm_comp_measurePreserving
      (((phi_contDiff (epsSeq_pos k)).continuous.sub f_continuous).measurable.aestronglyMeasurable)
      e1_measurePreserving_restrict).symm
  · -- L^2 convergence of D(φ_k) - u₁
    have h1d : Tendsto
        (fun k => eLpNorm (fun t => deriv (phi (epsSeq k)) t - f₁ t) 2
          (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
        atTop (nhds 0) := by
      refine tendsto_eLpNorm_two_zero (b := fun _ => 4 * M₁ + 7 / 2) ?_ ?_ ?_ ?_ ?_
      · intro k
        have h1 : ContDiff ℝ 1 (phi (epsSeq k)) :=
          (phi_contDiff (epsSeq_pos k)).of_le (WithTop.coe_le_coe.mpr le_top)
        exact (h1.continuous_deriv le_rfl).measurable.sub f₁_measurable
      · intro _ _; linarith
      · intro k t ht; exact diff1_bound (epsSeq_pos k) (abs_lt.mpr ht) hM₁_nn hM₁
      · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
      · intro t ht
        have habs : |t| < 1 := abs_lt.mpr ht
        have hs : 0 < 1 - t ^ 2 := one_sub_sq_pos habs
        have hev : ∀ᶠ k in atTop, epsSeq k < (1 - t ^ 2) / 2 :=
          epsSeq_tendsto_zero.eventually (gt_mem_nhds (by linarith))
        filter_upwards [hev] with k hk
        have heq := phi_eventually_eq_f (epsSeq_pos k) habs (by linarith)
        rw [heq.deriv_eq, (hasDerivAt_f habs).deriv, sub_self]
    have hsmul := eLpNorm_smul_tendsto_zero L₁ (fun k => by
      have h1 : ContDiff ℝ 1 (phi (epsSeq k)) :=
        (phi_contDiff (epsSeq_pos k)).of_le (WithTop.coe_le_coe.mpr le_top)
      exact (h1.continuous_deriv le_rfl).measurable.sub f₁_measurable) h1d
    refine hsmul.congr fun k => ?_
    congr 1
    ext x
    have h1 : ContDiff ℝ 1 (phi (epsSeq k)) :=
      (phi_contDiff (epsSeq_pos k)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hdiff : Differentiable ℝ (phi (epsSeq k)) := h1.differentiable one_ne_zero
    rw [fderiv_comp_e1 hdiff x, sub_smul]
  · -- L^2 convergence of D^2(φ_k) - u₂
    set C₂ := 32 * M₁ + 16 * M₂ + 9
    have h1d : Tendsto
        (fun k => eLpNorm (fun t => deriv (deriv (phi (epsSeq k))) t - f₂ t) 2
          (volume.restrict (Set.Ioo (-1 : ℝ) 1)))
        atTop (nhds 0) := by
      refine tendsto_eLpNorm_two_zero
        (b := fun t => C₂ * (1 - t ^ 2) ^ (-(1 / 4 : ℝ))) ?_ ?_ ?_ ?_ ?_
      · intro k
        have h2 : ContDiff ℝ 2 (phi (epsSeq k)) :=
          (phi_contDiff (epsSeq_pos k)).of_le (WithTop.coe_le_coe.mpr le_top)
        have h1' : ContDiff ℝ 1 (deriv (phi (epsSeq k))) := (contDiff_succ_iff_deriv.mp h2).2.2
        exact (h1'.continuous_deriv le_rfl).measurable.sub f₂_measurable
      · intro t ht
        have hs := one_sub_sq_pos (abs_lt.mpr ht)
        have := Real.rpow_nonneg (le_of_lt hs) (-(1 / 4 : ℝ))
        positivity
      · intro k t ht
        exact diff2_bound (epsSeq_pos k) (abs_lt.mpr ht) hM₁_nn hM₁ hM₂_nn hM₂
      · exact integrableOn_dom_sq C₂
      · intro t ht
        have habs : |t| < 1 := abs_lt.mpr ht
        have hs : 0 < 1 - t ^ 2 := one_sub_sq_pos habs
        have hev : ∀ᶠ k in atTop, epsSeq k < (1 - t ^ 2) / 2 :=
          epsSeq_tendsto_zero.eventually (gt_mem_nhds (by linarith))
        filter_upwards [hev] with k hk
        have hopen : IsOpen {x : ℝ | |x| < 1 ∧ 2 * epsSeq k < 1 - x ^ 2} :=
          (isOpen_lt continuous_abs continuous_const).inter
            (isOpen_lt continuous_const (continuous_const.sub (continuous_pow 2)))
        have hmem : {x : ℝ | |x| < 1 ∧ 2 * epsSeq k < 1 - x ^ 2} ∈ 𝓝 t :=
          hopen.mem_nhds ⟨habs, by linarith⟩
        have heq' : deriv (phi (epsSeq k)) =ᶠ[𝓝 t] f₁ := by
          filter_upwards [hmem] with x ⟨hx, hx2⟩
          rw [(phi_eventually_eq_f (epsSeq_pos k) hx hx2).deriv_eq, (hasDerivAt_f hx).deriv]
        rw [heq'.deriv_eq, (hasDerivAt_f₁ habs).deriv, sub_self]
    have hsmul := eLpNorm_smul_tendsto_zero L₂ (fun k => by
      have h2 : ContDiff ℝ 2 (phi (epsSeq k)) :=
        (phi_contDiff (epsSeq_pos k)).of_le (WithTop.coe_le_coe.mpr le_top)
      have h1' : ContDiff ℝ 1 (deriv (phi (epsSeq k))) := (contDiff_succ_iff_deriv.mp h2).2.2
      exact (h1'.continuous_deriv le_rfl).measurable.sub f₂_measurable) h1d
    refine hsmul.congr fun k => ?_
    congr 1
    ext x
    have h2 : ContDiff ℝ 2 (phi (epsSeq k)) :=
      (phi_contDiff (epsSeq_pos k)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hdiff : Differentiable ℝ (phi (epsSeq k)) := h2.differentiable (by norm_num)
    have hdiff' : Differentiable ℝ (deriv (phi (epsSeq k))) :=
      ((contDiff_succ_iff_deriv.mp h2).2.2).differentiable one_ne_zero
    rw [fderiv2_comp_e1 hdiff hdiff' x, sub_smul]

/-- Distance from `e1.symm t` (`0 < t < 1`) to `frontier (ball 0 1)` equals `1 - t`. -/
lemma infDist_frontier_ball {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Metric.infDist (e1.symm t) (frontier (Metric.ball (0 : E1) 1)) = 1 - t := by
  have h1mem : e1.symm 1 ∈ frontier (Metric.ball (0 : E1) 1) := by
    rw [frontier_ball (0 : E1) (by norm_num : (1 : ℝ) ≠ 0)]
    simp [e1.symm.norm_map]
  have hle : Metric.infDist (e1.symm t) (frontier (Metric.ball (0 : E1) 1)) ≤ 1 - t := by
    calc Metric.infDist (e1.symm t) (frontier (Metric.ball (0 : E1) 1))
        ≤ dist (e1.symm t) (e1.symm 1) := Metric.infDist_le_dist_of_mem h1mem
      _ = |t - 1| := by rw [e1.symm.isometry.dist_eq, Real.dist_eq]
      _ = 1 - t := by rw [abs_of_neg (by linarith)]; ring
  have hge : 1 - t ≤ Metric.infDist (e1.symm t) (frontier (Metric.ball (0 : E1) 1)) := by
    rw [Metric.le_infDist ⟨e1.symm 1, h1mem⟩]
    intro y hy
    rw [frontier_ball (0 : E1) (by norm_num : (1 : ℝ) ≠ 0), Metric.mem_sphere, dist_zero_right] at hy
    have htri : ‖y‖ ≤ ‖y - e1.symm t‖ + ‖e1.symm t‖ := norm_le_norm_sub_add y (e1.symm t)
    have hnorm : ‖e1.symm t‖ = t := by
      rw [e1.symm.norm_map, Real.norm_eq_abs, abs_of_pos ht0]
    rw [hy, hnorm] at htri
    rw [dist_comm, dist_eq_norm]
    linarith
  exact le_antisymm hle hge

end OMA.Disproof_mo_327007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327007.main) := by
  intro hmain
  have hΩ := hmain 1 le_rfl (Metric.ball (0 : OMA.Disproof_mo_327007.E1) 1)
    Metric.isOpen_ball Metric.isBounded_ball (convex_ball 0 1) (Metric.nonempty_ball.mpr zero_lt_one)
  have hu_cont : Continuous (fun x : OMA.Disproof_mo_327007.E1 =>
      OMA.Disproof_mo_327007.f (OMA.Disproof_mo_327007.e1 x)) :=
    OMA.Disproof_mo_327007.f_continuous.comp OMA.Disproof_mo_327007.e1.continuous
  obtain ⟨C, δ, hδ_pos, hbound⟩ := hΩ _ hu_cont OMA.Disproof_mo_327007.counterexample_inH20
  set M := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hCM : C ≤ M := le_max_left C 1
  set η := min (δ / 2) (min (1 / 2) (1 / (2 * M) ^ 4))
  have hη_pos : 0 < η := by
    apply lt_min (by linarith)
    apply lt_min (by norm_num)
    positivity
  have hη_lt_δ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_M : η ≤ 1 / (2 * M) ^ 4 := (min_le_right _ _).trans (min_le_right _ _)
  set t := 1 - η
  have ht0 : 0 < t := by linarith
  have ht1 : t < 1 := by linarith
  have hx_mem : OMA.Disproof_mo_327007.e1.symm t ∈ Metric.ball (0 : OMA.Disproof_mo_327007.E1) 1 := by
    rw [Metric.mem_ball, dist_zero_right, OMA.Disproof_mo_327007.e1.symm.norm_map,
      Real.norm_eq_abs, abs_of_pos ht0]
    exact ht1
  have hdist : Metric.infDist (OMA.Disproof_mo_327007.e1.symm t)
      (frontier (Metric.ball (0 : OMA.Disproof_mo_327007.E1) 1)) = η := by
    rw [OMA.Disproof_mo_327007.infDist_frontier_ball ht0 ht1]
    ring
  have hineq := hbound (OMA.Disproof_mo_327007.e1.symm t) hx_mem (by rwa [hdist])
  rw [hdist] at hineq
  have hval : OMA.Disproof_mo_327007.f (OMA.Disproof_mo_327007.e1 (OMA.Disproof_mo_327007.e1.symm t)) =
      (1 - t ^ 2) ^ (7 / 4 : ℝ) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact OMA.Disproof_mo_327007.f_eq_on_Ioo (by rw [abs_of_pos ht0]; exact ht1)
  rw [hval] at hineq
  have h1t : η ≤ 1 - t ^ 2 := by
    have : 1 - t ^ 2 = η * (2 - η) := by simp [t]; ring
    rw [this]
    nlinarith
  have hpow_ge : η ^ (7 / 4 : ℝ) ≤ (1 - t ^ 2) ^ (7 / 4 : ℝ) :=
    Real.rpow_le_rpow (le_of_lt hη_pos) h1t (by norm_num)
  have hcomb : η ^ (7 / 4 : ℝ) ≤ M * η ^ 2 := by
    have h1 : C * η ^ 2 ≤ M * η ^ 2 := by nlinarith [sq_nonneg η]
    linarith
  have hsplit : η ^ 2 = η ^ (7 / 4 : ℝ) * η ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hη_pos]
    norm_num
  rw [hsplit] at hcomb
  have hpos74 : 0 < η ^ (7 / 4 : ℝ) := Real.rpow_pos_of_pos hη_pos _
  have h1_le : 1 ≤ M * η ^ (1 / 4 : ℝ) := by
    nlinarith
  have hη14 : η ^ (1 / 4 : ℝ) ≤ 1 / (2 * M) := by
    calc η ^ (1 / 4 : ℝ)
        ≤ (1 / (2 * M) ^ 4) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (le_of_lt hη_pos) hη_le_M (by norm_num)
      _ = ((1 / (2 * M)) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          congr 1
          rw [show (1 / (2 * M)) ^ (4 : ℝ) = (1 / (2 * M)) ^ (4 : ℕ) by norm_cast]
          ring
      _ = (1 / (2 * M)) ^ ((4 : ℝ) * (1 / 4 : ℝ)) := by
          rw [← Real.rpow_mul (by positivity)]
      _ = 1 / (2 * M) := by norm_num
  have hcontra : M * η ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    calc M * η ^ (1 / 4 : ℝ) ≤ M * (1 / (2 * M)) := by gcongr
      _ = 1 / 2 := by field_simp
  linarith
