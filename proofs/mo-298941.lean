/-
SPDX-License-Identifier: Apache-2.0
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Formal statement by Evan Smith (@evnsnclr), statement commit 30cb44f33ccf2535bc3525ab0bf3c8e047dfee4b, based on the MathOverflow question by Mohan Swaminathan (https://mathoverflow.net/questions/298941).
Proof adapted from Evan Smith (@evnsnclr), lefttosolve2/open-math-agents PR #228386.
Source: https://github.com/evnsnclr/open-math-agents/blob/4c690d5d85fbfe91ecaccda25b0f05f8a89b635b/proofs/mo-298941.lean
Source commit: 4c690d5d85fbfe91ecaccda25b0f05f8a89b635b
Changes: added attribution, normalized line endings, and addressed Lean style warnings.
-/

import OMAStatements.S_mo_298941

/- Crux: For every pair of natural numbers d and r with 2 ≤ r, every compact
Hausdorff second countable complex d-manifold X, every Hausdorff second countable
complex d-manifold Y, every compact subset V of X, every holomorphic blow-up
π : Y → X along V of rank r, every frame index type κ, and every holomorphic
line bundle A on Y presenting the divisor ideal of π ⁻¹' V, there exists a
family ψ : κ → Y → ℝ of weights smooth on the frame domains. For every pair
i, j : κ and every y ∈ A.U i ∩ A.U j,
ψ i y = ψ j y - Real.log (‖A.g i j y‖ ^ 2). For every i : κ, every y ∈ A.U i,
and every nonzero v : Coordinates d in the kernel of the complex derivative
of π expressed in the canonical charts at y and π y, the Levi form
of ψ i in the chart at y is strictly positive in direction v. -/

open Set Filter Function OMA.S_mo_298941
open scoped Manifold Topology ContDiff InnerProductSpace BigOperators

private theorem secondAlong {d : ℕ} {f : Coordinates d → ℝ} {p : Coordinates d}
    (hf : ContDiffAt ℝ 2 f p) (v : Coordinates d) :
    iteratedDeriv 2 (fun t : ℝ => f (p + t • v)) 0 = iteratedFDeriv ℝ 2 f p ![v, v] := by
  let L : ℝ →L[ℝ] Coordinates d := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let c : ℝ → Coordinates d := fun t => p + L t
  have hLp (t : ℝ) : L t = t • v := rfl
  have hc (t : ℝ) : HasDerivAt c v t := by
    simpa [c, hLp] using (L.hasFDerivAt.const_add p (x := t)).hasDerivAt
  have hcD : deriv c = fun _ => v := funext fun t => (hc t).deriv
  have hc0 : c 0 = p := by simp [c]
  have hc2 : iteratedDeriv 2 c 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hcD]
    simp
  have hcc : ContDiffAt ℝ 2 c 0 := by dsimp [c]; fun_prop
  have hfc : ContDiffAt ℝ 2 f (c 0) := hc0 ▸ hf
  change iteratedDeriv 2 (f ∘ c) 0 = _
  rw [iteratedDeriv_vcomp_two hfc hcc, hcD, hc0, hc2, map_zero, add_zero]
  congr 1
  ext i
  fin_cases i <;> rfl

private theorem secondLogQuadratic (a b c : ℝ) (ha : a ≠ 0) :
    iteratedDeriv 2 (fun t : ℝ => Real.log (a + b * t + c * t ^ 2)) 0 =
      -(a ^ 2)⁻¹ * b ^ 2 + a⁻¹ * (2 * c) := by
  let q : ℝ → ℝ := fun t => a + b * t + c * t ^ 2
  have hq (t : ℝ) : HasDerivAt q (b + c * (2 * t)) t := by
    simpa [q] using (((hasDerivAt_id t).const_mul b).const_add a).fun_add
      (((hasDerivAt_id t).pow 2).const_mul c)
  have hqD : deriv q = fun t => b + c * (2 * t) := funext fun t => (hq t).deriv
  have hq2 : iteratedDeriv 2 q 0 = 2 * c := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hqD]
    have hd := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul c).const_add b).deriv
    simp [mul_comm] at hd ⊢
  have hq0 : q 0 = a := by simp [q]
  have hqC : ContDiffAt ℝ 2 q 0 := by dsimp [q]; fun_prop
  have hlog : ContDiffAt ℝ 2 Real.log (q 0) := Real.contDiffAt_log.2 (hq0 ▸ ha)
  have hlog2 : iteratedDeriv 2 Real.log a = -(a ^ 2)⁻¹ := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log']
    exact (hasDerivAt_inv ha).deriv
  change iteratedDeriv 2 (Real.log ∘ q) 0 = _
  rw [iteratedDeriv_comp_two hlog hqC, hq0, hq2, hqD, Real.deriv_log, hlog2]
  simp

private theorem affineLevi {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : Coordinates d →L[ℂ] F) (p v : Coordinates d) (hv : T v ≠ 0) :
    0 < levi (fun w => Real.log (1 + ‖T w‖ ^ 2)) p v := by
  let φ : Coordinates d → ℝ := fun w => Real.log (1 + ‖T w‖ ^ 2)
  let a : ℝ := 1 + ‖T p‖ ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hφ : ContDiffAt ℝ 2 φ p :=
    (contDiffAt_const.add (((T.restrictScalars ℝ).contDiff.contDiffAt).norm_sq ℂ)).log ha.ne'
  have hquad (u : Coordinates d) (t : ℝ) :
      φ (p + t • u) = Real.log
        (a + (2 * (⟪T p, T u⟫_ℂ).re) * t + ‖T u‖ ^ 2 * t ^ 2) := by
    have hm : T (p + t • u) = T p + t • T u :=
      map_add (T.restrictScalars ℝ) p (t • u) |>.trans (congrArg (T p + ·) ((T.restrictScalars ℝ).map_smul t u))
    unfold φ
    congr 1
    rw [hm, norm_add_sq (𝕜 := ℂ), show t • T u = (t : ℂ) • T u from rfl,
      inner_smul_right, norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    change 1 + (‖T p‖ ^ 2 + 2 * (↑t * ⟪T p, T u⟫_ℂ).re + _) = _
    rw [Complex.re_ofReal_mul]
    dsimp [a]
    ring
  have hcalc (u : Coordinates d) :
      iteratedFDeriv ℝ 2 φ p ![u, u] =
        -(a ^ 2)⁻¹ * (2 * (⟪T p, T u⟫_ℂ).re) ^ 2 + a⁻¹ * (2 * ‖T u‖ ^ 2) := by
    rw [← secondAlong hφ]
    simp_rw [hquad]
    exact secondLogQuadratic _ _ _ ha.ne'
  change 0 < iteratedFDeriv ℝ 2 φ p ![v, v] +
    iteratedFDeriv ℝ 2 φ p ![Complex.I • v, Complex.I • v]
  rw [hcalc, hcalc, map_smul, inner_smul_right, Complex.I_mul_re, norm_smul, Complex.norm_I, one_mul]
  have hcs := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) (T p) (T v)) 2
  rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hcs
  have hv' : 0 < ‖T v‖ ^ 2 := by positivity
  have hnum : 0 < a * ‖T v‖ ^ 2 -
      ((⟪T p, T v⟫_ℂ).re ^ 2 + (⟪T p, T v⟫_ℂ).im ^ 2) := by
    dsimp [a]
    nlinarith only [hcs, hv']
  have heq :
      -(a ^ 2)⁻¹ * (2 * (⟪T p, T v⟫_ℂ).re) ^ 2 + a⁻¹ * (2 * ‖T v‖ ^ 2) +
      (-(a ^ 2)⁻¹ * (2 * -(⟪T p, T v⟫_ℂ).im) ^ 2 + a⁻¹ * (2 * ‖T v‖ ^ 2)) =
      4 * (a * ‖T v‖ ^ 2 -
        ((⟪T p, T v⟫_ℂ).re ^ 2 + (⟪T p, T v⟫_ℂ).im ^ 2)) / a ^ 2 := by
    field_simp
    ring
  rw [heq]
  positivity

private theorem eventually_positive_on_compact {Z : Type*} [TopologicalSpace Z]
    {K : Set Z} (hK : IsCompact K) {a b : Z → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hn : ∀ p ∈ K, 0 ≤ a p) (hz : ∀ p ∈ K, a p = 0 → 0 < b p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p ∈ K, 0 < (n : ℝ) * a p + b p := by
  classical
  let U : ℕ → Set Z := fun n => {p | 0 < (n : ℝ) * a p + b p}
  have hU (n : ℕ) : IsOpen (U n) := isOpen_lt continuous_const ((continuous_const.mul ha).add hb)
  have hcover : K ⊆ ⋃ n, U n := by
    intro p hp
    apply mem_iUnion.2
    rcases (hn p hp).eq_or_lt with h | h
    · exact ⟨0, by simpa [U] using hz p hp h.symm⟩
    · obtain ⟨n, h'⟩ := exists_nat_gt (-b p / a p)
      exact ⟨n, by simpa [U] using (neg_lt_iff_pos_add.1 ((div_lt_iff₀ h).1 h'))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨s.sup id, fun n hnN p hp => ?_⟩
  obtain ⟨k, hk, hpU⟩ := mem_iUnion₂.1 (hs hp)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.le_sup (f := id) hk).trans hnN
  exact (show 0 < (k : ℝ) * a p + b p from hpU).trans_le
    (add_le_add_left (mul_le_mul_of_nonneg_right hkn (hn p hp)) _)

private theorem hessian_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : E} {g : E → F} {f : F → G}
    (hf : ContDiffAt ℝ 2 f (g p)) (hg : ContDiffAt ℝ 2 g p) (u v : E) :
    iteratedFDeriv ℝ 2 (f ∘ g) p ![u, v] =
      iteratedFDeriv ℝ 2 f (g p) ![fderiv ℝ g p u, fderiv ℝ g p v] +
        fderiv ℝ f (g p) (iteratedFDeriv ℝ 2 g p ![u, v]) := by
  have hd : fderiv ℝ (f ∘ g) =ᶠ[𝓝 p] fun z => (fderiv ℝ f (g z)).comp (fderiv ℝ g z) := by
    have hfe : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 2 f (g z) :=
      hg.continuousAt (hf.eventually (by decide))
    filter_upwards [hfe, hg.eventually (by decide)] with z hfz hgz
    exact fderiv_comp z (hfz.differentiableAt (by decide)) (hgz.differentiableAt (by decide))
  have hA := ((hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt.comp
    p (hg.differentiableAt (by decide)).hasFDerivAt
  have hB := ((hg.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
  rw [iteratedFDeriv_two_apply, hd.fderiv_eq]
  change fderiv ℝ (fun z => (fderiv ℝ f ∘ g) z ∘L fderiv ℝ g z) p u v = _
  rw [(hA.clm_comp hB).fderiv]
  simp [iteratedFDeriv_two_apply, ContinuousLinearMap.compL_apply, add_comm]

private theorem complex_hessian_restrict {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {p : E} {g : E → F} (hg : AnalyticAt ℂ g p) (u v : E) :
    iteratedFDeriv ℝ 2 g p ![u, v] = iteratedFDeriv ℂ 2 g p ![u, v] := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ
  have hd : fderiv ℝ g =ᶠ[𝓝 p] R ∘ fderiv ℂ g := by
    filter_upwards [hg.eventually_analyticAt] with z hgz
    exact hgz.differentiableAt.fderiv_restrictScalars ℝ
  have hA := (((hg.contDiffAt (n := 2)).fderiv_right (m := 1) (by decide)).differentiableAt
    (by decide)).hasFDerivAt.restrictScalars ℝ
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hd.fderiv_eq,
    (R.hasFDerivAt.comp p hA).fderiv]
  rfl

private theorem complex_hessian_cancel {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {p : E} {g : E → F} (hg : AnalyticAt ℂ g p) (v : E) :
    iteratedFDeriv ℝ 2 g p ![v, v] + iteratedFDeriv ℝ 2 g p ![Complex.I • v, Complex.I • v] = 0 := by
  rw [complex_hessian_restrict hg, complex_hessian_restrict hg]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
    smul_apply, smul_smul, Complex.I_mul_I, neg_smul, one_smul, add_neg_cancel]

private theorem levi_comp {d k : ℕ} {p : Coordinates d} {g : Coordinates d → Coordinates k}
    {f : Coordinates k → ℝ} (hf : ContDiffAt ℝ 2 f (g p)) (hg : AnalyticAt ℂ g p)
    (v : Coordinates d) :
    levi (f ∘ g) p v = levi f (g p) (fderiv ℂ g p v) := by
  have hD := hg.differentiableAt.fderiv_restrictScalars ℝ
  have hsm : fderiv ℂ g p (Complex.I • v) = Complex.I • fderiv ℂ g p v := map_smul _ _ _
  unfold levi
  rw [hessian_comp hf hg.restrictScalars.contDiffAt, hessian_comp hf hg.restrictScalars.contDiffAt]
  simp only [hD, ContinuousLinearMap.coe_restrictScalars', hsm]
  rw [add_add_add_comm, ← (fderiv ℝ f (g p)).map_add, complex_hessian_cancel hg, map_zero, add_zero]

private theorem continuous_blowDown {d r : ℕ} (j : NormalIndex d r) :
    Continuous (blowDown j) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < r ∧ i ≠ j.val
  · have hfun : (fun w => blowDown j w i) = fun w => w j.val * w i :=
      funext fun _ => if_pos hi
    rw [hfun]
    exact (continuous_apply (A := fun _ : Fin d => ℂ) j.val).mul (continuous_apply i)
  · have hfun : (fun w => blowDown j w i) = fun w => w i :=
      funext fun _ => if_neg hi
    rw [hfun]
    exact continuous_apply i

private theorem isCompact_preimage_adapted {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates d) X] [ChartedSpace (Coordinates d) Y]
    {π : Y → X} {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (h : IsLocalBlowUp π e b) {K : Set X} (hK : IsCompact K) (hKe : K ⊆ e.source) :
    IsCompact (π ⁻¹' K) := by
  classical
  have heK : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
  obtain ⟨R, hR⟩ := heK.isBounded.subset_closedBall 0
  let C : NormalIndex d r → Set (Coordinates d) :=
    fun j => Metric.closedBall 0 (max R 1) ∩ blowDown j ⁻¹' (e '' K)
  have hCt (j : NormalIndex d r) : C j ⊆ (b j).target := by
    rintro w ⟨_, hz⟩
    rw [(h.2.1 j).2.1]
    obtain ⟨z, hzK, heq⟩ := hz
    exact show blowDown j w ∈ e.target from heq ▸ e.map_source (hKe hzK)
  have hCc (j : NormalIndex d r) : IsCompact (C j) :=
    (isCompact_closedBall _ _).inter_right (heK.isClosed.preimage (continuous_blowDown j))
  have hsources (j : NormalIndex d r) : (b j).source ⊆ π ⁻¹' e.source := by
    intro y hy
    rw [← h.1]
    exact mem_iUnion.2 ⟨j, hy⟩
  have heq : π ⁻¹' K = ⋃ j, (b j).symm '' C j := by
    ext y
    constructor
    · intro hy
      have hyU : y ∈ ⋃ j, (b j).source := h.1.symm ▸ (hKe hy : y ∈ π ⁻¹' e.source)
      obtain ⟨j, hyj⟩ := mem_iUnion.1 hyU
      have huniv : (Finset.univ : Finset (NormalIndex d r)).Nonempty := ⟨j, Finset.mem_univ _⟩
      obtain ⟨k, _, hk⟩ :=
        Finset.exists_max_image Finset.univ (fun k => ‖direction j (b j y) k‖) huniv
      have hkone : 1 ≤ ‖direction j (b j y) k‖ := by
        calc
          1 = ‖direction j (b j y) j‖ := by simp [direction]
          _ ≤ _ := hk j (Finset.mem_univ j)
      have hknz : direction j (b j y) k ≠ 0 := by
        intro hzero
        exact (not_le_of_gt zero_lt_one) (by simpa only [hzero, norm_zero] using hkone)
      have hyk : y ∈ (b k).source := ((h.2.2 j k y hyj).1).2 hknz
      have hew := (h.2.1 k).2.2 y hyk
      have hbnd : ‖e (π y)‖ ≤ R := by
        have hmem : e (π y) ∈ e '' K := ⟨π y, hy, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
      refine mem_iUnion.2 ⟨k, b k y, ⟨?_, ⟨π y, hy, hew⟩⟩, (b k).left_inv hyk⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right R 1))).2
      intro i
      by_cases hi : i.val < r ∧ i ≠ k.val
      · let l : NormalIndex d r := ⟨i, hi.1⟩
        have hlk : l ≠ k := fun h' => hi.2 (congrArg Subtype.val h')
        have hdir := (h.2.2 j k y hyj).2 hyk l
        rw [direction, if_neg hlk] at hdir
        have hnorm := congrArg norm hdir
        rw [norm_mul] at hnorm
        have hle : ‖b k y i‖ ≤ 1 := by
          apply (mul_le_mul_iff_right₀ (lt_of_lt_of_le zero_lt_one hkone)).mp
          simpa [l, mul_comm, hnorm] using hk l (Finset.mem_univ l)
        exact hle.trans (le_max_right _ _)
      · have hiE : e (π y) i = b k y i := by simpa [blowDown, hi] using congrFun hew i
        rw [← hiE]
        exact ((norm_le_pi_norm _ _).trans hbnd).trans (le_max_left _ _)
    · intro hy
      obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.1 hy
      have hwt := hCt j hw
      have hys := (b j).map_target hwt
      have hπ : π ((b j).symm w) ∈ e.source := hsources j hys
      obtain ⟨z, hz, hez⟩ := hw.2
      have hformula := (h.2.1 j).2.2 _ hys
      rw [(b j).right_inv hwt, ← hez] at hformula
      exact show π ((b j).symm w) ∈ K from (e.injOn hπ (hKe hz) hformula).symm ▸ hz
  rw [heq]
  exact isCompact_iUnion fun j =>
    (hCc j).image_of_continuousOn ((b j).continuousOn_symm.mono (hCt j))

private theorem compactSpace_blowUp {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates d) X] [ChartedSpace (Coordinates d) Y]
    {π : Y → X} {V : Set X} (hV : IsCompact V) (hπ : IsBlowUp (d := d) V r π) :
    CompactSpace Y := by
  classical
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Coordinates d) X
  have hlocal (x : X) : ∃ K : Set X, x ∈ interior K ∧ IsCompact (π ⁻¹' K) := by
    by_cases hx : x ∈ V
    · obtain ⟨_, e, hxe, _, _, b, hb⟩ := hπ.atCenter x hx
      obtain ⟨K, hK, hxK, hKe⟩ := exists_compact_subset e.open_source hxe
      exact ⟨K, hxK, isCompact_preimage_adapted hb hK hKe⟩
    · obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset hV.isClosed.isOpen_compl hx
      obtain ⟨f, hf, hf₁, hf₂⟩ := hπ.offCenter
      have himage : π ⁻¹' K = f '' K := by
        ext y
        constructor
        · exact fun hy => ⟨π y, hy, hf₂ y (hKV hy)⟩
        · rintro ⟨z, hz, rfl⟩
          exact show π (f z) ∈ K from (hf₁ z (hKV hz)).symm ▸ hz
      exact ⟨K, hxK, himage ▸ hK.image_of_continuousOn (hf.continuousOn.mono hKV)⟩
  choose K hxK hK using hlocal
  have hcov : (univ : Set X) ⊆ ⋃ x, interior (K x) := fun x _ => mem_iUnion.2 ⟨x, hxK x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior) hcov
  refine ⟨?_⟩
  have heq : (univ : Set Y) = ⋃ x ∈ s, π ⁻¹' K x := by
    refine univ_subset_iff.1 (fun y _ => ?_) |>.symm
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hs (mem_univ (π y)))
    exact mem_iUnion₂.2 ⟨x, hxs, show π y ∈ K x from interior_subset hyx⟩
  rw [heq]
  exact s.isCompact_biUnion fun x _ => hK x

private theorem hasFDerivAt_blowDown_apply {d r : ℕ} (j : NormalIndex d r)
    (w : Coordinates d) (i : Fin d) :
    HasFDerivAt (fun z => blowDown j z i)
      (if i.val < r ∧ i ≠ j.val then
        w j.val • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i + w i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j.val
      else ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i) w := by
  by_cases hi : i.val < r ∧ i ≠ j.val
  · have hfun : (fun w => blowDown j w i) = fun w => w j.val * w i :=
      funext fun _ => if_pos hi
    rw [hfun, if_pos hi]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j.val).hasFDerivAt.mul
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt
  · have hfun : (fun w => blowDown j w i) = fun w => w i :=
      funext fun _ => if_neg hi
    rw [hfun, if_neg hi]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt

private theorem fderiv_blowDown_apply {d r : ℕ} (j : NormalIndex d r)
    (w v : Coordinates d) (i : Fin d) :
    fderiv ℂ (blowDown j) w v i =
      if i.val < r ∧ i ≠ j.val then w j.val * v i + w i * v j.val else v i := by
  have hd : DifferentiableAt ℂ (blowDown j) w :=
    differentiableAt_pi.2 fun i => (hasFDerivAt_blowDown_apply j w i).differentiableAt
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).hasFDerivAt.comp w hd.hasFDerivAt).fderiv
  change fderiv ℂ (fun z => blowDown j z i) w =
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).comp (fderiv ℂ (blowDown j) w) at h
  rw [(hasFDerivAt_blowDown_apply j w i).fderiv] at h
  have hv := congrArg (fun (L : Coordinates d →L[ℂ] ℂ) => L v) h
  by_cases hi : i.val < r ∧ i ≠ j.val
  · simpa [hi, ContinuousLinearMap.proj_apply] using hv.symm
  · simpa [hi, ContinuousLinearMap.proj_apply] using hv.symm

private theorem blowDown_kernel {d r : ℕ} (j : NormalIndex d r)
    (w v : Coordinates d) (h : fderiv ℂ (blowDown j) w v = 0) :
    v j.val = 0 ∧ (∀ i : Fin d, r ≤ i.val → v i = 0) ∧ (w j.val ≠ 0 → v = 0) := by
  have hj : v j.val = 0 := by
    have := congrFun h j.val
    simpa [fderiv_blowDown_apply] using this
  have hf (i : Fin d) (hi : r ≤ i.val) : v i = 0 := by
    have := congrFun h i
    simpa [fderiv_blowDown_apply, Nat.not_lt_of_ge hi] using this
  refine ⟨hj, hf, fun hw => ?_⟩
  ext i
  have hi := congrFun h i
  by_cases hp : i.val < r ∧ i ≠ j.val
  · simpa [fderiv_blowDown_apply, hp, hj, hw] using hi
  · simpa [fderiv_blowDown_apply, hp] using hi

private theorem blowDown_constant_along_kernel {d r : ℕ} (j : NormalIndex d r)
    (w v : Coordinates d) (hw : w j.val = 0)
    (hv : fderiv ℂ (blowDown j) w v = 0) (z : ℂ) :
    blowDown j (w + z • v) = blowDown j w := by
  obtain ⟨hj, hf, _⟩ := blowDown_kernel j w v hv
  funext i
  by_cases hi : i.val < r ∧ i ≠ j.val
  · simp [blowDown, hi, hw, hj, Pi.add_apply]
  · have hi' : i = j.val ∨ r ≤ i.val := by
      rcases eq_or_ne i j.val with h | h
      · exact Or.inl h
      · exact Or.inr (Nat.le_of_not_lt (fun h' => hi ⟨h', h⟩))
    have hvi : v i = 0 := hi'.elim (fun h => h ▸ hj) (hf i)
    simp [blowDown, hi, hvi, Pi.add_apply]

private theorem hyperplane_fderiv {d : ℕ} {p : Coordinates d} {f : Coordinates d → ℂ}
    (j : Fin d) (hp : p j = 0) (hf : DifferentiableAt ℂ f p)
    (hzero : ∀ᶠ z in 𝓝 p, z j = 0 → f z = 0) (v : Coordinates d) :
    fderiv ℂ f p v = v j * fderiv ℂ f p (Pi.single j 1) := by
  let H : ℂ →L[ℂ] Coordinates d := (ContinuousLinearMap.id ℂ ℂ).smulRight
    (v - v j • Pi.single j 1)
  let c : ℂ → Coordinates d := fun t => p + H t
  have hc0 : c 0 = p := by simp [c]
  have hH (t : ℂ) : H t = t • (v - v j • Pi.single j 1) := rfl
  have hcj (t : ℂ) : c t j = 0 := by simp [c, hH, Pi.add_apply, hp]
  have hc : HasDerivAt c (v - v j • Pi.single j 1) 0 := by
    simpa [c, hH] using (H.hasFDerivAt.const_add p (x := (0 : ℂ))).hasDerivAt
  have hfc : HasFDerivAt f (fderiv ℂ f p) (c 0) := hc0 ▸ hf.hasFDerivAt
  have hcomp := hfc.comp_hasDerivAt 0 hc
  have heq : (f ∘ c) =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have ht : Tendsto c (𝓝 0) (𝓝 p) := hc0 ▸ hc.continuousAt
    have hz : ∀ᶠ t in 𝓝 0, c t j = 0 → f (c t) = 0 := ht hzero
    filter_upwards [hz] with t ht'
    exact ht' (hcj t)
  have hz : fderiv ℂ f p (v - v j • Pi.single j 1) = 0 := by
    rw [← hcomp.deriv, heq.deriv_eq, deriv_zero]
    rfl
  rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz

private noncomputable abbrev realModel (d : ℕ) := 𝓘(ℝ, Coordinates d)

private theorem holomorphic_chartAt {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M] (p : M) :
    IsHolomorphicChart (chartAt (Coordinates d) p) :=
  ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩

private theorem analytic_coordinates {d k : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [TopologicalSpace N] [ChartedSpace (Coordinates k) N]
    {e : OpenPartialHomeomorph M (Coordinates d)} {b : OpenPartialHomeomorph N (Coordinates k)}
    (he : IsHolomorphicChart e) (hb : IsHolomorphicChart b)
    {f : M → N} {p : M} (hf : ContMDiffAt (complexModel d) (complexModel k) ω f p)
    (hp : p ∈ e.source) (hfp : f p ∈ b.source) :
    AnalyticAt ℂ (b ∘ f ∘ e.symm) (e p) := by
  have h1 := he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))
  have h2 := hb.1.contMDiffAt (b.open_source.mem_nhds hfp)
  exact ((h2.comp_of_eq (hf.comp_of_eq h1 (e.left_inv hp))
    (congrArg f (e.left_inv hp))).contDiffAt).analyticAt

private theorem analytic_in_chart {d : ℕ} {M F : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {e : OpenPartialHomeomorph M (Coordinates d)} (he : IsHolomorphicChart e)
    {f : M → F} {p : M} (hf : ContMDiffAt (complexModel d) 𝓘(ℂ, F) ω f p)
    (hp : p ∈ e.source) : AnalyticAt ℂ (f ∘ e.symm) (e p) :=
  ((hf.comp_of_eq (he.2.contMDiffAt (e.open_target.mem_nhds (e.map_source hp)))
    (e.left_inv hp)).contDiffAt).analyticAt

private theorem real_manifold {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M] :
    IsManifold (realModel d) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e b he hb w hw
  have hsrc : w ∈ (e.symm ≫ₕ b).source := hw.1
  rw [OpenPartialHomeomorph.trans_source] at hsrc
  obtain ⟨hwt, hwb⟩ := hsrc
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas
    (I := complexModel d) (n := ω) (IsManifold.subset_maximalAtlas he)).contMDiffAt
    (e.open_target.mem_nhds hwt)
  have h2 := (contMDiffOn_of_mem_maximalAtlas
    (I := complexModel d) (n := ω) (IsManifold.subset_maximalAtlas hb)).contMDiffAt
    (b.open_source.mem_nhds hwb)
  have ha : AnalyticAt ℂ (b ∘ e.symm) w := (h2.comp w h1).contDiffAt.analyticAt
  exact ha.restrictScalars.contDiffAt.contDiffWithinAt

private theorem real_smooth_of_in_chart {d : ℕ} {M F : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (realModel d) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {p : M}
    (hf : ContDiffAt ℝ ∞ (f ∘ (chartAt (Coordinates d) p).symm) (chartAt (Coordinates d) p p)) :
    ContMDiffAt (realModel d) 𝓘(ℝ, F) ∞ f p := by
  let e := chartAt (Coordinates d) p
  have hs : p ∈ e.source := mem_chart_source _ _
  have he : ContMDiffAt (realModel d) (realModel d) ∞ e p :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hs)
  apply (hf.contMDiffAt.comp p he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hs] with q hq
  exact congrArg f (e.left_inv hq).symm

private theorem smooth_real_of_holomorphic_scalar {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (complexModel d) ω M] [IsManifold (realModel d) ∞ M]
    {f : M → ℂ} {p : M} (hf : ContMDiffAt (complexModel d) 𝓘(ℂ) ω f p) :
    ContMDiffAt (realModel d) 𝓘(ℝ, ℂ) ∞ f p :=
  real_smooth_of_in_chart
    ((analytic_in_chart (holomorphic_chartAt p) hf (mem_chart_source _ _)).restrictScalars.contDiffAt)

private theorem smooth_real_of_holomorphic {d k : ℕ} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    [TopologicalSpace N] [ChartedSpace (Coordinates k) N]
    [IsManifold (complexModel d) ω M] [IsManifold (realModel d) ∞ M]
    [IsManifold (complexModel k) ω N] [IsManifold (realModel k) ∞ N]
    {f : M → N} {p : M} (hf : ContMDiffAt (complexModel d) (complexModel k) ω f p) :
    ContMDiffAt (realModel d) (realModel k) ∞ f p := by
  let b := chartAt (Coordinates k) (f p)
  have hfp : f p ∈ b.source := mem_chart_source _ _
  have he : ContMDiffAt (realModel d) (realModel k) ∞ (b ∘ f) p :=
    real_smooth_of_in_chart ((analytic_coordinates (holomorphic_chartAt p) (holomorphic_chartAt (f p))
      hf (mem_chart_source _ _) hfp).restrictScalars.contDiffAt)
  have hb : ContMDiffAt (realModel k) (realModel k) ∞ b.symm (b (f p)) :=
    contMDiffOn_chart_symm.contMDiffAt (b.open_target.mem_nhds (b.map_source hfp))
  apply (hb.comp p he).congr_of_eventuallyEq
  have hnb : ∀ᶠ q in 𝓝 p, f q ∈ b.source := hf.continuousAt (b.open_source.mem_nhds hfp)
  filter_upwards [hnb] with q hq
  exact (b.left_inv hq).symm

private theorem levi_congr {d : ℕ} {f g : Coordinates d → ℝ} {p v : Coordinates d}
    (h : f =ᶠ[𝓝 p] g) : levi f p v = levi g p v := by
  simp only [levi, (h.iteratedFDeriv ℝ 2).self_of_nhds]

private theorem levi_add {d : ℕ} {f g : Coordinates d → ℝ} {p v : Coordinates d}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    levi (fun w => f w + g w) p v = levi f p v + levi g p v := by
  simp only [levi, fun_iteratedFDeriv_add_apply hf hg, add_apply]
  ring

private theorem levi_sub {d : ℕ} {f g : Coordinates d → ℝ} {p v : Coordinates d}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    levi (fun w => f w - g w) p v = levi f p v - levi g p v := by
  simp only [levi, fun_iteratedFDeriv_sub_apply hf hg, sub_apply]
  ring

private theorem levi_scale {d : ℕ} {f : Coordinates d → ℝ} {p v : Coordinates d}
    (hf : ContDiffAt ℝ 2 f p) (c : ℝ) :
    levi (fun w => c * f w) p v = c * levi f p v := by
  have h : iteratedFDeriv ℝ 2 (fun w => c * f w) p = c • iteratedFDeriv ℝ 2 f p :=
    iteratedFDeriv_const_smul_apply (a := c) hf
  simp only [levi, h,
    smul_apply, smul_eq_mul, mul_add]

private theorem levi_zero {d : ℕ} (f : Coordinates d → ℝ) (p : Coordinates d) :
    levi f p 0 = 0 := by
  have H (D : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Coordinates d) ℝ) :
      D ![0, 0] = 0 := D.map_coord_zero 0 rfl
  rw [levi, smul_zero, H, add_zero]

private theorem levi_const {d : ℕ} (c : ℝ) (p v : Coordinates d) :
    levi (fun _ => c) p v = 0 := by
  simp [levi, iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]

private theorem levi_smul_direction {d : ℕ} (f : Coordinates d → ℝ)
    (p v : Coordinates d) (t : ℝ) :
    levi f p (t • v) = t ^ 2 * levi f p v := by
  have eq (u : Coordinates d) : ![t • u, t • u] = fun _ : Fin 2 => t • u := by
    ext i
    fin_cases i <;> rfl
  have eq' (u : Coordinates d) : ![u, u] = fun _ : Fin 2 => u := by
    ext i
    fin_cases i <;> rfl
  rw [levi, levi, smul_comm Complex.I]
  simp only [eq, eq', ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add]

private theorem contDiffAt_log_norm_sq {d : ℕ} {p : Coordinates d} {g : Coordinates d → ℂ}
    (hg : AnalyticAt ℂ g p) (hnz : g p ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => Real.log (‖g w‖ ^ 2)) p :=
  (hg.restrictScalars.contDiffAt.norm_sq ℂ).log (by positivity)

private theorem levi_log_norm_sq {d : ℕ} {p v : Coordinates d} {g : Coordinates d → ℂ}
    (hg : AnalyticAt ℂ g p) (hnz : g p ≠ 0) :
    levi (fun w => Real.log (‖g w‖ ^ 2)) p v = 0 := by
  let h : Coordinates d → ℂ := fun w => g w / g p
  have hh : AnalyticAt ℂ h p := hg.div analyticAt_const hnz
  have hp : h p = 1 := div_self hnz
  let k := Complex.log ∘ h
  have hk : AnalyticAt ℂ k p := (analyticAt_clog (hp.symm ▸ Complex.one_mem_slitPlane)).comp hh
  have hEq : (fun w => Real.log (‖g w‖ ^ 2)) =ᶠ[𝓝 p]
      (fun w => Real.log (‖g p‖ ^ 2) + 2 * (k w).re) := by
    filter_upwards [hg.continuousAt.eventually_ne hnz] with w hw
    rw [Real.log_pow, Real.log_pow, show (k w).re = Real.log ‖h w‖ from Complex.log_re _,
      show ‖h w‖ = ‖g w‖ / ‖g p‖ from norm_div _ _,
      Real.log_div (norm_ne_zero_iff.2 hw) (norm_ne_zero_iff.2 hnz)]
    ring
  have hr : ContDiffAt ℝ 2 (fun w => (k w).re) p :=
    Complex.reCLM.contDiff.contDiffAt.comp p hk.restrictScalars.contDiffAt
  rw [levi_congr hEq, levi_add contDiffAt_const (contDiffAt_const.mul hr),
    levi_const, zero_add, levi_scale hr]
  have hRe (u : Coordinates d) :
      iteratedFDeriv ℝ 2 (fun w => (k w).re) p ![u, u] =
        Complex.reCLM (iteratedFDeriv ℝ 2 k p ![u, u]) := by
    change iteratedFDeriv ℝ 2 ((Complex.reCLM : ℂ → ℝ) ∘ k) p ![u, u] = _
    rw [hessian_comp Complex.reCLM.contDiff.contDiffAt hk.restrictScalars.contDiffAt]
    simp [iteratedFDeriv_two_apply,
      show fderiv ℝ (Complex.reCLM : ℂ → ℝ) = fun _ => Complex.reCLM from
        funext fun _ => Complex.reCLM.fderiv]
  rw [levi, hRe, hRe, ← Complex.reCLM.map_add, complex_hessian_cancel hk, map_zero, mul_zero]

private theorem levi_eq_of_line {d : ℕ} {f g : Coordinates d → ℝ} {p v : Coordinates d}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p)
    (h : (fun z : ℂ => f (p + z • v)) =ᶠ[𝓝 0] (fun z : ℂ => g (p + z • v))) :
    levi f p v = levi g p v := by
  have he (z : ℂ) : (fun t : ℝ => f (p + (t : ℂ) • (z • v))) =ᶠ[𝓝 0]
      (fun t : ℝ => g (p + (t : ℂ) • (z • v))) := by
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * z) 0 :=
      Complex.continuous_ofReal.continuousAt.mul continuousAt_const
    have ht : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝 0) (𝓝 0) := by
      simpa using (show Tendsto _ (𝓝 (0 : ℝ)) (𝓝 ((0 : ℂ) * z)) from hc)
    simpa only [Function.comp_def, smul_smul] using h.comp_tendsto ht
  have hD (z : ℂ) : iteratedFDeriv ℝ 2 f p ![z • v, z • v] =
      iteratedFDeriv ℝ 2 g p ![z • v, z • v] := by
    rw [← secondAlong hf, ← secondAlong hg]
    exact ((he z).iteratedDeriv_eq 2)
  have h1 := hD 1
  rw [one_smul] at h1
  exact congrArg₂ (· + ·) h1 (hD Complex.I)

private theorem holomorphicChart_mdiff {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] {e : OpenPartialHomeomorph M (Coordinates d)}
    (he : IsHolomorphicChart e) : e.MDifferentiable (complexModel d) (complexModel d) :=
  ⟨he.1.mdifferentiableOn (by simp), he.2.mdifferentiableOn (by simp)⟩

private theorem real_chart {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (realModel d) ∞ M]
    {e : OpenPartialHomeomorph M (Coordinates d)} (he : IsHolomorphicChart e)
    [IsManifold (complexModel d) ω M] :
    ContMDiffOn (realModel d) (realModel d) ∞ e e.source ∧
    ContMDiffOn (realModel d) (realModel d) ∞ e.symm e.target := by
  constructor
  · intro p hp
    exact (smooth_real_of_holomorphic (he.1.contMDiffAt (e.open_source.mem_nhds hp))).contMDiffWithinAt
  · intro p hp
    exact (smooth_real_of_holomorphic (he.2.contMDiffAt (e.open_target.mem_nhds hp))).contMDiffWithinAt

private theorem smooth_in_chart {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    [IsManifold (realModel d) ∞ M] {e : OpenPartialHomeomorph M (Coordinates d)}
    (he : IsHolomorphicChart e) {f : M → ℝ} {p : M}
    (hf : ContMDiffAt (realModel d) 𝓘(ℝ) ∞ f p) (hp : p ∈ e.source) :
    ContDiffAt ℝ ∞ (f ∘ e.symm) (e p) :=
  (hf.comp_of_eq ((real_chart he).2.contMDiffAt (e.open_target.mem_nhds (e.map_source hp)))
    (e.left_inv hp)).contDiffAt

private theorem smooth_from_chart {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    [IsManifold (realModel d) ∞ M] {e : OpenPartialHomeomorph M (Coordinates d)}
    (he : IsHolomorphicChart e) {f : Coordinates d → ℝ} {p : M}
    (hf : ContDiffAt ℝ ∞ f (e p)) (hp : p ∈ e.source) :
    ContMDiffAt (realModel d) 𝓘(ℝ) ∞ (f ∘ e) p :=
  hf.contMDiffAt.comp p ((real_chart he).1.contMDiffAt (e.open_source.mem_nhds hp))

private noncomputable def weightLevi {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] (f : M → ℝ) (p : M) (v : Coordinates d) : ℝ :=
  let e := chartAt (Coordinates d) p
  levi (f ∘ e.symm) (e p) (mfderiv (complexModel d) (complexModel d) e p v)

private theorem weightLevi_chart {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    {e : OpenPartialHomeomorph M (Coordinates d)} (he : IsHolomorphicChart e)
    {f : M → ℝ} {p : M} (hp : p ∈ e.source) (v : Coordinates d)
    (hf : ContDiffAt ℝ 2 (f ∘ e.symm) (e p)) :
    weightLevi f p v = levi (f ∘ e.symm) (e p)
      (mfderiv (complexModel d) (complexModel d) e p v) := by
  let b := chartAt (Coordinates d) p
  have hb := holomorphicChart_mdiff (holomorphic_chartAt (d := d) p)
  have hbs : p ∈ b.source := mem_chart_source _ _
  have ht : b.symm (b p) = p := b.left_inv hbs
  have h := analytic_coordinates (holomorphic_chartAt (d := d) p) he
    (contMDiff_id.contMDiffAt (x := p)) hbs hp
  change AnalyticAt ℂ (e ∘ b.symm) (b p) at h
  have hlocal : (f ∘ b.symm) =ᶠ[𝓝 (b p)] (f ∘ e.symm) ∘ (e ∘ b.symm) := by
    have hn : ∀ᶠ w in 𝓝 (b p), b.symm w ∈ e.source :=
      (hb.mdifferentiableAt_symm (b.map_source hbs)).continuousAt (ht.symm ▸ e.open_source.mem_nhds hp)
    filter_upwards [hn] with w hw
    exact congrArg f (e.left_inv hw).symm
  have hf' : ContDiffAt ℝ 2 (f ∘ e.symm) ((e ∘ b.symm) (b p)) := by
    simpa only [Function.comp_apply, ht] using hf
  set u : Coordinates d := mfderiv (complexModel d) (complexModel d) b p v
  change levi (f ∘ b.symm) (b p) u = _
  rw [levi_congr hlocal, levi_comp hf' h, Function.comp_apply, ht]
  have hcomp := mfderiv_comp_apply_of_eq (b p) ((holomorphicChart_mdiff he).mdifferentiableAt hp)
    (hb.mdifferentiableAt_symm (b.map_source hbs)) ht u
  rw [mfderiv_eq_fderiv] at hcomp
  have hinv : mfderiv (complexModel d) (complexModel d) b.symm (b p) u = v :=
    congrArg (fun (L : Coordinates d →L[ℂ] Coordinates d) => L v) (hb.symm_comp_deriv hbs)
  change fderiv ℂ (e ∘ b.symm) (b p) u =
    mfderiv (complexModel d) (complexModel d) e p
      (mfderiv (complexModel d) (complexModel d) b.symm (b p) u) at hcomp
  rw [hcomp, hinv]

private theorem off_center_deriv_injective {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates d) X] [ChartedSpace (Coordinates d) Y]
    {π : Y → X} {V : Set X} (hπ : IsBlowUp (d := d) V r π)
    (hV : IsClosed V) {y : Y} (hy : π y ∉ V) :
    Injective (mfderiv (complexModel d) (complexModel d) π y) := by
  obtain ⟨s, hs, _, hinv⟩ := hπ.offCenter
  have hsm := (hs.contMDiffAt (hV.isOpen_compl.mem_nhds hy)).mdifferentiableAt (by simp)
  have hpm := (hπ.holomorphic.contMDiffAt (x := y)).mdifferentiableAt (by simp)
  have hEq : s ∘ π =ᶠ[𝓝 y] id := by
    filter_upwards [hpm.continuousAt (hV.isOpen_compl.mem_nhds hy)] with z hz
    exact hinv z hz
  have h : (mfderiv (complexModel d) (complexModel d) s (π y)).comp
      (mfderiv (complexModel d) (complexModel d) π y) = ContinuousLinearMap.id ℂ _ := by
    rw [← mfderiv_comp y hsm hpm, hEq.mfderiv_eq, mfderiv_id]
  exact (show LeftInverse (mfderiv (complexModel d) (complexModel d) s (π y))
    (mfderiv (complexModel d) (complexModel d) π y) from
      fun v => congrArg (fun (L : Coordinates d →L[ℂ] Coordinates d) => L v) h).injective

private theorem blowUp_deriv_chart {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates d) X] [ChartedSpace (Coordinates d) Y]
    {π : Y → X} {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (he : IsHolomorphicChart e) (h : IsLocalBlowUp π e b)
    (hπ : ContMDiff (complexModel d) (complexModel d) ω π)
    (j : NormalIndex d r) {y : Y} (hy : y ∈ (b j).source) (v : Coordinates d) :
    fderiv ℂ (blowDown j) (b j y) (mfderiv (complexModel d) (complexModel d) (b j) y v) =
      mfderiv (complexModel d) (complexModel d) e (π y)
        (mfderiv (complexModel d) (complexModel d) π y v) := by
  have hby := (holomorphicChart_mdiff (h.2.1 j).1).mdifferentiableAt hy
  have hey : π y ∈ e.source := by
    change y ∈ π ⁻¹' e.source
    rw [← h.1]
    exact mem_iUnion.2 ⟨j, hy⟩
  have hem := (holomorphicChart_mdiff he).mdifferentiableAt hey
  have hpm := (hπ.contMDiffAt (x := y)).mdifferentiableAt (by simp)
  have hbd : DifferentiableAt ℂ (blowDown j) (b j y) :=
    differentiableAt_pi.2 fun i => (hasFDerivAt_blowDown_apply j _ i).differentiableAt
  have hEq : (blowDown j ∘ b j) =ᶠ[𝓝 y] e ∘ π := by
    filter_upwards [(b j).open_source.mem_nhds hy] with z hz
    exact ((h.2.1 j).2.2 z hz).symm
  have h1 : fderiv ℂ (blowDown j) (b j y)
      (mfderiv (complexModel d) (complexModel d) (b j) y v) =
      mfderiv (complexModel d) (complexModel d) (blowDown j ∘ b j) y v := by
    have hh := (mfderiv_comp_apply y hbd.mdifferentiableAt hby v).symm
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have h2 : mfderiv (complexModel d) (complexModel d) (blowDown j ∘ b j) y =
      mfderiv (complexModel d) (complexModel d) (e ∘ π) y := hEq.mfderiv_eq
  exact h1.trans ((congrArg (fun (L : Coordinates d →L[ℂ] Coordinates d) => L v) h2).trans
    (mfderiv_comp_apply y hem hpm v))

private theorem contDiffOn_weight_chart {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    [IsManifold (realModel d) ∞ M] {e : OpenPartialHomeomorph M (Coordinates d)}
    (he : IsHolomorphicChart e) {f : M → ℝ} {U : Set M}
    (hf : ContMDiffOn (realModel d) 𝓘(ℝ) ∞ f U) :
    ContDiffOn ℝ ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hf.comp ((real_chart he).2.mono inter_subset_left) inter_subset_right

private theorem positive_base_weights {d : ℕ} {X ι : Type*}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X] [IsManifold (complexModel d) ω X]
    [IsManifold (realModel d) ∞ X] {L : HolomorphicLineBundle d X ι}
    (hL : IsPositive (d := d) L.U L.g) :
    ∃ φ : ι → X → ℝ,
      (∀ i j p, p ∈ L.U i → p ∈ L.U j → φ i p = φ j p - Real.log (‖L.g i j p‖ ^ 2)) ∧
      (∀ i, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (φ i) (L.U i)) ∧
      ∀ i p, p ∈ L.U i → ∀ v : Coordinates d, v ≠ 0 → 0 < weightLevi (φ i) p v := by
  obtain ⟨φ, htrans, hcurv⟩ := hL
  refine ⟨φ, htrans, fun i p hp => ?_, fun i p hp v hv => ?_⟩
  · let e := chartAt (Coordinates d) p
    have hs : p ∈ e.source := mem_chart_source _ _
    have htarget : e p ∈ e.target := e.map_source hs
    have hnb : e.target ∩ e.symm ⁻¹' L.U i ∈ 𝓝 (e p) :=
      inter_mem (e.open_target.mem_nhds htarget)
        ((e.continuousAt_symm htarget) ((e.left_inv hs).symm ▸ (L.isOpen i).mem_nhds hp))
    exact (real_smooth_of_in_chart ((hcurv i p hp).1.contDiffAt hnb)).contMDiffWithinAt
  · refine (hcurv i p hp).2 _ (fun hz => hv ?_)
    have he := holomorphicChart_mdiff (holomorphic_chartAt (d := d) p)
    exact he.mfderiv_injective (mem_chart_source _ _) (hz.trans (map_zero _).symm)

private theorem weightLevi_pullback {d : ℕ} {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold (complexModel d) ω X]
    [IsManifold (realModel d) ∞ X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates d) Y] [IsManifold (complexModel d) ω Y]
    {π : Y → X} {f : X → ℝ} {y : Y}
    (hπ : ContMDiffAt (complexModel d) (complexModel d) ω π y)
    (hf : ContMDiffAt (realModel d) 𝓘(ℝ) ∞ f (π y)) (v : Coordinates d) :
    weightLevi (f ∘ π) y v = weightLevi f (π y)
      (mfderiv (complexModel d) (complexModel d) π y v) := by
  let e := chartAt (Coordinates d) (π y)
  let b := chartAt (Coordinates d) y
  have hes : π y ∈ e.source := mem_chart_source _ _
  have hbs : y ∈ b.source := mem_chart_source _ _
  have hby : b.symm (b y) = y := b.left_inv hbs
  have hcin := analytic_coordinates (holomorphic_chartAt (d := d) y) (holomorphic_chartAt (d := d) (π y)) hπ hbs hes
  have hnb : ∀ᶠ w in 𝓝 (b y), π (b.symm w) ∈ e.source := by
    have h1 : Tendsto b.symm (𝓝 (b y)) (𝓝 y) := by
      have hc : Tendsto b.symm (𝓝 (b y)) (𝓝 (b.symm (b y))) :=
        b.continuousAt_symm (b.map_source hbs)
      rwa [hby] at hc
    exact h1 (hπ.continuousAt (e.open_source.mem_nhds hes))
  have hEq : ((f ∘ π) ∘ b.symm) =ᶠ[𝓝 (b y)] (f ∘ e.symm) ∘ (e ∘ π ∘ b.symm) := by
    filter_upwards [hnb] with w hw
    exact congrArg f (e.left_inv hw).symm
  have hf' : ContDiffAt ℝ 2 (f ∘ e.symm) ((e ∘ π ∘ b.symm) (b y)) := by
    simpa only [comp_apply, hby] using
      (smooth_in_chart (holomorphic_chartAt (d := d) (π y)) hf hes).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  let u : Coordinates d := mfderiv (complexModel d) (complexModel d) b y v
  change levi ((f ∘ π) ∘ b.symm) (b y) u = levi (f ∘ e.symm) (e (π y)) _
  rw [levi_congr hEq, levi_comp hf' hcin, comp_apply, comp_apply, hby]
  have hbm := holomorphicChart_mdiff (holomorphic_chartAt (d := d) y)
  have h₁ := (hbm.mdifferentiableAt_symm (b.map_source hbs))
  have h₂ := hπ.mdifferentiableAt (by simp)
  have h₃ := (holomorphicChart_mdiff (holomorphic_chartAt (d := d) (π y))).mdifferentiableAt hes
  have hc := mfderiv_comp_apply_of_eq (b y) h₃ (h₂.comp_of_eq (b y) h₁ hby)
    (congrArg π hby) u
  rw [mfderiv_eq_fderiv, mfderiv_comp_apply_of_eq (b y) h₂ h₁ hby] at hc
  have hinv : mfderiv (complexModel d) (complexModel d) b.symm (b y) u = v :=
    congrArg (fun (D : Coordinates d →L[ℂ] Coordinates d) => D v) (hbm.symm_comp_deriv hbs)
  change fderiv ℂ (e ∘ π ∘ b.symm) (b y) u =
    mfderiv (complexModel d) (complexModel d) e (π y)
      (mfderiv (complexModel d) (complexModel d) π y
        (mfderiv (complexModel d) (complexModel d) b.symm (b y) u)) at hc
  rw [hc, hinv]

private theorem continuousOn_levi {d : ℕ} {f : Coordinates d → ℝ} {S : Set (Coordinates d)}
    (hf : ContDiffOn ℝ 2 f S) (hS : IsOpen S) :
    ContinuousOn (fun z : Coordinates d × Coordinates d => levi f z.1 z.2) (S ×ˢ univ) := by
  have hD : ContinuousOn (fun z : Coordinates d × Coordinates d =>
      iteratedFDeriv ℝ 2 f z.1) (S ×ˢ univ) :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf hS (by decide : (2 : ℕ) ≤ (2 : ℕ∞ω))).comp
      continuous_fst.continuousOn (fun _ hz => hz.1)
  have hvec {g : Coordinates d × Coordinates d → Coordinates d} (hg : Continuous g) :
      Continuous fun z => (![g z, g z] : Fin 2 → Coordinates d) := by
    apply continuous_pi
    intro i
    fin_cases i <;> exact hg
  have hEval {g : Coordinates d × Coordinates d → Coordinates d} (hg : Continuous g) :
      ContinuousOn (fun z : Coordinates d × Coordinates d =>
        iteratedFDeriv ℝ 2 f z.1 ![g z, g z]) (S ×ˢ (univ : Set (Coordinates d))) :=
    continuous_eval.comp_continuousOn (hD.prodMk (hvec hg).continuousOn)
  exact (hEval continuous_snd).add (hEval (continuous_const_smul _ |>.comp continuous_snd))

private theorem local_power_bound {d : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    [IsManifold (realModel d) ∞ M] {U : Set M} (hU : IsOpen U)
    {f g : M → ℝ} (hf : ContMDiffOn (realModel d) 𝓘(ℝ) ∞ f U)
    (hg : ContMDiffOn (realModel d) 𝓘(ℝ) ∞ g U) {p : M} (hp : p ∈ U)
    (hn : ∀ q ∈ U, ∀ v : Coordinates d, 0 ≤ weightLevi f q v)
    (hz : ∀ q ∈ U, ∀ v : Coordinates d, v ≠ 0 → weightLevi f q v = 0 → 0 < weightLevi g q v) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q ∈ W, ∀ v : Coordinates d, v ≠ 0 →
        0 < (n : ℝ) * weightLevi f q v + weightLevi g q v := by
  let e := chartAt (Coordinates d) p
  have he := holomorphic_chartAt (d := d) p
  have hs : p ∈ e.source := mem_chart_source _ _
  let Q := e.target ∩ e.symm ⁻¹' U
  have hQ : IsOpen Q := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hpQ : e p ∈ Q := by
    refine ⟨e.map_source hs, ?_⟩
    change e.symm (e p) ∈ U
    rwa [e.left_inv hs]
  obtain ⟨K, hK, hpK, hKQ⟩ := exists_compact_subset hQ hpQ
  let f' := f ∘ e.symm
  let g' := g ∘ e.symm
  have hf' := (contDiffOn_weight_chart he hf).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  have hg' := (contDiffOn_weight_chart he hg).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
  let C := K ×ˢ Metric.sphere (0 : Coordinates d) 1
  have hC : IsCompact C := hK.prod (isCompact_sphere _ _)
  let : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hCsub : C ⊆ Q ×ˢ (univ : Set (Coordinates d)) := fun _ hz => ⟨hKQ hz.1, mem_univ _⟩
  let a : C → ℝ := fun z => levi f' z.val.1 z.val.2
  let b : C → ℝ := fun z => levi g' z.val.1 z.val.2
  have ha : Continuous a := continuousOn_iff_continuous_domRestrict.1
    ((continuousOn_levi hf' hQ).mono hCsub)
  have hb : Continuous b := continuousOn_iff_continuous_domRestrict.1
    ((continuousOn_levi hg' hQ).mono hCsub)
  have hd (w : Coordinates d) (hw : w ∈ Q) (u : Coordinates d) :
      ∃ v : Coordinates d, mfderiv (complexModel d) (complexModel d) e (e.symm w) v = u ∧
        weightLevi f (e.symm w) v = levi f' w u ∧ weightLevi g (e.symm w) v = levi g' w u := by
    have hwsrc := e.map_target hw.1
    obtain ⟨v, hv⟩ := (holomorphicChart_mdiff he).mfderiv_surjective hwsrc u
    have hcoord := e.right_inv hw.1
    have hF := weightLevi_chart he hwsrc v (by rw [hcoord]; exact hf'.contDiffAt (hQ.mem_nhds hw))
    have hG := weightLevi_chart he hwsrc v (by rw [hcoord]; exact hg'.contDiffAt (hQ.mem_nhds hw))
    let z : Coordinates d := mfderiv (complexModel d) (complexModel d) e (e.symm w) v
    change z = u at hv
    change weightLevi f (e.symm w) v = levi f' (e (e.symm w)) z at hF
    change weightLevi g (e.symm w) v = levi g' (e (e.symm w)) z at hG
    rw [hcoord, hv] at hF hG
    dsimp [z] at hv
    exact ⟨v, hv, hF, hG⟩
  have hnon (z : C) : 0 ≤ a z := by
    obtain ⟨v, _, hF, _⟩ := hd z.val.1 (hKQ z.property.1) z.val.2
    change 0 ≤ levi f' z.val.1 z.val.2
    rw [← hF]
    exact hn _ (hKQ z.property.1).2 v
  have hpos (z : C) (hzero : a z = 0) : 0 < b z := by
    obtain ⟨v, hv, hF, hG⟩ := hd z.val.1 (hKQ z.property.1) z.val.2
    have hne : v ≠ 0 := by
      intro h
      subst v
      have hv0 : z.val.2 = 0 := hv.symm.trans (map_zero _)
      have hunit : z.val.2 ∈ Metric.sphere (0 : Coordinates d) 1 := z.property.2
      rw [hv0, Metric.mem_sphere, dist_self] at hunit
      exact zero_ne_one hunit
    change 0 < levi g' z.val.1 z.val.2
    rw [← hG]
    exact hz _ (hKQ z.property.1).2 v hne (hF.trans hzero)
  obtain ⟨N, hN⟩ := eventually_positive_on_compact (K := (univ : Set C)) isCompact_univ
    ha hb (fun z _ => hnon z) (fun z _ => hpos z)
  refine ⟨e.source ∩ e ⁻¹' interior K,
    e.continuousOn.isOpen_inter_preimage e.open_source isOpen_interior,
    ⟨hs, hpK⟩, ?_, N, ?_⟩
  · intro q hq
    have hu := (hKQ (interior_subset hq.2)).2
    change e.symm (e q) ∈ U at hu
    rwa [e.left_inv hq.1] at hu
  · intro n hnN q hq v hv
    let u : Coordinates d := mfderiv (complexModel d) (complexModel d) e q v
    have hu : u ≠ 0 := fun hz => hv ((holomorphicChart_mdiff he).mfderiv_injective hq.1
      (hz.trans (map_zero _).symm))
    have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
    let unit := ‖u‖⁻¹ • u
    have hunit : unit ∈ Metric.sphere (0 : Coordinates d) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u)), inv_mul_cancel₀ hnorm]
    have hqK : e q ∈ K := interior_subset hq.2
    have hqQ := hKQ hqK
    have hcurv := hN n hnN (⟨(e q, unit), hqK, hunit⟩ : C) (mem_univ _)
    change 0 < (n : ℝ) * levi f' (e q) unit + levi g' (e q) unit at hcurv
    rw [levi_smul_direction, levi_smul_direction] at hcurv
    rw [weightLevi_chart he hq.1 v (hf'.contDiffAt (hQ.mem_nhds hqQ)),
      weightLevi_chart he hq.1 v (hg'.contDiffAt (hQ.mem_nhds hqQ))]
    change 0 < (n : ℝ) * levi f' (e q) u + levi g' (e q) u
    apply pos_of_mul_pos_right _ (sq_nonneg (‖u‖⁻¹))
    calc
      0 < (n : ℝ) * ((‖u‖⁻¹) ^ 2 * levi f' (e q) u) +
          (‖u‖⁻¹) ^ 2 * levi g' (e q) u := hcurv
      _ = _ := by ring

private noncomputable def normalProjection {d r : ℕ} (j : NormalIndex d r) :
    Coordinates d →L[ℂ] EuclideanSpace ℂ {i : NormalIndex d r // i ≠ j} :=
  (EuclideanSpace.equiv _ ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : {i : NormalIndex d r // i ≠ j} =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i.val.val)

private theorem normalProjection_kernel {d r : ℕ} (j : NormalIndex d r)
    {w v : Coordinates d} (h : fderiv ℂ (blowDown j) w v = 0) (hv : v ≠ 0) :
    normalProjection j v ≠ 0 := by
  classical
  intro hz
  obtain ⟨hj, ht, _⟩ := blowDown_kernel j w v h
  apply hv
  ext i
  by_cases hi : i.val < r
  · by_cases hij : i = j.val
    · exact hij.symm ▸ hj
    · let k : {k : NormalIndex d r // k ≠ j} :=
        ⟨⟨i, hi⟩, fun heq => hij (congrArg Subtype.val heq)⟩
      exact congrArg (fun z : EuclideanSpace ℂ {k : NormalIndex d r // k ≠ j} => z k) hz
  · exact ht i (Nat.le_of_not_lt hi)

private theorem normalProjection_sum {d r : ℕ} (j : NormalIndex d r) (w : Coordinates d) :
    1 + ‖normalProjection j w‖ ^ 2 = ∑ k, ‖direction j w k‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hj : ‖direction j w j‖ ^ 2 = 1 := by simp [direction]
  rw [hj]
  congr 1
  symm
  rw [Finset.sum_subtype (p := fun k : NormalIndex d r => k ≠ j) (Finset.univ.erase j) (by simp) (fun k => ‖direction j w k‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro k _
  rw [direction, if_neg k.property]
  rfl

private theorem normalProjection_overlap {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace (Coordinates d) X]
    [ChartedSpace (Coordinates d) Y] {π : Y → X}
    {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (hb : IsLocalBlowUp π e b) {j k : NormalIndex d r} {y : Y}
    (hj : y ∈ (b j).source) (hk : y ∈ (b k).source) :
    1 + ‖normalProjection j (b j y)‖ ^ 2 =
      ‖direction j (b j y) k‖ ^ 2 * (1 + ‖normalProjection k (b k y)‖ ^ 2) := by
  classical
  rw [normalProjection_sum, normalProjection_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (hb.2.2 j k y hj).2 hk i, norm_mul, mul_pow, mul_comm]

private theorem local_center_coordinate {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace (Coordinates d) X]
    [ChartedSpace (Coordinates d) Y] {π : Y → X} {V : Set X}
    {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (hb : IsLocalBlowUp π e b)
    (hV : ∀ x ∈ e.source, x ∈ V ↔ ∀ j : NormalIndex d r, e x j.val = 0)
    (j : NormalIndex d r) {y : Y} (hy : y ∈ (b j).source) :
    π y ∈ V ↔ b j y j.val = 0 := by
  have he : π y ∈ e.source := by
    change y ∈ π ⁻¹' e.source
    rw [← hb.1]
    exact mem_iUnion.2 ⟨j, hy⟩
  rw [hV _ he, (hb.2.1 j).2.2 y hy]
  refine ⟨fun h => by simpa [blowDown] using h j, fun h k => ?_⟩
  by_cases hkj : k.val = j.val
  · simpa [blowDown, hkj] using h
  · simp [blowDown, k.property, hkj, h]

private noncomputable def divisorCoefficient {d : ℕ} {M : Type*} [TopologicalSpace M]
    (b : OpenPartialHomeomorph M (Coordinates d)) (j : Fin d) (f : M → ℂ)
    (w : Coordinates d) : ℂ :=
  fderiv ℂ (f ∘ b.symm) w (Pi.single j 1)

private theorem analytic_divisorCoefficient {d : ℕ} {M : Type*} [TopologicalSpace M]
    {b : OpenPartialHomeomorph M (Coordinates d)} {j : Fin d} {f : M → ℂ} {w : Coordinates d}
    (hf : AnalyticAt ℂ (f ∘ b.symm) w) :
    AnalyticAt ℂ (divisorCoefficient b j f) w := by
  let T : (Coordinates d →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1)
  exact (T.analyticAt _).comp hf.fderiv

private theorem divisorCoefficient_normal {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace (Coordinates d) X]
    [ChartedSpace (Coordinates d) Y] {π : Y → X} {V : Set X}
    {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (hb : IsLocalBlowUp π e b)
    (hV : ∀ x ∈ e.source, x ∈ V ↔ ∀ j : NormalIndex d r, e x j.val = 0)
    (j : NormalIndex d r) {y : Y} (hy : y ∈ (b j).source) (hE : π y ∈ V)
    {f : Y → ℂ} (hf : ContMDiffAt (complexModel d) 𝓘(ℂ) ω f y)
    (hzero : ∀ᶠ z in 𝓝 y, π z ∈ V → f z = 0) (v : Coordinates d) :
    fderiv ℂ (f ∘ (b j).symm) (b j y) v =
      v j.val * divisorCoefficient (b j) j.val f (b j y) := by
  have ht := (b j).map_source hy
  have ha := analytic_in_chart (hb.2.1 j).1 hf hy
  apply hyperplane_fderiv j.val ((local_center_coordinate hb hV j hy).1 hE) ha.differentiableAt
  have hnb : Tendsto (b j).symm (𝓝 (b j y)) (𝓝 y) := by
    have hc : Tendsto (b j).symm (𝓝 (b j y)) (𝓝 ((b j).symm (b j y))) :=
      (b j).continuousAt_symm ht
    rwa [(b j).left_inv hy] at hc
  filter_upwards [hnb hzero, (b j).open_target.mem_nhds ht] with w hw wt wz
  have hc := (local_center_coordinate hb hV j ((b j).map_target wt)).2
  rw [(b j).right_inv wt] at hc
  exact hw (hc wz)

private theorem divisorCoefficient_ne_zero {d : ℕ} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (Coordinates d) Y]
    {b : OpenPartialHomeomorph Y (Coordinates d)} (hb : IsHolomorphicChart b)
    {y : Y} (hy : y ∈ b.source) {j : Fin d} {f : Y → ℂ}
    (hf : ContMDiffAt (complexModel d) 𝓘(ℂ) ω f y)
    (hnz : mfderiv (complexModel d) 𝓘(ℂ) f y ≠ 0)
    (hnormal : ∀ v, fderiv ℂ (f ∘ b.symm) (b y) v = v j * divisorCoefficient b j f (b y)) :
    divisorCoefficient b j f (b y) ≠ 0 := by
  intro h
  apply hnz
  ext v
  have hbm := holomorphicChart_mdiff hb
  have hsy := (hbm.mdifferentiableAt_symm (b.map_source hy))
  have hx := b.left_inv hy
  let u : Coordinates d := mfderiv (complexModel d) (complexModel d) b y v
  have hc := mfderiv_comp_apply_of_eq (b y) (hf.mdifferentiableAt (by simp)) hsy hx u
  rw [mfderiv_eq_fderiv] at hc
  have hd := hnormal u
  rw [h, mul_zero] at hd
  have hc' : fderiv ℂ (f ∘ b.symm) (b y) u =
    mfderiv (complexModel d) 𝓘(ℂ) f y
      (mfderiv (complexModel d) (complexModel d) b.symm (b y) u) := hc
  rw [hd] at hc'
  clear hc
  have hinv : mfderiv (complexModel d) (complexModel d) b.symm (b y) u = v :=
    congrArg (fun (L : Coordinates d →L[ℂ] Coordinates d) => L v) (hbm.symm_comp_deriv hy)
  rw [hinv] at hc'
  exact hc'.symm

private noncomputable def localDivisorWeight {d r : ℕ} {Y : Type*} [TopologicalSpace Y]
    (b : OpenPartialHomeomorph Y (Coordinates d)) (j : NormalIndex d r) (f : Y → ℂ)
    (w : Coordinates d) : ℝ :=
  Real.log (1 + ‖normalProjection j w‖ ^ 2) -
    Real.log (‖divisorCoefficient b j.val f w‖ ^ 2)

private theorem localDivisorWeight_smooth {d r : ℕ} {Y : Type*} [TopologicalSpace Y]
    {b : OpenPartialHomeomorph Y (Coordinates d)} {j : NormalIndex d r} {f : Y → ℂ}
    {w : Coordinates d} (hf : AnalyticAt ℂ (f ∘ b.symm) w)
    (hnz : divisorCoefficient b j.val f w ≠ 0) :
    ContDiffAt ℝ ∞ (localDivisorWeight b j f) w := by
  apply ContDiffAt.sub _ (contDiffAt_log_norm_sq (analytic_divisorCoefficient hf) hnz)
  exact (contDiffAt_const.add (((normalProjection j).restrictScalars ℝ).contDiff.contDiffAt.norm_sq ℂ)).log
    (by positivity)

private theorem localDivisorWeight_vertical {d r : ℕ} {Y : Type*} [TopologicalSpace Y]
    {b : OpenPartialHomeomorph Y (Coordinates d)} (j : NormalIndex d r) {f : Y → ℂ}
    {w v : Coordinates d} (hf : AnalyticAt ℂ (f ∘ b.symm) w)
    (hnz : divisorCoefficient b j.val f w ≠ 0)
    (hk : fderiv ℂ (blowDown j) w v = 0) (hv : v ≠ 0) :
    0 < levi (localDivisorWeight b j f) w v := by
  have hd := analytic_divisorCoefficient (j := j.val) hf
  have hfs : ContDiffAt ℝ 2 (fun z => Real.log (1 + ‖normalProjection j z‖ ^ 2)) w :=
    (contDiffAt_const.add (((normalProjection j).restrictScalars ℝ).contDiff.contDiffAt.norm_sq ℂ)).log
      (by positivity)
  unfold localDivisorWeight
  rw [levi_sub hfs ((contDiffAt_log_norm_sq hd hnz).of_le (by decide)),
    levi_log_norm_sq hd hnz, sub_zero]
  exact affineLevi (normalProjection j) w v (normalProjection_kernel j hk hv)

private theorem divisorCoefficient_chart_change {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace (Coordinates d) X]
    [ChartedSpace (Coordinates d) Y] {π : Y → X}
    {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (hb : IsLocalBlowUp π e b) {j k : NormalIndex d r} {y : Y}
    (hj : y ∈ (b j).source) (hk : y ∈ (b k).source) (h0 : b j y j.val = 0)
    {f : Y → ℂ} (hf : ContMDiffAt (complexModel d) 𝓘(ℂ) ω f y)
    (hnormal : ∀ v, fderiv ℂ (f ∘ (b k).symm) (b k y) v =
      v k.val * divisorCoefficient (b k) k.val f (b k y)) :
    divisorCoefficient (b j) j.val f (b j y) =
      direction j (b j y) k * divisorCoefficient (b k) k.val f (b k y) := by
  classical
  rcases eq_or_ne j k with rfl | hne
  · simp [direction]
  have hjk : k.val ≠ j.val := fun h => hne (Subtype.ext h.symm)
  let p := b j y
  let C := (b k : Y → Coordinates d) ∘ (b j).symm
  let u : Coordinates d := Pi.single j.val 1
  have hC : AnalyticAt ℂ C p := by
    have h := analytic_coordinates (hb.2.1 j).1 (hb.2.1 k).1
      (contMDiff_id.contMDiffAt (x := y)) hj hk
    exact h
  have ht : (b j).symm p = y := (b j).left_inv hj
  have hCp : C p = b k y := congrArg (b k) ht
  have hfk := analytic_in_chart (hb.2.1 k).1 hf hk
  have hnb : ∀ᶠ w in 𝓝 p, w ∈ (b j).target ∧ (b j).symm w ∈ (b k).source :=
    by
      have hc : Tendsto (b j).symm (𝓝 p) (𝓝 ((b j).symm p)) :=
        (b j).continuousAt_symm ((b j).map_source hj)
      rw [ht] at hc
      filter_upwards [(b j).open_target.mem_nhds ((b j).map_source hj),
        hc ((b k).open_source.mem_nhds hk)] with w hw hw'
      exact ⟨hw, hw'⟩
  have hEq : (f ∘ (b j).symm) =ᶠ[𝓝 p] (f ∘ (b k).symm) ∘ C := by
    filter_upwards [hnb] with w hw
    exact congrArg f ((b k).left_inv hw.2).symm
  have hcoord : (fun w => C w k.val) =ᶠ[𝓝 p] (fun w => w j.val * w k.val) := by
    filter_upwards [hnb] with w hw
    have hJ := congrFun ((hb.2.1 j).2.2 _ ((b j).map_target hw.1)) k.val
    have hK := congrFun ((hb.2.1 k).2.2 _ hw.2) k.val
    rw [(b j).right_inv hw.1] at hJ
    exact (show e (π ((b j).symm w)) k.val = C w k.val from by simpa [blowDown, C] using hK).symm.trans
      (show e (π ((b j).symm w)) k.val = w j.val * w k.val from by
        simpa [blowDown, k.property, hjk] using hJ)
  let D : Coordinates d →L[ℂ] ℂ := ContinuousLinearMap.proj k.val
  let J : Coordinates d →L[ℂ] ℂ := ContinuousLinearMap.proj j.val
  have hprod : HasFDerivAt (fun w : Coordinates d => w j.val * w k.val)
      (p j.val • D + p k.val • J) p :=
    (J.hasFDerivAt (x := p)).mul (D.hasFDerivAt (x := p))
  have hcder : fderiv ℂ C p u k.val = p k.val := by
    have h := (D.hasFDerivAt.comp p hC.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (fun w => C w k.val) p = D.comp (fderiv ℂ C p) at h
    rw [hcoord.fderiv_eq, hprod.fderiv] at h
    have hu := congrArg (fun (L : Coordinates d →L[ℂ] ℂ) => L u) h
    simpa [u, D, J, h0, p, hjk] using hu.symm
  have hfd : DifferentiableAt ℂ (f ∘ (b k).symm) (C p) := by rw [hCp]; exact hfk.differentiableAt
  change fderiv ℂ (f ∘ (b j).symm) p u = _
  rw [hEq.fderiv_eq, fderiv_comp p hfd hC.differentiableAt, ContinuousLinearMap.comp_apply,
    hCp, hnormal, hcder]
  have hkj : k ≠ j := hne.symm
  simp [direction, hkj, p]

private theorem divisorCoefficient_frame_change {d : ℕ} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace (Coordinates d) Y]
    {b : OpenPartialHomeomorph Y (Coordinates d)} (hb : IsHolomorphicChart b)
    {y : Y} (hy : y ∈ b.source) (j : Fin d) {f g t : Y → ℂ}
    (hg : ContMDiffAt (complexModel d) 𝓘(ℂ) ω g y)
    (ht : ContMDiffAt (complexModel d) 𝓘(ℂ) ω t y) (hg0 : g y = 0)
    (hEq : f =ᶠ[𝓝 y] fun z => t z * g z) :
    divisorCoefficient b j f (b y) = t y * divisorCoefficient b j g (b y) := by
  have hnb : Tendsto b.symm (𝓝 (b y)) (𝓝 y) := by
    have hc : Tendsto b.symm (𝓝 (b y)) (𝓝 (b.symm (b y))) :=
      b.continuousAt_symm (b.map_source hy)
    rwa [b.left_inv hy] at hc
  have he := (hEq.comp_tendsto hnb).fderiv_eq (𝕜 := ℂ)
  change fderiv ℂ (f ∘ b.symm) (b y) = fderiv ℂ (fun w =>
    (t ∘ b.symm) w * (g ∘ b.symm) w) (b y) at he
  have h₁ := (analytic_in_chart hb ht hy).differentiableAt.hasFDerivAt
  have h₂ := (analytic_in_chart hb hg hy).differentiableAt.hasFDerivAt
  unfold divisorCoefficient
  have hp : HasFDerivAt (fun w => (t ∘ b.symm) w * (g ∘ b.symm) w) _ (b y) := h₁.mul h₂
  rw [he, hp.fderiv]
  simp [b.left_inv hy, hg0]

private theorem finite_smooth_partition {d : ℕ} {M J : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (realModel d) ∞ M] {U : J → Set M}
    (ho : ∀ j, IsOpen (U j)) (hcov : (univ : Set M) ⊆ ⋃ j, U j) :
    ∃ s : Finset J, ∃ ρ : SmoothPartitionOfUnity s (realModel d) M,
      ∀ j : s, tsupport (ρ j) ⊆ U j := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  refine ⟨s, SmoothPartitionOfUnity.exists_isSubordinate (realModel d) isClosed_univ
    (fun j : s => U j) (fun j => ho j) ?_⟩
  intro p hp
  obtain ⟨j, hjs, hjp⟩ := mem_iUnion₂.1 (hs hp)
  exact mem_iUnion.2 ⟨⟨j, hjs⟩, hjp⟩

private theorem log_transition_metric {d : ℕ} {M κ : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    [IsManifold (realModel d) ∞ M] (A : HolomorphicLineBundle d M κ)
    {i j : κ} {p : M} (hi : p ∈ A.U i) (hj : p ∈ A.U j) :
    ContMDiffAt (realModel d) 𝓘(ℝ) ∞ (fun z => Real.log (‖A.g i j z‖ ^ 2)) p := by
  let e := chartAt (Coordinates d) p
  have hs : p ∈ e.source := mem_chart_source _ _
  have hf := analytic_in_chart (holomorphic_chartAt (d := d) p)
    ((A.holomorphic i j).contMDiffAt (((A.isOpen i).inter (A.isOpen j)).mem_nhds ⟨hi, hj⟩)) hs
  have hn : (A.g i j ∘ e.symm) (e p) ≠ 0 := by
    simpa only [comp_apply, e.left_inv hs] using A.nonzero i j p hi hj
  exact real_smooth_of_in_chart (contDiffAt_log_norm_sq hf hn)

private theorem log_transition_add {d : ℕ} {M κ : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M]
    (A : HolomorphicLineBundle d M κ) {i j k : κ} {p : M}
    (hi : p ∈ A.U i) (hj : p ∈ A.U j) (hk : p ∈ A.U k) :
    Real.log (‖A.g i k p‖ ^ 2) =
      Real.log (‖A.g i j p‖ ^ 2) + Real.log (‖A.g j k p‖ ^ 2) := by
  rw [A.cocycle i j k p hi hj hk, norm_mul, mul_pow, Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.2 (A.nonzero i j p hi hj)))
    (pow_ne_zero _ (norm_ne_zero_iff.2 (A.nonzero j k p hj hk)))]

private theorem extend_weights_from_closed {d : ℕ} {M κ : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (Coordinates d) M]
    [IsManifold (complexModel d) ω M] [IsManifold (realModel d) ∞ M]
    (A : HolomorphicLineBundle d M κ) {C : Set M} (hC : IsClosed C)
    (a : κ → M → ℝ)
    (htrans : ∀ i j p, p ∈ C → p ∈ A.U i → p ∈ A.U j →
      a i p = a j p - Real.log (‖A.g i j p‖ ^ 2))
    (hloc : ∀ p ∈ C, ∃ i : κ, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ A.U i ∧
      ∃ g : M → ℝ, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ g W ∧ EqOn g (a i) (W ∩ C)) :
    ∃ ψ : κ → M → ℝ,
      (∀ i j p, p ∈ A.U i → p ∈ A.U j → ψ i p = ψ j p - Real.log (‖A.g i j p‖ ^ 2)) ∧
      (∀ i, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (ψ i) (A.U i)) ∧
      ∀ i p, p ∈ C → p ∈ A.U i → ψ i p = a i p := by
  classical
  have hex (p : M) : ∃ i : κ, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ A.U i ∧
      ∃ g : M → ℝ, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ g W ∧ EqOn g (a i) (W ∩ C) := by
    by_cases hp : p ∈ C
    · exact hloc p hp
    · obtain ⟨i, hi⟩ := A.covers p
      refine ⟨i, A.U i ∩ Cᶜ, (A.isOpen i).inter hC.isOpen_compl, ⟨hi, hp⟩, inter_subset_left,
        0, contMDiffOn_const, fun z hz => False.elim (hz.1.2 hz.2)⟩
  choose i W hW hpW hWU g hg ha using hex
  obtain ⟨s, ρ, hρ⟩ := finite_smooth_partition (d := d) hW (fun p _ => mem_iUnion.2 ⟨p, hpW p⟩)
  let c (k : κ) (j : s) (p : M) := g j p - Real.log (‖A.g k (i j) p‖ ^ 2)
  let ψ (k : κ) (p : M) := ∑ j : s, ρ j p * c k j p
  have hsum (p : M) : ∑ j : s, ρ j p = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ p)
  have hactive (j : s) {p : M} (hp : ρ j p ≠ 0) : p ∈ W j :=
    hρ j (subset_tsupport _ hp)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro k l p hk hl
    change (∑ j : s, ρ j p * c k j p) =
      (∑ j : s, ρ j p * c l j p) - Real.log (‖A.g k l p‖ ^ 2)
    rw [← one_mul (Real.log (‖A.g k l p‖ ^ 2)), ← hsum p, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : ρ j p = 0
    · simp [h]
    · have hAdd := log_transition_add A hk hl (hWU j (hactive j h))
      dsimp only [c]
      rw [hAdd]
      ring
  · intro k p hp
    apply ContMDiffAt.contMDiffWithinAt
    have hh : ContMDiffAt (realModel d) 𝓘(ℝ) ∞ (fun p => ∑ᶠ j : s, ρ j p • c k j p) p := by
      apply ρ.contMDiffAt_finsum
      intro j hj
      have hp' : p ∈ W j := hρ j hj
      exact ((hg j).contMDiffAt ((hW j).mem_nhds hp')).sub
        (log_transition_metric A hp (hWU j hp'))
    simpa only [ψ, finsum_eq_sum_of_fintype, smul_eq_mul] using hh
  · intro k p hp hk
    change (∑ j : s, ρ j p * c k j p) = a k p
    rw [← one_mul (a k p), ← hsum p, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : ρ j p = 0
    · simp [h]
    · have hw := hactive j h
      rw [show c k j p = a k p by
        dsimp only [c]
        rw [ha j ⟨hw, hp⟩, htrans k (i j) p hp hk (hWU j hw)]]

private theorem extend_adapted_weights {d r : ℕ} {X Y κ : Type*}
    [TopologicalSpace X] [ChartedSpace (Coordinates d) X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (Coordinates d) Y]
    [IsManifold (complexModel d) ω Y] [IsManifold (realModel d) ∞ Y]
    {π : Y → X} {V : Set X} {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (hb : IsLocalBlowUp π e b)
    (hV : ∀ x ∈ e.source, x ∈ V ↔ ∀ j : NormalIndex d r, e x j.val = 0)
    {A : HolomorphicLineBundle d Y κ} {f : κ → Y → ℂ}
    (hf : ∀ i, ContMDiffOn (complexModel d) 𝓘(ℂ) ω (f i) (A.U i))
    (hzero : ∀ i y, y ∈ A.U i →
      (f i y = 0 ↔ π y ∈ V) ∧ (π y ∈ V → mfderiv (complexModel d) 𝓘(ℂ) (f i) y ≠ 0))
    (hftrans : ∀ i j y, y ∈ A.U i → y ∈ A.U j → f i y = A.g i j y * f j y)
    {C : Set Y} (hC : IsClosed C) (hsub : C ⊆ π ⁻¹' (V ∩ e.source)) :
    ∃ ψ : κ → Y → ℝ,
      (∀ i l y, y ∈ A.U i → y ∈ A.U l → ψ i y = ψ l y - Real.log (‖A.g i l y‖ ^ 2)) ∧
      (∀ i, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (ψ i) (A.U i)) ∧
      ∀ i j y, y ∈ C → y ∈ A.U i → y ∈ (b j).source →
        ψ i y = localDivisorWeight (b j) j (f i) (b j y) := by
  classical
  let c (i : κ) (j : NormalIndex d r) (y : Y) := divisorCoefficient (b j) j.val (f i) (b j y)
  have hfi {i : κ} {y : Y} (hi : y ∈ A.U i) :=
    (hf i).contMDiffAt ((A.isOpen i).mem_nhds hi)
  have hnormal {i : κ} {j : NormalIndex d r} {y : Y}
      (hi : y ∈ A.U i) (hj : y ∈ (b j).source) (hy : y ∈ C) :
      ∀ v, fderiv ℂ (f i ∘ (b j).symm) (b j y) v = v j.val * c i j y := by
    intro v
    apply divisorCoefficient_normal hb hV j hj (hsub hy).1 (hfi hi) _ v
    filter_upwards [(A.isOpen i).mem_nhds hi] with z hz he
    exact (hzero i z hz).1.2 he
  have hcn {i : κ} {j : NormalIndex d r} {y : Y}
      (hi : y ∈ A.U i) (hj : y ∈ (b j).source) (hy : y ∈ C) : c i j y ≠ 0 :=
    divisorCoefficient_ne_zero (hb.2.1 j).1 hj (hfi hi)
      ((hzero i y hi).2 (hsub hy).1) (hnormal hi hj hy)
  have hchart {i : κ} {j k : NormalIndex d r} {y : Y}
      (hi : y ∈ A.U i) (hj : y ∈ (b j).source) (hk : y ∈ (b k).source) (hy : y ∈ C) :
      localDivisorWeight (b j) j (f i) (b j y) = localDivisorWeight (b k) k (f i) (b k y) := by
    have h0 := (local_center_coordinate hb hV j hj).1 (hsub hy).1
    have hD : c i j y = direction j (b j y) k * c i k y :=
      divisorCoefficient_chart_change hb hj hk h0 (hfi hi) (hnormal hi hk hy)
    have hn := (hb.2.2 j k y hj).1.1 hk
    change Real.log (1 + ‖normalProjection j (b j y)‖ ^ 2) - Real.log (‖c i j y‖ ^ 2) =
      Real.log (1 + ‖normalProjection k (b k y)‖ ^ 2) - Real.log (‖c i k y‖ ^ 2)
    have hd : ‖direction j (b j y) k‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hn)
    rw [normalProjection_overlap hb hj hk, hD, norm_mul, mul_pow, Real.log_mul hd (by positivity),
      Real.log_mul hd (pow_ne_zero _ (norm_ne_zero_iff.2 (hcn hi hk hy)))]
    ring
  have hframe {i l : κ} {j : NormalIndex d r} {y : Y}
      (hi : y ∈ A.U i) (hl : y ∈ A.U l) (hj : y ∈ (b j).source) (hy : y ∈ C) :
      localDivisorWeight (b j) j (f i) (b j y) =
        localDivisorWeight (b j) j (f l) (b j y) - Real.log (‖A.g i l y‖ ^ 2) := by
    have ho := ((A.isOpen i).inter (A.isOpen l)).mem_nhds ⟨hi, hl⟩
    have he : f i =ᶠ[𝓝 y] fun z => A.g i l z * f l z := by
      filter_upwards [ho] with z hz
      exact hftrans i l z hz.1 hz.2
    have hD : c i j y = A.g i l y * c l j y :=
      divisorCoefficient_frame_change (hb.2.1 j).1 hj j.val (hfi hl)
        ((A.holomorphic i l).contMDiffAt ho) ((hzero l y hl).1.2 (hsub hy).1) he
    change Real.log (1 + ‖normalProjection j (b j y)‖ ^ 2) - Real.log (‖c i j y‖ ^ 2) =
      Real.log (1 + ‖normalProjection j (b j y)‖ ^ 2) - Real.log (‖c l j y‖ ^ 2) - _
    rw [hD, norm_mul, mul_pow, Real.log_mul
      (pow_ne_zero _ (norm_ne_zero_iff.2 (A.nonzero i l y hi hl)))
      (pow_ne_zero _ (norm_ne_zero_iff.2 (hcn hl hj hy)))]
    ring
  have hex {y : Y} (hy : y ∈ C) : ∃ j, y ∈ (b j).source := by
    have h := (hsub hy).2
    change y ∈ π ⁻¹' e.source at h
    rw [← hb.1] at h
    exact mem_iUnion.1 h
  let a (i : κ) (y : Y) : ℝ :=
    if h : ∃ j, y ∈ (b j).source then
      localDivisorWeight (b h.choose) h.choose (f i) (b h.choose y)
    else 0
  have ha {i : κ} {j : NormalIndex d r} {y : Y}
      (hy : y ∈ C) (hi : y ∈ A.U i) (hj : y ∈ (b j).source) :
      a i y = localDivisorWeight (b j) j (f i) (b j y) := by
    unfold a
    rw [dif_pos (hex hy)]
    exact hchart hi (hex hy).choose_spec hj hy
  obtain ⟨ψ, ht, hs, he⟩ := extend_weights_from_closed A hC a (by
    intro i l y hy hi hl
    obtain ⟨j, hj⟩ := hex hy
    rw [ha hy hi hj, ha hy hl hj]
    exact hframe hi hl hj hy) (by
    intro y hy
    obtain ⟨i, hi⟩ := A.covers y
    obtain ⟨j, hj⟩ := hex hy
    have han := analytic_divisorCoefficient (j := j.val) (analytic_in_chart (hb.2.1 j).1 (hfi hi) hj)
    have hnb : ∀ᶠ z in 𝓝 y, c i j z ≠ 0 :=
      (((han.continuousAt).comp ((b j).continuousAt hj)).eventually_ne (hcn hi hj hy))
    have hmem : {z | c i j z ≠ 0} ∩ (A.U i ∩ (b j).source) ∈ 𝓝 y :=
      inter_mem hnb (((A.isOpen i).inter (b j).open_source).mem_nhds ⟨hi, hj⟩)
    obtain ⟨W, hW, ho, hyW⟩ := mem_nhds_iff.1 hmem
    refine ⟨i, W, ho, hyW, fun z hz => (hW hz).2.1,
      localDivisorWeight (b j) j (f i) ∘ b j, ?_, ?_⟩
    · intro z hz
      have h := hW hz
      apply ContMDiffAt.contMDiffWithinAt
      have hc : ContMDiffAt (realModel d) (realModel d) ∞ (b j) z :=
        smooth_real_of_holomorphic (((hb.2.1 j).1.1).contMDiffAt ((b j).open_source.mem_nhds h.2.2))
      exact (localDivisorWeight_smooth (analytic_in_chart (hb.2.1 j).1 (hfi h.2.1) h.2.2) h.1).contMDiffAt.comp z hc
    · intro z hz
      exact (ha hz.2 (hW hz.1).2.1 (hW hz.1).2.2).symm)
  exact ⟨ψ, ht, hs, fun i j y hy hi hj => (he i y hy hi).trans (ha hy hi hj)⟩

private theorem local_fiber_line {d r : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coordinates d) X] [ChartedSpace (Coordinates d) Y]
    {π : Y → X} {V : Set X} {e : OpenPartialHomeomorph X (Coordinates d)}
    {b : NormalIndex d r → OpenPartialHomeomorph Y (Coordinates d)}
    (he : IsHolomorphicChart e) (hb : IsLocalBlowUp π e b)
    (hV : ∀ x ∈ e.source, x ∈ V ↔ ∀ j : NormalIndex d r, e x j.val = 0)
    (hπ : ContMDiff (complexModel d) (complexModel d) ω π)
    (j : NormalIndex d r) {y : Y} (hy : y ∈ (b j).source) (hE : π y ∈ V)
    {v : Coordinates d} (hv : mfderiv (complexModel d) (complexModel d) π y v = 0) :
    let p := b j y
    let u : Coordinates d := mfderiv (complexModel d) (complexModel d) (b j) y v
    fderiv ℂ (blowDown j) p u = 0 ∧
    (∀ᶠ z : ℂ in 𝓝 0, p + z • u ∈ (b j).target ∧ π ((b j).symm (p + z • u)) = π y) := by
  dsimp only
  let p := b j y
  let u : Coordinates d := mfderiv (complexModel d) (complexModel d) (b j) y v
  change fderiv ℂ (blowDown j) p u = 0 ∧ _
  have hk : fderiv ℂ (blowDown j) p u = 0 :=
    (blowUp_deriv_chart he hb hπ j hy v).trans (by rw [hv]; exact map_zero _)
  refine ⟨hk, ?_⟩
  have hp := (b j).map_source hy
  have hline : Tendsto (fun z : ℂ => p + z • u) (𝓝 0) (𝓝 p) := by
    have h : Continuous (fun z : ℂ => p + z • u) := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (show Tendsto (fun z : ℂ => p + z • u) (𝓝 0) (𝓝 (p + (0 : ℂ) • u)) from h.continuousAt)
  have hsrc : ∀ y', y' ∈ (b j).source → π y' ∈ e.source := by
    intro y' hy'
    change y' ∈ π ⁻¹' e.source
    rw [← hb.1]
    exact mem_iUnion.2 ⟨j, hy'⟩
  filter_upwards [hline ((b j).open_target.mem_nhds hp)] with z hz
  refine ⟨hz, e.injOn (hsrc _ ((b j).map_target hz)) (hsrc y hy) ?_⟩
  rw [(hb.2.1 j).2.2 _ ((b j).map_target hz), (b j).right_inv hz, (hb.2.1 j).2.2 _ hy]
  exact blowDown_constant_along_kernel j p u ((local_center_coordinate hb hV j hy).1 hE) hk z

private theorem weightLevi_sum {d : ℕ} {M J : Type*} [Fintype J] [TopologicalSpace M]
    [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    [IsManifold (realModel d) ∞ M] {f : J → M → ℝ} {p : M}
    (hf : ∀ j, ContMDiffAt (realModel d) 𝓘(ℝ) ∞ (f j) p) (v : Coordinates d) :
    weightLevi (fun y => ∑ j, f j y) p v = ∑ j, weightLevi (f j) p v := by
  let e := chartAt (Coordinates d) p
  have he := holomorphic_chartAt (d := d) p
  have hs : p ∈ e.source := mem_chart_source _ _
  have h j : ContDiffAt ℝ 2 (f j ∘ e.symm) (e p) :=
    (smooth_in_chart he (hf j) hs).of_le (by decide)
  let u : Coordinates d := mfderiv (complexModel d) (complexModel d) e p v
  change levi ((fun y => ∑ j, f j y) ∘ e.symm) (e p) u = ∑ j, levi (f j ∘ e.symm) (e p) u
  unfold levi
  rw [show ((fun y => ∑ j, f j y) ∘ e.symm) = (fun w => ∑ j, (f j ∘ e.symm) w) from rfl,
    iteratedFDeriv_fun_sum_apply (fun j _ => h j)]
  simp only [sum_apply, Finset.sum_add_distrib]

private theorem curvature_frame {d : ℕ} {M ι : Type*}
    [TopologicalSpace M] [ChartedSpace (Coordinates d) M] [IsManifold (complexModel d) ω M]
    [IsManifold (realModel d) ∞ M] {B : HolomorphicLineBundle d M ι} {φ : ι → M → ℝ}
    (hφ : ∀ i, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (φ i) (B.U i))
    (htrans : ∀ i j p, p ∈ B.U i → p ∈ B.U j →
      φ i p = φ j p - Real.log (‖B.g i j p‖ ^ 2))
    {i j : ι} {p : M} (hi : p ∈ B.U i) (hj : p ∈ B.U j) (v : Coordinates d) :
    weightLevi (φ i) p v = weightLevi (φ j) p v := by
  let e := chartAt (Coordinates d) p
  have he := holomorphic_chartAt (d := d) p
  have hs : p ∈ e.source := mem_chart_source _ _
  have ho := (B.isOpen i).inter (B.isOpen j)
  have hnb : ∀ᶠ w in 𝓝 (e p), e.symm w ∈ B.U i ∩ B.U j :=
    e.continuousAt_symm (e.map_source hs) ((e.left_inv hs).symm ▸ ho.mem_nhds ⟨hi, hj⟩)
  have hA := analytic_in_chart he
    ((B.holomorphic i j).contMDiffAt (ho.mem_nhds ⟨hi, hj⟩)) hs
  have hnz : (B.g i j ∘ e.symm) (e p) ≠ 0 := by
    simpa only [comp_apply, e.left_inv hs] using B.nonzero i j p hi hj
  have hJ := smooth_in_chart he ((hφ j).contMDiffAt ((B.isOpen j).mem_nhds hj)) hs
  have hEq : (φ i ∘ e.symm) =ᶠ[𝓝 (e p)]
      (fun w => (φ j ∘ e.symm) w - Real.log (‖(B.g i j ∘ e.symm) w‖ ^ 2)) := by
    filter_upwards [hnb] with w hw
    exact htrans i j _ hw.1 hw.2
  let u : Coordinates d := mfderiv (complexModel d) (complexModel d) e p v
  change levi (φ i ∘ e.symm) (e p) u = levi (φ j ∘ e.symm) (e p) u
  rw [levi_congr hEq, levi_sub (hJ.of_le (by decide))
    ((contDiffAt_log_norm_sq hA hnz).of_le (by decide)), levi_log_norm_sq hA hnz, sub_zero]

private theorem log_norm_pow_mul (a b : ℂ) (n : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.log (‖a ^ n * b‖ ^ 2) =
      (n : ℝ) * Real.log (‖a‖ ^ 2) + Real.log (‖b‖ ^ 2) := by
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul,
    Real.log_mul (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.2 ha)))
      (pow_ne_zero _ (norm_ne_zero_iff.2 hb)), Real.log_pow]

private theorem vertical_divisor_weights {d r : ℕ} {X Y κ : Type*}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace (Coordinates d) X]
    [IsManifold (complexModel d) ω X] [IsManifold (realModel d) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (Coordinates d) Y]
    [IsManifold (complexModel d) ω Y] [IsManifold (realModel d) ∞ Y]
    {π : Y → X} {V : Set X} (hV : IsClosed V) (hπ : IsBlowUp (d := d) V r π)
    {A : HolomorphicLineBundle d Y κ} (hA : IsDivisorIdeal A (π ⁻¹' V)) :
    ∃ ψ : κ → Y → ℝ,
      (∀ i j y, y ∈ A.U i → y ∈ A.U j → ψ i y = ψ j y - Real.log (‖A.g i j y‖ ^ 2)) ∧
      (∀ i, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (ψ i) (A.U i)) ∧
      ∀ i y, y ∈ A.U i → ∀ v : Coordinates d, v ≠ 0 →
        mfderiv (complexModel d) (complexModel d) π y v = 0 → 0 < weightLevi (ψ i) y v := by
  classical
  obtain ⟨f, hf, hzero, hft⟩ := hA
  have hlocal (x : X) (hx : x ∈ V) := hπ.atCenter x hx
  choose e hxe he hVe b hb using fun x : V => (hlocal x.val x.property).2
  let U : Option V → Set X := fun a => match a with
    | none => Vᶜ
    | some x => (e x).source
  have hU (a : Option V) : IsOpen (U a) := by
    cases a with
    | none => exact hV.isOpen_compl
    | some x => exact (e x).open_source
  obtain ⟨s, ρ, hρ⟩ := finite_smooth_partition (d := d) hU (by
    intro x _
    by_cases hx : x ∈ V
    · exact mem_iUnion.2 ⟨some ⟨x, hx⟩, hxe ⟨x, hx⟩⟩
    · exact mem_iUnion.2 ⟨none, hx⟩)
  let C (a : s) := π ⁻¹' (V ∩ tsupport (ρ a))
  have hC (a : s) : IsClosed (C a) := (hV.inter (isClosed_tsupport (ρ a))).preimage hπ.holomorphic.continuous
  have hex (a : s) : ∃ η : κ → Y → ℝ,
      (∀ i j y, y ∈ A.U i → y ∈ A.U j → η i y = η j y - Real.log (‖A.g i j y‖ ^ 2)) ∧
      (∀ i, ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (η i) (A.U i)) ∧
      (∀ x : V, a.val = some x → ∀ i j y, y ∈ C a → y ∈ A.U i → y ∈ (b x j).source →
        η i y = localDivisorWeight (b x j) j (f i) (b x j y)) := by
    cases ha : a.val with
    | none =>
      have hempty (y : Y) (hy : y ∈ C a) : False := by
        have hh := hρ a hy.2
        change π y ∈ U a.val at hh
        rw [ha] at hh
        exact hh hy.1
      obtain ⟨η, ht, hs, _⟩ := extend_weights_from_closed A (hC a) (fun _ _ => 0)
        (fun _ _ y hy _ _ => False.elim (hempty y hy)) (fun y hy => False.elim (hempty y hy))
      exact ⟨η, ht, hs, fun _ _ _ _ y hy _ _ => False.elim (hempty y hy)⟩
    | some x =>
      obtain ⟨η, ht, hs, hη⟩ := extend_adapted_weights (hb x) (hVe x) hf hzero hft (hC a)
        (fun y hy => ⟨hy.1, show π y ∈ (e x).source from by
          have hh := hρ a hy.2
          change π y ∈ U a.val at hh
          rwa [ha] at hh⟩)
      exact ⟨η, ht, hs, fun z hz => (Option.some.inj hz).symm ▸ hη⟩
  choose η hηt hηs hηa using hex
  let Ψ (i : κ) (y : Y) := ∑ a : s, ρ a (π y) * η a i y
  have hsum (p : X) : ∑ a : s, ρ a p = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ p)
  have hπs (y : Y) : ContMDiffAt (realModel d) (realModel d) ∞ π y :=
    smooth_real_of_holomorphic hπ.holomorphic.contMDiffAt
  have hρs (a : s) (y : Y) : ContMDiffAt (realModel d) 𝓘(ℝ) ∞ (ρ a ∘ π) y :=
    (ρ a).contMDiff.contMDiffAt.comp y (hπs y)
  have hs (i : κ) (y : Y) (hy : y ∈ A.U i) (a : s) :
      ContMDiffAt (realModel d) 𝓘(ℝ) ∞ (fun z => ρ a (π z) * η a i z) y :=
    (hρs a y).mul ((hηs a i).contMDiffAt ((A.isOpen i).mem_nhds hy))
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro i j y hi hj
    unfold Ψ
    simp only [hηt _ i j y hi hj, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  · intro i y hy
    exact (contMDiffAt_finsetSum (fun a _ => hs i y hy a)).contMDiffWithinAt
  · intro i y hi v hv hk
    have hE : π y ∈ V := by
      by_contra hn
      exact hv ((off_center_deriv_injective hπ hV hn) (hk.trans (map_zero _).symm))
    have hchart (x : V) (hx : π y ∈ (e x).source) : ∃ j, y ∈ (b x j).source := by
      change y ∈ π ⁻¹' (e x).source at hx
      rw [← (hb x).1] at hx
      exact mem_iUnion.1 hx
    let x₀ : V := ⟨π y, hE⟩
    have hterm (a : s) :
        0 ≤ weightLevi (fun z => ρ a (π z) * η a i z) y v ∧
        (ρ a (π y) ≠ 0 → 0 < weightLevi (fun z => ρ a (π z) * η a i z) y v) := by
      let m : ℝ := ρ a (π y)
      have hts (hm : m ≠ 0) : π y ∈ tsupport (ρ a) := subset_tsupport _ hm
      have hx : ∃ x : V, π y ∈ (e x).source ∧ (m ≠ 0 → a.val = some x) := by
        by_cases hm : m = 0
        · exact ⟨x₀, hxe x₀, fun h => False.elim (h hm)⟩
        have haU := hρ a (hts hm)
        cases ha : a.val with
        | none =>
          change π y ∈ U a.val at haU
          rw [ha] at haU
          exact False.elim (haU hE)
        | some x =>
          exact ⟨x, by change π y ∈ U a.val at haU; rwa [ha] at haU, fun _ => rfl⟩
      obtain ⟨x, hx, hxa⟩ := hx
      obtain ⟨j, hj⟩ := hchart x hx
      let B := b x j
      let u : Coordinates d := mfderiv (complexModel d) (complexModel d) B y v
      let p := B y
      have hB := ((hb x).2.1 j).1
      have ⟨hker, hline⟩ := local_fiber_line (he x) (hb x) (hVe x) hπ.holomorphic j hj hE hk
      have hu : u ≠ 0 := fun h => hv ((holomorphicChart_mdiff hB).mfderiv_injective hj
        (h.trans (map_zero _).symm))
      have hT := (smooth_in_chart hB (hs i y hi a) hj).of_le (show (2 : ℕ∞ω) ≤ ∞ by decide)
      have hη := (smooth_in_chart hB ((hηs a i).contMDiffAt ((A.isOpen i).mem_nhds hi)) hj).of_le
        (show (2 : ℕ∞ω) ≤ ∞ by decide)
      rw [weightLevi_chart hB hj v hT]
      have hline' : ∀ᶠ z : ℂ in 𝓝 0, B.symm (p + z • u) ∈ A.U i := by
        have ht : Tendsto (fun z : ℂ => p + z • u) (𝓝 0) (𝓝 p) := by
          have h : Continuous (fun z : ℂ => p + z • u) := continuous_const.add (continuous_id.smul continuous_const)
          simpa only [zero_smul, add_zero] using
            (show Tendsto (fun z : ℂ => p + z • u) (𝓝 0) (𝓝 (p + (0 : ℂ) • u)) from h.continuousAt)
        have hc : Tendsto B.symm (𝓝 p) (𝓝 y) := by
          have hc : Tendsto B.symm (𝓝 p) (𝓝 (B.symm p)) := B.continuousAt_symm (B.map_source hj)
          rwa [B.left_inv hj] at hc
        exact (hc.comp ht) ((A.isOpen i).mem_nhds hi)
      have ht :
          levi ((fun z => ρ a (π z) * η a i z) ∘ B.symm) p u =
            m * levi (η a i ∘ B.symm) p u := by
        rw [← levi_scale hη m]
        apply levi_eq_of_line hT (contDiffAt_const.mul hη)
        filter_upwards [hline] with z hz
        change ρ a (π (B.symm (p + z • u))) * η a i (B.symm (p + z • u)) =
          ρ a (π y) * η a i (B.symm (p + z • u))
        rw [hz.2]
      change 0 ≤ levi ((fun z => ρ a (π z) * η a i z) ∘ B.symm) p u ∧ _
      have hpos (hm : m ≠ 0) : 0 < levi (η a i ∘ B.symm) p u := by
        have hfi := (hf i).contMDiffAt ((A.isOpen i).mem_nhds hi)
        have hfa := analytic_in_chart hB hfi hj
        have hnormal : ∀ w, fderiv ℂ (f i ∘ B.symm) p w =
            w j.val * divisorCoefficient B j.val (f i) p := by
          intro w
          apply divisorCoefficient_normal (hb x) (hVe x) j hj hE hfi _ w
          filter_upwards [(A.isOpen i).mem_nhds hi] with z hz hz'
          exact (hzero i z hz).1.2 hz'
        have hcn := divisorCoefficient_ne_zero hB hj hfi ((hzero i y hi).2 hE) hnormal
        have hF := localDivisorWeight_smooth hfa hcn
        have hEq : levi (η a i ∘ B.symm) p u = levi (localDivisorWeight B j (f i)) p u := by
          apply levi_eq_of_line hη (hF.of_le (by decide))
          filter_upwards [hline, hline'] with z hz hzi
          have hza : B.symm (p + z • u) ∈ C a := ⟨hz.2.symm ▸ hE, hz.2.symm ▸ hts hm⟩
          have hh := hηa a x (hxa hm) i j _ hza hzi (B.map_target hz.1)
          change η a i (B.symm (p + z • u)) =
            localDivisorWeight B j (f i) (B (B.symm (p + z • u))) at hh
          rwa [B.right_inv hz.1] at hh
        rw [hEq]
        exact localDivisorWeight_vertical j hfa hcn hker hu
      change 0 ≤ levi ((fun z => ρ a (π z) * η a i z) ∘ B.symm) p u ∧
        (m ≠ 0 → 0 < levi ((fun z => ρ a (π z) * η a i z) ∘ B.symm) p u)
      rw [ht]
      have hh (hm : m ≠ 0) := mul_pos (lt_of_le_of_ne (ρ.nonneg a (π y)) (Ne.symm hm)) (hpos hm)
      refine ⟨?_, hh⟩
      by_cases hm : m = 0
      · simp [hm]
      · exact (hh hm).le
    change 0 < weightLevi (fun z => ∑ a : s, ρ a (π z) * η a i z) y v
    rw [weightLevi_sum (hs i y hi)]
    apply (Finset.sum_pos_iff_of_nonneg (fun a _ => (hterm a).1)).2
    by_contra hh
    have hz (a : s) : ρ a (π y) = 0 := by
      by_contra ha
      exact hh ⟨a, Finset.mem_univ a, (hterm a).2 ha⟩
    simpa only [hz, Finset.sum_const_zero, zero_ne_one] using hsum (π y)

theorem OMA.solution : type_of% @OMA.S_mo_298941.main := by
  classical
  intro d r _ X Y _ _ _ _ _ _ _ _ _ _ _ V hV x hx π hπ ι κ L A hL hA
  let : CompactSpace Y := compactSpace_blowUp hV hπ
  let : IsManifold (realModel d) ∞ X := real_manifold
  let : IsManifold (realModel d) ∞ Y := real_manifold
  obtain ⟨φ, hφt, hφs, hφp⟩ := positive_base_weights hL
  obtain ⟨ψ, hψt, hψs, hψp⟩ := vertical_divisor_weights hV.isClosed hπ hA
  let U : ι × κ → Set Y := fun i => π ⁻¹' L.U i.1 ∩ A.U i.2
  have hπs : ContMDiff (realModel d) (realModel d) ∞ π :=
    fun y => smooth_real_of_holomorphic (hπ.holomorphic.contMDiffAt (x := y))
  have ho (i : ι × κ) : IsOpen (U i) :=
    ((L.isOpen i.1).preimage hπs.continuous).inter (A.isOpen i.2)
  have hS (i : ι × κ) : ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (φ i.1 ∘ π) (U i) :=
    (hφs i.1).comp hπs.contMDiffOn inter_subset_left
  have hP (i : ι × κ) (y : Y) (hy : y ∈ U i) (v : Coordinates d) :
      weightLevi (φ i.1 ∘ π) y v = weightLevi (φ i.1) (π y)
        (mfderiv (complexModel d) (complexModel d) π y v) :=
    weightLevi_pullback hπ.holomorphic.contMDiffAt
      ((hφs i.1).contMDiffAt ((L.isOpen i.1).mem_nhds hy.1)) v
  have hZ (p : Y) :
      ∃ i : ι × κ, ∃ W : Set Y, IsOpen W ∧ p ∈ W ∧ W ⊆ U i ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q ∈ W, ∀ v : Coordinates d, v ≠ 0 →
          0 < (n : ℝ) * weightLevi (φ i.1 ∘ π) q v + weightLevi (ψ i.2) q v := by
    obtain ⟨i, hi⟩ := L.covers (π p)
    obtain ⟨j, hj⟩ := A.covers p
    refine ⟨(i, j), local_power_bound (ho (i, j)) (hS (i, j))
      ((hψs j).mono inter_subset_right) ⟨hi, hj⟩ ?_ ?_⟩
    · intro q hq v
      rw [hP (i, j) q hq v]
      by_cases hz : mfderiv (complexModel d) (complexModel d) π q v = 0
      · rw [hz]
        unfold weightLevi
        let e := chartAt (Coordinates d) (π q)
        change 0 ≤ levi (φ i ∘ e.symm) (e (π q))
          ((mfderiv (complexModel d) (complexModel d) e (π q)) 0)
        have hm : (mfderiv (complexModel d) (complexModel d) e (π q)) 0 = (0 : Coordinates d) :=
          map_zero _
        rw [hm, levi_zero]
      · exact (hφp i (π q) hq.1 _ hz).le
    · intro q hq v hv hzero
      rw [hP (i, j) q hq v] at hzero
      exact hψp j q hq.2 v hv (by
        by_contra hz
        exact (hφp i (π q) hq.1 _ hz).ne' hzero)
  choose i W hW hpW hWU N hN using hZ
  have hcov : (univ : Set Y) ⊆ ⋃ p, W p := fun p _ => mem_iUnion.2 ⟨p, hpW p⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hW hcov
  refine ⟨s.sup N, fun n hn => ?_⟩
  let w : (ι × κ) → Y → ℝ := fun k q => (n : ℝ) * φ k.1 (π q) + ψ k.2 q
  refine ⟨w, ?_, ?_⟩
  · intro k l q hq hq'
    dsimp only [w]
    rw [hφt k.1 l.1 _ hq.1 hq'.1, hψt k.2 l.2 _ hq.2 hq'.2,
      log_norm_pow_mul _ _ n (L.nonzero _ _ _ hq.1 hq'.1) (A.nonzero _ _ _ hq.2 hq'.2)]
    ring
  · intro k q hq
    let e := chartAt (Coordinates d) q
    have he := holomorphic_chartAt (d := d) q
    have hsource : q ∈ e.source := mem_chart_source _ _
    have hwt : ContMDiffOn (realModel d) 𝓘(ℝ) ∞ (w k) (U k) :=
      (contMDiffOn_const.mul (hS k)).add ((hψs k.2).mono inter_subset_right)
    refine ⟨contDiffOn_weight_chart he hwt, fun u hu => ?_⟩
    obtain ⟨v, hv⟩ := (holomorphicChart_mdiff he).mfderiv_surjective hsource u
    have hv' : v ≠ 0 := by
      intro hz
      apply hu
      change mfderiv (complexModel d) (complexModel d) e q v = u at hv
      rw [hz, map_zero] at hv
      exact hv.symm
    change 0 < levi (w k ∘ e.symm) (e q) u
    rw [← hv]
    change 0 < weightLevi (w k) q v
    have hα := smooth_in_chart he ((hS k).contMDiffAt ((ho k).mem_nhds hq)) hsource
    have hβ := smooth_in_chart he ((hψs k.2).contMDiffAt ((A.isOpen k.2).mem_nhds hq.2)) hsource
    let u' : Coordinates d := mfderiv (complexModel d) (complexModel d) e q v
    change 0 < levi (w k ∘ e.symm) (e q) u'
    rw [show w k ∘ e.symm = fun z => (n : ℝ) * ((φ k.1 ∘ π) ∘ e.symm) z +
        (ψ k.2 ∘ e.symm) z from rfl,
      levi_add (contDiffAt_const.mul (hα.of_le (by decide))) (hβ.of_le (by decide)),
      levi_scale (hα.of_le (by decide))]
    change 0 < (n : ℝ) * weightLevi (φ k.1 ∘ π) q v + weightLevi (ψ k.2) q v
    obtain ⟨p, hps, hqp⟩ := mem_iUnion₂.1 (hs (mem_univ q))
    have hqi := hWU p hqp
    have hC := curvature_frame (i := k.1) (j := (i p).1) hφs hφt hq.1 hqi.1
      (mfderiv (complexModel d) (complexModel d) π q v)
    have hαeq := (hP k q hq v).trans (hC.trans (hP (i p) q hqi v).symm)
    have hβeq := curvature_frame (i := k.2) (j := (i p).2) hψs hψt hq.2 hqi.2 v
    rw [hαeq, hβeq]
    exact hN p n ((Finset.le_sup hps).trans hn) q hqp v hv'
