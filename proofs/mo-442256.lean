import OMAStatements.S_mo_442256

-- Problem: Extension of functions with commuting Hessians (MathOverflow 442256)
-- Upstream: statements/mo-442256.lean (declaration OMA.S_mo_442256.main)
-- Credit: @h1neolzr7f
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_442256
open scoped ContDiff Topology

namespace OMA_mo_442256_Proof

private lemma plane_decomp (v : Plane) : v = v.1 • ex + v.2 • ey := by
  ext <;> simp [ex, ey]

private lemma part_eq_of_hasFDerivAt {f : Plane → ℝ} {L : Plane →L[ℝ] ℝ} {z : Plane}
    (h : HasFDerivAt f L z) (v : Plane) : part f v z = L v := by
  simp [part, h.fderiv]

private lemma hasDerivAt_comp_plane {f : Plane → ℝ} {γ : ℝ → Plane} {t : ℝ} {dx dy : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ (dx, dy) t) :
    HasDerivAt (fun s => f (γ s)) (dx * part f ex (γ t) + dy * part f ey (γ t)) t := by
  have hc := hf.hasFDerivAt.comp_hasDerivAt t hγ
  have hval : fderiv ℝ f (γ t) (dx, dy) = dx * part f ex (γ t) + dy * part f ey (γ t) := by
    conv_lhs => rw [plane_decomp (dx, dy)]
    simp [part, map_add, map_smul, smul_eq_mul]
  rwa [hval] at hc

private lemma contDiffOn_part {f : Plane → ℝ} {s : Set Plane} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (v : Plane) : ContDiffOn ℝ ∞ (part f v) s := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hs (by simp)
  have hev : ContDiff ℝ ∞ (fun L : Plane →L[ℝ] ℝ => L v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff
  exact hev.comp_contDiffOn hfd

private lemma part_comm {f : Plane → ℝ} {s : Set Plane} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) {z : Plane} (hz : z ∈ s) :
    part (part f ex) ey z = part (part f ey) ex z := by
  have hfa : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hs.mem_nhds hz)
  have h2le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hsymm := hfa.isSymmSndFDerivAt h2le
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) z := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by simp)
    exact (hfd.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have h1 : part (part f ex) ey z = fderiv ℝ (fderiv ℝ f) z ey ex := by
    have hcomp : HasFDerivAt (fun w => ContinuousLinearMap.apply ℝ ℝ ex (fderiv ℝ f w))
        ((ContinuousLinearMap.apply ℝ ℝ ex).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ ex).hasFDerivAt.comp z hfd_diff.hasFDerivAt
    have heq : (fun w => ContinuousLinearMap.apply ℝ ℝ ex (fderiv ℝ f w)) = part f ex := rfl
    rw [heq] at hcomp
    simp [part, hcomp.fderiv]
  have h2 : part (part f ey) ex z = fderiv ℝ (fderiv ℝ f) z ex ey := by
    have hcomp : HasFDerivAt (fun w => ContinuousLinearMap.apply ℝ ℝ ey (fderiv ℝ f w))
        ((ContinuousLinearMap.apply ℝ ℝ ey).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ ey).hasFDerivAt.comp z hfd_diff.hasFDerivAt
    have heq : (fun w => ContinuousLinearMap.apply ℝ ℝ ey (fderiv ℝ f w)) = part f ey := rfl
    rw [heq] at hcomp
    simp [part, hcomp.fderiv]
  rw [h1, h2]
  exact hsymm.eq ey ex

private lemma part_eventuallyEq {f g : Plane → ℝ} {z : Plane} (h : f =ᶠ[𝓝 z] g) (v : Plane) :
    part f v =ᶠ[𝓝 z] part g v := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with w hw
  simp [part, hw]

private lemma comm_iff_of_symm {F G : Plane → ℝ} {z : Plane}
    (hF : part (part F ex) ey z = part (part F ey) ex z)
    (hG : part (part G ex) ey z = part (part G ey) ex z) :
    HessiansCommute F G z ↔
      (part (part F ex) ex z - part (part F ey) ey z) * part (part G ex) ey z =
      (part (part G ex) ex z - part (part G ey) ey z) * part (part F ex) ey z := by
  constructor
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp only [hessian, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    linarith
  · intro h
    unfold HessiansCommute hessian
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← hF, ← hG]; ring
    · linear_combination h
    · rw [← hF, ← hG]; linear_combination -h
    · rw [← hF, ← hG]; ring

/-! ### Part 1: Straight segment extension -/

private lemma part1 :
    ∀ (I : Set ℝ), IsOpen I → ∀ a b : ℝ → ℝ,
      ContDiffOn ℝ ∞ a I → ContDiffOn ℝ ∞ b I →
      ∃ F G : Plane → ℝ,
        ContDiffOn ℝ ∞ F (Prod.fst ⁻¹' I) ∧ ContDiffOn ℝ ∞ G (Prod.fst ⁻¹' I) ∧
        (∀ x ∈ I, F (x, 0) = a x ∧ G (x, 0) = b x) ∧
        ∀ z : Plane, z.1 ∈ I → HessiansCommute F G z := by
  intro I hI a b ha hb
  refine ⟨fun z => a z.1, fun z => b z.1, ?_, ?_, ?_, ?_⟩
  · exact ha.comp contDiff_fst.contDiffOn (Set.mapsTo_preimage _ _)
  · exact hb.comp contDiff_fst.contDiffOn (Set.mapsTo_preimage _ _)
  · intro x _
    exact ⟨rfl, rfl⟩
  · intro z hz
    have hopen : IsOpen (Prod.fst ⁻¹' I : Set Plane) := hI.preimage continuous_fst
    have hF : ContDiffOn ℝ ∞ (fun w : Plane => a w.1) (Prod.fst ⁻¹' I) :=
      ha.comp contDiff_fst.contDiffOn (Set.mapsTo_preimage _ _)
    have hG : ContDiffOn ℝ ∞ (fun w : Plane => b w.1) (Prod.fst ⁻¹' I) :=
      hb.comp contDiff_fst.contDiffOn (Set.mapsTo_preimage _ _)
    have hpy : ∀ (u : ℝ → ℝ), ContDiffOn ℝ ∞ u I →
        ∀ w ∈ (Prod.fst ⁻¹' I : Set Plane), part (fun p : Plane => u p.1) ey w = 0 := by
      intro u hu w hw
      have hdu : DifferentiableAt ℝ u w.1 :=
        (hu.contDiffAt (hI.mem_nhds hw)).differentiableAt (by simp)
      have hfd : HasFDerivAt (fun p : Plane => u p.1)
          ((fderiv ℝ u w.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) w :=
        hdu.hasFDerivAt.comp w (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      rw [part_eq_of_hasFDerivAt hfd ey]
      simp [ey]
    have hF_ey_ev : part (fun p : Plane => a p.1) ey =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact hpy a ha w hw
    have hG_ey_ev : part (fun p : Plane => b p.1) ey =ᶠ[𝓝 z] 0 := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact hpy b hb w hw
    have hF_eyx : part (part (fun p : Plane => a p.1) ey) ex z = 0 := by
      rw [(part_eventuallyEq hF_ey_ev ex).eq_of_nhds]
      simp [part]
    have hG_eyx : part (part (fun p : Plane => b p.1) ey) ex z = 0 := by
      rw [(part_eventuallyEq hG_ey_ev ex).eq_of_nhds]
      simp [part]
    have hF_exy : part (part (fun p : Plane => a p.1) ex) ey z = 0 := by
      rw [part_comm hopen hF hz, hF_eyx]
    have hG_exy : part (part (fun p : Plane => b p.1) ex) ey z = 0 := by
      rw [part_comm hopen hG hz, hG_eyx]
    rw [comm_iff_of_symm (part_comm hopen hF hz) (part_comm hopen hG hz), hF_exy, hG_exy]
    ring

/-! ### Parts 2 and 3: Explicit computations for `ca` and `cb` -/

private lemma isOpen_punctured : IsOpen {z : Plane | 0 < rad2 z} := by
  have hcont : Continuous rad2 :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  exact isOpen_lt continuous_const hcont

private lemma contDiffOn_rad2 : ContDiffOn ℝ ∞ rad2 {z : Plane | 0 < rad2 z} :=
  ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn

private lemma contDiffOn_sqrt_rad2 :
    ContDiffOn ℝ ∞ (fun z : Plane => Real.sqrt (rad2 z)) {z : Plane | 0 < rad2 z} := by
  intro z hz
  have h1 : ContDiffAt ℝ ∞ rad2 z := contDiffOn_rad2.contDiffAt (isOpen_punctured.mem_nhds hz)
  exact (h1.sqrt (ne_of_gt hz)).contDiffWithinAt

private lemma contDiffOn_ca : ContDiffOn ℝ ∞ ca {z : Plane | 0 < rad2 z} := by
  have hnum : ContDiffOn ℝ ∞ (fun z : Plane => z.1 ^ 2 - z.2 ^ 2) {z : Plane | 0 < rad2 z} :=
    ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).contDiffOn
  exact hnum.div contDiffOn_sqrt_rad2 (fun z hz => ne_of_gt (Real.sqrt_pos.mpr hz))

private lemma contDiffOn_cb : ContDiffOn ℝ ∞ cb {z : Plane | 0 < rad2 z} := by
  have hnum : ContDiffOn ℝ ∞ (fun z : Plane => 2 * z.1 * z.2) {z : Plane | 0 < rad2 z} :=
    ((contDiff_const.mul contDiff_fst).mul contDiff_snd).contDiffOn
  exact hnum.div contDiffOn_sqrt_rad2 (fun z hz => ne_of_gt (Real.sqrt_pos.mpr hz))

private lemma hasDerivAt_rad2_x (x y : ℝ) :
    HasDerivAt (fun t : ℝ => rad2 (t, y)) (2 * x) x := by
  unfold rad2
  simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2))

private lemma hasDerivAt_rad2_y (x y : ℝ) :
    HasDerivAt (fun t : ℝ => rad2 (x, t)) (2 * y) y := by
  unfold rad2
  simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2))

private lemma hasDerivAt_sqrt_rad2_x {x y : ℝ} (h : 0 < rad2 (x, y)) :
    HasDerivAt (fun t : ℝ => Real.sqrt (rad2 (t, y))) (x / Real.sqrt (rad2 (x, y))) x := by
  have h1 := (hasDerivAt_rad2_x x y).sqrt (ne_of_gt h)
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
  exact h1.congr_deriv (by field_simp [hr])

private lemma hasDerivAt_sqrt_rad2_y {x y : ℝ} (h : 0 < rad2 (x, y)) :
    HasDerivAt (fun t : ℝ => Real.sqrt (rad2 (x, t))) (y / Real.sqrt (rad2 (x, y))) y := by
  have h1 := (hasDerivAt_rad2_y x y).sqrt (ne_of_gt h)
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
  exact h1.congr_deriv (by field_simp [hr])

private lemma part_ex_eq_deriv {f : Plane → ℝ} {z : Plane} (hf : DifferentiableAt ℝ f z)
    {d : ℝ} (hd : HasDerivAt (fun t : ℝ => f (t, z.2)) d z.1) :
    part f ex z = d := by
  have hγ : HasDerivAt (fun t : ℝ => (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h1 := hasDerivAt_comp_plane (γ := fun t : ℝ => (t, z.2)) (by simpa using hf) hγ
  simp only [one_mul, zero_mul, add_zero] at h1
  exact h1.unique hd

private lemma part_ey_eq_deriv {f : Plane → ℝ} {z : Plane} (hf : DifferentiableAt ℝ f z)
    {d : ℝ} (hd : HasDerivAt (fun t : ℝ => f (z.1, t)) d z.2) :
    part f ey z = d := by
  have hγ : HasDerivAt (fun t : ℝ => (z.1, t)) (0, 1) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
  have h1 := hasDerivAt_comp_plane (γ := fun t : ℝ => (z.1, t)) (by simpa using hf) hγ
  simp only [zero_mul, one_mul, zero_add] at h1
  exact h1.unique hd

private lemma hasDerivAt_sqrt_pow3_x {x y : ℝ} (h : 0 < rad2 (x, y)) :
    HasDerivAt (fun t : ℝ => Real.sqrt (rad2 (t, y)) ^ 3)
      (3 * x * Real.sqrt (rad2 (x, y))) x := by
  have h1 := (hasDerivAt_sqrt_rad2_x h).pow 3
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
  exact h1.congr_deriv (by field_simp [hr]; ring)

private lemma hasDerivAt_sqrt_pow3_y {x y : ℝ} (h : 0 < rad2 (x, y)) :
    HasDerivAt (fun t : ℝ => Real.sqrt (rad2 (x, t)) ^ 3)
      (3 * y * Real.sqrt (rad2 (x, y))) y := by
  have h1 := (hasDerivAt_sqrt_rad2_y h).pow 3
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h)
  exact h1.congr_deriv (by field_simp [hr]; ring)

private lemma ca_ex {z : Plane} (hz : 0 < rad2 z) :
    part ca ex z = z.1 * (z.1 ^ 2 + 3 * z.2 ^ 2) / Real.sqrt (rad2 z) ^ 3 := by
  rcases z with ⟨x, y⟩
  have hf : DifferentiableAt ℝ ca (x, y) :=
    (contDiffOn_ca.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ex_eq_deriv hf
  have hnum : HasDerivAt (fun t : ℝ => t ^ 2 - y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const (y ^ 2)
  have hden := hasDerivAt_sqrt_rad2_x (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv : HasDerivAt (fun t : ℝ => ca (t, y)) _ x := hnum.div hden hr
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma ca_ey {z : Plane} (hz : 0 < rad2 z) :
    part ca ey z = -z.2 * (3 * z.1 ^ 2 + z.2 ^ 2) / Real.sqrt (rad2 z) ^ 3 := by
  rcases z with ⟨x, y⟩
  have hf : DifferentiableAt ℝ ca (x, y) :=
    (contDiffOn_ca.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ey_eq_deriv hf
  have hnum : HasDerivAt (fun t : ℝ => x ^ 2 - t ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub (x ^ 2)
  have hden := hasDerivAt_sqrt_rad2_y (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv : HasDerivAt (fun t : ℝ => ca (x, t)) _ y := hnum.div hden hr
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma cb_ex {z : Plane} (hz : 0 < rad2 z) :
    part cb ex z = 2 * z.2 ^ 3 / Real.sqrt (rad2 z) ^ 3 := by
  rcases z with ⟨x, y⟩
  have hf : DifferentiableAt ℝ cb (x, y) :=
    (contDiffOn_cb.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ex_eq_deriv hf
  have hnum : HasDerivAt (fun t : ℝ => 2 * t * y) (2 * y) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).mul_const y
  have hden := hasDerivAt_sqrt_rad2_x (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv : HasDerivAt (fun t : ℝ => cb (t, y)) _ x := hnum.div hden hr
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma cb_ey {z : Plane} (hz : 0 < rad2 z) :
    part cb ey z = 2 * z.1 ^ 3 / Real.sqrt (rad2 z) ^ 3 := by
  rcases z with ⟨x, y⟩
  have hf : DifferentiableAt ℝ cb (x, y) :=
    (contDiffOn_cb.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ey_eq_deriv hf
  have hnum : HasDerivAt (fun t : ℝ => 2 * x * t) (2 * x) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * x)
  have hden := hasDerivAt_sqrt_rad2_y (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv : HasDerivAt (fun t : ℝ => cb (x, t)) _ y := hnum.div hden hr
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma ca_ex_ex {z : Plane} (hz : 0 < rad2 z) :
    part (part ca ex) ex z = -3 * z.2 ^ 2 * (z.1 ^ 2 - z.2 ^ 2) / Real.sqrt (rad2 z) ^ 5 := by
  rcases z with ⟨x, y⟩
  have hsm := contDiffOn_part isOpen_punctured contDiffOn_ca ex
  have hf : DifferentiableAt ℝ (part ca ex) (x, y) :=
    (hsm.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ex_eq_deriv hf
  have hev : (fun t : ℝ => part ca ex (t, y)) =ᶠ[𝓝 x]
      (fun t : ℝ => t * (t ^ 2 + 3 * y ^ 2) / Real.sqrt (rad2 (t, y)) ^ 3) := by
    have hcont : Continuous (fun t : ℝ => (t, y)) := continuous_id.prodMk continuous_const
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_punctured.mem_nhds hz)] with t ht
    exact ca_ex ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun t : ℝ => t * (t ^ 2 + 3 * y ^ 2))
      (3 * x ^ 2 + 3 * y ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 3 * y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (3 * y ^ 2)
    exact ((hasDerivAt_id x).mul h1).congr_deriv (by simp [id]; ring)
  have hden := hasDerivAt_sqrt_pow3_x (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv := hnum.div hden (pow_ne_zero 3 hr)
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma ca_ex_ey {z : Plane} (hz : 0 < rad2 z) :
    part (part ca ex) ey z = 3 * z.1 * z.2 * (z.1 ^ 2 - z.2 ^ 2) / Real.sqrt (rad2 z) ^ 5 := by
  rcases z with ⟨x, y⟩
  have hsm := contDiffOn_part isOpen_punctured contDiffOn_ca ex
  have hf : DifferentiableAt ℝ (part ca ex) (x, y) :=
    (hsm.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ey_eq_deriv hf
  have hev : (fun t : ℝ => part ca ex (x, t)) =ᶠ[𝓝 y]
      (fun t : ℝ => x * (x ^ 2 + 3 * t ^ 2) / Real.sqrt (rad2 (x, t)) ^ 3) := by
    have hcont : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_punctured.mem_nhds hz)] with t ht
    exact ca_ex ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun t : ℝ => x * (x ^ 2 + 3 * t ^ 2))
      (6 * x * y) y := by
    have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + 3 * t ^ 2) (6 * y) y :=
      (((hasDerivAt_pow 2 y).const_mul 3).const_add (x ^ 2)).congr_deriv (by ring)
    exact (h1.const_mul x).congr_deriv (by ring)
  have hden := hasDerivAt_sqrt_pow3_y (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv := hnum.div hden (pow_ne_zero 3 hr)
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma ca_ey_ey {z : Plane} (hz : 0 < rad2 z) :
    part (part ca ey) ey z = -3 * z.1 ^ 2 * (z.1 ^ 2 - z.2 ^ 2) / Real.sqrt (rad2 z) ^ 5 := by
  rcases z with ⟨x, y⟩
  have hsm := contDiffOn_part isOpen_punctured contDiffOn_ca ey
  have hf : DifferentiableAt ℝ (part ca ey) (x, y) :=
    (hsm.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ey_eq_deriv hf
  have hev : (fun t : ℝ => part ca ey (x, t)) =ᶠ[𝓝 y]
      (fun t : ℝ => -t * (3 * x ^ 2 + t ^ 2) / Real.sqrt (rad2 (x, t)) ^ 3) := by
    have hcont : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_punctured.mem_nhds hz)] with t ht
    exact ca_ey ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun t : ℝ => -t * (3 * x ^ 2 + t ^ 2))
      (-(3 * x ^ 2 + 3 * y ^ 2)) y := by
    have h1 : HasDerivAt (fun t : ℝ => 3 * x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (3 * x ^ 2)
    exact ((hasDerivAt_id y).neg.mul h1).congr_deriv (by simp [id]; ring)
  have hden := hasDerivAt_sqrt_pow3_y (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv := hnum.div hden (pow_ne_zero 3 hr)
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma cb_ex_ex {z : Plane} (hz : 0 < rad2 z) :
    part (part cb ex) ex z = -6 * z.1 * z.2 ^ 3 / Real.sqrt (rad2 z) ^ 5 := by
  rcases z with ⟨x, y⟩
  have hsm := contDiffOn_part isOpen_punctured contDiffOn_cb ex
  have hf : DifferentiableAt ℝ (part cb ex) (x, y) :=
    (hsm.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ex_eq_deriv hf
  have hev : (fun t : ℝ => part cb ex (t, y)) =ᶠ[𝓝 x]
      (fun t : ℝ => 2 * y ^ 3 / Real.sqrt (rad2 (t, y)) ^ 3) := by
    have hcont : Continuous (fun t : ℝ => (t, y)) := continuous_id.prodMk continuous_const
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_punctured.mem_nhds hz)] with t ht
    exact cb_ex ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun _ : ℝ => 2 * y ^ 3) 0 x := hasDerivAt_const x _
  have hden := hasDerivAt_sqrt_pow3_x (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hdiv := hnum.div hden (pow_ne_zero 3 hr)
  exact hdiv.congr_deriv (by field_simp [hr]; ring)

private lemma cb_ex_ey {z : Plane} (hz : 0 < rad2 z) :
    part (part cb ex) ey z = 6 * z.1 ^ 2 * z.2 ^ 2 / Real.sqrt (rad2 z) ^ 5 := by
  rcases z with ⟨x, y⟩
  have hsm := contDiffOn_part isOpen_punctured contDiffOn_cb ex
  have hf : DifferentiableAt ℝ (part cb ex) (x, y) :=
    (hsm.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ey_eq_deriv hf
  have hev : (fun t : ℝ => part cb ex (x, t)) =ᶠ[𝓝 y]
      (fun t : ℝ => 2 * t ^ 3 / Real.sqrt (rad2 (x, t)) ^ 3) := by
    have hcont : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_punctured.mem_nhds hz)] with t ht
    exact cb_ex ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (6 * y ^ 2) y :=
    ((hasDerivAt_pow 3 y).const_mul 2).congr_deriv (by ring)
  have hden := hasDerivAt_sqrt_pow3_y (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hsq : Real.sqrt (rad2 (x, y)) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hz)
  have hdiv := hnum.div hden (pow_ne_zero 3 hr)
  exact hdiv.congr_deriv (by field_simp [hr]; rw [hsq]; ring)

private lemma cb_ey_ey {z : Plane} (hz : 0 < rad2 z) :
    part (part cb ey) ey z = -6 * z.1 ^ 3 * z.2 / Real.sqrt (rad2 z) ^ 5 := by
  rcases z with ⟨x, y⟩
  have hsm := contDiffOn_part isOpen_punctured contDiffOn_cb ey
  have hf : DifferentiableAt ℝ (part cb ey) (x, y) :=
    (hsm.contDiffAt (isOpen_punctured.mem_nhds hz)).differentiableAt (by simp)
  apply part_ey_eq_deriv hf
  have hev : (fun t : ℝ => part cb ey (x, t)) =ᶠ[𝓝 y]
      (fun t : ℝ => 2 * x ^ 3 / Real.sqrt (rad2 (x, t)) ^ 3) := by
    have hcont : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_punctured.mem_nhds hz)] with t ht
    exact cb_ey ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hnum : HasDerivAt (fun _ : ℝ => 2 * x ^ 3) 0 y := hasDerivAt_const y _
  have hden := hasDerivAt_sqrt_pow3_y (x := x) (y := y) hz
  have hr : Real.sqrt (rad2 (x, y)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hz)
  have hdiv := hnum.div hden (pow_ne_zero 3 hr)
  exact hdiv.congr_deriv (by field_simp [hr]; ring)

private lemma ca_cb_commute (z : Plane) (hz : 0 < rad2 z) : HessiansCommute ca cb z := by
  rw [comm_iff_of_symm (part_comm isOpen_punctured contDiffOn_ca hz)
      (part_comm isOpen_punctured contDiffOn_cb hz)]
  rw [ca_ex_ex hz, ca_ex_ey hz, ca_ey_ey hz, cb_ex_ex hz, cb_ex_ey hz, cb_ey_ey hz]
  ring

/-! ### Part 4: Obstruction via Green's divergence identity in polar coordinates -/

private noncomputable def Pfield (F G : Plane → ℝ) (z : Plane) : ℝ :=
  part F ex z * part (part G ex) ey z + part F ey z * part (part G ey) ey z

private noncomputable def Qfield (F G : Plane → ℝ) (z : Plane) : ℝ :=
  -(part F ex z * part (part G ex) ex z) - part F ey z * part (part G ex) ey z

private lemma contDiffOn_Pfield {s : Set Plane} {F G : Plane → ℝ} (hs : IsOpen s)
    (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s) :
    ContDiffOn ℝ ∞ (Pfield F G) s :=
  ((contDiffOn_part hs hF ex).mul (contDiffOn_part hs (contDiffOn_part hs hG ex) ey)).add
    ((contDiffOn_part hs hF ey).mul (contDiffOn_part hs (contDiffOn_part hs hG ey) ey))

private lemma contDiffOn_Qfield {s : Set Plane} {F G : Plane → ℝ} (hs : IsOpen s)
    (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s) :
    ContDiffOn ℝ ∞ (Qfield F G) s :=
  ((contDiffOn_part hs hF ex).mul (contDiffOn_part hs (contDiffOn_part hs hG ex) ex)).neg.sub
    ((contDiffOn_part hs hF ey).mul (contDiffOn_part hs (contDiffOn_part hs hG ex) ey))

private lemma part_mul {u v : Plane → ℝ} {z : Plane} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (dir : Plane) :
    part (fun w => u w * v w) dir z = part u dir z * v z + u z * part v dir z := by
  have h : HasFDerivAt (fun w => u w * v w) (u z • fderiv ℝ v z + v z • fderiv ℝ u z) z :=
    hu.hasFDerivAt.mul hv.hasFDerivAt
  rw [part_eq_of_hasFDerivAt h dir]
  simp [part, mul_comm, add_comm]

private lemma part_add {u v : Plane → ℝ} {z : Plane} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (dir : Plane) :
    part (fun w => u w + v w) dir z = part u dir z + part v dir z := by
  have h : HasFDerivAt (fun w => u w + v w) (fderiv ℝ u z + fderiv ℝ v z) z :=
    hu.hasFDerivAt.add hv.hasFDerivAt
  rw [part_eq_of_hasFDerivAt h dir]
  simp [part]

private lemma part_sub {u v : Plane → ℝ} {z : Plane} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (dir : Plane) :
    part (fun w => u w - v w) dir z = part u dir z - part v dir z := by
  have h : HasFDerivAt (fun w => u w - v w) (fderiv ℝ u z - fderiv ℝ v z) z :=
    hu.hasFDerivAt.sub hv.hasFDerivAt
  rw [part_eq_of_hasFDerivAt h dir]
  simp [part]

private lemma part_neg {u : Plane → ℝ} {z : Plane} (hu : DifferentiableAt ℝ u z) (dir : Plane) :
    part (fun w => -u w) dir z = -part u dir z := by
  have h : HasFDerivAt (fun w => -u w) (-fderiv ℝ u z) z :=
    hu.hasFDerivAt.neg
  rw [part_eq_of_hasFDerivAt h dir]
  simp [part]

private lemma div_PQ_eq_zero {s : Set Plane} {F G : Plane → ℝ} (hs : IsOpen s)
    (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s)
    (hcomm : ∀ z ∈ s, HessiansCommute F G z) {z : Plane} (hz : z ∈ s) :
    part (Pfield F G) ex z + part (Qfield F G) ey z = 0 := by
  have dFx := ((contDiffOn_part hs hF ex).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have dFy := ((contDiffOn_part hs hF ey).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have dGxx := ((contDiffOn_part hs (contDiffOn_part hs hG ex) ex).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have dGxy := ((contDiffOn_part hs (contDiffOn_part hs hG ex) ey).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have dGyy := ((contDiffOn_part hs (contDiffOn_part hs hG ey) ey).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hPx : part (Pfield F G) ex z =
      (part (part F ex) ex z * part (part G ex) ey z + part F ex z * part (part (part G ex) ey) ex z) +
      (part (part F ey) ex z * part (part G ey) ey z + part F ey z * part (part (part G ey) ey) ex z) := by
    have h1 := part_add (u := fun w => part F ex w * part (part G ex) ey w)
      (v := fun w => part F ey w * part (part G ey) ey w) (dFx.mul dGxy) (dFy.mul dGyy) ex
    have h2 := part_mul dFx dGxy ex
    have h3 := part_mul dFy dGyy ex
    exact h1.trans (by rw [h2, h3])
  have hQy : part (Qfield F G) ey z =
      -(part (part F ex) ey z * part (part G ex) ex z + part F ex z * part (part (part G ex) ex) ey z) -
      (part (part F ey) ey z * part (part G ex) ey z + part F ey z * part (part (part G ex) ey) ey z) := by
    have h1 := part_sub (u := fun w => -(part F ex w * part (part G ex) ex w))
      (v := fun w => part F ey w * part (part G ex) ey w) (dFx.mul dGxx).neg (dFy.mul dGxy) ey
    have h2 := part_neg (u := fun w => part F ex w * part (part G ex) ex w) (dFx.mul dGxx) ey
    have h3 := part_mul dFx dGxx ey
    have h4 := part_mul dFy dGxy ey
    exact h1.trans (by rw [h2, h3, h4])
  have hFxy : part (part F ex) ey z = part (part F ey) ex z := part_comm hs hF hz
  have hGxy_sym : part (part G ex) ey z = part (part G ey) ex z := part_comm hs hG hz
  have hGx_sym : part (part (part G ex) ey) ex z = part (part (part G ex) ex) ey z :=
    (part_comm hs (contDiffOn_part hs hG ex) hz).symm
  have hGy_eq : part (part (part G ex) ey) ey z = part (part (part G ey) ex) ey z := by
    have hev : part (part G ex) ey =ᶠ[𝓝 z] part (part G ey) ex := by
      filter_upwards [hs.mem_nhds hz] with w hw
      exact part_comm hs hG hw
    exact (part_eventuallyEq hev ey).eq_of_nhds
  have hGy_sym : part (part (part G ey) ey) ex z = part (part (part G ex) ey) ey z := by
    rw [hGy_eq]
    exact (part_comm hs (contDiffOn_part hs hG ey) hz).symm
  have hc := (comm_iff_of_symm hFxy hGxy_sym).mp (hcomm z hz)
  rw [hPx, hQy, hGx_sym, hGy_sym, hFxy]
  rw [hFxy] at hc
  linarith

private lemma polar_mem_s {s : Set Plane} (hconv : Convex ℝ s) (hcirc : ∀ t, circle t ∈ s)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (θ : ℝ) :
    (r * Real.cos θ, r * Real.sin θ) ∈ s := by
  have h1 : circle θ ∈ s := hcirc θ
  have h2 : circle (θ + Real.pi) ∈ s := hcirc (θ + Real.pi)
  have ha : 0 ≤ (1 + r) / 2 := by linarith
  have hb : 0 ≤ (1 - r) / 2 := by linarith
  have hab : (1 + r) / 2 + (1 - r) / 2 = 1 := by ring
  have hmem := hconv h1 h2 ha hb hab
  convert hmem using 1
  ext <;> simp [circle, Real.cos_add_pi, Real.sin_add_pi] <;> ring

private lemma part4 :
    ¬ ∃ (s : Set Plane) (F G : Plane → ℝ),
      IsOpen s ∧ Convex ℝ s ∧ (∀ t, circle t ∈ s) ∧
      ContDiffOn ℝ ∞ F s ∧ ContDiffOn ℝ ∞ G s ∧
      (∀ z ∈ s, HessiansCommute F G z) ∧
      (∀ t, F =ᶠ[𝓝 (circle t)] ca) ∧ (∀ t, G =ᶠ[𝓝 (circle t)] cb) := by
  rintro ⟨s, F, G, hs, hconv, hcirc, hF, hG, hcomm, hFca, hGcb⟩
  let P := Pfield F G
  let Q := Qfield F G
  have hP : ContDiffOn ℝ ∞ P s := contDiffOn_Pfield hs hF hG
  have hQ : ContDiffOn ℝ ∞ Q s := contDiffOn_Qfield hs hF hG
  let pol : ℝ → ℝ → Plane := fun r θ => (r * Real.cos θ, r * Real.sin θ)
  let g : ℝ → ℝ → ℝ := fun r θ => r * (P (pol r θ) * Real.cos θ + Q (pol r θ) * Real.sin θ)
  let g' : ℝ → ℝ → ℝ := fun r θ =>
    (P (pol r θ) * Real.cos θ + Q (pol r θ) * Real.sin θ) +
    r * ((Real.cos θ * part P ex (pol r θ) + Real.sin θ * part P ey (pol r θ)) * Real.cos θ +
         (Real.cos θ * part Q ex (pol r θ) + Real.sin θ * part Q ey (pol r θ)) * Real.sin θ)
  let h : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), g r θ
  have hpol_cont : Continuous (fun p : ℝ × ℝ => pol p.1 p.2) :=
    (continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))
  have hpol_mem : ∀ p : Set.Icc (0 : ℝ) 1 × ℝ, pol p.1.1 p.2 ∈ s := fun p =>
    polar_mem_s hconv hcirc p.1.2.1 p.1.2.2 p.2
  have hP_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => P (pol p.1.1 p.2)) :=
    hP.continuousOn.comp_continuous (hpol_cont.comp (continuous_subtype_val.prodMap continuous_id))
      hpol_mem
  have hQ_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => Q (pol p.1.1 p.2)) :=
    hQ.continuousOn.comp_continuous (hpol_cont.comp (continuous_subtype_val.prodMap continuous_id))
      hpol_mem
  have hg_cont_sub : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => g p.1.1 p.2) := by
    refine (continuous_subtype_val.comp continuous_fst).mul ?_
    exact (hP_cont.mul (Real.continuous_cos.comp continuous_snd)).add
      (hQ_cont.mul (Real.continuous_sin.comp continuous_snd))
  have hh_cont : ContinuousOn h (Set.Icc 0 1) := by
    have hsub : Continuous (fun r : Set.Icc (0 : ℝ) 1 => h r.1) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont_sub 0 (2 * Real.pi)
    exact continuousOn_iff_continuous_domRestrict.mpr hsub
  have hPx_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => part P ex (pol p.1.1 p.2)) :=
    (contDiffOn_part hs hP ex).continuousOn.comp_continuous
      (hpol_cont.comp (continuous_subtype_val.prodMap continuous_id)) hpol_mem
  have hPy_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => part P ey (pol p.1.1 p.2)) :=
    (contDiffOn_part hs hP ey).continuousOn.comp_continuous
      (hpol_cont.comp (continuous_subtype_val.prodMap continuous_id)) hpol_mem
  have hQx_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => part Q ex (pol p.1.1 p.2)) :=
    (contDiffOn_part hs hQ ex).continuousOn.comp_continuous
      (hpol_cont.comp (continuous_subtype_val.prodMap continuous_id)) hpol_mem
  have hQy_cont : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => part Q ey (pol p.1.1 p.2)) :=
    (contDiffOn_part hs hQ ey).continuousOn.comp_continuous
      (hpol_cont.comp (continuous_subtype_val.prodMap continuous_id)) hpol_mem
  have hg'_cont_sub : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => g' p.1.1 p.2) := by
    have hc : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => Real.cos p.2) :=
      Real.continuous_cos.comp continuous_snd
    have hs' : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => Real.sin p.2) :=
      Real.continuous_sin.comp continuous_snd
    have hr : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ => p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    exact ((hP_cont.mul hc).add (hQ_cont.mul hs')).add
      (hr.mul ((((hc.mul hPx_cont).add (hs'.mul hPy_cont)).mul hc).add
               (((hc.mul hQx_cont).add (hs'.mul hQy_cont)).mul hs')))
  have hK : IsCompact ((Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg'_cont_sub.continuousOn
  have hh_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h 0 r := by
    intro r hr
    have hg_r_deriv : ∀ θ : ℝ, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun x => g x θ) (g' ρ θ) ρ := by
      intro θ ρ hρ
      have hmem : pol ρ θ ∈ s := polar_mem_s hconv hcirc (le_of_lt hρ.1) (le_of_lt hρ.2) θ
      have hPdiff : DifferentiableAt ℝ P (pol ρ θ) :=
        (hP.contDiffAt (hs.mem_nhds hmem)).differentiableAt (by simp)
      have hQdiff : DifferentiableAt ℝ Q (pol ρ θ) :=
        (hQ.contDiffAt (hs.mem_nhds hmem)).differentiableAt (by simp)
      have hγ : HasDerivAt (fun x => pol x θ) (Real.cos θ, Real.sin θ) ρ :=
        ((hasDerivAt_id ρ).mul_const (Real.cos θ)).prodMk
          ((hasDerivAt_id ρ).mul_const (Real.sin θ)) |>.congr_deriv (by simp)
      have hPd := hasDerivAt_comp_plane (γ := fun x => pol x θ) hPdiff hγ
      have hQd := hasDerivAt_comp_plane (γ := fun x => pol x θ) hQdiff hγ
      have hcomb := (hPd.mul_const (Real.cos θ)).add (hQd.mul_const (Real.sin θ))
      have hmul := (hasDerivAt_id ρ).mul hcomb
      exact hmul.congr_deriv (by simp only [Pi.add_apply, id_eq, one_mul, g'])
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := MeasureTheory.volume) (F := g) (F' := g') (bound := fun _ => C) (s := Set.Ioo 0 1)
      (a := 0) (b := 2 * Real.pi) (x₀ := r)
      (isOpen_Ioo.mem_nhds hr)
      (by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with ρ hρ
        have hcontθ : Continuous (fun θ : ℝ => g ρ θ) :=
          hg_cont_sub.comp (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => ((⟨ρ, le_of_lt hρ.1, le_of_lt hρ.2⟩ : Set.Icc (0 : ℝ) 1), θ)))
        exact hcontθ.aestronglyMeasurable)
      (by
        have hcontθ : Continuous (fun θ : ℝ => g r θ) :=
          hg_cont_sub.comp (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => ((⟨r, le_of_lt hr.1, le_of_lt hr.2⟩ : Set.Icc (0 : ℝ) 1), θ)))
        exact hcontθ.intervalIntegrable 0 (2 * Real.pi))
      (by
        have hcontθ : Continuous (fun θ : ℝ => g' r θ) :=
          hg'_cont_sub.comp (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => ((⟨r, le_of_lt hr.1, le_of_lt hr.2⟩ : Set.Icc (0 : ℝ) 1), θ)))
        exact hcontθ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ hθ ρ hρ => by
        have hθ' : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          exact ⟨le_of_lt hθ.1, hθ.2⟩
        exact hC (⟨ρ, le_of_lt hρ.1, le_of_lt hρ.2⟩, θ) ⟨Set.mem_univ _, hθ'⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ ρ hρ => hg_r_deriv θ ρ hρ)
    have hftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), g' r θ = 0 := by
      let ψ : ℝ → ℝ := fun θ => P (pol r θ) * Real.sin θ - Q (pol r θ) * Real.cos θ
      have hψ_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt ψ (g' r θ) θ := by
        intro θ _
        have hmem : pol r θ ∈ s := polar_mem_s hconv hcirc (le_of_lt hr.1) (le_of_lt hr.2) θ
        have hPdiff : DifferentiableAt ℝ P (pol r θ) :=
          (hP.contDiffAt (hs.mem_nhds hmem)).differentiableAt (by simp)
        have hQdiff : DifferentiableAt ℝ Q (pol r θ) :=
          (hQ.contDiffAt (hs.mem_nhds hmem)).differentiableAt (by simp)
        have hγ : HasDerivAt (fun t => pol r t) (-(r * Real.sin θ), r * Real.cos θ) θ := by
          have h1 : HasDerivAt (fun t => r * Real.cos t) (-(r * Real.sin θ)) θ :=
            ((Real.hasDerivAt_cos θ).const_mul r).congr_deriv (by ring)
          have h2 : HasDerivAt (fun t => r * Real.sin t) (r * Real.cos θ) θ :=
            (Real.hasDerivAt_sin θ).const_mul r
          exact h1.prodMk h2
        have hPd := hasDerivAt_comp_plane (γ := fun t => pol r t) hPdiff hγ
        have hQd := hasDerivAt_comp_plane (γ := fun t => pol r t) hQdiff hγ
        have hterm1 := hPd.mul (Real.hasDerivAt_sin θ)
        have hterm2 := hQd.mul (Real.hasDerivAt_cos θ)
        have hsub := hterm1.sub hterm2
        have hdiv0 : part P ex (pol r θ) + part Q ey (pol r θ) = 0 :=
          div_PQ_eq_zero hs hF hG hcomm hmem
        exact hsub.congr_deriv (by
          dsimp only [g']
          linear_combination -r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) * hdiv0)
      have hg'_int : IntervalIntegrable (fun θ => g' r θ) MeasureTheory.volume 0 (2 * Real.pi) := by
        have hcontθ : Continuous (fun θ : ℝ => g' r θ) :=
          hg'_cont_sub.comp (continuous_const.prodMk continuous_id : Continuous (fun θ : ℝ => ((⟨r, le_of_lt hr.1, le_of_lt hr.2⟩ : Set.Icc (0 : ℝ) 1), θ)))
        exact hcontθ.intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hψ_deriv hg'_int]
      simp [ψ, pol, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
    have hd := hdiff_int.2
    rwa [hftc] at hd
  have hh_eq : h 1 = h 0 := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) (by norm_num : (0 : ℝ) < 1)
      hh_cont hh_deriv
    linarith
  have hh0 : h 0 = 0 := by
    simp [h, g]
  have hh1_zero : h 1 = 0 := hh_eq.trans hh0
  have hg1 : ∀ θ : ℝ, g 1 θ = 24 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    have hpol1 : pol 1 θ = circle θ := by
      simp [pol, circle]
    have hrad : rad2 (circle θ) = 1 := by
      simp [rad2, circle, Real.cos_sq_add_sin_sq]
    have hrad_pos : 0 < rad2 (circle θ) := by rw [hrad]; norm_num
    have hsqrt : Real.sqrt (rad2 (circle θ)) = 1 := by rw [hrad, Real.sqrt_one]
    have hFx : part F ex (circle θ) = part ca ex (circle θ) :=
      (part_eventuallyEq (hFca θ) ex).eq_of_nhds
    have hFy : part F ey (circle θ) = part ca ey (circle θ) :=
      (part_eventuallyEq (hFca θ) ey).eq_of_nhds
    have hGxx : part (part G ex) ex (circle θ) = part (part cb ex) ex (circle θ) :=
      (part_eventuallyEq (part_eventuallyEq (hGcb θ) ex) ex).eq_of_nhds
    have hGxy : part (part G ex) ey (circle θ) = part (part cb ex) ey (circle θ) :=
      (part_eventuallyEq (part_eventuallyEq (hGcb θ) ex) ey).eq_of_nhds
    have hGyy : part (part G ey) ey (circle θ) = part (part cb ey) ey (circle θ) :=
      (part_eventuallyEq (part_eventuallyEq (hGcb θ) ey) ey).eq_of_nhds
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    dsimp only [g, P, Q, Pfield, Qfield]
    rw [hpol1, hFx, hFy, hGxx, hGxy, hGyy,
      ca_ex hrad_pos, ca_ey hrad_pos, cb_ex_ex hrad_pos, cb_ex_ey hrad_pos, cb_ey_ey hrad_pos,
      hsqrt]
    simp only [circle, one_pow, div_one, one_mul]
    calc
      (Real.cos θ * (Real.cos θ ^ 2 + 3 * Real.sin θ ^ 2) * (6 * Real.cos θ ^ 2 * Real.sin θ ^ 2) +
            -Real.sin θ * (3 * Real.cos θ ^ 2 + Real.sin θ ^ 2) * (-6 * Real.cos θ ^ 3 * Real.sin θ)) *
          Real.cos θ +
        (-(Real.cos θ * (Real.cos θ ^ 2 + 3 * Real.sin θ ^ 2) * (-6 * Real.cos θ * Real.sin θ ^ 3)) -
            -Real.sin θ * (3 * Real.cos θ ^ 2 + Real.sin θ ^ 2) * (6 * Real.cos θ ^ 2 * Real.sin θ ^ 2)) *
          Real.sin θ
          = 24 * Real.cos θ ^ 2 * Real.sin θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
      _ = 24 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by rw [hsc]; ring
  have hh1_pos : 0 < h 1 := by
    have hrewrite : h 1 = ∫ θ in (0 : ℝ)..(2 * Real.pi), 24 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
      simp only [h, hg1]
    rw [hrewrite]
    apply intervalIntegral.integral_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
    · exact ((continuous_const.mul (Real.continuous_cos.pow 2)).mul
        (Real.continuous_sin.pow 2)).continuousOn
    · intro θ _
      positivity
    · refine ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
      positivity
  linarith

end OMA_mo_442256_Proof

theorem OMA.solution : type_of% @OMA.S_mo_442256.main :=
  ⟨OMA_mo_442256_Proof.part1,
   OMA_mo_442256_Proof.contDiffOn_ca,
   OMA_mo_442256_Proof.contDiffOn_cb,
   OMA_mo_442256_Proof.ca_cb_commute,
   OMA_mo_442256_Proof.part4⟩
