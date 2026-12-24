import OMAStatements.S_mo_104624

open OMA.S_mo_104624
open scoped ContDiff Topology
open Filter

namespace OMA.P_mo_104624

noncomputable def bump : ContDiffBump (0 : E 2) := ⟨1, 2, by norm_num, by norm_num⟩
noncomputable def q (x : E 2) : ℝ := x 0 * x 1
noncomputable def h (x : E 2) : ℝ := bump x * q x

lemma hs : ContDiff ℝ ∞ h := bump.contDiff.mul (by unfold q; fun_prop)

lemma ds {f : E 2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (D i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma dcompact {f : E 2 → ℝ} (hf : HasCompactSupport f) (i : Fin 2) :
    HasCompactSupport (D i f) := hf.fderiv_apply ℝ (Pi.single i 1)

lemma dcongr {f g : E 2 → ℝ} {x : E 2} (he : f =ᶠ[𝓝 x] g) (i : Fin 2) :
    D i f =ᶠ[𝓝 x] D i g := by
  have hh : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := he.fderiv
  exact hh.mono fun y hy => by simp only [D, hy]

@[simp] lemma dconst (i : Fin 2) (a : ℝ) : D i (fun _ : E 2 => a) = fun _ => 0 := by
  ext x
  simp [D]

lemma dq0 : D 0 q = fun x => x 1 := by
  ext x
  unfold D q
  rw [fderiv_fun_mul (by fun_prop) (by fun_prop), fderiv_apply differentiableAt_id,
    fderiv_apply differentiableAt_id]
  simp [Pi.single_apply]

lemma dq1 : D 1 q = fun x => x 0 := by
  ext x
  unfold D q
  rw [fderiv_fun_mul (by fun_prop) (by fun_prop), fderiv_apply differentiableAt_id,
    fderiv_apply differentiableAt_id]
  simp [Pi.single_apply]

lemma dproj (i j : Fin 2) (x : E 2) :
    D i (fun y : E 2 => y j) x = (Pi.single i (1 : ℝ) : E 2) j := by
  change (fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j) x) (Pi.single i 1) = _
  simp

lemma hlocal {x : E 2} (hx : ‖x‖ < 1) : h =ᶠ[𝓝 x] q :=
  (bump.eventuallyEq_one_of_mem_ball (by simpa [bump, Metric.mem_ball, dist_zero_right] using hx)).mono
    (fun y hy => by simp [h, hy])

lemma hdiag (i : Fin 2) {x : E 2} (hx : ‖x‖ < 1) : D i (D i h) x = 0 := by
  have he := (dcongr (dcongr (hlocal hx) i) i).eq_of_nhds
  rw [he]
  fin_cases i <;> simp [dq0, dq1, dproj, Pi.single_apply]

lemma hmix : D 0 (D 1 h) 0 = 1 := by
  rw [(dcongr (dcongr (hlocal (x := 0) (by simp)) 1) 0).eq_of_nhds, dq1]
  simp [dproj, Pi.single_apply]

noncomputable def sc (f : E 2 → ℝ) (x : E 2) : ℝ := (1/16 : ℝ) • f ((4 : ℝ) • x)

lemma scs {f : E 2 → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (sc f) :=
  (hf.comp (contDiff_id.const_smul _)).const_smul _

lemma dsc (i : Fin 2) (f : E 2 → ℝ) :
    D i (sc f) = fun x => (1/4 : ℝ) • D i f ((4 : ℝ) • x) := by
  ext x
  change fderiv ℝ ((1/16 : ℝ) • (fun y : E 2 => f ((4 : ℝ) • y))) x (Pi.single i 1) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul]
  simp only [D, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma ddsc (i j : Fin 2) (f : E 2 → ℝ) (x : E 2) :
    D i (D j (sc f)) x = D i (D j f) ((4 : ℝ) • x) := by
  rw [dsc]
  change fderiv ℝ ((1/4 : ℝ) • (fun y : E 2 => D j f ((4 : ℝ) • y))) x (Pi.single i 1) = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul]
  simp only [D, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma da {f g : E 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    D i (fun x => f x + g x) = fun x => D i f x + D i g x := by
  ext x
  simp [D, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]

noncomputable def seq : ℕ → E 2 → ℝ
  | 0 => fun _ => 0
  | k+1 => fun x => h x + sc (seq k) x

lemma seqs (k : ℕ) : ContDiff ℝ ∞ (seq k) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih => exact hs.add (scs ih)

lemma hzero {x : E 2} (hx : 2 < ‖x‖) : h x = 0 := by
  simp [h, bump.zero_of_le_dist (by simpa [bump, dist_zero_right] using hx.le)]

lemma seqzero (k : ℕ) (x : E 2) (hx : 2 < ‖x‖) : seq k x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [seq, hzero hx, zero_add, sc]
    rw [ih _ (by rw [norm_smul]; norm_num; linarith), smul_zero]

lemma seqcompact (k : ℕ) : HasCompactSupport (seq k) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E 2) 2)
  intro x hx
  apply seqzero
  simpa [Metric.mem_closedBall, dist_zero_right] using hx

lemma seqdiagzero (k : ℕ) (i : Fin 2) {x : E 2} (hx : 2 < ‖x‖) :
    D i (D i (seq k)) x = 0 := by
  have he : seq k =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually_const_lt hx).mono fun y hy => seqzero k y hy
  rw [(dcongr (dcongr he i) i).eq_of_nhds]
  simp [D]

lemma seqdd (k : ℕ) (i j : Fin 2) (x : E 2) :
    D i (D j (seq (k+1))) x = D i (D j h) x + D i (D j (seq k)) ((4 : ℝ) • x) := by
  rw [seq, da hs (scs (seqs k)), da (ds hs j) (ds (scs (seqs k)) j)]
  simp only [ddsc]

lemma seqmix (k : ℕ) : D 0 (D 1 (seq k)) 0 = k := by
  induction k with
  | zero => simp [seq]
  | succ k ih => rw [seqdd, smul_zero, ih, hmix, Nat.cast_succ]; ring

set_option maxHeartbeats 1000000 in
lemma bounds : ∃ K : ℝ, 1 ≤ K ∧ (∀ x, |h x| ≤ K) ∧
    ∀ i x, |D i (D i h) x| ≤ K := by
  have hc : HasCompactSupport h := bump.hasCompactSupport.mul_right
  obtain ⟨A, hA⟩ := hs.continuous.bounded_above_of_compact_support hc
  obtain ⟨B, hB⟩ := (ds (ds hs 0) 0).continuous.bounded_above_of_compact_support
    (dcompact (dcompact hc 0) 0)
  obtain ⟨C, hC⟩ := (ds (ds hs 1) 1).continuous.bounded_above_of_compact_support
    (dcompact (dcompact hc 1) 1)
  refine ⟨max 1 (max A (max B C)), le_max_left _ _, fun x => ?_, fun i x => ?_⟩
  · exact (hA x).trans (le_max_of_le_right (le_max_left _ _))
  · fin_cases i
    · exact (hB x).trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · exact (hC x).trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

lemma seqbound {K : ℝ} (hK : 1 ≤ K) (hK₁ : ∀ x, |h x| ≤ K) (k : ℕ) (x : E 2) :
    |seq k x| ≤ 2*K := by
  induction k generalizing x with
  | zero => simp [seq]; linarith
  | succ k ih =>
    rw [seq]
    refine (abs_add_le _ _).trans ?_
    simp only [sc, smul_eq_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1/16 by norm_num)]
    linarith [hK₁ x, ih ((4:ℝ) • x)]

lemma seqdiag {K : ℝ} (hK : 1 ≤ K) (hK₂ : ∀ i x, |D i (D i h) x| ≤ K)
    (k : ℕ) (i : Fin 2) (x : E 2) : |D i (D i (seq k)) x| ≤ K := by
  induction k generalizing x with
  | zero => simp [seq]; linarith
  | succ k ih =>
    rw [seqdd]
    by_cases hx : ‖x‖ < 1
    · simpa [hdiag i hx] using ih ((4:ℝ) • x)
    · rw [seqdiagzero k i (by rw [norm_smul]; norm_num; linarith), add_zero]
      exact hK₂ i x

lemma sb {f : E 2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (a : ℝ) :
    SmoothBounded (fun x => a + f x) := by
  refine ⟨contDiff_const.add hf, fun j => ?_⟩
  obtain ⟨B, hB⟩ := (hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).bounded_above_of_compact_support (hc.iteratedFDeriv j)
  cases j with
  | zero =>
    refine ⟨|a| + B, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (le_refl _) (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB x))
  | succ j =>
    refine ⟨B, fun x => ?_⟩
    have hle : ((j+1 : ℕ) : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl _
    rw [fun_iteratedFDeriv_add_apply contDiff_const.contDiffAt (hf.of_le hle).contDiffAt,
      iteratedFDeriv_const_of_ne (by simp)]
    simpa using hB x

lemma sbconst (a : ℝ) : SmoothBounded (fun _ : E 2 => a) := by
  simpa using sb (f := fun _ => 0) contDiff_const HasCompactSupport.zero a

end OMA.P_mo_104624

open OMA.P_mo_104624

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_104624.main) := by
  intro H
  obtain ⟨K, hK, hKh, hKd⟩ := bounds
  let B : ℝ := 20*K
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice (sbconst (-2*B)).2
  obtain ⟨C, hC⟩ := H 2 (by decide) 1 1 4 (by norm_num) (by norm_num) P
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let g := seq k
  let f : E 2 → ℝ := fun x => B + g x
  let l : E 2 → ℝ := fun x => D 0 (D 0 g) x + D 1 (D 1 g) x
  let d : E 2 → ℝ := fun x => (2*g x - l x) / f x
  let c : E 2 → ℝ := fun x => -1 + d x
  have hg := seqs k
  have hgc := seqcompact k
  have hf : ContDiff ℝ ∞ f := contDiff_const.add hg
  have hl : ContDiff ℝ ∞ l := (ds (ds hg 0) 0).add (ds (ds hg 1) 1)
  have hlc : HasCompactSupport l := (dcompact (dcompact hgc 0) 0).add (dcompact (dcompact hgc 1) 1)
  have hgb := seqbound hK hKh k
  have hlb (x : E 2) : |l x| ≤ 2*K :=
    (abs_add_le _ _).trans (by linarith [seqdiag hK hKd k 0 x, seqdiag hK hKd k 1 x])
  have hfp (x : E 2) : 0 < f x := by
    dsimp [f, B]; linarith [(abs_le.mp (hgb x)).1]
  have hd : ContDiff ℝ ∞ d :=
    ((contDiff_const.mul hg).sub hl).div hf (fun x => (hfp x).ne')
  have hdc : HasCompactSupport d := by
    simp only [d, div_eq_mul_inv]
    exact (hgc.mul_left.sub hlc).mul_right
  have hdb (x : E 2) : |d x| ≤ 1 := by
    rw [show d x = (2*g x - l x) / f x from rfl, abs_div, abs_of_pos (hfp x), div_le_one (hfp x)]
    have hv := abs_add_le (2*g x) (-l x)
    rw [abs_neg, ← sub_eq_add_neg] at hv
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hv
    dsimp [f, B]
    linarith [hgb x, hlb x, (abs_le.mp (hgb x)).1]
  have hfd (i : Fin 2) : D i f = D i g := by ext x; simp [f, D]
  specialize hC (fun i j _ => if i = j then 1 else 0) (fun _ _ => 0) c (fun _ => -2*B) f
    (fun i j => sbconst _) (fun _ => sbconst _) (sb hd hdc (-1)) (sbconst _) (sb hg hgc B)
    (by intro i j x; split <;> norm_num) (by simp) (by intro x; dsimp [c]; have := abs_le.mp (hdb x); rw [abs_le]; constructor <;> linarith)
    (by intro x; dsimp [c]; exact by linarith [(abs_le.mp (hdb x)).2])
    (by intro x ξ; simp [Fin.sum_univ_two, pow_two])
    hP
    (by intro x; simp [Fin.sum_univ_two, hfd, l, c, d]; field_simp [(hfp x).ne']; dsimp [f]; ring)
    0 0 1
  rw [hfd, seqmix, abs_of_nonneg (by positivity)] at hC
  exact (not_lt_of_ge hC) hk
