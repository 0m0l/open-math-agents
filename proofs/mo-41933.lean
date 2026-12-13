import OMAStatements.S_mo_41933
import Mathlib

namespace OMA.W232

abbrev Sm (f : ℂ → ℂ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f

noncomputable def Dv (v : ℂ) (f : ℂ → ℂ) : ℂ → ℂ := fun z => fderiv ℝ f z v

lemma Sm.diff {f : ℂ → ℂ} (hf : Sm f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma Dv_sm (v : ℂ) {f : ℂ → ℂ} (hf : Sm f) : Sm (Dv v f) :=
  ((contDiff_infty_iff_fderiv.1 hf).2).clm_apply contDiff_const

lemma Dv_mul (v : ℂ) {f g : ℂ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    Dv v (fun y => f y * g y) z = Dv v f z * g z + f z * Dv v g z := by
  unfold Dv
  have h := ((hf z).hasFDerivAt.mul (hg z).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y * g y) z = _ at h
  rw [h]
  simp [smul_eq_mul]
  ring

lemma Dv_lin (v c : ℂ) {f g : ℂ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    Dv v (fun y => f y + c * g y) z = Dv v f z + c * Dv v g z := by
  unfold Dv
  have h := ((hf z).hasFDerivAt.add ((hg z).hasFDerivAt.const_mul c)).fderiv
  change fderiv ℝ (fun y => f y + c * g y) z = _ at h
  rw [h]
  simp [smul_eq_mul]

lemma Dv_sub (v : ℂ) {f g : ℂ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    Dv v (fun y => f y - g y) z = Dv v f z - Dv v g z := by
  unfold Dv
  have h := ((hf z).hasFDerivAt.sub (hg z).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y - g y) z = _ at h
  rw [h]
  simp

lemma Dv_id (v z : ℂ) : Dv v (fun y => y) z = v := by
  unfold Dv
  have h := (hasFDerivAt_id (𝕜 := ℝ) z).fderiv
  change fderiv ℝ (fun y : ℂ => y) z = _ at h
  rw [h]
  simp

lemma Dv_negid (v z : ℂ) : Dv v (fun y => -y) z = -v := by
  unfold Dv
  have h := ((hasFDerivAt_id (𝕜 := ℝ) z).neg).fderiv
  change fderiv ℝ (fun y : ℂ => -y) z = _ at h
  rw [h]
  simp

lemma Dv_conj (v z : ℂ) : Dv v (fun y => starRingEnd ℂ y) z = starRingEnd ℂ v := by
  unfold Dv
  have h : HasFDerivAt (fun y : ℂ => starRingEnd ℂ y) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    Complex.conjCLE.hasFDerivAt
  rw [h.fderiv]
  simp

lemma Dv_Dv (v w : ℂ) {f : ℂ → ℂ} (hf : Sm f) (z : ℂ) :
    Dv v (Dv w f) z = fderiv ℝ (fderiv ℝ f) z v w := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((contDiff_infty_iff_fderiv.1 hf).2.differentiable (by simp)) z
  have := (h2.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv
  unfold Dv
  rw [this]
  simp

lemma Dv_comm (v w : ℂ) {f : ℂ → ℂ} (hf : Sm f) (z : ℂ) :
    Dv v (Dv w f) z = Dv w (Dv v f) z := by
  rw [Dv_Dv v w hf, Dv_Dv w v hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))) v w

noncomputable def L (f : ℂ → ℂ) (z : ℂ) : ℂ := Dv 1 (Dv 1 f) z + Dv Complex.I (Dv Complex.I f) z

lemma QP {f : ℂ → ℂ} (hf : Sm f) (z : ℂ) :
    Dv 1 (fun y => Dv 1 f y + (-Complex.I) * Dv Complex.I f y) z +
      Complex.I * Dv Complex.I (fun y => Dv 1 f y + (-Complex.I) * Dv Complex.I f y) z = L f z := by
  rw [Dv_lin _ _ (Dv_sm 1 hf).diff (Dv_sm Complex.I hf).diff,
    Dv_lin _ _ (Dv_sm 1 hf).diff (Dv_sm Complex.I hf).diff, Dv_comm 1 Complex.I hf]
  unfold L
  linear_combination (-(Dv Complex.I (Dv Complex.I f) z)) * Complex.I_mul_I

lemma PQ {f : ℂ → ℂ} (hf : Sm f) (z : ℂ) :
    Dv 1 (fun y => Dv 1 f y + Complex.I * Dv Complex.I f y) z +
      (-Complex.I) * Dv Complex.I (fun y => Dv 1 f y + Complex.I * Dv Complex.I f y) z = L f z := by
  rw [Dv_lin _ _ (Dv_sm 1 hf).diff (Dv_sm Complex.I hf).diff,
    Dv_lin _ _ (Dv_sm 1 hf).diff (Dv_sm Complex.I hf).diff, Dv_comm 1 Complex.I hf]
  unfold L
  linear_combination (-(Dv Complex.I (Dv Complex.I f) z)) * Complex.I_mul_I

lemma Q_zmul {g : ℂ → ℂ} (hg : Differentiable ℝ g) (z : ℂ) :
    Dv 1 (fun y => -y * g y) z + Complex.I * Dv Complex.I (fun y => -y * g y) z =
      -z * (Dv 1 g z + Complex.I * Dv Complex.I g z) := by
  have hn : Differentiable ℝ (fun y : ℂ => -y) := differentiable_id.neg
  rw [Dv_mul 1 hn hg, Dv_mul Complex.I hn hg, Dv_negid, Dv_negid]
  linear_combination (-(g z)) * Complex.I_mul_I

lemma P_conjmul {g : ℂ → ℂ} (hg : Differentiable ℝ g) (z : ℂ) :
    Dv 1 (fun y => starRingEnd ℂ y * g y) z +
        (-Complex.I) * Dv Complex.I (fun y => starRingEnd ℂ y * g y) z =
      starRingEnd ℂ z * (Dv 1 g z + (-Complex.I) * Dv Complex.I g z) := by
  have hc : Differentiable ℝ (fun y : ℂ => starRingEnd ℂ y) := Complex.conjCLE.differentiable
  rw [Dv_mul 1 hc hg, Dv_mul Complex.I hc hg, Dv_conj, Dv_conj]
  simp only [map_one, Complex.conj_I]
  linear_combination (g z) * Complex.I_mul_I

lemma Dv_add (v : ℂ) {f g : ℂ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (z : ℂ) :
    Dv v (fun y => f y + g y) z = Dv v f z + Dv v g z := by
  unfold Dv
  have h := ((hf z).hasFDerivAt.add (hg z).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y + g y) z = _ at h
  rw [h]
  simp

noncomputable def fa (n1 n2 : ℂ → ℂ) : ℂ → ℂ := fun y => y * n1 y + n2 y

noncomputable def fb (n1 n2 : ℂ → ℂ) : ℂ → ℂ := fun y => starRingEnd ℂ y * n2 y - n1 y

lemma conj_sm : Sm (fun y : ℂ => starRingEnd ℂ y) := Complex.conjCLE.contDiff

lemma fa_sm {n1 n2 : ℂ → ℂ} (h1 : Sm n1) (h2 : Sm n2) : Sm (fa n1 n2) :=
  (contDiff_id.mul h1).add h2

lemma fb_sm {n1 n2 : ℂ → ℂ} (h1 : Sm n1) (h2 : Sm n2) : Sm (fb n1 n2) :=
  (conj_sm.mul h2).sub h1

lemma Dva (v : ℂ) {n1 n2 : ℂ → ℂ} (h1 : Differentiable ℝ n1) (h2 : Differentiable ℝ n2) (z : ℂ) :
    Dv v (fa n1 n2) z = v * n1 z + z * Dv v n1 z + Dv v n2 z := by
  unfold fa
  have hid : Differentiable ℝ (fun y : ℂ => y) := differentiable_id
  rw [Dv_add v (f := fun y => y * n1 y) (hid.mul h1) h2, Dv_mul v hid h1, Dv_id]

lemma Dvb (v : ℂ) {n1 n2 : ℂ → ℂ} (h1 : Differentiable ℝ n1) (h2 : Differentiable ℝ n2) (z : ℂ) :
    Dv v (fb n1 n2) z = starRingEnd ℂ v * n2 z + starRingEnd ℂ z * Dv v n2 z - Dv v n1 z := by
  unfold fb
  have hc : Differentiable ℝ (fun y : ℂ => starRingEnd ℂ y) := Complex.conjCLE.differentiable
  rw [Dv_sub v (f := fun y => starRingEnd ℂ y * n2 y) (hc.mul h2) h1, Dv_mul v hc h2, Dv_conj]

lemma harm {f : ℂ → ℂ} (hf : Sm f) (hL : ∀ z, L f z = 0) :
    InnerProductSpace.HarmonicOnNhd f Set.univ := by
  intro x _
  refine ⟨hf.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤)),
    Filter.Eventually.of_forall (fun z => ?_)⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  have := hL z
  unfold L at this
  rw [Dv_Dv 1 1 hf, Dv_Dv Complex.I Complex.I hf] at this
  simpa using this

lemma zero_of {f : ℂ → ℂ} (hf : Sm f) (hL : ∀ z, L f z = 0)
    (ht : Filter.Tendsto (fun z => ‖f z‖) (Bornology.cobounded ℂ) (nhds 0)) : ∀ z, f z = 0 := by
  have hev : ∀ᶠ z in Bornology.cobounded ℂ, ‖f z‖ < 1 := (tendsto_order.1 ht).2 1 zero_lt_one
  obtain ⟨r, -, hr⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0:ℂ)).eventually_iff.1 hev
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hb : Bornology.IsBounded (Set.range f) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max C 1, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ Metric.closedBall (0:ℂ) r
    · exact le_trans (hC z hz) (le_max_left _ _)
    · exact le_trans (hr hz).le (le_max_right _ _)
  have hconst := InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant f (harm hf hL) hb
  intro z
  have h1 : Filter.Tendsto (fun w => ‖f w‖) (Bornology.cobounded ℂ) (nhds ‖f z‖) := by
    have : (fun w => ‖f w‖) = fun _ => ‖f z‖ := funext (fun w => by rw [hconst w z])
    rw [this]
    exact tendsto_const_nhds
  exact norm_eq_zero.1 (tendsto_nhds_unique h1 ht)

lemma small {n : ℂ → ℂ}
    (t : Filter.Tendsto (fun z => ‖z‖ * ‖n z‖) (Bornology.cobounded ℂ) (nhds 0)) :
    Filter.Tendsto (fun z => ‖n z‖) (Bornology.cobounded ℂ) (nhds 0) :=
  squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    ((eventually_cobounded_le_norm (1:ℝ)).mono (fun z hz => by nlinarith [norm_nonneg (n z)])) t

lemma Dne (z : ℂ) : (1 + z * starRingEnd ℂ z) ≠ 0 := by
  rw [Complex.mul_conj']
  have : (1 + (‖z‖ : ℂ) ^ 2) = ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact Complex.ofReal_ne_zero.2 (by positivity)

lemma aux {n1 n2 : ℂ → ℂ} (h1 : Sm n1) (h2 : Sm n2)
    (E1 : ∀ z, (1 + z * starRingEnd ℂ z) * (Dv 1 n1 z + Complex.I * Dv Complex.I n1 z) = 2 * n2 z)
    (E2 : ∀ z, (1 + z * starRingEnd ℂ z) * (Dv 1 n2 z + (-Complex.I) * Dv Complex.I n2 z) = -2 * n1 z)
    (t1 : Filter.Tendsto (fun z => ‖z‖ * ‖n1 z‖) (Bornology.cobounded ℂ) (nhds 0))
    (t2 : Filter.Tendsto (fun z => ‖z‖ * ‖n2 z‖) (Bornology.cobounded ℂ) (nhds 0)) :
    n1 = 0 ∧ n2 = 0 := by
  have ha := fa_sm h1 h2
  have hb := fb_sm h1 h2
  have I1 : ∀ z, Dv 1 (fa n1 n2) z + (-Complex.I) * Dv Complex.I (fa n1 n2) z =
      -z * (Dv 1 (fb n1 n2) z + (-Complex.I) * Dv Complex.I (fb n1 n2) z) := by
    intro z
    rw [Dva 1 h1.diff h2.diff, Dva Complex.I h1.diff h2.diff, Dvb 1 h1.diff h2.diff,
      Dvb Complex.I h1.diff h2.diff]
    simp only [map_one, Complex.conj_I]
    linear_combination E2 z + (z * n2 z - n1 z) * Complex.I_mul_I
  have I2 : ∀ z, Dv 1 (fb n1 n2) z + Complex.I * Dv Complex.I (fb n1 n2) z =
      starRingEnd ℂ z * (Dv 1 (fa n1 n2) z + Complex.I * Dv Complex.I (fa n1 n2) z) := by
    intro z
    rw [Dva 1 h1.diff h2.diff, Dva Complex.I h1.diff h2.diff, Dvb 1 h1.diff h2.diff,
      Dvb Complex.I h1.diff h2.diff]
    simp only [map_one, Complex.conj_I]
    linear_combination -E1 z - (n2 z + starRingEnd ℂ z * n1 z) * Complex.I_mul_I
  have La : ∀ z, L (fa n1 n2) z = -z * L (fb n1 n2) z := by
    intro z
    have hd : Differentiable ℝ (fun y => Dv 1 (fb n1 n2) y + (-Complex.I) * Dv Complex.I (fb n1 n2) y) :=
      ((Dv_sm 1 hb).diff).add (((Dv_sm Complex.I hb).diff).const_mul _)
    rw [← QP ha z, funext I1, Q_zmul hd, QP hb z]
  have Lb : ∀ z, L (fb n1 n2) z = starRingEnd ℂ z * L (fa n1 n2) z := by
    intro z
    have hd : Differentiable ℝ (fun y => Dv 1 (fa n1 n2) y + Complex.I * Dv Complex.I (fa n1 n2) y) :=
      ((Dv_sm 1 ha).diff).add (((Dv_sm Complex.I ha).diff).const_mul _)
    rw [← PQ hb z, funext I2, P_conjmul hd, PQ ha z]
  have La0 : ∀ z, L (fa n1 n2) z = 0 := by
    intro z
    have h : (1 + z * starRingEnd ℂ z) * L (fa n1 n2) z = 0 := by
      linear_combination La z - z * Lb z
    exact (mul_eq_zero.1 h).resolve_left (Dne z)
  have Lb0 : ∀ z, L (fb n1 n2) z = 0 := by
    intro z
    rw [Lb z, La0 z, mul_zero]
  have ta : Filter.Tendsto (fun z => ‖fa n1 n2 z‖) (Bornology.cobounded ℂ) (nhds 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_)
      (by simpa using t1.add (small t2))
    unfold fa
    exact (norm_add_le _ _).trans (by rw [norm_mul])
  have tb : Filter.Tendsto (fun z => ‖fb n1 n2 z‖) (Bornology.cobounded ℂ) (nhds 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun z => ?_)
      (by simpa using t2.add (small t1))
    unfold fb
    exact (norm_sub_le _ _).trans (by rw [norm_mul, RCLike.norm_conj])
  have a0 := zero_of ha La0 ta
  have b0 := zero_of hb Lb0 tb
  constructor
  · funext z
    have h : (1 + z * starRingEnd ℂ z) * n1 z = 0 := by
      have e1 := a0 z
      have e2 := b0 z
      unfold fa at e1
      unfold fb at e2
      linear_combination (starRingEnd ℂ z) * e1 - e2
    exact (mul_eq_zero.1 h).resolve_left (Dne z)
  · funext z
    have h : (1 + z * starRingEnd ℂ z) * n2 z = 0 := by
      have e1 := a0 z
      have e2 := b0 z
      unfold fa at e1
      unfold fb at e2
      linear_combination e1 + z * e2
    exact (mul_eq_zero.1 h).resolve_left (Dne z)

end OMA.W232

theorem OMA.solution : type_of% @OMA.S_mo_41933.main := by
  intro n1 n2 h1 h2 e1 e2 t1 t2 _ _
  have hD : ∀ z : ℂ, (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by
    intro z
    have := OMA.W232.Dne z
    rwa [Complex.mul_conj'] at this
  refine OMA.W232.aux h1 h2 ?_ ?_ ?_ ?_
  · intro z
    have := e1 z
    simp only [OMA.S_mo_41933.dbar] at this
    rw [Complex.mul_conj']
    have h' : OMA.W232.Dv 1 n1 z + Complex.I * OMA.W232.Dv Complex.I n1 z =
        2 * ((1 + (‖z‖ : ℂ) ^ 2)⁻¹ * n2 z) := by
      unfold OMA.W232.Dv
      linear_combination 2 * this
    rw [h']
    field_simp [hD z]
  · intro z
    have := e2 z
    simp only [OMA.S_mo_41933.del] at this
    rw [Complex.mul_conj']
    have h' : OMA.W232.Dv 1 n2 z + (-Complex.I) * OMA.W232.Dv Complex.I n2 z =
        2 * (-(1 + (‖z‖ : ℂ) ^ 2)⁻¹ * n1 z) := by
      unfold OMA.W232.Dv
      linear_combination 2 * this
    rw [h']
    field_simp [hD z]
  · simpa using t1.norm
  · simpa using t2.norm
