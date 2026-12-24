import OMAStatements.S_mo_281755

-- Credit: @mjkang-estrella

open Filter Set Topology MeasureTheory OMA.S_mo_281755

noncomputable section
namespace HopfObstruction

abbrev W := Fin 3 → ℝ
def basis (i : Fin 3) : W := Pi.single i 1

/-- A filling of the elliptic curve z₂ = 0, in coordinates r, log radius, angle. -/
def T (x : W) : V :=
  Real.exp (x 1) •
    ((x 0 : ℂ) * Complex.exp ((x 2 : ℂ) * Complex.I), 1 - (x 0 : ℂ))

lemma smooth : ContDiff ℝ 2 T := by
  unfold T
  have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : W => (x i : ℂ)) :=
    fun i => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
  fun_prop

lemma diff : Differentiable ℝ T := smooth.differentiable (by norm_num)

lemma T_ne (x : W) : T x ≠ 0 := by
  unfold T
  apply smul_ne_zero (Real.exp_ne_zero _)
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp [Complex.exp_ne_zero] at h₁
  simp [h₁] at h₂

lemma T_one (x : W) : T (x + basis 1) = Real.exp 1 • T x := by
  simp [T, basis, Real.exp_add]
  constructor <;> ring

lemma T_two (x : W) : T (x + (2 * Real.pi) • basis 2) = T x := by
  simp [T, basis, add_mul, Complex.exp_periodic _]

lemma T_shift {a : W} {c : ℝ} (h : ∀ x, T (x + a) = c • T x) (x : W) :
    fderiv ℝ T (x + a) = c • fderiv ℝ T x := by
  have he : T ∘ (fun y => y + a) = (fun y => c • T y) := funext h
  have he' := congrArg (fun f => fderiv ℝ f x) he
  rw [fderiv_comp x (diff _) (by fun_prop), fderiv_fun_const_smul (diff _)] at he'
  simpa using he'

lemma dT_path {x v : W} {u : V}
    (h : HasDerivAt (fun t : ℝ => T (x + t • v)) u 0) :
    fderiv ℝ T x v = u := by
  have hv : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h' := (diff _).hasFDerivAt.comp_hasDerivAt 0 hv
  simpa using h'.unique h

lemma dT_one (x : W) : fderiv ℝ T x (basis 1) = T x := by
  apply dT_path
  have h := (((hasDerivAt_id' (0 : ℝ)).const_add (x 1)).exp).smul_const
    ((x 0 : ℂ) * Complex.exp ((x 2 : ℂ) * Complex.I), 1 - (x 0 : ℂ))
  simpa [T, basis, Pi.single_apply] using h

lemma dT_two (x : W) : fderiv ℝ T x (basis 2) =
    Real.exp (x 1) •
      ((x 0 : ℂ) * (Complex.exp ((x 2 : ℂ) * Complex.I) * Complex.I), (0 : ℂ)) := by
  apply dT_path
  have h := ((((hasDerivAt_id' (0 : ℝ)).const_add (x 2)).ofReal_comp.mul_const
    Complex.I).cexp.const_mul (x 0 : ℂ)).prodMk
      (hasDerivAt_const (0 : ℝ) (1 - (x 0 : ℂ)))
  simpa [T, basis, Pi.single_apply, Pi.smul_def] using h.const_smul (Real.exp (x 1))

lemma dT_two_outer (x : W) (h : x 0 = 1) :
    fderiv ℝ T x (basis 2) = Complex.I • T x := by
  rw [dT_two, T, smul_comm Complex.I]
  simp [h, mul_comm Complex.I]

def pull (ω : Two) (x : W) : W [⋀^Fin 2]→L[ℝ] ℝ :=
  (ω (T x)).compContinuousLinearMap (fderiv ℝ T x)

lemma diff_pull {ω : Two} (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z) :
    Differentiable ℝ (pull ω) := by
  intro x
  exact ((hω _ (T_ne x)).comp x (diff x)).continuousAlternatingMapCompContinuousLinearMap
    ((smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)

lemma closed_pull {ω : Two} (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z)
    (hc : ∀ z ≠ 0, extDeriv ω z = 0) (x : W) :
    extDeriv (pull ω) x = 0 := by
  unfold pull
  rw [extDeriv_pullback (hω _ (T_ne x)) (smooth.contDiffAt) (by
    rw [minSmoothness_of_isRCLikeNormedField]), hc _ (T_ne x)]
  rfl

def face (ω : Two) (i : Fin 3) (x : W) : ℝ :=
  (-1 : ℝ) ^ i.val • pull ω x (i.removeNth basis)

lemma dface {ω : Two} (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z) (i : Fin 3) :
    Differentiable ℝ (face ω i) := by
  exact ((diff_pull hω).continuousAlternatingMap_apply_const (i.removeNth basis)).const_smul ((-1 : ℝ) ^ i.val)

lemma div_zero {ω : Two} (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z)
    (hc : ∀ z ≠ 0, extDeriv ω z = 0) (x : W) :
    ∑ i : Fin 3, fderiv ℝ (face ω i) x (Pi.single i 1) = 0 := by
  have h := congrArg (fun a => a basis) (closed_pull hω hc x)
  rw [extDeriv_apply (diff_pull hω x)] at h
  unfold face
  simp only [fderiv_fun_const_smul ((diff_pull hω x).continuousAlternatingMap_apply_const _),
    smul_apply]
  simpa [zsmul_eq_mul, smul_eq_mul, basis] using h

def upper : W := ![1, 1, 2 * Real.pi]

lemma basis_front : (0 : Fin 3).removeNth basis = ![basis 1, basis 2] := by
  funext i
  fin_cases i <;> rfl

lemma front {ω : Two} (hpos : ∀ z ≠ 0, 0 < ω z ![z, Complex.I • z]) (x : Fin 2 → ℝ) :
    0 < face ω 0 ((0 : Fin 3).insertNth (upper 0) x) := by
  let w : W := (0 : Fin 3).insertNth (upper 0) x
  have hw : w 0 = 1 := by unfold w; rw [Fin.insertNth_apply_same]; rfl
  have hu : fderiv ℝ T w ∘ ![basis 1, basis 2] = ![T w, Complex.I • T w] := by
    funext i
    fin_cases i
    · exact dT_one _
    · exact dT_two_outer _ hw
  change 0 < face ω 0 w
  rw [face, basis_front, pull, ContinuousAlternatingMap.compContinuousLinearMap_apply, hu]
  simpa using hpos _ (T_ne w)

lemma back (ω : Two) (x : Fin 2 → ℝ) :
    face ω 0 ((0 : Fin 3).insertNth 0 x) = 0 := by
  let w : W := (0 : Fin 3).insertNth 0 x
  have hw : w 0 = 0 := by unfold w; rw [Fin.insertNth_apply_same]
  change face ω 0 w = 0
  rw [face, basis_front, pull, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hzero : fderiv ℝ T w (basis 2) = 0 := by rw [dT_two, hw]; simp
  rw [ContinuousAlternatingMap.map_coord_zero _ 1 hzero, smul_zero]

lemma insert_step (i : Fin 3) (a : ℝ) (x : Fin 2 → ℝ) :
    i.insertNth a x = (i.insertNth 0 x : W) + a • basis i := by
  funext j
  induction j using i.succAboveCases with
  | x => simp [basis]
  | p j => simp [basis, Fin.succAbove_ne]

lemma radial_seam {ω : Two}
    (hs : ∀ z ≠ 0, ∀ v : Fin 2 → V,
      ω (Real.exp 1 • z) (fun j => Real.exp 1 • v j) = ω z v)
    (x : Fin 2 → ℝ) :
    face ω 1 ((1 : Fin 3).insertNth (upper 1) x) =
    face ω 1 ((1 : Fin 3).insertNth 0 x) := by
  let w : W := (1 : Fin 3).insertNth 0 x
  rw [insert_step, show upper 1 = 1 from rfl, one_smul]
  change face ω 1 (w + basis 1) = face ω 1 w
  unfold face pull
  rw [T_one, T_shift T_one]
  exact congrArg (fun a : ℝ => (-1 : ℝ) ^ (1 : Fin 3).val • a)
    (hs _ (T_ne w) (fderiv ℝ T w ∘ (1 : Fin 3).removeNth basis))

lemma angular_seam (ω : Two) (x : Fin 2 → ℝ) :
    face ω 2 ((2 : Fin 3).insertNth (upper 2) x) =
    face ω 2 ((2 : Fin 3).insertNth 0 x) := by
  let w : W := (2 : Fin 3).insertNth 0 x
  have h : ∀ y : W, T (y + (2 * Real.pi) • basis 2) = (1 : ℝ) • T y :=
    fun y => by rw [T_two, one_smul]
  rw [insert_step]
  change face ω 2 (w + (2 * Real.pi) • basis 2) = face ω 2 w
  unfold face pull
  rw [T_two, T_shift h, one_smul]

lemma upper_nonneg : 0 ≤ upper := by
  intro i
  fin_cases i <;> simp [upper, Real.pi_pos.le]

/-- Stokes on the box. Both periodic pairs of faces cancel, the core contributes zero,
and the remaining face has strictly positive integral. -/
lemma no_curvature (ω : Two) (hω : ∀ z ≠ 0, DifferentiableAt ℝ ω z)
    (hc : ∀ z ≠ 0, extDeriv ω z = 0)
    (hs : ∀ z ≠ 0, ∀ v : Fin 2 → V,
      ω (Real.exp 1 • z) (fun j => Real.exp 1 • v j) = ω z v)
    (hpos : ∀ z ≠ 0, 0 < ω z ![z, Complex.I • z]) : False := by
  have hdz : (fun x => ∑ i : Fin 3, fderiv ℝ (face ω i) x (Pi.single i 1)) =
      (fun _ => (0 : ℝ)) := funext (div_zero hω hc)
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) 0 upper
    upper_nonneg (face ω) (fun i => fderiv ℝ (face ω i)) ∅ countable_empty
    (fun i => (dface hω i).continuous.continuousOn)
    (fun x _ i => (dface hω i x).hasFDerivAt)
    (by rw [hdz]; exact integrableOn_zero)
  rw [hdz, Fin.sum_univ_three (f := fun i : Fin 3 => _)] at h
  simp only [Pi.zero_apply, radial_seam hs, angular_seam, back, sub_self, integral_zero,
    sub_zero, add_zero] at h
  let F : (Fin 2 → ℝ) → ℝ := fun x => face ω 0 ((0 : Fin 3).insertNth (upper 0) x)
  let R := Icc ((0 : W) ∘ (0 : Fin 3).succAbove) (upper ∘ (0 : Fin 3).succAbove)
  have hF : Continuous F := by
    apply (dface hω 0).continuous.comp
    fun_prop
  have hp : 0 < ∫ x in R, F x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (fun x => (front hpos x).le))
      (hF.continuousOn.integrableOn_compact isCompact_Icc)]
    have hsupp : Function.support F = univ := eq_univ_of_forall
      (fun x => (front hpos x).ne')
    rw [hsupp, univ_inter, Real.volume_Icc_pi, Fin.prod_univ_two]
    change 0 < ENNReal.ofReal (1 - 0) * ENNReal.ofReal (2 * Real.pi - 0)
    rw [sub_zero, sub_zero]
    positivity
  exact hp.ne h

abbrev G := Multiplicative ℤ
instance : MulAction G P where
  smul m z := ⟨deck m.toAdd z.val, smul_ne_zero (Real.exp_ne_zero _) z.property⟩
  one_smul z := by apply Subtype.ext; change deck 0 z.val = z.val; simp [deck]
  mul_smul m n z := by
    apply Subtype.ext
    change deck (m.toAdd + n.toAdd) z.val = deck m.toAdd (deck n.toAdd z.val)
    simp only [deck, Int.cast_add, Real.exp_add, smul_smul]

/-- This coordinate changes by exactly m under the m-th deck transformation. -/
def height (z : P) := Real.log ‖z.val‖

lemma height_deck (m : ℤ) {z : V} (hz : z ≠ 0) :
    Real.log ‖deck m z‖ = (m : ℝ) + Real.log ‖z‖ := by
  rw [deck, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hz), Real.log_exp]

lemma height_smul (m : G) (z : P) :
    height (m • z) = (m.toAdd : ℝ) + height z := height_deck m.toAdd z.property

lemma cont_height : Continuous height :=
  continuous_subtype_val.norm.log (fun z => norm_ne_zero_iff.mpr z.property)

instance : ContinuousConstSMul G P where
  continuous_const_smul m := Continuous.subtype_mk
    (continuous_subtype_val.const_smul (Real.exp (m.toAdd : ℝ))) _

instance : IsCancelSMul G P where
  right_cancel' a b z e := by
    have h := congrArg height e
    rw [height_smul, height_smul, add_left_inj] at h
    exact Multiplicative.toAdd.injective (Int.cast_injective (α := ℝ) h)

instance : LocallyCompactSpace P :=
  (isOpen_ne_fun continuous_id (continuous_const (y := (0 : V)))).locallyCompactSpace

instance : ProperlyDiscontinuousSMul G P where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨a, ha⟩ := (hK.image cont_height).bddBelow
    obtain ⟨b, hb⟩ := (hK.image cont_height).bddAbove
    obtain ⟨c, hc⟩ := (hL.image cont_height).bddBelow
    obtain ⟨d, hd⟩ := (hL.image cont_height).bddAbove
    refine ((finite_Icc ⌊c - b⌋ ⌈d - a⌉).image Multiplicative.ofAdd).subset ?_
    rintro m ⟨y, ⟨z,hz,rfl⟩,hy⟩
    have h₁ := ha (mem_image_of_mem height hz)
    have h₂ := hb (mem_image_of_mem height hz)
    have h₃ := hc (mem_image_of_mem height hy)
    have h₄ := hd (mem_image_of_mem height hy)
    rw [height_smul] at h₃ h₄
    refine ⟨m.toAdd, ⟨?_, ?_⟩, rfl⟩
    · exact (Int.cast_le (R := ℝ)).mp ((Int.floor_le _).trans (by linarith))
    · exact (Int.cast_le (R := ℝ)).mp ((show (m.toAdd : ℝ) ≤ d - a by linarith).trans (Int.le_ceil _))

abbrev H := Quotient (MulAction.orbitRel G P)
abbrev πH : P → H := Quotient.mk _

lemma cover : IsQuotientCoveringMap πH G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

lemma quotient_compact : CompactSpace H := by
  let A : Set V := Metric.closedBall 0 (Real.exp 1) ∩ {z : V | 1 ≤ ‖z‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hsub : A ⊆ range (Subtype.val : P → V) := by
    rintro z ⟨-, hz⟩
    change 1 ≤ ‖z‖ at hz
    exact ⟨⟨z, norm_pos_iff.mp (by linarith)⟩, rfl⟩
  have hp : IsCompact ((Subtype.val : P → V) ⁻¹' A) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hA hsub
  have hh := hp.image cover.toIsQuotientMap.continuous
  constructor
  refine hh.of_isClosed_subset isClosed_univ ?_
  intro x _
  obtain ⟨z, rfl⟩ := cover.toIsQuotientMap.surjective x
  let m : G := Multiplicative.ofAdd (-⌊height z⌋)
  have he : height (m • z) = height z - ⌊height z⌋ := by
    rw [height_smul]
    change ((-⌊height z⌋ : ℤ) : ℝ) + height z = _
    rw [Int.cast_neg]
    ring
  have hm : 0 ≤ height (m • z) ∧ height (m • z) ≤ 1 := by
    rw [he]
    constructor <;> linarith [Int.floor_le (height z), Int.lt_floor_add_one (height z)]
  have hlog : Real.exp (height (m • z)) = ‖(m • z).val‖ :=
    Real.exp_log (norm_pos_iff.mpr (m • z).property)
  refine ⟨m • z, ⟨?_, ?_⟩, cover.map_smul m⟩
  · rw [Metric.mem_closedBall, dist_zero_right, ← hlog, Real.exp_le_exp]
    exact hm.2
  · change 1 ≤ ‖(m • z).val‖
    rw [← hlog, Real.one_le_exp_iff]
    exact hm.1

lemma holomorphic_change (u : V → V) {z : V} (hz : z ≠ 0) (hu : ContinuousAt u z)
    (h : ∀ᶠ w in 𝓝 z, ∃ m : ℤ, u w = deck m w) : DifferentiableAt ℂ u z := by
  obtain ⟨n,hn⟩ := h.self_of_nhds
  have hnu : u z ≠ 0 := by rw [hn]; exact smul_ne_zero (Real.exp_ne_zero _) hz
  let d : V → ℝ := fun w => Real.log ‖u w‖ - Real.log ‖w‖
  have hd : ContinuousAt d z := (hu.norm.log (norm_ne_zero_iff.mpr hnu)).sub
    (continuousAt_id.norm.log (norm_ne_zero_iff.mpr hz))
  have he : d z = n := by simp only [d, hn, height_deck n hz, add_sub_cancel_right]
  have hnear : ∀ᶠ w in 𝓝 z, d w ∈ Ioo ((n : ℝ) - 1) (n + 1) :=
    hd (isOpen_Ioo.mem_nhds (by rw [he]; exact ⟨by linarith, by linarith⟩))
  have hu' : u =ᶠ[𝓝 z] deck n := by
    filter_upwards [h, hnear, isOpen_ne_fun continuous_id
      (continuous_const (y := (0 : V))) |>.mem_nhds hz] with w hw hdw hwne
    obtain ⟨m,hm⟩ := hw
    change w ≠ 0 at hwne
    have hdm : d w = m := by simp only [d, hm, height_deck m hwne, add_sub_cancel_right]
    rw [hdm, mem_Ioo] at hdw
    have h₀ : n - 1 < m := by exact_mod_cast hdw.1
    have h₁ : m < n + 1 := by exact_mod_cast hdw.2
    rwa [show n = m by omega]
  exact (show DifferentiableAt ℂ (deck n) z by unfold deck; fun_prop).congr_of_eventuallyEq hu'

lemma surface : Surface := by
  have rank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    norm_num [V, Module.finrank_prod, Complex.finrank_real_complex]
  let _ : ConnectedSpace P := isConnected_iff_connectedSpace.mp
    (isConnected_compl_singleton_of_one_lt_rank rank 0)
  have hH := cover.toIsQuotientMap.surjective.connectedSpace cover.toIsQuotientMap.continuous
  refine ⟨⟨H, inferInstance, πH, inferInstance,
    cover.toIsQuotientMap.secondCountableTopology cover.isCoveringMap.isOpenMap, quotient_compact, hH,
    cover.toIsQuotientMap.surjective, cover.isCoveringMap, ?_⟩,
    fun u _ hz => holomorphic_change u hz⟩
  intro z w
  rw [cover.apply_eq_iff_mem_orbit]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m.toAdd, rfl⟩
  · rintro ⟨m, hm⟩
    exact ⟨Multiplicative.ofAdd m, Subtype.ext hm.symm⟩

lemma Connection.diff {ω : Two} (h : Connection ω) (z : V) (hz : z ≠ 0) :
    DifferentiableAt ℝ ω z := by
  obtain ⟨A, hA, he⟩ := h.1 _ hz
  rw [he.differentiableAt_iff]
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).differentiableAt.comp z
    ((hA.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

lemma Connection.closed {ω : Two} (h : Connection ω) (z : V) (hz : z ≠ 0) :
    extDeriv ω z = 0 := by
  obtain ⟨A,hA,he⟩ := h.1 _ hz
  rw [he.extDeriv_eq, extDeriv_extDeriv_apply hA (by rw [minSmoothness_of_isRCLikeNormedField])]

lemma Connection.period {ω : Two} (h : Connection ω) (z : V) (hz : z ≠ 0)
    (v : Fin 2 → V) :
    ω (Real.exp 1 • z) (fun j => Real.exp 1 • v j) = ω z v := by
  have he := h.2 1 z hz v
  have hd : fderiv ℝ (deck 1) z = Real.exp 1 • ContinuousLinearMap.id ℝ V := by
    unfold deck
    simp only [Int.cast_one]
    simpa using fderiv_fun_const_smul (show DifferentiableAt ℝ (fun v : V => v) z from differentiableAt_id)
      (Real.exp 1)
  rw [hd, deck, Int.cast_one] at he
  exact he

lemma no_uniform (E K : Two) (hE : Connection E) (hK : Connection K) (m : ℕ)
    (φ : V → V → ℝ)
    (h : ∀ z ≠ 0, ∀ v ≠ 0, K z ![v, Complex.I • v] < φ z v ∧
      φ z v < m * E z ![v, Complex.I • v]) : False := by
  apply no_curvature ((m : ℝ) • E + (-1 : ℝ) • K)
  · intro z hz
    exact ((Connection.diff hE _ hz).const_smul (m : ℝ)).add ((Connection.diff hK _ hz).const_smul (-1 : ℝ))
  · intro z hz
    have dE : DifferentiableAt ℝ ((m : ℝ) • E) z := (Connection.diff hE _ hz).const_smul _
    have dK : DifferentiableAt ℝ ((-1 : ℝ) • K) z := (Connection.diff hK _ hz).const_smul _
    rw [extDeriv_add dE dK, extDeriv_smul, extDeriv_smul,
      Connection.closed hE z hz, Connection.closed hK z hz, smul_zero, smul_zero, add_zero]
  · intro z hz v
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply,
      Connection.period hE z hz v, Connection.period hK z hz v]
  · intro z hz
    have hh := (h z hz z hz).1.trans (h z hz z hz).2
    simpa [sub_eq_add_neg] using sub_pos.mpr hh

variable {X U : Type} [Zero U] {B : Type} [AddCommGroup B]

omit [Zero U] in
lemma complete_mono {esc : Set (ℝ → X × U)} {q r : Values X U}
    (hq : CompleteLength esc q) (h : ∀ x v, q x v ≤ r x v) :
    CompleteLength esc r := by
  intro c hc
  apply top_unique
  rw [← hq c hc]
  exact lintegral_mono (fun t => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (h _ _)))

/-- Use L = E^m ⊗ K⁻¹ in one direction, E = K ⊗ L² in the other. -/
lemma criterion (θ : B →+ Values X U) (K : B)
    (forms : Set (Values X U)) (hf : ∀ b, θ b ∈ forms)
    (σ : X → Set (Values X U)) (esc : Set (ℝ → X × U)) :
    Uniform θ K forms σ esc ↔ CurvatureCriterion θ K σ esc := by
  constructor
  · rintro ⟨E,m,φ,-,-,hσ,hp,hc,hm⟩
    refine ⟨m • E - K, ?_, ?_, ?_⟩
    · rw [map_sub, map_nsmul]
      intro x
      have h₁ := hp x
      have h₂ := hm x
      simp only [Pi.sub_apply] at *
      constructor
      · linarith [h₁.1,h₂.1]
      · intro v hv
        linarith [h₁.2 _ hv, h₂.2 _ hv]
    · rw [map_sub, map_nsmul]
      apply complete_mono hc
      intro x v
      by_cases hv : v = 0
      · subst v
        have hx := (hm x).1
        simp only [Pi.sub_apply] at *
        linarith
      · have hx := (hm x).2 v hv
        simp only [Pi.sub_apply] at *
        linarith
    · rw [map_sub, map_nsmul, add_sub_cancel]
      intro p
      obtain ⟨a,ha,h⟩ := hσ p
      exact ⟨a,ha,fun x hx v hv => (h x hx v hv).trans (sub_pos.mp ((hm x).2 v hv))⟩
  · rintro ⟨L,hp,hc,hσ⟩
    refine ⟨K + L + L, 1, θ K + θ L, by decide, ?_, hσ, ?_, ?_, ?_⟩
    · simpa only [map_add] using hf (K + L)
    · rwa [add_sub_cancel_left]
    · rwa [add_sub_cancel_left]
    · rwa [one_smul, map_add, map_add, add_sub_cancel_left]

lemma unrestricted (θ : B →+ Values X U) (K : B)
    (forms : Set (Values X U)) (hf : ∀ b, θ b ∈ forms)
    (esc : Set (ℝ → X × U)) :
    Uniform θ K forms (fun _ => forms) esc ↔
      ∃ L : B, Positive (θ L) ∧ CompleteLength esc (θ L) := by
  rw [criterion θ K forms hf]
  constructor
  · rintro ⟨L,h₁,h₂,-⟩
    exact ⟨L,h₁,h₂⟩
  · rintro ⟨L,h₁,h₂⟩
    refine ⟨L,h₁,h₂,?_⟩
    intro p
    exact ⟨θ K,hf _,fun x _ v hv => lt_add_of_pos_right _ ((h₁ x).2 v hv)⟩

end HopfObstruction

theorem OMA.solution : type_of% @OMA.S_mo_281755.main := by
  refine ⟨?_, HopfObstruction.surface, ?_⟩
  · intro X U _ B _ θ K forms hf esc
    exact ⟨fun σ => HopfObstruction.criterion θ K forms hf σ esc,
      HopfObstruction.unrestricted θ K forms hf esc⟩
  · intro E K hE hK
    rintro ⟨m,φ,h⟩
    exact HopfObstruction.no_uniform E K hE hK m φ h
