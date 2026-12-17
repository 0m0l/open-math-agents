import OMAStatements.S_mo_489125
import Mathlib

/-!
# Disproof of mo-489125: Smooth families of Morse-Smale pairs

We disprove `OMA.S_mo_489125.main` by constructing an explicit real-analytic 1-parameter family
of Morse functions `(f_t)_{t ∈ [0, 1]}` on the flat 2-torus `T² = (ℝ / 2πℤ)²` that admits no
smooth family of Riemannian metrics `(g_t)_{t ∈ [0, 1]}` making `(f_t, g_t)` Morse-Smale for
every `t ∈ [0, 1]`.

Explicit family on `T² = (ℝ / 2πℤ)²`:
  `f_t(x, y) = (1 + 4 sin²(πt)) cos(2x) + ((3 - 2 sin²(πt)) / 2) * ((1 + cos(2x)) cos(2y - 2πt) + (1 - cos(2x)) cos(2y))`.
-/

namespace OMA.MO489125

open scoped Manifold Topology
open OMA.S_mo_489125

/-! ### Section 1: Flat 2-torus `Torus2` as a closed smooth 2-manifold -/

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev T1 := AddCircle (2 * Real.pi)
abbrev Torus2 := T1 × T1

private lemma two_pi_pos : 0 < 2 * Real.pi := by positivity

private instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos⟩

noncomputable def mkE2 (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkE2_zero (x y : ℝ) : mkE2 x y 0 = x := rfl
@[simp] private lemma mkE2_one (x y : ℝ) : mkE2 x y 1 = y := rfl

private lemma mkE2_eta (v : E2) : mkE2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

noncomputable def e0 : E2 := mkE2 1 0
noncomputable def e1 : E2 := mkE2 0 1

private lemma e2_decomp (v : E2) : v = (v 0) • e0 + (v 1) • e1 := by
  ext i
  fin_cases i <;> simp [e0, e1]

private lemma norm_mkE2_le (x y : ℝ) : ‖mkE2 x y‖ ≤ |x| + |y| := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, mkE2_zero, mkE2_one, Real.norm_eq_abs]
  have h1 : |x| ^ 2 + |y| ^ 2 ≤ (|x| + |y|) ^ 2 := by
    nlinarith [abs_nonneg x, abs_nonneg y]
  calc Real.sqrt (|x| ^ 2 + |y| ^ 2)
      ≤ Real.sqrt ((|x| + |y|) ^ 2) := Real.sqrt_le_sqrt h1
    _ = |x| + |y| := Real.sqrt_sq (by positivity)

private lemma abs_coord_le_norm (v : E2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma contDiff_mkE2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => mkE2 p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => mkE2 p.1 p.2) = fun p => p.1 • e0 + p.2 • e1 := by
    funext p
    ext i; fin_cases i <;> simp [e0, e1]
  rw [heq]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma continuous_mkE2 : Continuous (fun p : ℝ × ℝ => mkE2 p.1 p.2) :=
  contDiff_mkE2.continuous

private lemma contDiff_coord0 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => v 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff

private lemma contDiff_coord1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => v 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

/-- Canonical covering map `ℝ² → T²`. -/
noncomputable def pi1 (x : ℝ) : T1 := (x : T1)
noncomputable def pi2 (v : E2) : Torus2 := (pi1 (v 0), pi1 (v 1))

private lemma pi1_eq_iff (x y : ℝ) :
    pi1 x = pi1 y ↔ ∃ k : ℤ, x - y = k * (2 * Real.pi) := by
  change (x : T1) = (y : T1) ↔ _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg] at hk ⊢
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_neg] at hk ⊢
    linarith

private lemma pi1_add_int_mul (x : ℝ) (k : ℤ) :
    pi1 (x + k * (2 * Real.pi)) = pi1 x := by
  rw [pi1_eq_iff]
  exact ⟨k, by ring⟩

private lemma pi1_continuous : Continuous pi1 := continuous_quotient_mk'

private lemma pi1_isOpenMap : IsOpenMap pi1 := QuotientAddGroup.isOpenMap_coe

private lemma pi2_continuous : Continuous pi2 :=
  (pi1_continuous.comp (EuclideanSpace.proj 0).continuous).prodMk
    (pi1_continuous.comp (EuclideanSpace.proj 1).continuous)

private lemma pi2_isOpenMap : IsOpenMap pi2 := by
  have h1 : IsOpenMap (fun p : ℝ × ℝ => (pi1 p.1, pi1 p.2)) :=
    pi1_isOpenMap.prodMap pi1_isOpenMap
  have h2 : IsOpenMap (fun v : E2 => (v 0, v 1)) := by
    let e : E2 ≃ₜ ℝ × ℝ :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun p => mkE2 p.1 p.2
        left_inv := mkE2_eta
        right_inv := fun ⟨_, _⟩ => rfl
        continuous_toFun := (EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous
        continuous_invFun := continuous_mkE2 }
    exact e.isOpenMap
  exact h1.comp h2

/-- Local inverse of `pi1` near `a : ℝ`, defined globally on `T1` via `Int.floor`. -/
noncomputable def liftNear1 (a : ℝ) (q : T1) : ℝ :=
  Quotient.liftOn' q
    (fun x : ℝ => x - (⌊(x - (a - Real.pi)) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi))
    (fun x y hxy => by
      have hmem : -x + y ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
        QuotientAddGroup.leftRel_apply.mp hxy
      rw [AddSubgroup.mem_zmultiples_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      simp only [zsmul_eq_mul] at hk
      have hy : y = x + k * (2 * Real.pi) := by linarith
      have hdiv : (y - (a - Real.pi)) / (2 * Real.pi) =
          (x - (a - Real.pi)) / (2 * Real.pi) + k := by
        rw [hy]
        have hne : (2 * Real.pi : ℝ) ≠ 0 := two_pi_pos.ne'
        field_simp [hne]; ring
      rw [hdiv, Int.floor_add_intCast, Int.cast_add, hy]
      ring)

private lemma liftNear1_pi1 (a x : ℝ) :
    liftNear1 a (pi1 x) = x - (⌊(x - (a - Real.pi)) / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := rfl

private lemma liftNear1_pi1_of_abs_lt (a x : ℝ) (hx : |x - a| < Real.pi) :
    liftNear1 a (pi1 x) = x := by
  rw [liftNear1_pi1]
  have h1 : 0 ≤ (x - (a - Real.pi)) / (2 * Real.pi) := by
    rw [div_nonneg_iff]; left
    refine ⟨?_, two_pi_pos.le⟩
    linarith [(abs_lt.mp hx).1]
  have h2 : (x - (a - Real.pi)) / (2 * Real.pi) < 1 := by
    rw [div_lt_one two_pi_pos]
    linarith [(abs_lt.mp hx).2]
  have hf : ⌊(x - (a - Real.pi)) / (2 * Real.pi)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h1, h2⟩
  rw [hf]; simp

private lemma pi1_liftNear1 (a : ℝ) (q : T1) : pi1 (liftNear1 a q) = q := by
  refine Quotient.inductionOn' q fun x => ?_
  change pi1 (liftNear1 a (pi1 x)) = pi1 x
  rw [liftNear1_pi1, pi1_eq_iff]
  exact ⟨-⌊(x - (a - Real.pi)) / (2 * Real.pi)⌋, by simp⟩

private lemma liftNear1_continuousOn (a : ℝ) :
    ContinuousOn (liftNear1 a) (pi1 '' Set.Ioo (a - Real.pi / 2) (a + Real.pi / 2)) := by
  intro q hq
  rcases hq with ⟨x, hx, rfl⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let r := min ε (min (x - (a - Real.pi / 2)) ((a + Real.pi / 2) - x))
  have hr : 0 < r := lt_min hε (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
  have hU_open : IsOpen (pi1 '' Set.Ioo (x - r) (x + r)) :=
    pi1_isOpenMap _ isOpen_Ioo
  have hqx : pi1 x ∈ pi1 '' Set.Ioo (x - r) (x + r) := ⟨x, ⟨by linarith, by linarith⟩, rfl⟩
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨δ, hδ, hball⟩ := hU_open (pi1 x) hqx
  refine ⟨δ, hδ, fun q' _ hdist => ?_⟩
  have hq'_mem : q' ∈ pi1 '' Set.Ioo (x - r) (x + r) := hball hdist
  rcases hq'_mem with ⟨y, hy, rfl⟩
  have hx_abs : |x - a| < Real.pi := by
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, Real.pi_pos]
  have hy_abs : |y - a| < Real.pi := by
    have hr1 : r ≤ x - (a - Real.pi / 2) := (min_le_right _ _).trans (min_le_left _ _)
    have hr2 : r ≤ (a + Real.pi / 2) - x := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt]; constructor <;> linarith [hy.1, hy.2, Real.pi_pos]
  rw [liftNear1_pi1_of_abs_lt a x hx_abs, liftNear1_pi1_of_abs_lt a y hy_abs, Real.dist_eq, abs_lt]
  have hrε : r ≤ ε := min_le_left _ _
  constructor <;> linarith [hy.1, hy.2]

/-- Open box of radius `π / 2` around `a ∈ E2`. -/
def box2 (a : E2) : Set E2 :=
  {v : E2 | |v 0 - a 0| < Real.pi / 2 ∧ |v 1 - a 1| < Real.pi / 2}

private lemma mem_box2_self (a : E2) : a ∈ box2 a := by
  simp [box2, Real.pi_pos]

private lemma isOpen_box2 (a : E2) : IsOpen (box2 a) := by
  have h0 : IsOpen {v : E2 | |v 0 - a 0| < Real.pi / 2} :=
    isOpen_lt ((continuous_abs.comp ((EuclideanSpace.proj 0).continuous.sub continuous_const)))
      continuous_const
  have h1 : IsOpen {v : E2 | |v 1 - a 1| < Real.pi / 2} :=
    isOpen_lt ((continuous_abs.comp ((EuclideanSpace.proj 1).continuous.sub continuous_const)))
      continuous_const
  exact h0.inter h1

/-- Explicit flat translation chart on `Torus2` centered at `a : E2`. -/
noncomputable def boxChart (a : E2) : OpenPartialHomeomorph Torus2 E2 where
  toFun p := mkE2 (liftNear1 (a 0) p.1) (liftNear1 (a 1) p.2)
  invFun := pi2
  source := pi2 '' box2 a
  target := box2 a
  map_source' := by
    rintro p ⟨v, hv, rfl⟩
    have h0 : |v 0 - a 0| < Real.pi := by linarith [hv.1, Real.pi_pos]
    have h1 : |v 1 - a 1| < Real.pi := by linarith [hv.2, Real.pi_pos]
    simp only [pi2, liftNear1_pi1_of_abs_lt _ _ h0, liftNear1_pi1_of_abs_lt _ _ h1, mkE2_eta]
    exact hv
  map_target' := fun v hv => ⟨v, hv, rfl⟩
  left_inv' := by
    rintro p ⟨v, hv, rfl⟩
    have h0 : |v 0 - a 0| < Real.pi := by linarith [hv.1, Real.pi_pos]
    have h1 : |v 1 - a 1| < Real.pi := by linarith [hv.2, Real.pi_pos]
    simp only [pi2, liftNear1_pi1_of_abs_lt _ _ h0, liftNear1_pi1_of_abs_lt _ _ h1, mkE2_eta]
  right_inv' := by
    intro v hv
    have h0 : |v 0 - a 0| < Real.pi := by linarith [hv.1, Real.pi_pos]
    have h1 : |v 1 - a 1| < Real.pi := by linarith [hv.2, Real.pi_pos]
    simp only [pi2, liftNear1_pi1_of_abs_lt _ _ h0, liftNear1_pi1_of_abs_lt _ _ h1, mkE2_eta]
  open_source := pi2_isOpenMap _ (isOpen_box2 a)
  open_target := isOpen_box2 a
  continuousOn_toFun := by
    have hsub : pi2 '' box2 a ⊆
        (pi1 '' Set.Ioo (a 0 - Real.pi / 2) (a 0 + Real.pi / 2)) ×ˢ
        (pi1 '' Set.Ioo (a 1 - Real.pi / 2) (a 1 + Real.pi / 2)) := by
      rintro p ⟨v, hv, rfl⟩
      refine ⟨⟨v 0, ?_, rfl⟩, ⟨v 1, ?_, rfl⟩⟩
      · constructor <;> linarith [(abs_lt.mp hv.1).1, (abs_lt.mp hv.1).2]
      · constructor <;> linarith [(abs_lt.mp hv.2).1, (abs_lt.mp hv.2).2]
    have hpair : ContinuousOn (fun p : Torus2 => (liftNear1 (a 0) p.1, liftNear1 (a 1) p.2))
        ((pi1 '' Set.Ioo (a 0 - Real.pi / 2) (a 0 + Real.pi / 2)) ×ˢ
         (pi1 '' Set.Ioo (a 1 - Real.pi / 2) (a 1 + Real.pi / 2))) :=
      (liftNear1_continuousOn (a 0)).prodMap (liftNear1_continuousOn (a 1))
    exact (continuous_mkE2.comp_continuousOn hpair).mono hsub
  continuousOn_invFun := pi2_continuous.continuousOn

private lemma boxChart_pi2_of_mem {a v : E2} (hv : v ∈ box2 a) :
    boxChart a (pi2 v) = v :=
  (boxChart a).right_inv hv

private lemma boxChart_transition_locally_add (a b v : E2)
    (hv : v ∈ ((boxChart a).symm.trans (boxChart b)).source) :
    ∀ᶠ w in nhds v, (boxChart a).symm.trans (boxChart b) w = w + (boxChart b (pi2 v) - v) := by
  have hvb : boxChart b (pi2 v) ∈ box2 b := by
    have : pi2 v ∈ (boxChart b).source := hv.2
    exact (boxChart b).map_source this
  let c : E2 := boxChart b (pi2 v) - v
  have hpi_eq : pi2 (v + c) = pi2 v := by
    have : v + c = boxChart b (pi2 v) := by dsimp only [c]; abel
    rw [this]
    exact (boxChart b).left_inv hv.2
  have hc0 : ∃ k : ℤ, c 0 = k * (2 * Real.pi) := by
    have h := congr_arg Prod.fst hpi_eq
    simp only [pi2, PiLp.add_apply] at h
    rw [pi1_eq_iff] at h
    simpa [add_sub_cancel_left] using h
  have hc1 : ∃ k : ℤ, c 1 = k * (2 * Real.pi) := by
    have h := congr_arg Prod.snd hpi_eq
    simp only [pi2, PiLp.add_apply] at h
    rw [pi1_eq_iff] at h
    simpa [add_sub_cancel_left] using h
  have hopen : IsOpen {w : E2 | w + c ∈ box2 b} :=
    (isOpen_box2 b).preimage (continuous_id.add continuous_const)
  have hmem : v ∈ {w : E2 | w + c ∈ box2 b} := by
    change v + c ∈ box2 b
    have : v + c = boxChart b (pi2 v) := by dsimp only [c]; abel
    rw [this]; exact hvb
  filter_upwards [hopen.mem_nhds hmem] with w hw
  change boxChart b (pi2 w) = w + c
  have hpiw : pi2 (w + c) = pi2 w := by
    rcases hc0 with ⟨k0, hk0⟩
    rcases hc1 with ⟨k1, hk1⟩
    ext
    · change pi1 (w 0 + c 0) = pi1 (w 0); rw [hk0, pi1_add_int_mul]
    · change pi1 (w 1 + c 1) = pi1 (w 1); rw [hk1, pi1_add_int_mul]
  rw [← hpiw]
  exact boxChart_pi2_of_mem hw

/-- Pick an arbitrary representative in `E2` for each point of `Torus2`. -/
noncomputable def pickLift (p : Torus2) : E2 := mkE2 (Quotient.out p.1) (Quotient.out p.2)

private lemma pi2_pickLift (p : Torus2) : pi2 (pickLift p) = p := by
  ext
  · exact Quotient.out_eq p.1
  · exact Quotient.out_eq p.2

noncomputable instance instChartedSpaceTorus2 : ChartedSpace E2 Torus2 where
  atlas := Set.range boxChart
  chartAt p := boxChart (pickLift p)
  mem_chart_source p := ⟨pickLift p, mem_box2_self _, pi2_pickLift p⟩
  chart_mem_atlas p := ⟨pickLift p, rfl⟩

private instance instIsManifoldTorus2 : IsManifold (𝓡 2) (⊤ : ℕ∞) Torus2 := by
  refine IsManifold.mk' (𝓡 2) (⊤ : ℕ∞) Torus2 (gr := ?_)
  refine { compatible := ?_ }
  rintro e₁ e₂ ⟨a, rfl⟩ ⟨b, rfl⟩
  constructor
  · intro v hv
    have hev := boxChart_transition_locally_add a b v hv.1
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : E2 => w + (boxChart b (pi2 v) - v)) v :=
      contDiffAt_id.add contDiffAt_const
    exact (hd.congr_of_eventuallyEq hev).contDiffWithinAt
  · intro v hv
    have hv' : v ∈ ((boxChart b).symm.trans (boxChart a)).source := hv.1
    have hev := boxChart_transition_locally_add b a v hv'
    have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : E2 => w + (boxChart a (pi2 v) - v)) v :=
      contDiffAt_id.add contDiffAt_const
    exact (hd.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Every tangent coordinate change on `Torus2` is the identity linear map! -/
private lemma torus_tangentCoordChange_eq_id {p z : Torus2}
    (hz : z ∈ (chartAt E2 p).source) :
    tangentCoordChange (𝓡 2) p z z = ContinuousLinearMap.id ℝ E2 := by
  rw [tangentCoordChange_def]
  have hpi : pi2 (chartAt E2 p z) = z := (chartAt E2 p).left_inv hz
  have hv : chartAt E2 p z ∈ ((boxChart (pickLift p)).symm.trans (boxChart (pickLift z))).source := by
    refine ⟨(chartAt E2 p).map_source hz, ?_⟩
    change pi2 (chartAt E2 p z) ∈ (chartAt E2 z).source
    rw [hpi]
    exact mem_chart_source E2 z
  have hev := boxChart_transition_locally_add (pickLift p) (pickLift z) (chartAt E2 p z) hv
  have hhd : HasFDerivAt (fun w : E2 => w + (boxChart (pickLift z) (pi2 (chartAt E2 p z)) - chartAt E2 p z))
      (ContinuousLinearMap.id ℝ E2) (chartAt E2 p z) :=
    (hasFDerivAt_id _).add_const _
  have hhd' : HasFDerivAt ((extChartAt (𝓡 2) z) ∘ (extChartAt (𝓡 2) p).symm)
      (ContinuousLinearMap.id ℝ E2) (extChartAt (𝓡 2) p z) :=
    hhd.congr_of_eventuallyEq hev
  have hrange : Set.range (𝓡 2) = Set.univ := by simp
  rw [hrange]
  exact hhd'.hasFDerivWithinAt.fderivWithin uniqueDiffWithinAt_univ

private lemma torus_chart_comp_pi2_locally_add (p : Torus2) (v : E2) (hv : pi2 v ∈ (chartAt E2 p).source) :
    ∀ᶠ w in nhds v, chartAt E2 p (pi2 w) = w + (chartAt E2 p (pi2 v) - v) := by
  have hmem : v ∈ ((boxChart v).symm.trans (boxChart (pickLift p))).source := by
    exact ⟨mem_box2_self v, hv⟩
  exact boxChart_transition_locally_add v (pickLift p) v hmem

/-- Periodicity helper for lifting/descending `2π`-biperiodic functions `E2 → ℝ`. -/
def IsBiperiodic (F : E2 → ℝ) : Prop :=
  ∀ (v : E2) (k0 k1 : ℤ), F (mkE2 (v 0 + k0 * (2 * Real.pi)) (v 1 + k1 * (2 * Real.pi))) = F v

private lemma biperiodic_eq_of_pi2_eq {F : E2 → ℝ} (hF : IsBiperiodic F) {v w : E2}
    (h : pi2 v = pi2 w) : F v = F w := by
  have h0 : ∃ k0 : ℤ, v 0 - w 0 = k0 * (2 * Real.pi) := (pi1_eq_iff _ _).mp (congr_arg Prod.fst h)
  have h1 : ∃ k1 : ℤ, v 1 - w 1 = k1 * (2 * Real.pi) := (pi1_eq_iff _ _).mp (congr_arg Prod.snd h)
  rcases h0 with ⟨k0, hk0⟩
  rcases h1 with ⟨k1, hk1⟩
  have hvw : v = mkE2 (w 0 + k0 * (2 * Real.pi)) (w 1 + k1 * (2 * Real.pi)) := by
    ext i; fin_cases i <;> simp <;> linarith
  rw [hvw, hF]

/-- Descent of a `2π`-biperiodic function to `Torus2`. -/
noncomputable def descend (F : E2 → ℝ) (p : Torus2) : ℝ := F (pickLift p)

private lemma descend_pi2 {F : E2 → ℝ} (hF : IsBiperiodic F) (v : E2) :
    descend F (pi2 v) = F v :=
  biperiodic_eq_of_pi2_eq hF (pi2_pickLift (pi2 v))

private lemma descend_comp_chart_symm {F : E2 → ℝ} (hF : IsBiperiodic F) (p : Torus2) :
    descend F ∘ (chartAt E2 p).symm = F := by
  funext v
  exact descend_pi2 hF v

private lemma mfderiv_descend_apply {F : E2 → ℝ} (hF : IsBiperiodic F)
    (hFd : Differentiable ℝ F) (v w : E2) :
    mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (descend F) (pi2 v) w = fderiv ℝ F v w := by
  have hc : Continuous (descend F) := by
    rw [continuous_iff_continuousAt]
    intro q
    have hopen : (chartAt E2 q).source ∈ nhds q :=
      (chartAt E2 q).open_source.mem_nhds (mem_chart_source E2 q)
    have hcomp : ContinuousOn (descend F ∘ (chartAt E2 q).symm) (chartAt E2 q).target := by
      rw [descend_comp_chart_symm hF]; exact hFd.continuous.continuousOn
    have hcont : ContinuousOn (descend F) (chartAt E2 q).source := by
      have h1 := hcomp.comp (chartAt E2 q).continuousOn_toFun (chartAt E2 q).mapsTo
      refine h1.congr fun x hx => ?_
      change descend F x = descend F ((chartAt E2 q).symm (chartAt E2 q x))
      rw [(chartAt E2 q).left_inv hx]
    exact hcont.continuousAt hopen
  -- Shift equality `fderiv F (chartAt (pi2 v) (pi2 v)) = fderiv F v`
  have hfderiv_shift : fderiv ℝ F (chartAt E2 (pi2 v) (pi2 v)) = fderiv ℝ F v := by
    have hpi : pi2 (chartAt E2 (pi2 v) (pi2 v)) = pi2 v :=
      (chartAt E2 (pi2 v)).left_inv (mem_chart_source E2 (pi2 v))
    have h0 : ∃ k0 : ℤ, chartAt E2 (pi2 v) (pi2 v) 0 - v 0 = k0 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.fst hpi)
    have h1 : ∃ k1 : ℤ, chartAt E2 (pi2 v) (pi2 v) 1 - v 1 = k1 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.snd hpi)
    rcases h0 with ⟨k0, hk0⟩
    rcases h1 with ⟨k1, hk1⟩
    let c : E2 := chartAt E2 (pi2 v) (pi2 v) - v
    have hshift : (fun u => F (u + c)) = F := by
      funext u
      have huc : u + c = mkE2 (u 0 + k0 * (2 * Real.pi)) (u 1 + k1 * (2 * Real.pi)) := by
        ext i; fin_cases i <;> simp [c] <;> linarith
      rw [huc, hF]
    have hcomp : HasFDerivAt (fun u => F (u + c)) (fderiv ℝ F (v + c)) v := by
      have h1 := (hFd (v + c)).hasFDerivAt.comp v ((hasFDerivAt_id v).add_const c)
      simpa [Function.comp_def] using h1
    rw [hshift] at hcomp
    have hvc : v + c = chartAt E2 (pi2 v) (pi2 v) := by dsimp only [c]; abel
    rw [hvc] at hcomp
    exact hcomp.fderiv.symm
  have hhas : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ)) (descend F) (pi2 v)
      (fderiv ℝ F v : TangentSpace (𝓡 2) (pi2 v) →L[ℝ] TangentSpace (𝓘(ℝ, ℝ)) (descend F (pi2 v))) := by
    refine ⟨hc.continuousAt, ?_⟩
    change HasFDerivWithinAt (writtenInExtChartAt (𝓡 2) (𝓘(ℝ, ℝ)) (pi2 v) (descend F))
      (fderiv ℝ F v) (Set.range (𝓡 2)) (extChartAt (𝓡 2) (pi2 v) (pi2 v))
    have hwr : writtenInExtChartAt (𝓡 2) (𝓘(ℝ, ℝ)) (pi2 v) (descend F) = F := by
      funext u
      exact descend_pi2 hF u
    rw [hwr, ← hfderiv_shift]
    exact (hFd _).hasFDerivAt.hasFDerivWithinAt
  rw [hhas.mfderiv]
  rfl

/-! ### Section 2: Explicit counterexample family `fRaw` / `fTorus` -/

noncomputable def Afun (t : ℝ) : ℝ := 1 + 4 * Real.sin (Real.pi * t) ^ 2
noncomputable def Bfun (t : ℝ) : ℝ := 3 - 2 * Real.sin (Real.pi * t) ^ 2

noncomputable def fRaw (t x y : ℝ) : ℝ :=
  Afun t * Real.cos (2 * x) +
  (Bfun t / 2) * ((1 + Real.cos (2 * x)) * Real.cos (2 * y - 2 * Real.pi * t) +
                  (1 - Real.cos (2 * x)) * Real.cos (2 * y))

noncomputable def Dfun (t y : ℝ) : ℝ :=
  Afun t + (Bfun t / 2) * (Real.cos (2 * y - 2 * Real.pi * t) - Real.cos (2 * y))

noncomputable def fxRaw (t x y : ℝ) : ℝ :=
  -2 * Real.sin (2 * x) * Dfun t y

noncomputable def fyRaw (t x y : ℝ) : ℝ :=
  -Bfun t * ((1 + Real.cos (2 * x)) * Real.sin (2 * y - 2 * Real.pi * t) +
             (1 - Real.cos (2 * x)) * Real.sin (2 * y))

noncomputable def fxxRaw (t x y : ℝ) : ℝ :=
  -4 * Real.cos (2 * x) * Dfun t y

noncomputable def fxyRaw (t x y : ℝ) : ℝ :=
  2 * Bfun t * Real.sin (2 * x) * (Real.sin (2 * y - 2 * Real.pi * t) - Real.sin (2 * y))

noncomputable def fyyRaw (t x y : ℝ) : ℝ :=
  -2 * Bfun t * ((1 + Real.cos (2 * x)) * Real.cos (2 * y - 2 * Real.pi * t) +
                 (1 - Real.cos (2 * x)) * Real.cos (2 * y))

noncomputable def fE2 (t : ℝ) (v : E2) : ℝ := fRaw t (v 0) (v 1)
noncomputable def fTorus (t : ℝ) : Torus2 → ℝ := descend (fE2 t)

private lemma fE2_biperiodic (t : ℝ) : IsBiperiodic (fE2 t) := by
  intro v k0 k1
  simp only [fE2, fRaw, mkE2_zero, mkE2_one]
  have h1 : 2 * (v 0 + (k0 : ℝ) * (2 * Real.pi)) = 2 * v 0 + (2 * k0 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  have h2 : 2 * (v 1 + (k1 : ℝ) * (2 * Real.pi)) - 2 * Real.pi * t =
      (2 * v 1 - 2 * Real.pi * t) + (2 * k1 : ℤ) * (2 * Real.pi) := by push_cast; ring
  have h3 : 2 * (v 1 + (k1 : ℝ) * (2 * Real.pi)) = 2 * v 1 + (2 * k1 : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h1, h2, h3, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

private lemma fTorus_pi2 (t : ℝ) (v : E2) : fTorus t (pi2 v) = fRaw t (v 0) (v 1) :=
  descend_pi2 (fE2_biperiodic t) v

private lemma Bfun_bounds {t : ℝ} : 1 ≤ Bfun t ∧ Bfun t ≤ 3 := by
  unfold Bfun
  have h0 : 0 ≤ Real.sin (Real.pi * t) ^ 2 := sq_nonneg _
  have h1 : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  constructor <;> linarith

private lemma Dfun_ge {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    (7 / 16 : ℝ) ≤ Dfun t y := by
  unfold Dfun Afun Bfun
  set u := Real.sin (Real.pi * t)
  have hu0 : 0 ≤ u := Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [ht.1, Real.pi_pos])
    (by nlinarith [ht.2, Real.pi_pos])
  have hu1 : u ≤ 1 := Real.sin_le_one _
  have htrig : Real.cos (2 * y - 2 * Real.pi * t) - Real.cos (2 * y) =
      2 * Real.sin (2 * y - Real.pi * t) * u := by
    have h := Real.cos_sub_cos (2 * y - 2 * Real.pi * t) (2 * y)
    have ha : ((2 * y - 2 * Real.pi * t) + 2 * y) / 2 = 2 * y - Real.pi * t := by ring
    have hb : ((2 * y - 2 * Real.pi * t) - 2 * y) / 2 = -(Real.pi * t) := by ring
    rw [ha, hb, Real.sin_neg] at h
    linarith
  have hsin_ge : -1 ≤ Real.sin (2 * y - Real.pi * t) := Real.neg_one_le_sin _
  have hB_nn : 0 ≤ 3 - 2 * u ^ 2 := by nlinarith
  have hprod : -u ≤ Real.sin (2 * y - Real.pi * t) * u := by nlinarith
  have hbound : -((3 - 2 * u ^ 2) * u) ≤ (3 - 2 * u ^ 2) / 2 * (2 * Real.sin (2 * y - Real.pi * t) * u) := by
    nlinarith
  rw [htrig]
  nlinarith [sq_nonneg (2 * u - 3 / 4), pow_nonneg hu0 3]

private lemma contDiff_fRaw_joint :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => fRaw q.1 (q.2 0) (q.2 1)) := by
  unfold fRaw Afun Bfun
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.1) := contDiff_fst
  have hx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.2 0) := contDiff_coord0.comp contDiff_snd
  have hy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.2 1) := contDiff_coord1.comp contDiff_snd
  have hsin : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.sin (Real.pi * q.1)) :=
    Real.contDiff_sin.comp (contDiff_const.mul ht)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => 1 + 4 * Real.sin (Real.pi * q.1) ^ 2) :=
    contDiff_const.add (contDiff_const.mul (hsin.pow 2))
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => (3 - 2 * Real.sin (Real.pi * q.1) ^ 2) / 2) :=
    (contDiff_const.sub (contDiff_const.mul (hsin.pow 2))).div_const 2
  have hcx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.cos (2 * q.2 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul hx)
  have hcy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.cos (2 * q.2 1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul hy)
  have hcyt : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.cos (2 * q.2 1 - 2 * Real.pi * q.1)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul hy).sub (contDiff_const.mul ht))
  exact (hA.mul hcx).add (hB.mul (((contDiff_const.add hcx).mul hcyt).add ((contDiff_const.sub hcx).mul hcy)))

private lemma contMDiff_fTorus_joint :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓘(ℝ, ℝ)) (⊤ : ℕ∞)
      (fun q : ℝ × Torus2 => fTorus q.1 q.2) := by
  rw [contMDiff_iff]
  refine ⟨?_, ?_⟩
  · -- Joint continuity on `ℝ × Torus2`
    rw [continuous_iff_continuousAt]
    intro ⟨t, p⟩
    have hopen : (Set.univ ×ˢ (chartAt E2 p).source) ∈ nhds (t, p) :=
      (isOpen_univ.prod (chartAt E2 p).open_source).mem_nhds ⟨trivial, mem_chart_source E2 p⟩
    have hcont_raw : Continuous (fun q : ℝ × E2 => fRaw q.1 (q.2 0) (q.2 1)) :=
      contDiff_fRaw_joint.continuous
    have hmap : ContinuousOn (fun q : ℝ × Torus2 => (q.1, chartAt E2 p q.2))
        (Set.univ ×ˢ (chartAt E2 p).source) :=
      continuousOn_fst.prodMk ((chartAt E2 p).continuousOn_toFun.comp continuousOn_snd (fun _ h => h.2))
    have hcomp : ContinuousOn ((fun q : ℝ × E2 => fRaw q.1 (q.2 0) (q.2 1)) ∘
        (fun q : ℝ × Torus2 => (q.1, chartAt E2 p q.2)))
        (Set.univ ×ˢ (chartAt E2 p).source) :=
      hcont_raw.comp_continuousOn hmap
    have hcongr : ContinuousOn (fun q : ℝ × Torus2 => fTorus q.1 q.2)
        (Set.univ ×ˢ (chartAt E2 p).source) := by
      refine hcomp.congr fun q hq => ?_
      change fTorus q.1 q.2 = fRaw q.1 ((chartAt E2 p q.2) 0) ((chartAt E2 p q.2) 1)
      have hleft : pi2 (chartAt E2 p q.2) = q.2 := (chartAt E2 p).left_inv hq.2
      conv_lhs => rw [← hleft]
      exact fTorus_pi2 q.1 (chartAt E2 p q.2)
    exact hcongr.continuousAt hopen
  · intro ⟨t, p⟩ y
    have hwr : (↑(extChartAt (𝓘(ℝ, ℝ)) y) ∘ (fun q : ℝ × Torus2 => fTorus q.1 q.2) ∘
        ↑(extChartAt ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (t, p)).symm) =
        fun q : ℝ × E2 => fRaw q.1 (q.2 0) (q.2 1) := by
      funext ⟨s, v⟩
      simp only [extChartAt_prod, extChartAt_model_space_eq_id, Function.comp_apply,
        PartialEquiv.prod_coe, PartialEquiv.prod_symm, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, id_eq, extChartAt_coe_symm, modelWithCornersSelf_coe_symm]
      exact fTorus_pi2 s v
    rw [hwr]
    exact contDiff_fRaw_joint.contDiffOn

private lemma proj0_apply (u : E2) : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u = u 0 := rfl
private lemma proj1_apply (u : E2) : (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u = u 1 := rfl

private lemma hasFDerivAt_fE2 (t : ℝ) (v : E2) :
    HasFDerivAt (fE2 t)
      (fxRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
       fyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) v := by
  have hx : HasFDerivAt (fun w : E2 => w 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hy : HasFDerivAt (fun w : E2 => w 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h2x : HasFDerivAt (fun w : E2 => 2 * w 0) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) v :=
    hx.const_mul 2
  have h2y : HasFDerivAt (fun w : E2 => 2 * w 1) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) v :=
    hy.const_mul 2
  have h2yt : HasFDerivAt (fun w : E2 => 2 * w 1 - 2 * Real.pi * t)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) v := h2y.sub_const _
  have hcx := (Real.hasDerivAt_cos (2 * v 0)).comp_hasFDerivAt v h2x
  have hcy := (Real.hasDerivAt_cos (2 * v 1)).comp_hasFDerivAt v h2y
  have hcyt := (Real.hasDerivAt_cos (2 * v 1 - 2 * Real.pi * t)).comp_hasFDerivAt v h2yt
  have hterm1 := hcx.const_mul (Afun t)
  have hterm2 := ((hcx.const_add 1).mul hcyt).add (((hasFDerivAt_const (1 : ℝ) v).sub hcx).mul hcy)
  have htot := hterm1.add (hterm2.const_mul (Bfun t / 2))
  have hL : (Afun t • (-Real.sin (2 * v 0) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) +
      (Bfun t / 2) • (((1 + Real.cos (2 * v 0)) • (-Real.sin (2 * v 1 - 2 * Real.pi * t) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) +
        Real.cos (2 * v 1 - 2 * Real.pi * t) • (-Real.sin (2 * v 0) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0)) +
       ((1 - Real.cos (2 * v 0)) • (-Real.sin (2 * v 1) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) +
        Real.cos (2 * v 1) • (0 - -Real.sin (2 * v 0) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0)))) =
      fxRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      fyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext u
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_zero,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      proj0_apply, proj1_apply, fxRaw, fyRaw, Dfun]
    ring
  dsimp only [Function.comp_apply, Pi.sub_apply] at htot
  rw [hL] at htot
  exact htot

private lemma fderiv_fE2_apply (t : ℝ) (v w : E2) :
    fderiv ℝ (fE2 t) v w = fxRaw t (v 0) (v 1) * w 0 + fyRaw t (v 0) (v 1) * w 1 := by
  rw [(hasFDerivAt_fE2 t v).fderiv]
  simp [smul_eq_mul]

private lemma hasFDerivAt_fxRaw_fE2 (t : ℝ) (v : E2) :
    HasFDerivAt (fun w : E2 => fxRaw t (w 0) (w 1))
      (fxxRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
       fxyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) v := by
  have hx : HasFDerivAt (fun w : E2 => w 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hy : HasFDerivAt (fun w : E2 => w 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsx := (Real.hasDerivAt_sin (2 * v 0)).comp_hasFDerivAt v (hx.const_mul 2)
  have hcy := (Real.hasDerivAt_cos (2 * v 1)).comp_hasFDerivAt v (hy.const_mul 2)
  have hcyt := (Real.hasDerivAt_cos (2 * v 1 - 2 * Real.pi * t)).comp_hasFDerivAt v
    ((hy.const_mul 2).sub_const _)
  have hD : HasFDerivAt (fun w : E2 => Dfun t (w 1))
      ((Bfun t / 2) • (-Real.sin (2 * v 1 - 2 * Real.pi * t) • ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) -
                        -Real.sin (2 * v 1) • ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1))) v :=
    ((hcyt.sub hcy).const_mul (Bfun t / 2)).const_add (Afun t)
  have htot := (hsx.const_mul (-2 : ℝ)).mul hD
  have hL : (-2 * Real.sin (2 * v 0)) •
        ((Bfun t / 2) • (-Real.sin (2 * v 1 - 2 * Real.pi * t) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1 -
          -Real.sin (2 * v 1) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1)) +
      Dfun t (v 1) • ((-2 : ℝ) • (Real.cos (2 * v 0) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0)) =
      fxxRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      fxyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext u
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, proj0_apply, proj1_apply,
      fxxRaw, fxyRaw]
    ring
  dsimp only [Function.comp_apply, Pi.sub_apply] at htot
  rw [hL] at htot
  exact htot

private lemma hasFDerivAt_fyRaw_fE2 (t : ℝ) (v : E2) :
    HasFDerivAt (fun w : E2 => fyRaw t (w 0) (w 1))
      (fxyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
       fyyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) v := by
  have hx : HasFDerivAt (fun w : E2 => w 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hy : HasFDerivAt (fun w : E2 => w 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hcx := (Real.hasDerivAt_cos (2 * v 0)).comp_hasFDerivAt v (hx.const_mul 2)
  have hsy := (Real.hasDerivAt_sin (2 * v 1)).comp_hasFDerivAt v (hy.const_mul 2)
  have hsyt := (Real.hasDerivAt_sin (2 * v 1 - 2 * Real.pi * t)).comp_hasFDerivAt v
    ((hy.const_mul 2).sub_const _)
  have htot := (((hcx.const_add 1).mul hsyt).add (((hasFDerivAt_const (1 : ℝ) v).sub hcx).mul hsy)).const_mul (-Bfun t)
  have hL : (-Bfun t) • (((1 + Real.cos (2 * v 0)) • (Real.cos (2 * v 1 - 2 * Real.pi * t) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) +
        Real.sin (2 * v 1 - 2 * Real.pi * t) • (-Real.sin (2 * v 0) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0)) +
       ((1 - Real.cos (2 * v 0)) • (Real.cos (2 * v 1) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 1) +
        Real.sin (2 * v 1) • (0 - -Real.sin (2 * v 0) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0))) =
      fxyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      fyyRaw t (v 0) (v 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by
    ext u
    simp only [FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_zero,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      proj0_apply, proj1_apply, fxyRaw, fyyRaw]
    ring
  dsimp only [Function.comp_apply, Pi.sub_apply] at htot
  rw [hL] at htot
  exact htot

private lemma hessian_fE2_apply (t : ℝ) (v u w : E2) :
    fderiv ℝ (fun x => fderiv ℝ (fE2 t) x u) v w =
      fxxRaw t (v 0) (v 1) * u 0 * w 0 +
      fxyRaw t (v 0) (v 1) * (u 0 * w 1 + u 1 * w 0) +
      fyyRaw t (v 0) (v 1) * u 1 * w 1 := by
  have hfun : (fun x : E2 => fderiv ℝ (fE2 t) x u) =
      (fun x : E2 => fxRaw t (x 0) (x 1) * u 0 + fyRaw t (x 0) (x 1) * u 1) := by
    funext x; exact fderiv_fE2_apply t x u
  rw [hfun]
  have hd := ((hasFDerivAt_fxRaw_fE2 t v).mul_const (u 0)).fun_add ((hasFDerivAt_fyRaw_fE2 t v).mul_const (u 1))
  rw [hd.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    proj0_apply, proj1_apply]
  ring

private lemma crit_fE2_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) :
    (fxRaw t (v 0) (v 1) = 0 ∧ fyRaw t (v 0) (v 1) = 0) ↔
      Real.sin (2 * v 0) = 0 ∧
      ((Real.cos (2 * v 0) = 1 ∧ Real.sin (2 * v 1 - 2 * Real.pi * t) = 0) ∨
       (Real.cos (2 * v 0) = -1 ∧ Real.sin (2 * v 1) = 0)) := by
  have hD : 0 < Dfun t (v 1) := lt_of_lt_of_le (by norm_num) (Dfun_ge ht (v 1))
  have hB : 0 < Bfun t := lt_of_lt_of_le (by norm_num) Bfun_bounds.1
  constructor
  · rintro ⟨hfx, hfy⟩
    have hsx : Real.sin (2 * v 0) = 0 := by
      unfold fxRaw at hfx
      rcases mul_eq_zero.mp hfx with h1 | h2
      · rcases mul_eq_zero.mp h1 with h0 | hs
        · norm_num at h0
        · exact hs
      · linarith
    have hcos_sq : Real.cos (2 * v 0) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * v 0); rw [hsx] at this; linarith
    have hcos : Real.cos (2 * v 0) = 1 ∨ Real.cos (2 * v 0) = -1 := sq_eq_one_iff.mp hcos_sq
    refine ⟨hsx, ?_⟩
    rcases hcos with hc | hc
    · left
      refine ⟨hc, ?_⟩
      unfold fyRaw at hfy
      rw [hc] at hfy
      have : -Bfun t * (2 * Real.sin (2 * v 1 - 2 * Real.pi * t)) = 0 := by linarith
      nlinarith
    · right
      refine ⟨hc, ?_⟩
      unfold fyRaw at hfy
      rw [hc] at hfy
      have : -Bfun t * (2 * Real.sin (2 * v 1)) = 0 := by linarith
      nlinarith
  · rintro ⟨hsx, ⟨hc, hsy⟩ | ⟨hc, hsy⟩⟩
    · exact ⟨by unfold fxRaw; rw [hsx]; ring, by unfold fyRaw; rw [hc, hsy]; ring⟩
    · exact ⟨by unfold fxRaw; rw [hsx]; ring, by unfold fyRaw; rw [hc, hsy]; ring⟩

private lemma isMorse_fTorus {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsMorse 2 (fTorus t) := by
  refine ⟨?_, ?_⟩
  · have hcomp : fTorus t = (fun q : ℝ × Torus2 => fTorus q.1 q.2) ∘ (fun p => (t, p)) := rfl
    rw [hcomp]
    exact contMDiff_fTorus_joint.comp (contMDiff_const.prodMk contMDiff_id)
  · intro p hp u hu
    let v : E2 := chartAt E2 p p
    have hv_pi : pi2 v = p := (chartAt E2 p).left_inv (mem_chart_source E2 p)
    have hfx : fxRaw t (v 0) (v 1) = 0 := by
      have hm := mfderiv_descend_apply (fE2_biperiodic t) (fun w => (hasFDerivAt_fE2 t w).differentiableAt) v e0
      have h0 : mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (fTorus t) p (e0 : TangentSpace (𝓡 2) p) = 0 := by
        rw [hp]; rfl
      rw [hv_pi] at hm
      have h1 : fderiv ℝ (fE2 t) v e0 = 0 := hm.symm.trans h0
      rw [fderiv_fE2_apply] at h1
      simpa [e0] using h1
    have hfy : fyRaw t (v 0) (v 1) = 0 := by
      have hm := mfderiv_descend_apply (fE2_biperiodic t) (fun w => (hasFDerivAt_fE2 t w).differentiableAt) v e1
      have h0 : mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (fTorus t) p (e1 : TangentSpace (𝓡 2) p) = 0 := by
        rw [hp]; rfl
      rw [hv_pi] at hm
      have h1 : fderiv ℝ (fE2 t) v e1 = 0 := hm.symm.trans h0
      rw [fderiv_fE2_apply] at h1
      simpa [e1] using h1
    have hcrit := (crit_fE2_iff ht v).mp ⟨hfx, hfy⟩
    have hfxy : fxyRaw t (v 0) (v 1) = 0 := by unfold fxyRaw; rw [hcrit.1]; ring
    have hD : 0 < Dfun t (v 1) := lt_of_lt_of_le (by norm_num) (Dfun_ge ht (v 1))
    have hB : 0 < Bfun t := lt_of_lt_of_le (by norm_num) Bfun_bounds.1
    have hfxx_ne : fxxRaw t (v 0) (v 1) ≠ 0 := by
      unfold fxxRaw
      rcases hcrit.2 with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> linarith
    have hfyy_ne : fyyRaw t (v 0) (v 1) ≠ 0 := by
      unfold fyyRaw
      rcases hcrit.2 with ⟨hc, hsy⟩ | ⟨hc, hsy⟩
      · have hcy2 : Real.cos (2 * v 1 - 2 * Real.pi * t) ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq (2 * v 1 - 2 * Real.pi * t); rw [hsy] at this; linarith
        rcases sq_eq_one_iff.mp hcy2 with hcy | hcy <;> rw [hc, hcy] <;> linarith
      · have hcy2 : Real.cos (2 * v 1) ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq (2 * v 1); rw [hsy] at this; linarith
        rcases sq_eq_one_iff.mp hcy2 with hcy | hcy <;> rw [hc, hcy] <;> linarith
    have hchart_eq : fTorus t ∘ (chartAt E2 p).symm = fE2 t :=
      descend_comp_chart_symm (fE2_biperiodic t) p
    have hu0 : fxxRaw t (v 0) (v 1) * u 0 = 0 := by
      have h := hu e0
      rw [hchart_eq, hessian_fE2_apply, hfxy] at h
      simpa [e0] using h
    have hu1 : fyyRaw t (v 0) (v 1) * u 1 = 0 := by
      have h := hu e1
      rw [hchart_eq, hessian_fE2_apply, hfxy] at h
      simpa [e1] using h
    have hz0 : u 0 = 0 := (mul_eq_zero.mp hu0).resolve_left hfxx_ne
    have hz1 : u 1 = 0 := (mul_eq_zero.mp hu1).resolve_left hfyy_ne
    ext i; fin_cases i <;> simp [hz0, hz1]

/-! ### Section 3: Critical point structure, metric lifting, and lifted ascending flow -/

/-- Exact lifts of the 4 families of local maxima on `E2`. -/
noncomputable def maxLift (i : Fin 4) (t : ℝ) : E2 :=
  match i with
  | 0 => mkE2 0 (Real.pi * t)
  | 1 => mkE2 Real.pi (Real.pi * t)
  | 2 => mkE2 0 (Real.pi + Real.pi * t)
  | 3 => mkE2 Real.pi (Real.pi + Real.pi * t)

noncomputable def maxPt (i : Fin 4) (t : ℝ) : Torus2 := pi2 (maxLift i t)

/-- The stationary saddle `s₁ = (π/2, 0)`. -/
noncomputable def s1Lift : E2 := mkE2 (Real.pi / 2) 0
noncomputable def s1Pt : Torus2 := pi2 s1Lift

private lemma isCrit_iff_fE2 {t : ℝ} (v : E2) :
    IsCritPoint 2 (fTorus t) (pi2 v) ↔ fxRaw t (v 0) (v 1) = 0 ∧ fyRaw t (v 0) (v 1) = 0 := by
  have hd : Differentiable ℝ (fE2 t) := fun w => (hasFDerivAt_fE2 t w).differentiableAt
  constructor
  · intro hp
    have h0 : fxRaw t (v 0) (v 1) = 0 := by
      have hm := mfderiv_descend_apply (fE2_biperiodic t) hd v e0
      have hz : mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (fTorus t) (pi2 v) (e0 : TangentSpace (𝓡 2) (pi2 v)) = 0 := by
        rw [hp]; rfl
      have h1 : fderiv ℝ (fE2 t) v e0 = 0 := hm.symm.trans hz
      rw [fderiv_fE2_apply] at h1; simpa [e0] using h1
    have h1 : fyRaw t (v 0) (v 1) = 0 := by
      have hm := mfderiv_descend_apply (fE2_biperiodic t) hd v e1
      have hz : mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (fTorus t) (pi2 v) (e1 : TangentSpace (𝓡 2) (pi2 v)) = 0 := by
        rw [hp]; rfl
      have h2 : fderiv ℝ (fE2 t) v e1 = 0 := hm.symm.trans hz
      rw [fderiv_fE2_apply] at h2; simpa [e1] using h2
    exact ⟨h0, h1⟩
  · rintro ⟨hfx, hfy⟩
    ext w
    let w' : E2 := w
    change mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (fTorus t) (pi2 v) w' = 0
    rw [show fTorus t = descend (fE2 t) from rfl, mfderiv_descend_apply (fE2_biperiodic t) hd v w',
      fderiv_fE2_apply, hfx, hfy]
    simp only [zero_mul, add_zero]
    rfl

private lemma s1_isCrit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsCritPoint 2 (fTorus t) s1Pt := by
  rw [s1Pt, isCrit_iff_fE2, crit_fE2_iff ht]
  simp [s1Lift, mul_div_cancel₀ _ (two_ne_zero' ℝ)]

private lemma maxPt_isCrit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 4) :
    IsCritPoint 2 (fTorus t) (maxPt i t) := by
  rw [maxPt, isCrit_iff_fE2, crit_fE2_iff ht]
  fin_cases i
  · refine ⟨by simp [maxLift], Or.inl ⟨by simp [maxLift], by simp only [maxLift, mkE2_one]; ring_nf; exact Real.sin_zero⟩⟩
  · refine ⟨by simp [maxLift, Real.sin_two_pi],
      Or.inl ⟨by simp [maxLift, Real.cos_two_pi], by simp only [maxLift, mkE2_one]; ring_nf; exact Real.sin_zero⟩⟩
  · refine ⟨by simp [maxLift], Or.inl ⟨by simp [maxLift], by
      simp only [maxLift, mkE2_one]
      have h : 2 * (Real.pi + Real.pi * t) - 2 * Real.pi * t = 2 * Real.pi := by ring
      rw [h, Real.sin_two_pi]⟩⟩
  · refine ⟨by simp [maxLift, Real.sin_two_pi], Or.inl ⟨by simp [maxLift, Real.cos_two_pi], by
      simp only [maxLift, mkE2_one]
      have h : 2 * (Real.pi + Real.pi * t) - 2 * Real.pi * t = 2 * Real.pi := by ring
      rw [h, Real.sin_two_pi]⟩⟩

private lemma maxPt_injective (t : ℝ) : Function.Injective (fun i : Fin 4 => maxPt i t) := by
  intro i j hij
  have h0 : ∃ k : ℤ, maxLift i t 0 - maxLift j t 0 = k * (2 * Real.pi) :=
    (pi1_eq_iff _ _).mp (congr_arg Prod.fst hij)
  have h1 : ∃ k : ℤ, maxLift i t 1 - maxLift j t 1 = k * (2 * Real.pi) :=
    (pi1_eq_iff _ _).mp (congr_arg Prod.snd hij)
  have hnot_pi : ∀ k : ℤ, (k : ℝ) * (2 * Real.pi) ≠ Real.pi := by
    intro k hk
    have h2 : (2 * k : ℤ) = (1 : ℤ) := by
      have hmul : ((2 * k : ℤ) : ℝ) * Real.pi = ((1 : ℤ) : ℝ) * Real.pi := by push_cast; linarith
      exact Int.cast_injective (mul_right_cancel₀ Real.pi_ne_zero hmul)
    omega
  have hnot_neg_pi : ∀ k : ℤ, (k : ℝ) * (2 * Real.pi) ≠ -Real.pi := by
    intro k hk
    exact hnot_pi (-k) (by push_cast; linarith)
  fin_cases i <;> fin_cases j <;> simp [maxLift] at h0 h1 ⊢
  all_goals
    first
    | rcases h0 with ⟨k, hk⟩; exact absurd hk.symm (hnot_pi k)
    | rcases h0 with ⟨k, hk⟩; exact absurd hk.symm (hnot_neg_pi k)
    | rcases h1 with ⟨k, hk⟩; exact absurd (show (k : ℝ) * (2 * Real.pi) = Real.pi by linarith) (hnot_pi k)
    | rcases h1 with ⟨k, hk⟩; exact absurd (show (k : ℝ) * (2 * Real.pi) = -Real.pi by linarith) (hnot_neg_pi k)

/-- Separation between distinct critical points of `fE2 t` in `E2`: if `v` and `w` are both critical
points and `‖v - w‖ < π / 2`, then `v = w`. -/
private lemma crit_separation {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {v w : E2}
    (hv : fxRaw t (v 0) (v 1) = 0 ∧ fyRaw t (v 0) (v 1) = 0)
    (hw : fxRaw t (w 0) (w 1) = 0 ∧ fyRaw t (w 0) (w 1) = 0)
    (hdist : ‖v - w‖ < Real.pi / 2) : v = w := by
  have hcv := (crit_fE2_iff ht v).mp hv
  have hcw := (crit_fE2_iff ht w).mp hw
  have h0_lt : |v 0 - w 0| < Real.pi / 2 := (abs_coord_le_norm (v - w) 0).trans_lt hdist
  have h1_lt : |v 1 - w 1| < Real.pi / 2 := (abs_coord_le_norm (v - w) 1).trans_lt hdist
  have hsin_eq_close : ∀ a b : ℝ, Real.sin (2 * a) = 0 → Real.sin (2 * b) = 0 →
      |a - b| < Real.pi / 2 → a = b := by
    intro a b ha hb hlt
    obtain ⟨ka, hka⟩ := Real.sin_eq_zero_iff.mp ha
    obtain ⟨kb, hkb⟩ := Real.sin_eq_zero_iff.mp hb
    have hd : 2 * (a - b) = ((ka - kb : ℤ) : ℝ) * Real.pi := by push_cast; linarith
    have habs : |(ka - kb : ℤ)| < 1 := by
      have h1 : |((ka - kb : ℤ) : ℝ)| * Real.pi < 1 * Real.pi := by
        calc |((ka - kb : ℤ) : ℝ)| * Real.pi
            = |((ka - kb : ℤ) : ℝ) * Real.pi| := by rw [abs_mul, abs_of_pos Real.pi_pos]
          _ = |2 * (a - b)| := by rw [hd]
          _ = 2 * |a - b| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ < 2 * (Real.pi / 2) := by linarith
          _ = 1 * Real.pi := by ring
      exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
    have hzero : ka - kb = 0 := Int.abs_lt_one_iff.mp habs
    have hkeq : (ka : ℝ) = (kb : ℝ) := by exact_mod_cast sub_eq_zero.mp hzero
    rw [hkeq] at hka
    linarith [hka, hkb]
  have hdiff0 : v 0 = w 0 := hsin_eq_close (v 0) (w 0) hcv.1 hcw.1 h0_lt
  have hdiff1 : v 1 = w 1 := by
    have hcos_eq : Real.cos (2 * v 0) = Real.cos (2 * w 0) := by rw [hdiff0]
    rcases hcv.2 with ⟨hcv_c, hcv_s⟩ | ⟨hcv_c, hcv_s⟩ <;>
    rcases hcw.2 with ⟨hcw_c, hcw_s⟩ | ⟨hcw_c, hcw_s⟩
    · have h1 : Real.sin (2 * (v 1 - Real.pi * t)) = 0 := by
        have : 2 * (v 1 - Real.pi * t) = 2 * v 1 - 2 * Real.pi * t := by ring
        rw [this]; exact hcv_s
      have h2 : Real.sin (2 * (w 1 - Real.pi * t)) = 0 := by
        have : 2 * (w 1 - Real.pi * t) = 2 * w 1 - 2 * Real.pi * t := by ring
        rw [this]; exact hcw_s
      have h3 : |(v 1 - Real.pi * t) - (w 1 - Real.pi * t)| < Real.pi / 2 := by
        simpa [sub_sub_sub_cancel_right] using h1_lt
      linarith [hsin_eq_close _ _ h1 h2 h3]
    · linarith
    · linarith
    · exact hsin_eq_close (v 1) (w 1) hcv_s hcw_s h1_lt
  ext i; fin_cases i <;> assumption

/-- Helper: `cos θ = 1` implies `θ = 2 k π` for some `k : ℤ`. -/
private lemma exists_int_two_pi_of_cos_eq_one {θ : ℝ} (h : Real.cos θ = 1) :
    ∃ k : ℤ, θ = (k : ℝ) * (2 * Real.pi) := by
  have hs : Real.sin θ = 0 := by
    have := Real.sin_sq_add_cos_sq θ; rw [h] at this
    exact sq_eq_zero_iff.mp (by linarith)
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hs
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, ?_⟩; rw [← hm, hk]; push_cast; ring
  · exfalso
    rw [← hm, hk] at h
    have heq : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_pi] at h
    linarith

/-- Every critical point of `fE2 t` is either a local maximum (one of `maxPt i t`), a saddle
(`fxxRaw * fyyRaw < 0`), or a local minimum (`fxxRaw > 0 ∧ fyyRaw > 0`). -/
private lemma crit_trichotomy {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2)
    (hv : fxRaw t (v 0) (v 1) = 0 ∧ fyRaw t (v 0) (v 1) = 0) :
    (∃ i : Fin 4, pi2 v = maxPt i t) ∨
    (fxxRaw t (v 0) (v 1) * fyyRaw t (v 0) (v 1) < 0) ∨
    (0 < fxxRaw t (v 0) (v 1) ∧ 0 < fyyRaw t (v 0) (v 1)) := by
  have hD : 0 < Dfun t (v 1) := lt_of_lt_of_le (by norm_num) (Dfun_ge ht (v 1))
  have hB : 0 < Bfun t := lt_of_lt_of_le (by norm_num) Bfun_bounds.1
  have hc := (crit_fE2_iff ht v).mp hv
  rcases hc.2 with ⟨hcx, hsy⟩ | ⟨hcx, hsy⟩
  · have hcy2 : Real.cos (2 * v 1 - 2 * Real.pi * t) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * v 1 - 2 * Real.pi * t); rw [hsy] at this; linarith
    rcases sq_eq_one_iff.mp hcy2 with hcy | hcy
    · left
      obtain ⟨kx, hkx⟩ := exists_int_two_pi_of_cos_eq_one hcx
      obtain ⟨ky, hky⟩ := exists_int_two_pi_of_cos_eq_one hcy
      have hv0 : v 0 = (kx : ℝ) * Real.pi := by linarith
      have hv1 : v 1 = (ky : ℝ) * Real.pi + Real.pi * t := by linarith
      rcases Int.even_or_odd kx with ⟨qx, hqx⟩ | ⟨qx, hqx⟩ <;>
      rcases Int.even_or_odd ky with ⟨qy, hqy⟩ | ⟨qy, hqy⟩
      · refine ⟨0, ?_⟩
        ext
        · change pi1 (v 0) = pi1 0
          rw [pi1_eq_iff]; refine ⟨qx, ?_⟩; rw [hv0, hqx]; push_cast; ring
        · change pi1 (v 1) = pi1 (Real.pi * t)
          rw [pi1_eq_iff]; refine ⟨qy, ?_⟩; rw [hv1, hqy]; push_cast; ring
      · refine ⟨2, ?_⟩
        ext
        · change pi1 (v 0) = pi1 0
          rw [pi1_eq_iff]; refine ⟨qx, ?_⟩; rw [hv0, hqx]; push_cast; ring
        · change pi1 (v 1) = pi1 (Real.pi + Real.pi * t)
          rw [pi1_eq_iff]; refine ⟨qy, ?_⟩; rw [hv1, hqy]; push_cast; ring
      · refine ⟨1, ?_⟩
        ext
        · change pi1 (v 0) = pi1 Real.pi
          rw [pi1_eq_iff]; refine ⟨qx, ?_⟩; rw [hv0, hqx]; push_cast; ring
        · change pi1 (v 1) = pi1 (Real.pi * t)
          rw [pi1_eq_iff]; refine ⟨qy, ?_⟩; rw [hv1, hqy]; push_cast; ring
      · refine ⟨3, ?_⟩
        ext
        · change pi1 (v 0) = pi1 Real.pi
          rw [pi1_eq_iff]; refine ⟨qx, ?_⟩; rw [hv0, hqx]; push_cast; ring
        · change pi1 (v 1) = pi1 (Real.pi + Real.pi * t)
          rw [pi1_eq_iff]; refine ⟨qy, ?_⟩; rw [hv1, hqy]; push_cast; ring
    · right; left
      unfold fxxRaw fyyRaw
      rw [hcx, hcy]
      nlinarith
  · have hcy2 : Real.cos (2 * v 1) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * v 1); rw [hsy] at this; linarith
    rcases sq_eq_one_iff.mp hcy2 with hcy | hcy
    · right; left
      unfold fxxRaw fyyRaw
      rw [hcx, hcy]
      nlinarith
    · right; right
      unfold fxxRaw fyyRaw
      rw [hcx, hcy]
      constructor <;> linarith

/-- Elementary scalar Grönwall inequality on `[0, T]` (`T ≥ 0`). -/
private lemma gronwall_scalar {T L M : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (_hM : 0 ≤ M)
    {φ : ℝ → ℝ} (hφ_c : ContinuousOn φ (Set.Icc 0 T))
    (hφ_d : ∀ s ∈ Set.Ioo 0 T, ∃ d : ℝ, HasDerivAt φ d s ∧ d ≤ L * φ s + M) :
    ∀ s ∈ Set.Icc 0 T, φ s ≤ (φ 0 + M / L) * Real.exp (L * s) - M / L := by
  let ψ : ℝ → ℝ := fun s => (φ s + M / L) * Real.exp (-L * s)
  have hψ_c : ContinuousOn ψ (Set.Icc 0 T) :=
    (hφ_c.add continuousOn_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_c ?_ ?_
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d, hd, _⟩ := hφ_d s hs
      have he : HasDerivAt (fun τ => Real.exp (-L * τ)) (-L * Real.exp (-L * s)) s := by
        have h1 := (Real.hasDerivAt_exp (-L * s)).comp s ((hasDerivAt_id s).const_mul (-L))
        simpa [Function.comp_def, mul_comm] using h1
      exact ((hd.add_const (M / L)).fun_mul he).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨d, hd, hle⟩ := hφ_d s hs
      have he : HasDerivAt (fun τ => Real.exp (-L * τ)) (-L * Real.exp (-L * s)) s := by
        have h1 := (Real.hasDerivAt_exp (-L * s)).comp s ((hasDerivAt_id s).const_mul (-L))
        simpa [Function.comp_def, mul_comm] using h1
      have htot : HasDerivAt ψ (d * Real.exp (-L * s) + (φ s + M / L) * (-L * Real.exp (-L * s))) s :=
        (hd.add_const (M / L)).fun_mul he
      rw [htot.deriv]
      have hfac : d - L * (φ s + M / L) ≤ 0 := by
        have : L * (M / L) = M := mul_div_cancel₀ M hL.ne'
        linarith
      have hrew : d * Real.exp (-L * s) + (φ s + M / L) * (-L * Real.exp (-L * s)) =
          (d - L * (φ s + M / L)) * Real.exp (-L * s) := by ring
      rw [hrew]
      exact mul_nonpos_of_nonpos_of_nonneg hfac (Real.exp_pos _).le
  intro s hs
  have hle := hψ_anti ⟨le_rfl, hT⟩ hs hs.1
  dsimp only [ψ] at hle
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (L * s)).le
  have hcancel : Real.exp (-L * s) * Real.exp (L * s) = 1 := by
    rw [← Real.exp_add]; simp
  have hrew : (φ s + M / L) * Real.exp (-L * s) * Real.exp (L * s) = φ s + M / L := by
    rw [mul_assoc, hcancel, mul_one]
  linarith

/-- ODE Grönwall comparison on `[0, T]` for two differentiable curves in `E2`. -/
private lemma ode_gronwall_E2 {T L M : ℝ} (hT : 0 ≤ T) (hL : 0 < L) (_hM : 0 ≤ M)
    {γ₁ γ₂ : ℝ → E2} {V₁ V₂ : E2 → E2}
    (hγ₁ : ∀ s ∈ Set.Icc 0 T, HasDerivAt γ₁ (V₁ (γ₁ s)) s)
    (hγ₂ : ∀ s ∈ Set.Icc 0 T, HasDerivAt γ₂ (V₂ (γ₂ s)) s)
    (hLip : ∀ u w : E2, ‖V₁ u - V₁ w‖ ≤ L * ‖u - w‖)
    (hVdiff : ∀ w : E2, ‖V₁ w - V₂ w‖ ≤ M) :
    ∀ s ∈ Set.Icc 0 T, ‖γ₁ s - γ₂ s‖ ^ 2 ≤
      (‖γ₁ 0 - γ₂ 0‖ ^ 2 + M ^ 2 / (2 * L + 1)) * Real.exp ((2 * L + 1) * s) := by
  let φ : ℝ → ℝ := fun s => ‖γ₁ s - γ₂ s‖ ^ 2
  have hφ_d : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt φ (2 * @inner ℝ E2 _ (γ₁ s - γ₂ s) (V₁ (γ₁ s) - V₂ (γ₂ s))) s := by
    intro s hs
    have hd := (hγ₁ s hs).sub (hγ₂ s hs)
    have hsq : HasDerivAt (fun τ => @inner ℝ E2 _ (γ₁ τ - γ₂ τ) (γ₁ τ - γ₂ τ))
        (@inner ℝ E2 _ (γ₁ s - γ₂ s) (V₁ (γ₁ s) - V₂ (γ₂ s)) +
         @inner ℝ E2 _ (V₁ (γ₁ s) - V₂ (γ₂ s)) (γ₁ s - γ₂ s)) s :=
      hd.inner ℝ hd
    have hfn : (fun τ => @inner ℝ E2 _ (γ₁ τ - γ₂ τ) (γ₁ τ - γ₂ τ)) = φ := by
      funext τ; exact real_inner_self_eq_norm_sq _
    rw [hfn] at hsq
    nth_rw 2 [real_inner_comm] at hsq
    simpa [two_mul] using hsq
  have hφ_c : ContinuousOn φ (Set.Icc 0 T) := fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt
  have hbound := gronwall_scalar hT (by linarith : 0 < 2 * L + 1) (sq_nonneg M) hφ_c (fun s hs => by
    refine ⟨2 * @inner ℝ E2 _ (γ₁ s - γ₂ s) (V₁ (γ₁ s) - V₂ (γ₂ s)),
      hφ_d s (Set.Ioo_subset_Icc_self hs), ?_⟩
    have hcs : @inner ℝ E2 _ (γ₁ s - γ₂ s) (V₁ (γ₁ s) - V₂ (γ₂ s)) ≤
        ‖γ₁ s - γ₂ s‖ * ‖V₁ (γ₁ s) - V₂ (γ₂ s)‖ := real_inner_le_norm _ _
    have htri : ‖V₁ (γ₁ s) - V₂ (γ₂ s)‖ ≤ L * ‖γ₁ s - γ₂ s‖ + M := by
      calc ‖V₁ (γ₁ s) - V₂ (γ₂ s)‖
          = ‖(V₁ (γ₁ s) - V₁ (γ₂ s)) + (V₁ (γ₂ s) - V₂ (γ₂ s))‖ := by abel_nf
        _ ≤ ‖V₁ (γ₁ s) - V₁ (γ₂ s)‖ + ‖V₁ (γ₂ s) - V₂ (γ₂ s)‖ := norm_add_le _ _
        _ ≤ L * ‖γ₁ s - γ₂ s‖ + M := add_le_add (hLip _ _) (hVdiff _)
    have hmul : ‖γ₁ s - γ₂ s‖ * ‖V₁ (γ₁ s) - V₂ (γ₂ s)‖ ≤
        L * ‖γ₁ s - γ₂ s‖ ^ 2 + ‖γ₁ s - γ₂ s‖ * M := by
      have := mul_le_mul_of_nonneg_left htri (norm_nonneg (γ₁ s - γ₂ s))
      linarith [sq ‖γ₁ s - γ₂ s‖]
    have hyoung : 2 * (‖γ₁ s - γ₂ s‖ * M) ≤ ‖γ₁ s - γ₂ s‖ ^ 2 + M ^ 2 := by
      nlinarith [sq_nonneg (‖γ₁ s - γ₂ s‖ - M)]
    dsimp only [φ]
    linarith)
  intro s hs
  have h := hbound s hs
  have hnn : 0 ≤ M ^ 2 / (2 * L + 1) := by positivity
  linarith

/-- Barbalat-type lemma: a nonneg Lipschitz function on `[0, ∞)` with bounded partial integrals
tends to `0` at `+∞`. -/
private lemma tendsto_zero_of_lipschitz_integral_le {h : ℝ → ℝ} {L B : ℝ}
    (hL : 0 < L) (hh_nn : ∀ s ≥ 0, 0 ≤ h s)
    (hh_lip : ∀ s₁ ≥ 0, ∀ s₂ ≥ 0, |h s₁ - h s₂| ≤ L * |s₁ - s₂|)
    (hh_int : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, h s ≤ B) :
    Filter.Tendsto h Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Construct an infinite sequence `s_k` with `s_{k+1} ≥ s_k + 1` and `h (s_k) ≥ ε`
  have hex : ∀ N : ℝ, ∃ s ≥ N, ε ≤ h s := by
    intro N
    obtain ⟨s, hs, hdist⟩ := hnot (max N 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh_nn s ((le_max_right N 0).trans hs))] at hdist
    exact ⟨s, (le_max_left N 0).trans hs, hdist⟩
  let δ := min 1 (ε / (2 * L))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hsub_ge : ∀ s₀ ≥ 0, ε ≤ h s₀ → ∀ s ∈ Set.Icc s₀ (s₀ + δ), ε / 2 ≤ h s := by
    intro s₀ hs₀ hge s hs
    have h1 := hh_lip s (hs₀.trans hs.1) s₀ hs₀
    have habs : |s - s₀| ≤ ε / (2 * L) := by
      rw [abs_of_nonneg (by linarith [hs.1])]
      exact (by linarith [hs.2] : s - s₀ ≤ δ).trans (min_le_right _ _)
    have hLmul : L * |s - s₀| ≤ ε / 2 := by
      calc L * |s - s₀| ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left habs hL.le
        _ = ε / 2 := by field_simp [hL.ne']
    linarith [(abs_le.mp h1).1]
  have hcont : ContinuousOn h (Set.Ici 0) := by
    intro s hs
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    refine ⟨η / L, by positivity, fun s' hs' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |h s' - h s| ≤ L * |s' - s| := hh_lip s' hs' s hs
      _ < L * (η / L) := mul_lt_mul_of_pos_left hdist hL
      _ = η := mul_div_cancel₀ η hL.ne'
  -- Inductively get `k` disjoint intervals of length `δ` where `h ≥ ε/2`
  have hind : ∀ k : ℕ, ∃ T ≥ (0 : ℝ), (k : ℝ) * (δ * (ε / 2)) ≤ ∫ s in (0 : ℝ)..T, h s := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT, hIT⟩ := ih
      obtain ⟨s₀, hs₀_ge, hs₀_h⟩ := hex T
      have hs₀_nn : 0 ≤ s₀ := hT.trans hs₀_ge
      refine ⟨s₀ + δ, by linarith, ?_⟩
      have hi1 : IntervalIntegrable h MeasureTheory.volume 0 T :=
        (hcont.mono (fun x hx => hx.1)).intervalIntegrable_of_Icc hT
      have hi2 : IntervalIntegrable h MeasureTheory.volume T s₀ :=
        (hcont.mono (fun x hx => hT.trans hx.1)).intervalIntegrable_of_Icc hs₀_ge
      have hi3 : IntervalIntegrable h MeasureTheory.volume s₀ (s₀ + δ) :=
        (hcont.mono (fun x hx => hs₀_nn.trans hx.1)).intervalIntegrable_of_Icc (by linarith)
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
      have hmid_nn : 0 ≤ ∫ s in T..s₀, h s :=
        intervalIntegral.integral_nonneg hs₀_ge fun s hs => hh_nn s (hT.trans hs.1)
      have hlast : δ * (ε / 2) ≤ ∫ s in s₀..(s₀ + δ), h s := by
        have h1 : ∫ s in s₀..(s₀ + δ), (ε / 2 : ℝ) ≤ ∫ s in s₀..(s₀ + δ), h s :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hi3
            (hsub_ge s₀ hs₀_nn hs₀_h)
        simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_div_assoc] using h1
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (B / (δ * (ε / 2)))
  obtain ⟨T, hT, hge⟩ := hind k
  have hle := hh_int T hT
  have hpos : 0 < δ * (ε / 2) := by positivity
  have hBk : B < (k : ℝ) * (δ * (ε / 2)) := (div_lt_iff₀ hpos).mp hk
  linarith

/-! ### Section 4: Metric bundle lifting, lifted ascending flow `Ψ`, convergence, and open basins -/

/-- Bundles all extracted data from a smooth family of Morse-Smale metrics `(g_t)` on `Torus2`. -/
structure MetricData where
  g : ℝ → (p : Torus2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ
  Φ : ℝ → ℝ → Torus2 → Torus2
  hg_fam : IsSmoothRiemannianMetricFamily 2 g
  hΦ : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsNegGradFlow 2 (g t) (fTorus t) (Φ t)
  hMS : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∀ p q : Torus2, IsCritPoint 2 (fTorus t) p → IsCritPoint 2 (fTorus t) q →
      ∀ x ∈ unstableManifold (Φ t) p ∩ stableManifold (Φ t) q,
        tangentSubmodule 2 (unstableManifold (Φ t) p) x ⊔
          tangentSubmodule 2 (stableManifold (Φ t) q) x = ⊤

namespace MetricData

variable (D : MetricData)

noncomputable def g00 (t : ℝ) (v : E2) : ℝ := D.g t (pi2 v) e0 e0
noncomputable def g01 (t : ℝ) (v : E2) : ℝ := D.g t (pi2 v) e0 e1
noncomputable def g11 (t : ℝ) (v : E2) : ℝ := D.g t (pi2 v) e1 e1
noncomputable def detG (t : ℝ) (v : E2) : ℝ := D.g00 t v * D.g11 t v - D.g01 t v ^ 2

noncomputable def invG00 (t : ℝ) (v : E2) : ℝ := D.g11 t v / D.detG t v
noncomputable def invG01 (t : ℝ) (v : E2) : ℝ := -D.g01 t v / D.detG t v
noncomputable def invG11 (t : ℝ) (v : E2) : ℝ := D.g00 t v / D.detG t v

/-- Ascending gradient vector field `+∇_{g_t} f_t` on `E2`. -/
noncomputable def V (t : ℝ) (v : E2) : E2 :=
  mkE2 (D.invG00 t v * fxRaw t (v 0) (v 1) + D.invG01 t v * fyRaw t (v 0) (v 1))
       (D.invG01 t v * fxRaw t (v 0) (v 1) + D.invG11 t v * fyRaw t (v 0) (v 1))

private lemma g_apply_expand {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v u w : E2) :
    D.g t (pi2 v) u w =
      D.g00 t v * u 0 * w 0 + D.g01 t v * (u 0 * w 1 + u 1 * w 0) + D.g11 t v * u 1 * w 1 := by
  have hsym := (D.hg_fam.1 t ht).1 (pi2 v)
  have h10 : D.g t (pi2 v) e1 e0 = D.g01 t v := hsym e1 e0
  let B : E2 →L[ℝ] E2 →L[ℝ] ℝ := D.g t (pi2 v)
  have hB : ∀ a b : E2, D.g t (pi2 v) a b = B a b := fun _ _ => rfl
  conv_lhs => rw [hB u w, e2_decomp u, e2_decomp w]
  have h1 : B (u 0 • e0 + u 1 • e1) (w 0 • e0 + w 1 • e1) =
      u 0 * (w 0 * B e0 e0 + w 1 * B e0 e1) + u 1 * (w 0 * B e1 e0 + w 1 * B e1 e1) := by
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [h1]
  have h00 : B e0 e0 = D.g00 t v := rfl
  have h01 : B e0 e1 = D.g01 t v := rfl
  have h11 : B e1 e1 = D.g11 t v := rfl
  have h10' : B e1 e0 = D.g01 t v := h10
  rw [h00, h01, h10', h11]
  ring

private lemma g00_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) : 0 < D.g00 t v := by
  have he0 : (e0 : TangentSpace (𝓡 2) (pi2 v)) ≠ 0 := by
    intro h
    have := congr_arg (fun u : E2 => u 0) h
    simp [e0] at this
  exact (D.hg_fam.1 t ht).2.1 (pi2 v) e0 he0

private lemma g11_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) : 0 < D.g11 t v := by
  have he1 : (e1 : TangentSpace (𝓡 2) (pi2 v)) ≠ 0 := by
    intro h
    have := congr_arg (fun u : E2 => u 1) h
    simp [e1] at this
  exact (D.hg_fam.1 t ht).2.1 (pi2 v) e1 he1

private lemma detG_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) : 0 < D.detG t v := by
  have h11 := D.g11_pos ht v
  let u : E2 := mkE2 (D.g11 t v) (-D.g01 t v)
  have hu_ne : (u : TangentSpace (𝓡 2) (pi2 v)) ≠ 0 := by
    intro h
    have := congr_arg (fun w : E2 => w 0) h
    simp [u] at this
    linarith
  have hpos := (D.hg_fam.1 t ht).2.1 (pi2 v) u hu_ne
  rw [D.g_apply_expand ht v u u] at hpos
  simp only [u, mkE2_zero, mkE2_one] at hpos
  have heq : D.g00 t v * D.g11 t v * D.g11 t v +
      D.g01 t v * (D.g11 t v * -D.g01 t v + -D.g01 t v * D.g11 t v) +
      D.g11 t v * -D.g01 t v * -D.g01 t v = D.g11 t v * D.detG t v := by
    unfold detG; ring
  rw [heq] at hpos
  exact pos_of_mul_pos_right hpos h11.le

private lemma g_eq_of_pi2_eq (t : ℝ) (u w : E2) {v₁ v₂ : E2} (h : pi2 v₁ = pi2 v₂) :
    D.g t (pi2 v₁) u w = D.g t (pi2 v₂) u w := by
  have hgen : ∀ p₁ p₂ : Torus2, p₁ = p₂ → D.g t p₁ u w = D.g t p₂ u w := by
    rintro p _ rfl; rfl
  exact hgen _ _ h

private lemma V_eq_of_pi2_eq {t : ℝ} {v w : E2} (h : pi2 v = pi2 w) : D.V t v = D.V t w := by
  have h0 : ∃ k0 : ℤ, v 0 - w 0 = k0 * (2 * Real.pi) := (pi1_eq_iff _ _).mp (congr_arg Prod.fst h)
  have h1 : ∃ k1 : ℤ, v 1 - w 1 = k1 * (2 * Real.pi) := (pi1_eq_iff _ _).mp (congr_arg Prod.snd h)
  rcases h0 with ⟨k0, hk0⟩
  rcases h1 with ⟨k1, hk1⟩
  have hx : 2 * v 0 = 2 * w 0 + (2 * k0 : ℤ) * (2 * Real.pi) := by push_cast; linarith
  have hy : 2 * v 1 = 2 * w 1 + (2 * k1 : ℤ) * (2 * Real.pi) := by push_cast; linarith
  have hyt : 2 * v 1 - 2 * Real.pi * t = (2 * w 1 - 2 * Real.pi * t) + (2 * k1 : ℤ) * (2 * Real.pi) := by
    push_cast; linarith
  have hfx : fxRaw t (v 0) (v 1) = fxRaw t (w 0) (w 1) := by
    unfold fxRaw Dfun
    rw [hx, hyt, hy, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hfy : fyRaw t (v 0) (v 1) = fyRaw t (w 0) (w 1) := by
    unfold fyRaw
    rw [hx, hyt, hy, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hg00 : D.g00 t v = D.g00 t w := D.g_eq_of_pi2_eq t e0 e0 h
  have hg01 : D.g01 t v = D.g01 t w := D.g_eq_of_pi2_eq t e0 e1 h
  have hg11 : D.g11 t v = D.g11 t w := D.g_eq_of_pi2_eq t e1 e1 h
  unfold V invG00 invG01 invG11 detG
  rw [hg00, hg01, hg11, hfx, hfy]

private lemma contDiffOn_g_entry (u w : E2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.g q.1 (pi2 q.2) u w)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  intro ⟨t, v⟩ htv
  let p := pi2 v
  let c : E2 := pickLift p - v
  have hpi_c : ∀ x : E2, pi2 (x + c) = pi2 x := by
    intro x
    have h0 : ∃ k0 : ℤ, pickLift p 0 - v 0 = k0 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.fst (pi2_pickLift p))
    have h1 : ∃ k1 : ℤ, pickLift p 1 - v 1 = k1 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.snd (pi2_pickLift p))
    rcases h0 with ⟨k0, hk0⟩; rcases h1 with ⟨k1, hk1⟩
    ext
    · change pi1 (x 0 + (pickLift p 0 - v 0)) = pi1 (x 0); rw [hk0, pi1_add_int_mul]
    · change pi1 (x 1 + (pickLift p 1 - v 1)) = pi1 (x 1); rw [hk1, pi1_add_int_mul]
  have hchart := D.hg_fam.2 p u w
  have hcongr_chart : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.g q.1 (pi2 q.2) u w)
      (Set.Icc (0 : ℝ) 1 ×ˢ (chartAt E2 p).target) := by
    refine hchart.congr fun q hq => ?_
    have hz_src : pi2 q.2 ∈ (chartAt E2 p).source := (chartAt E2 p).map_target hq.2
    change D.g q.1 (pi2 q.2) u w = D.g q.1 (pi2 q.2)
      (tangentCoordChange (𝓡 2) p (pi2 q.2) (pi2 q.2) u)
      (tangentCoordChange (𝓡 2) p (pi2 q.2) (pi2 q.2) w)
    rw [torus_tangentCoordChange_eq_id hz_src]; rfl
  let shift : ℝ × E2 → ℝ × E2 := fun q => (q.1, q.2 + c)
  have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) shift :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hshift_mem : shift (t, v) ∈ Set.Icc (0 : ℝ) 1 ×ˢ (chartAt E2 p).target := by
    refine ⟨htv.1, ?_⟩
    have hv_eq : v + c = pickLift p := by dsimp only [c]; abel
    change v + c ∈ box2 (pickLift p)
    rw [hv_eq]; exact mem_box2_self _
  have hopen_pre : IsOpen {x : E2 | x + c ∈ (chartAt E2 p).target} :=
    (chartAt E2 p).open_target.preimage (continuous_id.add continuous_const)
  have hv_mem : v ∈ {x : E2 | x + c ∈ (chartAt E2 p).target} := hshift_mem.2
  have hcomp : ContDiffWithinAt ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.g q.1 (pi2 (q.2 + c)) u w)
      (Set.Icc (0 : ℝ) 1 ×ˢ {x : E2 | x + c ∈ (chartAt E2 p).target}) (t, v) :=
    (hcongr_chart (shift (t, v)) hshift_mem).comp (t, v) hshift_cd.contDiffWithinAt
      (fun q hq => ⟨hq.1, hq.2⟩)
  have hfun_eq : (fun q : ℝ × E2 => D.g q.1 (pi2 (q.2 + c)) u w) =
      (fun q : ℝ × E2 => D.g q.1 (pi2 q.2) u w) := by
    funext q; rw [hpi_c]
  rw [hfun_eq] at hcomp
  have hnhds : Set.Icc (0 : ℝ) 1 ×ˢ {x : E2 | x + c ∈ (chartAt E2 p).target} ∈
      nhdsWithin (t, v) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.univ ×ˢ {x : E2 | x + c ∈ (chartAt E2 p).target},
      isOpen_univ.prod hopen_pre, ⟨trivial, hv_mem⟩, fun q hq => ⟨hq.2.1, hq.1.2⟩⟩
  exact hcomp.mono_of_mem_nhdsWithin hnhds

private lemma contDiffOn_V :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hg00 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.g00 q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ) :=
    D.contDiffOn_g_entry e0 e0
  have hg01 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.g01 q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ) :=
    D.contDiffOn_g_entry e0 e1
  have hg11 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.g11 q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ) :=
    D.contDiffOn_g_entry e1 e1
  have hdet : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.detG q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ) :=
    (hg00.mul hg11).sub (hg01.pow 2)
  have hdet_ne : ∀ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E2), D.detG q.1 q.2 ≠ 0 :=
    fun q hq => (D.detG_pos hq.1 q.2).ne'
  have hi00 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.invG00 q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ) :=
    hg11.div hdet hdet_ne
  have hi01 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.invG01 q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ) :=
    hg01.neg.div hdet hdet_ne
  have hi11 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => D.invG11 q.1 q.2) (Set.Icc 0 1 ×ˢ Set.univ) :=
    hg00.div hdet hdet_ne
  have hfx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => fxRaw q.1 (q.2 0) (q.2 1)) := by
    unfold fxRaw Dfun Afun Bfun
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.1) := contDiff_fst
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.2 0) := contDiff_coord0.comp contDiff_snd
    have hy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.2 1) := contDiff_coord1.comp contDiff_snd
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.sin (Real.pi * q.1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul ht)
    have hA : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => 1 + 4 * Real.sin (Real.pi * q.1) ^ 2) :=
      contDiff_const.add (contDiff_const.mul (hs.pow 2))
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => (3 - 2 * Real.sin (Real.pi * q.1) ^ 2) / 2) :=
      (contDiff_const.sub (contDiff_const.mul (hs.pow 2))).div_const 2
    have hcy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.cos (2 * q.2 1)) :=
      Real.contDiff_cos.comp (contDiff_const.mul hy)
    have hcyt : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.cos (2 * q.2 1 - 2 * Real.pi * q.1)) :=
      Real.contDiff_cos.comp ((contDiff_const.mul hy).sub (contDiff_const.mul ht))
    exact (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hx))).mul
      (hA.add (hB.mul (hcyt.sub hcy)))
  have hfy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => fyRaw q.1 (q.2 0) (q.2 1)) := by
    unfold fyRaw Bfun
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.1) := contDiff_fst
    have hx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.2 0) := contDiff_coord0.comp contDiff_snd
    have hy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => q.2 1) := contDiff_coord1.comp contDiff_snd
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.sin (Real.pi * q.1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul ht)
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => -(3 - 2 * Real.sin (Real.pi * q.1) ^ 2)) :=
      (contDiff_const.sub (contDiff_const.mul (hs.pow 2))).neg
    have hcx : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.cos (2 * q.2 0)) :=
      Real.contDiff_cos.comp (contDiff_const.mul hx)
    have hsy : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.sin (2 * q.2 1)) :=
      Real.contDiff_sin.comp (contDiff_const.mul hy)
    have hsyt : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × E2 => Real.sin (2 * q.2 1 - 2 * Real.pi * q.1)) :=
      Real.contDiff_sin.comp ((contDiff_const.mul hy).sub (contDiff_const.mul ht))
    exact hB.mul (((contDiff_const.add hcx).mul hsyt).add ((contDiff_const.sub hcx).mul hsy))
  have hc0 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × E2 => D.invG00 q.1 q.2 * fxRaw q.1 (q.2 0) (q.2 1) +
        D.invG01 q.1 q.2 * fyRaw q.1 (q.2 0) (q.2 1)) (Set.Icc 0 1 ×ˢ Set.univ) :=
    (hi00.mul hfx.contDiffOn).add (hi01.mul hfy.contDiffOn)
  have hc1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : ℝ × E2 => D.invG01 q.1 q.2 * fxRaw q.1 (q.2 0) (q.2 1) +
        D.invG11 q.1 q.2 * fyRaw q.1 (q.2 0) (q.2 1)) (Set.Icc 0 1 ×ˢ Set.univ) :=
    (hi01.mul hfx.contDiffOn).add (hi11.mul hfy.contDiffOn)
  exact contDiff_mkE2.comp_contDiffOn (hc0.prodMk hc1)

private lemma isGradVector_V {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) :
    IsGradVector 2 (D.g t) (fTorus t) (pi2 v) (D.V t v) := by
  intro w
  let w' : E2 := w
  change D.g t (pi2 v) (D.V t v) w' = mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (fTorus t) (pi2 v) w'
  rw [show fTorus t = descend (fE2 t) from rfl,
    mfderiv_descend_apply (fE2_biperiodic t) (fun u => (hasFDerivAt_fE2 t u).differentiableAt) v w',
    fderiv_fE2_apply, D.g_apply_expand ht v (D.V t v) w']
  unfold V invG00 invG01 invG11
  simp only [mkE2_zero, mkE2_one]
  have hd : D.detG t v ≠ 0 := (D.detG_pos ht v).ne'
  have hdet : D.detG t v = D.g00 t v * D.g11 t v - D.g01 t v ^ 2 := rfl
  field_simp [hd]
  rw [hdet]; ring

private lemma isGradVector_unique {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : Torus2)
    {u₁ u₂ : TangentSpace (𝓡 2) p}
    (h1 : IsGradVector 2 (D.g t) (fTorus t) p u₁)
    (h2 : IsGradVector 2 (D.g t) (fTorus t) p u₂) : u₁ = u₂ := by
  by_contra hne
  have hsub : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := (D.hg_fam.1 t ht).2.1 p (u₁ - u₂) hsub
  have hzero : D.g t p (u₁ - u₂) (u₁ - u₂) = 0 := by
    have hlin : D.g t p (u₁ - u₂) (u₁ - u₂) = D.g t p u₁ (u₁ - u₂) - D.g t p u₂ (u₁ - u₂) := by
      rw [map_sub (D.g t p), FunLike.coe_sub, Pi.sub_apply]
    rw [hlin, h1 (u₁ - u₂), h2 (u₁ - u₂)]
    exact sub_self _
  linarith

private lemma V_zero_iff {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) :
    D.V t v = 0 ↔ fxRaw t (v 0) (v 1) = 0 ∧ fyRaw t (v 0) (v 1) = 0 := by
  constructor
  · intro hV
    have hgrad := D.isGradVector_V ht v
    have hcrit : IsCritPoint 2 (fTorus t) (pi2 v) := by
      ext w
      change mfderiv (𝓡 2) (𝓘(ℝ, ℝ)) (fTorus t) (pi2 v) w = 0
      rw [← hgrad w]
      have hz : (D.V t v : TangentSpace (𝓡 2) (pi2 v)) = (0 : TangentSpace (𝓡 2) (pi2 v)) := hV
      have h0 : D.g t (pi2 v) (0 : TangentSpace (𝓡 2) (pi2 v)) w = 0 := by rw [map_zero]; rfl
      exact (congr_arg (fun z => D.g t (pi2 v) z w) hz).trans h0
    exact (isCrit_iff_fE2 v).mp hcrit
  · rintro ⟨hfx, hfy⟩
    unfold V; rw [hfx, hfy]
    ext i; fin_cases i <;> simp [mkE2]

private lemma rep_in_fund_domain (v : E2) :
    ∃ w : E2, pi2 w = pi2 v ∧
      w ∈ (fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  let x := liftNear1 Real.pi (pi1 (v 0))
  let y := liftNear1 Real.pi (pi1 (v 1))
  refine ⟨mkE2 x y, ?_, ⟨(x, y), ⟨?_, ?_⟩, rfl⟩⟩
  · ext
    · exact pi1_liftNear1 Real.pi (pi1 (v 0))
    · exact pi1_liftNear1 Real.pi (pi1 (v 1))
  · change liftNear1 Real.pi (pi1 (v 0)) ∈ Set.Icc 0 (2 * Real.pi)
    rw [liftNear1_pi1]
    have h1 := Int.floor_le ((v 0 - (Real.pi - Real.pi)) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((v 0 - (Real.pi - Real.pi)) / (2 * Real.pi))
    simp only [sub_self, sub_zero] at h1 h2 ⊢
    have hm1 := mul_le_mul_of_nonneg_right h1 two_pi_pos.le
    have hm2 := mul_lt_mul_of_pos_right h2 two_pi_pos
    rw [div_mul_cancel₀ _ two_pi_pos.ne'] at hm1 hm2
    constructor <;> linarith
  · change liftNear1 Real.pi (pi1 (v 1)) ∈ Set.Icc 0 (2 * Real.pi)
    rw [liftNear1_pi1]
    have h1 := Int.floor_le ((v 1 - (Real.pi - Real.pi)) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((v 1 - (Real.pi - Real.pi)) / (2 * Real.pi))
    simp only [sub_self, sub_zero] at h1 h2 ⊢
    have hm1 := mul_le_mul_of_nonneg_right h1 two_pi_pos.le
    have hm2 := mul_lt_mul_of_pos_right h2 two_pi_pos
    rw [div_mul_cancel₀ _ two_pi_pos.ne'] at hm1 hm2
    constructor <;> linarith

private lemma uniform_coercivity :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v u : E2, c₀ * ‖u‖ ^ 2 ≤ D.g t (pi2 v) u u := by
  let K : Set (ℝ × E2) := Set.Icc (0 : ℝ) 1 ×ˢ
    ((fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)))
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).image continuous_mkE2)
  have hK_ne : K.Nonempty := ⟨(0, mkE2 0 0), ⟨⟨le_rfl, zero_le_one⟩,
    ⟨(0, 0), ⟨⟨le_rfl, two_pi_pos.le⟩, ⟨le_rfl, two_pi_pos.le⟩⟩, rfl⟩⟩⟩
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E2) := fun q hq => ⟨hq.1, trivial⟩
  have hcoerc_c : ContinuousOn (fun q : ℝ × E2 => D.detG q.1 q.2 / (D.g00 q.1 q.2 + D.g11 q.1 q.2)) K := by
    have h00 := (D.contDiffOn_g_entry e0 e0).continuousOn.mono hK_sub
    have h01 := (D.contDiffOn_g_entry e0 e1).continuousOn.mono hK_sub
    have h11 := (D.contDiffOn_g_entry e1 e1).continuousOn.mono hK_sub
    exact ((h00.mul h11).sub (h01.pow 2)).div (h00.add h11)
      (fun q hq => by linarith [D.g00_pos hq.1 q.2, D.g11_pos hq.1 q.2])
  obtain ⟨q₀, hq₀K, hq₀min⟩ := hK_comp.exists_isMinOn hK_ne hcoerc_c
  refine ⟨D.detG q₀.1 q₀.2 / (D.g00 q₀.1 q₀.2 + D.g11 q₀.1 q₀.2),
    div_pos (D.detG_pos hq₀K.1 q₀.2) (by linarith [D.g00_pos hq₀K.1 q₀.2, D.g11_pos hq₀K.1 q₀.2]), ?_⟩
  intro t ht v u
  obtain ⟨w, hpi, hwK⟩ := rep_in_fund_domain v
  have hmin : D.detG q₀.1 q₀.2 / (D.g00 q₀.1 q₀.2 + D.g11 q₀.1 q₀.2) ≤
      D.detG t w / (D.g00 t w + D.g11 t w) := hq₀min (show (t, w) ∈ K from ⟨ht, hwK⟩)
  have htr_pos : 0 < D.g00 t w + D.g11 t w := by linarith [D.g00_pos ht w, D.g11_pos ht w]
  have hnorm2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  have halg : (D.detG t w / (D.g00 t w + D.g11 t w)) * (u 0 ^ 2 + u 1 ^ 2) ≤
      D.g00 t w * u 0 * u 0 + D.g01 t w * (u 0 * u 1 + u 1 * u 0) + D.g11 t w * u 1 * u 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ htr_pos]
    unfold detG
    nlinarith [sq_nonneg (D.g00 t w * u 0 + D.g01 t w * u 1),
      sq_nonneg (D.g01 t w * u 0 + D.g11 t w * u 1)]
  rw [D.g_eq_of_pi2_eq t u u hpi.symm, D.g_apply_expand ht w u u, hnorm2]
  exact (mul_le_mul_of_nonneg_right hmin (by positivity)).trans halg

/-- Uniform metric coercivity, velocity bound, and spatial Lipschitz constant. -/
private lemma uniform_bounds :
    ∃ c₀ M_V L_V : ℝ, 0 < c₀ ∧ 0 < M_V ∧ 0 < L_V ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v u : E2, c₀ * ‖u‖ ^ 2 ≤ D.g t (pi2 v) u u) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : E2, ‖D.V t v‖ ≤ M_V) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v w : E2, ‖D.V t v - D.V t w‖ ≤ L_V * ‖v - w‖) := by
  obtain ⟨c₀, hc₀_pos, hcoerc⟩ := D.uniform_coercivity
  let K : Set (ℝ × E2) := Set.Icc (0 : ℝ) 1 ×ˢ
    ((fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)))
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).image continuous_mkE2)
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E2) := fun q hq => ⟨hq.1, trivial⟩
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (D.contDiffOn_V.continuousOn.mono hK_sub)
  let M_V := max 1 M₀
  have hMV_pos : 0 < M_V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hV_cd1 : ContDiffOn ℝ 1 (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    D.contDiffOn_V.of_le (WithTop.coe_le_coe.mpr le_top)
  have hU_ud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E2)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hDf_c : ContinuousOn
      (fderivWithin ℝ (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) K :=
    (hV_cd1.continuousOn_fderivWithin hU_ud le_rfl).mono hK_sub
  obtain ⟨L₀, hL₀⟩ := hK_comp.exists_bound_of_continuousOn hDf_c
  let L_V := max 1 L₀
  have hLV_pos : 0 < L_V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c₀, M_V, L_V, hc₀_pos, hMV_pos, hLV_pos, hcoerc, ?_, ?_⟩
  · intro t ht v
    obtain ⟨w, hpi, hwK⟩ := rep_in_fund_domain v
    rw [← D.V_eq_of_pi2_eq hpi]
    exact (hM₀ (t, w) ⟨ht, hwK⟩).trans (le_max_right _ _)
  · intro t ht v w
    have hVt_diff : ∀ u : E2, HasFDerivAt (D.V t)
        ((fderivWithin ℝ (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t, u)).comp
          (ContinuousLinearMap.inr ℝ ℝ E2)) u := by
      intro u
      have hfd := (hV_cd1.differentiableOn one_ne_zero (t, u) ⟨ht, trivial⟩).hasFDerivWithinAt
      have hinr : HasFDerivWithinAt (fun x : E2 => (t, x)) (ContinuousLinearMap.inr ℝ ℝ E2) Set.univ u :=
        ((hasFDerivAt_const t u).prodMk (hasFDerivAt_id u)).hasFDerivWithinAt
      have hcomp := hfd.comp u hinr (fun x _ => ⟨ht, trivial⟩)
      exact hcomp.hasFDerivAt Filter.univ_mem
    have hnorm_fd : ∀ u : E2, ‖fderiv ℝ (D.V t) u‖ ≤ L_V := by
      intro u
      obtain ⟨u', hpi, hu'K⟩ := rep_in_fund_domain u
      have hshift_eq : ∀ z : E2, D.V t (z + (u' - u)) = D.V t z := by
        intro z
        apply D.V_eq_of_pi2_eq
        have h0 : ∃ k0 : ℤ, u' 0 - u 0 = k0 * (2 * Real.pi) :=
          (pi1_eq_iff _ _).mp (congr_arg Prod.fst hpi)
        have h1 : ∃ k1 : ℤ, u' 1 - u 1 = k1 * (2 * Real.pi) :=
          (pi1_eq_iff _ _).mp (congr_arg Prod.snd hpi)
        rcases h0 with ⟨k0, hk0⟩; rcases h1 with ⟨k1, hk1⟩
        ext
        · change pi1 (z 0 + (u' 0 - u 0)) = pi1 (z 0); rw [hk0, pi1_add_int_mul]
        · change pi1 (z 1 + (u' 1 - u 1)) = pi1 (z 1); rw [hk1, pi1_add_int_mul]
      have hfd_eq : fderiv ℝ (D.V t) u = fderiv ℝ (D.V t) u' := by
        have huu' : u + (u' - u) = u' := by abel
        have h1 : HasFDerivAt (D.V t ∘ fun z => z + (u' - u)) (fderiv ℝ (D.V t) u') u := by
          have ha := (huu' ▸ hVt_diff u').comp u ((hasFDerivAt_id u).add_const (u' - u))
          simpa [(hVt_diff u').fderiv] using ha
        have h2 : (D.V t ∘ fun z => z + (u' - u)) = D.V t := funext hshift_eq
        rw [h2] at h1
        exact h1.fderiv
      rw [hfd_eq, (hVt_diff u').fderiv]
      calc ‖(fderivWithin ℝ (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t, u')).comp
              (ContinuousLinearMap.inr ℝ ℝ E2)‖
          ≤ ‖fderivWithin ℝ (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t, u')‖ *
            ‖ContinuousLinearMap.inr ℝ ℝ E2‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ L₀ * 1 := mul_le_mul (hL₀ (t, u') ⟨ht, hu'K⟩)
            (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp)
            (norm_nonneg _) (by linarith [norm_nonneg (fderivWithin ℝ (fun q : ℝ × E2 => D.V q.1 q.2)
              (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t, u')), hL₀ (t, u') ⟨ht, hu'K⟩])
        _ ≤ L_V := by linarith [le_max_right (1 : ℝ) L₀]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hVt_diff u).differentiableAt) (fun u _ => hnorm_fd u) (Set.mem_univ w) (Set.mem_univ v)

/-- Uniform equicontinuity of `t ↦ V t v` in `t ∈ [0, 1]` uniformly over all `v ∈ E2`. -/
private lemma V_equicontinuous_t :
    ∀ ε > 0, ∃ η > 0, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |t₁ - t₂| < η → ∀ v : E2, ‖D.V t₁ v - D.V t₂ v‖ < ε := by
  let K : Set (ℝ × E2) := Set.Icc (0 : ℝ) 1 ×ˢ
    ((fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)))
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).image continuous_mkE2)
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E2) := fun q hq => ⟨hq.1, trivial⟩
  have huc := hK_comp.uniformContinuousOn_of_continuous (D.contDiffOn_V.continuousOn.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨η, hη, hη_bd⟩ := huc ε hε
  refine ⟨η, hη, fun t₁ ht₁ t₂ ht₂ hdt v => ?_⟩
  let x := liftNear1 Real.pi (pi1 (v 0))
  let y := liftNear1 Real.pi (pi1 (v 1))
  let w := mkE2 x y
  have hpi : pi2 w = pi2 v := by
    ext
    · exact pi1_liftNear1 Real.pi (pi1 (v 0))
    · exact pi1_liftNear1 Real.pi (pi1 (v 1))
  have hwK : w ∈ (fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    refine ⟨(x, y), ⟨?_, ?_⟩, rfl⟩
    · change liftNear1 Real.pi (pi1 (v 0)) ∈ Set.Icc 0 (2 * Real.pi)
      rw [liftNear1_pi1]
      have h1 := Int.floor_le ((v 0 - (Real.pi - Real.pi)) / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one ((v 0 - (Real.pi - Real.pi)) / (2 * Real.pi))
      simp only [sub_self, sub_zero] at h1 h2 ⊢
      have hm1 := mul_le_mul_of_nonneg_right h1 two_pi_pos.le
      have hm2 := mul_lt_mul_of_pos_right h2 two_pi_pos
      rw [div_mul_cancel₀ _ two_pi_pos.ne'] at hm1 hm2
      constructor <;> linarith
    · change liftNear1 Real.pi (pi1 (v 1)) ∈ Set.Icc 0 (2 * Real.pi)
      rw [liftNear1_pi1]
      have h1 := Int.floor_le ((v 1 - (Real.pi - Real.pi)) / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one ((v 1 - (Real.pi - Real.pi)) / (2 * Real.pi))
      simp only [sub_self, sub_zero] at h1 h2 ⊢
      have hm1 := mul_le_mul_of_nonneg_right h1 two_pi_pos.le
      have hm2 := mul_lt_mul_of_pos_right h2 two_pi_pos
      rw [div_mul_cancel₀ _ two_pi_pos.ne'] at hm1 hm2
      constructor <;> linarith
  rw [← D.V_eq_of_pi2_eq hpi, ← D.V_eq_of_pi2_eq hpi]
  have hdist : dist (t₁, w) (t₂, w) < η := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]; exact hdt
  simpa [dist_eq_norm] using hη_bd (t₁, w) ⟨ht₁, hwK⟩ (t₂, w) ⟨ht₂, hwK⟩ hdist

/-- Lifted ascending gradient flow `Ψ t s v₀` on `E2`, solving `d/ds Ψ = V t (Ψ)`. -/
noncomputable def Ψ (t s : ℝ) (v₀ : E2) : E2 :=
  v₀ + ∫ τ in (0 : ℝ)..s, D.V t (pickLift (D.Φ t (-τ) (pi2 v₀)))

private lemma V_continuous_at_t {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Continuous (D.V t) := by
  have h : ContinuousOn ((fun q : ℝ × E2 => D.V q.1 q.2) ∘ fun x : E2 => (t, x)) Set.univ :=
    D.contDiffOn_V.continuousOn.comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := Set.univ))
      (fun x _ => ⟨ht, trivial⟩)
  exact continuousOn_univ.mp h

private lemma g_entry_continuous_at_t {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (u w : E2) :
    Continuous (fun v : E2 => D.g t (pi2 v) u w) := by
  have h : ContinuousOn ((fun q : ℝ × E2 => D.g q.1 (pi2 q.2) u w) ∘ fun x : E2 => (t, x)) Set.univ :=
    (D.contDiffOn_g_entry u w).continuousOn.comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := Set.univ))
      (fun x _ => ⟨ht, trivial⟩)
  exact continuousOn_univ.mp h

private lemma V_pickLift_continuous {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun p : Torus2 => D.V t (pickLift p)) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hopen : (chartAt E2 p).source ∈ nhds p :=
    (chartAt E2 p).open_source.mem_nhds (mem_chart_source E2 p)
  have hVt_c : Continuous (D.V t) := D.V_continuous_at_t ht
  have hcomp : ContinuousOn (D.V t ∘ chartAt E2 p) (chartAt E2 p).source :=
    hVt_c.comp_continuousOn (chartAt E2 p).continuousOn_toFun
  have hcongr : ContinuousOn (fun q : Torus2 => D.V t (pickLift q)) (chartAt E2 p).source := by
    refine hcomp.congr fun q hq => ?_
    apply D.V_eq_of_pi2_eq
    have hl : pi2 (chartAt E2 p q) = q := (chartAt E2 p).left_inv hq
    rw [pi2_pickLift, hl]
  exact hcongr.continuousAt hopen

private lemma hasDerivAt_Ψ_raw {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v₀ : E2) (s : ℝ) :
    HasDerivAt (fun τ => D.Ψ t τ v₀) (D.V t (pickLift (D.Φ t (-s) (pi2 v₀)))) s := by
  have hΦc : Continuous (fun τ : ℝ => D.Φ t (-τ) (pi2 v₀)) := by
    have h := (D.hΦ t ht).1.continuous
    exact h.comp (continuous_neg.prodMk continuous_const)
  have hvc : Continuous (fun τ : ℝ => D.V t (pickLift (D.Φ t (-τ) (pi2 v₀)))) :=
    (D.V_pickLift_continuous ht).comp hΦc
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hvc.intervalIntegrable 0 s)
    (hvc.stronglyMeasurableAtFilter _ _) hvc.continuousAt
  simpa [Ψ] using hi.const_add v₀

private lemma pi2_Ψ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v₀ : E2) (s : ℝ) :
    pi2 (D.Ψ t s v₀) = D.Φ t (-s) (pi2 v₀) := by
  let S : Set ℝ := {τ : ℝ | pi2 (D.Ψ t τ v₀) = D.Φ t (-τ) (pi2 v₀)}
  have h0 : (0 : ℝ) ∈ S := by
    change pi2 (D.Ψ t 0 v₀) = D.Φ t (-0) (pi2 v₀)
    simp [Ψ, (D.hΦ t ht).2.1]
  have hΨ_c : Continuous (fun τ => D.Ψ t τ v₀) :=
    continuous_iff_continuousAt.mpr fun τ => (D.hasDerivAt_Ψ_raw ht v₀ τ).continuousAt
  have hΦ_c : Continuous (fun τ => D.Φ t (-τ) (pi2 v₀)) :=
    (D.hΦ t ht).1.continuous.comp (continuous_neg.prodMk continuous_const)
  have hclosed : IsClosed S := isClosed_eq (pi2_continuous.comp hΨ_c) hΦ_c
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    let p₀ := D.Φ t (-s₀) (pi2 v₀)
    have hU : (chartAt E2 p₀).source ∈ nhds p₀ :=
      (chartAt E2 p₀).open_source.mem_nhds (mem_chart_source E2 p₀)
    have h1 : (fun τ => pi2 (D.Ψ t τ v₀)) ⁻¹' (chartAt E2 p₀).source ∈ nhds s₀ := by
      refine (pi2_continuous.comp hΨ_c).continuousAt.preimage_mem_nhds ?_
      change (chartAt E2 p₀).source ∈ nhds (pi2 (D.Ψ t s₀ v₀))
      rw [hs₀]; exact hU
    have h2 : (fun τ => D.Φ t (-τ) (pi2 v₀)) ⁻¹' (chartAt E2 p₀).source ∈ nhds s₀ :=
      hΦ_c.continuousAt.preimage_mem_nhds hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
    refine ⟨r, hr, fun s hs => ?_⟩
    -- Compare chart coordinates `α(τ) = chartAt p₀ (pi2 (Ψ τ))` and `β(τ) = chartAt p₀ (Φ (-τ))`
    let α : ℝ → E2 := fun τ => chartAt E2 p₀ (pi2 (D.Ψ t τ v₀))
    let β : ℝ → E2 := fun τ => chartAt E2 p₀ (D.Φ t (-τ) (pi2 v₀))
    have hα_d : ∀ τ ∈ Metric.ball s₀ r,
        HasDerivAt α (D.V t (pickLift (D.Φ t (-τ) (pi2 v₀)))) τ := by
      intro τ hτ
      have hsrc : pi2 (D.Ψ t τ v₀) ∈ (chartAt E2 p₀).source := (hball hτ).1
      have hev := torus_chart_comp_pi2_locally_add p₀ (D.Ψ t τ v₀) hsrc
      have hcd : HasFDerivAt (fun w : E2 => chartAt E2 p₀ (pi2 w))
          (ContinuousLinearMap.id ℝ E2) (D.Ψ t τ v₀) :=
        ((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq hev
      simpa [α, Function.comp_def] using hcd.comp_hasDerivAt τ (D.hasDerivAt_Ψ_raw ht v₀ τ)
    have hβ_d : ∀ τ ∈ Metric.ball s₀ r,
        HasDerivAt β (D.V t (pickLift (D.Φ t (-τ) (pi2 v₀)))) τ := by
      intro τ hτ
      have hsrc : D.Φ t (-τ) (pi2 v₀) ∈ (chartAt E2 p₀).source := (hball hτ).2
      have hcurve_md : MDifferentiable (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t σ (pi2 v₀)) :=
        ((D.hΦ t ht).1.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
      have hvel_eq : -(mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ => D.Φ t σ (pi2 v₀)) (-τ) 1) =
          D.V t (pickLift (D.Φ t (-τ) (pi2 v₀))) := by
        apply D.isGradVector_unique ht (D.Φ t (-τ) (pi2 v₀))
        · exact (D.hΦ t ht).2.2.2 (-τ) (pi2 v₀)
        · have hv := D.isGradVector_V ht (pickLift (D.Φ t (-τ) (pi2 v₀)))
          rwa [pi2_pickLift] at hv
      let q := D.Φ t (-τ) (pi2 v₀)
      have hmd_at := (hcurve_md (-τ)).hasMFDerivAt
      have hfd_q : HasDerivAt (fun σ : ℝ => chartAt E2 q (D.Φ t σ (pi2 v₀)))
          ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ => D.Φ t σ (pi2 v₀)) (-τ) 1) : E2) (-τ) := by
        let L : ℝ →L[ℝ] E2 := mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ => D.Φ t σ (pi2 v₀)) (-τ)
        have h1 : HasFDerivWithinAt (fun σ : ℝ => chartAt E2 q (D.Φ t σ (pi2 v₀))) L Set.univ (-τ) := by
          have h0 := hmd_at.2
          simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at h0
          exact h0
        exact (hasFDerivWithinAt_univ.mp h1).hasDerivAt
      have hfd_q_neg : HasDerivAt (fun σ : ℝ => chartAt E2 q (D.Φ t (-σ) (pi2 v₀)))
          (D.V t (pickLift q)) τ := by
        have h1 : HasDerivAt ((fun σ : ℝ => chartAt E2 q (D.Φ t σ (pi2 v₀))) ∘ fun σ => -σ)
            ((-1 : ℝ) • ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ => D.Φ t σ (pi2 v₀)) (-τ) 1) : E2)) τ :=
          hfd_q.scomp τ (hasDerivAt_neg τ)
        have heq : (-1 : ℝ) • ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ => D.Φ t σ (pi2 v₀)) (-τ) 1) : E2) =
            D.V t (pickLift q) := by
          rw [neg_one_smul]; exact hvel_eq
        rw [heq] at h1
        exact h1
      have htrans_mem : chartAt E2 q q ∈ ((boxChart (pickLift q)).symm.trans (boxChart (pickLift p₀))).source := by
        refine ⟨(chartAt E2 q).map_source (mem_chart_source E2 q), ?_⟩
        change pi2 (chartAt E2 q q) ∈ (chartAt E2 p₀).source
        have hql : pi2 (chartAt E2 q q) = q := (chartAt E2 q).left_inv (mem_chart_source E2 q)
        rw [hql]; exact hsrc
      have hev_tr := boxChart_transition_locally_add (pickLift q) (pickLift p₀) (chartAt E2 q q) htrans_mem
      have htr_d : HasFDerivAt ((boxChart (pickLift q)).symm.trans (boxChart (pickLift p₀)))
          (ContinuousLinearMap.id ℝ E2) (chartAt E2 q q) :=
        ((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq hev_tr
      have hcomp := htr_d.comp_hasDerivAt τ hfd_q_neg
      have hq_nhds : (fun σ => D.Φ t (-σ) (pi2 v₀)) ⁻¹' (chartAt E2 q).source ∈ nhds τ :=
        hΦ_c.continuousAt.preimage_mem_nhds ((chartAt E2 q).open_source.mem_nhds (mem_chart_source E2 q))
      have hev_β : (fun σ => ((boxChart (pickLift q)).symm.trans (boxChart (pickLift p₀)))
          (chartAt E2 q (D.Φ t (-σ) (pi2 v₀)))) =ᶠ[nhds τ] β := by
        filter_upwards [hq_nhds] with σ hσ
        change chartAt E2 p₀ ((chartAt E2 q).symm (chartAt E2 q (D.Φ t (-σ) (pi2 v₀)))) = _
        rw [(chartAt E2 q).left_inv hσ]
      simpa [Function.comp_def] using hcomp.congr_of_eventuallyEq hev_β.symm
    have hdiff_eq : α s - β s = α s₀ - β s₀ :=
      (convex_ball s₀ r).is_const_of_fderivWithin_eq_zero
        (fun τ hτ => ((hα_d τ hτ).sub (hβ_d τ hτ)).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          have h := (hα_d τ hτ).sub (hβ_d τ hτ)
          rw [sub_self] at h
          rw [h.hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hτ)]
          ext u; simp)
        hs (Metric.mem_ball_self hr)
    have hαβ_s0 : α s₀ = β s₀ := by dsimp only [α, β]; rw [hs₀]
    have hαβ_s : α s = β s := sub_eq_zero.mp (hdiff_eq.trans (sub_eq_zero.mpr hαβ_s0))
    have hleft1 : pi2 (D.Ψ t s v₀) = pi2 (α s) := ((chartAt E2 p₀).left_inv (hball hs).1).symm
    have hleft2 : D.Φ t (-s) (pi2 v₀) = pi2 (β s) := ((chartAt E2 p₀).left_inv (hball hs).2).symm
    change pi2 (D.Ψ t s v₀) = D.Φ t (-s) (pi2 v₀)
    rw [hleft1, hleft2, hαβ_s]
  have hclopen : IsClopen S := ⟨hclosed, hopen⟩
  have huniv : S = Set.univ := hclopen.eq_univ ⟨0, h0⟩
  exact Set.eq_univ_iff_forall.mp huniv s

private lemma hasDerivAt_Ψ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v₀ : E2) (s : ℝ) :
    HasDerivAt (fun τ => D.Ψ t τ v₀) (D.V t (D.Ψ t s v₀)) s := by
  have h := D.hasDerivAt_Ψ_raw ht v₀ s
  have heq : D.V t (pickLift (D.Φ t (-s) (pi2 v₀))) = D.V t (D.Ψ t s v₀) := by
    apply D.V_eq_of_pi2_eq
    rw [pi2_pickLift, D.pi2_Ψ ht v₀ s]
  rwa [heq] at h

private lemma Ψ_zero (t : ℝ) (v₀ : E2) : D.Ψ t 0 v₀ = v₀ := by simp [Ψ]

private lemma Ψ_add {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (s₁ s₂ : ℝ) (v₀ : E2) :
    D.Ψ t (s₁ + s₂) v₀ = D.Ψ t s₁ (D.Ψ t s₂ v₀) := by
  let α : ℝ → E2 := fun s => D.Ψ t (s + s₂) v₀
  let β : ℝ → E2 := fun s => D.Ψ t s (D.Ψ t s₂ v₀)
  have hdiff : ∀ s : ℝ, HasDerivAt (α - β) 0 s := by
    intro s
    have hα : HasDerivAt α (D.V t (pickLift (D.Φ t (-(s + s₂)) (pi2 v₀)))) s := by
      have h := (D.hasDerivAt_Ψ_raw ht v₀ (s + s₂)).scomp s ((hasDerivAt_id s).add_const s₂)
      simpa [α, Function.comp_def] using h
    have hβ : HasDerivAt β (D.V t (pickLift (D.Φ t (-s) (pi2 (D.Ψ t s₂ v₀))))) s :=
      D.hasDerivAt_Ψ_raw ht (D.Ψ t s₂ v₀) s
    have hsemi : D.Φ t (-(s + s₂)) (pi2 v₀) = D.Φ t (-s) (pi2 (D.Ψ t s₂ v₀)) := by
      rw [D.pi2_Ψ ht v₀ s₂, show -(s + s₂) = -s + (-s₂) by ring, (D.hΦ t ht).2.2.1]
    rw [hsemi] at hα
    simpa [sub_self] using hα.sub hβ
  have hconst : (α - β) s₁ = (α - β) 0 :=
    convex_univ.is_const_of_fderivWithin_eq_zero
      (fun s _ => (hdiff s).differentiableAt.differentiableWithinAt)
      (fun s _ => by
        rw [(hdiff s).hasFDerivAt.hasFDerivWithinAt.fderivWithin uniqueDiffWithinAt_univ]
        ext u; simp)
      (Set.mem_univ s₁) (Set.mem_univ 0)
  have h0 : (α - β) 0 = 0 := by simp [α, β, D.Ψ_zero]
  exact sub_eq_zero.mp (hconst.trans h0)

/-- Joint continuous dependence of `Ψ t s v₀` on `(t, v₀)` uniformly on `s ∈ [-T, T]`. -/
private lemma Ψ_continuous_uniform (T : ℝ) (hT : 0 ≤ T) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (v₀ : E2) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
      ∀ v : E2, ‖v - v₀‖ < δ → ∀ s ∈ Set.Icc (-T) T, ‖D.Ψ t s v - D.Ψ t₀ s v₀‖ < ε := by
  obtain ⟨_, _, L_V, _, _, hLV, _, _, hLip⟩ := D.uniform_bounds
  intro ε hε
  let E := Real.exp ((2 * L_V + 1) * T)
  have hE : 0 < E := Real.exp_pos _
  let δ₀ := min (ε / (2 * Real.sqrt E)) (Real.sqrt ((ε ^ 2 / (2 * E)) * (2 * L_V + 1)))
  have hδ₀ : 0 < δ₀ := by positivity
  obtain ⟨η, hη, hη_bd⟩ := D.V_equicontinuous_t δ₀ hδ₀
  refine ⟨min η δ₀, lt_min hη hδ₀, fun t ht hdt v hdv s hs => ?_⟩
  have hM : ∀ w : E2, ‖D.V t₀ w - D.V t w‖ ≤ δ₀ := fun w =>
    (hη_bd t₀ ht₀ t ht (by rw [abs_sub_comm]; exact hdt.trans_le (min_le_left _ _)) w).le
  have hbound_pos : ∀ τ ∈ Set.Icc 0 T, ‖D.Ψ t₀ τ v₀ - D.Ψ t τ v‖ ^ 2 < ε ^ 2 := by
    intro τ hτ
    have hgr := ode_gronwall_E2 hT hLV hδ₀.le
      (fun σ _ => D.hasDerivAt_Ψ ht₀ v₀ σ)
      (fun σ _ => D.hasDerivAt_Ψ ht v σ)
      (hLip t₀ ht₀) hM τ hτ
    rw [D.Ψ_zero, D.Ψ_zero] at hgr
    have h1 : ‖v₀ - v‖ ^ 2 < ε ^ 2 / (4 * E) := by
      have hlt : ‖v₀ - v‖ < ε / (2 * Real.sqrt E) := by
        rw [norm_sub_rev]
        exact hdv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      have heq : (ε / (2 * Real.sqrt E)) ^ 2 = ε ^ 2 / (4 * E) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hE.le]; ring
      rwa [heq] at hsq
    have h2 : δ₀ ^ 2 / (2 * L_V + 1) ≤ ε ^ 2 / (2 * E) := by
      have hle : δ₀ ≤ Real.sqrt ((ε ^ 2 / (2 * E)) * (2 * L_V + 1)) := min_le_right _ _
      have hsq : δ₀ ^ 2 ≤ (ε ^ 2 / (2 * E)) * (2 * L_V + 1) := by
        calc δ₀ ^ 2 ≤ Real.sqrt ((ε ^ 2 / (2 * E)) * (2 * L_V + 1)) ^ 2 :=
              pow_le_pow_left₀ hδ₀.le hle 2
          _ = (ε ^ 2 / (2 * E)) * (2 * L_V + 1) := Real.sq_sqrt (by positivity)
      exact (div_le_iff₀ (by linarith : 0 < 2 * L_V + 1)).mpr hsq
    have hexp_le : Real.exp ((2 * L_V + 1) * τ) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 (by linarith))
    have hsum : ‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1) < (3 / 4 : ℝ) * (ε ^ 2 / E) := by
      have : ε ^ 2 / (4 * E) + ε ^ 2 / (2 * E) = (3 / 4 : ℝ) * (ε ^ 2 / E) := by ring
      linarith
    have hmul : (‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1)) * Real.exp ((2 * L_V + 1) * τ) ≤
        (‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1)) * E :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have h3 : (3 / 4 : ℝ) * (ε ^ 2 / E) * E = (3 / 4 : ℝ) * ε ^ 2 := by field_simp [hE.ne']
    have h4 : (‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1)) * E < (3 / 4 : ℝ) * ε ^ 2 := by
      rw [← h3]; exact mul_lt_mul_of_pos_right hsum hE
    nlinarith [sq_pos_of_pos hε]
  have hbound_neg : ∀ τ ∈ Set.Icc 0 T, ‖D.Ψ t₀ (-τ) v₀ - D.Ψ t (-τ) v‖ ^ 2 < ε ^ 2 := by
    intro τ hτ
    have hd1 : ∀ σ ∈ Set.Icc 0 T, HasDerivAt (fun r => D.Ψ t₀ (-r) v₀) (-D.V t₀ (D.Ψ t₀ (-σ) v₀)) σ := by
      intro σ _
      have h1 : HasDerivAt ((fun τ => D.Ψ t₀ τ v₀) ∘ fun r => -r)
          ((-1 : ℝ) • D.V t₀ (D.Ψ t₀ (-σ) v₀)) σ :=
        (D.hasDerivAt_Ψ ht₀ v₀ (-σ)).scomp σ (hasDerivAt_neg σ)
      simpa [Function.comp_def, neg_one_smul] using h1
    have hd2 : ∀ σ ∈ Set.Icc 0 T, HasDerivAt (fun r => D.Ψ t (-r) v) (-D.V t (D.Ψ t (-σ) v)) σ := by
      intro σ _
      have h1 : HasDerivAt ((fun τ => D.Ψ t τ v) ∘ fun r => -r)
          ((-1 : ℝ) • D.V t (D.Ψ t (-σ) v)) σ :=
        (D.hasDerivAt_Ψ ht v (-σ)).scomp σ (hasDerivAt_neg σ)
      simpa [Function.comp_def, neg_one_smul] using h1
    have hLip' : ∀ u w : E2, ‖(-D.V t₀ u) - (-D.V t₀ w)‖ ≤ L_V * ‖u - w‖ := by
      intro u w; rw [neg_sub_neg, norm_sub_rev]; exact hLip t₀ ht₀ u w
    have hM' : ∀ w : E2, ‖(-D.V t₀ w) - (-D.V t w)‖ ≤ δ₀ := by
      intro w; rw [neg_sub_neg, norm_sub_rev]; exact hM w
    have hgr := ode_gronwall_E2 hT hLV hδ₀.le hd1 hd2 hLip' hM' τ hτ
    simp only [neg_zero, D.Ψ_zero] at hgr
    have h1 : ‖v₀ - v‖ ^ 2 < ε ^ 2 / (4 * E) := by
      have hlt : ‖v₀ - v‖ < ε / (2 * Real.sqrt E) := by
        rw [norm_sub_rev]
        exact hdv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
      have heq : (ε / (2 * Real.sqrt E)) ^ 2 = ε ^ 2 / (4 * E) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hE.le]; ring
      rwa [heq] at hsq
    have h2 : δ₀ ^ 2 / (2 * L_V + 1) ≤ ε ^ 2 / (2 * E) := by
      have hle : δ₀ ≤ Real.sqrt ((ε ^ 2 / (2 * E)) * (2 * L_V + 1)) := min_le_right _ _
      have hsq : δ₀ ^ 2 ≤ (ε ^ 2 / (2 * E)) * (2 * L_V + 1) := by
        calc δ₀ ^ 2 ≤ Real.sqrt ((ε ^ 2 / (2 * E)) * (2 * L_V + 1)) ^ 2 :=
              pow_le_pow_left₀ hδ₀.le hle 2
          _ = (ε ^ 2 / (2 * E)) * (2 * L_V + 1) := Real.sq_sqrt (by positivity)
      exact (div_le_iff₀ (by linarith : 0 < 2 * L_V + 1)).mpr hsq
    have hexp_le : Real.exp ((2 * L_V + 1) * τ) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 (by linarith))
    have hsum : ‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1) < (3 / 4 : ℝ) * (ε ^ 2 / E) := by
      have : ε ^ 2 / (4 * E) + ε ^ 2 / (2 * E) = (3 / 4 : ℝ) * (ε ^ 2 / E) := by ring
      linarith
    have hmul : (‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1)) * Real.exp ((2 * L_V + 1) * τ) ≤
        (‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1)) * E :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have h3 : (3 / 4 : ℝ) * (ε ^ 2 / E) * E = (3 / 4 : ℝ) * ε ^ 2 := by field_simp [hE.ne']
    have h4 : (‖v₀ - v‖ ^ 2 + δ₀ ^ 2 / (2 * L_V + 1)) * E < (3 / 4 : ℝ) * ε ^ 2 := by
      rw [← h3]; exact mul_lt_mul_of_pos_right hsum hE
    nlinarith [sq_pos_of_pos hε]
  have hsq : ‖D.Ψ t s v - D.Ψ t₀ s v₀‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_rev]
    rcases le_total 0 s with hs0 | hs0
    · exact hbound_pos s ⟨hs0, hs.2⟩
    · have := hbound_neg (-s) ⟨by linarith, by linarith [hs.1]⟩
      simpa using this
  nlinarith [norm_nonneg (D.Ψ t s v - D.Ψ t₀ s v₀)]

/-- Derivative of `fE2 t` along the ascending flow `Ψ t · v₀` equals `g_t(V, V) ≥ 0`. -/
private lemma hasDerivAt_fE2_Ψ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v₀ : E2) (s : ℝ) :
    HasDerivAt (fun τ => fE2 t (D.Ψ t τ v₀))
      (D.g t (pi2 (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀))) s := by
  have hcomp := (hasFDerivAt_fE2 t (D.Ψ t s v₀)).comp_hasDerivAt s (D.hasDerivAt_Ψ ht v₀ s)
  have heq : (fxRaw t (D.Ψ t s v₀ 0) (D.Ψ t s v₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      fyRaw t (D.Ψ t s v₀ 0) (D.Ψ t s v₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (D.V t (D.Ψ t s v₀)) =
      D.g t (pi2 (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀)) := by
    have hgrad := D.isGradVector_V ht (D.Ψ t s v₀) (D.V t (D.Ψ t s v₀))
    rw [show fTorus t = descend (fE2 t) from rfl,
      mfderiv_descend_apply (fE2_biperiodic t) (fun u => (hasFDerivAt_fE2 t u).differentiableAt)
        (D.Ψ t s v₀) (D.V t (D.Ψ t s v₀)),
      (hasFDerivAt_fE2 t (D.Ψ t s v₀)).fderiv] at hgrad
    exact hgrad.symm
  simpa [Function.comp_def, heq] using hcomp

private lemma fE2_Ψ_mono {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v₀ : E2) :
    Monotone (fun s => fE2 t (D.Ψ t s v₀)) := by
  refine monotone_of_deriv_nonneg (fun s => (D.hasDerivAt_fE2_Ψ ht v₀ s).differentiableAt) fun s => ?_
  rw [(D.hasDerivAt_fE2_Ψ ht v₀ s).deriv]
  obtain ⟨c₀, _, _, hc₀, _, _, hcoerc, _, _⟩ := D.uniform_bounds
  exact (mul_nonneg hc₀.le (sq_nonneg _)).trans (hcoerc t ht _ _)

private lemma fE2_abs_le {t : ℝ} (_ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) :
    |fE2 t v| ≤ 11 := by
  unfold fE2 fRaw Afun Bfun
  have h1 : |Real.cos (2 * v 0)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos (2 * v 1)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : |Real.cos (2 * v 1 - 2 * Real.pi * t)| ≤ 1 := Real.abs_cos_le_one _
  have hs0 : 0 ≤ Real.sin (Real.pi * t) ^ 2 := sq_nonneg _
  have hs1 : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hA : 0 ≤ 1 + 4 * Real.sin (Real.pi * t) ^ 2 ∧ 1 + 4 * Real.sin (Real.pi * t) ^ 2 ≤ 5 := by
    constructor <;> linarith
  have hB : 0 ≤ (3 - 2 * Real.sin (Real.pi * t) ^ 2) / 2 ∧
      (3 - 2 * Real.sin (Real.pi * t) ^ 2) / 2 ≤ 3 / 2 := by
    constructor <;> linarith
  have hc1 : -1 ≤ Real.cos (2 * v 0) ∧ Real.cos (2 * v 0) ≤ 1 := abs_le.mp h1
  have hc2 : -1 ≤ Real.cos (2 * v 1) ∧ Real.cos (2 * v 1) ≤ 1 := abs_le.mp h2
  have hc3 : -1 ≤ Real.cos (2 * v 1 - 2 * Real.pi * t) ∧ Real.cos (2 * v 1 - 2 * Real.pi * t) ≤ 1 :=
    abs_le.mp h3
  have ht1 : -(1 + Real.cos (2 * v 0)) ≤ (1 + Real.cos (2 * v 0)) * Real.cos (2 * v 1 - 2 * Real.pi * t) ∧
      (1 + Real.cos (2 * v 0)) * Real.cos (2 * v 1 - 2 * Real.pi * t) ≤ 1 + Real.cos (2 * v 0) := by
    constructor <;> nlinarith
  have ht2 : -(1 - Real.cos (2 * v 0)) ≤ (1 - Real.cos (2 * v 0)) * Real.cos (2 * v 1) ∧
      (1 - Real.cos (2 * v 0)) * Real.cos (2 * v 1) ≤ 1 - Real.cos (2 * v 0) := by
    constructor <;> nlinarith
  rw [abs_le]; constructor <;> nlinarith

/-- Every forward ascending trajectory `s ↦ Ψ t s v₀` converges as `s → +∞` to a critical point! -/
private lemma Ψ_tendsto_crit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v₀ : E2) :
    ∃ c : E2, (fxRaw t (c 0) (c 1) = 0 ∧ fyRaw t (c 0) (c 1) = 0) ∧
      Filter.Tendsto (fun s => D.Ψ t s v₀) Filter.atTop (nhds c) := by
  obtain ⟨c₀, M_V, L_V, hc₀, hMV, hLV, hcoerc, hVbd, hLip⟩ := D.uniform_bounds
  -- Step 1: `‖V t (Ψ t s v₀)‖ → 0` as `s → +∞` by Barbalat's lemma
  have hV_zero : Filter.Tendsto (fun s => ‖D.V t (D.Ψ t s v₀)‖ ^ 2) Filter.atTop (nhds 0) := by
    refine tendsto_zero_of_lipschitz_integral_le (L := 2 * M_V * L_V * M_V) (B := 22 / c₀)
      (by positivity) (fun s _ => sq_nonneg _) ?_ ?_
    · intro s₁ _ s₂ _
      have hdiff_Ψ : ‖D.Ψ t s₁ v₀ - D.Ψ t s₂ v₀‖ ≤ M_V * |s₁ - s₂| := by
        have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
          (fun s _ => (D.hasDerivAt_Ψ ht v₀ s).differentiableAt)
          (fun s _ => by rw [(D.hasDerivAt_Ψ ht v₀ s).deriv]; exact hVbd t ht _)
          (Set.mem_univ s₂) (Set.mem_univ s₁)
        simpa [Real.norm_eq_abs] using h
      have hdiff_V : ‖D.V t (D.Ψ t s₁ v₀) - D.V t (D.Ψ t s₂ v₀)‖ ≤ L_V * M_V * |s₁ - s₂| :=
        (hLip t ht _ _).trans (by calc L_V * ‖D.Ψ t s₁ v₀ - D.Ψ t s₂ v₀‖
            ≤ L_V * (M_V * |s₁ - s₂|) := mul_le_mul_of_nonneg_left hdiff_Ψ hLV.le
          _ = L_V * M_V * |s₁ - s₂| := by ring)
      have habs : |‖D.V t (D.Ψ t s₁ v₀)‖ - ‖D.V t (D.Ψ t s₂ v₀)‖| ≤ L_V * M_V * |s₁ - s₂| :=
        (abs_norm_sub_norm_le _ _).trans hdiff_V
      have hsum : ‖D.V t (D.Ψ t s₁ v₀)‖ + ‖D.V t (D.Ψ t s₂ v₀)‖ ≤ 2 * M_V := by
        linarith [hVbd t ht (D.Ψ t s₁ v₀), hVbd t ht (D.Ψ t s₂ v₀)]
      have hsq : |‖D.V t (D.Ψ t s₁ v₀)‖ ^ 2 - ‖D.V t (D.Ψ t s₂ v₀)‖ ^ 2| =
          (‖D.V t (D.Ψ t s₁ v₀)‖ + ‖D.V t (D.Ψ t s₂ v₀)‖) *
          |‖D.V t (D.Ψ t s₁ v₀)‖ - ‖D.V t (D.Ψ t s₂ v₀)‖| := by
        rw [show ‖D.V t (D.Ψ t s₁ v₀)‖ ^ 2 - ‖D.V t (D.Ψ t s₂ v₀)‖ ^ 2 =
            (‖D.V t (D.Ψ t s₁ v₀)‖ + ‖D.V t (D.Ψ t s₂ v₀)‖) *
            (‖D.V t (D.Ψ t s₁ v₀)‖ - ‖D.V t (D.Ψ t s₂ v₀)‖) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
      rw [hsq]
      calc (‖D.V t (D.Ψ t s₁ v₀)‖ + ‖D.V t (D.Ψ t s₂ v₀)‖) *
              |‖D.V t (D.Ψ t s₁ v₀)‖ - ‖D.V t (D.Ψ t s₂ v₀)‖|
          ≤ (2 * M_V) * (L_V * M_V * |s₁ - s₂|) :=
            mul_le_mul hsum habs (abs_nonneg _) (by positivity)
        _ = 2 * M_V * L_V * M_V * |s₁ - s₂| := by ring
    · intro T hT
      have hΨ_c : Continuous (fun s => D.Ψ t s v₀) :=
        continuous_iff_continuousAt.mpr fun s => (D.hasDerivAt_Ψ ht v₀ s).continuousAt
      have hVt_c : Continuous (D.V t) := D.V_continuous_at_t ht
      have hderiv_c : Continuous (fun s => D.g t (pi2 (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀))) := by
        have h00 : Continuous (fun v : E2 => D.g00 t v) := D.g_entry_continuous_at_t ht e0 e0
        have h01 : Continuous (fun v : E2 => D.g01 t v) := D.g_entry_continuous_at_t ht e0 e1
        have h11 : Continuous (fun v : E2 => D.g11 t v) := D.g_entry_continuous_at_t ht e1 e1
        have heq : (fun s => D.g t (pi2 (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀)) (D.V t (D.Ψ t s v₀))) =
            fun s => D.g00 t (D.Ψ t s v₀) * (D.V t (D.Ψ t s v₀) 0) * (D.V t (D.Ψ t s v₀) 0) +
              D.g01 t (D.Ψ t s v₀) * (D.V t (D.Ψ t s v₀) 0 * D.V t (D.Ψ t s v₀) 1 +
                D.V t (D.Ψ t s v₀) 1 * D.V t (D.Ψ t s v₀) 0) +
              D.g11 t (D.Ψ t s v₀) * (D.V t (D.Ψ t s v₀) 1) * (D.V t (D.Ψ t s v₀) 1) := by
          funext s; exact D.g_apply_expand ht _ _ _
        rw [heq]
        have hV0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hVt_c.comp hΨ_c)
        have hV1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (hVt_c.comp hΨ_c)
        exact ((((h00.comp hΨ_c).mul hV0).mul hV0).add
          ((h01.comp hΨ_c).mul ((hV0.mul hV1).add (hV1.mul hV0)))).add
          (((h11.comp hΨ_c).mul hV1).mul hV1)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => D.hasDerivAt_fE2_Ψ ht v₀ s) (hderiv_c.intervalIntegrable 0 T)
      have hmono := intervalIntegral.integral_mono_on hT
        (((hVt_c.comp hΨ_c).norm.pow 2).intervalIntegrable (μ := MeasureTheory.volume) 0 T |>.const_mul c₀)
        (hderiv_c.intervalIntegrable (μ := MeasureTheory.volume) 0 T)
        (fun s _ => hcoerc t ht (D.Ψ t s v₀) (D.V t (D.Ψ t s v₀)))
      rw [intervalIntegral.integral_const_mul, hftc] at hmono
      have hdiff_le : fE2 t (D.Ψ t T v₀) - fE2 t (D.Ψ t 0 v₀) ≤ 22 := by
        have h1 := (abs_le.mp (fE2_abs_le ht (D.Ψ t T v₀))).2
        have h2 := (abs_le.mp (fE2_abs_le ht (D.Ψ t 0 v₀))).1
        linarith
      exact (le_div_iff₀' hc₀).mpr (hmono.trans hdiff_le)
  -- Step 2: By compactness of `Torus2` and discreteness of critical points, `Ψ t s v₀` eventually
  -- stays in a `π/8`-ball of a unique critical point `c ∈ E2` and converges to `c`.
  have hcrit_near : ∀ ε > 0, ∃ δ > 0, ∀ v : E2, ‖D.V t v‖ < δ →
      ∃ c : E2, (fxRaw t (c 0) (c 1) = 0 ∧ fyRaw t (c 0) (c 1) = 0) ∧ ‖v - c‖ < ε := by
    intro ε hε
    by_contra hnot
    push Not at hnot
    -- Compact set `[0, 2π]²`
    let Q : Set E2 := (fun p : ℝ × ℝ => mkE2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi))
    have hQ_comp : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image continuous_mkE2
    have hseq : ∀ n : ℕ, ∃ w ∈ Q, ‖D.V t w‖ < 1 / ((n : ℝ) + 1) ∧
        ∀ c : E2, (fxRaw t (c 0) (c 1) = 0 ∧ fyRaw t (c 0) (c 1) = 0) → ε ≤ ‖w - c‖ := by
      intro n
      obtain ⟨v, hvV, hvc⟩ := hnot (1 / ((n : ℝ) + 1)) (by positivity)
      let x := liftNear1 Real.pi (pi1 (v 0))
      let y := liftNear1 Real.pi (pi1 (v 1))
      let w := mkE2 x y
      have hpi : pi2 w = pi2 v := by
        ext
        · exact pi1_liftNear1 Real.pi (pi1 (v 0))
        · exact pi1_liftNear1 Real.pi (pi1 (v 1))
      have hwQ : w ∈ Q := by
        refine ⟨(x, y), ⟨?_, ?_⟩, rfl⟩
        · change liftNear1 Real.pi (pi1 (v 0)) ∈ Set.Icc 0 (2 * Real.pi)
          rw [liftNear1_pi1]
          have h1 := Int.floor_le ((v 0 - (Real.pi - Real.pi)) / (2 * Real.pi))
          have h2 := Int.lt_floor_add_one ((v 0 - (Real.pi - Real.pi)) / (2 * Real.pi))
          simp only [sub_self, sub_zero] at h1 h2 ⊢
          have hm1 := mul_le_mul_of_nonneg_right h1 two_pi_pos.le
          have hm2 := mul_lt_mul_of_pos_right h2 two_pi_pos
          rw [div_mul_cancel₀ _ two_pi_pos.ne'] at hm1 hm2
          constructor <;> linarith
        · change liftNear1 Real.pi (pi1 (v 1)) ∈ Set.Icc 0 (2 * Real.pi)
          rw [liftNear1_pi1]
          have h1 := Int.floor_le ((v 1 - (Real.pi - Real.pi)) / (2 * Real.pi))
          have h2 := Int.lt_floor_add_one ((v 1 - (Real.pi - Real.pi)) / (2 * Real.pi))
          simp only [sub_self, sub_zero] at h1 h2 ⊢
          have hm1 := mul_le_mul_of_nonneg_right h1 two_pi_pos.le
          have hm2 := mul_lt_mul_of_pos_right h2 two_pi_pos
          rw [div_mul_cancel₀ _ two_pi_pos.ne'] at hm1 hm2
          constructor <;> linarith
      refine ⟨w, hwQ, by rw [D.V_eq_of_pi2_eq hpi]; exact hvV, fun c hc => ?_⟩
      -- Shift `c` by `v - w ∈ (2πℤ)²`
      have hpi_shift : pi2 (c + (v - w)) = pi2 c := by
        have h0 : ∃ k0 : ℤ, v 0 - w 0 = k0 * (2 * Real.pi) :=
          (pi1_eq_iff _ _).mp (congr_arg Prod.fst hpi.symm)
        have h1 : ∃ k1 : ℤ, v 1 - w 1 = k1 * (2 * Real.pi) :=
          (pi1_eq_iff _ _).mp (congr_arg Prod.snd hpi.symm)
        rcases h0 with ⟨k0, hk0⟩; rcases h1 with ⟨k1, hk1⟩
        ext
        · change pi1 (c 0 + (v 0 - w 0)) = pi1 (c 0); rw [hk0, pi1_add_int_mul]
        · change pi1 (c 1 + (v 1 - w 1)) = pi1 (c 1); rw [hk1, pi1_add_int_mul]
      have hc' : fxRaw t ((c + (v - w)) 0) ((c + (v - w)) 1) = 0 ∧
          fyRaw t ((c + (v - w)) 0) ((c + (v - w)) 1) = 0 := by
        rw [← D.V_zero_iff ht, D.V_eq_of_pi2_eq hpi_shift, D.V_zero_iff ht]
        exact hc
      have hnorm : ‖w - c‖ = ‖v - (c + (v - w))‖ := by
        have : v - (c + (v - w)) = w - c := by abel
        rw [this]
      rw [hnorm]
      exact hvc (c + (v - w)) hc'
    choose w hwQ hwV hwc using hseq
    obtain ⟨w₀, _, φ, hφ_mono, hφ_lim⟩ := hQ_comp.tendsto_subseq hwQ
    have hVt_c : Continuous (D.V t) := D.V_continuous_at_t ht
    have hVw₀ : D.V t w₀ = 0 := by
      have hlim1 : Filter.Tendsto (fun k => ‖D.V t (w (φ k))‖) Filter.atTop (nhds ‖D.V t w₀‖) :=
        (hVt_c.norm.tendsto w₀).comp hφ_lim
      have hlim0 : Filter.Tendsto (fun k => ‖D.V t (w (φ k))‖) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun k => norm_nonneg _) (fun k => (hwV (φ k)).le) ?_
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact h1.comp hφ_mono.tendsto_atTop
      exact norm_eq_zero.mp (tendsto_nhds_unique hlim1 hlim0)
    have hw₀_crit := (D.V_zero_iff ht w₀).mp hVw₀
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hφ_lim ε hε)
    have hlt : ‖w (φ k) - w₀‖ < ε := by simpa [dist_eq_norm] using hk k le_rfl
    linarith [hwc (φ k) w₀ hw₀_crit]
  -- Pick `T₀` so for all `s ≥ T₀`, `Ψ t s v₀` is within `π / 8` of a critical point
  obtain ⟨δ₀, hδ₀, hδ₀_imp⟩ := hcrit_near (Real.pi / 8) (by positivity)
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hV_zero (δ₀ ^ 2) (by positivity)
  have hnear0 : ∀ s ≥ T₀, ∃ c : E2, (fxRaw t (c 0) (c 1) = 0 ∧ fyRaw t (c 0) (c 1) = 0) ∧
      ‖D.Ψ t s v₀ - c‖ < Real.pi / 8 := by
    intro s hs
    have hsq := hT₀ s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hsq
    have hlt : ‖D.V t (D.Ψ t s v₀)‖ < δ₀ := by nlinarith [norm_nonneg (D.V t (D.Ψ t s v₀))]
    exact hδ₀_imp (D.Ψ t s v₀) hlt
  obtain ⟨c₀_pt, hc₀_crit, hc₀_dist⟩ := hnear0 T₀ le_rfl
  -- Connectedness of `[T₀, ∞)` forces `Ψ t s v₀` to stay in `ball c₀_pt (π / 8)` for all `s ≥ T₀`
  have hstay : ∀ s ≥ T₀, ‖D.Ψ t s v₀ - c₀_pt‖ < Real.pi / 8 := by
    have hΨ_c : Continuous (fun s => D.Ψ t s v₀) :=
      continuous_iff_continuousAt.mpr fun s => (D.hasDerivAt_Ψ ht v₀ s).continuousAt
    have hopen_rel : IsOpen {s : Set.Ici T₀ | ‖D.Ψ t s.1 v₀ - c₀_pt‖ < Real.pi / 8} :=
      (isOpen_lt ((hΨ_c.sub continuous_const).norm) continuous_const).preimage continuous_subtype_val
    have hclosed_rel : IsClosed {s : Set.Ici T₀ | ‖D.Ψ t s.1 v₀ - c₀_pt‖ < Real.pi / 8} := by
      have heq : {s : Set.Ici T₀ | ‖D.Ψ t s.1 v₀ - c₀_pt‖ < Real.pi / 8} =
          {s : Set.Ici T₀ | ‖D.Ψ t s.1 v₀ - c₀_pt‖ ≤ Real.pi / 4} := by
        ext ⟨s, hs⟩
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h; linarith [Real.pi_pos]
        · intro hle
          obtain ⟨c', hc'_crit, hc'_dist⟩ := hnear0 s hs
          have hcc' : ‖c' - c₀_pt‖ < Real.pi / 2 := by
            calc ‖c' - c₀_pt‖ = ‖(c' - D.Ψ t s v₀) + (D.Ψ t s v₀ - c₀_pt)‖ := by abel_nf
              _ ≤ ‖c' - D.Ψ t s v₀‖ + ‖D.Ψ t s v₀ - c₀_pt‖ := norm_add_le _ _
              _ = ‖D.Ψ t s v₀ - c'‖ + ‖D.Ψ t s v₀ - c₀_pt‖ := by rw [norm_sub_rev]
              _ < Real.pi / 8 + Real.pi / 4 := by linarith
              _ < Real.pi / 2 := by linarith [Real.pi_pos]
          have heqc : c' = c₀_pt := crit_separation ht hc'_crit hc₀_crit hcc'
          rwa [← heqc]
      rw [heq]
      exact (isClosed_le ((hΨ_c.sub continuous_const).norm) continuous_const).preimage continuous_subtype_val
    have _ : ConnectedSpace (Set.Ici T₀) := isConnected_iff_connectedSpace.mp isConnected_Ici
    have hclopen : IsClopen {s : Set.Ici T₀ | ‖D.Ψ t s.1 v₀ - c₀_pt‖ < Real.pi / 8} :=
      ⟨hclosed_rel, hopen_rel⟩
    have huniv := hclopen.eq_univ ⟨⟨T₀, Set.mem_Ici.mpr le_rfl⟩, hc₀_dist⟩
    intro s hs
    have hmem : (⟨s, hs⟩ : Set.Ici T₀) ∈ Set.univ := trivial
    rw [← huniv] at hmem
    exact hmem
  -- Now prove `Ψ t s v₀ → c₀_pt` as `s → +∞`
  refine ⟨c₀_pt, hc₀_crit, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_imp⟩ := hcrit_near (min ε (Real.pi / 8)) (lt_min hε (by positivity))
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hV_zero (δ ^ 2) (by positivity)
  refine ⟨max T₀ T₁, fun s hs => ?_⟩
  have hs0 : T₀ ≤ s := (le_max_left _ _).trans hs
  have hs1 : T₁ ≤ s := (le_max_right _ _).trans hs
  have hsq := hT₁ s hs1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hsq
  have hlt : ‖D.V t (D.Ψ t s v₀)‖ < δ := by nlinarith [norm_nonneg (D.V t (D.Ψ t s v₀))]
  obtain ⟨c', hc'_crit, hc'_dist⟩ := hδ_imp (D.Ψ t s v₀) hlt
  have hcc' : ‖c' - c₀_pt‖ < Real.pi / 2 := by
    calc ‖c' - c₀_pt‖ = ‖(c' - D.Ψ t s v₀) + (D.Ψ t s v₀ - c₀_pt)‖ := by abel_nf
      _ ≤ ‖c' - D.Ψ t s v₀‖ + ‖D.Ψ t s v₀ - c₀_pt‖ := norm_add_le _ _
      _ = ‖D.Ψ t s v₀ - c'‖ + ‖D.Ψ t s v₀ - c₀_pt‖ := by rw [norm_sub_rev]
      _ < Real.pi / 8 + Real.pi / 8 := add_lt_add (hc'_dist.trans_le (min_le_right _ _)) (hstay s hs0)
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  have heqc : c' = c₀_pt := crit_separation ht hc'_crit hc₀_crit hcc'
  rw [dist_eq_norm, ← heqc]
  exact hc'_dist.trans_le (min_le_left _ _)

/-- A non-constant ascending trajectory cannot converge to a local minimum (`fxx > 0 ∧ fyy > 0`). -/
private lemma not_tendsto_min {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {v₀ c : E2}
    (hne : D.V t v₀ ≠ 0)
    (hc_crit : fxRaw t (c 0) (c 1) = 0 ∧ fyRaw t (c 0) (c 1) = 0)
    (hmin_xx : 0 < fxxRaw t (c 0) (c 1)) (hmin_yy : 0 < fyyRaw t (c 0) (c 1))
    (hlim : Filter.Tendsto (fun s => D.Ψ t s v₀) Filter.atTop (nhds c)) : False := by
  -- Since `fE2 t` has `c` as a local minimum (`cos(2x)=-1, cos(2y)=-1`), `fE2 t c ≤ fE2 t w` near `c`
  have hcrit := (crit_fE2_iff ht c).mp hc_crit
  have hD := Dfun_ge ht (c 1)
  have hB := Bfun_bounds (t := t)
  have hcx : Real.cos (2 * c 0) = -1 := by
    rcases hcrit.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · unfold fxxRaw at hmin_xx; rw [h1] at hmin_xx; linarith
    · exact h1
  have hcy : Real.cos (2 * c 1) = -1 := by
    rcases hcrit.2 with ⟨h1, _⟩ | ⟨h1, hsy⟩
    · linarith
    · have hsq : Real.cos (2 * c 1) ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (2 * c 1); rw [hsy] at this; linarith
      rcases sq_eq_one_iff.mp hsq with h2 | h2
      · unfold fyyRaw at hmin_yy; rw [h1, h2] at hmin_yy; linarith
      · exact h2
  -- Even simpler: `fE2 t c` is the GLOBAL minimum on `E2`! Wait: check `fRaw t c 0 c 1` vs `fRaw t x y` near `c`!
  -- Actually `fE2 t` is strictly convex near `c` (`fRaw(x, y) - fRaw(c) ≥ 0` on `ball c r`)!
  -- Let's check directly: `fRaw t c 0 c 1 = -Afun t - Bfun t`!
  have hf_c : fE2 t c = -Afun t - Bfun t := by
    unfold fE2 fRaw; rw [hcx, hcy]; ring
  -- And for EVERY `(x, y)` in `E2`, `-Afun t - Bfun t ≤ fRaw t x y`?
  -- Check: `Afun t * cos(2x) + (Bfun t/2)*((1+cos(2x))*cos(2y-2πt) + (1-cos(2x))*cos(2y))`
  -- `≥ Afun t * cos(2x) + (Bfun t/2)*(-(1+cos(2x)) - (1-cos(2x))) = Afun t * cos(2x) - Bfun t ≥ -Afun t - Bfun t`!!
  have hf_global_min : ∀ w : E2, fE2 t c ≤ fE2 t w := by
    intro w
    rw [hf_c]
    unfold fE2 fRaw
    have hA_nn : 0 ≤ Afun t := by unfold Afun; positivity
    have hB_nn : 0 ≤ Bfun t := by linarith [hB.1]
    have hcx_ge : -1 ≤ Real.cos (2 * w 0) := Real.neg_one_le_cos _
    have hcx_le : Real.cos (2 * w 0) ≤ 1 := Real.cos_le_one _
    have hcy_ge : -1 ≤ Real.cos (2 * w 1) := Real.neg_one_le_cos _
    have hcyt_ge : -1 ≤ Real.cos (2 * w 1 - 2 * Real.pi * t) := Real.neg_one_le_cos _
    have ht1 : -(1 + Real.cos (2 * w 0)) ≤ (1 + Real.cos (2 * w 0)) * Real.cos (2 * w 1 - 2 * Real.pi * t) := by
      nlinarith
    have ht2 : -(1 - Real.cos (2 * w 0)) ≤ (1 - Real.cos (2 * w 0)) * Real.cos (2 * w 1) := by
      nlinarith
    nlinarith
  -- Meanwhile `fE2 t (Ψ t s v₀)` is strictly increasing at `s = 0`!
  obtain ⟨c₀, _, _, hc₀, _, _, hcoerc, _, _⟩ := D.uniform_bounds
  have hderiv0 : 0 < deriv (fun s => fE2 t (D.Ψ t s v₀)) 0 := by
    rw [(D.hasDerivAt_fE2_Ψ ht v₀ 0).deriv, D.Ψ_zero]
    have hn : 0 < ‖D.V t v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact lt_of_lt_of_le (mul_pos hc₀ hn) (hcoerc t ht v₀ (D.V t v₀))
  have hstrict : ∃ s₁ > 0, fE2 t v₀ < fE2 t (D.Ψ t s₁ v₀) := by
    have hhd := D.hasDerivAt_fE2_Ψ ht v₀ 0
    have hslope := hasDerivAt_iff_tendsto_slope.mp hhd
    have hpos_val : 0 < D.g t (pi2 (D.Ψ t 0 v₀)) (D.V t (D.Ψ t 0 v₀)) (D.V t (D.Ψ t 0 v₀)) := by
      rw [← hhd.deriv]; exact hderiv0
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    obtain ⟨δ, hδ, hδ_bd⟩ := hslope _ hpos_val
    refine ⟨δ / 2, by linarith, ?_⟩
    have hmem : δ / 2 ∈ ({0}ᶜ : Set ℝ) := by simp [show δ / 2 ≠ 0 by linarith]
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have hlt := hδ_bd hmem hdist
    rw [Real.dist_eq, slope_def_field, sub_zero, D.Ψ_zero] at hlt
    have hpos_sl : 0 < (fE2 t (D.Ψ t (δ / 2) v₀) - fE2 t v₀) / (δ / 2) := by
      linarith [(abs_lt.mp hlt).1]
    have := (div_pos_iff_of_pos_right (by linarith : 0 < δ / 2)).mp hpos_sl
    linarith
  obtain ⟨s₁, hs₁, hgt⟩ := hstrict
  have hf_lim : Filter.Tendsto (fun s => fE2 t (D.Ψ t s v₀)) Filter.atTop (nhds (fE2 t c)) :=
    ((fun w => (hasFDerivAt_fE2 t w).continuousAt) c).tendsto.comp hlim
  have hle_lim : fE2 t (D.Ψ t s₁ v₀) ≤ fE2 t c :=
    ge_of_tendsto hf_lim (Filter.eventually_atTop.mpr ⟨s₁, fun s hs => D.fE2_Ψ_mono ht v₀ hs⟩)
  linarith [hf_global_min v₀]

/-- The 4 maximum basins on `[0, 1] × E2` are open! -/
private lemma basin_open (i : Fin 4) :
    IsOpen {q : Set.Icc (0 : ℝ) 1 × E2 |
      Filter.Tendsto (fun s => D.Φ q.1.1 (-s) (pi2 q.2)) Filter.atTop (nhds (maxPt i q.1.1))} := by
  -- At every `(t, x)` with `pi2 x = maxPt i t`, `fE2 t x = Afun t + Bfun t` is the GLOBAL maximum!
  have hf_max_val : ∀ (t : ℝ), fE2 t (maxLift i t) = Afun t + Bfun t := by
    intro t
    fin_cases i <;> unfold fE2 fRaw maxLift <;> simp only [mkE2_zero, mkE2_one, mul_zero,
      Real.cos_zero, Real.cos_two_pi]
    · have h : 2 * (Real.pi * t) - 2 * Real.pi * t = 0 := by ring
      rw [h, Real.cos_zero]; ring
    · have h : 2 * (Real.pi * t) - 2 * Real.pi * t = 0 := by ring
      rw [h, Real.cos_zero]; ring
    · have h : 2 * (Real.pi + Real.pi * t) - 2 * Real.pi * t = 2 * Real.pi := by ring
      rw [h, Real.cos_two_pi]; ring
    · have h : 2 * (Real.pi + Real.pi * t) - 2 * Real.pi * t = 2 * Real.pi := by ring
      rw [h, Real.cos_two_pi]; ring
  -- For any `t ∈ [0, 1]` and `w` with `‖w - maxLift i t‖ = π/4`, `fE2 t w ≤ Afun t + Bfun t - 1/2`
  have hbarrier : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : E2,
      ‖w - maxLift i t‖ = Real.pi / 4 → fE2 t w ≤ Afun t + Bfun t - 1 / 8 := by
    intro t ht w hnorm
    -- Since `‖w - maxLift i t‖ = π/4`, either `|w 0 - maxLift i t 0| ≥ π/8` or `|w 1 - maxLift i t 1| ≥ π/8`
    have hcase : Real.pi / 8 ≤ |w 0 - maxLift i t 0| ∨ Real.pi / 8 ≤ |w 1 - maxLift i t 1| := by
      by_contra h
      push Not at h
      have hsq : ‖w - maxLift i t‖ ^ 2 = (w 0 - maxLift i t 0) ^ 2 + (w 1 - maxLift i t 1) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_two, Real.norm_eq_abs]
      have h1 : (w 0 - maxLift i t 0) ^ 2 < (Real.pi / 8) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h.1 (abs_nonneg _) two_ne_zero
      have h2 : (w 1 - maxLift i t 1) ^ 2 < (Real.pi / 8) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h.2 (abs_nonneg _) two_ne_zero
      rw [hnorm] at hsq
      nlinarith [sq_pos_of_pos Real.pi_pos]
    have hcos_drop : ∀ θ : ℝ, Real.pi / 4 ≤ |θ| → |θ| ≤ Real.pi / 2 → Real.cos θ ≤ 3 / 4 := by
      intro θ hlo hhi
      have habs : Real.cos θ = Real.cos |θ| := (Real.cos_abs θ).symm
      rw [habs]
      have hmono : Real.cos |θ| ≤ Real.cos (Real.pi / 4) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hlo
      rw [Real.cos_pi_div_four] at hmono
      have hsqrt : Real.sqrt 2 / 2 ≤ 3 / 4 := by
        have : Real.sqrt 2 ≤ 3 / 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      exact hmono.trans hsqrt
    have hA_ge : 1 ≤ Afun t := by unfold Afun; linarith [sq_nonneg (Real.sin (Real.pi * t))]
    have hB_ge : 1 ≤ Bfun t := Bfun_bounds.1
    have hcx_le : Real.cos (2 * w 0) ≤ 1 := Real.cos_le_one _
    have hcy_le : Real.cos (2 * w 1) ≤ 1 := Real.cos_le_one _
    have hcyt_le : Real.cos (2 * w 1 - 2 * Real.pi * t) ≤ 1 := Real.cos_le_one _
    have h1mcx_nn : 0 ≤ 1 - Real.cos (2 * w 0) := by linarith
    have h1pcx_nn : 0 ≤ 1 + Real.cos (2 * w 0) := by linarith [Real.neg_one_le_cos (2 * w 0)]
    have h0_le : |w 0 - maxLift i t 0| ≤ Real.pi / 4 := by
      rw [← hnorm]; exact abs_coord_le_norm (w - maxLift i t) 0
    have h1_le : |w 1 - maxLift i t 1| ≤ Real.pi / 4 := by
      rw [← hnorm]; exact abs_coord_le_norm (w - maxLift i t) 1
    have hcosx_eq : Real.cos (2 * w 0) = Real.cos (2 * (w 0 - maxLift i t 0)) := by
      fin_cases i <;> simp only [maxLift, mkE2_zero]
      · ring_nf
      · have h : 2 * w 0 = 2 * (w 0 - Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [h, Real.cos_add_int_mul_two_pi]
      · ring_nf
      · have h : 2 * w 0 = 2 * (w 0 - Real.pi) + (1 : ℤ) * (2 * Real.pi) := by push_cast; ring
        rw [h, Real.cos_add_int_mul_two_pi]
    have hcosy_eq : Real.cos (2 * w 1 - 2 * Real.pi * t) = Real.cos (2 * (w 1 - maxLift i t 1)) := by
      fin_cases i <;> simp only [maxLift, mkE2_one]
      · ring_nf
      · ring_nf
      · have h : 2 * w 1 - 2 * Real.pi * t = 2 * (w 1 - (Real.pi + Real.pi * t)) + (1 : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h, Real.cos_add_int_mul_two_pi]
      · have h : 2 * w 1 - 2 * Real.pi * t = 2 * (w 1 - (Real.pi + Real.pi * t)) + (1 : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h, Real.cos_add_int_mul_two_pi]
    unfold fE2 fRaw
    rcases hcase with hcx_big | hcy_big
    · have hcd : Real.cos (2 * w 0) ≤ 3 / 4 := by
        rw [hcosx_eq]
        refine hcos_drop _ ?_ ?_
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have ht1 : (1 + Real.cos (2 * w 0)) * Real.cos (2 * w 1 - 2 * Real.pi * t) ≤ 1 + Real.cos (2 * w 0) := by
        nlinarith
      have ht2 : (1 - Real.cos (2 * w 0)) * Real.cos (2 * w 1) ≤ 1 - Real.cos (2 * w 0) := by
        nlinarith
      nlinarith
    · have hcd : Real.cos (2 * w 1 - 2 * Real.pi * t) ≤ 3 / 4 := by
        rw [hcosy_eq]
        refine hcos_drop _ ?_ ?_
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hcx_nn : 0 ≤ Real.cos (2 * w 0) := by
        rw [hcosx_eq, ← Real.cos_abs]
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (2 * (w 0 - maxLift i t 0)), Real.pi_pos], by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith⟩
      have ht1 : (1 + Real.cos (2 * w 0)) * Real.cos (2 * w 1 - 2 * Real.pi * t) ≤
          (1 + Real.cos (2 * w 0)) * (3 / 4) := by nlinarith
      have ht2 : (1 - Real.cos (2 * w 0)) * Real.cos (2 * w 1) ≤ 1 - Real.cos (2 * w 0) := by
        nlinarith
      have hcomb : (1 + Real.cos (2 * w 0)) * (3 / 4 : ℝ) + (1 - Real.cos (2 * w 0)) ≤ 7 / 4 := by linarith
      have hBterm : Bfun t / 2 * ((1 + Real.cos (2 * w 0)) * Real.cos (2 * w 1 - 2 * Real.pi * t) +
          (1 - Real.cos (2 * w 0)) * Real.cos (2 * w 1)) ≤ Bfun t * (7 / 8) := by nlinarith
      -- Note `Afun t * cos(2*w 0) + Bfun t * (7/8) ≤ Afun t + Bfun t - 1/8` (use `1/8` in barrier!)
      nlinarith
  -- Trapping lemma: if `‖w - maxLift i t‖ < π/4` and `fE2 t w > Afun t + Bfun t - 1/4`,
  -- then `Ψ t s w → maxLift i t` as `s → +∞`!
  have htrap : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : E2,
      ‖w - maxLift i t‖ < Real.pi / 4 → Afun t + Bfun t - 1 / 8 < fE2 t w →
      Filter.Tendsto (fun s => D.Φ t (-s) (pi2 w)) Filter.atTop (nhds (maxPt i t)) := by
    intro t ht w hwn hwf
    have hstay : ∀ s ≥ 0, ‖D.Ψ t s w - maxLift i t‖ < Real.pi / 4 := by
      intro s hs
      by_contra hnot
      push Not at hnot
      have hΨ_c : Continuous (fun τ => ‖D.Ψ t τ w - maxLift i t‖) :=
        (continuous_iff_continuousAt.mpr fun τ => (D.hasDerivAt_Ψ ht w τ).continuousAt).sub
          continuous_const |>.norm
      have h0 : ‖D.Ψ t 0 w - maxLift i t‖ < Real.pi / 4 := by rw [D.Ψ_zero]; exact hwn
      have hmem : Real.pi / 4 ∈ Set.Icc (‖D.Ψ t 0 w - maxLift i t‖) (‖D.Ψ t s w - maxLift i t‖) :=
        ⟨h0.le, hnot⟩
      obtain ⟨s₁, hs₁, heq⟩ := intermediate_value_Icc hs hΨ_c.continuousOn hmem
      have hle := hbarrier t ht (D.Ψ t s₁ w) heq
      have hmono := D.fE2_Ψ_mono ht w hs₁.1
      dsimp only at hmono
      rw [D.Ψ_zero] at hmono
      linarith
    obtain ⟨c, hc_crit, hc_lim⟩ := D.Ψ_tendsto_crit ht w
    have hdist_le : ‖c - maxLift i t‖ ≤ Real.pi / 4 :=
      le_of_tendsto ((hc_lim.sub tendsto_const_nhds).norm)
        (Filter.eventually_atTop.mpr ⟨0, fun s hs => (hstay s hs).le⟩)
    have hmax_crit : fxRaw t (maxLift i t 0) (maxLift i t 1) = 0 ∧
        fyRaw t (maxLift i t 0) (maxLift i t 1) = 0 :=
      (isCrit_iff_fE2 (maxLift i t)).mp (maxPt_isCrit ht i)
    have hceq : c = maxLift i t :=
      crit_separation ht hc_crit hmax_crit (lt_of_le_of_lt hdist_le (by linarith [Real.pi_pos]))
    rw [hceq] at hc_lim
    have hpi_lim : Filter.Tendsto (fun s => pi2 (D.Ψ t s w)) Filter.atTop (nhds (maxPt i t)) :=
      (pi2_continuous.tendsto _).comp hc_lim
    exact hpi_lim.congr fun s => D.pi2_Ψ ht w s
  -- Now prove openness of the basin!
  rw [isOpen_iff_mem_nhds]
  intro ⟨⟨t₀, ht₀⟩, v₀⟩ hmem
  change Filter.Tendsto (fun s => D.Φ t₀ (-s) (pi2 v₀)) Filter.atTop (nhds (maxPt i t₀)) at hmem
  obtain ⟨c, hc_crit, hc_lim⟩ := D.Ψ_tendsto_crit ht₀ v₀
  have hpi_c : pi2 c = maxPt i t₀ :=
    tendsto_nhds_unique ((pi2_continuous.tendsto c).comp hc_lim |>.congr fun s => D.pi2_Ψ ht₀ v₀ s) hmem
  -- Pick `T ≥ 0` so `Ψ t₀ T v₀` is close to `c` (so `‖Ψ t₀ T v₀ - c‖ < π / 8` and `fE2 t₀ (Ψ t₀ T v₀) > Afun t₀ + Bfun t₀ - 1/8`)
  have hfc : fE2 t₀ c = Afun t₀ + Bfun t₀ := by
    rw [show fE2 t₀ c = fTorus t₀ (pi2 c) from (fTorus_pi2 t₀ c).symm, hpi_c, maxPt,
      fTorus_pi2, ← show fE2 t₀ (maxLift i t₀) = fRaw t₀ (maxLift i t₀ 0) (maxLift i t₀ 1) from rfl,
      hf_max_val t₀]
  have hf_lim : Filter.Tendsto (fun s => fE2 t₀ (D.Ψ t₀ s v₀)) Filter.atTop (nhds (Afun t₀ + Bfun t₀)) := by
    rw [← hfc]; exact ((hasFDerivAt_fE2 t₀ c).continuousAt).tendsto.comp hc_lim
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hc_lim (Real.pi / 16) (by positivity)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hf_lim (1 / 16) (by norm_num)
  let T := max 0 (max T₁ T₂)
  have hT0 : 0 ≤ T := le_max_left _ _
  have hdistT : ‖D.Ψ t₀ T v₀ - c‖ < Real.pi / 16 := by
    simpa [dist_eq_norm] using hT₁ T ((le_max_left T₁ T₂).trans (le_max_right 0 _))
  have hfT : Afun t₀ + Bfun t₀ - 1 / 16 < fE2 t₀ (D.Ψ t₀ T v₀) := by
    have h := hT₂ T ((le_max_right T₁ T₂).trans (le_max_right 0 _))
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  -- Shift `c - maxLift i t₀ ∈ (2πℤ)²`
  let shift : E2 := maxLift i t₀ - c
  have hshift_pi : ∀ w : E2, pi2 (w + shift) = pi2 w := by
    intro w
    have h0 : ∃ k0 : ℤ, maxLift i t₀ 0 - c 0 = k0 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.fst hpi_c.symm)
    have h1 : ∃ k1 : ℤ, maxLift i t₀ 1 - c 1 = k1 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.snd hpi_c.symm)
    rcases h0 with ⟨k0, hk0⟩; rcases h1 with ⟨k1, hk1⟩
    ext
    · change pi1 (w 0 + (maxLift i t₀ 0 - c 0)) = pi1 (w 0); rw [hk0, pi1_add_int_mul]
    · change pi1 (w 1 + (maxLift i t₀ 1 - c 1)) = pi1 (w 1); rw [hk1, pi1_add_int_mul]
  -- Use continuity of `maxLift i`, `Afun + Bfun`, `fRaw`, and `Ψ` at `(t₀, v₀)`!
  have hmax_c : Continuous (maxLift i) := by
    fin_cases i <;> unfold maxLift <;> exact continuous_mkE2.comp (continuous_const.prodMk (by fun_prop))
  have hAB_c : Continuous (fun t => Afun t + Bfun t) := by unfold Afun Bfun; fun_prop
  have hfn_c : Continuous (fun q : ℝ × E2 => fE2 q.1 q.2 - (Afun q.1 + Bfun q.1)) :=
    contDiff_fRaw_joint.continuous.sub (hAB_c.comp continuous_fst)
  obtain ⟨r₁, hr₁, hr₁_bd⟩ := Metric.continuousAt_iff.mp (hmax_c.continuousAt (x := t₀)) (Real.pi / 16) (by positivity)
  obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousAt_iff.mp (hfn_c.continuousAt (x := (t₀, D.Ψ t₀ T v₀))) (1 / 16) (by norm_num)
  obtain ⟨δ, hδ, hδ_bd⟩ := D.Ψ_continuous_uniform T hT0 t₀ ht₀ v₀ (min (Real.pi / 16) r₂) (lt_min (by positivity) hr₂)
  let ρ := min δ (min r₁ r₂)
  have hρ : 0 < ρ := lt_min hδ (lt_min hr₁ hr₂)
  rw [Metric.mem_nhds_iff]
  refine ⟨ρ, hρ, fun ⟨⟨t, ht⟩, v⟩ hdist => ?_⟩
  have hdt : |t - t₀| < ρ := by
    have h := (le_max_left (dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ⟨t₀, ht₀⟩) (dist v v₀)).trans_lt hdist
    simpa [Subtype.dist_eq, Real.dist_eq] using h
  have hdv : ‖v - v₀‖ < ρ := by
    have h := (le_max_right (dist (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ⟨t₀, ht₀⟩) (dist v v₀)).trans_lt hdist
    simpa [dist_eq_norm] using h
  have hΨ_close : ‖D.Ψ t T v - D.Ψ t₀ T v₀‖ < min (Real.pi / 16) r₂ :=
    hδ_bd t ht (hdt.trans_le (min_le_left _ _)) v (hdv.trans_le (min_le_left _ _)) T ⟨by linarith, le_rfl⟩
  let w := D.Ψ t T v + shift
  have hw_dist : ‖w - maxLift i t‖ < Real.pi / 4 := by
    have h1 : ‖maxLift i t - maxLift i t₀‖ < Real.pi / 16 := by
      simpa [dist_eq_norm] using hr₁_bd (by rw [Real.dist_eq]; exact hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have heq : w - maxLift i t = (D.Ψ t T v - D.Ψ t₀ T v₀) + (D.Ψ t₀ T v₀ - c) - (maxLift i t - maxLift i t₀) := by
      dsimp only [w, shift]; abel
    rw [heq]
    calc ‖(D.Ψ t T v - D.Ψ t₀ T v₀) + (D.Ψ t₀ T v₀ - c) - (maxLift i t - maxLift i t₀)‖
        ≤ ‖(D.Ψ t T v - D.Ψ t₀ T v₀) + (D.Ψ t₀ T v₀ - c)‖ + ‖maxLift i t - maxLift i t₀‖ := norm_sub_le _ _
      _ ≤ ‖D.Ψ t T v - D.Ψ t₀ T v₀‖ + ‖D.Ψ t₀ T v₀ - c‖ + ‖maxLift i t - maxLift i t₀‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ < Real.pi / 16 + Real.pi / 16 + Real.pi / 16 := by
          linarith [hΨ_close.trans_le (min_le_left _ _)]
      _ < Real.pi / 4 := by linarith [Real.pi_pos]
  have hw_f : Afun t + Bfun t - 1 / 8 < fE2 t w := by
    have hfw_eq : fE2 t w = fE2 t (D.Ψ t T v) := biperiodic_eq_of_pi2_eq (fE2_biperiodic t) (hshift_pi _)
    rw [hfw_eq]
    have hq_dist : dist (t, D.Ψ t T v) (t₀, D.Ψ t₀ T v₀) < r₂ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
      exact ⟨hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _)), hΨ_close.trans_le (min_le_right _ _)⟩
    have hf_close := hr₂_bd hq_dist
    rw [Real.dist_eq] at hf_close
    linarith [(abs_lt.mp hf_close).1]
  have hlim_w := htrap t ht w hw_dist hw_f
  have hpi_w : pi2 w = D.Φ t (-T) (pi2 v) := by
    rw [hshift_pi, D.pi2_Ψ ht v T]
  rw [hpi_w] at hlim_w
  -- Shift time `s ↦ s - T` in `Tendsto`!
  have hshift_lim : Filter.Tendsto (fun s => D.Φ t (-(s - T)) (D.Φ t (-T) (pi2 v))) Filter.atTop (nhds (maxPt i t)) := by
    have hsub : Filter.Tendsto (fun s : ℝ => s - T) Filter.atTop Filter.atTop := by
      simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-T) Filter.tendsto_id
    exact hlim_w.comp hsub
  refine hshift_lim.congr fun s => ?_
  rw [← (D.hΦ t ht).2.2.1]
  congr 1; ring

end MetricData

/-! ### Section 5: Index-1 saddle Conley box, cone Lyapunov lemma, 1D tangent space, and no saddle-to-saddle -/

/-- Explicit `2 × 2` continuous linear map on `E2` with matrix `[[a, b], [c, d]]`. -/
noncomputable def lin2 (a b c d : ℝ) : E2 →L[ℝ] E2 :=
  (a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
   b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e0 +
  (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
   d • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e1

@[simp] private lemma lin2_apply_0 (a b c d : ℝ) (w : E2) :
    (lin2 a b c d w) 0 = a * w 0 + b * w 1 := by
  simp [lin2, e0, e1]

@[simp] private lemma lin2_apply_1 (a b c d : ℝ) (w : E2) :
    (lin2 a b c d w) 1 = c * w 0 + d * w 1 := by
  simp [lin2, e0, e1]

private lemma lin2_comp (a b c d e f g h : ℝ) :
    (lin2 a b c d).comp (lin2 e f g h) =
      lin2 (a * e + b * g) (a * f + b * h) (c * e + d * g) (c * f + d * h) := by
  ext w i
  fin_cases i <;> simp [lin2_apply_0, lin2_apply_1] <;> ring

noncomputable def lin2Equiv (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) : E2 ≃L[ℝ] E2 :=
  ContinuousLinearEquiv.equivOfInverse
    (lin2 a b c d)
    (lin2 (d / (a * d - b * c)) (-b / (a * d - b * c)) (-c / (a * d - b * c)) (a / (a * d - b * c)))
    (fun w => by
      ext i
      fin_cases i
      · change ((lin2 _ _ _ _ ((lin2 a b c d) w)) 0) = w 0
        simp only [lin2_apply_0, lin2_apply_1]
        rw [show d / (a * d - b * c) * (a * w 0 + b * w 1) + -b / (a * d - b * c) * (c * w 0 + d * w 1) =
            ((a * d - b * c) * w 0) / (a * d - b * c) by ring, mul_div_cancel_left₀ _ hdet]
      · change ((lin2 _ _ _ _ ((lin2 a b c d) w)) 1) = w 1
        simp only [lin2_apply_0, lin2_apply_1]
        rw [show -c / (a * d - b * c) * (a * w 0 + b * w 1) + a / (a * d - b * c) * (c * w 0 + d * w 1) =
            ((a * d - b * c) * w 1) / (a * d - b * c) by ring, mul_div_cancel_left₀ _ hdet])
    (fun w => by
      ext i
      fin_cases i
      · change ((lin2 a b c d ((lin2 _ _ _ _) w)) 0) = w 0
        simp only [lin2_apply_0, lin2_apply_1]
        rw [show a * (d / (a * d - b * c) * w 0 + -b / (a * d - b * c) * w 1) +
            b * (-c / (a * d - b * c) * w 0 + a / (a * d - b * c) * w 1) =
            ((a * d - b * c) * w 0) / (a * d - b * c) by ring, mul_div_cancel_left₀ _ hdet]
      · change ((lin2 a b c d ((lin2 _ _ _ _) w)) 1) = w 1
        simp only [lin2_apply_0, lin2_apply_1]
        rw [show c * (d / (a * d - b * c) * w 0 + -b / (a * d - b * c) * w 1) +
            d * (-c / (a * d - b * c) * w 0 + a / (a * d - b * c) * w 1) =
            ((a * d - b * c) * w 1) / (a * d - b * c) by ring, mul_div_cancel_left₀ _ hdet])

private lemma lin2Equiv_toCLM (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (lin2Equiv a b c d hdet).toContinuousLinearMap = lin2 a b c d := rfl

private lemma lin2Equiv_symm_toCLM (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    (lin2Equiv a b c d hdet).symm.toContinuousLinearMap =
      lin2 (d / (a * d - b * c)) (-b / (a * d - b * c)) (-c / (a * d - b * c)) (a / (a * d - b * c)) := rfl

/-- Explicit positive eigenvalue `lamP > 0` of `[[p*h₁, q*h₂], [q*h₁, r*h₂]]` when `p*r - q^2 > 0, h₁*h₂ < 0`. -/
noncomputable def eigLamPlus (p q r h₁ h₂ : ℝ) : ℝ :=
  ((p * h₁ + r * h₂) + Real.sqrt ((p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂))) / 2

/-- Explicit magnitude `lamM > 0` of the negative eigenvalue `-lamM < 0`. -/
noncomputable def eigLamMinus (p q r h₁ h₂ : ℝ) : ℝ :=
  (Real.sqrt ((p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂)) - (p * h₁ + r * h₂)) / 2

private lemma eig_disc_gt_sq {p q r h₁ h₂ : ℝ} (hdetG : 0 < p * r - q ^ 2) (hsad : h₁ * h₂ < 0) :
    (p * h₁ + r * h₂) ^ 2 < (p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂) := by
  nlinarith

private lemma eigLamPlus_pos {p q r h₁ h₂ : ℝ} (hdetG : 0 < p * r - q ^ 2) (hsad : h₁ * h₂ < 0) :
    0 < eigLamPlus p q r h₁ h₂ := by
  unfold eigLamPlus
  have hdisc := eig_disc_gt_sq hdetG hsad
  have habs : |p * h₁ + r * h₂| <
      Real.sqrt ((p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  linarith [(abs_lt.mp habs).1]

private lemma eigLamMinus_pos {p q r h₁ h₂ : ℝ} (hdetG : 0 < p * r - q ^ 2) (hsad : h₁ * h₂ < 0) :
    0 < eigLamMinus p q r h₁ h₂ := by
  unfold eigLamMinus
  have hdisc := eig_disc_gt_sq hdetG hsad
  have habs : |p * h₁ + r * h₂| <
      Real.sqrt ((p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  linarith [(abs_lt.mp habs).2]

private lemma eig_case1_det_pos {p q r h₁ h₂ : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hdetG : 0 < p * r - q ^ 2) (hh₁ : 0 < h₁) (hh₂ : h₂ < 0) :
    0 < (eigLamPlus p q r h₁ h₂ - r * h₂) * (p * h₁ + eigLamMinus p q r h₁ h₂) -
      (-q * h₂) * (q * h₁) := by
  have hsad : h₁ * h₂ < 0 := mul_neg_of_pos_of_neg hh₁ hh₂
  have hlp := eigLamPlus_pos hdetG hsad
  have hlm := eigLamMinus_pos hdetG hsad
  have hdisc_nn : 0 ≤ (p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂) := by nlinarith
  have hprod : eigLamPlus p q r h₁ h₂ * eigLamMinus p q r h₁ h₂ = -(p * r - q ^ 2) * (h₁ * h₂) := by
    unfold eigLamPlus eigLamMinus
    have hsq := Real.sq_sqrt hdisc_nn
    nlinarith
  have heq : (eigLamPlus p q r h₁ h₂ - r * h₂) * (p * h₁ + eigLamMinus p q r h₁ h₂) -
      (-q * h₂) * (q * h₁) =
      p * h₁ * eigLamPlus p q r h₁ h₂ + (-r * h₂) * eigLamMinus p q r h₁ h₂ +
      eigLamPlus p q r h₁ h₂ * eigLamMinus p q r h₁ h₂ - (p * r - q ^ 2) * (h₁ * h₂) := by ring
  rw [heq, hprod]
  have t1 : 0 < p * h₁ * eigLamPlus p q r h₁ h₂ := by positivity
  have t2 : 0 < (-r * h₂) * eigLamMinus p q r h₁ h₂ := mul_pos (by nlinarith) hlm
  have t3 : 0 < -(p * r - q ^ 2) * (h₁ * h₂) := by nlinarith
  linarith

private lemma eig_case1_comm {p q r h₁ h₂ : ℝ} (hdetG : 0 < p * r - q ^ 2) (hsad : h₁ * h₂ < 0) :
    (lin2 (p * h₁) (q * h₂) (q * h₁) (r * h₂)).comp
      (lin2 (eigLamPlus p q r h₁ h₂ - r * h₂) (-q * h₂) (q * h₁) (p * h₁ + eigLamMinus p q r h₁ h₂)) =
    (lin2 (eigLamPlus p q r h₁ h₂ - r * h₂) (-q * h₂) (q * h₁) (p * h₁ + eigLamMinus p q r h₁ h₂)).comp
      (lin2 (eigLamPlus p q r h₁ h₂) 0 0 (-eigLamMinus p q r h₁ h₂)) := by
  have hdisc_nn : 0 ≤ (p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂) := by nlinarith
  have hsq := Real.sq_sqrt hdisc_nn
  have hlp_eq : eigLamPlus p q r h₁ h₂ ^ 2 - (p * h₁ + r * h₂) * eigLamPlus p q r h₁ h₂ +
      (p * r - q ^ 2) * (h₁ * h₂) = 0 := by unfold eigLamPlus; nlinarith
  have hlm_eq : eigLamMinus p q r h₁ h₂ ^ 2 + (p * h₁ + r * h₂) * eigLamMinus p q r h₁ h₂ +
      (p * r - q ^ 2) * (h₁ * h₂) = 0 := by unfold eigLamMinus; nlinarith
  rw [lin2_comp, lin2_comp]
  congr 1 <;> linarith

private lemma eig_case2_det_neg {p q r h₁ h₂ : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hdetG : 0 < p * r - q ^ 2) (hh₁ : h₁ < 0) (hh₂ : 0 < h₂) :
    (q * h₂) * (-q * h₁) -
      (r * h₂ + eigLamMinus p q r h₁ h₂) * (eigLamPlus p q r h₁ h₂ - p * h₁) < 0 := by
  have hsad : h₁ * h₂ < 0 := mul_neg_of_neg_of_pos hh₁ hh₂
  have hlp := eigLamPlus_pos hdetG hsad
  have hlm := eigLamMinus_pos hdetG hsad
  have hdisc_nn : 0 ≤ (p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂) := by nlinarith
  have hprod : eigLamPlus p q r h₁ h₂ * eigLamMinus p q r h₁ h₂ = -(p * r - q ^ 2) * (h₁ * h₂) := by
    unfold eigLamPlus eigLamMinus
    have hsq := Real.sq_sqrt hdisc_nn
    nlinarith
  have heq : (r * h₂ + eigLamMinus p q r h₁ h₂) * (eigLamPlus p q r h₁ h₂ - p * h₁) -
      (q * h₂) * (-q * h₁) =
      r * h₂ * eigLamPlus p q r h₁ h₂ + (-p * h₁) * eigLamMinus p q r h₁ h₂ +
      eigLamPlus p q r h₁ h₂ * eigLamMinus p q r h₁ h₂ - (p * r - q ^ 2) * (h₁ * h₂) := by ring
  have hpos : 0 < (r * h₂ + eigLamMinus p q r h₁ h₂) * (eigLamPlus p q r h₁ h₂ - p * h₁) -
      (q * h₂) * (-q * h₁) := by
    rw [heq, hprod]
    have t1 : 0 < r * h₂ * eigLamPlus p q r h₁ h₂ := by positivity
    have t2 : 0 < (-p * h₁) * eigLamMinus p q r h₁ h₂ := mul_pos (by nlinarith) hlm
    have t3 : 0 < -(p * r - q ^ 2) * (h₁ * h₂) := by nlinarith
    linarith
  linarith

private lemma eig_case2_comm {p q r h₁ h₂ : ℝ} (hdetG : 0 < p * r - q ^ 2) (hsad : h₁ * h₂ < 0) :
    (lin2 (p * h₁) (q * h₂) (q * h₁) (r * h₂)).comp
      (lin2 (q * h₂) (r * h₂ + eigLamMinus p q r h₁ h₂) (eigLamPlus p q r h₁ h₂ - p * h₁) (-q * h₁)) =
    (lin2 (q * h₂) (r * h₂ + eigLamMinus p q r h₁ h₂) (eigLamPlus p q r h₁ h₂ - p * h₁) (-q * h₁)).comp
      (lin2 (eigLamPlus p q r h₁ h₂) 0 0 (-eigLamMinus p q r h₁ h₂)) := by
  have hdisc_nn : 0 ≤ (p * h₁ + r * h₂) ^ 2 - 4 * (p * r - q ^ 2) * (h₁ * h₂) := by nlinarith
  have hsq := Real.sq_sqrt hdisc_nn
  have hlp_eq : eigLamPlus p q r h₁ h₂ ^ 2 - (p * h₁ + r * h₂) * eigLamPlus p q r h₁ h₂ +
      (p * r - q ^ 2) * (h₁ * h₂) = 0 := by unfold eigLamPlus; nlinarith
  have hlm_eq : eigLamMinus p q r h₁ h₂ ^ 2 + (p * h₁ + r * h₂) * eigLamMinus p q r h₁ h₂ +
      (p * r - q ^ 2) * (h₁ * h₂) = 0 := by unfold eigLamMinus; nlinarith
  rw [lin2_comp, lin2_comp]
  congr 1 <;> linarith

/-- Closed square box `[-δ, δ]²` in `E2`. -/
def boxDelta (δ : ℝ) : Set E2 := {z : E2 | |z 0| ≤ δ ∧ |z 1| ≤ δ}

private lemma convex_boxDelta (δ : ℝ) : Convex ℝ (boxDelta δ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · change |a * x 0 + b * y 0| ≤ δ
    calc |a * x 0 + b * y 0| ≤ |a * x 0| + |b * y 0| := abs_add_le _ _
      _ = a * |x 0| + b * |y 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
      _ = δ := by rw [← add_mul, hab, one_mul]
  · change |a * x 1 + b * y 1| ≤ δ
    calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
      _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = δ := by rw [← add_mul, hab, one_mul]

/-- Core quadratic cone derivative bound: if `z₁, z₂` solve `z' = W(z)` inside `boxDelta δ` where
`W(z) = diag(lamP, -lamM) z + R(z)` with `R` being `μ`-Lipschitz (`4 * μ ≤ min lamP lamM`), then
`Q(s) = (Δu(s))² - (Δv(s))²` satisfies `Q'(s) ≥ 4 * μ * ((Δu(s))² + (Δv(s))²)`. -/
private lemma cone_Q_deriv_ge {W : E2 → E2} {lamP lamM δ μ : ℝ}
    (_hμ : 0 < μ) (hlamP : 4 * μ ≤ lamP) (hlamM : 4 * μ ≤ lamM)
    (hLip : ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
      ‖(W z₁ - lin2 lamP 0 0 (-lamM) z₁) - (W z₂ - lin2 lamP 0 0 (-lamM) z₂)‖ ≤ μ * ‖z₁ - z₂‖)
    {z₁ z₂ : ℝ → E2} {s : ℝ}
    (hz₁ : HasDerivAt z₁ (W (z₁ s)) s) (hz₂ : HasDerivAt z₂ (W (z₂ s)) s)
    (hb₁ : z₁ s ∈ boxDelta δ) (hb₂ : z₂ s ∈ boxDelta δ) :
    ∃ d : ℝ,
      HasDerivAt (fun τ => (z₁ τ 0 - z₂ τ 0) ^ 2 - (z₁ τ 1 - z₂ τ 1) ^ 2) d s ∧
      4 * μ * ((z₁ s 0 - z₂ s 0) ^ 2 + (z₁ s 1 - z₂ s 1) ^ 2) ≤ d := by
  have hd0 : HasDerivAt (fun τ => z₁ τ 0 - z₂ τ 0) (W (z₁ s) 0 - W (z₂ s) 0) s := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hz₁)
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hz₂)
    simpa [Function.comp_def] using h1.fun_sub h2
  have hd1 : HasDerivAt (fun τ => z₁ τ 1 - z₂ τ 1) (W (z₁ s) 1 - W (z₂ s) 1) s := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hz₁)
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt s hz₂)
    simpa [Function.comp_def] using h1.fun_sub h2
  have hQ : HasDerivAt (fun τ => (z₁ τ 0 - z₂ τ 0) ^ 2 - (z₁ τ 1 - z₂ τ 1) ^ 2)
      (2 * (z₁ s 0 - z₂ s 0) * (W (z₁ s) 0 - W (z₂ s) 0) -
       2 * (z₁ s 1 - z₂ s 1) * (W (z₁ s) 1 - W (z₂ s) 1)) s := by
    have hsq0 : HasDerivAt (fun τ => (z₁ τ 0 - z₂ τ 0) ^ 2)
        (2 * (z₁ s 0 - z₂ s 0) ^ (2 - 1) * (W (z₁ s) 0 - W (z₂ s) 0)) s := hd0.pow 2
    have hsq1 : HasDerivAt (fun τ => (z₁ τ 1 - z₂ τ 1) ^ 2)
        (2 * (z₁ s 1 - z₂ s 1) ^ (2 - 1) * (W (z₁ s) 1 - W (z₂ s) 1)) s := hd1.pow 2
    simpa using hsq0.fun_sub hsq1
  refine ⟨_, hQ, ?_⟩
  let Δu := z₁ s 0 - z₂ s 0
  let Δv := z₁ s 1 - z₂ s 1
  let ΔR : E2 := (W (z₁ s) - lin2 lamP 0 0 (-lamM) (z₁ s)) - (W (z₂ s) - lin2 lamP 0 0 (-lamM) (z₂ s))
  have hW0 : W (z₁ s) 0 - W (z₂ s) 0 = lamP * Δu + ΔR 0 := by
    dsimp only [Δu, ΔR]
    simp only [PiLp.sub_apply, lin2_apply_0]
    ring
  have hW1 : W (z₁ s) 1 - W (z₂ s) 1 = -lamM * Δv + ΔR 1 := by
    dsimp only [Δv, ΔR]
    simp only [PiLp.sub_apply, lin2_apply_1]
    ring
  have hR_bd : ‖ΔR‖ ≤ μ * ‖z₁ s - z₂ s‖ := hLip (z₁ s) hb₁ (z₂ s) hb₂
  have hR0 : |ΔR 0| ≤ μ * ‖z₁ s - z₂ s‖ := (abs_coord_le_norm ΔR 0).trans hR_bd
  have hR1 : |ΔR 1| ≤ μ * ‖z₁ s - z₂ s‖ := (abs_coord_le_norm ΔR 1).trans hR_bd
  have hu_le : |Δu| ≤ ‖z₁ s - z₂ s‖ := abs_coord_le_norm (z₁ s - z₂ s) 0
  have hv_le : |Δv| ≤ ‖z₁ s - z₂ s‖ := abs_coord_le_norm (z₁ s - z₂ s) 1
  have hnorm_sq : ‖z₁ s - z₂ s‖ ^ 2 = Δu ^ 2 + Δv ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, Δu, Δv]
  have hprod0 : |Δu * ΔR 0| ≤ μ * (Δu ^ 2 + Δv ^ 2) := by
    rw [abs_mul, ← hnorm_sq]
    calc |Δu| * |ΔR 0| ≤ ‖z₁ s - z₂ s‖ * (μ * ‖z₁ s - z₂ s‖) :=
          mul_le_mul hu_le hR0 (abs_nonneg _) (norm_nonneg _)
      _ = μ * ‖z₁ s - z₂ s‖ ^ 2 := by ring
  have hprod1 : |Δv * ΔR 1| ≤ μ * (Δu ^ 2 + Δv ^ 2) := by
    rw [abs_mul, ← hnorm_sq]
    calc |Δv| * |ΔR 1| ≤ ‖z₁ s - z₂ s‖ * (μ * ‖z₁ s - z₂ s‖) :=
          mul_le_mul hv_le hR1 (abs_nonneg _) (norm_nonneg _)
      _ = μ * ‖z₁ s - z₂ s‖ ^ 2 := by ring
  have hb0 := (abs_le.mp hprod0).1
  have hb1' := (abs_le.mp hprod1).2
  change 4 * μ * (Δu ^ 2 + Δv ^ 2) ≤
    2 * Δu * (W (z₁ s) 0 - W (z₂ s) 0) - 2 * Δv * (W (z₁ s) 1 - W (z₂ s) 1)
  rw [hW0, hW1]
  nlinarith [sq_nonneg Δu, sq_nonneg Δv]

/-- Backward-time cone Lyapunov inequality: any two solutions staying in `boxDelta δ` for all
`s ≤ 0` satisfy `|z₁ 0 1 - z₂ 0 1| ≤ |z₁ 0 0 - z₂ 0 0|`. -/
private lemma cone_lyapunov_stable {W : E2 → E2} {lamP lamM δ μ : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hlamP : 4 * μ ≤ lamP) (hlamM : 4 * μ ≤ lamM)
    (hLip : ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
      ‖(W z₁ - lin2 lamP 0 0 (-lamM) z₁) - (W z₂ - lin2 lamP 0 0 (-lamM) z₂)‖ ≤ μ * ‖z₁ - z₂‖)
    {z₁ z₂ : ℝ → E2}
    (hz₁ : ∀ s ≤ 0, HasDerivAt z₁ (W (z₁ s)) s)
    (hz₂ : ∀ s ≤ 0, HasDerivAt z₂ (W (z₂ s)) s)
    (hb₁ : ∀ s ≤ 0, z₁ s ∈ boxDelta δ)
    (hb₂ : ∀ s ≤ 0, z₂ s ∈ boxDelta δ) :
    |z₁ 0 1 - z₂ 0 1| ≤ |z₁ 0 0 - z₂ 0 0| := by
  let Q : ℝ → ℝ := fun τ => (z₁ τ 0 - z₂ τ 0) ^ 2 - (z₁ τ 1 - z₂ τ 1) ^ 2
  have hQd : ∀ s ≤ 0, ∃ d : ℝ, HasDerivAt Q d s ∧
      4 * μ * ((z₁ s 0 - z₂ s 0) ^ 2 + (z₁ s 1 - z₂ s 1) ^ 2) ≤ d := fun s hs =>
    cone_Q_deriv_ge hμ hlamP hlamM hLip (hz₁ s hs) (hz₂ s hs) (hb₁ s hs) (hb₂ s hs)
  have hQc : ContinuousOn Q (Set.Iic 0) := fun s hs => by
    obtain ⟨d, hd, _⟩ := hQd s hs; exact hd.continuousAt.continuousWithinAt
  have hQ_mono : MonotoneOn Q (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0) hQc ?_ ?_
    · intro s hs
      obtain ⟨d, hd, _⟩ := hQd s (interior_subset (s := Set.Iic (0 : ℝ)) hs)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d, hd, hge⟩ := hQd s (interior_subset (s := Set.Iic (0 : ℝ)) hs)
      rw [hd.deriv]
      exact (mul_nonneg (by positivity) (by positivity)).trans hge
  by_contra hlt
  push Not at hlt
  have hsq_lt : (z₁ 0 0 - z₂ 0 0) ^ 2 < (z₁ 0 1 - z₂ 0 1) ^ 2 := by
    rw [← sq_abs (z₁ 0 0 - z₂ 0 0), ← sq_abs (z₁ 0 1 - z₂ 0 1)]
    exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
  let q₀ := -Q 0
  have hq₀ : 0 < q₀ := by dsimp only [q₀, Q]; linarith
  have hslope_mono : MonotoneOn (fun s => Q s - 4 * μ * q₀ * s) (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (hQc.sub (continuous_const.mul continuous_id).continuousOn) ?_ ?_
    · intro s hs
      obtain ⟨d, hd, _⟩ := hQd s (interior_subset (s := Set.Iic (0 : ℝ)) hs)
      exact (hd.fun_sub ((hasDerivAt_id s).const_mul (4 * μ * q₀))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : s ≤ 0 := interior_subset (s := Set.Iic (0 : ℝ)) hs
      obtain ⟨d, hd, hge⟩ := hQd s hs0
      have hsub : HasDerivAt (fun τ => Q τ - 4 * μ * q₀ * τ) (d - 4 * μ * q₀ * 1) s :=
        hd.fun_sub ((hasDerivAt_id' s).const_mul (4 * μ * q₀))
      rw [hsub.deriv]
      have hQle : Q s ≤ Q 0 := hQ_mono (Set.mem_Iic.mpr hs0) (Set.mem_Iic.mpr le_rfl) hs0
      have hsum : q₀ ≤ (z₁ s 0 - z₂ s 0) ^ 2 + (z₁ s 1 - z₂ s 1) ^ 2 := by
        dsimp only [q₀, Q] at hQle ⊢; nlinarith [sq_nonneg (z₁ s 0 - z₂ s 0)]
      have h4 : 4 * μ * q₀ ≤ 4 * μ * ((z₁ s 0 - z₂ s 0) ^ 2 + (z₁ s 1 - z₂ s 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      linarith
  let T := δ ^ 2 / (μ * q₀) + 1
  have hT : 0 < T := by positivity
  have hle := hslope_mono (Set.mem_Iic.mpr (show -T ≤ 0 by linarith)) (Set.mem_Iic.mpr le_rfl) (show -T ≤ 0 by linarith)
  dsimp only at hle
  have hv_bd : |z₁ (-T) 1 - z₂ (-T) 1| ≤ 2 * δ := by
    calc |z₁ (-T) 1 - z₂ (-T) 1| ≤ |z₁ (-T) 1| + |z₂ (-T) 1| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hb₁ (-T) (by linarith)).2 (hb₂ (-T) (by linarith)).2
      _ = 2 * δ := by ring
  have hv_sq : (z₁ (-T) 1 - z₂ (-T) 1) ^ 2 ≤ 4 * δ ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z₁ (-T) 1 - z₂ (-T) 1)]
  have hQ_neg : -Q (-T) ≤ 4 * δ ^ 2 := by
    dsimp only [Q]; linarith [sq_nonneg (z₁ (-T) 0 - z₂ (-T) 0)]
  have h4T : 4 * μ * q₀ * T = 4 * δ ^ 2 + 4 * μ * q₀ := by
    dsimp only [T]
    have hne : μ * q₀ ≠ 0 := by positivity
    rw [mul_add, mul_one, show 4 * μ * q₀ * (δ ^ 2 / (μ * q₀)) = 4 * ((μ * q₀) * δ ^ 2 / (μ * q₀)) by ring,
      mul_div_cancel_left₀ _ hne]
  have hQ0 : Q 0 = -q₀ := by dsimp only [q₀]; ring
  have hpos_m : 0 < 4 * μ * q₀ := by positivity
  linarith

/-- Forward-time cone Lyapunov inequality: any two solutions staying in `boxDelta δ` for all
`s ≥ 0` satisfy `|z₁ 0 0 - z₂ 0 0| ≤ |z₁ 0 1 - z₂ 0 1|`. -/
private lemma cone_lyapunov_unstable {W : E2 → E2} {lamP lamM δ μ : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hlamP : 4 * μ ≤ lamP) (hlamM : 4 * μ ≤ lamM)
    (hLip : ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
      ‖(W z₁ - lin2 lamP 0 0 (-lamM) z₁) - (W z₂ - lin2 lamP 0 0 (-lamM) z₂)‖ ≤ μ * ‖z₁ - z₂‖)
    {z₁ z₂ : ℝ → E2}
    (hz₁ : ∀ s ≥ 0, HasDerivAt z₁ (W (z₁ s)) s)
    (hz₂ : ∀ s ≥ 0, HasDerivAt z₂ (W (z₂ s)) s)
    (hb₁ : ∀ s ≥ 0, z₁ s ∈ boxDelta δ)
    (hb₂ : ∀ s ≥ 0, z₂ s ∈ boxDelta δ) :
    |z₁ 0 0 - z₂ 0 0| ≤ |z₁ 0 1 - z₂ 0 1| := by
  let Q : ℝ → ℝ := fun τ => (z₁ τ 0 - z₂ τ 0) ^ 2 - (z₁ τ 1 - z₂ τ 1) ^ 2
  have hQd : ∀ s ≥ 0, ∃ d : ℝ, HasDerivAt Q d s ∧
      4 * μ * ((z₁ s 0 - z₂ s 0) ^ 2 + (z₁ s 1 - z₂ s 1) ^ 2) ≤ d := fun s hs =>
    cone_Q_deriv_ge hμ hlamP hlamM hLip (hz₁ s hs) (hz₂ s hs) (hb₁ s hs) (hb₂ s hs)
  have hQc : ContinuousOn Q (Set.Ici 0) := fun s hs => by
    obtain ⟨d, hd, _⟩ := hQd s hs; exact hd.continuousAt.continuousWithinAt
  have hQ_mono : MonotoneOn Q (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hQc ?_ ?_
    · intro s hs
      obtain ⟨d, hd, _⟩ := hQd s (interior_subset hs)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨d, hd, hge⟩ := hQd s (interior_subset hs)
      rw [hd.deriv]
      exact (mul_nonneg (by positivity) (by positivity)).trans hge
  by_contra hlt
  push Not at hlt
  have hsq_lt : (z₁ 0 1 - z₂ 0 1) ^ 2 < (z₁ 0 0 - z₂ 0 0) ^ 2 := by
    rw [← sq_abs (z₁ 0 1 - z₂ 0 1), ← sq_abs (z₁ 0 0 - z₂ 0 0)]
    exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
  let q₀ := Q 0
  have hq₀ : 0 < q₀ := by dsimp only [q₀, Q]; linarith
  have hslope_mono : MonotoneOn (fun s => Q s - 4 * μ * q₀ * s) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (hQc.sub (continuous_const.mul continuous_id).continuousOn) ?_ ?_
    · intro s hs
      obtain ⟨d, hd, _⟩ := hQd s (interior_subset (s := Set.Ici (0 : ℝ)) hs)
      exact (hd.fun_sub ((hasDerivAt_id s).const_mul (4 * μ * q₀))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 ≤ s := interior_subset (s := Set.Ici (0 : ℝ)) hs
      obtain ⟨d, hd, hge⟩ := hQd s hs0
      have hsub : HasDerivAt (fun τ => Q τ - 4 * μ * q₀ * τ) (d - 4 * μ * q₀ * 1) s :=
        hd.fun_sub ((hasDerivAt_id' s).const_mul (4 * μ * q₀))
      rw [hsub.deriv]
      have hQge : Q 0 ≤ Q s := hQ_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs0) hs0
      have hsum : q₀ ≤ (z₁ s 0 - z₂ s 0) ^ 2 + (z₁ s 1 - z₂ s 1) ^ 2 := by
        dsimp only [q₀, Q] at hQge ⊢; nlinarith [sq_nonneg (z₁ s 1 - z₂ s 1)]
      have h4 : 4 * μ * q₀ ≤ 4 * μ * ((z₁ s 0 - z₂ s 0) ^ 2 + (z₁ s 1 - z₂ s 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      linarith
  let T := δ ^ 2 / (μ * q₀) + 1
  have hT : 0 < T := by positivity
  have hle := hslope_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT.le) hT.le
  dsimp only at hle
  have hu_bd : |z₁ T 0 - z₂ T 0| ≤ 2 * δ := by
    calc |z₁ T 0 - z₂ T 0| ≤ |z₁ T 0| + |z₂ T 0| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hb₁ T hT.le).1 (hb₂ T hT.le).1
      _ = 2 * δ := by ring
  have hu_sq : (z₁ T 0 - z₂ T 0) ^ 2 ≤ 4 * δ ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z₁ T 0 - z₂ T 0)]
  have hQ_pos : Q T ≤ 4 * δ ^ 2 := by
    dsimp only [Q]; linarith [sq_nonneg (z₁ T 1 - z₂ T 1)]
  have h4T : 4 * μ * q₀ * T = 4 * δ ^ 2 + 4 * μ * q₀ := by
    dsimp only [T]
    have hne : μ * q₀ ≠ 0 := by positivity
    rw [mul_add, mul_one, show 4 * μ * q₀ * (δ ^ 2 / (μ * q₀)) = 4 * ((μ * q₀) * δ ^ 2 / (μ * q₀)) by ring,
      mul_div_cancel_left₀ _ hne]
  have hpos_m : 0 < 4 * μ * q₀ := by positivity
  linarith

/-- Any solution staying in `boxDelta δ` for all `s ≤ 0` converges exponentially to `0` as `s → -∞`. -/
private lemma cone_tendsto_zero_stable {W : E2 → E2} {lamP lamM δ μ : ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hlamP : 4 * μ ≤ lamP) (hlamM : 4 * μ ≤ lamM)
    (hW0 : W 0 = 0)
    (hLip : ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
      ‖(W z₁ - lin2 lamP 0 0 (-lamM) z₁) - (W z₂ - lin2 lamP 0 0 (-lamM) z₂)‖ ≤ μ * ‖z₁ - z₂‖)
    {z : ℝ → E2}
    (hz : ∀ s ≤ 0, HasDerivAt z (W (z s)) s)
    (hb : ∀ s ≤ 0, z s ∈ boxDelta δ) :
    Filter.Tendsto z Filter.atBot (nhds 0) := by
  have hcone : ∀ s ≤ 0, |z s 1| ≤ |z s 0| := by
    intro s hs
    have h := cone_lyapunov_stable hδ hμ hlamP hlamM hLip
      (z₁ := fun τ => z (τ + s)) (z₂ := fun _ => 0)
      (fun τ hτ => by
        have h1 := (hz (τ + s) (by linarith)).scomp τ ((hasDerivAt_id τ).add_const s)
        simpa [Function.comp_def] using h1)
      (fun τ _ => by simpa [hW0] using hasDerivAt_const τ (0 : E2))
      (fun τ hτ => hb (τ + s) (by linarith))
      (fun _ _ => ⟨by simp [hδ.le], by simp [hδ.le]⟩)
    simpa using h
  let ψ : ℝ → ℝ := fun s => (z s 0) ^ 2 * Real.exp (-4 * μ * s)
  have hψ_d : ∀ s ≤ 0, ∃ d : ℝ, HasDerivAt ψ d s ∧ 0 ≤ d := by
    intro s hs
    have hd0 : HasDerivAt (fun τ => z τ 0) (W (z s) 0) s := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt s (hz s hs)
    have hsq : HasDerivAt (fun τ => (z τ 0) ^ 2) (2 * z s 0 * W (z s) 0) s := by
      have h := hd0.fun_mul hd0
      have hfn : (fun τ => z τ 0 * z τ 0) = fun τ => (z τ 0) ^ 2 := by funext τ; ring
      have hval : W (z s) 0 * z s 0 + z s 0 * W (z s) 0 = 2 * z s 0 * W (z s) 0 := by ring
      rw [hfn, hval] at h
      exact h
    have he : HasDerivAt (fun τ => Real.exp (-4 * μ * τ)) (-4 * μ * Real.exp (-4 * μ * s)) s := by
      have h1 := (Real.hasDerivAt_exp (-4 * μ * s)).comp s ((hasDerivAt_id s).const_mul (-4 * μ))
      simpa [Function.comp_def, mul_comm] using h1
    refine ⟨_, hsq.fun_mul he, ?_⟩
    have hR0 : |W (z s) 0 - lamP * z s 0| ≤ μ * ‖z s‖ := by
      have hL := hLip (z s) (hb s hs) 0 ⟨by simp [hδ.le], by simp [hδ.le]⟩
      have h0 : W 0 - lin2 lamP 0 0 (-lamM) 0 = 0 := by simp [hW0]
      rw [h0, sub_zero, sub_zero] at hL
      have hc := abs_coord_le_norm (W (z s) - lin2 lamP 0 0 (-lamM) (z s)) 0
      simpa [lin2_apply_0] using hc.trans hL
    have hnorm_le : ‖z s‖ ^ 2 ≤ 2 * (z s 0) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h1 := hcone s hs
      have hsq1 : (z s 1) ^ 2 ≤ (z s 0) ^ 2 := by
        rw [← sq_abs (z s 1), ← sq_abs (z s 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      linarith
    have hprod : |z s 0 * (W (z s) 0 - lamP * z s 0)| ≤ 2 * μ * (z s 0) ^ 2 := by
      rw [abs_mul]
      calc |z s 0| * |W (z s) 0 - lamP * z s 0|
          ≤ ‖z s‖ * (μ * ‖z s‖) :=
            mul_le_mul (abs_coord_le_norm (z s) 0) hR0 (abs_nonneg _) (norm_nonneg _)
        _ = μ * ‖z s‖ ^ 2 := by ring
        _ ≤ μ * (2 * (z s 0) ^ 2) := mul_le_mul_of_nonneg_left hnorm_le hμ.le
        _ = 2 * μ * (z s 0) ^ 2 := by ring
    have hfac : 0 ≤ 2 * z s 0 * W (z s) 0 - 4 * μ * (z s 0) ^ 2 := by
      have hlo := (abs_le.mp hprod).1
      nlinarith [sq_nonneg (z s 0)]
    have hrew : 2 * z s 0 * W (z s) 0 * Real.exp (-4 * μ * s) +
        (z s 0) ^ 2 * (-4 * μ * Real.exp (-4 * μ * s)) =
        (2 * z s 0 * W (z s) 0 - 4 * μ * (z s 0) ^ 2) * Real.exp (-4 * μ * s) := by ring
    rw [hrew]
    exact mul_nonneg hfac (Real.exp_pos _).le
  have hψ_mono : MonotoneOn ψ (Set.Iic 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 0)
      (fun s hs => by obtain ⟨d, hd, _⟩ := hψ_d s hs; exact hd.continuousAt.continuousWithinAt)
      (fun s hs => by obtain ⟨d, hd, _⟩ := hψ_d s (interior_subset (s := Set.Iic (0 : ℝ)) hs); exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs => by obtain ⟨d, hd, hnn⟩ := hψ_d s (interior_subset (s := Set.Iic (0 : ℝ)) hs); rw [hd.deriv]; exact hnn)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp_lim : Filter.Tendsto (fun s : ℝ => Real.sqrt (2 * (z 0 0) ^ 2 * Real.exp (4 * μ * s)))
      Filter.atBot (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => 4 * μ * s) Filter.atBot Filter.atBot :=
      Filter.Tendsto.const_mul_atBot (by positivity : (0 : ℝ) < 4 * μ) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun s : ℝ => Real.exp (4 * μ * s)) Filter.atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h3 : Filter.Tendsto (fun s : ℝ => 2 * (z 0 0) ^ 2 * Real.exp (4 * μ * s)) Filter.atBot (nhds 0) := by
      simpa using h2.const_mul (2 * (z 0 0) ^ 2)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h3
  obtain ⟨N, hN⟩ := Filter.eventually_atBot.mp (Metric.tendsto_nhds.mp hexp_lim ε hε)
  refine Filter.eventually_atBot.mpr ⟨min N 0, fun s hs => ?_⟩
  have hs0 : s ≤ 0 := hs.trans (min_le_right _ _)
  have hsN : s ≤ N := hs.trans (min_le_left _ _)
  have hle := hψ_mono (Set.mem_Iic.mpr hs0) (Set.mem_Iic.mpr le_rfl) hs0
  dsimp only [ψ] at hle
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  have hu2 : (z s 0) ^ 2 ≤ (z 0 0) ^ 2 * Real.exp (4 * μ * s) := by
    have hm := mul_le_mul_of_nonneg_right hle (Real.exp_pos (4 * μ * s)).le
    have hc : Real.exp (-4 * μ * s) * Real.exp (4 * μ * s) = 1 := by
      rw [← Real.exp_add]; simp
    have hr : (z s 0) ^ 2 * Real.exp (-4 * μ * s) * Real.exp (4 * μ * s) = (z s 0) ^ 2 := by
      rw [mul_assoc, hc, mul_one]
    linarith
  have hnorm2 : ‖z s‖ ^ 2 ≤ 2 * (z 0 0) ^ 2 * Real.exp (4 * μ * s) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h1 := hcone s hs0
    have hsq1 : (z s 1) ^ 2 ≤ (z s 0) ^ 2 := by
      rw [← sq_abs (z s 1), ← sq_abs (z s 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hnorm_le : ‖z s‖ ≤ Real.sqrt (2 * (z 0 0) ^ 2 * Real.exp (4 * μ * s)) := by
    rw [← Real.sqrt_sq (norm_nonneg (z s))]
    exact Real.sqrt_le_sqrt hnorm2
  have hlt := hN s hsN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
  rw [dist_zero_right]
  exact lt_of_le_of_lt hnorm_le hlt

/-- Elementary 1D derivative collinearity lemma: if `gLift(r) = β(σ(r))` near `0` with `σ(r) → 0`
and `ℓ(β'(0)) ≠ 0`, then `gLift'(0) = (ℓ(gLift'(0)) / ℓ(β'(0))) • β'(0)`. -/
private lemma deriv_ratio_collinear {gLift β : ℝ → E2} {v₀ V₀ : E2} {ℓ : E2 →L[ℝ] ℝ}
    {σ : ℝ → ℝ}
    (hgLift : HasDerivAt gLift v₀ 0) (hβ : HasDerivAt β V₀ 0) (h0 : gLift 0 = β 0)
    (hℓV : ℓ V₀ ≠ 0)
    (hσ_eq : ∀ᶠ r in nhds (0 : ℝ), gLift r = β (σ r))
    (hσ_lim : Filter.Tendsto σ (nhds (0 : ℝ)) (nhds (0 : ℝ))) :
    v₀ = (ℓ v₀ / ℓ V₀) • V₀ := by
  let κ := ℓ v₀ / ℓ V₀
  have hℓγ : HasDerivAt (fun r => ℓ (gLift r)) (ℓ v₀) 0 := by
    simpa [Function.comp_def] using ℓ.hasFDerivAt.comp_hasDerivAt 0 hgLift
  have hℓβ : HasDerivAt (fun τ => ℓ (β τ)) (ℓ V₀) 0 := by
    simpa [Function.comp_def] using ℓ.hasFDerivAt.comp_hasDerivAt 0 hβ
  have hℓγ_sl : Filter.Tendsto (fun r : ℝ => (ℓ (gLift r) - ℓ (gLift 0)) / r)
      (nhdsWithin 0 {0}ᶜ) (nhds (ℓ v₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp hℓγ).congr fun r => by simp [slope_def_field]
  -- Step 1: `σ r / r → κ` as `r → 0, r ≠ 0`
  have hσ_div : Filter.Tendsto (fun r : ℝ => σ r / r) (nhdsWithin 0 {0}ᶜ) (nhds κ) := by
    have hβ_o := (hasDerivAt_iff_isLittleO.mp hℓβ).bound (show (0 : ℝ) < |ℓ V₀| / 2 by positivity)
    have hσ_bd : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ,
        |σ r / r| ≤ (2 / |ℓ V₀|) * (|ℓ v₀| + 1) := by
      have h1 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ, gLift r = β (σ r) :=
        hσ_eq.filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ,
          ‖ℓ (β (σ r)) - ℓ (β 0) - σ r * ℓ V₀‖ ≤ (|ℓ V₀| / 2) * ‖σ r‖ := by
        have hcomp := (hσ_lim.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).eventually hβ_o
        filter_upwards [hcomp] with r hr
        simpa [sub_zero, smul_eq_mul] using hr
      have h3 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ,
          |(ℓ (gLift r) - ℓ (gLift 0)) / r| ≤ |ℓ v₀| + 1 := by
        have hlt := Metric.tendsto_nhds.mp hℓγ_sl 1 zero_lt_one
        filter_upwards [hlt] with r hr
        rw [Real.dist_eq] at hr
        have := abs_sub_abs_le_abs_sub ((ℓ (gLift r) - ℓ (gLift 0)) / r) (ℓ v₀)
        linarith
      filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with r hr1 hr2 hr3 hrne
      have hrne0 : r ≠ 0 := hrne
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hr2
      have htri : |ℓ V₀| * |σ r| - |ℓ (gLift r) - ℓ (gLift 0)| ≤ (|ℓ V₀| / 2) * |σ r| := by
        rw [hr1, h0]
        have hsub : |σ r * ℓ V₀| - |ℓ (β (σ r)) - ℓ (β 0)| ≤
            |ℓ (β (σ r)) - ℓ (β 0) - σ r * ℓ V₀| := by
          have h1 := abs_sub_abs_le_abs_sub (σ r * ℓ V₀) (ℓ (β (σ r)) - ℓ (β 0))
          rw [abs_sub_comm (σ r * ℓ V₀)] at h1
          exact h1
        rw [abs_mul, mul_comm |σ r| |ℓ V₀|] at hsub
        linarith
      have hσ_le : (|ℓ V₀| / 2) * |σ r| ≤ |ℓ (gLift r) - ℓ (gLift 0)| := by linarith
      have hrpos : 0 < |r| := abs_pos.mpr hrne0
      rw [abs_div]
      have hdiv := div_le_div_of_nonneg_right hσ_le hrpos.le
      rw [← abs_div] at hdiv
      have hposV : 0 < |ℓ V₀| := abs_pos.mpr hℓV
      have hdiv2 : |σ r| / |r| ≤ (2 / |ℓ V₀|) * |(ℓ (gLift r) - ℓ (gLift 0)) / r| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hposV]
        have heq : (|ℓ V₀| / 2) * |σ r| / |r| = |ℓ V₀| * (|σ r| / |r|) / 2 := by ring
        rw [heq] at hdiv
        linarith
      exact hdiv2.trans (mul_le_mul_of_nonneg_left hr3 (by positivity))
    -- Now show `(σ r / r) * ℓ V₀ → ℓ v₀`
    have hmul_lim : Filter.Tendsto (fun r : ℝ => (σ r / r) * ℓ V₀)
        (nhdsWithin 0 {0}ᶜ) (nhds (ℓ v₀)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let M := (2 / |ℓ V₀|) * (|ℓ v₀| + 1) + 1
      have hM : 0 < M := by positivity
      have hη : 0 < ε / (2 * M) := by positivity
      have hβ_o' := (hasDerivAt_iff_isLittleO.mp hℓβ).bound hη
      have h1 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ, gLift r = β (σ r) :=
        hσ_eq.filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ,
          |ℓ (β (σ r)) - ℓ (β 0) - σ r * ℓ V₀| ≤ (ε / (2 * M)) * |σ r| := by
        have hcomp := (hσ_lim.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).eventually hβ_o'
        filter_upwards [hcomp] with r hr
        simpa [sub_zero, smul_eq_mul, Real.norm_eq_abs] using hr
      have h3 := Metric.tendsto_nhds.mp hℓγ_sl (ε / 2) (by linarith)
      filter_upwards [h1, h2, h3, hσ_bd, self_mem_nhdsWithin] with r hr1 hr2 hr3 hr4 hrne
      have hrne0 : r ≠ 0 := hrne
      rw [Real.dist_eq] at hr3 ⊢
      have hdiff : |(ℓ (gLift r) - ℓ (gLift 0)) / r - (σ r / r) * ℓ V₀| ≤ ε / 2 := by
        have heq : (ℓ (gLift r) - ℓ (gLift 0)) / r - (σ r / r) * ℓ V₀ =
            (ℓ (β (σ r)) - ℓ (β 0) - σ r * ℓ V₀) / r := by rw [hr1, h0]; ring
        rw [heq, abs_div]
        have hrpos : 0 < |r| := abs_pos.mpr hrne0
        have hdiv := div_le_div_of_nonneg_right hr2 hrpos.le
        have hr4' : |σ r| / |r| ≤ M := by rw [← abs_div]; linarith
        calc |ℓ (β (σ r)) - ℓ (β 0) - σ r * ℓ V₀| / |r|
            ≤ (ε / (2 * M)) * |σ r| / |r| := hdiv
          _ = (ε / (2 * M)) * (|σ r| / |r|) := by ring
          _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_left hr4' hη.le
          _ = ε / 2 := by field_simp [hM.ne']
      have htri : |(σ r / r) * ℓ V₀ - ℓ v₀| ≤
          |(ℓ (gLift r) - ℓ (gLift 0)) / r - (σ r / r) * ℓ V₀| + |(ℓ (gLift r) - ℓ (gLift 0)) / r - ℓ v₀| := by
        have : (σ r / r) * ℓ V₀ - ℓ v₀ =
            -((ℓ (gLift r) - ℓ (gLift 0)) / r - (σ r / r) * ℓ V₀) + ((ℓ (gLift r) - ℓ (gLift 0)) / r - ℓ v₀) := by ring
        rw [this]
        exact (abs_add_le _ _).trans (by rw [abs_neg])
      linarith
    have hdiv := hmul_lim.div_const (ℓ V₀)
    refine hdiv.congr fun r => ?_
    simp [mul_div_cancel_right₀ _ hℓV]
  -- Step 2: `r⁻¹ • (gLift r - gLift 0) → κ • V₀`
  have hγ_sl1 : Filter.Tendsto (fun r : ℝ => r⁻¹ • (gLift r - gLift 0))
      (nhdsWithin 0 {0}ᶜ) (nhds v₀) :=
    (hasDerivAt_iff_tendsto_slope.mp hgLift).congr fun r => by simp [slope_def_module]
  have hγ_sl2 : Filter.Tendsto (fun r : ℝ => r⁻¹ • (gLift r - gLift 0))
      (nhdsWithin 0 {0}ᶜ) (nhds (κ • V₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M := |κ| + 1
    have hM : 0 < M := by positivity
    have hη : 0 < ε / (2 * M) := by positivity
    have hβ_o := (hasDerivAt_iff_isLittleO.mp hβ).bound hη
    have h1 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ, gLift r = β (σ r) :=
      hσ_eq.filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ,
        ‖β (σ r) - β 0 - σ r • V₀‖ ≤ (ε / (2 * M)) * |σ r| := by
      have hcomp := (hσ_lim.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).eventually hβ_o
      filter_upwards [hcomp] with r hr
      simpa [sub_zero, Real.norm_eq_abs] using hr
    have h3 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ,
        dist ((σ r / r) • V₀) (κ • V₀) < ε / 2 :=
      Metric.tendsto_nhds.mp (hσ_div.smul_const V₀) (ε / 2) (by linarith)
    have h4 : ∀ᶠ r in nhdsWithin (0 : ℝ) {0}ᶜ, |σ r / r| ≤ M := by
      filter_upwards [Metric.tendsto_nhds.mp hσ_div 1 zero_lt_one] with r hr
      rw [Real.dist_eq] at hr
      have := abs_sub_abs_le_abs_sub (σ r / r) κ
      linarith
    filter_upwards [h1, h2, h3, h4, self_mem_nhdsWithin] with r hr1 hr2 hr3 hr4 hrne
    have hrne0 : r ≠ 0 := hrne
    rw [dist_eq_norm] at hr3 ⊢
    have hdecomp : r⁻¹ • (gLift r - gLift 0) - κ • V₀ =
        r⁻¹ • (β (σ r) - β 0 - σ r • V₀) + ((σ r / r) • V₀ - κ • V₀) := by
      rw [hr1, h0]
      simp only [smul_sub, smul_smul, div_eq_inv_mul]
      abel
    rw [hdecomp]
    have hrem : ‖r⁻¹ • (β (σ r) - β 0 - σ r • V₀)‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv]
      calc |r|⁻¹ * ‖β (σ r) - β 0 - σ r • V₀‖
          ≤ |r|⁻¹ * ((ε / (2 * M)) * |σ r|) :=
            mul_le_mul_of_nonneg_left hr2 (inv_nonneg.mpr (abs_nonneg _))
        _ = (ε / (2 * M)) * |σ r / r| := by rw [abs_div, div_eq_inv_mul]; ring
        _ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_left hr4 hη.le
        _ = ε / 2 := by field_simp [hM.ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact tendsto_nhds_unique hγ_sl1 hγ_sl2

namespace MetricData

variable (D : MetricData)

private lemma contDiff_g_entry_at_t {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (u w : E2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : E2 => D.g t (pi2 v) u w) := by
  rw [← contDiffOn_univ]
  exact (D.contDiffOn_g_entry u w).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht, trivial⟩)

private lemma contDiff_invG_at_t {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (D.invG00 t) ∧
    ContDiff ℝ (⊤ : ℕ∞) (D.invG01 t) ∧
    ContDiff ℝ (⊤ : ℕ∞) (D.invG11 t) := by
  have h00 := D.contDiff_g_entry_at_t ht e0 e0
  have h01 := D.contDiff_g_entry_at_t ht e0 e1
  have h11 := D.contDiff_g_entry_at_t ht e1 e1
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (D.detG t) := (h00.mul h11).sub (h01.pow 2)
  have hne : ∀ v : E2, D.detG t v ≠ 0 := fun v => (D.detG_pos ht v).ne'
  exact ⟨h11.div hdet hne, h01.neg.div hdet hne, h00.div hdet hne⟩

private lemma hasFDerivAt_V_at_t {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (v : E2) :
    HasFDerivAt (D.V t)
      ((fderivWithin ℝ (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) (t, v)).comp
        (ContinuousLinearMap.inr ℝ ℝ E2)) v := by
  have hV_cd1 : ContDiffOn ℝ 1 (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    D.contDiffOn_V.of_le (WithTop.coe_le_coe.mpr le_top)
  have hfd := (hV_cd1.differentiableOn one_ne_zero (t, v) ⟨ht, trivial⟩).hasFDerivWithinAt
  have hinr : HasFDerivWithinAt (fun x : E2 => (t, x)) (ContinuousLinearMap.inr ℝ ℝ E2) Set.univ v :=
    ((hasFDerivAt_const t v).prodMk (hasFDerivAt_id v)).hasFDerivWithinAt
  exact (hfd.comp v hinr (fun _ _ => ⟨ht, trivial⟩)).hasFDerivAt Filter.univ_mem

private lemma continuousOn_fderiv_V :
    ContinuousOn (fun q : ℝ × E2 => fderiv ℝ (D.V q.1) q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hV_cd1 : ContDiffOn ℝ 1 (fun q : ℝ × E2 => D.V q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    D.contDiffOn_V.of_le (WithTop.coe_le_coe.mpr le_top)
  have hU_ud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E2)) :=
    (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hDf_c := hV_cd1.continuousOn_fderivWithin hU_ud le_rfl
  have hcomp_c : Continuous (fun L : (ℝ × E2) →L[ℝ] E2 => L.comp (ContinuousLinearMap.inr ℝ ℝ E2)) :=
    (ContinuousLinearMap.compL ℝ E2 (ℝ × E2) E2).flip (ContinuousLinearMap.inr ℝ ℝ E2) |>.continuous
  refine (hcomp_c.comp_continuousOn hDf_c).congr fun q hq => ?_
  exact (D.hasFDerivAt_V_at_t hq.1 q.2).fderiv

/-- Exact Jacobian of `D.V t` at any critical point `c₀` of `fE2 t`. -/
private lemma hasFDerivAt_V_at_crit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0) :
    HasFDerivAt (D.V t)
      (lin2 (D.invG00 t c₀ * fxxRaw t (c₀ 0) (c₀ 1)) (D.invG01 t c₀ * fyyRaw t (c₀ 0) (c₀ 1))
            (D.invG01 t c₀ * fxxRaw t (c₀ 0) (c₀ 1)) (D.invG11 t c₀ * fyyRaw t (c₀ 0) (c₀ 1))) c₀ := by
  have hcrit := (crit_fE2_iff ht c₀).mp hc₀
  have hfxy : fxyRaw t (c₀ 0) (c₀ 1) = 0 := by unfold fxyRaw; rw [hcrit.1]; ring
  obtain ⟨hi00, hi01, hi11⟩ := D.contDiff_invG_at_t ht
  have hmul0 : ∀ (a b : E2 → ℝ) (L : E2 →L[ℝ] ℝ),
      DifferentiableAt ℝ a c₀ → HasFDerivAt b L c₀ → b c₀ = 0 →
      HasFDerivAt (fun x => a x * b x) (a c₀ • L) c₀ := by
    intro a b L ha hb hb0
    have h := ha.hasFDerivAt.fun_mul hb
    simpa [hb0] using h
  have hfx := hasFDerivAt_fxRaw_fE2 t c₀
  have hfy := hasFDerivAt_fyRaw_fE2 t c₀
  have hd00 := hmul0 (D.invG00 t) (fun x => fxRaw t (x 0) (x 1)) _
    (hi00.differentiable (by simp) c₀) hfx hc₀.1
  have hd01y := hmul0 (D.invG01 t) (fun x => fyRaw t (x 0) (x 1)) _
    (hi01.differentiable (by simp) c₀) hfy hc₀.2
  have hd01x := hmul0 (D.invG01 t) (fun x => fxRaw t (x 0) (x 1)) _
    (hi01.differentiable (by simp) c₀) hfx hc₀.1
  have hd11 := hmul0 (D.invG11 t) (fun x => fyRaw t (x 0) (x 1)) _
    (hi11.differentiable (by simp) c₀) hfy hc₀.2
  have hcomp0 := hd00.fun_add hd01y
  have hcomp1 := hd01x.fun_add hd11
  have hV_eq : D.V t = fun x =>
      (D.invG00 t x * fxRaw t (x 0) (x 1) + D.invG01 t x * fyRaw t (x 0) (x 1)) • e0 +
      (D.invG01 t x * fxRaw t (x 0) (x 1) + D.invG11 t x * fyRaw t (x 0) (x 1)) • e1 := by
    funext x; ext i; fin_cases i <;> simp [V, e0, e1]
  rw [hV_eq]
  have htot := (hcomp0.smul_const e0).fun_add (hcomp1.smul_const e1)
  have hL : (D.invG00 t c₀ • (fxxRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          fxyRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        D.invG01 t c₀ • (fxyRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          fyyRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight e0 +
      (D.invG01 t c₀ • (fxxRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          fxyRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
        D.invG11 t c₀ • (fxyRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          fyyRaw t (c₀ 0) (c₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).smulRight e1 =
      lin2 (D.invG00 t c₀ * fxxRaw t (c₀ 0) (c₀ 1)) (D.invG01 t c₀ * fyyRaw t (c₀ 0) (c₀ 1))
        (D.invG01 t c₀ * fxxRaw t (c₀ 0) (c₀ 1)) (D.invG11 t c₀ * fyyRaw t (c₀ 0) (c₀ 1)) := by
    apply ContinuousLinearMap.ext; intro w; ext i
    fin_cases i <;> simp [lin2_apply_0, lin2_apply_1, e0, e1, hfxy] <;> ring
  rwa [hL] at htot

private lemma saddle_diagonalize {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0)
    (hsad : fxxRaw t (c₀ 0) (c₀ 1) * fyyRaw t (c₀ 0) (c₀ 1) < 0) :
    ∃ (lamP lamM : ℝ) (P : E2 ≃L[ℝ] E2),
      0 < lamP ∧ 0 < lamM ∧
      P.symm.toContinuousLinearMap.comp ((fderiv ℝ (D.V t) c₀).comp P.toContinuousLinearMap) =
        lin2 lamP 0 0 (-lamM) := by
  let p := D.invG00 t c₀
  let q := D.invG01 t c₀
  let r := D.invG11 t c₀
  let h₁ := fxxRaw t (c₀ 0) (c₀ 1)
  let h₂ := fyyRaw t (c₀ 0) (c₀ 1)
  have hdetG_pos : 0 < D.detG t c₀ := D.detG_pos ht c₀
  have hp : 0 < p := div_pos (D.g11_pos ht c₀) hdetG_pos
  have hr : 0 < r := div_pos (D.g00_pos ht c₀) hdetG_pos
  have hdetInv : 0 < p * r - q ^ 2 := by
    have heq : p * r - q ^ 2 = 1 / D.detG t c₀ := by
      dsimp only [p, q, r, invG00, invG01, invG11, detG]
      have hne : D.g00 t c₀ * D.g11 t c₀ - D.g01 t c₀ ^ 2 ≠ 0 := hdetG_pos.ne'
      field_simp [hne]
    rw [heq]; exact one_div_pos.mpr hdetG_pos
  have hJ : fderiv ℝ (D.V t) c₀ = lin2 (p * h₁) (q * h₂) (q * h₁) (r * h₂) :=
    (D.hasFDerivAt_V_at_crit ht hc₀).fderiv
  have hlp := eigLamPlus_pos hdetInv hsad
  have hlm := eigLamMinus_pos hdetInv hsad
  have hcases : (0 < h₁ ∧ h₂ < 0) ∨ (h₁ < 0 ∧ 0 < h₂) := by
    rcases lt_trichotomy h₁ 0 with h1 | h1 | h1
    · right; exact ⟨h1, by nlinarith⟩
    · exfalso; rw [show fxxRaw t (c₀ 0) (c₀ 1) = 0 from h1, zero_mul] at hsad; linarith
    · left; exact ⟨h1, by nlinarith⟩
  rcases hcases with ⟨hh₁, hh₂⟩ | ⟨hh₁, hh₂⟩
  · have hdetP := eig_case1_det_pos hp hr hdetInv hh₁ hh₂
    let P := lin2Equiv (eigLamPlus p q r h₁ h₂ - r * h₂) (-q * h₂)
      (q * h₁) (p * h₁ + eigLamMinus p q r h₁ h₂) hdetP.ne'
    refine ⟨eigLamPlus p q r h₁ h₂, eigLamMinus p q r h₁ h₂, P, hlp, hlm, ?_⟩
    rw [hJ, lin2Equiv_toCLM, eig_case1_comm hdetInv hsad, ← ContinuousLinearMap.comp_assoc]
    have hinv : P.symm.toContinuousLinearMap.comp P.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E2 := by apply ContinuousLinearMap.ext; intro x; simp
    change (P.symm.toContinuousLinearMap.comp P.toContinuousLinearMap).comp _ = _
    rw [hinv, ContinuousLinearMap.id_comp]
  · have hdetP := eig_case2_det_neg hp hr hdetInv hh₁ hh₂
    let P := lin2Equiv (q * h₂) (r * h₂ + eigLamMinus p q r h₁ h₂)
      (eigLamPlus p q r h₁ h₂ - p * h₁) (-q * h₁) hdetP.ne
    refine ⟨eigLamPlus p q r h₁ h₂, eigLamMinus p q r h₁ h₂, P, hlp, hlm, ?_⟩
    rw [hJ, lin2Equiv_toCLM, eig_case2_comm hdetInv hsad, ← ContinuousLinearMap.comp_assoc]
    have hinv : P.symm.toContinuousLinearMap.comp P.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ E2 := by apply ContinuousLinearMap.ext; intro x; simp
    change (P.symm.toContinuousLinearMap.comp P.toContinuousLinearMap).comp _ = _
    rw [hinv, ContinuousLinearMap.id_comp]

/-- Pure 1D second-order Taylor remainder bound on `[0, 1]` when `φ' 0 = 0` and `|φ'' - Q0| ≤ E`. -/
private lemma taylor2_bound_01 {φ φ' φ'' : ℝ → ℝ} {Q0 E : ℝ}
    (hφ_d : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ)
    (hφ'_d : ∀ θ : ℝ, HasDerivAt φ' (φ'' θ) θ)
    (hφ''_c : Continuous φ'')
    (hφ'_0 : φ' 0 = 0)
    (hφ''_err : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |φ'' θ - Q0| ≤ E) :
    |φ 1 - φ 0 - (1 / 2) * Q0| ≤ (1 / 2) * E := by
  have hφ'_err : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |φ' τ - τ * Q0| ≤ τ * E := by
    intro τ hτ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hφ'_d θ) (hφ''_c.intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
    rw [hφ'_0, sub_zero] at hftc
    have hhi : φ' τ - τ * Q0 ≤ τ * E := by
      have hm := intervalIntegral.integral_mono_on (f := φ'') (g := fun _ => Q0 + E) hτ.1
        (hφ''_c.intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
        intervalIntegrable_const
        (fun θ hθ => by linarith only [(abs_le.mp (hφ''_err θ ⟨hθ.1, hθ.2.trans hτ.2⟩)).2])
      rw [hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      linarith only [hm]
    have hlo : -(τ * E) ≤ φ' τ - τ * Q0 := by
      have hm := intervalIntegral.integral_mono_on (f := fun _ => Q0 - E) (g := φ'') hτ.1
        intervalIntegrable_const
        (hφ''_c.intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
        (fun θ hθ => by linarith only [(abs_le.mp (hφ''_err θ ⟨hθ.1, hθ.2.trans hτ.2⟩)).1])
      rw [hftc, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
      linarith only [hm]
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hφ'_c : Continuous φ' := continuous_iff_continuousAt.mpr fun θ => (hφ'_d θ).continuousAt
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hφ_d θ) (hφ'_c.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have hlin_int : ∫ τ in (0 : ℝ)..1, τ = 1 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun τ : ℝ => τ ^ 2 / 2) (f' := fun τ => τ) (a := 0) (b := 1)
      (fun τ _ => by
        have h1 := ((hasDerivAt_id' τ).fun_mul (hasDerivAt_id' τ)).div_const 2
        have hfn : (fun x : ℝ => x * x / 2) = fun x => x ^ 2 / 2 := by funext x; ring
        have hval : (1 * τ + τ * 1) / 2 = τ := by ring
        rw [hfn, hval] at h1; exact h1)
      (continuous_id.intervalIntegrable 0 1)
    linarith only [h]
  have hhi : φ 1 - φ 0 - (1 / 2) * Q0 ≤ (1 / 2) * E := by
    have hm := intervalIntegral.integral_mono_on (f := φ') (g := fun τ => τ * (Q0 + E))
      (zero_le_one : (0 : ℝ) ≤ 1)
      (hφ'_c.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      ((continuous_id.mul continuous_const).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (fun τ hτ => by linarith only [(abs_le.mp (hφ'_err τ hτ)).2])
    rw [hftc2, intervalIntegral.integral_mul_const, hlin_int] at hm
    linarith only [hm]
  have hlo : -((1 / 2) * E) ≤ φ 1 - φ 0 - (1 / 2) * Q0 := by
    have hm := intervalIntegral.integral_mono_on (f := fun τ => τ * (Q0 - E)) (g := φ')
      (zero_le_one : (0 : ℝ) ≤ 1)
      ((continuous_id.mul continuous_const).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (hφ'_c.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      (fun τ hτ => by linarith only [(abs_le.mp (hφ'_err τ hτ)).1])
    rw [hftc2, intervalIntegral.integral_mul_const, hlin_int] at hm
    linarith only [hm]
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Second-order quadratic bounds for `fE2 t (c₀ + P z) - fE2 t c₀` in the eigenbasis `P` at an
index-1 saddle `c₀`. -/
private lemma saddle_quad_bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0)
    {lamP lamM : ℝ} {P : E2 ≃L[ℝ] E2} (hlamP : 0 < lamP) (hlamM : 0 < lamM)
    (hdiag : P.symm.toContinuousLinearMap.comp ((fderiv ℝ (D.V t) c₀).comp P.toContinuousLinearMap) =
      lin2 lamP 0 0 (-lamM)) :
    ∃ aP aM r : ℝ, 0 < aP ∧ 0 < aM ∧ 0 < r ∧
      ∀ z ∈ boxDelta r,
        (1 / 2) * aP * (z 0) ^ 2 - 2 * aM * (z 1) ^ 2 ≤ fE2 t (c₀ + P z) - fE2 t c₀ ∧
        fE2 t (c₀ + P z) - fE2 t c₀ ≤ 2 * aP * (z 0) ^ 2 - (1 / 2) * aM * (z 1) ^ 2 := by
  let h₁ := fxxRaw t (c₀ 0) (c₀ 1)
  let h₂ := fyyRaw t (c₀ 0) (c₀ 1)
  have hcrit := (crit_fE2_iff ht c₀).mp hc₀
  have hfxy : fxyRaw t (c₀ 0) (c₀ 1) = 0 := by unfold fxyRaw; rw [hcrit.1]; ring
  have hJ := (D.hasFDerivAt_V_at_crit ht hc₀).fderiv
  -- Metric identity `g(J u, w) = h₁ u₀ w₀ + h₂ u₁ w₁`
  have hgJ : ∀ u w : E2, D.g t (pi2 c₀) (fderiv ℝ (D.V t) c₀ u) w = h₁ * u 0 * w 0 + h₂ * u 1 * w 1 := by
    intro u w
    rw [D.g_apply_expand ht c₀ _ w, hJ]
    simp only [lin2_apply_0, lin2_apply_1, invG00, invG01, invG11]
    have hne : D.detG t c₀ ≠ 0 := (D.detG_pos ht c₀).ne'
    have hdet : D.detG t c₀ = D.g00 t c₀ * D.g11 t c₀ - D.g01 t c₀ ^ 2 := rfl
    field_simp [hne]
    rw [hdet]; ring
  let vP : E2 := P e0
  let vM : E2 := P e1
  have hJvP : fderiv ℝ (D.V t) c₀ vP = lamP • vP := by
    have h1 := congr_arg (fun L : E2 →L[ℝ] E2 => P (L e0)) hdiag
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h1
    have hlin : lin2 lamP 0 0 (-lamM) e0 = lamP • e0 := by
      ext i; fin_cases i <;> simp [lin2_apply_0, lin2_apply_1, e0]
    rw [hlin, map_smul] at h1
    exact h1
  have hJvM : fderiv ℝ (D.V t) c₀ vM = (-lamM) • vM := by
    have h1 := congr_arg (fun L : E2 →L[ℝ] E2 => P (L e1)) hdiag
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at h1
    have hlin : lin2 lamP 0 0 (-lamM) e1 = (-lamM) • e1 := by
      ext i; fin_cases i <;> simp [lin2_apply_0, lin2_apply_1, e1]
    rw [hlin, map_smul] at h1
    exact h1
  have hvP_ne : (vP : TangentSpace (𝓡 2) (pi2 c₀)) ≠ 0 := by
    intro h
    have h0 : P e0 = P 0 := by rw [map_zero]; exact h
    have he0 : e0 = 0 := P.injective h0
    have := congr_arg (fun w : E2 => w 0) he0; simp [e0] at this
  have hvM_ne : (vM : TangentSpace (𝓡 2) (pi2 c₀)) ≠ 0 := by
    intro h
    have h0 : P e1 = P 0 := by rw [map_zero]; exact h
    have he1 : e1 = 0 := P.injective h0
    have := congr_arg (fun w : E2 => w 1) he1; simp [e1] at this
  let aP := (1 / 2 : ℝ) * (lamP * D.g t (pi2 c₀) vP vP)
  let aM := (1 / 2 : ℝ) * (lamM * D.g t (pi2 c₀) vM vM)
  have haP : 0 < aP := mul_pos (by norm_num) (mul_pos hlamP ((D.hg_fam.1 t ht).2.1 (pi2 c₀) vP hvP_ne))
  have haM : 0 < aM := mul_pos (by norm_num) (mul_pos hlamM ((D.hg_fam.1 t ht).2.1 (pi2 c₀) vM hvM_ne))
  have hHpp : h₁ * vP 0 ^ 2 + h₂ * vP 1 ^ 2 = 2 * aP := by
    have h := hgJ vP vP
    rw [hJvP] at h
    have hsm : D.g t (pi2 c₀) (lamP • vP) vP = lamP * D.g t (pi2 c₀) vP vP := by
      let B : E2 →L[ℝ] E2 →L[ℝ] ℝ := D.g t (pi2 c₀)
      change B (lamP • vP) vP = lamP * B vP vP
      rw [map_smul]; rfl
    rw [hsm] at h; dsimp only [aP]; linarith
  have hHmm : h₁ * vM 0 ^ 2 + h₂ * vM 1 ^ 2 = -(2 * aM) := by
    have h := hgJ vM vM
    rw [hJvM] at h
    have hsm : D.g t (pi2 c₀) ((-lamM) • vM) vM = (-lamM) * D.g t (pi2 c₀) vM vM := by
      let B : E2 →L[ℝ] E2 →L[ℝ] ℝ := D.g t (pi2 c₀)
      change B ((-lamM) • vM) vM = (-lamM) * B vM vM
      rw [map_smul]; rfl
    rw [hsm] at h; dsimp only [aM]; linarith
  have hHpm : h₁ * vP 0 * vM 0 + h₂ * vP 1 * vM 1 = 0 := by
    have h1 := hgJ vP vM
    have h2 := hgJ vM vP
    rw [hJvP] at h1; rw [hJvM] at h2
    have hsm1 : D.g t (pi2 c₀) (lamP • vP) vM = lamP * D.g t (pi2 c₀) vP vM := by
      let B : E2 →L[ℝ] E2 →L[ℝ] ℝ := D.g t (pi2 c₀)
      change B (lamP • vP) vM = lamP * B vP vM; rw [map_smul]; rfl
    have hsm2 : D.g t (pi2 c₀) ((-lamM) • vM) vP = (-lamM) * D.g t (pi2 c₀) vM vP := by
      let B : E2 →L[ℝ] E2 →L[ℝ] ℝ := D.g t (pi2 c₀)
      change B ((-lamM) • vM) vP = (-lamM) * B vM vP; rw [map_smul]; rfl
    have hsym := (D.hg_fam.1 t ht).1 (pi2 c₀) vM vP
    rw [hsm1] at h1; rw [hsm2, hsym] at h2
    have hg0 : D.g t (pi2 c₀) vP vM = 0 := by nlinarith only [h1, h2, hlamP, hlamM]
    rw [hg0, mul_zero] at h1; exact h1.symm
  -- Continuity of second derivatives of `fRaw t` at `c₀`
  let εH := min aP aM / (4 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1))
  have hεH : 0 < εH := by positivity
  have hxx_c : Continuous (fun w : E2 => fxxRaw t (w 0) (w 1)) := by
    unfold fxxRaw Dfun Afun Bfun
    have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    fun_prop
  have hxy_c : Continuous (fun w : E2 => fxyRaw t (w 0) (w 1)) := by
    unfold fxyRaw Bfun
    have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    fun_prop
  have hyy_c : Continuous (fun w : E2 => fyyRaw t (w 0) (w 1)) := by
    unfold fyyRaw Bfun
    have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    fun_prop
  obtain ⟨r1, hr1, hr1_bd⟩ := Metric.continuousAt_iff.mp (hxx_c.continuousAt (x := c₀)) (εH / 4) (by positivity)
  obtain ⟨r2, hr2, hr2_bd⟩ := Metric.continuousAt_iff.mp (hxy_c.continuousAt (x := c₀)) (εH / 4) (by positivity)
  obtain ⟨r3, hr3, hr3_bd⟩ := Metric.continuousAt_iff.mp (hyy_c.continuousAt (x := c₀)) (εH / 4) (by positivity)
  let rW := min r1 (min r2 r3)
  have hrW : 0 < rW := lt_min hr1 (lt_min hr2 hr3)
  let r := rW / (2 * (‖vP‖ + ‖vM‖ + 1))
  have hr : 0 < r := by positivity
  refine ⟨aP, aM, r, haP, haM, hr, fun z hz => ?_⟩
  let w : E2 := P z
  have hw_decomp : w = z 0 • vP + z 1 • vM := by
    dsimp only [w, vP, vM]
    conv_lhs => rw [e2_decomp z]
    rw [map_add, map_smul, map_smul]
  have hw_norm_lt : ‖w‖ < rW := by
    calc ‖w‖ = ‖z 0 • vP + z 1 • vM‖ := by rw [hw_decomp]
      _ ≤ ‖z 0 • vP‖ + ‖z 1 • vM‖ := norm_add_le _ _
      _ = |z 0| * ‖vP‖ + |z 1| * ‖vM‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ r * ‖vP‖ + r * ‖vM‖ := add_le_add (mul_le_mul_of_nonneg_right hz.1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _))
      _ < r * (2 * (‖vP‖ + ‖vM‖ + 1)) := by nlinarith [norm_nonneg vP, norm_nonneg vM]
      _ = rW := div_mul_cancel₀ _ (by positivity)
  -- Double 1D FTC on `φ(θ) := fE2 t (c₀ + θ • w)`
  let φ : ℝ → ℝ := fun θ => fE2 t (c₀ + θ • w)
  let φ' : ℝ → ℝ := fun θ =>
    fxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * w 0 +
    fyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * w 1
  let φ'' : ℝ → ℝ := fun θ =>
    fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * w 0 ^ 2 +
    2 * fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * w 0 * w 1 +
    fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * w 1 ^ 2
  have hseg : ∀ θ : ℝ, HasDerivAt (fun τ : ℝ => c₀ + τ • w) w θ := fun θ => by
    simpa using ((hasDerivAt_id θ).smul_const w).const_add c₀
  have hφ_d : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := fun θ => by
    have h := (hasFDerivAt_fE2 t (c₀ + θ • w)).comp_hasDerivAt θ (hseg θ)
    simpa [φ, φ', Function.comp_def, proj0_apply, proj1_apply, mul_comm] using h
  have hφ'_d : ∀ θ : ℝ, HasDerivAt φ' (φ'' θ) θ := fun θ => by
    have h1 := ((hasFDerivAt_fxRaw_fE2 t (c₀ + θ • w)).comp_hasDerivAt θ (hseg θ)).mul_const (w 0)
    have h2 := ((hasFDerivAt_fyRaw_fE2 t (c₀ + θ • w)).comp_hasDerivAt θ (hseg θ)).mul_const (w 1)
    have h3 := h1.fun_add h2
    have hval : (fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w * w 0 +
        (fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w * w 1 =
        φ'' θ := by
      simp only [φ'', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, proj0_apply, proj1_apply]
      ring
    rw [hval] at h3
    exact h3
  let Q0 := h₁ * w 0 ^ 2 + h₂ * w 1 ^ 2
  have hφ''_err : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |φ'' θ - Q0| ≤ εH * ‖w‖ ^ 2 := by
    intro θ hθ
    have hdist : dist (c₀ + θ • w) c₀ < rW := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hθ.2).trans_lt hw_norm_lt
    have he1 : |fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₁| < εH / 4 := by
      simpa [Real.dist_eq, h₁] using hr1_bd (hdist.trans_le (min_le_left _ _))
    have he2 : |fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1)| < εH / 4 := by
      simpa [Real.dist_eq, hfxy] using hr2_bd (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have he3 : |fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₂| < εH / 4 := by
      simpa [Real.dist_eq, h₂] using hr3_bd (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hw_sq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have hdiff_eq : φ'' θ - Q0 =
        (fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₁) * w 0 ^ 2 +
        2 * fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * (w 0 * w 1) +
        (fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₂) * w 1 ^ 2 := by
      dsimp only [φ'', Q0]; ring
    rw [hdiff_eq, hw_sq]
    have h2ab : 2 * |w 0 * w 1| ≤ w 0 ^ 2 + w 1 ^ 2 := by
      rw [abs_mul]; nlinarith only [sq_nonneg (|w 0| - |w 1|), sq_abs (w 0), sq_abs (w 1)]
    calc |(fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₁) * w 0 ^ 2 +
            2 * fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * (w 0 * w 1) +
            (fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₂) * w 1 ^ 2|
        ≤ |(fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₁) * w 0 ^ 2 +
            2 * fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * (w 0 * w 1)| +
          |(fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₂) * w 1 ^ 2| := abs_add_le _ _
      _ ≤ |(fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₁) * w 0 ^ 2| +
          |2 * fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) * (w 0 * w 1)| +
          |(fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₂) * w 1 ^ 2| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₁| * w 0 ^ 2 +
          |fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1)| * (2 * |w 0 * w 1|) +
          |fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₂| * w 1 ^ 2 := by
          simp only [abs_mul, abs_of_nonneg (sq_nonneg (w 0)), abs_of_nonneg (sq_nonneg (w 1)),
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          ring
      _ ≤ (εH / 4) * w 0 ^ 2 + (εH / 4) * (w 0 ^ 2 + w 1 ^ 2) + (εH / 4) * w 1 ^ 2 := by
          have t1 : |fxxRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₁| * w 0 ^ 2 ≤ (εH / 4) * w 0 ^ 2 :=
            mul_le_mul_of_nonneg_right he1.le (sq_nonneg _)
          have t2 : |fxyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1)| * (2 * |w 0 * w 1|) ≤
              (εH / 4) * (w 0 ^ 2 + w 1 ^ 2) :=
            mul_le_mul he2.le h2ab (by positivity) (by positivity)
          have t3 : |fyyRaw t ((c₀ + θ • w) 0) ((c₀ + θ • w) 1) - h₂| * w 1 ^ 2 ≤ (εH / 4) * w 1 ^ 2 :=
            mul_le_mul_of_nonneg_right he3.le (sq_nonneg _)
          linarith
      _ ≤ εH * (w 0 ^ 2 + w 1 ^ 2) := by
          have hnn : 0 ≤ w 0 ^ 2 + w 1 ^ 2 := by positivity
          linarith only [hnn, hεH, mul_nonneg hεH.le hnn]
  have hφ''_c : Continuous φ'' := by
    have hseg_c : Continuous (fun θ : ℝ => c₀ + θ • w) := by fun_prop
    exact (((hxx_c.comp hseg_c).mul continuous_const).add
      ((continuous_const.mul (hxy_c.comp hseg_c)).mul continuous_const |>.mul continuous_const)).add
      ((hyy_c.comp hseg_c).mul continuous_const)
  have hφ'_0 : φ' 0 = 0 := by simp [φ', hc₀.1, hc₀.2]
  have hφ_err : |φ 1 - φ 0 - (1 / 2) * Q0| ≤ (1 / 2) * (εH * ‖w‖ ^ 2) :=
    taylor2_bound_01 hφ_d hφ'_d hφ''_c hφ'_0 hφ''_err
  -- Substitute `Q0 = 2 aP (z 0)^2 - 2 aM (z 1)^2` and `‖w‖^2 ≤ 2(‖vP‖^2 + ‖vM‖^2)((z 0)^2 + (z 1)^2)`
  have hQ0_eq : Q0 = 2 * aP * (z 0) ^ 2 - 2 * aM * (z 1) ^ 2 := by
    have hw0 : w 0 = z 0 * vP 0 + z 1 * vM 0 := by rw [hw_decomp]; simp
    have hw1 : w 1 = z 0 * vP 1 + z 1 * vM 1 := by rw [hw_decomp]; simp
    dsimp only [Q0]
    rw [hw0, hw1]
    have hexp : h₁ * (z 0 * vP 0 + z 1 * vM 0) ^ 2 + h₂ * (z 0 * vP 1 + z 1 * vM 1) ^ 2 =
        (h₁ * vP 0 ^ 2 + h₂ * vP 1 ^ 2) * (z 0) ^ 2 +
        2 * (h₁ * vP 0 * vM 0 + h₂ * vP 1 * vM 1) * (z 0 * z 1) +
        (h₁ * vM 0 ^ 2 + h₂ * vM 1 ^ 2) * (z 1) ^ 2 := by ring
    rw [hexp, hHpp, hHpm, hHmm]; ring
  have hw_sq_le : ‖w‖ ^ 2 ≤ 2 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1) * ((z 0) ^ 2 + (z 1) ^ 2) := by
    have htri : ‖w‖ ≤ |z 0| * ‖vP‖ + |z 1| * ‖vM‖ := by
      rw [hw_decomp]
      calc ‖z 0 • vP + z 1 • vM‖ ≤ ‖z 0 • vP‖ + ‖z 1 • vM‖ := norm_add_le _ _
        _ = |z 0| * ‖vP‖ + |z 1| * ‖vM‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq1 : ‖w‖ ^ 2 ≤ (|z 0| * ‖vP‖ + |z 1| * ‖vM‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg w) htri 2
    have hcs : (|z 0| * ‖vP‖ + |z 1| * ‖vM‖) ^ 2 ≤ 2 * (‖vP‖ ^ 2 * (z 0) ^ 2 + ‖vM‖ ^ 2 * (z 1) ^ 2) := by
      nlinarith only [sq_nonneg (|z 0| * ‖vP‖ - |z 1| * ‖vM‖), sq_abs (z 0), sq_abs (z 1)]
    have h3 : ‖vP‖ ^ 2 * (z 0) ^ 2 + ‖vM‖ ^ 2 * (z 1) ^ 2 ≤
        (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1) * ((z 0) ^ 2 + (z 1) ^ 2) := by
      nlinarith only [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg ‖vP‖, sq_nonneg ‖vM‖]
    linarith only [hsq1, hcs, h3]
  have herr_le : (1 / 2) * (εH * ‖w‖ ^ 2) ≤ (1 / 4) * min aP aM * ((z 0) ^ 2 + (z 1) ^ 2) := by
    calc (1 / 2) * (εH * ‖w‖ ^ 2)
        ≤ (1 / 2) * (εH * (2 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1) * ((z 0) ^ 2 + (z 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_sq_le hεH.le) (by norm_num)
      _ = (1 / 4) * min aP aM * ((z 0) ^ 2 + (z 1) ^ 2) := by
          dsimp only [εH]
          have h4d : 4 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1) ≠ 0 := by linarith only [sq_nonneg ‖vP‖, sq_nonneg ‖vM‖]
          rw [show (1 / 2) * (min aP aM / (4 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1)) *
              (2 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1) * ((z 0) ^ 2 + (z 1) ^ 2))) =
              (1 / 4) * min aP aM * ((z 0) ^ 2 + (z 1) ^ 2) *
              ((4 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1)) / (4 * (‖vP‖ ^ 2 + ‖vM‖ ^ 2 + 1))) by ring,
            div_self h4d, mul_one]
  have hφ10 : φ 1 - φ 0 = fE2 t (c₀ + P z) - fE2 t c₀ := by simp [φ, w]
  rw [hφ10, hQ0_eq] at hφ_err
  have h1 := (abs_le.mp hφ_err).1
  have h2 := (abs_le.mp hφ_err).2
  have hm1 : min aP aM * (z 0) ^ 2 ≤ aP * (z 0) ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hm2 : min aP aM * (z 1) ^ 2 ≤ aM * (z 1) ^ 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  have haP0 : 0 ≤ aP * (z 0) ^ 2 := mul_nonneg haP.le (sq_nonneg _)
  have haM1 : 0 ≤ aM * (z 1) ^ 2 := mul_nonneg haM.le (sq_nonneg _)
  constructor <;> linarith only [h1, h2, herr_le, hm1, hm2, haP0, haM1]

/-- Helper: lifting `mfderiv` of a smooth curve `γ` in `Torus2` through `p = pi2 y₀` to its local lift
in `E2`. -/
private lemma hasDerivAt_curve_lift {γ : ℝ → Torus2} {y₀ : E2}
    (hγ_sm : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 2) (⊤ : ℕ∞) γ) (hγ0 : γ 0 = pi2 y₀) :
    let gLift : ℝ → E2 := fun r => chartAt E2 (pi2 y₀) (γ r) + (y₀ - chartAt E2 (pi2 y₀) (pi2 y₀))
    gLift 0 = y₀ ∧
    (∀ᶠ r in nhds (0 : ℝ), pi2 (gLift r) = γ r) ∧
    HasDerivAt gLift ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ 0 1) : E2) 0 := by
  intro gLift
  have h0 : gLift 0 = y₀ := by dsimp only [gLift]; rw [hγ0]; abel
  have hshift_pi : ∀ w : E2, pi2 (w + (y₀ - chartAt E2 (pi2 y₀) (pi2 y₀))) = pi2 w := by
    intro w
    have hch : pi2 (chartAt E2 (pi2 y₀) (pi2 y₀)) = pi2 y₀ :=
      (chartAt E2 (pi2 y₀)).left_inv (mem_chart_source E2 (pi2 y₀))
    have h0' : ∃ k0 : ℤ, y₀ 0 - chartAt E2 (pi2 y₀) (pi2 y₀) 0 = k0 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.fst hch.symm)
    have h1' : ∃ k1 : ℤ, y₀ 1 - chartAt E2 (pi2 y₀) (pi2 y₀) 1 = k1 * (2 * Real.pi) :=
      (pi1_eq_iff _ _).mp (congr_arg Prod.snd hch.symm)
    rcases h0' with ⟨k0, hk0⟩; rcases h1' with ⟨k1, hk1⟩
    ext
    · change pi1 (w 0 + (y₀ 0 - chartAt E2 (pi2 y₀) (pi2 y₀) 0)) = pi1 (w 0)
      rw [hk0, pi1_add_int_mul]
    · change pi1 (w 1 + (y₀ 1 - chartAt E2 (pi2 y₀) (pi2 y₀) 1)) = pi1 (w 1)
      rw [hk1, pi1_add_int_mul]
  have hev_pi : ∀ᶠ r in nhds (0 : ℝ), pi2 (gLift r) = γ r := by
    have hopen : γ ⁻¹' (chartAt E2 (pi2 y₀)).source ∈ nhds (0 : ℝ) := by
      refine hγ_sm.continuous.continuousAt.preimage_mem_nhds ?_
      rw [hγ0]; exact (chartAt E2 (pi2 y₀)).open_source.mem_nhds (mem_chart_source E2 (pi2 y₀))
    filter_upwards [hopen] with r hr
    dsimp only [gLift]
    rw [hshift_pi]
    exact (chartAt E2 (pi2 y₀)).left_inv hr
  have hd : HasDerivAt gLift ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ 0 1) : E2) 0 := by
    have hmd := (hγ_sm.mdifferentiable (by simp) 0).hasMFDerivAt
    let L : ℝ →L[ℝ] E2 := mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ 0
    have h1 : HasFDerivWithinAt (fun r : ℝ => chartAt E2 (pi2 y₀) (γ r)) L Set.univ 0 := by
      have htmp := hmd.2
      simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] at htmp
      rw [hγ0] at htmp
      exact htmp
    have h2 : HasDerivAt (fun r : ℝ => chartAt E2 (pi2 y₀) (γ r)) (L 1) 0 :=
      (hasFDerivWithinAt_univ.mp h1).hasDerivAt
    exact h2.add_const (y₀ - chartAt E2 (pi2 y₀) (pi2 y₀))
  exact ⟨h0, hev_pi, hd⟩

/-- Pushing back a collinearity relation along the flow diffeomorphism `D.Φ t T`:
if `mfderiv (D.Φ t T ∘ γ) 0 1 = κ • D.V t (pickLift (D.Φ t T x))`, then
`mfderiv γ 0 1 = κ • D.V t (pickLift x)`. -/
private lemma mfderiv_pushforward_flow {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (T : ℝ) {x : Torus2} {γ : ℝ → Torus2} {κ : ℝ}
    (hγ_sm : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 2) (⊤ : ℕ∞) γ) (hγ0 : γ 0 = x)
    (hcol : (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun r => D.Φ t T (γ r)) 0 1 : E2) =
      κ • D.V t (pickLift (D.Φ t T x))) :
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ 0 1 : E2) = κ • D.V t (pickLift x) := by
  let F : Torus2 → Torus2 := fun p => D.Φ t (-T) p
  have hF_md : MDifferentiable (𝓡 2) (𝓡 2) F :=
    ((D.hΦ t ht).1.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hγ1_md : MDifferentiable (𝓘(ℝ, ℝ)) (𝓡 2) (fun r => D.Φ t T (γ r)) :=
    ((D.hΦ t ht).1.comp (contMDiff_const.prodMk hγ_sm)).mdifferentiable (by simp)
  have hcomp_γ : F ∘ (fun r => D.Φ t T (γ r)) = γ := by
    funext r
    dsimp only [Function.comp_def, F]
    rw [← (D.hΦ t ht).2.2.1, neg_add_cancel, (D.hΦ t ht).2.1]
  have hchain1 := mfderiv_comp (0 : ℝ) (hF_md (D.Φ t T (γ 0))) (hγ1_md 0)
  rw [hcomp_γ, hγ0] at hchain1
  -- Compute `mfderiv F (D.Φ t T x) (D.V t (pickLift (D.Φ t T x))) = D.V t (pickLift x)`
  let α : ℝ → Torus2 := fun σ => D.Φ t (T - σ) x
  have hα_md : MDifferentiable (𝓘(ℝ, ℝ)) (𝓡 2) α := by
    have hsm : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (⊤ : ℕ∞) (fun σ : ℝ => T - σ) :=
      contMDiff_iff_contDiff.mpr (contDiff_const.sub contDiff_id)
    exact ((D.hΦ t ht).1.comp (hsm.prodMk contMDiff_const)).mdifferentiable (by simp)
  have hα_deriv : (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) α 0 1 : E2) = D.V t (pickLift (D.Φ t T x)) := by
    have hβ_md : MDifferentiable (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t σ x) :=
      ((D.hΦ t ht).1.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
    have hsub_md : MDifferentiable (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun σ : ℝ => T - σ) :=
      (contMDiff_iff_contDiff (n := (⊤ : ℕ∞)).mpr (contDiff_const.sub contDiff_id)).mdifferentiable (by simp)
    have hch := mfderiv_comp (0 : ℝ) (hβ_md (T - 0)) (hsub_md 0)
    have hcomp_α : (fun σ : ℝ => D.Φ t σ x) ∘ (fun σ : ℝ => T - σ) = α := rfl
    rw [hcomp_α, sub_zero] at hch
    have hsub_d : (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun σ : ℝ => T - σ) 0 1 : ℝ) = -(1 : ℝ) := by
      have hfd : HasFDerivAt (fun σ : ℝ => T - σ) (-ContinuousLinearMap.id ℝ ℝ) 0 := by
        simpa using (hasFDerivAt_const T (0 : ℝ)).fun_sub (hasFDerivAt_id (0 : ℝ))
      rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
    let Mβ : ℝ →L[ℝ] E2 := mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t σ x) T
    have h1 : (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) α 0 1 : E2) = Mβ ((mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun σ : ℝ => T - σ) 0 1 : ℝ)) :=
      congr_arg (fun L => L (1 : ℝ)) hch
    rw [hsub_d, Mβ.map_neg 1] at h1
    rw [h1]
    apply D.isGradVector_unique ht (D.Φ t T x)
    · exact (D.hΦ t ht).2.2.2 T x
    · have hv := D.isGradVector_V ht (pickLift (D.Φ t T x))
      rwa [pi2_pickLift] at hv
  have hcomp_αF : F ∘ α = fun σ : ℝ => D.Φ t (-σ) x := by
    funext σ
    dsimp only [Function.comp_def, F, α]
    rw [← (D.hΦ t ht).2.2.1]
    congr 1; ring
  have hchain2 := mfderiv_comp (0 : ℝ) (hF_md (α 0)) (hα_md 0)
  rw [hcomp_αF] at hchain2
  have hα0 : α 0 = D.Φ t T x := by simp [α]
  rw [hα0] at hchain2
  have hneg_deriv : (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t (-σ) x) 0 1 : E2) =
      D.V t (pickLift x) := by
    have hβ_md : MDifferentiable (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t σ x) :=
      ((D.hΦ t ht).1.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)
    have hneg_md : MDifferentiable (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun σ : ℝ => -σ) :=
      (contMDiff_iff_contDiff (n := (⊤ : ℕ∞)).mpr contDiff_neg).mdifferentiable (by simp)
    have hch := mfderiv_comp (0 : ℝ) (hβ_md (-0)) (hneg_md 0)
    have hcomp_neg : (fun σ : ℝ => D.Φ t σ x) ∘ (fun σ : ℝ => -σ) = fun σ : ℝ => D.Φ t (-σ) x := rfl
    rw [hcomp_neg, neg_zero] at hch
    have hneg_d : (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun σ : ℝ => -σ) 0 1 : ℝ) = -(1 : ℝ) := by
      have hfd : HasFDerivAt (fun σ : ℝ => -σ) (-ContinuousLinearMap.id ℝ ℝ) 0 :=
        (hasFDerivAt_id (0 : ℝ)).neg
      rw [mfderiv_eq_fderiv, hfd.fderiv]; rfl
    let Mβ0 : ℝ →L[ℝ] E2 := mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t σ x) 0
    have h1 : (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t (-σ) x) 0 1 : E2) =
        Mβ0 ((mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) (fun σ : ℝ => -σ) 0 1 : ℝ)) :=
      congr_arg (fun L => L (1 : ℝ)) hch
    rw [hneg_d, Mβ0.map_neg 1] at h1
    rw [h1]
    have h0 := (D.hΦ t ht).2.2.2 0 x
    rw [(D.hΦ t ht).2.1] at h0
    apply D.isGradVector_unique ht x h0
    have hv := D.isGradVector_V ht (pickLift x)
    rwa [pi2_pickLift] at hv
  let MF : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) F (D.Φ t T x)
  have hF_V : MF (D.V t (pickLift (D.Φ t T x))) = D.V t (pickLift x) := by
    have h1 : (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun σ : ℝ => D.Φ t (-σ) x) 0 1 : E2) =
        MF ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) α 0 1 : E2)) :=
      congr_arg (fun L => L (1 : ℝ)) hchain2
    rw [hα_deriv, hneg_deriv] at h1
    exact h1.symm
  have hfin : (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ 0 1 : E2) =
      MF ((mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) (fun r => D.Φ t T (γ r)) 0 1 : E2)) :=
    congr_arg (fun L => L (1 : ℝ)) hchain1
  rw [hcol, map_smul, hF_V] at hfin
  exact hfin

private lemma Ψ_crit_fixed {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0) (s : ℝ) :
    D.Ψ t s c₀ = c₀ := by
  obtain ⟨_, _, L_V, _, _, hLV, _, _, hLip⟩ := D.uniform_bounds
  have hV0 : D.V t c₀ = 0 := (D.V_zero_iff ht c₀).mpr hc₀
  by_cases hs : 0 ≤ s
  · have hgr := ode_gronwall_E2 (V₁ := D.V t) (V₂ := D.V t) hs hLV le_rfl
      (fun τ _ => D.hasDerivAt_Ψ ht c₀ τ)
      (fun τ _ => by rw [hV0]; exact hasDerivAt_const τ c₀)
      (hLip t ht) (fun _ => by simp) s ⟨hs, le_rfl⟩
    have hle0 : ‖D.Ψ t s c₀ - c₀‖ ^ 2 ≤ 0 := by simpa [D.Ψ_zero] using hgr
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (D.Ψ t s c₀ - c₀)]) (norm_nonneg _)))
  · push Not at hs
    have hns : 0 ≤ -s := by linarith
    have hgr := ode_gronwall_E2 (V₁ := fun w => -D.V t w) (V₂ := fun w => -D.V t w) hns hLV le_rfl
      (fun τ _ => by
        have h := (D.hasDerivAt_Ψ ht c₀ (-τ)).scomp τ (hasDerivAt_neg τ)
        simpa [Function.comp_def] using h)
      (fun τ _ => by rw [hV0, neg_zero]; exact hasDerivAt_const τ c₀)
      (fun u w => by
        rw [show -D.V t u - -D.V t w = -(D.V t u - D.V t w) by abel, norm_neg]
        exact hLip t ht u w)
      (fun _ => by simp) (-s) ⟨hns, le_rfl⟩
    have hle0 : ‖D.Ψ t s c₀ - c₀‖ ^ 2 ≤ 0 := by simpa [D.Ψ_zero] using hgr
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (D.Ψ t s c₀ - c₀)]) (norm_nonneg _)))

/-- Trapping rectangle lemma for `W^s(pi2 c₀)` at an index-1 saddle `c₀`. -/
private lemma saddle_trap_stable {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0)
    (hsad : fxxRaw t (c₀ 0) (c₀ 1) * fyyRaw t (c₀ 0) (c₀ 1) < 0) :
    ∃ (lamP lamM α μ δ : ℝ) (P : E2 ≃L[ℝ] E2),
      0 < lamP ∧ 0 < lamM ∧ 0 < α ∧ α ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧
      4 * μ ≤ lamP ∧ 4 * μ ≤ lamM ∧
      (∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
        ‖(P.symm (D.V t (c₀ + P z₁)) - lin2 lamP 0 0 (-lamM) z₁) -
         (P.symm (D.V t (c₀ + P z₂)) - lin2 lamP 0 0 (-lamM) z₂)‖ ≤ μ * ‖z₁ - z₂‖) ∧
      (∀ w : E2, |P.symm (w - c₀) 0| < α * δ → |P.symm (w - c₀) 1| < δ →
        pi2 w ∈ stableManifold (D.Φ t) (pi2 c₀) →
        ∀ s ≤ 0, P.symm (D.Ψ t s w - c₀) ∈ boxDelta δ) := by
  obtain ⟨lamP, lamM, P, hlamP, hlamM, hdiag⟩ := D.saddle_diagonalize ht hc₀ hsad
  obtain ⟨aP, aM, r_q, haP, haM, hr_q, hquad⟩ := D.saddle_quad_bounds ht hc₀ hlamP hlamM hdiag
  let W : E2 → E2 := fun z => P.symm (D.V t (c₀ + P z))
  let Dlin : E2 →L[ℝ] E2 := lin2 lamP 0 0 (-lamM)
  have hW0 : W 0 = 0 := by simp [W, (D.V_zero_iff ht c₀).mpr hc₀]
  have hW_fd : ∀ z : E2, HasFDerivAt W
      (P.symm.toContinuousLinearMap.comp ((fderiv ℝ (D.V t) (c₀ + P z)).comp P.toContinuousLinearMap)) z := by
    intro z
    have h1 : HasFDerivAt (fun w : E2 => c₀ + P w) P.toContinuousLinearMap z :=
      P.hasFDerivAt.const_add c₀
    have h2 : HasFDerivAt (D.V t) (fderiv ℝ (D.V t) (c₀ + P z)) (c₀ + P z) :=
      (D.hasFDerivAt_V_at_t ht (c₀ + P z)).fderiv ▸ (D.hasFDerivAt_V_at_t ht (c₀ + P z))
    simpa [W, Function.comp_def] using P.symm.hasFDerivAt.comp z (h2.comp z h1)
  have hW_fd_cont : Continuous (fun z : E2 => fderiv ℝ W z) := by
    have hVt_fd_c : Continuous (fun w : E2 => fderiv ℝ (D.V t) w) := by
      have h := D.continuousOn_fderiv_V.comp
        ((continuous_const.prodMk continuous_id).continuousOn (s := Set.univ))
        (fun _ _ => ⟨ht, trivial⟩)
      exact continuousOn_univ.mp h
    have h1 : Continuous (fun z : E2 => fderiv ℝ (D.V t) (c₀ + P z)) :=
      hVt_fd_c.comp (continuous_const.add P.continuous)
    have h2 : Continuous (fun L : E2 →L[ℝ] E2 =>
        P.symm.toContinuousLinearMap.comp (L.comp P.toContinuousLinearMap)) :=
      ((ContinuousLinearMap.compL ℝ E2 E2 E2 P.symm.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ E2 E2 E2).flip P.toContinuousLinearMap)).continuous
    exact (h2.comp h1).congr fun z => (hW_fd z).fderiv.symm
  have hW_fd0 : fderiv ℝ W 0 = Dlin := by rw [(hW_fd 0).fderiv]; simpa [Dlin] using hdiag
  let α : ℝ := min 1 (Real.sqrt (aM / (8 * aP)))
  have hα_pos : 0 < α := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_sq : 2 * aP * α ^ 2 ≤ (1 / 4) * aM := by
    have hle : α ≤ Real.sqrt (aM / (8 * aP)) := min_le_right _ _
    have hsq : α ^ 2 ≤ aM / (8 * aP) := by
      calc α ^ 2 ≤ Real.sqrt (aM / (8 * aP)) ^ 2 := pow_le_pow_left₀ hα_pos.le hle 2
        _ = aM / (8 * aP) := Real.sq_sqrt (by positivity)
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * aP)
    have heq : 2 * aP * (aM / (8 * aP)) = (1 / 4) * aM := by field_simp [haP.ne']; ring
    linarith
  let μ : ℝ := min (min lamP lamM / 4) (lamP * α / 4)
  have hμ_pos : 0 < μ := by positivity
  have hμ_lamP : 4 * μ ≤ lamP := by linarith [min_le_left (min lamP lamM / 4) (lamP * α / 4), min_le_left lamP lamM]
  have hμ_lamM : 4 * μ ≤ lamM := by linarith [min_le_left (min lamP lamM / 4) (lamP * α / 4), min_le_right lamP lamM]
  have hμ_α : 4 * μ ≤ lamP * α := by linarith [min_le_right (min lamP lamM / 4) (lamP * α / 4)]
  obtain ⟨r_fd, hr_fd, hr_fd_bd⟩ := Metric.continuousAt_iff.mp (hW_fd_cont.continuousAt (x := 0)) μ hμ_pos
  let δ : ℝ := min r_q (r_fd / 2)
  have hδ : 0 < δ := lt_min hr_q (by positivity)
  have hLip : ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
      ‖(W z₁ - Dlin z₁) - (W z₂ - Dlin z₂)‖ ≤ μ * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hRd : ∀ z ∈ boxDelta δ, HasFDerivAt (fun w => W w - Dlin w) (fderiv ℝ W z - Dlin) z :=
      fun z _ => ((hW_fd z).fderiv ▸ (hW_fd z)).fun_sub Dlin.hasFDerivAt
    refine (convex_boxDelta δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hRd z hz).differentiableAt)
      (fun z hz => ?_) hz₂ hz₁
    rw [(hRd z hz).fderiv]
    have hnorm_lt : dist z 0 < r_fd := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h1 : (z 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
      have h2 : (z 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
      have h3 : (z 0) ^ 2 + (z 1) ^ 2 < r_fd ^ 2 := by
        have hδr : δ ≤ r_fd / 2 := min_le_right _ _
        nlinarith only [h1, h2, hδr, hδ, hr_fd]
      exact (Real.sqrt_lt' hr_fd).mpr h3
    have hbd := hr_fd_bd hnorm_lt
    rw [hW_fd0, dist_eq_norm] at hbd
    exact hbd.le
  refine ⟨lamP, lamM, α, μ, δ, P, hlamP, hlamM, hα_pos, hα_le1, hμ_pos, hδ, hμ_lamP, hμ_lamM, hLip, ?_⟩
  intro w hw0 hw1 hw_st
  let z : ℝ → E2 := fun τ => P.symm (D.Ψ t (-τ) w - c₀)
  have hz_d : ∀ τ : ℝ, HasDerivAt z (-W (z τ)) τ := by
    intro τ
    have h1 : HasDerivAt (fun σ => D.Ψ t (-σ) w) (-D.V t (D.Ψ t (-τ) w)) τ := by
      have h := (D.hasDerivAt_Ψ ht w (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using h
    have h2 := P.symm.hasFDerivAt.comp_hasDerivAt τ (h1.sub_const c₀)
    have heq : P.symm (-D.V t (D.Ψ t (-τ) w)) = -W (z τ) := by
      dsimp only [W, z]
      rw [map_neg, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    simpa [z, Function.comp_def, heq] using h2
  have hz_c : Continuous z := continuous_iff_continuousAt.mpr fun τ => (hz_d τ).continuousAt
  have hstay_R : ∀ τ ≥ 0, |z τ 0| ≤ α * δ ∧ |z τ 1| ≤ δ := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ (α * δ ≤ |z τ 0| ∨ δ ≤ |z τ 1|)}
    have hS_ne : S.Nonempty := by
      obtain ⟨τ, hτ0, hbad⟩ := hnot
      refine ⟨τ, hτ0, ?_⟩
      by_cases h0 : α * δ ≤ |z τ 0|
      · exact Or.inl h0
      · push Not at h0; exact Or.inr (hbad h0.le).le
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hz_c).abs).union
        (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hz_c).abs))
    have hS_bdd : BddBelow S := ⟨0, fun τ hτ => hτ.1⟩
    let τ₁ := sInf S
    have hτ₁_mem : τ₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ₁_pos : 0 < τ₁ := by
      rcases lt_or_eq_of_le hτ₁_mem.1 with h | h
      · exact h
      · exfalso
        have hz0 : z 0 = P.symm (w - c₀) := by simp [z, D.Ψ_zero]
        rcases hτ₁_mem.2 with h0 | h1
        · rw [← h, hz0] at h0; linarith
        · rw [← h, hz0] at h1; linarith
    have hlt_before : ∀ τ ∈ Set.Ico 0 τ₁, |z τ 0| < α * δ ∧ |z τ 1| < δ := by
      intro τ hτ
      by_contra hbad
      have hmem : τ ∈ S := by
        refine ⟨hτ.1, ?_⟩
        by_cases h0 : α * δ ≤ |z τ 0|
        · exact Or.inl h0
        · push Not at h0
          by_cases h1 : δ ≤ |z τ 1|
          · exact Or.inr h1
          · push Not at h1; exact absurd ⟨h0, h1⟩ hbad
      exact absurd (csInf_le hS_bdd hmem) (not_le.mpr hτ.2)
    have hle_τ₁ : |z τ₁ 0| ≤ α * δ ∧ |z τ₁ 1| ≤ δ := by
      have hlim : Filter.Tendsto (fun k : ℕ => τ₁ - τ₁ / ((k : ℝ) + 2)) Filter.atTop (nhds τ₁) := by
        have h1 : Filter.Tendsto (fun k : ℕ => τ₁ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two, div_eq_mul_inv] using this.const_mul τ₁
        simpa using tendsto_const_nhds.sub h1
      have hmem_k : ∀ k : ℕ, τ₁ - τ₁ / ((k : ℝ) + 2) ∈ Set.Ico 0 τ₁ := fun k => by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv : τ₁ / ((k : ℝ) + 2) ≤ τ₁ / 2 := div_le_div_of_nonneg_left hτ₁_pos.le (by norm_num) hk2
        exact ⟨by linarith, by linarith [div_pos hτ₁_pos (by linarith : (0 : ℝ) < (k : ℝ) + 2)]⟩
      constructor
      · exact le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hz_c).abs.tendsto τ₁).comp hlim)
          (Filter.Eventually.of_forall fun k => (hlt_before _ (hmem_k k)).1.le)
      · exact le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hz_c).abs.tendsto τ₁).comp hlim)
          (Filter.Eventually.of_forall fun k => (hlt_before _ (hmem_k k)).2.le)
    -- Rule out `|z τ₁ 0| = α * δ`: derivative of `(z τ 0)^2` is strictly negative at `τ₁`!
    have hu_lt : |z τ₁ 0| < α * δ := by
      by_contra hge
      have hu_eq : |z τ₁ 0| = α * δ := le_antisymm hle_τ₁.1 (le_of_not_gt hge)
      have hbox : z τ₁ ∈ boxDelta δ := ⟨hle_τ₁.1.trans (mul_le_of_le_one_left hδ.le hα_le1), hle_τ₁.2⟩
      have hR0 : |W (z τ₁) 0 - lamP * z τ₁ 0| ≤ μ * ‖z τ₁‖ := by
        have hL := hLip (z τ₁) hbox 0 ⟨by simp [hδ.le], by simp [hδ.le]⟩
        have h0 : W 0 - Dlin 0 = 0 := by simp [hW0]
        rw [h0, sub_zero, sub_zero] at hL
        have hc := abs_coord_le_norm (W (z τ₁) - Dlin (z τ₁)) 0
        simpa [Dlin, lin2_apply_0] using hc.trans hL
      have hnorm_le : ‖z τ₁‖ ≤ 2 * δ := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have h1 : (z τ₁ 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbox.1 2
        have h2 : (z τ₁ 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbox.2 2
        exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
      have hd0 : HasDerivAt (fun τ => (z τ 0) ^ 2) (2 * z τ₁ 0 * (-W (z τ₁) 0)) τ₁ := by
        have h1 : HasDerivAt (fun τ => z τ 0) (-W (z τ₁) 0) τ₁ := by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ₁ (hz_d τ₁)
        have h2 := h1.fun_mul h1
        have hfn : (fun τ => z τ 0 * z τ 0) = fun τ => (z τ 0) ^ 2 := by funext τ; ring
        have hval : (-W (z τ₁) 0) * z τ₁ 0 + z τ₁ 0 * (-W (z τ₁) 0) = 2 * z τ₁ 0 * (-W (z τ₁) 0) := by ring
        rw [hfn, hval] at h2; exact h2
      have hneg : 2 * z τ₁ 0 * (-W (z τ₁) 0) < 0 := by
        have hprod : |z τ₁ 0 * (W (z τ₁) 0 - lamP * z τ₁ 0)| ≤ (lamP / 2) * (α * δ) ^ 2 := by
          rw [abs_mul, hu_eq]
          calc α * δ * |W (z τ₁) 0 - lamP * z τ₁ 0|
              ≤ α * δ * (μ * (2 * δ)) :=
                mul_le_mul_of_nonneg_left (hR0.trans (mul_le_mul_of_nonneg_left hnorm_le hμ_pos.le)) (by positivity)
            _ = (2 * μ) * (α * δ ^ 2) := by ring
            _ ≤ (lamP * α / 2) * (α * δ ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith [hμ_α]) (by positivity)
            _ = (lamP / 2) * (α * δ) ^ 2 := by ring
        have hu2 : (z τ₁ 0) ^ 2 = (α * δ) ^ 2 := by rw [← sq_abs, hu_eq]
        have hlo := (abs_le.mp hprod).1
        have hexp : z τ₁ 0 * (W (z τ₁) 0 - lamP * z τ₁ 0) = z τ₁ 0 * W (z τ₁) 0 - lamP * (z τ₁ 0) ^ 2 := by ring
        have hpos : 0 < lamP * (α * δ) ^ 2 := by positivity
        rw [hexp, hu2] at hlo
        linarith only [hlo, hpos]
      -- Derivative `< 0` at `τ₁` means for `τ < τ₁` close to `τ₁`, `(z τ 0)^2 > (z τ₁ 0)^2 = (α * δ)^2`!
      have hsl := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd0)
        (-(2 * z τ₁ 0 * (-W (z τ₁) 0))) (by linarith)
      obtain ⟨η, hη, hη_bd⟩ := hsl
      let τ := τ₁ - min (τ₁ / 2) (η / 2)
      have hτ_lt : τ < τ₁ := by dsimp only [τ]; linarith [lt_min (half_pos hτ₁_pos) (half_pos hη)]
      have hτ_nn : 0 ≤ τ := by dsimp only [τ]; linarith [min_le_left (τ₁ / 2) (η / 2)]
      have hdist : dist τ τ₁ < η := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp only [τ]; linarith [min_le_right (τ₁ / 2) (η / 2)]
      have hlt := hη_bd (show τ ∈ ({τ₁}ᶜ : Set ℝ) by simp [hτ_lt.ne]) hdist
      rw [Real.dist_eq, slope_def_field] at hlt
      have hneg_sl : ((z τ 0) ^ 2 - (z τ₁ 0) ^ 2) / (τ - τ₁) < 0 := by linarith [(abs_lt.mp hlt).2]
      have hgt_sq : (z τ₁ 0) ^ 2 < (z τ 0) ^ 2 := by
        have := (div_neg_iff.mp hneg_sl).resolve_right (fun h => by linarith [h.2])
        linarith [this.1]
      have hbef := (hlt_before τ ⟨hτ_nn, hτ_lt⟩).1
      have hlt_sq : (z τ 0) ^ 2 < (α * δ) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hbef (abs_nonneg _) two_ne_zero
      have hu2 : (z τ₁ 0) ^ 2 = (α * δ) ^ 2 := by rw [← sq_abs, hu_eq]
      linarith
    -- Therefore `|z τ₁ 1| = δ`!
    have hv_eq : |z τ₁ 1| = δ :=
      le_antisymm hle_τ₁.2 (hτ₁_mem.2.resolve_left (not_le.mpr hu_lt))
    -- Quadratic upper bound at `z τ₁` gives `fE2 t (D.Ψ t (-τ₁) w) ≤ fE2 t c₀ - (1/4) * aM * δ^2`!
    have hbox_rq : z τ₁ ∈ boxDelta r_q :=
      ⟨(hle_τ₁.1.trans (mul_le_of_le_one_left hδ.le hα_le1)).trans (min_le_left _ _),
       hle_τ₁.2.trans (min_le_left _ _)⟩
    have hq_up := (hquad (z τ₁) hbox_rq).2
    have hP_z : c₀ + P (z τ₁) = D.Ψ t (-τ₁) w := by
      dsimp only [z]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    rw [hP_z] at hq_up
    have hu2_le : (z τ₁ 0) ^ 2 ≤ (α * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle_τ₁.1 2
    have hv2_eq : (z τ₁ 1) ^ 2 = δ ^ 2 := by rw [← sq_abs, hv_eq]
    have hf_drop : fE2 t (D.Ψ t (-τ₁) w) ≤ fE2 t c₀ - (1 / 4) * aM * δ ^ 2 := by
      have h1 : 2 * aP * (z τ₁ 0) ^ 2 ≤ 2 * aP * (α * δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hu2_le (by positivity)
      have h2 : 2 * aP * (α * δ) ^ 2 ≤ (1 / 4) * aM * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hα_sq (sq_nonneg δ); linarith only [this]
      rw [hv2_eq] at hq_up
      linarith only [hq_up, h1, h2]
    -- Monotonicity of `fE2 t` along `Ψ` contradicts `D.Φ t τ (pi2 w) → pi2 c₀`!
    have hf_lim : Filter.Tendsto (fun τ => fTorus t (D.Φ t τ (pi2 w))) Filter.atTop (nhds (fTorus t (pi2 c₀))) :=
      (((isMorse_fTorus ht).1.continuous).tendsto (pi2 c₀)).comp hw_st
    have hle_ev : ∀ τ ≥ τ₁, fTorus t (D.Φ t τ (pi2 w)) ≤ fE2 t c₀ - (1 / 4) * aM * δ ^ 2 := by
      intro τ hτ
      have hpi := D.pi2_Ψ ht w (-τ)
      rw [neg_neg] at hpi
      rw [← hpi, fTorus_pi2]
      exact (D.fE2_Ψ_mono ht w (by linarith : -τ ≤ -τ₁)).trans hf_drop
    have hlim_le := le_of_tendsto hf_lim (Filter.eventually_atTop.mpr ⟨τ₁, hle_ev⟩)
    rw [fTorus_pi2] at hlim_le
    change fE2 t c₀ ≤ fE2 t c₀ - (1 / 4) * aM * δ ^ 2 at hlim_le
    have hpos_drop : 0 < (1 / 4) * aM * δ ^ 2 := by positivity
    linarith only [hlim_le, hpos_drop]
  intro s hs
  have h := hstay_R (-s) (by linarith)
  dsimp only [z] at h
  rw [neg_neg] at h
  exact ⟨h.1.trans (mul_le_of_le_one_left hδ.le hα_le1), h.2⟩

/-- At any index-1 saddle `c₀`, for any point `x ∈ W^s(pi2 c₀) \ {pi2 c₀}`, the tangent submodule
`tangentSubmodule 2 (W^s(pi2 c₀)) x` is contained in the 1D line `ℝ ∙ V(x)`. -/
private lemma tangentSubmodule_stable_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0)
    (hsad : fxxRaw t (c₀ 0) (c₀ 1) * fyyRaw t (c₀ 0) (c₀ 1) < 0)
    {x : Torus2} (hx : x ∈ stableManifold (D.Φ t) (pi2 c₀)) (hne : x ≠ pi2 c₀) :
    tangentSubmodule 2 (stableManifold (D.Φ t) (pi2 c₀)) x ≤
      Submodule.span ℝ {(D.V t (pickLift x) : TangentSpace (𝓡 2) x)} := by
  obtain ⟨lamP, lamM, α, μ, δ, P, hlamP, _, hα_pos, hα_le1, hμ_pos, hδ, hμ_lamP, hμ_lamM, hLip, htrap_rect⟩ :=
    D.saddle_trap_stable ht hc₀ hsad
  let W : E2 → E2 := fun z => P.symm (D.V t (c₀ + P z))
  let Dlin : E2 →L[ℝ] E2 := lin2 lamP 0 0 (-lamM)
  have hW0 : W 0 = 0 := by simp [W, (D.V_zero_iff ht c₀).mpr hc₀]
  -- Pick `T ≥ 0` so `D.Φ t T x` has a lift `y₀` strictly inside `U_R` (`|u| < α*δ`, `|v| < δ`)!
  let r_ch : ℝ := min (Real.pi / 4) (min (α * δ) δ / (2 * (‖P.symm.toContinuousLinearMap‖ + 1)))
  have hr_ch : 0 < r_ch := lt_min (by positivity) (by positivity)
  have hopen_U : IsOpen (pi2 '' Metric.ball c₀ r_ch) := by
    have hsub : Metric.ball c₀ r_ch ⊆ (boxChart c₀).target := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h0 : |w 0 - c₀ 0| < Real.pi / 2 :=
        ((abs_coord_le_norm (w - c₀) 0).trans_lt hw).trans_le ((min_le_left _ _).trans (by linarith [Real.pi_pos]))
      have h1 : |w 1 - c₀ 1| < Real.pi / 2 :=
        ((abs_coord_le_norm (w - c₀) 1).trans_lt hw).trans_le ((min_le_left _ _).trans (by linarith [Real.pi_pos]))
      exact ⟨h0, h1⟩
    have himg : pi2 '' Metric.ball c₀ r_ch = (boxChart c₀).source ∩ (boxChart c₀) ⁻¹' Metric.ball c₀ r_ch := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwt := hsub hw
        refine ⟨(boxChart c₀).map_target hwt, ?_⟩
        change (boxChart c₀) ((boxChart c₀).symm w) ∈ Metric.ball c₀ r_ch
        rw [(boxChart c₀).right_inv hwt]; exact hw
      · rintro ⟨hp, hmem⟩
        exact ⟨(boxChart c₀) p, hmem, (boxChart c₀).left_inv hp⟩
    rw [himg]
    exact (boxChart c₀).continuousOn_toFun.isOpen_inter_preimage (boxChart c₀).open_source Metric.isOpen_ball
  have hc₀_in : pi2 c₀ ∈ pi2 '' Metric.ball c₀ r_ch := ⟨c₀, Metric.mem_ball_self hr_ch, rfl⟩
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp (hx (hopen_U.mem_nhds hc₀_in))
  let T := max 0 T0
  obtain ⟨y₀, hy₀_ball, hy₀_pi⟩ := hT0 T (le_max_right 0 T0)
  have hy₀_norm : ‖y₀ - c₀‖ < r_ch := by simpa [Metric.mem_ball, dist_eq_norm] using hy₀_ball
  have hy₀_in_R : |P.symm (y₀ - c₀) 0| < α * δ ∧ |P.symm (y₀ - c₀) 1| < δ := by
    have hPn : ‖P.symm (y₀ - c₀)‖ < min (α * δ) δ := by
      calc ‖P.symm (y₀ - c₀)‖ ≤ ‖P.symm.toContinuousLinearMap‖ * ‖y₀ - c₀‖ :=
            P.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖P.symm.toContinuousLinearMap‖ * r_ch :=
            mul_le_mul_of_nonneg_left hy₀_norm.le (norm_nonneg _)
        _ < (‖P.symm.toContinuousLinearMap‖ + 1) * (min (α * δ) δ / (2 * (‖P.symm.toContinuousLinearMap‖ + 1))) := by
            have hle : r_ch ≤ min (α * δ) δ / (2 * (‖P.symm.toContinuousLinearMap‖ + 1)) := min_le_right _ _
            have hpos : 0 < min (α * δ) δ / (2 * (‖P.symm.toContinuousLinearMap‖ + 1)) := by positivity
            nlinarith only [hle, hpos, norm_nonneg P.symm.toContinuousLinearMap]
        _ = min (α * δ) δ / 2 := by
            have hden : ‖P.symm.toContinuousLinearMap‖ + 1 ≠ 0 := by positivity
            field_simp [hden]
        _ < min (α * δ) δ := half_lt_self (lt_min (mul_pos hα_pos hδ) hδ)
    exact ⟨(abs_coord_le_norm _ 0).trans_lt (hPn.trans_le (min_le_left _ _)),
           (abs_coord_le_norm _ 1).trans_lt (hPn.trans_le (min_le_right _ _))⟩
  have hy₀_st : pi2 y₀ ∈ stableManifold (D.Φ t) (pi2 c₀) := by
    rw [hy₀_pi]
    have hshift : Filter.Tendsto (fun s : ℝ => s + T) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop T Filter.tendsto_id
    refine (hx.comp hshift).congr fun s => ?_
    exact (D.hΦ t ht).2.2.1 s T x
  have hy₀_ne : y₀ ≠ c₀ := by
    intro heq
    have hΦT : D.Φ t T x = pi2 c₀ := hy₀_pi.symm.trans (congr_arg pi2 heq)
    have hx_eq : x = pi2 c₀ := by
      have hfix : ∀ s : ℝ, D.Φ t s (pi2 c₀) = pi2 c₀ := fun s => by
        have h1 := D.pi2_Ψ ht c₀ (-s)
        rw [neg_neg, D.Ψ_crit_fixed ht hc₀ (-s)] at h1
        exact h1.symm
      calc x = D.Φ t 0 x := ((D.hΦ t ht).2.1 x).symm
        _ = D.Φ t (-T + T) x := by ring_nf
        _ = D.Φ t (-T) (D.Φ t T x) := (D.hΦ t ht).2.2.1 (-T) T x
        _ = D.Φ t (-T) (pi2 c₀) := by rw [hΦT]
        _ = pi2 c₀ := hfix (-T)
    exact hne hx_eq
  -- Cone gives `|P.symm (y₀ - c₀) 1| ≤ |P.symm (y₀ - c₀) 0|`, so `u(y₀) ≠ 0` and `u'(y₀) ≠ 0`
  have hcone_y₀ : |P.symm (y₀ - c₀) 1| ≤ |P.symm (y₀ - c₀) 0| := by
    have h := cone_lyapunov_stable hδ hμ_pos hμ_lamP hμ_lamM hLip
      (z₁ := fun s => P.symm (D.Ψ t s y₀ - c₀)) (z₂ := fun _ => 0)
      (fun s _ => by
        have h1 := P.symm.hasFDerivAt.comp_hasDerivAt s ((D.hasDerivAt_Ψ ht y₀ s).sub_const c₀)
        have heq : P.symm (D.V t (D.Ψ t s y₀)) = W (P.symm (D.Ψ t s y₀ - c₀)) := by
          dsimp only [W]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
        simpa [Function.comp_def, heq] using h1)
      (fun s _ => by change HasDerivAt (fun _ => (0 : E2)) (W 0) s; rw [hW0]; exact hasDerivAt_const s (0 : E2))
      (htrap_rect y₀ hy₀_in_R.1 hy₀_in_R.2 hy₀_st)
      (fun _ _ => ⟨by simp [hδ.le], by simp [hδ.le]⟩)
    simpa [D.Ψ_zero] using h
  have hy₀_u_ne : P.symm (y₀ - c₀) 0 ≠ 0 := by
    intro hu0
    have hv0 : P.symm (y₀ - c₀) 1 = 0 := by
      rw [hu0, abs_zero] at hcone_y₀
      exact abs_eq_zero.mp (le_antisymm hcone_y₀ (abs_nonneg _))
    have hzero : P.symm (y₀ - c₀) = 0 := by
      ext i; fin_cases i
      · exact hu0
      · exact hv0
    have hsub : y₀ - c₀ = 0 := by
      have := congr_arg P hzero; simpa using this
    exact hy₀_ne (sub_eq_zero.mp hsub)
  let ℓ : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp P.symm.toContinuousLinearMap
  let u_y : ℝ → ℝ := fun σ => ℓ (D.Ψ t σ y₀ - c₀)
  have hu_y_d : ∀ σ : ℝ, HasDerivAt u_y (W (P.symm (D.Ψ t σ y₀ - c₀)) 0) σ := by
    intro σ
    have h1 := ℓ.hasFDerivAt.comp_hasDerivAt σ ((D.hasDerivAt_Ψ ht y₀ σ).sub_const c₀)
    have heq : ℓ (D.V t (D.Ψ t σ y₀)) = W (P.symm (D.Ψ t σ y₀ - c₀)) 0 := by
      dsimp only [ℓ, W]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, proj0_apply]
    simpa [u_y, Function.comp_def, heq] using h1
  have hℓV_eq : ℓ (D.V t y₀) = W (P.symm (y₀ - c₀)) 0 := by
    dsimp only [ℓ, W]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, proj0_apply]
  have hℓV_ne : ℓ (D.V t y₀) ≠ 0 := by
    rw [hℓV_eq]
    let z₀ := P.symm (y₀ - c₀)
    have hz₀_box : z₀ ∈ boxDelta δ :=
      ⟨hy₀_in_R.1.le.trans (mul_le_of_le_one_left hδ.le hα_le1), hy₀_in_R.2.le⟩
    have hR0 : |W z₀ 0 - lamP * z₀ 0| ≤ μ * ‖z₀‖ := by
      have hL := hLip z₀ hz₀_box 0 ⟨by simp [hδ.le], by simp [hδ.le]⟩
      have h0 : W 0 - Dlin 0 = 0 := by simp [hW0]
      rw [h0, sub_zero, sub_zero] at hL
      have hc := abs_coord_le_norm (W z₀ - Dlin z₀) 0
      simpa [Dlin, lin2_apply_0] using hc.trans hL
    have hnorm_le : ‖z₀‖ ≤ 2 * |z₀ 0| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hsq1 : (z₀ 1) ^ 2 ≤ (z₀ 0) ^ 2 := by
        rw [← sq_abs (z₀ 1), ← sq_abs (z₀ 0)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcone_y₀ 2
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_abs (z₀ 0)])
    have hR0_le : |W z₀ 0 - lamP * z₀ 0| ≤ (lamP / 2) * |z₀ 0| := by
      calc |W z₀ 0 - lamP * z₀ 0| ≤ μ * (2 * |z₀ 0|) :=
            hR0.trans (mul_le_mul_of_nonneg_left hnorm_le hμ_pos.le)
        _ ≤ (lamP / 2) * |z₀ 0| := by nlinarith [abs_nonneg (z₀ 0)]
    intro hzero
    rw [hzero, zero_sub, abs_neg, abs_mul, abs_of_pos hlamP] at hR0_le
    have hpos : 0 < |z₀ 0| := abs_pos.mpr hy₀_u_ne
    nlinarith
  -- Choose `η₁ > 0` so on `[-η₁, η₁]`, `Ψ t σ y₀ ∈ U_R` and `u_y'` keeps constant sign with `|u_y'| ≥ c_sl`
  let c_sl := |ℓ (D.V t y₀)| / 2
  have hc_sl : 0 < c_sl := by positivity
  have hΨ_c : Continuous (fun σ => D.Ψ t σ y₀) :=
    continuous_iff_continuousAt.mpr fun σ => (D.hasDerivAt_Ψ ht y₀ σ).continuousAt
  have hW_c : Continuous W :=
    P.symm.continuous.comp ((D.V_continuous_at_t ht).comp (continuous_const.add P.continuous))
  have hopen_R : IsOpen {σ : ℝ | |P.symm (D.Ψ t σ y₀ - c₀) 0| < α * δ ∧ |P.symm (D.Ψ t σ y₀ - c₀) 1| < δ} :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (P.symm.continuous.comp (hΨ_c.sub continuous_const))).abs continuous_const).inter
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (P.symm.continuous.comp (hΨ_c.sub continuous_const))).abs continuous_const)
  have hopen_sl : IsOpen {σ : ℝ | |W (P.symm (D.Ψ t σ y₀ - c₀)) 0 - ℓ (D.V t y₀)| < c_sl} :=
    isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (hW_c.comp (P.symm.continuous.comp (hΨ_c.sub continuous_const)))).sub continuous_const).abs) continuous_const
  have h0_mem : (0 : ℝ) ∈ {σ : ℝ | |P.symm (D.Ψ t σ y₀ - c₀) 0| < α * δ ∧ |P.symm (D.Ψ t σ y₀ - c₀) 1| < δ} ∩
      {σ : ℝ | |W (P.symm (D.Ψ t σ y₀ - c₀)) 0 - ℓ (D.V t y₀)| < c_sl} := by
    refine ⟨by simpa [D.Ψ_zero] using hy₀_in_R, ?_⟩
    simp [D.Ψ_zero, hℓV_eq, hc_sl]
  obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.isOpen_iff.mp (hopen_R.inter hopen_sl) 0 h0_mem
  let η₁ := η₀ / 2
  have hη₁ : 0 < η₁ := half_pos hη₀
  have hIcc_prop : ∀ σ ∈ Set.Icc (-η₁) η₁,
      (|P.symm (D.Ψ t σ y₀ - c₀) 0| < α * δ ∧ |P.symm (D.Ψ t σ y₀ - c₀) 1| < δ) ∧
      |W (P.symm (D.Ψ t σ y₀ - c₀)) 0 - ℓ (D.V t y₀)| < c_sl := fun σ hσ =>
    hη₀_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp only [η₁] at hσ; constructor <;> linarith [hσ.1, hσ.2, hη₀])
  -- Establish 1D lower Lipschitz bound and IVT surjectivity of `u_y` on `[-η₁, η₁]`
  have hu_y_lb : ∀ σ ∈ Set.Icc (-η₁) η₁, c_sl * |σ| ≤ |u_y σ - u_y 0| := by
    intro σ hσ
    rcases lt_or_gt_of_ne hℓV_ne with hneg | hpos
    · have hd_le : ∀ τ ∈ Set.Icc (-η₁) η₁, W (P.symm (D.Ψ t τ y₀ - c₀)) 0 ≤ -c_sl := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).2
        have habs : |ℓ (D.V t y₀)| = -ℓ (D.V t y₀) := abs_of_neg hneg
        dsimp only [c_sl] at h ⊢; linarith
      have hanti : AntitoneOn (fun τ => u_y τ + c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hu_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hu_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hu_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_le τ (interior_subset hτ); linarith)
      by_cases h0 : 0 ≤ σ
      · have hle := hanti ⟨by linarith, hη₁.le⟩ hσ h0
        dsimp only at hle; rw [mul_zero, add_zero] at hle
        rw [abs_of_nonneg h0, abs_of_nonpos (by nlinarith)]; linarith
      · push Not at h0
        have hle := hanti hσ ⟨by linarith, hη₁.le⟩ h0.le
        dsimp only at hle; rw [mul_zero, add_zero] at hle
        rw [abs_of_neg h0, abs_of_nonneg (by nlinarith)]; linarith
    · have hd_ge : ∀ τ ∈ Set.Icc (-η₁) η₁, c_sl ≤ W (P.symm (D.Ψ t τ y₀ - c₀)) 0 := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).1
        have habs : |ℓ (D.V t y₀)| = ℓ (D.V t y₀) := abs_of_pos hpos
        dsimp only [c_sl] at h ⊢; linarith
      have hmono : MonotoneOn (fun τ => u_y τ - c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hu_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hu_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hu_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_ge τ (interior_subset hτ); linarith)
      by_cases h0 : 0 ≤ σ
      · have hle := hmono ⟨by linarith, hη₁.le⟩ hσ h0
        dsimp only at hle; rw [mul_zero, sub_zero] at hle
        rw [abs_of_nonneg h0, abs_of_nonneg (by nlinarith)]; linarith
      · push Not at h0
        have hle := hmono hσ ⟨by linarith, hη₁.le⟩ h0.le
        dsimp only at hle; rw [mul_zero, sub_zero] at hle
        rw [abs_of_neg h0, abs_of_nonpos (by nlinarith)]; linarith
  have hu_y_surj : ∀ y : ℝ, |y - u_y 0| < c_sl * η₁ → ∃ σ ∈ Set.Icc (-η₁) η₁, u_y σ = y := by
    intro y hy
    have hu_c : ContinuousOn u_y (Set.Icc (-η₁) η₁) :=
      fun τ _ => (hu_y_d τ).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hℓV_ne with hneg | hpos
    · have hd_le : ∀ τ ∈ Set.Icc (-η₁) η₁, W (P.symm (D.Ψ t τ y₀ - c₀)) 0 ≤ -c_sl := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).2
        have habs : |ℓ (D.V t y₀)| = -ℓ (D.V t y₀) := abs_of_neg hneg
        dsimp only [c_sl] at h ⊢; linarith
      have hanti : AntitoneOn (fun τ => u_y τ + c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hu_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hu_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hu_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_le τ (interior_subset hτ); linarith)
      have hhi : u_y η₁ ≤ u_y 0 - c_sl * η₁ := by
        have h := hanti ⟨by linarith, hη₁.le⟩ ⟨by linarith, le_rfl⟩ hη₁.le
        dsimp only at h; linarith
      have hlo : u_y 0 + c_sl * η₁ ≤ u_y (-η₁) := by
        have h := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, hη₁.le⟩ (by linarith)
        dsimp only at h; linarith
      have hmem : y ∈ Set.Icc (u_y η₁) (u_y (-η₁)) := by
        have hab := abs_lt.mp hy; constructor <;> linarith
      exact intermediate_value_Icc' (by linarith : -η₁ ≤ η₁) hu_c hmem
    · have hd_ge : ∀ τ ∈ Set.Icc (-η₁) η₁, c_sl ≤ W (P.symm (D.Ψ t τ y₀ - c₀)) 0 := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).1
        have habs : |ℓ (D.V t y₀)| = ℓ (D.V t y₀) := abs_of_pos hpos
        dsimp only [c_sl] at h ⊢; linarith
      have hmono : MonotoneOn (fun τ => u_y τ - c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hu_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hu_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hu_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_ge τ (interior_subset hτ); linarith)
      have hhi : u_y 0 + c_sl * η₁ ≤ u_y η₁ := by
        have h := hmono ⟨by linarith, hη₁.le⟩ ⟨by linarith, le_rfl⟩ hη₁.le
        dsimp only at h; linarith
      have hlo : u_y (-η₁) ≤ u_y 0 - c_sl * η₁ := by
        have h := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, hη₁.le⟩ (by linarith)
        dsimp only at h; linarith
      have hmem : y ∈ Set.Icc (u_y (-η₁)) (u_y η₁) := by
        have hab := abs_lt.mp hy; constructor <;> linarith
      exact intermediate_value_Icc (by linarith : -η₁ ≤ η₁) hu_c hmem
  -- Now prove `tangentSubmodule ≤ span {V(x)}`!
  refine Submodule.span_le.mpr ?_
  rintro v ⟨γ, hγ_sm, ⟨ε, hε, hγ_in⟩, hγ0, hγ_v⟩
  let γ₁ : ℝ → Torus2 := fun r => D.Φ t T (γ r)
  have hγ₁_sm : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 2) (⊤ : ℕ∞) γ₁ :=
    (D.hΦ t ht).1.comp (contMDiff_const.prodMk hγ_sm)
  have hγ₁0 : γ₁ 0 = pi2 y₀ := by dsimp only [γ₁]; rw [hγ0, hy₀_pi]
  have hγ₁_in : ∀ r ∈ Set.Ioo (-ε) ε, γ₁ r ∈ stableManifold (D.Φ t) (pi2 c₀) := by
    intro r hr
    have hshift : Filter.Tendsto (fun s : ℝ => s + T) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop T Filter.tendsto_id
    refine ((hγ_in r hr).comp hshift).congr fun s => ?_
    exact (D.hΦ t ht).2.2.1 s T (γ r)
  let gLift : ℝ → E2 := fun r => chartAt E2 (pi2 y₀) (γ₁ r) + (y₀ - chartAt E2 (pi2 y₀) (pi2 y₀))
  obtain ⟨hgLift0, hgLift_pi, hgLift_d⟩ := hasDerivAt_curve_lift hγ₁_sm hγ₁0
  change gLift 0 = y₀ at hgLift0
  change ∀ᶠ r in nhds (0 : ℝ), pi2 (gLift r) = γ₁ r at hgLift_pi
  change HasDerivAt gLift (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ₁ 0 1) 0 at hgLift_d
  have hgLift_c : ContinuousAt gLift 0 := hgLift_d.continuousAt
  have hev_all : ∀ᶠ r in nhds (0 : ℝ),
      pi2 (gLift r) = γ₁ r ∧ r ∈ Set.Ioo (-ε) ε ∧
      (|P.symm (gLift r - c₀) 0| < α * δ ∧ |P.symm (gLift r - c₀) 1| < δ) ∧
      |ℓ (gLift r - c₀) - u_y 0| < c_sl * η₁ := by
    have h1 : ∀ᶠ r in nhds (0 : ℝ), r ∈ Set.Ioo (-ε) ε :=
      isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
    have h2 : ∀ᶠ r in nhds (0 : ℝ), |P.symm (gLift r - c₀) 0| < α * δ := by
      have hc : ContinuousAt (fun r => |P.symm (gLift r - c₀) 0|) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (P.symm.continuous.comp (continuous_id.sub continuous_const))).abs.continuousAt.comp hgLift_c
      exact hc.eventually (isOpen_Iio.mem_nhds (by simpa [hgLift0] using hy₀_in_R.1))
    have h3 : ∀ᶠ r in nhds (0 : ℝ), |P.symm (gLift r - c₀) 1| < δ := by
      have hc : ContinuousAt (fun r => |P.symm (gLift r - c₀) 1|) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (P.symm.continuous.comp (continuous_id.sub continuous_const))).abs.continuousAt.comp hgLift_c
      exact hc.eventually (isOpen_Iio.mem_nhds (by simpa [hgLift0] using hy₀_in_R.2))
    have h4 : ∀ᶠ r in nhds (0 : ℝ), |ℓ (gLift r - c₀) - u_y 0| < c_sl * η₁ := by
      have hc : ContinuousAt (fun r => |ℓ (gLift r - c₀) - u_y 0|) 0 :=
        ((ℓ.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const).abs.continuousAt.comp hgLift_c
      exact hc.eventually (isOpen_Iio.mem_nhds (by dsimp only; rw [hgLift0]; simp only [u_y, D.Ψ_zero, sub_self, abs_zero]; exact mul_pos hc_sl hη₁))
    filter_upwards [hgLift_pi, h1, h2, h3, h4] with r hp hI hR0 hR1 hU
    exact ⟨hp, hI, ⟨hR0, hR1⟩, hU⟩
  -- Define `σ : ℝ → ℝ` via IVT surjectivity
  let σ : ℝ → ℝ := fun r =>
    if h : |ℓ (gLift r - c₀) - u_y 0| < c_sl * η₁ then (hu_y_surj (ℓ (gLift r - c₀)) h).choose else 0
  have hσ_eq : ∀ᶠ r in nhds (0 : ℝ), gLift r = D.Ψ t (σ r) y₀ := by
    filter_upwards [hev_all] with r ⟨hpi, hI, ⟨hR0, hR1⟩, hU⟩
    have hσ_spec : σ r ∈ Set.Icc (-η₁) η₁ ∧ u_y (σ r) = ℓ (gLift r - c₀) := by
      dsimp only [σ]; rw [dif_pos hU]
      exact (hu_y_surj (ℓ (gLift r - c₀)) hU).choose_spec
    have hbox1 : ∀ s ≤ 0, P.symm (D.Ψ t s (gLift r) - c₀) ∈ boxDelta δ :=
      htrap_rect (gLift r) hR0 hR1 (by rw [hpi]; exact hγ₁_in r hI)
    have hσ_st : pi2 (D.Ψ t (σ r) y₀) ∈ stableManifold (D.Φ t) (pi2 c₀) := by
      rw [D.pi2_Ψ ht y₀ (σ r)]
      have hshift : Filter.Tendsto (fun s : ℝ => s - σ r) Filter.atTop Filter.atTop := by
        simpa [sub_eq_add_neg] using Filter.tendsto_atTop_add_const_right Filter.atTop (-(σ r)) Filter.tendsto_id
      refine (hy₀_st.comp hshift).congr fun s => ?_
      dsimp only [Function.comp_def]; rw [← (D.hΦ t ht).2.2.1, sub_eq_add_neg]
    have hbox2 : ∀ s ≤ 0, P.symm (D.Ψ t s (D.Ψ t (σ r) y₀) - c₀) ∈ boxDelta δ :=
      htrap_rect (D.Ψ t (σ r) y₀) (hIcc_prop (σ r) hσ_spec.1).1.1 (hIcc_prop (σ r) hσ_spec.1).1.2 hσ_st
    have hcone := cone_lyapunov_stable hδ hμ_pos hμ_lamP hμ_lamM hLip
      (z₁ := fun s => P.symm (D.Ψ t s (gLift r) - c₀))
      (z₂ := fun s => P.symm (D.Ψ t s (D.Ψ t (σ r) y₀) - c₀))
      (fun s _ => by
        have h1 := P.symm.hasFDerivAt.comp_hasDerivAt s ((D.hasDerivAt_Ψ ht (gLift r) s).sub_const c₀)
        have heq : P.symm (D.V t (D.Ψ t s (gLift r))) = W (P.symm (D.Ψ t s (gLift r) - c₀)) := by
          dsimp only [W]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
        simpa [Function.comp_def, heq] using h1)
      (fun s _ => by
        have h1 := P.symm.hasFDerivAt.comp_hasDerivAt s ((D.hasDerivAt_Ψ ht (D.Ψ t (σ r) y₀) s).sub_const c₀)
        have heq : P.symm (D.V t (D.Ψ t s (D.Ψ t (σ r) y₀))) = W (P.symm (D.Ψ t s (D.Ψ t (σ r) y₀) - c₀)) := by
          dsimp only [W]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
        simpa [Function.comp_def, heq] using h1)
      hbox1 hbox2
    simp only [D.Ψ_zero] at hcone
    have h0eq : P.symm (gLift r - c₀) 0 = P.symm (D.Ψ t (σ r) y₀ - c₀) 0 := hσ_spec.2.symm
    have h1eq : P.symm (gLift r - c₀) 1 = P.symm (D.Ψ t (σ r) y₀ - c₀) 1 := by
      rw [h0eq, sub_self, abs_zero] at hcone
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hcone (abs_nonneg _)))
    have hPeq : P.symm (gLift r - c₀) = P.symm (D.Ψ t (σ r) y₀ - c₀) := by
      ext i; fin_cases i <;> assumption
    have hsub := P.symm.injective hPeq
    exact sub_left_inj.mp hsub
  have hσ_lim : Filter.Tendsto σ (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ρ hρ
    have hc : ContinuousAt (fun r => |ℓ (gLift r - c₀) - u_y 0|) 0 :=
      ((ℓ.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const).abs.continuousAt.comp hgLift_c
    have hev_sm : ∀ᶠ r in nhds (0 : ℝ), |ℓ (gLift r - c₀) - u_y 0| < c_sl * ρ :=
      hc.eventually (isOpen_Iio.mem_nhds (by dsimp only; rw [hgLift0]; simp only [u_y, D.Ψ_zero, sub_self, abs_zero]; exact mul_pos hc_sl hρ))
    filter_upwards [hev_all, hev_sm] with r ⟨_, _, _, hU⟩ hsm
    have hσ_spec : σ r ∈ Set.Icc (-η₁) η₁ ∧ u_y (σ r) = ℓ (gLift r - c₀) := by
      dsimp only [σ]; rw [dif_pos hU]
      exact (hu_y_surj (ℓ (gLift r - c₀)) hU).choose_spec
    have hlb := hu_y_lb (σ r) hσ_spec.1
    rw [hσ_spec.2] at hlb
    rw [Real.dist_eq, sub_zero]
    have : c_sl * |σ r| < c_sl * ρ := hlb.trans_lt hsm
    exact lt_of_mul_lt_mul_left this hc_sl.le
  have hβ_d : HasDerivAt (fun τ => D.Ψ t τ y₀) (D.V t y₀) 0 := by
    simpa [D.Ψ_zero] using D.hasDerivAt_Ψ ht y₀ 0
  have hcol1 := deriv_ratio_collinear hgLift_d hβ_d (by rw [hgLift0, D.Ψ_zero]) hℓV_ne hσ_eq hσ_lim
  have hVy₀ : D.V t y₀ = D.V t (pickLift (D.Φ t T x)) := by
    apply D.V_eq_of_pi2_eq; rw [hy₀_pi, pi2_pickLift]
  rw [hVy₀] at hcol1
  have hcol0 := D.mfderiv_pushforward_flow ht T hγ_sm hγ0 hcol1
  have hv_eq : (ℓ (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ₁ 0 1) / ℓ (D.V t (pickLift (D.Φ t T x)))) •
      D.V t (pickLift x) = (v : E2) := (hγ_v.symm.trans hcol0).symm
  exact (Submodule.mem_span_singleton (R := ℝ) (M := E2)).mpr ⟨_, hv_eq⟩

/-- Trapping rectangle lemma for `W^u(pi2 c₀)` at an index-1 saddle `c₀`. -/
private lemma saddle_trap_unstable {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0)
    (hsad : fxxRaw t (c₀ 0) (c₀ 1) * fyyRaw t (c₀ 0) (c₀ 1) < 0) :
    ∃ (lamP lamM α' μ δ : ℝ) (P : E2 ≃L[ℝ] E2),
      0 < lamP ∧ 0 < lamM ∧ 0 < α' ∧ α' ≤ 1 ∧ 0 < μ ∧ 0 < δ ∧
      4 * μ ≤ lamP ∧ 4 * μ ≤ lamM ∧
      (∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
        ‖(P.symm (D.V t (c₀ + P z₁)) - lin2 lamP 0 0 (-lamM) z₁) -
         (P.symm (D.V t (c₀ + P z₂)) - lin2 lamP 0 0 (-lamM) z₂)‖ ≤ μ * ‖z₁ - z₂‖) ∧
      (∀ w : E2, |P.symm (w - c₀) 0| < δ → |P.symm (w - c₀) 1| < α' * δ →
        pi2 w ∈ unstableManifold (D.Φ t) (pi2 c₀) →
        ∀ s ≥ 0, P.symm (D.Ψ t s w - c₀) ∈ boxDelta δ) := by
  obtain ⟨lamP, lamM, P, hlamP, hlamM, hdiag⟩ := D.saddle_diagonalize ht hc₀ hsad
  obtain ⟨aP, aM, r_q, haP, haM, hr_q, hquad⟩ := D.saddle_quad_bounds ht hc₀ hlamP hlamM hdiag
  let W : E2 → E2 := fun z => P.symm (D.V t (c₀ + P z))
  let Dlin : E2 →L[ℝ] E2 := lin2 lamP 0 0 (-lamM)
  have hW0 : W 0 = 0 := by simp [W, (D.V_zero_iff ht c₀).mpr hc₀]
  have hW_fd : ∀ z : E2, HasFDerivAt W
      (P.symm.toContinuousLinearMap.comp ((fderiv ℝ (D.V t) (c₀ + P z)).comp P.toContinuousLinearMap)) z := by
    intro z
    have h1 : HasFDerivAt (fun w : E2 => c₀ + P w) P.toContinuousLinearMap z :=
      P.hasFDerivAt.const_add c₀
    have h2 : HasFDerivAt (D.V t) (fderiv ℝ (D.V t) (c₀ + P z)) (c₀ + P z) :=
      (D.hasFDerivAt_V_at_t ht (c₀ + P z)).fderiv ▸ (D.hasFDerivAt_V_at_t ht (c₀ + P z))
    simpa [W, Function.comp_def] using P.symm.hasFDerivAt.comp z (h2.comp z h1)
  have hW_fd_cont : Continuous (fun z : E2 => fderiv ℝ W z) := by
    have hVt_fd_c : Continuous (fun w : E2 => fderiv ℝ (D.V t) w) := by
      have h := D.continuousOn_fderiv_V.comp
        ((continuous_const.prodMk continuous_id).continuousOn (s := Set.univ))
        (fun _ _ => ⟨ht, trivial⟩)
      exact continuousOn_univ.mp h
    have h1 : Continuous (fun z : E2 => fderiv ℝ (D.V t) (c₀ + P z)) :=
      hVt_fd_c.comp (continuous_const.add P.continuous)
    have h2 : Continuous (fun L : E2 →L[ℝ] E2 =>
        P.symm.toContinuousLinearMap.comp (L.comp P.toContinuousLinearMap)) :=
      ((ContinuousLinearMap.compL ℝ E2 E2 E2 P.symm.toContinuousLinearMap).comp
        ((ContinuousLinearMap.compL ℝ E2 E2 E2).flip P.toContinuousLinearMap)).continuous
    exact (h2.comp h1).congr fun z => (hW_fd z).fderiv.symm
  have hW_fd0 : fderiv ℝ W 0 = Dlin := by rw [(hW_fd 0).fderiv]; simpa [Dlin] using hdiag
  let α' : ℝ := min 1 (Real.sqrt (aP / (8 * aM)))
  have hα'_pos : 0 < α' := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hα'_le1 : α' ≤ 1 := min_le_left _ _
  have hα'_sq : 2 * aM * α' ^ 2 ≤ (1 / 4) * aP := by
    have hle : α' ≤ Real.sqrt (aP / (8 * aM)) := min_le_right _ _
    have hsq : α' ^ 2 ≤ aP / (8 * aM) := by
      calc α' ^ 2 ≤ Real.sqrt (aP / (8 * aM)) ^ 2 := pow_le_pow_left₀ hα'_pos.le hle 2
        _ = aP / (8 * aM) := Real.sq_sqrt (by positivity)
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * aM)
    have heq : 2 * aM * (aP / (8 * aM)) = (1 / 4) * aP := by field_simp [haM.ne']; ring
    linarith
  let μ : ℝ := min (min lamP lamM / 4) (lamM * α' / 4)
  have hμ_pos : 0 < μ := by positivity
  have hμ_lamP : 4 * μ ≤ lamP := by linarith [min_le_left (min lamP lamM / 4) (lamM * α' / 4), min_le_left lamP lamM]
  have hμ_lamM : 4 * μ ≤ lamM := by linarith [min_le_left (min lamP lamM / 4) (lamM * α' / 4), min_le_right lamP lamM]
  have hμ_α' : 4 * μ ≤ lamM * α' := by linarith [min_le_right (min lamP lamM / 4) (lamM * α' / 4)]
  obtain ⟨r_fd, hr_fd, hr_fd_bd⟩ := Metric.continuousAt_iff.mp (hW_fd_cont.continuousAt (x := 0)) μ hμ_pos
  let δ : ℝ := min r_q (r_fd / 2)
  have hδ : 0 < δ := lt_min hr_q (by positivity)
  have hLip : ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
      ‖(W z₁ - Dlin z₁) - (W z₂ - Dlin z₂)‖ ≤ μ * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hRd : ∀ z ∈ boxDelta δ, HasFDerivAt (fun w => W w - Dlin w) (fderiv ℝ W z - Dlin) z :=
      fun z _ => ((hW_fd z).fderiv ▸ (hW_fd z)).fun_sub Dlin.hasFDerivAt
    refine (convex_boxDelta δ).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hRd z hz).differentiableAt) (fun z hz => ?_) hz₂ hz₁
    rw [(hRd z hz).fderiv]
    have hnorm_lt : dist z 0 < r_fd := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h1 : (z 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
      have h2 : (z 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
      have h3 : (z 0) ^ 2 + (z 1) ^ 2 < r_fd ^ 2 := by
        have hδr : δ ≤ r_fd / 2 := min_le_right _ _
        nlinarith only [h1, h2, hδr, hδ, hr_fd]
      exact (Real.sqrt_lt' hr_fd).mpr h3
    have hbd := hr_fd_bd hnorm_lt
    rw [hW_fd0, dist_eq_norm] at hbd
    exact hbd.le
  refine ⟨lamP, lamM, α', μ, δ, P, hlamP, hlamM, hα'_pos, hα'_le1, hμ_pos, hδ, hμ_lamP, hμ_lamM, hLip, ?_⟩
  intro w hw0 hw1 hw_un
  let z : ℝ → E2 := fun τ => P.symm (D.Ψ t τ w - c₀)
  have hz_d : ∀ τ : ℝ, HasDerivAt z (W (z τ)) τ := by
    intro τ
    have h2 := P.symm.hasFDerivAt.comp_hasDerivAt τ ((D.hasDerivAt_Ψ ht w τ).sub_const c₀)
    have heq : P.symm (D.V t (D.Ψ t τ w)) = W (z τ) := by
      dsimp only [W, z]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    simpa [z, Function.comp_def, heq] using h2
  have hz_c : Continuous z := continuous_iff_continuousAt.mpr fun τ => (hz_d τ).continuousAt
  have hstay_R : ∀ τ ≥ 0, |z τ 0| ≤ δ ∧ |z τ 1| ≤ α' * δ := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ (δ ≤ |z τ 0| ∨ α' * δ ≤ |z τ 1|)}
    have hS_ne : S.Nonempty := by
      obtain ⟨τ, hτ0, hbad⟩ := hnot
      refine ⟨τ, hτ0, ?_⟩
      by_cases h0 : δ ≤ |z τ 0|
      · exact Or.inl h0
      · push Not at h0; exact Or.inr (hbad h0.le).le
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter ((isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hz_c).abs).union
        (isClosed_le continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hz_c).abs))
    have hS_bdd : BddBelow S := ⟨0, fun τ hτ => hτ.1⟩
    let τ₁ := sInf S
    have hτ₁_mem : τ₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ₁_pos : 0 < τ₁ := by
      rcases lt_or_eq_of_le hτ₁_mem.1 with h | h
      · exact h
      · exfalso
        have hz0 : z 0 = P.symm (w - c₀) := by simp [z, D.Ψ_zero]
        rcases hτ₁_mem.2 with h0 | h1
        · rw [← h, hz0] at h0; linarith
        · rw [← h, hz0] at h1; linarith
    have hlt_before : ∀ τ ∈ Set.Ico 0 τ₁, |z τ 0| < δ ∧ |z τ 1| < α' * δ := by
      intro τ hτ
      by_contra hbad
      have hmem : τ ∈ S := by
        refine ⟨hτ.1, ?_⟩
        by_cases h0 : δ ≤ |z τ 0|
        · exact Or.inl h0
        · push Not at h0
          by_cases h1 : α' * δ ≤ |z τ 1|
          · exact Or.inr h1
          · push Not at h1; exact absurd ⟨h0, h1⟩ hbad
      exact absurd (csInf_le hS_bdd hmem) (not_le.mpr hτ.2)
    have hle_τ₁ : |z τ₁ 0| ≤ δ ∧ |z τ₁ 1| ≤ α' * δ := by
      have hlim : Filter.Tendsto (fun k : ℕ => τ₁ - τ₁ / ((k : ℝ) + 2)) Filter.atTop (nhds τ₁) := by
        have h1 : Filter.Tendsto (fun k : ℕ => τ₁ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two, div_eq_mul_inv] using this.const_mul τ₁
        simpa using tendsto_const_nhds.sub h1
      have hmem_k : ∀ k : ℕ, τ₁ - τ₁ / ((k : ℝ) + 2) ∈ Set.Ico 0 τ₁ := fun k => by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv : τ₁ / ((k : ℝ) + 2) ≤ τ₁ / 2 := div_le_div_of_nonneg_left hτ₁_pos.le (by norm_num) hk2
        exact ⟨by linarith, by linarith [div_pos hτ₁_pos (by linarith : (0 : ℝ) < (k : ℝ) + 2)]⟩
      constructor
      · exact le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hz_c).abs.tendsto τ₁).comp hlim)
          (Filter.Eventually.of_forall fun k => (hlt_before _ (hmem_k k)).1.le)
      · exact le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hz_c).abs.tendsto τ₁).comp hlim)
          (Filter.Eventually.of_forall fun k => (hlt_before _ (hmem_k k)).2.le)
    -- Rule out `|z τ₁ 1| = α' * δ`: derivative of `(z τ 1)^2` is strictly negative at `τ₁`!
    have hv_lt : |z τ₁ 1| < α' * δ := by
      by_contra hge
      have hv_eq : |z τ₁ 1| = α' * δ := le_antisymm hle_τ₁.2 (le_of_not_gt hge)
      have hbox : z τ₁ ∈ boxDelta δ := ⟨hle_τ₁.1, hle_τ₁.2.trans (mul_le_of_le_one_left hδ.le hα'_le1)⟩
      have hR1 : |W (z τ₁) 1 - (-lamM) * z τ₁ 1| ≤ μ * ‖z τ₁‖ := by
        have hL := hLip (z τ₁) hbox 0 ⟨by simp [hδ.le], by simp [hδ.le]⟩
        have h0 : W 0 - Dlin 0 = 0 := by simp [hW0]
        rw [h0, sub_zero, sub_zero] at hL
        have hc := abs_coord_le_norm (W (z τ₁) - Dlin (z τ₁)) 1
        simpa [Dlin, lin2_apply_1] using hc.trans hL
      have hnorm_le : ‖z τ₁‖ ≤ 2 * δ := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have h1 : (z τ₁ 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbox.1 2
        have h2 : (z τ₁ 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbox.2 2
        exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
      have hd1 : HasDerivAt (fun τ => (z τ 1) ^ 2) (2 * z τ₁ 1 * W (z τ₁) 1) τ₁ := by
        have h1 : HasDerivAt (fun τ => z τ 1) (W (z τ₁) 1) τ₁ := by
          simpa [Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ₁ (hz_d τ₁)
        have h2 := h1.fun_mul h1
        have hfn : (fun τ => z τ 1 * z τ 1) = fun τ => (z τ 1) ^ 2 := by funext τ; ring
        have hval : W (z τ₁) 1 * z τ₁ 1 + z τ₁ 1 * W (z τ₁) 1 = 2 * z τ₁ 1 * W (z τ₁) 1 := by ring
        rw [hfn, hval] at h2; exact h2
      have hneg : 2 * z τ₁ 1 * W (z τ₁) 1 < 0 := by
        have hprod : |z τ₁ 1 * (W (z τ₁) 1 + lamM * z τ₁ 1)| ≤ (lamM / 2) * (α' * δ) ^ 2 := by
          rw [abs_mul, hv_eq]
          have hR1' : |W (z τ₁) 1 + lamM * z τ₁ 1| ≤ μ * ‖z τ₁‖ := by simpa [sub_neg_eq_add] using hR1
          calc α' * δ * |W (z τ₁) 1 + lamM * z τ₁ 1|
              ≤ α' * δ * (μ * (2 * δ)) :=
                mul_le_mul_of_nonneg_left (hR1'.trans (mul_le_mul_of_nonneg_left hnorm_le hμ_pos.le)) (by positivity)
            _ = (2 * μ) * (α' * δ ^ 2) := by ring
            _ ≤ (lamM * α' / 2) * (α' * δ ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith [hμ_α']) (by positivity)
            _ = (lamM / 2) * (α' * δ) ^ 2 := by ring
        have hv2 : (z τ₁ 1) ^ 2 = (α' * δ) ^ 2 := by rw [← sq_abs, hv_eq]
        have hhi := (abs_le.mp hprod).2
        have hexp : z τ₁ 1 * (W (z τ₁) 1 + lamM * z τ₁ 1) = z τ₁ 1 * W (z τ₁) 1 + lamM * (z τ₁ 1) ^ 2 := by ring
        have hpos : 0 < lamM * (α' * δ) ^ 2 := by positivity
        rw [hexp, hv2] at hhi
        linarith only [hhi, hpos]
      have hsl := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd1)
        (-(2 * z τ₁ 1 * W (z τ₁) 1)) (by linarith)
      obtain ⟨η, hη, hη_bd⟩ := hsl
      let τ := τ₁ - min (τ₁ / 2) (η / 2)
      have hτ_lt : τ < τ₁ := by dsimp only [τ]; linarith [lt_min (half_pos hτ₁_pos) (half_pos hη)]
      have hτ_nn : 0 ≤ τ := by dsimp only [τ]; linarith [min_le_left (τ₁ / 2) (η / 2)]
      have hdist : dist τ τ₁ < η := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp only [τ]; linarith [min_le_right (τ₁ / 2) (η / 2)]
      have hlt := hη_bd (show τ ∈ ({τ₁}ᶜ : Set ℝ) by simp [hτ_lt.ne]) hdist
      rw [Real.dist_eq, slope_def_field] at hlt
      have hneg_sl : ((z τ 1) ^ 2 - (z τ₁ 1) ^ 2) / (τ - τ₁) < 0 := by linarith [(abs_lt.mp hlt).2]
      have hgt_sq : (z τ₁ 1) ^ 2 < (z τ 1) ^ 2 := by
        have := (div_neg_iff.mp hneg_sl).resolve_right (fun h => by linarith [h.2])
        linarith [this.1]
      have hbef := (hlt_before τ ⟨hτ_nn, hτ_lt⟩).2
      have hlt_sq : (z τ 1) ^ 2 < (α' * δ) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ hbef (abs_nonneg _) two_ne_zero
      have hv2 : (z τ₁ 1) ^ 2 = (α' * δ) ^ 2 := by rw [← sq_abs, hv_eq]
      linarith
    -- Therefore `|z τ₁ 0| = δ`!
    have hu_eq : |z τ₁ 0| = δ :=
      le_antisymm hle_τ₁.1 (hτ₁_mem.2.resolve_right (not_le.mpr hv_lt))
    have hbox_rq : z τ₁ ∈ boxDelta r_q :=
      ⟨hle_τ₁.1.trans (min_le_left _ _),
       (hle_τ₁.2.trans (mul_le_of_le_one_left hδ.le hα'_le1)).trans (min_le_left _ _)⟩
    have hq_lo := (hquad (z τ₁) hbox_rq).1
    have hP_z : c₀ + P (z τ₁) = D.Ψ t τ₁ w := by
      dsimp only [z]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    rw [hP_z] at hq_lo
    have hu2_eq : (z τ₁ 0) ^ 2 = δ ^ 2 := by rw [← sq_abs, hu_eq]
    have hv2_le : (z τ₁ 1) ^ 2 ≤ (α' * δ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle_τ₁.2 2
    have hf_rise : fE2 t c₀ + (1 / 4) * aP * δ ^ 2 ≤ fE2 t (D.Ψ t τ₁ w) := by
      have h1 : 2 * aM * (z τ₁ 1) ^ 2 ≤ 2 * aM * (α' * δ) ^ 2 :=
        mul_le_mul_of_nonneg_left hv2_le (by positivity)
      have h2 : 2 * aM * (α' * δ) ^ 2 ≤ (1 / 4) * aP * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hα'_sq (sq_nonneg δ); linarith only [this]
      rw [hu2_eq] at hq_lo
      linarith only [hq_lo, h1, h2]
    -- Monotonicity of `fE2 t (D.Ψ t τ w)` contradicts `D.Φ t (-τ) (pi2 w) → pi2 c₀` as `τ → +∞`!
    have hf_lim : Filter.Tendsto (fun τ => fTorus t (D.Φ t (-τ) (pi2 w))) Filter.atTop (nhds (fTorus t (pi2 c₀))) :=
      (((isMorse_fTorus ht).1.continuous).tendsto (pi2 c₀)).comp (hw_un.comp Filter.tendsto_neg_atTop_atBot)
    have hge_ev : ∀ τ ≥ τ₁, fE2 t c₀ + (1 / 4) * aP * δ ^ 2 ≤ fTorus t (D.Φ t (-τ) (pi2 w)) := by
      intro τ hτ
      rw [← D.pi2_Ψ ht w τ, fTorus_pi2]
      exact hf_rise.trans (D.fE2_Ψ_mono ht w hτ)
    have hlim_ge := ge_of_tendsto hf_lim (Filter.eventually_atTop.mpr ⟨τ₁, hge_ev⟩)
    rw [fTorus_pi2] at hlim_ge
    change fE2 t c₀ + (1 / 4) * aP * δ ^ 2 ≤ fE2 t c₀ at hlim_ge
    have hpos_rise : 0 < (1 / 4) * aP * δ ^ 2 := by positivity
    linarith only [hlim_ge, hpos_rise]
  intro s hs
  have h := hstay_R s hs
  exact ⟨h.1, h.2.trans (mul_le_of_le_one_left hδ.le hα'_le1)⟩

/-- Dual of `tangentSubmodule_stable_le` for the unstable manifold `W^u(pi2 c₀)`: at any index-1
saddle `c₀` and `x ∈ W^u(pi2 c₀) \ {pi2 c₀}`, `tangentSubmodule 2 (W^u(pi2 c₀)) x ≤ ℝ ∙ V(x)`. -/
private lemma tangentSubmodule_unstable_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₀ : E2}
    (hc₀ : fxRaw t (c₀ 0) (c₀ 1) = 0 ∧ fyRaw t (c₀ 0) (c₀ 1) = 0)
    (hsad : fxxRaw t (c₀ 0) (c₀ 1) * fyyRaw t (c₀ 0) (c₀ 1) < 0)
    {x : Torus2} (hx : x ∈ unstableManifold (D.Φ t) (pi2 c₀)) (hne : x ≠ pi2 c₀) :
    tangentSubmodule 2 (unstableManifold (D.Φ t) (pi2 c₀)) x ≤
      Submodule.span ℝ {(D.V t (pickLift x) : TangentSpace (𝓡 2) x)} := by
  obtain ⟨lamP, lamM, α', μ, δ, P, _, hlamM, hα'_pos, hα'_le1, hμ_pos, hδ, hμ_lamP, hμ_lamM, hLip, htrap_rect⟩ :=
    D.saddle_trap_unstable ht hc₀ hsad
  let W : E2 → E2 := fun z => P.symm (D.V t (c₀ + P z))
  let Dlin : E2 →L[ℝ] E2 := lin2 lamP 0 0 (-lamM)
  have hW0 : W 0 = 0 := by simp [W, (D.V_zero_iff ht c₀).mpr hc₀]
  -- Pick `T ≥ 0` so `D.Φ t (-T) x` has a lift `y₀` strictly inside `U_R'` (`|u| < δ`, `|v| < α'*δ`)!
  let r_ch : ℝ := min (Real.pi / 4) (min δ (α' * δ) / (2 * (‖P.symm.toContinuousLinearMap‖ + 1)))
  have hr_ch : 0 < r_ch := lt_min (by positivity) (by positivity)
  have hopen_U : IsOpen (pi2 '' Metric.ball c₀ r_ch) := by
    have hsub : Metric.ball c₀ r_ch ⊆ (boxChart c₀).target := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h0 : |w 0 - c₀ 0| < Real.pi / 2 :=
        ((abs_coord_le_norm (w - c₀) 0).trans_lt hw).trans_le ((min_le_left _ _).trans (by linarith [Real.pi_pos]))
      have h1 : |w 1 - c₀ 1| < Real.pi / 2 :=
        ((abs_coord_le_norm (w - c₀) 1).trans_lt hw).trans_le ((min_le_left _ _).trans (by linarith [Real.pi_pos]))
      exact ⟨h0, h1⟩
    have himg : pi2 '' Metric.ball c₀ r_ch = (boxChart c₀).source ∩ (boxChart c₀) ⁻¹' Metric.ball c₀ r_ch := by
      ext p
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwt := hsub hw
        refine ⟨(boxChart c₀).map_target hwt, ?_⟩
        change (boxChart c₀) ((boxChart c₀).symm w) ∈ Metric.ball c₀ r_ch
        rw [(boxChart c₀).right_inv hwt]; exact hw
      · rintro ⟨hp, hmem⟩
        exact ⟨(boxChart c₀) p, hmem, (boxChart c₀).left_inv hp⟩
    rw [himg]
    exact (boxChart c₀).continuousOn_toFun.isOpen_inter_preimage (boxChart c₀).open_source Metric.isOpen_ball
  have hc₀_in : pi2 c₀ ∈ pi2 '' Metric.ball c₀ r_ch := ⟨c₀, Metric.mem_ball_self hr_ch, rfl⟩
  obtain ⟨T0, hT0⟩ := Filter.eventually_atBot.mp (hx (hopen_U.mem_nhds hc₀_in))
  let T := min 0 T0
  obtain ⟨y₀, hy₀_ball, hy₀_pi⟩ := hT0 T (min_le_right 0 T0)
  have hy₀_norm : ‖y₀ - c₀‖ < r_ch := by simpa [Metric.mem_ball, dist_eq_norm] using hy₀_ball
  have hy₀_in_R : |P.symm (y₀ - c₀) 0| < δ ∧ |P.symm (y₀ - c₀) 1| < α' * δ := by
    have hPn : ‖P.symm (y₀ - c₀)‖ < min δ (α' * δ) := by
      calc ‖P.symm (y₀ - c₀)‖ ≤ ‖P.symm.toContinuousLinearMap‖ * ‖y₀ - c₀‖ :=
            P.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖P.symm.toContinuousLinearMap‖ * r_ch :=
            mul_le_mul_of_nonneg_left hy₀_norm.le (norm_nonneg _)
        _ < (‖P.symm.toContinuousLinearMap‖ + 1) * (min δ (α' * δ) / (2 * (‖P.symm.toContinuousLinearMap‖ + 1))) := by
            have hle : r_ch ≤ min δ (α' * δ) / (2 * (‖P.symm.toContinuousLinearMap‖ + 1)) := min_le_right _ _
            have hpos : 0 < min δ (α' * δ) / (2 * (‖P.symm.toContinuousLinearMap‖ + 1)) := by positivity
            nlinarith only [hle, hpos, norm_nonneg P.symm.toContinuousLinearMap]
        _ = min δ (α' * δ) / 2 := by
            have hden : ‖P.symm.toContinuousLinearMap‖ + 1 ≠ 0 := by positivity
            field_simp [hden]
        _ < min δ (α' * δ) := half_lt_self (lt_min hδ (mul_pos hα'_pos hδ))
    exact ⟨(abs_coord_le_norm _ 0).trans_lt (hPn.trans_le (min_le_left _ _)),
           (abs_coord_le_norm _ 1).trans_lt (hPn.trans_le (min_le_right _ _))⟩
  have hy₀_un : pi2 y₀ ∈ unstableManifold (D.Φ t) (pi2 c₀) := by
    rw [hy₀_pi]
    have hshift : Filter.Tendsto (fun s : ℝ => s + T) Filter.atBot Filter.atBot :=
      Filter.tendsto_atBot_add_const_right Filter.atBot T Filter.tendsto_id
    refine (hx.comp hshift).congr fun s => ?_
    exact (D.hΦ t ht).2.2.1 s T x
  have hy₀_ne : y₀ ≠ c₀ := by
    intro heq
    have hΦT : D.Φ t T x = pi2 c₀ := hy₀_pi.symm.trans (congr_arg pi2 heq)
    have hx_eq : x = pi2 c₀ := by
      have hfix : ∀ s : ℝ, D.Φ t s (pi2 c₀) = pi2 c₀ := fun s => by
        have h1 := D.pi2_Ψ ht c₀ (-s)
        rw [neg_neg, D.Ψ_crit_fixed ht hc₀ (-s)] at h1
        exact h1.symm
      calc x = D.Φ t 0 x := ((D.hΦ t ht).2.1 x).symm
        _ = D.Φ t (-T + T) x := by ring_nf
        _ = D.Φ t (-T) (D.Φ t T x) := (D.hΦ t ht).2.2.1 (-T) T x
        _ = D.Φ t (-T) (pi2 c₀) := by rw [hΦT]
        _ = pi2 c₀ := hfix (-T)
    exact hne hx_eq
  -- Cone gives `|P.symm (y₀ - c₀) 0| ≤ |P.symm (y₀ - c₀) 1|`, so `v(y₀) ≠ 0` and `v'(y₀) ≠ 0`
  have hcone_y₀ : |P.symm (y₀ - c₀) 0| ≤ |P.symm (y₀ - c₀) 1| := by
    have h := cone_lyapunov_unstable hδ hμ_pos hμ_lamP hμ_lamM hLip
      (z₁ := fun s => P.symm (D.Ψ t s y₀ - c₀)) (z₂ := fun _ => 0)
      (fun s _ => by
        have h1 := P.symm.hasFDerivAt.comp_hasDerivAt s ((D.hasDerivAt_Ψ ht y₀ s).sub_const c₀)
        have heq : P.symm (D.V t (D.Ψ t s y₀)) = W (P.symm (D.Ψ t s y₀ - c₀)) := by
          dsimp only [W]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
        simpa [Function.comp_def, heq] using h1)
      (fun s _ => by change HasDerivAt (fun _ => (0 : E2)) (W 0) s; rw [hW0]; exact hasDerivAt_const s (0 : E2))
      (htrap_rect y₀ hy₀_in_R.1 hy₀_in_R.2 hy₀_un)
      (fun _ _ => ⟨by simp [hδ.le], by simp [hδ.le]⟩)
    simpa [D.Ψ_zero] using h
  have hy₀_v_ne : P.symm (y₀ - c₀) 1 ≠ 0 := by
    intro hv0
    have hu0 : P.symm (y₀ - c₀) 0 = 0 := by
      rw [hv0, abs_zero] at hcone_y₀
      exact abs_eq_zero.mp (le_antisymm hcone_y₀ (abs_nonneg _))
    have hzero : P.symm (y₀ - c₀) = 0 := by
      ext i; fin_cases i
      · exact hu0
      · exact hv0
    have hsub : y₀ - c₀ = 0 := by have := congr_arg P hzero; simpa using this
    exact hy₀_ne (sub_eq_zero.mp hsub)
  let ℓ : E2 →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp P.symm.toContinuousLinearMap
  let v_y : ℝ → ℝ := fun σ => ℓ (D.Ψ t σ y₀ - c₀)
  have hv_y_d : ∀ σ : ℝ, HasDerivAt v_y (W (P.symm (D.Ψ t σ y₀ - c₀)) 1) σ := by
    intro σ
    have h1 := ℓ.hasFDerivAt.comp_hasDerivAt σ ((D.hasDerivAt_Ψ ht y₀ σ).sub_const c₀)
    have heq : ℓ (D.V t (D.Ψ t σ y₀)) = W (P.symm (D.Ψ t σ y₀ - c₀)) 1 := by
      dsimp only [ℓ, W]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, proj1_apply]
    simpa [v_y, Function.comp_def, heq] using h1
  have hℓV_eq : ℓ (D.V t y₀) = W (P.symm (y₀ - c₀)) 1 := by
    dsimp only [ℓ, W]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel, proj1_apply]
  have hℓV_ne : ℓ (D.V t y₀) ≠ 0 := by
    rw [hℓV_eq]
    let z₀ := P.symm (y₀ - c₀)
    have hz₀_box : z₀ ∈ boxDelta δ :=
      ⟨hy₀_in_R.1.le, hy₀_in_R.2.le.trans (mul_le_of_le_one_left hδ.le hα'_le1)⟩
    have hR1 : |W z₀ 1 + lamM * z₀ 1| ≤ μ * ‖z₀‖ := by
      have hL := hLip z₀ hz₀_box 0 ⟨by simp [hδ.le], by simp [hδ.le]⟩
      have h0 : W 0 - Dlin 0 = 0 := by simp [hW0]
      rw [h0, sub_zero, sub_zero] at hL
      have hc := abs_coord_le_norm (W z₀ - Dlin z₀) 1
      simpa [Dlin, lin2_apply_1, sub_neg_eq_add] using hc.trans hL
    have hnorm_le : ‖z₀‖ ≤ 2 * |z₀ 1| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hsq0 : (z₀ 0) ^ 2 ≤ (z₀ 1) ^ 2 := by
        rw [← sq_abs (z₀ 0), ← sq_abs (z₀ 1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hcone_y₀ 2
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_abs (z₀ 1)])
    have hR1_le : |W z₀ 1 + lamM * z₀ 1| ≤ (lamM / 2) * |z₀ 1| := by
      calc |W z₀ 1 + lamM * z₀ 1| ≤ μ * (2 * |z₀ 1|) :=
            hR1.trans (mul_le_mul_of_nonneg_left hnorm_le hμ_pos.le)
        _ ≤ (lamM / 2) * |z₀ 1| := by nlinarith [abs_nonneg (z₀ 1)]
    intro hzero
    rw [hzero, zero_add, abs_mul, abs_of_pos hlamM] at hR1_le
    have hpos : 0 < |z₀ 1| := abs_pos.mpr hy₀_v_ne
    nlinarith
  -- Choose `η₁ > 0` so on `[-η₁, η₁]`, `Ψ t σ y₀ ∈ U_R'` and `v_y'` keeps constant sign with `|v_y'| ≥ c_sl`
  let c_sl := |ℓ (D.V t y₀)| / 2
  have hc_sl : 0 < c_sl := by positivity
  have hΨ_c : Continuous (fun σ => D.Ψ t σ y₀) :=
    continuous_iff_continuousAt.mpr fun σ => (D.hasDerivAt_Ψ ht y₀ σ).continuousAt
  have hW_c : Continuous W :=
    P.symm.continuous.comp ((D.V_continuous_at_t ht).comp (continuous_const.add P.continuous))
  have hopen_R : IsOpen {σ : ℝ | |P.symm (D.Ψ t σ y₀ - c₀) 0| < δ ∧ |P.symm (D.Ψ t σ y₀ - c₀) 1| < α' * δ} :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (P.symm.continuous.comp (hΨ_c.sub continuous_const))).abs continuous_const).inter
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (P.symm.continuous.comp (hΨ_c.sub continuous_const))).abs continuous_const)
  have hopen_sl : IsOpen {σ : ℝ | |W (P.symm (D.Ψ t σ y₀ - c₀)) 1 - ℓ (D.V t y₀)| < c_sl} :=
    isOpen_lt ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (hW_c.comp (P.symm.continuous.comp (hΨ_c.sub continuous_const)))).sub continuous_const).abs) continuous_const
  have h0_mem : (0 : ℝ) ∈ {σ : ℝ | |P.symm (D.Ψ t σ y₀ - c₀) 0| < δ ∧ |P.symm (D.Ψ t σ y₀ - c₀) 1| < α' * δ} ∩
      {σ : ℝ | |W (P.symm (D.Ψ t σ y₀ - c₀)) 1 - ℓ (D.V t y₀)| < c_sl} := by
    refine ⟨by simpa [D.Ψ_zero] using hy₀_in_R, ?_⟩
    simp [D.Ψ_zero, hℓV_eq, hc_sl]
  obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.isOpen_iff.mp (hopen_R.inter hopen_sl) 0 h0_mem
  let η₁ := η₀ / 2
  have hη₁ : 0 < η₁ := half_pos hη₀
  have hIcc_prop : ∀ σ ∈ Set.Icc (-η₁) η₁,
      (|P.symm (D.Ψ t σ y₀ - c₀) 0| < δ ∧ |P.symm (D.Ψ t σ y₀ - c₀) 1| < α' * δ) ∧
      |W (P.symm (D.Ψ t σ y₀ - c₀)) 1 - ℓ (D.V t y₀)| < c_sl := fun σ hσ =>
    hη₀_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      dsimp only [η₁] at hσ; constructor <;> linarith [hσ.1, hσ.2, hη₀])
  have hv_y_lb : ∀ σ ∈ Set.Icc (-η₁) η₁, c_sl * |σ| ≤ |v_y σ - v_y 0| := by
    intro σ hσ
    rcases lt_or_gt_of_ne hℓV_ne with hneg | hpos
    · have hd_le : ∀ τ ∈ Set.Icc (-η₁) η₁, W (P.symm (D.Ψ t τ y₀ - c₀)) 1 ≤ -c_sl := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).2
        have habs : |ℓ (D.V t y₀)| = -ℓ (D.V t y₀) := abs_of_neg hneg
        dsimp only [c_sl] at h ⊢; linarith
      have hanti : AntitoneOn (fun τ => v_y τ + c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hv_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hv_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hv_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_le τ (interior_subset hτ); linarith)
      by_cases h0 : 0 ≤ σ
      · have hle := hanti ⟨by linarith, hη₁.le⟩ hσ h0
        dsimp only at hle; rw [mul_zero, add_zero] at hle
        rw [abs_of_nonneg h0, abs_of_nonpos (by nlinarith)]; linarith
      · push Not at h0
        have hle := hanti hσ ⟨by linarith, hη₁.le⟩ h0.le
        dsimp only at hle; rw [mul_zero, add_zero] at hle
        rw [abs_of_neg h0, abs_of_nonneg (by nlinarith)]; linarith
    · have hd_ge : ∀ τ ∈ Set.Icc (-η₁) η₁, c_sl ≤ W (P.symm (D.Ψ t τ y₀ - c₀)) 1 := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).1
        have habs : |ℓ (D.V t y₀)| = ℓ (D.V t y₀) := abs_of_pos hpos
        dsimp only [c_sl] at h ⊢; linarith
      have hmono : MonotoneOn (fun τ => v_y τ - c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hv_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hv_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hv_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_ge τ (interior_subset hτ); linarith)
      by_cases h0 : 0 ≤ σ
      · have hle := hmono ⟨by linarith, hη₁.le⟩ hσ h0
        dsimp only at hle; rw [mul_zero, sub_zero] at hle
        rw [abs_of_nonneg h0, abs_of_nonneg (by nlinarith)]; linarith
      · push Not at h0
        have hle := hmono hσ ⟨by linarith, hη₁.le⟩ h0.le
        dsimp only at hle; rw [mul_zero, sub_zero] at hle
        rw [abs_of_neg h0, abs_of_nonpos (by nlinarith)]; linarith
  have hv_y_surj : ∀ y : ℝ, |y - v_y 0| < c_sl * η₁ → ∃ σ ∈ Set.Icc (-η₁) η₁, v_y σ = y := by
    intro y hy
    have hv_c : ContinuousOn v_y (Set.Icc (-η₁) η₁) :=
      fun τ _ => (hv_y_d τ).continuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne hℓV_ne with hneg | hpos
    · have hd_le : ∀ τ ∈ Set.Icc (-η₁) η₁, W (P.symm (D.Ψ t τ y₀ - c₀)) 1 ≤ -c_sl := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).2
        have habs : |ℓ (D.V t y₀)| = -ℓ (D.V t y₀) := abs_of_neg hneg
        dsimp only [c_sl] at h ⊢; linarith
      have hanti : AntitoneOn (fun τ => v_y τ + c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hv_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hv_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hv_y_d τ).fun_add ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_le τ (interior_subset hτ); linarith)
      have hhi : v_y η₁ ≤ v_y 0 - c_sl * η₁ := by
        have h := hanti ⟨by linarith, hη₁.le⟩ ⟨by linarith, le_rfl⟩ hη₁.le
        dsimp only at h; linarith
      have hlo : v_y 0 + c_sl * η₁ ≤ v_y (-η₁) := by
        have h := hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, hη₁.le⟩ (by linarith)
        dsimp only at h; linarith
      have hmem : y ∈ Set.Icc (v_y η₁) (v_y (-η₁)) := by
        have hab := abs_lt.mp hy; constructor <;> linarith
      exact intermediate_value_Icc' (by linarith : -η₁ ≤ η₁) hv_c hmem
    · have hd_ge : ∀ τ ∈ Set.Icc (-η₁) η₁, c_sl ≤ W (P.symm (D.Ψ t τ y₀ - c₀)) 1 := by
        intro τ hτ
        have h := (abs_lt.mp (hIcc_prop τ hτ).2).1
        have habs : |ℓ (D.V t y₀)| = ℓ (D.V t y₀) := abs_of_pos hpos
        dsimp only [c_sl] at h ⊢; linarith
      have hmono : MonotoneOn (fun τ => v_y τ - c_sl * τ) (Set.Icc (-η₁) η₁) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (-η₁) η₁)
          (fun τ _ => ((hv_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).continuousAt.continuousWithinAt)
          (fun τ _ => ((hv_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).differentiableAt.differentiableWithinAt)
          (fun τ hτ => by
            rw [((hv_y_d τ).fun_sub ((hasDerivAt_id' τ).const_mul c_sl)).deriv]
            have := hd_ge τ (interior_subset hτ); linarith)
      have hhi : v_y 0 + c_sl * η₁ ≤ v_y η₁ := by
        have h := hmono ⟨by linarith, hη₁.le⟩ ⟨by linarith, le_rfl⟩ hη₁.le
        dsimp only at h; linarith
      have hlo : v_y (-η₁) ≤ v_y 0 - c_sl * η₁ := by
        have h := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, hη₁.le⟩ (by linarith)
        dsimp only at h; linarith
      have hmem : y ∈ Set.Icc (v_y (-η₁)) (v_y η₁) := by
        have hab := abs_lt.mp hy; constructor <;> linarith
      exact intermediate_value_Icc (by linarith : -η₁ ≤ η₁) hv_c hmem
  refine Submodule.span_le.mpr ?_
  rintro v ⟨γ, hγ_sm, ⟨ε, hε, hγ_in⟩, hγ0, hγ_v⟩
  let γ₁ : ℝ → Torus2 := fun r => D.Φ t T (γ r)
  have hγ₁_sm : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 2) (⊤ : ℕ∞) γ₁ :=
    (D.hΦ t ht).1.comp (contMDiff_const.prodMk hγ_sm)
  have hγ₁0 : γ₁ 0 = pi2 y₀ := by dsimp only [γ₁]; rw [hγ0, hy₀_pi]
  have hγ₁_in : ∀ r ∈ Set.Ioo (-ε) ε, γ₁ r ∈ unstableManifold (D.Φ t) (pi2 c₀) := by
    intro r hr
    have hshift : Filter.Tendsto (fun s : ℝ => s + T) Filter.atBot Filter.atBot :=
      Filter.tendsto_atBot_add_const_right Filter.atBot T Filter.tendsto_id
    refine ((hγ_in r hr).comp hshift).congr fun s => ?_
    exact (D.hΦ t ht).2.2.1 s T (γ r)
  let gLift : ℝ → E2 := fun r => chartAt E2 (pi2 y₀) (γ₁ r) + (y₀ - chartAt E2 (pi2 y₀) (pi2 y₀))
  obtain ⟨hgLift0, hgLift_pi, hgLift_d⟩ := hasDerivAt_curve_lift hγ₁_sm hγ₁0
  change gLift 0 = y₀ at hgLift0
  change ∀ᶠ r in nhds (0 : ℝ), pi2 (gLift r) = γ₁ r at hgLift_pi
  change HasDerivAt gLift (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ₁ 0 1) 0 at hgLift_d
  have hgLift_c : ContinuousAt gLift 0 := hgLift_d.continuousAt
  have hev_all : ∀ᶠ r in nhds (0 : ℝ),
      pi2 (gLift r) = γ₁ r ∧ r ∈ Set.Ioo (-ε) ε ∧
      (|P.symm (gLift r - c₀) 0| < δ ∧ |P.symm (gLift r - c₀) 1| < α' * δ) ∧
      |ℓ (gLift r - c₀) - v_y 0| < c_sl * η₁ := by
    have h1 : ∀ᶠ r in nhds (0 : ℝ), r ∈ Set.Ioo (-ε) ε :=
      isOpen_Ioo.mem_nhds ⟨by linarith, hε⟩
    have h2 : ∀ᶠ r in nhds (0 : ℝ), |P.symm (gLift r - c₀) 0| < δ := by
      have hc : ContinuousAt (fun r => |P.symm (gLift r - c₀) 0|) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (P.symm.continuous.comp (continuous_id.sub continuous_const))).abs.continuousAt.comp hgLift_c
      exact hc.eventually (isOpen_Iio.mem_nhds (by simpa [hgLift0] using hy₀_in_R.1))
    have h3 : ∀ᶠ r in nhds (0 : ℝ), |P.symm (gLift r - c₀) 1| < α' * δ := by
      have hc : ContinuousAt (fun r => |P.symm (gLift r - c₀) 1|) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (P.symm.continuous.comp (continuous_id.sub continuous_const))).abs.continuousAt.comp hgLift_c
      exact hc.eventually (isOpen_Iio.mem_nhds (by simpa [hgLift0] using hy₀_in_R.2))
    have h4 : ∀ᶠ r in nhds (0 : ℝ), |ℓ (gLift r - c₀) - v_y 0| < c_sl * η₁ := by
      have hc : ContinuousAt (fun r => |ℓ (gLift r - c₀) - v_y 0|) 0 :=
        ((ℓ.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const).abs.continuousAt.comp hgLift_c
      exact hc.eventually (isOpen_Iio.mem_nhds (by dsimp only; rw [hgLift0]; simp only [v_y, D.Ψ_zero, sub_self, abs_zero]; exact mul_pos hc_sl hη₁))
    filter_upwards [hgLift_pi, h1, h2, h3, h4] with r hp hI hR0 hR1 hU
    exact ⟨hp, hI, ⟨hR0, hR1⟩, hU⟩
  let σ : ℝ → ℝ := fun r =>
    if h : |ℓ (gLift r - c₀) - v_y 0| < c_sl * η₁ then (hv_y_surj (ℓ (gLift r - c₀)) h).choose else 0
  have hσ_eq : ∀ᶠ r in nhds (0 : ℝ), gLift r = D.Ψ t (σ r) y₀ := by
    filter_upwards [hev_all] with r ⟨hpi, hI, ⟨hR0, hR1⟩, hU⟩
    have hσ_spec : σ r ∈ Set.Icc (-η₁) η₁ ∧ v_y (σ r) = ℓ (gLift r - c₀) := by
      dsimp only [σ]; rw [dif_pos hU]
      exact (hv_y_surj (ℓ (gLift r - c₀)) hU).choose_spec
    have hbox1 : ∀ s ≥ 0, P.symm (D.Ψ t s (gLift r) - c₀) ∈ boxDelta δ :=
      htrap_rect (gLift r) hR0 hR1 (by rw [hpi]; exact hγ₁_in r hI)
    have hσ_un : pi2 (D.Ψ t (σ r) y₀) ∈ unstableManifold (D.Φ t) (pi2 c₀) := by
      rw [D.pi2_Ψ ht y₀ (σ r)]
      have hshift : Filter.Tendsto (fun s : ℝ => s - σ r) Filter.atBot Filter.atBot := by
        simpa [sub_eq_add_neg] using Filter.tendsto_atBot_add_const_right Filter.atBot (-(σ r)) Filter.tendsto_id
      refine (hy₀_un.comp hshift).congr fun s => ?_
      dsimp only [Function.comp_def]; rw [← (D.hΦ t ht).2.2.1, sub_eq_add_neg]
    have hbox2 : ∀ s ≥ 0, P.symm (D.Ψ t s (D.Ψ t (σ r) y₀) - c₀) ∈ boxDelta δ :=
      htrap_rect (D.Ψ t (σ r) y₀) (hIcc_prop (σ r) hσ_spec.1).1.1 (hIcc_prop (σ r) hσ_spec.1).1.2 hσ_un
    have hcone := cone_lyapunov_unstable hδ hμ_pos hμ_lamP hμ_lamM hLip
      (z₁ := fun s => P.symm (D.Ψ t s (gLift r) - c₀))
      (z₂ := fun s => P.symm (D.Ψ t s (D.Ψ t (σ r) y₀) - c₀))
      (fun s _ => by
        have h1 := P.symm.hasFDerivAt.comp_hasDerivAt s ((D.hasDerivAt_Ψ ht (gLift r) s).sub_const c₀)
        have heq : P.symm (D.V t (D.Ψ t s (gLift r))) = W (P.symm (D.Ψ t s (gLift r) - c₀)) := by
          dsimp only [W]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
        simpa [Function.comp_def, heq] using h1)
      (fun s _ => by
        have h1 := P.symm.hasFDerivAt.comp_hasDerivAt s ((D.hasDerivAt_Ψ ht (D.Ψ t (σ r) y₀) s).sub_const c₀)
        have heq : P.symm (D.V t (D.Ψ t s (D.Ψ t (σ r) y₀))) = W (P.symm (D.Ψ t s (D.Ψ t (σ r) y₀) - c₀)) := by
          dsimp only [W]; rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
        simpa [Function.comp_def, heq] using h1)
      hbox1 hbox2
    simp only [D.Ψ_zero] at hcone
    have h1eq : P.symm (gLift r - c₀) 1 = P.symm (D.Ψ t (σ r) y₀ - c₀) 1 := hσ_spec.2.symm
    have h0eq : P.symm (gLift r - c₀) 0 = P.symm (D.Ψ t (σ r) y₀ - c₀) 0 := by
      rw [h1eq, sub_self, abs_zero] at hcone
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hcone (abs_nonneg _)))
    have hPeq : P.symm (gLift r - c₀) = P.symm (D.Ψ t (σ r) y₀ - c₀) := by
      ext i; fin_cases i <;> assumption
    exact sub_left_inj.mp (P.symm.injective hPeq)
  have hσ_lim : Filter.Tendsto σ (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ρ hρ
    have hc : ContinuousAt (fun r => |ℓ (gLift r - c₀) - v_y 0|) 0 :=
      ((ℓ.continuous.comp (continuous_id.sub continuous_const)).sub continuous_const).abs.continuousAt.comp hgLift_c
    have hev_sm : ∀ᶠ r in nhds (0 : ℝ), |ℓ (gLift r - c₀) - v_y 0| < c_sl * ρ :=
      hc.eventually (isOpen_Iio.mem_nhds (by dsimp only; rw [hgLift0]; simp only [v_y, D.Ψ_zero, sub_self, abs_zero]; exact mul_pos hc_sl hρ))
    filter_upwards [hev_all, hev_sm] with r ⟨_, _, _, hU⟩ hsm
    have hσ_spec : σ r ∈ Set.Icc (-η₁) η₁ ∧ v_y (σ r) = ℓ (gLift r - c₀) := by
      dsimp only [σ]; rw [dif_pos hU]
      exact (hv_y_surj (ℓ (gLift r - c₀)) hU).choose_spec
    have hlb := hv_y_lb (σ r) hσ_spec.1
    rw [hσ_spec.2] at hlb
    rw [Real.dist_eq, sub_zero]
    exact lt_of_mul_lt_mul_left (hlb.trans_lt hsm) hc_sl.le
  have hβ_d : HasDerivAt (fun τ => D.Ψ t τ y₀) (D.V t y₀) 0 := by
    simpa [D.Ψ_zero] using D.hasDerivAt_Ψ ht y₀ 0
  have hcol1 := deriv_ratio_collinear hgLift_d hβ_d (by rw [hgLift0, D.Ψ_zero]) hℓV_ne hσ_eq hσ_lim
  have hVy₀ : D.V t y₀ = D.V t (pickLift (D.Φ t T x)) := by
    apply D.V_eq_of_pi2_eq; rw [hy₀_pi, pi2_pickLift]
  rw [hVy₀] at hcol1
  have hcol0 := D.mfderiv_pushforward_flow ht T hγ_sm hγ0 hcol1
  have hv_eq : (ℓ (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) γ₁ 0 1) / ℓ (D.V t (pickLift (D.Φ t T x)))) •
      D.V t (pickLift x) = (v : E2) := (hγ_v.symm.trans hcol0).symm
  exact (Submodule.mem_span_singleton (R := ℝ) (M := E2)).mpr ⟨_, hv_eq⟩

/-- Morse-Smale transversality rules out any trajectory connecting two distinct index-1 saddles. -/
private lemma no_saddle_to_saddle {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {c₁ c₂ : E2}
    (hc₁ : fxRaw t (c₁ 0) (c₁ 1) = 0 ∧ fyRaw t (c₁ 0) (c₁ 1) = 0)
    (hs₁ : fxxRaw t (c₁ 0) (c₁ 1) * fyyRaw t (c₁ 0) (c₁ 1) < 0)
    (hc₂ : fxRaw t (c₂ 0) (c₂ 1) = 0 ∧ fyRaw t (c₂ 0) (c₂ 1) = 0)
    (hs₂ : fxxRaw t (c₂ 0) (c₂ 1) * fyyRaw t (c₂ 0) (c₂ 1) < 0)
    (hne : pi2 c₁ ≠ pi2 c₂) {x : Torus2}
    (hx : x ∈ unstableManifold (D.Φ t) (pi2 c₁) ∩ stableManifold (D.Φ t) (pi2 c₂)) : False := by
  have hx_ne1 : x ≠ pi2 c₁ := by
    rintro rfl
    have hfix : ∀ s : ℝ, D.Φ t s (pi2 c₁) = pi2 c₁ := fun s => by
      have h1 := D.pi2_Ψ ht c₁ (-s)
      rw [neg_neg, D.Ψ_crit_fixed ht hc₁ (-s)] at h1
      exact h1.symm
    have hconst : Filter.Tendsto (fun s => D.Φ t s (pi2 c₁)) Filter.atTop (nhds (pi2 c₁)) := by
      simp_rw [hfix]; exact tendsto_const_nhds
    exact hne (tendsto_nhds_unique hconst hx.2)
  have hx_ne2 : x ≠ pi2 c₂ := by
    rintro rfl
    have hfix : ∀ s : ℝ, D.Φ t s (pi2 c₂) = pi2 c₂ := fun s => by
      have h1 := D.pi2_Ψ ht c₂ (-s)
      rw [neg_neg, D.Ψ_crit_fixed ht hc₂ (-s)] at h1
      exact h1.symm
    have hconst : Filter.Tendsto (fun s => D.Φ t s (pi2 c₂)) Filter.atBot (nhds (pi2 c₂)) := by
      simp_rw [hfix]; exact tendsto_const_nhds
    exact hne (tendsto_nhds_unique hx.1 hconst)
  have h1 := D.tangentSubmodule_unstable_le ht hc₁ hs₁ hx.1 hx_ne1
  have h2 := D.tangentSubmodule_stable_le ht hc₂ hs₂ hx.2 hx_ne2
  have htop := D.hMS t ht (pi2 c₁) (pi2 c₂)
    ((isCrit_iff_fE2 c₁).mpr hc₁) ((isCrit_iff_fE2 c₂).mpr hc₂) x hx
  have hle : (⊤ : Submodule ℝ (TangentSpace (𝓡 2) x)) ≤
      Submodule.span ℝ {(D.V t (pickLift x) : TangentSpace (𝓡 2) x)} := by
    rw [← htop]; exact sup_le h1 h2
  have he0_mem : (e0 : TangentSpace (𝓡 2) x) ∈ Submodule.span ℝ {(D.V t (pickLift x) : TangentSpace (𝓡 2) x)} :=
    hle trivial
  have he1_mem : (e1 : TangentSpace (𝓡 2) x) ∈ Submodule.span ℝ {(D.V t (pickLift x) : TangentSpace (𝓡 2) x)} :=
    hle trivial
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp he0_mem
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp he1_mem
  have ha0 : a * D.V t (pickLift x) 0 = 1 := by
    have := congr_arg (fun w : E2 => w 0) ha; simpa [e0] using this
  have ha1 : a * D.V t (pickLift x) 1 = 0 := by
    have := congr_arg (fun w : E2 => w 1) ha; simpa [e0] using this
  have hb1 : b * D.V t (pickLift x) 1 = 1 := by
    have := congr_arg (fun w : E2 => w 1) hb; simpa [e1] using this
  have ha_ne : a ≠ 0 := by intro h; rw [h, zero_mul] at ha0; norm_num at ha0
  have hv1 : D.V t (pickLift x) 1 = 0 := (mul_eq_zero.mp ha1).resolve_left ha_ne
  rw [hv1, mul_zero] at hb1; norm_num at hb1

/-! ### Section 6: Uniform Conley box at `s₁ = (π/2, 0)`, Ważewski branch, and constant endpoint -/

private lemma lin2_decomp (a b c d : ℝ) :
    lin2 a b c d =
      a • lin2 1 0 0 0 + b • lin2 0 1 0 0 + c • lin2 0 0 1 0 + d • lin2 0 0 0 1 := by
  apply ContinuousLinearMap.ext; intro w; ext i
  fin_cases i <;> simp [lin2_apply_0, lin2_apply_1]

private lemma continuousOn_lin2 {S : Set ℝ} {a b c d : ℝ → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hc : ContinuousOn c S) (hd : ContinuousOn d S) :
    ContinuousOn (fun t => lin2 (a t) (b t) (c t) (d t)) S := by
  have heq : (fun t => lin2 (a t) (b t) (c t) (d t)) =
      fun t => a t • lin2 1 0 0 0 + b t • lin2 0 1 0 0 + c t • lin2 0 0 1 0 + d t • lin2 0 0 0 1 := by
    funext t; exact lin2_decomp _ _ _ _
  rw [heq]
  exact (((ha.smul continuousOn_const).add (hb.smul continuousOn_const)).add
    (hc.smul continuousOn_const)).add (hd.smul continuousOn_const)

private lemma s1_crit {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fxRaw t (s1Lift 0) (s1Lift 1) = 0 ∧ fyRaw t (s1Lift 0) (s1Lift 1) = 0 :=
  (isCrit_iff_fE2 s1Lift).mp (s1_isCrit ht)

private lemma s1_h1_eq (t : ℝ) : fxxRaw t (s1Lift 0) (s1Lift 1) = 4 * Dfun t 0 := by
  unfold fxxRaw s1Lift
  simp only [mkE2_zero, mkE2_one, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
  ring

private lemma s1_h2_eq (t : ℝ) : fyyRaw t (s1Lift 0) (s1Lift 1) = -4 * Bfun t := by
  unfold fyyRaw s1Lift
  simp only [mkE2_zero, mkE2_one, show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.cos_pi, mul_zero, Real.cos_zero]
  ring

private lemma s1_h1_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < fxxRaw t (s1Lift 0) (s1Lift 1) := by
  rw [s1_h1_eq]; linarith [Dfun_ge ht 0]

private lemma s1_h2_neg (t : ℝ) : fyyRaw t (s1Lift 0) (s1Lift 1) < 0 := by
  rw [s1_h2_eq]; linarith [Bfun_bounds (t := t)]

private lemma s1_saddle {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fxxRaw t (s1Lift 0) (s1Lift 1) * fyyRaw t (s1Lift 0) (s1Lift 1) < 0 :=
  mul_neg_of_pos_of_neg (s1_h1_pos ht) (s1_h2_neg t)

noncomputable def s1LamP (t : ℝ) : ℝ :=
  eigLamPlus (D.invG00 t s1Lift) (D.invG01 t s1Lift) (D.invG11 t s1Lift)
    (fxxRaw t (s1Lift 0) (s1Lift 1)) (fyyRaw t (s1Lift 0) (s1Lift 1))

noncomputable def s1LamM (t : ℝ) : ℝ :=
  eigLamMinus (D.invG00 t s1Lift) (D.invG01 t s1Lift) (D.invG11 t s1Lift)
    (fxxRaw t (s1Lift 0) (s1Lift 1)) (fyyRaw t (s1Lift 0) (s1Lift 1))

noncomputable def s1Pa (t : ℝ) : ℝ :=
  D.s1LamP t - D.invG11 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1)

noncomputable def s1Pb (t : ℝ) : ℝ :=
  -D.invG01 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1)

noncomputable def s1Pc (t : ℝ) : ℝ :=
  D.invG01 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1)

noncomputable def s1Pd (t : ℝ) : ℝ :=
  D.invG00 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1) + D.s1LamM t

noncomputable def s1Det (t : ℝ) : ℝ :=
  D.s1Pa t * D.s1Pd t - D.s1Pb t * D.s1Pc t

noncomputable def s1P (t : ℝ) : E2 →L[ℝ] E2 :=
  lin2 (D.s1Pa t) (D.s1Pb t) (D.s1Pc t) (D.s1Pd t)

noncomputable def s1Pinv (t : ℝ) : E2 →L[ℝ] E2 :=
  lin2 (D.s1Pd t / D.s1Det t) (-D.s1Pb t / D.s1Det t) (-D.s1Pc t / D.s1Det t) (D.s1Pa t / D.s1Det t)

private lemma s1_detInv_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < D.invG00 t s1Lift * D.invG11 t s1Lift - D.invG01 t s1Lift ^ 2 := by
  have hd := D.detG_pos ht s1Lift
  have heq : D.invG00 t s1Lift * D.invG11 t s1Lift - D.invG01 t s1Lift ^ 2 = 1 / D.detG t s1Lift := by
    unfold invG00 invG01 invG11 detG
    have hne : D.g00 t s1Lift * D.g11 t s1Lift - D.g01 t s1Lift ^ 2 ≠ 0 := hd.ne'
    field_simp [hne]
  rw [heq]; exact one_div_pos.mpr hd

private lemma s1LamP_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < D.s1LamP t :=
  eigLamPlus_pos (D.s1_detInv_pos ht) (s1_saddle ht)

private lemma s1LamM_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < D.s1LamM t :=
  eigLamMinus_pos (D.s1_detInv_pos ht) (s1_saddle ht)

private lemma s1Det_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < D.s1Det t :=
  eig_case1_det_pos (div_pos (D.g11_pos ht s1Lift) (D.detG_pos ht s1Lift))
    (div_pos (D.g00_pos ht s1Lift) (D.detG_pos ht s1Lift))
    (D.s1_detInv_pos ht) (s1_h1_pos ht) (s1_h2_neg t)

private lemma s1P_s1Pinv {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : E2) :
    D.s1P t (D.s1Pinv t w) = w := by
  have hne := (D.s1Det_pos ht).ne'
  exact (lin2Equiv (D.s1Pa t) (D.s1Pb t) (D.s1Pc t) (D.s1Pd t) hne).apply_symm_apply w

private lemma s1Pinv_s1P {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (w : E2) :
    D.s1Pinv t (D.s1P t w) = w := by
  have hne := (D.s1Det_pos ht).ne'
  exact (lin2Equiv (D.s1Pa t) (D.s1Pb t) (D.s1Pc t) (D.s1Pd t) hne).symm_apply_apply w

private lemma s1_diag {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (D.s1Pinv t).comp ((fderiv ℝ (D.V t) s1Lift).comp (D.s1P t)) =
      lin2 (D.s1LamP t) 0 0 (-D.s1LamM t) := by
  have hJ := (D.hasFDerivAt_V_at_crit ht (s1_crit ht)).fderiv
  rw [hJ]
  have hcomm := eig_case1_comm (D.s1_detInv_pos ht) (s1_saddle ht)
  have hP_eq : D.s1P t = lin2 (eigLamPlus (D.invG00 t s1Lift) (D.invG01 t s1Lift) (D.invG11 t s1Lift)
      (fxxRaw t (s1Lift 0) (s1Lift 1)) (fyyRaw t (s1Lift 0) (s1Lift 1)) -
        D.invG11 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1))
      (-D.invG01 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1))
      (D.invG01 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1))
      (D.invG00 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1) +
        eigLamMinus (D.invG00 t s1Lift) (D.invG01 t s1Lift) (D.invG11 t s1Lift)
          (fxxRaw t (s1Lift 0) (s1Lift 1)) (fyyRaw t (s1Lift 0) (s1Lift 1))) := rfl
  have hmul : (lin2 (D.invG00 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1))
        (D.invG01 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1))
        (D.invG01 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1))
        (D.invG11 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1))).comp (D.s1P t) =
      (D.s1P t).comp (lin2 (D.s1LamP t) 0 0 (-D.s1LamM t)) := by
    rw [hP_eq]; exact hcomm
  rw [hmul, ← ContinuousLinearMap.comp_assoc]
  have hinv : (D.s1Pinv t).comp (D.s1P t) = ContinuousLinearMap.id ℝ E2 := by
    apply ContinuousLinearMap.ext; intro w; exact D.s1Pinv_s1P ht w
  rw [hinv, ContinuousLinearMap.id_comp]

private lemma continuousOn_s1_data :
    ContinuousOn D.s1LamP (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn D.s1LamM (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn D.s1P (Set.Icc (0 : ℝ) 1) ∧
    ContinuousOn D.s1Pinv (Set.Icc (0 : ℝ) 1) := by
  have hg00 : ContinuousOn (fun t => D.g00 t s1Lift) (Set.Icc 0 1) :=
    (D.contDiffOn_g_entry e0 e0).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, trivial⟩)
  have hg01 : ContinuousOn (fun t => D.g01 t s1Lift) (Set.Icc 0 1) :=
    (D.contDiffOn_g_entry e0 e1).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, trivial⟩)
  have hg11 : ContinuousOn (fun t => D.g11 t s1Lift) (Set.Icc 0 1) :=
    (D.contDiffOn_g_entry e1 e1).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, trivial⟩)
  have hdetG : ContinuousOn (fun t => D.detG t s1Lift) (Set.Icc 0 1) :=
    (hg00.mul hg11).sub (hg01.pow 2)
  have hdetG_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, D.detG t s1Lift ≠ 0 := fun t ht => (D.detG_pos ht s1Lift).ne'
  have hi00 : ContinuousOn (fun t => D.invG00 t s1Lift) (Set.Icc 0 1) := hg11.div hdetG hdetG_ne
  have hi01 : ContinuousOn (fun t => D.invG01 t s1Lift) (Set.Icc 0 1) := hg01.neg.div hdetG hdetG_ne
  have hi11 : ContinuousOn (fun t => D.invG11 t s1Lift) (Set.Icc 0 1) := hg00.div hdetG hdetG_ne
  have hh1 : ContinuousOn (fun t => fxxRaw t (s1Lift 0) (s1Lift 1)) (Set.Icc 0 1) := by
    have : Continuous (fun t => 4 * Dfun t 0) := by unfold Dfun Afun Bfun; fun_prop
    exact this.continuousOn.congr fun t _ => s1_h1_eq t
  have hh2 : ContinuousOn (fun t => fyyRaw t (s1Lift 0) (s1Lift 1)) (Set.Icc 0 1) := by
    have : Continuous (fun t => -4 * Bfun t) := by unfold Bfun; fun_prop
    exact this.continuousOn.congr fun t _ => s1_h2_eq t
  have htr : ContinuousOn (fun t => D.invG00 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1) +
      D.invG11 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1)) (Set.Icc 0 1) :=
    (hi00.mul hh1).add (hi11.mul hh2)
  have hdisc : ContinuousOn (fun t =>
      (D.invG00 t s1Lift * fxxRaw t (s1Lift 0) (s1Lift 1) +
        D.invG11 t s1Lift * fyyRaw t (s1Lift 0) (s1Lift 1)) ^ 2 -
      4 * (D.invG00 t s1Lift * D.invG11 t s1Lift - D.invG01 t s1Lift ^ 2) *
        (fxxRaw t (s1Lift 0) (s1Lift 1) * fyyRaw t (s1Lift 0) (s1Lift 1))) (Set.Icc 0 1) :=
    (htr.pow 2).sub ((continuousOn_const.mul ((hi00.mul hi11).sub (hi01.pow 2))).mul (hh1.mul hh2))
  have hlp : ContinuousOn D.s1LamP (Set.Icc 0 1) :=
    (htr.add (Real.continuous_sqrt.comp_continuousOn hdisc)).div_const 2
  have hlm : ContinuousOn D.s1LamM (Set.Icc 0 1) :=
    ((Real.continuous_sqrt.comp_continuousOn hdisc).sub htr).div_const 2
  have hPa : ContinuousOn D.s1Pa (Set.Icc 0 1) := hlp.sub (hi11.mul hh2)
  have hPb : ContinuousOn D.s1Pb (Set.Icc 0 1) := hi01.neg.mul hh2
  have hPc : ContinuousOn D.s1Pc (Set.Icc 0 1) := hi01.mul hh1
  have hPd : ContinuousOn D.s1Pd (Set.Icc 0 1) := (hi00.mul hh1).add hlm
  have hDet : ContinuousOn D.s1Det (Set.Icc 0 1) := (hPa.mul hPd).sub (hPb.mul hPc)
  have hDet_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, D.s1Det t ≠ 0 := fun t ht => (D.s1Det_pos ht).ne'
  refine ⟨hlp, hlm, continuousOn_lin2 hPa hPb hPc hPd,
    continuousOn_lin2 (hPd.div hDet hDet_ne) (hPb.neg.div hDet hDet_ne)
      (hPc.neg.div hDet hDet_ne) (hPa.div hDet hDet_ne)⟩

private lemma s1_fderiv_unif_small {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ r_u > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall (0 : E2) 1, ‖z‖ < r_u →
      ‖(D.s1Pinv t).comp ((fderiv ℝ (D.V t) (s1Lift + D.s1P t z)).comp (D.s1P t)) -
        lin2 (D.s1LamP t) 0 0 (-D.s1LamM t)‖ ≤ μ₀ := by
  obtain ⟨hlp_c, hlm_c, hP_c, hPinv_c⟩ := D.continuousOn_s1_data
  let K : Set (ℝ × E2) := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E2) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 1)
  let F : ℝ × E2 → (E2 →L[ℝ] E2) := fun q =>
    (D.s1Pinv q.1).comp ((fderiv ℝ (D.V q.1) (s1Lift + D.s1P q.1 q.2)).comp (D.s1P q.1)) -
      lin2 (D.s1LamP q.1) 0 0 (-D.s1LamM q.1)
  have hF_c : ContinuousOn F K := by
    have hP_K : ContinuousOn (fun q : ℝ × E2 => D.s1P q.1) K :=
      hP_c.comp continuous_fst.continuousOn (fun q hq => hq.1)
    have hPinv_K : ContinuousOn (fun q : ℝ × E2 => D.s1Pinv q.1) K :=
      hPinv_c.comp continuous_fst.continuousOn (fun q hq => hq.1)
    have harg_K : ContinuousOn (fun q : ℝ × E2 => (q.1, s1Lift + D.s1P q.1 q.2)) K := by
      have happ : ContinuousOn (fun q : ℝ × E2 => D.s1P q.1 q.2) K :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn (hP_K.prodMk continuous_snd.continuousOn)
      exact continuous_fst.continuousOn.prodMk (continuousOn_const.add happ)
    have hfd_K : ContinuousOn (fun q : ℝ × E2 => fderiv ℝ (D.V q.1) (s1Lift + D.s1P q.1 q.2)) K :=
      D.continuousOn_fderiv_V.comp harg_K (fun q hq => ⟨hq.1, trivial⟩)
    have hcomp1 : ContinuousOn (fun q : ℝ × E2 => (fderiv ℝ (D.V q.1) (s1Lift + D.s1P q.1 q.2)).comp (D.s1P q.1)) K :=
      (ContinuousLinearMap.compL ℝ E2 E2 E2).isBoundedBilinearMap.continuous.comp_continuousOn (hfd_K.prodMk hP_K)
    have hcomp2 : ContinuousOn (fun q : ℝ × E2 =>
        (D.s1Pinv q.1).comp ((fderiv ℝ (D.V q.1) (s1Lift + D.s1P q.1 q.2)).comp (D.s1P q.1))) K :=
      (ContinuousLinearMap.compL ℝ E2 E2 E2).isBoundedBilinearMap.continuous.comp_continuousOn (hPinv_K.prodMk hcomp1)
    have hDlin_K : ContinuousOn (fun q : ℝ × E2 => lin2 (D.s1LamP q.1) 0 0 (-D.s1LamM q.1)) K :=
      (continuousOn_lin2 hlp_c continuousOn_const continuousOn_const hlm_c.neg).comp
        continuous_fst.continuousOn (fun q hq => hq.1)
    exact hcomp2.sub hDlin_K
  have huc := Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hF_c)
  obtain ⟨r_u, hr_u, hr_u_bd⟩ := huc μ₀ hμ₀
  refine ⟨r_u, hr_u, fun t ht z hz hzn_lt => ?_⟩
  have hF0 : F (t, 0) = 0 := by
    dsimp only [F]; rw [map_zero, add_zero, D.s1_diag ht, sub_self]
  have hdist : dist (t, z) (t, (0 : E2)) < r_u := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right]; exact hzn_lt
  have hbd := hr_u_bd (t, z) ⟨ht, hz⟩ (t, 0) ⟨ht, Metric.mem_closedBall_self zero_le_one⟩ hdist
  rw [hF0, dist_zero_right] at hbd
  exact hbd.le

/-- Uniform Conley box parameters `(μ₀, δ)` at the stationary saddle `s1Lift` valid simultaneously
for ALL `t ∈ [0, 1]`. -/
private lemma s1_uniform_conley :
    ∃ μ₀ δ : ℝ, 0 < μ₀ ∧ 0 < δ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 4 * μ₀ ≤ D.s1LamP t ∧ 4 * μ₀ ≤ D.s1LamM t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ boxDelta δ, ‖D.s1P t z‖ < Real.pi / 4) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
        ‖(D.s1Pinv t (D.V t (s1Lift + D.s1P t z₁)) - lin2 (D.s1LamP t) 0 0 (-D.s1LamM t) z₁) -
         (D.s1Pinv t (D.V t (s1Lift + D.s1P t z₂)) - lin2 (D.s1LamP t) 0 0 (-D.s1LamM t) z₂)‖ ≤
          μ₀ * ‖z₁ - z₂‖) := by
  obtain ⟨hlp_c, hlm_c, hP_c, _⟩ := D.continuousOn_s1_data
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hmin_c : ContinuousOn (fun t => min (D.s1LamP t) (D.s1LamM t)) (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hlp_c t ht).min (hlm_c t ht)
  obtain ⟨t_min, ht_min, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hmin_c
  let μ₀ := min (D.s1LamP t_min) (D.s1LamM t_min) / 4
  have hμ₀ : 0 < μ₀ := by
    have h1 := D.s1LamP_pos ht_min; have h2 := D.s1LamM_pos ht_min
    dsimp only [μ₀]; positivity
  have hμ₀_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, 4 * μ₀ ≤ D.s1LamP t ∧ 4 * μ₀ ≤ D.s1LamM t := by
    intro t ht
    have h : min (D.s1LamP t_min) (D.s1LamM t_min) ≤ min (D.s1LamP t) (D.s1LamM t) := hmin ht
    have h4 : 4 * μ₀ = min (D.s1LamP t_min) (D.s1LamM t_min) := by dsimp only [μ₀]; ring
    rw [h4]
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  obtain ⟨C_P, hCP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_c
  obtain ⟨r_u, hr_u, hr_u_bd⟩ := D.s1_fderiv_unif_small hμ₀
  let δ := min (1 / 2) (min (r_u / 2) (Real.pi / (16 * (max C_P 0 + 1))))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨μ₀, δ, hμ₀, hδ, hμ₀_bd, ?_, ?_⟩
  · intro t ht z hz
    have hzn : ‖z‖ ≤ 2 * δ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h1 : (z 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
      have h2 : (z 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith only [h1, h2, hδ])
    have hPn : ‖D.s1P t‖ ≤ max C_P 0 := (hCP t ht).trans (le_max_left _ _)
    calc ‖D.s1P t z‖ ≤ ‖D.s1P t‖ * ‖z‖ := (D.s1P t).le_opNorm z
      _ ≤ max C_P 0 * (2 * δ) := mul_le_mul hPn hzn (norm_nonneg z) (le_max_right _ _)
      _ < (max C_P 0 + 1) * (2 * (Real.pi / (16 * (max C_P 0 + 1)))) := by
          have hδ_le : δ ≤ Real.pi / (16 * (max C_P 0 + 1)) := (min_le_right _ _).trans (min_le_right _ _)
          have hpos : 0 < Real.pi / (16 * (max C_P 0 + 1)) := by positivity
          nlinarith only [hδ_le, hpos, le_max_right C_P 0]
      _ = Real.pi / 8 := by
          have hden : max C_P 0 + 1 ≠ 0 := by linarith [le_max_right C_P 0]
          field_simp [hden]; ring
      _ < Real.pi / 4 := by linarith [Real.pi_pos]
  · intro t ht z₁ hz₁ z₂ hz₂
    let W : E2 → E2 := fun z => D.s1Pinv t (D.V t (s1Lift + D.s1P t z))
    let Dlin : E2 →L[ℝ] E2 := lin2 (D.s1LamP t) 0 0 (-D.s1LamM t)
    have hRd : ∀ z : E2, HasFDerivAt (fun w => W w - Dlin w)
        ((D.s1Pinv t).comp ((fderiv ℝ (D.V t) (s1Lift + D.s1P t z)).comp (D.s1P t)) - Dlin) z := by
      intro z
      have h1 : HasFDerivAt (fun w : E2 => s1Lift + D.s1P t w) (D.s1P t) z :=
        (D.s1P t).hasFDerivAt.const_add s1Lift
      have h2 : HasFDerivAt (D.V t) (fderiv ℝ (D.V t) (s1Lift + D.s1P t z)) (s1Lift + D.s1P t z) :=
        (D.hasFDerivAt_V_at_t ht (s1Lift + D.s1P t z)).fderiv ▸ (D.hasFDerivAt_V_at_t ht (s1Lift + D.s1P t z))
      have hW_fd : HasFDerivAt W ((D.s1Pinv t).comp ((fderiv ℝ (D.V t) (s1Lift + D.s1P t z)).comp (D.s1P t))) z := by
        simpa [W, Function.comp_def] using (D.s1Pinv t).hasFDerivAt.comp z (h2.comp z h1)
      exact hW_fd.fun_sub Dlin.hasFDerivAt
    have hF_le : ∀ z ∈ boxDelta δ, ‖fderiv ℝ (fun w => W w - Dlin w) z‖ ≤ μ₀ := by
      intro z hz
      rw [(hRd z).fderiv]
      have hzn_lt : ‖z‖ < r_u := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have h1 : (z 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
        have h2 : (z 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
        have hδr : δ ≤ r_u / 2 := (min_le_right _ _).trans (min_le_left _ _)
        exact (Real.sqrt_lt' hr_u).mpr (by nlinarith only [h1, h2, hδr, hδ, hr_u])
      have hzn_le1 : ‖z‖ ≤ 1 := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have h1 : (z 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
        have h2 : (z 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
        have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
        exact (Real.sqrt_le_left zero_le_one).mpr (by nlinarith only [h1, h2, hδ1, hδ])
      exact hr_u_bd t ht z (by simpa [Metric.mem_closedBall, dist_zero_right] using hzn_le1) hzn_lt
    exact (convex_boxDelta δ).norm_image_sub_le_of_norm_fderiv_le (f := fun w => W w - Dlin w)
      (fun z _ => (hRd z).differentiableAt) hF_le hz₂ hz₁

/-- Ważewski existence step at a fixed `t ∈ [0, 1]`: finds `v₀ ∈ [-δ, δ]` whose backward trajectory
stays in `boxDelta δ` for all `τ ≥ 0`. -/
private lemma s1_wazewski_exists {μ₀ δ : ℝ} (hμ₀ : 0 < μ₀) (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h4P : 4 * μ₀ ≤ D.s1LamP t) (h4M : 4 * μ₀ ≤ D.s1LamM t)
    (hLip : ∀ z₁ ∈ boxDelta δ, ∀ z₂ ∈ boxDelta δ,
      ‖(D.s1Pinv t (D.V t (s1Lift + D.s1P t z₁)) - lin2 (D.s1LamP t) 0 0 (-D.s1LamM t) z₁) -
       (D.s1Pinv t (D.V t (s1Lift + D.s1P t z₂)) - lin2 (D.s1LamP t) 0 0 (-D.s1LamM t) z₂)‖ ≤
        μ₀ * ‖z₁ - z₂‖) :
    ∃ v₀ ∈ Set.Icc (-δ) δ,
      ∀ τ ≥ 0, D.s1Pinv t (D.Ψ t (-τ) (s1Lift + D.s1P t (mkE2 δ v₀)) - s1Lift) ∈ boxDelta δ := by
  let zOf : ℝ → ℝ → E2 := fun v τ =>
    D.s1Pinv t (D.Ψ t (-τ) (s1Lift + D.s1P t (mkE2 δ v)) - s1Lift)
  have hzOf_0 : ∀ v : ℝ, zOf v 0 = mkE2 δ v := by
    intro v; dsimp only [zOf]
    rw [neg_zero, D.Ψ_zero, add_sub_cancel_left, D.s1Pinv_s1P ht]
  have hzOf_d : ∀ v τ : ℝ,
      HasDerivAt (zOf v) (-(D.s1Pinv t (D.V t (s1Lift + D.s1P t (zOf v τ))))) τ := by
    intro v τ
    have h1 : HasDerivAt (fun σ => D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v)))
        (-D.V t (D.Ψ t (-τ) (s1Lift + D.s1P t (mkE2 δ v)))) τ := by
      have h := (D.hasDerivAt_Ψ ht (s1Lift + D.s1P t (mkE2 δ v)) (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using h
    have h2 := (D.s1Pinv t).hasFDerivAt.comp_hasDerivAt τ (h1.sub_const s1Lift)
    have heq : D.s1Pinv t (-D.V t (D.Ψ t (-τ) (s1Lift + D.s1P t (mkE2 δ v)))) =
        -(D.s1Pinv t (D.V t (s1Lift + D.s1P t (zOf v τ)))) := by
      dsimp only [zOf]
      rw [map_neg, D.s1P_s1Pinv ht, add_sub_cancel]
    simpa [zOf, Function.comp_def, heq] using h2
  let W : E2 → E2 := fun z => D.s1Pinv t (D.V t (s1Lift + D.s1P t z))
  let Dlin : E2 →L[ℝ] E2 := lin2 (D.s1LamP t) 0 0 (-D.s1LamM t)
  have hW0 : W 0 = 0 := by simp [W, (D.V_zero_iff ht s1Lift).mpr (s1_crit ht)]
  have hbd_W : ∀ z ∈ boxDelta δ, |W z 0 - D.s1LamP t * z 0| ≤ 2 * μ₀ * δ ∧
      |W z 1 + D.s1LamM t * z 1| ≤ 2 * μ₀ * δ := by
    intro z hz
    have hL := hLip z hz 0 ⟨by simp [hδ.le], by simp [hδ.le]⟩
    have h0 : W 0 - Dlin 0 = 0 := by simp [hW0]
    change ‖(W z - Dlin z) - (W 0 - Dlin 0)‖ ≤ μ₀ * ‖z - 0‖ at hL
    rw [h0, sub_zero, sub_zero] at hL
    have hzn : ‖z‖ ≤ 2 * δ := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h1 : (z 0) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.1 2
      have h2 : (z 1) ^ 2 ≤ δ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz.2 2
      exact (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
    have hle : ‖W z - Dlin z‖ ≤ 2 * μ₀ * δ := by
      calc ‖W z - Dlin z‖ ≤ μ₀ * ‖z‖ := hL
        _ ≤ μ₀ * (2 * δ) := mul_le_mul_of_nonneg_left hzn hμ₀.le
        _ = 2 * μ₀ * δ := by ring
    constructor
    · simpa [Dlin, lin2_apply_0] using (abs_coord_le_norm (W z - Dlin z) 0).trans hle
    · simpa [Dlin, lin2_apply_1, sub_neg_eq_add] using (abs_coord_le_norm (W z - Dlin z) 1).trans hle
  let OP : Set (Set.Icc (-δ) δ) :=
    {v | ∃ τ > 0, δ < zOf v.1 τ 1 ∧ ∀ σ ∈ Set.Icc 0 τ, -δ < zOf v.1 σ 1}
  let OM : Set (Set.Icc (-δ) δ) :=
    {v | ∃ τ > 0, zOf v.1 τ 1 < -δ ∧ ∀ σ ∈ Set.Icc 0 τ, zOf v.1 σ 1 < δ}
  have hOP_open : IsOpen OP := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v, hv⟩ ⟨τ, hτ, hgt, hlo⟩
    have hzc : Continuous (fun σ => zOf v σ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_iff_continuousAt.mpr fun σ => (hzOf_d v σ).continuousAt)
    obtain ⟨σm, hσm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hτ.le⟩ hzc.continuousOn
    let ε := min ((zOf v τ 1 - δ) / 2) ((zOf v σm 1 + δ) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith [hlo σm hσm])
    let ηE := ε / (‖D.s1Pinv t‖ + 1)
    have hηE : 0 < ηE := by positivity
    obtain ⟨η0, hη0, hη0_bd⟩ := D.Ψ_continuous_uniform τ hτ.le t ht (s1Lift + D.s1P t (mkE2 δ v)) ηE hηE
    let ρ := η0 / (‖D.s1P t‖ + 1)
    have hρ : 0 < ρ := by positivity
    rw [Metric.mem_nhds_iff]
    refine ⟨ρ, hρ, fun ⟨v', hv'⟩ hdist => ?_⟩
    have hdv : |v' - v| < ρ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    have hdiff_init : ‖(s1Lift + D.s1P t (mkE2 δ v')) - (s1Lift + D.s1P t (mkE2 δ v))‖ < η0 := by
      have hsub : (s1Lift + D.s1P t (mkE2 δ v')) - (s1Lift + D.s1P t (mkE2 δ v)) =
          D.s1P t (mkE2 δ v' - mkE2 δ v) := by rw [map_sub]; abel
      rw [hsub]
      have hmk : ‖mkE2 δ v' - mkE2 δ v‖ = |v' - v| := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      calc ‖D.s1P t (mkE2 δ v' - mkE2 δ v)‖ ≤ ‖D.s1P t‖ * ‖mkE2 δ v' - mkE2 δ v‖ := (D.s1P t).le_opNorm _
        _ = ‖D.s1P t‖ * |v' - v| := by rw [hmk]
        _ < (‖D.s1P t‖ + 1) * ρ := by nlinarith [norm_nonneg (D.s1P t)]
        _ = η0 := by dsimp only [ρ]; field_simp [show ‖D.s1P t‖ + 1 ≠ 0 by positivity]
    have hclose : ∀ σ ∈ Set.Icc 0 τ, |zOf v' σ 1 - zOf v σ 1| < ε := by
      intro σ hσ
      have hΨ := hη0_bd t ht (by simp [hη0]) _ hdiff_init (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
      have hzsub : zOf v' σ - zOf v σ =
          D.s1Pinv t (D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v')) -
            D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v))) := by
        dsimp only [zOf]; rw [← map_sub]; congr 1; abel
      calc |zOf v' σ 1 - zOf v σ 1| ≤ ‖zOf v' σ - zOf v σ‖ := by
              simpa [PiLp.sub_apply] using abs_coord_le_norm (zOf v' σ - zOf v σ) 1
        _ = ‖D.s1Pinv t (D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v')) -
              D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v)))‖ := by rw [hzsub]
        _ ≤ ‖D.s1Pinv t‖ * ‖D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v')) -
              D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v))‖ := (D.s1Pinv t).le_opNorm _
        _ < (‖D.s1Pinv t‖ + 1) * ηE := by nlinarith [norm_nonneg (D.s1Pinv t)]
        _ = ε := by dsimp only [ηE]; field_simp [show ‖D.s1Pinv t‖ + 1 ≠ 0 by positivity]
    refine ⟨τ, hτ, ?_, fun σ hσ => ?_⟩
    · have h := (abs_lt.mp (hclose τ ⟨hτ.le, le_rfl⟩)).1
      linarith [min_le_left ((zOf v τ 1 - δ) / 2) ((zOf v σm 1 + δ) / 2)]
    · have h := (abs_lt.mp (hclose σ hσ)).1
      have hm : zOf v σm 1 ≤ zOf v σ 1 := hmin hσ
      linarith [min_le_right ((zOf v τ 1 - δ) / 2) ((zOf v σm 1 + δ) / 2)]
  have hOM_open : IsOpen OM := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨v, hv⟩ ⟨τ, hτ, hlt, hhi⟩
    have hzc : Continuous (fun σ => zOf v σ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_iff_continuousAt.mpr fun σ => (hzOf_d v σ).continuousAt)
    obtain ⟨σM, hσM, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ.le⟩ hzc.continuousOn
    let ε := min ((-δ - zOf v τ 1) / 2) ((δ - zOf v σM 1) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith [hhi σM hσM])
    let ηE := ε / (‖D.s1Pinv t‖ + 1)
    have hηE : 0 < ηE := by positivity
    obtain ⟨η0, hη0, hη0_bd⟩ := D.Ψ_continuous_uniform τ hτ.le t ht (s1Lift + D.s1P t (mkE2 δ v)) ηE hηE
    let ρ := η0 / (‖D.s1P t‖ + 1)
    have hρ : 0 < ρ := by positivity
    rw [Metric.mem_nhds_iff]
    refine ⟨ρ, hρ, fun ⟨v', hv'⟩ hdist => ?_⟩
    have hdv : |v' - v| < ρ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    have hdiff_init : ‖(s1Lift + D.s1P t (mkE2 δ v')) - (s1Lift + D.s1P t (mkE2 δ v))‖ < η0 := by
      have hsub : (s1Lift + D.s1P t (mkE2 δ v')) - (s1Lift + D.s1P t (mkE2 δ v)) =
          D.s1P t (mkE2 δ v' - mkE2 δ v) := by rw [map_sub]; abel
      rw [hsub]
      have hmk : ‖mkE2 δ v' - mkE2 δ v‖ = |v' - v| := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      calc ‖D.s1P t (mkE2 δ v' - mkE2 δ v)‖ ≤ ‖D.s1P t‖ * ‖mkE2 δ v' - mkE2 δ v‖ := (D.s1P t).le_opNorm _
        _ = ‖D.s1P t‖ * |v' - v| := by rw [hmk]
        _ < (‖D.s1P t‖ + 1) * ρ := by nlinarith [norm_nonneg (D.s1P t)]
        _ = η0 := by dsimp only [ρ]; field_simp [show ‖D.s1P t‖ + 1 ≠ 0 by positivity]
    have hclose : ∀ σ ∈ Set.Icc 0 τ, |zOf v' σ 1 - zOf v σ 1| < ε := by
      intro σ hσ
      have hΨ := hη0_bd t ht (by simp [hη0]) _ hdiff_init (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
      have hzsub : zOf v' σ - zOf v σ =
          D.s1Pinv t (D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v')) -
            D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v))) := by
        dsimp only [zOf]; rw [← map_sub]; congr 1; abel
      calc |zOf v' σ 1 - zOf v σ 1| ≤ ‖zOf v' σ - zOf v σ‖ := by
              simpa [PiLp.sub_apply] using abs_coord_le_norm (zOf v' σ - zOf v σ) 1
        _ = ‖D.s1Pinv t (D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v')) -
              D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v)))‖ := by rw [hzsub]
        _ ≤ ‖D.s1Pinv t‖ * ‖D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v')) -
              D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v))‖ := (D.s1Pinv t).le_opNorm _
        _ < (‖D.s1Pinv t‖ + 1) * ηE := by nlinarith [norm_nonneg (D.s1Pinv t)]
        _ = ε := by dsimp only [ηE]; field_simp [show ‖D.s1Pinv t‖ + 1 ≠ 0 by positivity]
    refine ⟨τ, hτ, ?_, fun σ hσ => ?_⟩
    · have h := (abs_lt.mp (hclose τ ⟨hτ.le, le_rfl⟩)).2
      linarith [min_le_left ((-δ - zOf v τ 1) / 2) ((δ - zOf v σM 1) / 2)]
    · have h := (abs_lt.mp (hclose σ hσ)).2
      have hM : zOf v σ 1 ≤ zOf v σM 1 := hmax hσ
      linarith [min_le_right ((-δ - zOf v τ 1) / 2) ((δ - zOf v σM 1) / 2)]
  have hdisj : Disjoint OP OM := by
    rw [Set.disjoint_left]
    rintro v ⟨τ1, hτ1, hgt, hlo⟩ ⟨τ2, hτ2, hlt, hhi⟩
    rcases le_total τ1 τ2 with hle | hle
    · linarith [hhi τ1 ⟨hτ1.le, hle⟩]
    · linarith [hlo τ2 ⟨hτ2.le, hle⟩]
  have htop_mem : (⟨δ, ⟨by linarith, le_rfl⟩⟩ : Set.Icc (-δ) δ) ∈ OP := by
    have hd0 : HasDerivAt (fun σ => zOf δ σ 1) (-(W (mkE2 δ δ) 1)) 0 := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 (hzOf_d δ 0)
      simpa [Function.comp_def, hzOf_0 δ, W] using h
    have hpos_d : 0 < -(W (mkE2 δ δ) 1) := by
      have hb := (hbd_W (mkE2 δ δ) ⟨by simp [abs_of_pos hδ], by simp [abs_of_pos hδ]⟩).2
      simp only [mkE2_one] at hb
      nlinarith [(abs_le.mp hb).2]
    obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd0)
      (-(W (mkE2 δ δ) 1)) hpos_d
    obtain ⟨η', hη', hη'_bd⟩ := Metric.continuousAt_iff.mp hd0.continuousAt δ hδ
    let τ := min (η / 2) (η' / 2)
    have hτ : 0 < τ := lt_min (half_pos hη) (half_pos hη')
    refine ⟨τ, hτ, ?_, fun σ hσ => ?_⟩
    · have hdist : dist τ 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_pos hτ]; linarith [min_le_left (η / 2) (η' / 2)]
      have hlt := hη_bd (show τ ∈ ({0}ᶜ : Set ℝ) by simp [hτ.ne']) hdist
      rw [Real.dist_eq, slope_def_field, sub_zero, hzOf_0 δ, mkE2_one] at hlt
      have hpos_sl : 0 < (zOf δ τ 1 - δ) / τ := by linarith [(abs_lt.mp hlt).1]
      have := (div_pos_iff_of_pos_right hτ).mp hpos_sl; linarith
    · have hdist : dist σ 0 < η' := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
        exact hσ.2.trans_lt (by linarith [min_le_right (η / 2) (η' / 2)])
      have hlt := hη'_bd hdist
      rw [Real.dist_eq, hzOf_0 δ, mkE2_one] at hlt
      linarith [(abs_lt.mp hlt).1]
  have hbot_mem : (⟨-δ, ⟨le_rfl, by linarith⟩⟩ : Set.Icc (-δ) δ) ∈ OM := by
    have hd0 : HasDerivAt (fun σ => zOf (-δ) σ 1) (-(W (mkE2 δ (-δ)) 1)) 0 := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 (hzOf_d (-δ) 0)
      simpa [Function.comp_def, hzOf_0 (-δ), W] using h
    have hneg_d : -(W (mkE2 δ (-δ)) 1) < 0 := by
      have hb := (hbd_W (mkE2 δ (-δ)) ⟨by simp [abs_of_pos hδ], by simp [abs_neg, abs_of_pos hδ]⟩).2
      simp only [mkE2_one] at hb
      nlinarith [(abs_le.mp hb).1]
    obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd0)
      (W (mkE2 δ (-δ)) 1) (by linarith)
    obtain ⟨η', hη', hη'_bd⟩ := Metric.continuousAt_iff.mp hd0.continuousAt δ hδ
    let τ := min (η / 2) (η' / 2)
    have hτ : 0 < τ := lt_min (half_pos hη) (half_pos hη')
    refine ⟨τ, hτ, ?_, fun σ hσ => ?_⟩
    · have hdist : dist τ 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_pos hτ]; linarith [min_le_left (η / 2) (η' / 2)]
      have hlt := hη_bd (show τ ∈ ({0}ᶜ : Set ℝ) by simp [hτ.ne']) hdist
      rw [Real.dist_eq, slope_def_field, sub_zero, hzOf_0 (-δ), mkE2_one] at hlt
      have hneg_sl : (zOf (-δ) τ 1 - (-δ)) / τ < 0 := by linarith [(abs_lt.mp hlt).2]
      have := (div_neg_iff.mp hneg_sl).resolve_left (fun h => by linarith [h.2])
      linarith [this.1]
    · have hdist : dist σ 0 < η' := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
        exact hσ.2.trans_lt (by linarith [min_le_right (η / 2) (η' / 2)])
      have hlt := hη'_bd hdist
      rw [Real.dist_eq, hzOf_0 (-δ), mkE2_one] at hlt
      linarith [(abs_lt.mp hlt).2]
  have hconn : ConnectedSpace (Set.Icc (-δ) δ) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by linarith : -δ ≤ δ))
  have hnot_cov : ¬ (OP ∪ OM = Set.univ) := by
    intro hcov
    have hclopen : IsClopen OP := by
      refine ⟨?_, hOP_open⟩
      have heq : OPᶜ = OM := by
        ext v; constructor
        · intro hv
          have : v ∈ OP ∪ OM := by rw [hcov]; trivial
          exact this.resolve_left hv
        · intro hv h1; exact Set.disjoint_left.mp hdisj h1 hv
      rw [← isOpen_compl_iff, heq]; exact hOM_open
    have huniv := hclopen.eq_univ ⟨_, htop_mem⟩
    have hbot_in : (⟨-δ, ⟨le_rfl, by linarith⟩⟩ : Set.Icc (-δ) δ) ∈ OP := by rw [huniv]; trivial
    exact Set.disjoint_left.mp hdisj hbot_in hbot_mem
  have hex_out : ∃ v : Set.Icc (-δ) δ, v ∉ OP ∧ v ∉ OM := by
    by_contra h
    push Not at h
    apply hnot_cov
    ext v; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases h1 : v ∈ OP
    · exact Or.inl h1
    · exact Or.inr (h v h1)
  obtain ⟨⟨v₀, hv₀⟩, hnotP, hnotM⟩ := hex_out
  refine ⟨v₀, hv₀, ?_⟩
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ (δ < |zOf v₀ τ 0| ∨ δ < |zOf v₀ τ 1|)}
  have hS_ne : S.Nonempty := by
    obtain ⟨τ, hτ0, hbad⟩ := hnot
    refine ⟨τ, hτ0, ?_⟩
    by_cases h0 : δ < |zOf v₀ τ 0|
    · exact Or.inl h0
    · push Not at h0
      exact Or.inr (lt_of_not_ge fun h1 => hbad ⟨h0, h1⟩)
  have hS_bdd : BddBelow S := ⟨0, fun τ hτ => hτ.1⟩
  let τ₁ := sInf S
  have hτ₁_nn : 0 ≤ τ₁ := le_csInf hS_ne fun τ hτ => hτ.1
  have hzc : Continuous (zOf v₀) :=
    continuous_iff_continuousAt.mpr fun τ => (hzOf_d v₀ τ).continuousAt
  have hstay_before : ∀ τ ∈ Set.Ico 0 τ₁, zOf v₀ τ ∈ boxDelta δ := by
    intro τ hτ
    by_contra hbad
    have hmem : τ ∈ S := by
      refine ⟨hτ.1, ?_⟩
      by_cases h0 : δ < |zOf v₀ τ 0|
      · exact Or.inl h0
      · push Not at h0; exact Or.inr (lt_of_not_ge fun h1 => hbad ⟨h0, h1⟩)
    exact absurd (csInf_le hS_bdd hmem) (not_le.mpr hτ.2)
  have hbox_τ₁ : zOf v₀ τ₁ ∈ boxDelta δ := by
    rcases eq_or_lt_of_le hτ₁_nn with h0 | hpos
    · rw [← h0, hzOf_0 v₀]
      exact ⟨by simp [abs_of_pos hδ], abs_le.mpr hv₀⟩
    · have hlim : Filter.Tendsto (fun k : ℕ => τ₁ - τ₁ / ((k : ℝ) + 2)) Filter.atTop (nhds τ₁) := by
        have h1 : Filter.Tendsto (fun k : ℕ => τ₁ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
          simpa [Nat.cast_add, add_assoc, one_add_one_eq_two, div_eq_mul_inv] using this.const_mul τ₁
        simpa using tendsto_const_nhds.sub h1
      have hmem_k : ∀ k : ℕ, τ₁ - τ₁ / ((k : ℝ) + 2) ∈ Set.Ico 0 τ₁ := fun k => by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hdiv : τ₁ / ((k : ℝ) + 2) ≤ τ₁ / 2 := div_le_div_of_nonneg_left hpos.le (by norm_num) hk2
        exact ⟨by linarith, by linarith [div_pos hpos (by linarith : (0 : ℝ) < (k : ℝ) + 2)]⟩
      exact ⟨le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hzc).abs.tendsto τ₁).comp hlim)
          (Filter.Eventually.of_forall fun k => (hstay_before _ (hmem_k k)).1),
        le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hzc).abs.tendsto τ₁).comp hlim)
          (Filter.Eventually.of_forall fun k => (hstay_before _ (hmem_k k)).2)⟩
  have hexit_v : |zOf v₀ τ₁ 1| = δ := by
    by_contra hne_v
    have hv_lt : |zOf v₀ τ₁ 1| < δ := lt_of_le_of_ne hbox_τ₁.2 hne_v
    have hu_stay : ∃ ε > 0, ∀ τ ∈ Set.Icc τ₁ (τ₁ + ε), |zOf v₀ τ 0| ≤ δ := by
      rcases lt_or_eq_of_le hbox_τ₁.1 with hu_lt | hu_eq
      · obtain ⟨η, hη, hη_bd⟩ := Metric.continuousAt_iff.mp
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hzc).abs.continuousAt (x := τ₁))
          (δ - |zOf v₀ τ₁ 0|) (by linarith)
        refine ⟨η / 2, half_pos hη, fun τ hτ => ?_⟩
        have hd : dist τ τ₁ < η := by rw [Real.dist_eq, abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.2]
        have h := hη_bd hd
        simp only [Real.dist_eq, Function.comp_apply, proj0_apply] at h
        linarith [(abs_lt.mp h).2]
      · have hd_u2 : HasDerivAt (fun τ => (zOf v₀ τ 0) ^ 2) (2 * zOf v₀ τ₁ 0 * (-(W (zOf v₀ τ₁) 0))) τ₁ := by
          have h1 : HasDerivAt (fun τ => zOf v₀ τ 0) (-(W (zOf v₀ τ₁) 0)) τ₁ := by
            simpa [Function.comp_def, W] using
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ₁ (hzOf_d v₀ τ₁)
          have h2 := h1.fun_mul h1
          have hfn : (fun τ => zOf v₀ τ 0 * zOf v₀ τ 0) = fun τ => (zOf v₀ τ 0) ^ 2 := by funext τ; ring
          have hval : (-(W (zOf v₀ τ₁) 0)) * zOf v₀ τ₁ 0 + zOf v₀ τ₁ 0 * (-(W (zOf v₀ τ₁) 0)) =
              2 * zOf v₀ τ₁ 0 * (-(W (zOf v₀ τ₁) 0)) := by ring
          rw [hfn, hval] at h2; exact h2
        have hneg : 2 * zOf v₀ τ₁ 0 * (-(W (zOf v₀ τ₁) 0)) < 0 := by
          have hb := (hbd_W (zOf v₀ τ₁) hbox_τ₁).1
          have hu2 : (zOf v₀ τ₁ 0) ^ 2 = δ ^ 2 := by rw [← sq_abs, hu_eq]
          have hprod : |zOf v₀ τ₁ 0 * (W (zOf v₀ τ₁) 0 - D.s1LamP t * zOf v₀ τ₁ 0)| ≤ 2 * μ₀ * δ ^ 2 := by
            rw [abs_mul, hu_eq]
            calc δ * |W (zOf v₀ τ₁) 0 - D.s1LamP t * zOf v₀ τ₁ 0|
                ≤ δ * (2 * μ₀ * δ) := mul_le_mul_of_nonneg_left hb hδ.le
              _ = 2 * μ₀ * δ ^ 2 := by ring
          have hlo := (abs_le.mp hprod).1
          have hpos : 0 < μ₀ * δ ^ 2 := by positivity
          nlinarith
        obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd_u2)
          (-(2 * zOf v₀ τ₁ 0 * (-(W (zOf v₀ τ₁) 0)))) (by linarith)
        refine ⟨η / 2, half_pos hη, fun τ hτ => ?_⟩
        rcases eq_or_lt_of_le hτ.1 with rfl | hgt
        · exact hbox_τ₁.1
        · have hd : dist τ τ₁ < η := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hτ.2]
          have h := hη_bd (show τ ∈ ({τ₁}ᶜ : Set ℝ) by simp [hgt.ne']) hd
          rw [Real.dist_eq, slope_def_field] at h
          have hneg_sl : ((zOf v₀ τ 0) ^ 2 - (zOf v₀ τ₁ 0) ^ 2) / (τ - τ₁) < 0 := by
            linarith [(abs_lt.mp h).2]
          have hlt_sq : (zOf v₀ τ 0) ^ 2 < δ ^ 2 := by
            have hu2 : (zOf v₀ τ₁ 0) ^ 2 = δ ^ 2 := by rw [← sq_abs, hu_eq]
            have := (div_neg_iff.mp hneg_sl).resolve_left (fun h => by linarith [h.2])
            linarith [this.1]
          rw [← sq_abs] at hlt_sq
          nlinarith [abs_nonneg (zOf v₀ τ 0)]
    obtain ⟨ε1, hε1, hε1_bd⟩ := hu_stay
    obtain ⟨ε2, hε2, hε2_bd⟩ := Metric.continuousAt_iff.mp
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hzc).abs.continuousAt (x := τ₁))
      (δ - |zOf v₀ τ₁ 1|) (by linarith)
    let ε := min ε1 (ε2 / 2)
    have hε : 0 < ε := lt_min hε1 (half_pos hε2)
    have hlb : τ₁ + ε ≤ τ₁ := le_csInf hS_ne fun τ hτ => by
      by_contra hlt
      push Not at hlt
      by_cases hlt1 : τ < τ₁
      · have hb := hstay_before τ ⟨hτ.1, hlt1⟩
        rcases hτ.2 with h0 | h1 <;> linarith [hb.1, hb.2]
      · push Not at hlt1
        have h0 := hε1_bd τ ⟨hlt1, by linarith [min_le_left ε1 (ε2 / 2)]⟩
        have hd : dist τ τ₁ < ε2 := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [min_le_right ε1 (ε2 / 2)]
        have h1 := hε2_bd hd
        simp only [Real.dist_eq, Function.comp_apply, proj1_apply] at h1
        rcases hτ.2 with hb0 | hb1 <;> linarith [(abs_lt.mp h1).2]
    linarith
  have hstrict_before : ∀ σ ∈ Set.Ico 0 τ₁, -δ < zOf v₀ σ 1 ∧ zOf v₀ σ 1 < δ := by
    intro σ hσ
    have hb := hstay_before σ hσ
    constructor
    · by_contra hle
      have heq : zOf v₀ σ 1 = -δ := le_antisymm (le_of_not_gt hle) (abs_le.mp hb.2).1
      have hd1 : HasDerivAt (fun r => zOf v₀ r 1) (-(W (zOf v₀ σ) 1)) σ := by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt σ (hzOf_d v₀ σ)
        simpa [Function.comp_def, W] using h
      have hneg_d : -(W (zOf v₀ σ) 1) < 0 := by
        have hbw := (hbd_W (zOf v₀ σ) hb).2
        rw [heq] at hbw; nlinarith [(abs_le.mp hbw).1]
      obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd1)
        (W (zOf v₀ σ) 1) (by linarith)
      let σ' := σ + min ((τ₁ - σ) / 2) (η / 2)
      have hσ'_gt : σ < σ' := by
        dsimp only [σ']
        have hpos : 0 < min ((τ₁ - σ) / 2) (η / 2) := lt_min (half_pos (by linarith [hσ.2])) (half_pos hη)
        linarith
      have hσ'_lt : σ' < τ₁ := by dsimp only [σ']; linarith [min_le_left ((τ₁ - σ) / 2) (η / 2), hσ.2]
      have hd : dist σ' σ < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [σ']; linarith [min_le_right ((τ₁ - σ) / 2) (η / 2)]
      have h := hη_bd (show σ' ∈ ({σ}ᶜ : Set ℝ) by simp [hσ'_gt.ne']) hd
      rw [Real.dist_eq, slope_def_field, heq] at h
      have hneg_sl : (zOf v₀ σ' 1 - (-δ)) / (σ' - σ) < 0 := by linarith [(abs_lt.mp h).2]
      have hlt_neg : zOf v₀ σ' 1 < -δ := by
        have := (div_neg_iff.mp hneg_sl).resolve_left (fun h => by linarith [h.2]); linarith [this.1]
      have hb' := hstay_before σ' ⟨by linarith [hσ.1], hσ'_lt⟩
      linarith [(abs_le.mp hb'.2).1]
    · by_contra hge
      have heq : zOf v₀ σ 1 = δ := le_antisymm (abs_le.mp hb.2).2 (le_of_not_gt hge)
      have hd1 : HasDerivAt (fun r => zOf v₀ r 1) (-(W (zOf v₀ σ) 1)) σ := by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt σ (hzOf_d v₀ σ)
        simpa [Function.comp_def, W] using h
      have hpos_d : 0 < -(W (zOf v₀ σ) 1) := by
        have hbw := (hbd_W (zOf v₀ σ) hb).2
        rw [heq] at hbw; nlinarith [(abs_le.mp hbw).2]
      obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd1)
        (-(W (zOf v₀ σ) 1)) hpos_d
      let σ' := σ + min ((τ₁ - σ) / 2) (η / 2)
      have hσ'_gt : σ < σ' := by
        dsimp only [σ']
        have hpos : 0 < min ((τ₁ - σ) / 2) (η / 2) := lt_min (half_pos (by linarith [hσ.2])) (half_pos hη)
        linarith
      have hσ'_lt : σ' < τ₁ := by dsimp only [σ']; linarith [min_le_left ((τ₁ - σ) / 2) (η / 2), hσ.2]
      have hd : dist σ' σ < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [σ']; linarith [min_le_right ((τ₁ - σ) / 2) (η / 2)]
      have h := hη_bd (show σ' ∈ ({σ}ᶜ : Set ℝ) by simp [hσ'_gt.ne']) hd
      rw [Real.dist_eq, slope_def_field, heq] at h
      have hpos_sl : 0 < (zOf v₀ σ' 1 - δ) / (σ' - σ) := by linarith [(abs_lt.mp h).1]
      have hgt_pos : δ < zOf v₀ σ' 1 := by
        have := (div_pos_iff_of_pos_right (by linarith : 0 < σ' - σ)).mp hpos_sl; linarith
      have hb' := hstay_before σ' ⟨by linarith [hσ.1], hσ'_lt⟩
      linarith [(abs_le.mp hb'.2).2]
  rcases eq_or_eq_neg_of_abs_eq hexit_v with hvP | hvM
  · apply hnotP
    have hd1 : HasDerivAt (fun r => zOf v₀ r 1) (-(W (zOf v₀ τ₁) 1)) τ₁ := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ₁ (hzOf_d v₀ τ₁)
      simpa [Function.comp_def, W] using h
    have hpos_d : 0 < -(W (zOf v₀ τ₁) 1) := by
      have hbw := (hbd_W (zOf v₀ τ₁) hbox_τ₁).2
      rw [hvP] at hbw; nlinarith [(abs_le.mp hbw).2]
    obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd1)
      (-(W (zOf v₀ τ₁) 1)) hpos_d
    obtain ⟨η', hη', hη'_bd⟩ := Metric.continuousAt_iff.mp hd1.continuousAt δ hδ
    let ε := min (η / 2) (η' / 2)
    have hε : 0 < ε := lt_min (half_pos hη) (half_pos hη')
    refine ⟨τ₁ + ε, by linarith, ?_, fun σ hσ => ?_⟩
    · have hd : dist (τ₁ + ε) τ₁ < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]; linarith [min_le_left (η / 2) (η' / 2)]
      have h := hη_bd (show τ₁ + ε ∈ ({τ₁}ᶜ : Set ℝ) by simp [hε.ne']) hd
      rw [Real.dist_eq, slope_def_field, add_sub_cancel_left, hvP] at h
      have hpos_sl : 0 < (zOf v₀ (τ₁ + ε) 1 - δ) / ε := by linarith [(abs_lt.mp h).1]
      have := (div_pos_iff_of_pos_right hε).mp hpos_sl; linarith
    · by_cases hlt : σ < τ₁
      · exact (hstrict_before σ ⟨hσ.1, hlt⟩).1
      · push Not at hlt
        have hd : dist σ τ₁ < η' := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          exact (by linarith [hσ.2] : σ - τ₁ ≤ ε).trans_lt (by linarith [min_le_right (η / 2) (η' / 2)])
        have h := hη'_bd hd; rw [Real.dist_eq, hvP] at h; linarith [(abs_lt.mp h).1]
  · apply hnotM
    have hd1 : HasDerivAt (fun r => zOf v₀ r 1) (-(W (zOf v₀ τ₁) 1)) τ₁ := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt τ₁ (hzOf_d v₀ τ₁)
      simpa [Function.comp_def, W] using h
    have hneg_d : -(W (zOf v₀ τ₁) 1) < 0 := by
      have hbw := (hbd_W (zOf v₀ τ₁) hbox_τ₁).2
      rw [hvM] at hbw; nlinarith [(abs_le.mp hbw).1]
    obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hd1)
      (W (zOf v₀ τ₁) 1) (by linarith)
    obtain ⟨η', hη', hη'_bd⟩ := Metric.continuousAt_iff.mp hd1.continuousAt δ hδ
    let ε := min (η / 2) (η' / 2)
    have hε : 0 < ε := lt_min (half_pos hη) (half_pos hη')
    refine ⟨τ₁ + ε, by linarith, ?_, fun σ hσ => ?_⟩
    · have hd : dist (τ₁ + ε) τ₁ < η := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]; linarith [min_le_left (η / 2) (η' / 2)]
      have h := hη_bd (show τ₁ + ε ∈ ({τ₁}ᶜ : Set ℝ) by simp [hε.ne']) hd
      rw [Real.dist_eq, slope_def_field, add_sub_cancel_left, hvM] at h
      have hneg_sl : (zOf v₀ (τ₁ + ε) 1 - (-δ)) / ε < 0 := by linarith [(abs_lt.mp h).2]
      have := (div_neg_iff.mp hneg_sl).resolve_left (fun h => by linarith [h.2]); linarith [this.1]
    · by_cases hlt : σ < τ₁
      · exact (hstrict_before σ ⟨hσ.1, hlt⟩).2
      · push Not at hlt
        have hd : dist σ τ₁ < η' := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith)]
          exact (by linarith [hσ.2] : σ - τ₁ ≤ ε).trans_lt (by linarith [min_le_right (η / 2) (η' / 2)])
        have h := hη'_bd hd; rw [Real.dist_eq, hvM] at h; linarith [(abs_lt.mp h).2]

/-- Ważewski branch at `s₁ = (π/2, 0)`: produces a continuous curve `qLift : [0, 1] → E2` inside
the local stable manifold of `s1Lift` with `|qLift t 1| < π/4`, `V t (qLift t) ≠ 0`, and
`fE2 t s1Lift < fE2 t (qLift t)`. -/
private lemma s1_wazewski_branch :
    ∃ qLift : Set.Icc (0 : ℝ) 1 → E2,
      Continuous qLift ∧
      (∀ t : Set.Icc (0 : ℝ) 1, |qLift t 1| < Real.pi / 4) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun s => D.Ψ t.1 (-s) (qLift t)) Filter.atTop (nhds s1Lift)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, D.V t.1 (qLift t) ≠ 0) ∧
      (∀ t : Set.Icc (0 : ℝ) 1, fE2 t.1 s1Lift < fE2 t.1 (qLift t)) := by
  obtain ⟨μ₀, δ, hμ₀, hδ, hμ₀_bd, hP_small, hLip_all⟩ := D.s1_uniform_conley
  obtain ⟨_, _, hP_c, hPinv_c⟩ := D.continuousOn_s1_data
  let zOf : ℝ → ℝ → ℝ → E2 := fun t v τ =>
    D.s1Pinv t (D.Ψ t (-τ) (s1Lift + D.s1P t (mkE2 δ v)) - s1Lift)
  have hzOf_0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : ℝ, zOf t v 0 = mkE2 δ v := by
    intro t ht v; dsimp only [zOf]
    rw [neg_zero, D.Ψ_zero, add_sub_cancel_left, D.s1Pinv_s1P ht]
  have hzOf_d : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v τ : ℝ,
      HasDerivAt (zOf t v) (-(D.s1Pinv t (D.V t (s1Lift + D.s1P t (zOf t v τ))))) τ := by
    intro t ht v τ
    have h1 : HasDerivAt (fun σ => D.Ψ t (-σ) (s1Lift + D.s1P t (mkE2 δ v)))
        (-D.V t (D.Ψ t (-τ) (s1Lift + D.s1P t (mkE2 δ v)))) τ := by
      have h := (D.hasDerivAt_Ψ ht (s1Lift + D.s1P t (mkE2 δ v)) (-τ)).scomp τ (hasDerivAt_neg τ)
      simpa [Function.comp_def] using h
    have h2 := (D.s1Pinv t).hasFDerivAt.comp_hasDerivAt τ (h1.sub_const s1Lift)
    have heq : D.s1Pinv t (-D.V t (D.Ψ t (-τ) (s1Lift + D.s1P t (mkE2 δ v)))) =
        -(D.s1Pinv t (D.V t (s1Lift + D.s1P t (zOf t v τ)))) := by
      dsimp only [zOf]
      rw [map_neg, D.s1P_s1Pinv ht, add_sub_cancel]
    simpa [zOf, Function.comp_def, heq] using h2
  have hex_v0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ v₀ ∈ Set.Icc (-δ) δ, ∀ τ ≥ 0, zOf t v₀ τ ∈ boxDelta δ := fun t ht =>
    D.s1_wazewski_exists hμ₀ hδ ht (hμ₀_bd t ht).1 (hμ₀_bd t ht).2 (hLip_all t ht)
  have huniq_v0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v₁ v₂ : ℝ,
      (∀ τ ≥ 0, zOf t v₁ τ ∈ boxDelta δ) → (∀ τ ≥ 0, zOf t v₂ τ ∈ boxDelta δ) → v₁ = v₂ := by
    intro t ht v₁ v₂ hb1 hb2
    have hcone := cone_lyapunov_stable hδ hμ₀ (hμ₀_bd t ht).1 (hμ₀_bd t ht).2 (hLip_all t ht)
      (z₁ := fun s => zOf t v₁ (-s)) (z₂ := fun s => zOf t v₂ (-s))
      (fun s _ => by
        have h := (hzOf_d t ht v₁ (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using h)
      (fun s _ => by
        have h := (hzOf_d t ht v₂ (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using h)
      (fun s hs => hb1 (-s) (by linarith))
      (fun s hs => hb2 (-s) (by linarith))
    simp only [neg_zero, hzOf_0 t ht, mkE2_zero, mkE2_one, sub_self, abs_zero] at hcone
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hcone (abs_nonneg _)))
  let v0 : Set.Icc (0 : ℝ) 1 → ℝ := fun t => (hex_v0 t.1 t.2).choose
  have hv0_mem : ∀ t : Set.Icc (0 : ℝ) 1, v0 t ∈ Set.Icc (-δ) δ := fun t => (hex_v0 t.1 t.2).choose_spec.1
  have hv0_box : ∀ t : Set.Icc (0 : ℝ) 1, ∀ τ ≥ 0, zOf t.1 (v0 t) τ ∈ boxDelta δ :=
    fun t => (hex_v0 t.1 t.2).choose_spec.2
  have hv0_cont : Continuous v0 := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_contra hnc
    rw [Metric.continuousAt_iff] at hnc
    push Not at hnc
    obtain ⟨ε, hε, hbad⟩ := hnc
    have hseq : ∀ n : ℕ, ∃ tn : Set.Icc (0 : ℝ) 1, dist tn t₀ < 1 / ((n : ℝ) + 1) ∧ ε ≤ |v0 tn - v0 t₀| := by
      intro n
      obtain ⟨tn, hdn, hge⟩ := hbad (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨tn, hdn, by simpa [Real.dist_eq] using hge⟩
    choose tn htn_dist htn_ge using hseq
    obtain ⟨vstar, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun n => hv0_mem (tn n))
    have htn_lim : Filter.Tendsto (fun k => (tn (φ k)).1) Filter.atTop (nhds t₀.1) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
      refine ⟨N, fun k hk => ?_⟩
      have h1 := htn_dist (φ k)
      rw [Subtype.dist_eq] at h1
      have hφk : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      have h2 : 1 / ((φ k : ℝ) + 1) < η := by
        have hpos : 0 < (φ k : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hpos]
        have hlt : 1 < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
        nlinarith
      exact h1.trans h2
    have hdiff_v : ε ≤ |vstar - v0 t₀| :=
      ge_of_tendsto ((hφ_lim.sub tendsto_const_nhds).abs) (Filter.Eventually.of_forall fun k => htn_ge (φ k))
    have hvstar_box : ∀ τ ≥ 0, zOf t₀.1 vstar τ ∈ boxDelta δ := by
      intro τ hτ
      have hlim_z : Filter.Tendsto (fun k => zOf (tn (φ k)).1 (v0 (tn (φ k))) τ)
          Filter.atTop (nhds (zOf t₀.1 vstar τ)) := by
        have hP_lim : Filter.Tendsto (fun k => D.s1P (tn (φ k)).1) Filter.atTop (nhds (D.s1P t₀.1)) :=
          (hP_c t₀.1 t₀.2).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_lim
              (Filter.Eventually.of_forall fun k => (tn (φ k)).2))
        have hPinv_lim : Filter.Tendsto (fun k => D.s1Pinv (tn (φ k)).1) Filter.atTop (nhds (D.s1Pinv t₀.1)) :=
          (hPinv_c t₀.1 t₀.2).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htn_lim
              (Filter.Eventually.of_forall fun k => (tn (φ k)).2))
        have hmk_lim : Filter.Tendsto (fun k => mkE2 δ (v0 (tn (φ k)))) Filter.atTop (nhds (mkE2 δ vstar)) :=
          (continuous_mkE2.comp (continuous_const.prodMk continuous_id)).tendsto vstar |>.comp hφ_lim
        have hclm_app : ∀ {L : ℕ → E2 →L[ℝ] E2} {L₀ : E2 →L[ℝ] E2} {u : ℕ → E2} {u₀ : E2},
            Filter.Tendsto L Filter.atTop (nhds L₀) → Filter.Tendsto u Filter.atTop (nhds u₀) →
            Filter.Tendsto (fun k => L k (u k)) Filter.atTop (nhds (L₀ u₀)) :=
          fun {L L₀ u u₀} hL hu =>
            ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E2) (F := E2)).continuous.tendsto (L₀, u₀)).comp
              (hL.prodMk_nhds hu)
        have hinit_lim : Filter.Tendsto (fun k => s1Lift + D.s1P (tn (φ k)).1 (mkE2 δ (v0 (tn (φ k)))))
            Filter.atTop (nhds (s1Lift + D.s1P t₀.1 (mkE2 δ vstar))) :=
          tendsto_const_nhds.add (hclm_app hP_lim hmk_lim)
        have hΨ_lim : Filter.Tendsto
            (fun k => D.Ψ (tn (φ k)).1 (-τ) (s1Lift + D.s1P (tn (φ k)).1 (mkE2 δ (v0 (tn (φ k))))))
            Filter.atTop (nhds (D.Ψ t₀.1 (-τ) (s1Lift + D.s1P t₀.1 (mkE2 δ vstar)))) := by
          rw [Metric.tendsto_atTop]
          intro ρ hρ
          obtain ⟨η, hη, hη_bd⟩ := D.Ψ_continuous_uniform τ hτ t₀.1 t₀.2 (s1Lift + D.s1P t₀.1 (mkE2 δ vstar)) ρ hρ
          obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp htn_lim η hη
          obtain ⟨K2, hK2⟩ := Metric.tendsto_atTop.mp hinit_lim η hη
          refine ⟨max K1 K2, fun k hk => ?_⟩
          rw [dist_eq_norm]
          exact hη_bd (tn (φ k)).1 (tn (φ k)).2 (by simpa [Real.dist_eq] using hK1 k ((le_max_left K1 K2).trans hk))
            _ (by simpa [dist_eq_norm] using hK2 k ((le_max_right K1 K2).trans hk))
            (-τ) ⟨le_rfl, by linarith⟩
        exact hclm_app hPinv_lim (hΨ_lim.sub tendsto_const_nhds)
      exact ⟨le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).tendsto _).comp hlim_z)
          (Filter.Eventually.of_forall fun k => (hv0_box (tn (φ k)) τ hτ).1),
        le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs).tendsto _).comp hlim_z)
          (Filter.Eventually.of_forall fun k => (hv0_box (tn (φ k)) τ hτ).2)⟩
    have heq := huniq_v0 t₀.1 t₀.2 vstar (v0 t₀) hvstar_box (hv0_box t₀)
    rw [heq, sub_self, abs_zero] at hdiff_v
    linarith
  let qLift : Set.Icc (0 : ℝ) 1 → E2 := fun t => s1Lift + D.s1P t.1 (mkE2 δ (v0 t))
  have hlim_z_all : ∀ t : Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun s => zOf t.1 (v0 t) s) Filter.atTop (nhds 0) := by
    intro t
    have hlim0 : Filter.Tendsto (fun s => zOf t.1 (v0 t) (-s)) Filter.atBot (nhds 0) :=
      cone_tendsto_zero_stable hδ hμ₀ (hμ₀_bd t.1 t.2).1 (hμ₀_bd t.1 t.2).2
        (by simp [(D.V_zero_iff t.2 s1Lift).mpr (s1_crit t.2)])
        (hLip_all t.1 t.2)
        (fun s _ => by
          have h := (hzOf_d t.1 t.2 (v0 t) (-s)).scomp s (hasDerivAt_neg s)
          simpa [Function.comp_def] using h)
        (fun s hs => hv0_box t (-s) (by linarith))
    have h := hlim0.comp Filter.tendsto_neg_atTop_atBot
    simpa [Function.comp_def, neg_neg] using h
  have hlim_q_all : ∀ t : Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun s => D.Ψ t.1 (-s) (qLift t)) Filter.atTop (nhds s1Lift) := by
    intro t
    have hP_lim : Filter.Tendsto (fun s => s1Lift + D.s1P t.1 (zOf t.1 (v0 t) s))
        Filter.atTop (nhds (s1Lift + D.s1P t.1 0)) :=
      tendsto_const_nhds.add ((D.s1P t.1).continuous.tendsto 0 |>.comp (hlim_z_all t))
    rw [map_zero, add_zero] at hP_lim
    refine hP_lim.congr fun s => ?_
    dsimp only [zOf, qLift]
    rw [D.s1P_s1Pinv t.2, add_sub_cancel]
  have hVne_all : ∀ t : Set.Icc (0 : ℝ) 1, D.V t.1 (qLift t) ≠ 0 := by
    intro t hV0
    have hcrit := (D.V_zero_iff t.2 (qLift t)).mp hV0
    have hfix : ∀ s : ℝ, D.Ψ t.1 (-s) (qLift t) = qLift t := fun s => D.Ψ_crit_fixed t.2 hcrit (-s)
    have hconst : ∀ s : ℝ, zOf t.1 (v0 t) s = mkE2 δ (v0 t) := fun s => by
      dsimp only [zOf]; rw [hfix s]; dsimp only [qLift]; rw [add_sub_cancel_left, D.s1Pinv_s1P t.2]
    have h0eq : mkE2 δ (v0 t) = 0 :=
      tendsto_nhds_unique (by simp_rw [hconst]; exact tendsto_const_nhds) (hlim_z_all t)
    have := congr_arg (fun w : E2 => w 0) h0eq
    simp only [mkE2_zero, PiLp.zero_apply] at this
    linarith
  refine ⟨qLift, ?_, ?_, hlim_q_all, hVne_all, ?_⟩
  · have hP_sub : Continuous (fun t : Set.Icc (0 : ℝ) 1 => D.s1P t.1) :=
      continuousOn_iff_continuous_domRestrict.mp hP_c
    have hmk_sub : Continuous (fun t : Set.Icc (0 : ℝ) 1 => mkE2 δ (v0 t)) :=
      continuous_mkE2.comp (continuous_const.prodMk hv0_cont)
    exact continuous_const.add
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E2) (F := E2)).continuous.comp (hP_sub.prodMk hmk_sub))
  · intro t
    have hbox : mkE2 δ (v0 t) ∈ boxDelta δ := ⟨by simp [abs_of_pos hδ], abs_le.mpr (hv0_mem t)⟩
    have hnorm := hP_small t.1 t.2 (mkE2 δ (v0 t)) hbox
    have hy : qLift t 1 = (D.s1P t.1 (mkE2 δ (v0 t))) 1 := by simp [qLift, s1Lift]
    rw [hy]
    exact (abs_coord_le_norm _ 1).trans_lt hnorm
  · intro t
    obtain ⟨c₀, _, _, hc₀, _, _, hcoerc, _, _⟩ := D.uniform_bounds
    have hhd := D.hasDerivAt_fE2_Ψ t.2 (qLift t) 0
    have hpos_d : 0 < D.g t.1 (pi2 (D.Ψ t.1 0 (qLift t))) (D.V t.1 (D.Ψ t.1 0 (qLift t)))
        (D.V t.1 (D.Ψ t.1 0 (qLift t))) := by
      rw [D.Ψ_zero]
      exact lt_of_lt_of_le (mul_pos hc₀ (sq_pos_of_pos (norm_pos_iff.mpr (hVne_all t)))) (hcoerc t.1 t.2 _ _)
    obtain ⟨η, hη, hη_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hhd) _ hpos_d
    have hdist : dist (-(η / 2)) 0 < η := by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hη)]; linarith
    have hlt := hη_bd (show -(η / 2) ∈ ({0}ᶜ : Set ℝ) by simp [(half_pos hη).ne']) hdist
    rw [Real.dist_eq, slope_def_field, sub_zero, D.Ψ_zero] at hlt
    have hpos_sl : 0 < (fE2 t.1 (D.Ψ t.1 (-(η / 2)) (qLift t)) - fE2 t.1 (qLift t)) / (-(η / 2)) := by
      linarith [(abs_lt.mp hlt).1]
    have hf_lt : fE2 t.1 (D.Ψ t.1 (-(η / 2)) (qLift t)) < fE2 t.1 (qLift t) := by
      have := (div_pos_iff.mp hpos_sl).resolve_left (fun h => by linarith [h.2])
      linarith [this.1]
    have hf_lim : Filter.Tendsto (fun s => fE2 t.1 (D.Ψ t.1 (-s) (qLift t))) Filter.atTop (nhds (fE2 t.1 s1Lift)) :=
      ((hasFDerivAt_fE2 t.1 s1Lift).continuousAt).tendsto.comp (hlim_q_all t)
    have hle_lim : fE2 t.1 s1Lift ≤ fE2 t.1 (D.Ψ t.1 (-(η / 2)) (qLift t)) :=
      le_of_tendsto hf_lim (Filter.eventually_atTop.mpr ⟨η / 2, fun s hs => D.fE2_Ψ_mono t.2 (qLift t) (by linarith)⟩)
    linarith

/-! ### Section 7: Final contradiction at `t = 0` and `t = 1` -/

private lemma contradiction (D : MetricData) : False := by
  obtain ⟨qLift, hq_cont, hq_y, hq_lim_s1, hq_Vne, hq_fgt⟩ := D.s1_wazewski_branch
  -- For every `t ∈ [0, 1]`, the ascending trajectory from `qLift t` converges to a unique `maxPt i t`!
  have hex_max : ∀ t : Set.Icc (0 : ℝ) 1,
      ∃ i : Fin 4, Filter.Tendsto (fun s => D.Φ t.1 (-s) (pi2 (qLift t))) Filter.atTop (nhds (maxPt i t.1)) := by
    intro t
    obtain ⟨c, hc_crit, hc_lim⟩ := D.Ψ_tendsto_crit t.2 (qLift t)
    rcases crit_trichotomy t.2 c hc_crit with ⟨i, hi⟩ | hsad | ⟨hmin_xx, hmin_yy⟩
    · refine ⟨i, ?_⟩
      rw [← hi]
      exact ((pi2_continuous.tendsto c).comp hc_lim).congr fun s => D.pi2_Ψ t.2 (qLift t) s
    · exfalso
      have hfc_ge : fE2 t.1 (qLift t) ≤ fE2 t.1 c :=
        ge_of_tendsto (((hasFDerivAt_fE2 t.1 c).continuousAt).tendsto.comp hc_lim)
          (Filter.eventually_atTop.mpr ⟨0, fun s hs => by simpa [D.Ψ_zero] using D.fE2_Ψ_mono t.2 (qLift t) hs⟩)
      have hne : pi2 c ≠ s1Pt := by
        intro heq
        have hf_eq : fE2 t.1 c = fE2 t.1 s1Lift := by
          unfold fE2; rw [← fTorus_pi2, heq, s1Pt, fTorus_pi2]
        linarith [hq_fgt t]
      have hx_un : pi2 (qLift t) ∈ unstableManifold (D.Φ t.1) (pi2 c) := by
        have h := ((pi2_continuous.tendsto c).comp (hc_lim.comp Filter.tendsto_neg_atBot_atTop))
        refine h.congr fun s => ?_
        have h1 := D.pi2_Ψ t.2 (qLift t) (-s)
        rwa [neg_neg] at h1
      have hx_st : pi2 (qLift t) ∈ stableManifold (D.Φ t.1) s1Pt := by
        have h := (pi2_continuous.tendsto s1Lift).comp (hq_lim_s1 t)
        refine h.congr fun s => ?_
        have h1 := D.pi2_Ψ t.2 (qLift t) (-s)
        rwa [neg_neg] at h1
      exact D.no_saddle_to_saddle t.2 hc_crit hsad (s1_crit t.2) (s1_saddle t.2) hne ⟨hx_un, hx_st⟩
    · exact absurd hc_lim (fun h => D.not_tendsto_min t.2 (hq_Vne t) hc_crit hmin_xx hmin_yy h)
  let e : Set.Icc (0 : ℝ) 1 → Fin 4 := fun t => (hex_max t).choose
  have he_spec : ∀ t : Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (fun s => D.Φ t.1 (-s) (pi2 (qLift t))) Filter.atTop (nhds (maxPt (e t) t.1)) :=
    fun t => (hex_max t).choose_spec
  have he_open : ∀ i : Fin 4, IsOpen {t : Set.Icc (0 : ℝ) 1 | e t = i} := by
    intro i
    have heq : {t : Set.Icc (0 : ℝ) 1 | e t = i} =
        (fun t : Set.Icc (0 : ℝ) 1 => (t, qLift t)) ⁻¹'
          {q : Set.Icc (0 : ℝ) 1 × E2 |
            Filter.Tendsto (fun s => D.Φ q.1.1 (-s) (pi2 q.2)) Filter.atTop (nhds (maxPt i q.1.1))} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · rintro rfl; exact he_spec t
      · intro hlim
        exact maxPt_injective t.1 (tendsto_nhds_unique (he_spec t) hlim)
    rw [heq]
    exact (D.basin_open i).preimage (continuous_id.prodMk hq_cont)
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let t1 : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have he0_eq_e1 : e t0 = e t1 := by
    have hconn : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
    let S : Set (Set.Icc (0 : ℝ) 1) := {t | e t = e t0}
    have hS_open : IsOpen S := he_open (e t0)
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff]
      have hcompl : Sᶜ = ⋃ j ∈ ({j : Fin 4 | j ≠ e t0} : Set (Fin 4)), {t : Set.Icc (0 : ℝ) 1 | e t = j} := by
        ext t; simp [S]
      rw [hcompl]
      exact isOpen_biUnion fun j _ => he_open j
    have huniv : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨t0, rfl⟩
    have hmem : t1 ∈ S := by rw [huniv]; trivial
    exact hmem.symm
  -- At `t = 0` and `t = 1`, `fRaw t x y = cos(2x) + 3 cos(2y)`, so `|y| < π/2` is an invariant barrier!
  have hbarrier_y : ∀ t : Set.Icc (0 : ℝ) 1,
      (∀ x y : ℝ, fRaw t.1 x y = Real.cos (2 * x) + 3 * Real.cos (2 * y)) →
      ∃ c : E2, pi2 c = maxPt (e t) t.1 ∧ |c 1| ≤ Real.pi / 2 := by
    intro t hf_form
    obtain ⟨c, _, hc_lim⟩ := D.Ψ_tendsto_crit t.2 (qLift t)
    have hpi_c : pi2 c = maxPt (e t) t.1 :=
      tendsto_nhds_unique (((pi2_continuous.tendsto c).comp hc_lim).congr fun s => D.pi2_Ψ t.2 (qLift t) s) (he_spec t)
    have hf_s1 : fE2 t.1 s1Lift = 2 := by
      unfold fE2; rw [hf_form]; simp only [s1Lift, mkE2_zero, mkE2_one,
        show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, mul_zero, Real.cos_zero]; norm_num
    have hstay_y : ∀ s ≥ 0, |(D.Ψ t.1 s (qLift t)) 1| < Real.pi / 2 := by
      intro s hs
      by_contra hnot
      push Not at hnot
      have hΨ_c : Continuous (fun τ => |(D.Ψ t.1 τ (qLift t)) 1|) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_iff_continuousAt.mpr fun τ => (D.hasDerivAt_Ψ t.2 (qLift t) τ).continuousAt)).abs
      have h0 : |(D.Ψ t.1 0 (qLift t)) 1| < Real.pi / 2 := by
        rw [D.Ψ_zero]; exact (hq_y t).trans (by linarith [Real.pi_pos])
      obtain ⟨s₁, hs₁, heq⟩ := intermediate_value_Icc hs hΨ_c.continuousOn ⟨h0.le, hnot⟩
      have hcos_y : Real.cos (2 * (D.Ψ t.1 s₁ (qLift t)) 1) = -1 := by
        rcases eq_or_eq_neg_of_abs_eq heq with hp | hm
        · rw [hp, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]
        · rw [hm, show 2 * -(Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      have hf_s1_le : fE2 t.1 (D.Ψ t.1 s₁ (qLift t)) ≤ -2 := by
        unfold fE2; rw [hf_form, hcos_y]; linarith [Real.cos_le_one (2 * (D.Ψ t.1 s₁ (qLift t)) 0)]
      have hmono := D.fE2_Ψ_mono t.2 (qLift t) hs₁.1
      dsimp only at hmono; rw [D.Ψ_zero] at hmono
      linarith [hq_fgt t]
    have hcy_le : |c 1| ≤ Real.pi / 2 :=
      le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs).tendsto c).comp hc_lim)
        (Filter.eventually_atTop.mpr ⟨0, fun s hs => (hstay_y s hs).le⟩)
    exact ⟨c, hpi_c, hcy_le⟩
  have hnot_pi : ∀ y : ℝ, |y| ≤ Real.pi / 2 → pi1 y ≠ pi1 Real.pi := by
    intro y hy hpi
    obtain ⟨k, hk⟩ := (pi1_eq_iff y Real.pi).mp hpi
    have h1 : |(2 * k + 1 : ℤ)| < 1 := by
      have hr : |((2 * k + 1 : ℤ) : ℝ)| * Real.pi < 1 * Real.pi := by
        have heq : ((2 * k + 1 : ℤ) : ℝ) * Real.pi = y := by push_cast; linarith
        rw [← abs_of_pos Real.pi_pos, ← abs_mul, heq, abs_of_pos Real.pi_pos]
        linarith [Real.pi_pos]
      exact_mod_cast lt_of_mul_lt_mul_right hr Real.pi_pos.le
    have hz : (2 * k + 1 : ℤ) = 0 := Int.abs_lt_one_iff.mp h1
    omega
  have hf0 : ∀ x y : ℝ, fRaw 0 x y = Real.cos (2 * x) + 3 * Real.cos (2 * y) := by
    intro x y; unfold fRaw Afun Bfun; simp; ring
  have hf1 : ∀ x y : ℝ, fRaw 1 x y = Real.cos (2 * x) + 3 * Real.cos (2 * y) := by
    intro x y; unfold fRaw Afun Bfun; simp [Real.sin_pi]; ring
  obtain ⟨c0, hc0_pi, hc0_y⟩ := hbarrier_y t0 hf0
  obtain ⟨c1, hc1_pi, hc1_y⟩ := hbarrier_y t1 hf1
  have hc0_snd : pi1 (c0 1) = pi1 (maxLift (e t0) 0 1) := congr_arg Prod.snd hc0_pi
  have hc1_snd : pi1 (c1 1) = pi1 (maxLift (e t1) 1 1) := congr_arg Prod.snd hc1_pi
  rw [← he0_eq_e1] at hc1_snd
  generalize e t0 = et0 at hc0_snd hc1_snd
  fin_cases et0
  · simp only [maxLift, mkE2_one, mul_one] at hc1_snd
    exact hnot_pi (c1 1) hc1_y hc1_snd
  · simp only [maxLift, mkE2_one, mul_one] at hc1_snd
    exact hnot_pi (c1 1) hc1_y hc1_snd
  · simp only [maxLift, mkE2_one, mul_zero, add_zero] at hc0_snd
    exact hnot_pi (c0 1) hc0_y hc0_snd
  · simp only [maxLift, mkE2_one, mul_zero, add_zero] at hc0_snd
    exact hnot_pi (c0 1) hc0_y hc0_snd

end MetricData

end OMA.MO489125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489125.main) := by
  intro hmain
  obtain ⟨g, hg_fam, hMS_all⟩ :=
    hmain 2 OMA.MO489125.Torus2 OMA.MO489125.fTorus
      OMA.MO489125.contMDiff_fTorus_joint (fun t ht => OMA.MO489125.isMorse_fTorus ht)
  let Φ : ℝ → ℝ → OMA.MO489125.Torus2 → OMA.MO489125.Torus2 := fun t =>
    if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hMS_all t ht).2.2.choose else fun _ p => p
  let D : OMA.MO489125.MetricData :=
    { g := g
      Φ := Φ
      hg_fam := hg_fam
      hΦ := fun t ht => by
        dsimp only [Φ]; rw [dif_pos ht]
        exact (hMS_all t ht).2.2.choose_spec.1
      hMS := fun t ht => by
        dsimp only [Φ]; rw [dif_pos ht]
        exact (hMS_all t ht).2.2.choose_spec.2 }
  exact D.contradiction
