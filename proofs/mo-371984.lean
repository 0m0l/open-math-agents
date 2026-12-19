import OMAStatements.S_mo_371984

/-!
Proof for mo-371984: `W^{2,3/2}(ℝ³) ⊂ W^{1,3}(ℝ³)`, and `W^{2,3/2}(ℝ³) ⊂ L^q(ℝ³)` (`1 ≤ q ≤ ∞`)
exactly for `3/2 ≤ q < ∞`.
* positive part: the Gagliardo–Nirenberg–Sobolev inequality of Mathlib applied to `u` and `Du`,
  plus an elementary `L^p` interpolation;
* `q < 3/2` fails by dilations `φ(x/R)`, `R → ∞`;
* `q = ∞` fails for `u_n = n⁻² ∑_{k < n³} φ(4^k x)`: `u_n(0) = n`, while the second derivatives of
  the pieces have disjoint supports, so `‖D²u_n‖_{3/2} ≤ ‖D²φ‖_{3/2}`.
-/

open MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace OMA.P371984
open OMA.S_mo_371984

lemma finrank_R3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin

lemma e0 (p : ℝ≥0∞) (u : R3 → ℝ) :
    eLpNorm (fun x => iteratedFDeriv ℝ 0 u x) p volume = eLpNorm u p volume :=
  eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun _ => norm_iteratedFDeriv_zero)

lemma e1 (p : ℝ≥0∞) (u : R3 → ℝ) :
    eLpNorm (fun x => iteratedFDeriv ℝ 1 u x) p volume = eLpNorm (fderiv ℝ u) p volume :=
  eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun _ => norm_iteratedFDeriv_one _)

lemma e2test (u : R3 → ℝ) (x : R3) :
    ‖iteratedFDeriv ℝ 2 u x‖ = ‖fderiv ℝ (fderiv ℝ u) x‖ := by
  have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (x := x) (n := 1)
  rw [norm_iteratedFDeriv_one] at h
  exact h.symm

lemma e2 (p : ℝ≥0∞) (u : R3 → ℝ) :
    eLpNorm (fun x => iteratedFDeriv ℝ 2 u x) p volume
      = eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume := by
  apply eLpNorm_congr_enorm_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [enorm_eq_nnnorm]
  congr 1
  exact NNReal.eq (e2test u x)

lemma sob1 (p : ℝ≥0∞) (u : R3 → ℝ) :
    sobolevNorm 1 p u = eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume := by
  simp only [sobolevNorm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [e0, e1]

lemma sob2 (p : ℝ≥0∞) (u : R3 → ℝ) :
    sobolevNorm 2 p u = eLpNorm u p volume + eLpNorm (fderiv ℝ u) p volume
      + eLpNorm (fderiv ℝ (fderiv ℝ u)) p volume := by
  simp only [sobolevNorm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  rw [e0, e1, e2]

lemma gns {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p p' : ℝ≥0} (hp : 1 ≤ p) (hp' : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - 3⁻¹) :
    ∃ K : ℝ≥0, ∀ v : R3 → F, ContDiff ℝ 1 v → HasCompactSupport v →
      eLpNorm v p' volume ≤ K * eLpNorm (fderiv ℝ v) p volume :=
  ⟨SNormLESNormFDerivOfEqConst F volume p, fun _ hv hc =>
    eLpNorm_le_eLpNorm_fderiv_of_eq volume hv hc hp (by rw [finrank_R3]; norm_num)
      (by rw [finrank_R3]; exact_mod_cast hp')⟩

lemma pw (x : ℝ≥0∞) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : x ^ b ≤ x ^ a + x ^ c := by
  rcases le_total x 1 with h | h
  · exact le_add_right (ENNReal.rpow_le_rpow_of_exponent_ge h hab)
  · exact le_add_left (ENNReal.rpow_le_rpow_of_exponent_le h hbc)

lemma interp_norm {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*}
    [NormedAddCommGroup F] {g : α → F} (hg : AEStronglyMeasurable g μ)
    {p0 p p1 : ℝ≥0∞} (h0 : 1 ≤ p0) (h01 : p0 ≤ p) (h1 : p ≤ p1) (h1top : p1 ≠ ⊤)
    (hg0 : eLpNorm g p0 μ ≤ 1) (hg1 : eLpNorm g p1 μ ≤ 1) : eLpNorm g p μ ≤ 2 := by
  have hp0z : p0 ≠ 0 := (lt_of_lt_of_le zero_lt_one h0).ne'
  have hpz : p ≠ 0 := (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one h0) h01).ne'
  have hp1z : p1 ≠ 0 := (lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one h0) h01) h1).ne'
  have hptop : p ≠ ⊤ := ne_top_of_le_ne_top h1top h1
  have hp0top : p0 ≠ ⊤ := ne_top_of_le_ne_top hptop h01
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0z hp0top] at hg0
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp1z h1top] at hg1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpz hptop]
  have t0 : 0 < p0.toReal := ENNReal.toReal_pos hp0z hp0top
  have tp : 0 < p.toReal := ENNReal.toReal_pos hpz hptop
  have t1 : 0 < p1.toReal := ENNReal.toReal_pos hp1z h1top
  rw [one_div, ENNReal.rpow_inv_le_iff t0, ENNReal.one_rpow] at hg0
  rw [one_div, ENNReal.rpow_inv_le_iff t1, ENNReal.one_rpow] at hg1
  rw [one_div, ENNReal.rpow_inv_le_iff tp]
  have hle : ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ ≤ 2 := by
    calc ∫⁻ x, ‖g x‖ₑ ^ p.toReal ∂μ
        ≤ ∫⁻ x, (‖g x‖ₑ ^ p0.toReal + ‖g x‖ₑ ^ p1.toReal) ∂μ :=
          lintegral_mono fun x => pw _ (ENNReal.toReal_mono hptop h01)
            (ENNReal.toReal_mono h1top h1)
      _ = ∫⁻ x, ‖g x‖ₑ ^ p0.toReal ∂μ + ∫⁻ x, ‖g x‖ₑ ^ p1.toReal ∂μ :=
          lintegral_add_left' (hg.enorm.pow_const _) _
      _ ≤ 1 + 1 := add_le_add hg0 hg1
      _ = 2 := one_add_one_eq_two
  refine hle.trans ?_
  have : (1 : ℝ) ≤ p.toReal := by
    have := ENNReal.toReal_mono hptop (h0.trans h01)
    simpa using this
  calc (2 : ℝ≥0∞) = 2 ^ (1 : ℝ) := (ENNReal.rpow_one 2).symm
    _ ≤ 2 ^ p.toReal := ENNReal.rpow_le_rpow_of_exponent_le one_le_two this

lemma interp {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : α → F} (hf : AEStronglyMeasurable f μ)
    {p0 p p1 : ℝ≥0∞} (h0 : 1 ≤ p0) (h01 : p0 ≤ p) (h1 : p ≤ p1) (h1top : p1 ≠ ⊤) :
    eLpNorm f p μ ≤ 2 * (eLpNorm f p0 μ + eLpNorm f p1 μ) := by
  set N := eLpNorm f p0 μ + eLpNorm f p1 μ with hNdef
  have hp0z : p0 ≠ 0 := (lt_of_lt_of_le zero_lt_one h0).ne'
  rcases eq_or_ne N ⊤ with hN | hN
  · rw [hN, ENNReal.mul_top (by norm_num)]; exact le_top
  rcases eq_or_ne N 0 with hN0 | hN0
  · have h : eLpNorm f p0 μ = 0 := (add_eq_zero.1 hN0).1
    rw [eLpNorm_eq_zero_iff hf hp0z] at h
    rw [eLpNorm_congr_ae h, eLpNorm_zero]; exact bot_le
  set c : ℝ := (N.toReal)⁻¹
  have hc : ‖c‖ₑ = N⁻¹ := by
    have hpos : 0 < N.toReal := ENNReal.toReal_pos hN0 hN
    rw [Real.enorm_eq_ofReal (inv_nonneg.2 hpos.le), ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.ofReal_toReal hN]
  have key : ∀ r, eLpNorm (c • f) r μ = N⁻¹ * eLpNorm f r μ := by
    intro r; rw [eLpNorm_const_smul, hc]
  have hle : ∀ r, eLpNorm f r μ ≤ N → eLpNorm (c • f) r μ ≤ 1 := by
    intro r hr
    rw [key, ENNReal.inv_mul_le_iff hN0 hN, mul_one]; exact hr
  have h := interp_norm (hf.const_smul c) h0 h01 h1 h1top (hle _ le_self_add)
    (hle _ le_add_self)
  rw [key, ENNReal.inv_mul_le_iff hN0 hN, mul_comm] at h
  exact h

lemma c32 : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = 3 / 2 := by
  rw [ENNReal.coe_div (by norm_num)]; norm_num

lemma c3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num

lemma one_le_32nn : (1 : ℝ≥0) ≤ 3 / 2 := by
  rw [← NNReal.coe_le_coe]; norm_num

lemma one_le_32 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
  rw [← c32]; exact_mod_cast one_le_32nn

/-- the two GNS inequalities `‖u‖_3 ≤ K ‖Du‖_{3/2}` and `‖Du‖_3 ≤ K ‖D²u‖_{3/2}`. -/
lemma gns32 : ∃ K : ℝ≥0, ∀ u : R3 → ℝ, IsTestFn u →
    eLpNorm u 3 volume ≤ K * eLpNorm (fderiv ℝ u) (3 / 2) volume ∧
    eLpNorm (fderiv ℝ u) 3 volume ≤ K * eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume := by
  have hp' : ((3 : ℝ≥0) : ℝ)⁻¹ = ((3 / 2 : ℝ≥0) : ℝ)⁻¹ - 3⁻¹ := by norm_num
  obtain ⟨K0, hK0⟩ := gns (F := ℝ) (p := 3 / 2) (p' := 3) one_le_32nn hp'
  obtain ⟨K1, hK1⟩ := gns (F := R3 →L[ℝ] ℝ) (p := 3 / 2) (p' := 3) one_le_32nn hp'
  refine ⟨max K0 K1, fun u hu => ⟨?_, ?_⟩⟩
  · have h := hK0 u (contDiff_infty.1 hu.1 1) hu.2
    rw [c32, c3] at h
    refine h.trans ?_
    gcongr; exact_mod_cast le_max_left _ _
  · have h := hK1 (fderiv ℝ u) ((contDiff_infty.1 hu.1 2).fderiv_right (by norm_num))
      (hu.2.fderiv (𝕜 := ℝ))
    rw [c32, c3] at h
    refine h.trans ?_
    gcongr; exact_mod_cast le_max_right _ _

theorem part1 : SobolevEmbeds 2 (3 / 2) 1 3 := by
  obtain ⟨K, hK⟩ := gns32
  refine ⟨K, fun u hu => ?_⟩
  obtain ⟨h0, h1⟩ := hK u hu
  rw [sob1, sob2]
  calc eLpNorm u 3 volume + eLpNorm (fderiv ℝ u) 3 volume
      ≤ K * eLpNorm (fderiv ℝ u) (3 / 2) volume
        + K * eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume := add_le_add h0 h1
    _ ≤ K * (eLpNorm u (3 / 2) volume + eLpNorm (fderiv ℝ u) (3 / 2) volume
        + eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume) := by
          rw [add_assoc, mul_add (K : ℝ≥0∞) (eLpNorm u _ _)]
          exact le_add_left (by rw [mul_add])

theorem posPart (q : ℝ≥0∞) (hq : 3 / 2 ≤ q) (hqt : q ≠ ⊤) : LebesgueEmbeds 2 (3 / 2) q := by
  obtain ⟨K, hK⟩ := gns32
  rcases le_total q 3 with hq3 | hq3
  · refine ⟨2 * (1 + K), fun u hu => ?_⟩
    obtain ⟨h0, -⟩ := hK u hu
    have hi := interp (μ := volume) hu.1.continuous.aestronglyMeasurable
      one_le_32 hq hq3 (by norm_num)
    rw [sob2]
    refine hi.trans ?_
    push_cast
    rw [mul_assoc]
    gcongr
    calc eLpNorm u (3 / 2) volume + eLpNorm u 3 volume
        ≤ eLpNorm u (3 / 2) volume + K * eLpNorm (fderiv ℝ u) (3 / 2) volume := by gcongr
      _ ≤ (1 + K) * eLpNorm u (3 / 2) volume + (1 + K) * eLpNorm (fderiv ℝ u) (3 / 2) volume :=
          add_le_add (le_mul_of_one_le_left bot_le le_self_add)
            (mul_le_mul_left le_add_self _)
      _ ≤ (1 + K) * (eLpNorm u (3 / 2) volume + eLpNorm (fderiv ℝ u) (3 / 2) volume
          + eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume) := by
          rw [mul_add, mul_add]; exact le_self_add
  · -- q ≥ 3: GNS with p = 3q/(3+q)
    set Q : ℝ≥0 := q.toNNReal with hQ
    have hqQ : q = Q := (ENNReal.coe_toNNReal hqt).symm
    have hQ3 : (3 : ℝ≥0) ≤ Q := by
      have : ((3 : ℝ≥0) : ℝ≥0∞) ≤ Q := by rw [← hqQ]; simpa using hq3
      exact_mod_cast this
    set P : ℝ≥0 := 3 * Q / (3 + Q) with hP
    have hQpos : (0 : ℝ) < Q := by
      have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ3
      linarith
    have hPr : (P : ℝ) = 3 * Q / (3 + Q) := by simp [hP]
    have hP1 : 1 ≤ P := by
      have : (1 : ℝ) ≤ P := by
        rw [hPr, le_div_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ3
        linarith
      exact_mod_cast this
    have hp' : ((Q : ℝ≥0) : ℝ)⁻¹ = ((P : ℝ≥0) : ℝ)⁻¹ - 3⁻¹ := by
      rw [hPr]; field_simp; ring
    obtain ⟨KP, hKP⟩ := gns (F := ℝ) hP1 hp'
    have hP32 : (3 / 2 : ℝ≥0∞) ≤ P := by
      rw [← c32]
      have : ((3 / 2 : ℝ≥0) : ℝ) ≤ P := by
        rw [hPr, le_div_iff₀ (by positivity)]
        have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ3
        push_cast; linarith
      exact_mod_cast this
    have hP3 : (P : ℝ≥0∞) ≤ 3 := by
      rw [← c3]
      have : (P : ℝ) ≤ ((3 : ℝ≥0) : ℝ) := by
        rw [hPr, div_le_iff₀ (by positivity)]
        push_cast; linarith
      exact_mod_cast this
    refine ⟨KP * (2 * (1 + K)), fun u hu => ?_⟩
    obtain ⟨-, h1⟩ := hK u hu
    have hg := hKP u (contDiff_infty.1 hu.1 1) hu.2
    have hi := interp (μ := volume) (hu.1.continuous_fderiv (by simp)).aestronglyMeasurable
      one_le_32 hP32 hP3 (by norm_num)
    rw [sob2, hqQ]
    refine hg.trans ?_
    push_cast
    rw [mul_assoc]
    gcongr
    refine hi.trans ?_
    rw [mul_assoc]
    gcongr
    calc eLpNorm (fderiv ℝ u) (3 / 2) volume + eLpNorm (fderiv ℝ u) 3 volume
        ≤ eLpNorm (fderiv ℝ u) (3 / 2) volume
          + K * eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume := by gcongr
      _ ≤ (1 + K) * eLpNorm (fderiv ℝ u) (3 / 2) volume
          + (1 + K) * eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume :=
          add_le_add (le_mul_of_one_le_left bot_le le_self_add)
            (mul_le_mul_left le_add_self _)
      _ ≤ (1 + K) * (eLpNorm u (3 / 2) volume + eLpNorm (fderiv ℝ u) (3 / 2) volume
          + eLpNorm (fderiv ℝ (fderiv ℝ u)) (3 / 2) volume) := by
          rw [mul_add, mul_add, add_assoc]; exact le_add_left le_rfl

end OMA.P371984


namespace OMA.P371984
open OMA.S_mo_371984

/-- the bump `φ`: `φ = 1` on the closed unit ball, `support φ = ball 0 2`. -/
noncomputable def bump : ContDiffBump (0 : R3) := ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def phi : R3 → ℝ := fun x => bump x

lemma phi_smooth : ContDiff ℝ ∞ phi := bump.contDiff

lemma phi_cs : HasCompactSupport phi := bump.hasCompactSupport

lemma phi_zero : phi 0 = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

lemma lintegral_comp_smul_R3 (F : R3 → ℝ≥0∞) (hF : Measurable F) {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, F (c • x) = ENNReal.ofReal ((c ^ 3)⁻¹) * ∫⁻ x, F x := by
  have h := lintegral_map (μ := volume) hF (measurable_const_smul (M := ℝ) (α := R3) c)
  rw [← h, Measure.map_addHaar_smul volume hc.ne', finrank_R3, lintegral_smul_measure,
    abs_of_pos (by positivity), smul_eq_mul]

lemma eLpNorm_comp_smul_R3 {F : Type*} [NormedAddCommGroup F] (G : R3 → F) (hG : Continuous G)
    {c : ℝ} (hc : 0 < c) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    eLpNorm (fun x => G (c • x)) p volume
      = ENNReal.ofReal ((c ^ 3)⁻¹) ^ (1 / p).toReal * eLpNorm G p volume := by
  have h1 : eLpNorm G p (Measure.map (c • ·) volume) = eLpNorm (G ∘ (c • ·)) p volume :=
    eLpNorm_map_measure hG.aestronglyMeasurable (measurable_const_smul c).aemeasurable
  rw [Measure.map_addHaar_smul volume hc.ne', finrank_R3, eLpNorm_smul_measure_of_ne_top hp,
    abs_of_pos (by positivity)] at h1
  exact h1.symm

lemma norm_iter_comp_smul_le (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (j : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ j (fun y => φ (c • y)) x‖ ≤ |c| ^ j * ‖iteratedFDeriv ℝ j φ (c • x)‖ := by
  have hfun : (fun y => φ (c • y)) = φ ∘ (c • ContinuousLinearMap.id ℝ R3) := by
    ext y; simp
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ (contDiff_infty.1 hφ j) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hn : ‖c • ContinuousLinearMap.id ℝ R3‖ ≤ |c| := by
    refine (norm_smul_le c (ContinuousLinearMap.id ℝ R3)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  calc ‖iteratedFDeriv ℝ j φ (c • x)‖ * ∏ _i : Fin j, ‖c • ContinuousLinearMap.id ℝ R3‖
      ≤ ‖iteratedFDeriv ℝ j φ (c • x)‖ * ∏ _i : Fin j, |c| := by
        gcongr with i
    _ = |c| ^ j * ‖iteratedFDeriv ℝ j φ (c • x)‖ := by simp [mul_comm]

lemma cont_iter (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    Continuous (fun x => iteratedFDeriv ℝ j φ x) :=
  (contDiff_infty.1 hφ j).continuous_iteratedFDeriv le_rfl

lemma eLpNorm_iter_comp_smul_le (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) {c : ℝ} (hc : 0 < c)
    (j : ℕ) {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    eLpNorm (fun x => iteratedFDeriv ℝ j (fun y => φ (c • y)) x) p volume
      ≤ ENNReal.ofReal (c ^ j) * (ENNReal.ofReal ((c ^ 3)⁻¹) ^ (1 / p).toReal
        * eLpNorm (fun x => iteratedFDeriv ℝ j φ x) p volume) := by
  rw [← eLpNorm_comp_smul_R3 _ (cont_iter φ hφ j) hc hp]
  have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := volume) (p := p)
    (c := (c ^ j).toNNReal) (f := fun x => iteratedFDeriv ℝ j (fun y => φ (c • y)) x)
    (g := fun x => iteratedFDeriv ℝ j φ (c • x)) (Filter.Eventually.of_forall fun x => by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Real.coe_toNNReal _ (by positivity)]
      have := norm_iter_comp_smul_le φ hφ c j x
      rwa [abs_of_pos hc] at this)
  exact h

lemma memLp_iter (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : ℕ)
    (p : ℝ≥0∞) : eLpNorm (fun x => iteratedFDeriv ℝ j φ x) p volume ≠ ⊤ :=
  ((cont_iter φ hφ j).memLp_of_hasCompactSupport (μ := volume) (hc.iteratedFDeriv j)).eLpNorm_ne_top

lemma ne32 : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by rw [← c32]; exact ENNReal.coe_ne_top

lemma t32 : (3 / 2 : ℝ≥0∞).toReal = 3 / 2 := by
  rw [← c32, ENNReal.coe_toReal]; norm_num

lemma t23 : (1 / (3 / 2 : ℝ≥0∞)).toReal = 2 / 3 := by
  rw [ENNReal.toReal_div, t32]; norm_num

/-- `W^{2,3/2}(ℝ³) ⊄ L^q(ℝ³)` for `1 ≤ q < 3/2` (dilations). -/
theorem neg_small (q : ℝ≥0∞) (hq1 : 1 ≤ q) (hq : q < 3 / 2) : ¬ LebesgueEmbeds 2 (3 / 2) q := by
  rintro ⟨C, hC⟩
  have hqtop : q ≠ ⊤ := hq.ne_top
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq1).ne'
  set A := eLpNorm phi q volume with hAdef
  have hAtop : A ≠ ⊤ := by
    have := memLp_iter phi phi_smooth phi_cs 0 q
    rwa [e0] at this
  have hA0 : A ≠ 0 := by
    intro h
    rw [hAdef, eLpNorm_eq_zero_iff phi_smooth.continuous.aestronglyMeasurable hq0] at h
    have := (phi_smooth.continuous.ae_eq_iff_eq volume continuous_const).1 h
    have h0 : phi 0 = 0 := congrFun this 0
    rw [phi_zero] at h0
    exact one_ne_zero h0
  set S := sobolevNorm 2 (3 / 2) phi with hSdef
  have hStop : S ≠ ⊤ := by
    rw [hSdef, sobolevNorm]
    exact ENNReal.sum_ne_top.2 fun j _ => memLp_iter phi phi_smooth phi_cs j _
  -- the key inequality for dilations by `R ≥ 1`
  have key : ∀ R : ℝ, 1 ≤ R →
      ENNReal.ofReal (R ^ 3) ^ (1 / q).toReal * A
        ≤ C * (ENNReal.ofReal (R ^ 3) ^ (2 / 3 : ℝ) * S) := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
    have hc : 0 < R⁻¹ := inv_pos.2 hR0
    set u : R3 → ℝ := fun x => phi (R⁻¹ • x) with hu
    have hut : IsTestFn u :=
      ⟨phi_smooth.comp (contDiff_const_smul _), phi_cs.comp_smul hc.ne'⟩
    have h1 := hC u hut
    have hinv : ((R⁻¹) ^ 3)⁻¹ = R ^ 3 := by rw [inv_pow, inv_inv]
    have hL : eLpNorm u q volume = ENNReal.ofReal (R ^ 3) ^ (1 / q).toReal * A := by
      rw [hu, eLpNorm_comp_smul_R3 _ phi_smooth.continuous hc hqtop, hinv]
    rw [hL] at h1
    refine h1.trans ?_
    gcongr
    rw [hSdef, sobolevNorm, sobolevNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine (eLpNorm_iter_comp_smul_le phi phi_smooth hc j ne32).trans ?_
    rw [hinv, t23]
    calc ENNReal.ofReal (R⁻¹ ^ j) * (ENNReal.ofReal (R ^ 3) ^ (2 / 3 : ℝ)
          * eLpNorm (fun x => iteratedFDeriv ℝ j phi x) (3 / 2) volume)
        ≤ 1 * (ENNReal.ofReal (R ^ 3) ^ (2 / 3 : ℝ)
          * eLpNorm (fun x => iteratedFDeriv ℝ j phi x) (3 / 2) volume) := by
          gcongr
          rw [ENNReal.ofReal_le_one]
          exact pow_le_one₀ hc.le (inv_le_one_of_one_le₀ hR)
      _ = _ := one_mul _
  -- pass to real numbers
  set e : ℝ := (1 / q).toReal with he
  have he1 : 2 / 3 < e := by
    rw [he, ENNReal.toReal_div, ENNReal.toReal_one]
    have hqr : q.toReal < 3 / 2 := by
      have := (ENNReal.toReal_lt_toReal hqtop ne32).2 hq
      rwa [t32] at this
    have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [lt_div_iff₀ hqpos]; linarith
  set a := A.toReal
  set s := S.toReal
  have ha : 0 < a := ENNReal.toReal_pos hA0 hAtop
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  have keyR : ∀ R : ℝ, 1 ≤ R → (R ^ 3) ^ e * a ≤ C * ((R ^ 3) ^ (2 / 3 : ℝ) * s) := by
    intro R hR
    have h := key R hR
    have hfin : (C : ℝ≥0∞) * (ENNReal.ofReal (R ^ 3) ^ (2 / 3 : ℝ) * S) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          hStop)
    have h2 := ENNReal.toReal_mono hfin h
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal] at h2
    rwa [ENNReal.toReal_ofReal (by positivity)] at h2
  set M : ℝ := C * s / a + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ C * s / a := by positivity
    linarith
  set r0 : ℝ := M ^ (1 / (e - 2 / 3))
  have hr0 : 1 ≤ r0 := Real.one_le_rpow hM (by have := he1; positivity)
  have hR := keyR r0 hr0
  have hr03 : r0 ≤ r0 ^ 3 := by
    calc r0 = r0 ^ 1 := (pow_one r0).symm
      _ ≤ r0 ^ 3 := pow_le_pow_right₀ hr0 (by norm_num)
  have hpow : M ≤ (r0 ^ 3) ^ (e - 2 / 3) := by
    calc M = r0 ^ (e - 2 / 3) := by
          rw [← Real.rpow_mul (by linarith)]
          rw [one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      _ ≤ (r0 ^ 3) ^ (e - 2 / 3) :=
          Real.rpow_le_rpow (by linarith) hr03 (by linarith)
  have hsplit : (r0 ^ 3) ^ e = (r0 ^ 3) ^ (2 / 3 : ℝ) * (r0 ^ 3) ^ (e - 2 / 3) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  have hT : 0 < (r0 ^ 3) ^ (2 / 3 : ℝ) := by positivity
  rw [hsplit] at hR
  have h3 : (r0 ^ 3) ^ (2 / 3 : ℝ) * (M * a) ≤ (r0 ^ 3) ^ (2 / 3 : ℝ) * (C * s) := by
    calc (r0 ^ 3) ^ (2 / 3 : ℝ) * (M * a)
        ≤ (r0 ^ 3) ^ (2 / 3 : ℝ) * ((r0 ^ 3) ^ (e - 2 / 3) * a) := by gcongr
      _ = (r0 ^ 3) ^ (2 / 3 : ℝ) * (r0 ^ 3) ^ (e - 2 / 3) * a := by ring
      _ ≤ C * ((r0 ^ 3) ^ (2 / 3 : ℝ) * s) := hR
      _ = (r0 ^ 3) ^ (2 / 3 : ℝ) * (C * s) := by ring
  have h4 := le_of_mul_le_mul_left h3 hT
  have h5 : M * a = C * s + a := by
    simp only [M]; field_simp
  linarith

end OMA.P371984


namespace OMA.P371984
open OMA.S_mo_371984

lemma le_eLpNorm_top {f : R3 → ℝ} (hf : Continuous f) (x : R3) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ volume := by
  rw [eLpNorm_exponent_top]
  by_contra h
  push Not at h
  have hopen : IsOpen {y | eLpNormEssSup f volume < ‖f y‖ₑ} :=
    isOpen_lt continuous_const hf.enorm
  have hpos : 0 < volume {y | eLpNormEssSup f volume < ‖f y‖ₑ} :=
    hopen.measure_pos volume ⟨x, h⟩
  have hae : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ eLpNormEssSup f volume := ae_le_eLpNormEssSup
  rw [ae_iff] at hae
  simp only [not_le] at hae
  exact hpos.ne' hae

lemma iter2_phi_support (y : R3) (h : iteratedFDeriv ℝ 2 phi y ≠ 0) : 1 ≤ ‖y‖ ∧ ‖y‖ ≤ 2 := by
  constructor
  · by_contra hlt
    push Not at hlt
    apply h
    have hmem : y ∈ Metric.ball (0 : R3) bump.rIn := by
      show y ∈ Metric.ball (0 : R3) 1
      rwa [mem_ball_zero_iff]
    have hev : phi =ᶠ[nhds y] fun _ => (1 : ℝ) := bump.eventuallyEq_one_of_mem_ball hmem
    have := (hev.iteratedFDeriv ℝ 2).eq_of_nhds
    rw [this, iteratedFDeriv_const_of_ne (by norm_num)]
    rfl
  · have hy : y ∈ tsupport phi := support_iteratedFDeriv_subset 2 h
    have : tsupport phi = Metric.closedBall 0 2 := bump.tsupport_eq
    rw [this, mem_closedBall_zero_iff] at hy
    exact hy

lemma iter2_phik_ne (k : ℕ) (x : R3)
    (h : iteratedFDeriv ℝ 2 (fun y => phi ((4 : ℝ) ^ k • y)) x ≠ 0) :
    1 ≤ 4 ^ k * ‖x‖ ∧ 4 ^ k * ‖x‖ ≤ 2 := by
  have hn := norm_iter_comp_smul_le phi phi_smooth ((4 : ℝ) ^ k) 2 x
  have h2 : iteratedFDeriv ℝ 2 phi ((4 : ℝ) ^ k • x) ≠ 0 := by
    intro h0
    apply h
    rw [h0, norm_zero, mul_zero] at hn
    exact norm_le_zero_iff.1 hn
  have := iter2_phi_support _ h2
  rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at this

lemma disj (k k' : ℕ) (hkk : k ≠ k') (x : R3) :
    iteratedFDeriv ℝ 2 (fun y => phi ((4 : ℝ) ^ k • y)) x = 0 ∨
      iteratedFDeriv ℝ 2 (fun y => phi ((4 : ℝ) ^ k' • y)) x = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have a := iter2_phik_ne k x h1
  have b := iter2_phik_ne k' x h2
  have hx := norm_nonneg x
  rcases lt_or_gt_of_ne hkk with hlt | hlt
  · have : (4 : ℝ) ^ k * 4 ≤ 4 ^ k' := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hlt
    nlinarith
  · have : (4 : ℝ) ^ k' * 4 ≤ 4 ^ k := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hlt
    nlinarith

lemma enorm_sum_rpow_le {V : Type*} [NormedAddCommGroup V] (s : Finset ℕ) (v : ℕ → V)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i = 0 ∨ v j = 0) {r : ℝ} (hr : 0 < r) :
    ‖∑ i ∈ s, v i‖ₑ ^ r ≤ ∑ i ∈ s, ‖v i‖ₑ ^ r := by
  by_cases h : ∃ i ∈ s, v i ≠ 0
  · obtain ⟨i, hi, hvi⟩ := h
    have : ∑ j ∈ s, v j = v i := Finset.sum_eq_single_of_mem i hi (fun j hj hji => by
      rcases hv j hj i hi hji with h | h
      · exact h
      · exact absurd h hvi)
    rw [this]
    exact Finset.single_le_sum (f := fun j => ‖v j‖ₑ ^ r) (fun j _ => bot_le) hi
  · push Not at h
    rw [Finset.sum_eq_zero h, enorm_zero, ENNReal.zero_rpow_of_pos hr]
    exact bot_le

lemma rpow32 (c : ℝ) (hc : 0 ≤ c) : (c ^ 2) ^ ((3 : ℝ) / 2) = c ^ 3 := by
  rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc]
  norm_num

lemma rpow23 (c : ℝ) (hc : 0 ≤ c) : (c ^ 3) ^ ((2 : ℝ) / 3) = c ^ 2 := by
  rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc]
  norm_num

lemma scal (k j : ℕ) (hj : j ≤ 1) :
    ((4 : ℝ) ^ k) ^ j * ((((4 : ℝ) ^ k) ^ 3)⁻¹) ^ ((2 : ℝ) / 3) ≤ (1 / 2) ^ k := by
  have hc : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have h23 : ((((4 : ℝ) ^ k) ^ 3)⁻¹) ^ ((2 : ℝ) / 3) = (((4 : ℝ) ^ k) ^ 2)⁻¹ := by
    rw [Real.inv_rpow (by positivity), rpow23 _ (by positivity)]
  rw [h23]
  calc ((4 : ℝ) ^ k) ^ j * (((4 : ℝ) ^ k) ^ 2)⁻¹
      ≤ ((4 : ℝ) ^ k) ^ 1 * (((4 : ℝ) ^ k) ^ 2)⁻¹ := by
        gcongr
    _ = ((4 : ℝ) ^ k)⁻¹ := by field_simp
    _ = (1 / 4) ^ k := by rw [one_div, inv_pow]
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k

/-- the counterexamples `u_n = n⁻² ∑_{k < n³} φ(4^k x)`, with `u_n(0) = n`. -/
noncomputable def un (n : ℕ) : R3 → ℝ :=
  fun x => ∑ k ∈ Finset.range (n ^ 3), ((n : ℝ) ^ 2)⁻¹ • phi ((4 : ℝ) ^ k • x)

lemma phik_smooth (k : ℕ) : ContDiff ℝ ∞ (fun y => phi ((4 : ℝ) ^ k • y)) :=
  phi_smooth.comp (contDiff_const_smul _)

lemma un_test (n : ℕ) : IsTestFn (un n) := by
  refine ⟨ContDiff.sum fun k _ => (phik_smooth k).const_smul _, ?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun x hx => ?_
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mem_closedBall_zero_iff, not_le] at hx
  have h4 : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
  have : phi ((4 : ℝ) ^ k • x) = 0 := by
    apply bump.zero_of_le_dist
    show (2 : ℝ) ≤ dist ((4 : ℝ) ^ k • x) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [norm_nonneg x]
  rw [this, smul_zero]

lemma un_zero (n : ℕ) (hn : 1 ≤ n) : un n 0 = n := by
  simp only [un, smul_zero, phi_zero, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp

lemma iter_un (n j : ℕ) (x : R3) :
    iteratedFDeriv ℝ j (un n) x = ∑ k ∈ Finset.range (n ^ 3),
      ((n : ℝ) ^ 2)⁻¹ • iteratedFDeriv ℝ j (fun y => phi ((4 : ℝ) ^ k • y)) x := by
  unfold un
  rw [iteratedFDeriv_fun_sum_apply fun k _ =>
    (contDiff_infty.1 ((phik_smooth k).const_smul (((n : ℝ) ^ 2)⁻¹)) j).contDiffAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact iteratedFDeriv_const_smul_apply' (contDiff_infty.1 (phik_smooth k) j).contDiffAt

end OMA.P371984


namespace OMA.P371984
open OMA.S_mo_371984

lemma ne32z : (3 / 2 : ℝ≥0∞) ≠ 0 := by
  rw [← c32]; exact_mod_cast (by norm_num : (3 / 2 : ℝ≥0) ≠ 0)

lemma enorm_w_le (n : ℕ) (hn : 1 ≤ n) : ‖((n : ℝ) ^ 2)⁻¹‖ₑ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn)
  rw [Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_le_one]
  exact inv_le_one_of_one_le₀ h1

lemma un_low (n j : ℕ) (hj : j ≤ 1) (hn : 1 ≤ n) :
    eLpNorm (fun x => iteratedFDeriv ℝ j (un n) x) (3 / 2) volume
      ≤ 2 * eLpNorm (fun x => iteratedFDeriv ℝ j phi x) (3 / 2) volume := by
  set S := eLpNorm (fun x => iteratedFDeriv ℝ j phi x) (3 / 2) volume
  have hfun : (fun x => iteratedFDeriv ℝ j (un n) x) = ∑ k ∈ Finset.range (n ^ 3),
      (((n : ℝ) ^ 2)⁻¹ • fun x => iteratedFDeriv ℝ j (fun y => phi ((4 : ℝ) ^ k • y)) x) := by
    funext x
    rw [iter_un, Finset.sum_apply]
    rfl
  rw [hfun]
  refine (eLpNorm_sum_le (fun k _ =>
    ((cont_iter _ (phik_smooth k) j).const_smul _).aestronglyMeasurable) one_le_32).trans ?_
  calc ∑ k ∈ Finset.range (n ^ 3), eLpNorm (((n : ℝ) ^ 2)⁻¹ •
          fun x => iteratedFDeriv ℝ j (fun y => phi ((4 : ℝ) ^ k • y)) x) (3 / 2) volume
      ≤ ∑ k ∈ Finset.range (n ^ 3), ENNReal.ofReal ((1 / 2) ^ k) * S := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [eLpNorm_const_smul]
        have h2 := eLpNorm_iter_comp_smul_le phi phi_smooth (c := (4 : ℝ) ^ k) (by positivity) j
          ne32
        rw [t23] at h2
        calc ‖((n : ℝ) ^ 2)⁻¹‖ₑ * eLpNorm (fun x => iteratedFDeriv ℝ j
              (fun y => phi ((4 : ℝ) ^ k • y)) x) (3 / 2) volume
            ≤ 1 * (ENNReal.ofReal (((4 : ℝ) ^ k) ^ j) *
              (ENNReal.ofReal ((((4 : ℝ) ^ k) ^ 3)⁻¹) ^ (2 / 3 : ℝ) * S)) :=
              mul_le_mul' (enorm_w_le n hn) h2
          _ = ENNReal.ofReal (((4 : ℝ) ^ k) ^ j * ((((4 : ℝ) ^ k) ^ 3)⁻¹) ^ ((2 : ℝ) / 3))
              * S := by
              rw [one_mul, ← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity)
                (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal ((1 / 2) ^ k) * S := by
              gcongr
              exact scal k j hj
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (n ^ 3), (1 / 2 : ℝ) ^ k) * S := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    _ ≤ ENNReal.ofReal 2 * S := by
        gcongr
        exact sum_geometric_two_le _
    _ = 2 * S := by rw [ENNReal.ofReal_ofNat]

lemma lint_D2_comp_le {c : ℝ} (hc : 0 < c) :
    ∫⁻ x, ‖iteratedFDeriv ℝ 2 (fun y => phi (c • y)) x‖ₑ ^ ((3 : ℝ) / 2)
      ≤ ∫⁻ x, ‖iteratedFDeriv ℝ 2 phi x‖ₑ ^ ((3 : ℝ) / 2) := by
  have hmeas : Measurable fun y => ‖iteratedFDeriv ℝ 2 phi y‖ₑ ^ ((3 : ℝ) / 2) :=
    ((cont_iter phi phi_smooth 2).enorm.measurable).pow_const _
  have hsc := lintegral_comp_smul_R3 (fun y => ‖iteratedFDeriv ℝ 2 phi y‖ₑ ^ ((3 : ℝ) / 2))
    hmeas hc
  beta_reduce at hsc
  calc ∫⁻ x, ‖iteratedFDeriv ℝ 2 (fun y => phi (c • y)) x‖ₑ ^ ((3 : ℝ) / 2)
      ≤ ∫⁻ x, (ENNReal.ofReal (c ^ 2) * ‖iteratedFDeriv ℝ 2 phi (c • x)‖ₑ) ^ ((3 : ℝ) / 2) := by
        refine lintegral_mono fun x => ?_
        gcongr
        have := norm_iter_comp_smul_le phi phi_smooth c 2 x
        rw [abs_of_pos hc] at this
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal this
    _ = ENNReal.ofReal (c ^ 2) ^ ((3 : ℝ) / 2) *
          ∫⁻ x, ‖iteratedFDeriv ℝ 2 phi (c • x)‖ₑ ^ ((3 : ℝ) / 2) := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)]
    _ = ENNReal.ofReal (c ^ 2) ^ ((3 : ℝ) / 2) * (ENNReal.ofReal ((c ^ 3)⁻¹) *
          ∫⁻ x, ‖iteratedFDeriv ℝ 2 phi x‖ₑ ^ ((3 : ℝ) / 2)) := by
        rw [hsc]
    _ = ∫⁻ x, ‖iteratedFDeriv ℝ 2 phi x‖ₑ ^ ((3 : ℝ) / 2) := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          rpow32 c hc.le, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]

lemma un_top (n : ℕ) (hn : 1 ≤ n) :
    eLpNorm (fun x => iteratedFDeriv ℝ 2 (un n) x) (3 / 2) volume
      ≤ eLpNorm (fun x => iteratedFDeriv ℝ 2 phi x) (3 / 2) volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal ne32z ne32,
    eLpNorm_eq_lintegral_rpow_enorm_toReal ne32z ne32, t32]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hmk : ∀ k : ℕ, Measurable fun x => ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) ^ ((3 : ℝ) / 2) *
      ‖iteratedFDeriv ℝ 2 (fun y => phi ((4 : ℝ) ^ k • y)) x‖ₑ ^ ((3 : ℝ) / 2) :=
    fun k => measurable_const.mul
      (((cont_iter _ (phik_smooth k) 2).enorm.measurable).pow_const _)
  calc ∫⁻ x, ‖iteratedFDeriv ℝ 2 (un n) x‖ₑ ^ ((3 : ℝ) / 2)
      ≤ ∫⁻ x, ∑ k ∈ Finset.range (n ^ 3), ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) ^ ((3 : ℝ) / 2) *
          ‖iteratedFDeriv ℝ 2 (fun y => phi ((4 : ℝ) ^ k • y)) x‖ₑ ^ ((3 : ℝ) / 2) := by
        refine lintegral_mono fun x => ?_
        rw [iter_un]
        refine (enorm_sum_rpow_le _ _ (fun i _ j _ hij => ?_) (by norm_num)).trans_eq ?_
        · rcases disj i j hij x with h | h
          · left; rw [h, smul_zero]
          · right; rw [h, smul_zero]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            Real.enorm_eq_ofReal (by positivity)]
    _ = ∑ k ∈ Finset.range (n ^ 3), ∫⁻ x, ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) ^ ((3 : ℝ) / 2) *
          ‖iteratedFDeriv ℝ 2 (fun y => phi ((4 : ℝ) ^ k • y)) x‖ₑ ^ ((3 : ℝ) / 2) :=
        lintegral_finsetSum _ fun k _ => hmk k
    _ = ∑ k ∈ Finset.range (n ^ 3), ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) ^ ((3 : ℝ) / 2) *
          ∫⁻ x, ‖iteratedFDeriv ℝ 2 (fun y => phi ((4 : ℝ) ^ k • y)) x‖ₑ ^ ((3 : ℝ) / 2) :=
        Finset.sum_congr rfl fun k _ => lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    _ ≤ ∑ k ∈ Finset.range (n ^ 3), ENNReal.ofReal (((n : ℝ) ^ 2)⁻¹) ^ ((3 : ℝ) / 2) *
          ∫⁻ x, ‖iteratedFDeriv ℝ 2 phi x‖ₑ ^ ((3 : ℝ) / 2) := by
        exact Finset.sum_le_sum fun k _ =>
          mul_le_mul' le_rfl (lint_D2_comp_le (by positivity : (0 : ℝ) < 4 ^ k))
    _ = ∫⁻ x, ‖iteratedFDeriv ℝ 2 phi x‖ₑ ^ ((3 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        conv_rhs => rw [← one_mul (∫⁻ x, ‖iteratedFDeriv ℝ 2 phi x‖ₑ ^ ((3 : ℝ) / 2))]
        congr 1
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.inv_rpow (by positivity), rpow32 _ (by positivity),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        push_cast
        rw [mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- `W^{2,3/2}(ℝ³) ⊄ L^∞(ℝ³)`. -/
theorem neg_top : ¬ LebesgueEmbeds 2 (3 / 2) ⊤ := by
  rintro ⟨C, hC⟩
  set B := 2 * eLpNorm (fun x => iteratedFDeriv ℝ 0 phi x) (3 / 2) volume
    + 2 * eLpNorm (fun x => iteratedFDeriv ℝ 1 phi x) (3 / 2) volume
    + eLpNorm (fun x => iteratedFDeriv ℝ 2 phi x) (3 / 2) volume with hBdef
  have hB : B ≠ ⊤ := by
    have h0 := memLp_iter phi phi_smooth phi_cs 0 (3 / 2)
    have h1 := memLp_iter phi phi_smooth phi_cs 1 (3 / 2)
    have h2 := memLp_iter phi phi_smooth phi_cs 2 (3 / 2)
    rw [hBdef]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) h0,
      ENNReal.mul_ne_top (by norm_num) h1⟩, h2⟩
  have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ≥0∞) ≤ C * B := by
    intro n hn
    have h1 := hC (un n) (un_test n)
    have h2 := le_eLpNorm_top (un_test n).1.continuous 0
    rw [un_zero n hn, Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_natCast] at h2
    have h3 : sobolevNorm 2 (3 / 2) (un n) ≤ B := by
      simp only [sobolevNorm, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add]
      rw [hBdef]
      gcongr
      · exact un_low n 0 (by norm_num) hn
      · exact un_low n 1 le_rfl hn
      · exact un_top n hn
    calc (n : ℝ≥0∞) ≤ eLpNorm (un n) ⊤ volume := h2
      _ ≤ C * sobolevNorm 2 (3 / 2) (un n) := h1
      _ ≤ C * B := by gcongr
  have hCB : (C : ℝ≥0∞) * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hB
  set t := ((C : ℝ≥0∞) * B).toReal
  set m : ℕ := ⌊t⌋₊ + 1 with hm
  have h := hbound m (by omega)
  have h' : (m : ℝ) ≤ t := by
    have := ENNReal.toReal_mono hCB h
    rwa [ENNReal.toReal_natCast] at this
  have : t < (m : ℝ) := by
    rw [hm]
    push_cast
    exact Nat.lt_floor_add_one t
  linarith

end OMA.P371984

theorem OMA.solution : type_of% @OMA.S_mo_371984.main := by
  refine ⟨OMA.P371984.part1, fun q hq1 => ⟨fun h => ⟨?_, ?_⟩, fun h => OMA.P371984.posPart q h.1 h.2⟩⟩
  · by_contra hlt
    push Not at hlt
    exact OMA.P371984.neg_small q hq1 hlt h
  · rintro rfl
    exact OMA.P371984.neg_top h
