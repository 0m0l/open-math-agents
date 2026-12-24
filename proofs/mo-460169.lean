import OMAStatements.S_mo_460169
import Mathlib

-- Problem: mo-460169
-- Upstream: https://mathoverflow.net/questions/460169
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_460169 Filter Topology
namespace OMA.Aux_mo_460169
open scoped Matrix.Norms.Operator

abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℝ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

noncomputable def path (A : Mat) (t : ℝ) : Mat :=
  A + t • (!![-1, 0; 0, 0] : Mat)

lemma nearby (g : G) {U : Set G} (hu : U ∈ 𝓝 g) :
    ∀ᶠ t in 𝓝 (0 : ℝ), path g.val t ∈ Units.val '' U := by
  have h : Continuous (path g.val) := by unfold path; fun_prop
  have hm : Units.val '' U ∈ 𝓝 g.val := by
    apply (Units.isOpenEmbedding_val (R := Mat)).isOpenMap.image_mem_nhds hu
  exact h.continuousAt.preimage_mem_nhds (by simpa [path] using hm)

lemma denseReg : Dense gl2Reg := by
  intro g
  rw [mem_closure_iff_nhds]
  intro U hu
  by_cases hg : gl2Disc g.val = 0
  · have e := nearby g hu
    have en := (continuous_neg.continuousAt (x := (0 : ℝ))).eventually
      (show ∀ᶠ t in 𝓝 (-(0 : ℝ)), path g.val t ∈ Units.val '' U by simpa using e)
    obtain ⟨t, ht, ⟨a, ha, ea⟩, b, hb, eb⟩ :=
      ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
        ((e.and en).filter_mono nhdsWithin_le_nhds)).exists
    by_cases h : gl2Disc a.val = 0
    · refine ⟨b, hb, ?_⟩
      change gl2Disc b.val ≠ 0
      rw [eb]
      rw [ea] at h
      intro k
      simp [gl2Disc, Matrix.trace_fin_two, Matrix.det_fin_two, path] at hg h k
      nlinarith [sq_pos_of_pos ht]
    exact ⟨a, ha, h⟩
  exact ⟨g, mem_of_mem_nhds hu, hg⟩

lemma blow (U : Set G) (hu : U ∈ 𝓝 (negId 2)) (M : ℝ) :
    ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val := by
  have small : ∀ᶠ t in 𝓝 (0 : ℝ), M * t < 1 :=
    (continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by simp))
  obtain ⟨t, ht, hm, g, hg, eg⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      ((small.and (nearby _ hu)).filter_mono nhdsWithin_le_nhds)).exists
  have hd : gl2Disc g.val = t^2 := by
    rw [eg]
    simp [path, negId, gl2Disc, Matrix.trace_fin_two, Matrix.det_fin_two]
    ring
  have he : g.val.det = 1 + t := by
    rw [eg]
    simp [path, negId, Matrix.det_fin_two]
    ring
  refine ⟨g, ⟨hg, show gl2Disc g.val ≠ 0 by rw [hd]; positivity⟩, ?_⟩
  rw [gl2PrincipalChar, hd, if_pos (by positivity), he, abs_of_pos (by positivity),
    Real.sqrt_sq ht.le, lt_div_iff₀ ht]
  linarith [Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + t by linarith), Real.sqrt_one]

lemma smooth (g : G) (hg : g ∈ gl2Reg) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val := by
  have hd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun M : Fin 2 → Fin 2 → ℝ => gl2Disc (Matrix.of M)) g.val := by
    simp only [gl2Disc, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.of_apply]
    fun_prop
  have he : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
      (fun M : Fin 2 → Fin 2 → ℝ => (Matrix.of M).det) g.val := by
    simp only [Matrix.det_fin_two, Matrix.of_apply]
    fun_prop
  have hn : g.val.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  rcases lt_or_gt_of_ne (show gl2Disc g.val ≠ 0 from hg) with h | h
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds h)] with x hx
    exact if_neg (not_lt.mpr (le_of_lt hx))
  · have ha := ((he.pow 2).sqrt (pow_ne_zero 2 hn))
    simp only [Real.sqrt_sq_eq_abs] at ha
    apply (((contDiffAt_const (c := (2 : ℝ))).mul (ha.sqrt (abs_ne_zero.mpr hn))).div
      (hd.sqrt h.ne') (Real.sqrt_pos.mpr h).ne').congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds h)] with x hx
    exact if_pos hx

lemma conjEq (g h : G) :
    gl2Disc (h * g * h⁻¹).val = gl2Disc g.val ∧
    (h * g * h⁻¹).val.det = g.val.det := by
  have e : (h⁻¹).val * h.val = 1 := h.inv_val
  have d : (h * g * h⁻¹).val.det = g.val.det := by
    change (h.val * g.val * (h⁻¹).val).det = _
    rw [Matrix.det_mul, mul_comm, Matrix.det_mul, ← mul_assoc, ← Matrix.det_mul,
      e, Matrix.det_one, one_mul]
  refine ⟨?_, d⟩
  rw [gl2Disc, d, gl2Disc]
  change (h.val * g.val * (h⁻¹).val).trace ^ 2 - _ = _
  rw [Matrix.trace_mul_cycle, e, one_mul]

lemma mismatch (f : G → ℝ) (hf : ContinuousAt f (negId 2)) (U : Set G)
    (hu : U ∈ 𝓝 (negId 2)) : ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val := by
  obtain ⟨g, ⟨⟨hg, hlt⟩, hr⟩, hm⟩ := blow (U ∩ {g | f g < f (negId 2) + 1})
    (inter_mem hu (hf (gt_mem_nhds (by linarith)))) (f (negId 2) + 1)
  exact ⟨g, ⟨hg, hr⟩, (lt_trans hlt hm).ne⟩
end OMA.Aux_mo_460169

open OMA.Aux_mo_460169

theorem OMA.solution : type_of% @OMA.S_mo_460169.main := by
  refine ⟨?_, ⟨?_, denseReg, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, blow, ?_, mismatch⟩
  · intro n
    constructor
    · rw [Subgroup.mem_center_iff]
      intro g
      apply Units.ext
      change g.val * (-1) = (-1) * g.val
      simp
    intro Θ c hc he
    have e : negId n * negId n = 1 := by
      apply Units.ext
      change (-1 : Matrix (Fin n) (Fin n) ℝ) * (-1) = 1
      simp
    have step : ∀ x, ContinuousAt Θ x → ContinuousAt Θ (negId n * x) := by
      intro x hx
      have eq : Θ = (fun y => Θ (negId n * y) / c) := by
        funext y
        rw [he, mul_div_cancel_left₀ _ hc]
      have ht : ContinuousAt (fun y => negId n * y) (negId n * x) :=
        continuousAt_const.mul continuousAt_id
      rw [eq]
      exact (ContinuousAt.comp (f := fun y => negId n * y) (g := Θ)
        (by simpa [← mul_assoc, e] using hx) ht).div_const c
    exact ⟨fun h => by simpa [e] using step _ h, fun h => by simpa using step _ h⟩
  · have h : Continuous (fun g : G => gl2Disc g.val) := by
      unfold gl2Disc
      fun_prop
    exact isOpen_ne_fun h continuous_const
  · intro g h hg
    change gl2Disc _ ≠ 0
    rw [(conjEq g h).1]
    exact hg
  · simp [gl2Reg, gl2Disc, negId, Matrix.trace_fin_two, Matrix.det_fin_two]
    norm_num
  · intro g h
    rw [gl2PrincipalChar, (conjEq g h).1, (conjEq g h).2, gl2PrincipalChar]
  · intro g
    change gl2PrincipalChar ((-1 : Mat) * g.val) = _
    simp [gl2PrincipalChar, gl2Disc, Matrix.det_fin_two]
  · intro g hg
    exact ⟨smooth g hg, (smooth g hg).continuousAt.comp
      (show ContinuousAt (fun x : G => x.val) g from Units.continuous_val.continuousAt)⟩
  · intro h
    obtain ⟨g, _, hn⟩ := mismatch _ h Set.univ univ_mem
    exact hn rfl
