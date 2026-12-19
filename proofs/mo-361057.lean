import OMAStatements.S_mo_361057
import Mathlib
open OMA.S_mo_361057 Filter Topology
private noncomputable def rad (x : V) : ℝ := ‖x.val‖
private lemma radlc : IsLocallyConstant rad := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨{y | ‖y.val-x.val‖ < ‖x.val‖}, isOpen_lt (by fun_prop) continuous_const, ?_, ?_⟩
  · simpa using norm_pos_iff.mpr x.property
  · intro y hy
    change ‖y.val-x.val‖ < ‖x.val‖ at hy
    rw [← dist_eq_norm, ← dist_zero_right] at hy
    change ‖y.val‖ = ‖x.val‖
    simp only [← dist_zero_right]
    letI : IsUltrametricDist (K × K) := ⟨by
      intro u v w
      change max (dist u.1 w.1) (dist u.2 w.2) ≤ max (max (dist u.1 v.1) (dist u.2 v.2)) (max (dist v.1 w.1) (dist v.2 w.2))
      have a := IsUltrametricDist.dist_triangle_max u.1 v.1 w.1
      have b := IsUltrametricDist.dist_triangle_max u.2 v.2 w.2
      grind⟩
    have h := IsUltrametricDist.dist_triangle_max y.val x.val 0
    have k := IsUltrametricDist.dist_triangle_max x.val y.val 0
    rw [dist_comm x.val y.val] at k
    grind
private noncomputable def twist (x : V) : V := ⟨(2*x.val.1,x.val.2), by
  intro h
  apply x.property
  apply Prod.ext
  · simpa using congrArg Prod.fst h
  · simpa using congrArg Prod.snd h⟩
private noncomputable def flag (x : V) : ℝ := rad (twist x) / rad x
private lemma flaglc : IsLocallyConstant flag := (radlc.comp_continuous (show Continuous twist by unfold twist; fun_prop)).div radlc
private lemma rs (a : K) (h : a ≠ 0) (x : V) : rad (scale a h x) = ‖a‖ * rad x := norm_smul a x.val
private lemma fs (a : K) (h : a ≠ 0) (x : V) : flag (scale a h x) = flag x := by
  have k : twist (scale a h x) = scale a h (twist x) := by ext <;> simp [twist,scale] <;> ring
  simp only [flag,k,rs]
  exact mul_div_mul_left _ _ (norm_ne_zero_iff.mpr h)
theorem OMA.solution : type_of% @OMA.S_mo_361057.main := by
  have hR : IsLocallyConstant (fun p : V × V => (rad p.1 : ℂ)) := (radlc.comp_continuous continuous_fst).comp Complex.ofReal
  have hF : IsLocallyConstant (fun p : V × V => (flag p.2 : ℂ)) := (flaglc.comp_continuous continuous_snd).comp Complex.ofReal
  have hp : ‖(2 : K)‖ = 1/2 := by simpa using (Padic.norm_p (p := 2))
  constructor
  · refine ⟨fun p => (rad p.1 : ℂ) * flag p.2, ⟨hR.mul hF, ?_⟩, ?_⟩
    · intros; simp [rs, fs, mul_assoc]
    · intro h
      have k := h.2 e e w
      norm_num [rad,flag,twist,e,w,Prod.norm_def,hp] at k
  constructor
  · refine ⟨_, ⟨⟨hR, ?_⟩, fun _ _ _ => rfl⟩, ?_⟩
    · intros; simp [rs]
    · norm_num [rad,e,Prod.norm_def]
  constructor
  · rintro ⟨f,h,he,hi⟩
    let chart (z : K) : V := ⟨(1,z), by simp⟩
    have hc : Continuous (fun z => (chart z,e)) := by unfold chart; fun_prop
    have hl := (h.1.comp_continuous hc).eventually_eq 0
    obtain ⟨r,hr,H⟩ := Metric.eventually_nhds_iff.mp hl
    obtain ⟨z,hz,hzr⟩ := NormedField.exists_norm_lt K hr
    have hz' := norm_pos_iff.mp hz
    have A (a : K) (ha : a ≠ 0) : f (chart a,e) = (‖a‖ : ℂ) := by
      have eqn : chart a = scale a ha (lower a⁻¹ e) := by ext <;> simp [chart,scale,OMA.S_mo_361057.lower,e,ha]
      have k := h.2 a 1 ha one_ne_zero (lower a⁻¹ e) e
      have j := hi a⁻¹ 0 e e
      have j' : f (OMA.S_mo_361057.lower a⁻¹ e,e) = 1 := by simpa only [show OMA.S_mo_361057.lower 0 e = e by ext <;> simp [OMA.S_mo_361057.lower,e], he] using j
      rw [eqn]
      simpa only [show scale 1 one_ne_zero e = e by ext <;> simp [scale], j',mul_one] using k
    have H1 := H (y := z) (by simpa using hzr)
    have H2 := H (y := 2*z) (by simpa [norm_mul,hp] using (show 1/2 * ‖z‖ < r by linarith))
    have eqn := H1.trans H2.symm
    change f (chart z,e) = f (chart (2*z),e) at eqn
    rw [A z hz', A _ (mul_ne_zero (by norm_num) hz'), norm_mul,hp] at eqn
    have k := congrArg Complex.re eqn
    push_cast at k
    simp at k
    linarith
  · rintro ⟨f,h,h1,h0⟩
    have k := h.2 e e w
    simp [h1,h0] at k
