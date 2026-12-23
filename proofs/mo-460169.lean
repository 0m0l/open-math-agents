import OMAStatements.S_mo_460169

open OMA.S_mo_460169 Filter Set Matrix
open scoped Topology

namespace OMA.P_mo_460169

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev GroupTwo := Matrix.GeneralLinearGroup (Fin 2) ℝ

theorem continuousVal : Continuous (fun g : GroupTwo => (g.val : Mat)) :=
  (Units.continuous_val : Continuous (Units.val : GroupTwo → Mat))

theorem negSquare (n : ℕ) : negId n * negId n = 1 := by
  apply Units.ext
  change (-1 : Matrix (Fin n) (Fin n) ℝ) * (-1) = 1
  simp

theorem transport (n : ℕ) (f : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ)
    (c : ℝ) (hc : c ≠ 0) (hf : ∀ g, f (negId n * g) = c * f g) :
    ContinuousAt f (negId n) ↔ ContinuousAt f 1 := by
  have aux (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      ContinuousAt f (negId n * g) → ContinuousAt f g := by
    intro h
    have ht : ContinuousAt (fun x => f (negId n * x)) g :=
      h.comp (continuous_const.mul continuous_id).continuousAt
    have he : (fun x => c⁻¹ * f (negId n * x)) = f := by
      ext x
      rw [hf, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [← he]
    exact continuousAt_const.mul ht
  constructor
  · intro h
    exact aux 1 (by simpa using h)
  · intro h
    exact aux (negId n) (by simpa only [negSquare] using h)

theorem smoothDet : ContDiff ℝ ⊤ (fun A : Fin 2 → Fin 2 → ℝ => (Matrix.of A).det) := by
  simp only [det_fin_two, of_apply]
  fun_prop

theorem smoothDisc : ContDiff ℝ ⊤ (fun A : Fin 2 → Fin 2 → ℝ => gl2Disc (Matrix.of A)) := by
  unfold gl2Disc
  simp only [trace_fin_two, of_apply]
  exact ((by fun_prop : ContDiff ℝ ⊤ (fun A : Fin 2 → Fin 2 → ℝ => A 0 0 + A 1 1)).pow 2).sub
    (contDiff_const.mul smoothDet)

theorem smoothChar (g : GroupTwo) (hg : g ∈ gl2Reg) :
    ContDiffAt ℝ ⊤ (fun A : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of A)) g.val := by
  change gl2Disc g.val ≠ 0 at hg
  let x : Fin 2 → Fin 2 → ℝ := g.val
  have hd := smoothDisc.continuous.continuousAt (x := x)
  by_cases hp : 0 < gl2Disc g.val
  · have ha : ContDiffAt ℝ ⊤ (fun A : Fin 2 → Fin 2 → ℝ => |(Matrix.of A).det|) x :=
      by
        have hdet := smoothDet.continuous.continuousAt (x := x)
        rcases lt_or_gt_of_ne g.det_ne_zero with hn | hp'
        · apply (smoothDet.contDiffAt (x := x)).neg.congr_of_eventuallyEq
          filter_upwards [hdet (gt_mem_nhds hn)] with A hA
          exact abs_of_neg hA
        · apply (smoothDet.contDiffAt (x := x)).congr_of_eventuallyEq
          filter_upwards [hdet (lt_mem_nhds hp')] with A hA
          exact abs_of_pos hA
    have hs := ha.sqrt (abs_ne_zero.mpr g.det_ne_zero)
    have ht := smoothDisc.contDiffAt (x := x) |>.sqrt hg
    apply (((contDiffAt_const (c := (2 : ℝ))).mul hs).div ht
      (Real.sqrt_ne_zero'.mpr hp)).congr_of_eventuallyEq
    filter_upwards [hd (lt_mem_nhds hp)] with A hA
    exact if_pos hA
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hd (gt_mem_nhds (lt_of_le_of_ne (le_of_not_gt hp) hg))] with A hA
    exact if_neg (not_lt_of_ge hA.le)

noncomputable def liftMat (A : Mat) : GroupTwo :=
  if h : A.det = 0 then negId 2 else GeneralLinearGroup.mkOfDetNeZero A h

theorem liftVal (A : Mat) (h : A.det ≠ 0) : (liftMat A).val = A := by
  simp [liftMat, h]

theorem liftUnit (g : GroupTwo) : liftMat g.val = g :=
  Units.ext (liftVal _ g.det_ne_zero)

theorem liftContinuous (A : Mat) (h : A.det ≠ 0) : ContinuousAt liftMat A := by
  have hi : Topology.IsEmbedding (Units.val : GroupTwo → Mat) :=
    Units.isEmbedding_val_mk'
      (fun B hB => (continuousAt_matrix_inv B (by
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det B).mp hB)))).continuousWithinAt)
      (fun g => (GeneralLinearGroup.coe_inv g).symm)
  apply hi.isInducing.continuousAt_iff.mpr
  apply continuousAt_id.congr_of_eventuallyEq
  filter_upwards [continuous_id.matrix_det.continuousAt (eventually_ne_nhds h)] with B hB
  exact liftVal B hB

def shift (A : Mat) (t : ℝ) : Mat := !![A 0 0 + t, A 0 1; A 1 0, A 1 1]

theorem shiftZero (A : Mat) : shift A 0 = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift]

theorem shiftContinuous (A : Mat) : Continuous (shift A) := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [shift] <;> fun_prop

theorem shiftDisc (A : Mat) (t : ℝ) :
    gl2Disc (shift A t) = gl2Disc A + t * (t + 2 * (A 0 0 - A 1 1)) := by
  simp [gl2Disc, shift, trace_fin_two, det_fin_two]
  ring

theorem near (g : GroupTwo) {U : Set GroupTwo} (hU : U ∈ nhds g) :
    ∀ᶠ t in nhds (0 : ℝ),
      liftMat (shift g.val t) ∈ U ∧ (shift g.val t).det ≠ 0 := by
  have ht := (shiftContinuous g.val).continuousAt (x := 0)
  have h := (liftContinuous g.val g.det_ne_zero).comp_of_eq ht (shiftZero g.val)
  have hd := (continuous_id.matrix_det.continuousAt (x := g.val)).comp_of_eq ht (shiftZero g.val)
  have hU' : U ∈ nhds ((liftMat ∘ shift g.val) 0) := by
    simpa [Function.comp_def, shiftZero, liftUnit] using hU
  have hdet' : ((fun A : Mat => A.det) ∘ shift g.val) 0 ≠ 0 := by
    simpa [Function.comp_def, shiftZero] using g.det_ne_zero
  exact (h.tendsto.eventually hU').and (hd.tendsto.eventually (eventually_ne_nhds hdet'))

theorem regDense : Dense gl2Reg := by
  intro g
  by_cases hg : gl2Disc g.val = 0
  · rw [mem_closure_iff_nhds]
    intro U hU
    have hroot : ∀ᶠ t in nhdsWithin (0 : ℝ) (Iio 0), t + 2 * (g.val 0 0 - g.val 1 1) ≠ 0 := by
      by_cases hb : 2 * (g.val 0 0 - g.val 1 1) = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact by simpa [hb] using (show t < 0 from ht).ne
      · filter_upwards [eventually_ne_nhdsWithin (show (0 : ℝ) ≠ -(2 * (g.val 0 0 - g.val 1 1)) by simpa using (Ne.symm hb))] with t ht
        exact fun h => ht (by linarith)
    obtain ⟨t, ⟨htU, htd⟩, hr, ht⟩ :=
      ((near g hU).filter_mono nhdsWithin_le_nhds |>.and (hroot.and self_mem_nhdsWithin)).exists
    refine ⟨_, htU, ?_⟩
    change gl2Disc (liftMat (shift g.val t)).val ≠ 0
    rw [liftVal _ htd, shiftDisc, hg, zero_add]
    exact mul_ne_zero (show t < 0 from ht).ne hr
  · exact subset_closure hg

theorem blowup (U : Set GroupTwo) (hU : U ∈ nhds (negId 2)) (M : ℝ) :
    ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val := by
  let a := negId 2
  let ε : ℝ := 1 / (|M| + 1)
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨t, ⟨⟨htU, htd⟩, htε⟩, ht⟩ :=
    (((near a hU).and (lt_mem_nhds (neg_lt_zero.mpr he))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have ht0 : t < 0 := ht
  have hdet : (shift a.val t).det = 1 - t := by
    change (shift (-1 : Mat) t).det = _
    simp [shift, det_fin_two, Matrix.one_apply] <;> ring
  have hdisc : gl2Disc (shift a.val t) = t ^ 2 := by
    change gl2Disc (shift (-1 : Mat) t) = _
    simp [gl2Disc, shift, trace_fin_two, det_fin_two, Matrix.one_apply] <;> ring
  have hp : 0 < t ^ 2 := sq_pos_of_ne_zero ht0.ne
  refine ⟨_, ⟨htU, ?_⟩, ?_⟩
  · change gl2Disc (liftMat (shift a.val t)).val ≠ 0
    rw [liftVal _ htd, hdisc]
    exact hp.ne'
  rw [liftVal _ htd, gl2PrincipalChar, hdisc, if_pos hp, hdet, Real.sqrt_sq_eq_abs,
    abs_of_neg ht0, abs_of_pos (by linarith : 0 < 1 - t), lt_div_iff₀ (by linarith : 0 < -t)]
  have hs : (1 : ℝ) ≤ Real.sqrt (1 - t) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - t by linarith)
  have hlim : -t < 1 / (|M| + 1) := by
    change -ε < t at htε
    change -t < ε
    linarith
  have hsmall := (lt_div_iff₀ (by positivity : 0 < |M| + 1)).mp hlim
  have hbound := mul_le_mul_of_nonneg_right (le_abs_self M) (neg_nonneg.mpr ht0.le)
  nlinarith

end OMA.P_mo_460169

open OMA.P_mo_460169

theorem OMA.solution : type_of% @OMA.S_mo_460169.main := by
  have hd (g h : GroupTwo) : (h * g * h⁻¹).val.det = g.val.det := det_units_conj h g.val
  have hc (g h : GroupTwo) : gl2Disc (h * g * h⁻¹).val = gl2Disc g.val := by
    unfold gl2Disc
    rw [hd, show (h * g * h⁻¹).val.trace = g.val.trace from trace_units_conj h g.val]
  have hnc : negId 2 ∉ gl2Reg := by
    change ¬ gl2Disc (-1 : Mat) ≠ 0
    norm_num [gl2Disc, trace_neg, trace_one, det_neg]
  have hne (f : GroupTwo → ℝ) (hf : ContinuousAt f (negId 2)) (U : Set GroupTwo) (hU : U ∈ nhds (negId 2)) :
      ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val := by
    have hb := hf (gt_mem_nhds (show f (negId 2) < f (negId 2) + 1 by linarith))
    obtain ⟨g, ⟨⟨hg, hfg⟩, hreg⟩, hbig⟩ := blowup _ (inter_mem hU hb) (f (negId 2) + 1)
    exact ⟨g, ⟨hg, hreg⟩, ne_of_lt (lt_trans hfg hbig)⟩
  refine ⟨?_, ⟨?_, regDense, ?_, hnc⟩, ⟨?_, ?_, ?_⟩, ⟨blowup, ?_, hne⟩⟩
  · intro n
    refine ⟨Subgroup.mem_center_iff.mpr ?_, transport n⟩
    intro g
    apply Units.ext
    change g.val * (-1) = (-1) * g.val
    simp
  · have hd' : Continuous (fun A : Mat => gl2Disc A) := smoothDisc.continuous
    exact isOpen_ne_fun (hd'.comp continuousVal) continuous_const
  · intro g h hg
    change gl2Disc (h * g * h⁻¹).val ≠ 0
    rwa [hc]
  · intro g h
    simp only [gl2PrincipalChar, hd, hc]
  · intro g
    change gl2PrincipalChar ((-1 : Mat) * g.val) = _
    simp only [neg_mul, one_mul, gl2PrincipalChar, gl2Disc, trace_neg, neg_sq, det_neg]
    norm_num
  · intro g hg
    have hm : ContinuousAt (fun A : Mat => gl2PrincipalChar A) g.val :=
      (smoothChar g hg).continuousAt
    exact ⟨smoothChar g hg, hm.comp continuousVal.continuousAt⟩
  · intro h
    obtain ⟨g, _, hg⟩ := hne _ h Set.univ (by simp)
    exact hg rfl
