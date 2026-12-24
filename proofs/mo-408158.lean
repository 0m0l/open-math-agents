import OMAStatements.S_mo_408158

open MeasureTheory Set
open OMA.S_mo_408158
open scoped OMA.S_mo_408158 ENNReal

namespace OMA.P_mo_408158

@[simp] lemma shift_apply (a : ℝ) (x : PathR) (t : Time) :
    shift a x t = x t + a := rfl

lemma shift_inv (a : ℝ) (x : PathR) : shift (-a) (shift a x) = x := by
  ext t
  simp

lemma meas_shift (a : ℝ) : Measurable (shift a) :=
  (show Continuous (shift a) from continuous_id.add continuous_const).measurable

def translation (a : ℝ) : PathR ≃ᵐ PathR where
  toFun := shift a
  invFun := shift (-a)
  left_inv := shift_inv a
  right_inv := by intro x; simpa using shift_inv (-a) x
  measurable_toFun := meas_shift a
  measurable_invFun := meas_shift (-a)

@[simp] lemma inc_shift (a : ℝ) (s t : Time) (x : PathR) :
    inc s t (shift a x) = inc s t x := by
  simp [inc]

lemma elementary_pull {F : Info} {W : PathR → PathR} {t : Time} {H J}
    (g : PathR → PathR) (h : Elementary F W t H J) :
    Elementary (fun s => (F s).comap g) (W ∘ g) t (fun r x => H r (g x)) (J ∘ g) := by
  induction h with
  | rect s u hs hu A hA c =>
    exact Elementary.rect (F := fun s => (F s).comap g) (W := W ∘ g)
      s u hs hu (g ⁻¹' A) ((comap_measurable g) hA) c
  | add _ _ ih ih' => exact Elementary.add ih ih'

lemma transport (P : Law) (a : ℝ) (h : P ∈ diffusions) : orbit P a ∈ diffusions := by
  obtain ⟨F, W, σ, hF, hle, ⟨hcoord, hmart⟩, ⟨hW, hadapt, hzero, hgauss⟩, hσ, hito⟩ := h
  let e := translation a
  let G : Info := fun t => (F t).comap e.symm
  have hG : ∀ t, G t ≤ pathMeas := fun t =>
    (MeasurableSpace.comap_mono (hle t)).trans e.symm.measurable.comap_le
  change ∃ (F : Info) (W : PathR → PathR) (σ : Time × ℝ → ℝ), _
  rw [orbit, ProbabilityMeasure.toMeasure_map]
  change ∃ (F : Info) (W : PathR → PathR) (σ : Time × ℝ → ℝ),
    Monotone F ∧ (∀ t, F t ≤ pathMeas) ∧ SquareMart (P.toMeasure.map e) F ∧
    Wiener (P.toMeasure.map e) F W ∧ Measurable σ ∧ Ito (P.toMeasure.map e) F W σ
  refine ⟨G, W ∘ e.symm, fun q => σ (q.1, q.2 - a),
    fun s t hst => MeasurableSpace.comap_mono (hF hst), hG, ?_, ?_,
    hσ.comp (measurable_fst.prodMk (measurable_snd.sub_const a)), ?_⟩
  · constructor
    · intro t
      have hev : Measurable (fun x : PathR => x t) := (continuous_eval_const t).measurable
      refine ⟨?_, (memLp_map_measure_iff hev.aestronglyMeasurable e.measurable.aemeasurable).2 ?_⟩
      · have hm := ((hcoord t).1.comp (comap_measurable (e.symm : PathR → PathR))).add_const a
        convert hm using 1
        ext x
        change x t = (x t + -a) + a
        ring
      · exact (hcoord t).2.add (memLp_const a)
    · intro s t hst A hA
      obtain ⟨B, hB, rfl⟩ := hA
      rw [integral_map_equiv e]
      convert hmart s t hst B hB using 2
      ext x
      by_cases hx : x ∈ B <;>
        simp [hx, show inc s t (e x) = inc s t x from inc_shift a s t x]
  · refine ⟨hW.comp e.symm.measurable, fun t => (hadapt t).comp (comap_measurable _), ?_, ?_⟩
    · rw [e.map_apply]
      simpa [Function.comp_def] using hzero
    · intro s t hst A hA B hB
      obtain ⟨C, hC, rfl⟩ := hA
      rw [e.map_apply, e.map_apply]
      simpa [preimage_inter, preimage_preimage, Function.comp_def] using hgauss s t hst C hC B hB
  · intro t ε hε
    obtain ⟨H, J, hE, hH, hJ⟩ := hito t ε hε
    refine ⟨fun r x => H r (e.symm x), J ∘ e.symm, elementary_pull e.symm hE, ?_, ?_⟩
    · simp only [lintegral_map_equiv, e.symm_apply_apply]
      have ha (r : Time) (x : PathR) : (e x) r - a = x r := by
        change x r + a - a = x r
        exact add_sub_cancel_right _ _
      simpa only [ha] using hH
    · simpa only [lintegral_map_equiv, Function.comp_apply, e.symm_apply_apply,
        show ∀ x, inc 0 t (e x) = inc 0 t x from inc_shift a 0 t] using hJ

lemma orbit_inv (P : Law) (a : ℝ) : orbit (orbit P a) (-a) = P := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [orbit, ProbabilityMeasure.toMeasure_map]
  exact (translation a).map_symm_map

lemma nonopen : ∃ P : Law, ¬ @IsOpen Law orbitTopology ({P} : Set Law) := by
  let P : Law := ⟨Measure.dirac (0 : PathR), inferInstance⟩
  refine ⟨P, fun h => not_isOpen_singleton (0 : ℝ) ?_⟩
  have ho := isOpen_coinduced.mp (isOpen_iSup_iff.mp h P)
  suffices heq : orbit P ⁻¹' ({P} : Set Law) = {0} by rwa [heq] at ho
  ext a
  change orbit P a = P ↔ a = 0
  have hm : (orbit P a).toMeasure = Measure.dirac (shift a (0 : PathR)) := by
    simp only [orbit, ProbabilityMeasure.toMeasure_map]
    exact Measure.map_dirac' (meas_shift a) _
  constructor
  · intro h'
    have hp : shift a (0 : PathR) = 0 :=
      injective_dirac (hm.symm.trans (congrArg ProbabilityMeasure.toMeasure h'))
    simpa using congrArg (fun x : PathR => x (0 : Time)) hp
  · rintro rfl
    apply ProbabilityMeasure.toMeasure_injective
    rw [hm]
    exact congrArg Measure.dirac (by ext t; simp)

end OMA.P_mo_408158

open OMA.P_mo_408158

theorem OMA.solution : type_of% @OMA.S_mo_408158.main := by
  have hinv (P : Law) (a : ℝ) : orbit P a ∈ diffusions ↔ P ∈ diffusions :=
    ⟨fun h => orbit_inv P a ▸ transport (orbit P a) (-a) h, transport P a⟩
  refine ⟨?_, hinv, nonopen⟩
  apply isClosed_iSup_iff.mpr
  intro P
  apply isClosed_coinduced.mpr
  by_cases h : P ∈ diffusions
  · have heq : orbit P ⁻¹' diffusions = univ := by
      ext a
      simp [(hinv P a).2 h]
    rw [heq]
    exact isClosed_univ
  · have heq : orbit P ⁻¹' diffusions = ∅ := by
      ext a
      simp [hinv, h]
    rw [heq]
    exact isClosed_empty
