import OMAStatements.S_mo_133996
import Mathlib

-- Problem: mo-133996
-- Upstream: https://mathoverflow.net/questions/133996
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set
open scoped ContDiff ENNReal
open OMA.S_mo_133996

namespace OMA.Aux_mo_133996

variable {n : ℕ} {Ω : Set (Rn n)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma lap {t : Rn n → ℝ} (ht : test Ω t) :
    Continuous (negLap t) ∧ HasCompactSupport (negLap t) := by
  have hd := (ht.1.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  constructor
  · apply Continuous.neg
    apply continuous_finsetSum
    intro i _
    exact (hd.clm_apply continuous_const).clm_apply continuous_const
  · let trace := fun A : Rn n →L[ℝ] Rn n →L[ℝ] ℝ =>
      -∑ i : Fin n, A (Pi.single i 1) (Pi.single i 1)
    exact ((ht.2.1.fderiv ℝ).fderiv ℝ).comp_left (g := trace) (by simp [trace])

lemma symmForm (J : H →L[ℝ] Sq Ω) (C : Rn n → ℝ) (u w : H) :
    form J C u w = form J C w u := by
  unfold form
  rw [real_inner_comm u w]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact mul_right_comm _ _ _

lemma forcing (J : H →L[ℝ] Sq Ω) (hJ : dirichlet Ω J)
    (ho : IsOpen Ω) (C : Rn n → ℝ) (hc : ContinuousOn C Ω)
    (a : H) (ha : a ∈ core Ω J) :
    ∃ f : Sq Ω, MemLp ⇑f ∞ (vol Ω) ∧ ∀ w, form J C a w = inner ℝ f (J w) := by
  obtain ⟨t, ht, he⟩ := ha
  have cp : Continuous (C * t) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport t
    · exact (hc.continuousAt (ho.mem_nhds (ht.2.2 hx))).mul ht.1.continuous.continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [Pi.mul_apply, hy]
  obtain ⟨cl, sl⟩ := lap ht
  have hl : MemLp (negLap t) 2 (vol Ω) := cl.memLp_of_hasCompactSupport sl
  have hp : MemLp (C * t) 2 (vol Ω) := cp.memLp_of_hasCompactSupport ht.2.1.mul_left
  have hf := hl.sub hp
  refine ⟨hf.toLp _, memLp_congr_ae hf.coeFn_toLp |>.mpr ?_, fun w => ?_⟩
  · exact (cl.sub cp).memLp_of_hasCompactSupport (sl.sub ht.2.1.mul_left)
  rw [form, hJ.2.2.2 t ht a he w, L2.inner_def]
  have hi : Integrable (fun x => C x * J a x * J w x) (vol Ω) := by
    apply (hp.integrable_mul (Lp.memLp (J w))).congr
    filter_upwards [he] with x hx
    simp [hx]
  have il : Integrable (fun x => negLap t x * J w x) (vol Ω) := hl.integrable_mul (Lp.memLp (J w))
  rw [← integral_sub il hi]
  apply integral_congr_ae
  filter_upwards [he, hf.coeFn_toLp] with x hx hy
  simp [hy, hx]
  ring

end OMA.Aux_mo_133996

open OMA.Aux_mo_133996

theorem OMA.solution : type_of% @OMA.S_mo_133996.main := by
  intro n _ Ω ho _ _ _ H _ _ _ J hJ C hc _ v V _ _ _ _ solve
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine closure_minimal (s := core Ω J) (t := {a | inner ℝ a v = 0}) ?_
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) (hJ.2.2.1 v)
  intro a ha
  obtain ⟨f, hf, hfa⟩ := forcing J hJ ho C hc.continuousOn a ha
  obtain ⟨u, hu, hfu⟩ := solve f hf
  have he : J (a - u) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    refine closure_minimal (s := core Ω J) (t := {b | inner ℝ (J b) (J (a - u)) = 0}) ?_
      (isClosed_eq (J.continuous.inner continuous_const) continuous_const) (hJ.2.2.1 (a - u))
    rintro b ⟨t, ht, hb⟩
    have hm : MemLp ⇑(J b) ∞ (vol Ω) :=
      (memLp_congr_ae hb).mpr (ht.1.continuous.memLp_of_hasCompactSupport ht.2.1)
    obtain ⟨w, _, hw⟩ := solve (J b) hm
    change inner ℝ (J b) (J (a - u)) = 0
    rw [map_sub, inner_sub_right, ← (hw a).2, ← (hw u).2, symmForm J C w a,
      symmForm J C w u, hfa w, (hfu w).2, sub_self]
  have eau := sub_eq_zero.mp (hJ.1 (he.trans (map_zero J).symm))
  exact eau.symm ▸ hu
