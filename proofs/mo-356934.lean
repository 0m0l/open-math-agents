import OMAStatements.S_mo_356934

open OMA.S_mo_356934
open Topology Filter

namespace OMA.P_mo_356934

theorem proj_cont : Continuous project := continuous_quotient_mk'

theorem proj_halve (t : Interval) : project (halve t) = project t := by
  exact (Quotient.sound (Relation.EqvGen.rel t (halve t) rfl)).symm

theorem zero_invariant {a b : Interval} (h : Relation.EqvGen halvingStep a b) :
    (a : ℝ) = 0 ↔ (b : ℝ) = 0 := by
  induction h with
  | rel x y h =>
    change halve x = y at h
    subst y
    change (x : ℝ) = 0 ↔ (x : ℝ) / 2 = 0
    constructor <;> intro h <;> linarith
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem endpoints_distinct : project origin ≠ project endpoint := by
  intro h
  have hh : Relation.EqvGen halvingStep origin endpoint := Quotient.exact h
  have z := (zero_invariant hh).mp rfl
  change (1 : ℝ) = 0 at z
  norm_num at z

theorem const_of_halve (Y : Type) [TopologicalSpace Y] [T1Space Y]
    (f : Interval → Y) (hf : Continuous f) (hh : ∀ t, f (halve t) = f t) (t : Interval) :
    f t = f origin := by
  have he (n : ℕ) : ((halve^[n]) t : ℝ) = (t : ℝ) * (1 / 2 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((halve^[n]) t : ℝ) / 2 = (t : ℝ) * (1 / 2 : ℝ)^(n + 1)
      rw [ih, pow_succ]
      ring
  have hlim : Tendsto (fun n : ℕ => (halve^[n]) t) atTop (𝓝 origin) := by
    apply tendsto_subtype_rng.mpr
    simp only [he]
    change Tendsto (fun n : ℕ => (t : ℝ) * (1 / 2 : ℝ)^n) atTop (𝓝 (0 : ℝ))
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using hp.const_mul (t : ℝ)
  have hh' (n : ℕ) : f ((halve^[n]) t) = f t := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hh, ih]
  have hlim' : Tendsto (fun _ : ℕ => f t) atTop (𝓝 (f origin)) :=
    ((hf.tendsto origin).comp hlim).congr hh'
  exact tendsto_const_nhds_iff.mp hlim'

end OMA.P_mo_356934

open OMA.P_mo_356934

theorem OMA.solution : type_of% @OMA.S_mo_356934.main := by
  have hc : Continuous halve := by
    unfold halve
    exact Continuous.subtype_mk (continuous_subtype_val.div_const 2) _
  have hi : Function.Injective halve := by
    intro a b h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    change (a : ℝ) / 2 = (b : ℝ) / 2 at he
    linarith
  refine ⟨IsClosedEmbedding.id, hc.isClosedEmbedding hi, inferInstance, proj_cont,
    proj_halve, ?_, endpoints_distinct, const_of_halve, ?_⟩
  · intro Y _ f hf hh
    have respects (a b : Interval) (h : halvingSetoid.r a b) : f a = f b := by
      change Relation.EqvGen halvingStep a b at h
      induction h with
      | rel x y h =>
        change halve x = y at h
        rw [← h, hh]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    refine ⟨Quotient.lift f respects, ⟨hf.quotient_lift respects, fun _ => rfl⟩, ?_⟩
    intro g hg
    funext q
    induction q using Quotient.inductionOn with
    | _ t => exact hg.2 t
  · intro h
    letI : T1Space HalvingQuotient := h
    exact endpoints_distinct (const_of_halve _ project proj_cont proj_halve endpoint).symm
