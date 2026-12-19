import OMAStatements.S_mo_374097
import Mathlib

open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_374097.main := by
  intro n _
  have hd : ∀ e : OMA.S_mo_374097.Emb n, ContDiff ℝ ∞ (deriv e.f) := fun e =>
    (contDiff_infty_iff_deriv.1 e.smooth).2
  refine ⟨fun e => ⟨fun x => inner ℝ (deriv e.f x) (deriv e.f x), (hd e).inner ℝ (hd e),
    fun x => real_inner_self_pos.2 (e.regular x)⟩, ?_, fun e x => rfl⟩
  refine continuous_induced_rng.2 ?_
  let φ : C(OMA.S_mo_374097.E n, ℝ) := ⟨fun v => inner ℝ v v, continuous_id.inner continuous_id⟩
  have h : Continuous (fun e : OMA.S_mo_374097.Emb n => φ.comp (OMA.S_mo_374097.jet e).2) :=
    (ContinuousMap.continuous_postcomp φ).comp (continuous_snd.comp continuous_induced_dom)
  exact h
