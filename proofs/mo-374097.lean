import OMAStatements.S_mo_374097
import Mathlib

open scoped ContDiff
open OMA.S_mo_374097

theorem OMA.solution : type_of% @OMA.S_mo_374097.main := by
  intro n _
  have hsm : ∀ e : Emb n, ContDiff ℝ ∞ (fun x => inner ℝ (deriv e.f x) (deriv e.f x)) := by
    intro e
    have hd : ContDiff ℝ ∞ (deriv e.f) := (contDiff_infty_iff_deriv.mp e.smooth).2
    exact hd.inner ℝ hd
  have hpos : ∀ (e : Emb n) x, 0 < inner ℝ (deriv e.f x) (deriv e.f x) := by
    intro e x
    exact real_inner_self_pos.mpr (e.regular x)
  let P : Emb n → OMA.S_mo_374097.Metric := fun e => ⟨_, hsm e, hpos e⟩
  let innerSelf : C(E n, ℝ) := ⟨fun v => inner ℝ v v, by fun_prop⟩
  refine ⟨P, ?_, fun e x => rfl⟩
  apply continuous_induced_rng.mpr
  have : field ∘ P = (fun h : C(ℝ, E n) => innerSelf.comp h) ∘ Prod.snd ∘ jet := by
    funext e; rfl
  rw [this]
  exact (ContinuousMap.continuous_postcomp _).comp (continuous_snd.comp continuous_induced_dom)
