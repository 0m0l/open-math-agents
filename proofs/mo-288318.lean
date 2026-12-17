import OMAStatements.S_mo_288318
import Mathlib.Topology.Algebra.Module.PerfectSpace

open OMA.S_mo_288318

namespace OMA.P_mo_288318

def frame (z : ℂ) : Frame := ⟨(z, 1), by simp⟩

def curve (z : ℂ) : Total := Quot.mk ChangeFrame (frame z, z)

lemma curve_cont : Continuous curve := by
  have hf : Continuous frame :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  exact continuous_quot_mk.comp (hf.prodMk continuous_id)

lemma curve_orbit (z : ℂ) (hz : z ≠ 0) : curve z ∈ liftOrbit := by
  refine ⟨Units.mk0 z⁻¹ (inv_ne_zero hz), ?_⟩
  apply Quot.sound
  refine ⟨z, hz, ?_, ?_, ?_⟩
  · change z = z * 1
    simp
  · change (1 : ℂ) = z * (z⁻¹ * 1)
    simp [hz]
  · change z = z * 1
    simp

end OMA.P_mo_288318

theorem OMA.solution : type_of% @OMA.S_mo_288318.main := by
  open OMA.P_mo_288318 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q h
    obtain ⟨k, hk, ha, _, hc⟩ := h
    unfold coordinate
    rw [hc, ha, mul_right_inj' hk]
  · intros
    rfl
  · change (1 : ℂ) ≠ 0
    exact one_ne_zero
  · refine ⟨curve 0, ⟨frame 0, rfl⟩, ?_⟩
    have h : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) :=
      dense_compl_singleton (0 : ℂ) 0
    apply closure_mono _ (mem_closure_image curve_cont.continuousAt h)
    rintro _ ⟨z, hz, rfl⟩
    exact curve_orbit z (by simpa using hz)
