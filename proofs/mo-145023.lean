import OMAStatements.S_mo_145023
import Mathlib
open OMA.S_mo_145023 Submodule

theorem OMA.solution : type_of% @OMA.S_mo_145023.main := by
  intro G E T _ _ _ _ _ A hA B q χ ψ
  have st (g : G) f (hf : f ∈ indLalg A B q χ ψ) : LinearMap.funLeft E E (· * g) f ∈ indLalg A B q χ ψ := by
    have := mem_map_of_mem (f := LinearMap.funLeft E E (· * g)) hf.1
    rw [algSmooth, map_span] at this
    exact ⟨span_mono (by rintro _ ⟨_, ⟨a, ha, s, hs, rfl⟩, rfl⟩; exact ⟨_, hA a ha g, _, hs.comp_continuous (continuous_mul_const g), rfl⟩) this, fun b x => by simpa [mul_assoc] using hf.2 b (x * g)⟩
  refine ⟨⟨⟨⟨fun g => (LinearMap.funLeft E E (· * g)).restrict (st g), ?_⟩, ?_⟩, fun _ _ _ => rfl⟩, fun f hf x => ?_, fun s hs hl a ha h => ⟨subset_span ⟨a, h, s, hl, rfl⟩, fun b x => by simp [ha b x, hs b x]; ring⟩⟩
  · ext; simp
  · intros; ext; simp [mul_assoc]
  rcases hf with ⟨h, -⟩
  induction h using span_induction with
  | mem f h => obtain ⟨a, ha, s, hs, rfl⟩ := h; exact ⟨s x • a, A.smul_mem ha _, (hs.eventually_eq x).mono fun y hy => by simp [hy, mul_comm]⟩
  | zero => exact ⟨0, A.zero_mem, .rfl⟩
  | add _ _ _ _ h k => obtain ⟨a, ha, e⟩ := h; obtain ⟨b, hb, f⟩ := k; exact ⟨a + b, A.add_mem ha hb, e.add f⟩
  | smul c _ _ h => obtain ⟨a, ha, e⟩ := h; exact ⟨c • a, A.smul_mem ha c, e.const_smul c⟩
