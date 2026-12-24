import OMAStatements.S_mo_234312
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_234312.main := by
  intro V _ _ E M W A B k η L hB hGB hst hbil hE hM hW hL
  have hQ : Tendsto (fun n => OMA.S_mo_234312.second E M W (η n) (η n)) atTop (𝓝 (0 + 2*A - B)) := by
    unfold OMA.S_mo_234312.second
    exact (hE.add (hM.const_mul 2)).sub hW
  have h0 : 0 ≤ 0 + 2*A - B := ge_of_tendsto' hQ (fun n => hst _)
  have h1 : Real.pi*k ≤ A := by linarith
  have h2 : A ≤ 2*Real.pi*k := by linarith
  have h3 : ∀ f, (L f)^2 ≤ 4*(A - Real.pi*k)*OMA.S_mo_234312.second E M W f f := by
    intro f
    have key : ∀ x : ℝ, 0 ≤ (0 + 2*A - B) * (x*x) + (2 * L f) * x + OMA.S_mo_234312.second E M W f f := by
      intro x
      have ht : Tendsto (fun n => x^2 * OMA.S_mo_234312.second E M W (η n) (η n) + 2*x*1 * OMA.S_mo_234312.second E M W (η n) f + 1^2 * OMA.S_mo_234312.second E M W f f) atTop
          (𝓝 (x^2 * (0 + 2*A - B) + 2*x*1 * L f + 1^2 * OMA.S_mo_234312.second E M W f f)) :=
        ((hQ.const_mul _).add ((hL f).const_mul _)).add tendsto_const_nhds
      have := ge_of_tendsto' ht (fun n => by
        rw [← hbil]; exact hst _)
      nlinarith [this]
    have hd := discrim_le_zero key
    unfold discrim at hd
    have e : 0 + 2*A - B = 4*(A - Real.pi*k) := by linarith
    rw [e] at hd
    nlinarith [hd]
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨f, hf⟩
  rcases lt_or_eq_of_le h1 with h | h
  · exact h
  · have := h3 f
    rw [← h, sub_self, mul_zero, zero_mul] at this
    exact absurd (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))) hf
