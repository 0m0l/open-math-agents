import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R1
import Mathlib

/-! Embed `A ⊆ [0, N)` into `ZMod p` for a Bertrand prime `2N < p ≤ 4N`. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro k N _ hN A hA hf
  have ⟨p, hp, h1, h2⟩ := Nat.bertrand (2 * N) (by omega)
  have := Fact.mk hp
  have hl : ∀ x ∈ A, (x : ZMod p).val = x := fun x hx =>
    ZMod.val_natCast_of_lt (by have := hA hx; simp at this; omega)
  refine ⟨p, hp, h1, by omega, Finset.card_image_of_injOn (Set.LeftInvOn.injOn hl), ?_⟩
  rintro ⟨a, d, hd, hm⟩
  wlog h : d.val + N < p generalizing a d
  -- the reversed progression `a + (k - 1) d, ..., a` has difference `-d`
  apply this (a + k * d - d) (-d) (by simpa)
  intro i hi
  convert hm (k - (i + 1)) (by omega) using 1
  push_cast [Nat.cast_sub hi]
  ring
  simp [ZMod.neg_val, hd]
  omega
  -- main case: no wraparound, so `(a + i d).val = a.val + i d.val` along the progression
  have hv : ∀ i < k, (a + i * d).val ∈ A := fun i hi => by
    have ⟨y, hy, e⟩ := Finset.mem_image.1 (hm i hi)
    rwa [← e, hl y hy]
  have key : ∀ i < k, (a + i * d).val = a.val + i * d.val := by
    intro i hi
    induction i
    simp
    next i ih =>
    have := hA (hv i (by omega))
    simp at this
    push_cast [add_one_mul, ← add_assoc]
    rw [ZMod.val_add_of_lt] <;> linarith [ih (by omega)]
  exact hf ⟨_, _, ZMod.val_pos.2 hd, fun i => key i i.2 ▸ hv i i.2⟩
