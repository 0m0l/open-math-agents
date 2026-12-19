import OMAStatements.S_mo_114868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_114868.main := by
  intro X _ _ p hp η hη
  set K : Set X := {x | ∀ y, p y = 0 → η ≤ dist x y} with hK
  have hKc : IsClosed K := by
    rw [hK, Set.setOf_forall]
    refine isClosed_iInter fun y => ?_
    rw [Set.setOf_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hpos : ∀ x ∈ K, 0 < ‖p x‖ := by
    intro x hx
    rw [norm_pos_iff]
    intro h0
    have := hx x h0
    rw [dist_self] at this
    linarith
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ x ∈ K, δ ≤ ‖p x‖ := by
    rcases K.eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun x hx => by rw [hE] at hx; exact absurd hx (Set.notMem_empty x)⟩
    · obtain ⟨x0, hx0, hmin⟩ := hKc.isCompact.exists_isMinOn hne (hp.norm.continuousOn)
      exact ⟨‖p x0‖, hpos x0 hx0, fun x hx => hmin hx⟩
  refine ⟨δ, hδ, fun q _ hq x hx => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hxK : x ∈ K := fun y hy => hcon y hy
  have h1 := hδK x hxK
  have h2 := hq x
  rw [hx, dist_comm, dist_zero_right] at h2
  linarith
