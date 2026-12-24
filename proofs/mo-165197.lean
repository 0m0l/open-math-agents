import OMAStatements.S_mo_165197
import Mathlib.Topology.Homeomorph.Lemmas

theorem OMA.solution : type_of% @OMA.S_mo_165197.main := by
  intro G _ V _ _ ρ
  have restrict (s : Set V) (hs : ∀ g : G, ∀ v : V, v ∈ s ↔ ρ g v ∈ s) :
      ∃ act : G → s ≃ₜ s,
        (∀ (g : G) (x : s), (act g x).1 = ρ g x.1) ∧
        (∀ x, act 1 x = x) ∧
        (∀ (g h : G) (x : s), act (g * h) x = act g (act h x)) := by
    refine ⟨fun g => (ρ g).toHomeomorph.subtype (hs g), fun _ _ => rfl, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      change ρ 1 x.val = x.val
      rw [map_one]
      rfl
    · intro g h x
      apply Subtype.ext
      change ρ (g * h) x.val = ρ g (ρ h x.val)
      rw [map_mul]
      rfl
  have hd : ∀ (g : G) (v : V), v ∈ Metric.closedBall (0 : V) 1 ↔
      ρ g v ∈ Metric.closedBall (0 : V) 1 := by
    intro g v
    simp [Metric.mem_closedBall]
  have hs : ∀ (g : G) (v : V), v ∈ Metric.sphere (0 : V) 1 ↔
      ρ g v ∈ Metric.sphere (0 : V) 1 := by
    intro g v
    simp [Metric.mem_sphere]
  exact ⟨hd, hs, restrict _ hd, restrict _ hs⟩
