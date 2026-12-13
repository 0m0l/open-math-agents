import OMAStatements.S_mo_273758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, hξ, huniq⟩
    have h2 : OMA.S_mo_273758.CyclicSeparating π.toAlgHom ((2:ℂ) • ξ) := by
      obtain ⟨hd, hs⟩ := hξ
      refine ⟨?_, ?_⟩
      · refine hd.mono ?_
        rintro _ ⟨a, rfl⟩
        refine ⟨(1/2 : ℂ) • a, ?_⟩
        simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul]
        norm_num
      · intro a ha
        apply hs a
        simp only [ContinuousLinearMap.map_smul] at ha
        exact (smul_eq_zero.mp ha).resolve_left (by norm_num)
    have he := huniq _ h2
    have hξ0 : ξ = 0 := by
      have : (2:ℂ) • ξ - (1:ℂ) • ξ = 0 := by rw [he, one_smul, sub_self]
      rw [← sub_smul] at this
      norm_num at this
      exact this
    subst hξ0
    obtain ⟨hd, hs⟩ := hξ
    have hH : Subsingleton H := by
      constructor
      have hall : ∀ x : H, x = 0 := by
        intro x
        have hr : (Set.range fun a : A => π.toAlgHom a 0) = {0} := by
          ext y; simp
        rw [hr] at hd
        have := hd.closure_eq
        rw [closure_singleton] at this
        have hx : x ∈ ({0} : Set H) := by rw [this]; trivial
        exact hx
      intro x y; rw [hall x, hall y]
    refine ⟨⟨fun a b => ?_⟩, hH⟩
    rw [hs a (by simp), hs b (by simp)]
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, ?_⟩, fun y _ => Subsingleton.elim _ _⟩
    · intro x
      exact subset_closure ⟨0, Subsingleton.elim _ _⟩
    · intro a _
      exact Subsingleton.elim _ _
