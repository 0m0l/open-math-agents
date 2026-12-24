import OMAStatements.S_mo_302055
import Mathlib

/-! The first projection maps ℕ × Circle onto the infinite discrete ℕ, so the space is not compact;
the indicator of the compact component {0} × Circle is a nonzero self-adjoint idempotent with
compact support. -/

theorem OMA.solution : type_of% @OMA.S_mo_302055.main := by
  refine ⟨fun hc => ?_, ?_⟩
  · have h1 : IsCompact (Prod.fst '' (Set.univ : Set (ℕ × Circle))) := hc.image continuous_fst
    have h2 : Prod.fst '' (Set.univ : Set (ℕ × Circle)) = Set.univ := by
      ext n; simp only [Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨(n, 1), rfl⟩
    rw [h2] at h1
    exact Set.infinite_univ (h1.finite_of_discrete)
  · let f : ℕ → ℂ := fun n => if n = 0 then 1 else 0
    let p : C(ℕ × Circle, ℂ) := ⟨fun x => f x.1, (continuous_of_discreteTopology (f := f)).comp continuous_fst⟩
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · apply HasCompactSupport.intro ((isCompact_singleton (x := (0 : ℕ))).prod isCompact_univ)
      intro x hx
      have : x.1 ≠ 0 := fun h => hx ⟨h, Set.mem_univ _⟩
      simp [p, f, this]
    · intro h
      have := congrArg (fun q : C(ℕ × Circle, ℂ) => q ((0 : ℕ), (1 : Circle))) h
      simp [p, f] at this
    · ext x
      simp only [ContinuousMap.mul_apply, p, f, ContinuousMap.coe_mk]
      split_ifs <;> simp
    · ext x
      simp only [ContinuousMap.star_apply, p, f, ContinuousMap.coe_mk]
      split_ifs <;> simp
