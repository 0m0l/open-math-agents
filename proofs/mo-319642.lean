import OMAStatements.S_mo_319642

open LinearMap Module.Dual

theorem OMA.solution : type_of% @OMA.S_mo_319642.main := by
  classical
  intro V _ _ A
  let B := fun z : ℂ => A - z • (LinearMap.id : V →ₗ[ℂ] V)
  let D := fun z : ℂ => A.dualMap - z •
    (LinearMap.id : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V)
  have hdual (z : ℂ) : (B z).dualMap = D z := by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro v
    change w (A v - z • v) = w (A v) - z • w v
    rw [map_sub, map_smul]
  have hspec (z : ℂ) : (¬ Function.Surjective (B z)) ↔
      ¬ Function.Injective (D z) := by
    rw [← hdual, dualMap_injective_iff]
  constructor
  · apply Set.ext
    intro z
    change ¬ (Function.Injective (B z) ∧ Function.Surjective (B z)) ↔
      (¬ Function.Injective (B z)) ∨ (¬ Function.Surjective (B z))
    tauto
  constructor
  · apply Set.ext
    intro z
    exact hspec z
  · apply Set.ext
    intro z
    change (¬ Function.Surjective (B z)) ↔
      ∃ w : Module.Dual ℂ V, w ≠ 0 ∧ ∀ v, w (A v) = z * w v
    rw [hspec, injective_iff_map_eq_zero]
    push_neg
    have hk (w : Module.Dual ℂ V) : D z w = 0 ↔ ∀ v, w (A v) = z * w v := by
      constructor
      · intro h v
        apply sub_eq_zero.mp
        exact congrArg (fun g : Module.Dual ℂ V => g v) h
      · intro h
        apply LinearMap.ext
        intro v
        exact sub_eq_zero.mpr (h v)
    constructor
    · rintro ⟨w, hw, hn⟩
      exact ⟨w, hn, (hk w).mp hw⟩
    · rintro ⟨w, hn, hw⟩
      exact ⟨w, (hk w).mpr hw, hn⟩
