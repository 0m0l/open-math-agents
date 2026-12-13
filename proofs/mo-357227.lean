import OMAStatements.S_mo_357227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_357227.main := by
  intro K _ _
  have hdec : ∀ y : OMA.S_mo_357227.Dual K,
      y = y.fst • (1 : OMA.S_mo_357227.Dual K) + y.snd • TrivSqZeroExt.inr (1 : K) := by
    intro y; ext <;> simp
  have ord2 : ∀ D : OMA.S_mo_357227.Dual K →ₗ[K] OMA.S_mo_357227.Dual K, OMA.S_mo_357227.Order 2 D := by
    intro D
    have hD : ∀ y, D y = y.fst • D 1 + y.snd • D (TrivSqZeroExt.inr (1 : K)) := by
      intro y; conv_lhs => rw [hdec y]
      rw [map_add, map_smul, map_smul]
    obtain ⟨P, hP⟩ : ∃ P, D 1 = P := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, D (TrivSqZeroExt.inr (1 : K)) = Q := ⟨_, rfl⟩
    rw [hP, hQ] at hD
    simp only [OMA.S_mo_357227.Order, OMA.S_mo_357227.comm]
    intro a b c x
    simp only [hD]
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul] <;> ring
  refine ⟨⟨TrivSqZeroExt.inr 1, ?_, ?_⟩, ord2, ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
  · ext <;> simp
  let D : OMA.S_mo_357227.Dual K →ₗ[K] OMA.S_mo_357227.Dual K :=
    { toFun := fun y => TrivSqZeroExt.inl y.snd
      map_add' := by intro x y; simp [TrivSqZeroExt.inl_add]
      map_smul' := by intro r x; ext <;> simp }
  refine ⟨D, ord2 D, ?_⟩
  simp only [OMA.S_mo_357227.Order, OMA.S_mo_357227.comm]
  intro h
  have := h (TrivSqZeroExt.inr 1) (TrivSqZeroExt.inr 1) 1
  have h2 := congrArg TrivSqZeroExt.snd this
  simp [D, TrivSqZeroExt.snd_mul] at h2
  norm_num at h2
