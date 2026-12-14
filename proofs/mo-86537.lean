import OMAStatements.S_mo_86537
import Mathlib.Data.Fin.SuccPred

open OMA.S_mo_86537
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_86537.main := by
  classical
  intro K _ n n₀ n₁ W
  constructor
  · intro h
    ext v
    constructor
    · intro hv
      let B : Matrix (Fin n₀) (Fin n₁) K :=
        fun k j => if Fin.castLE h k = j then 1 else 0
      obtain ⟨w, hw, he⟩ := hv B
      have hvw : v = w := by
        ext i j
        have hh := congrFun (congrFun he i) (Fin.castLE h j)
        change (∑ k : Fin n₀, v i k * B k (Fin.castLE h j)) =
          (∑ k : Fin n₀, w i k * B k (Fin.castLE h j)) at hh
        simpa [B, mul_ite] using hh
      rw [hvw]
      exact hw
    · intro hv B
      exact ⟨v, hv, rfl⟩
  · rintro rfl
    ext v
    constructor
    · intro _
      exact Set.mem_univ v
    · intro _ B
      refine ⟨0, W.zero_mem, ?_⟩
      ext i j
      exact Fin.elim0 j
