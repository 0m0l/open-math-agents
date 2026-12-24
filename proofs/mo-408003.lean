import OMAStatements.S_mo_408003
import Mathlib

-- Problem: mo-408003
-- Upstream: https://mathoverflow.net/questions/408003
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_408003.main := by
  intro K _ htwo
  have hn : (-1 : K) ≠ 1 := by
    intro h
    apply htwo
    calc
      (2 : K) = 1 + 1 := by ring
      _ = 0 := by nth_rw 1 [← h]; simp
  let D (b : Fin 4 → Bool) := Matrix.diagonal (fun i => if b i then (1 : K) else -1)
  have unitD (b : Fin 4 → Bool) : IsUnit (D b) := by
    have hh : D b * D b = 1 := by
      unfold D
      rw [Matrix.diagonal_mul_diagonal]
      refine Eq.trans ?_ Matrix.diagonal_one
      congr 1
      funext i
      split <;> simp
    exact ⟨⟨D b, D b, hh, hh⟩, rfl⟩
  constructor
  · let b : Fin 4 → Bool := fun i => decide (i ≠ 3)
    refine ⟨D b, unitD b, ?_, ?_⟩
    · intro c hc
      have h0 := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A 0 0) hc
      have h3 := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A 3 3) hc
      simp [D, b] at h0 h3
      exact hn (h3.trans h0.symm)
    · intro x hx
      funext i
      by_cases hi : i = 3
      · subst i
        simp [D, Matrix.mulVec_diagonal, hx]
      · simp [D, Matrix.mulVec_diagonal, b, hi]
  · intro a
    let e : Fin 8 ≃ (Fin 3 → Bool) := Fintype.equivOfCardEq (by simp)
    let b (k : Fin 8) : Fin 4 → Bool := Fin.cons true (e k)
    refine ⟨fun k => D (b k), fun k => unitD _, ?_, ?_⟩
    · rintro i j ⟨c, _, hc⟩
      have h (r : Fin 4) := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A r r) hc
      have h0 := h 0
      simp [D, b] at h0
      subst c
      apply e.injective
      funext r
      have hr := h r.succ
      simp [D, b] at hr
      cases hi : e i r <;> cases hj : e j r <;> simp_all only [Bool.false_eq_true,
        ↓reduceIte, Ne.symm hn]
    · intro k x
      have hs (r : Fin 4) : ((D (b k)).mulVec x r) ^ 2 = x r ^ 2 := by
        unfold D
        rw [Matrix.mulVec_diagonal]
        split <;> simp
      simp only [hs, and_self]
