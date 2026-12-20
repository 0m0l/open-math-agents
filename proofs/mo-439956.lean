import OMAStatements.S_mo_439956
import Mathlib

/-!
Expand the Clifford square in coordinates. A pure component would force
Clifford multiplication by a unit vector to vanish, contradicting the square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439956.main := by
  intro cross conjVec dot cliff
  have sq (v : Fin 3 → ℂ) (ψ : (ℂ × (Fin 3 → ℂ)) × ((Fin 3 → ℂ) × ℂ)) :
      cliff v (cliff v ψ) = (-(dot (conjVec v) v)) • ψ := by
    rcases ψ with ⟨⟨a,b⟩,c,d⟩
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · simp [cliff, dot, cross, conjVec]
      ring
    · funext i
      fin_cases i <;> simp [cliff, dot, cross, conjVec] <;> ring
    · funext i
      fin_cases i <;> simp [cliff, dot, cross, conjVec] <;> ring
    · simp [cliff, dot, cross, conjVec]
      ring
  have odd (v : Fin 3 → ℂ) (p : ℂ × (Fin 3 → ℂ)) (m : (Fin 3 → ℂ) × ℂ) :
      (cliff v (p, 0)).1 = 0 ∧ (cliff v (0, m)).2 = 0 := by
    constructor <;> refine Prod.ext ?_ ?_
    · simp [cliff, dot]
    · funext i
      fin_cases i <;> simp [cliff, cross]
    · funext i
      fin_cases i <;> simp [cliff, cross]
    · simp [cliff, dot]
  refine ⟨sq, odd, fun A => A.property.2, ?_⟩
  intro D l ψ hl hp h₁ h₂ h
  let v : Fin 3 → ℂ := ![1, 0, 0]
  have nz : cliff v ψ ≠ 0 := by
    intro he
    have hs := sq v ψ
    rw [he, show cliff v 0 = 0 from Prod.ext (odd v 0 0).1 (odd v 0 0).2] at hs
    have hv : dot (conjVec v) v = 1 := by simp [dot, conjVec, v]
    rw [hv, neg_one_smul, eq_comm, neg_eq_zero] at hs
    exact hp hs
  rcases ψ with ⟨p,m⟩
  constructor
  · intro e
    change p = 0 at e
    subst p
    have ha := congrArg Prod.fst (h v)
    rw [h₂] at ha
    exact nz (Prod.ext ((smul_eq_zero.mp
      (show l • (cliff v (0,m)).1 = 0 from ha.symm)).resolve_left hl) (odd v 0 m).2)
  · intro e
    change m = 0 at e
    subst m
    have ha := congrArg Prod.snd (h v)
    rw [h₁] at ha
    exact nz (Prod.ext (odd v p 0).1 ((smul_eq_zero.mp
      (show l • (cliff v (p,0)).2 = 0 from ha.symm)).resolve_left hl))
