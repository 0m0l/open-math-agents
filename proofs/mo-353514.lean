import OMAStatements.S_mo_353514
import Mathlib

-- Problem: mo-353514
-- Upstream: https://mathoverflow.net/questions/353514
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_353514
open OMA.S_mo_353514

lemma lower (t : Term) : 2 ≤ size t := by
  cases t <;> simp only [size] <;> omega

lemma closedLower (t : Term) (h : ClosedAt 0 t) : 4 ≤ size t := by
  cases t with
  | var n => simp [ClosedAt] at h
  | lam t => rw [size]; have := lower t; omega
  | app t u => rw [size]; have := lower t; omega

lemma small (t : Term) (h : ClosedAt 0 t) (b : size t ≤ 7) :
    t = .lam (.var 0) ∨ t = .lam (.lam (.var 0)) ∨ t = .lam (.lam (.var 1)) := by
  cases t with
  | var n => simp [ClosedAt] at h
  | app t u =>
    rw [ClosedAt] at h
    rw [size] at b
    have := closedLower t h.1
    have := lower u
    omega
  | lam t =>
    rw [size] at b
    cases t with
    | var n =>
      simp only [ClosedAt] at h
      rw [show n = 0 by omega]
      exact Or.inl rfl
    | app t u =>
      rw [size] at b
      have := lower t
      have := lower u
      omega
    | lam t =>
      rw [size] at b
      cases t with
      | var n =>
        rw [size] at b
        rcases show n = 0 ∨ n = 1 by omega with rfl | rfl <;> simp
      | lam t => rw [size] at b; have := lower t; omega
      | app t u => rw [size] at b; have := lower t; omega

lemma loop (u : Term) (h : Relation.ReflTransGen Step omegaTerm u) : u = omegaTerm := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    subst_vars
    unfold omegaTerm at step
    cases step with
    | beta => rfl
    | appL s | appR s =>
      cases s with
      | lam a =>
        cases a with
        | appL v | appR v => cases v

end OMA.Aux_mo_353514

open OMA.S_mo_353514 OMA.Aux_mo_353514

theorem OMA.solution : type_of% @OMA.S_mo_353514.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, loop, ?_⟩
  · intro t h
    by_cases b : size t ≤ 7
    · rcases small t h b with rfl | rfl | rfl <;> simp [size]
    · omega
  · intro t
    constructor
    · rintro ⟨h, e⟩
      rcases small t h (by omega) with rfl | rfl | rfl <;> simp_all [size]
    · rintro rfl; simp [ClosedAt, size]
  · intro u s
    cases s with
    | lam v => cases v
  · intro t
    constructor
    · rintro ⟨h, e⟩
      rcases small t h (by omega) with rfl | rfl | rfl <;> simp_all [size]
    · rintro rfl; simp [ClosedAt, size]
  · intro u s
    cases s with
    | lam v => cases v with
      | lam w => cases w
  · intro t
    constructor
    · rintro ⟨h, e⟩
      rcases small t h (by omega) with rfl | rfl | rfl <;> simp_all [size]
    · rintro rfl; simp [ClosedAt, size]
  · intro u s
    cases s with
    | lam v => cases v with
      | lam w => cases w
  · simp [omegaTerm, ClosedAt]
  · rintro ⟨u, h, n⟩
    rw [loop u h] at n
    exact n _ (Step.beta _ _)
