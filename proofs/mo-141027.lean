import OMAStatements.S_mo_141027

open Polynomial OMA.S_mo_141027

namespace OMA.P_mo_141027

lemma deval (a b x : ℂ) :
    (fibre a (some b)).derivative.eval x = 3 * (x ^ 2 - a) := by
  simp [fibre, derivative_sub, derivative_X_pow, derivative_C_mul_X]
  ring

lemma crit (a b : ℂ) :
    ¬ conductorBound a (some b) 0 ↔ ∃ x : ℂ, x ^ 2 = a ∧ b = -2 * a * x := by
  have hd : (fibre a (some b)).derivative ≠ 0 := by
    intro h
    have h0 := deval a b 0
    have h1 := deval a b 1
    rw [h] at h0 h1
    simp at h0 h1
    norm_num [h0] at h1
  unfold conductorBound
  push_neg
  simp only [zero_mul, rootMultiplicity_pos hd]
  constructor
  · rintro ⟨x, hx, hy⟩
    change (fibre a (some b)).derivative.eval x = 0 at hy
    rw [deval] at hy
    have hs : x ^ 2 = a := by
      rcases mul_eq_zero.mp hy with h | h
      · norm_num at h
      · exact sub_eq_zero.mp h
    change (fibre a (some b)).eval x = 0 at hx
    simp [fibre] at hx
    refine ⟨x, hs, ?_⟩
    have hcube : x ^ 3 = a * x := by rw [show x ^ 3 = x ^ 2 * x by ring, hs]
    rw [hcube] at hx
    linear_combination -hx
  · rintro ⟨x, hs, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · change (fibre a (some (-2 * a * x))).eval x = 0
      simp [fibre]
      rw [show x ^ 3 = x ^ 2 * x by ring, hs]
      ring
    · change (fibre a (some (-2 * a * x))).derivative.eval x = 0
      rw [deval, hs, sub_self, mul_zero]

lemma infcrit (a : ℂ) : ¬ conductorBound a none 0 := by
  intro h
  have hx : (fibre a none).IsRoot 0 := by simp [fibre, IsRoot]
  have hd : (fibre a none).derivative ≠ 0 := by
    intro h
    have h1 := congrArg (eval (1 : ℂ)) h
    norm_num [fibre, derivative_X_pow] at h1
  have hr : (fibre a none).derivative.IsRoot 0 := by
    norm_num [fibre, IsRoot, derivative_X_pow]
  have hp := (rootMultiplicity_pos hd).mpr hr
  have hh : (fibre a none).derivative.rootMultiplicity 0 ≤ 0 := by
    simpa only [zero_mul] using h 0 hx
  exact (not_lt_of_ge hh) hp

lemma total_zero : conductorTotal 0 = 2 := by
  have hset : {b : Option ℂ | ¬ conductorBound 0 b 0} = {none, some 0} := by
    ext b
    cases b with
    | none => simp [infcrit]
    | some b =>
      simp only [Set.mem_setOf_eq, crit, Set.mem_insert_iff, Set.mem_singleton_iff,
        Option.some_ne_none, false_or, Option.some.injEq, mul_zero, zero_mul]
      constructor
      · rintro ⟨x, _, h⟩
        exact h
      · intro h
        exact ⟨0, by simp, h⟩
  rw [conductorTotal, hset, Set.encard_pair (by simp)]

lemma total_ne (a : ℂ) (ha : a ≠ 0) : conductorTotal a = 3 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq a (n := 2) (by decide)
  have hn : s ≠ 0 := by intro h; simp [h] at hs; exact ha hs.symm
  have hset : {b : Option ℂ | ¬ conductorBound a b 0} =
      {none, some (-2 * a * s), some (-2 * a * (-s))} := by
    ext b
    cases b with
    | none => simp [infcrit]
    | some b =>
      simp only [Set.mem_setOf_eq, crit, Set.mem_insert_iff, Set.mem_singleton_iff,
        Option.some_ne_none, false_or, Option.some.injEq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [← hs] at hx
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h | h
        · left; rw [h]
        · right; rw [h]
      · rintro (rfl | rfl)
        · exact ⟨s, hs, rfl⟩
        · exact ⟨-s, by simpa using hs, rfl⟩
  rw [conductorTotal]
  apply Set.encard_eq_three.mpr
  refine ⟨none, some (-2 * a * s), some (-2 * a * (-s)), by simp, by simp, ?_, hset⟩
  intro h
  have he := Option.some.inj h
  have hu : (4 : ℂ) * a * s = 0 := by linear_combination -he
  exact (mul_ne_zero (mul_ne_zero (by norm_num) ha) hn) hu

end OMA.P_mo_141027

open OMA.P_mo_141027

theorem OMA.solution : type_of% @OMA.S_mo_141027.main := by
  refine ⟨?_, total_zero, total_ne, ?_⟩
  · intro a b x hx
    rw [derivative_rootMultiplicity_of_root hx, one_mul]
    omega
  · intro p hp
    have hp' : p ≠ 0 := by intro h; simp [h] at hp
    obtain ⟨a, h⟩ := (finite_setOfPred_isRoot (mul_ne_zero hp' (X_ne_zero : (X : ℂ[X]) ≠ 0))).exists_notMem
    have h' : p.eval a * a ≠ 0 := by
      simpa [IsRoot] using h
    refine ⟨a, fun hz => h' (by simp [hz]), ?_⟩
    rw [total_ne a (fun hz => h' (by simp [hz]))]
    decide
