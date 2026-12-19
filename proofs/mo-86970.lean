import OMAStatements.S_mo_86970
import Mathlib

/-!
The statement is false. Take n = 2 and g x = x 0: positive on the orthant, 1-homogeneous, linear
(so concave) and smooth. The Dirac masses at (1,1) and (1,2) have the same moments, since g only
reads the first coordinate, which is 1 for both points, but they are different measures.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  intro h
  have ha : (![1, 1] : Fin 2 → ℝ) ∈ OMA.S_mo_86970.positiveOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  have hb : (![1, 2] : Fin 2 → ℝ) ∈ OMA.S_mo_86970.positiveOrthant 2 := by
    intro i
    fin_cases i <;> norm_num
  let a : OMA.S_mo_86970.positiveOrthant 2 := ⟨_, ha⟩
  let b : OMA.S_mo_86970.positiveOrthant 2 := ⟨_, hb⟩
  have hconv : Convex ℝ (OMA.S_mo_86970.positiveOrthant 2) := by
    intro x hx y hy s t hs ht hst i
    have hxi := hx i
    have hyi := hy i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.eq_or_lt with h0 | h0
    · subst h0
      have : t = 1 := by linarith
      subst this
      linarith
    · nlinarith [mul_pos h0 hxi, mul_nonneg ht hyi.le]
  have hne : Measure.dirac a ≠ Measure.dirac b := by
    rw [dirac_ne_dirac_iff_exists_measurableSet]
    refine ⟨{a}, measurableSet_singleton a, rfl, ?_⟩
    intro hab
    have := congrArg (fun z : OMA.S_mo_86970.positiveOrthant 2 => z.val 1) hab
    norm_num [a, b] at this
  apply hne
  refine h 2 (by norm_num) (fun x => x 0) (fun x hx => hx 0) (fun t _ x _ => rfl)
    ⟨hconv, fun x _ y _ s t _ _ _ => le_of_eq rfl⟩ (contDiff_apply ℝ ℝ 0).contDiffOn
    (Measure.dirac a) (Measure.dirac b) ?_
  intro k p
  simp only [OMA.S_mo_86970.moment, integral_dirac]
  norm_num [a, b]
