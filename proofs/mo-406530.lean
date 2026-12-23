import OMAStatements.S_mo_406530
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_406530

private lemma rmAction_const_traceless {n : ℕ} (h : Fin n → Fin n → ℝ)
    (hsym : ∀ i j : Fin n, h j i = h i j) (htr : ∑ k : Fin n, h k k = 0)
    (i j : Fin n) : rmAction rmConst h i j = -h i j := by
  unfold rmAction rmConst
  have h1 : ∀ k l : Fin n,
      ((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0) -
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) * h k l =
      (if i = j then (if k = l then h k l else 0) else 0) -
        (if j = k then (if i = l then h k l else 0) else 0) := by
    intro k l
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib]
  have hfirst :
      (∑ k : Fin n, ∑ l : Fin n, if i = j then (if k = l then h k l else 0) else 0) = 0 := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ, htr]
    · simp [hij]
  have hsecond :
      (∑ k : Fin n, ∑ l : Fin n, if j = k then (if i = l then h k l else 0) else 0) = h i j := by
    have hinner : ∀ k : Fin n,
        (∑ l : Fin n, if j = k then (if i = l then h k l else 0) else 0) =
          if j = k then h k i else 0 := by
      intro k
      by_cases hjk : j = k
      · simp [hjk]
      · simp [hjk]
    simp_rw [hinner]
    simp [hsym]
  rw [hfirst, hsecond, zero_sub]

private lemma tensorInner_lichnerowicz {n : ℕ}
    (Rm : Fin n → Fin n → Fin n → Fin n → ℝ) (roughLap h : Fin n → Fin n → ℝ) :
    tensorInner (lichnerowiczOp Rm roughLap h) h =
      tensorInner roughLap h + 2 * tensorInner (rmAction Rm h) h -
        2 * ((n : ℝ) - 1) * tensorInner h h := by
  unfold tensorInner lichnerowiczOp
  have hterm : ∀ i j : Fin n,
      (roughLap i j + 2 * rmAction Rm h i j - 2 * ((n : ℝ) - 1) * h i j) * h i j =
        roughLap i j * h i j + 2 * (rmAction Rm h i j * h i j) -
          2 * ((n : ℝ) - 1) * (h i j * h i j) := by
    intro i j; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_406530.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n i j
    unfold rmConst
    have hterm : ∀ k : Fin n,
        (if i = j then (1 : ℝ) else 0) * (if k = k then 1 else 0) -
          (if i = k then 1 else 0) * (if j = k then 1 else 0) =
        (if i = j then (1 : ℝ) else 0) - (if k = i then (if i = j then 1 else 0) else 0) := by
      intro k
      by_cases hij : i = j
      · subst hij
        by_cases hki : k = i
        · subst hki; simp
        · have hik : i ≠ k := Ne.symm hki
          simp [hki, hik]
      · by_cases hki : k = i
        · subst hki; simp [hij, Ne.symm hij]
        · have hik : i ≠ k := Ne.symm hki
          simp [hij, hki, hik]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, Finset.sum_const_zero, ite_self, sub_zero]
  · exact fun n h hsym htr i j => rmAction_const_traceless h hsym htr i j
  · intro n roughLap h lam hsym htr hlap hpos heig
    have h1 : tensorInner (lichnerowiczOp rmConst roughLap h) h = lam * tensorInner h h := by
      unfold tensorInner
      simp_rw [heig, mul_assoc, ← Finset.mul_sum]
    have hrm : tensorInner (rmAction rmConst h) h = -tensorInner h h := by
      unfold tensorInner
      simp_rw [rmAction_const_traceless h hsym htr, neg_mul, Finset.sum_neg_distrib]
    rw [tensorInner_lichnerowicz, hrm] at h1
    nlinarith
  · intro n Rm roughLap h κ lam hlap hrm hpos heig
    have h1 : tensorInner (lichnerowiczOp Rm roughLap h) h = lam * tensorInner h h := by
      unfold tensorInner
      simp_rw [heig, mul_assoc, ← Finset.mul_sum]
    rw [tensorInner_lichnerowicz] at h1
    nlinarith
