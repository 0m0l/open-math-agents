import OMAStatements.S_mo_98876
import Mathlib

open scoped BigOperators
open OMA.S_mo_98876

noncomputable def mo98876hist {t : ℕ} (x : Fin t → ℕ) (r : ℕ) : ℚ :=
  ∑ i, if x i = r then (1:ℚ) else 0

lemma mo98876_card {t : ℕ} (x : Fin t → ℕ) :
    ((active x).card : ℚ) = (t : ℚ) - mo98876hist x 0 := by
  have h1 : ((active x).card : ℚ) = ∑ i, if 0 < x i then (1:ℚ) else 0 := by
    unfold active
    rw [Finset.sum_boole]
  have h2 : (∑ i, if 0 < x i then (1:ℚ) else 0) + mo98876hist x 0 = (t:ℚ) := by
    unfold mo98876hist
    rw [← Finset.sum_add_distrib]
    have h3 : ∀ i : Fin t,
        ((if 0 < x i then (1:ℚ) else 0) + (if x i = 0 then (1:ℚ) else 0)) = 1 := by
      intro i
      by_cases h : x i = 0
      · simp [h]
      · have : 0 < x i := Nat.pos_of_ne_zero h
        simp [h, this]
    rw [Finset.sum_congr rfl (fun i _ => h3 i)]
    simp
  linarith

lemma mo98876_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) :
    mo98876hist (Function.update x i (x i - 1)) = move (mo98876hist x) (x i) := by
  funext j
  unfold move mo98876hist
  have h : ∀ l : Fin t,
      (if Function.update x i (x i - 1) l = j then (1:ℚ) else 0) =
        (if x l = j then (1:ℚ) else 0) +
          (if l = i then ((if x i - 1 = j then (1:ℚ) else 0) - (if x i = j then (1:ℚ) else 0)) else 0) := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, if_pos rfl]
      ring
    · rw [Function.update_of_ne hl, if_neg hl, add_zero]
  rw [Finset.sum_congr rfl (fun l _ => h l), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i]
  rw [if_pos (Finset.mem_univ i)]
  ring

lemma mo98876_sum {t s : ℕ} (x : Fin t → ℕ) (hx : ∀ i, x i ≤ s) (F : ℕ → ℚ) :
    ∑ r ∈ Finset.Icc 1 s, mo98876hist x r * F r = ∑ i ∈ active x, F (x i) := by
  unfold mo98876hist active
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_eq]
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_Icc]
  have := hx i
  omega

lemma mo98876_main {t s : ℕ} (payoff : ℚ → ℚ) (k : ℕ) :
    ∀ x : Fin t → ℕ, (∀ i, x i ≤ s) →
      labeled payoff k x = bySize t s payoff k (mo98876hist x) := by
  induction k with
  | zero =>
    intro x _
    simp only [labeled, bySize]
    rw [mo98876_card]
  | succ k ih =>
    intro x hx
    simp only [labeled, bySize]
    rw [mo98876_sum x hx (fun r => bySize t s payoff k (move (mo98876hist x) r)),
      mo98876_card]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mo98876_update]
    apply ih
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self]
      have := hx l
      omega
    · rw [Function.update_of_ne hl]
      exact hx l

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  rw [mo98876_main (s := s) payoff k (fun _ : Fin t => s) (fun _ => le_rfl)]
  congr 1
  funext r
  unfold mo98876hist
  by_cases h : s = r
  · simp [h]
  · simp [h]
