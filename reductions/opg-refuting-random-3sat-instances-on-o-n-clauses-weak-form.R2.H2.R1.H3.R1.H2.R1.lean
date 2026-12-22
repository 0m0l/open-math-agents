import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1

-- Reduction opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H2.R1.H3.R1.H2.R1 of step H2
-- (planted repair: in at least 1 % of the formulas in which the all-true assignment has the clause
-- profile (9, 126, 81, 24) n / 40, two parallel rounds of the repair rule leave at most 997n/6000
-- clauses unsatisfied).
-- Credit: @MK-Henry
-- Method: the hypotheses bound, for each clause type t (number of true literals under all-true),
-- the fraction of type-t clauses that are unsatisfied after the two rounds. On paper: the
-- radius-4 neighbourhood of a clause converges to a Poisson tree (each variable has Poisson
-- many further occurrences of each sign class, with means 27/40, 63/20, 63/10, 81/40, 81/20, 9/5),
-- on which the limits are 0.573830, 0.0102453, 0.000958360, 0.0000518075 for t = 0, 1, 2, 3
-- (exact tree recursion; a simulation of the exact rule at n = 2 10^6 agrees).
-- main: summing over the clauses and the types, the expected number of unsatisfied clauses is
-- at most 6579315 n / (4 10^7) < 0.99 * 997n/6000, and Markov's inequality gives the claim.

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1

open Finset

/-- Clauses with no true literal under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `577200/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 0 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 577200 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 0))

/-- Clauses with one true literal under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `10350/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 1 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 10350 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 1))

/-- Clauses with two true literals under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `975/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 2 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 975 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 2))

/-- Clauses with three true literals under the all-true assignment, in the planted profile model
(formulas in which all-true has the clause profile `(9, 126, 81, 24) * n / 40`): eventually at most
a fraction `60/10^6` of them is unsatisfied after two parallel rounds of the repair rule. -/
def H4 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ j : Fin (6*n),
    1000000 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 3 ∧
      (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v)))
    ≤ 60 * #(univ.filter (fun I : Fin (6*n) → Fin 3 → Fin n × Bool =>
      (∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n) ∧
      #(univ.filter (fun k : Fin 3 => true = (I j k).2)) = 3))
/-! ## Markov's inequality over the clause types, as a counting statement -/

theorem markov_types {α : Type*} [Fintype α] (n : ℕ) (hn : 0 < n)
    (P : α → Prop) [DecidablePred P]
    (T : α → Fin (6*n) → ℕ) (O : α → Fin (6*n) → Prop) [∀ I j, Decidable (O I j)]
    (hT : ∀ I j, T I j ≤ 3)
    (hprof : ∀ I, P I → ∀ t : Fin 4,
      40 * #(univ.filter (fun i : Fin (6*n) => T I i = (t:ℕ))) = (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)
    (h0 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 0 ∧ O I j)) ≤
      577200 * #(univ.filter (fun I => P I ∧ T I j = 0)))
    (h1 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 1 ∧ O I j)) ≤
      10350 * #(univ.filter (fun I => P I ∧ T I j = 1)))
    (h2 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 2 ∧ O I j)) ≤
      975 * #(univ.filter (fun I => P I ∧ T I j = 2)))
    (h3 : ∀ j, 1000000 * #(univ.filter (fun I => P I ∧ T I j = 3 ∧ O I j)) ≤
      60 * #(univ.filter (fun I => P I ∧ T I j = 3))) :
    100 * #(univ.filter (fun I => P I ∧ 997 * n < 6000 * #(univ.filter (fun j => O I j)))) ≤
      99 * #(univ.filter P) := by
  set PP := univ.filter P with hPP
  -- the number of clauses of type t, summed over the profile formulas
  have hsumT : ∀ t : Fin 4, ∀ c : ℕ, c = (t : ℕ) →
      40 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ T I j = c)) =
        (![9, 126, 81, 24] : Fin 4 → ℕ) t * n * #PP := by
    intro t c hc
    have e : ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ T I j = c)) =
        ∑ I ∈ PP, #(univ.filter (fun i : Fin (6*n) => T I i = c)) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm, hPP, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro I _
      split_ifs with hI
      · apply Finset.sum_congr rfl
        intro j _
        by_cases h : T I j = c <;> simp [hI, h]
      · apply Finset.sum_eq_zero
        intro j _
        simp [hI]
    rw [e, Finset.mul_sum, Finset.card_eq_sum_ones PP, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    have hPI : P I := (Finset.mem_filter.mp hI).2
    rw [hc, hprof I hPI t]
    ring
  -- split the open clauses by type
  have hsplit : ∀ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) =
      #(univ.filter (fun I => P I ∧ T I j = 0 ∧ O I j)) +
      #(univ.filter (fun I => P I ∧ T I j = 1 ∧ O I j)) +
      #(univ.filter (fun I => P I ∧ T I j = 2 ∧ O I j)) +
      #(univ.filter (fun I => P I ∧ T I j = 3 ∧ O I j)) := by
    intro j
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    have := hT I j
    by_cases hP : P I <;> by_cases hO : O I j <;> simp only [hP, hO, true_and, and_true,
      false_and, and_false, if_false, if_true] <;>
      rcases (show T I j = 0 ∨ T I j = 1 ∨ T I j = 2 ∨ T I j = 3 by omega) with h | h | h | h <;>
      simp [h]
  have hopen : 40 * 1000000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) ≤
      6579315 * n * #PP := by
    have a0 := hsumT 0 0 rfl
    have a1 := hsumT 1 1 rfl
    have a2 := hsumT 2 2 rfl
    have a3 := hsumT 3 3 rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at a0 a1
    have e2 : (![9, 126, 81, 24] : Fin 4 → ℕ) 2 = 81 := rfl
    have e3 : (![9, 126, 81, 24] : Fin 4 → ℕ) 3 = 24 := rfl
    rw [e2] at a2
    rw [e3] at a3
    have hle : ∀ j : Fin (6*n), 1000000 * #(univ.filter (fun I => P I ∧ O I j)) ≤
        577200 * #(univ.filter (fun I => P I ∧ T I j = 0)) +
        10350 * #(univ.filter (fun I => P I ∧ T I j = 1)) +
        975 * #(univ.filter (fun I => P I ∧ T I j = 2)) +
        60 * #(univ.filter (fun I => P I ∧ T I j = 3)) := by
      intro j
      rw [hsplit j]
      have := h0 j; have := h1 j; have := h2 j; have := h3 j
      omega
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin (6*n)))) => hle j)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    nlinarith [hs, a0, a1, a2, a3]
  -- Markov
  set B := univ.filter (fun I => P I ∧ 997 * n < 6000 * #(univ.filter (fun j => O I j))) with hB
  have hBP : B ⊆ PP := by
    intro I hI
    simp only [hB, hPP, mem_filter, mem_univ, true_and] at hI ⊢
    exact hI.1
  have hsum : ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) =
      ∑ I ∈ PP, #(univ.filter (fun j => O I j)) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, hPP, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I _
    split_ifs with hI
    · apply Finset.sum_congr rfl
      intro j _
      by_cases h : O I j <;> simp [hI, h]
    · apply Finset.sum_eq_zero
      intro j _
      simp [hI]
  have hlow : #B * (997 * n + 1) ≤ ∑ I ∈ B, 6000 * #(univ.filter (fun j => O I j)) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro I hI
    simp only [hB, mem_filter, mem_univ, true_and] at hI
    omega
  have hup : ∑ I ∈ B, 6000 * #(univ.filter (fun j => O I j)) ≤
      6000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j)) := by
    rw [← Finset.mul_sum, hsum]
    apply Nat.mul_le_mul_left
    exact Finset.sum_le_sum_of_subset_of_nonneg hBP (fun _ _ _ => Nat.zero_le _)
  have key : #B * (997 * n + 1) * (40 * 1000000) ≤ 6000 * (6579315 * n * #PP) := by
    calc #B * (997 * n + 1) * (40 * 1000000)
        ≤ (6000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j))) * (40 * 1000000) :=
          Nat.mul_le_mul_right _ (le_trans hlow hup)
      _ = 6000 * (40 * 1000000 * ∑ j : Fin (6*n), #(univ.filter (fun I => P I ∧ O I j))) := by ring
      _ ≤ 6000 * (6579315 * n * #PP) := Nat.mul_le_mul_left _ hopen
  have key2 : n * (39880000000 * #B) ≤ n * (39475890000 * #PP) := by nlinarith [key]
  have key3 := Nat.le_of_mul_le_mul_left key2 hn
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1.H2
  filter_upwards [h1, h2, h3, h4, Filter.eventually_ge_atTop 1] with n e1 e2 e3 e4 hn
  have hm := markov_types (α := Fin (6*n) → Fin 3 → Fin n × Bool) n (by omega)
    (fun I => ∀ t : Fin 4,
        40 * #(univ.filter (fun i : Fin (6*n) =>
          #(univ.filter (fun k : Fin 3 => true = (I i k).2)) = (t:ℕ))) =
            (![9, 126, 81, 24] : Fin 4 → ℕ) t * n)
    (fun I j => #(univ.filter (fun k : Fin 3 => true = (I j k).2)))
    (fun I j => (fun r : (Fin n → Bool) → Fin n → Bool =>
        ∀ k : Fin 3, r (r (fun _ => true)) (I j k).1 ≠ (I j k).2)
      (fun b v => if
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧ b (I p.1 p.2).1 = (I p.1 p.2).2 ∧
            ∀ k : Fin 3, k ≠ p.2 → b (I p.1 k).1 ≠ (I p.1 k).2)) <
          #(univ.filter (fun p : Fin (6*n) × Fin 3 => (I p.1 p.2).1 = v ∧
            ∀ k : Fin 3, b (I p.1 k).1 ≠ (I p.1 k).2))
        then !b v else b v))
    (fun I j => (Finset.card_le_univ _).trans (by simp))
    (fun I hI => hI) e1 e2 e3 e4
  exact hm

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H2_R1_H3_R1_H2_R1
