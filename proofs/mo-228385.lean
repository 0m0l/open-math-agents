import OMAStatements.S_mo_228385

namespace OMA_mo_228385

open Finset OMA.S_mo_228385

/-- A nonempty word is uniquely specified by its first state and its remaining word. -/
private theorem sum_words_succ {m n : ℕ} (f : (Fin (n + 1) → Fin m) → ℝ) :
    (∑ w, f w) = ∑ x : Fin m, ∑ v : Fin n → Fin m, f (Fin.cons x v) := by
  calc
    (∑ w, f w) = ∑ xv : Fin m × (Fin n → Fin m), f (Fin.cons xv.1 xv.2) :=
      ((Fin.consEquiv fun _ => Fin m).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

private theorem weight_nonneg {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) (p : Fin m → ℝ)
    (hp : ∀ x, 0 ≤ p x) (w : Fin n → Fin m) : 0 ≤ weight P n p w := by
  induction n generalizing p with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [weight]
    exact mul_nonneg (hp _) (ih _ (hP _) _)

private theorem sum_weight {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hP : ∀ x, ∑ y, P x y = 1) (n : ℕ) (p : Fin m → ℝ)
    (hp : ∑ x, p x = 1) : (∑ w : Fin n → Fin m, weight P n p w) = 1 := by
  induction n generalizing p with
  | zero => rw [Fintype.sum_unique, weight]
  | succ n ih =>
    rw [sum_words_succ]
    simp only [weight, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum,
      ih _ (hP _), mul_one, hp]

/-- The recursion sums the weights of the admissible words meeting the visit threshold. -/
private theorem threshold_eq_sum {m : ℕ} (P : Fin m → Fin m → ℝ)
    (C : Fin m → Bool) (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ) :
    threshold P C n p B r =
      ∑ w : Fin n → Fin m, if (∀ s, B s (w s) = true) ∧ r ≤ visits C w
        then weight P n p w else 0 := by
  classical
  induction n generalizing p r with
  | zero =>
    simp [threshold, visits, weight]
  | succ n ih =>
    rw [threshold, sum_words_succ]
    apply Finset.sum_congr rfl
    intro x _
    rw [ih]
    simp only [Finset.mul_sum, weight, Fin.cons_zero, Fin.forall_fin_succ,
      Fin.cons_succ, visits, Fin.sum_univ_succ, Fin.tail_def, Nat.sub_le_iff_le_add, and_assoc]
    by_cases hx : B 0 x = true
    · simp only [hx, if_true, true_and, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro v _
      rw [Nat.add_comm (if C x then 1 else 0)]
    · simp [hx]

/-- A downward-closed set contains the entry at rank `j` exactly when it contains
at least `j + 1` entries of the word. -/
private theorem kth_mem_iff {m n : ℕ} (w : Fin n → Fin m) (j : Fin n)
    (A : Fin m → Prop) [DecidablePred A] (hA : ∀ ⦃x y⦄, x ≤ y → A y → A x) :
    j.val + 1 ≤ visits (fun x => decide (A x)) w ↔ A (kth w j) := by
  have hcount :
      visits (fun x => decide (A x)) w =
        #((univ : Finset (Fin n)).filter (fun s => A (w (Tuple.sort w s)))) := by
    rw [Finset.card_filter, visits]
    simpa only [decide_eq_true_eq] using
      (Equiv.sum_comp (Tuple.sort w) (fun s => if A (w s) then 1 else (0 : ℕ))).symm
  rw [hcount]
  exact Fin.lt_card_filter_univ_iff_apply_of_imp _
    (fun _ _ hle hy => hA (Tuple.monotone_sort w hle) hy)

/-- Subtracting the strict threshold from the inclusive one isolates equality at the rank. -/
private theorem rankMass_eq_pathProb {m n : ℕ} (p : Fin m → ℝ)
    (P : Fin m → Fin m → ℝ) (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) :
    rankMass p P B j i =
      pathProb p P (fun w => (∀ s, B s (w s) = true) ∧ kth w j = i) := by
  classical
  rw [rankMass, threshold_eq_sum, threshold_eq_sum, ← Finset.sum_sub_distrib, pathProb]
  apply Finset.sum_congr rfl
  intro w _
  simp only [kth_mem_iff w j (· ≤ i) (fun _ _ hxy hy => le_trans hxy hy),
    kth_mem_iff w j (· < i) (fun _ _ hxy hy => lt_of_le_of_lt hxy hy)]
  by_cases hB : ∀ s, B s (w s) = true
  · rcases lt_trichotomy (kth w j) i with h | h | h
    · simp [hB, h, h.le, h.ne]
    · simp [hB, h]
    · simp [hB, h.not_ge, h.not_gt, h.ne']
  · simp [hB]

private theorem atState_iff {m n : ℕ} (w : Fin n → Fin m) (t : Fin n) (i : Fin m) :
    (∀ s, atState t i s (w s) = true) ↔ w t = i := by
  simp only [atState, decide_eq_true_eq]
  refine ⟨fun h => (h t).resolve_left (not_not_intro rfl), fun h s => ?_⟩
  by_cases hs : s = t
  · exact Or.inr (hs.symm ▸ h)
  · exact Or.inl hs

end OMA_mo_228385

open Finset OMA.S_mo_228385 OMA_mo_228385

theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
  classical
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨weight_nonneg P hP n p hp, sum_weight P hP1 n p hp1, ?_, ?_⟩
  · intro i
    simp [rankMass_eq_pathProb, pathProb]
  · simp only [rankMass_eq_pathProb, pathProb, atState_iff]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : w t = kth w j
    · simp only [← h, and_self, if_true, Finset.sum_ite_eq, Finset.mem_univ]
    · have hnot (i : Fin m) : ¬ (w t = i ∧ kth w j = i) :=
        fun hi => h (hi.1.trans hi.2.symm)
      simp [h, hnot]
