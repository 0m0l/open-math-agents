import OMAReductions.R_oeis_a339929_R1

/-!
The referenced indices escape exactly when the depths tend to infinity.
An unbounded rise from bounded predecessors is treated separately from
rises with both depths large. The two controls give an eventual factor
of two whenever the next depth is large. A tree edge then pays for the
increase in the cubic potential, giving a(n)^3 <= 12*n + L^3 for a
fixed L. The proof explicitly handles natural-subtraction saturation.

The list consistency and recurrence lemmas are adapted from the parent
reduction by @RoaringRagnar.
-/


namespace OMA.R_oeis_a339929_R1_H1_R1

open OMA.S_oeis_a339929

private lemma table_len (n : ℕ) : (table n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,extend,ih]

private lemma entry (s t i : ℕ) (hst : s ≤ t) (hi : i < s+2) :
    (table t).getD i 0 = (table s).getD i 0 := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    change ((table t) ++ [_]).getD i 0 = _
    rw [List.getD_append _ _ _ _ (by rw [table_len]; omega), ih]

private lemma last_at (j : ℕ) : (table j).getLastD 0 = a (j+2) := by
  unfold a
  rw [entry j (j+2) (j+2-1) (by omega) (by omega)]
  have hlen := table_len j
  cases h : table j with
  | nil => simp [h] at hlen
  | cons x xs =>
    simp [h] at hlen
    rw [show j+2-1 = xs.length by omega]
    simp [List.getD_eq_getElem?_getD, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]


private lemma back (n : ℕ) (hn : 2 ≤ n) : a (n+1) = a (n - 1 - a n ^ 2 - 1 + 1)+1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  let i := 2+j-1-a (2+j)^2-1
  have hi : i < j+2 := by dsimp [i]; omega
  have hp : 2 + j - 1 - a (2 + j) ^ 2 - 1 + 1 = i+1 := rfl
  have ia : a (i+1) = (table j).getD i 0 := by
    unfold a
    simp only [Nat.add_sub_cancel]
    rcases le_total (i+1) j with h | h
    · exact (entry (i+1) j i h (by omega)).symm
    · exact entry j (i+1) i h hi
  rw [hp,ia]
  unfold a
  rw [entry (j+1) (2+j+1) (2+j+1-1) (by omega) (by omega)]
  change ((table j) ++ [_]).getD (2+j+1-1) 0 = _
  rw [List.getD_append_right _ _ _ _ (by rw [table_len]; omega),table_len]
  simp only [show 2+j+1-1-(j+2)=0 by omega, List.getD_cons_zero]
  rw [last_at, show j+2=2+j by omega]

private theorem a_zero : a 0 = 0 := by decide
private theorem a_one : a 1 = 0 := by decide
private theorem a_two : a 2 = 0 := by decide

theorem escape_iff_depth :
    OMA.R_oeis_a339929_R1.H1 ↔ ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ a n := by
  constructor
  · intro h B
    induction B with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ B ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, hN⟩ := h M
      refine ⟨max N 2 + 1, fun n hn => ?_⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      have hp := hN j (by omega)
      rw [back j (by omega)]
      have := hM _ hp
      omega
  · intro h B
    let C := (Finset.range B).sup a
    obtain ⟨N, hN⟩ := h (C + 2)
    refine ⟨max N 2, fun n hn => ?_⟩
    by_contra! hsmall
    have hc : a (n - 1 - a n ^ 2 - 1 + 1) ≤ C :=
      Finset.le_sup (f := a) (Finset.mem_range.mpr hsmall)
    have hlarge := hN (n + 1) (by omega)
    rw [back n (by omega)] at hlarge
    omega

theorem cubic_bound (L : ℕ) (hL : 2 ≤ L)
    (hstep : ∀ n : ℕ, L < a (n + 1) → a (n + 1) ≤ 2 * a n) :
    ∀ n : ℕ, a n ^ 3 ≤ 12 * n + L ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : a n ≤ L
    · exact (Nat.pow_le_pow_left h 3).trans (by omega)
    have hn : 3 ≤ n := by
      by_contra! hs
      interval_cases n <;> simp [a_zero, a_one, a_two] at h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    let p := j - 1 - a j ^ 2 - 1 + 1
    have hLate : L < a (j + 1) := lt_of_not_ge h
    have hp : a (j + 1) = a p + 1 := back j (by omega)
    have hpa : 2 < p := by
      by_contra! hn
      have hp0 : 1 ≤ p := by dsimp [p]; omega
      have hpz : a p = 0 := by
        rcases (show p = 1 ∨ p = 2 by omega) with he | he
        · rw [he, a_one]
        · rw [he, a_two]
      omega
    have hlen : p + a j ^ 2 + 2 = j + 1 := by dsimp [p] at hpa ⊢; omega
    have h2 := hstep j hLate
    have hsq := Nat.pow_le_pow_left h2 2
    rw [hp] at hsq
    have hdiff : (a p + 1) ^ 3 ≤ a p ^ 3 + 12 * a j ^ 2 := by
      calc
        _ ≤ a p ^ 3 + 3 * (a p + 1) ^ 2 := by nlinarith
        _ ≤ _ := by nlinarith only [hsq]
    have hprev := ih p (by omega)
    rw [hp]
    omega

theorem escape_of_cubic_bound {C : ℕ} (h : ∀ n : ℕ, a n ^ 3 ≤ 12 * n + C) :
    OMA.R_oeis_a339929_R1.H1 := by
  intro B
  let L := 13 + 12 * (B + 1) + C
  refine ⟨B + L ^ 2 + 3, fun n hn => ?_⟩
  let x := a n
  have hc : x ^ 3 ≤ 12 * n + C := h n
  change B ≤ n - 1 - x ^ 2 - 1 + 1
  by_contra! hsmall
  have hbound : n ≤ B + x ^ 2 + 1 := by omega
  have hL : L ≤ x := by
    by_contra! hnL
    have hsq := Nat.pow_le_pow_left hnL.le 2
    omega
  have hpoly : 12 * x ^ 2 + 12 * (B + 1) + C + 1 ≤ x ^ 3 := by
    have hbound : 12 + (12 * (B + 1) + C + 1) ≤ x := by dsimp [L] at hL; omega
    have hprod := Nat.mul_le_mul_right (x^2) hbound
    have hx : 1 ≤ x^2 := by
      have hx0 : 1 ≤ x := by dsimp [L] at hL; omega
      simpa using Nat.pow_le_pow_left hx0 2
    have hmain := Nat.mul_le_mul_left (12 * (B + 1) + C + 1) hx
    nlinarith only [hprod, hmain]
  omega

/-- Depths following any fixed bounded set of depths are uniformly bounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, a n ≤ B → a (n + 1) ≤ C

/-- Only one-sided factor-two control is needed when both consecutive depths are large. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B ≤ a n → B ≤ a (n + 1) → a (n + 1) ≤ 2 * a n

theorem bounded_predecessor_necessary (h : OMA.R_oeis_a339929_R1.H1) : H1 := by
  intro B
  obtain ⟨N, hN⟩ := escape_iff_depth.mp h (B + 1)
  refine ⟨(Finset.range N).sup (fun n => a (n + 1)), fun n hn => ?_⟩
  have hnN : n < N := by
    by_contra! hlarge
    have := hN n hlarge
    omega
  exact Finset.le_sup (f := fun m => a (m + 1)) (Finset.mem_range.mpr hnN)

theorem two_sided_implies_one_sided (h : OMA.R_oeis_a339929_R1.H2) : H2 := by
  obtain ⟨B, hB⟩ := h 1 one_pos
  refine ⟨max B 1, fun n hn hn' => ?_⟩
  have ha : 0 < (a n : ℝ) := by
    exact_mod_cast (show 0 < a n from (Nat.zero_lt_one.trans_le ((le_max_right B 1).trans hn)))
  have hb := (abs_le.mp (hB n ((le_max_left B 1).trans hn) ((le_max_left B 1).trans hn'))).2
  have hc : (a (n + 1) : ℝ) / a n ≤ 2 := by linarith
  exact_mod_cast (div_le_iff₀ ha).mp hc

theorem main : H1 → H2 → OMA.R_oeis_a339929_R1.H1 := by
  intro hbounded ⟨B, hratio⟩
  obtain ⟨C, hC⟩ := hbounded B
  let L := max B C + 2
  apply escape_of_cubic_bound (C := L ^ 3)
  apply cubic_bound L (by dsimp [L]; omega)
  intro n hn
  have hB : B ≤ L := (le_max_left B C).trans (by dsimp [L]; omega)
  have hCl : C ≤ L := (le_max_right B C).trans (by dsimp [L]; omega)
  have hprev : B ≤ a n := by
    by_contra! hsmall
    have := hC n hsmall.le
    omega
  exact hratio n hprev (hB.trans hn.le)


end OMA.R_oeis_a339929_R1_H1_R1
