import OMAReductions.R_oeis_a277997_R1

-- Credit: @Cameron-Lyons
/-!
A277997, the least nonprime rule in the OEIS entry.
After x, take a sufficiently large prime p congruent to 1 modulo x+1.
Then x+p is a fresh composite and the new difference p is fresh too.
This gives a witness for the minimum at every step.
-/
open OMA.S_oeis_a277997

private noncomputable def cur (n : ℕ) := (terms n).headD 0
private noncomputable def gap (n : ℕ) := absDiff (cur (n+1)) (cur n)

private theorem choose_next (n : ℕ) (h : 0 < cur n) :
    0 < cur (n+1) ∧ ¬ (cur (n+1)).Prime ∧ cur (n+1) ∉ terms n ∧
    (gap n).Prime ∧ gap n ∉ diffs (terms n) := by
  let S := {c : ℕ | 0 < c ∧ ¬ c.Prime ∧ c ∉ terms n ∧
      (absDiff c (cur n)).Prime ∧ absDiff c (cur n) ∉ diffs (terms n)}
  refine Nat.sInf_mem (s := S) ?_
  obtain ⟨p, hp, big, hm⟩ := Nat.exists_prime_gt_modEq_one
    ((terms n).sum + (diffs (terms n)).sum) (Nat.succ_ne_zero (cur n))
  have h2 := hp.two_le
  have hd : cur n + 1 ∣ cur n + p := by
    have hmod := hm.add_left (cur n)
    exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod (Nat.mod_self (cur n + 1)))
  have he : absDiff (cur n + p) (cur n) = p := by simp [absDiff]
  refine ⟨cur n + p, by omega, Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega), ?_, ?_, ?_⟩
  · intro hx
    have := List.le_sum_of_mem hx
    omega
  · rwa [he]
  · rw [he]
    intro hx
    have := List.le_sum_of_mem hx
    omega

private theorem positive : ∀ n, 0 < cur n
  | 0 => by decide
  | n+1 => (choose_next n (positive n)).1

private theorem value (n : ℕ) : a (n+1) = cur n := by
  have hl : ∀ j, (terms j).length = j+1 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp [terms, ih]
  unfold a
  rw [terms, List.reverse_cons, Nat.add_sub_cancel,
      List.getD_append _ _ _ _ (by rw [List.length_reverse, hl]; omega)]
  cases n with
  | zero => rfl
  | succ n =>
    rw [terms, List.reverse_cons, List.getD_append_right _ _ _ _
      (by rw [List.length_reverse, hl]), List.length_reverse, hl, Nat.sub_self]
    rfl

private theorem mem_term {i n : ℕ} (h : i ≤ n) : cur i ∈ terms n := by
  induction h with
  | refl => cases i <;> exact List.mem_cons_self
  | @step k _ ih => exact List.mem_cons_of_mem _ ih

private theorem diffs_step (n : ℕ) :
    diffs (terms (n+1)) = gap n :: diffs (terms n) := by
  cases n <;> rfl

private theorem mem_gap {i n : ℕ} (h : i < n) : gap i ∈ diffs (terms n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [diffs_step, List.mem_cons]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
    · exact .inr (ih h)
    · exact .inl rfl

private theorem nt {i j : ℕ} (h : i < j) (e : cur i = cur j) : False := by
  cases j with
  | zero => omega
  | succ j =>
    exact (choose_next j (positive j)).2.2.1 (e ▸ mem_term (Nat.le_of_lt_succ h))

private theorem ng {i j : ℕ} (h : i < j) (e : gap i = gap j) : False :=
  (choose_next j (positive j)).2.2.2.2 (e ▸ mem_gap h)

private theorem sep (i j : ℕ) (e : cur i = gap j) : False := by
  have hp : (cur i).Prime := e.symm ▸ (choose_next j (positive j)).2.2.2.1
  cases i with
  | zero => exact (by decide : ¬ (cur 0).Prime) hp
  | succ i => exact (choose_next i (positive i)).2.1 hp

theorem OMA.solution : OMA.R_oeis_a277997_R1.H2 := by
  rintro (i|i) _ (j|j) _ e <;> simp only [termsAndDiffs, value] at e
  · exact congrArg Sum.inl (le_antisymm (le_of_not_gt fun h => nt h e.symm)
      (le_of_not_gt fun h => nt h e))
  · exact (sep i j e).elim
  · exact (sep j i e.symm).elim
  · exact congrArg Sum.inr (le_antisymm (le_of_not_gt fun h => ng h e.symm)
      (le_of_not_gt fun h => ng h e))

