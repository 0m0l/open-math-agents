import OMAReductions.R_oeis_a266118_R1

-- Credit: @Cameron-Lyons
/-!
A266117, as used in A266118. After x take a large factorial divisible
by x. The quotient is fresh, and the product has at most one nonzero
digit, even if the digit computation is stopped early.
-/
open OMA.S_oeis_a266118

private theorem digits (m d : ℕ) (hd : d ≠ 0) :
    ∀ f b n : ℕ, 0 < b → n * b.factorial = m.factorial →
      (fdigAux f (b+1) n).count d ≤ 1
  | 0, _, _, _, _ => by simp [fdigAux]
  | f+1, b, n, hb, e => by
    have hn : n ≠ 0 := by
      intro h
      rw [h, zero_mul] at e
      exact (Nat.factorial_pos _).ne e
    rw [fdigAux, if_neg hn]
    by_cases h : b < m
    · obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial h
      have en : n = (b+1)*k := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos b)
        rw [e, hk, Nat.factorial_succ]
        ring
      rw [en, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega)]
      have ih := digits m d hd f (b+1) k (by omega) (by rw [hk, mul_comm])
      simpa [List.count_cons, Ne.symm hd] using ih
    · have one : n ≤ 1 := by
        apply le_of_mul_le_mul_right _ (Nat.factorial_pos b)
        rw [e, one_mul]
        exact Nat.factorial_le (by omega)
      have en : n = 1 := by omega
      have hz : fdigAux f (b+1+1) 0 = [] := by cases f <;> simp [fdigAux]
      rw [en, Nat.div_eq_of_lt (by omega), hz]
      simp [List.count_cons]
      split <;> decide

private theorem good (m : ℕ) : Good m.factorial := by
  intro d hd
  exact digits m d hd _ 1 _ (by decide) (by simp)

private noncomputable def cur (i : ℕ) := (terms i).headD 0

private theorem new_term (i : ℕ) (h : 0 < cur i) :
    0 < cur (i+1) ∧ cur (i+1) ∉ terms i := by
  let m := cur i * ((terms i).sum + 1)
  have hle : cur i ≤ m := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial h hle
  have big : (terms i).sum < k := by
    have hm := Nat.self_le_factorial m
    rw [hk] at hm
    exact Nat.le_of_mul_le_mul_left hm h
  have H : {k : ℕ | 0 < k ∧ k ∉ terms i ∧ Good (cur i * k)}.Nonempty :=
    ⟨k, by omega, fun hx => big.not_ge (List.le_sum_of_mem hx), hk ▸ good m⟩
  exact ⟨(Nat.sInf_mem H).1, (Nat.sInf_mem H).2.1⟩

private theorem positive : ∀ i, 0 < cur i
  | 0 => by decide
  | i+1 => (new_term i (positive i)).1

private theorem occurred {i j : ℕ} (h : i ≤ j) : cur i ∈ terms j := by
  induction h with
  | refl => cases i <;> exact List.mem_cons_self
  | @step n _ ih => exact List.mem_cons_of_mem _ ih

private theorem distinct {i j : ℕ} (h : i < j) (e : cur i = cur j) : False := by
  cases j with
  | zero => omega
  | succ j =>
    exact (new_term j (positive j)).2 (e ▸ occurred (Nat.le_of_lt_succ h))

theorem OMA.solution : OMA.R_oeis_a266118_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  change cur (i-1) = cur (j-1) at he
  have h := le_antisymm (le_of_not_gt fun h => distinct h he.symm)
    (le_of_not_gt fun h => distinct h he)
  omega

