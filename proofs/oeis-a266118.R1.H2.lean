import OMAReductions.R_oeis_a266118_R1

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A266118Proof
open OMA.S_oeis_a266118

private theorem digits_asc (n b f : ℕ) (hb : 2 ≤ b) (hf : n < f) :
    fdigAux f b (b.ascFactorial n) = List.replicate n 0 ++ [1] := by
  induction n generalizing b f with
  | zero =>
    cases f with
    | zero => omega
    | succ f => simp [Nat.ascFactorial_zero, fdigAux, Nat.mod_eq_of_lt (show 1 < b by omega),
                       Nat.div_eq_of_lt (show 1 < b by omega), fdigAux] <;> cases f <;> simp [fdigAux]
  | succ n ih =>
    cases f with
    | zero => omega
    | succ f =>
      have he : b.ascFactorial (n+1) = b * (b+1).ascFactorial n := by
        rw [Nat.ascFactorial_succ]
        exact (Nat.succ_ascFactorial b n).symm
      rw [he]
      have hp : 0 < b := by omega
      simp only [fdigAux, Nat.mul_mod_right, Nat.zero_mul, Nat.mul_div_cancel_left _ hp]
      rw [if_neg (Nat.mul_ne_zero (by omega : b ≠ 0) (by
        exact Nat.ne_of_gt (Nat.ascFactorial_pos b n)))]
      rw [ih (b+1) f (by omega) (by omega)]
      simp [List.replicate_succ]

private theorem good_fact (r : ℕ) (hr : 1 ≤ r) : Good r.factorial := by
  have he : r.factorial = (2 : ℕ).ascFactorial (r-1) := by
    have h := Nat.factorial_mul_ascFactorial 1 (r-1)
    simpa [show 1 + (r-1) = r by omega] using h.symm
  have hf : r-1 < r.factorial := by
    have := Nat.self_le_factorial r
    omega
  intro d hd
  rw [fdig, he, digits_asc (r-1) 2 _ (by decide) (by simpa [← he] using hf)]
  by_cases h : d = 1
  · subst d
    simp [List.count_replicate]
  · simp [List.count_replicate, List.count_cons, hd, Ne.symm hd, h, Ne.symm h]

private theorem next_spec (l : List ℕ) (hl : 0 < l.headD 0) :
    0 < next l ∧ next l ∉ l := by
  classical
  let m := l.headD 0
  let r := m * (l.sum + 1)
  have hm : 0 < m := hl
  have hr : 0 < r := Nat.mul_pos hm (by omega)
  have hmr : m ≤ r := by
    dsimp [r]
    exact Nat.le_mul_of_pos_right m (by omega)
  have hd : m ∣ r.factorial := Nat.dvd_factorial hm hmr
  let k := r.factorial / m
  have hk : m * k = r.factorial := Nat.mul_div_cancel' hd
  have hks : l.sum < k := by
    have hh : m * (l.sum + 1) ≤ r.factorial := Nat.self_le_factorial r
    rw [← hk] at hh
    have := Nat.le_of_mul_le_mul_left hh hm
    omega
  have hkl : k ∉ l := by
    intro h
    have := List.le_sum_of_mem h
    omega
  have hn : {x : ℕ | 0 < x ∧ x ∉ l ∧ Good (l.headD 0 * x)}.Nonempty :=
    ⟨k, by omega, hkl, by change Good (m * k); rw [hk]; exact good_fact r hr⟩
  exact ⟨(Nat.sInf_mem hn).1, (Nat.sInf_mem hn).2.1⟩

private theorem head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by
  cases n with
  | zero => simp [terms]
  | succ n => simp [terms]

private theorem positive (n : ℕ) : ∀ x ∈ terms n, 0 < x := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    have h := (next_spec (terms n) (ih _ (head_mem n))).1
    simp only [terms, List.mem_cons, forall_eq_or_imp]
    exact ⟨h, ih⟩

private theorem fresh (n : ℕ) : next (terms n) ∉ terms n :=
  (next_spec _ (positive n _ (head_mem n))).2

private theorem mem_mono {i j : ℕ} (h : i ≤ j) {x : ℕ} :
    x ∈ terms i → x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact id
  | succ j h ih =>
    intro hx
    exact List.mem_cons_of_mem _ (ih hx)

private theorem head_ne {i j : ℕ} (h : i < j) :
    (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    have hm := mem_mono (show i ≤ j by omega) (head_mem i)
    rw [he] at hm
    exact fresh j hm

end A266118Proof

open OMA.S_oeis_a266118

theorem OMA.solution : OMA.R_oeis_a266118_R1.H2 := by
  intro x hx y hy hxy
  change 1 ≤ x at hx
  change 1 ≤ y at hy
  obtain ⟨i, rfl⟩ : ∃ i, x = i+1 := ⟨x-1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, y = j+1 := ⟨y-1, by omega⟩
  have he : (terms i).headD 0 = (terms j).headD 0 := by
    simpa [a] using hxy
  have hij : i = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact A266118Proof.head_ne h he
    · exact A266118Proof.head_ne h he.symm
  omega

