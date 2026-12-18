import OMAStatements.S_oeis_a352511

-- Same route as before (factorial form of catalan, downward scan of the Catalan bases), with a compressed recursion lemma.

open OMA.S_oeis_a352511 Nat

def base (k : ℕ) : ℕ := (2 * k)! / (k ! * k !) / (k + 1)

lemma base_eq (k : ℕ) : base k = catalan k := by
  simp [base, catalan_eq_centralBinom_div, centralBinom_eq_two_mul_choose, choose_eq_factorial_div_factorial, two_mul]

lemma cat_mono : Monotone catalan := monotone_nat_of_le_succ fun k => by
  simpa [catalan_succ] using Finset.single_le_sum (f := fun i : Fin (k + 1) => catalan i * catalan (k - i)) (by simp) (Finset.mem_univ 0)

def digitSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if k + 1 ≤ n ∧ base (k + 1) ≤ n then n / base (k + 1) + digitSum k (n % base (k + 1)) else digitSum k n

lemma aux_eq : ∀ k n f, n ≤ f → n < catalan (k + 1) ∨ n < k + 1 → csAux f n = digitSum k n
  | 0, 0, f, _, _ => by cases f <;> rfl
  | 0, _ + 1, _, _, b => by simp at b
  | k + 1, n, f, fu, b => by
    rw [digitSum, base_eq]
    split_ifs with h
    · have := mod_lt n (lt_of_lt_of_le (by simp) (cat_mono (Nat.zero_le (k + 1))))
      rcases f with _ | f
      · omega
      simp [csAux, show n ≠ 0 by omega, show findGreatest (fun j => catalan j ≤ n) n = k + 1 from findGreatest_eq_iff.2 ⟨h.1, fun _ => h.2, fun j hj _ => by have := cat_mono (show k + 1 + 1 ≤ j from hj); omega⟩, aux_eq k _ f (by omega) (Or.inl this)]
    · exact aux_eq k n f fu (by omega)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a352511.main) := fun h => h ⟨1336052130974624, fun i hi => ⟨by omega, by
  interval_cases i <;> rw [catSum, aux_eq 29 _ _ le_rfl (Or.inl (by rw [← base_eq]; decide))] <;> decide⟩⟩
