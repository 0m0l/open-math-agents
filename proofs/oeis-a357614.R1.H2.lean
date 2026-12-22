import OMAReductions.R_oeis_a357614_R1

/-!
# Distinctness of A357614

The greedy step `next l j` is the least positive integer outside `l` that is
different from `j` and shares a nontrivial factor with `j`. Such an integer
always exists: take a sufficiently large multiple of `j`. Hence `next l j`
belongs to the admissible set and in particular does not occur in `l`.
-/

open OMA.S_oeis_a357614

private lemma next_not_mem (l : List ℕ) {j : ℕ} (hj : 2 ≤ j) : next l j ∉ l := by
  let m := l.sum + 2
  have hne : ({k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j} : Set ℕ).Nonempty := by
    refine ⟨j * m, ?_, ?_, ?_, ?_⟩
    · have hm : 0 < m := by dsimp [m]; omega
      exact Nat.mul_pos (by omega) hm
    · intro hmem
      have hle : j * m ≤ l.sum := List.le_sum_of_mem hmem
      have h2m : l.sum < 2 * m := by dsimp [m]; omega
      have hjm : 2 * m ≤ j * m := Nat.mul_le_mul_right m hj
      omega
    · have hlt : j < j * m := by
        have h1m : 1 < m := by dsimp [m]; omega
        simpa using Nat.mul_lt_mul_of_pos_left h1m (by omega : 0 < j)
      intro hkj
      omega
    · have hdvd : j ∣ Nat.gcd (j * m) j :=
        Nat.dvd_gcd ⟨m, rfl⟩ dvd_rfl
      have hgdvd : Nat.gcd (j * m) j ∣ j := Nat.gcd_dvd_right _ _
      have hg : Nat.gcd (j * m) j = j := Nat.dvd_antisymm hgdvd hdvd
      rw [hg]
      omega
  have hmem : next l j ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ k ≠ j ∧ 1 < Nat.gcd k j} :=
    Nat.sInf_mem hne
  exact hmem.2.1

private lemma next_terms_not_mem (l : List ℕ) (k : ℕ) :
    next l (l.headD 0 + Nat.nth Nat.Prime k) ∉ l := by
  apply next_not_mem
  have h2 : 2 ≤ Nat.nth Nat.Prime k := by
    have := Nat.add_two_le_nth_prime k
    omega
  omega

private lemma a_succ_eq_headD (k : ℕ) : a (k + 1) = (terms k).headD 0 := by
  simp [a]

private lemma headD_mem_terms (k : ℕ) : (terms k).headD 0 ∈ terms k := by
  cases k with
  | zero => simp [terms]
  | succ k => simp [terms]

private lemma a_succ_mem_terms {i j : ℕ} (hij : i ≤ j) : a (i + 1) ∈ terms j := by
  rw [a_succ_eq_headD]
  induction j, hij using Nat.le_induction with
  | base => exact headD_mem_terms i
  | succ j _ ih =>
      change (terms i).headD 0 ∈
        next (terms j) ((terms j).headD 0 + Nat.nth Nat.Prime j) :: terms j
      exact List.mem_cons_of_mem _ ih

private lemma a_succ_ne_of_lt {i j : ℕ} (hij : i < j) : a (i + 1) ≠ a (j + 1) := by
  cases j with
  | zero => omega
  | succ j =>
      have hmem : a (i + 1) ∈ terms j := a_succ_mem_terms (by omega)
      have hnot : a (j + 2) ∉ terms j := by
        rw [a_succ_eq_headD]
        change next (terms j) ((terms j).headD 0 + Nat.nth Nat.Prime j) ∉ terms j
        exact next_terms_not_mem (terms j) j
      intro heq
      exact hnot (heq ▸ hmem)

theorem OMA.solution : OMA.R_oeis_a357614_R1.H2 := by
  change Set.InjOn a {n : ℕ | 1 ≤ n}
  intro n hn m hm h
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · exfalso
    have hnm : n - 1 < m - 1 := by omega
    have hne := a_succ_ne_of_lt hnm
    have hn' : n - 1 + 1 = n := by omega
    have hm' : m - 1 + 1 = m := by omega
    apply hne
    simpa [hn', hm'] using h
  · rfl
  · exfalso
    have hmn : m - 1 < n - 1 := by omega
    have hne := a_succ_ne_of_lt hmn
    have hn' : n - 1 + 1 = n := by omega
    have hm' : m - 1 + 1 = m := by omega
    apply hne
    simpa [hm', hn'] using h.symm
