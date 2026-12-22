import OMAReductions.R_oeis_a358209_R1

namespace OMA.OeisA358209Proof

open OMA.S_oeis_a358209

private def divisorTotal (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.sigma 1 k

private theorem total_gt_one {n : ℕ} (hn : 2 ≤ n) : 1 < divisorTotal n := by
  have h : ArithmeticFunction.sigma 1 2 ≤ divisorTotal n :=
    Finset.single_le_sum (s := Finset.Icc 1 n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨by decide, hn⟩)
  have htwo : ArithmeticFunction.sigma 1 2 = 3 := by
    simpa using ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) Nat.prime_two
  rw [htwo] at h
  exact lt_of_lt_of_le (by decide : 1 < 3) h

private theorem total_succ (n : ℕ) :
    divisorTotal (n + 1) = divisorTotal n + ArithmeticFunction.sigma 1 (n + 1) := by
  have hi : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold divisorTotal
  rw [hi, Finset.sum_insert (by simp), Nat.add_comm]

private theorem odd_sigma_two_pow (i : ℕ) : Odd (ArithmeticFunction.sigma 1 (2 ^ i)) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Nat.odd_iff]
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, pow_succ]
    simp

/-- The divisor total changes parity at every positive power of two. -/
private theorem arbitrarily_large_even_total (M : ℕ) :
    ∃ n, M ≤ n ∧ Even (divisorTotal n) := by
  let N := 2 ^ (M + 1)
  have hMN : M < N := by
    dsimp [N]
    exact (Nat.lt_succ_self M).trans (Nat.lt_pow_self (by decide))
  by_cases h : Even (divisorTotal (N - 1))
  · exact ⟨N - 1, by omega, h⟩
  · have hstep := total_succ (N - 1)
    rw [show N - 1 + 1 = N by omega] at hstep
    have ho := odd_sigma_two_pow (M + 1)
    refine ⟨N, hMN.le, ?_⟩
    rw [hstep, Nat.even_iff]
    rw [Nat.even_iff] at h
    rw [Nat.odd_iff] at ho
    change ArithmeticFunction.sigma 1 N % 2 = 1 at ho
    omega

private theorem length_terms (j : ℕ) : (L j).length = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [L, ih]

private theorem valid_next (l : List ℕ) (hl : 2 ≤ l.length) :
    0 < nextTerm l ∧ nextTerm l ∉ l ∧ 1 < Nat.gcd (nextTerm l) (divisorTotal l.length) := by
  let s := divisorTotal l.length
  have hs : 1 < s := total_gt_one hl
  let x := s * (l.sum + 1)
  have hlt : l.sum < x := by
    have hprod := Nat.mul_le_mul_right (l.sum + 1) (show 1 ≤ s by omega)
    simp only [one_mul] at hprod
    exact (Nat.lt_succ_self _).trans_le hprod
  have hg : s ≤ Nat.gcd x s :=
    Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x (by omega)) (Nat.dvd_gcd ⟨l.sum + 1, rfl⟩ (dvd_refl s))
  have hne : {y : ℕ | 0 < y ∧ y ∉ l ∧ 1 < Nat.gcd y s}.Nonempty :=
    ⟨x, Nat.zero_lt_of_lt hlt, fun h => hlt.not_ge (List.le_sum_of_mem h), hs.trans_le hg⟩
  exact Nat.sInf_mem hne

private theorem positives (j : ℕ) : ∀ x ∈ L j, 1 ≤ x := by
  induction j with
  | zero => simp [L]
  | succ j ih =>
    intro x hx
    simp only [L, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih x hx
    · exact (valid_next (L j) (by rw [length_terms]; omega)).1

private theorem no_duplicates (j : ℕ) : (L j).Nodup := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := (valid_next (L j) (by rw [length_terms]; omega)).2.1
    simp only [L, List.nodup_append, ih, List.nodup_singleton, List.mem_singleton,
      forall_eq, true_and]
    exact fun x hx he => h (he ▸ hx)

private theorem stable_getD {m n i : ℕ} (hmn : m ≤ n) (hi : i < (L m).length) :
    (L n).getD i 0 = (L m).getD i 0 := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases h : m ≤ n
    · have hin : i < (L n).length := by simp only [length_terms] at hi ⊢; omega
      rw [L, List.getD_append _ _ _ _ hin, ih h]
    · have hm : m = n + 1 := by omega
      subst m
      rfl

private theorem term_in_list {n j : ℕ} (hn : 1 ≤ n) (hj : n - 1 < (L j).length) :
    a n = (L j).getD (n - 1) 0 := by
  by_cases h : n ≤ j
  · exact (stable_getD h (by rw [length_terms]; omega)).symm
  · exact stable_getD (show j ≤ n by omega) hj

private theorem a_positive {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  have hi : n - 1 < (L n).length := by rw [length_terms]; omega
  rw [a, List.getD_eq_getElem _ _ hi]
  exact positives n _ (List.getElem_mem _)

private theorem a_injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := max i j
  have hik : i - 1 < (L k).length := by
    rw [length_terms]
    have : i ≤ k := le_max_left ..
    omega
  have hjk : j - 1 < (L k).length := by
    rw [length_terms]
    have : j ≤ k := le_max_right ..
    omega
  rw [term_in_list hi hik, term_in_list hj hjk, List.getD_eq_getElem _ _ hik,
    List.getD_eq_getElem _ _ hjk] at eq
  have he := (no_duplicates k).getElem_inj_iff.mp eq
  omega

private theorem next_eq_term (k : ℕ) : a (k + 3) = nextTerm (L k) := by
  have hi : k + 3 - 1 < (L (k + 1)).length := by rw [length_terms]; omega
  rw [term_in_list (by omega) hi, List.getD_eq_getElem _ _ hi]
  change (L k ++ [nextTerm (L k)])[k + 3 - 1]'(by simp [length_terms]) = _
  rw [List.getElem_append_right (by rw [length_terms]; omega)]
  simp [length_terms]

/-- An eligible even integer that is still absent bounds the next choice.
Infinitely many even divisor totals would then force infinitely many distinct choices below it. -/
private theorem every_positive_even {m : ℕ} (hm : 1 ≤ m) (he : Even m) :
    ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra! hmissing
  have unlisted (j : ℕ) : m ∉ L j := by
    intro h
    obtain ⟨i, hi, hval⟩ := List.getElem_of_mem h
    have hindex : i + 1 - 1 < (L j).length := by simpa using hi
    apply hmissing (i + 1) (by omega)
    rw [term_in_list (by omega) hindex, List.getD_eq_getElem _ _ hindex]
    simpa using hval
  let small : Set ℕ := {n | 1 ≤ n ∧ a n ≤ m}
  have finite : small.Finite :=
    Set.Finite.of_injOn (t := Set.Iic m) (fun _ hn => hn.2)
      (a_injective.mono fun _ hn => hn.1) (Set.finite_Iic m)
  obtain ⟨B, hB⟩ := finite.bddAbove
  obtain ⟨n, hn, even⟩ := arbitrarily_large_even_total (B + 2)
  let k := n - 2
  have hlen : (L k).length = n := by rw [length_terms]; omega
  have hgcd : 1 < Nat.gcd m (divisorTotal (L k).length) := by
    rw [hlen]
    exact lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp even)))
  have ha : a (k + 3) ≤ m := by
    rw [next_eq_term]
    exact Nat.sInf_le ⟨hm, unlisted k, hgcd⟩
  have hkB := hB (show k + 3 ∈ small from ⟨by omega, ha⟩)
  omega

end OMA.OeisA358209Proof

/-- The greedy sequence is positive and injective and contains every positive even integer. -/
theorem OMA.solution : OMA.R_oeis_a358209_R1.H1 := by
  exact ⟨fun _ h => OMA.OeisA358209Proof.a_positive h, OMA.OeisA358209Proof.a_injective,
    fun _ h he => OMA.OeisA358209Proof.every_positive_even h he⟩
