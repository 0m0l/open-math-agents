import OMAReductions.R_oeis_a355611_R1

open OMA.S_oeis_a355611

private lemma mem_le_sum : ∀ {L : List ℕ} {x : ℕ}, x ∈ L → x ≤ L.sum
  | [], _, h => by cases h
  | a :: t, x, h => by
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | ht
    · omega
    · have := mem_le_sum ht
      omega

private lemma lt_two_pow : ∀ K : ℕ, K < 2 ^ K
  | 0 => by norm_num
  | k + 1 => by
    have ih := lt_two_pow k
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [pow_succ]
    omega

private lemma digits_two_pow_length : ∀ K : ℕ, (Nat.digits 2 (2 ^ K)).length = K + 1
  | 0 => by decide
  | k + 1 => by
    have hpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
    rw [Nat.digits_def' (by norm_num) hpos]
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [List.length_cons, hdiv, digits_two_pow_length k]

private lemma bin_pow_two_length (K : ℕ) : (bin (2 ^ K)).length = K + 1 := by
  have hne : 2 ^ K ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos K)
  rw [bin, if_neg hne, List.length_reverse, digits_two_pow_length]

private lemma next_set_nonempty (L : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ L ∧
      ¬ (bin (Int.natAbs ((m : ℤ) - (L.getD 0 0 : ℤ)))).IsInfix (concatBin L)}.Nonempty := by
  let K := max (concatBin L).length (L.sum + 1)
  refine ⟨L.getD 0 0 + 2 ^ K, ?_, ?_, ?_⟩
  · have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
    omega
  · intro hmem
    have hle : L.getD 0 0 + 2 ^ K ≤ L.sum := mem_le_sum hmem
    have hK1 : L.sum + 1 ≤ K := le_max_right _ _
    have hK2 : K < 2 ^ K := lt_two_pow K
    omega
  · have hdiff : ((L.getD 0 0 + 2 ^ K : ℕ) : ℤ) - (L.getD 0 0 : ℤ) = ((2 ^ K : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hdiff, Int.natAbs_natCast]
    rintro ⟨s, t, hst⟩
    have hlen := congrArg List.length hst
    simp only [List.length_append, bin_pow_two_length] at hlen
    have hK : (concatBin L).length ≤ K := le_max_left _ _
    omega

private lemma next_not_mem (L : List ℕ) : next L ∉ L :=
  (Nat.sInf_mem (next_set_nonempty L)).2.1

private lemma a_mem_terms : ∀ n : ℕ, a n ∈ terms n
  | 0 => by simp [a, terms]
  | k + 1 => by simp [a, terms]

private lemma terms_subset_of_le {i j : ℕ} (h : i ≤ j) :
    ∀ x, x ∈ terms i → x ∈ terms j := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun x hx => List.mem_cons_of_mem _ (ih x hx)

private lemma a_ne_of_lt {i j : ℕ} (hlt : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ k =>
    have hle : i ≤ k := Nat.lt_succ_iff.mp hlt
    have hmem : a i ∈ terms k := terms_subset_of_le hle (a i) (a_mem_terms i)
    have hnot : next (terms k) ∉ terms k := next_not_mem (terms k)
    have haj : a (k + 1) = next (terms k) := by simp [a, terms]
    intro heq
    rw [heq, haj] at hmem
    exact hnot hmem

theorem OMA.solution : OMA.R_oeis_a355611_R1.H2 := by
  intro i _ j _ hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact a_ne_of_lt hlt hij
  · exact a_ne_of_lt hgt hij.symm
