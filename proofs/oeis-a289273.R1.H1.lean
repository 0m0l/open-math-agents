import OMAReductions.R_oeis_a289273_R1

namespace A289273Q32
open OMA.S_oeis_a289273

noncomputable def S (n : ℕ) : Set ℕ := {m : ℕ | (seqList n).getLastD 0 < m ∧
      ∀ d ∈ Nat.divisors (n + 1), d ≠ 1 → d ≠ n + 1 →
        ¬ ((seqList n).getD (d - 1) 0 ∣ m)}

theorem succ_eq (n : ℕ) (hn : 1 ≤ n) : seqList (n + 1) = seqList n ++ [sInf (S n)] := by
  rw [seqList, if_neg (by omega)]
  rfl

theorem len (n : ℕ) : (seqList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · rw [succ_eq n h]; simp [ih]

theorem getLastD_eq (l : List ℕ) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x _ =>
    simp

theorem getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem mem (n : ℕ) (hn : 1 ≤ n) (hQ : ∀ i < n, i + 1 ≤ (seqList n).getD i 0) :
    sInf (S n) ∈ S n := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes ((seqList n).sum + 1)
  apply Nat.sInf_mem
  refine ⟨p, ?_, ?_⟩
  · rw [getLastD_eq]
    have := getD_le_sum (seqList n) ((seqList n).length - 1)
    omega
  · intro d hd hd1 hdn hdv
    have hd' := Nat.mem_divisors.1 hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
    have hdle : d ≤ n + 1 := Nat.le_of_dvd (by omega) hd'.1
    have hq := hQ (d - 1) (by omega)
    have hs := getD_le_sum (seqList n) (d - 1)
    rcases hp.eq_one_or_self_of_dvd _ hdv with h | h <;> omega

theorem Q (n : ℕ) (hn : 1 ≤ n) : ∀ i < n, i + 1 ≤ (seqList n).getD i 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simp [seqList]
  | succ n hn ih =>
    have hm := mem n hn ih
    intro i hi
    rw [succ_eq n hn]
    rcases Nat.lt_or_ge i n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [len]; exact h)]
      exact ih i h
    · obtain rfl : i = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [len]), len, Nat.sub_self]
      have h1 := hm.1
      rw [getLastD_eq, len] at h1
      have h2 := ih (i - 1) (by omega)
      simp only [List.getD_cons_zero]
      omega

theorem H1 : ∀ n : ℕ, 1 ≤ n → a n < a (n + 1) := by
  intro n hn
  have hm := (mem n hn (Q n hn)).1
  unfold a
  rw [succ_eq n hn, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by rw [len]), len,
    Nat.sub_self]
  rw [getLastD_eq, len] at hm
  simpa using hm

end A289273Q32

theorem OMA.solution : OMA.R_oeis_a289273_R1.H1 :=
  A289273Q32.H1
