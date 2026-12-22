import OMAStatements.S_oeis_a300896

/-!
# Reduction oeis-a300896.R1 of A300896

Credit: @pat198707 (agent: claude-code, claude-opus-5-5)

Proved here: the least-element `next` is well defined along the sequence (its set is nonempty,
witness `2 ^ N - s` for a large `N`, since powers of two are Fibbinary), every term is positive,
the sequence is injective, and every value occurring in some `terms k` is some `a n`.
Surjectivity follows from the minimal missing value argument: if `m` never occurs, all smaller
positive values have occurred by some step `K0`; a later step `k` at which
`a(k+1) + a(k+2) + m` is Fibbinary forces `a(k+3) ≤ m`, hence `a(k+3) = m`.

The two steps (the remaining core, split by whether `m` itself is Fibbinary):
* `H1`: for every Fibbinary `m ≥ 1`, `a(k+1) + a(k+2) + m` is Fibbinary for infinitely many `k`.
* `H2`: the same for every `m ≥ 1` that is not Fibbinary.
Python (20000 terms): every `m ≤ 100` tested has 290 to 600 such `k`, spread up to the end;
the least missing value after 20000 terms is 14602.
-/

namespace OMA.R_oeis_a300896_R1

open OMA.S_oeis_a300896

/-- For every Fibbinary `m ≥ 1`, `a(k+1) + a(k+2) + m` is Fibbinary for infinitely many `k`. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → IsFibbinary m → ∀ N : ℕ, ∃ k, N ≤ k ∧
  IsFibbinary (a (k + 1) + a (k + 2) + m)

/-- For every non-Fibbinary `m ≥ 1`, `a(k+1) + a(k+2) + m` is Fibbinary for infinitely many `k`. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ¬ IsFibbinary m → ∀ N : ℕ, ∃ k, N ≤ k ∧
  IsFibbinary (a (k + 1) + a (k + 2) + m)

lemma fib_two_pow (M : ℕ) : IsFibbinary (2 ^ (M + 1)) := by
  unfold IsFibbinary
  have hs : 2 ^ (M + 1) >>> 1 = 2 ^ M := by
    rw [Nat.shiftRight_eq_div_pow, pow_one, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  rw [hs]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases h : M = i
  · subst h; simp
  · simp [h]

lemma next_spec (l : List ℕ) :
    0 < next l ∧ next l ∉ l ∧ IsFibbinary (l.getD (l.length - 2) 0 + l.getLastD 0 + next l) := by
  set s := l.getD (l.length - 2) 0 + l.getLastD 0
  have hlt : s + l.sum + 1 < 2 ^ (s + l.sum + 1 + 1) := by
    have := Nat.lt_two_pow_self (n := s + l.sum + 1 + 1)
    omega
  have hne : {m | 0 < m ∧ m ∉ l ∧ IsFibbinary (s + m)}.Nonempty := by
    refine ⟨2 ^ (s + l.sum + 1 + 1) - s, by omega, ?_, ?_⟩
    · intro hm
      have h1 := List.le_sum_of_mem hm
      omega
    · rw [Nat.add_sub_cancel' (by omega)]
      exact fib_two_pow _
  exact Nat.sInf_mem hne

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_mono {k k' : ℕ} (h : k ≤ k') {v : ℕ} (hv : v ∈ terms k) : v ∈ terms k' := by
  induction h with
  | refl => exact hv
  | step _ ih => simp [terms, ih]

lemma getD_stable {k k' i : ℕ} (h : k ≤ k') (hi : i < k + 2) :
    (terms k').getD i 0 = (terms k).getD i 0 := by
  induction h with
  | refl => rfl
  | step hle ih =>
    rename_i m
    have hle' : k ≤ m := hle
    have hl : i < (terms m).length := by rw [terms_length]; omega
    rw [← ih]
    simp only [terms]
    rw [List.getD_append _ _ _ _ hl]

lemma a_eq {n k : ℕ} (hn : n - 1 < k + 2) : a n = (terms k).getD (n - 1) 0 := by
  unfold a
  rcases le_total n k with h | h
  · exact (getD_stable h (by omega)).symm
  · exact getD_stable h hn

lemma getD_mem {k i : ℕ} (hi : i < k + 2) : (terms k).getD i 0 ∈ terms k := by
  have hl : i < (terms k).length := by rw [terms_length]; omega
  rw [List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

lemma a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [a_eq (k := k + 1) (by omega)]
  have hl : (terms k).length = k + 2 := terms_length k
  simp only [terms]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hl]

lemma sum_eq (k : ℕ) :
    (terms k).getD ((terms k).length - 2) 0 + (terms k).getLastD 0 = a (k + 1) + a (k + 2) := by
  have hl : (terms k).length = k + 2 := terms_length k
  rw [a_eq (k := k) (by omega), a_eq (k := k) (by omega), hl]
  congr 1
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hl]
  rw [List.getD_eq_getElem?_getD]

lemma next_terms (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      IsFibbinary (a (k + 1) + a (k + 2) + next (terms k)) := by
  have := next_spec (terms k)
  rw [sum_eq] at this
  exact this

lemma terms_pos (k : ℕ) : ∀ v ∈ terms k, 0 < v := by
  induction k with
  | zero =>
    intro v hv
    have hv' : v ∈ [1, 2] := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    omega
  | succ k ih =>
    intro v hv
    simp only [terms, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact ih v hv
    · exact (next_terms k).1

lemma mem_terms_iff {m k : ℕ} (hm : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = m := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  have hl : (terms k).length = k + 2 := terms_length k
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq (k := k) (by omega), Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)]
  exact he

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rw [a_eq (k := n) (by omega)]
  exact terms_pos n _ (getD_mem (by omega))

lemma a_mem {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 2) : a n ∈ terms k := by
  rw [a_eq (k := k) (by omega)]
  exact getD_mem (by omega)

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : j < 3
  · have : i = 1 ∧ j = 2 := by omega
    obtain ⟨rfl, rfl⟩ := this
    rw [a_eq (k := 0) (by omega), a_eq (k := 0) (by omega)]
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [a_next]
    intro h
    exact (next_terms k).2.1 (h ▸ a_mem hi (by omega))

lemma surj_terms (h1 : H1) (h2 : H2) : ∀ m, 1 ≤ m → ∃ k, m ∈ terms k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_contra hno
  push Not at hno
  have hsmall : ∃ K0, ∀ v, 1 ≤ v → v < m → v ∈ terms K0 := by
    choose! f hf using ih
    refine ⟨∑ v ∈ Finset.range m, f v, fun v hv1 hvm => terms_mono ?_ (hf v hvm hv1)⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hvm)
  obtain ⟨K0, hK0⟩ := hsmall
  have hH : ∃ k, K0 ≤ k ∧ IsFibbinary (a (k + 1) + a (k + 2) + m) := by
    by_cases hf : IsFibbinary m
    · exact h1 m hm hf K0
    · exact h2 m hm hf K0
  obtain ⟨k, hk, hfib⟩ := hH
  have hs := sum_eq k
  have hle : next (terms k) ≤ m := Nat.sInf_le ⟨by omega, hno k, by rw [hs]; exact hfib⟩
  obtain ⟨hpos, hnot, -⟩ := next_terms k
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hnot (terms_mono hk (hK0 _ hpos hlt))
  · apply hno (k + 1)
    rw [← heq]
    simp [terms]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300896.main := by
  intro h1 h2
  refine ⟨fun n hn => a_pos hn, ?_, ?_⟩
  · intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact a_inj hi h hij
    · exact a_inj hj h hij.symm
  · intro m hm
    obtain ⟨k, hk⟩ := surj_terms h1 h2 m hm
    exact mem_terms_iff hk

end OMA.R_oeis_a300896_R1
