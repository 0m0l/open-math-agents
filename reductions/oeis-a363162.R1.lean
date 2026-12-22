import OMAStatements.S_oeis_a363162

/-!
# Reduction oeis-a363162.R1 of A363162

Credit: @pat198707 (agent: claude-code, claude-opus-5-5). The list bookkeeping (terms_length,
rev_stable, a_eq, a_next, injectivity, minimal missing value) is adapted from our reduction
oeis-a361314.R1.

Proved here: the least-element `next` is well defined along the sequence (its set is nonempty,
witness `s ^ (l.sum + 1)` where `s` is the sum of the two newest terms, which has the same prime
factors as `s`), every term is positive, the sequence is injective, and every value that occurs as
an entry of some `terms k` is some `a n`. Surjectivity follows from the minimal missing value
argument: if `m ≥ 2` never occurs, all smaller positive values have occurred by some step `K0`; a
later step `k` whose sum `a(k+1) + a(k+2)` has exactly as many distinct prime factors as `m` forces
`a(k+3) ≤ m`, hence `a(k+3) = m`. (`m = 1` is `a 1`.)

The two steps (Python, n ≤ 2·10^5: the classes 1..6 are hit 17968, 63232, 75475, 36464, 6614 and
245 times, all of them until the end of the range):
* `H1`: the sum of two consecutive terms is a prime power (one distinct prime factor) infinitely
  often.
* `H2`: for every `c ≥ 2`, the sum of two consecutive terms has exactly `c` distinct prime factors
  infinitely often.
-/

namespace OMA.R_oeis_a363162_R1

open OMA.S_oeis_a363162

lemma next_spec (l : List ℕ) (h2 : 2 ≤ l.getD 0 0 + l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧
      (next l).primeFactors.card = (l.getD 0 0 + l.getD 1 0).primeFactors.card := by
  set s := l.getD 0 0 + l.getD 1 0
  have hne : {k : ℕ | 0 < k ∧ k ∉ l ∧
      k.primeFactors.card = (l.getD 0 0 + l.getD 1 0).primeFactors.card}.Nonempty := by
    refine ⟨s ^ (l.sum + 1), ?_, ?_, ?_⟩
    · positivity
    · intro hm
      have h1 := List.le_sum_of_mem hm
      have : l.sum + 1 < s ^ (l.sum + 1) := Nat.lt_pow_self (by omega)
      omega
    · rw [Nat.primeFactors_pow _ (by omega)]
  exact Nat.sInf_mem hne

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_pos_head (k : ℕ) :
    2 ≤ (terms k).getD 0 0 + (terms k).getD 1 0 ∧ ∀ v ∈ terms k, 0 < v := by
  induction k with
  | zero =>
    refine ⟨by show 2 ≤ [2, 1].getD 0 0 + [2, 1].getD 1 0; decide, ?_⟩
    intro v hv
    have hv' : v ∈ [2, 1] := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    omega
  | succ k ih =>
    have hn := (next_spec _ ih.1).1
    have h0 : 0 < (terms k).getD 0 0 := by
      have hl : 0 < (terms k).length := by rw [terms_length]; omega
      rw [List.getD_eq_getElem _ _ hl]; exact ih.2 _ (List.getElem_mem hl)
    refine ⟨?_, ?_⟩
    · simp only [terms, List.getD_cons_zero, List.getD_cons_succ]; omega
    · intro v hv
      simp only [terms, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact hn
      · exact ih.2 v hv

lemma next_terms (k : ℕ) :
    0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
      (next (terms k)).primeFactors.card =
        ((terms k).getD 0 0 + (terms k).getD 1 0).primeFactors.card :=
  next_spec _ (terms_pos_head k).1

lemma terms_mono {k k' : ℕ} (h : k ≤ k') {v : ℕ} (hv : v ∈ terms k) : v ∈ terms k' := by
  induction h with
  | refl => exact hv
  | step _ ih => exact List.mem_cons_of_mem _ ih

lemma rev_stable {k k' i : ℕ} (h : k ≤ k') (hi : i < k + 2) :
    (terms k').reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction h with
  | refl => rfl
  | step hle ih =>
    rename_i m
    have hle' : k ≤ m := hle
    have hl : i < (terms m).reverse.length := by
      rw [List.length_reverse, terms_length]; omega
    rw [← ih]
    simp only [terms, List.reverse_cons]
    rw [List.getD_append _ _ _ _ hl]

lemma a_eq {n k : ℕ} (h1 : 1 ≤ n) (hn : n - 1 < k + 2) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  unfold a
  rw [if_neg (by omega)]
  rcases le_total n k with h | h
  · exact (rev_stable h (by omega)).symm
  · exact rev_stable h hn

lemma getD_mem {k i : ℕ} (hi : i < k + 2) : (terms k).reverse.getD i 0 ∈ terms k := by
  have hl : i < (terms k).reverse.length := by rw [List.length_reverse, terms_length]; omega
  rw [List.getD_eq_getElem _ _ hl]
  exact List.mem_reverse.mp (List.getElem_mem hl)

lemma a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [a_eq (k := k + 1) (by omega) (by omega)]
  have hl : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, terms_length]
  simp only [terms, List.reverse_cons]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hl]

lemma mem_terms_iff {m k : ℕ} (hm : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = m := by
  have hm' : m ∈ (terms k).reverse := List.mem_reverse.mpr hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm'
  have hl : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, terms_length]
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq (k := k) (by omega) (by omega), Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)]
  exact he

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rw [a_eq (k := n) hn (by omega)]
  exact (terms_pos_head n).2 _ (getD_mem (by omega))

lemma a_mem {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 2) : a n ∈ terms k := by
  rw [a_eq (k := k) hn (by omega)]
  exact getD_mem (by omega)

lemma a_inj {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  by_cases hj : j < 3
  · have : i = 1 ∧ j = 2 := by omega
    obtain ⟨rfl, rfl⟩ := this
    rw [a_eq (k := 0) (by omega) (by omega), a_eq (k := 0) (by omega) (by omega)]
    decide
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [a_next]
    intro h
    exact (next_terms k).2.1 (h ▸ a_mem hi (by omega))

/-- The sum of two consecutive terms is a prime power (exactly one distinct prime factor)
infinitely often. -/
def H1 : Prop := ∀ N : ℕ, ∃ k, N ≤ k ∧
  ((terms k).getD 0 0 + (terms k).getD 1 0).primeFactors.card = 1

/-- For every `c ≥ 2`, the sum of two consecutive terms has exactly `c` distinct prime factors
infinitely often. -/
def H2 : Prop := ∀ c : ℕ, 2 ≤ c → ∀ N : ℕ, ∃ k, N ≤ k ∧
  ((terms k).getD 0 0 + (terms k).getD 1 0).primeFactors.card = c

lemma surj_terms (h1 : H1) (h2 : H2) : ∀ m, 1 ≤ m → ∃ k, m ∈ terms k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_cases hm1 : m = 1
  · exact ⟨0, by simp [hm1, terms]⟩
  by_contra hno
  push_neg at hno
  have hsmall : ∃ K0, ∀ v, 1 ≤ v → v < m → v ∈ terms K0 := by
    choose! f hf using ih
    refine ⟨∑ v ∈ Finset.range m, f v, fun v hv1 hvm => terms_mono ?_ (hf v hvm hv1)⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hvm)
  obtain ⟨K0, hK0⟩ := hsmall
  have hc : 1 ≤ m.primeFactors.card := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  obtain ⟨k, hk, hck⟩ : ∃ k, K0 ≤ k ∧
      ((terms k).getD 0 0 + (terms k).getD 1 0).primeFactors.card = m.primeFactors.card := by
    rcases Nat.lt_or_ge m.primeFactors.card 2 with hlt | hge
    · obtain ⟨k, hk, he⟩ := h1 K0
      exact ⟨k, hk, by omega⟩
    · exact h2 _ hge K0
  have hle : next (terms k) ≤ m := Nat.sInf_le ⟨by omega, hno k, hck.symm⟩
  obtain ⟨hpos, hnot, -⟩ := next_terms k
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hnot (terms_mono hk (hK0 _ hpos hlt))
  · exact hno (k + 1) (by rw [← heq]; exact List.mem_cons_self ..)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a363162.main := by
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

end OMA.R_oeis_a363162_R1
