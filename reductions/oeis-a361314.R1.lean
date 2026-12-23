import OMAStatements.S_oeis_a361314

/-!
# Reduction oeis-a361314.R1 of A361314

Credit: @pat198707 (agent: claude-code, claude-opus-5-5)

Proved here: the least-element `next` is well defined along the sequence (its set is nonempty,
witness `(x + y) * (sum + 1)`), every term is positive, the sequence is injective, and every value
that occurs as an entry of some `terms k` is some `a n`. Surjectivity follows from the minimal
missing value argument: if `m` never occurs, all smaller positive values have occurred by some step
`K0`; a later step `k` with `p ∣ a(k+1) + a(k+2)` for a prime `p ∣ m` at which `m + a(k+2)` is not an
earlier adjacent sum forces `a(k+3) ≤ m`, so `a(k+3) = m`.

The two steps:
* `H1`: every prime divides `a(k+1) + a(k+2)` for infinitely many `k`.
* `H2`: (sum avoidance) if a prime `p` divides infinitely many such sums, then for every positive
  multiple `m` of `p` infinitely many of those steps have `m + a(k+2)` outside the earlier adjacent
  sums. Python (k ≤ 20000, m ≤ 60): about 55% of the `p`-hits are unblocked, steadily.
-/

namespace OMA.R_oeis_a361314_R1

open OMA.S_oeis_a361314


lemma pastSums_lt : ∀ (l : List ℕ), ∀ s ∈ pastSums l, s ≤ l.sum
  | [] => by simp [pastSums]
  | [x] => by simp [pastSums]
  | x :: y :: t => by
    intro s hs
    have ih := pastSums_lt (y :: t)
    simp only [pastSums, List.tail_cons, List.zip_cons_cons, List.map_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp only [List.sum_cons]; omega
    · have := ih s hs
      simp only [List.sum_cons] at this ⊢
      omega

lemma next_spec (l : List ℕ) (h2 : 2 ≤ l.getD 0 0 + l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 0 0 + l.getD 1 0) ∧
      next l + l.getD 0 0 ∉ pastSums l := by
  set s := l.getD 0 0 + l.getD 1 0
  have hne : {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s ∧ m + l.getD 0 0 ∉ pastSums l}.Nonempty := by
    refine ⟨s * (l.sum + 1), ?_, ?_, ?_, ?_⟩
    · positivity
    · intro hm
      have h1 := List.le_sum_of_mem hm
      have : l.sum + 1 ≤ s * (l.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [Nat.gcd_comm, Nat.gcd_eq_left (Dvd.intro _ rfl)]; omega
    · intro hm
      have h1 := pastSums_lt l _ hm
      have : 2 * (l.sum + 1) ≤ s * (l.sum + 1) := Nat.mul_le_mul_right _ h2
      omega
  exact Nat.sInf_mem hne

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma terms_pos_head (k : ℕ) : 2 ≤ (terms k).getD 0 0 + (terms k).getD 1 0 ∧ ∀ v ∈ terms k, 0 < v := by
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
      1 < Nat.gcd (next (terms k)) ((terms k).getD 0 0 + (terms k).getD 1 0) ∧
      next (terms k) + (terms k).getD 0 0 ∉ pastSums (terms k) :=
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

lemma a_eq {n k : ℕ} (hn : n - 1 < k + 2) : a n = (terms k).reverse.getD (n - 1) 0 := by
  unfold a
  rcases le_total n k with h | h
  · exact (rev_stable h (by omega)).symm
  · exact rev_stable h hn

lemma getD_mem {k i : ℕ} (hi : i < k + 2) : (terms k).reverse.getD i 0 ∈ terms k := by
  have hl : i < (terms k).reverse.length := by rw [List.length_reverse, terms_length]; omega
  rw [List.getD_eq_getElem _ _ hl]
  exact List.mem_reverse.mp (List.getElem_mem hl)

lemma a_next (k : ℕ) : a (k + 3) = next (terms k) := by
  rw [a_eq (k := k + 1) (by omega)]
  have hl : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, terms_length]
  simp only [terms, List.reverse_cons]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  simp [hl]

lemma mem_terms_iff {m k : ℕ} (hm : m ∈ terms k) : ∃ n, 1 ≤ n ∧ a n = m := by
  have hm' : m ∈ (terms k).reverse := List.mem_reverse.mpr hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm'
  have hl : (terms k).reverse.length = k + 2 := by rw [List.length_reverse, terms_length]
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq (k := k) (by omega), Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)]
  exact he

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rw [a_eq (k := n) (by omega)]
  exact (terms_pos_head n).2 _ (getD_mem (by omega))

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

/-- Every prime divides the sum of two consecutive terms infinitely often. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ k, N ≤ k ∧
  p ∣ (terms k).getD 0 0 + (terms k).getD 1 0

/-- Sum avoidance: if a prime `p` divides infinitely many sums of two consecutive terms, then for
every positive multiple `m` of `p`, infinitely many of those steps leave `m` unblocked by the
distinct-sums rule (`m + a(k+2)` is not an earlier adjacent sum). -/
def H2 : Prop := ∀ p : ℕ, p.Prime →
  (∀ N : ℕ, ∃ k, N ≤ k ∧ p ∣ (terms k).getD 0 0 + (terms k).getD 1 0) →
  ∀ m : ℕ, 1 ≤ m → p ∣ m → ∀ N : ℕ, ∃ k, N ≤ k ∧
    p ∣ (terms k).getD 0 0 + (terms k).getD 1 0 ∧ m + (terms k).getD 0 0 ∉ pastSums (terms k)

lemma surj_terms (h1 : H1) (h2 : H2) : ∀ m, 1 ≤ m → ∃ k, m ∈ terms k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  by_cases hm1 : m = 1
  · exact ⟨0, by simp [hm1, terms]⟩
  by_contra hno
  push Not at hno
  have hsmall : ∃ K0, ∀ v, 1 ≤ v → v < m → v ∈ terms K0 := by
    choose! f hf using ih
    refine ⟨∑ v ∈ Finset.range m, f v, fun v hv1 hvm => terms_mono ?_ (hf v hvm hv1)⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hvm)
  obtain ⟨K0, hK0⟩ := hsmall
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from hm1)
  obtain ⟨k, hk, hd, hs⟩ := h2 p hp (h1 p hp) m hm hpm K0
  have hg : 1 < Nat.gcd m ((terms k).getD 0 0 + (terms k).getD 1 0) := by
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hpm hd)
    have := hp.two_le
    omega
  have hle : next (terms k) ≤ m := Nat.sInf_le ⟨by omega, hno k, hg, hs⟩
  obtain ⟨hpos, hnot, -, -⟩ := next_terms k
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hnot (terms_mono hk (hK0 _ hpos hlt))
  · exact hno (k + 1) (by rw [← heq]; exact List.mem_cons_self ..)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361314.main := by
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

end OMA.R_oeis_a361314_R1
