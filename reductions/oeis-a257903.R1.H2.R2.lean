import OMAReductions.R_oeis_a257903_R1

-- Reduction oeis-a257903.R1.H2.R2 of step oeis-a257903.R1.H2
-- Credit: @Cameron-Lyons

/-!
# Absolute coverage and the order of ascent sources

An ascent source is a value x whose successor f(x) is larger.
For every seed, every r ≥ h ≥ 1, there are more than r pairs of
sources x and x+h at most 512r with both rises larger than r.
Compare their visit times. At the first visit, the second value is
still available and smaller than the chosen landing. The jump to it
must already have been used. Thus one of +h and -h has appeared by
6144h+33. This is the unconditional theorem absolute_coverage.

The counting argument weighs each source x by N−x. A descent
spends x on its landing and its magnitude. Both lists are injective.
The landings also avoid a reserve of early ascent targets, giving a
strict improvement over half the total weight. This makes large rises
overlap their translates.

For the two open hypotheses just count all pairs of ascent sources at
distance h in a prefix. We prove a linear lower bound on their number.
H1 and H2 ask that each temporal order have positive upper relative
frequency. The subsequences and constants may be different. An absent
positive jump would allow fewer than h lower-first pairs in every
prefix. An absent negative jump would allow no upper-first pair.

The value-side specification, estimates and the argument bounding
the number of drops adapt the merged H1 proof attributed below.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e9188c47973dd37d1923ddcb14c0630bc0c0973/proofs/oeis-a257903.R1.H1.lean (via LTS Wiki)
/-!
Surjectivity of the A257903 value sequence, for every seed.

The bounded visitation argument below is adapted from @ctm001's merged
A257912 reduction, whose recurrence is identical to A257903's:
https://github.com/lefttosolve2/open-math-agents/blob/4f91dafd47ec21b79355afbae68f90f4c497c6eb/reductions/oeis-a257912.R1.lean

If `u` were omitted, at most `2 * u` steps could have old value below `u`
or could find the difference to `u` already used. Every other step would
be a descent. Distinct negative differences would then force a total drop
larger than the initial value and all the exceptional steps' gains.
-/

namespace KimberlingSurjectivity

open OMA.S_oeis_a257903

/-! 1. Specification -/

/-- Reading position `l.length` of the reverse of `x :: y :: l` gives `y`. -/
theorem getD_reverse_cons_cons {α : Type*} (x y d : α) (l : List α) :
    (x :: y :: l).reverse.getD l.length d = y := by
  simp [List.getD_eq_getElem?_getD]

/-- In the reverse of `x :: l`, position `l.length - 1` holds the head of `l`. -/
theorem getD_reverse_cons {α : Type*} (x d : α) (l : List α) {k : ℕ} (h : l.length = k + 1) :
    (x :: l).reverse.getD k d = l.getD 0 d := by
  cases l with
  | nil => simp at h
  | cons y l =>
    have hk : l.length = k := by simpa using h
    subst hk
    rw [getD_reverse_cons_cons]
    rfl

/-- The value list after one step. -/
theorem step_fst (s : List ℕ × List ℤ) :
    (step s).1 = sInf {v : ℕ | 1 ≤ v ∧ v ∉ s.1 ∧ ((v : ℤ) - (s.1.getD 0 0 : ℕ)) ∉ s.2} :: s.1 := rfl

/-- The difference list after one step. -/
theorem step_snd (s : List ℕ × List ℤ) :
    (step s).2 = (((sInf {v : ℕ | 1 ≤ v ∧ v ∉ s.1 ∧ ((v : ℤ) - (s.1.getD 0 0 : ℕ)) ∉ s.2} : ℕ) : ℤ)
      - (s.1.getD 0 0 : ℕ)) :: s.2 := rfl

/-- The initial lists. -/
theorem state_zero (a1 : ℕ) (d1 : ℤ) : state a1 d1 0 = ([a1], [d1]) := rfl

/-- The lists grow by one step. -/
theorem state_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) : state a1 d1 (k + 1) = step (state a1 d1 k) := rfl

/-- `state a1 d1 k` holds `k + 1` values. -/
theorem state_fst_length (a1 : ℕ) (d1 : ℤ) (k : ℕ) : (state a1 d1 k).1.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ, step_fst, List.length_cons, ih]

/-- `state a1 d1 k` holds `k + 1` differences. -/
theorem state_snd_length (a1 : ℕ) (d1 : ℤ) (k : ℕ) : (state a1 d1 k).2.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state_succ, step_snd, List.length_cons, ih]

/-- Index `0` is junk: it repeats `a(1)`. -/
theorem aSeq_succ_eq_head (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    aSeq a1 d1 (k + 1) = (state a1 d1 k).1.getD 0 0 := by
  unfold aSeq
  rw [state_succ, step_fst, Nat.add_sub_cancel]
  exact getD_reverse_cons _ _ _ (state_fst_length a1 d1 k)

/-- `d(k+1)` is the newest difference of `state a1 d1 k`. -/
theorem dSeq_succ_eq_head (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    dSeq a1 d1 (k + 1) = (state a1 d1 k).2.getD 0 0 := by
  unfold dSeq
  rw [state_succ, step_snd, Nat.add_sub_cancel]
  exact getD_reverse_cons _ _ _ (state_snd_length a1 d1 k)

/-- **Specification, start.** `a(1) = a1`. -/
theorem aSeq_one (a1 : ℕ) (d1 : ℤ) : aSeq a1 d1 1 = a1 := by
  rw [aSeq_succ_eq_head]; rfl

/-- **Specification, start.** `d(1) = d1`. -/
theorem dSeq_one (a1 : ℕ) (d1 : ℤ) : dSeq a1 d1 1 = d1 := by
  rw [dSeq_succ_eq_head]; rfl

/-- The value list of `state a1 d1 (k + 1)` is `a(k+2)` followed by that of `state a1 d1 k`. -/
theorem state_fst_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 (k + 1)).1 = aSeq a1 d1 (k + 2) :: (state a1 d1 k).1 := by
  rw [aSeq_succ_eq_head a1 d1 (k + 1), state_succ, step_fst]
  rfl

/-- The difference list of `state a1 d1 (k + 1)` is `d(k+2)` followed by that of
`state a1 d1 k`. -/
theorem state_snd_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 (k + 1)).2 = dSeq a1 d1 (k + 2) :: (state a1 d1 k).2 := by
  rw [dSeq_succ_eq_head a1 d1 (k + 1), state_succ, step_snd]
  rfl

/-- The value list of `state a1 d1 k` consists of `a(1), ..., a(k+1)`. -/
theorem mem_state_fst (a1 : ℕ) (d1 : ℤ) (k v : ℕ) :
    v ∈ (state a1 d1 k).1 ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ aSeq a1 d1 i = v := by
  induction k with
  | zero =>
    rw [state_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, aSeq_one _ _⟩
    · rintro ⟨i, hi, hi', rfl⟩
      obtain rfl : i = 1 := by omega
      exact aSeq_one _ _
  | succ k ih =>
    rw [state_fst_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hi', rfl⟩)
      · exact ⟨k + 2, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hi', rfl⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, hi, by omega, rfl⟩
      · obtain rfl : i = k + 2 := by omega
        exact Or.inl rfl

/-- The difference list of `state a1 d1 k` consists of `d(1), ..., d(k+1)`. -/
theorem mem_state_snd (a1 : ℕ) (d1 : ℤ) (k : ℕ) (z : ℤ) :
    z ∈ (state a1 d1 k).2 ↔ ∃ i, 1 ≤ i ∧ i ≤ k + 1 ∧ dSeq a1 d1 i = z := by
  induction k with
  | zero =>
    rw [state_zero, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, dSeq_one _ _⟩
    · rintro ⟨i, hi, hi', rfl⟩
      obtain rfl : i = 1 := by omega
      exact dSeq_one _ _
  | succ k ih =>
    rw [state_snd_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, hi', rfl⟩)
      · exact ⟨k + 2, by omega, le_rfl, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, hi', rfl⟩
      rcases Nat.lt_or_ge i (k + 2) with h | h
      · exact Or.inr ⟨i, hi, by omega, rfl⟩
      · obtain rfl : i = k + 2 := by omega
        exact Or.inl rfl

/-- The candidate set of one step is nonempty, for arbitrary lists. -/
theorem state_set_eq (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    {v : ℕ | 1 ≤ v ∧ v ∉ (state a1 d1 k).1 ∧
      ((v : ℤ) - ((state a1 d1 k).1.getD 0 0 : ℕ)) ∉ (state a1 d1 k).2} =
    {v : ℕ | 1 ≤ v ∧ (∀ i, 1 ≤ i → i ≤ k + 1 → aSeq a1 d1 i ≠ v) ∧
      ∀ i, 1 ≤ i → i ≤ k + 1 → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 (k + 1)} := by
  ext v
  simp only [Set.mem_ofPred_eq, mem_state_fst, mem_state_snd, ← aSeq_succ_eq_head, not_exists,
    not_and]

/-- **Specification, value.** For `n ≥ 1`, `a(n+1)` is the infimum of the set of `v ≥ 1` that are
not among `a(1), ..., a(n)` and whose difference `v - a(n)` is not among `d(1), ..., d(n)`. -/
theorem aSeq_succ_eq_sInf (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    aSeq a1 d1 (n + 1) = sInf {v : ℕ | 1 ≤ v ∧ (∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ v) ∧
      ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 n} := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [← state_set_eq, aSeq_succ_eq_head a1 d1 (k + 1), state_succ, step_fst]
  rfl

/-- **Specification, difference.** For `n ≥ 1`, `d(n+1) = a(n+1) - a(n)`. -/
theorem dSeq_succ (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    dSeq a1 d1 (n + 1) = (aSeq a1 d1 (n + 1) : ℤ) - aSeq a1 d1 n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [dSeq_succ_eq_head a1 d1 (k + 1), aSeq_succ_eq_head a1 d1 (k + 1),
    aSeq_succ_eq_head a1 d1 k, state_succ, step_fst, step_snd]
  rfl

/-- **The defining set is nonempty** (for every `n`, also `n = 0`). -/
theorem cand_nonempty (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    {v : ℕ | 1 ≤ v ∧ (∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ v) ∧
      ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 n}.Nonempty := by
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset
    (insert 0 ((Finset.Icc 1 n).image (aSeq a1 d1) ∪
      (Finset.Icc 1 n).image (fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat)))
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or,
    not_exists, not_and, and_imp] at hv
  obtain ⟨h0, hA, hD⟩ := hv
  refine ⟨v, by omega, fun i hi hin => hA i hi hin, fun i hi hin h => hD i hi hin ?_⟩
  omega

/-- For `n ≥ 1`, `a(n+1)` belongs to the defining set. -/
theorem aSeq_succ_mem (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ aSeq a1 d1 (n + 1) ∧ (∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ aSeq a1 d1 (n + 1)) ∧
      ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (aSeq a1 d1 (n + 1) : ℤ) - aSeq a1 d1 n := by
  have h := Nat.sInf_mem (cand_nonempty a1 d1 n)
  rw [← aSeq_succ_eq_sInf a1 d1 hn] at h
  exact h

/-- **Minimality.** For `n ≥ 1`, every admissible `v` is at least `a(n+1)`. -/
theorem aSeq_succ_le {a1 : ℕ} {d1 : ℤ} {n v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v)
    (hA : ∀ i, 1 ≤ i → i ≤ n → aSeq a1 d1 i ≠ v)
    (hD : ∀ i, 1 ≤ i → i ≤ n → dSeq a1 d1 i ≠ (v : ℤ) - aSeq a1 d1 n) :
    aSeq a1 d1 (n + 1) ≤ v := by
  rw [aSeq_succ_eq_sInf a1 d1 hn]
  exact Nat.sInf_le ⟨hv, hA, hD⟩

/-- **Specification, as a least element.** For `n ≥ 1`, with `A_n` the set of `a(1), ..., a(n)` and
`D_n` the set of `d(1), ..., d(n)`, the term `a(n+1)` is the least `v ≥ 1` with `v ∉ A_n` and
`v - a(n) ∉ D_n`. -/
theorem blocked_of_lt {a1 : ℕ} {d1 : ℤ} {n v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v)
    (hlt : v < aSeq a1 d1 (n + 1)) :
    (∃ i, 1 ≤ i ∧ i ≤ n ∧ aSeq a1 d1 i = v) ∨
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ dSeq a1 d1 i = (v : ℤ) - aSeq a1 d1 n := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hA, hD⟩ := hcon
  have := aSeq_succ_le (a1 := a1) (d1 := d1) hn hv
    (fun i hi hin h => hA ⟨i, hi, hin, h⟩) (fun i hi hin h => hD ⟨i, hi, hin, h⟩)
  omega

/-! 2. Basic facts -/

/-- `a(n+1) ≥ 1` for `n ≥ 1`. -/
theorem aSeq_succ_ne {a1 : ℕ} {d1 : ℤ} {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    aSeq a1 d1 i ≠ aSeq a1 d1 (n + 1) :=
  (aSeq_succ_mem a1 d1 (le_trans hi hin)).2.1 i hi hin

/-- The new difference differs from all earlier ones, including `d(1) = d1`. -/
theorem dSeq_succ_ne {a1 : ℕ} {d1 : ℤ} {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    dSeq a1 d1 i ≠ dSeq a1 d1 (n + 1) := by
  rw [dSeq_succ a1 d1 (le_trans hi hin)]
  exact (aSeq_succ_mem a1 d1 (le_trans hi hin)).2.2 i hi hin

/-- Values at different times `≥ 1` differ. -/
theorem aSeq_ne_of_lt {a1 : ℕ} {d1 : ℤ} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    aSeq a1 d1 i ≠ aSeq a1 d1 j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact aSeq_succ_ne hi (by omega)

/-- Differences at different times `≥ 1` differ. -/
theorem dSeq_ne_of_lt {a1 : ℕ} {d1 : ℤ} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    dSeq a1 d1 i ≠ dSeq a1 d1 j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact dSeq_succ_ne hi (by omega)

/-- `a` is injective on the indices `n ≥ 1`. -/
theorem aSeq_injOn (a1 : ℕ) (d1 : ℤ) : Set.InjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (aSeq_ne_of_lt hi hij)
  · exact hij
  · exact absurd h.symm (aSeq_ne_of_lt hj hij)

/-- `d` is injective on the indices `n ≥ 1`. -/
theorem dSeq_injOn (a1 : ℕ) (d1 : ℤ) : Set.InjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd h (dSeq_ne_of_lt hi hij)
  · exact hij
  · exact absurd h.symm (dSeq_ne_of_lt hj hij)

/-- Injectivity of `a` on the indices `≥ 1`, as an equivalence. -/
theorem dSeq_eq_sub (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    dSeq a1 d1 n = (aSeq a1 d1 n : ℤ) - aSeq a1 d1 (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact dSeq_succ a1 d1 (by omega)

/-- **F1.** `a(n+1) ≤ 2n + 1`: at most `n` values are visited and at most `n` differences used, so
at most `2n` of the candidates `1, ..., 2n+1` are forbidden. -/
theorem aSeq_succ_le_two_mul (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    aSeq a1 d1 (n + 1) ≤ 2 * n + 1 := by
  by_contra hcon
  have hsub : Finset.Icc 1 (2 * n + 1) ⊆ (Finset.Icc 1 n).image (aSeq a1 d1) ∪
      (Finset.Icc 1 n).image (fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat) := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases blocked_of_lt (a1 := a1) (d1 := d1) hn hv.1 (by omega) with
      ⟨i, hi, hin, h⟩ | ⟨i, hi, hin, h⟩
    · exact Or.inl ⟨i, Finset.mem_Icc.2 ⟨hi, hin⟩, h⟩
    · exact Or.inr ⟨i, Finset.mem_Icc.2 ⟨hi, hin⟩, by omega⟩
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((Finset.Icc 1 n).image (aSeq a1 d1))
    ((Finset.Icc 1 n).image (fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat))
  have h2 := Finset.card_image_le (s := Finset.Icc 1 n) (f := aSeq a1 d1)
  have h3 := Finset.card_image_le (s := Finset.Icc 1 n)
    (f := fun i => (dSeq a1 d1 i + aSeq a1 d1 n).toNat)
  rw [Nat.card_Icc] at hcard h2 h3
  omega

/-- `a(n) ≤ 2n - 1` for `n ≥ 2`. -/
theorem aSeq_le_two_mul (a1 : ℕ) (d1 : ℤ) {n : ℕ} (hn : 2 ≤ n) : aSeq a1 d1 n + 1 ≤ 2 * n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := aSeq_succ_le_two_mul a1 d1 (n := k) (by omega)
  omega

/-- **Telescoping.** For `1 ≤ m ≤ n`, the differences `d(m+1), ..., d(n)` add up to
`a(n) - a(m)`. -/
theorem sum_dSeq_Ioc (a1 : ℕ) (d1 : ℤ) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ i ∈ Finset.Ioc m n, dSeq a1 d1 i = (aSeq a1 d1 n : ℤ) - aSeq a1 d1 m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, ih, dSeq_succ a1 d1 (le_trans hm hmn)]
    ring

/-- Negative terms in a finite set have sum at most minus its triangular number. -/
theorem sum_neg_le (s : Finset ℤ) :
    (∀ z ∈ s, z < 0) → 2 * ∑ z ∈ s, z + (s.card : ℤ) * ((s.card : ℤ) + 1) ≤ 0 := by
  refine Finset.induction_on_min s ?_ ?_
  · intro _
    simp
  · intro m t hmt ih hneg
    have hm : m ∉ t := fun h => lt_irrefl m (hmt m h)
    have hm0 : m < 0 := hneg m (Finset.mem_insert_self m t)
    have ht0 : ∀ z ∈ t, z < 0 := fun z hz => hneg z (Finset.mem_insert_of_mem hz)
    have ih' := ih ht0
    have hsub : t ⊆ Finset.Ioo m 0 := fun z hz => Finset.mem_Ioo.2 ⟨hmt z hz, ht0 z hz⟩
    have hcard := Finset.card_le_card hsub
    rw [Int.card_Ioo] at hcard
    have hc : (t.card : ℤ) ≤ -m - 1 := by omega
    rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
    push_cast
    nlinarith

/-- **Counting bound.** If `u ≥ 1` is not among `a(1), ..., a(N+1)`, then all but at most
`2 * u + 1` of the steps `2, ..., N` go down: whenever the walk stands above `u` and stays above
`u`, the (negative) difference `u - a(n)` has been used before, and these are distinct. -/
theorem neg_steps_of_unvisited (a1 : ℕ) (d1 : ℤ) {u N : ℕ} (hu : 1 ≤ u)
    (hne : ∀ n, 1 ≤ n → n ≤ N + 1 → aSeq a1 d1 n ≠ u) :
    N ≤ ((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card + 2 * u + 1 := by
  -- the times at which the walk is below `u`, or will be below `u` after the next step
  have hB1 : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u)).card ≤ u := by
    have hinj : Set.InjOn (aSeq a1 d1)
        ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u) : Finset ℕ) := by
      intro i hi j hj h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
      exact aSeq_injOn a1 d1 hi.1.1 hj.1.1 h
    have hsub : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u)).image (aSeq a1 d1) ⊆
        Finset.range u := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨n, hn, rfl⟩ := hv
      exact Finset.mem_range.2 (Finset.mem_filter.1 hn).2
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h
  have hB2 : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u)).card ≤ u := by
    have hinj : Set.InjOn (fun n => aSeq a1 d1 (n + 1))
        ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u) : Finset ℕ) := by
      intro i hi j hj h
      have := aSeq_injOn a1 d1 (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) h
      omega
    have hsub : ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u)).image
        (fun n => aSeq a1 d1 (n + 1)) ⊆ Finset.range u := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨n, hn, rfl⟩ := hv
      exact Finset.mem_range.2 (Finset.mem_filter.1 hn).2
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h
  -- the remaining times: above `u` now and after the next step
  have hG : ((Finset.Icc 1 N).filter
      (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1))).card ≤
      ((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).card + 1 := by
    have hinj : Set.InjOn (fun n => (u : ℤ) - aSeq a1 d1 n)
        ((Finset.Icc 1 N).filter
          (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1)) : Finset ℕ) := by
      intro i hi j hj h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
      have h' : aSeq a1 d1 i = aSeq a1 d1 j := by
        have : (u : ℤ) - aSeq a1 d1 i = (u : ℤ) - aSeq a1 d1 j := h
        omega
      exact aSeq_injOn a1 d1 hi.1.1 hj.1.1 h'
    have hsub : ((Finset.Icc 1 N).filter
        (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1))).image
        (fun n => (u : ℤ) - aSeq a1 d1 n) ⊆
        insert d1 (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).image (dSeq a1 d1)) := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨n, hn, rfl⟩ := hz
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, hgt, hgt'⟩ := hn
      rcases blocked_of_lt (a1 := a1) (d1 := d1) hn1 hu hgt' with ⟨i, hi, hin, h⟩ | ⟨i, hi, hin, h⟩
      · exact absurd h (hne i hi (by omega))
      · rcases Nat.eq_or_lt_of_le hi with h1 | h1
        · rw [Finset.mem_insert]
          left
          rw [← h, ← h1, dSeq_one]
        · rw [Finset.mem_insert]
          right
          rw [Finset.mem_image]
          refine ⟨i, ?_, h⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨h1, by omega⟩, ?_⟩
          rw [h]
          omega
    have h := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at h
    have h2 := Finset.card_insert_le d1
      (((Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0)).image (dSeq a1 d1))
    have h3 := Finset.card_image_le (s := (Finset.Icc 2 N).filter (fun i => dSeq a1 d1 i < 0))
      (f := dSeq a1 d1)
    omega
  -- every time `1, ..., N` is of one of the three kinds
  have hcover : Finset.Icc 1 N ⊆ ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u) ∪
      (Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u)) ∪
      (Finset.Icc 1 N).filter (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1)) := by
    intro n hn
    have hn' := Finset.mem_Icc.1 hn
    have e1 := hne n hn'.1 (by omega)
    have e2 := hne (n + 1) (by omega) (by omega)
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases c1 : aSeq a1 d1 n < u
    · exact Or.inl (Or.inl ⟨hn, c1⟩)
    · by_cases c2 : aSeq a1 d1 (n + 1) < u
      · exact Or.inl (Or.inr ⟨hn, c2⟩)
      · exact Or.inr ⟨hn, by omega, by omega⟩
  have hc := Finset.card_le_card hcover
  have hc1 := Finset.card_union_le ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u) ∪
      (Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u))
      ((Finset.Icc 1 N).filter (fun n => u < aSeq a1 d1 n ∧ u < aSeq a1 d1 (n + 1)))
  have hc2 := Finset.card_union_le ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 n < u))
      ((Finset.Icc 1 N).filter (fun n => aSeq a1 d1 (n + 1) < u))
  rw [Nat.card_Icc] at hc
  omega

end KimberlingSurjectivity

namespace OMA.R_oeis_a257903_R1_H2_R2

open OMA.S_oeis_a257903 Finset KimberlingSurjectivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3e9188c47973dd37d1923ddcb14c0630bc0c0973/proofs/oeis-a257903.R1.H1.lean#L334-L373 (via LTS Wiki)
/-- Start at the second value, at most three, so the estimate is uniform in both seeds. -/
theorem late_drops (a1 : ℕ) (d1 : ℤ) {N : ℕ} (hN : 2 ≤ N) :
    (((Finset.Icc 3 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ) *
        ((((Finset.Icc 3 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ) + 1) ≤
      6 + 4 * N *
        ((N : ℤ) - 2 - (((Finset.Icc 3 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 3 N)
    (fun i => dSeq a1 d1 i < 0) (dSeq a1 d1)
  have hcards := Finset.card_filter_add_card_filter_not (s := Finset.Icc 3 N)
    (fun i => dSeq a1 d1 i < 0)
  rw [Nat.card_Icc] at hcards
  have htotal := sum_dSeq_Ioc a1 d1 (m := 2) (by decide) hN
  change ∑ i ∈ Finset.Icc 3 N, dSeq a1 d1 i = _ at htotal
  rw [htotal] at hsplit
  have ha2 : (aSeq a1 d1 2 : ℤ) ≤ 3 := by
    have : aSeq a1 d1 2 ≤ 3 := aSeq_succ_le_two_mul a1 d1 (n := 1) le_rfl
    omega
  -- the steps that do not go down climb by at most `2 * N` each
  have hP : ∑ i ∈ (Finset.Icc 3 N).filter (fun i => ¬ dSeq a1 d1 i < 0), dSeq a1 d1 i ≤
      (((Finset.Icc 3 N).filter (fun i => ¬ dSeq a1 d1 i < 0)).card : ℤ) * (2 * N) := by
    have h := Finset.sum_le_card_nsmul ((Finset.Icc 3 N).filter (fun i => ¬ dSeq a1 d1 i < 0))
      (dSeq a1 d1) (2 * (N : ℤ)) (by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_Icc] at hi
        have h1 := dSeq_eq_sub a1 d1 (n := i) (by omega)
        have h2 := aSeq_le_two_mul a1 d1 (n := i) (by omega)
        omega)
    rwa [nsmul_eq_mul] at h
  -- the steps that go down are distinct negative integers
  have hinj : Set.InjOn (dSeq a1 d1)
      ((Finset.Icc 3 N).filter (fun i => dSeq a1 d1 i < 0) : Finset ℕ) := by
    intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi hj
    exact dSeq_injOn a1 d1 (show 1 ≤ i by omega) (show 1 ≤ j by omega) h
  have hQ := sum_neg_le (((Finset.Icc 3 N).filter (fun i => dSeq a1 d1 i < 0)).image (dSeq a1 d1))
    (by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      exact (Finset.mem_filter.1 hi).2)
  rw [Finset.sum_image hinj, Finset.card_image_of_injOn hinj] at hQ
  have hpc : (((Finset.Icc 3 N).filter (fun i => ¬ dSeq a1 d1 i < 0)).card : ℤ) =
      (N : ℤ) - 2 - (((Finset.Icc 3 N).filter (fun i => dSeq a1 d1 i < 0)).card : ℤ) := by
    omega
  rw [hpc] at hP
  have hN0 : (0 : ℤ) ≤ aSeq a1 d1 N := Int.natCast_nonneg _
  linarith

/-- At least one sixth of a sufficiently long prefix consists of ascents. -/
theorem drops_lt (a : ℕ) (d : ℤ) {r : ℕ} (hr : 5 ≤ r) :
    ((Icc 3 (6 * r + 2)).filter (fun i => dSeq a d i < 0)).card < 5 * r := by
  have h := late_drops a d (N := 6 * r + 2) (by omega)
  generalize ((Icc 3 (6 * r + 2)).filter (fun i => dSeq a d i < 0)).card = q at h ⊢
  by_contra! hq
  have hq' : 5 * (r : ℤ) ≤ q := by omega
  have hr' : (5 : ℤ) ≤ r := by omega
  push_cast at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ (r : ℤ) + 2 by omega),
    mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ (q : ℤ) + 5 * r + 1 by omega),
    mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ 24 * (r : ℤ) + 8 by omega)]

theorem uniform_visit (a : ℕ) (d : ℤ) {v : ℕ} (hv : 1 ≤ v) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 12 * v + 33 ∧ aSeq a d n = v := by
  let r := 2 * v + 5
  let N := 6 * r + 2
  by_contra hbad
  have h := neg_steps_of_unvisited a d hv (N := N)
    (fun n hn hne he => hbad ⟨n, hn, by unfold N r at hne; omega, he⟩)
  have hs : ((Icc 2 N).filter (fun i => dSeq a d i < 0)) ⊆
      insert 2 ((Icc 3 N).filter (fun i => dSeq a d i < 0)) := by
    intro i hi
    simp only [mem_filter, mem_Icc, mem_insert] at hi ⊢
    by_cases h2 : i = 2
    · exact Or.inl h2
    · exact Or.inr ⟨⟨by omega, hi.1.2⟩, hi.2⟩
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  have hd : ((Icc 3 N).filter (fun i => dSeq a d i < 0)).card < 5 * r :=
    drops_lt a d (by unfold r; omega)
  unfold N r at *
  omega

/-- Reserve a supply of small landing values for ascents, disjoint from every descent target. -/
theorem early_targets (a : ℕ) (d : ℤ) {r : ℕ} (hr : 5 ≤ r) :
    ∃ S : Finset ℕ, S.card = r ∧ ∀ y ∈ S, 1 ≤ y ∧ y ≤ 12*r+3 ∧
      ∃ i : ℕ, 2 ≤ i ∧ aSeq a d i = y ∧ 0 ≤ dSeq a d i := by
  let I := Icc 3 (6 * r + 2)
  let P := I.filter (fun i => ¬ dSeq a d i < 0)
  have hp : r ≤ P.card := by
    have h := card_filter_add_card_filter_not (s := I) (fun i => dSeq a d i < 0)
    have hd := drops_lt a d hr
    unfold P I at *
    rw [Nat.card_Icc] at h
    omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hp
  have aux : ∀ i ∈ T, (3 ≤ i ∧ i ≤ 6*r+2) ∧ ¬ dSeq a d i < 0 := by
    intro i hi
    simpa only [P, I, mem_filter, mem_Icc] using hT hi
  refine ⟨T.image (aSeq a d), ?_, ?_⟩
  · rw [card_image_of_injOn, ht]
    exact fun i hi j hj e => aSeq_injOn a d
      (show 1 ≤ i from le_trans (by decide : 1 ≤ 3) (aux i hi).1.1)
      (show 1 ≤ j from le_trans (by decide : 1 ≤ 3) (aux j hj).1.1) e
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨hl, hu⟩, he⟩ := aux i hi
    have h2 := aSeq_le_two_mul a d (n := i) (by omega)
    have h1 := (aSeq_succ_mem a d (n := i-1) (by omega)).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h1
    exact ⟨h1, by omega, i, by omega, rfl, le_of_not_gt he⟩

/-- Minimal total weight of a set of positive integers. -/
theorem floor_sum (s : Finset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x t h ih =>
    have hx := hs x (mem_insert_self _ _)
    have ht : ∀ y ∈ t, 1 ≤ y := fun y hy => hs y (mem_insert_of_mem hy)
    have hnot : x ∉ t := fun hu => (lt_irrefl x) (h x hu)
    have hsub : t ⊆ Ico 1 x := fun y hy => mem_Ico.mpr ⟨ht y hy,h y hy⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    rw [sum_insert hnot, card_insert_of_notMem hnot]
    have he : t.card + 1 ≤ x := by omega
    nlinarith [ih ht]

theorem weight_total {N : ℕ} (hN : 1 ≤ N) :
    2 * (∑ x ∈ Icc 1 N, (N-x)) + N = N*N := by
  have e : Icc 1 N = Ico 1 (N+1) := by ext; simp
  rw [e, sum_Ico_reflect (fun i => i) 1 (show N+1 ≤ N+1 from le_rfl)]
  rw [Nat.add_sub_cancel, Nat.sub_self, Nat.Ico_zero_eq_range,
    mul_comm 2, sum_range_id_mul_two]
  nlinarith [Nat.sub_add_cancel hN]

/-- A downward step spends its source on a positive landing value and a
positive jump magnitude. Both lists have distinct entries. Including a
disjoint reserve S of early landing values forces an additional cross term. -/
theorem drop_cost (D S : Finset ℕ) (f : ℕ → ℕ) (N : ℕ)
    (hd : ∀ x ∈ D, 1 ≤ f x ∧ f x < x ∧ x ≤ N)
    (hf : Set.InjOn f D)
    (hg : Set.InjOn (fun x => x - f x) D)
    (hs : ∀ y ∈ S, 1 ≤ y) (hdis : Disjoint (D.image f) S) :
    4 * (∑ x ∈ D, (N-x)) + 2 * S.card * N ≤
      N*N + S.card*S.card + 4 * ∑ y ∈ S, y := by
  have h₁ := floor_sum (D.image f ∪ S) (by
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (hd x hx).1
    · exact hs y h)
  rw [card_union_of_disjoint hdis, card_image_of_injOn hf,
    sum_union hdis, sum_image hf] at h₁
  have h₂ := floor_sum (D.image (fun x => x - f x)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := hd x hx
    omega)
  rw [card_image_of_injOn hg, sum_image hg] at h₂
  have he : (∑ x ∈ D, (N-x)) + (∑ x ∈ D, f x) + (∑ x ∈ D, (x-f x)) =
      D.card*N := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ D, N := sum_congr rfl (fun x hx => by have := hd x hx; omega)
      _ = _ := by rw [sum_const, smul_eq_mul]
  have h₃ : 2 * (2 * D.card + S.card) * N ≤
      (2 * D.card + S.card)^2 + N^2 := by
    nlinarith [sq_nonneg ((2 * (D.card : ℤ) + S.card) - N)]
  nlinarith

theorem weight_cap (s : Finset ℕ) (N : ℕ) :
    (∑ x ∈ s, (N-x)) ≤ s.card * N := by
  simpa only [smul_eq_mul] using
    (sum_le_card_nsmul s (fun x => N-x) N (fun x _ => Nat.sub_le _ _))

/-- translate all but the left endpoint strip and the common part of G
and G+h into the complement. Translating down increases the weights. -/
theorem translate_weight {N h : ℕ} (G : Finset ℕ) (hG : G ⊆ Icc 1 N) :
    (∑ x ∈ G, (N-x)) ≤ (∑ x ∈ Icc 1 N \ G, (N-x)) +
      (h + (G.filter (fun x => h < x ∧ x-h ∈ G)).card) * N := by
  let B := G.filter (fun x => h < x)
  let C := B.filter (fun x => ¬x-h ∈ G)
  let L := G.filter (fun x => ¬ h < x)
  let P := G.filter (fun x => h < x ∧ x-h ∈ G)
  have hs : (∑ x ∈ B, (N-x)) + (∑ x ∈ L, (N-x)) = ∑ x ∈ G, (N-x) :=
    sum_filter_add_sum_filter_not G (fun x => h < x) (fun x => N-x)
  have he : (∑ x ∈ P, (N-x)) + (∑ x ∈ C, (N-x)) = ∑ x ∈ B, (N-x) := by
    have e : P = B.filter (fun x => x-h ∈ G) := by
      ext x
      simp only [P,B,mem_filter, and_assoc]
    rw [e]
    exact sum_filter_add_sum_filter_not B (fun x => x-h ∈ G) (fun x => N-x)
  have hL : L ⊆ Icc 1 h := by
    intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hG hx)).1, le_of_not_gt hu⟩
  have hc : L.card ≤ h := by
    simpa [Nat.card_Icc] using card_le_card hL
  have hd : (∑ x ∈ C, (N-x)) ≤ (∑ x ∈ Icc 1 N \ G, (N-x)) := by
    have key : ∀ x ∈ C, h < x ∧ x ≤ N ∧ x-h ∉ G := by
      intro x hx
      obtain ⟨hx,he'⟩ := mem_filter.mp hx
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      exact ⟨hx',(mem_Icc.mp (hG hx)).2,he'⟩
    have hinj : Set.InjOn (fun x => x-h) C := by
      intro x hx y hy e
      have := key x hx
      have := key y hy
      change x - h = y - h at e
      omega
    have hsub : C.image (fun x => x-h) ⊆ Icc 1 N \ G := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨h₁,h₂,h₃⟩ := key x hx
      exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h₃⟩
    calc
      _ ≤ ∑ x ∈ C, (N-(x-h)) := sum_le_sum (fun x hx => by omega)
      _ = ∑ y ∈ C.image (fun x => x-h), (N-y) := (sum_image hinj).symm
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hl := (weight_cap L N).trans (Nat.mul_le_mul_right N hc)
  change _ ≤ _ + (h + P.card) * N
  rw [add_mul]
  have hp := weight_cap P N
  omega

theorem many_collisions {N h r : ℕ} (hr : 0 < r) (hh : h ≤ r)
    (hN : N = 512*r) (G : Finset ℕ) (hG : G ⊆ Icc 1 N)
    (hbad : 4 * (∑ x ∈ Icc 1 N \ G, (N-x)) + 16*r*N ≤
      N*N + (8*r)*(8*r) + 4*(8*r)*(99*r) + 4*r*N) :
    r < (G.filter (fun x => h < x ∧ x-h ∈ G)).card := by
  have he := weight_total (N := N) (by omega)
  have hsub := sum_sdiff hG (f := fun x => N-x)
  have hs := translate_weight (h := h) G hG
  by_contra! hf
  have hmul := Nat.mul_le_mul_right N (add_le_add hh hf)
  rw [← hsub] at he
  generalize (∑ x ∈ G, (N-x)) = u at *
  generalize (∑ x ∈ Icc 1 N \ G, (N-x)) = v at *
  have m : u ≤ v + (r+r)*N := hs.trans (Nat.add_le_add_left hmul _)
  subst N
  nlinarith [Nat.mul_le_mul_left r hr]

/-- Only r different positive displacements of size at most r are available. -/
theorem slow_weight {N r : ℕ} (f : ℕ → ℕ)
    (hfix : ∀ x, 1 ≤ x → f x ≠ x)
    (hstep : ∀ i j, 1 ≤ i → 1 ≤ j → (f i : ℤ) - i = (f j : ℤ) - j → i = j) :
    (∑ x ∈ Icc 1 N \ ((Icc 1 N).filter (fun x => x + r < f x)), (N-x)) ≤
      (∑ x ∈ (Icc 1 N).filter (fun x => f x < x), (N-x)) + r*N := by
  let L := (Icc 1 N).filter (fun x => x < f x ∧ f x ≤ x+r)
  have he : ∀ x ∈ L, (1 ≤ x ∧ x ≤ N) ∧ x < f x ∧ f x ≤ x+r := by
    intro x hx
    simpa only [L, mem_filter, mem_Icc] using hx
  have hinj : Set.InjOn (fun x => f x - x) L := by
    intro x hx y hy e
    change f x - x = f y - y at e
    obtain ⟨⟨hlx,_⟩,hpx,_⟩ := he x hx
    obtain ⟨⟨hly,_⟩,hpy,_⟩ := he y hy
    exact hstep x y hlx hly (by omega)
  have hsub : L.image (fun x => f x - x) ⊆ Icc 1 r := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have := he x hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj,Nat.card_Icc] at hc
  have hd : Disjoint ((Icc 1 N).filter (fun x => f x < x)) L := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    exact (not_lt_of_ge (mem_filter.mp hx).2.le) (he x hx').2.1
  have hdecomp : Icc 1 N \ ((Icc 1 N).filter (fun x => x+r < f x)) =
      ((Icc 1 N).filter (fun x => f x < x)) ∪ L := by
    ext x
    simp only [L,mem_union,mem_sdiff,mem_filter,mem_Icc]
    by_cases h : 1 ≤ x
    · have := hfix x h
      omega
    · simp [h]
  rw [hdecomp, sum_union hd]
  exact Nat.add_le_add_left ((weight_cap L N).trans (Nat.mul_le_mul_right N (by omega))) _

theorem fast_complement (a : ℕ) (d : ℤ) (t : ℕ → ℕ)
    (ht : ∀ x : ℕ, 1 ≤ x → 1 ≤ t x ∧ aSeq a d (t x) = x)
    (f : ℕ → ℕ) (hf : ∀ x, f x = aSeq a d (t x + 1))
    {N r : ℕ} (hr : 0 < r) :
    4 * (∑ x ∈ Icc 1 N \ ((Icc 1 N).filter (fun x => x + r < f x)), (N-x)) +
      16*r*N ≤ N*N + (8*r)*(8*r) + 4*(8*r)*(99*r) + 4*r*N := by
  let D := (Icc 1 N).filter (fun x => f x < x)
  obtain ⟨S,hs,hS⟩ := early_targets a d (r := 8*r) (by omega)
  have hstep (x) (hx : 1 ≤ x) : dSeq a d (t x + 1) = (f x : ℤ) - x := by
    rw [dSeq_succ a d (ht x hx).1,(ht x hx).2,hf]
  have hin : ∀ x y, 1 ≤ x → 1 ≤ y → t x + 1 = t y + 1 → x = y := by
    intro x y hx hy e
    have h : t x = t y := by omega
    exact (ht x hx).2.symm.trans ((congrArg (aSeq a d) h).trans (ht y hy).2)
  have hdiff : ∀ i j, 1 ≤ i → 1 ≤ j → (f i : ℤ) - i = (f j : ℤ) - j → i = j := by
    intro i j hi hj e
    rw [← hstep i hi, ← hstep j hj] at e
    exact hin i j hi hj (dSeq_injOn a d (Nat.succ_pos _) (Nat.succ_pos _) e)
  have hfix : ∀ x, 1 ≤ x → f x ≠ x := by
    intro x hx e
    exact aSeq_ne_of_lt (ht x hx).1 (Nat.lt_succ_self (t x))
      ((ht x hx).2.trans (e.symm.trans (hf x)))
  have key (x : ℕ) (hx : x ∈ D) : (1 ≤ x ∧ x ≤ N) ∧ f x < x := by
    simpa only [D,mem_filter,mem_Icc] using hx
  have hc : 4 * (∑ x ∈ D, (N-x)) + 2*S.card*N ≤
      N*N + S.card*S.card + 4 * ∑ y ∈ S, y := by
    refine drop_cost D S f N ?_ ?_ ?_ (fun y hy => (hS y hy).1) ?_
    · intro x hx
      obtain ⟨⟨hl,hu⟩,hd⟩ := key x hx
      refine ⟨?_,hd,hu⟩
      rw [hf]
      exact (aSeq_succ_mem a d (ht x hl).1).1
    · intro x hx y hy e
      rw [hf,hf] at e
      exact hin x y (key _ hx).1.1 (key _ hy).1.1
        (aSeq_injOn a d (Nat.succ_pos _) (Nat.succ_pos _) e)
    · intro x hx y hy e
      change x - f x = y - f y at e
      have kx := key x hx
      have ky := key y hy
      exact hdiff x y kx.1.1 ky.1.1 (by omega)
    · refine disjoint_left.mpr ?_
      intro y hy hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      obtain ⟨i,hi,he,hd⟩ := (hS _ hz).2.2
      rw [hf] at he
      have heq := aSeq_injOn a d (show 1 ≤ i by omega) (Nat.succ_pos (t x)) he
      rw [heq,hstep x (key x hx).1.1] at hd
      have := key x hx
      omega
  have hu : (∑ y ∈ S, y) ≤ S.card * (99*r) := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul S (fun y => y) _ (fun y hy => by
      have := (hS y hy).2.1
      omega)
  rw [hs] at hc hu
  have hw := slow_weight (N := N) (r := r) f hfix hdiff
  unfold D at hc
  nlinarith

/-- For each distance at most r there are more than r pairs of sources
at exactly that distance, both with next jump larger than r. Uniform
over the two starting parameters, including an arbitrary signed seed. -/
theorem fast_pairs (a : ℕ) (d : ℤ) {h r : ℕ} (hh : 1 ≤ h) (hr : h ≤ r) :
    ∃ P : Finset ℕ, r < P.card ∧ ∀ y ∈ P, h < y ∧ y ≤ 512*r ∧
      ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ i ≤ 6144*r+33 ∧ j ≤ 6144*r+33 ∧
        aSeq a d i = y-h ∧ aSeq a d j = y ∧
        y-h + r < aSeq a d (i+1) ∧ y+r < aSeq a d (j+1) := by
  have hsel : ∀ x : ℕ, ∃ n : ℕ, 1 ≤ x →
      1 ≤ n ∧ n ≤ 12*x+33 ∧ aSeq a d n = x := by
    intro x
    by_cases h : 1 ≤ x
    · obtain ⟨n, hn⟩ := uniform_visit a d h
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun hx => (h hx).elim⟩
  choose t ht using hsel
  let f := fun x => aSeq a d (t x + 1)
  let G := (Icc 1 (512*r)).filter (fun x => x + r < f x)
  have hb := fast_complement a d t (fun x hx => ⟨(ht x hx).1,(ht x hx).2.2⟩)
    f (fun _ => rfl) (N := 512*r) (r := r) (by omega)
  have hc := many_collisions (by omega : 0 < r) hr rfl G (filter_subset _ _) hb
  refine ⟨_, hc, ?_⟩
  intro y hy
  obtain ⟨hg,hy,hgy⟩ := mem_filter.mp hy
  obtain ⟨h1,h2⟩ := mem_filter.mp hg
  obtain ⟨h3,h4⟩ := mem_filter.mp hgy
  obtain ⟨h1a,h1b⟩ := mem_Icc.mp h1
  obtain ⟨h3a,h3b⟩ := mem_Icc.mp h3
  obtain ⟨hi,hi',ei⟩ := ht (y-h) h3a
  obtain ⟨hj,hj',ej⟩ := ht y h1a
  exact ⟨hy,h1b,t (y-h), t y,hi,hj,by omega,by omega,ei,ej,h4,h2⟩

/-- A later value lying below the immediate successor forces an earlier jump. -/
theorem earlier_difference {a : ℕ} {d : ℤ} {i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : 1 ≤ aSeq a d j) (hskip : aSeq a d j < aSeq a d (i+1)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ i ∧ dSeq a d k = (aSeq a d j : ℤ) - aSeq a d i := by
  rcases blocked_of_lt hi hj hskip with ⟨k,hk,hk',ek⟩|H
  · exact (aSeq_ne_of_lt hk (show k < j by omega) ek).elim
  · exact H

/-- Every positive magnitude occurs with at least one of its signs. -/
theorem absolute_coverage (a : ℕ) (d : ℤ) {h : ℕ} (hh : 1 ≤ h) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6144*h+33 ∧
      (dSeq a d k = (h : ℤ) ∨ dSeq a d k = -(h : ℤ)) := by
  obtain ⟨P,hP,hp⟩ := fast_pairs a d hh (le_refl h)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨hyh,_,i,j,hi,hj,hi',hj',ei,ej,si,sj⟩ := hp y hy
  rcases lt_trichotomy i j with hij | hij | hij
  · obtain ⟨k,hk,hk',e⟩ := earlier_difference (a := a) (d := d) hi hij (by omega) (by omega)
    exact ⟨k,hk,by omega,Or.inl (by omega)⟩
  · subst j
    omega
  · obtain ⟨k,hk,hk',e⟩ := earlier_difference (a := a) (d := d) hj hij (by omega) (by omega)
    exact ⟨k,hk,by omega,Or.inr (by omega)⟩

/-- Count ordered pairs of ascent sources at a given positive distance.
The lower value always goes in the first coordinate. The order of the
time indices records which value occurred first. -/
theorem all_pairs {a : ℕ} {d : ℤ} {h r N : ℕ} (hh : 1 ≤ h) (hr : h ≤ r)
    (hN : 6144*r+33 ≤ N) (P : Finset (ℕ × ℕ))
    (hp : ∀ i j : ℕ, (i,j) ∈ P ↔
      (1 ≤ i ∧ i ≤ N ∧ aSeq a d i < aSeq a d (i+1)) ∧
      (1 ≤ j ∧ j ≤ N ∧ aSeq a d j < aSeq a d (j+1)) ∧
      aSeq a d i + h = aSeq a d j) :
    r < P.card := by
  obtain ⟨S,hs,hS⟩ := fast_pairs a d hh hr
  refine hs.trans_le (card_le_card_of_surjOn (fun p : ℕ × ℕ => aSeq a d p.2) ?_)
  intro y hy
  obtain ⟨hyh,_,i,j,hi,hj,hi',hj',ei,ej,si,sj⟩ := hS y hy
  refine ⟨(i,j), (hp i j).mpr ?_,ej⟩
  exact ⟨⟨hi, by omega, by omega⟩,⟨hj, by omega, by omega⟩,by omega⟩

/-- If +h were missing, each lower-first pair would have to begin with
a different positive jump of size strictly less than h. -/
theorem lower_cap {a : ℕ} {d : ℤ} {h N : ℕ} (hh : 1 ≤ h)
    (hmiss : ∀ k, 1 ≤ k → dSeq a d k ≠ (h : ℤ))
    (P : Finset (ℕ × ℕ))
    (hp : ∀ i j : ℕ, (i,j) ∈ P ↔
      (1 ≤ i ∧ i ≤ N ∧ aSeq a d i < aSeq a d (i+1)) ∧
      (1 ≤ j ∧ j ≤ N ∧ aSeq a d j < aSeq a d (j+1)) ∧
      aSeq a d i + h = aSeq a d j) :
    (P.filter (fun p => p.1 < p.2)).card < h := by
  let F := P.filter (fun p => p.1 < p.2)
  have cap : ∀ p ∈ F, 0 < dSeq a d (p.1+1) ∧ dSeq a d (p.1+1) < (h : ℤ) := by
    rintro ⟨i,j⟩ hmem
    obtain ⟨hij,lt⟩ := mem_filter.mp hmem
    obtain ⟨⟨hi,_,hii⟩,⟨hj,_,_⟩,he⟩ := (hp i j).mp hij
    change i < j at lt
    have hle : aSeq a d (i+1) ≤ aSeq a d j := by
      by_contra! h
      obtain ⟨k,hk,_,ek⟩ := earlier_difference hi lt (by omega) h
      exact hmiss k hk (by omega)
    have hn := hmiss (i+1) (by omega)
    have hd := dSeq_succ a d hi
    change 0 < dSeq a d (i+1) ∧ dSeq a d (i+1) < (h : ℤ)
    omega
  have hc : F.card ≤ (Ioo (0 : ℤ) (h : ℤ)).card := by
    refine card_le_card_of_injOn (fun p : ℕ × ℕ => dSeq a d (p.1+1))
      (fun p hmem => mem_Ioo.mpr (cap p hmem)) ?_
    rintro ⟨i,j⟩ hi ⟨k,l⟩ hk e
    obtain ⟨_,⟨hj,_,_⟩,he⟩ := (hp i j).mp (mem_filter.mp hi).1
    obtain ⟨_,⟨hl,_,_⟩,he'⟩ := (hp k l).mp (mem_filter.mp hk).1
    change dSeq a d (i+1) = dSeq a d (k+1) at e
    have e' := dSeq_injOn a d (Nat.succ_pos i) (Nat.succ_pos k) e
    have eik : i = k := by omega
    subst k
    have ejl := aSeq_injOn a d hj hl (show aSeq a d j = aSeq a d l by omega)
    exact Prod.ext rfl ejl
  rw [Int.card_Ioo] at hc
  change F.card < h
  omega

/-- A single upper-first pair forces -h by the time of its first ascent. -/
theorem upper_cap {a : ℕ} {d : ℤ} {h N : ℕ} (hh : 1 ≤ h)
    (hmiss : ∀ k, 1 ≤ k → dSeq a d k ≠ -(h : ℤ))
    (P : Finset (ℕ × ℕ))
    (hp : ∀ i j : ℕ, (i,j) ∈ P ↔
      (1 ≤ i ∧ i ≤ N ∧ aSeq a d i < aSeq a d (i+1)) ∧
      (1 ≤ j ∧ j ≤ N ∧ aSeq a d j < aSeq a d (j+1)) ∧
      aSeq a d i + h = aSeq a d j) :
    (P.filter (fun p => p.2 < p.1)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ hmem
  obtain ⟨hij,lt⟩ := mem_filter.mp hmem
  obtain ⟨⟨hi,_,_⟩,⟨hj,_,hjj⟩,he⟩ := (hp i j).mp hij
  change j < i at lt
  have hpos := (aSeq_succ_mem a d (n := i-1) (by omega)).1
  rw [Nat.sub_add_cancel hi] at hpos
  obtain ⟨k,hk,_,ek⟩ := earlier_difference hj lt hpos (by omega)
  exact hmiss k hk (by omega)

/-- Along arbitrarily long prefixes a positive fraction of the pairs
of ascent sources at distance h are visited lower first. -/
def H1 : Prop :=
  ∀ (a : ℕ) (d : ℤ), 0 ≤ d → ∀ h : ℕ, 1 ≤ h →
    ∃ C : ℕ, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    let I := (Icc 1 N).filter (fun i => aSeq a d i < aSeq a d (i+1))
    let P := (I ×ˢ I).filter (fun p => aSeq a d p.1 + h = aSeq a d p.2)
    P.card ≤ C * (P.filter (fun p => p.1 < p.2)).card

/-- Along arbitrarily long prefixes a positive fraction of the pairs
of ascent sources at distance h are visited upper first. -/
def H2 : Prop :=
  ∀ (a : ℕ) (d : ℤ), 0 ≤ d → ∀ h : ℕ, 1 ≤ h →
    ∃ C : ℕ, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    let I := (Icc 1 N).filter (fun i => aSeq a d i < aSeq a d (i+1))
    let P := (I ×ˢ I).filter (fun p => aSeq a d p.1 + h = aSeq a d p.2)
    P.card ≤ C * (P.filter (fun p => p.2 < p.1)).card

theorem get_positive (hf : H1) (a : ℕ) (d : ℤ) (hd : 0 ≤ d) {h : ℕ} (hh : 1 ≤ h) :
    ∃ k : ℕ, 1 ≤ k ∧ dSeq a d k = (h : ℤ) := by
  by_contra! hmiss
  obtain ⟨C,hC⟩ := hf a d hd h hh
  let r := h + C*h
  obtain ⟨N,hN,hc⟩ := hC (6144*r+33)
  let I := (Icc 1 N).filter (fun i => aSeq a d i < aSeq a d (i+1))
  let P := (I ×ˢ I).filter (fun p => aSeq a d p.1 + h = aSeq a d p.2)
  have hp : ∀ i j : ℕ, (i,j) ∈ P ↔
      (1 ≤ i ∧ i ≤ N ∧ aSeq a d i < aSeq a d (i+1)) ∧
      (1 ≤ j ∧ j ≤ N ∧ aSeq a d j < aSeq a d (j+1)) ∧
      aSeq a d i + h = aSeq a d j := by
    intro i j
    simp only [P,I,mem_filter,mem_product,mem_Icc,and_assoc]
  change P.card ≤ C * _ at hc
  have hmany := all_pairs hh (show h ≤ r by unfold r; omega) hN P hp
  have hcap := (lower_cap hh hmiss P hp).le
  have hc' := hc.trans (Nat.mul_le_mul_left C hcap)
  unfold r at hmany
  omega

theorem get_negative (hb : H2) (a : ℕ) (d : ℤ) (hd : 0 ≤ d) {h : ℕ} (hh : 1 ≤ h) :
    ∃ k : ℕ, 1 ≤ k ∧ dSeq a d k = -(h : ℤ) := by
  by_contra! hmiss
  obtain ⟨C,hC⟩ := hb a d hd h hh
  obtain ⟨N,hN,hc⟩ := hC (6144*h+33)
  let I := (Icc 1 N).filter (fun i => aSeq a d i < aSeq a d (i+1))
  let P := (I ×ˢ I).filter (fun p => aSeq a d p.1 + h = aSeq a d p.2)
  have hp : ∀ i j : ℕ, (i,j) ∈ P ↔
      (1 ≤ i ∧ i ≤ N ∧ aSeq a d i < aSeq a d (i+1)) ∧
      (1 ≤ j ∧ j ≤ N ∧ aSeq a d j < aSeq a d (j+1)) ∧
      aSeq a d i + h = aSeq a d j := by
    intro i j
    simp only [P,I,mem_filter,mem_product,mem_Icc,and_assoc]
  change P.card ≤ C * _ at hc
  have hmany := all_pairs hh (le_refl h) hN P hp
  change P.card ≤ C * (P.filter (fun p => p.2 < p.1)).card at hc
  rw [upper_cap hh hmiss P hp, Nat.mul_zero] at hc
  omega

theorem main : H1 → H2 → OMA.R_oeis_a257903_R1.H2 := by
  intro hf hb a d
  have both : ∀ z : ℤ, 0 ≤ d → z ≠ 0 → ∃ k : ℕ, 1 ≤ k ∧ dSeq a d k = z := by
    intro z hd hne
    by_cases hz : 0 < z
    · obtain ⟨k,hk,he⟩ := get_positive hf a d hd (h := z.toNat) (by omega)
      exact ⟨k,hk,by omega⟩
    · obtain ⟨k,hk,he⟩ := get_negative hb a d hd (h := (-z).toNat) (by omega)
      exact ⟨k,hk,by omega⟩
  constructor
  · intro hd z _
    by_cases hz : z = 0
    · exact ⟨1, (show 1 ≤ (1 : ℕ) from le_rfl), (dSeq_one a d).trans (hd.trans hz.symm)⟩
    · exact both z hd.ge hz
  · intro hd z hz
    exact both z hd.le hz

end OMA.R_oeis_a257903_R1_H2_R2
