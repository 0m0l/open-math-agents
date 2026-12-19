import OMAStatements.S_oeis_a363166

-- Shortening of #123673, building on #34465 (statement #16796).
-- Equal prefixes characterize pairs with small XOR, at any block size.
-- Hence the two larger heaps occupy the same dyadic band. See also
-- Stephen Morris's 2023 comment on Peter Rowlett's Bouton numbers article.
open OMA.S_oeis_a363166 Finset

private lemma block (x y k : ℕ) : x ^^^ y < 2^k ↔ x / 2^k = y / 2^k := by
  rw [← Nat.div_eq_zero_iff_lt (by positivity), Nat.xor_div_two_pow, Nat.xor_eq_zero_iff]

-- With every heap at least 2^k, discard the whole 2^k-block
-- containing z. The original problem is k = 0.
private lemma middles (z k : ℕ) (hz : z ≠ 0) :
    (range z).filter (fun y => 2^k ≤ y ^^^ z ∧ y ^^^ z < y) =
      Ico (2^z.log2) (z / 2^k * 2^k) := by
  have lo := Nat.log2_self_le hz
  have hi := Nat.lt_log2_self (n := z)
  have band (t : ℕ) (ht : t ≤ z) : t / 2^z.log2 = 1 ↔ 2^z.log2 ≤ t := by
    rw [pow_succ] at hi
    rw [Nat.div_eq_iff (by positivity)]
    omega
  ext y
  simp only [mem_filter, mem_range, mem_Ico]
  by_cases h : y < z
  · have := block y z z.log2
    rw [(band z le_rfl).2 lo, band y h.le] at this
    have := block y z k
    have := Nat.div_le_div_right (c := 2^k) h.le
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  · have := Nat.div_mul_le_self z (2^k)
    omega

private lemma count (z : ℕ) (hz : z ≠ 0) : largestHeapCount z + 2^z.log2 = z := by
  have := middles z 0 hz
  simp only [pow_zero, Nat.div_one, mul_one, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero] at this
  rw [largestHeapCount, this, Nat.card_Ico, Nat.sub_add_cancel (Nat.log2_self_le hz)]

theorem OMA.solution : type_of% @OMA.S_oeis_a363166.main := by
  intro n hn
  apply Nat.eq_sub_of_add_eq
  rw [bouton, a063915, Nat.sub_add_cancel hn, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h : i + 1 ≠ 0 := by omega
  rw [firstCumulative,
    show (range (i + 1)).filter (fun j => 2^(j + 1) ≤ i + 1) = range (i + 1).log2 from ?_]
  · have := geom_sum_mul_add (1 : ℕ) (i + 1).log2
    simp at this
    have := count (i + 1) h
    omega
  · ext j
    simp only [mem_filter, mem_range, ← Nat.le_log2 h]
    have := Nat.log2_le_self (i + 1)
    omega
