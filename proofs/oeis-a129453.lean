import OMAStatements.S_oeis_a129453

/-!
Peter Bala's A129453 square-quotient conjecture. Statement #10068, first proof
#31633, and the pair count from #131361. For each prime power, the count of
multiples in the full interval is the sum of the two smaller counts plus a
carry. Kummer accounts for the carry, leaving an explicit even exponent.
-/

open scoped BigOperators
open OMA.S_oeis_a129453

lemma tuple_gcd_two {n : ℕ} (v : Fin 2 → Fin n) :
    tupleGCD v = Nat.gcd ((v 0).val + 1) ((v 1).val + 1) := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [tupleGCD, h, gcd_eq_nat_gcd]

lemma gcd_table_two (n : ℕ) :
    table 2 n = ∏ x : Fin n, ∏ y : Fin n, Nat.gcd (x.val+1) (y.val+1) := by
  unfold table
  simp_rw [tuple_gcd_two]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv (finTwoArrowEquiv (Fin n)) _ _ (fun _ => rfl)

lemma gcd_table_nonzero (n : ℕ) : table 2 n ≠ 0 := by
  rw [gcd_table_two]
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  apply Finset.prod_ne_zero_iff.mpr
  intro y hy
  exact Nat.gcd_ne_zero_left (Nat.succ_ne_zero x.val)


lemma gcd_sum_dvd_fin (n d : ℕ) :
    (∑ x : Fin n, if d ∣ x.val + 1 then 1 else 0) = n / d := by
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => if d ∣ x+1 then (1 : ℕ) else 0) n]
  simpa using Nat.card_multiples n d

lemma gcd_sum_pair_dvd (n d : ℕ) :
    (∑ x : Fin n, ∑ y : Fin n,
      if d ∣ x.val + 1 ∧ d ∣ y.val + 1 then 1 else 0) = (n / d)^2 := by
  rw [← gcd_sum_dvd_fin n d, pow_two, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [ite_and, mul_ite, ite_mul, one_mul, zero_mul, ite_self]

lemma gcd_factorization_sum {n p b : ℕ} (hp : p.Prime)
    (hb : Nat.log p n < b) (x y : Fin n) :
    (Nat.gcd (x.val+1) (y.val+1)).factorization p =
      ∑ i ∈ Finset.Ico 1 b,
        if p^i ∣ x.val+1 ∧ p^i ∣ y.val+1 then 1 else 0 := by
  have hpos : 0 < Nat.gcd (x.val+1) (y.val+1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have hle : Nat.gcd (x.val+1) (y.val+1) ≤ n :=
    (Nat.gcd_le_left _ (by omega)).trans (by omega)
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hpos
    (lt_of_le_of_lt hle (Nat.lt_pow_of_log_lt hp.one_lt hb))]
  simp [Nat.dvd_gcd_iff]

lemma gcd_table_factorization (n p b : ℕ) (hp : p.Prime)
    (hb : Nat.log p n < b) :
    (table 2 n).factorization p = ∑ i ∈ Finset.Ico 1 b, (n / p^i)^2 := by
  rw [gcd_table_two]
  rw [Nat.factorization_prod_apply]
  · simp_rw [Nat.factorization_prod_apply (fun y _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero _))]
    simp_rw [gcd_factorization_sum hp hb]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.Ico 1 b)]
    apply Finset.sum_congr rfl
    intro i hi
    exact gcd_sum_pair_dvd n (p^i)
  · intro x hx
    exact Finset.prod_ne_zero_iff.mpr (fun y _ => Nat.gcd_ne_zero_left (Nat.succ_ne_zero _))

private lemma square_ratio {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ∃ e : ℕ, a.factorization p = b.factorization p + 2 * e) :
    ∃ z : ℕ, a = b * z ^ 2 := by
  classical
  let s := (Finset.range (a + b + 1)).filter Nat.Prime
  let e (p : ℕ) := (a.factorization p - b.factorization p) / 2
  have expand (v : ℕ) (hv : v ≠ 0) (hv' : v < a+b+1) :
      v = ∏ p ∈ s, p ^ v.factorization p := by
    refine (Nat.prod_pow_prime_padicValNat v hv (a+b+1) hv').symm.trans ?_
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.factorization_def v (Finset.mem_filter.mp hp).2]
  refine ⟨∏ p ∈ s, p ^ e p, ?_⟩
  calc
    a = ∏ p ∈ s, p ^ a.factorization p := expand a ha (by omega)
    _ = ∏ p ∈ s, p ^ b.factorization p * (p ^ e p)^2 := by
      apply Finset.prod_congr rfl
      intro p hp
      obtain ⟨t, ht⟩ := h p (Finset.mem_filter.mp hp).2
      have he : e p = t := by dsimp [e]; omega
      rw [he, ht, pow_add, mul_comm 2 t, pow_mul]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_pow, ← expand b hb (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a129453.main := by
  intro n k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  have hc := (Nat.choose_pos (show k ≤ k+m by omega)).ne'
  apply square_ratio (gcd_table_nonzero _) (mul_ne_zero (mul_ne_zero (gcd_table_nonzero _) (gcd_table_nonzero _)) hc)
  intro p hp
  let b := Nat.log p (k+m) + 1
  have hlog : Nat.log p (k+m) < b := Nat.lt_succ_self _
  let I := Finset.Ico 1 b
  let carry (i : ℕ) : ℕ := if p^i ≤ k % p^i + m % p^i then 1 else 0
  let half (i : ℕ) := (k / p^i)*(m / p^i) + carry i*(k / p^i + m / p^i)
  have local_count (i : ℕ) :
      ((k+m)/p^i)^2 = (m/p^i)^2 + (k/p^i)^2 + carry i + 2 * half i := by
    rw [Nat.add_div (pow_pos hp.pos i)]
    dsimp [half, carry]
    split <;> ring
  refine ⟨∑ i ∈ I, half i, ?_⟩
  rw [Nat.factorization_mul (mul_ne_zero (gcd_table_nonzero _) (gcd_table_nonzero _)) hc,
    Nat.factorization_mul (gcd_table_nonzero _) (gcd_table_nonzero _)]
  simp only [Finsupp.add_apply]
  rw [gcd_table_factorization _ _ _ hp hlog,
    gcd_table_factorization _ _ b hp ((Nat.log_mono_right (Nat.le_add_left m k)).trans_lt hlog),
    gcd_table_factorization _ _ b hp ((Nat.log_mono_right (Nat.le_add_right k m)).trans_lt hlog),
    Nat.factorization_choose hp (by omega) hlog, Nat.add_sub_cancel_left]
  simpa [I, carry, Finset.sum_add_distrib, ← Finset.mul_sum] using
    Finset.sum_congr (s₁ := I) rfl (fun i _ => local_count i)
