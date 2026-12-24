import OMAStatements.S_oeis_a159578

-- Reduction oeis-a159578.R2 of A159578
-- Credit: @teamwong111

/-!
Write S for the sum of the first k primes. A divisor d of S in [k, 2k)
puts both d and S/d strictly below the first omitted prime. Thus a
squarefree d is useful unless S/d contains a square or shares a prime
with d. This gives three separate divisor sums, with no condition on
the largest prime factor of S in any hypothesis.

Use k = 2m so S is odd. Count pairs (m,d), retaining multiplicities even
when one sum has several divisors in the interval. For example, on
32768 ≤ m < 65536 the counts in H1, H2, H3 are 9131, 2064, 2037.
The estimates for arbitrarily large blocks remain conjectural.
-/

namespace OMA.R_oeis_a159578_R2

open OMA.S_oeis_a159578 Finset

/-- A lower bound for the short interval squarefree divisor sum on
arbitrarily large blocks. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, B < M ∧
    M < 5 * ∑ m ∈ Ico M (2 * M),
      ((Ico (2 * m) (4 * m)).filter fun d =>
        d ∣ primeSum (2 * m) ∧ Squarefree d).card

/-- An upper bound for divisors with a repeated prime in the quotient.
Here and in H3 we count even those d which are not squarefree. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ M : ℕ, B < M →
    10 * (∑ m ∈ Ico M (2 * M),
      ((Ico (2 * m) (4 * m)).filter fun d =>
        d ∣ primeSum (2 * m) ∧ ¬ Squarefree (primeSum (2 * m) / d)).card) ≤ M

/-- An upper bound for divisors sharing a prime with their quotient. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ M : ℕ, B < M →
    10 * (∑ m ∈ Ico M (2 * M),
      ((Ico (2 * m) (4 * m)).filter fun d =>
        d ∣ primeSum (2 * m) ∧ ¬ Nat.Coprime d (primeSum (2 * m) / d)).card) ≤ M

lemma product_lower (k : ℕ) : k < primeProduct k := by
  induction k with
  | zero => simp [primeProduct]
  | succ k ih =>
    have h : primeProduct k < primeProduct k * Nat.nth Nat.Prime k :=
      lt_mul_of_one_lt_right (Nat.zero_le k |>.trans_lt ih) (Nat.prime_nth_prime k).one_lt
    change k + 1 < ∏ i ∈ range (k + 1), Nat.nth Nat.Prime i
    rw [prod_range_succ]
    exact lt_of_le_of_lt ih h

lemma sum_dvd_of_small_factors (k : ℕ) (hs : Squarefree (primeSum k))
    (h : ∀ p : ℕ, p.Prime → p ∣ primeSum k → p < Nat.nth Nat.Prime k) :
    primeSum k ∣ primeProduct k := by
  have hpos : 0 < primeProduct k := (Nat.zero_le k).trans_lt (product_lower k)
  rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hpos.ne']
  intro p hp
  obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hi : Nat.count Nat.Prime p < k := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    rw [Nat.nth_count hp']
    exact h p hp' hd
  refine Nat.mem_primeFactors.mpr ⟨hp', ?_, hpos.ne'⟩
  have hdvd : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ∣ primeProduct k :=
    dvd_prod_of_mem (f := Nat.nth Nat.Prime) (mem_range.mpr hi)
  rwa [Nat.nth_count hp'] at hdvd

lemma omitted_prime_bound (k : ℕ) : 2 * k < Nat.nth Nat.Prime k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    have hp := (Nat.prime_nth_prime (k + 1)).eq_two_or_odd
    have hl := Nat.add_two_le_nth_prime (k + 1)
    omega

lemma sum_bound (k : ℕ) (hk : 0 < k) :
    primeSum k < k * Nat.nth Nat.Prime k := by
  calc
    primeSum k < ∑ _i ∈ range k, Nat.nth Nat.Prime k := by
      apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hk.ne')
      exact fun _ hi => Nat.nth_strictMono Nat.infinite_setOfPred_prime (mem_range.mp hi)
    _ = k * Nat.nth Nat.Prime k := by simp

/-- A squarefree sum with a divisor in the indicated range divides the primorial. -/
lemma dvd_of_interval_divisor {k d : ℕ} (hk : 0 < k) (hlo : k ≤ d) (hhi : d < 2 * k)
    (hd : d ∣ primeSum k) (hs : Squarefree (primeSum k)) :
    primeSum k ∣ primeProduct k := by
  have hdpos : 0 < d := hk.trans_le hlo
  have hq : primeSum k / d < Nat.nth Nat.Prime k := by
    apply (Nat.div_lt_iff_lt_mul hdpos).mpr
    rw [Nat.mul_comm]
    exact (sum_bound k hk).trans_le (Nat.mul_le_mul_right _ hlo)
  have hqpos : 0 < primeSum k / d := by
    apply Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd) hdpos
  apply sum_dvd_of_small_factors k hs
  intro p hp hpd
  have hmul : p ∣ d * (primeSum k / d) := by rwa [Nat.mul_div_cancel' hd]
  rcases hp.dvd_mul.mp hmul with h | h
  · exact (Nat.le_of_dvd hdpos h).trans_lt (hhi.trans (omitted_prime_bound k))
  · exact (Nat.le_of_dvd hqpos h).trans_lt hq

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a159578.main := by
  rintro h1 ⟨B₂, h2⟩ ⟨B₃, h3⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨M, hM, hcount⟩ := h1 (b + B₂ + B₃)
  specialize h2 M (by omega)
  specialize h3 M (by omega)
  let A (m : ℕ) := (Ico (2 * m) (4 * m)).filter fun d =>
    d ∣ primeSum (2 * m) ∧ Squarefree d
  let Q (m : ℕ) := (Ico (2 * m) (4 * m)).filter fun d =>
    d ∣ primeSum (2 * m) ∧ ¬ Squarefree (primeSum (2 * m) / d)
  let C (m : ℕ) := (Ico (2 * m) (4 * m)).filter fun d =>
    d ∣ primeSum (2 * m) ∧ ¬ Nat.Coprime d (primeSum (2 * m) / d)
  change M < 5 * ∑ m ∈ Ico M (2 * M), (A m).card at hcount
  change 10 * (∑ m ∈ Ico M (2 * M), (Q m).card) ≤ M at h2
  change 10 * (∑ m ∈ Ico M (2 * M), (C m).card) ≤ M at h3
  by_contra hnone
  have cover (m : ℕ) (hm : m ∈ Ico M (2 * M)) : A m ⊆ Q m ∪ C m := by
    intro d hmem
    obtain ⟨hr, hd, hs⟩ := mem_filter.mp hmem
    by_cases hq : Squarefree (primeSum (2 * m) / d)
    · by_cases hc : Nat.Coprime d (primeSum (2 * m) / d)
      · have hsf := Nat.squarefree_mul_iff.mpr ⟨hc, hs, hq⟩
        rw [Nat.mul_div_cancel' hd] at hsf
        have hmlo := (mem_Ico.mp hm).1
        obtain ⟨hl, hu⟩ := mem_Ico.mp hr
        have hk : 0 < 2 * m := by omega
        have hdiv := dvd_of_interval_divisor hk hl (by omega) hd hsf
        exact False.elim (hnone ⟨primeProduct (2 * m), ⟨2 * m, hk, rfl, hdiv⟩,
          lt_trans (by omega : b < 2 * m) (product_lower (2 * m))⟩)
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hr, hd, hc⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hr, hd, hq⟩))
  have hle : (∑ m ∈ Ico M (2 * M), (A m).card) ≤
      ∑ m ∈ Ico M (2 * M), ((Q m).card + (C m).card) :=
    sum_le_sum fun m hm => (card_le_card (cover m hm)).trans (card_union_le _ _)
  rw [sum_add_distrib] at hle
  omega

end OMA.R_oeis_a159578_R2
