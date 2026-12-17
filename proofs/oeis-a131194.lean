import OMAStatements.S_oeis_a131194
open OMA.S_oeis_a131194 Nat Finset

theorem u (N : ℕ) : ∃ q, N < q ∧ q.Prime ∧ ∀ d < 10, 3 ≤ (digits 10 q).count d := by
  obtain ⟨q, hN, hq, hmod⟩ := forall_exists_prime_gt_and_modEq N
    (q := 10 ^ 31) (a := 1234567890123456789012345678901) (by decide) (by decide)
  refine ⟨q, hN, hq, ?_⟩
  have hrem : q % 10 ^ 31 = 1234567890123456789012345678901 := by
    change q % 10 ^ 31 = 1234567890123456789012345678901 % 10 ^ 31 at hmod
    exact hmod.trans (by decide)
  have hds : digits 10 q = digits 10 1234567890123456789012345678901 ++ digits 10 (q / 10 ^ 31) := by
    rw [digits_append_digits (by decide), show (digits 10 1234567890123456789012345678901).length = 31 by decide,
      ← hrem, mod_add_div]
  intro d hd
  rw [hds, List.count_append]
  exact le_trans (by interval_cases d <;> decide) (le_add_right _ _)

lemma s (p : ℕ) : (∑ d ∈ range 10, (digits 10 p).count d) = (digits 10 p).length := by
  simpa only [Multiset.coe_count, Multiset.coe_card] using
    Multiset.sum_count_eq_card (s := range 10) (m := (digits 10 p : Multiset ℕ)) fun d hd =>
      mem_range.2 (digits_lt_base (by decide) (by simpa using hd))

lemma c (p q : ℕ) (hp : 100 ≤ p) (hq : ∀ d < 10, 3 ≤ (digits 10 q).count d) :
    3 ≤ commonDigitCount p q := by
  have hlen : 3 ≤ (digits 10 p).length := by
    have := (lt_digits_length_iff (b := 10) (k := 2) (by decide) p).2 (by simpa using hp)
    omega
  unfold commonDigitCount
  by_cases h : ∃ d ∈ range 10, 3 ≤ (digits 10 p).count d
  · obtain ⟨d, hd, hpd⟩ := h
    exact (le_min hpd (hq d (mem_range.1 hd))).trans (single_le_sum
      (f := fun d => min ((digits 10 p).count d) ((digits 10 q).count d)) (fun _ _ => zero_le _) hd)
  · push Not at h
    exact hlen.trans_eq ((s p).symm.trans (sum_congr rfl fun d hd =>
      (min_eq_left ((h d hd).le.trans (hq d (mem_range.1 hd)))).symm))

lemma t (seed i : ℕ) : term (nextPrime seed) i = term seed (i + 1) := by
  induction i <;> simp_all [term]

lemma r (q : ℕ) (hq : q.Prime) (hc : ∀ p, 100 ≤ p → 3 ≤ commonDigitCount p q) :
    ∀ d seed, q - seed = d → 100 ≤ seed → seed ≤ q → ∃ i, term seed i = q := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro seed hd hs hsq
    by_cases heq : seed = q
    · exact ⟨0, heq⟩
    have hmq : q ∈ {r | seed < r ∧ r.Prime ∧ 3 ≤ commonDigitCount seed r} := ⟨by omega, hq, hc seed hs⟩
    have hmem : nextPrime seed ∈ {r | seed < r ∧ r.Prime ∧ 3 ≤ commonDigitCount seed r} := sInf_mem ⟨q, hmq⟩
    have hn : nextPrime seed ≤ q := csInf_le' hmq
    have hl := hmem.1
    obtain ⟨i, hi⟩ := ih (q - nextPrime seed) (by omega) (nextPrime seed) rfl (by omega) hn
    exact ⟨i + 1, (t seed i).symm.trans hi⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a131194.main := by
  intro seed _ hseed
  obtain ⟨q, hb, hp, hcs⟩ := u (max seed 101)
  have R := r q hp fun p hp => c p q hp hcs
  obtain ⟨i, hi⟩ := R _ seed rfl hseed ((le_max_left seed 101).trans hb.le)
  obtain ⟨j, hj⟩ := R _ 101 rfl (by decide) ((le_max_right seed 101).trans hb.le)
  exact ⟨i, j, hi ▸ hp, hi.trans hj.symm⟩
