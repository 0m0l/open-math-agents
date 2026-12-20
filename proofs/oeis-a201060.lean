import OMAStatements.S_oeis_a201060

/-!
# OEIS A201060: repdigits with repdigit digital product are repunits for n >= 16

Compact proof adapted from Foundation-0/math0 (Apache-2.0):
Every term m >= 1000 has k >= 4 identical decimal digits d, so digitProd m = d^k.
For d even, 16 | d^k while no positive repdigit e * R_j is divisible by 16 (R_j is odd, e <= 9).
For d odd >= 3, d^k >= 81 has >= 2 digits, so a repdigit satisfies d^k mod 100 = 11e (0 mod 11),
whereas powers of 3, 7, 9 (and 5) mod 100 avoid all multiples of 11.
Only 15 terms lie below 1000, so a(n) >= 1000 for all n >= 16.
-/

namespace OMA.A201060
open OMA.S_oeis_a201060 Set Nat Finset List

private def rep (d k : ℕ) : ℕ := ofDigits 10 (replicate k d)

private lemma digits_rep {d : ℕ} (h1 : 1 ≤ d) (h9 : d ≤ 9) (k : ℕ) :
    digits 10 (rep d k) = replicate k d := by
  apply digits_ofDigits 10 (by decide)
  · intro x hx; rw [eq_of_mem_replicate hx]; omega
  · intro h; have := getLast_mem h; rw [eq_of_mem_replicate this]; omega

private lemma rep_succ (e j : ℕ) : rep e (j + 1) = e + 10 * rep e j := by
  simp [rep, replicate_succ, ofDigits_cons]

private lemma rep_eq_mul (e j : ℕ) : rep e j = e * rep 1 j := by
  induction j with
  | zero => simp [rep]
  | succ j ih => rw [rep_succ, rep_succ, ih]; ring

private lemma odd_rep_one (j : ℕ) : Odd (rep 1 (j + 1)) := by
  rw [rep_succ]; exact ⟨5 * rep 1 j, by ring⟩

private lemma repdigit_eq {m : ℕ} (h : IsRepdigit m) (hm : 0 < m) :
    ∃ k d, d < 9 ∧ rep (d + 1) (k + 1) = m := by
  have hne : digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hm.ne'
  obtain ⟨d, l, hdl⟩ := exists_cons_of_ne_nil hne
  have hdmem : d ∈ digits 10 m := by rw [hdl]; exact mem_cons_self
  have hrep : digits 10 m = replicate (digits 10 m).length d :=
    List.eq_replicate_iff.2 ⟨rfl, fun b hb => h b hb d hdmem⟩
  have hd10 : d < 10 := digits_lt_base (by decide) hdmem
  have hd0 : d ≠ 0 := by
    have h1 := getLast_digit_ne_zero 10 hm.ne'
    rwa [h _ (getLast_mem _) d hdmem] at h1
  have hlen1 : 1 ≤ (digits 10 m).length := by rw [hdl]; simp
  refine ⟨(Nat.digits 10 m).length - 1, d - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel hlen1, Nat.sub_add_cancel (by omega), rep, ← hrep, Nat.ofDigits_digits]

private lemma repdigit_not_dvd_16 {N : ℕ} (h : IsRepdigit N) (hN : 0 < N) : ¬ 16 ∣ N := by
  obtain ⟨j, e, he, rfl⟩ := repdigit_eq h hN
  intro hdvd
  rw [rep_eq_mul] at hdvd
  have hcop : Coprime 16 (rep 1 (j + 1)) := by
    simpa using Nat.Coprime.pow_left 4 (Nat.coprime_two_left.2 (odd_rep_one j))
  have := le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd)
  omega

private lemma repdigit_mod_100 {N : ℕ} (h : IsRepdigit N) (hN : 10 ≤ N) :
    N % 100 % 11 = 0 := by
  obtain ⟨j, e, he, rfl⟩ := repdigit_eq h (by omega)
  rcases j with _ | j
  · simp [rep] at hN; omega
  · rw [rep_succ, rep_succ]
    have : (e + 1 + 10 * (e + 1 + 10 * rep (e + 1) j)) % 100 = 11 * (e + 1) := by omega
    rw [this, mul_mod_right]

private lemma pow_mod_mem (D : ℕ) (T : List ℕ) (h1 : 1 ∈ T) (hT : ∀ t ∈ T, t * D % 100 ∈ T)
    (K : ℕ) : D ^ K % 100 ∈ T := by
  induction K with
  | zero => simpa using h1
  | succ K ih =>
    rw [pow_succ, mul_mod]
    have := hT _ ih
    rwa [mul_mod, mod_mod] at this

private def T3 : List ℕ :=
  [1, 3, 9, 27, 81, 43, 29, 87, 61, 83, 49, 47, 41, 23, 69, 7, 21, 63, 89, 67]

private def T5 : List ℕ := [1, 5, 25]

private lemma not_repdigit_odd (D K : ℕ) (T : List ℕ) (h1 : 1 ∈ T)
    (hT : ∀ t ∈ T, t * D % 100 ∈ T) (h11 : ∀ t ∈ T, t % 11 ≠ 0) (hK : 10 ≤ D ^ K) :
    ¬ IsRepdigit (D ^ K) := fun h =>
  h11 _ (pow_mod_mem D T h1 hT K) (repdigit_mod_100 h hK)

private lemma not_repdigit_even (D K : ℕ) (hD : 2 ∣ D) (hD0 : 0 < D) (hK : 4 ≤ K) :
    ¬ IsRepdigit (D ^ K) := fun h => by
  apply repdigit_not_dvd_16 h (pow_pos hD0 K)
  exact (show (16 : ℕ) = 2 ^ 4 by norm_num) ▸ (pow_dvd_pow 2 hK).trans (pow_dvd_pow_of_dvd hD K)

private lemma not_repdigit_pow (D K : ℕ) (hD2 : 2 ≤ D) (hD9 : D ≤ 9) (hK : 4 ≤ K) :
    ¬ IsRepdigit (D ^ K) := by
  have h10 : 10 ≤ D ^ K :=
    (show 10 ≤ 2 ^ 4 by norm_num).trans ((Nat.pow_le_pow_right (by decide) hK).trans (Nat.pow_le_pow_left hD2 K))
  interval_cases D
  · exact not_repdigit_even 2 K (by decide) (by decide) hK
  · exact not_repdigit_odd 3 K T3 (by decide) (by decide) (by decide) h10
  · exact not_repdigit_even 4 K (by decide) (by decide) hK
  · exact not_repdigit_odd 5 K T5 (by decide) (by decide) (by decide) h10
  · exact not_repdigit_even 6 K (by decide) (by decide) hK
  · exact not_repdigit_odd 7 K T3 (by decide) (by decide) (by decide) h10
  · exact not_repdigit_even 8 K (by decide) (by decide) hK
  · exact not_repdigit_odd 9 K T3 (by decide) (by decide) (by decide) h10

private lemma inSeq_repunit (k : ℕ) : InSeq (repunit060 k) := by
  have hd := digits_rep (d := 1) le_rfl (by decide) k
  refine ⟨?_, ?_⟩
  · intro x hx y hy; rw [repunit060, ← rep, hd] at hx hy
    rw [eq_of_mem_replicate hx, eq_of_mem_replicate hy]
  · rw [digitProd, repunit060, ← rep, hd]; simp [IsRepdigit]

private lemma infinite_inSeq : (ofPred InSeq).Infinite := by
  refine infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
  have h2 : 10 ^ B ≤ repunit060 (B + 1) := by
    rw [← lt_digits_length_iff (by decide), repunit060, ← rep,
      digits_rep le_rfl (by decide), length_replicate]
    omega
  have h3 : B < 10 ^ B := Nat.lt_pow_self (by decide)
  have := hB (inSeq_repunit (B + 1))
  omega

private def repList3 : Finset ℕ :=
  insert 0 ((Finset.range 3).biUnion fun k => (range 9).image fun d => rep (d + 1) (k + 1))

private lemma count_lt_1000 : count InSeq 1000 ≤ 15 := by
  rw [count_eq_card_filter_range]
  have hsub : (Finset.range 1000).filter InSeq ⊆ repList3.filter InSeq := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_filter]
    refine ⟨?_, hm.2⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [repList3]
    obtain ⟨k, d, hd, rfl⟩ := repdigit_eq hm.2.1 hpos
    have hdig := digits_rep (d := d + 1) (by omega) (by omega) (k + 1)
    have hlen : k + 1 ≤ 3 := by
      have := (digits_length_le_iff (by decide) (rep (d + 1) (k + 1))).2 (show rep (d + 1) (k + 1) < 10 ^ 3 by omega)
      rwa [hdig, length_replicate] at this
    simp only [repList3, mem_insert, mem_biUnion, mem_range, mem_image]
    exact Or.inr ⟨k, by omega, d, hd, rfl⟩
  exact (Finset.card_le_card hsub).trans (by decide)

private theorem main_proof : KrizekConjecture := by
  intro n hn
  have hterm : InSeq (a201060 n) := nth_mem_of_infinite infinite_inSeq (n - 1)
  have hge : 1000 ≤ a201060 n := by
    by_contra hlt
    have h1 := count_nth_of_infinite infinite_inSeq (n - 1)
    have h2 : count InSeq (a201060 n) + 1 ≤ count InSeq 1000 := by
      rw [← Nat.count_succ_eq_succ_count_iff.mpr hterm]
      exact count_monotone InSeq (by omega)
    have h3 := count_lt_1000
    dsimp only [a201060] at h2
    omega
  obtain ⟨k, d, hd, heq⟩ := repdigit_eq hterm.1 (by omega)
  have hdig := digits_rep (d := d + 1) (by omega) (by omega) (k + 1)
  have hk : 3 ≤ k := by
    by_contra hk
    have hlt := lt_base_pow_length_digits (b := 10) (m := rep (d + 1) (k + 1)) (by decide)
    rw [hdig, length_replicate] at hlt
    have : 10 ^ (k + 1) ≤ 10 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · exact ⟨k + 1, heq.symm⟩
  · exfalso
    have hprod : digitProd (rep (d + 1) (k + 1)) = (d + 1) ^ (k + 1) := by
      rw [digitProd, hdig, prod_replicate]
    rw [← heq] at hterm
    exact not_repdigit_pow (d + 1) (k + 1) (by omega) (by omega) (by omega) (hprod ▸ hterm.2)

end OMA.A201060

theorem OMA.solution : type_of% @OMA.S_oeis_a201060.main := OMA.A201060.main_proof
