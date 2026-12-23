import OMAStatements.S_oeis_a257938

-- Reduction oeis-a257938.R1 of A257938
-- Credit: @Qwert-ly

namespace OMA.R_oeis_a257938_R1

open Finset OMA.S_oeis_a257938

/-- Unrestricted prime values. No prime rank or modulus occurs here.
The output is positive automatically since its natural part has to be prime. -/
def H1 : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∀ B : ℕ, ∃ p q : ℕ, B < p ∧ p < q ∧
    p.Prime ∧ q.Prime ∧ (((p : ℤ) + m) * ((q : ℤ) + m) - m).toNat.Prime

/-- A collision bound along arbitrarily large cutoffs. Group all ordered solutions
p < q < r by the residues of their three prime ranks. The sum counts ordered
pairs of solutions with matching residues, including the diagonal.
Writing C for the population and d for the number of boxes, the allowed count
is C²/d + C²/d² + C. No box is singled out and an empty sample is allowed. -/
def H2 : Prop :=
  ∀ m : ℤ, m ≠ 0 → ∀ n : ℕ, 0 < n → ∀ L : ℕ, ∃ X ≥ L,
    ∃ s : Finset (ℕ × ℕ × ℕ),
      (∀ p q r : ℕ, (p, q, r) ∈ s ↔
        p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ r ≤ X ∧
        ((p : ℤ) + m) * ((q : ℤ) + m) = (r : ℤ) + m) ∧
      (let f := fun t : ℕ × ℕ × ℕ =>
         (Nat.primeCounting t.1 % n, Nat.primeCounting t.2.1 % n,
          Nat.primeCounting t.2.2 % n)
       let d := n ^ 3
       d ^ 2 * (∑ b ∈ s.image f, (s.filter (fun t => f t = b)).card ^ 2) ≤
         (d + 1) * s.card ^ 2 + d ^ 2 * s.card)

/-- A new triple above the previous cutoff is strictly ordered even for negative shifts. -/
lemma many (h : H1) (m : ℤ) (hm : m ≠ 0) (c : ℕ) :
    ∃ L : ℕ, ∃ T : Finset (ℕ × ℕ × ℕ), c ≤ T.card ∧
      ∀ p q r : ℕ, (p, q, r) ∈ T →
        p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ r ≤ L ∧
        ((p : ℤ) + m) * ((q : ℤ) + m) = (r : ℤ) + m := by
  induction c with
  | zero => exact ⟨0, ∅, le_rfl, by simp⟩
  | succ c ih =>
    obtain ⟨L, T, hc, hT⟩ := ih
    obtain ⟨p, q, hB, hpq, hp, hq, hr⟩ := h m hm (L + m.natAbs + 1)
    let r := (((p : ℤ) + m) * ((q : ℤ) + m) - m).toNat
    have hprod : (q : ℤ) < ((p : ℤ) + m) * ((q : ℤ) + m) - m := by
      have hpos := mul_pos (show 0 < (p : ℤ) + m - 1 by omega)
        (show 0 < (q : ℤ) + m by omega)
      linarith
    have hqr : q < r := by unfold r; omega
    have heq : ((p : ℤ) + m) * ((q : ℤ) + m) = (r : ℤ) + m := by
      unfold r
      omega
    have hfresh : (p, q, r) ∉ T := by
      intro ht
      have := (hT p q r ht).2.2.2.2.2.1
      omega
    refine ⟨r, insert (p, q, r) T, ?_, ?_⟩
    · rw [card_insert_of_notMem hfresh]
      exact Nat.succ_le_succ hc
    intro a b e ht
    rcases mem_insert.mp ht with hnew | hold
    · simp only [Prod.mk.injEq] at hnew
      obtain ⟨rfl, rfl, rfl⟩ := hnew
      exact ⟨hp, hq, hr, hpq, hqr, le_rfl, heq⟩
    obtain ⟨ha, hb, he, hab, hbe, heL, heq'⟩ := hT a b e hold
    exact ⟨ha, hb, he, hab, hbe, by omega, heq'⟩

lemma support_bound (s : Finset (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)) :
    s.card ^ 2 ≤ (s.image f).card * ∑ b ∈ s.image f, (s.filter (fun t => f t = b)).card ^ 2 := by
  have he : (∑ b ∈ s.image f, (s.filter (fun t => f t = b)).card) = s.card := by
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ hx => mem_image_of_mem f hx)]
  simpa only [he, Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := s.image f) (f := fun b => (s.filter (fun t => f t = b)).card))

/-- Missing even one box would force C² ≤ d³ C. -/
lemma coverage {C d E k : ℕ} (hC : d ^ 3 < C) (hcs : C ^ 2 ≤ k * E)
    (hE : d ^ 2 * E ≤ (d + 1) * C ^ 2 + d ^ 2 * C) : d ≤ k := by
  by_contra! hk
  have hgap : k * (d + 1) + 1 ≤ d ^ 2 := by
    nlinarith only [Nat.mul_le_mul_right (d + 1) (show k + 1 ≤ d from hk)]
  have hbad : d ^ 2 * C ^ 2 ≤ k * ((d + 1) * C ^ 2 + d ^ 2 * C) := calc
    _ ≤ d ^ 2 * (k * E) := Nat.mul_le_mul_left _ hcs
    _ = k * (d ^ 2 * E) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hE
  nlinarith only [hbad, Nat.mul_le_mul_right (C ^ 2) hgap,
    Nat.mul_le_mul_right (d ^ 2 * C) hk.le,
    Nat.mul_lt_mul_of_pos_right hC (show 0 < C by omega)]

/-- The two estimates actually force every prescribed residue triple. -/
lemma all_boxes (h1 : H1) (h2 : H2) (m : ℤ) (hm : m ≠ 0) (n : ℕ) (hn : 0 < n)
    {u v w : ℕ} (hu : u < n) (hv : v < n) (hw : w < n) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      ((p : ℤ) + m) * ((q : ℤ) + m) = (r : ℤ) + m ∧
      Nat.primeCounting p % n = u ∧ Nat.primeCounting q % n = v ∧ Nat.primeCounting r % n = w := by
  obtain ⟨L, T, hc, hT⟩ := many h1 m hm ((n ^ 3) ^ 3 + 1)
  obtain ⟨X, hX, s, hs, hE⟩ := h2 m hm n hn L
  have hsub : T ⊆ s := by
    rintro ⟨p, q, r⟩ ht
    obtain ⟨hp, hq, hr, hpq, hqr, hrL, he⟩ := hT p q r ht
    exact (hs p q r).mpr ⟨hp, hq, hr, hpq, hqr, hrL.trans hX, he⟩
  have hC : (n ^ 3) ^ 3 < s.card := hc.trans (card_le_card hsub)
  let f := fun t : ℕ × ℕ × ℕ =>
    (Nat.primeCounting t.1 % n, Nat.primeCounting t.2.1 % n, Nat.primeCounting t.2.2 % n)
  have hcard : n ^ 3 ≤ (s.image f).card := coverage hC (support_bound s f) hE
  have hfull : s.image f = range n ×ˢ range n ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨t, _, rfl⟩ := mem_image.mp hb
      simp only [f, mem_product, mem_range]
      exact ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ hn⟩
    · rw [card_product, card_range, card_product, card_range]
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hcard
  have hmem : (u, v, w) ∈ s.image f := by
    rw [hfull]
    simp only [mem_product, mem_range]
    exact ⟨hu, hv, hw⟩
  obtain ⟨⟨p, q, r⟩, ht, heq⟩ := mem_image.mp hmem
  obtain ⟨hp, hq, hr, hpq, hqr, _, he⟩ := (hs p q r).mp ht
  exact ⟨p, q, r, hp, hq, hr, hpq, hqr, he, by simpa only [f, Prod.mk.injEq] using heq⟩

lemma rank_inverse {p : ℕ} (hp : p.Prime) : prime (Nat.primeCounting p) = p := by
  unfold prime Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_succ, if_pos hp, Nat.add_sub_cancel, Nat.nth_count hp]

lemma from_zero {p n : ℕ} (hp : p.Prime) (hz : Nat.primeCounting p % n = 0) :
    ∃ a : ℕ, 1 ≤ a ∧ prime (a * n) = p := by
  obtain ⟨a, ha⟩ := Nat.dvd_of_mod_eq_zero hz
  rw [mul_comm] at ha
  refine ⟨a, ?_, by rw [← ha, rank_inverse hp]⟩
  by_contra! h
  rw [show a = 0 by omega, zero_mul] at ha
  exact (not_lt_of_ge (Nat.primeCounting_eq_zero_iff.mp ha)) (hp.one_lt)

lemma index_lt {a b n : ℕ} (hlt : prime (a * n) < prime (b * n)) : a < b := by
  by_contra! h
  have hh := Nat.sub_le_sub_right (Nat.mul_le_mul_right n h) 1
  exact (not_lt_of_ge ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hh)) hlt

lemma ordered (h1 : H1) (h2 : H2) (m : ℤ) (hm : m ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ i j k : ℕ, 0 < i ∧ i < j ∧ j < k ∧
      ((prime (i * n) : ℤ) + m) * ((prime (j * n) : ℤ) + m) = (prime (k * n) : ℤ) + m := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, he, hp0, hq0, hr0⟩ :=
    all_boxes h1 h2 m hm n hn hn hn hn
  obtain ⟨i, hi, ei⟩ := from_zero hp hp0
  obtain ⟨j, _, ej⟩ := from_zero hq hq0
  obtain ⟨k, _, ek⟩ := from_zero hr hr0
  exact ⟨i, j, k, hi, index_lt (n := n) (by rw [ei, ej]; exact hpq),
    index_lt (n := n) (by rw [ej, ek]; exact hqr), by rw [ei, ej, ek]; exact he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257938.main := by
  intro h1 h2
  constructor
  · intro n hn
    obtain ⟨i, j, k, hi, hij, hjk, he⟩ := ordered h1 h2 (-1) (by decide) n hn
    refine ⟨i, j, k, hi, hij, hjk, ?_⟩
    have lower (t : ℕ) : 1 ≤ prime t := (Nat.prime_nth_prime (t - 1)).one_lt.le
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sub (lower _), Nat.cast_mul, Nat.cast_sub (lower _), Nat.cast_sub (lower _)]
    simpa only [Nat.cast_one, sub_eq_add_neg] using he.symm
  · intro m hm n hn
    obtain ⟨i, j, k, hi, hij, hjk, he⟩ := ordered h1 h2 m hm n hn
    exact ⟨i, j, k, hi, by omega, by omega, hij.ne, (hij.trans hjk).ne, hjk.ne, he⟩

end OMA.R_oeis_a257938_R1
