import OMAReductions.R_oeis_a352629_R1_H2_R1

-- Step oeis-a352629.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a352629.R1.H2.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- Fermat's theorem on x ^ 2 + 2 y ^ 2 (Euler, Gauss): a prime p = 1 or 3 mod 8 is a ^ 2 + 2 b ^ 2.
-- Since -2 is a square t ^ 2 modulo p (ZMod.exists_sq_eq_neg_two_iff), Thue's lemma gives
-- a nonzero pair (a, b) with a = t b mod p and a ^ 2, b ^ 2 < p (p is not a square).
-- Then p divides a ^ 2 + 2 b ^ 2, which lies strictly between 0 and 3 p, so it equals p or 2 p.
-- In the second case a = 2 c is even and b ^ 2 + 2 c ^ 2 = p.

namespace OMA.TwoSqPrime

/-- Thue's lemma: a short nonzero vector on the line `a = t b` modulo `n`. -/
lemma thue {n : ℕ} (hn : 1 < n) (t : ZMod n) :
    ∃ a b : ℤ, (a : ZMod n) = t * b ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      |a| ≤ Nat.sqrt n ∧ |b| ≤ Nat.sqrt n := by
  have : NeZero n := ⟨by omega⟩
  set s := Nat.sqrt n with hs
  let f : Fin (s + 1) × Fin (s + 1) → ZMod n :=
    fun q => (q.1.val : ZMod n) - t * (q.2.val : ZMod n)
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt n
  obtain ⟨q, r, hqr, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨(q.1.val : ℤ) - r.1.val, (q.2.val : ℤ) - r.2.val, ?_, ?_, ?_, ?_⟩
  · simp only [f] at hf
    push_cast
    linear_combination hf
  · by_contra hc
    push Not at hc
    apply hqr
    have e1 : q.1.val = r.1.val := by omega
    have e2 : q.2.val = r.2.val := by omega
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · have := q.1.isLt
    have := r.1.isLt
    rw [abs_le]
    constructor <;> omega
  · have := q.2.isLt
    have := r.2.isLt
    rw [abs_le]
    constructor <;> omega

end OMA.TwoSqPrime

theorem OMA.solution : OMA.R_oeis_a352629_R1_H2_R1.H2 := by
  intro p hp h8
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  obtain ⟨a, b, hab, hne, ha, hb⟩ := OMA.TwoSqPrime.thue hp.one_lt t
  set s := Nat.sqrt p with hs
  have hss : s * s < p := by
    have h0 : s * s ≤ p := Nat.sqrt_le p
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rcases hp.eq_one_or_self_of_dvd s ⟨s, h.symm⟩ with h1 | h1
      · rw [h1] at h; exact hp.one_lt.ne' (by simpa using h.symm)
      · rw [h1] at h
        nlinarith [hp.one_lt]
  have hssz : ((s : ℤ)) ^ 2 < p := by exact_mod_cast (by nlinarith : s ^ 2 < p)
  have ha2 : a ^ 2 < p := by
    have := abs_le.mp ha
    nlinarith
  have hb2 : b ^ 2 < p := by
    have := abs_le.mp hb
    nlinarith
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this; nlinarith [sq_nonneg b]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this; nlinarith [sq_nonneg a]
  have hdvd : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab]
    linear_combination (-(b : ZMod p) ^ 2) * ht
  obtain ⟨k, hk⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk0 : 0 < k := by
    by_contra h; push Not at h; nlinarith
  have hk3 : k < 3 := by
    by_contra h; push Not at h; nlinarith
  interval_cases k
  · refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    linarith
  · have hae : Even a := by
      have h2 : Even (a ^ 2) := ⟨p - b ^ 2, by linarith⟩
      exact (Int.even_pow' two_ne_zero).mp h2
    obtain ⟨c, rfl⟩ := hae
    refine ⟨b.natAbs, c.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    linarith

