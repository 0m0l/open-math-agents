import OMAStatements.S_oeis_a177356

/-!
Reduction R1 for A177356 (the rumor sequence conjecture).

`rumorSeq b n z0` starts at `z0` and satisfies `z (k+1) = b * z k % (k + 1 + n)`.
The target asks for a zero term for every `b > 1`, `n > 0` and every start `z0`.

Three parts, the first two proved here and the third left as the hypotheses:

* If `n < b`, the index `k = b - n` has modulus `k + n = b`, and `b` divides `b`, so `z k = 0`.
  (`rumorSeq_eq_zero_of_dvd` below; this covers all of `n < b` for every `b`.)
* The start may be reduced modulo `n + 1`: `z0 % (n + 1)` gives the same sequence from index `1`
  on (this is the observation in Dearden-Metzger, J. Integer Seq. 13 (2010) #10.1.6, Section 1,
  proved here as `rumorSeq_succ_eq`).  If `z0 % (n + 1) = 0` then `z 1 = 0`; otherwise the
  reduced start lies in `1..n`.
* Remaining cases `b <= n` and `0 < z0 <= n`, split by the base:
  `H1` is the case `b = 2`, which is OEIS A177356 itself (all published first-zero indices are
  of this shape), and `H2` is the case `3 <= b`, where the base parameter is free.
-/

namespace OMA.R_oeis_a177356_R1

open OMA.S_oeis_a177356

/-- A zero is forced whenever the current modulus divides `b`. -/
lemma rumorSeq_eq_zero_of_dvd (b n z0 k : ℕ) (hk : 0 < k) (h : k + n ∣ b) :
    rumorSeq b n z0 k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  show b * rumorSeq b n z0 j % (j + 1 + n) = 0
  exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h _)

/-- Replacing the start by its residue modulo `n + 1` leaves every term from index `1` on unchanged. -/
lemma rumorSeq_succ_eq (b n z0 k : ℕ) :
    rumorSeq b n z0 (k + 1) = rumorSeq b n (z0 % (n + 1)) (k + 1) := by
  induction k with
  | zero =>
    show b * z0 % (0 + 1 + n) = b * (z0 % (n + 1)) % (0 + 1 + n)
    rw [show 0 + 1 + n = n + 1 by omega]
    conv_lhs => rw [Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
  | succ k ih =>
    show b * rumorSeq b n z0 (k + 1) % (k + 1 + 1 + n)
        = b * rumorSeq b n (z0 % (n + 1)) (k + 1) % (k + 1 + 1 + n)
    rw [ih]

/-- The case `b = 2`: this is the statement behind OEIS A177356 (starts `1 <= z0 <= n`). -/
def H1 : Prop :=
  ∀ (n z0 : ℕ), 0 < z0 → z0 ≤ n → ∃ m : ℕ, rumorSeq 2 n z0 m = 0

/-- The case `3 <= b` with `b <= n` and starts `1 <= z0 <= n`. -/
def H2 : Prop :=
  ∀ (b n z0 : ℕ), 3 ≤ b → b ≤ n → 0 < z0 → z0 ≤ n →
    ∃ m : ℕ, rumorSeq b n z0 m = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a177356.main := by
  intro h1 h2 b n z0 hb hn
  by_cases hnb : n < b
  · refine ⟨b - n, rumorSeq_eq_zero_of_dvd b n z0 (b - n) (by omega) ?_⟩
    rw [Nat.sub_add_cancel (le_of_lt hnb)]
  · have hnb' : b ≤ n := by omega
    set z := z0 % (n + 1) with hz
    have hzlt : z < n + 1 := by rw [hz]; exact Nat.mod_lt _ (by omega)
    rcases Nat.eq_zero_or_pos z with hz0 | hzpos
    · refine ⟨1, ?_⟩
      show rumorSeq b n z0 (0 + 1) = 0
      rw [rumorSeq_succ_eq, ← hz, hz0]
      simp [rumorSeq]
    · have key : ∃ m : ℕ, rumorSeq b n z m = 0 := by
        by_cases hb2 : b = 2
        · obtain rfl : b = 2 := hb2
          exact h1 n z hzpos (by omega)
        · exact h2 b n z (by omega) hnb' hzpos (by omega)
      obtain ⟨m, hm⟩ := key
      cases m with
      | zero => exact absurd hm hzpos.ne'
      | succ k =>
        exact ⟨k + 1, by rw [rumorSeq_succ_eq, ← hz]; exact hm⟩

end OMA.R_oeis_a177356_R1
