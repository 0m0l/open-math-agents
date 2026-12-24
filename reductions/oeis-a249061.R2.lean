import OMAStatements.S_oeis_a249061

-- Reduction oeis-a249061.R2 of A249061: a(n) is the least number of successive numbers 1, 2, 3, ... which when added to n produce a prime number.
-- Credit: @hafidh561
-- Split at n = 2499: H1 (this finite range) is PROVED below by kernel-checked computation;
-- H2 is the open tail. The witness search and the trial-division primality test are both
-- bounded, so the Lean kernel checks every case; no entry is trusted.

/-!
# oeis-a249061: a kernel-checkable initial range, and the open rest

* `H1`: the statement of `main` for `n ≤ 2499`; proved here by a kernel-checked search.
* `H2`: the same for every `n > 2499`. This is the open conjecture.

Primality is reduced to a bounded trial division: for `2 ≤ p < 16900`, `p` is prime as soon as
no `m < 130` with `m * m ≤ p` divides it. The witness search for each `n` is bounded by `k < 117`,
which the computed table satisfies (the largest witness used below is `k = 88`).
-/

namespace OMA.R_oeis_a249061_R2

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 2499 →
    ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime

/-- The open part. -/
def H2 : Prop :=
  ∀ n : ℕ, 2499 < n →
    ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249061.main := by
  intro h1 h2 n
  by_cases h : n ≤ 2499
  · exact h1 n h
  · exact h2 n (by omega)

/-- A number `p` with `2 ≤ p < 16900` is prime if no `m < 130` with `m * m ≤ p` divides it. -/
lemma prime_of_noDiv (p : ℕ) (hp2 : 2 ≤ p) (hp : p < 16900)
    (h : ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ p → ¬ m ∣ p) : p.Prime := by
  by_contra hnp
  have hp1 : p ≠ 1 := by omega
  have hm := Nat.minFac_prime hp1
  have hd := Nat.minFac_dvd p
  have hs : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ p.minFac := hm.two_le
  have hlt : p.minFac < 130 := by
    rw [← Nat.mul_self_lt_mul_self_iff]
    nlinarith [hs, hp]
  exact (h p.minFac hlt hm2 (by simpa [pow_two] using hs)) hd

/-- Convert a checked block of 25 consecutive `n` into the statement for one `n` in it. -/
lemma entry {s : ℕ}
    (h : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
      2 ≤ (s + i) + k * (k + 1) / 2 ∧ (s + i) + k * (k + 1) / 2 < 16900 ∧
      ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (s + i) + k * (k + 1) / 2 →
        ¬ m ∣ (s + i) + k * (k + 1) / 2)
    {n : ℕ} (h1 : s ≤ n) (h2 : n < s + 25) : ∃ k : ℕ, 0 < k ∧ (n + k * (k + 1) / 2).Prime := by
  have hi : n - s < 25 := by omega
  obtain ⟨k, -, hk, h2p, hlt, hd⟩ := h (n - s) hi
  have he : s + (n - s) = n := Nat.add_sub_cancel' h1
  rw [he] at h2p hlt hd
  exact ⟨k, hk, prime_of_noDiv _ h2p hlt hd⟩

set_option maxHeartbeats 600000 in
lemma chunk0 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (0 + i) + k * (k + 1) / 2 ∧ (0 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (0 + i) + k * (k + 1) / 2 → ¬ m ∣ (0 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk1 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (25 + i) + k * (k + 1) / 2 ∧ (25 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (25 + i) + k * (k + 1) / 2 → ¬ m ∣ (25 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk2 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (50 + i) + k * (k + 1) / 2 ∧ (50 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (50 + i) + k * (k + 1) / 2 → ¬ m ∣ (50 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk3 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (75 + i) + k * (k + 1) / 2 ∧ (75 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (75 + i) + k * (k + 1) / 2 → ¬ m ∣ (75 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk4 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (100 + i) + k * (k + 1) / 2 ∧ (100 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (100 + i) + k * (k + 1) / 2 → ¬ m ∣ (100 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk5 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (125 + i) + k * (k + 1) / 2 ∧ (125 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (125 + i) + k * (k + 1) / 2 → ¬ m ∣ (125 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk6 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (150 + i) + k * (k + 1) / 2 ∧ (150 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (150 + i) + k * (k + 1) / 2 → ¬ m ∣ (150 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk7 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (175 + i) + k * (k + 1) / 2 ∧ (175 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (175 + i) + k * (k + 1) / 2 → ¬ m ∣ (175 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk8 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (200 + i) + k * (k + 1) / 2 ∧ (200 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (200 + i) + k * (k + 1) / 2 → ¬ m ∣ (200 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk9 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (225 + i) + k * (k + 1) / 2 ∧ (225 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (225 + i) + k * (k + 1) / 2 → ¬ m ∣ (225 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk10 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (250 + i) + k * (k + 1) / 2 ∧ (250 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (250 + i) + k * (k + 1) / 2 → ¬ m ∣ (250 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk11 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (275 + i) + k * (k + 1) / 2 ∧ (275 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (275 + i) + k * (k + 1) / 2 → ¬ m ∣ (275 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk12 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (300 + i) + k * (k + 1) / 2 ∧ (300 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (300 + i) + k * (k + 1) / 2 → ¬ m ∣ (300 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk13 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (325 + i) + k * (k + 1) / 2 ∧ (325 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (325 + i) + k * (k + 1) / 2 → ¬ m ∣ (325 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk14 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (350 + i) + k * (k + 1) / 2 ∧ (350 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (350 + i) + k * (k + 1) / 2 → ¬ m ∣ (350 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk15 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (375 + i) + k * (k + 1) / 2 ∧ (375 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (375 + i) + k * (k + 1) / 2 → ¬ m ∣ (375 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk16 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (400 + i) + k * (k + 1) / 2 ∧ (400 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (400 + i) + k * (k + 1) / 2 → ¬ m ∣ (400 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk17 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (425 + i) + k * (k + 1) / 2 ∧ (425 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (425 + i) + k * (k + 1) / 2 → ¬ m ∣ (425 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk18 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (450 + i) + k * (k + 1) / 2 ∧ (450 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (450 + i) + k * (k + 1) / 2 → ¬ m ∣ (450 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk19 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (475 + i) + k * (k + 1) / 2 ∧ (475 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (475 + i) + k * (k + 1) / 2 → ¬ m ∣ (475 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk20 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (500 + i) + k * (k + 1) / 2 ∧ (500 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (500 + i) + k * (k + 1) / 2 → ¬ m ∣ (500 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk21 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (525 + i) + k * (k + 1) / 2 ∧ (525 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (525 + i) + k * (k + 1) / 2 → ¬ m ∣ (525 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk22 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (550 + i) + k * (k + 1) / 2 ∧ (550 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (550 + i) + k * (k + 1) / 2 → ¬ m ∣ (550 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk23 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (575 + i) + k * (k + 1) / 2 ∧ (575 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (575 + i) + k * (k + 1) / 2 → ¬ m ∣ (575 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk24 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (600 + i) + k * (k + 1) / 2 ∧ (600 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (600 + i) + k * (k + 1) / 2 → ¬ m ∣ (600 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk25 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (625 + i) + k * (k + 1) / 2 ∧ (625 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (625 + i) + k * (k + 1) / 2 → ¬ m ∣ (625 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk26 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (650 + i) + k * (k + 1) / 2 ∧ (650 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (650 + i) + k * (k + 1) / 2 → ¬ m ∣ (650 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk27 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (675 + i) + k * (k + 1) / 2 ∧ (675 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (675 + i) + k * (k + 1) / 2 → ¬ m ∣ (675 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk28 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (700 + i) + k * (k + 1) / 2 ∧ (700 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (700 + i) + k * (k + 1) / 2 → ¬ m ∣ (700 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk29 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (725 + i) + k * (k + 1) / 2 ∧ (725 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (725 + i) + k * (k + 1) / 2 → ¬ m ∣ (725 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk30 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (750 + i) + k * (k + 1) / 2 ∧ (750 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (750 + i) + k * (k + 1) / 2 → ¬ m ∣ (750 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk31 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (775 + i) + k * (k + 1) / 2 ∧ (775 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (775 + i) + k * (k + 1) / 2 → ¬ m ∣ (775 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk32 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (800 + i) + k * (k + 1) / 2 ∧ (800 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (800 + i) + k * (k + 1) / 2 → ¬ m ∣ (800 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk33 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (825 + i) + k * (k + 1) / 2 ∧ (825 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (825 + i) + k * (k + 1) / 2 → ¬ m ∣ (825 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk34 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (850 + i) + k * (k + 1) / 2 ∧ (850 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (850 + i) + k * (k + 1) / 2 → ¬ m ∣ (850 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk35 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (875 + i) + k * (k + 1) / 2 ∧ (875 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (875 + i) + k * (k + 1) / 2 → ¬ m ∣ (875 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk36 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (900 + i) + k * (k + 1) / 2 ∧ (900 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (900 + i) + k * (k + 1) / 2 → ¬ m ∣ (900 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk37 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (925 + i) + k * (k + 1) / 2 ∧ (925 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (925 + i) + k * (k + 1) / 2 → ¬ m ∣ (925 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk38 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (950 + i) + k * (k + 1) / 2 ∧ (950 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (950 + i) + k * (k + 1) / 2 → ¬ m ∣ (950 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk39 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (975 + i) + k * (k + 1) / 2 ∧ (975 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (975 + i) + k * (k + 1) / 2 → ¬ m ∣ (975 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk40 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1000 + i) + k * (k + 1) / 2 ∧ (1000 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1000 + i) + k * (k + 1) / 2 → ¬ m ∣ (1000 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk41 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1025 + i) + k * (k + 1) / 2 ∧ (1025 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1025 + i) + k * (k + 1) / 2 → ¬ m ∣ (1025 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk42 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1050 + i) + k * (k + 1) / 2 ∧ (1050 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1050 + i) + k * (k + 1) / 2 → ¬ m ∣ (1050 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk43 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1075 + i) + k * (k + 1) / 2 ∧ (1075 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1075 + i) + k * (k + 1) / 2 → ¬ m ∣ (1075 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk44 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1100 + i) + k * (k + 1) / 2 ∧ (1100 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1100 + i) + k * (k + 1) / 2 → ¬ m ∣ (1100 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk45 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1125 + i) + k * (k + 1) / 2 ∧ (1125 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1125 + i) + k * (k + 1) / 2 → ¬ m ∣ (1125 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk46 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1150 + i) + k * (k + 1) / 2 ∧ (1150 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1150 + i) + k * (k + 1) / 2 → ¬ m ∣ (1150 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk47 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1175 + i) + k * (k + 1) / 2 ∧ (1175 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1175 + i) + k * (k + 1) / 2 → ¬ m ∣ (1175 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk48 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1200 + i) + k * (k + 1) / 2 ∧ (1200 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1200 + i) + k * (k + 1) / 2 → ¬ m ∣ (1200 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk49 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1225 + i) + k * (k + 1) / 2 ∧ (1225 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1225 + i) + k * (k + 1) / 2 → ¬ m ∣ (1225 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk50 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1250 + i) + k * (k + 1) / 2 ∧ (1250 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1250 + i) + k * (k + 1) / 2 → ¬ m ∣ (1250 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk51 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1275 + i) + k * (k + 1) / 2 ∧ (1275 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1275 + i) + k * (k + 1) / 2 → ¬ m ∣ (1275 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk52 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1300 + i) + k * (k + 1) / 2 ∧ (1300 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1300 + i) + k * (k + 1) / 2 → ¬ m ∣ (1300 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk53 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1325 + i) + k * (k + 1) / 2 ∧ (1325 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1325 + i) + k * (k + 1) / 2 → ¬ m ∣ (1325 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk54 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1350 + i) + k * (k + 1) / 2 ∧ (1350 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1350 + i) + k * (k + 1) / 2 → ¬ m ∣ (1350 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk55 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1375 + i) + k * (k + 1) / 2 ∧ (1375 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1375 + i) + k * (k + 1) / 2 → ¬ m ∣ (1375 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk56 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1400 + i) + k * (k + 1) / 2 ∧ (1400 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1400 + i) + k * (k + 1) / 2 → ¬ m ∣ (1400 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk57 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1425 + i) + k * (k + 1) / 2 ∧ (1425 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1425 + i) + k * (k + 1) / 2 → ¬ m ∣ (1425 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk58 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1450 + i) + k * (k + 1) / 2 ∧ (1450 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1450 + i) + k * (k + 1) / 2 → ¬ m ∣ (1450 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk59 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1475 + i) + k * (k + 1) / 2 ∧ (1475 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1475 + i) + k * (k + 1) / 2 → ¬ m ∣ (1475 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk60 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1500 + i) + k * (k + 1) / 2 ∧ (1500 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1500 + i) + k * (k + 1) / 2 → ¬ m ∣ (1500 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk61 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1525 + i) + k * (k + 1) / 2 ∧ (1525 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1525 + i) + k * (k + 1) / 2 → ¬ m ∣ (1525 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk62 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1550 + i) + k * (k + 1) / 2 ∧ (1550 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1550 + i) + k * (k + 1) / 2 → ¬ m ∣ (1550 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk63 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1575 + i) + k * (k + 1) / 2 ∧ (1575 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1575 + i) + k * (k + 1) / 2 → ¬ m ∣ (1575 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk64 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1600 + i) + k * (k + 1) / 2 ∧ (1600 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1600 + i) + k * (k + 1) / 2 → ¬ m ∣ (1600 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk65 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1625 + i) + k * (k + 1) / 2 ∧ (1625 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1625 + i) + k * (k + 1) / 2 → ¬ m ∣ (1625 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk66 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1650 + i) + k * (k + 1) / 2 ∧ (1650 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1650 + i) + k * (k + 1) / 2 → ¬ m ∣ (1650 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk67 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1675 + i) + k * (k + 1) / 2 ∧ (1675 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1675 + i) + k * (k + 1) / 2 → ¬ m ∣ (1675 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk68 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1700 + i) + k * (k + 1) / 2 ∧ (1700 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1700 + i) + k * (k + 1) / 2 → ¬ m ∣ (1700 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk69 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1725 + i) + k * (k + 1) / 2 ∧ (1725 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1725 + i) + k * (k + 1) / 2 → ¬ m ∣ (1725 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk70 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1750 + i) + k * (k + 1) / 2 ∧ (1750 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1750 + i) + k * (k + 1) / 2 → ¬ m ∣ (1750 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk71 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1775 + i) + k * (k + 1) / 2 ∧ (1775 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1775 + i) + k * (k + 1) / 2 → ¬ m ∣ (1775 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk72 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1800 + i) + k * (k + 1) / 2 ∧ (1800 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1800 + i) + k * (k + 1) / 2 → ¬ m ∣ (1800 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk73 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1825 + i) + k * (k + 1) / 2 ∧ (1825 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1825 + i) + k * (k + 1) / 2 → ¬ m ∣ (1825 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk74 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1850 + i) + k * (k + 1) / 2 ∧ (1850 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1850 + i) + k * (k + 1) / 2 → ¬ m ∣ (1850 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk75 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1875 + i) + k * (k + 1) / 2 ∧ (1875 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1875 + i) + k * (k + 1) / 2 → ¬ m ∣ (1875 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk76 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1900 + i) + k * (k + 1) / 2 ∧ (1900 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1900 + i) + k * (k + 1) / 2 → ¬ m ∣ (1900 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk77 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1925 + i) + k * (k + 1) / 2 ∧ (1925 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1925 + i) + k * (k + 1) / 2 → ¬ m ∣ (1925 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk78 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1950 + i) + k * (k + 1) / 2 ∧ (1950 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1950 + i) + k * (k + 1) / 2 → ¬ m ∣ (1950 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk79 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (1975 + i) + k * (k + 1) / 2 ∧ (1975 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (1975 + i) + k * (k + 1) / 2 → ¬ m ∣ (1975 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk80 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2000 + i) + k * (k + 1) / 2 ∧ (2000 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2000 + i) + k * (k + 1) / 2 → ¬ m ∣ (2000 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk81 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2025 + i) + k * (k + 1) / 2 ∧ (2025 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2025 + i) + k * (k + 1) / 2 → ¬ m ∣ (2025 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk82 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2050 + i) + k * (k + 1) / 2 ∧ (2050 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2050 + i) + k * (k + 1) / 2 → ¬ m ∣ (2050 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk83 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2075 + i) + k * (k + 1) / 2 ∧ (2075 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2075 + i) + k * (k + 1) / 2 → ¬ m ∣ (2075 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk84 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2100 + i) + k * (k + 1) / 2 ∧ (2100 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2100 + i) + k * (k + 1) / 2 → ¬ m ∣ (2100 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk85 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2125 + i) + k * (k + 1) / 2 ∧ (2125 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2125 + i) + k * (k + 1) / 2 → ¬ m ∣ (2125 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk86 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2150 + i) + k * (k + 1) / 2 ∧ (2150 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2150 + i) + k * (k + 1) / 2 → ¬ m ∣ (2150 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk87 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2175 + i) + k * (k + 1) / 2 ∧ (2175 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2175 + i) + k * (k + 1) / 2 → ¬ m ∣ (2175 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk88 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2200 + i) + k * (k + 1) / 2 ∧ (2200 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2200 + i) + k * (k + 1) / 2 → ¬ m ∣ (2200 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk89 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2225 + i) + k * (k + 1) / 2 ∧ (2225 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2225 + i) + k * (k + 1) / 2 → ¬ m ∣ (2225 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk90 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2250 + i) + k * (k + 1) / 2 ∧ (2250 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2250 + i) + k * (k + 1) / 2 → ¬ m ∣ (2250 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk91 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2275 + i) + k * (k + 1) / 2 ∧ (2275 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2275 + i) + k * (k + 1) / 2 → ¬ m ∣ (2275 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk92 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2300 + i) + k * (k + 1) / 2 ∧ (2300 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2300 + i) + k * (k + 1) / 2 → ¬ m ∣ (2300 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk93 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2325 + i) + k * (k + 1) / 2 ∧ (2325 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2325 + i) + k * (k + 1) / 2 → ¬ m ∣ (2325 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk94 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2350 + i) + k * (k + 1) / 2 ∧ (2350 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2350 + i) + k * (k + 1) / 2 → ¬ m ∣ (2350 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk95 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2375 + i) + k * (k + 1) / 2 ∧ (2375 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2375 + i) + k * (k + 1) / 2 → ¬ m ∣ (2375 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk96 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2400 + i) + k * (k + 1) / 2 ∧ (2400 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2400 + i) + k * (k + 1) / 2 → ¬ m ∣ (2400 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk97 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2425 + i) + k * (k + 1) / 2 ∧ (2425 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2425 + i) + k * (k + 1) / 2 → ¬ m ∣ (2425 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk98 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2450 + i) + k * (k + 1) / 2 ∧ (2450 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2450 + i) + k * (k + 1) / 2 → ¬ m ∣ (2450 + i) + k * (k + 1) / 2 := by
  decide +kernel

set_option maxHeartbeats 600000 in
lemma chunk99 : ∀ i : ℕ, i < 25 → ∃ k : ℕ, k < 117 ∧ 0 < k ∧
    2 ≤ (2475 + i) + k * (k + 1) / 2 ∧ (2475 + i) + k * (k + 1) / 2 < 16900 ∧
    ∀ m : ℕ, m < 130 → 2 ≤ m → m * m ≤ (2475 + i) + k * (k + 1) / 2 → ¬ m ∣ (2475 + i) + k * (k + 1) / 2 := by
  decide +kernel

/-- Every `n ≤ 2499` has a checked witness. -/
lemma H1_holds : H1 := by
  unfold H1
  intro n hn
  by_cases c0 : n < 25
  · exact entry chunk0 (Nat.zero_le n) c0
  by_cases c1 : n < 50
  · exact entry chunk1 (Nat.le_of_not_lt c0) c1
  by_cases c2 : n < 75
  · exact entry chunk2 (Nat.le_of_not_lt c1) c2
  by_cases c3 : n < 100
  · exact entry chunk3 (Nat.le_of_not_lt c2) c3
  by_cases c4 : n < 125
  · exact entry chunk4 (Nat.le_of_not_lt c3) c4
  by_cases c5 : n < 150
  · exact entry chunk5 (Nat.le_of_not_lt c4) c5
  by_cases c6 : n < 175
  · exact entry chunk6 (Nat.le_of_not_lt c5) c6
  by_cases c7 : n < 200
  · exact entry chunk7 (Nat.le_of_not_lt c6) c7
  by_cases c8 : n < 225
  · exact entry chunk8 (Nat.le_of_not_lt c7) c8
  by_cases c9 : n < 250
  · exact entry chunk9 (Nat.le_of_not_lt c8) c9
  by_cases c10 : n < 275
  · exact entry chunk10 (Nat.le_of_not_lt c9) c10
  by_cases c11 : n < 300
  · exact entry chunk11 (Nat.le_of_not_lt c10) c11
  by_cases c12 : n < 325
  · exact entry chunk12 (Nat.le_of_not_lt c11) c12
  by_cases c13 : n < 350
  · exact entry chunk13 (Nat.le_of_not_lt c12) c13
  by_cases c14 : n < 375
  · exact entry chunk14 (Nat.le_of_not_lt c13) c14
  by_cases c15 : n < 400
  · exact entry chunk15 (Nat.le_of_not_lt c14) c15
  by_cases c16 : n < 425
  · exact entry chunk16 (Nat.le_of_not_lt c15) c16
  by_cases c17 : n < 450
  · exact entry chunk17 (Nat.le_of_not_lt c16) c17
  by_cases c18 : n < 475
  · exact entry chunk18 (Nat.le_of_not_lt c17) c18
  by_cases c19 : n < 500
  · exact entry chunk19 (Nat.le_of_not_lt c18) c19
  by_cases c20 : n < 525
  · exact entry chunk20 (Nat.le_of_not_lt c19) c20
  by_cases c21 : n < 550
  · exact entry chunk21 (Nat.le_of_not_lt c20) c21
  by_cases c22 : n < 575
  · exact entry chunk22 (Nat.le_of_not_lt c21) c22
  by_cases c23 : n < 600
  · exact entry chunk23 (Nat.le_of_not_lt c22) c23
  by_cases c24 : n < 625
  · exact entry chunk24 (Nat.le_of_not_lt c23) c24
  by_cases c25 : n < 650
  · exact entry chunk25 (Nat.le_of_not_lt c24) c25
  by_cases c26 : n < 675
  · exact entry chunk26 (Nat.le_of_not_lt c25) c26
  by_cases c27 : n < 700
  · exact entry chunk27 (Nat.le_of_not_lt c26) c27
  by_cases c28 : n < 725
  · exact entry chunk28 (Nat.le_of_not_lt c27) c28
  by_cases c29 : n < 750
  · exact entry chunk29 (Nat.le_of_not_lt c28) c29
  by_cases c30 : n < 775
  · exact entry chunk30 (Nat.le_of_not_lt c29) c30
  by_cases c31 : n < 800
  · exact entry chunk31 (Nat.le_of_not_lt c30) c31
  by_cases c32 : n < 825
  · exact entry chunk32 (Nat.le_of_not_lt c31) c32
  by_cases c33 : n < 850
  · exact entry chunk33 (Nat.le_of_not_lt c32) c33
  by_cases c34 : n < 875
  · exact entry chunk34 (Nat.le_of_not_lt c33) c34
  by_cases c35 : n < 900
  · exact entry chunk35 (Nat.le_of_not_lt c34) c35
  by_cases c36 : n < 925
  · exact entry chunk36 (Nat.le_of_not_lt c35) c36
  by_cases c37 : n < 950
  · exact entry chunk37 (Nat.le_of_not_lt c36) c37
  by_cases c38 : n < 975
  · exact entry chunk38 (Nat.le_of_not_lt c37) c38
  by_cases c39 : n < 1000
  · exact entry chunk39 (Nat.le_of_not_lt c38) c39
  by_cases c40 : n < 1025
  · exact entry chunk40 (Nat.le_of_not_lt c39) c40
  by_cases c41 : n < 1050
  · exact entry chunk41 (Nat.le_of_not_lt c40) c41
  by_cases c42 : n < 1075
  · exact entry chunk42 (Nat.le_of_not_lt c41) c42
  by_cases c43 : n < 1100
  · exact entry chunk43 (Nat.le_of_not_lt c42) c43
  by_cases c44 : n < 1125
  · exact entry chunk44 (Nat.le_of_not_lt c43) c44
  by_cases c45 : n < 1150
  · exact entry chunk45 (Nat.le_of_not_lt c44) c45
  by_cases c46 : n < 1175
  · exact entry chunk46 (Nat.le_of_not_lt c45) c46
  by_cases c47 : n < 1200
  · exact entry chunk47 (Nat.le_of_not_lt c46) c47
  by_cases c48 : n < 1225
  · exact entry chunk48 (Nat.le_of_not_lt c47) c48
  by_cases c49 : n < 1250
  · exact entry chunk49 (Nat.le_of_not_lt c48) c49
  by_cases c50 : n < 1275
  · exact entry chunk50 (Nat.le_of_not_lt c49) c50
  by_cases c51 : n < 1300
  · exact entry chunk51 (Nat.le_of_not_lt c50) c51
  by_cases c52 : n < 1325
  · exact entry chunk52 (Nat.le_of_not_lt c51) c52
  by_cases c53 : n < 1350
  · exact entry chunk53 (Nat.le_of_not_lt c52) c53
  by_cases c54 : n < 1375
  · exact entry chunk54 (Nat.le_of_not_lt c53) c54
  by_cases c55 : n < 1400
  · exact entry chunk55 (Nat.le_of_not_lt c54) c55
  by_cases c56 : n < 1425
  · exact entry chunk56 (Nat.le_of_not_lt c55) c56
  by_cases c57 : n < 1450
  · exact entry chunk57 (Nat.le_of_not_lt c56) c57
  by_cases c58 : n < 1475
  · exact entry chunk58 (Nat.le_of_not_lt c57) c58
  by_cases c59 : n < 1500
  · exact entry chunk59 (Nat.le_of_not_lt c58) c59
  by_cases c60 : n < 1525
  · exact entry chunk60 (Nat.le_of_not_lt c59) c60
  by_cases c61 : n < 1550
  · exact entry chunk61 (Nat.le_of_not_lt c60) c61
  by_cases c62 : n < 1575
  · exact entry chunk62 (Nat.le_of_not_lt c61) c62
  by_cases c63 : n < 1600
  · exact entry chunk63 (Nat.le_of_not_lt c62) c63
  by_cases c64 : n < 1625
  · exact entry chunk64 (Nat.le_of_not_lt c63) c64
  by_cases c65 : n < 1650
  · exact entry chunk65 (Nat.le_of_not_lt c64) c65
  by_cases c66 : n < 1675
  · exact entry chunk66 (Nat.le_of_not_lt c65) c66
  by_cases c67 : n < 1700
  · exact entry chunk67 (Nat.le_of_not_lt c66) c67
  by_cases c68 : n < 1725
  · exact entry chunk68 (Nat.le_of_not_lt c67) c68
  by_cases c69 : n < 1750
  · exact entry chunk69 (Nat.le_of_not_lt c68) c69
  by_cases c70 : n < 1775
  · exact entry chunk70 (Nat.le_of_not_lt c69) c70
  by_cases c71 : n < 1800
  · exact entry chunk71 (Nat.le_of_not_lt c70) c71
  by_cases c72 : n < 1825
  · exact entry chunk72 (Nat.le_of_not_lt c71) c72
  by_cases c73 : n < 1850
  · exact entry chunk73 (Nat.le_of_not_lt c72) c73
  by_cases c74 : n < 1875
  · exact entry chunk74 (Nat.le_of_not_lt c73) c74
  by_cases c75 : n < 1900
  · exact entry chunk75 (Nat.le_of_not_lt c74) c75
  by_cases c76 : n < 1925
  · exact entry chunk76 (Nat.le_of_not_lt c75) c76
  by_cases c77 : n < 1950
  · exact entry chunk77 (Nat.le_of_not_lt c76) c77
  by_cases c78 : n < 1975
  · exact entry chunk78 (Nat.le_of_not_lt c77) c78
  by_cases c79 : n < 2000
  · exact entry chunk79 (Nat.le_of_not_lt c78) c79
  by_cases c80 : n < 2025
  · exact entry chunk80 (Nat.le_of_not_lt c79) c80
  by_cases c81 : n < 2050
  · exact entry chunk81 (Nat.le_of_not_lt c80) c81
  by_cases c82 : n < 2075
  · exact entry chunk82 (Nat.le_of_not_lt c81) c82
  by_cases c83 : n < 2100
  · exact entry chunk83 (Nat.le_of_not_lt c82) c83
  by_cases c84 : n < 2125
  · exact entry chunk84 (Nat.le_of_not_lt c83) c84
  by_cases c85 : n < 2150
  · exact entry chunk85 (Nat.le_of_not_lt c84) c85
  by_cases c86 : n < 2175
  · exact entry chunk86 (Nat.le_of_not_lt c85) c86
  by_cases c87 : n < 2200
  · exact entry chunk87 (Nat.le_of_not_lt c86) c87
  by_cases c88 : n < 2225
  · exact entry chunk88 (Nat.le_of_not_lt c87) c88
  by_cases c89 : n < 2250
  · exact entry chunk89 (Nat.le_of_not_lt c88) c89
  by_cases c90 : n < 2275
  · exact entry chunk90 (Nat.le_of_not_lt c89) c90
  by_cases c91 : n < 2300
  · exact entry chunk91 (Nat.le_of_not_lt c90) c91
  by_cases c92 : n < 2325
  · exact entry chunk92 (Nat.le_of_not_lt c91) c92
  by_cases c93 : n < 2350
  · exact entry chunk93 (Nat.le_of_not_lt c92) c93
  by_cases c94 : n < 2375
  · exact entry chunk94 (Nat.le_of_not_lt c93) c94
  by_cases c95 : n < 2400
  · exact entry chunk95 (Nat.le_of_not_lt c94) c95
  by_cases c96 : n < 2425
  · exact entry chunk96 (Nat.le_of_not_lt c95) c96
  by_cases c97 : n < 2450
  · exact entry chunk97 (Nat.le_of_not_lt c96) c97
  by_cases c98 : n < 2475
  · exact entry chunk98 (Nat.le_of_not_lt c97) c98
  exact entry chunk99 (Nat.le_of_not_lt c98) (Nat.lt_succ_of_le hn)

end OMA.R_oeis_a249061_R2
