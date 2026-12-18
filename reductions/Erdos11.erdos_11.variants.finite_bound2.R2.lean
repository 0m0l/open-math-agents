import FormalConjectures.ErdosProblems.«11»

-- Reduction Erdos11.erdos_11.variants.finite_bound2.R2 of Erdős Problem 11 — finite bound2
-- Extends the verified finite range of the merged reduction
--   reductions/Erdos11.erdos_11.variants.finite_bound2.R1.lean (lefttosolve main), which proves the range `n ≤ 2 ^ 13`, to `n ≤ 2 ^ 16`, kernel-checked.
-- Known result: Christian Hercher, “On the Sum of a Squarefree Integer and a Power of Two,”
--   Journal of Integer Sequences 28 (2025), Article 25.3.1,
--   https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.html.
-- This file’s contribution is the kernel-checked extension through 2^16.
-- Credit: @MBimrose
-- The search is the one used by R1: for every odd `n` test the six candidates `n - 2 ^ l`
--   (`l < 6`) with `Nat.minSqFac`; `Nat.squarefree_iff_minSqFac` turns a successful test into
--   `Squarefree`.

/-!
# Erdős 11: extending the verified range of the finitely verified bound `2^50`

Erdős Problem 11 asks whether every odd `n > 1` is a squarefree number plus a power of two. The
merged reduction `Erdos11.erdos_11.variants.finite_bound2.R1` verifies `n ≤ 2 ^ 13` by a kernel
`decide` over the odd numbers, and leaves the range `2 ^ 13 < n < 2 ^ 50` as its two hypotheses.

This reduction proves a *strictly larger* finite range, `n ≤ 2 ^ 16`, inside the file and leaves
only the smaller tail `2 ^ 16 < n < 2 ^ 50` as hypotheses `H1` (the case `3 ∣ n`) and `H2` (the
case `¬ 3 ∣ n`). Compared with `R1`, the remaining unproved tail loses the block `2 ^ 13 < n ≤ 2 ^ 16`.

The finite part is a kernel evaluation (`decide +kernel`) of disjoint windows of 2000 odd numbers:
`search_spec` is the soundness of the bounded search, `from_block` the exhaustiveness of one
window, and `block_0` … `block_32000` are the seventeen window certificates. No `native_decide`.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2

/-- Soundness of the bounded search: if one of `n - 2 ^ l` (`l < 6`) is squarefree, then `n` is a
squarefree number plus a power of two. -/
private theorem search_spec {n : ℕ}
    (h : (List.range 6).any (fun l => decide (2 ^ l ≤ n) && (n - 2 ^ l).minSqFac.isNone) = true) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  obtain ⟨l, -, hl⟩ := List.any_eq_true.mp h
  obtain ⟨hle, hs⟩ := Bool.and_eq_true_iff.mp hl
  exact ⟨n - 2 ^ l, l, Nat.squarefree_iff_minSqFac.mpr (Option.isNone_iff_eq_none.mp hs),
    (Nat.sub_add_cancel (of_decide_eq_true hle)).symm⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_0 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (0 + i) + 3) &&
        (2 * (0 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_2000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (2000 + i) + 3) &&
        (2 * (2000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_4000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (4000 + i) + 3) &&
        (2 * (4000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_6000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (6000 + i) + 3) &&
        (2 * (6000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_8000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (8000 + i) + 3) &&
        (2 * (8000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_10000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (10000 + i) + 3) &&
        (2 * (10000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_12000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (12000 + i) + 3) &&
        (2 * (12000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_14000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (14000 + i) + 3) &&
        (2 * (14000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_16000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (16000 + i) + 3) &&
        (2 * (16000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_18000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (18000 + i) + 3) &&
        (2 * (18000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_20000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (20000 + i) + 3) &&
        (2 * (20000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_22000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (22000 + i) + 3) &&
        (2 * (22000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_24000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (24000 + i) + 3) &&
        (2 * (24000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_26000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (26000 + i) + 3) &&
        (2 * (26000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_28000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (28000 + i) + 3) &&
        (2 * (28000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_30000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (30000 + i) + 3) &&
        (2 * (30000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem block_32000 :
    ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (32000 + i) + 3) &&
        (2 * (32000 + i) + 3 - 2 ^ l).minSqFac.isNone)) = true := by
  decide +kernel

/-- Exhaustiveness of one window: the certificate for the block `[2 * lo + 3, 2 * lo + 4001]`
covers every odd `k` in it. -/
private theorem from_block {lo k : ℕ}
    (h : ((List.range 2000).all fun i => (List.range 6).any (fun l =>
      decide (2 ^ l ≤ 2 * (lo + i) + 3) &&
        (2 * (lo + i) + 3 - 2 ^ l).minSqFac.isNone)) = true)
    (h1 : lo * 2 + 3 ≤ k) (h2 : k < (lo + 2000) * 2 + 3) (hk : Odd k) :
    ∃ a l : ℕ, Squarefree a ∧ k = a + 2 ^ l := by
  obtain ⟨m, hm⟩ := hk
  let j := m - 1
  have hk3 : k = 2 * j + 3 := by dsimp [j]; omega
  have hjlo : lo ≤ j := by dsimp [j]; omega
  have hjhi : j < lo + 2000 := by dsimp [j]; omega
  have hmem := List.all_eq_true.mp h (j - lo) (List.mem_range.mpr (by omega))
  have he : lo + (j - lo) = j := by omega
  rw [he] at hmem
  rw [hk3]
  exact search_spec hmem

/-- The finite block proved in this file: every odd `1 < n ≤ 2 ^ 16` is a squarefree number plus a
power of two. -/
private theorem small16 (n : ℕ) (hn : Odd n) (hn' : 1 < n) (hbound : n ≤ 2 ^ 16) :
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l := by
  have hn3 : 3 ≤ n := by
    obtain ⟨nm, hnm⟩ := hn
    omega
  rcases Nat.lt_or_ge n 4003 with hcase | hcase
  · exact from_block block_0 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 8003 with hcase1 | hcase1
  · exact from_block block_2000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 12003 with hcase2 | hcase2
  · exact from_block block_4000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 16003 with hcase3 | hcase3
  · exact from_block block_6000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 20003 with hcase4 | hcase4
  · exact from_block block_8000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 24003 with hcase5 | hcase5
  · exact from_block block_10000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 28003 with hcase6 | hcase6
  · exact from_block block_12000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 32003 with hcase7 | hcase7
  · exact from_block block_14000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 36003 with hcase8 | hcase8
  · exact from_block block_16000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 40003 with hcase9 | hcase9
  · exact from_block block_18000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 44003 with hcase10 | hcase10
  · exact from_block block_20000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 48003 with hcase11 | hcase11
  · exact from_block block_22000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 52003 with hcase12 | hcase12
  · exact from_block block_24000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 56003 with hcase13 | hcase13
  · exact from_block block_26000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 60003 with hcase14 | hcase14
  · exact from_block block_28000 (by omega) (by omega) hn
  rcases Nat.lt_or_ge n 64003 with hcase15 | hcase15
  · exact from_block block_30000 (by omega) (by omega) hn
  · exact from_block block_32000 (by omega) (by omega) hn

/-- The tail with `3 ∣ n`, from `2 ^ 16` up. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 16 < n → n < 2 ^ 50 → 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

/-- The tail with `¬ 3 ∣ n`, from `2 ^ 16` up. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 16 < n → n < 2 ^ 50 → ¬ 3 ∣ n →
    ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem main : H1 → H2 → type_of% @Erdos11.erdos_11.variants.finite_bound2 := by
  intro h1 h2 n hn hlt hgt
  by_cases hsmall : n ≤ 2 ^ 16
  · exact small16 n hn hgt hsmall
  · have hbig : 2 ^ 16 < n := Nat.lt_of_not_ge hsmall
    by_cases h3 : 3 ∣ n
    · exact h1 n hn hbig hlt h3
    · exact h2 n hn hbig hlt h3

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2
