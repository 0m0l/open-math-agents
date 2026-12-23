import OMAReductions.R_oeis_a047949_R2_H2_R1_H2_R1

-- Reduction oeis-a047949.R2.H2.R1.H2.R1.H4.R1 of step oeis-a047949.R2.H2.R1.H2.R1
-- Credit: @MBimrose

/-!
# A047949: the window `50000 < n <= 54000` of the parent band `50000 < n`, certified

`oeis-a047949.R2.H2.R1.H2.R1` splits the open part of the A047949 chain into disjoint bands and leaves each of
them as a hypothesis. This file reduces the `H4` node of that split by proving its initial
window `50000 < n <= 54000` outright: `window` is a kernel-checked certificate carrying one
explicit Goldbach pair per even `n`, namely the least `m` with `n - m` and `n + m` both prime
(one witness per branch of `interval_cases`, primality and the two bound equations by
`norm_num`, not `decide`).

What remains of the parent band `50000 < n`:

* `H1`: `54000 < n <= 104000`,
* `H2`: `104000 < n` (the open tail),

both hypotheses, both strict sub-bands of the parent band; nothing outside it is assumed and
`main` is a pure case split. The witness table was generated from scratch by
`gen_a047949_window.py` (integer only, sieve of Eratosthenes, asserts `m <= n` and primality of
both `n - m` and `n + m`), not copied from any previous chunk: `rows=4000 max_m=435 max_n_plus_m=54251 max_n=54000`.
-/

namespace OMA.R_oeis_a047949_R2_H2_R1_H2_R1_H4_R1

set_option maxHeartbeats 4000000 in
/-- One least-`m` Goldbach pair per `n` with `50000 < n <= 54000`. -/
theorem window (n : ℕ) (h0 : 50000 < n) (h1 : n <= 54000) (h2 : 2 <= n) (he : Even n) :
    ∃ m : ℕ, m <= n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨375, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨435, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨303, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨185, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨327, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨143, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨205, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨309, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨393, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨185, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨185, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨203, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨145, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨333, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨309, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨179, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ := he; omega
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
/-- First remaining band `54000 < n <= 104000` of the parent `H4`: a hypothesis. -/
def H1 : Prop :=
  ∀ n : ℕ, 54000 < n → n <= 104000 → 2 <= n → Even n →
    ∃ m : ℕ, m <= n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- Second remaining band `104000 < n` of the parent `H4`: a hypothesis. -/
def H2 : Prop :=
  ∀ n : ℕ, 104000 < n → 2 <= n → Even n →
    ∃ m : ℕ, m <= n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → OMA.R_oeis_a047949_R2_H2_R1_H2_R1.H4 := by
  intro h1 h2 n h0 h2n he
  by_cases hw : n <= 54000
  · exact window n h0 hw h2n he
  · by_cases hm : n <= 104000
    · exact h1 n (by omega) hm h2n he
    · exact h2 n (by omega) h2n he

end OMA.R_oeis_a047949_R2_H2_R1_H2_R1_H4_R1
