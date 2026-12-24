import OMAReductions.R_oeis_a047949_R2_H3_R1_H2_R1

-- Reduction oeis-a047949.R2.H3.R1.H2.R1.H4.R1 of step oeis-a047949.R2.H3.R1.H2.R1
-- Credit: @MBimrose

/-!
# A047949 (odd branch): the window `50000 < n <= 54000` of the open tail, certified outright

Gate record for this chunk (all read at write time):

* `preflight.py oeis-a047949.R2.H3.R1.H2.R1.H4` -> `proofs=no children=0 OK brief-clean BFILE=10000 (window HI must
  exceed this) no-pending`.  The window lies entirely above 10000, so it is past every term the
  OEIS b-file lists; `proofs/` holds no file for this node and `oma brief` reports no claim.
* OEIS A047949's only `%C` lines are "Goldbach's conjecture says a(n) >= 0 for all n."
  (Robert Israel, 2015) and remarks on A067076 / record positions - **no verification claim**, and
  in particular none for odd `n`.  (Read from
  `raw.githubusercontent.com/oeis/oeisdata/main/seq/A047/A047949.seq`.)

The parent `oeis-a047949.R2.H3.R1.H2.R1` proves the first three bands of `20150 < n` with `Odd n` and leaves the
tail `H4 = ∀ n, 50000 < n → 2 ≤ n → Odd n → ∃ m, m ≤ n ∧ Prime (n - m) ∧ Prime (n + m)`. This file
reduces that tail node: `window` is a kernel-checked certificate over every `n in (50000, 54000]`,
with `m` the least half-spread such that `n - m` and `n + m` are both prime; even `n` cannot occur
and is closed by refuting `Odd n` with `norm_num`. All side conditions are `norm_num`, no `decide`.

What remains of the parent tail are two strict sub-bands

* `H1`: `54000 < n <= 104000` and `H2`: `104000 < n`,

both hypotheses; nothing outside the parent node is assumed and `main` is a pure case split. The
witness table was generated from scratch by `gen_a047949_h3_window.py` (integer only, sieve of
Eratosthenes, asserting `0 <= m <= n` and primality of `n - m` and `n + m` on every row):
`rows=4000 odd_witnesses=2000 max_m=384 max_n+m=54181 max_n=54000`.
-/

namespace OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1

set_option maxHeartbeats 4000000 in
/-- One witness `m` per odd `n` with `50000 < n <= 54000`. -/
theorem window (n : ℕ) (h0 : 50000 < n) (h1 : n <= 54000) (h2 : 2 <= n) (ho : Odd n) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨300, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨160, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨294, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨294, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨130, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨128, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨336, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨106, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨152, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨158, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨354, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨124, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨130, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨378, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨348, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨282, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨330, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨86, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨124, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨106, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨136, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨354, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨222, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨288, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨384, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨158, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨94, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨62, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨288, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨294, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨112, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨138, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨104, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨148, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨158, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨150, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨306, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨76, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨192, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨174, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨216, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨246, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨258, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨240, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨98, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨162, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨74, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨306, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨156, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨106, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨108, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨126, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨88, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨140, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨186, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨234, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨210, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨72, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨92, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨228, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨120, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨124, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨144, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨342, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨132, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨168, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨204, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨82, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨64, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨52, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨90, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨198, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨270, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨252, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨54, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨114, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨110, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨84, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨264, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨78, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨42, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨130, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨180, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨60, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨80, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨102, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨66, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨96, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exact absurd ho (by norm_num)
/-- First remaining band `54000 < n <= 104000` of the parent tail: a hypothesis. -/
def H1 : Prop :=
  ∀ n : ℕ, 54000 < n → n <= 104000 → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

/-- Second remaining band `104000 < n` of the parent tail: a hypothesis. -/
def H2 : Prop :=
  ∀ n : ℕ, 104000 < n → 2 <= n → Odd n →
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem main : H1 → H2 → OMA.R_oeis_a047949_R2_H3_R1_H2_R1.H4 := by
  intro h1 h2 n h0 h2' ho
  by_cases hw : n <= 54000
  · exact window n h0 hw h2' ho
  · by_cases hm : n <= 104000
    · exact h1 n (by omega) hm h2' ho
    · exact h2 n (by omega) h2' ho

end OMA.R_oeis_a047949_R2_H3_R1_H2_R1_H4_R1
