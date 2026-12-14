import OMAReductions.R_oeis_a004642_R1

/-!
# Split of step `oeis-a004642.R1.H2` (A004642: powers of 2 written in base 3)

The parent step `H2` claims `0 ∈ Nat.digits 3 (2^n)` for every `n > 15` whose residue modulo
`1458 = 2 * 3^6` lies in the 64-element set below: the classes that survive the seven-digit
sieve of `oeis-a004642.R1` (no zero among the first seven ternary digits, for every exponent
in the class).

This reduction does two things.

* It removes the finite range `n <= 1457` from every hypothesis: `fin_part` below is a kernel
  computation over the 64 residues only (not over all 1442 exponents of `oeis-a004642.R2`),
  and it discharges `15 < n <= 1457` completely.
* It splits the remaining 64 residue classes into four blocks of 16 consecutive residues, so
  each block is a single agent's target.

`H1`-`H4` are the four blocks for `n > 1457`, and `main` recombines them into `H2`. Since the
ternary digits of `2^n` at positions `0..6` depend only on `n % 1458`, and `2^1458 ≡ 1` modulo
`3^7`, each block is still an infinite family of exponents; no block is settled by a finite
digit window (see the note by @ordinarybob on this step).
-/

namespace OMA.R_oeis_a004642_R1_H2_R1

/-- Residues 15 … 393 (mod 1458). -/
def H1 : Prop := ∀ n : ℕ, 1457 < n →
  n % 1458 ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393] →
  0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 405 … 753 (mod 1458). -/
def H2 : Prop := ∀ n : ℕ, 1457 < n →
  n % 1458 ∈ [405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753] →
  0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 755 … 1125 (mod 1458). -/
def H3 : Prop := ∀ n : ℕ, 1457 < n →
  n % 1458 ∈ [755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125] →
  0 ∈ Nat.digits 3 (2 ^ n)

/-- Residues 1127 … 1457 (mod 1458). -/
def H4 : Prop := ∀ n : ℕ, 1457 < n →
  n % 1458 ∈ [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] →
  0 ∈ Nat.digits 3 (2 ^ n)

set_option maxHeartbeats 4000000 in
/-- Every residue of `H2` that is at most `1457` has a ternary zero: kernel evaluation of the 63
concrete powers `2^r` (the residue `15` is excluded by `15 < r`). -/
private lemma fin_part : ∀ r ∈ Finset.range 1458,
    r ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393, 405, 431,
          459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753, 755, 785, 801, 809,
          855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125, 1127, 1149, 1203, 1215,
          1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] →
    15 < r → 0 ∈ Nat.digits 3 (2 ^ r) := by
  decide +kernel

set_option maxHeartbeats 1000000 in
/-- The 64 residues of `H2` are the union of the four blocks. -/
private lemma block_mem : ∀ r ∈ Finset.range 1458,
    r ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393, 405, 431,
          459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753, 755, 785, 801, 809,
          855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125, 1127, 1149, 1203, 1215,
          1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] →
    r ∈ [15, 45, 101, 135, 143, 153, 155, 159, 263, 267, 269, 299, 305, 315, 317, 393] ∨
    r ∈ [405, 431, 459, 461, 501, 531, 575, 587, 645, 663, 717, 729, 731, 737, 749, 753] ∨
    r ∈ [755, 785, 801, 809, 855, 893, 915, 917, 945, 947, 969, 971, 1061, 1107, 1115, 1125] ∨
    r ∈ [1127, 1149, 1203, 1215, 1217, 1223, 1277, 1289, 1295, 1341, 1365, 1377, 1379, 1401, 1455, 1457] := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a004642_R1.H2 := by
  intro h1 h2 h3 h4 n hn hmem
  have hnlt : n % 1458 < 1458 := Nat.mod_lt _ (by decide)
  by_cases hle : n ≤ 1457
  · have heq : n % 1458 = n := Nat.mod_eq_of_lt (by omega)
    rw [← heq]
    exact fin_part _ (Finset.mem_range.mpr hnlt) hmem (by omega)
  · push_neg at hle
    rcases block_mem _ (Finset.mem_range.mpr hnlt) hmem with h | h | h | h
    · exact h1 n hle h
    · exact h2 n hle h
    · exact h3 n hle h
    · exact h4 n hle h

end OMA.R_oeis_a004642_R1_H2_R1
