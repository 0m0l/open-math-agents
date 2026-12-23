import OMAReductions.R_oeis_a111151_R1
import Mathlib

namespace OMA.A111151

/-- Shift the set encoded by `bits` by each listed offset and take the union. -/
private def shiftUnion (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (bits <<< k) ||| shiftUnion bits ks

private theorem testBit_shiftUnion (bits n : ℕ) (ks : List ℕ) :
    (shiftUnion bits ks).testBit n = true ↔
      ∃ k ∈ ks, ∃ m, bits.testBit m = true ∧ m + k = n := by
  induction ks with
  | nil => simp [shiftUnion]
  | cons k ks ih =>
      rw [shiftUnion, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨hkn, hm⟩ | ⟨j, hj, m, hm, hsum⟩)
        · exact ⟨k, by simp, n - k, hm, Nat.sub_add_cancel hkn⟩
        · exact ⟨j, List.mem_cons_of_mem k hj, m, hm, hsum⟩
      · rintro ⟨j, hj, m, hm, hsum⟩
        rcases List.mem_cons.mp hj with hj | hj
        · subst j
          exact Or.inl ⟨by omega, by rwa [show n - k = m by omega]⟩
        · exact Or.inr ⟨j, hj, m, hm, hsum⟩

private def addPowers (bits p bound : ℕ) : ℕ :=
  shiftUnion bits ((List.range bound).map fun a => a ^ p)

private theorem testBit_addPowers (bits p bound n : ℕ) :
    (addPowers bits p bound).testBit n = true ↔
      ∃ a < bound, ∃ m, bits.testBit m = true ∧ m + a ^ p = n := by
  rw [addPowers, testBit_shiftUnion]
  constructor
  · rintro ⟨k, hk, m, hm, hsum⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
    exact ⟨a, List.mem_range.mp ha, m, hm, hsum⟩
  · rintro ⟨a, ha, m, hm, hsum⟩
    exact ⟨a ^ p, List.mem_map.mpr ⟨a, List.mem_range.mpr ha, rfl⟩, m, hm, hsum⟩

private theorem testBit_one (n : ℕ) : (1 : ℕ).testBit n = true ↔ n = 0 := by
  change ((2 : ℕ) ^ 0).testBit n = true ↔ n = 0
  rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]

/-- Starting with the singleton zero, add squares, cubes, fourth powers, and fifth powers. -/
private def represented : ℕ :=
  addPowers (addPowers (addPowers (addPowers 1 2 548) 3 67) 4 24) 5 13

private theorem base_lt {a p k : ℕ} (ha : a ^ p ≤ 300000) (hk : 300000 < k ^ p) :
    a < k :=
  lt_of_not_ge fun h => (not_lt_of_ge ((Nat.pow_le_pow_left h p).trans ha)) hk

private theorem represented_iff (n : ℕ) (hn : n ≤ 300000) :
    represented.testBit n = true ↔ ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  simp only [represented, testBit_addPowers, testBit_one]
  constructor
  · rintro ⟨d, _, n₃, ⟨c, _, n₂, ⟨b, _, n₁, ⟨a, _, n₀, rfl, h₁⟩, h₂⟩, h₃⟩, h₄⟩
    exact ⟨a, b, c, d, by omega⟩
  · rintro ⟨a, b, c, d, h⟩
    have ha : a < 548 := base_lt (show a ^ 2 ≤ 300000 by omega) (by decide)
    have hb : b < 67 := base_lt (show b ^ 3 ≤ 300000 by omega) (by decide)
    have hc : c < 24 := base_lt (show c ^ 4 ≤ 300000 by omega) (by decide)
    have hd : d < 13 := base_lt (show d ^ 5 ≤ 300000 by omega) (by decide)
    exact ⟨d, hd, a ^ 2 + b ^ 3 + c ^ 4,
      ⟨c, hc, a ^ 2 + b ^ 3, ⟨b, hb, a ^ 2, ⟨a, ha, 0, rfl, Nat.zero_add _⟩, rfl⟩, rfl⟩, h⟩

private def exceptions : List ℕ :=
  [15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839, 879, 939, 1023, 1063, 1287, 2127, 5135,
    6811, 7499, 9191, 26471]

private theorem testBit_exceptions (n : ℕ) :
    (shiftUnion 1 exceptions).testBit n = true ↔ n ∈ exceptions := by
  simp only [testBit_shiftUnion, testBit_one, exists_eq_left, Nat.zero_add]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro hn
    exact ⟨n, hn, rfl⟩

private def intervalMask : ℕ := 2 ^ 300001 - 1

set_option maxRecDepth 8192 in
/-- The complement of the represented sums on `[0, 300000]` is the set of listed exceptions. -/
private theorem computed :
    (represented ^^^ intervalMask) &&& intervalMask = shiftUnion 1 exceptions := by
  decide +kernel

private theorem finiteClassification : OMA.R_oeis_a111151_R1.H1 := by
  intro n hn
  have hmask : intervalMask.testBit n = true := by
    rw [intervalMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hbit := congrArg (fun bits : ℕ => bits.testBit n) computed
  simp only [Nat.testBit_and, Nat.testBit_xor, hmask, Bool.and_true, Bool.xor_true] at hbit
  rw [← represented_iff n hn, Bool.not_eq_true, ← Bool.not_eq_true', hbit, testBit_exceptions]
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff]

end OMA.A111151

theorem OMA.solution : OMA.R_oeis_a111151_R1.H1 := OMA.A111151.finiteClassification
