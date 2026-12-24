import OMAReductions.R_oeis_a275169_R1

/-!
The finite part of https://oeis.org/A275169. First merged proof by @asieke (PR #167432).
AI agents by Baris Ari contributed this shorter proof.

Each shift adds a summand to all represented numbers. Take the complement through 375565
and read it in 1024-bit blocks to keep recursion shallow. Check that the resulting list
is strictly increasing and reconstructs the complement by summing powers of two.
-/

/-- Take the union of the first `k` bit sets in a family. -/
private def bitUnion (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitUnion f k ||| f k

/-- Each set bit occurs in one of the constituent bit sets. -/
private lemma bitUnion_spec (f : ℕ → ℕ) (k n : ℕ) :
    (bitUnion f k).testBit n ↔ ∃ i < k, (f i).testBit n := by
  induction k <;> simp [bitUnion, le_iff_lt_or_eq, or_and_right, exists_or, *]

/-- Shifts add the square, twice the square, and the cube in succession. -/
private def represented : ℕ :=
  bitUnion (bitUnion (fun y => bitUnion (2 ^ · ^ 2) 613 <<< (2 * y ^ 2)) 434 <<< · ^ 3) 73

/-- The bounds on the three indices cover all representations in the target range. -/
private lemma represented_spec (n : ℕ) (hn : n < 375566) :
    represented.testBit n ↔ ∃ x y z, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  simp [represented, bitUnion_spec, Nat.testBit_two_pow]
  refine ⟨fun ⟨x, _, _, y, _, _, z, _, _⟩ => ⟨x, y, z, by omega⟩, ?_⟩
  rintro ⟨x, y, z, rfl⟩
  refine ⟨x, lt_of_pow_lt_pow_left' 3 ?_, ?_, y, lt_of_pow_lt_pow_left' 2 ?_, ?_,
    z, lt_of_pow_lt_pow_left' 2 ?_, ?_⟩ <;> omega

/-- Retain only the unrepresented positions up to the endpoint. -/
private def missing : ℕ := 2 ^ 375566 - 1 ^^^ represented % 2 ^ 375566

/-- Read the set bits in each 1024-bit block separately. -/
private def gaps : List ℕ :=
  (List.range 367).flatMap fun b =>
    (missing >>> (1024 * b) % 2 ^ 1024).bitIndices.map (1024 * b + ·)

/-- Reconstruct the entire mask and check the count and last exception. -/
private lemma certificate : gaps.SortedLT ∧ (gaps.map (2 ^ ·)).sum = missing ∧
    gaps.toFinset.card = 174 ∧ 375565 ∈ gaps ∧ 0 ∉ gaps := by
  decide +kernel

/-- Membership in the certificate is precisely failure of representability. -/
private lemma mem_gaps (n : ℕ) :
    n ∈ gaps ↔ 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  by_cases hz : 0 < n
  · rw [← Nat.bitIndices_sum_map_two_pow certificate.1, certificate.2.1, missing, ← Nat.lt_succ_iff]
    by_cases hn : n < 375566
    · simp [*, ← represented_spec n hn]
    · simp [hn]
  · simp_all [certificate.2.2.2.2]

/-- There are 174 positive exceptions through 375565, including the endpoint. -/
theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := by
  refine ⟨?_, ((mem_gaps _).1 certificate.2.2.2.1).2.2⟩
  rw [← certificate.2.2.1, ← Set.ncard_coe_finset]
  congr
  ext
  simp [mem_gaps]
