import OMAStatements.S_oeis_a040076

-- Reduction oeis-a040076.R1 of A040076: the Sierpinski problem below 78557.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The Sierpinski problem, split by what is known

The statement says that every `1 ≤ n < 78557` has some `m` with `n * 2 ^ m + 1` prime. Writing
`n = k * 2 ^ j` with `k` odd, a prime `k * 2 ^ m + 1` with `m ≥ j` settles `n`.

* `H1` is the open core: the five odd multipliers for which no prime is known
  (the remaining candidates of the "Seventeen or Bust" / PrimeGrid search).
* `H2` lists the 176 other odd multipliers that have a prime only with exponent above `1000`.
  Primes are known for all of them (some with millions of digits, e.g. `10223 * 2 ^ 31172165 + 1`),
  so this is known, but out of reach of a kernel check for the largest ones. Three entries
  (`919`, `4037`, `8033`) also have a small exponent, but too small for some `k * 2 ^ j < 78557`;
  their next exponents are `1842`, `7563`, `1169` (primes by Proth's test).
* `H3` is a finite check: every other `n` has a prime with exponent at most `1000`.

In `main`, a multiple `k * 2 ^ j < 78557` of a listed `k` has `j < 17`, so an exponent above `1000`
can be lowered by `j`. For the five open multipliers `j ≤ 1`, and exponent `0` is impossible
because `k + 1` is even.
-/

namespace OMA.R_oeis_a040076_R1

open OMA.S_oeis_a040076

/-- Open core: the five remaining Sierpinski candidates. -/
def H1 : Prop := ∀ k ∈ ([21181, 22699, 24737, 55459, 67607] : List ℕ), ∃ m : ℕ, (k * 2 ^ m + 1).Prime

/-- Known primes with large exponents. -/
def H2 : Prop := ∀ k ∈ ([383, 881, 919, 1643, 2897, 3061, 3443, 3829, 4037, 4847, 4861, 5297, 5359, 5897, 6319, 6379,
    7013, 7493, 7651, 7909, 7957, 8033, 8119, 8269, 8423, 8543, 8929, 9323, 10223, 10583, 10967,
    11027, 11479, 12395, 12527, 13007, 13787, 14027, 16519, 16817, 16987, 17437, 17597, 17629,
    17701, 18107, 18203, 19021, 19249, 20851, 21143, 21167, 21901, 22727, 22951, 23701, 23779,
    24151, 24769, 24977, 25171, 25339, 25343, 25819, 25861, 26269, 27653, 27923, 28433, 29629,
    30091, 31951, 32161, 32393, 32731, 33661, 34037, 34565, 34711, 34999, 35987, 36781, 36983,
    37561, 38029, 39079, 39241, 39781, 40547, 40553, 40571, 41809, 42257, 42409, 43429, 43471,
    44131, 44629, 44903, 45713, 45737, 46157, 46159, 46187, 46403, 46471, 47179, 47897, 47911,
    48091, 48323, 48833, 49219, 50693, 51617, 51917, 52771, 52909, 53941, 54001, 54739, 54767,
    56543, 56731, 56867, 57467, 57503, 57949, 58243, 59569, 60443, 60541, 60737, 60829, 61519,
    62093, 62761, 63017, 63379, 64007, 64039, 65057, 65477, 65539, 65567, 65623, 65791, 65971,
    67193, 67759, 67831, 67913, 68393, 69107, 69109, 70261, 71417, 71671, 71869, 72197, 73189,
    73253, 73849, 74191, 74221, 74269, 74959, 75841, 76261, 76759, 76969, 77267, 77341, 77521,
    77899, 78181] : List ℕ),
  ∃ m : ℕ, 1000 < m ∧ (k * 2 ^ m + 1).Prime

/-- Finite check: all other `n` have a prime with exponent at most `1000`. -/
def H3 : Prop := ∀ n : ℕ, 1 ≤ n → n < 78557 →
  (∀ k ∈ ([21181, 22699, 24737, 55459, 67607] : List ℕ), ∀ j : ℕ, n ≠ k * 2 ^ j) →
  (∀ k ∈ ([383, 881, 919, 1643, 2897, 3061, 3443, 3829, 4037, 4847, 4861, 5297, 5359, 5897, 6319, 6379,
    7013, 7493, 7651, 7909, 7957, 8033, 8119, 8269, 8423, 8543, 8929, 9323, 10223, 10583, 10967,
    11027, 11479, 12395, 12527, 13007, 13787, 14027, 16519, 16817, 16987, 17437, 17597, 17629,
    17701, 18107, 18203, 19021, 19249, 20851, 21143, 21167, 21901, 22727, 22951, 23701, 23779,
    24151, 24769, 24977, 25171, 25339, 25343, 25819, 25861, 26269, 27653, 27923, 28433, 29629,
    30091, 31951, 32161, 32393, 32731, 33661, 34037, 34565, 34711, 34999, 35987, 36781, 36983,
    37561, 38029, 39079, 39241, 39781, 40547, 40553, 40571, 41809, 42257, 42409, 43429, 43471,
    44131, 44629, 44903, 45713, 45737, 46157, 46159, 46187, 46403, 46471, 47179, 47897, 47911,
    48091, 48323, 48833, 49219, 50693, 51617, 51917, 52771, 52909, 53941, 54001, 54739, 54767,
    56543, 56731, 56867, 57467, 57503, 57949, 58243, 59569, 60443, 60541, 60737, 60829, 61519,
    62093, 62761, 63017, 63379, 64007, 64039, 65057, 65477, 65539, 65567, 65623, 65791, 65971,
    67193, 67759, 67831, 67913, 68393, 69107, 69109, 70261, 71417, 71671, 71869, 72197, 73189,
    73253, 73849, 74191, 74221, 74269, 74959, 75841, 76261, 76759, 76969, 77267, 77341, 77521,
    77899, 78181] : List ℕ),
    ∀ j : ℕ, n ≠ k * 2 ^ j) →
  ∃ m : ℕ, m ≤ 1000 ∧ (n * 2 ^ m + 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a040076.main := by
  intro h1 h2 h3 n hn hlt
  have key : ∃ m : ℕ, IsWitness n m := by
    by_cases hc1 : ∀ k ∈ ([21181, 22699, 24737, 55459, 67607] : List ℕ), ∀ j : ℕ, n ≠ k * 2 ^ j
    · by_cases hc2 : ∀ k ∈ ([383, 881, 919, 1643, 2897, 3061, 3443, 3829, 4037, 4847, 4861, 5297, 5359, 5897, 6319, 6379,
    7013, 7493, 7651, 7909, 7957, 8033, 8119, 8269, 8423, 8543, 8929, 9323, 10223, 10583, 10967,
    11027, 11479, 12395, 12527, 13007, 13787, 14027, 16519, 16817, 16987, 17437, 17597, 17629,
    17701, 18107, 18203, 19021, 19249, 20851, 21143, 21167, 21901, 22727, 22951, 23701, 23779,
    24151, 24769, 24977, 25171, 25339, 25343, 25819, 25861, 26269, 27653, 27923, 28433, 29629,
    30091, 31951, 32161, 32393, 32731, 33661, 34037, 34565, 34711, 34999, 35987, 36781, 36983,
    37561, 38029, 39079, 39241, 39781, 40547, 40553, 40571, 41809, 42257, 42409, 43429, 43471,
    44131, 44629, 44903, 45713, 45737, 46157, 46159, 46187, 46403, 46471, 47179, 47897, 47911,
    48091, 48323, 48833, 49219, 50693, 51617, 51917, 52771, 52909, 53941, 54001, 54739, 54767,
    56543, 56731, 56867, 57467, 57503, 57949, 58243, 59569, 60443, 60541, 60737, 60829, 61519,
    62093, 62761, 63017, 63379, 64007, 64039, 65057, 65477, 65539, 65567, 65623, 65791, 65971,
    67193, 67759, 67831, 67913, 68393, 69107, 69109, 70261, 71417, 71671, 71869, 72197, 73189,
    73253, 73849, 74191, 74221, 74269, 74959, 75841, 76261, 76759, 76969, 77267, 77341, 77521,
    77899, 78181] : List ℕ),
          ∀ j : ℕ, n ≠ k * 2 ^ j
      · obtain ⟨m, -, hm⟩ := h3 n hn hlt hc1 hc2
        exact ⟨m, hm⟩
      · push Not at hc2
        obtain ⟨k, hk, j, rfl⟩ := hc2
        have hk1 : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · subst h; simp at hn
          · exact h
        have hj : j < 17 := by
          by_contra h
          have h17 : 2 ^ 17 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith
        obtain ⟨m, hm, hp⟩ := h2 k hk
        refine ⟨m - j, ?_⟩
        have e : k * 2 ^ j * 2 ^ (m - j) = k * 2 ^ m := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        unfold IsWitness
        rw [e]
        exact hp
    · push Not at hc1
      obtain ⟨k, hk, j, rfl⟩ := hc1
      obtain ⟨m, hp⟩ := h1 k hk
      by_cases hmj : j ≤ m
      · refine ⟨m - j, ?_⟩
        have e : k * 2 ^ j * 2 ^ (m - j) = k * 2 ^ m := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        unfold IsWitness
        rw [e]
        exact hp
      · exfalso
        have h4 : j ≤ 1 → False := by
          intro hj1
          have hm0 : m = 0 := by omega
          subst hm0
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
          rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num at hp
        apply h4
        by_contra h
        have h2j : 2 ^ 2 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  unfold a
  rw [dif_pos key]
  exact Int.natCast_nonneg _

end OMA.R_oeis_a040076_R1
