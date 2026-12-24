import OMAReductions.R_oeis_a136863_R2

/-!
Uniform decimal suffix restrictions for the 01 branch of OEIS A136863.
Credit: @kimihiro64. Builds on @DYLAN-IGDB's merged R2.
The digit extraction proof follows the parent; its private lemma is not exported.
-/

namespace OMA.R_oeis_a136863_R2_H1_R1

open OMA.S_oeis_a136863

private theorem digit {n : ℕ} (hn : UsesDigits n) (j : ℕ) :
    n / 10 ^ j % 10 = 0 ∨ n / 10 ^ j % 10 = 1 ∨
    n / 10 ^ j % 10 = 4 ∨ n / 10 ^ j % 10 = 7 := by
  have divOne {x : ℕ} (hx : UsesDigits x) : UsesDigits (x / 10) := by
    by_cases hz : x = 0
    · simpa [hz] using hx
    · intro d hd
      apply hx
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      exact List.mem_cons_of_mem _ hd
  have divMany (i : ℕ) : UsesDigits (n / 10 ^ i) := by
    induction i with
    | zero => simpa using hn
    | succ k ih => simpa only [pow_succ, ← Nat.div_div_eq_div_mul] using divOne ih
  let z := n / 10 ^ j
  change z % 10 = 0 ∨ z % 10 = 1 ∨ z % 10 = 4 ∨ z % 10 = 7
  by_cases hz : z = 0
  · simp [hz]
  · have hm : z % 10 ∈ Nat.digits 10 z := by
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using divMany j _ hm

private theorem noTwoNonzero (a d : ℕ) (ha : 2 ≤ a)
    (hd : d = 1 ∨ d = 4 ∨ d = 7) :
    ¬ UsesDigits ((d * 10 ^ a + 1) ^ 2) := by
  intro hs
  let t := 10 ^ a
  have ht : 100 ≤ t := by
    change 10 ^ 2 ≤ (10 : ℕ) ^ a
    exact Nat.pow_le_pow_right (by norm_num : 0 < (10 : ℕ)) ha
  have ht0 : 0 < t := by omega
  have hdvd : 10 ∣ t := Nat.pow_dvd_pow 10 (show 1 ≤ a by omega)
  have hm : t % 10 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  have expr : (d * t + 1) ^ 2 = t * (d * d * t + 2 * d) + 1 := by ring
  have col := digit hs a
  change (d * t + 1) ^ 2 / t % 10 = 0 ∨ (d * t + 1) ^ 2 / t % 10 = 1 ∨
    (d * t + 1) ^ 2 / t % 10 = 4 ∨ (d * t + 1) ^ 2 / t % 10 = 7 at col
  rw [expr, Nat.mul_add_div ht0, Nat.div_eq_of_lt (show 1 < t by omega), Nat.add_zero] at col
  have hmz : (d * d * t) % 10 = 0 := by
    rw [Nat.mul_mod (d * d) t, hm]
    simp
  have hc : (d * d * t + 2 * d) % 10 = (2 * d) % 10 := by
    rw [Nat.add_mod (d * d * t) (2 * d) 10, hmz, Nat.zero_add, Nat.mod_mod]
  rw [hc] at col
  rcases hd with rfl | rfl | rfl
  · norm_num at col
  · norm_num at col
  · have ht2 : 10 ^ (a + a) = t * t := pow_add 10 a a
    have hlt : 14 * t + 1 < t * t := by
      have hmul := Nat.mul_le_mul_left t ht
      nlinarith
    have exp7 : (7 * t + 1) ^ 2 = (t * t) * 49 + (14 * t + 1) := by ring
    have top := digit hs (a + a)
    rw [ht2] at top
    change (7 * t + 1) ^ 2 / (t * t) % 10 = 0 ∨
      (7 * t + 1) ^ 2 / (t * t) % 10 = 1 ∨ (7 * t + 1) ^ 2 / (t * t) % 10 = 4 ∨
      (7 * t + 1) ^ 2 / (t * t) % 10 = 7 at top
    have ht22 : 0 < t * t := Nat.mul_pos ht0 ht0
    simp only [exp7, Nat.mul_add_div ht22, Nat.div_eq_of_lt hlt, Nat.add_zero] at top
    norm_num at top

private theorem suffix3 {n : ℕ}
    (prev : n % 100 = 1)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 1000 = 1 ∨ n % 1000 = 701 := by
  have hd := digit hn 2
  have he := digit hs 2
  change n / 100 % 10 = 0 ∨ n / 100 % 10 = 1 ∨
    n / 100 % 10 = 4 ∨ n / 100 % 10 = 7 at hd
  change n ^ 2 / 100 % 10 = 0 ∨ n ^ 2 / 100 % 10 = 1 ∨
    n ^ 2 / 100 % 10 = 4 ∨ n ^ 2 / 100 % 10 = 7 at he
  have hmod : n % 1000 = n % 100 + 100 * (n / 100 % 10) :=
    @Nat.mod_mul 100 10 n
  have hcol : (n ^ 2 % 1000) / 100 = n ^ 2 / 100 % 10 := by
    have h := @Nat.mod_mul 100 10 (n ^ 2)
    omega
  have hsq : n ^ 2 % 1000 = (n % 1000) ^ 2 % 1000 := by
    simp only [pow_two]
    exact Nat.mul_mod n n 1000
  rw [← hcol, hsq] at he
  rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix4 {n : ℕ}
    (prev : n % 1000 = 1 ∨ n % 1000 = 701)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 10000 = 1 ∨ n % 10000 = 701 ∨ n % 10000 = 7001 := by
  have hd := digit hn 3
  have he := digit hs 3
  change n / 1000 % 10 = 0 ∨ n / 1000 % 10 = 1 ∨
    n / 1000 % 10 = 4 ∨ n / 1000 % 10 = 7 at hd
  change n ^ 2 / 1000 % 10 = 0 ∨ n ^ 2 / 1000 % 10 = 1 ∨
    n ^ 2 / 1000 % 10 = 4 ∨ n ^ 2 / 1000 % 10 = 7 at he
  have hmod : n % 10000 = n % 1000 + 1000 * (n / 1000 % 10) :=
    @Nat.mod_mul 1000 10 n
  have hcol : (n ^ 2 % 10000) / 1000 = n ^ 2 / 1000 % 10 := by
    have h := @Nat.mod_mul 1000 10 (n ^ 2)
    omega
  have hsq : n ^ 2 % 10000 = (n % 10000) ^ 2 % 10000 := by
    simp only [pow_two]
    exact Nat.mul_mod n n 10000
  rw [← hcol, hsq] at he
  rcases prev with prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix5 {n : ℕ}
    (prev : n % 10000 = 1 ∨ n % 10000 = 701 ∨ n % 10000 = 7001)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 100000 = 1 ∨ n % 100000 = 7001 ∨ n % 100000 = 10701 ∨ n % 100000 = 40701 ∨ n % 100000 = 70001 := by
  have hd := digit hn 4
  have he := digit hs 4
  change n / 10000 % 10 = 0 ∨ n / 10000 % 10 = 1 ∨
    n / 10000 % 10 = 4 ∨ n / 10000 % 10 = 7 at hd
  change n ^ 2 / 10000 % 10 = 0 ∨ n ^ 2 / 10000 % 10 = 1 ∨
    n ^ 2 / 10000 % 10 = 4 ∨ n ^ 2 / 10000 % 10 = 7 at he
  have hmod : n % 100000 = n % 10000 + 10000 * (n / 10000 % 10) :=
    @Nat.mod_mul 10000 10 n
  have hcol : (n ^ 2 % 100000) / 10000 = n ^ 2 / 10000 % 10 := by
    have h := @Nat.mod_mul 10000 10 (n ^ 2)
    omega
  have hsq : n ^ 2 % 100000 = (n % 100000) ^ 2 % 100000 := by
    simp only [pow_two]
    exact Nat.mul_mod n n 100000
  rw [← hcol, hsq] at he
  rcases prev with prev | prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix6 {n : ℕ}
    (prev : n % 100000 = 1 ∨ n % 100000 = 7001 ∨ n % 100000 = 10701 ∨ n % 100000 = 40701 ∨ n % 100000 = 70001)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 1000000 = 1 ∨ n % 1000000 = 7001 ∨ n % 1000000 = 70001 ∨ n % 1000000 = 110701 ∨ n % 1000000 = 140701 ∨ n % 1000000 = 700001 ∨ n % 1000000 = 707001 := by
  have hd := digit hn 5
  have he := digit hs 5
  change n / 100000 % 10 = 0 ∨ n / 100000 % 10 = 1 ∨
    n / 100000 % 10 = 4 ∨ n / 100000 % 10 = 7 at hd
  change n ^ 2 / 100000 % 10 = 0 ∨ n ^ 2 / 100000 % 10 = 1 ∨
    n ^ 2 / 100000 % 10 = 4 ∨ n ^ 2 / 100000 % 10 = 7 at he
  have hmod : n % 1000000 = n % 100000 + 100000 * (n / 100000 % 10) :=
    @Nat.mod_mul 100000 10 n
  have hcol : (n ^ 2 % 1000000) / 100000 = n ^ 2 / 100000 % 10 := by
    have h := @Nat.mod_mul 100000 10 (n ^ 2)
    omega
  have hsq : n ^ 2 % 1000000 = (n % 1000000) ^ 2 % 1000000 := by
    simp only [pow_two]
    exact Nat.mul_mod n n 1000000
  rw [← hcol, hsq] at he
  rcases prev with prev | prev | prev | prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix7 {n : ℕ}
    (prev : n % 1000000 = 1 ∨ n % 1000000 = 7001 ∨ n % 1000000 = 70001 ∨ n % 1000000 = 110701 ∨ n % 1000000 = 140701 ∨ n % 1000000 = 700001 ∨ n % 1000000 = 707001)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 10000000 = 1 ∨ n % 10000000 = 70001 ∨ n % 10000000 = 110701 ∨ n % 10000000 = 700001 ∨ n % 10000000 = 707001 ∨ n % 10000000 = 1007001 ∨ n % 10000000 = 4007001 ∨ n % 10000000 = 4140701 ∨ n % 10000000 = 7000001 ∨ n % 10000000 = 7070001 ∨ n % 10000000 = 7140701 ∨ n % 10000000 = 7707001 := by
  have hd := digit hn 6
  have he := digit hs 6
  change n / 1000000 % 10 = 0 ∨ n / 1000000 % 10 = 1 ∨
    n / 1000000 % 10 = 4 ∨ n / 1000000 % 10 = 7 at hd
  change n ^ 2 / 1000000 % 10 = 0 ∨ n ^ 2 / 1000000 % 10 = 1 ∨
    n ^ 2 / 1000000 % 10 = 4 ∨ n ^ 2 / 1000000 % 10 = 7 at he
  have hmod : n % 10000000 = n % 1000000 + 1000000 * (n / 1000000 % 10) :=
    @Nat.mod_mul 1000000 10 n
  have hcol : (n ^ 2 % 10000000) / 1000000 = n ^ 2 / 1000000 % 10 := by
    have h := @Nat.mod_mul 1000000 10 (n ^ 2)
    omega
  have hsq : n ^ 2 % 10000000 = (n % 10000000) ^ 2 % 10000000 := by
    simp only [pow_two]
    exact Nat.mul_mod n n 10000000
  rw [← hcol, hsq] at he
  rcases prev with prev | prev | prev | prev | prev | prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix8 {n : ℕ}
    (prev : n % 10000000 = 1 ∨ n % 10000000 = 70001 ∨ n % 10000000 = 110701 ∨ n % 10000000 = 700001 ∨ n % 10000000 = 707001 ∨ n % 10000000 = 1007001 ∨ n % 10000000 = 4007001 ∨ n % 10000000 = 4140701 ∨ n % 10000000 = 7000001 ∨ n % 10000000 = 7070001 ∨ n % 10000000 = 7140701 ∨ n % 10000000 = 7707001)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 100000000 = 1 ∨ n % 100000000 = 70001 ∨ n % 100000000 = 700001 ∨ n % 100000000 = 4140701 ∨ n % 100000000 = 7000001 ∨ n % 100000000 = 7070001 ∨ n % 100000000 = 7140701 ∨ n % 100000000 = 10110701 ∨ n % 100000000 = 10707001 ∨ n % 100000000 = 11007001 ∨ n % 100000000 = 14007001 ∨ n % 100000000 = 47707001 ∨ n % 100000000 = 70000001 ∨ n % 100000000 = 70070001 ∨ n % 100000000 = 70700001 ∨ n % 100000000 = 74140701 ∨ n % 100000000 = 77707001 := by
  have hd := digit hn 7
  have he := digit hs 7
  change n / 10000000 % 10 = 0 ∨ n / 10000000 % 10 = 1 ∨
    n / 10000000 % 10 = 4 ∨ n / 10000000 % 10 = 7 at hd
  change n ^ 2 / 10000000 % 10 = 0 ∨ n ^ 2 / 10000000 % 10 = 1 ∨
    n ^ 2 / 10000000 % 10 = 4 ∨ n ^ 2 / 10000000 % 10 = 7 at he
  have hmod : n % 100000000 = n % 10000000 + 10000000 * (n / 10000000 % 10) :=
    @Nat.mod_mul 10000000 10 n
  have hcol : (n ^ 2 % 100000000) / 10000000 = n ^ 2 / 10000000 % 10 := by
    have h := @Nat.mod_mul 10000000 10 (n ^ 2)
    omega
  have hsq : n ^ 2 % 100000000 = (n % 100000000) ^ 2 % 100000000 := by
    simp only [pow_two]
    exact Nat.mul_mod n n 100000000
  rw [← hcol, hsq] at he
  rcases prev with prev | prev | prev | prev | prev | prev | prev | prev | prev | prev | prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private def ReverseFails (n : ℕ) : Prop :=
  ∀ y h : ℕ, 10 ^ h ≤ n → n < 10 ^ (h + 1) → 10 ^ h ≤ y → y < 10 ^ (h + 1) →
    (∀ i ≤ h, y / 10 ^ (h - i) % 10 = n / 10 ^ i % 10) → ¬ UsesDigits (y ^ 2)

private def NotTwoNonzero (n : ℕ) : Prop :=
  ∀ a d : ℕ, 2 ≤ a → (d = 1 ∨ d = 4 ∨ d = 7) → n ≠ d * 10 ^ a + 1

/-- Residual 01 candidates with eight-digit suffix 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → UsesDigits n → ReverseFails n → NotTwoNonzero n →
    n % 100000000 = 1 → ¬ UsesDigits (n ^ 2)

/-- Residual 01 candidates with one of the other surviving suffixes. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → UsesDigits n → ReverseFails n → NotTwoNonzero n →
    (n % 100000000 = 70001 ∨ n % 100000000 = 700001 ∨ n % 100000000 = 4140701 ∨ n % 100000000 = 7000001 ∨ n % 100000000 = 7070001 ∨ n % 100000000 = 7140701 ∨ n % 100000000 = 10110701 ∨ n % 100000000 = 10707001 ∨ n % 100000000 = 11007001 ∨ n % 100000000 = 14007001 ∨ n % 100000000 = 47707001 ∨ n % 100000000 = 70000001 ∨ n % 100000000 = 70070001 ∨ n % 100000000 = 70700001 ∨ n % 100000000 = 74140701 ∨ n % 100000000 = 77707001) → ¬ UsesDigits (n ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a136863_R2.H1 := by
  intro h1 h2 n hn h01 hd hr hs
  have hz : NotTwoNonzero n := by
    intro a d ha hd' he
    apply noTwoNonzero a d ha hd'
    simpa only [he] using hs
  have h8 := suffix8 (suffix7 (suffix6 (suffix5 (suffix4 (suffix3 h01 hd hs) hd hs)
    hd hs) hd hs) hd hs) hd hs
  rcases h8 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hn hd hr hz h hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs
  · exact h2 n hn hd hr hz (by omega) hs

end OMA.R_oeis_a136863_R2_H1_R1

