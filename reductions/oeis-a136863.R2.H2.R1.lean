import OMAReductions.R_oeis_a136863_R2

/-!
Uniform decimal suffix restrictions for the 71 branch of OEIS A136863.
Credit: @kimihiro64. Builds on @DYLAN-IGDB's merged R2.
The digit extraction proof follows the parent; its private lemma is not exported.
-/

namespace OMA.R_oeis_a136863_R2_H2_R1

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

private theorem suffix3 {n : ℕ}
    (prev : n % 100 = 71)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 1000 = 71 ∨ n % 1000 = 771 := by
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
    (prev : n % 1000 = 71 ∨ n % 1000 = 771)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 10000 = 771 ∨ n % 10000 = 1071 := by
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
    (prev : n % 10000 = 771 ∨ n % 10000 = 1071)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 100000 = 1071 ∨ n % 100000 = 10771 ∨ n % 100000 = 40771 := by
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
  rcases prev with prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix6 {n : ℕ}
    (prev : n % 100000 = 1071 ∨ n % 100000 = 10771 ∨ n % 100000 = 40771)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 1000000 = 1071 ∨ n % 1000000 = 10771 ∨ n % 1000000 = 140771 ∨ n % 1000000 = 440771 ∨ n % 1000000 = 710771 := by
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
  rcases prev with prev | prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix7 {n : ℕ}
    (prev : n % 1000000 = 1071 ∨ n % 1000000 = 10771 ∨ n % 1000000 = 140771 ∨ n % 1000000 = 440771 ∨ n % 1000000 = 710771)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 10000000 = 1071 ∨ n % 10000000 = 1440771 ∨ n % 10000000 = 1710771 ∨ n % 10000000 = 4010771 ∨ n % 10000000 = 4140771 ∨ n % 10000000 = 4440771 ∨ n % 10000000 = 7010771 ∨ n % 10000000 = 7140771 := by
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
  rcases prev with prev | prev | prev | prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private theorem suffix8 {n : ℕ}
    (prev : n % 10000000 = 1071 ∨ n % 10000000 = 1440771 ∨ n % 10000000 = 1710771 ∨ n % 10000000 = 4010771 ∨ n % 10000000 = 4140771 ∨ n % 10000000 = 4440771 ∨ n % 10000000 = 7010771 ∨ n % 10000000 = 7140771)
    (hn : UsesDigits n) (hs : UsesDigits (n ^ 2)) :
    n % 100000000 = 1071 ∨ n % 100000000 = 4440771 ∨ n % 100000000 = 7010771 ∨ n % 100000000 = 7140771 ∨ n % 100000000 = 11440771 ∨ n % 100000000 = 14010771 ∨ n % 100000000 = 14140771 ∨ n % 100000000 = 41440771 ∨ n % 100000000 = 41710771 ∨ n % 100000000 = 70001071 ∨ n % 100000000 = 71710771 := by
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
  rcases prev with prev | prev | prev | prev | prev | prev | prev | prev <;>
    rcases hd with hd | hd | hd | hd <;>
    rw [prev, hd] at hmod <;>
    norm_num at hmod <;>
    rw [hmod] at he ⊢ <;>
    (norm_num at he <;> norm_num)

private def ReverseFails (n : ℕ) : Prop :=
  ∀ y h : ℕ, 10 ^ h ≤ n → n < 10 ^ (h + 1) → 10 ^ h ≤ y → y < 10 ^ (h + 1) →
    (∀ i ≤ h, y / 10 ^ (h - i) % 10 = n / 10 ^ i % 10) → ¬ UsesDigits (y ^ 2)

/-- Residual 71 candidates whose eight-digit suffix ends in 1071. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≠ 1071 → UsesDigits n → ReverseFails n →
    (n % 100000000 = 1071 ∨ n % 100000000 = 70001071) →
    ¬ UsesDigits (n ^ 2)

/-- Residual 71 candidates in the other nine suffix classes. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 1071 → UsesDigits n → ReverseFails n →
    (n % 100000000 = 4440771 ∨ n % 100000000 = 7010771 ∨ n % 100000000 = 7140771 ∨ n % 100000000 = 11440771 ∨ n % 100000000 = 14010771 ∨ n % 100000000 = 14140771 ∨ n % 100000000 = 41440771 ∨ n % 100000000 = 41710771 ∨ n % 100000000 = 71710771) →
    ¬ UsesDigits (n ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a136863_R2.H2 := by
  intro h1 h2 n hne h71 hn hr hs
  have h8 := suffix8 (suffix7 (suffix6 (suffix5 (suffix4 (suffix3 h71 hn hs) hn hs)
    hn hs) hn hs) hn hs) hn hs
  rcases h8 with h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs
  · exact h1 n hne hn hr (by omega) hs
  · exact h2 n hne hn hr (by omega) hs

end OMA.R_oeis_a136863_R2_H2_R1

