import OMAReductions.R_oeis_a016069_R1_H1_R1_H4_R1

namespace OMA.R_oeis_a016069_R1_H1_R1_H4_R1_H2_R1

-- Adapted from Ending3Bridge and strict boundary assembly (oneski local work).
-- digit_mem_of_pow_le copied from the pinned reduction, wiki declaration 1055042.
-- Original reduction: https://github.com/open-math-agents/open-math-agents/pull/187502
-- Cameron-Lyons, pinned head 46d26f2cfe1d0bfb89124c8b2dad48426154a94a.
theorem digit_mem_of_pow_le {x i : ℕ} (hi : 10 ^ i ≤ x) :
    (x / 10 ^ i) % 10 ∈ Nat.digits 10 x := by
  induction i generalizing x with
  | zero =>
    have hx : x ≠ 0 := by omega
    rw [pow_zero, Nat.div_one, Nat.digits_eq_cons_digits_div (by decide) hx]
    simp
  | succ i ih =>
    have hx : x ≠ 0 := by
      have hpos : 0 < 10 ^ (i + 1) := by positivity
      omega
    rw [Nat.digits_eq_cons_digits_div (by decide) hx]
    apply List.mem_cons_of_mem
    have hdiv : 10 ^ i ≤ x / 10 := by
      rw [Nat.le_div_iff_mul_le (by decide)]
      simpa [pow_succ] using hi
    simpa [Nat.div_div_eq_div_mul, pow_succ'] using ih hdiv


theorem last_two {k : ℕ} (hk : k % 10 = 3) :
    k^2 % 100 = 9 ∨ k^2 % 100 = 29 ∨ k^2 % 100 = 49 ∨
    k^2 % 100 = 69 ∨ k^2 % 100 = 89 := by
  have finite : ∀ r ∈ List.range 100, r % 10 = 3 →
      r^2 % 100 = 9 ∨ r^2 % 100 = 29 ∨ r^2 % 100 = 49 ∨
      r^2 % 100 = 69 ∨ r^2 % 100 = 89 := by decide
  have hr : k % 100 % 10 = 3 := by omega
  have h := finite (k%100) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) hr
  simpa only [← Nat.pow_mod] using h

theorem alphabet_split {k : ℕ} (lo : 10^7 ≤ k) (hk : k%10=3)
    (hp : OMA.S_oeis_a016069.P k) :
    ∃ a ∈ ([0,2,4,6,8] : List ℕ), (∀ d ∈ Nat.digits 10 (k^2), d = a ∨ d = 9) := by
  have hx : 10 ≤ k^2 := by nlinarith
  have h0 := digit_mem_of_pow_le (x := k^2) (i := 0) (by simpa using (show 1 ≤ k^2 by omega))
  have h1 := digit_mem_of_pow_le (x := k^2) (i := 1) (by simpa using hx)
  simp only [pow_zero, Nat.div_one] at h0
  norm_num only [pow_one] at h1
  have hs := last_two hk
  have hu : k^2%10=9 := by rcases hs with h|h|h|h|h <;> omega
  have ht : (k^2/10)%10 ∈ ([0,2,4,6,8] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hs with h|h|h|h|h <;> omega
  let a := (k^2/10)%10
  have ha : a ≠ 9 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; omega
  have hsub : ({a,9} : Finset ℕ) ⊆ (Nat.digits 10 (k^2)).toFinset := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact List.mem_toFinset.mpr h1
    · exact List.mem_toFinset.mpr (hu ▸ h0)
  have heq := Finset.eq_of_subset_of_card_le hsub (by simpa [ha] using (show (Nat.digits 10 (k^2)).toFinset.card ≤ 2 from le_of_eq hp))
  refine ⟨a, ht, ?_⟩
  intro d hd
  have := heq ▸ (List.mem_toFinset.mpr hd : d ∈ (Nat.digits 10 (k^2)).toFinset)
  simpa using this


/-- Exclude squares of decimal lengths 15 through 28; split further by length, alphabet and leading prefix. -/
def H1 : Prop := ∀ a L k : ℕ,
 a ∈ ([0,2,4,6,8] : List ℕ) → 15 ≤ L → L ≤ 28 →
 10^(L-1) ≤ k^2 → k^2 < 10^L → k%10=3 →
 (∀ d ∈ Nat.digits 10 (k^2), d=a ∨ d=9) → False

/-- Exclude squares of decimal lengths 29 through 41; split further by length, alphabet and leading prefix. -/
def H2 : Prop := ∀ a L k : ℕ,
 a ∈ ([0,2,4,6,8] : List ℕ) → 29 ≤ L → L ≤ 41 →
 10^(L-1) ≤ k^2 → k^2 < 10^L → k%10=3 →
 (∀ d ∈ Nat.digits 10 (k^2), d=a ∨ d=9) → False

/-- Exclude squares of decimal lengths 42 through 54; split further by length, alphabet and leading prefix. -/
def H3 : Prop := ∀ a L k : ℕ,
 a ∈ ([0,2,4,6,8] : List ℕ) → 42 ≤ L → L ≤ 54 →
 10^(L-1) ≤ k^2 → k^2 < 10^L → k%10=3 →
 (∀ d ∈ Nat.digits 10 (k^2), d=a ∨ d=9) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a016069_R1_H1_R1_H4_R1.H2 := by
 intro h1 h2 h3 k lo hi hk _ hp
 obtain ⟨a, ha, halpha⟩ := alphabet_split lo hk hp
 have hne : k ≠ 10^27 := by
   intro he
   norm_num [he] at hk
 have hlt : k < 10^27 := lt_of_le_of_ne hi hne
 have bot : 10^14 ≤ k^2 := by nlinarith
 have top : k^2 < 10^54 := by nlinarith
 have hn : k^2 ≠ 0 := by nlinarith
 let e := Nat.log 10 (k^2)
 have el : 14 ≤ e := Nat.le_log_of_pow_le (by decide) bot
 have eu : e < 54 := Nat.log_lt_of_lt_pow hn top
 have eb : 10^e ≤ k^2 := Nat.pow_log_le_self 10 hn
 have et : k^2 < 10^(e+1) := Nat.lt_pow_succ_log_self (by decide) _
 have eb' : 10^(e+1-1) ≤ k^2 := by simpa using eb
 by_cases h : e+1 ≤ 28
 · exact (h1 a (e+1) k ha (by omega) h eb' et hk halpha).elim
 by_cases h' : e+1 ≤ 41
 · exact (h2 a (e+1) k ha (by omega) h' eb' et hk halpha).elim
 · exact (h3 a (e+1) k ha (by omega) (by omega) eb' et hk halpha).elim
end OMA.R_oeis_a016069_R1_H1_R1_H4_R1_H2_R1
