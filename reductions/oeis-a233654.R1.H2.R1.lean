import OMAReductions.R_oeis_a233654_R1
import Mathlib

/-
Every n with 300 < n <= 312 makes one of 2*n-1, 2*n-3, 2*n-7, 2*n-13 prime,
so the extra hypotheses of the tail are impossible.
The leftover is every n > 312.
-/

namespace OMA.R_oeis_a233654_R1_H2_R1

private theorem at_301
    (hn : 1 < 301)
    (ha : ¬ (2 * 301 - 1).Prime) (hb : ¬ (2 * 301 - 3).Prime)
    (hc : ¬ (2 * 301 - 7).Prime) (hd : ¬ (2 * 301 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 301 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 301 - p = ∑ d ∈ k.divisors, d :=
  absurd ha (by norm_num)

private theorem at_302
    (hn : 1 < 302)
    (ha : ¬ (2 * 302 - 1).Prime) (hb : ¬ (2 * 302 - 3).Prime)
    (hc : ¬ (2 * 302 - 7).Prime) (hd : ¬ (2 * 302 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 302 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 302 - p = ∑ d ∈ k.divisors, d :=
  absurd hb (by norm_num)

private theorem at_303
    (hn : 1 < 303)
    (ha : ¬ (2 * 303 - 1).Prime) (hb : ¬ (2 * 303 - 3).Prime)
    (hc : ¬ (2 * 303 - 7).Prime) (hd : ¬ (2 * 303 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 303 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 303 - p = ∑ d ∈ k.divisors, d :=
  absurd hc (by norm_num)

private theorem at_304
    (hn : 1 < 304)
    (ha : ¬ (2 * 304 - 1).Prime) (hb : ¬ (2 * 304 - 3).Prime)
    (hc : ¬ (2 * 304 - 7).Prime) (hd : ¬ (2 * 304 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 304 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 304 - p = ∑ d ∈ k.divisors, d :=
  absurd ha (by norm_num)

private theorem at_305
    (hn : 1 < 305)
    (ha : ¬ (2 * 305 - 1).Prime) (hb : ¬ (2 * 305 - 3).Prime)
    (hc : ¬ (2 * 305 - 7).Prime) (hd : ¬ (2 * 305 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 305 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 305 - p = ∑ d ∈ k.divisors, d :=
  absurd hb (by norm_num)

private theorem at_306
    (hn : 1 < 306)
    (ha : ¬ (2 * 306 - 1).Prime) (hb : ¬ (2 * 306 - 3).Prime)
    (hc : ¬ (2 * 306 - 7).Prime) (hd : ¬ (2 * 306 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 306 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 306 - p = ∑ d ∈ k.divisors, d :=
  absurd hd (by norm_num)

private theorem at_307
    (hn : 1 < 307)
    (ha : ¬ (2 * 307 - 1).Prime) (hb : ¬ (2 * 307 - 3).Prime)
    (hc : ¬ (2 * 307 - 7).Prime) (hd : ¬ (2 * 307 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 307 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 307 - p = ∑ d ∈ k.divisors, d :=
  absurd ha (by norm_num)

private theorem at_308
    (hn : 1 < 308)
    (ha : ¬ (2 * 308 - 1).Prime) (hb : ¬ (2 * 308 - 3).Prime)
    (hc : ¬ (2 * 308 - 7).Prime) (hd : ¬ (2 * 308 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 308 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 308 - p = ∑ d ∈ k.divisors, d :=
  absurd hb (by norm_num)

private theorem at_309
    (hn : 1 < 309)
    (ha : ¬ (2 * 309 - 1).Prime) (hb : ¬ (2 * 309 - 3).Prime)
    (hc : ¬ (2 * 309 - 7).Prime) (hd : ¬ (2 * 309 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 309 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 309 - p = ∑ d ∈ k.divisors, d :=
  absurd ha (by norm_num)

private theorem at_310
    (hn : 1 < 310)
    (ha : ¬ (2 * 310 - 1).Prime) (hb : ¬ (2 * 310 - 3).Prime)
    (hc : ¬ (2 * 310 - 7).Prime) (hd : ¬ (2 * 310 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 310 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 310 - p = ∑ d ∈ k.divisors, d :=
  absurd ha (by norm_num)

private theorem at_311
    (hn : 1 < 311)
    (ha : ¬ (2 * 311 - 1).Prime) (hb : ¬ (2 * 311 - 3).Prime)
    (hc : ¬ (2 * 311 - 7).Prime) (hd : ¬ (2 * 311 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 311 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 311 - p = ∑ d ∈ k.divisors, d :=
  absurd hb (by norm_num)

private theorem at_312
    (hn : 1 < 312)
    (ha : ¬ (2 * 312 - 1).Prime) (hb : ¬ (2 * 312 - 3).Prime)
    (hc : ¬ (2 * 312 - 7).Prime) (hd : ¬ (2 * 312 - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * 312 ∧ ∃ k : ℕ, 0 < k ∧ 2 * 312 - p = ∑ d ∈ k.divisors, d :=
  absurd hc (by norm_num)

private theorem band (n : ℕ) (hgt : 300 < n) (hle : n ≤ 312) (hn : 1 < n)
    (ha : ¬ (2 * n - 1).Prime) (hb : ¬ (2 * n - 3).Prime)
    (hc : ¬ (2 * n - 7).Prime) (hd : ¬ (2 * n - 13).Prime) :
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d := by
  have h0 : 301 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_301 hn ha hb hc hd
  · exact at_302 hn ha hb hc hd
  · exact at_303 hn ha hb hc hd
  · exact at_304 hn ha hb hc hd
  · exact at_305 hn ha hb hc hd
  · exact at_306 hn ha hb hc hd
  · exact at_307 hn ha hb hc hd
  · exact at_308 hn ha hb hc hd
  · exact at_309 hn ha hb hc hd
  · exact at_310 hn ha hb hc hd
  · exact at_311 hn ha hb hc hd
  · exact at_312 hn ha hb hc hd

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 312 → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ¬ (2 * n - 7).Prime → ¬ (2 * n - 13).Prime →
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

def H2 : Prop :=
  ∀ n : ℕ, 312 < n → 1 < n → ¬ (2 * n - 1).Prime → ¬ (2 * n - 3).Prime →
    ¬ (2 * n - 7).Prime → ¬ (2 * n - 13).Prime →
    ∃ p : ℕ, p.Prime ∧ p < 2 * n ∧ ∃ k : ℕ, 0 < k ∧ 2 * n - p = ∑ d ∈ k.divisors, d

theorem H1_holds : H1 := by
  intro n hgt hle hn ha hb hc hd
  exact band n hgt hle hn ha hb hc hd

theorem main : H1 → H2 → OMA.R_oeis_a233654_R1.H2 := by
  intro h1 h2 n hgt hn ha hb hc hd
  by_cases hle : n ≤ 312
  · exact h1 n hgt hle hn ha hb hc hd
  · exact h2 n (Nat.lt_of_not_ge hle) hn ha hb hc hd

end OMA.R_oeis_a233654_R1_H2_R1
