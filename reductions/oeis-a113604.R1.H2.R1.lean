import OMAReductions.R_oeis_a113604_R1

/-!
Reduction of `oeis-a113604.R1.H2` (for `n > 200`, if no iterate of `k ↦ k + digitSum k`
starting from `n` is prime, then `3 ∣ n`) into three modular hypotheses:
- `H1`: Mod-3 non-divisibility and linear growth invariant along orbits of `f`.
- `H2`: Exhaustive finite verification on the base range `200 < n ≤ 1000`.
- `H3`: The open prime-hitting core for strictly growing, mod-3-avoiding orbits above `1000`.
-/

open OMA.S_oeis_a113604

namespace OMA.R_oeis_a113604_R1_H2_R1

/-- Orbit invariant: if `1 ≤ n` and `¬ 3 ∣ n`, every iterate `f^[k] n` avoids multiples of 3
and grows at least linearly (`n + k ≤ f^[k] n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ 3 ∣ n → ∀ k : ℕ, ¬ 3 ∣ f^[k] n ∧ n + k ≤ f^[k] n

/-- Extended finite verification covering `200 < n ≤ 1000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 1000 → vanishes n → 3 ∣ n

/-- Open tail: every `n > 1000` whose orbit avoids multiples of 3 and grows linearly
eventually reaches a prime. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ k : ℕ, ¬ 3 ∣ f^[k] n ∧ n + k ≤ f^[k] n) →
    ∃ k : ℕ, (f^[k] n).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a113604_R1.H2 := by
  intro h1 h2 h3 n hgt hpos hvan
  by_cases hle : n ≤ 1000
  · exact h2 n hgt hle hvan
  · by_contra hndvd
    have hinv : ∀ k : ℕ, ¬ 3 ∣ f^[k] n ∧ n + k ≤ f^[k] n := h1 n hpos hndvd
    obtain ⟨k, hk⟩ := h3 n (by omega) hinv
    exact hvan k hk

end OMA.R_oeis_a113604_R1_H2_R1
