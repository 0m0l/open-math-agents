import FormalConjectures.ErdosProblems.«470»

/-!
# Euler-Product Prime-Support Elimination Reduction for `odd_weird_10_pow_21`

Using prime-power geometric envelopes for `σ₁(n) / n`, we eliminate four broad prime-support
regimes unconditionally before any primitive-abundant search:
- `H1` (**Euler-Product Deficit Elimination**): for `Odd n` with `n < 10 ^ 21`, `n` is never
  abundant whenever:
  1. `¬ 3 ∣ n ∧ ¬ 5 ∣ n` (`n` coprime to `15`, since `7 * 11 * ⋯ * 61 > 10 ^ 21` forces at most
     `14` prime factors and `∏_{p ∈ {7..59}} p / (p - 1) = 95993978542907 / 48157949952000 < 2`),
  2. `¬ 3 ∣ n ∧ n.primeFactors.card ≤ 6`,
  3. `n.primeFactors.card ≤ 2`, or
  4. `¬ 5 ∣ n ∧ n.primeFactors.card ≤ 3`.
- `H2` (**Small Primitive Odd Abundant Prefix**): every odd primitive abundant `n ≤ 10000` is
  pseudoperfect (`18` values from `945` to `9765`).
- `H3` (**Remaining High-Support Core**): every odd primitive abundant `n ∈ (10000, 10 ^ 21)` in
  the surviving three prime-support regimes (`15 ∣ n ∧ 3 ≤ ω(n)`, `3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ ω(n)`,
  or `¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ ω(n)`) is pseudoperfect.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2

/-- Unconditional Euler-product non-abundancy across four prime-support families below `10 ^ 21`. -/
def H1 : Prop :=
  ∀ n < 10 ^ 21, Odd n →
    ((¬ 3 ∣ n ∧ ¬ 5 ∣ n) ∨
     (¬ 3 ∣ n ∧ n.primeFactors.card ≤ 6) ∨
     (n.primeFactors.card ≤ 2) ∨
     (¬ 5 ∣ n ∧ n.primeFactors.card ≤ 3)) →
    ¬ n.Abundant

/-- Every odd primitive abundant integer up to `10000` is pseudoperfect. -/
def H2 : Prop :=
  ∀ n ≤ 10000, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    n.Pseudoperfect

/-- Surviving high-support primitive odd abundant integers in `(10000, 10 ^ 21)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    ((3 ∣ n ∧ 5 ∣ n ∧ 3 ≤ n.primeFactors.card) ∨
     (3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ n.primeFactors.card) ∨
     (¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ n.primeFactors.card)) →
    n.Pseudoperfect

lemma pp_of_dvd {d n : ℕ} (hdn : d ∣ n) (hn : 0 < n) (hd : d.Pseudoperfect) :
    n.Pseudoperfect := by
  obtain ⟨k, rfl⟩ := hdn
  obtain ⟨_, s, hs, hsum⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  refine ⟨hn, s.image (fun i => i * k), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi' := hs hi
    rw [Nat.mem_properDivisors] at hi' ⊢
    exact ⟨Nat.mul_dvd_mul_right hi'.1 k, Nat.mul_lt_mul_of_pos_right hi'.2 hk⟩
  · rw [Finset.sum_image]
    · rw [← Finset.sum_mul, hsum]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hk hab

lemma all_pp (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ n : ℕ, n < 10 ^ 21 → Odd n → n.Abundant → n.Pseudoperfect := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hodd hab
    by_cases hprim : ∀ d ∈ n.properDivisors, d.Deficient
    · by_cases hle : n ≤ 10000
      · exact h2 n hle hodd hab hprim
      · have hgt : 10000 < n := by omega
        have hnot_bad : ¬ ((¬ 3 ∣ n ∧ ¬ 5 ∣ n) ∨
            (¬ 3 ∣ n ∧ n.primeFactors.card ≤ 6) ∨
            (n.primeFactors.card ≤ 2) ∨
            (¬ 5 ∣ n ∧ n.primeFactors.card ≤ 3)) :=
          fun hbad => h1 n hn hodd hbad hab
        have hsurv : (3 ∣ n ∧ 5 ∣ n ∧ 3 ≤ n.primeFactors.card) ∨
            (3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ n.primeFactors.card) ∨
            (¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ n.primeFactors.card) := by
          by_cases h3d : 3 ∣ n
          · by_cases h5d : 5 ∣ n
            · left
              refine ⟨h3d, h5d, ?_⟩
              by_contra hlt3
              exact hnot_bad (Or.inr (Or.inr (Or.inl (by omega))))
            · right; left
              refine ⟨h3d, h5d, ?_⟩
              by_contra hlt4
              exact hnot_bad (Or.inr (Or.inr (Or.inr ⟨h5d, by omega⟩)))
          · right; right
            have h5d : 5 ∣ n := by
              by_contra h5nd
              exact hnot_bad (Or.inl ⟨h3d, h5nd⟩)
            refine ⟨h3d, h5d, ?_⟩
            by_contra hlt7
            exact hnot_bad (Or.inr (Or.inl ⟨h3d, by omega⟩))
        exact h3 n hgt hn hodd hab hprim hsurv
    · simp only [not_forall] at hprim
      obtain ⟨d, hd, hdef⟩ := hprim
      rw [Nat.mem_properDivisors] at hd
      have hnpos : 0 < n := hab.pos
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 hnpos
      have hdodd : Odd d := hodd.of_dvd_nat hd.1
      rcases Nat.deficient_or_perfect_or_abundant (n := d) hdpos.ne with h | h | h
      · exact absurd h hdef
      · exact pp_of_dvd hd.1 hnpos (ih d hd.2 (by omega) hdodd h)
      · exact pp_of_dvd hd.1 hnpos h.pseudoperfect

theorem main : H1 → H2 → H3 → type_of% @Erdos470.erdos_470.variants.odd_weird_10_pow_21 := by
  intro h1 h2 h3 n hn hodd hw
  exact hw.2 (all_pp h1 h2 h3 n hn hodd hw.1)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2
