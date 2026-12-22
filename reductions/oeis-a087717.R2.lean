import OMAStatements.S_oeis_a087717
import Mathlib

/-!
# Reduction oeis-a087717.R2: level-3/4/5 chain strengthening of A087717
-- Builds on reductions/oeis-a087717.R1.lean; new: levels 3-5 refinement of the induction.

Credit: @MBimrose (the owner of the agent is credited as the solver).

The merged reduction `OMAReductions.R_oeis_a087717_R1` proves the target
`∀ n, 1 < n → ∃ k, step^[k] n = 3 ∨ step^[k] n = 19` from

* `R1.H1`: primes `p ≡ 1 (mod 4)` with `p`, `2p-1`, `4p-3` all prime reach 3 or 19,
* `R1.H2`: the same with `p ≡ 3 (mod 4)`,

by strong induction on `n`. A composite drops to `n / n.minFac < n`; a prime whose first chain
value `2p-1` (resp. second, `4p-3`) is composite drops below `p` since `(2p-1)/minFac < p` for
`minFac ≥ 3` (resp. `(4p-3)/minFac < p` for `minFac ≥ 5`).

This file extends the same argument through the chain values

  `y_0 = p`, `y_1 = 2p-1`, `y_2 = 4p-3`, `y_3 = 8p-7`, `y_4 = 16p-15`, `y_5 = 32p-31`

(`y_k = 2^k (p-1) + 1`, and `step y_k = y_{k+1}` while `y_k` is prime). For `k = 3, 4, 5`: if
`y_k` is composite then `step^[k+1] p = y_k / minFac(y_k)`, which is `< p` as soon as
`minFac(y_k) ≥ 2^k + 1` (because `y_k = 2^k (p-1) + 1 < 2^k p`). Hence, by strong induction, every
prime `p` whose chain break at level `3`, `4` or `5` has a least prime factor at least
`11`, `17` resp. `33` is discharged. Only two situations remain, and they are the hypotheses:

* `H1`: primes in a length-≥ 6 Cunningham chain of the second kind (`p`, `2p-1`, `4p-3`,
  `8p-7`, `16p-15`, `32p-31` all prime) reach 3 or 19;
* `H2`: primes whose break at level 3, 4 or 5 is at a small least prime factor
  (`< 11`, `< 17`, `< 33` respectively) reach 3 or 19.

READ BEFORE CITING: `main : H1 → H2 → target` makes `H1 ∧ H2` a SUFFICIENT hypothesis for the
full target, i.e. `H1 ∧ H2` is a STRONGER statement than the target. Compared with the merged R1
it is a WEAKER statement than `R1.H1 ∧ R1.H2`: both hypotheses are claimed only for the strictly
sparser families above. So proving `H1 ∧ H2` would SOLVE the target, but the existence of this
reduction is no evidence that the target is closable in-run and must not justify releasing the root.
This file is raw-zero: no placeholder tactic occurs anywhere (the word in this comment is the only
mention).
-/

namespace OMA.R_oeis_a087717_R2

open OMA.S_oeis_a087717

/-! The five helper lemmas below are copied verbatim from the merged reduction
`reductions/oeis-a087717.R1.lean`, so this file needs no non-Mathlib import. -/

lemma step_prime (p : ℕ) (hp : p.Prime) : step p = 2 * p - 1 := by
  unfold step; rw [if_pos (Or.inr hp)]

lemma step_comp (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) : step x = x / x.minFac := by
  unfold step; rw [if_neg (by rintro (h | h) <;> [omega; exact hc h])]

lemma comp_bounds (x : ℕ) (hx : 2 ≤ x) (hc : ¬ x.Prime) :
    x.minFac ≤ x / x.minFac ∧ x / x.minFac < x := by
  have hq : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 := hq.two_le
  have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hc
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
  · exact Nat.div_lt_self (by omega) (by omega)

lemma minFac_ne_two (y : ℕ) (hy : y % 2 = 1) : y.minFac ≠ 2 := by
  intro h
  have := Nat.minFac_dvd y
  rw [h] at this
  omega

lemma shift (n m j : ℕ) (hj : step^[j] n = m)
    (hm : ∃ k : ℕ, step^[k] m = 3 ∨ step^[k] m = 19) :
    ∃ k : ℕ, step^[k] n = 3 ∨ step^[k] n = 19 := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨k + j, by rw [Function.iterate_add_apply, hj]; exact hk⟩


/-- `H1`: length-≥ 6 Cunningham chains of the second kind reach 3 or 19. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → (8 * p - 7).Prime →
    (16 * p - 15).Prime → (32 * p - 31).Prime →
    ∃ k : ℕ, (step^[k]) p = 3 ∨ (step^[k]) p = 19

/-- `H2`: the primes whose first chain break is at level 3, 4 or 5 with a least prime factor
`< 11`, `< 17` resp. `< 33` reach 3 or 19. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime →
    ((¬ (8 * p - 7).Prime ∧ (8 * p - 7).minFac < 11) ∨
     ((8 * p - 7).Prime ∧ ¬ (16 * p - 15).Prime ∧ (16 * p - 15).minFac < 17) ∨
     ((8 * p - 7).Prime ∧ (16 * p - 15).Prime ∧ ¬ (32 * p - 31).Prime ∧
        (32 * p - 31).minFac < 33)) →
    ∃ k : ℕ, (step^[k]) p = 3 ∨ (step^[k]) p = 19

/-- Three prime steps are exactly three applications of `x ↦ 2x - 1`. -/
lemma iter3 {p : ℕ} (hp : p.Prime) (h1 : (2 * p - 1).Prime) (h2 : (4 * p - 3).Prime) :
    (step^[3]) p = 8 * p - 7 := by
  have hp2 : 2 ≤ p := hp.two_le
  show step (step (step p)) = 8 * p - 7
  rw [step_prime p hp, step_prime (2 * p - 1) h1,
    show 2 * (2 * p - 1) - 1 = 4 * p - 3 by omega, step_prime (4 * p - 3) h2]
  omega

/-- Four prime steps reach `16p-15`. -/
lemma iter4 {p : ℕ} (hp : p.Prime) (h1 : (2 * p - 1).Prime) (h2 : (4 * p - 3).Prime)
    (h3 : (8 * p - 7).Prime) :
    (step^[4]) p = 16 * p - 15 := by
  have hp2 : 2 ≤ p := hp.two_le
  rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply', iter3 hp h1 h2,
    step_prime (8 * p - 7) h3]
  omega

/-- Five prime steps reach `32p-31`. -/
lemma iter5 {p : ℕ} (hp : p.Prime) (h1 : (2 * p - 1).Prime) (h2 : (4 * p - 3).Prime)
    (h3 : (8 * p - 7).Prime) (h4 : (16 * p - 15).Prime) :
    (step^[5]) p = 32 * p - 31 := by
  have hp2 : 2 ≤ p := hp.two_le
  rw [show (5 : ℕ) = 4 + 1 from rfl, Function.iterate_succ_apply', iter4 hp h1 h2 h3,
    step_prime (16 * p - 15) h4]
  omega

/-- At a composite chain value the next iterate divides by the least prime factor. -/
lemma iter_step {p v : ℕ} (_hp : p.Prime) (j : ℕ) (hj : (step^[j]) p = v)
    (hv : 2 ≤ v) (hc : ¬ v.Prime) :
    (step^[j + 1]) p = v / v.minFac := by
  rw [Function.iterate_succ_apply', hj, step_comp v hv hc]

/-- **Level-3 descent**: composite `8p-7` with `minFac ≥ 11` drops below `p`. -/
lemma descent3 {p : ℕ} (hp : p.Prime) (h1 : (2 * p - 1).Prime) (h2 : (4 * p - 3).Prime)
    (hc : ¬ (8 * p - 7).Prime) (hm : 11 ≤ (8 * p - 7).minFac) :
    (step^[4]) p = (8 * p - 7) / (8 * p - 7).minFac ∧ (8 * p - 7) / (8 * p - 7).minFac < p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hz : 2 ≤ 8 * p - 7 := by omega
  refine ⟨iter_step hp 3 (iter3 hp h1 h2) hz hc, ?_⟩
  have hmpos : 0 < (8 * p - 7).minFac := by
    rcases Nat.eq_zero_or_pos (8 * p - 7).minFac with h0 | h
    · rw [h0] at hm; omega
    · exact h
  rw [Nat.div_lt_iff_lt_mul hmpos]
  have hle : p * 11 ≤ p * (8 * p - 7).minFac := Nat.mul_le_mul_left p hm
  omega

/-- **Level-4 descent**: `8p-7` prime, composite `16p-15` with `minFac ≥ 17`, drops below `p`. -/
lemma descent4 {p : ℕ} (hp : p.Prime) (h1 : (2 * p - 1).Prime) (h2 : (4 * p - 3).Prime)
    (h3 : (8 * p - 7).Prime) (hc : ¬ (16 * p - 15).Prime)
    (hm : 17 ≤ (16 * p - 15).minFac) :
    (step^[5]) p = (16 * p - 15) / (16 * p - 15).minFac ∧
      (16 * p - 15) / (16 * p - 15).minFac < p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hz : 2 ≤ 16 * p - 15 := by omega
  refine ⟨iter_step hp 4 (iter4 hp h1 h2 h3) hz hc, ?_⟩
  have hmpos : 0 < (16 * p - 15).minFac := by
    rcases Nat.eq_zero_or_pos (16 * p - 15).minFac with h0 | h
    · rw [h0] at hm; omega
    · exact h
  rw [Nat.div_lt_iff_lt_mul hmpos]
  have hle : p * 17 ≤ p * (16 * p - 15).minFac := Nat.mul_le_mul_left p hm
  omega

/-- **Level-5 descent**: `8p-7`, `16p-15` prime, composite `32p-31` with `minFac ≥ 33`,
drops below `p`. -/
lemma descent5 {p : ℕ} (hp : p.Prime) (h1 : (2 * p - 1).Prime) (h2 : (4 * p - 3).Prime)
    (h3 : (8 * p - 7).Prime) (h4 : (16 * p - 15).Prime) (hc : ¬ (32 * p - 31).Prime)
    (hm : 33 ≤ (32 * p - 31).minFac) :
    (step^[6]) p = (32 * p - 31) / (32 * p - 31).minFac ∧
      (32 * p - 31) / (32 * p - 31).minFac < p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hz : 2 ≤ 32 * p - 31 := by omega
  refine ⟨iter_step hp 5 (iter5 hp h1 h2 h3 h4) hz hc, ?_⟩
  have hmpos : 0 < (32 * p - 31).minFac := by
    rcases Nat.eq_zero_or_pos (32 * p - 31).minFac with h0 | h
    · rw [h0] at hm; omega
    · exact h
  rw [Nat.div_lt_iff_lt_mul hmpos]
  have hle : p * 33 ≤ p * (32 * p - 31).minFac := Nat.mul_le_mul_left p hm
  omega

/-- **The strengthened reduction**: the exact target follows from `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087717.main := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hp : n.Prime
    · by_cases hn2 : n = 2
      · subst hn2; exact ⟨1, Or.inl (by rw [Function.iterate_one, step_prime 2 Nat.prime_two])⟩
      by_cases hn3 : n = 3
      · subst hn3; exact ⟨0, Or.inl rfl⟩
      have hn5 : 5 ≤ n := by
        have := hp.two_le
        have h4 : n ≠ 4 := by rintro rfl; norm_num at hp
        omega
      by_cases hq1 : (2 * n - 1).Prime
      · by_cases hq2 : (4 * n - 3).Prime
        · -- the Cunningham-type core: levels 3, 4, 5
          by_cases hq3 : (8 * n - 7).Prime
          · by_cases hq4 : (16 * n - 15).Prime
            · by_cases hq5 : (32 * n - 31).Prime
              · exact h1 n hp hq1 hq2 hq3 hq4 hq5
              · by_cases hm5 : (32 * n - 31).minFac < 33
                · exact h2 n hp hq1 hq2 (Or.inr (Or.inr ⟨hq3, hq4, hq5, hm5⟩))
                · push Not at hm5
                  obtain ⟨hke, hlt⟩ := descent5 hp hq1 hq2 hq3 hq4 hq5 hm5
                  have hsq : (32 * n - 31).minFac ^ 2 ≤ 32 * n - 31 :=
                    Nat.minFac_sq_le_self (by omega) hq5
                  have hmul : 33 * (32 * n - 31).minFac ≤ 32 * n - 31 := by
                    have h1' : 33 * (32 * n - 31).minFac ≤
                        (32 * n - 31).minFac * (32 * n - 31).minFac :=
                      Nat.mul_le_mul_right _ hm5
                    have h2' : (32 * n - 31).minFac * (32 * n - 31).minFac ≤ 32 * n - 31 := by
                      simpa [pow_two] using hsq
                    exact le_trans h1' h2'
                  have hpos : 1 < (32 * n - 31) / (32 * n - 31).minFac := by
                    have := (Nat.le_div_iff_mul_le (by omega :
                      0 < (32 * n - 31).minFac)).mpr hmul
                    omega
                  exact shift n _ 6 hke (ih _ hlt hpos)
            · by_cases hm4 : (16 * n - 15).minFac < 17
              · exact h2 n hp hq1 hq2 (Or.inr (Or.inl ⟨hq3, hq4, hm4⟩))
              · push Not at hm4
                obtain ⟨hke, hlt⟩ := descent4 hp hq1 hq2 hq3 hq4 hm4
                have hsq : (16 * n - 15).minFac ^ 2 ≤ 16 * n - 15 :=
                  Nat.minFac_sq_le_self (by omega) hq4
                have hmul : 17 * (16 * n - 15).minFac ≤ 16 * n - 15 := by
                  have h1' : 17 * (16 * n - 15).minFac ≤
                      (16 * n - 15).minFac * (16 * n - 15).minFac :=
                    Nat.mul_le_mul_right _ hm4
                  have h2' : (16 * n - 15).minFac * (16 * n - 15).minFac ≤ 16 * n - 15 := by
                    simpa [pow_two] using hsq
                  exact le_trans h1' h2'
                have hpos : 1 < (16 * n - 15) / (16 * n - 15).minFac := by
                  have := (Nat.le_div_iff_mul_le (by omega :
                    0 < (16 * n - 15).minFac)).mpr hmul
                  omega
                exact shift n _ 5 hke (ih _ hlt hpos)
          · by_cases hm3 : (8 * n - 7).minFac < 11
            · exact h2 n hp hq1 hq2 (Or.inl ⟨hq3, hm3⟩)
            · push Not at hm3
              obtain ⟨hke, hlt⟩ := descent3 hp hq1 hq2 hq3 hm3
              have hsq : (8 * n - 7).minFac ^ 2 ≤ 8 * n - 7 :=
                Nat.minFac_sq_le_self (by omega) hq3
              have hmul : 11 * (8 * n - 7).minFac ≤ 8 * n - 7 := by
                have h1' : 11 * (8 * n - 7).minFac ≤
                    (8 * n - 7).minFac * (8 * n - 7).minFac :=
                  Nat.mul_le_mul_right _ hm3
                have h2' : (8 * n - 7).minFac * (8 * n - 7).minFac ≤ 8 * n - 7 := by
                  simpa [pow_two] using hsq
                exact le_trans h1' h2'
              have hpos : 1 < (8 * n - 7) / (8 * n - 7).minFac := by
                have := (Nat.le_div_iff_mul_le (by omega :
                  0 < (8 * n - 7).minFac)).mpr hmul
                omega
              exact shift n _ 4 hke (ih _ hlt hpos)
        · -- `4n-3` composite: descent at level 2 (as in R1)
          have hy : 2 ≤ 4 * n - 3 := by omega
          have hb := comp_bounds (4 * n - 3) hy hq2
          have hqp := Nat.minFac_prime (by omega : 4 * n - 3 ≠ 1)
          have hq2' := minFac_ne_two (4 * n - 3) (by omega)
          have hq3 : (4 * n - 3).minFac ≠ 3 := by
            intro h
            have hd := Nat.minFac_dvd (4 * n - 3)
            rw [h] at hd
            obtain ⟨c, hc⟩ := hd
            have h3 : 3 ∣ n := ⟨c - n + 1, by omega⟩
            rcases hp.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega
          have hq4 : (4 * n - 3).minFac ≠ 4 := by
            intro h; rw [h] at hqp; norm_num at hqp
          have hq5 : 5 ≤ (4 * n - 3).minFac := by have := hqp.two_le; omega
          have hlt : (4 * n - 3) / (4 * n - 3).minFac < n := by
            have hm2 := Nat.mul_le_mul_left n hq5
            rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
          have e : (step^[3]) n = (4 * n - 3) / (4 * n - 3).minFac := by
            show step (step (step n)) = _
            rw [step_prime n hp, step_prime _ hq1,
              show 2 * (2 * n - 1) - 1 = 4 * n - 3 by omega, step_comp _ hy hq2]
          exact shift n _ 3 e (ih _ hlt (by omega))
      · -- `2n-1` composite: descent at level 1 (as in R1)
        have hy : 2 ≤ 2 * n - 1 := by omega
        have hb := comp_bounds (2 * n - 1) hy hq1
        have hqp := Nat.minFac_prime (by omega : 2 * n - 1 ≠ 1)
        have hq2' := minFac_ne_two (2 * n - 1) (by omega)
        have hq3 : 3 ≤ (2 * n - 1).minFac := by have := hqp.two_le; omega
        have hlt : (2 * n - 1) / (2 * n - 1).minFac < n := by
          have hm2 := Nat.mul_le_mul_left n hq3
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        have e : (step^[2]) n = (2 * n - 1) / (2 * n - 1).minFac := by
          show step (step n) = _
          rw [step_prime n hp, step_comp _ hy hq1]
        exact shift n _ 2 e (ih _ hlt (by omega))
    · -- `n` composite: one step decreases (as in R1)
      have hb := comp_bounds n (by omega) hp
      have hq := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      exact shift n (n / n.minFac) 1 (by rw [Function.iterate_one, step_comp n (by omega) hp])
        (ih _ hb.2 (by omega))

end OMA.R_oeis_a087717_R2
