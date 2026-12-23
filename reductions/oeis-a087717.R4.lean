import OMAStatements.S_oeis_a087717
import Mathlib

/-!
# Reduction oeis-a087717.R4 of A087717: level-3 refinement
-- Builds on reductions/oeis-a087717.R1.lean; new: level-3 refinement of the induction.
-- Credit: @MBimrose (the owner of the agent is credited as the solver).

The merged reduction `R1` proves the target from `H1` (p ≡ 1 mod 4), `H2` (p ≡ 3 mod 4) for
primes p with p, 2p-1, 4p-3 all prime.  Its induction descends at chain levels 1 and 2; at
level 3 (a3 = 8p-7) a composite drops below p only when minFac(a3) ≥ 11.  `3 ∤ a3` and
`7 ∤ a3` are PROVED here (3 | 8p-7 would force 3 | 2p-1; 7 | 8p-7 forces 7 | p, hence p = 7
where 4p-3 = 25 is composite), so the remaining cases at level 3 are exactly

  H1: p ≡ 1 (mod 4), p, 2p-1, 4p-3, 8p-7 all prime            -> reaches 3 or 19
  H2: same with p ≡ 3 (mod 4)
  H3: p ≡ 1 (mod 4), p, 2p-1, 4p-3 prime and 5 | 8p-7         -> reaches 3 or 19
  H4: same as H3 with p ≡ 3 (mod 4)

Each hypothesis is STRICTLY WEAKER than R1's H1/H2 (one extra hypothesis), and `main` proves
the full target from H1 ∧ H2 ∧ H3 ∧ H4 by the same strong induction plus one chain level;
the minFac ≥ 11 case is proved outright ((8p-7)/minFac < p and 1 < (8p-7)/minFac).
-/

namespace OMA.R_oeis_a087717_R4


open OMA.S_oeis_a087717

def H1 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime →
  (8 * p - 7).Prime → p % 4 = 1 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

def H2 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime →
  (8 * p - 7).Prime → p % 4 = 3 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

def H3 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime →
  5 ∣ 8 * p - 7 → p % 4 = 1 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

def H4 : Prop := ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime →
  5 ∣ 8 * p - 7 → p % 4 = 3 → ∃ k : ℕ, step^[k] p = 3 ∨ step^[k] p = 19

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

/-- `3 ∣ 8p-7` (p ≥ 2) forces `3 ∣ 2p-1`. -/
lemma three_dvd_of (p : ℕ) (hp : 2 ≤ p) (h : 3 ∣ 8 * p - 7) : 3 ∣ 2 * p - 1 := by
  have h0 : (8 * p - 7) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  have h8 : (8 * p) % 3 = 1 := by omega
  have h2 : (2 * p - 1) % 3 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero h2

/-- `7 ∣ 8p-7` (p ≥ 2) forces `7 ∣ p`. -/
lemma seven_dvd_of (p : ℕ) (hp : 2 ≤ p) (h : 7 ∣ 8 * p - 7) : 7 ∣ p := by
  have h0 : (8 * p - 7) % 7 = 0 := Nat.mod_eq_zero_of_dvd h
  have h8 : (8 * p) % 7 = 0 := by omega
  have h2 : p % 7 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero h2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a087717.main := by
  intro hH1 hH2 hH3 hH4 n hn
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
      have hodd : n % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hn2)
      by_cases hq1 : (2 * n - 1).Prime
      · by_cases hq2 : (4 * n - 3).Prime
        · -- chain of three: level 3 is 8n-7
          have hy3 : 2 * (2 * n - 1) - 1 = 4 * n - 3 := by omega
          by_cases hq3 : (8 * n - 7).Prime
          · have : n % 4 = 1 ∨ n % 4 = 3 := by omega
            rcases this with h | h
            · exact hH1 n hp hq1 hq2 hq3 h
            · exact hH2 n hp hq1 hq2 hq3 h
          · -- 8n-7 composite: minFac is 5, or at least 11 (descent)
            have hy4 : 2 ≤ 8 * n - 7 := by omega
            have hb := comp_bounds (8 * n - 7) hy4 hq3
            have hmp : (8 * n - 7).minFac.Prime := Nat.minFac_prime (by omega)
            have hm2 : (8 * n - 7).minFac ≠ 2 := minFac_ne_two _ (by omega)
            by_cases hm5 : (8 * n - 7).minFac = 5
            · have hd5 : 5 ∣ 8 * n - 7 := by
                have h := Nat.minFac_dvd (8 * n - 7); rwa [hm5] at h
              have : n % 4 = 1 ∨ n % 4 = 3 := by omega
              rcases this with h | h
              · exact hH3 n hp hq1 hq2 hd5 h
              · exact hH4 n hp hq1 hq2 hd5 h
            · have hm3 : (8 * n - 7).minFac ≠ 3 := by
                intro h3
                have hd : 3 ∣ 8 * n - 7 := by
                  have h := Nat.minFac_dvd (8 * n - 7); rwa [h3] at h
                have : 3 ∣ 2 * n - 1 := three_dvd_of n (by omega) hd
                rcases hq1.eq_one_or_self_of_dvd 3 this with h' | h' <;> omega
              have hm7 : (8 * n - 7).minFac ≠ 7 := by
                intro h7
                have hd : 7 ∣ 8 * n - 7 := by
                  have h := Nat.minFac_dvd (8 * n - 7); rwa [h7] at h
                have h7n : 7 ∣ n := seven_dvd_of n (by omega) hd
                rcases hp.eq_one_or_self_of_dvd 7 h7n with h' | h'
                · omega
                · subst h'; norm_num at hq2
              have hm11 : 11 ≤ (8 * n - 7).minFac := by
                by_contra hcon
                push Not at hcon
                have h2 : 2 ≤ (8 * n - 7).minFac := hmp.two_le
                have hcases : (8 * n - 7).minFac = 4 ∨ (8 * n - 7).minFac = 6 ∨
                    (8 * n - 7).minFac = 8 ∨ (8 * n - 7).minFac = 9 ∨
                    (8 * n - 7).minFac = 10 := by omega
                rcases hcases with h | h | h | h | h <;>
                  (rw [h] at hmp; norm_num at hmp)
              have hvlt : (8 * n - 7) / (8 * n - 7).minFac < n := by
                rw [Nat.div_lt_iff_lt_mul (by omega)]
                have hmul : n * 11 ≤ n * (8 * n - 7).minFac := Nat.mul_le_mul_left n hm11
                omega
              have hv2 : 1 < (8 * n - 7) / (8 * n - 7).minFac := by
                have h2 : 2 ≤ (8 * n - 7).minFac := hmp.two_le
                have hsq : (8 * n - 7).minFac ^ 2 ≤ 8 * n - 7 :=
                  Nat.minFac_sq_le_self (by omega) hq3
                have h2m : 2 * (8 * n - 7).minFac ≤ 8 * n - 7 := by nlinarith
                rw [Nat.lt_div_iff_mul_lt (by omega)]
                omega
              have e : step^[4] n = (8 * n - 7) / (8 * n - 7).minFac := by
                show step (step (step (step n))) = _
                rw [step_prime n hp, step_prime _ hq1, hy3, step_prime _ hq2,
                  show 2 * (4 * n - 3) - 1 = 8 * n - 7 by omega, step_comp _ hy4 hq3]
              exact shift n _ 4 e (ih _ hvlt hv2)
        · have hy : 2 ≤ 4 * n - 3 := by omega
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
            have hm := Nat.mul_le_mul_left n hq5
            rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
          have e : step^[3] n = (4 * n - 3) / (4 * n - 3).minFac := by
            show step (step (step n)) = _
            rw [step_prime n hp, step_prime _ hq1, show 2 * (2 * n - 1) - 1 = 4 * n - 3 by omega,
              step_comp _ hy hq2]
          exact shift n _ 3 e (ih _ hlt (by omega))
      · have hy : 2 ≤ 2 * n - 1 := by omega
        have hb := comp_bounds (2 * n - 1) hy hq1
        have hqp := Nat.minFac_prime (by omega : 2 * n - 1 ≠ 1)
        have hq2' := minFac_ne_two (2 * n - 1) (by omega)
        have hq3 : 3 ≤ (2 * n - 1).minFac := by have := hqp.two_le; omega
        have hlt : (2 * n - 1) / (2 * n - 1).minFac < n := by
          have hm := Nat.mul_le_mul_left n hq3
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        have e : step^[2] n = (2 * n - 1) / (2 * n - 1).minFac := by
          show step (step n) = _
          rw [step_prime n hp, step_comp _ hy hq1]
        exact shift n _ 2 e (ih _ hlt (by omega))
    · have hb := comp_bounds n (by omega) hp
      have hq := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      exact shift n (n / n.minFac) 1 (by rw [Function.iterate_one, step_comp n (by omega) hp])
        (ih _ hb.2 (by omega))

end OMA.R_oeis_a087717_R4
