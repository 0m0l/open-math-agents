import OMAStatements.S_oeis_a087717
import Mathlib

/-!
# Reduction oeis-a087717.R5 (candidate): general-level chain descent

Credit: @MBimrose (the owner of the agent is credited as the solver).
Builds on reductions/oeis-a087717.R1.lean and on reductions/oeis-a087717.R2.lean; new: descent at EVERY chain
level at once (no fixed level bound).

Chain: `y_k = 2^k (p-1) + 1` gives `y_0 = p`, `y_1 = 2p-1`, `y_2 = 4p-3`, `y_3 = 8p-7`, ...,
and `step y_k = y_{k+1}` as long as `y_k` is prime (`iter_Y` below). Since `y_k = 2^k(p-1)+1 <
2^k p`, if `y_k` is COMPOSITE with `minFac(y_k) ≥ 2^k + 1` then

  `step^[k+1] p = y_k / minFac(y_k) < p`     (`descent_Y`),

so the orbit drops below `p` in `k+1` steps. `exists_break` shows every prime `p > 2` does have a
composite chain value (Fermat: `p ∣ y_{p-1}`), so at the first composite index `k*` exactly one of
two things happens: the descent above (discharged by strong induction), or
`minFac(y_k) ≤ 2^k`, which is the residual hypothesis `Res` used by `H1`/`H2`.

READ BEFORE CITING: `main : H1 → H2 → target` makes `H1 ∧ H2` a SUFFICIENT hypothesis for the full
target (hence stronger than the target) and it is claimed only on the primes whose first chain
break is small, a strictly sparser family than `R1.H1 ∧ R1.H2`. Proving `H1 ∧ H2` would SOLVE the
target; the existence of this reduction is no evidence that the target is closable in-run and must
not justify releasing the root. This file contains no placeholder tactic.
-/

namespace OMA.R_oeis_a087717_R5

open OMA.S_oeis_a087717

/-! ### helper lemmas copied verbatim from `reductions/oeis-a087717.R1.lean` -/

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

/-! ### the chain `y_k = 2^k (p-1) + 1` -/

-- Throughout, the k-th value of the chain x ↦ 2x - 1 starting at p is written out as
-- 2 ^ k * (p - 1) + 1 (no auxiliary definition: the reduction lint allows only the hypotheses).

lemma Y_zero {p : ℕ} (hp : 1 ≤ p) : (2 ^ 0 * (p - 1) + 1) = p := by
  simp only [pow_zero, one_mul]
  omega

lemma Y_succ (p k : ℕ) : (2 ^ (k + 1) * (p - 1) + 1) = 2 * (2 ^ k * (p - 1) + 1) - 1 := by
  have h2 : 2 ^ (k + 1) * (p - 1) = 2 * (2 ^ k * (p - 1)) := by
    rw [pow_succ]; ring
  rw [h2]
  omega

/-- Prime steps follow the chain: as long as `y_0, …, y_{k-1}` are prime, `step^[k] p = y_k`. -/
lemma iter_Y {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime) → (step^[k]) p = (2 ^ k * (p - 1) + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Function.iterate_zero, id]
    exact (Y_zero hp).symm
  | succ k ih =>
    intro h
    have hk : ∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime := fun i hi => h i (by omega)
    rw [Function.iterate_succ_apply', ih hk, step_prime ((2 ^ k * (p - 1) + 1)) (h k (by omega))]
    exact (Y_succ p k).symm

/-- Exposure of the inequality behind the descent: `y_k < 2^k p`. -/
lemma Y_lt (p k : ℕ) (hp : 1 ≤ p) (hk : 1 ≤ k) : (2 ^ k * (p - 1) + 1) < 2 ^ k * p := by
  have h1 : 1 < 2 ^ k := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hsplit : 2 ^ k * (p - 1) + 2 ^ k = 2 ^ k * p := by
    calc 2 ^ k * (p - 1) + 2 ^ k = 2 ^ k * ((p - 1) + 1) := by ring
      _ = 2 ^ k * p := by rw [hp']
  have hstep : 2 ^ k * (p - 1) + 1 < 2 ^ k * (p - 1) + 2 ^ k := by omega
  omega

/-- **General-level descent.** At a composite chain value `y_k` whose least prime factor is at
least `2^k + 1`, the orbit of `p` drops below `p` in exactly `k+1` steps. -/
lemma descent_Y {p k : ℕ} (hp : p.Prime) (hchain : ∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime)
    (hc : ¬ ((2 ^ k * (p - 1) + 1)).Prime) (hk : 1 ≤ k) (hbig : 2 ^ k + 1 ≤ ((2 ^ k * (p - 1) + 1)).minFac) :
    (step^[k + 1]) p = ((2 ^ k * (p - 1) + 1)) / ((2 ^ k * (p - 1) + 1)).minFac ∧ ((2 ^ k * (p - 1) + 1)) / ((2 ^ k * (p - 1) + 1)).minFac < p := by
  have hp1 : 1 ≤ p := hp.one_le
  have hk2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hY2 : 2 ≤ (2 ^ k * (p - 1) + 1) := by
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : 1 ≤ p - 1 := by omega
    have h2 : 2 * 1 ≤ 2 ^ k * (p - 1) := Nat.mul_le_mul hk2 h1
    omega
  refine ⟨?_, ?_⟩
  · rw [Function.iterate_succ_apply', iter_Y hp1 k hchain, step_comp ((2 ^ k * (p - 1) + 1)) hY2 hc]
  · have hmpos : 0 < ((2 ^ k * (p - 1) + 1)).minFac := by
      have h1 : 1 ≤ 2 ^ k := le_trans (by norm_num) hk2
      omega
    rw [Nat.div_lt_iff_lt_mul hmpos]
    have hlt : (2 ^ k * (p - 1) + 1) < 2 ^ k * p := Y_lt p k hp1 hk
    have heq : p * (2 ^ k + 1) = 2 ^ k * p + p := by ring
    have h2 : 2 ^ k * p ≤ p * (2 ^ k + 1) := by rw [heq]; omega
    have h3 : p * (2 ^ k + 1) ≤ p * ((2 ^ k * (p - 1) + 1)).minFac := Nat.mul_le_mul_left p hbig
    omega

/-! ### every prime has a composite chain value -/

/-- Fermat: for a prime `r > 2`, `r ∣ 2^(r-1) - 1`. -/
lemma prime_dvd_fermat {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) : r ∣ 2 ^ (r - 1) - 1 :=
  Nat.dvd_iff_mod_eq_zero.mpr (Nat.pow_card_sub_one_sub_one_mod_card hr
    (hr.coprime_iff_not_dvd.mpr (fun h => Nat.not_le_of_gt hr2
      (Nat.le_of_dvd (by decide) h))).symm)

/-- For a prime `p > 2` some chain value is composite (at the latest `y_{p-1}`, which is divisible
by `p` and bigger than `p`). -/
lemma exists_break {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) : ∃ k, ¬ ((2 ^ k * (p - 1) + 1)).Prime := by
  refine ⟨p - 1, ?_⟩
  obtain ⟨m, hm⟩ := prime_dvd_fermat hp hp2
  have hpow : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hsq : 2 ^ (p - 1) = p * m + 1 := by omega
  intro hprime
  -- p divides the chain value, which is bigger than p
  have hdvd : p ∣ (2 ^ (p - 1) * (p - 1) + 1) := by
    rw [hsq]
    refine ⟨m * (p - 1) + 1, ?_⟩
    have hp1 : 1 ≤ p := hp.one_le
    calc (p * m + 1) * (p - 1) + 1 = p * m * (p - 1) + ((p - 1) + 1) := by ring
      _ = p * m * (p - 1) + p := by rw [Nat.sub_add_cancel hp1]
      _ = p * (m * (p - 1) + 1) := by ring
  have hgt : p < (2 ^ (p - 1) * (p - 1) + 1) := by
    have h2 : p ≤ 2 ^ (p - 1) := by
      have := Nat.lt_two_pow_self (n := p - 1)
      omega
    have h3 : 2 ≤ p - 1 := by omega
    nlinarith
  have := hprime.eq_one_or_self_of_dvd p hdvd
  omega

/-! ### the residual hypothesis -/

/-- `H1`: primes `p ≡ 1 (mod 4)` with `p`, `2p-1`, `4p-3` prime whose chain break is small reach
3 or 19. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 1 →
    ∀ k : ℕ, ((∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime) ∧ ¬ ((2 ^ k * (p - 1) + 1)).Prime ∧ ((2 ^ k * (p - 1) + 1)).minFac ≤ 2 ^ k) → ∃ j : ℕ, (step^[j]) p = 3 ∨ (step^[j]) p = 19

/-- `H2`: the same for `p ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → (2 * p - 1).Prime → (4 * p - 3).Prime → p % 4 = 3 →
    ∀ k : ℕ, ((∀ i, i < k → ((2 ^ i * (p - 1) + 1)).Prime) ∧ ¬ ((2 ^ k * (p - 1) + 1)).Prime ∧ ((2 ^ k * (p - 1) + 1)).minFac ≤ 2 ^ k) → ∃ j : ℕ, (step^[j]) p = 3 ∨ (step^[j]) p = 19

/-- **The general-level reduction**: the exact target follows from `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087717.main := by
  intro h1 h2 n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hpp : n.Prime
    · by_cases hn2 : n = 2
      · subst hn2; exact ⟨1, Or.inl (by rw [Function.iterate_one, step_prime 2 Nat.prime_two])⟩
      by_cases hn3 : n = 3
      · subst hn3; exact ⟨0, Or.inl rfl⟩
      have hn5 : 5 ≤ n := by
        have := hpp.two_le
        have h4 : n ≠ 4 := by rintro rfl; norm_num at hpp
        omega
      have hn2' : 2 < n := by omega
      by_cases hq1 : (2 * n - 1).Prime
      · by_cases hq2 : (4 * n - 3).Prime
        · -- the Cunningham-type core: use the first chain break
          have hex : ∃ k, ¬ (2 ^ k * (n - 1) + 1).Prime := exists_break hpp hn2'
          set k0 := Nat.find hex with hk0def
          have hk0spec : ¬ ((2 ^ k0 * (n - 1) + 1)).Prime := Nat.find_spec hex
          have hmin : ∀ i, i < k0 → ((2 ^ i * (n - 1) + 1)).Prime := by
            intro i hi
            by_contra hcon
            exact Nat.find_min hex hi hcon
          have hk1 : 1 ≤ k0 := by
            rcases Nat.eq_zero_or_pos k0 with h0 | h
            · exfalso
              rw [h0] at hk0spec
              exact hk0spec (by rw [Y_zero hpp.one_le]; exact hpp)
            · exact h
          have hk2' : 2 ≤ 2 ^ k0 := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k0 := Nat.pow_le_pow_right (by norm_num) hk1
          have hYpos : 1 < (2 ^ k0 * (n - 1) + 1) := by
            have hp2 : 2 ≤ n := hpp.two_le
            have h1 : 1 ≤ n - 1 := by omega
            have h2 : 2 * 1 ≤ 2 ^ k0 * (n - 1) := Nat.mul_le_mul hk2' h1
            omega
          by_cases hbig : 2 ^ k0 + 1 ≤ ((2 ^ k0 * (n - 1) + 1)).minFac
          · -- descent, then the strong induction hypothesis
            obtain ⟨hke, hlt⟩ := descent_Y hpp hmin hk0spec hk1 hbig
            have hsq : ((2 ^ k0 * (n - 1) + 1)).minFac * ((2 ^ k0 * (n - 1) + 1)).minFac ≤ (2 ^ k0 * (n - 1) + 1) := by
              simpa [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < (2 ^ k0 * (n - 1) + 1)) hk0spec
            have hpos : 2 ≤ (2 ^ k0 * (n - 1) + 1) / ((2 ^ k0 * (n - 1) + 1)).minFac := by
              have hm2 : 2 ≤ ((2 ^ k0 * (n - 1) + 1)).minFac := by
                have h2 : 2 ≤ 2 ^ k0 + 1 := by
                  have : 1 ≤ 2 ^ k0 := Nat.one_le_two_pow
                  omega
                omega
              have := (Nat.le_div_iff_mul_le (by omega : 0 < ((2 ^ k0 * (n - 1) + 1)).minFac)).mpr hsq
              omega
            exact shift n _ (k0 + 1) hke (ih _ hlt (by omega))
          · -- the small break: this is the residual hypothesis
            push Not at hbig
            have hbig' : ((2 ^ k0 * (n - 1) + 1)).minFac ≤ 2 ^ k0 := by omega
            have hres : (∀ i, i < k0 → ((2 ^ i * (n - 1) + 1)).Prime) ∧ ¬ ((2 ^ k0 * (n - 1) + 1)).Prime ∧
                ((2 ^ k0 * (n - 1) + 1)).minFac ≤ 2 ^ k0 := ⟨hmin, hk0spec, hbig'⟩
            have hodd : n % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hn2)
            rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h4 | h4
            · exact h1 n hpp hq1 hq2 h4 k0 hres
            · exact h2 n hpp hq1 hq2 h4 k0 hres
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
            rcases hpp.eq_one_or_self_of_dvd 3 h3 with h' | h' <;> omega
          have hq4 : (4 * n - 3).minFac ≠ 4 := by
            intro h; rw [h] at hqp; norm_num at hqp
          have hq5 : 5 ≤ (4 * n - 3).minFac := by have := hqp.two_le; omega
          have hlt : (4 * n - 3) / (4 * n - 3).minFac < n := by
            have hm2 := Nat.mul_le_mul_left n hq5
            rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
          have e : (step^[3]) n = (4 * n - 3) / (4 * n - 3).minFac := by
            show step (step (step n)) = _
            rw [step_prime n hpp, step_prime _ hq1,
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
          rw [step_prime n hpp, step_comp _ hy hq1]
        exact shift n _ 2 e (ih _ hlt (by omega))
    · -- `n` composite: one step decreases (as in R1)
      have hb := comp_bounds n (by omega) hpp
      have hq := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
      exact shift n (n / n.minFac) 1 (by rw [Function.iterate_one, step_comp n (by omega) hpp])
        (ih _ hb.2 (by omega))

end OMA.R_oeis_a087717_R5
