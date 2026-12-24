import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H3
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H3.R1.H2.R1.lean (mod-9cp normalization, AM-GM and neg_mod, adapted to nine speeds and modulus 10p)

/-!
# Ten runners: prime sieve mod `10 * p` and the product bound

Reduces `OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1.H3` (nine positive integer speeds, separation `1/10`, with the
counterexample hypotheses of the parent: divisor counts and the subset-gcd sum bound `45 ^ 8`) to four finite
prime sieves, following Trakulthongchai, *Nine and ten lonely runners* (arXiv:2511.22427, EJC 33(2) P2.46) and
Rosenfeld (arXiv:2509.14111, 2512.01912).

Proved in this file: let `w` be a counterexample (no rational time `a / q` works).
1. For a prime `p ≥ 7` with `p ∤ ∏ w`, scale by `u` with `u * w 0 ≡ 1 (mod p)`, `u ≡ 1 (mod 10)`, fold the residues to
   `[1, p / 2]` by `y ↦ 10p - y`, and sort. The result `(a, y)` satisfies the hypotheses of the sieve statement at `p`
   (the counts of `2 ∣ y`, `5 ∣ y`, `10 ∣ y` are those of `w`, which the parent bounds), so a time `s` exists, and
   `s * u / (10 * p)` would be a rational witness for `w`. Hence every sieve prime divides `∏ w`.
2. `j ∣ w` for some speed for each `j ≤ 10` gives `2520 ∣ ∏ w`.
3. AM-GM: `9 ^ 9 * ∏ w ≤ (∑ w) ^ 9 ≤ (45 ^ 8 - 502) ^ 9 < 9 ^ 9 * 2520 * ∏ P` for the 46 primes `P` below.

The four hypotheses are the sieves for the groups (all primes lift: native checks, 22 Dec 2026, run lrc9/tr-1):
- `H1`: 26 primes 89..239 (product 3573832366238180477426857758977597525628753947937506675867)
- `H2`: 9 primes 241..283 (product 6565589581274034776249)
- `H3`: 6 primes 293..337 (product 935405427517997)
- `H4`: 5 primes 347..379 (product 6047204068861)

Each group is a finite kernel computation: a cover search mod `p` in discrete-log coordinates (9 translates of the
bad set), then for each surviving residue pattern a lift through the digits of `y` mod 2 and mod 10.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H3_R1

open Finset

/-- Prime sieve mod `10 * p` for the 26 primes 89..239 of group 1: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H1 : Prop :=
  ∀ p ∈ ({89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

/-- Prime sieve mod `10 * p` for the 9 primes 241..283 of group 2: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H2 : Prop :=
  ∀ p ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

/-- Prime sieve mod `10 * p` for the 6 primes 293..337 of group 3: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H3 : Prop :=
  ∀ p ∈ ({293, 307, 311, 313, 317, 337} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p

/-- Prime sieve mod `10 * p` for the 5 primes 347..379 of group 4: for every normalized residue pattern `a`
(`a 0 = 1`, monotone, at most `p / 2`) and every lift `y` with the divisor counts of a counterexample, some time
`s / (10 * p)` keeps all nine runners in the window `[1/10, 9/10]`. -/
def H4 : Prop :=
  ∀ p ∈ ({347, 349, 359, 367, 379} : Finset ℕ),
    ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
    ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
      1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 9, 10 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 9,
        p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p


section ReductionProofs

private lemma coprime_of_mod_eq_one {d M u : ℕ} (hd : d ∣ M) (hu : u % M = 1) :
    Nat.Coprime d u := by
  refine Nat.coprime_of_dvd' fun q hq hqd hqu => ?_
  have hqM : q ∣ M := dvd_trans hqd hd
  have hmod : u % q = 1 % q := by
    rw [← Nat.mod_mod_of_dvd u hqM, hu]
  have h0 : u % q = 0 := Nat.mod_eq_zero_of_dvd hqu
  rw [h0] at hmod
  have h1lt : 1 < q := hq.one_lt
  rw [Nat.mod_eq_of_lt h1lt] at hmod
  omega

private lemma coprime_sub_one_of_dvd {d N : ℕ} (hN : 1 ≤ N) (hd : d ∣ N) :
    Nat.Coprime d (N - 1) := by
  refine Nat.coprime_of_dvd' fun q hq hqd hqN1 => ?_
  have hqN : q ∣ N := dvd_trans hqd hd
  have hq1 : q ∣ N - (N - 1) := Nat.dvd_sub hqN hqN1
  have hsub : N - (N - 1) = 1 := by omega
  rw [hsub] at hq1
  exact hq1

private lemma neg_mod (N p w : ℕ) (hp : 0 < p) (hN : p ∣ N) (hN1 : 1 ≤ N) (hw : w % p ≠ 0) :
    (N - 1) * w % p = p - w % p := by
  have hsum : ((N - 1) * w + w) % p = 0 := by
    have : (N - 1) * w + w = N * w := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hN1]
    rw [this]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hN w)
  have h1 := Nat.mod_lt ((N - 1) * w) hp
  have h2 := Nat.mod_lt w hp
  rw [Nat.add_mod] at hsum
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hsum
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rcases Nat.lt_or_ge k 1 with hk0 | hk0
      · have : k = 0 := by omega
        rw [this, Nat.mul_zero] at hk
        omega
      · omega
    · have : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
      omega
  rw [hk1, Nat.mul_one] at hk
  omega

private lemma amgm_nat (m : ℕ) (hm : 0 < m) (w : Fin m → ℕ) :
    m ^ m * ∏ i : Fin m, w i ≤ (∑ i : Fin m, w i) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsum_wt : ∑ _i : Fin m, (1 / (m : ℝ)) = 1 := by
    simp [Finset.sum_const, Fintype.card_fin]
    exact mul_inv_cancel₀ (ne_of_gt hm_pos)
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ : Fin m => (1 / (m : ℝ))) (fun i => (w i : ℝ))
    (fun _ _ => by positivity) hsum_wt (fun i _ => Nat.cast_nonneg (w i))
  have hl : (∏ i : Fin m, (w i : ℝ) ^ (1 / (m : ℝ))) ^ m = ∏ i : Fin m, (w i : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (w i))]
    have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hm_pos)
    rw [this, Real.rpow_one]
  have hr : ∑ i : Fin m, (1 / (m : ℝ)) * (w i : ℝ) = (∑ i : Fin m, (w i : ℝ)) / (m : ℝ) := by
    rw [← Finset.mul_sum]; ring
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) h m
  rw [hl, hr, div_pow, le_div_iff₀ (pow_pos hm_pos m)] at hpow
  have h' : (m : ℝ) ^ m * ∏ i : Fin m, (w i : ℝ) ≤ (∑ i : Fin m, (w i : ℝ)) ^ m := by linarith
  exact_mod_cast h'

/-- One sieve prime: the statement mod `10 * p` forces `p ∣ ∏ w` for a counterexample `w`. -/
private lemma dvd_prod_of_mod_10p (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (w : Fin 9 → ℕ)
    (hno : ¬ ∃ a q : ℕ, 0 < q ∧
      ∀ i : Fin 9, q ≤ 10 * ((a * w i) % q) ∧ 10 * ((a * w i) % q) ≤ 9 * q)
    (hS : ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
      ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
        (∀ d : ℕ, d ∣ 10 →
          (Finset.univ.filter (fun i : Fin 9 => d ∣ y i)).card =
            (Finset.univ.filter (fun i : Fin 9 => d ∣ w i)).card) →
        ∃ s : ℕ, ∀ i : Fin 9, p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p) :
    p ∣ ∏ i : Fin 9, w i := by
  by_cases hd : ∃ i : Fin 9, p ∣ w i
  · obtain ⟨i, hi⟩ := hd
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  · exfalso
    have hx : ∀ i : Fin 9, ¬ p ∣ w i := fun i hi => hd ⟨i, hi⟩
    have hp0 : 0 < p := hp.pos
    have hcop : Nat.Coprime p 10 := by
      have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
      have h5 : Nat.Coprime p 5 := (Nat.coprime_primes hp Nat.prime_five).mpr (by omega)
      have := Nat.Coprime.mul_right h2 h5
      norm_num at this
      exact this
    obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr (hx 0)).symm hp.one_lt
    obtain ⟨u, hu1, hu2⟩ := Nat.chineseRemainder hcop v 1
    have hu1' : u % p = v % p := hu1
    have huM : u % 10 = 1 := by
      have : u % 10 = 1 % 10 := hu2
      rw [Nat.mod_eq_of_lt (by omega : 1 < 10)] at this
      exact this
    have hb0 : u * w 0 % p = 1 := by
      rw [Nat.mul_mod, hu1', ← Nat.mul_mod, Nat.mul_comm]
      exact hv
    have hpu : ¬ p ∣ u := fun h => by
      have : u * w 0 % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h _)
      omega
    have hbne : ∀ i : Fin 9, u * w i % p ≠ 0 := fun i h =>
      (Nat.Prime.not_dvd_mul hp hpu (hx i)) (Nat.dvd_of_mod_eq_zero h)
    let f : Fin 9 → ℕ := fun i => if u * w i % p ≤ p / 2 then u * w i % p else p - u * w i % p
    have hf : ∀ i : Fin 9, 1 ≤ f i ∧ f i ≤ p / 2 := by
      intro i
      have h1 := hbne i
      have h2 := Nat.mod_lt (u * w i) hp0
      simp only [f]
      split <;> omega
    have hf0 : f 0 = 1 := by
      simp only [f, hb0]
      split <;> omega
    let σ : Equiv.Perm (Fin 9) := Tuple.sort f
    have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
    have hg0 : f (σ 0) = 1 := by
      have h1 := hmono (Fin.zero_le (σ.symm 0))
      change f (σ 0) ≤ f (σ (σ.symm 0)) at h1
      rw [Equiv.apply_symm_apply, hf0] at h1
      have := (hf (σ 0)).1
      omega
    let N : ℕ := 10 * p
    have hN_eq : N = 10 * p := rfl
    let e : Fin 9 → ℕ := fun i => if u * w (σ i) % p ≤ p / 2 then 1 else N - 1
    let y : Fin 9 → ℕ := fun i => e i * (u * w (σ i)) % N
    have hy_modp : ∀ i : Fin 9, y i % p = f (σ i) := by
      intro i
      simp only [y, e, f]
      rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 10 rfl)]
      by_cases hc_le : u * w (σ i) % p ≤ p / 2
      · rw [if_pos hc_le, if_pos hc_le, Nat.one_mul]
      · rw [if_neg hc_le, if_neg hc_le]
        exact neg_mod N p _ hp0 (Dvd.intro_left 10 rfl) (by omega) (hbne _)
    have hd_iff : ∀ d : ℕ, d ∣ 10 → ∀ i : Fin 9, d ∣ y i ↔ d ∣ w (σ i) := by
      intro d hdM i
      have hdN : d ∣ N := dvd_mul_of_dvd_left hdM p
      have hcop_u : Nat.Coprime d u := coprime_of_mod_eq_one hdM huM
      have hcop_e : Nat.Coprime d (e i) := by
        dsimp [e]
        split_ifs
        · exact Nat.coprime_one_right d
        · exact coprime_sub_one_of_dvd (by omega) hdN
      dsimp [y]
      rw [Nat.dvd_mod_iff hdN]
      constructor
      · intro h
        exact hcop_u.dvd_of_dvd_mul_left (hcop_e.dvd_of_dvd_mul_left h)
      · intro h
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h u) (e i)
    have hcard_d : ∀ d : ℕ, d ∣ 10 →
        (Finset.univ.filter (fun i : Fin 9 => d ∣ y i)).card =
          (Finset.univ.filter (fun i : Fin 9 => d ∣ w i)).card := by
      intro d hdM
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv σ (fun i => hd_iff d hdM i))
    obtain ⟨s, hs⟩ := hS (fun i => f (σ i)) hg0 hmono (hf _).2 y hy_modp hcard_d
    apply hno
    refine ⟨s * u, 10 * p, by positivity, fun j => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i : Fin 9, σ i = j := ⟨σ.symm j, Equiv.apply_symm_apply _ _⟩
    have hsi := hs i
    simp only [y, e, hN_eq] at hsi
    have hmul : s * (u * w (σ i)) = s * u * w (σ i) := by ring
    by_cases hc_le : u * w (σ i) % p ≤ p / 2
    · rw [if_pos hc_le, Nat.one_mul, Nat.mul_mod_mod, hmul] at hsi
      exact ⟨by omega, by omega⟩
    · rw [if_neg hc_le, Nat.mul_mod_mod] at hsi
      have hre : s * ((10 * p - 1) * (u * w (σ i))) = (10 * p - 1) * (s * u * w (σ i)) := by ring
      rw [hre] at hsi
      by_cases hz : s * u * w (σ i) % (10 * p) = 0
      · exfalso
        have : (10 * p - 1) * (s * u * w (σ i)) % (10 * p) = 0 := by
          rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
        rw [this] at hsi
        omega
      · rw [neg_mod (10 * p) (10 * p) _ (by positivity) (dvd_refl _)
          (Nat.succ_le_of_lt (by positivity)) hz] at hsi
        have hr_lt := Nat.mod_lt (s * u * w (σ i)) (show 0 < 10 * p by positivity)
        exact ⟨by omega, by omega⟩

private lemma prime_g1 (p : ℕ) (hp : p ∈ ({89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g1 : ∏ p ∈ ({89, 97, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239} : Finset ℕ), p = 3573832366238180477426857758977597525628753947937506675867 := by decide

private lemma prime_g2 (p : ℕ) (hp : p ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g2 : ∏ p ∈ ({241, 251, 257, 263, 269, 271, 277, 281, 283} : Finset ℕ), p = 6565589581274034776249 := by decide

private lemma prime_g3 (p : ℕ) (hp : p ∈ ({293, 307, 311, 313, 317, 337} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g3 : ∏ p ∈ ({293, 307, 311, 313, 317, 337} : Finset ℕ), p = 935405427517997 := by decide

private lemma prime_g4 (p : ℕ) (hp : p ∈ ({347, 349, 359, 367, 379} : Finset ℕ)) : p.Prime ∧ 7 ≤ p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩

private lemma prod_g4 : ∏ p ∈ ({347, 349, 359, 367, 379} : Finset ℕ), p = 6047204068861 := by decide


private lemma bound_contradiction_k9 (n S : ℕ) (hn : 0 < n)
    (hdvd : 2520 * 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211 ∣ n)
    (hS : S + 502 ≤ 45 ^ 8) (hamgm : 9 ^ 9 * n ≤ S ^ 9) : False := by
  have hle := Nat.le_of_dvd hn hdvd
  have hS' : S ≤ 45 ^ 8 - 502 := by omega
  have hpow : S ^ 9 ≤ (45 ^ 8 - 502) ^ 9 := Nat.pow_le_pow_left hS' 9
  have hfinal : 9 ^ 9 * (2520 * 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211) ≤ (45 ^ 8 - 502) ^ 9 :=
    le_trans (Nat.mul_le_mul_left _ hle) (le_trans hamgm hpow)
  norm_num at hfinal

end ReductionProofs

theorem main : H1 → H2 → H3 → H4 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 w hpos _ _ _ hdiv hq3 _ _ _ h2hi hbd _
  by_contra hno
  have h2lo : 1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 2 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have h5lo : 1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 5 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have h5hi : (Finset.univ.filter (fun i : Fin 9 => 5 ∣ w i)).card ≤ 6 :=
    hq3 5 Nat.prime_five (by norm_num)
  have h10lo : 1 ≤ (Finset.univ.filter (fun i : Fin 9 => 10 ∣ w i)).card := by
    obtain ⟨i, hi⟩ := hdiv 10 (by norm_num) (by norm_num)
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have key : ∀ p : ℕ, p.Prime → 7 ≤ p →
      (∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →
        ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →
          1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →
          (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →
          1 ≤ (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card →
          (Finset.univ.filter (fun i : Fin 9 => 5 ∣ y i)).card ≤ 6 →
          (∃ i : Fin 9, 10 ∣ y i) →
          ∃ s : ℕ, ∀ i : Fin 9,
            p ≤ (s * y i) % (10 * p) ∧ (s * y i) % (10 * p) ≤ 9 * p) →
      p ∣ ∏ i : Fin 9, w i := by
    intro p hp hp7 hP
    refine dvd_prod_of_mod_10p p hp hp7 w hno ?_
    intro a ha0 hmono_a ha8 y hy hcard
    have hy2 := hcard 2 (by norm_num)
    have hy5 := hcard 5 (by norm_num)
    have hy10 := hcard 10 (by norm_num)
    have hex : ∃ i : Fin 9, 10 ∣ y i := by
      have hpos10 : 0 < (Finset.univ.filter (fun i : Fin 9 => 10 ∣ y i)).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos10
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    exact hP a ha0 hmono_a ha8 y hy (by omega) (by omega) (by omega) (by omega) hex
  have hdvd1 : 3573832366238180477426857758977597525628753947937506675867 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g1]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g1 p hp).1) fun p hp => ?_
    exact key p (prime_g1 p hp).1 (prime_g1 p hp).2 (h1 p hp)
  have hdvd2 : 6565589581274034776249 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g2]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g2 p hp).1) fun p hp => ?_
    exact key p (prime_g2 p hp).1 (prime_g2 p hp).2 (h2 p hp)
  have hdvd3 : 935405427517997 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g3]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g3 p hp).1) fun p hp => ?_
    exact key p (prime_g3 p hp).1 (prime_g3 p hp).2 (h3 p hp)
  have hdvd4 : 6047204068861 ∣ ∏ i : Fin 9, w i := by
    rw [← prod_g4]
    refine Finset.prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (prime_g4 p hp).1) fun p hp => ?_
    exact key p (prime_g4 p hp).1 (prime_g4 p hp).2 (h4 p hp)
  have hsmall : ∀ j : ℕ, 2 ≤ j → j ≤ 10 → j ∣ ∏ i : Fin 9, w i := by
    intro j hj2 hj10
    obtain ⟨i, hi⟩ := hdiv j hj2 hj10
    exact dvd_trans hi (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h2520 : 2520 ∣ ∏ i : Fin 9, w i := by
    have h72 : 72 ∣ ∏ i : Fin 9, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 8 9)
      (hsmall 8 (by decide) (by decide)) (hsmall 9 (by decide) (by decide))
    have h360 : 360 ∣ ∏ i : Fin 9, w i := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 72 5)
      h72 (hsmall 5 (by decide) (by decide))
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 360 7)
      h360 (hsmall 7 (by decide) (by decide))
  have h12 : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) hdvd1 hdvd2
  have h123 : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 * 935405427517997 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h12 hdvd3
  have h1234 : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 * 935405427517997 * 6047204068861 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h123 hdvd4
  have heq : 3573832366238180477426857758977597525628753947937506675867 * 6565589581274034776249 * 935405427517997 * 6047204068861 = 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211 := by norm_num
  rw [heq] at h1234
  have hall : 2520 * 132727959858872666876964426389336087966650681969461699260729373121731076967740601058994115500828456348015211 ∣ ∏ i : Fin 9, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2520 h1234
  exact bound_contradiction_k9 _ _ (Finset.prod_pos (fun i _ => hpos i)) hall hbd (amgm_nat 9 (by decide) w)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1_H3_R1_H3_R1
