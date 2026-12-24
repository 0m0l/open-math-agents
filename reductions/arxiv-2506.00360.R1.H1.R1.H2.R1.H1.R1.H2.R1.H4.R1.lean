import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# `n ≡ 2 (mod 4)` elimination over `[5286, 10550]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4` (`n ≥ 5286`, `n % 4 = 2`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (plus `p = 2`) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **1314** values
`n ∈ [5286, 10550]` with `n % 4 = 2` except the survivors `[5286, 9302, 10406]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 5286` (`d = 2^7 · 29 · 53 · 71`).
- `H2`: isolated concrete case `n = 9302` (`d = 2^3 · 11^2 · 23 · 29 · 67`).
- `H3`: isolated concrete case `n = 10406` (`d = 2^7 · 7 · 23 · 37 · 71`).
- `H4`: remaining cases `n ≥ 10554`, `n % 4 = 2`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 5286` (`d = 2^7 · 29 · 53 · 71`). -/
def H1 : Prop :=
    (5286 * (5286 - 1) / 2 + 1) ∣ Nat.factorial (5286 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (5286 * (5286 - 1) / 2 + 1) → (p - 1) ^ 2 < 5286) →
    ¬ ∃ Y : Set (SymmetricGroup 5286),
      (∀ g : SymmetricGroup 5286, ∃! ty : SymmetricGroup 5286 × SymmetricGroup 5286,
        ty.1 ∈ insert 1 (transpositions 5286) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 5286, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (5286 * (5286 - 1) / 2 + 1) *
          {y : SymmetricGroup 5286 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (5286 - 2))

/-- Isolated concrete case `n = 9302` (`d = 2^3 · 11^2 · 23 · 29 · 67`). -/
def H2 : Prop :=
    (9302 * (9302 - 1) / 2 + 1) ∣ Nat.factorial (9302 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (9302 * (9302 - 1) / 2 + 1) → (p - 1) ^ 2 < 9302) →
    ¬ ∃ Y : Set (SymmetricGroup 9302),
      (∀ g : SymmetricGroup 9302, ∃! ty : SymmetricGroup 9302 × SymmetricGroup 9302,
        ty.1 ∈ insert 1 (transpositions 9302) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 9302, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (9302 * (9302 - 1) / 2 + 1) *
          {y : SymmetricGroup 9302 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (9302 - 2))

/-- Isolated concrete case `n = 10406` (`d = 2^7 · 7 · 23 · 37 · 71`). -/
def H3 : Prop :=
    (10406 * (10406 - 1) / 2 + 1) ∣ Nat.factorial (10406 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (10406 * (10406 - 1) / 2 + 1) → (p - 1) ^ 2 < 10406) →
    ¬ ∃ Y : Set (SymmetricGroup 10406),
      (∀ g : SymmetricGroup 10406, ∃! ty : SymmetricGroup 10406 × SymmetricGroup 10406,
        ty.1 ∈ insert 1 (transpositions 10406) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 10406, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (10406 * (10406 - 1) / 2 + 1) *
          {y : SymmetricGroup 10406 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (10406 - 2))

/-- Remaining cases with `n ≡ 2 (mod 4)`, starting at `n ≥ 10554`. -/
def H4 : Prop := ∀ n : ℕ, 10554 ≤ n → n % 4 = 2 →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (n * (n - 1) / 2 + 1) → (p - 1) ^ 2 < n) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

section SmoothElim

private def stripGcd (Q : ℕ) : ℕ → ℕ → ℕ
  | 0, d => d
  | k + 1, d =>
    let g := Nat.gcd d Q
    if g = 1 then d else stripGcd Q k (d / g)

private lemma stripGcd_dvd (Q k d : ℕ) : stripGcd Q k d ∣ d := by
  induction k generalizing d with
  | zero => exact dvd_refl d
  | succ k ih =>
    simp only [stripGcd]
    split_ifs
    · exact dvd_refl d
    · exact dvd_trans (ih (d / Nat.gcd d Q)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d Q))

private def noDivUp (p k : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 => (p < k * k || p % k != 0) && noDivUp p (k + 1) f

private lemma noDivUp_of_prime {p k f : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : noDivUp p k f = true := by
  induction f generalizing k with
  | zero => rfl
  | succ f ih =>
    simp only [noDivUp, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    refine ⟨?_, ih (by omega)⟩
    by_cases hsq : p < k * k
    · left; exact hsq
    · right
      intro hmod
      have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hs
      · omega
      · subst hs; nlinarith

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && noDivUp p 2 25

private lemma prime_imp_isPrimeB {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivUp_of_prime hp (by omega)⟩

private def noSqrtNeg7B (p : ℕ) : Bool :=
  (List.range (p / 2 + 1)).all (fun r => (r * r + 7) % p != 0)

private lemma not_dvd_d_of_noSqrtNeg7B {p n : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (h : noSqrtNeg7B p = true) : ¬ (p ∣ n * (n - 1) / 2 + 1) := by
  intro hdvd
  have h8d : 8 * (n * (n - 1) / 2 + 1) = (2 * n - 1) * (2 * n - 1) + 7 := by
    have hev : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.mul_div_cancel' hev
    zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega] at hmul ⊢
    linarith
  have hp8 : p ∣ (2 * n - 1) * (2 * n - 1) + 7 := by
    rw [← h8d]
    exact dvd_mul_of_dvd_right hdvd 8
  have hmod0 : ((2 * n - 1) * (2 * n - 1) + 7) % p = 0 := Nat.mod_eq_zero_of_dvd hp8
  set r := (2 * n - 1) % p
  have hrlt : r < p := Nat.mod_lt _ hp.pos
  have hrmod : (r * r + 7) % p = 0 := by
    have h1 : (r * r + 7) % p = ((2 * n - 1) * (2 * n - 1) + 7) % p := by
      simp only [r, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [h1, hmod0]
  simp only [noSqrtNeg7B, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  by_cases hle : r ≤ p / 2
  · exact h r (by omega) hrmod
  · have hsub_lt : p - r < p / 2 + 1 := by omega
    have hsub_mod : ((p - r) * (p - r) + 7) % p = 0 := by
      have hd1 : p ∣ r * r + 7 := Nat.dvd_of_mod_eq_zero hrmod
      have hz : ((p - r : ℤ) * (p - r : ℤ) + 7) = (r * r + 7 : ℤ) + (p : ℤ) * ((p : ℤ) - 2 * r) := by ring
      have hd2 : (p : ℤ) ∣ ((p - r : ℕ) : ℤ) * ((p - r : ℕ) : ℤ) + 7 := by
        rw [Nat.cast_sub (le_of_lt hrlt), hz]
        exact dvd_add (Int.natCast_dvd_natCast.mpr hd1) (dvd_mul_right _ _)
      have : p ∣ (p - r) * (p - r) + 7 := by exact_mod_cast hd2
      exact Nat.mod_eq_zero_of_dvd this
    exact h (p - r) hsub_lt hsub_mod

private def checkQRange (Q : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 => (!isPrimeB p || Q % p == 0 || noSqrtNeg7B p) && checkQRange Q (p + 1) k

private lemma ok_of_checkQRange {Q lo count p : ℕ} (hQ : checkQRange Q lo count = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo + count) :
    p ∣ Q ∨ noSqrtNeg7B p = true := by
  induction count generalizing lo with
  | zero => simp at hhi; omega
  | succ k ih =>
    simp only [checkQRange, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq] at hQ
    by_cases heq : p = lo
    · subst heq
      rcases hQ.1 with (h | h) | h
      · have := prime_imp_isPrimeB hp; simp [h] at this
      · left; exact Nat.dvd_of_mod_eq_zero h
      · right; exact h
    · exact ih hQ.2 (by omega) (by omega)

private def checkOne (Q n : ℕ) : Bool :=
  let c := stripGcd Q 20 (n * (n - 1) / 2 + 1)
  1 < c && Nat.gcd c Q == 1

private def checkStep (Q step : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | n, k + 1 => checkOne Q n && checkStep Q step (n + step) k

private lemma checkOne_of_checkStep {Q step lo count n : ℕ}
    (h : checkStep Q step lo count = true)
    (hlo : lo ≤ n) (hhi : n < lo + count * step) (hmod : (n - lo) % step = 0) :
    checkOne Q n = true := by
  induction count generalizing lo with
  | zero => simp at hhi; omega
  | succ k ih =>
    simp only [checkStep, Bool.and_eq_true] at h
    by_cases heq : n = lo
    · subst heq; exact h.1
    · have hpos : 0 < n - lo := by omega
      have hstep : step ≤ n - lo := Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hmod)
      have hlo' : lo + step ≤ n := by omega
      have hmod' : (n - (lo + step)) % step = 0 := by
        have hsub : n - lo = (n - (lo + step)) + step := by omega
        rw [hsub, Nat.add_mod_right] at hmod
        exact hmod
      have hhi' : n < lo + step + k * step := by
        rw [Nat.succ_mul] at hhi; omega
      exact ih h.2 hlo' hhi' hmod'

private def checkQ (P Q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < P → p ∣ Q ∨ noSqrtNeg7B p = true

private lemma not_smooth_of_checkOne {n P Q : ℕ}
    (hn : 1 ≤ n)
    (hQ : checkQ P Q)
    (hP : n ≤ (P - 1) ^ 2)
    (hc : checkOne Q n = true) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  intro hsmooth
  set d := n * (n - 1) / 2 + 1
  set c := stripGcd Q 20 d
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hgt1, hgcd1⟩ := hc
  have hqprime : c.minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt hgt1)
  have hqdvdc : c.minFac ∣ c := Nat.minFac_dvd c
  have hqdvdd : c.minFac ∣ d := dvd_trans hqdvdc (stripGcd_dvd Q 20 d)
  have hqgeP : P ≤ c.minFac := by
    by_contra hlt
    rcases hQ c.minFac hqprime (by omega) with hqQ | hno7
    · have hqg : c.minFac ∣ Nat.gcd c Q := Nat.dvd_gcd hqdvdc hqQ
      rw [hgcd1] at hqg
      have := Nat.le_of_dvd (by omega) hqg
      have := hqprime.two_le
      omega
    · exact not_dvd_d_of_noSqrtNeg7B hn hqprime hno7 hqdvdd
  have hsq : (P - 1) ^ 2 ≤ (c.minFac - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have := hsmooth c.minFac hqprime hqdvdd
  omega

private lemma checkQ_79 : checkQ 79 41202707520898 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 79
  · exact ok_of_checkQRange (by decide : checkQRange 41202707520898 73 6 = true) hp (by omega) h_73
  omega
private lemma checkQ_107 : checkQ 107 3255013894150942 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 107
  · exact ok_of_checkQRange (by decide : checkQRange 3255013894150942 103 4 = true) hp (by omega) h_103
  omega

private lemma elim_0 {n : ℕ} (hlo : 5290 ≤ n) (hhi : n ≤ 5526) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 41202707520898 4 5290 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 5530 ≤ n) (hhi : n ≤ 5766) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 41202707520898 4 5530 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 5770 ≤ n) (hhi : n ≤ 6006) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 41202707520898 4 5770 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 6010 ≤ n) (hhi : n ≤ 6246) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 6010 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 6250 ≤ n) (hhi : n ≤ 6486) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 6250 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 6490 ≤ n) (hhi : n ≤ 6726) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 6490 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 6730 ≤ n) (hhi : n ≤ 6966) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 6730 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 6970 ≤ n) (hhi : n ≤ 7206) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 6970 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 7210 ≤ n) (hhi : n ≤ 7446) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 7210 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 7450 ≤ n) (hhi : n ≤ 7686) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 7450 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 7690 ≤ n) (hhi : n ≤ 7926) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 7690 60 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 7930 ≤ n) (hhi : n ≤ 8166) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 7930 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 8170 ≤ n) (hhi : n ≤ 8406) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 8170 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 8410 ≤ n) (hhi : n ≤ 8646) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 8410 60 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 8650 ≤ n) (hhi : n ≤ 8886) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 8650 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 8890 ≤ n) (hhi : n ≤ 9126) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 8890 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 9130 ≤ n) (hhi : n ≤ 9298) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 9130 43 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 9306 ≤ n) (hhi : n ≤ 9542) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 9306 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 9546 ≤ n) (hhi : n ≤ 9782) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 9546 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 9786 ≤ n) (hhi : n ≤ 10022) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 9786 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 10026 ≤ n) (hhi : n ≤ 10262) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 10026 60 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 10266 ≤ n) (hhi : n ≤ 10402) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 10266 35 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 10410 ≤ n) (hhi : n ≤ 10550) (hmod : n % 4 = 2) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 4 10410 36 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 5286 ≤ n) (hhi : n ≤ 10550) (hmod : n % 4 = 2)
    (hne_5286 : n ≠ 5286)
    (hne_9302 : n ≠ 9302)
    (hne_10406 : n ≠ 10406)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 5526
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 5766
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 6006
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 6246
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 6486
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 6726
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 6966
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 7206
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 7446
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 7686
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 7926
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 8166
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 8406
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 8646
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 8886
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 9126
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 9298
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 9542
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 9782
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 10022
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 10262
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 10402
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 10550
  · exact elim_22 (by omega) h22 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_5286 : n = 5286
  · subst h_5286; exact h1 hdvd2 hsmooth hex
  by_cases h_9302 : n = 9302
  · subst h_9302; exact h2 hdvd2 hsmooth hex
  by_cases h_10406 : n = 10406
  · subst h_10406; exact h3 hdvd2 hsmooth hex
  by_cases hge : 10554 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_5286 h_9302 h_10406 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
