import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# `n ≡ 3 (mod 8)` elimination over `[907, 5779]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2` (`n ≥ 907`, `n % 8 = 3`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (plus `p = 2`) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **607** values
`n ∈ [907, 5779]` with `n % 8 = 3` except the survivors `[907, 1371, 2139]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 907` (`d = 2^3 · 7 · 11 · 23 · 29`).
- `H2`: isolated concrete case `n = 1371` (`d = 2^7 · 11 · 23 · 29`).
- `H3`: isolated concrete case `n = 2139` (`d = 2^10 · 7 · 11 · 29`).
- `H4`: remaining cases `n ≥ 5787`, `n % 8 = 3`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 907` (`d = 2^3 · 7 · 11 · 23 · 29`). -/
def H1 : Prop :=
    (907 * (907 - 1) / 2 + 1) ∣ Nat.factorial (907 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (907 * (907 - 1) / 2 + 1) → (p - 1) ^ 2 < 907) →
    ¬ ∃ Y : Set (SymmetricGroup 907),
      (∀ g : SymmetricGroup 907, ∃! ty : SymmetricGroup 907 × SymmetricGroup 907,
        ty.1 ∈ insert 1 (transpositions 907) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 907, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (907 * (907 - 1) / 2 + 1) *
          {y : SymmetricGroup 907 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (907 - 2))

/-- Isolated concrete case `n = 1371` (`d = 2^7 · 11 · 23 · 29`). -/
def H2 : Prop :=
    (1371 * (1371 - 1) / 2 + 1) ∣ Nat.factorial (1371 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (1371 * (1371 - 1) / 2 + 1) → (p - 1) ^ 2 < 1371) →
    ¬ ∃ Y : Set (SymmetricGroup 1371),
      (∀ g : SymmetricGroup 1371, ∃! ty : SymmetricGroup 1371 × SymmetricGroup 1371,
        ty.1 ∈ insert 1 (transpositions 1371) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 1371, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (1371 * (1371 - 1) / 2 + 1) *
          {y : SymmetricGroup 1371 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (1371 - 2))

/-- Isolated concrete case `n = 2139` (`d = 2^10 · 7 · 11 · 29`). -/
def H3 : Prop :=
    (2139 * (2139 - 1) / 2 + 1) ∣ Nat.factorial (2139 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (2139 * (2139 - 1) / 2 + 1) → (p - 1) ^ 2 < 2139) →
    ¬ ∃ Y : Set (SymmetricGroup 2139),
      (∀ g : SymmetricGroup 2139, ∃! ty : SymmetricGroup 2139 × SymmetricGroup 2139,
        ty.1 ∈ insert 1 (transpositions 2139) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 2139, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (2139 * (2139 - 1) / 2 + 1) *
          {y : SymmetricGroup 2139 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (2139 - 2))

/-- Remaining cases with `n ≡ 3 (mod 8)`, starting at `n ≥ 5787`. -/
def H4 : Prop := ∀ n : ℕ, 5787 ≤ n → n % 8 = 3 →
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

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all (fun k => k < 2 || p < k * k || p % k != 0)

private lemma prime_imp_isPrimeB {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, ?_⟩
  intro k hk
  by_cases h2 : k < 2
  · left; left; exact h2
  · by_cases hsq : p < k * k
    · left; right; exact hsq
    · right
      intro hmod
      have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd k hdvd with h1 | hs
      · omega
      · omega

private def noSqrtNeg7B (p : ℕ) : Bool :=
  (List.range p).all (fun r => (r * r + 7) % p != 0)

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
  exact h r hrlt hrmod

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

private lemma checkQ_43 : checkQ 43 3800566 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 3800566 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 3800566 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 3800566 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 3800566 33 10 = true) hp (by omega) h_33
  omega
private lemma checkQ_53 : checkQ 53 163424338 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 163424338 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 163424338 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 163424338 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 163424338 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 163424338 43 10 = true) hp (by omega) h_43
  omega
private lemma checkQ_67 : checkQ 67 8661489914 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 8661489914 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 8661489914 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 8661489914 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 8661489914 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 8661489914 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 8661489914 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 67
  · exact ok_of_checkQRange (by decide : checkQRange 8661489914 63 4 = true) hp (by omega) h_63
  omega
private lemma checkQ_71 : checkQ 71 580319824238 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 580319824238 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 580319824238 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 580319824238 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 580319824238 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 580319824238 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 580319824238 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 71
  · exact ok_of_checkQRange (by decide : checkQRange 580319824238 63 8 = true) hp (by omega) h_63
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

private lemma elim_0 {n : ℕ} (hlo : 915 ≤ n) (hhi : n ≤ 1363) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_43 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3800566 8 915 57 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 1379 ≤ n) (hhi : n ≤ 1851) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_53 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 163424338 8 1379 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 1859 ≤ n) (hhi : n ≤ 2131) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_53 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 163424338 8 1859 35 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 2147 ≤ n) (hhi : n ≤ 2619) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_53 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 163424338 8 2147 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 2627 ≤ n) (hhi : n ≤ 3099) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 2627 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 3107 ≤ n) (hhi : n ≤ 3579) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 3107 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 3587 ≤ n) (hhi : n ≤ 4059) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 3587 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 4067 ≤ n) (hhi : n ≤ 4355) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 4067 37 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 4363 ≤ n) (hhi : n ≤ 4835) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_71 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 580319824238 8 4363 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 4843 ≤ n) (hhi : n ≤ 5315) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 41202707520898 8 4843 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 5323 ≤ n) (hhi : n ≤ 5779) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 41202707520898 8 5323 58 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 907 ≤ n) (hhi : n ≤ 5779) (hmod : n % 8 = 3)
    (hne_907 : n ≠ 907)
    (hne_1371 : n ≠ 1371)
    (hne_2139 : n ≠ 2139)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 1363
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 1851
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 2131
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 2619
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 3099
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 3579
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 4059
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 4355
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 4835
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 5315
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 5779
  · exact elim_10 (by omega) h10 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_907 : n = 907
  · subst h_907; exact h1 hdvd2 hsmooth hex
  by_cases h_1371 : n = 1371
  · subst h_1371; exact h2 hdvd2 hsmooth hex
  by_cases h_2139 : n = 2139
  · subst h_2139; exact h3 hdvd2 hsmooth hex
  by_cases hge : 5787 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_907 h_1371 h_2139 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
