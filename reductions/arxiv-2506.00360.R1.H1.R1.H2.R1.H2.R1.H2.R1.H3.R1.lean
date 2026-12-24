import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# `n ≡ 7 (mod 8)` elimination over `[1831, 11455]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3` (`n ≥ 1831`, `n % 8 = 7`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (plus `p = 2`) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **1201** values
`n ∈ [1831, 11455]` with `n % 8 = 7` except the survivors `[1831, 4679, 8519]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 1831` (`d = 2 · 7 · 11^2 · 23 · 43`).
- `H2`: isolated concrete case `n = 4679` (`d = 2 · 23 · 53 · 67^2`).
- `H3`: isolated concrete case `n = 8519` (`d = 2 · 11 · 29^2 · 37 · 53`).
- `H4`: remaining cases `n ≥ 11463`, `n % 8 = 7`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 1831` (`d = 2 · 7 · 11^2 · 23 · 43`). -/
def H1 : Prop :=
    (1831 * (1831 - 1) / 2 + 1) ∣ Nat.factorial (1831 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (1831 * (1831 - 1) / 2 + 1) → (p - 1) ^ 2 < 1831) →
    ¬ ∃ Y : Set (SymmetricGroup 1831),
      (∀ g : SymmetricGroup 1831, ∃! ty : SymmetricGroup 1831 × SymmetricGroup 1831,
        ty.1 ∈ insert 1 (transpositions 1831) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 1831, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (1831 * (1831 - 1) / 2 + 1) *
          {y : SymmetricGroup 1831 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (1831 - 2))

/-- Isolated concrete case `n = 4679` (`d = 2 · 23 · 53 · 67^2`). -/
def H2 : Prop :=
    (4679 * (4679 - 1) / 2 + 1) ∣ Nat.factorial (4679 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (4679 * (4679 - 1) / 2 + 1) → (p - 1) ^ 2 < 4679) →
    ¬ ∃ Y : Set (SymmetricGroup 4679),
      (∀ g : SymmetricGroup 4679, ∃! ty : SymmetricGroup 4679 × SymmetricGroup 4679,
        ty.1 ∈ insert 1 (transpositions 4679) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 4679, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (4679 * (4679 - 1) / 2 + 1) *
          {y : SymmetricGroup 4679 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (4679 - 2))

/-- Isolated concrete case `n = 8519` (`d = 2 · 11 · 29^2 · 37 · 53`). -/
def H3 : Prop :=
    (8519 * (8519 - 1) / 2 + 1) ∣ Nat.factorial (8519 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (8519 * (8519 - 1) / 2 + 1) → (p - 1) ^ 2 < 8519) →
    ¬ ∃ Y : Set (SymmetricGroup 8519),
      (∀ g : SymmetricGroup 8519, ∃! ty : SymmetricGroup 8519 × SymmetricGroup 8519,
        ty.1 ∈ insert 1 (transpositions 8519) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 8519, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (8519 * (8519 - 1) / 2 + 1) *
          {y : SymmetricGroup 8519 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (8519 - 2))

/-- Remaining cases with `n ≡ 7 (mod 8)`, starting at `n ≥ 11463`. -/
def H4 : Prop := ∀ n : ℕ, 11463 ≤ n → n % 8 = 7 →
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
private lemma checkQ_109 : checkQ 109 348286486674150794 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 109
  · exact ok_of_checkQRange (by decide : checkQRange 348286486674150794 103 6 = true) hp (by omega) h_103
  omega

private lemma elim_0 {n : ℕ} (hlo : 1839 ≤ n) (hhi : n ≤ 2311) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_53 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 163424338 8 1839 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 2319 ≤ n) (hhi : n ≤ 2791) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 2319 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 2799 ≤ n) (hhi : n ≤ 3271) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 2799 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 3279 ≤ n) (hhi : n ≤ 3751) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 3279 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 3759 ≤ n) (hhi : n ≤ 4231) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8661489914 8 3759 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 4239 ≤ n) (hhi : n ≤ 4671) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_71 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 580319824238 8 4239 55 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 4687 ≤ n) (hhi : n ≤ 5159) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 41202707520898 8 4687 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 5167 ≤ n) (hhi : n ≤ 5639) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 41202707520898 8 5167 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 5647 ≤ n) (hhi : n ≤ 6119) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 5647 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 6127 ≤ n) (hhi : n ≤ 6599) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 6127 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 6607 ≤ n) (hhi : n ≤ 7079) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 6607 60 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 7087 ≤ n) (hhi : n ≤ 7559) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 7087 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 7567 ≤ n) (hhi : n ≤ 8039) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 7567 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 8047 ≤ n) (hhi : n ≤ 8511) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 8047 59 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 8527 ≤ n) (hhi : n ≤ 8999) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 8527 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 9007 ≤ n) (hhi : n ≤ 9479) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 9007 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 9487 ≤ n) (hhi : n ≤ 9959) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 9487 60 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 9967 ≤ n) (hhi : n ≤ 10439) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 9967 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 10447 ≤ n) (hhi : n ≤ 10919) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 10447 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 10927 ≤ n) (hhi : n ≤ 11399) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_109 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 348286486674150794 8 10927 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 11407 ≤ n) (hhi : n ≤ 11455) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_109 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 348286486674150794 8 11407 7 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 1831 ≤ n) (hhi : n ≤ 11455) (hmod : n % 8 = 7)
    (hne_1831 : n ≠ 1831)
    (hne_4679 : n ≠ 4679)
    (hne_8519 : n ≠ 8519)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 2311
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 2791
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 3271
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 3751
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 4231
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 4671
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 5159
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 5639
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 6119
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 6599
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 7079
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 7559
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 8039
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 8511
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 8999
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 9479
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 9959
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 10439
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 10919
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 11399
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 11455
  · exact elim_20 (by omega) h20 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_1831 : n = 1831
  · subst h_1831; exact h1 hdvd2 hsmooth hex
  by_cases h_4679 : n = 4679
  · subst h_4679; exact h2 hdvd2 hsmooth hex
  by_cases h_8519 : n = 8519
  · subst h_8519; exact h3 hdvd2 hsmooth hex
  by_cases hge : 11463 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_1831 h_4679 h_8519 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
