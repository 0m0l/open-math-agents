import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# `n ≡ 3 (mod 8)` elimination over `[5787, 9547]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4` (`n ≥ 5787`, `n % 8 = 3`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (plus `p = 2`) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **468** values
`n ∈ [5787, 9547]` with `n % 8 = 3` except the survivors `[5787, 8283, 8915]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 5787` (`d = 2^5 · 23^3 · 43`).
- `H2`: isolated concrete case `n = 8283` (`d = 2^13 · 53 · 79`).
- `H3`: isolated concrete case `n = 8915` (`d = 2^2 · 7 · 11 · 23 · 71 · 79`).
- `H4`: remaining cases `n ≥ 9555`, `n % 8 = 3`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 5787` (`d = 2^5 · 23^3 · 43`). -/
def H1 : Prop :=
    (5787 * (5787 - 1) / 2 + 1) ∣ Nat.factorial (5787 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (5787 * (5787 - 1) / 2 + 1) → (p - 1) ^ 2 < 5787) →
    ¬ ∃ Y : Set (SymmetricGroup 5787),
      (∀ g : SymmetricGroup 5787, ∃! ty : SymmetricGroup 5787 × SymmetricGroup 5787,
        ty.1 ∈ insert 1 (transpositions 5787) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 5787, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (5787 * (5787 - 1) / 2 + 1) *
          {y : SymmetricGroup 5787 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (5787 - 2))

/-- Isolated concrete case `n = 8283` (`d = 2^13 · 53 · 79`). -/
def H2 : Prop :=
    (8283 * (8283 - 1) / 2 + 1) ∣ Nat.factorial (8283 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (8283 * (8283 - 1) / 2 + 1) → (p - 1) ^ 2 < 8283) →
    ¬ ∃ Y : Set (SymmetricGroup 8283),
      (∀ g : SymmetricGroup 8283, ∃! ty : SymmetricGroup 8283 × SymmetricGroup 8283,
        ty.1 ∈ insert 1 (transpositions 8283) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 8283, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (8283 * (8283 - 1) / 2 + 1) *
          {y : SymmetricGroup 8283 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (8283 - 2))

/-- Isolated concrete case `n = 8915` (`d = 2^2 · 7 · 11 · 23 · 71 · 79`). -/
def H3 : Prop :=
    (8915 * (8915 - 1) / 2 + 1) ∣ Nat.factorial (8915 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (8915 * (8915 - 1) / 2 + 1) → (p - 1) ^ 2 < 8915) →
    ¬ ∃ Y : Set (SymmetricGroup 8915),
      (∀ g : SymmetricGroup 8915, ∃! ty : SymmetricGroup 8915 × SymmetricGroup 8915,
        ty.1 ∈ insert 1 (transpositions 8915) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 8915, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (8915 * (8915 - 1) / 2 + 1) *
          {y : SymmetricGroup 8915 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (8915 - 2))

/-- Remaining cases with `n ≡ 3 (mod 8)`, starting at `n ≥ 9555`. -/
def H4 : Prop := ∀ n : ℕ, 9555 ≤ n → n % 8 = 3 →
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

private lemma elim_0 {n : ℕ} (hlo : 5795 ≤ n) (hhi : n ≤ 6267) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 5795 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 6275 ≤ n) (hhi : n ≤ 6747) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 6275 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 6755 ≤ n) (hhi : n ≤ 7227) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 6755 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 7235 ≤ n) (hhi : n ≤ 7707) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 7235 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 7715 ≤ n) (hhi : n ≤ 8187) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 7715 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 8195 ≤ n) (hhi : n ≤ 8275) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 8195 11 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 8291 ≤ n) (hhi : n ≤ 8763) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 8291 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 8771 ≤ n) (hhi : n ≤ 8907) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 8771 18 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 8923 ≤ n) (hhi : n ≤ 9395) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 8923 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 9403 ≤ n) (hhi : n ≤ 9547) (hmod : n % 8 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 3255013894150942 8 9403 19 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 5787 ≤ n) (hhi : n ≤ 9547) (hmod : n % 8 = 3)
    (hne_5787 : n ≠ 5787)
    (hne_8283 : n ≠ 8283)
    (hne_8915 : n ≠ 8915)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 6267
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 6747
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 7227
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 7707
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 8187
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 8275
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 8763
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 8907
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 9395
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 9547
  · exact elim_9 (by omega) h9 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_5787 : n = 5787
  · subst h_5787; exact h1 hdvd2 hsmooth hex
  by_cases h_8283 : n = 8283
  · subst h_8283; exact h2 hdvd2 hsmooth hex
  by_cases h_8915 : n = 8915
  · subst h_8915; exact h3 hdvd2 hsmooth hex
  by_cases hge : 9555 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_5787 h_8283 h_8915 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
