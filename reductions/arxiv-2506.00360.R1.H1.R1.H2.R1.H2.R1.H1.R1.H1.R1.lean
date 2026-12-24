import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# `n ≡ 1 (mod 8)` elimination over `[9049, 36873]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1` (`n ≥ 9049`, `n % 8 = 1`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (and `d` is odd) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **3476** values
`n ∈ [9049, 36873]` with `n % 8 = 1` except the survivors `[9049, 23657, 24873]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 9049` (`d = 11 · 23 · 43 · 53 · 71`).
- `H2`: isolated concrete case `n = 23657` (`d = 7 · 11 · 29^3 · 149`).
- `H3`: isolated concrete case `n = 24873` (`d = 23 · 37 · 43 · 79 · 107`).
- `H4`: remaining cases `n ≥ 36881`, `n % 8 = 1`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 9049` (`d = 11 · 23 · 43 · 53 · 71`). -/
def H1 : Prop :=
    (9049 * (9049 - 1) / 2 + 1) ∣ Nat.factorial (9049 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (9049 * (9049 - 1) / 2 + 1) → (p - 1) ^ 2 < 9049) →
    ¬ ∃ Y : Set (SymmetricGroup 9049),
      (∀ g : SymmetricGroup 9049, ∃! ty : SymmetricGroup 9049 × SymmetricGroup 9049,
        ty.1 ∈ insert 1 (transpositions 9049) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 9049, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (9049 * (9049 - 1) / 2 + 1) *
          {y : SymmetricGroup 9049 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (9049 - 2))

/-- Isolated concrete case `n = 23657` (`d = 7 · 11 · 29^3 · 149`). -/
def H2 : Prop :=
    (23657 * (23657 - 1) / 2 + 1) ∣ Nat.factorial (23657 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (23657 * (23657 - 1) / 2 + 1) → (p - 1) ^ 2 < 23657) →
    ¬ ∃ Y : Set (SymmetricGroup 23657),
      (∀ g : SymmetricGroup 23657, ∃! ty : SymmetricGroup 23657 × SymmetricGroup 23657,
        ty.1 ∈ insert 1 (transpositions 23657) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 23657, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (23657 * (23657 - 1) / 2 + 1) *
          {y : SymmetricGroup 23657 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (23657 - 2))

/-- Isolated concrete case `n = 24873` (`d = 23 · 37 · 43 · 79 · 107`). -/
def H3 : Prop :=
    (24873 * (24873 - 1) / 2 + 1) ∣ Nat.factorial (24873 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (24873 * (24873 - 1) / 2 + 1) → (p - 1) ^ 2 < 24873) →
    ¬ ∃ Y : Set (SymmetricGroup 24873),
      (∀ g : SymmetricGroup 24873, ∃! ty : SymmetricGroup 24873 × SymmetricGroup 24873,
        ty.1 ∈ insert 1 (transpositions 24873) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 24873, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (24873 * (24873 - 1) / 2 + 1) *
          {y : SymmetricGroup 24873 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (24873 - 2))

/-- Remaining cases with `n ≡ 1 (mod 8)`, starting at `n ≥ 36881`. -/
def H4 : Prop := ∀ n : ℕ, 36881 ≤ n → n % 8 = 1 →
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
  ∀ p : ℕ, p.Prime → p < P → 2 < p → p ∣ Q ∨ noSqrtNeg7B p = true

private lemma odd_d_of_mod_eq {n : ℕ} (hmod : n % 8 = 1) : (n * (n - 1) / 2 + 1) % 2 = 1 := by
  have h4 : n % 4 = 1 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have heq : (4 * k + 1) * (4 * k + 1 - 1) / 2 = 2 * (k * (4 * k + 1)) := by
    have hsub : 4 * k + 1 - 1 = 4 * k := by omega
    rw [hsub]
    have hm : (4 * k + 1) * (4 * k) = 2 * (2 * (k * (4 * k + 1))) := by ring
    rw [hm, Nat.mul_div_cancel_left _ (by omega)]
  rw [heq]; omega

private lemma not_smooth_of_checkOne {n P Q : ℕ}
    (hn : 1 ≤ n) (hmod : n % 8 = 1)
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
  have hqne2 : c.minFac ≠ 2 := by
    intro h2
    have hd2 : 2 ∣ d := h2 ▸ hqdvdd
    have hodd : d % 2 = 1 := odd_d_of_mod_eq hmod
    omega
  have hqgt2 : 2 < c.minFac := by have := hqprime.two_le; omega
  have hqgeP : P ≤ c.minFac := by
    by_contra hlt
    rcases hQ c.minFac hqprime (by omega) hqgt2 with hqQ | hno7
    · have hqg : c.minFac ∣ Nat.gcd c Q := Nat.dvd_gcd hqdvdc hqQ
      rw [hgcd1] at hqg
      have := Nat.le_of_dvd (by omega) hqg
      have := hqprime.two_le
      omega
    · exact not_dvd_d_of_noSqrtNeg7B hn hqprime hno7 hqdvdd
  have hsq : (P - 1) ^ 2 ≤ (c.minFac - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have := hsmooth c.minFac hqprime hqdvdd
  omega

private lemma checkQ_107 : checkQ 107 1627506947075471 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 107
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 103 4 = true) hp (by omega) h_103
  omega
private lemma checkQ_109 : checkQ 109 174143243337075397 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 109
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 103 6 = true) hp (by omega) h_103
  omega
private lemma checkQ_113 : checkQ 113 18981613523741218273 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 103 10 = true) hp (by omega) h_103
  omega
private lemma checkQ_127 : checkQ 127 2144922328182757664849 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 127
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 123 4 = true) hp (by omega) h_123
  omega
private lemma checkQ_137 : checkQ 137 272405135679210223435823 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 137
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 133 4 = true) hp (by omega) h_133
  omega
private lemma checkQ_149 : checkQ 149 37319503588051800610707751 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 149
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 143 6 = true) hp (by omega) h_143
  omega
private lemma checkQ_151 : checkQ 151 5560606034619718290995454899 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 151
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 143 8 = true) hp (by omega) h_143
  omega
private lemma checkQ_163 : checkQ 163 839651511227577461940313689749 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 153 10 = true) hp (by omega) h_153
  omega
private lemma checkQ_179 : checkQ 179 136863196330095126296271131429087 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 179
  · exact ok_of_checkQRange (by decide : checkQRange 136863196330095126296271131429087 173 6 = true) hp (by omega) h_173
  omega
private lemma checkQ_191 : checkQ 191 24498512143087027607032532525806573 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 191
  · exact ok_of_checkQRange (by decide : checkQRange 24498512143087027607032532525806573 183 8 = true) hp (by omega) h_183
  omega
private lemma checkQ_193 : checkQ 193 4679215819329622272943213712429055443 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 4679215819329622272943213712429055443 183 10 = true) hp (by omega) h_183
  omega
private lemma checkQ_211 : checkQ 211 177908464666731568439573928560265116998303 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 211
  · exact ok_of_checkQRange (by decide : checkQRange 177908464666731568439573928560265116998303 203 8 = true) hp (by omega) h_203
  omega

private lemma elim_0 {n : ℕ} (hlo : 9057 ≤ n) (hhi : n ≤ 9529) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 8 9057 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 9537 ≤ n) (hhi : n ≤ 10009) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 8 9537 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 10017 ≤ n) (hhi : n ≤ 10489) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 8 10017 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 10497 ≤ n) (hhi : n ≤ 10969) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 8 10497 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 10977 ≤ n) (hhi : n ≤ 11449) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_109 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 174143243337075397 8 10977 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 11457 ≤ n) (hhi : n ≤ 11929) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_113 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 18981613523741218273 8 11457 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 11937 ≤ n) (hhi : n ≤ 12409) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_113 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 18981613523741218273 8 11937 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 12417 ≤ n) (hhi : n ≤ 12889) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 8 12417 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 12897 ≤ n) (hhi : n ≤ 13369) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 8 12897 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 13377 ≤ n) (hhi : n ≤ 13849) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 8 13377 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 13857 ≤ n) (hhi : n ≤ 14329) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 8 13857 60 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 14337 ≤ n) (hhi : n ≤ 14809) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 8 14337 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 14817 ≤ n) (hhi : n ≤ 15289) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 8 14817 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 15297 ≤ n) (hhi : n ≤ 15769) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 8 15297 60 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 15777 ≤ n) (hhi : n ≤ 16249) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 8 15777 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 16257 ≤ n) (hhi : n ≤ 16729) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 8 16257 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 16737 ≤ n) (hhi : n ≤ 17209) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 8 16737 60 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 17217 ≤ n) (hhi : n ≤ 17689) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 8 17217 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 17697 ≤ n) (hhi : n ≤ 18169) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 8 17697 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 18177 ≤ n) (hhi : n ≤ 18649) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 18177 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 18657 ≤ n) (hhi : n ≤ 19129) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 18657 60 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 19137 ≤ n) (hhi : n ≤ 19609) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 19137 60 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 19617 ≤ n) (hhi : n ≤ 20089) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 19617 60 = true) hlo (by omega) (by omega))
private lemma elim_23 {n : ℕ} (hlo : 20097 ≤ n) (hhi : n ≤ 20569) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 20097 60 = true) hlo (by omega) (by omega))
private lemma elim_24 {n : ℕ} (hlo : 20577 ≤ n) (hhi : n ≤ 21049) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 20577 60 = true) hlo (by omega) (by omega))
private lemma elim_25 {n : ℕ} (hlo : 21057 ≤ n) (hhi : n ≤ 21529) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 21057 60 = true) hlo (by omega) (by omega))
private lemma elim_26 {n : ℕ} (hlo : 21537 ≤ n) (hhi : n ≤ 22009) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 5560606034619718290995454899 8 21537 60 = true) hlo (by omega) (by omega))
private lemma elim_27 {n : ℕ} (hlo : 22017 ≤ n) (hhi : n ≤ 22489) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 5560606034619718290995454899 8 22017 60 = true) hlo (by omega) (by omega))
private lemma elim_28 {n : ℕ} (hlo : 22497 ≤ n) (hhi : n ≤ 22969) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 22497 60 = true) hlo (by omega) (by omega))
private lemma elim_29 {n : ℕ} (hlo : 22977 ≤ n) (hhi : n ≤ 23449) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 22977 60 = true) hlo (by omega) (by omega))
private lemma elim_30 {n : ℕ} (hlo : 23457 ≤ n) (hhi : n ≤ 23649) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 23457 25 = true) hlo (by omega) (by omega))
private lemma elim_31 {n : ℕ} (hlo : 23665 ≤ n) (hhi : n ≤ 24137) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 23665 60 = true) hlo (by omega) (by omega))
private lemma elim_32 {n : ℕ} (hlo : 24145 ≤ n) (hhi : n ≤ 24617) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 24145 60 = true) hlo (by omega) (by omega))
private lemma elim_33 {n : ℕ} (hlo : 24625 ≤ n) (hhi : n ≤ 24865) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 24625 31 = true) hlo (by omega) (by omega))
private lemma elim_34 {n : ℕ} (hlo : 24881 ≤ n) (hhi : n ≤ 25353) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 24881 60 = true) hlo (by omega) (by omega))
private lemma elim_35 {n : ℕ} (hlo : 25361 ≤ n) (hhi : n ≤ 25833) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 25361 60 = true) hlo (by omega) (by omega))
private lemma elim_36 {n : ℕ} (hlo : 25841 ≤ n) (hhi : n ≤ 26313) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 25841 60 = true) hlo (by omega) (by omega))
private lemma elim_37 {n : ℕ} (hlo : 26321 ≤ n) (hhi : n ≤ 26793) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 26321 60 = true) hlo (by omega) (by omega))
private lemma elim_38 {n : ℕ} (hlo : 26801 ≤ n) (hhi : n ≤ 27273) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 26801 60 = true) hlo (by omega) (by omega))
private lemma elim_39 {n : ℕ} (hlo : 27281 ≤ n) (hhi : n ≤ 27753) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 27281 60 = true) hlo (by omega) (by omega))
private lemma elim_40 {n : ℕ} (hlo : 27761 ≤ n) (hhi : n ≤ 28233) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 27761 60 = true) hlo (by omega) (by omega))
private lemma elim_41 {n : ℕ} (hlo : 28241 ≤ n) (hhi : n ≤ 28713) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 28241 60 = true) hlo (by omega) (by omega))
private lemma elim_42 {n : ℕ} (hlo : 28721 ≤ n) (hhi : n ≤ 29193) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 28721 60 = true) hlo (by omega) (by omega))
private lemma elim_43 {n : ℕ} (hlo : 29201 ≤ n) (hhi : n ≤ 29673) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 29201 60 = true) hlo (by omega) (by omega))
private lemma elim_44 {n : ℕ} (hlo : 29681 ≤ n) (hhi : n ≤ 30153) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 29681 60 = true) hlo (by omega) (by omega))
private lemma elim_45 {n : ℕ} (hlo : 30161 ≤ n) (hhi : n ≤ 30633) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 30161 60 = true) hlo (by omega) (by omega))
private lemma elim_46 {n : ℕ} (hlo : 30641 ≤ n) (hhi : n ≤ 31113) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 30641 60 = true) hlo (by omega) (by omega))
private lemma elim_47 {n : ℕ} (hlo : 31121 ≤ n) (hhi : n ≤ 31593) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 31121 60 = true) hlo (by omega) (by omega))
private lemma elim_48 {n : ℕ} (hlo : 31601 ≤ n) (hhi : n ≤ 32073) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 31601 60 = true) hlo (by omega) (by omega))
private lemma elim_49 {n : ℕ} (hlo : 32081 ≤ n) (hhi : n ≤ 32553) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 32081 60 = true) hlo (by omega) (by omega))
private lemma elim_50 {n : ℕ} (hlo : 32561 ≤ n) (hhi : n ≤ 33033) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 32561 60 = true) hlo (by omega) (by omega))
private lemma elim_51 {n : ℕ} (hlo : 33041 ≤ n) (hhi : n ≤ 33513) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 33041 60 = true) hlo (by omega) (by omega))
private lemma elim_52 {n : ℕ} (hlo : 33521 ≤ n) (hhi : n ≤ 33993) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 33521 60 = true) hlo (by omega) (by omega))
private lemma elim_53 {n : ℕ} (hlo : 34001 ≤ n) (hhi : n ≤ 34473) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 34001 60 = true) hlo (by omega) (by omega))
private lemma elim_54 {n : ℕ} (hlo : 34481 ≤ n) (hhi : n ≤ 34953) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 34481 60 = true) hlo (by omega) (by omega))
private lemma elim_55 {n : ℕ} (hlo : 34961 ≤ n) (hhi : n ≤ 35433) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 34961 60 = true) hlo (by omega) (by omega))
private lemma elim_56 {n : ℕ} (hlo : 35441 ≤ n) (hhi : n ≤ 35913) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 35441 60 = true) hlo (by omega) (by omega))
private lemma elim_57 {n : ℕ} (hlo : 35921 ≤ n) (hhi : n ≤ 36393) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_193 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4679215819329622272943213712429055443 8 35921 60 = true) hlo (by omega) (by omega))
private lemma elim_58 {n : ℕ} (hlo : 36401 ≤ n) (hhi : n ≤ 36873) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 36401 60 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 9049 ≤ n) (hhi : n ≤ 36873) (hmod : n % 8 = 1)
    (hne_9049 : n ≠ 9049)
    (hne_23657 : n ≠ 23657)
    (hne_24873 : n ≠ 24873)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 9529
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 10009
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 10489
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 10969
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 11449
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 11929
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 12409
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 12889
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 13369
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 13849
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 14329
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 14809
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 15289
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 15769
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 16249
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 16729
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 17209
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 17689
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 18169
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 18649
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 19129
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 19609
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 20089
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 20569
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 21049
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 21529
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 22009
  · exact elim_26 (by omega) h26 hmod
  by_cases h27 : n ≤ 22489
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 22969
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 23449
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 23649
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 24137
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 24617
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 24865
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 25353
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 25833
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 26313
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 26793
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 27273
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 27753
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 28233
  · exact elim_40 (by omega) h40 hmod
  by_cases h41 : n ≤ 28713
  · exact elim_41 (by omega) h41 hmod
  by_cases h42 : n ≤ 29193
  · exact elim_42 (by omega) h42 hmod
  by_cases h43 : n ≤ 29673
  · exact elim_43 (by omega) h43 hmod
  by_cases h44 : n ≤ 30153
  · exact elim_44 (by omega) h44 hmod
  by_cases h45 : n ≤ 30633
  · exact elim_45 (by omega) h45 hmod
  by_cases h46 : n ≤ 31113
  · exact elim_46 (by omega) h46 hmod
  by_cases h47 : n ≤ 31593
  · exact elim_47 (by omega) h47 hmod
  by_cases h48 : n ≤ 32073
  · exact elim_48 (by omega) h48 hmod
  by_cases h49 : n ≤ 32553
  · exact elim_49 (by omega) h49 hmod
  by_cases h50 : n ≤ 33033
  · exact elim_50 (by omega) h50 hmod
  by_cases h51 : n ≤ 33513
  · exact elim_51 (by omega) h51 hmod
  by_cases h52 : n ≤ 33993
  · exact elim_52 (by omega) h52 hmod
  by_cases h53 : n ≤ 34473
  · exact elim_53 (by omega) h53 hmod
  by_cases h54 : n ≤ 34953
  · exact elim_54 (by omega) h54 hmod
  by_cases h55 : n ≤ 35433
  · exact elim_55 (by omega) h55 hmod
  by_cases h56 : n ≤ 35913
  · exact elim_56 (by omega) h56 hmod
  by_cases h57 : n ≤ 36393
  · exact elim_57 (by omega) h57 hmod
  by_cases h58 : n ≤ 36873
  · exact elim_58 (by omega) h58 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_9049 : n = 9049
  · subst h_9049; exact h1 hdvd2 hsmooth hex
  by_cases h_23657 : n = 23657
  · subst h_23657; exact h2 hdvd2 hsmooth hex
  by_cases h_24873 : n = 24873
  · subst h_24873; exact h3 hdvd2 hsmooth hex
  by_cases hge : 36881 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_9049 h_23657 h_24873 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
