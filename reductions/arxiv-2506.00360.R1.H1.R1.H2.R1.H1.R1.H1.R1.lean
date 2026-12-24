import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Even `n ≡ 0 (mod 4)` elimination up to `n = 22960`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1.H1` (`n ≥ 504`, `n % 4 = 0`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7` (so any odd prime `p ∣ d`
must have `-7` as a quadratic residue mod `p` or `p = 7`), only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable need appear in the primorial `Q`. Stripping `gcd` against
the filtered primorials eliminates all **5612** values `n ∈ [504, 22960]` with
`n % 4 = 0` except the survivors `[5996, 9168, 10732]` (zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 5996`.
- `H2`: isolated concrete case `n = 9168`.
- `H3`: isolated concrete case `n = 10732`.
- `H4`: remaining cases `n ≥ 22964`, `n % 4 = 0`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 5996`. -/
def H1 : Prop :=
    (5996 * (5996 - 1) / 2 + 1) ∣ Nat.factorial (5996 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (5996 * (5996 - 1) / 2 + 1) → (p - 1) ^ 2 < 5996) →
    ¬ ∃ Y : Set (SymmetricGroup 5996),
      (∀ g : SymmetricGroup 5996, ∃! ty : SymmetricGroup 5996 × SymmetricGroup 5996,
        ty.1 ∈ insert 1 (transpositions 5996) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 5996, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (5996 * (5996 - 1) / 2 + 1) *
          {y : SymmetricGroup 5996 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (5996 - 2))

/-- Isolated concrete case `n = 9168`. -/
def H2 : Prop :=
    (9168 * (9168 - 1) / 2 + 1) ∣ Nat.factorial (9168 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (9168 * (9168 - 1) / 2 + 1) → (p - 1) ^ 2 < 9168) →
    ¬ ∃ Y : Set (SymmetricGroup 9168),
      (∀ g : SymmetricGroup 9168, ∃! ty : SymmetricGroup 9168 × SymmetricGroup 9168,
        ty.1 ∈ insert 1 (transpositions 9168) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 9168, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (9168 * (9168 - 1) / 2 + 1) *
          {y : SymmetricGroup 9168 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (9168 - 2))

/-- Isolated concrete case `n = 10732`. -/
def H3 : Prop :=
    (10732 * (10732 - 1) / 2 + 1) ∣ Nat.factorial (10732 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (10732 * (10732 - 1) / 2 + 1) → (p - 1) ^ 2 < 10732) →
    ¬ ∃ Y : Set (SymmetricGroup 10732),
      (∀ g : SymmetricGroup 10732, ∃! ty : SymmetricGroup 10732 × SymmetricGroup 10732,
        ty.1 ∈ insert 1 (transpositions 10732) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 10732, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (10732 * (10732 - 1) / 2 + 1) *
          {y : SymmetricGroup 10732 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (10732 - 2))

/-- Remaining cases with `n ≡ 0 (mod 4)`, starting at `n ≥ 22964`. -/
def H4 : Prop := ∀ n : ℕ, 22964 ≤ n → n % 4 = 0 →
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

private def checkQ (P Q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < P → 2 < p → p ∣ Q ∨ noSqrtNeg7B p = true

private def checkOne (Q n : ℕ) : Bool :=
  let c := stripGcd Q 10 (n * (n - 1) / 2 + 1)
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

private lemma odd_d_of_mod4_0 {n : ℕ} (hmod : n % 4 = 0) : (n * (n - 1) / 2 + 1) % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
  cases k with
  | zero => norm_num
  | succ m =>
    have heq : (4 * (m + 1)) * (4 * (m + 1) - 1) / 2 = 2 * (m + 1) * (4 * m + 3) := by
      have : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
      rw [this]
      have : 4 * (m + 1) * (4 * m + 3) = 2 * (2 * (m + 1) * (4 * m + 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
    rw [heq, mul_assoc]; omega

private lemma not_smooth_of_checkOne {n P Q : ℕ}
    (hn : 1 ≤ n) (hmod4 : n % 4 = 0)
    (hQ : checkQ P Q)
    (hP : n ≤ (P - 1) ^ 2)
    (hc : checkOne Q n = true) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  intro hsmooth
  set d := n * (n - 1) / 2 + 1
  set c := stripGcd Q 10 d
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨hgt1, hgcd1⟩ := hc
  have hqprime : c.minFac.Prime := Nat.minFac_prime (Nat.ne_of_gt hgt1)
  have hqdvdc : c.minFac ∣ c := Nat.minFac_dvd c
  have hqdvdd : c.minFac ∣ d := dvd_trans hqdvdc (stripGcd_dvd Q 10 d)
  have hqne2 : c.minFac ≠ 2 := by
    intro h2
    have hd2 : 2 ∣ d := h2 ▸ hqdvdd
    have hodd : d % 2 = 1 := odd_d_of_mod4_0 hmod4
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

private lemma checkQ_37 : checkQ 37 51359 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 51359 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 37
  · exact ok_of_checkQRange (by decide : checkQRange 51359 23 14 = true) hp (by omega) h_23
  omega
private lemma checkQ_43 : checkQ 43 1900283 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 1900283 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 1900283 23 20 = true) hp (by omega) h_23
  omega
private lemma checkQ_53 : checkQ 53 81712169 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 81712169 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 81712169 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 81712169 43 10 = true) hp (by omega) h_43
  omega
private lemma checkQ_67 : checkQ 67 4330744957 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 4330744957 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 4330744957 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 4330744957 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 67
  · exact ok_of_checkQRange (by decide : checkQRange 4330744957 63 4 = true) hp (by omega) h_63
  omega
private lemma checkQ_71 : checkQ 71 290159912119 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 290159912119 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 290159912119 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 290159912119 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 71
  · exact ok_of_checkQRange (by decide : checkQRange 290159912119 63 8 = true) hp (by omega) h_63
  omega
private lemma checkQ_79 : checkQ 79 20601353760449 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 20601353760449 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 20601353760449 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 20601353760449 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 79
  · exact ok_of_checkQRange (by decide : checkQRange 20601353760449 63 16 = true) hp (by omega) h_63
  omega
private lemma checkQ_107 : checkQ 107 1627506947075471 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 107
  · exact ok_of_checkQRange (by decide : checkQRange 1627506947075471 103 4 = true) hp (by omega) h_103
  omega
private lemma checkQ_109 : checkQ 109 174143243337075397 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 109
  · exact ok_of_checkQRange (by decide : checkQRange 174143243337075397 103 6 = true) hp (by omega) h_103
  omega
private lemma checkQ_113 : checkQ 113 18981613523741218273 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 18981613523741218273 103 10 = true) hp (by omega) h_103
  omega
private lemma checkQ_127 : checkQ 127 2144922328182757664849 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 103 20 = true) hp (by omega) h_103
  by_cases h_123 : p < 127
  · exact ok_of_checkQRange (by decide : checkQRange 2144922328182757664849 123 4 = true) hp (by omega) h_123
  omega
private lemma checkQ_137 : checkQ 137 272405135679210223435823 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 103 20 = true) hp (by omega) h_103
  by_cases h_123 : p < 137
  · exact ok_of_checkQRange (by decide : checkQRange 272405135679210223435823 123 14 = true) hp (by omega) h_123
  omega
private lemma checkQ_149 : checkQ 149 37319503588051800610707751 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 103 20 = true) hp (by omega) h_103
  by_cases h_123 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 123 20 = true) hp (by omega) h_123
  by_cases h_143 : p < 149
  · exact ok_of_checkQRange (by decide : checkQRange 37319503588051800610707751 143 6 = true) hp (by omega) h_143
  omega
private lemma checkQ_151 : checkQ 151 5560606034619718290995454899 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 103 20 = true) hp (by omega) h_103
  by_cases h_123 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 123 20 = true) hp (by omega) h_123
  by_cases h_143 : p < 151
  · exact ok_of_checkQRange (by decide : checkQRange 5560606034619718290995454899 143 8 = true) hp (by omega) h_143
  omega
private lemma checkQ_163 : checkQ 163 839651511227577461940313689749 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 3 20 = true) hp (by omega) h_3
  by_cases h_23 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 23 20 = true) hp (by omega) h_23
  by_cases h_43 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 43 20 = true) hp (by omega) h_43
  by_cases h_63 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 63 20 = true) hp (by omega) h_63
  by_cases h_83 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 83 20 = true) hp (by omega) h_83
  by_cases h_103 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 103 20 = true) hp (by omega) h_103
  by_cases h_123 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 123 20 = true) hp (by omega) h_123
  by_cases h_143 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 839651511227577461940313689749 143 20 = true) hp (by omega) h_143
  omega

private lemma elim_0 {n : ℕ} (hlo : 504 ≤ n) (hhi : n ≤ 900) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_37 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 51359 4 504 100 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 904 ≤ n) (hhi : n ≤ 1300) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_43 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1900283 4 904 100 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 1304 ≤ n) (hhi : n ≤ 1700) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_43 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1900283 4 1304 100 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 1704 ≤ n) (hhi : n ≤ 2100) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_53 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 81712169 4 1704 100 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 2104 ≤ n) (hhi : n ≤ 2500) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_53 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 81712169 4 2104 100 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 2504 ≤ n) (hhi : n ≤ 2704) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_53 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 81712169 4 2504 51 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 2708 ≤ n) (hhi : n ≤ 3104) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4330744957 4 2708 100 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 3108 ≤ n) (hhi : n ≤ 3504) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4330744957 4 3108 100 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 3508 ≤ n) (hhi : n ≤ 3904) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4330744957 4 3508 100 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 3908 ≤ n) (hhi : n ≤ 4304) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_67 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4330744957 4 3908 100 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 4308 ≤ n) (hhi : n ≤ 4704) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_71 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 290159912119 4 4308 100 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 4708 ≤ n) (hhi : n ≤ 5104) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 20601353760449 4 4708 100 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 5108 ≤ n) (hhi : n ≤ 5504) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 20601353760449 4 5108 100 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 5508 ≤ n) (hhi : n ≤ 5904) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 20601353760449 4 5508 100 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 5908 ≤ n) (hhi : n ≤ 5992) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_79 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 20601353760449 4 5908 22 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 6000 ≤ n) (hhi : n ≤ 6396) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 6000 100 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 6400 ≤ n) (hhi : n ≤ 6796) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 6400 100 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 6800 ≤ n) (hhi : n ≤ 7196) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 6800 100 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 7200 ≤ n) (hhi : n ≤ 7596) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 7200 100 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 7600 ≤ n) (hhi : n ≤ 7996) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 7600 100 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 8000 ≤ n) (hhi : n ≤ 8396) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 8000 100 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 8400 ≤ n) (hhi : n ≤ 8796) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 8400 100 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 8800 ≤ n) (hhi : n ≤ 9164) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 8800 92 = true) hlo (by omega) (by omega))
private lemma elim_23 {n : ℕ} (hlo : 9172 ≤ n) (hhi : n ≤ 9568) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 9172 100 = true) hlo (by omega) (by omega))
private lemma elim_24 {n : ℕ} (hlo : 9572 ≤ n) (hhi : n ≤ 9968) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 9572 100 = true) hlo (by omega) (by omega))
private lemma elim_25 {n : ℕ} (hlo : 9972 ≤ n) (hhi : n ≤ 10368) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 9972 100 = true) hlo (by omega) (by omega))
private lemma elim_26 {n : ℕ} (hlo : 10372 ≤ n) (hhi : n ≤ 10728) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 10372 90 = true) hlo (by omega) (by omega))
private lemma elim_27 {n : ℕ} (hlo : 10736 ≤ n) (hhi : n ≤ 11132) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_107 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1627506947075471 4 10736 100 = true) hlo (by omega) (by omega))
private lemma elim_28 {n : ℕ} (hlo : 11136 ≤ n) (hhi : n ≤ 11532) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_109 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 174143243337075397 4 11136 100 = true) hlo (by omega) (by omega))
private lemma elim_29 {n : ℕ} (hlo : 11536 ≤ n) (hhi : n ≤ 11932) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_113 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 18981613523741218273 4 11536 100 = true) hlo (by omega) (by omega))
private lemma elim_30 {n : ℕ} (hlo : 11936 ≤ n) (hhi : n ≤ 12332) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_113 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 18981613523741218273 4 11936 100 = true) hlo (by omega) (by omega))
private lemma elim_31 {n : ℕ} (hlo : 12336 ≤ n) (hhi : n ≤ 12732) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 12336 100 = true) hlo (by omega) (by omega))
private lemma elim_32 {n : ℕ} (hlo : 12736 ≤ n) (hhi : n ≤ 13132) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 12736 100 = true) hlo (by omega) (by omega))
private lemma elim_33 {n : ℕ} (hlo : 13136 ≤ n) (hhi : n ≤ 13532) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 13136 100 = true) hlo (by omega) (by omega))
private lemma elim_34 {n : ℕ} (hlo : 13536 ≤ n) (hhi : n ≤ 13932) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 13536 100 = true) hlo (by omega) (by omega))
private lemma elim_35 {n : ℕ} (hlo : 13936 ≤ n) (hhi : n ≤ 14332) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 13936 100 = true) hlo (by omega) (by omega))
private lemma elim_36 {n : ℕ} (hlo : 14336 ≤ n) (hhi : n ≤ 14732) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 14336 100 = true) hlo (by omega) (by omega))
private lemma elim_37 {n : ℕ} (hlo : 14736 ≤ n) (hhi : n ≤ 15132) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 14736 100 = true) hlo (by omega) (by omega))
private lemma elim_38 {n : ℕ} (hlo : 15136 ≤ n) (hhi : n ≤ 15532) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2144922328182757664849 4 15136 100 = true) hlo (by omega) (by omega))
private lemma elim_39 {n : ℕ} (hlo : 15536 ≤ n) (hhi : n ≤ 15932) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 4 15536 100 = true) hlo (by omega) (by omega))
private lemma elim_40 {n : ℕ} (hlo : 15936 ≤ n) (hhi : n ≤ 16332) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 4 15936 100 = true) hlo (by omega) (by omega))
private lemma elim_41 {n : ℕ} (hlo : 16336 ≤ n) (hhi : n ≤ 16732) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 4 16336 100 = true) hlo (by omega) (by omega))
private lemma elim_42 {n : ℕ} (hlo : 16736 ≤ n) (hhi : n ≤ 17132) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 4 16736 100 = true) hlo (by omega) (by omega))
private lemma elim_43 {n : ℕ} (hlo : 17136 ≤ n) (hhi : n ≤ 17532) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 4 17136 100 = true) hlo (by omega) (by omega))
private lemma elim_44 {n : ℕ} (hlo : 17536 ≤ n) (hhi : n ≤ 17932) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 4 17536 100 = true) hlo (by omega) (by omega))
private lemma elim_45 {n : ℕ} (hlo : 17936 ≤ n) (hhi : n ≤ 18332) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 272405135679210223435823 4 17936 100 = true) hlo (by omega) (by omega))
private lemma elim_46 {n : ℕ} (hlo : 18336 ≤ n) (hhi : n ≤ 18732) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 18336 100 = true) hlo (by omega) (by omega))
private lemma elim_47 {n : ℕ} (hlo : 18736 ≤ n) (hhi : n ≤ 19132) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 18736 100 = true) hlo (by omega) (by omega))
private lemma elim_48 {n : ℕ} (hlo : 19136 ≤ n) (hhi : n ≤ 19532) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 19136 100 = true) hlo (by omega) (by omega))
private lemma elim_49 {n : ℕ} (hlo : 19536 ≤ n) (hhi : n ≤ 19932) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 19536 100 = true) hlo (by omega) (by omega))
private lemma elim_50 {n : ℕ} (hlo : 19936 ≤ n) (hhi : n ≤ 20332) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 19936 100 = true) hlo (by omega) (by omega))
private lemma elim_51 {n : ℕ} (hlo : 20336 ≤ n) (hhi : n ≤ 20732) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 20336 100 = true) hlo (by omega) (by omega))
private lemma elim_52 {n : ℕ} (hlo : 20736 ≤ n) (hhi : n ≤ 21132) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 20736 100 = true) hlo (by omega) (by omega))
private lemma elim_53 {n : ℕ} (hlo : 21136 ≤ n) (hhi : n ≤ 21532) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 4 21136 100 = true) hlo (by omega) (by omega))
private lemma elim_54 {n : ℕ} (hlo : 21536 ≤ n) (hhi : n ≤ 21932) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 5560606034619718290995454899 4 21536 100 = true) hlo (by omega) (by omega))
private lemma elim_55 {n : ℕ} (hlo : 21936 ≤ n) (hhi : n ≤ 22332) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 5560606034619718290995454899 4 21936 100 = true) hlo (by omega) (by omega))
private lemma elim_56 {n : ℕ} (hlo : 22336 ≤ n) (hhi : n ≤ 22732) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 22336 100 = true) hlo (by omega) (by omega))
private lemma elim_57 {n : ℕ} (hlo : 22736 ≤ n) (hhi : n ≤ 22960) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 22736 57 = true) hlo (by omega) (by omega))

private lemma not_smooth_mod4_0_elim {n : ℕ} (hlo : 504 ≤ n) (hhi : n ≤ 22960) (hmod : n % 4 = 0)
    (hne_5996 : n ≠ 5996)
    (hne_9168 : n ≠ 9168)
    (hne_10732 : n ≠ 10732)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 900
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 1300
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 1700
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 2100
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 2500
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 2704
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 3104
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 3504
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 3904
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 4304
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 4704
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 5104
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 5504
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 5904
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 5992
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 6396
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 6796
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 7196
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 7596
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 7996
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 8396
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 8796
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 9164
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 9568
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 9968
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 10368
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 10728
  · exact elim_26 (by omega) h26 hmod
  by_cases h27 : n ≤ 11132
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 11532
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 11932
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 12332
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 12732
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 13132
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 13532
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 13932
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 14332
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 14732
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 15132
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 15532
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 15932
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 16332
  · exact elim_40 (by omega) h40 hmod
  by_cases h41 : n ≤ 16732
  · exact elim_41 (by omega) h41 hmod
  by_cases h42 : n ≤ 17132
  · exact elim_42 (by omega) h42 hmod
  by_cases h43 : n ≤ 17532
  · exact elim_43 (by omega) h43 hmod
  by_cases h44 : n ≤ 17932
  · exact elim_44 (by omega) h44 hmod
  by_cases h45 : n ≤ 18332
  · exact elim_45 (by omega) h45 hmod
  by_cases h46 : n ≤ 18732
  · exact elim_46 (by omega) h46 hmod
  by_cases h47 : n ≤ 19132
  · exact elim_47 (by omega) h47 hmod
  by_cases h48 : n ≤ 19532
  · exact elim_48 (by omega) h48 hmod
  by_cases h49 : n ≤ 19932
  · exact elim_49 (by omega) h49 hmod
  by_cases h50 : n ≤ 20332
  · exact elim_50 (by omega) h50 hmod
  by_cases h51 : n ≤ 20732
  · exact elim_51 (by omega) h51 hmod
  by_cases h52 : n ≤ 21132
  · exact elim_52 (by omega) h52 hmod
  by_cases h53 : n ≤ 21532
  · exact elim_53 (by omega) h53 hmod
  by_cases h54 : n ≤ 21932
  · exact elim_54 (by omega) h54 hmod
  by_cases h55 : n ≤ 22332
  · exact elim_55 (by omega) h55 hmod
  by_cases h56 : n ≤ 22732
  · exact elim_56 (by omega) h56 hmod
  by_cases h57 : n ≤ 22960
  · exact elim_57 (by omega) h57 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn504 hmod4 hdvd2 hsmooth hex
  by_cases h_5996 : n = 5996
  · subst h_5996; exact h1 hdvd2 hsmooth hex
  by_cases h_9168 : n = 9168
  · subst h_9168; exact h2 hdvd2 hsmooth hex
  by_cases h_10732 : n = 10732
  · subst h_10732; exact h3 hdvd2 hsmooth hex
  by_cases hge : 22964 ≤ n
  · exact h4 n hge hmod4 hdvd2 hsmooth hex
  · exact not_smooth_mod4_0_elim hn504 (by omega) hmod4 h_5996 h_9168 h_10732 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H1_R1
