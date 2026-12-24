import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Odd `n ≡ 3 (mod 4)` elimination up to `n = 907` (`n ≡ 7 (mod 8)` up to `n = 1831`)

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1.H2` (`n ≥ 91`, `n % 4 = 3`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

All **203** values `n ∈ [95, 903]` with `n % 4 = 3` and all **115** values
`n ∈ [911, 1823]` with `n % 8 = 7` (**318** values total) fail the strengthened
Rothaus–Thompson smoothness bound, verified via primorial `gcd`-stripping
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into three clean hypotheses:
- `H1`: the isolated concrete case `n = 91` (`d = 4096 = 2^12`).
- `H2`: `n ≥ 907`, `n % 8 = 3` (first survivor: `n = 907`, `d = 2^3·7·11·23·29`).
- `H3`: `n ≥ 1831`, `n % 8 = 7` (first survivor: `n = 1831`, `d = 2·7·11^2·23·43`).
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 91` (`d = 4096 = 2^12`). -/
def H1 : Prop :=
    (91 * (91 - 1) / 2 + 1) ∣ Nat.factorial (91 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (91 * (91 - 1) / 2 + 1) → (p - 1) ^ 2 < 91) →
    ¬ ∃ Y : Set (SymmetricGroup 91),
      (∀ g : SymmetricGroup 91, ∃! ty : SymmetricGroup 91 × SymmetricGroup 91,
        ty.1 ∈ insert 1 (transpositions 91) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 91, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (91 * (91 - 1) / 2 + 1) *
          {y : SymmetricGroup 91 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (91 - 2))

/-- Remaining cases with `n ≡ 3 (mod 8)`, starting at `n ≥ 907`. -/
def H2 : Prop := ∀ n : ℕ, 907 ≤ n → n % 8 = 3 →
    (n * (n - 1) / 2 + 1) ∣ Nat.factorial (n - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (n * (n - 1) / 2 + 1) → (p - 1) ^ 2 < n) →
    ¬ ∃ Y : Set (SymmetricGroup n),
      (∀ g : SymmetricGroup n, ∃! ty : SymmetricGroup n × SymmetricGroup n,
        ty.1 ∈ insert 1 (transpositions n) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin n, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (n * (n - 1) / 2 + 1) *
          {y : SymmetricGroup n | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (n - 2))

/-- Remaining cases with `n ≡ 7 (mod 8)`, starting at `n ≥ 1831`. -/
def H3 : Prop := ∀ n : ℕ, 1831 ≤ n → n % 8 = 7 →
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

private def checkQRange (Q : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | p, k + 1 => (p < 2 || !isPrimeB p || Q % p == 0) && checkQRange Q (p + 1) k

private lemma dvd_of_checkQRange {Q lo count p : ℕ} (hQ : checkQRange Q lo count = true)
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p < lo + count) : p ∣ Q := by
  induction count generalizing lo with
  | zero => simp at hhi; omega
  | succ k ih =>
    simp only [checkQRange, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', beq_iff_eq] at hQ
    by_cases heq : p = lo
    · subst heq
      rcases hQ.1 with (h | h) | h
      · have := hp.two_le; omega
      · have := prime_imp_isPrimeB hp; simp [h] at this
      · exact Nat.dvd_of_mod_eq_zero h
    · exact ih hQ.2 (by omega) (by omega)

private def checkQ (P Q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p < P → p ∣ Q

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

private lemma not_smooth_of_checkOne {n P Q : ℕ}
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
  have hqgeP : P ≤ c.minFac := by
    by_contra hlt
    have hqQ : c.minFac ∣ Q := hQ c.minFac hqprime (by omega)
    have hqg : c.minFac ∣ Nat.gcd c Q := Nat.dvd_gcd hqdvdc hqQ
    rw [hgcd1] at hqg
    have := Nat.le_of_dvd (by omega) hqg
    have := hqprime.two_le
    omega
  have hsq : (P - 1) ^ 2 ≤ (c.minFac - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have := hsmooth c.minFac hqprime hqdvdd
  omega

private lemma checkQ_11 : checkQ 11 210 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 11
  · exact dvd_of_checkQRange (by decide : checkQRange 210 2 9 = true) hp (by omega) h_2
  omega

private lemma checkQ_13 : checkQ 13 2310 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 13
  · exact dvd_of_checkQRange (by decide : checkQRange 2310 2 11 = true) hp (by omega) h_2
  omega

private lemma checkQ_17 : checkQ 17 30030 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 17
  · exact dvd_of_checkQRange (by decide : checkQRange 30030 2 15 = true) hp (by omega) h_2
  omega

private lemma checkQ_19 : checkQ 19 510510 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 19
  · exact dvd_of_checkQRange (by decide : checkQRange 510510 2 17 = true) hp (by omega) h_2
  omega

private lemma checkQ_23 : checkQ 23 9699690 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 23
  · exact dvd_of_checkQRange (by decide : checkQRange 9699690 2 21 = true) hp (by omega) h_2
  omega

private lemma checkQ_29 : checkQ 29 223092870 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 27
  · exact dvd_of_checkQRange (by decide : checkQRange 223092870 2 25 = true) hp (by omega) h_2
  by_cases h_27 : p < 29
  · exact dvd_of_checkQRange (by decide : checkQRange 223092870 27 2 = true) hp (by omega) h_27
  omega

private lemma checkQ_31 : checkQ 31 6469693230 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 27
  · exact dvd_of_checkQRange (by decide : checkQRange 6469693230 2 25 = true) hp (by omega) h_2
  by_cases h_27 : p < 31
  · exact dvd_of_checkQRange (by decide : checkQRange 6469693230 27 4 = true) hp (by omega) h_27
  omega

private lemma checkQ_37 : checkQ 37 200560490130 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 27
  · exact dvd_of_checkQRange (by decide : checkQRange 200560490130 2 25 = true) hp (by omega) h_2
  by_cases h_27 : p < 37
  · exact dvd_of_checkQRange (by decide : checkQRange 200560490130 27 10 = true) hp (by omega) h_27
  omega

private lemma checkQ_41 : checkQ 41 7420738134810 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 27
  · exact dvd_of_checkQRange (by decide : checkQRange 7420738134810 2 25 = true) hp (by omega) h_2
  by_cases h_27 : p < 41
  · exact dvd_of_checkQRange (by decide : checkQRange 7420738134810 27 14 = true) hp (by omega) h_27
  omega

private lemma checkQ_43 : checkQ 43 304250263527210 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 27
  · exact dvd_of_checkQRange (by decide : checkQRange 304250263527210 2 25 = true) hp (by omega) h_2
  by_cases h_27 : p < 43
  · exact dvd_of_checkQRange (by decide : checkQRange 304250263527210 27 16 = true) hp (by omega) h_27
  omega

private lemma checkQ_47 : checkQ 47 13082761331670030 := by
  intro p hp hlt
  have := hp.two_le
  by_cases h_2 : p < 27
  · exact dvd_of_checkQRange (by decide : checkQRange 13082761331670030 2 25 = true) hp (by omega) h_2
  by_cases h_27 : p < 47
  · exact dvd_of_checkQRange (by decide : checkQRange 13082761331670030 27 20 = true) hp (by omega) h_27
  omega

private lemma elim_0 {n : ℕ} (hlo : 95 ≤ n) (hhi : n ≤ 99) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_11 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 210 4 95 2 = true) hlo (by omega) (by omega))

private lemma elim_1 {n : ℕ} (hlo : 103 ≤ n) (hhi : n ≤ 143) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_13 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 2310 4 103 11 = true) hlo (by omega) (by omega))

private lemma elim_2 {n : ℕ} (hlo : 147 ≤ n) (hhi : n ≤ 255) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_17 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 30030 4 147 28 = true) hlo (by omega) (by omega))

private lemma elim_3 {n : ℕ} (hlo : 259 ≤ n) (hhi : n ≤ 323) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_19 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 510510 4 259 17 = true) hlo (by omega) (by omega))

private lemma elim_4 {n : ℕ} (hlo : 327 ≤ n) (hhi : n ≤ 483) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_23 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 9699690 4 327 40 = true) hlo (by omega) (by omega))

private lemma elim_5 {n : ℕ} (hlo : 487 ≤ n) (hhi : n ≤ 783) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_29 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 223092870 4 487 75 = true) hlo (by omega) (by omega))

private lemma elim_6 {n : ℕ} (hlo : 787 ≤ n) (hhi : n ≤ 899) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_31 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 6469693230 4 787 29 = true) hlo (by omega) (by omega))

private lemma elim_7 {n : ℕ} (hlo : 903 ≤ n) (hhi : n ≤ 903) (_hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_37 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 200560490130 4 903 1 = true) hlo (by omega) (by omega))

private lemma elim_8 {n : ℕ} (hlo : 911 ≤ n) (hhi : n ≤ 1295) (_hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_37 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 200560490130 8 911 49 = true) hlo (by omega) (by omega))

private lemma elim_9 {n : ℕ} (hlo : 1303 ≤ n) (hhi : n ≤ 1599) (_hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_41 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 7420738134810 8 1303 38 = true) hlo (by omega) (by omega))

private lemma elim_10 {n : ℕ} (hlo : 1607 ≤ n) (hhi : n ≤ 1759) (_hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_43 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 304250263527210 8 1607 20 = true) hlo (by omega) (by omega))

private lemma elim_11 {n : ℕ} (hlo : 1767 ≤ n) (hhi : n ≤ 1823) (_hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne checkQ_47 (by omega)
    (checkOne_of_checkStep (by decide : checkStep 13082761331670030 8 1767 8 = true) hlo (by omega) (by omega))

private lemma not_smooth_mod4_3_lt_907 {n : ℕ} (hlo : 95 ≤ n) (hhi : n < 907) (hmod : n % 4 = 3) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 99
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 143
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 255
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 323
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 483
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 783
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 899
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 903
  · exact elim_7 (by omega) h7 hmod
  omega

private lemma not_smooth_mod8_7_lt_1831 {n : ℕ} (hlo : 907 ≤ n) (hhi : n < 1831) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h8 : n ≤ 1295
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 1599
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 1759
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 1823
  · exact elim_11 (by omega) h11 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn91 hmod4 hdvd2 hsmooth hex
  by_cases h91 : n = 91
  · subst h91; exact h1 hdvd2 hsmooth hex
  · by_cases h907 : 907 ≤ n
    · have hmod8 : n % 8 = 3 ∨ n % 8 = 7 := by omega
      rcases hmod8 with hm3 | hm7
      · exact h2 n h907 hm3 hdvd2 hsmooth hex
      · by_cases h1831 : 1831 ≤ n
        · exact h3 n h1831 hm7 hdvd2 hsmooth hex
        · exact not_smooth_mod8_7_lt_1831 h907 (by omega) hm7 hsmooth
    · exact not_smooth_mod4_3_lt_907 (by omega) (by omega) hmod4 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1
