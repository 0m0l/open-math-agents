import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# `n ≡ 7 (mod 8)` elimination over `[11463, 39295]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4` (`n ≥ 11463`, `n % 8 = 7`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (plus `p = 2`) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **3477** values
`n ∈ [11463, 39295]` with `n % 8 = 7` except the survivors `[11463, 21975, 30719]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 11463` (`d = 2 · 7 · 29 · 43 · 53 · 71`).
- `H2`: isolated concrete case `n = 21975` (`d = 2 · 23 · 29^2 · 79^2`).
- `H3`: isolated concrete case `n = 30719` (`d = 2 · 11^2 · 23 · 29 · 37 · 79`).
- `H4`: remaining cases `n ≥ 39303`, `n % 8 = 7`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 11463` (`d = 2 · 7 · 29 · 43 · 53 · 71`). -/
def H1 : Prop :=
    (11463 * (11463 - 1) / 2 + 1) ∣ Nat.factorial (11463 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (11463 * (11463 - 1) / 2 + 1) → (p - 1) ^ 2 < 11463) →
    ¬ ∃ Y : Set (SymmetricGroup 11463),
      (∀ g : SymmetricGroup 11463, ∃! ty : SymmetricGroup 11463 × SymmetricGroup 11463,
        ty.1 ∈ insert 1 (transpositions 11463) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 11463, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (11463 * (11463 - 1) / 2 + 1) *
          {y : SymmetricGroup 11463 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (11463 - 2))

/-- Isolated concrete case `n = 21975` (`d = 2 · 23 · 29^2 · 79^2`). -/
def H2 : Prop :=
    (21975 * (21975 - 1) / 2 + 1) ∣ Nat.factorial (21975 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (21975 * (21975 - 1) / 2 + 1) → (p - 1) ^ 2 < 21975) →
    ¬ ∃ Y : Set (SymmetricGroup 21975),
      (∀ g : SymmetricGroup 21975, ∃! ty : SymmetricGroup 21975 × SymmetricGroup 21975,
        ty.1 ∈ insert 1 (transpositions 21975) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 21975, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (21975 * (21975 - 1) / 2 + 1) *
          {y : SymmetricGroup 21975 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (21975 - 2))

/-- Isolated concrete case `n = 30719` (`d = 2 · 11^2 · 23 · 29 · 37 · 79`). -/
def H3 : Prop :=
    (30719 * (30719 - 1) / 2 + 1) ∣ Nat.factorial (30719 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (30719 * (30719 - 1) / 2 + 1) → (p - 1) ^ 2 < 30719) →
    ¬ ∃ Y : Set (SymmetricGroup 30719),
      (∀ g : SymmetricGroup 30719, ∃! ty : SymmetricGroup 30719 × SymmetricGroup 30719,
        ty.1 ∈ insert 1 (transpositions 30719) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 30719, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (30719 * (30719 - 1) / 2 + 1) *
          {y : SymmetricGroup 30719 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (30719 - 2))

/-- Remaining cases with `n ≡ 7 (mod 8)`, starting at `n ≥ 39303`. -/
def H4 : Prop := ∀ n : ℕ, 39303 ≤ n → n % 8 = 7 →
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

private lemma checkQ_113 : checkQ 113 37963227047482436546 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 37963227047482436546 103 10 = true) hp (by omega) h_103
  omega
private lemma checkQ_127 : checkQ 127 4289844656365515329698 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 127
  · exact ok_of_checkQRange (by decide : checkQRange 4289844656365515329698 123 4 = true) hp (by omega) h_123
  omega
private lemma checkQ_137 : checkQ 137 544810271358420446871646 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 137
  · exact ok_of_checkQRange (by decide : checkQRange 544810271358420446871646 133 4 = true) hp (by omega) h_133
  omega
private lemma checkQ_149 : checkQ 149 74639007176103601221415502 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 149
  · exact ok_of_checkQRange (by decide : checkQRange 74639007176103601221415502 143 6 = true) hp (by omega) h_143
  omega
private lemma checkQ_151 : checkQ 151 11121212069239436581990909798 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 151
  · exact ok_of_checkQRange (by decide : checkQRange 11121212069239436581990909798 143 8 = true) hp (by omega) h_143
  omega
private lemma checkQ_163 : checkQ 163 1679303022455154923880627379498 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 1679303022455154923880627379498 153 10 = true) hp (by omega) h_153
  omega
private lemma checkQ_179 : checkQ 179 273726392660190252592542262858174 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 179
  · exact ok_of_checkQRange (by decide : checkQRange 273726392660190252592542262858174 173 6 = true) hp (by omega) h_173
  omega
private lemma checkQ_191 : checkQ 191 48997024286174055214065065051613146 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 191
  · exact ok_of_checkQRange (by decide : checkQRange 48997024286174055214065065051613146 183 8 = true) hp (by omega) h_183
  omega
private lemma checkQ_193 : checkQ 193 9358431638659244545886427424858110886 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 9358431638659244545886427424858110886 183 10 = true) hp (by omega) h_183
  omega
private lemma checkQ_211 : checkQ 211 355816929333463136879147857120530233996606 := by
  intro p hp hlt
  by_cases h2 : p = 2
  · subst h2; left; exact Nat.dvd_of_mod_eq_zero (by decide)
  have hgt2 : 2 < p := by have := hp.two_le; omega
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 211
  · exact ok_of_checkQRange (by decide : checkQRange 355816929333463136879147857120530233996606 203 8 = true) hp (by omega) h_203
  omega

private lemma elim_0 {n : ℕ} (hlo : 11471 ≤ n) (hhi : n ≤ 11943) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_113 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37963227047482436546 8 11471 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 11951 ≤ n) (hhi : n ≤ 12423) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_113 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37963227047482436546 8 11951 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 12431 ≤ n) (hhi : n ≤ 12903) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4289844656365515329698 8 12431 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 12911 ≤ n) (hhi : n ≤ 13383) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4289844656365515329698 8 12911 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 13391 ≤ n) (hhi : n ≤ 13863) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4289844656365515329698 8 13391 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 13871 ≤ n) (hhi : n ≤ 14343) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4289844656365515329698 8 13871 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 14351 ≤ n) (hhi : n ≤ 14823) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4289844656365515329698 8 14351 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 14831 ≤ n) (hhi : n ≤ 15303) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4289844656365515329698 8 14831 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 15311 ≤ n) (hhi : n ≤ 15783) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_127 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4289844656365515329698 8 15311 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 15791 ≤ n) (hhi : n ≤ 16263) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 544810271358420446871646 8 15791 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 16271 ≤ n) (hhi : n ≤ 16743) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 544810271358420446871646 8 16271 60 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 16751 ≤ n) (hhi : n ≤ 17223) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 544810271358420446871646 8 16751 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 17231 ≤ n) (hhi : n ≤ 17703) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 544810271358420446871646 8 17231 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 17711 ≤ n) (hhi : n ≤ 18183) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_137 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 544810271358420446871646 8 17711 60 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 18191 ≤ n) (hhi : n ≤ 18663) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 74639007176103601221415502 8 18191 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 18671 ≤ n) (hhi : n ≤ 19143) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 74639007176103601221415502 8 18671 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 19151 ≤ n) (hhi : n ≤ 19623) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 74639007176103601221415502 8 19151 60 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 19631 ≤ n) (hhi : n ≤ 20103) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 74639007176103601221415502 8 19631 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 20111 ≤ n) (hhi : n ≤ 20583) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 74639007176103601221415502 8 20111 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 20591 ≤ n) (hhi : n ≤ 21063) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 74639007176103601221415502 8 20591 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 21071 ≤ n) (hhi : n ≤ 21543) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 74639007176103601221415502 8 21071 60 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 21551 ≤ n) (hhi : n ≤ 21967) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 11121212069239436581990909798 8 21551 53 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 21983 ≤ n) (hhi : n ≤ 22455) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 11121212069239436581990909798 8 21983 60 = true) hlo (by omega) (by omega))
private lemma elim_23 {n : ℕ} (hlo : 22463 ≤ n) (hhi : n ≤ 22935) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1679303022455154923880627379498 8 22463 60 = true) hlo (by omega) (by omega))
private lemma elim_24 {n : ℕ} (hlo : 22943 ≤ n) (hhi : n ≤ 23415) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1679303022455154923880627379498 8 22943 60 = true) hlo (by omega) (by omega))
private lemma elim_25 {n : ℕ} (hlo : 23423 ≤ n) (hhi : n ≤ 23895) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1679303022455154923880627379498 8 23423 60 = true) hlo (by omega) (by omega))
private lemma elim_26 {n : ℕ} (hlo : 23903 ≤ n) (hhi : n ≤ 24375) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1679303022455154923880627379498 8 23903 60 = true) hlo (by omega) (by omega))
private lemma elim_27 {n : ℕ} (hlo : 24383 ≤ n) (hhi : n ≤ 24855) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1679303022455154923880627379498 8 24383 60 = true) hlo (by omega) (by omega))
private lemma elim_28 {n : ℕ} (hlo : 24863 ≤ n) (hhi : n ≤ 25335) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1679303022455154923880627379498 8 24863 60 = true) hlo (by omega) (by omega))
private lemma elim_29 {n : ℕ} (hlo : 25343 ≤ n) (hhi : n ≤ 25815) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 1679303022455154923880627379498 8 25343 60 = true) hlo (by omega) (by omega))
private lemma elim_30 {n : ℕ} (hlo : 25823 ≤ n) (hhi : n ≤ 26295) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 25823 60 = true) hlo (by omega) (by omega))
private lemma elim_31 {n : ℕ} (hlo : 26303 ≤ n) (hhi : n ≤ 26775) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 26303 60 = true) hlo (by omega) (by omega))
private lemma elim_32 {n : ℕ} (hlo : 26783 ≤ n) (hhi : n ≤ 27255) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 26783 60 = true) hlo (by omega) (by omega))
private lemma elim_33 {n : ℕ} (hlo : 27263 ≤ n) (hhi : n ≤ 27735) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 27263 60 = true) hlo (by omega) (by omega))
private lemma elim_34 {n : ℕ} (hlo : 27743 ≤ n) (hhi : n ≤ 28215) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 27743 60 = true) hlo (by omega) (by omega))
private lemma elim_35 {n : ℕ} (hlo : 28223 ≤ n) (hhi : n ≤ 28695) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 28223 60 = true) hlo (by omega) (by omega))
private lemma elim_36 {n : ℕ} (hlo : 28703 ≤ n) (hhi : n ≤ 29175) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 28703 60 = true) hlo (by omega) (by omega))
private lemma elim_37 {n : ℕ} (hlo : 29183 ≤ n) (hhi : n ≤ 29655) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 29183 60 = true) hlo (by omega) (by omega))
private lemma elim_38 {n : ℕ} (hlo : 29663 ≤ n) (hhi : n ≤ 30135) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 29663 60 = true) hlo (by omega) (by omega))
private lemma elim_39 {n : ℕ} (hlo : 30143 ≤ n) (hhi : n ≤ 30615) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 30143 60 = true) hlo (by omega) (by omega))
private lemma elim_40 {n : ℕ} (hlo : 30623 ≤ n) (hhi : n ≤ 30711) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 30623 12 = true) hlo (by omega) (by omega))
private lemma elim_41 {n : ℕ} (hlo : 30727 ≤ n) (hhi : n ≤ 31199) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 30727 60 = true) hlo (by omega) (by omega))
private lemma elim_42 {n : ℕ} (hlo : 31207 ≤ n) (hhi : n ≤ 31679) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 273726392660190252592542262858174 8 31207 60 = true) hlo (by omega) (by omega))
private lemma elim_43 {n : ℕ} (hlo : 31687 ≤ n) (hhi : n ≤ 32159) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 31687 60 = true) hlo (by omega) (by omega))
private lemma elim_44 {n : ℕ} (hlo : 32167 ≤ n) (hhi : n ≤ 32639) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 32167 60 = true) hlo (by omega) (by omega))
private lemma elim_45 {n : ℕ} (hlo : 32647 ≤ n) (hhi : n ≤ 33119) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 32647 60 = true) hlo (by omega) (by omega))
private lemma elim_46 {n : ℕ} (hlo : 33127 ≤ n) (hhi : n ≤ 33599) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 33127 60 = true) hlo (by omega) (by omega))
private lemma elim_47 {n : ℕ} (hlo : 33607 ≤ n) (hhi : n ≤ 34079) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 33607 60 = true) hlo (by omega) (by omega))
private lemma elim_48 {n : ℕ} (hlo : 34087 ≤ n) (hhi : n ≤ 34559) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 34087 60 = true) hlo (by omega) (by omega))
private lemma elim_49 {n : ℕ} (hlo : 34567 ≤ n) (hhi : n ≤ 35039) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 34567 60 = true) hlo (by omega) (by omega))
private lemma elim_50 {n : ℕ} (hlo : 35047 ≤ n) (hhi : n ≤ 35519) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 35047 60 = true) hlo (by omega) (by omega))
private lemma elim_51 {n : ℕ} (hlo : 35527 ≤ n) (hhi : n ≤ 35999) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 48997024286174055214065065051613146 8 35527 60 = true) hlo (by omega) (by omega))
private lemma elim_52 {n : ℕ} (hlo : 36007 ≤ n) (hhi : n ≤ 36479) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_193 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 9358431638659244545886427424858110886 8 36007 60 = true) hlo (by omega) (by omega))
private lemma elim_53 {n : ℕ} (hlo : 36487 ≤ n) (hhi : n ≤ 36959) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 355816929333463136879147857120530233996606 8 36487 60 = true) hlo (by omega) (by omega))
private lemma elim_54 {n : ℕ} (hlo : 36967 ≤ n) (hhi : n ≤ 37439) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 355816929333463136879147857120530233996606 8 36967 60 = true) hlo (by omega) (by omega))
private lemma elim_55 {n : ℕ} (hlo : 37447 ≤ n) (hhi : n ≤ 37919) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 355816929333463136879147857120530233996606 8 37447 60 = true) hlo (by omega) (by omega))
private lemma elim_56 {n : ℕ} (hlo : 37927 ≤ n) (hhi : n ≤ 38399) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 355816929333463136879147857120530233996606 8 37927 60 = true) hlo (by omega) (by omega))
private lemma elim_57 {n : ℕ} (hlo : 38407 ≤ n) (hhi : n ≤ 38879) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 355816929333463136879147857120530233996606 8 38407 60 = true) hlo (by omega) (by omega))
private lemma elim_58 {n : ℕ} (hlo : 38887 ≤ n) (hhi : n ≤ 39295) (hmod : n % 8 = 7) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 355816929333463136879147857120530233996606 8 38887 52 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 11463 ≤ n) (hhi : n ≤ 39295) (hmod : n % 8 = 7)
    (hne_11463 : n ≠ 11463)
    (hne_21975 : n ≠ 21975)
    (hne_30719 : n ≠ 30719)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 11943
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 12423
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 12903
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 13383
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 13863
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 14343
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 14823
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 15303
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 15783
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 16263
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 16743
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 17223
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 17703
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 18183
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 18663
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 19143
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 19623
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 20103
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 20583
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 21063
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 21543
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 21967
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 22455
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 22935
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 23415
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 23895
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 24375
  · exact elim_26 (by omega) h26 hmod
  by_cases h27 : n ≤ 24855
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 25335
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 25815
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 26295
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 26775
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 27255
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 27735
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 28215
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 28695
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 29175
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 29655
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 30135
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 30615
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 30711
  · exact elim_40 (by omega) h40 hmod
  by_cases h41 : n ≤ 31199
  · exact elim_41 (by omega) h41 hmod
  by_cases h42 : n ≤ 31679
  · exact elim_42 (by omega) h42 hmod
  by_cases h43 : n ≤ 32159
  · exact elim_43 (by omega) h43 hmod
  by_cases h44 : n ≤ 32639
  · exact elim_44 (by omega) h44 hmod
  by_cases h45 : n ≤ 33119
  · exact elim_45 (by omega) h45 hmod
  by_cases h46 : n ≤ 33599
  · exact elim_46 (by omega) h46 hmod
  by_cases h47 : n ≤ 34079
  · exact elim_47 (by omega) h47 hmod
  by_cases h48 : n ≤ 34559
  · exact elim_48 (by omega) h48 hmod
  by_cases h49 : n ≤ 35039
  · exact elim_49 (by omega) h49 hmod
  by_cases h50 : n ≤ 35519
  · exact elim_50 (by omega) h50 hmod
  by_cases h51 : n ≤ 35999
  · exact elim_51 (by omega) h51 hmod
  by_cases h52 : n ≤ 36479
  · exact elim_52 (by omega) h52 hmod
  by_cases h53 : n ≤ 36959
  · exact elim_53 (by omega) h53 hmod
  by_cases h54 : n ≤ 37439
  · exact elim_54 (by omega) h54 hmod
  by_cases h55 : n ≤ 37919
  · exact elim_55 (by omega) h55 hmod
  by_cases h56 : n ≤ 38399
  · exact elim_56 (by omega) h56 hmod
  by_cases h57 : n ≤ 38879
  · exact elim_57 (by omega) h57 hmod
  by_cases h58 : n ≤ 39295
  · exact elim_58 (by omega) h58 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_11463 : n = 11463
  · subst h_11463; exact h1 hdvd2 hsmooth hex
  by_cases h_21975 : n = 21975
  · subst h_21975; exact h2 hdvd2 hsmooth hex
  by_cases h_30719 : n = 30719
  · subst h_30719; exact h3 hdvd2 hsmooth hex
  by_cases hge : 39303 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_11463 h_21975 h_30719 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
