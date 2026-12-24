import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# `n ≡ 5 (mod 8)` elimination over `[49989, 70709]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3` (`n ≥ 49989`, `n % 8 = 5`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (and `d` is odd) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **2588** values
`n ∈ [49989, 70709]` with `n % 8 = 5` except the survivors `[49989, 50061, 54629]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 49989` (`d = 11^2 · 23 · 29 · 113 · 137`).
- `H2`: isolated concrete case `n = 50061` (`d = 7 · 67 · 109 · 127 · 193`).
- `H3`: isolated concrete case `n = 54629` (`d = 29 · 43 · 53 · 107 · 211`).
- `H4`: remaining cases `n ≥ 70717`, `n % 8 = 5`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 49989` (`d = 11^2 · 23 · 29 · 113 · 137`). -/
def H1 : Prop :=
    (49989 * (49989 - 1) / 2 + 1) ∣ Nat.factorial (49989 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (49989 * (49989 - 1) / 2 + 1) → (p - 1) ^ 2 < 49989) →
    ¬ ∃ Y : Set (SymmetricGroup 49989),
      (∀ g : SymmetricGroup 49989, ∃! ty : SymmetricGroup 49989 × SymmetricGroup 49989,
        ty.1 ∈ insert 1 (transpositions 49989) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 49989, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (49989 * (49989 - 1) / 2 + 1) *
          {y : SymmetricGroup 49989 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (49989 - 2))

/-- Isolated concrete case `n = 50061` (`d = 7 · 67 · 109 · 127 · 193`). -/
def H2 : Prop :=
    (50061 * (50061 - 1) / 2 + 1) ∣ Nat.factorial (50061 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (50061 * (50061 - 1) / 2 + 1) → (p - 1) ^ 2 < 50061) →
    ¬ ∃ Y : Set (SymmetricGroup 50061),
      (∀ g : SymmetricGroup 50061, ∃! ty : SymmetricGroup 50061 × SymmetricGroup 50061,
        ty.1 ∈ insert 1 (transpositions 50061) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 50061, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (50061 * (50061 - 1) / 2 + 1) *
          {y : SymmetricGroup 50061 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (50061 - 2))

/-- Isolated concrete case `n = 54629` (`d = 29 · 43 · 53 · 107 · 211`). -/
def H3 : Prop :=
    (54629 * (54629 - 1) / 2 + 1) ∣ Nat.factorial (54629 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (54629 * (54629 - 1) / 2 + 1) → (p - 1) ^ 2 < 54629) →
    ¬ ∃ Y : Set (SymmetricGroup 54629),
      (∀ g : SymmetricGroup 54629, ∃! ty : SymmetricGroup 54629 × SymmetricGroup 54629,
        ty.1 ∈ insert 1 (transpositions 54629) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 54629, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (54629 * (54629 - 1) / 2 + 1) *
          {y : SymmetricGroup 54629 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (54629 - 2))

/-- Remaining cases with `n ≡ 5 (mod 8)`, starting at `n ≥ 70717`. -/
def H4 : Prop := ∀ n : ℕ, 70717 ≤ n → n % 8 = 5 →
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
  ∀ p : ℕ, p.Prime → p < P → 2 < p → p ∣ Q ∨ noSqrtNeg7B p = true

private lemma odd_d_of_mod_eq {n : ℕ} (hmod : n % 8 = 5) : (n * (n - 1) / 2 + 1) % 2 = 1 := by
  by_cases h4 : n % 4 = 1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    have heq : (4 * k + 1) * (4 * k + 1 - 1) / 2 = 2 * (k * (4 * k + 1)) := by
      have hsub : 4 * k + 1 - 1 = 4 * k := by omega
      rw [hsub]
      have hm : (4 * k + 1) * (4 * k) = 2 * (2 * (k * (4 * k + 1))) := by ring
      rw [hm, Nat.mul_div_cancel_left _ (by omega)]
    rw [heq]; omega
  · have h40 : n % 4 = 0 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k := ⟨n / 4, by omega⟩
    cases k with
    | zero => norm_num
    | succ m =>
      have heq : (4 * (m + 1)) * (4 * (m + 1) - 1) / 2 = 2 * ((m + 1) * (4 * m + 3)) := by
        have hsub : 4 * (m + 1) - 1 = 4 * m + 3 := by omega
        rw [hsub]
        have hm : 4 * (m + 1) * (4 * m + 3) = 2 * (2 * ((m + 1) * (4 * m + 3))) := by ring
        rw [hm, Nat.mul_div_cancel_left _ (by omega)]
      rw [heq]; omega

private lemma not_smooth_of_checkOne {n P Q : ℕ}
    (hn : 1 ≤ n) (hmod : n % 8 = 5)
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

private lemma checkQ_233 : checkQ 233 37538686044680360940750098926215939686641933 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 213
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 203 10 = true) hp (by omega) h_203
  by_cases h_213 : p < 223
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 213 10 = true) hp (by omega) h_213
  by_cases h_223 : p < 233
  · exact ok_of_checkQRange (by decide : checkQRange 37538686044680360940750098926215939686641933 223 10 = true) hp (by omega) h_223
  omega
private lemma checkQ_239 : checkQ 239 8746513848410524099194773049808313946987570389 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 213
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 203 10 = true) hp (by omega) h_203
  by_cases h_213 : p < 223
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 213 10 = true) hp (by omega) h_213
  by_cases h_223 : p < 233
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 223 10 = true) hp (by omega) h_223
  by_cases h_233 : p < 239
  · exact ok_of_checkQRange (by decide : checkQRange 8746513848410524099194773049808313946987570389 233 6 = true) hp (by omega) h_233
  omega
private lemma checkQ_241 : checkQ 241 2090416809770115259707550758904187033330029322971 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 213
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 203 10 = true) hp (by omega) h_203
  by_cases h_213 : p < 223
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 213 10 = true) hp (by omega) h_213
  by_cases h_223 : p < 233
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 223 10 = true) hp (by omega) h_223
  by_cases h_233 : p < 241
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 233 8 = true) hp (by omega) h_233
  omega
private lemma checkQ_257 : checkQ 257 2090416809770115259707550758904187033330029322971 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 213
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 203 10 = true) hp (by omega) h_203
  by_cases h_213 : p < 223
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 213 10 = true) hp (by omega) h_213
  by_cases h_223 : p < 233
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 223 10 = true) hp (by omega) h_223
  by_cases h_233 : p < 243
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 233 10 = true) hp (by omega) h_233
  by_cases h_243 : p < 253
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 243 10 = true) hp (by omega) h_243
  by_cases h_253 : p < 257
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 253 4 = true) hp (by omega) h_253
  omega
private lemma checkQ_263 : checkQ 263 2090416809770115259707550758904187033330029322971 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 213
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 203 10 = true) hp (by omega) h_203
  by_cases h_213 : p < 223
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 213 10 = true) hp (by omega) h_213
  by_cases h_223 : p < 233
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 223 10 = true) hp (by omega) h_223
  by_cases h_233 : p < 243
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 233 10 = true) hp (by omega) h_233
  by_cases h_243 : p < 253
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 243 10 = true) hp (by omega) h_243
  by_cases h_253 : p < 263
  · exact ok_of_checkQRange (by decide : checkQRange 2090416809770115259707550758904187033330029322971 253 10 = true) hp (by omega) h_253
  omega
private lemma checkQ_269 : checkQ 269 549779620969540313303085849591801189765797711941373 := by
  intro p hp hlt hgt2
  by_cases h_3 : p < 13
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 3 10 = true) hp (by omega) h_3
  by_cases h_13 : p < 23
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 13 10 = true) hp (by omega) h_13
  by_cases h_23 : p < 33
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 23 10 = true) hp (by omega) h_23
  by_cases h_33 : p < 43
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 33 10 = true) hp (by omega) h_33
  by_cases h_43 : p < 53
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 43 10 = true) hp (by omega) h_43
  by_cases h_53 : p < 63
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 53 10 = true) hp (by omega) h_53
  by_cases h_63 : p < 73
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 63 10 = true) hp (by omega) h_63
  by_cases h_73 : p < 83
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 73 10 = true) hp (by omega) h_73
  by_cases h_83 : p < 93
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 83 10 = true) hp (by omega) h_83
  by_cases h_93 : p < 103
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 93 10 = true) hp (by omega) h_93
  by_cases h_103 : p < 113
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 103 10 = true) hp (by omega) h_103
  by_cases h_113 : p < 123
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 113 10 = true) hp (by omega) h_113
  by_cases h_123 : p < 133
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 123 10 = true) hp (by omega) h_123
  by_cases h_133 : p < 143
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 133 10 = true) hp (by omega) h_133
  by_cases h_143 : p < 153
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 143 10 = true) hp (by omega) h_143
  by_cases h_153 : p < 163
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 153 10 = true) hp (by omega) h_153
  by_cases h_163 : p < 173
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 163 10 = true) hp (by omega) h_163
  by_cases h_173 : p < 183
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 173 10 = true) hp (by omega) h_173
  by_cases h_183 : p < 193
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 183 10 = true) hp (by omega) h_183
  by_cases h_193 : p < 203
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 193 10 = true) hp (by omega) h_193
  by_cases h_203 : p < 213
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 203 10 = true) hp (by omega) h_203
  by_cases h_213 : p < 223
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 213 10 = true) hp (by omega) h_213
  by_cases h_223 : p < 233
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 223 10 = true) hp (by omega) h_223
  by_cases h_233 : p < 243
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 233 10 = true) hp (by omega) h_233
  by_cases h_243 : p < 253
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 243 10 = true) hp (by omega) h_243
  by_cases h_253 : p < 263
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 253 10 = true) hp (by omega) h_253
  by_cases h_263 : p < 269
  · exact ok_of_checkQRange (by decide : checkQRange 549779620969540313303085849591801189765797711941373 263 6 = true) hp (by omega) h_263
  omega

private lemma elim_0 {n : ℕ} (hlo : 49997 ≤ n) (hhi : n ≤ 50053) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 49997 8 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 50069 ≤ n) (hhi : n ≤ 50541) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 50069 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 50549 ≤ n) (hhi : n ≤ 51021) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 50549 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 51029 ≤ n) (hhi : n ≤ 51501) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 51029 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 51509 ≤ n) (hhi : n ≤ 51981) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 51509 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 51989 ≤ n) (hhi : n ≤ 52461) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 51989 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 52469 ≤ n) (hhi : n ≤ 52941) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 52469 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 52949 ≤ n) (hhi : n ≤ 53421) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 52949 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 53429 ≤ n) (hhi : n ≤ 53901) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 53429 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 53909 ≤ n) (hhi : n ≤ 54381) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 53909 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 54389 ≤ n) (hhi : n ≤ 54621) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 54389 30 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 54637 ≤ n) (hhi : n ≤ 55109) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 54637 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 55117 ≤ n) (hhi : n ≤ 55589) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 55117 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 55597 ≤ n) (hhi : n ≤ 56069) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 55597 60 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 56077 ≤ n) (hhi : n ≤ 56549) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 56077 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 56557 ≤ n) (hhi : n ≤ 57029) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_241 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 56557 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 57037 ≤ n) (hhi : n ≤ 57509) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_241 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 57037 60 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 57517 ≤ n) (hhi : n ≤ 57989) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 57517 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 57997 ≤ n) (hhi : n ≤ 58469) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 57997 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 58477 ≤ n) (hhi : n ≤ 58949) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 58477 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 58957 ≤ n) (hhi : n ≤ 59429) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 58957 60 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 59437 ≤ n) (hhi : n ≤ 59909) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 59437 60 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 59917 ≤ n) (hhi : n ≤ 60389) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 59917 60 = true) hlo (by omega) (by omega))
private lemma elim_23 {n : ℕ} (hlo : 60397 ≤ n) (hhi : n ≤ 60869) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 60397 60 = true) hlo (by omega) (by omega))
private lemma elim_24 {n : ℕ} (hlo : 60877 ≤ n) (hhi : n ≤ 61349) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 60877 60 = true) hlo (by omega) (by omega))
private lemma elim_25 {n : ℕ} (hlo : 61357 ≤ n) (hhi : n ≤ 61829) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 61357 60 = true) hlo (by omega) (by omega))
private lemma elim_26 {n : ℕ} (hlo : 61837 ≤ n) (hhi : n ≤ 62309) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 61837 60 = true) hlo (by omega) (by omega))
private lemma elim_27 {n : ℕ} (hlo : 62317 ≤ n) (hhi : n ≤ 62789) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 62317 60 = true) hlo (by omega) (by omega))
private lemma elim_28 {n : ℕ} (hlo : 62797 ≤ n) (hhi : n ≤ 63269) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 62797 60 = true) hlo (by omega) (by omega))
private lemma elim_29 {n : ℕ} (hlo : 63277 ≤ n) (hhi : n ≤ 63749) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 63277 60 = true) hlo (by omega) (by omega))
private lemma elim_30 {n : ℕ} (hlo : 63757 ≤ n) (hhi : n ≤ 64229) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 63757 60 = true) hlo (by omega) (by omega))
private lemma elim_31 {n : ℕ} (hlo : 64237 ≤ n) (hhi : n ≤ 64709) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 64237 60 = true) hlo (by omega) (by omega))
private lemma elim_32 {n : ℕ} (hlo : 64717 ≤ n) (hhi : n ≤ 65189) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_257 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 64717 60 = true) hlo (by omega) (by omega))
private lemma elim_33 {n : ℕ} (hlo : 65197 ≤ n) (hhi : n ≤ 65669) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_263 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 65197 60 = true) hlo (by omega) (by omega))
private lemma elim_34 {n : ℕ} (hlo : 65677 ≤ n) (hhi : n ≤ 66149) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_263 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 65677 60 = true) hlo (by omega) (by omega))
private lemma elim_35 {n : ℕ} (hlo : 66157 ≤ n) (hhi : n ≤ 66629) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_263 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 66157 60 = true) hlo (by omega) (by omega))
private lemma elim_36 {n : ℕ} (hlo : 66637 ≤ n) (hhi : n ≤ 67109) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_263 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 66637 60 = true) hlo (by omega) (by omega))
private lemma elim_37 {n : ℕ} (hlo : 67117 ≤ n) (hhi : n ≤ 67589) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_263 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 67117 60 = true) hlo (by omega) (by omega))
private lemma elim_38 {n : ℕ} (hlo : 67597 ≤ n) (hhi : n ≤ 68069) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_263 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 67597 60 = true) hlo (by omega) (by omega))
private lemma elim_39 {n : ℕ} (hlo : 68077 ≤ n) (hhi : n ≤ 68549) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_263 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 68077 60 = true) hlo (by omega) (by omega))
private lemma elim_40 {n : ℕ} (hlo : 68557 ≤ n) (hhi : n ≤ 69029) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_269 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 549779620969540313303085849591801189765797711941373 8 68557 60 = true) hlo (by omega) (by omega))
private lemma elim_41 {n : ℕ} (hlo : 69037 ≤ n) (hhi : n ≤ 69509) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_269 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 549779620969540313303085849591801189765797711941373 8 69037 60 = true) hlo (by omega) (by omega))
private lemma elim_42 {n : ℕ} (hlo : 69517 ≤ n) (hhi : n ≤ 69989) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_269 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 549779620969540313303085849591801189765797711941373 8 69517 60 = true) hlo (by omega) (by omega))
private lemma elim_43 {n : ℕ} (hlo : 69997 ≤ n) (hhi : n ≤ 70469) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_269 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 549779620969540313303085849591801189765797711941373 8 69997 60 = true) hlo (by omega) (by omega))
private lemma elim_44 {n : ℕ} (hlo : 70477 ≤ n) (hhi : n ≤ 70709) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_269 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 549779620969540313303085849591801189765797711941373 8 70477 30 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 49989 ≤ n) (hhi : n ≤ 70709) (hmod : n % 8 = 5)
    (hne_49989 : n ≠ 49989)
    (hne_50061 : n ≠ 50061)
    (hne_54629 : n ≠ 54629)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 50053
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 50541
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 51021
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 51501
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 51981
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 52461
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 52941
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 53421
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 53901
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 54381
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 54621
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 55109
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 55589
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 56069
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 56549
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 57029
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 57509
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 57989
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 58469
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 58949
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 59429
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 59909
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 60389
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 60869
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 61349
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 61829
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 62309
  · exact elim_26 (by omega) h26 hmod
  by_cases h27 : n ≤ 62789
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 63269
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 63749
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 64229
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 64709
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 65189
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 65669
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 66149
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 66629
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 67109
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 67589
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 68069
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 68549
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 69029
  · exact elim_40 (by omega) h40 hmod
  by_cases h41 : n ≤ 69509
  · exact elim_41 (by omega) h41 hmod
  by_cases h42 : n ≤ 69989
  · exact elim_42 (by omega) h42 hmod
  by_cases h43 : n ≤ 70469
  · exact elim_43 (by omega) h43 hmod
  by_cases h44 : n ≤ 70709
  · exact elim_44 (by omega) h44 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_49989 : n = 49989
  · subst h_49989; exact h1 hdvd2 hsmooth hex
  by_cases h_50061 : n = 50061
  · subst h_50061; exact h2 hdvd2 hsmooth hex
  by_cases h_54629 : n = 54629
  · subst h_54629; exact h3 hdvd2 hsmooth hex
  by_cases hge : 70717 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_49989 h_50061 h_54629 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
