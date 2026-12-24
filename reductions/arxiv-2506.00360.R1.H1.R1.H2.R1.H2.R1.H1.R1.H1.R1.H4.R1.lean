import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# `n ≡ 1 (mod 8)` elimination over `[36881, 57001]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4` (`n ≥ 36881`, `n % 8 = 1`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (and `d` is odd) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **2513** values
`n ∈ [36881, 57001]` with `n % 8 = 1` except the survivors `[36881, 50329, 55689]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 36881` (`d = 29 · 37 · 71 · 79 · 113`).
- `H2`: isolated concrete case `n = 50329` (`d = 37 · 43 · 67 · 109^2`).
- `H3`: isolated concrete case `n = 55689` (`d = 7 · 11 · 53^2 · 67 · 107`).
- `H4`: remaining cases `n ≥ 57009`, `n % 8 = 1`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 36881` (`d = 29 · 37 · 71 · 79 · 113`). -/
def H1 : Prop :=
    (36881 * (36881 - 1) / 2 + 1) ∣ Nat.factorial (36881 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (36881 * (36881 - 1) / 2 + 1) → (p - 1) ^ 2 < 36881) →
    ¬ ∃ Y : Set (SymmetricGroup 36881),
      (∀ g : SymmetricGroup 36881, ∃! ty : SymmetricGroup 36881 × SymmetricGroup 36881,
        ty.1 ∈ insert 1 (transpositions 36881) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 36881, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (36881 * (36881 - 1) / 2 + 1) *
          {y : SymmetricGroup 36881 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (36881 - 2))

/-- Isolated concrete case `n = 50329` (`d = 37 · 43 · 67 · 109^2`). -/
def H2 : Prop :=
    (50329 * (50329 - 1) / 2 + 1) ∣ Nat.factorial (50329 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (50329 * (50329 - 1) / 2 + 1) → (p - 1) ^ 2 < 50329) →
    ¬ ∃ Y : Set (SymmetricGroup 50329),
      (∀ g : SymmetricGroup 50329, ∃! ty : SymmetricGroup 50329 × SymmetricGroup 50329,
        ty.1 ∈ insert 1 (transpositions 50329) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 50329, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (50329 * (50329 - 1) / 2 + 1) *
          {y : SymmetricGroup 50329 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (50329 - 2))

/-- Isolated concrete case `n = 55689` (`d = 7 · 11 · 53^2 · 67 · 107`). -/
def H3 : Prop :=
    (55689 * (55689 - 1) / 2 + 1) ∣ Nat.factorial (55689 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (55689 * (55689 - 1) / 2 + 1) → (p - 1) ^ 2 < 55689) →
    ¬ ∃ Y : Set (SymmetricGroup 55689),
      (∀ g : SymmetricGroup 55689, ∃! ty : SymmetricGroup 55689 × SymmetricGroup 55689,
        ty.1 ∈ insert 1 (transpositions 55689) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 55689, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (55689 * (55689 - 1) / 2 + 1) *
          {y : SymmetricGroup 55689 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (55689 - 2))

/-- Remaining cases with `n ≡ 1 (mod 8)`, starting at `n ≥ 57009`. -/
def H4 : Prop := ∀ n : ℕ, 57009 ≤ n → n % 8 = 1 →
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

private lemma odd_d_of_mod_eq {n : ℕ} (hmod : n % 8 = 1) : (n * (n - 1) / 2 + 1) % 2 = 1 := by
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
private lemma checkQ_223 : checkQ 223 37538686044680360940750098926215939686641933 := by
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

private lemma elim_0 {n : ℕ} (hlo : 36889 ≤ n) (hhi : n ≤ 37361) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 36889 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 37369 ≤ n) (hhi : n ≤ 37841) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 37369 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 37849 ≤ n) (hhi : n ≤ 38321) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 37849 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 38329 ≤ n) (hhi : n ≤ 38801) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 38329 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 38809 ≤ n) (hhi : n ≤ 39281) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 38809 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 39289 ≤ n) (hhi : n ≤ 39761) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 39289 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 39769 ≤ n) (hhi : n ≤ 40241) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 39769 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 40249 ≤ n) (hhi : n ≤ 40721) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 40249 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 40729 ≤ n) (hhi : n ≤ 41201) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 40729 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 41209 ≤ n) (hhi : n ≤ 41681) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 41209 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 41689 ≤ n) (hhi : n ≤ 42161) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 41689 60 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 42169 ≤ n) (hhi : n ≤ 42641) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 42169 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 42649 ≤ n) (hhi : n ≤ 43121) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 42649 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 43129 ≤ n) (hhi : n ≤ 43601) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 43129 60 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 43609 ≤ n) (hhi : n ≤ 44081) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 43609 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 44089 ≤ n) (hhi : n ≤ 44561) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 44089 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 44569 ≤ n) (hhi : n ≤ 45041) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 44569 60 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 45049 ≤ n) (hhi : n ≤ 45521) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 45049 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 45529 ≤ n) (hhi : n ≤ 46001) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 45529 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 46009 ≤ n) (hhi : n ≤ 46481) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 46009 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 46489 ≤ n) (hhi : n ≤ 46961) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 46489 60 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 46969 ≤ n) (hhi : n ≤ 47441) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 46969 60 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 47449 ≤ n) (hhi : n ≤ 47921) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 47449 60 = true) hlo (by omega) (by omega))
private lemma elim_23 {n : ℕ} (hlo : 47929 ≤ n) (hhi : n ≤ 48401) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 47929 60 = true) hlo (by omega) (by omega))
private lemma elim_24 {n : ℕ} (hlo : 48409 ≤ n) (hhi : n ≤ 48881) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 48409 60 = true) hlo (by omega) (by omega))
private lemma elim_25 {n : ℕ} (hlo : 48889 ≤ n) (hhi : n ≤ 49361) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 48889 60 = true) hlo (by omega) (by omega))
private lemma elim_26 {n : ℕ} (hlo : 49369 ≤ n) (hhi : n ≤ 49841) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 49369 60 = true) hlo (by omega) (by omega))
private lemma elim_27 {n : ℕ} (hlo : 49849 ≤ n) (hhi : n ≤ 50321) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 49849 60 = true) hlo (by omega) (by omega))
private lemma elim_28 {n : ℕ} (hlo : 50337 ≤ n) (hhi : n ≤ 50809) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 50337 60 = true) hlo (by omega) (by omega))
private lemma elim_29 {n : ℕ} (hlo : 50817 ≤ n) (hhi : n ≤ 51289) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 50817 60 = true) hlo (by omega) (by omega))
private lemma elim_30 {n : ℕ} (hlo : 51297 ≤ n) (hhi : n ≤ 51769) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 51297 60 = true) hlo (by omega) (by omega))
private lemma elim_31 {n : ℕ} (hlo : 51777 ≤ n) (hhi : n ≤ 52249) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 51777 60 = true) hlo (by omega) (by omega))
private lemma elim_32 {n : ℕ} (hlo : 52257 ≤ n) (hhi : n ≤ 52729) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 52257 60 = true) hlo (by omega) (by omega))
private lemma elim_33 {n : ℕ} (hlo : 52737 ≤ n) (hhi : n ≤ 53209) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 52737 60 = true) hlo (by omega) (by omega))
private lemma elim_34 {n : ℕ} (hlo : 53217 ≤ n) (hhi : n ≤ 53689) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 53217 60 = true) hlo (by omega) (by omega))
private lemma elim_35 {n : ℕ} (hlo : 53697 ≤ n) (hhi : n ≤ 54169) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 53697 60 = true) hlo (by omega) (by omega))
private lemma elim_36 {n : ℕ} (hlo : 54177 ≤ n) (hhi : n ≤ 54649) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 54177 60 = true) hlo (by omega) (by omega))
private lemma elim_37 {n : ℕ} (hlo : 54657 ≤ n) (hhi : n ≤ 55129) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 54657 60 = true) hlo (by omega) (by omega))
private lemma elim_38 {n : ℕ} (hlo : 55137 ≤ n) (hhi : n ≤ 55609) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 55137 60 = true) hlo (by omega) (by omega))
private lemma elim_39 {n : ℕ} (hlo : 55617 ≤ n) (hhi : n ≤ 55681) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 55617 9 = true) hlo (by omega) (by omega))
private lemma elim_40 {n : ℕ} (hlo : 55697 ≤ n) (hhi : n ≤ 56169) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_239 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 8746513848410524099194773049808313946987570389 8 55697 60 = true) hlo (by omega) (by omega))
private lemma elim_41 {n : ℕ} (hlo : 56177 ≤ n) (hhi : n ≤ 56649) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_241 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 56177 60 = true) hlo (by omega) (by omega))
private lemma elim_42 {n : ℕ} (hlo : 56657 ≤ n) (hhi : n ≤ 57001) (hmod : n % 8 = 1) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_241 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 2090416809770115259707550758904187033330029322971 8 56657 44 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 36881 ≤ n) (hhi : n ≤ 57001) (hmod : n % 8 = 1)
    (hne_36881 : n ≠ 36881)
    (hne_50329 : n ≠ 50329)
    (hne_55689 : n ≠ 55689)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 37361
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 37841
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 38321
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 38801
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 39281
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 39761
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 40241
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 40721
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 41201
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 41681
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 42161
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 42641
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 43121
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 43601
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 44081
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 44561
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 45041
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 45521
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 46001
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 46481
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 46961
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 47441
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 47921
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 48401
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 48881
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 49361
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 49841
  · exact elim_26 (by omega) h26 hmod
  by_cases h27 : n ≤ 50321
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 50809
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 51289
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 51769
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 52249
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 52729
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 53209
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 53689
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 54169
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 54649
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 55129
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 55609
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 55681
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 56169
  · exact elim_40 (by omega) h40 hmod
  by_cases h41 : n ≤ 56649
  · exact elim_41 (by omega) h41 hmod
  by_cases h42 : n ≤ 57001
  · exact elim_42 (by omega) h42 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_36881 : n = 36881
  · subst h_36881; exact h1 hdvd2 hsmooth hex
  by_cases h_50329 : n = 50329
  · subst h_50329; exact h2 hdvd2 hsmooth hex
  by_cases h_55689 : n = 55689
  · subst h_55689; exact h3 hdvd2 hsmooth hex
  by_cases hge : 57009 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_36881 h_50329 h_55689 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
