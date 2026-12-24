import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# `n ≡ 0 (mod 4)` elimination over `[22964, 37588]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4` (`n ≥ 22964`, `n % 4 = 0`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (and `d` is odd) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **3654** values
`n ∈ [22964, 37588]` with `n % 4 = 0` except the survivors `[22964, 25296, 33604]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 22964` (`d = 7 · 11 · 23 · 53^3`).
- `H2`: isolated concrete case `n = 25296` (`d = 11 · 29 · 53 · 127 · 149`).
- `H3`: isolated concrete case `n = 33604` (`d = 7 · 29 · 113 · 151 · 163`).
- `H4`: remaining cases `n ≥ 37592`, `n % 4 = 0`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 22964` (`d = 7 · 11 · 23 · 53^3`). -/
def H1 : Prop :=
    (22964 * (22964 - 1) / 2 + 1) ∣ Nat.factorial (22964 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (22964 * (22964 - 1) / 2 + 1) → (p - 1) ^ 2 < 22964) →
    ¬ ∃ Y : Set (SymmetricGroup 22964),
      (∀ g : SymmetricGroup 22964, ∃! ty : SymmetricGroup 22964 × SymmetricGroup 22964,
        ty.1 ∈ insert 1 (transpositions 22964) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 22964, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (22964 * (22964 - 1) / 2 + 1) *
          {y : SymmetricGroup 22964 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (22964 - 2))

/-- Isolated concrete case `n = 25296` (`d = 11 · 29 · 53 · 127 · 149`). -/
def H2 : Prop :=
    (25296 * (25296 - 1) / 2 + 1) ∣ Nat.factorial (25296 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (25296 * (25296 - 1) / 2 + 1) → (p - 1) ^ 2 < 25296) →
    ¬ ∃ Y : Set (SymmetricGroup 25296),
      (∀ g : SymmetricGroup 25296, ∃! ty : SymmetricGroup 25296 × SymmetricGroup 25296,
        ty.1 ∈ insert 1 (transpositions 25296) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 25296, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (25296 * (25296 - 1) / 2 + 1) *
          {y : SymmetricGroup 25296 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (25296 - 2))

/-- Isolated concrete case `n = 33604` (`d = 7 · 29 · 113 · 151 · 163`). -/
def H3 : Prop :=
    (33604 * (33604 - 1) / 2 + 1) ∣ Nat.factorial (33604 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (33604 * (33604 - 1) / 2 + 1) → (p - 1) ^ 2 < 33604) →
    ¬ ∃ Y : Set (SymmetricGroup 33604),
      (∀ g : SymmetricGroup 33604, ∃! ty : SymmetricGroup 33604 × SymmetricGroup 33604,
        ty.1 ∈ insert 1 (transpositions 33604) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 33604, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (33604 * (33604 - 1) / 2 + 1) *
          {y : SymmetricGroup 33604 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (33604 - 2))

/-- Remaining cases with `n ≡ 0 (mod 4)`, starting at `n ≥ 37592`. -/
def H4 : Prop := ∀ n : ℕ, 37592 ≤ n → n % 4 = 0 →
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

private lemma odd_d_of_mod_eq {n : ℕ} (hmod : n % 4 = 0) : (n * (n - 1) / 2 + 1) % 2 = 1 := by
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
    (hn : 1 ≤ n) (hmod : n % 4 = 0)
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

private lemma elim_0 {n : ℕ} (hlo : 22968 ≤ n) (hhi : n ≤ 23204) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 22968 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 23208 ≤ n) (hhi : n ≤ 23444) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 23208 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 23448 ≤ n) (hhi : n ≤ 23684) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 23448 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 23688 ≤ n) (hhi : n ≤ 23924) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 23688 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 23928 ≤ n) (hhi : n ≤ 24164) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 23928 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 24168 ≤ n) (hhi : n ≤ 24404) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 24168 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 24408 ≤ n) (hhi : n ≤ 24644) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 24408 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 24648 ≤ n) (hhi : n ≤ 24884) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 24648 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 24888 ≤ n) (hhi : n ≤ 25124) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 24888 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 25128 ≤ n) (hhi : n ≤ 25292) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 25128 42 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 25300 ≤ n) (hhi : n ≤ 25536) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 25300 60 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 25540 ≤ n) (hhi : n ≤ 25776) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 25540 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 25780 ≤ n) (hhi : n ≤ 26016) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 4 25780 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 26020 ≤ n) (hhi : n ≤ 26256) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 26020 60 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 26260 ≤ n) (hhi : n ≤ 26496) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 26260 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 26500 ≤ n) (hhi : n ≤ 26736) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 26500 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 26740 ≤ n) (hhi : n ≤ 26976) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 26740 60 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 26980 ≤ n) (hhi : n ≤ 27216) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 26980 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 27220 ≤ n) (hhi : n ≤ 27456) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 27220 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 27460 ≤ n) (hhi : n ≤ 27696) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 27460 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 27700 ≤ n) (hhi : n ≤ 27936) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 27700 60 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 27940 ≤ n) (hhi : n ≤ 28176) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 27940 60 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 28180 ≤ n) (hhi : n ≤ 28416) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 28180 60 = true) hlo (by omega) (by omega))
private lemma elim_23 {n : ℕ} (hlo : 28420 ≤ n) (hhi : n ≤ 28656) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 28420 60 = true) hlo (by omega) (by omega))
private lemma elim_24 {n : ℕ} (hlo : 28660 ≤ n) (hhi : n ≤ 28896) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 28660 60 = true) hlo (by omega) (by omega))
private lemma elim_25 {n : ℕ} (hlo : 28900 ≤ n) (hhi : n ≤ 29136) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 28900 60 = true) hlo (by omega) (by omega))
private lemma elim_26 {n : ℕ} (hlo : 29140 ≤ n) (hhi : n ≤ 29376) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 29140 60 = true) hlo (by omega) (by omega))
private lemma elim_27 {n : ℕ} (hlo : 29380 ≤ n) (hhi : n ≤ 29616) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 29380 60 = true) hlo (by omega) (by omega))
private lemma elim_28 {n : ℕ} (hlo : 29620 ≤ n) (hhi : n ≤ 29856) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 29620 60 = true) hlo (by omega) (by omega))
private lemma elim_29 {n : ℕ} (hlo : 29860 ≤ n) (hhi : n ≤ 30096) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 29860 60 = true) hlo (by omega) (by omega))
private lemma elim_30 {n : ℕ} (hlo : 30100 ≤ n) (hhi : n ≤ 30336) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 30100 60 = true) hlo (by omega) (by omega))
private lemma elim_31 {n : ℕ} (hlo : 30340 ≤ n) (hhi : n ≤ 30576) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 30340 60 = true) hlo (by omega) (by omega))
private lemma elim_32 {n : ℕ} (hlo : 30580 ≤ n) (hhi : n ≤ 30816) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 30580 60 = true) hlo (by omega) (by omega))
private lemma elim_33 {n : ℕ} (hlo : 30820 ≤ n) (hhi : n ≤ 31056) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 30820 60 = true) hlo (by omega) (by omega))
private lemma elim_34 {n : ℕ} (hlo : 31060 ≤ n) (hhi : n ≤ 31296) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 31060 60 = true) hlo (by omega) (by omega))
private lemma elim_35 {n : ℕ} (hlo : 31300 ≤ n) (hhi : n ≤ 31536) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 4 31300 60 = true) hlo (by omega) (by omega))
private lemma elim_36 {n : ℕ} (hlo : 31540 ≤ n) (hhi : n ≤ 31776) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 31540 60 = true) hlo (by omega) (by omega))
private lemma elim_37 {n : ℕ} (hlo : 31780 ≤ n) (hhi : n ≤ 32016) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 31780 60 = true) hlo (by omega) (by omega))
private lemma elim_38 {n : ℕ} (hlo : 32020 ≤ n) (hhi : n ≤ 32256) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 32020 60 = true) hlo (by omega) (by omega))
private lemma elim_39 {n : ℕ} (hlo : 32260 ≤ n) (hhi : n ≤ 32496) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 32260 60 = true) hlo (by omega) (by omega))
private lemma elim_40 {n : ℕ} (hlo : 32500 ≤ n) (hhi : n ≤ 32736) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 32500 60 = true) hlo (by omega) (by omega))
private lemma elim_41 {n : ℕ} (hlo : 32740 ≤ n) (hhi : n ≤ 32976) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 32740 60 = true) hlo (by omega) (by omega))
private lemma elim_42 {n : ℕ} (hlo : 32980 ≤ n) (hhi : n ≤ 33216) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 32980 60 = true) hlo (by omega) (by omega))
private lemma elim_43 {n : ℕ} (hlo : 33220 ≤ n) (hhi : n ≤ 33456) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 33220 60 = true) hlo (by omega) (by omega))
private lemma elim_44 {n : ℕ} (hlo : 33460 ≤ n) (hhi : n ≤ 33600) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 33460 36 = true) hlo (by omega) (by omega))
private lemma elim_45 {n : ℕ} (hlo : 33608 ≤ n) (hhi : n ≤ 33844) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 33608 60 = true) hlo (by omega) (by omega))
private lemma elim_46 {n : ℕ} (hlo : 33848 ≤ n) (hhi : n ≤ 34084) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 33848 60 = true) hlo (by omega) (by omega))
private lemma elim_47 {n : ℕ} (hlo : 34088 ≤ n) (hhi : n ≤ 34324) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 34088 60 = true) hlo (by omega) (by omega))
private lemma elim_48 {n : ℕ} (hlo : 34328 ≤ n) (hhi : n ≤ 34564) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 34328 60 = true) hlo (by omega) (by omega))
private lemma elim_49 {n : ℕ} (hlo : 34568 ≤ n) (hhi : n ≤ 34804) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 34568 60 = true) hlo (by omega) (by omega))
private lemma elim_50 {n : ℕ} (hlo : 34808 ≤ n) (hhi : n ≤ 35044) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 34808 60 = true) hlo (by omega) (by omega))
private lemma elim_51 {n : ℕ} (hlo : 35048 ≤ n) (hhi : n ≤ 35284) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 35048 60 = true) hlo (by omega) (by omega))
private lemma elim_52 {n : ℕ} (hlo : 35288 ≤ n) (hhi : n ≤ 35524) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 35288 60 = true) hlo (by omega) (by omega))
private lemma elim_53 {n : ℕ} (hlo : 35528 ≤ n) (hhi : n ≤ 35764) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 35528 60 = true) hlo (by omega) (by omega))
private lemma elim_54 {n : ℕ} (hlo : 35768 ≤ n) (hhi : n ≤ 36004) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 4 35768 60 = true) hlo (by omega) (by omega))
private lemma elim_55 {n : ℕ} (hlo : 36008 ≤ n) (hhi : n ≤ 36244) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_193 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4679215819329622272943213712429055443 4 36008 60 = true) hlo (by omega) (by omega))
private lemma elim_56 {n : ℕ} (hlo : 36248 ≤ n) (hhi : n ≤ 36484) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_193 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4679215819329622272943213712429055443 4 36248 60 = true) hlo (by omega) (by omega))
private lemma elim_57 {n : ℕ} (hlo : 36488 ≤ n) (hhi : n ≤ 36724) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_193 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4679215819329622272943213712429055443 4 36488 60 = true) hlo (by omega) (by omega))
private lemma elim_58 {n : ℕ} (hlo : 36728 ≤ n) (hhi : n ≤ 36964) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 4 36728 60 = true) hlo (by omega) (by omega))
private lemma elim_59 {n : ℕ} (hlo : 36968 ≤ n) (hhi : n ≤ 37204) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 4 36968 60 = true) hlo (by omega) (by omega))
private lemma elim_60 {n : ℕ} (hlo : 37208 ≤ n) (hhi : n ≤ 37444) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 4 37208 60 = true) hlo (by omega) (by omega))
private lemma elim_61 {n : ℕ} (hlo : 37448 ≤ n) (hhi : n ≤ 37588) (hmod : n % 4 = 0) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 4 37448 36 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 22964 ≤ n) (hhi : n ≤ 37588) (hmod : n % 4 = 0)
    (hne_22964 : n ≠ 22964)
    (hne_25296 : n ≠ 25296)
    (hne_33604 : n ≠ 33604)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 23204
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 23444
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 23684
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 23924
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 24164
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 24404
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 24644
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 24884
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 25124
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 25292
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 25536
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 25776
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 26016
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 26256
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 26496
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 26736
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 26976
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 27216
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 27456
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 27696
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 27936
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 28176
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 28416
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 28656
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 28896
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 29136
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 29376
  · exact elim_26 (by omega) h26 hmod
  by_cases h27 : n ≤ 29616
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 29856
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 30096
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 30336
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 30576
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 30816
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 31056
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 31296
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 31536
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 31776
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 32016
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 32256
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 32496
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 32736
  · exact elim_40 (by omega) h40 hmod
  by_cases h41 : n ≤ 32976
  · exact elim_41 (by omega) h41 hmod
  by_cases h42 : n ≤ 33216
  · exact elim_42 (by omega) h42 hmod
  by_cases h43 : n ≤ 33456
  · exact elim_43 (by omega) h43 hmod
  by_cases h44 : n ≤ 33600
  · exact elim_44 (by omega) h44 hmod
  by_cases h45 : n ≤ 33844
  · exact elim_45 (by omega) h45 hmod
  by_cases h46 : n ≤ 34084
  · exact elim_46 (by omega) h46 hmod
  by_cases h47 : n ≤ 34324
  · exact elim_47 (by omega) h47 hmod
  by_cases h48 : n ≤ 34564
  · exact elim_48 (by omega) h48 hmod
  by_cases h49 : n ≤ 34804
  · exact elim_49 (by omega) h49 hmod
  by_cases h50 : n ≤ 35044
  · exact elim_50 (by omega) h50 hmod
  by_cases h51 : n ≤ 35284
  · exact elim_51 (by omega) h51 hmod
  by_cases h52 : n ≤ 35524
  · exact elim_52 (by omega) h52 hmod
  by_cases h53 : n ≤ 35764
  · exact elim_53 (by omega) h53 hmod
  by_cases h54 : n ≤ 36004
  · exact elim_54 (by omega) h54 hmod
  by_cases h55 : n ≤ 36244
  · exact elim_55 (by omega) h55 hmod
  by_cases h56 : n ≤ 36484
  · exact elim_56 (by omega) h56 hmod
  by_cases h57 : n ≤ 36724
  · exact elim_57 (by omega) h57 hmod
  by_cases h58 : n ≤ 36964
  · exact elim_58 (by omega) h58 hmod
  by_cases h59 : n ≤ 37204
  · exact elim_59 (by omega) h59 hmod
  by_cases h60 : n ≤ 37444
  · exact elim_60 (by omega) h60 hmod
  by_cases h61 : n ≤ 37588
  · exact elim_61 (by omega) h61 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_22964 : n = 22964
  · subst h_22964; exact h1 hdvd2 hsmooth hex
  by_cases h_25296 : n = 25296
  · subst h_25296; exact h2 hdvd2 hsmooth hex
  by_cases h_33604 : n = 33604
  · subst h_33604; exact h3 hdvd2 hsmooth hex
  by_cases hge : 37592 ≤ n
  · exact h4 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_22964 h_25296 h_33604 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
