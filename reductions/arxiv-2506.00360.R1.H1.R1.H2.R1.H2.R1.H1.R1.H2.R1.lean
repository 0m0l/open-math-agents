import OMAReductions.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# `n ≡ 5 (mod 8)` elimination over `[19541, 49981]`

Starting from `OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2` (`n ≥ 19541`, `n % 8 = 5`,
`d ∣ (n - 2)!`, and `∀ p, p.Prime → p ∣ d → (p - 1)^2 < n` for `d = n(n - 1)/2 + 1`):

Using the quadratic-residue filter `8d = (2n - 1)^2 + 7`, only odd primes `p` with
`r^2 + 7 ≡ 0 (mod p)` solvable (and `d` is odd) need appear in the primorial `Q`.
Stripping `gcd` against the filtered primorials eliminates all **3804** values
`n ∈ [19541, 49981]` with `n % 8 = 5` except the survivors `[19541, 42333]`
(zero `native_decide`, zero `set_option`, zero `sorry`).

Splits into clean hypotheses:
- `H1`: isolated concrete case `n = 19541` (`d = 7 · 11 · 23^2 · 43 · 109`).
- `H2`: isolated concrete case `n = 42333` (`d = 7 · 11 · 29 · 53 · 67 · 113`).
- `H3`: remaining cases `n ≥ 49989`, `n % 8 = 5`.
-/

namespace OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_arxiv_2506_00360

/-- Isolated concrete case `n = 19541` (`d = 7 · 11 · 23^2 · 43 · 109`). -/
def H1 : Prop :=
    (19541 * (19541 - 1) / 2 + 1) ∣ Nat.factorial (19541 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (19541 * (19541 - 1) / 2 + 1) → (p - 1) ^ 2 < 19541) →
    ¬ ∃ Y : Set (SymmetricGroup 19541),
      (∀ g : SymmetricGroup 19541, ∃! ty : SymmetricGroup 19541 × SymmetricGroup 19541,
        ty.1 ∈ insert 1 (transpositions 19541) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 19541, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (19541 * (19541 - 1) / 2 + 1) *
          {y : SymmetricGroup 19541 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (19541 - 2))

/-- Isolated concrete case `n = 42333` (`d = 7 · 11 · 29 · 53 · 67 · 113`). -/
def H2 : Prop :=
    (42333 * (42333 - 1) / 2 + 1) ∣ Nat.factorial (42333 - 2) →
    (∀ p : ℕ, p.Prime → p ∣ (42333 * (42333 - 1) / 2 + 1) → (p - 1) ^ 2 < 42333) →
    ¬ ∃ Y : Set (SymmetricGroup 42333),
      (∀ g : SymmetricGroup 42333, ∃! ty : SymmetricGroup 42333 × SymmetricGroup 42333,
        ty.1 ∈ insert 1 (transpositions 42333) ∧ ty.2 ∈ Y ∧ ty.1 * ty.2 = g) ∧
      (∀ i₁ i₂ j₁ j₂ : Fin 42333, i₁ ≠ i₂ → j₁ ≠ j₂ →
        (42333 * (42333 - 1) / 2 + 1) *
          {y : SymmetricGroup 42333 | y ∈ Y ∧ y i₁ = j₁ ∧ y i₂ = j₂}.ncard =
            Nat.factorial (42333 - 2))

/-- Remaining cases with `n ≡ 5 (mod 8)`, starting at `n ≥ 49989`. -/
def H3 : Prop := ∀ n : ℕ, 49989 ≤ n → n % 8 = 5 →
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
  2 ≤ p && noDivUp p 2 20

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
  have h4 : n % 4 = 1 := by omega
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have heq : (4 * k + 1) * (4 * k + 1 - 1) / 2 = 2 * (k * (4 * k + 1)) := by
    have hsub : 4 * k + 1 - 1 = 4 * k := by omega
    rw [hsub]
    have hm : (4 * k + 1) * (4 * k) = 2 * (2 * (k * (4 * k + 1))) := by ring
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

private lemma elim_0 {n : ℕ} (hlo : 19549 ≤ n) (hhi : n ≤ 20021) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 19549 60 = true) hlo (by omega) (by omega))
private lemma elim_1 {n : ℕ} (hlo : 20029 ≤ n) (hhi : n ≤ 20501) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 20029 60 = true) hlo (by omega) (by omega))
private lemma elim_2 {n : ℕ} (hlo : 20509 ≤ n) (hhi : n ≤ 20981) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 20509 60 = true) hlo (by omega) (by omega))
private lemma elim_3 {n : ℕ} (hlo : 20989 ≤ n) (hhi : n ≤ 21461) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_149 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37319503588051800610707751 8 20989 60 = true) hlo (by omega) (by omega))
private lemma elim_4 {n : ℕ} (hlo : 21469 ≤ n) (hhi : n ≤ 21941) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 5560606034619718290995454899 8 21469 60 = true) hlo (by omega) (by omega))
private lemma elim_5 {n : ℕ} (hlo : 21949 ≤ n) (hhi : n ≤ 22421) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_151 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 5560606034619718290995454899 8 21949 60 = true) hlo (by omega) (by omega))
private lemma elim_6 {n : ℕ} (hlo : 22429 ≤ n) (hhi : n ≤ 22901) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 22429 60 = true) hlo (by omega) (by omega))
private lemma elim_7 {n : ℕ} (hlo : 22909 ≤ n) (hhi : n ≤ 23381) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 22909 60 = true) hlo (by omega) (by omega))
private lemma elim_8 {n : ℕ} (hlo : 23389 ≤ n) (hhi : n ≤ 23861) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 23389 60 = true) hlo (by omega) (by omega))
private lemma elim_9 {n : ℕ} (hlo : 23869 ≤ n) (hhi : n ≤ 24341) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 23869 60 = true) hlo (by omega) (by omega))
private lemma elim_10 {n : ℕ} (hlo : 24349 ≤ n) (hhi : n ≤ 24821) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 24349 60 = true) hlo (by omega) (by omega))
private lemma elim_11 {n : ℕ} (hlo : 24829 ≤ n) (hhi : n ≤ 25301) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 24829 60 = true) hlo (by omega) (by omega))
private lemma elim_12 {n : ℕ} (hlo : 25309 ≤ n) (hhi : n ≤ 25781) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_163 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 839651511227577461940313689749 8 25309 60 = true) hlo (by omega) (by omega))
private lemma elim_13 {n : ℕ} (hlo : 25789 ≤ n) (hhi : n ≤ 26261) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 25789 60 = true) hlo (by omega) (by omega))
private lemma elim_14 {n : ℕ} (hlo : 26269 ≤ n) (hhi : n ≤ 26741) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 26269 60 = true) hlo (by omega) (by omega))
private lemma elim_15 {n : ℕ} (hlo : 26749 ≤ n) (hhi : n ≤ 27221) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 26749 60 = true) hlo (by omega) (by omega))
private lemma elim_16 {n : ℕ} (hlo : 27229 ≤ n) (hhi : n ≤ 27701) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 27229 60 = true) hlo (by omega) (by omega))
private lemma elim_17 {n : ℕ} (hlo : 27709 ≤ n) (hhi : n ≤ 28181) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 27709 60 = true) hlo (by omega) (by omega))
private lemma elim_18 {n : ℕ} (hlo : 28189 ≤ n) (hhi : n ≤ 28661) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 28189 60 = true) hlo (by omega) (by omega))
private lemma elim_19 {n : ℕ} (hlo : 28669 ≤ n) (hhi : n ≤ 29141) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 28669 60 = true) hlo (by omega) (by omega))
private lemma elim_20 {n : ℕ} (hlo : 29149 ≤ n) (hhi : n ≤ 29621) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 29149 60 = true) hlo (by omega) (by omega))
private lemma elim_21 {n : ℕ} (hlo : 29629 ≤ n) (hhi : n ≤ 30101) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 29629 60 = true) hlo (by omega) (by omega))
private lemma elim_22 {n : ℕ} (hlo : 30109 ≤ n) (hhi : n ≤ 30581) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 30109 60 = true) hlo (by omega) (by omega))
private lemma elim_23 {n : ℕ} (hlo : 30589 ≤ n) (hhi : n ≤ 31061) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 30589 60 = true) hlo (by omega) (by omega))
private lemma elim_24 {n : ℕ} (hlo : 31069 ≤ n) (hhi : n ≤ 31541) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_179 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 136863196330095126296271131429087 8 31069 60 = true) hlo (by omega) (by omega))
private lemma elim_25 {n : ℕ} (hlo : 31549 ≤ n) (hhi : n ≤ 32021) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 31549 60 = true) hlo (by omega) (by omega))
private lemma elim_26 {n : ℕ} (hlo : 32029 ≤ n) (hhi : n ≤ 32501) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 32029 60 = true) hlo (by omega) (by omega))
private lemma elim_27 {n : ℕ} (hlo : 32509 ≤ n) (hhi : n ≤ 32981) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 32509 60 = true) hlo (by omega) (by omega))
private lemma elim_28 {n : ℕ} (hlo : 32989 ≤ n) (hhi : n ≤ 33461) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 32989 60 = true) hlo (by omega) (by omega))
private lemma elim_29 {n : ℕ} (hlo : 33469 ≤ n) (hhi : n ≤ 33941) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 33469 60 = true) hlo (by omega) (by omega))
private lemma elim_30 {n : ℕ} (hlo : 33949 ≤ n) (hhi : n ≤ 34421) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 33949 60 = true) hlo (by omega) (by omega))
private lemma elim_31 {n : ℕ} (hlo : 34429 ≤ n) (hhi : n ≤ 34901) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 34429 60 = true) hlo (by omega) (by omega))
private lemma elim_32 {n : ℕ} (hlo : 34909 ≤ n) (hhi : n ≤ 35381) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 34909 60 = true) hlo (by omega) (by omega))
private lemma elim_33 {n : ℕ} (hlo : 35389 ≤ n) (hhi : n ≤ 35861) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_191 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 24498512143087027607032532525806573 8 35389 60 = true) hlo (by omega) (by omega))
private lemma elim_34 {n : ℕ} (hlo : 35869 ≤ n) (hhi : n ≤ 36341) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_193 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4679215819329622272943213712429055443 8 35869 60 = true) hlo (by omega) (by omega))
private lemma elim_35 {n : ℕ} (hlo : 36349 ≤ n) (hhi : n ≤ 36821) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_193 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 4679215819329622272943213712429055443 8 36349 60 = true) hlo (by omega) (by omega))
private lemma elim_36 {n : ℕ} (hlo : 36829 ≤ n) (hhi : n ≤ 37301) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 36829 60 = true) hlo (by omega) (by omega))
private lemma elim_37 {n : ℕ} (hlo : 37309 ≤ n) (hhi : n ≤ 37781) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 37309 60 = true) hlo (by omega) (by omega))
private lemma elim_38 {n : ℕ} (hlo : 37789 ≤ n) (hhi : n ≤ 38261) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 37789 60 = true) hlo (by omega) (by omega))
private lemma elim_39 {n : ℕ} (hlo : 38269 ≤ n) (hhi : n ≤ 38741) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 38269 60 = true) hlo (by omega) (by omega))
private lemma elim_40 {n : ℕ} (hlo : 38749 ≤ n) (hhi : n ≤ 39221) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 38749 60 = true) hlo (by omega) (by omega))
private lemma elim_41 {n : ℕ} (hlo : 39229 ≤ n) (hhi : n ≤ 39701) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 39229 60 = true) hlo (by omega) (by omega))
private lemma elim_42 {n : ℕ} (hlo : 39709 ≤ n) (hhi : n ≤ 40181) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 39709 60 = true) hlo (by omega) (by omega))
private lemma elim_43 {n : ℕ} (hlo : 40189 ≤ n) (hhi : n ≤ 40661) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 40189 60 = true) hlo (by omega) (by omega))
private lemma elim_44 {n : ℕ} (hlo : 40669 ≤ n) (hhi : n ≤ 41141) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 40669 60 = true) hlo (by omega) (by omega))
private lemma elim_45 {n : ℕ} (hlo : 41149 ≤ n) (hhi : n ≤ 41621) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 41149 60 = true) hlo (by omega) (by omega))
private lemma elim_46 {n : ℕ} (hlo : 41629 ≤ n) (hhi : n ≤ 42101) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 41629 60 = true) hlo (by omega) (by omega))
private lemma elim_47 {n : ℕ} (hlo : 42109 ≤ n) (hhi : n ≤ 42325) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 42109 28 = true) hlo (by omega) (by omega))
private lemma elim_48 {n : ℕ} (hlo : 42341 ≤ n) (hhi : n ≤ 42813) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 42341 60 = true) hlo (by omega) (by omega))
private lemma elim_49 {n : ℕ} (hlo : 42821 ≤ n) (hhi : n ≤ 43293) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 42821 60 = true) hlo (by omega) (by omega))
private lemma elim_50 {n : ℕ} (hlo : 43301 ≤ n) (hhi : n ≤ 43773) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_211 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 177908464666731568439573928560265116998303 8 43301 60 = true) hlo (by omega) (by omega))
private lemma elim_51 {n : ℕ} (hlo : 43781 ≤ n) (hhi : n ≤ 44253) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 43781 60 = true) hlo (by omega) (by omega))
private lemma elim_52 {n : ℕ} (hlo : 44261 ≤ n) (hhi : n ≤ 44733) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 44261 60 = true) hlo (by omega) (by omega))
private lemma elim_53 {n : ℕ} (hlo : 44741 ≤ n) (hhi : n ≤ 45213) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 44741 60 = true) hlo (by omega) (by omega))
private lemma elim_54 {n : ℕ} (hlo : 45221 ≤ n) (hhi : n ≤ 45693) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 45221 60 = true) hlo (by omega) (by omega))
private lemma elim_55 {n : ℕ} (hlo : 45701 ≤ n) (hhi : n ≤ 46173) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 45701 60 = true) hlo (by omega) (by omega))
private lemma elim_56 {n : ℕ} (hlo : 46181 ≤ n) (hhi : n ≤ 46653) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 46181 60 = true) hlo (by omega) (by omega))
private lemma elim_57 {n : ℕ} (hlo : 46661 ≤ n) (hhi : n ≤ 47133) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 46661 60 = true) hlo (by omega) (by omega))
private lemma elim_58 {n : ℕ} (hlo : 47141 ≤ n) (hhi : n ≤ 47613) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 47141 60 = true) hlo (by omega) (by omega))
private lemma elim_59 {n : ℕ} (hlo : 47621 ≤ n) (hhi : n ≤ 48093) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 47621 60 = true) hlo (by omega) (by omega))
private lemma elim_60 {n : ℕ} (hlo : 48101 ≤ n) (hhi : n ≤ 48573) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 48101 60 = true) hlo (by omega) (by omega))
private lemma elim_61 {n : ℕ} (hlo : 48581 ≤ n) (hhi : n ≤ 49053) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_223 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 48581 60 = true) hlo (by omega) (by omega))
private lemma elim_62 {n : ℕ} (hlo : 49061 ≤ n) (hhi : n ≤ 49533) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 49061 60 = true) hlo (by omega) (by omega))
private lemma elim_63 {n : ℕ} (hlo : 49541 ≤ n) (hhi : n ≤ 49981) (hmod : n % 8 = 5) :
    ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) :=
  not_smooth_of_checkOne (by omega) hmod checkQ_233 (by nlinarith)
    (checkOne_of_checkStep (by decide : checkStep 37538686044680360940750098926215939686641933 8 49541 56 = true) hlo (by omega) (by omega))

private lemma not_smooth_elim {n : ℕ} (hlo : 19541 ≤ n) (hhi : n ≤ 49981) (hmod : n % 8 = 5)
    (hne_19541 : n ≠ 19541)
    (hne_42333 : n ≠ 42333)
    : ¬ (∀ p : ℕ, p.Prime → p ∣ n * (n - 1) / 2 + 1 → (p - 1) ^ 2 < n) := by
  by_cases h0 : n ≤ 20021
  · exact elim_0 (by omega) h0 hmod
  by_cases h1 : n ≤ 20501
  · exact elim_1 (by omega) h1 hmod
  by_cases h2 : n ≤ 20981
  · exact elim_2 (by omega) h2 hmod
  by_cases h3 : n ≤ 21461
  · exact elim_3 (by omega) h3 hmod
  by_cases h4 : n ≤ 21941
  · exact elim_4 (by omega) h4 hmod
  by_cases h5 : n ≤ 22421
  · exact elim_5 (by omega) h5 hmod
  by_cases h6 : n ≤ 22901
  · exact elim_6 (by omega) h6 hmod
  by_cases h7 : n ≤ 23381
  · exact elim_7 (by omega) h7 hmod
  by_cases h8 : n ≤ 23861
  · exact elim_8 (by omega) h8 hmod
  by_cases h9 : n ≤ 24341
  · exact elim_9 (by omega) h9 hmod
  by_cases h10 : n ≤ 24821
  · exact elim_10 (by omega) h10 hmod
  by_cases h11 : n ≤ 25301
  · exact elim_11 (by omega) h11 hmod
  by_cases h12 : n ≤ 25781
  · exact elim_12 (by omega) h12 hmod
  by_cases h13 : n ≤ 26261
  · exact elim_13 (by omega) h13 hmod
  by_cases h14 : n ≤ 26741
  · exact elim_14 (by omega) h14 hmod
  by_cases h15 : n ≤ 27221
  · exact elim_15 (by omega) h15 hmod
  by_cases h16 : n ≤ 27701
  · exact elim_16 (by omega) h16 hmod
  by_cases h17 : n ≤ 28181
  · exact elim_17 (by omega) h17 hmod
  by_cases h18 : n ≤ 28661
  · exact elim_18 (by omega) h18 hmod
  by_cases h19 : n ≤ 29141
  · exact elim_19 (by omega) h19 hmod
  by_cases h20 : n ≤ 29621
  · exact elim_20 (by omega) h20 hmod
  by_cases h21 : n ≤ 30101
  · exact elim_21 (by omega) h21 hmod
  by_cases h22 : n ≤ 30581
  · exact elim_22 (by omega) h22 hmod
  by_cases h23 : n ≤ 31061
  · exact elim_23 (by omega) h23 hmod
  by_cases h24 : n ≤ 31541
  · exact elim_24 (by omega) h24 hmod
  by_cases h25 : n ≤ 32021
  · exact elim_25 (by omega) h25 hmod
  by_cases h26 : n ≤ 32501
  · exact elim_26 (by omega) h26 hmod
  by_cases h27 : n ≤ 32981
  · exact elim_27 (by omega) h27 hmod
  by_cases h28 : n ≤ 33461
  · exact elim_28 (by omega) h28 hmod
  by_cases h29 : n ≤ 33941
  · exact elim_29 (by omega) h29 hmod
  by_cases h30 : n ≤ 34421
  · exact elim_30 (by omega) h30 hmod
  by_cases h31 : n ≤ 34901
  · exact elim_31 (by omega) h31 hmod
  by_cases h32 : n ≤ 35381
  · exact elim_32 (by omega) h32 hmod
  by_cases h33 : n ≤ 35861
  · exact elim_33 (by omega) h33 hmod
  by_cases h34 : n ≤ 36341
  · exact elim_34 (by omega) h34 hmod
  by_cases h35 : n ≤ 36821
  · exact elim_35 (by omega) h35 hmod
  by_cases h36 : n ≤ 37301
  · exact elim_36 (by omega) h36 hmod
  by_cases h37 : n ≤ 37781
  · exact elim_37 (by omega) h37 hmod
  by_cases h38 : n ≤ 38261
  · exact elim_38 (by omega) h38 hmod
  by_cases h39 : n ≤ 38741
  · exact elim_39 (by omega) h39 hmod
  by_cases h40 : n ≤ 39221
  · exact elim_40 (by omega) h40 hmod
  by_cases h41 : n ≤ 39701
  · exact elim_41 (by omega) h41 hmod
  by_cases h42 : n ≤ 40181
  · exact elim_42 (by omega) h42 hmod
  by_cases h43 : n ≤ 40661
  · exact elim_43 (by omega) h43 hmod
  by_cases h44 : n ≤ 41141
  · exact elim_44 (by omega) h44 hmod
  by_cases h45 : n ≤ 41621
  · exact elim_45 (by omega) h45 hmod
  by_cases h46 : n ≤ 42101
  · exact elim_46 (by omega) h46 hmod
  by_cases h47 : n ≤ 42325
  · exact elim_47 (by omega) h47 hmod
  by_cases h48 : n ≤ 42813
  · exact elim_48 (by omega) h48 hmod
  by_cases h49 : n ≤ 43293
  · exact elim_49 (by omega) h49 hmod
  by_cases h50 : n ≤ 43773
  · exact elim_50 (by omega) h50 hmod
  by_cases h51 : n ≤ 44253
  · exact elim_51 (by omega) h51 hmod
  by_cases h52 : n ≤ 44733
  · exact elim_52 (by omega) h52 hmod
  by_cases h53 : n ≤ 45213
  · exact elim_53 (by omega) h53 hmod
  by_cases h54 : n ≤ 45693
  · exact elim_54 (by omega) h54 hmod
  by_cases h55 : n ≤ 46173
  · exact elim_55 (by omega) h55 hmod
  by_cases h56 : n ≤ 46653
  · exact elim_56 (by omega) h56 hmod
  by_cases h57 : n ≤ 47133
  · exact elim_57 (by omega) h57 hmod
  by_cases h58 : n ≤ 47613
  · exact elim_58 (by omega) h58 hmod
  by_cases h59 : n ≤ 48093
  · exact elim_59 (by omega) h59 hmod
  by_cases h60 : n ≤ 48573
  · exact elim_60 (by omega) h60 hmod
  by_cases h61 : n ≤ 49053
  · exact elim_61 (by omega) h61 hmod
  by_cases h62 : n ≤ 49533
  · exact elim_62 (by omega) h62 hmod
  by_cases h63 : n ≤ 49981
  · exact elim_63 (by omega) h63 hmod
  omega

end SmoothElim

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hnlo hmod hdvd2 hsmooth hex
  by_cases h_19541 : n = 19541
  · subst h_19541; exact h1 hdvd2 hsmooth hex
  by_cases h_42333 : n = 42333
  · subst h_42333; exact h2 hdvd2 hsmooth hex
  by_cases hge : 49989 ≤ n
  · exact h3 n hge hmod hdvd2 hsmooth hex
  · exact not_smooth_elim hnlo (by omega) hmod h_19541 h_42333 hsmooth

end OMA.R_arxiv_2506_00360_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
