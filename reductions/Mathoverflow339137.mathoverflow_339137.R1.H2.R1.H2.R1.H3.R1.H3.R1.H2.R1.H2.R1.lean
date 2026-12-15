import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step Mathoverflow339137.mathoverflow_339137.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Degree at least 11: the first fractional coefficient from each end

The step asks: for normalized monic non-palindromic factors `P`, `Q` (nonnegative coefficients,
constant terms `1`, `11 ≤ deg P < deg Q`, `P` not a divisible trinomial) whose product is a `0, 1`
polynomial with a zero coefficient below its degree, `P` is a `0, 1` polynomial.

`main` argues by contradiction, at every degree at once. All coefficients of `P` lie in `[0, 1]`,
so some coefficient of `P` is strictly between `0` and `1`. Let `k` be the least such index and
`deg P - m` the largest one. Then (`first_frac`, proved by induction on the low coefficients of
`P * Q`):

* `Q_0, ..., Q_{k-1}` are `0` or `1`, `Q_k = 1 - P_k` (so `Q` has its first fractional coefficient
  at the same index), and `P_i Q_{k-i} = 0` for `0 < i < k`;
* the same holds at the top end for the reversed pair: `P_{d-i}`, `Q_{e-i}` are `0` or `1` for
  `i < m`, `Q_{e-m} = 1 - P_{d-m}`, and `P_{d-i} Q_{e-(m-i)} = 0` for `0 < i < m`
  (`d = deg P`, `e = deg Q`);
* `k + m ≤ d`, with equality exactly when `P` has a single fractional coefficient.

What is left, each piece carrying all of these facts:

* `H1`: `k + m = deg P`: `P` has exactly one fractional coefficient and is not a trinomial;
* `H2`: at least two fractional coefficients, and the first or last one sits next to an end
  (`k = 1` or `m = 1`);
* `H3`: at least two fractional coefficients, `k ≥ 2` and `m ≥ 2`;
* `H4`: the fractional trinomials `1 + b x^k + x^d`, at every degree (a fractional trinomial `P`
  must have `k` equal to its first fractional index and `b = P_k`). This is the trinomial theorem
  already merged upstream on the `R2` branch, so it is closed by a copy of that argument.

`H1`, `H2`, `H3` assume `P` is no trinomial `1 + b X^j + X^(deg P)` at all.
-/

open Polynomial Finset

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Mathoverflow339137

/-- Exactly one fractional coefficient in `P`, at index `k = deg P - m`. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 11 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ j : ℕ, ∀ b : ℝ, P ≠ 1 + C b * X ^ j + X ^ P.natDegree) →
    ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
    (∀ i < k, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1)) →
    0 < P.coeff k → P.coeff k < 1 → Q.coeff k = 1 - P.coeff k →
    (∀ i, 0 < i → i < k → P.coeff i * Q.coeff (k - i) = 0) →
    (∀ i < m, (P.coeff (P.natDegree - i) = 0 ∨ P.coeff (P.natDegree - i) = 1) ∧
      (Q.coeff (Q.natDegree - i) = 0 ∨ Q.coeff (Q.natDegree - i) = 1)) →
    0 < P.coeff (P.natDegree - m) → P.coeff (P.natDegree - m) < 1 →
    Q.coeff (Q.natDegree - m) = 1 - P.coeff (P.natDegree - m) →
    (∀ i, 0 < i → i < m → P.coeff (P.natDegree - i) * Q.coeff (Q.natDegree - (m - i)) = 0) →
    k + m = P.natDegree → False

/-- At least two fractional coefficients, the first one at index `1` or the last one at `deg P - 1`. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 11 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ j : ℕ, ∀ b : ℝ, P ≠ 1 + C b * X ^ j + X ^ P.natDegree) →
    ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
    (∀ i < k, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1)) →
    0 < P.coeff k → P.coeff k < 1 → Q.coeff k = 1 - P.coeff k →
    (∀ i, 0 < i → i < k → P.coeff i * Q.coeff (k - i) = 0) →
    (∀ i < m, (P.coeff (P.natDegree - i) = 0 ∨ P.coeff (P.natDegree - i) = 1) ∧
      (Q.coeff (Q.natDegree - i) = 0 ∨ Q.coeff (Q.natDegree - i) = 1)) →
    0 < P.coeff (P.natDegree - m) → P.coeff (P.natDegree - m) < 1 →
    Q.coeff (Q.natDegree - m) = 1 - P.coeff (P.natDegree - m) →
    (∀ i, 0 < i → i < m → P.coeff (P.natDegree - i) * Q.coeff (Q.natDegree - (m - i)) = 0) →
    k + m < P.natDegree → (k = 1 ∨ m = 1) → False

/-- At least two fractional coefficients, none at index `1` or `deg P - 1`. -/
def H3 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 11 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    (∀ j : ℕ, ∀ b : ℝ, P ≠ 1 + C b * X ^ j + X ^ P.natDegree) →
    ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
    (∀ i < k, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1)) →
    0 < P.coeff k → P.coeff k < 1 → Q.coeff k = 1 - P.coeff k →
    (∀ i, 0 < i → i < k → P.coeff i * Q.coeff (k - i) = 0) →
    (∀ i < m, (P.coeff (P.natDegree - i) = 0 ∨ P.coeff (P.natDegree - i) = 1) ∧
      (Q.coeff (Q.natDegree - i) = 0 ∨ Q.coeff (Q.natDegree - i) = 1)) →
    0 < P.coeff (P.natDegree - m) → P.coeff (P.natDegree - m) < 1 →
    Q.coeff (Q.natDegree - m) = 1 - P.coeff (P.natDegree - m) →
    (∀ i, 0 < i → i < m → P.coeff (P.natDegree - i) * Q.coeff (Q.natDegree - (m - i)) = 0) →
    k + m < P.natDegree → 2 ≤ k → 2 ≤ m → False

/-- The trinomial case, at every degree: no fractional trinomial `1 + b X^k + X^d` has a
`0, 1` product with a monic nonnegative cofactor of constant term `1`. -/
def H4 : Prop :=
  ∀ k d : ℕ, 1 ≤ k → k < d → ∀ b : ℝ, 0 < b → b < 1 → ∀ Q : ℝ[X], Q.Monic →
    (∀ n, 0 ≤ Q.coeff n) → Q.coeff 0 = 1 → IsZeroOne ((1 + C b * X ^ k + X ^ d) * Q) → False

/-- Below the first fractional coefficient of `P`, the coefficients of `Q` are `0` or `1`. -/
lemma below_frac {P Q : ℝ[X]} (hp0 : P.coeff 0 = 1) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) {k : ℕ}
    (hpk : ∀ i < k, P.coeff i = 0 ∨ P.coeff i = 1) :
    ∀ n < k, Q.coeff n = 0 ∨ Q.coeff n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hmem : ((0 : ℕ), n) ∈ antidiagonal n := mem_antidiagonal.mpr (zero_add n)
    have hsplit := Finset.add_sum_erase (antidiagonal n)
      (fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2) hmem
    obtain ⟨s, hs⟩ : ∃ s : ℕ,
        ∑ x ∈ (antidiagonal n).erase (0, n), P.coeff x.1 * Q.coeff x.2 = s := by
      apply OMA.R_Mathoverflow339137_mathoverflow_339137_R1.sum_nat
      intro x hx
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := mem_antidiagonal.mp hx1.2
      have hne : x.1 ≠ 0 := by
        intro h0
        apply hx1.1
        exact Prod.ext h0 (by show x.2 = n; omega)
      have hlt : x.2 < n := by omega
      rcases hpk x.1 (by omega) with h1 | h1 <;> rcases ih x.2 hlt (by omega) with h2 | h2
      exacts [⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩, ⟨0, by simp [h1, h2]⟩,
        ⟨1, by simp [h1, h2]⟩]
    have hrk := hR n
    rw [coeff_mul, ← hsplit, hs] at hrk
    simp only [hp0, one_mul] at hrk
    have hqk := hq n
    rcases Nat.eq_zero_or_pos s with h0 | hpos
    · subst h0
      simpa using hrk
    · left
      have : (1 : ℝ) ≤ s := by exact_mod_cast hpos
      rcases hrk with h | h <;> linarith

/-- At the first fractional coefficient `P_k` of `P`: `Q_k = 1 - P_k` and the other products
`P_i Q_{k-i}` with `0 < i < k` vanish. -/
lemma at_frac {P Q : ℝ[X]} (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1) (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) {k : ℕ}
    (hpk : ∀ i < k, P.coeff i = 0 ∨ P.coeff i = 1) (hk0 : 0 < P.coeff k) (hk1 : P.coeff k < 1) :
    Q.coeff k = 1 - P.coeff k ∧ ∀ i, 0 < i → i < k → P.coeff i * Q.coeff (k - i) = 0 := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [hp0] at hk1
    exact lt_irrefl _ hk1
  have hqk := below_frac hp0 hq hR hpk
  set f : ℕ × ℕ → ℝ := fun x => P.coeff x.1 * Q.coeff x.2 with hf
  have hmem : ((0 : ℕ), k) ∈ antidiagonal k := mem_antidiagonal.mpr (zero_add k)
  have hmem2 : (k, (0 : ℕ)) ∈ (antidiagonal k).erase (0, k) := by
    refine Finset.mem_erase.mpr ⟨?_, mem_antidiagonal.mpr (add_zero k)⟩
    intro h
    exact hk (congrArg Prod.fst h)
  have hsplit := Finset.add_sum_erase (antidiagonal k) f hmem
  have hsplit2 := Finset.add_sum_erase ((antidiagonal k).erase (0, k)) f hmem2
  have hnat : ∀ x ∈ ((antidiagonal k).erase (0, k)).erase (k, 0), ∃ n : ℕ, f x = n := by
    intro x hx
    have hx1 := Finset.mem_erase.mp hx
    have hx3 := Finset.mem_erase.mp hx1.2
    have hx2 := mem_antidiagonal.mp hx3.2
    have hne : x.1 ≠ 0 := by
      intro h0
      apply hx3.1
      exact Prod.ext h0 (by show x.2 = k; omega)
    have hne2 : x.2 ≠ 0 := by
      intro h0
      apply hx1.1
      exact Prod.ext (by show x.1 = k; omega) h0
    rcases hpk x.1 (by omega) with h1 | h1 <;> rcases hqk x.2 (by omega) with h2 | h2
    exacts [⟨0, by simp [hf, h1, h2]⟩, ⟨0, by simp [hf, h1, h2]⟩, ⟨0, by simp [hf, h1, h2]⟩,
      ⟨1, by simp [hf, h1, h2]⟩]
  obtain ⟨t, ht⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.sum_nat hnat
  have hrk := hR k
  rw [coeff_mul] at hrk
  change (∑ x ∈ antidiagonal k, f x) = 0 ∨ (∑ x ∈ antidiagonal k, f x) = 1 at hrk
  rw [← hsplit, ← hsplit2, ht] at hrk
  simp only [hf, hp0, hq0, one_mul, mul_one] at hrk
  have hqk0 := hq k
  have ht0 : t = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    rcases hrk with h | h <;> linarith
  subst ht0
  refine ⟨?_, ?_⟩
  · rcases hrk with h | h
    · push_cast at h
      linarith
    · push_cast at h
      linarith
  · intro i hi0 hik
    have hz : ∑ x ∈ ((antidiagonal k).erase (0, k)).erase (k, 0), f x = 0 := by
      rw [ht]; simp
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (hp x.1) (hq x.2))).mp hz
    have hmi : (i, k - i) ∈ ((antidiagonal k).erase (0, k)).erase (k, 0) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, mem_antidiagonal.mpr (by omega)⟩⟩
      · intro h
        have := congrArg Prod.fst h
        simp at this
        omega
      · intro h
        have := congrArg Prod.fst h
        simp at this
        omega
    exact hall _ hmi

/-- The facts at the first fractional coefficient of `P`, in the form the pieces use. -/
lemma first_frac {P Q : ℝ[X]} (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) {k : ℕ}
    (hpk : ∀ i < k, P.coeff i = 0 ∨ P.coeff i = 1) (hk0 : 0 < P.coeff k) (hk1 : P.coeff k < 1) :
    (∀ i < k, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1)) ∧
      Q.coeff k = 1 - P.coeff k ∧ ∀ i, 0 < i → i < k → P.coeff i * Q.coeff (k - i) = 0 :=
  ⟨fun i hi => ⟨hpk i hi, below_frac hp0 hq hR hpk i hi⟩, at_frac hp0 hq0 hp hq hR hpk hk0 hk1⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 P Q hP hQ hp hq hp0 hq0 h11 hlt hR hgap hPpal hQpal _htri
  have hR' := (OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff _).mp hR
  have hple : ∀ i, P.coeff i ≤ 1 := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.coeff_le_one hQ hp hq hR'
  rw [OMA.R_Mathoverflow339137_mathoverflow_339137_R1.isZeroOne_iff]
  by_contra hnz
  push Not at hnz
  have hex : ∃ i, 0 < P.coeff i ∧ P.coeff i < 1 := by
    obtain ⟨n, hn0, hn1⟩ := hnz
    exact ⟨n, lt_of_le_of_ne (hp n) (Ne.symm hn0), lt_of_le_of_ne (hple n) hn1⟩
  have hzo : ∀ i, ¬ (0 < P.coeff i ∧ P.coeff i < 1) → P.coeff i = 0 ∨ P.coeff i = 1 := by
    intro i hi
    rcases (hp i).eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases (hple i).eq_or_lt with h' | h'
      · exact Or.inr h'
      · exact absurd ⟨h, h'⟩ hi
  set d := P.natDegree with hd
  set e := Q.natDegree with he
  -- the bottom end
  obtain ⟨k, ⟨hk0, hk1⟩, hkmin'⟩ : ∃ k, (0 < P.coeff k ∧ P.coeff k < 1) ∧
      ∀ i < k, ¬ (0 < P.coeff i ∧ P.coeff i < 1) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hkmin : ∀ i < k, P.coeff i = 0 ∨ P.coeff i = 1 := fun i hi => hzo i (hkmin' i hi)
  obtain ⟨bA, bB, bC⟩ := first_frac hp0 hq0 hp hq hR' hkmin hk0 hk1
  have hkd : k ≤ d := le_natDegree_of_ne_zero (ne_of_gt hk0)
  have hk1' : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, hp0] at hk1
      exact absurd hk1 (lt_irrefl _)
    · exact h
  have hPd : P.coeff d = 1 := hP.coeff_natDegree
  have hkd' : k < d := by
    rcases hkd.lt_or_eq with h | h
    · exact h
    · rw [h, hPd] at hk1
      exact absurd hk1 (lt_irrefl _)
  -- a fractional trinomial is ruled out by H4
  have htri : ∀ j : ℕ, ∀ b : ℝ, P ≠ 1 + C b * X ^ j + X ^ d := by
    intro j b hPj
    by_cases hkj : k = j
    · rw [← hkj] at hPj
      have hc : P.coeff k = b := by
        rw [hPj]
        simp [coeff_one, coeff_X_pow, show k ≠ 0 by omega, show k ≠ d by omega]
      rw [hc] at hk0 hk1
      apply h4 k d hk1' hkd' b hk0 hk1 Q hQ hq hq0
      rw [← hPj]
      exact hR
    · have hc : P.coeff k = 0 := by
        rw [hPj]
        simp [coeff_one, coeff_X_pow, hkj, show k ≠ 0 by omega, show k ≠ d by omega]
      rw [hc] at hk0
      exact lt_irrefl _ hk0
  -- the top end, through the reversed pair
  obtain ⟨-, hpr0, -, hcr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hP hp0
  obtain ⟨-, hqr0, -, hcqr⟩ := OMA.R_Mathoverflow339137_mathoverflow_339137_R1.rev_facts hQ hq0
  have hpr : ∀ n, 0 ≤ P.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hp _
  have hqr : ∀ n, 0 ≤ Q.reverse.coeff n := fun n => by rw [coeff_reverse]; exact hq _
  have hRr : ∀ n, (P.reverse * Q.reverse).coeff n = 0 ∨ (P.reverse * Q.reverse).coeff n = 1 := by
    intro n
    rw [← reverse_mul_of_domain, coeff_reverse]
    exact hR' _
  have hexr : ∃ j, 0 < P.reverse.coeff j ∧ P.reverse.coeff j < 1 := by
    refine ⟨d - k, ?_⟩
    rw [hcr (d - k) (by omega), show d - (d - k) = k by omega]
    exact ⟨hk0, hk1⟩
  obtain ⟨m, ⟨hm0, hm1⟩, hmmin'⟩ : ∃ m, (0 < P.reverse.coeff m ∧ P.reverse.coeff m < 1) ∧
      ∀ i < m, ¬ (0 < P.reverse.coeff i ∧ P.reverse.coeff i < 1) :=
    ⟨Nat.find hexr, Nat.find_spec hexr, fun i hi => Nat.find_min hexr hi⟩
  have hmle : m ≤ d - k := by
    by_contra hcon
    apply hmmin' (d - k) (by omega)
    rw [hcr (d - k) (by omega), show d - (d - k) = k by omega]
    exact ⟨hk0, hk1⟩
  have hrzo : ∀ i, ¬ (0 < P.reverse.coeff i ∧ P.reverse.coeff i < 1) →
      P.reverse.coeff i = 0 ∨ P.reverse.coeff i = 1 := by
    intro i hi
    rcases (hpr i).eq_or_lt with h | h
    · exact Or.inl h.symm
    · have hle1 : P.reverse.coeff i ≤ 1 := by rw [coeff_reverse]; exact hple _
      rcases hle1.eq_or_lt with h' | h'
      · exact Or.inr h'
      · exact absurd ⟨h, h'⟩ hi
  have hmmin : ∀ i < m, P.reverse.coeff i = 0 ∨ P.reverse.coeff i = 1 :=
    fun i hi => hrzo i (hmmin' i hi)
  obtain ⟨tA, tB, tC⟩ := first_frac hpr0 hqr0 hpr hqr hRr hmmin hm0 hm1
  have hm1' : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, hpr0] at hm1
      exact absurd hm1 (lt_irrefl _)
    · exact h
  have hde : d < e := hlt
  rw [hcr m (by omega)] at hm0 hm1
  have hkm : k ≤ d - m := by
    by_contra hcon
    exact hkmin' (d - m) (by omega) ⟨hm0, hm1⟩
  -- translate the reversed facts
  have tA' : ∀ i < m, (P.coeff (d - i) = 0 ∨ P.coeff (d - i) = 1) ∧
      (Q.coeff (e - i) = 0 ∨ Q.coeff (e - i) = 1) := by
    intro i hi
    have := tA i hi
    rwa [hcr i (by omega), hcqr i (by omega)] at this
  have tB' : Q.coeff (e - m) = 1 - P.coeff (d - m) := by
    have := tB
    rwa [hcr m (by omega), hcqr m (by omega)] at this
  have tC' : ∀ i, 0 < i → i < m → P.coeff (d - i) * Q.coeff (e - (m - i)) = 0 := by
    intro i hi0 him
    have := tC i hi0 him
    rwa [hcr i (by omega), hcqr (m - i) (by omega)] at this
  rcases Nat.lt_or_ge (k + m) d with hlt' | hge
  · rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · exact h2 P Q hP hQ hp hq hp0 hq0 h11 hlt hR hgap hPpal hQpal htri k m hk1' hm1' bA hk0 hk1 bB
        bC tA' hm0 hm1 tB' tC' hlt' (Or.inl (by omega))
    · rcases Nat.lt_or_ge m 2 with hm2 | hm2
      · exact h2 P Q hP hQ hp hq hp0 hq0 h11 hlt hR hgap hPpal hQpal htri k m hk1' hm1' bA hk0 hk1
          bB bC tA' hm0 hm1 tB' tC' hlt' (Or.inr (by omega))
      · exact h3 P Q hP hQ hp hq hp0 hq0 h11 hlt hR hgap hPpal hQpal htri k m hk1' hm1' bA hk0 hk1
          bB bC tA' hm0 hm1 tB' tC' hlt' hk2 hm2
  · exact h1 P Q hP hQ hp hq hp0 hq0 h11 hlt hR hgap hPpal hQpal htri k m hk1' hm1' bA hk0 hk1 bB
      bC tA' hm0 hm1 tB' tC' (by omega)

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
