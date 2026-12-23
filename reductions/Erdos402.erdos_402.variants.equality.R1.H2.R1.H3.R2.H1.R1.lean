-- Credit: Balasubramanian and Soundararajan, *On a conjecture of R. L. Graham*, Acta Arith. 75 (1996), §§5–6, https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf
-- Credit: @MBimrose
import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2

/-!
# Reduction of `Erdos402...H3.R2.H1` (short-interval Brun–Titchmarsh in APs)

Split by the size of the interval against the modulus:

* `H1` (deep): `4*k ≤ Y` — the genuinely hard short-interval regime;
* `H2` (marginal): `2*k ≤ Y < 4*k` — the same inequality for intervals of a few moduli;
* `k < Y < 2*k` is proved outright in `main`: at most two members of a residue class,
  and the right-hand side is at least `2`.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1

/-- Short-interval Brun–Titchmarsh in progressions, the regime `4*k ≤ Y`. -/
def H1 : Prop := ∀ B Y k a : ℕ, 0 < B → 0 < k → 4 * k ≤ Y → a.Coprime k →
  (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
    2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

/-- Short-interval Brun–Titchmarsh in progressions, the regime `2*k ≤ Y < 4*k`. -/
def H2 : Prop := ∀ B Y k a : ℕ, 0 < B → 0 < k → 2 * k ≤ Y → Y < 4 * k → a.Coprime k →
  (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
    2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k))

open Finset

/-- **Counting lemma.**  An interval `(B, B+Y]` of length `Y < 2*k` contains at
most two integers congruent to `a` modulo `k`, i.e. at most one in each of
`(B, B+k)` and `[B+k, B+Y]`.

The two halves have length `< k`, and any two members of the same residue class
differ by a positive multiple of `k`. -/
lemma card_le_two_of_interval (S : Finset ℕ) (B Y k a : ℕ) (_hk : 0 < k) (_hkY : k < Y)
    (hlt : Y < 2 * k) (hS : ∀ p ∈ S, B < p ∧ p ≤ B + Y)
    (hmod : ∀ p ∈ S, p ≡ a [MOD k]) : S.card ≤ 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p < B + k)
  -- Left half `(B, B+k)`: any two members differ by `< k`, hence coincide.
  have h1 : (S.filter (fun p => p < B + k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    obtain ⟨hpS, hplt⟩ := hp
    obtain ⟨hqS, hqlt⟩ := hq
    obtain ⟨hBp, hpY⟩ := hS p hpS
    obtain ⟨hBq, hqY⟩ := hS q hqS
    have hpq : p ≡ q [MOD k] := (hmod p hpS).trans (hmod q hqS).symm
    rcases le_total p q with hle | hle
    · have hdvd : k ∣ q - p := (Nat.modEq_iff_dvd' hle).mp hpq
      have hlt' : q - p < k := by omega
      have hzero : q - p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
    · have hdvd : k ∣ p - q := (Nat.modEq_iff_dvd' hle).mp hpq.symm
      have hlt' : p - q < k := by omega
      have hzero : p - q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
  -- Right half `[B+k, B+Y]`, of length `Y-k < k`: same argument.
  have h2 : (S.filter (fun p => ¬ p < B + k)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [Finset.mem_filter] at hp hq
    obtain ⟨hpS, hplt⟩ := hp
    obtain ⟨hqS, hqlt⟩ := hq
    obtain ⟨hBp, hpY⟩ := hS p hpS
    obtain ⟨hBq, hqY⟩ := hS q hqS
    have hpq : p ≡ q [MOD k] := (hmod p hpS).trans (hmod q hqS).symm
    rcases le_total p q with hle | hle
    · have hdvd : k ∣ q - p := (Nat.modEq_iff_dvd' hle).mp hpq
      have hlt' : q - p < k := by omega
      have hzero : q - p = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
    · have hdvd : k ∣ p - q := (Nat.modEq_iff_dvd' hle).mp hpq.symm
      have hlt' : p - q < k := by omega
      have hzero : p - q = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt'
      omega
  omega

-- `hB` and `ha` are part of the interface of the reduction (`0 < B`, `a.Coprime k`);
-- they are not needed by the counting argument itself.
/-- **Lemma A.**  In the regime `k < Y < 2*k`, the interval `(B, B+Y]` contains
at most two primes congruent to `a` modulo `k`. -/
lemma ap_card_le_two (B Y k a : ℕ) (_hB : 0 < B) (hk : 0 < k) (hkY : k < Y)
    (hlt : Y < 2 * k) (_ha : a.Coprime k) :
    (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤ 2 := by
  have h : ((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card ≤ 2 := by
    refine card_le_two_of_interval _ B Y k a hk hkY hlt ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact hp.1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
      exact hp.2.2
  exact_mod_cast h

/-- **Lemma B.**  For `k < Y < 2*k` the right-hand side
`2*Y/(φ(k)*log(Y/k))` is at least `2`. -/
lemma two_le_rhs (k Y : ℕ) (hk : 0 < k) (hkY : k < Y) (hlt : Y < 2 * k) :
    (2 : ℝ) ≤ 2 * (Y : ℝ) / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkYR : (k : ℝ) < Y := by exact_mod_cast hkY
  have hltR : (Y : ℝ) < 2 * (k : ℝ) := by exact_mod_cast hlt
  have hYk2 : (Y : ℝ) / k < 2 := by
    rw [div_lt_iff₀ hkR]
    linarith
  have h1 : (1 : ℝ) < (Y : ℝ) / k := by
    rw [lt_div_iff₀ hkR]
    linarith
  -- `log (Y/k)` lies strictly between `0` and `1`.
  have hlogpos : 0 < Real.log ((Y : ℝ) / k) := Real.log_pos h1
  have hloglt : Real.log ((Y : ℝ) / k) < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by linarith) (by linarith [Real.exp_one_gt_two])
  -- `φ(k) ≤ k` and `log (Y/k) < 1`, so `φ(k)*log(Y/k) < k < Y`.
  have htpos : (0 : ℝ) < (k.totient : ℝ) := by
    have := Nat.totient_pos.mpr hk
    exact_mod_cast this
  have htle : (k.totient : ℝ) ≤ k := by
    have := Nat.totient_le k
    exact_mod_cast this
  have hkey : (k.totient : ℝ) * Real.log ((Y : ℝ) / k) < (Y : ℝ) := by
    have hmul : (k.totient : ℝ) * Real.log ((Y : ℝ) / k) ≤ (k : ℝ) * 1 :=
      mul_le_mul htle hloglt.le hlogpos.le hkR.le
    linarith
  have hden : 0 < (k.totient : ℝ) * Real.log ((Y : ℝ) / k) := mul_pos htpos hlogpos
  rw [le_div_iff₀ hden]
  linarith

/-- **Combined result (the trivial regime of `H3.R2.H1`).**  For `k < Y < 2*k` the
short-interval Brun–Titchmarsh bound holds unconditionally: at most two primes
`≡ a [MOD k]` in `(B, B+Y]`, while the right-hand side is at least `2`. -/
theorem ap_card_le_bt (B Y k a : ℕ) (_hB : 0 < B) (hk : 0 < k) (hkY : k < Y)
    (hlt : Y < 2 * k) (_ha : a.Coprime k) :
    (((Finset.Ioc B (B + Y)).filter (fun p => p.Prime ∧ p ≡ a [MOD k])).card : ℝ) ≤
      2 * Y / ((k.totient : ℝ) * Real.log ((Y : ℝ) / k)) := by
  have h1 := ap_card_le_two B Y k a _hB hk hkY hlt _ha
  have h2 := two_le_rhs k Y hk hkY hlt
  linarith
theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2.H1 := by
  intro h1 h2 B Y k a hB hk hkY ha
  by_cases h4 : 4 * k ≤ Y
  · exact h1 B Y k a hB hk h4 ha
  by_cases h2k : 2 * k ≤ Y
  · exact h2 B Y k a hB hk h2k (by omega) ha
  · exact ap_card_le_bt B Y k a hB hk hkY (by omega) ha

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H2_R1_H3_R2_H1_R1
