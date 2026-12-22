import OMAStatements.S_mo_508837
import Mathlib

namespace MO508837

open Real Filter Topology BigOperators

/-! ### Part 1: Rewriting `g k ε` via Euler's reflection formula -/

/-- Auxiliary product factor `∏_{j=1}^{k-1} (1 - ε² / j²) / C(2k, k)`. -/
noncomputable def uTerm (k : ℕ) (ε : ℝ) : ℝ :=
  (∏ j ∈ Finset.Ico 1 k, (1 - ε ^ 2 / (j : ℝ) ^ 2)) / (Nat.choose (2 * k) k : ℝ)

lemma choose_two_mul_pos (k : ℕ) : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) := by
  exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k)

lemma choose_two_mul_ge_two_pow (k : ℕ) : (2 : ℝ) ^ k ≤ (Nat.choose (2 * k) k : ℝ) := by
  have h : 2 ^ k ≤ Nat.choose (2 * k) k := by
    induction k with
    | zero => simp
    | succ m ih =>
        have hstep : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
            2 * (2 * m + 1) * Nat.choose (2 * m) m := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * (m + 1))
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
          have hs1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
          have hs2 : 2 * m - m = m := by omega
          rw [hs1] at h1; rw [hs2] at h2
          have hf1 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
            have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hf2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
          have hfac_pos : 0 < m.factorial * m.factorial := by positivity
          have hcalc : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * (m.factorial * m.factorial) * (m + 1) =
              2 * (2 * m + 1) * Nat.choose (2 * m) m * (m.factorial * m.factorial) * (m + 1) := by
            calc (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * (m.factorial * m.factorial) * (m + 1)
                = Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by ring
              _ = (2 * (m + 1)).factorial := by rw [← hf2]; exact h1
              _ = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := hf1
              _ = (2 * m + 2) * (2 * m + 1) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by rw [← h2]
              _ = 2 * (2 * m + 1) * Nat.choose (2 * m) m * (m.factorial * m.factorial) * (m + 1) := by ring
          have hpos : 0 < m.factorial * m.factorial * (m + 1) := by positivity
          exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
        have hle : 2 * (m + 1) * 2 ^ m ≤ (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
          rw [hstep]
          have : 2 * (m + 1) ≤ 2 * (2 * m + 1) := by omega
          calc 2 * (m + 1) * 2 ^ m ≤ 2 * (2 * m + 1) * 2 ^ m := Nat.mul_le_mul_right _ this
            _ ≤ 2 * (2 * m + 1) * Nat.choose (2 * m) m := Nat.mul_le_mul_left _ ih
        have hpos : 0 < m + 1 := Nat.succ_pos m
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        rw [hpow]
        exact Nat.le_of_mul_le_mul_left (by linarith) hpos
  exact_mod_cast h

lemma choose_two_mul_ge_four_pow_div (k : ℕ) :
    (4 : ℝ) ^ k ≤ ((2 * k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
  have h : 4 ^ k ≤ (2 * k + 1) * Nat.choose (2 * k) k := by
    have hsum : ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i = 4 ^ k := by
      rw [Nat.sum_range_choose, pow_mul]; norm_num
    rw [← hsum]
    calc ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i
        ≤ ∑ _i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) k := by
          apply Finset.sum_le_sum; intro i _; simpa using Nat.choose_le_middle i (2 * k)
      _ = (2 * k + 1) * Nat.choose (2 * k) k := by simp
  exact_mod_cast h

lemma gamma_add_nat_prod (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : ∀ j : ℕ, 1 ≤ j → j ≤ k → (j : ℝ) + s ≠ 0) :
    Real.Gamma ((k : ℝ) + s) = (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) + s)) * Real.Gamma (1 + s) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm]
      have hne : (m : ℝ) + s ≠ 0 := hs m hm (Nat.le_succ m)
      have hcast : ((m + 1 : ℕ) : ℝ) + s = ((m : ℝ) + s) + 1 := by push_cast; ring
      rw [hcast, Real.Gamma_add_one hne, ih (fun j hj1 hjm => hs j hj1 (hjm.trans (Nat.le_succ m)))]
      ring

lemma factorial_mul_choose_two_mul (k : ℕ) (hk : 1 ≤ k) :
    ((2 * k).factorial : ℝ) =
      ((k : ℝ) ^ 2) * (Nat.choose (2 * k) k : ℝ) * (((k - 1).factorial : ℝ) ^ 2) := by
  have h1 : Nat.choose (2 * k) k * k.factorial * k.factorial = (2 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
    have hs : 2 * k - k = k := by omega
    rwa [hs] at this
  have h2 : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hnat : (2 * k).factorial = k ^ 2 * Nat.choose (2 * k) k * (k - 1).factorial ^ 2 := by
    rw [← h1, h2]; ring
  exact_mod_cast hnat

lemma prod_Ico_sq_eq_factorial_sq (k : ℕ) (hk : 1 ≤ k) :
    (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) ^ 2)) = (((k - 1).factorial : ℝ) ^ 2) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm, ih]
      have hsub : m + 1 - 1 = m := by omega
      have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        cases m with
        | zero => omega
        | succ r => simp [Nat.factorial_succ]
      rw [hsub, hfac]; ring

lemma g_eq_sin_mul {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1) :
    OMA.S_mo_508837.g (k : ℝ) ε =
      (Real.pi * ε / Real.sin (Real.pi * ε)) *
        (uTerm k ε / ((k : ℝ) ^ 2 * ((k : ℝ) ^ 2 - ε ^ 2))) := by
  have hε_lt : -1 < ε ∧ ε < 1 := abs_lt.mp hε1
  have hpos_j : ∀ j : ℕ, 1 ≤ j → (j : ℝ) + ε ≠ 0 ∧ (j : ℝ) - ε ≠ 0 := by
    intro j hj
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    constructor <;> linarith
  have hk_ne_p : (k : ℝ) + ε ≠ 0 := (hpos_j k hk).1
  have hk_ne_m : (k : ℝ) - ε ≠ 0 := (hpos_j k hk).2
  have hgp : Real.Gamma ((k : ℝ) + ε + 1) =
      ((k : ℝ) + ε) * (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) + ε)) * Real.Gamma (1 + ε) := by
    rw [Real.Gamma_add_one hk_ne_p,
      gamma_add_nat_prod k hk ε (fun j hj _ => (hpos_j j hj).1)]; ring
  have hgm : Real.Gamma ((k : ℝ) - ε + 1) =
      ((k : ℝ) - ε) * (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) - ε)) * Real.Gamma (1 - ε) := by
    have hsub : (k : ℝ) - ε = (k : ℝ) + (-ε) := by ring
    rw [Real.Gamma_add_one hk_ne_m, hsub,
      gamma_add_nat_prod k hk (-ε) (fun j hj _ => by simpa [sub_eq_add_neg] using (hpos_j j hj).2)]
    simp only [sub_eq_add_neg]; ring
  have hrefl : Real.Gamma (1 + ε) * Real.Gamma (1 - ε) = Real.pi * ε / Real.sin (Real.pi * ε) := by
    rw [show (1 : ℝ) + ε = ε + 1 by ring, Real.Gamma_add_one hε0, mul_assoc,
      Real.Gamma_mul_Gamma_one_sub ε]; ring
  have hprod : (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) + ε)) * (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) - ε)) =
      (((k - 1).factorial : ℝ) ^ 2) * (∏ j ∈ Finset.Ico 1 k, (1 - ε ^ 2 / (j : ℝ) ^ 2)) := by
    rw [← Finset.prod_mul_distrib, ← prod_Ico_sq_eq_factorial_sq k hk, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hj0 : (j : ℝ) ≠ 0 := by
      have : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      positivity
    field_simp; ring
  have h2k : Real.Gamma (2 * (k : ℝ) + 1) = ((2 * k).factorial : ℝ) := by
    have := Real.Gamma_nat_eq_factorial (2 * k)
    push_cast at this; exact this
  have hfac_ne : (((k - 1).factorial : ℝ) ^ 2) ≠ 0 := by positivity
  have hch_ne : (Nat.choose (2 * k) k : ℝ) ≠ 0 := ne_of_gt (choose_two_mul_pos k)
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hdiff_ne : (k : ℝ) ^ 2 - ε ^ 2 ≠ 0 := by
    have : (k : ℝ) ^ 2 - ε ^ 2 = ((k : ℝ) + ε) * ((k : ℝ) - ε) := by ring
    rw [this]; exact mul_ne_zero hk_ne_p hk_ne_m
  unfold OMA.S_mo_508837.g uTerm
  rw [h2k, factorial_mul_choose_two_mul k hk]
  have hnum : Real.Gamma ((k : ℝ) + ε + 1) * Real.Gamma ((k : ℝ) - ε + 1) =
      ((k : ℝ) ^ 2 - ε ^ 2) * (((k - 1).factorial : ℝ) ^ 2) *
        (∏ j ∈ Finset.Ico 1 k, (1 - ε ^ 2 / (j : ℝ) ^ 2)) *
        (Real.pi * ε / Real.sin (Real.pi * ε)) := by
    calc Real.Gamma ((k : ℝ) + ε + 1) * Real.Gamma ((k : ℝ) - ε + 1)
        = (((k : ℝ) + ε) * ((k : ℝ) - ε)) *
          ((∏ j ∈ Finset.Ico 1 k, ((j : ℝ) + ε)) * (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) - ε))) *
          (Real.Gamma (1 + ε) * Real.Gamma (1 - ε)) := by rw [hgp, hgm]; ring
      _ = ((k : ℝ) ^ 2 - ε ^ 2) * (((k - 1).factorial : ℝ) ^ 2) *
          (∏ j ∈ Finset.Ico 1 k, (1 - ε ^ 2 / (j : ℝ) ^ 2)) *
          (Real.pi * ε / Real.sin (Real.pi * ε)) := by rw [hprod, hrefl]; ring
  rw [one_div, mul_div_assoc', inv_div, hnum]
  have hsq : ((k : ℝ) + ε) ^ 2 * ((k : ℝ) - ε) ^ 2 = ((k : ℝ) ^ 2 - ε ^ 2) ^ 2 := by ring
  rw [hsq]
  field_simp [hfac_ne, hch_ne, hk_ne, hdiff_ne]

/-! ### Part 2: Identity (A) — `∑_{k ≥ 1} uTerm k ε / k² = (1 - cos(π ε / 3)) / ε²` -/

private noncomputable def aCoeff (ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -(ε ^ 2) * (4 : ℝ) ^ (k + 1) * uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2)

private lemma aCoeff_succ (ε : ℝ) (k : ℕ) :
    ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * aCoeff ε (k + 1) =
      4 * ((k : ℝ) ^ 2 - ε ^ 2) * aCoeff ε k := by
  cases k with
  | zero =>
      simp only [aCoeff, uTerm, Finset.Ico_self, Finset.prod_empty, Nat.choose_succ_succ,
        Nat.choose_zero_right, Nat.choose_self]
      norm_num; ring
  | succ m =>
      simp only [aCoeff, uTerm]
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [Finset.prod_Ico_succ_top hm1]
      have hch : (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) * ((m + 2 : ℝ) ^ 2) =
          ((2 * m + 4 : ℝ) * (2 * m + 3 : ℝ)) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by
        have hnat : Nat.choose (2 * (m + 2)) (m + 2) * (m + 2) ^ 2 =
            (2 * m + 4) * (2 * m + 3) * Nat.choose (2 * (m + 1)) (m + 1) := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 2 ≤ 2 * (m + 2))
          have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * (m + 1))
          have hs1 : 2 * (m + 2) - (m + 2) = m + 2 := by omega
          have hs2 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
          rw [hs1] at h1; rw [hs2] at h2
          have hf1 : (2 * (m + 2)).factorial = (2 * m + 4) * (2 * m + 3) * (2 * (m + 1)).factorial := by
            have : 2 * (m + 2) = (2 * (m + 1) + 1) + 1 := by omega
            rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
          have hf2 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
          have hpos : 0 < (m + 1).factorial * (m + 1).factorial := by positivity
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc Nat.choose (2 * (m + 2)) (m + 2) * (m + 2) ^ 2 * ((m + 1).factorial * (m + 1).factorial)
              = Nat.choose (2 * (m + 2)) (m + 2) * ((m + 2) * (m + 1).factorial) *
                  ((m + 2) * (m + 1).factorial) := by ring
            _ = (2 * (m + 2)).factorial := by rw [← hf2]; exact h1
            _ = (2 * m + 4) * (2 * m + 3) * (2 * (m + 1)).factorial := hf1
            _ = (2 * m + 4) * (2 * m + 3) *
                  (Nat.choose (2 * (m + 1)) (m + 1) * (m + 1).factorial * (m + 1).factorial) := by rw [← h2]
            _ = (2 * m + 4) * (2 * m + 3) * Nat.choose (2 * (m + 1)) (m + 1) *
                  ((m + 1).factorial * (m + 1).factorial) := by ring
        exact_mod_cast hnat
      have hc1 : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ≠ 0 := ne_of_gt (choose_two_mul_pos (m + 1))
      have hc2 : (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) ≠ 0 := ne_of_gt (choose_two_mul_pos (m + 2))
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2m4 : (2 * ((m + 1 : ℕ) : ℝ) + 2) = (2 * m + 4 : ℝ) := by push_cast; ring
      have h2m3 : (2 * ((m + 1 : ℕ) : ℝ) + 1) = (2 * m + 3 : ℝ) := by push_cast; ring
      have hch' : (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) =
          ((2 * m + 4 : ℝ) * (2 * m + 3 : ℝ)) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / ((m + 2 : ℝ) ^ 2) := by
        rw [eq_div_iff (by positivity : ((m + 2 : ℝ) ^ 2) ≠ 0)]; exact hch
      rw [h2m4, h2m3, hch']
      have h2m4_ne : (2 * m + 4 : ℝ) ≠ 0 := by positivity
      have h2m3_ne : (2 * m + 3 : ℝ) ≠ 0 := by positivity
      have hpow : (4 : ℝ) ^ (m + 2) = 4 * (4 : ℝ) ^ (m + 1) := by ring
      rw [hpow]
      push_cast
      field_simp [hc1, h2m4_ne, h2m3_ne]
      ring

private lemma abs_prod_Ico_le_one {k : ℕ} {ε : ℝ} (hε1 : |ε| ≤ 1) :
    |∏ j ∈ Finset.Ico 1 k, (1 - ε ^ 2 / (j : ℝ) ^ 2)| ≤ 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_le_one
  · intro j _; exact abs_nonneg _
  · intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hε2 : 0 ≤ ε ^ 2 ∧ ε ^ 2 ≤ 1 := ⟨sq_nonneg ε, by nlinarith [abs_le.mp hε1]⟩
    have hdiv : 0 ≤ ε ^ 2 / (j : ℝ) ^ 2 ∧ ε ^ 2 / (j : ℝ) ^ 2 ≤ 1 := by
      refine ⟨div_nonneg hε2.1 (sq_nonneg _), ?_⟩
      rw [div_le_one (by positivity)]
      nlinarith
    rw [abs_le]; constructor <;> linarith

private lemma abs_aCoeff_le {ε : ℝ} (hε1 : |ε| ≤ 1) (k : ℕ) :
    |aCoeff ε k| ≤ 3 := by
  cases k with
  | zero => simp [aCoeff]
  | succ m =>
      simp only [aCoeff, uTerm]
      have hε2 : ε ^ 2 ≤ 1 := by nlinarith [abs_le.mp hε1]
      have hp := abs_prod_Ico_le_one (k := m + 1) hε1
      have hch := choose_two_mul_ge_four_pow_div (m + 1)
      have hch_pos := choose_two_mul_pos (m + 1)
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hrat : (4 : ℝ) ^ (m + 1) / ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m + 1 : ℝ) ^ 2)) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        have hlin : ((2 * (m + 1) + 1 : ℕ) : ℝ) ≤ 3 * ((m + 1 : ℝ) ^ 2) := by
          push_cast; nlinarith
        nlinarith
      calc |-(ε ^ 2) * (4 : ℝ) ^ (m + 1) *
              ((∏ j ∈ Finset.Ico 1 (m + 1), (1 - ε ^ 2 / (j : ℝ) ^ 2)) / (Nat.choose (2 * (m + 1)) (m + 1) : ℝ)) /
              ((m + 1 : ℝ) ^ 2)|
          = (ε ^ 2) * |∏ j ∈ Finset.Ico 1 (m + 1), (1 - ε ^ 2 / (j : ℝ) ^ 2)| *
              ((4 : ℝ) ^ (m + 1) / ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) * ((m + 1 : ℝ) ^ 2))) := by
            rw [abs_div, abs_mul, abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg ε),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (m + 1)),
              abs_of_pos hch_pos, abs_of_nonneg (sq_nonneg ((m : ℝ) + 1))]
            have hm1_ne : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            field_simp [ne_of_gt hch_pos, hm1_ne]
        _ ≤ 1 * 1 * 3 := by
            gcongr
        _ = 3 := by ring

private lemma summable_poly_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (p : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) ^ p) * r ^ k) := by
  let q : ℝ := (r + 1) / 2
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hbig : ∀ᶠ k : ℕ in atTop, ((k : ℝ) ^ p) * r ^ k ≤ q ^ k := by
    by_cases hr_zero : r = 0
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [hr_zero, zero_pow (by omega : k ≠ 0), mul_zero]
      positivity
    · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      have hratio : r / q < 1 := (div_lt_one hq0).mpr (by dsimp only [q]; linarith)
      have htend : Tendsto (fun k : ℕ => ((k : ℝ) ^ p) * (r / q) ^ k) atTop (nhds 0) := by
        simpa [div_pow] using tendsto_pow_const_mul_const_pow_of_lt_one p (div_nonneg hr0 (le_of_lt hq0)) hratio
      filter_upwards [htend.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with k hk
      have h1 : ((k : ℝ) ^ p) * (r / q) ^ k ≤ 1 := le_of_lt hk
      rw [div_pow] at h1
      have hqkp : 0 < q ^ k := pow_pos hq0 k
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hqkp)
      have h3 : ((k : ℝ) ^ p) * (r ^ k / q ^ k) * q ^ k = ((k : ℝ) ^ p) * r ^ k := by
        field_simp [ne_of_gt hqkp]
      linarith
  exact Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one (le_of_lt hq0) hq1)
    (by filter_upwards [hbig] with k hk; rwa [Real.norm_of_nonneg (by positivity)])

lemma hasSum_u_div_sq {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| < 1) :
    HasSum (fun k : ℕ => uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2))
      ((1 - Real.cos (Real.pi * ε / 3)) / ε ^ 2) := by
  have hεle : |ε| ≤ 1 := le_of_lt hε1
  set R : ℝ := 3 / 4
  have hR2_lt : R ^ 2 < 1 := by norm_num [R]
  have hR2_nn : 0 ≤ R ^ 2 := by positivity
  -- Power series F(t) = ∑' k, aCoeff ε k * t^(2k), F1(t), F2(t) on (-3/4, 3/4)
  let f : ℕ → ℝ → ℝ := fun k t => aCoeff ε k * t ^ (2 * k)
  let f1 : ℕ → ℝ → ℝ := fun k t => aCoeff ε k * (2 * k : ℝ) * t ^ (2 * k - 1)
  let f2 : ℕ → ℝ → ℝ := fun k t => aCoeff ε k * ((2 * k : ℝ) * (2 * k - 1 : ℝ)) * t ^ (2 * k - 2)
  have hf_sum : ∀ t ∈ Set.Ioo (-R) R, Summable (fun k => f k t) := by
    intro t ht
    apply Summable.of_norm_bounded (g := fun k => 3 * (R ^ 2) ^ k)
    · exact (summable_geometric_of_lt_one hR2_nn hR2_lt).mul_left 3
    · intro k
      simp only [f, Real.norm_eq_abs, abs_mul, abs_pow]
      have ht_le : |t| ≤ R := le_of_lt (abs_lt.mpr ht)
      calc |aCoeff ε k| * |t| ^ (2 * k)
          ≤ 3 * R ^ (2 * k) := mul_le_mul (abs_aCoeff_le hεle k) (pow_le_pow_left₀ (abs_nonneg t) ht_le _)
            (by positivity) (by norm_num)
        _ = 3 * (R ^ 2) ^ k := by rw [pow_mul]
  have hf1_bound : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-R) R, ‖f1 k t‖ ≤ 6 * (k : ℝ) * (R ^ 2) ^ (k - 1) := by
    intro k t ht
    cases k with
    | zero => simp [f1]
    | succ m =>
        simp only [f1, Real.norm_eq_abs, abs_mul, abs_pow]
        have ht_le : |t| ≤ R := le_of_lt (abs_lt.mpr ht)
        have h2m : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h2m]
        have hpow : |t| ^ (2 * m + 1) ≤ (R ^ 2) ^ m := by
          have h1 : |t| ^ (2 * m + 1) ≤ R ^ (2 * m + 1) := pow_le_pow_left₀ (abs_nonneg t) ht_le _
          have h2 : R ^ (2 * m + 1) ≤ R ^ (2 * m) := by
            rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ R by norm_num [R]) (2 * m), show R ≤ 1 by norm_num [R]]
          rw [pow_mul] at h2; linarith
        rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
          abs_of_nonneg (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity), Nat.add_sub_cancel]
        have h1 : |aCoeff ε (m + 1)| * (2 * ((m + 1 : ℕ) : ℝ)) * |t| ^ (2 * m + 1) ≤
            3 * (2 * ((m + 1 : ℕ) : ℝ)) * (R ^ 2) ^ m := by
          have hmul1 : |aCoeff ε (m + 1)| * (2 * ((m + 1 : ℕ) : ℝ)) ≤ 3 * (2 * ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (abs_aCoeff_le hεle _) (by positivity)
          exact mul_le_mul hmul1 hpow (by positivity) (by positivity)
        linarith
  have hf2_bound : ∀ k : ℕ, ∀ t ∈ Set.Ioo (-R) R, ‖f2 k t‖ ≤ 12 * ((k : ℝ) ^ 2) * (R ^ 2) ^ (k - 1) := by
    intro k t ht
    cases k with
    | zero => simp [f2]
    | succ m =>
        simp only [f2, Real.norm_eq_abs, abs_mul, abs_pow]
        have ht_le : |t| ≤ R := le_of_lt (abs_lt.mpr ht)
        have h2m : 2 * (m + 1) - 2 = 2 * m := by omega
        rw [h2m]
        have hpow : |t| ^ (2 * m) ≤ (R ^ 2) ^ m := by
          rw [← pow_mul]; exact pow_le_pow_left₀ (abs_nonneg t) ht_le _
        have h2m1_nn : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hprod_le : |2| * |((m + 1 : ℕ) : ℝ)| * |2 * ((m + 1 : ℕ) : ℝ) - 1| ≤ 4 * (((m + 1 : ℕ) : ℝ) ^ 2) := by
          rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
            abs_of_nonneg (show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity), abs_of_nonneg h2m1_nn]
          nlinarith
        rw [Nat.add_sub_cancel]
        have h1 : |aCoeff ε (m + 1)| * (|2| * |((m + 1 : ℕ) : ℝ)| * |2 * ((m + 1 : ℕ) : ℝ) - 1|) * |t| ^ (2 * m) ≤
            3 * (4 * (((m + 1 : ℕ) : ℝ) ^ 2)) * (R ^ 2) ^ m := by
          have hmul1 := mul_le_mul (abs_aCoeff_le hεle (m + 1)) hprod_le (by positivity) (by norm_num)
          exact mul_le_mul hmul1 hpow (by positivity) (by positivity)
        linarith
  have hu1_sum : Summable (fun k : ℕ => 6 * (k : ℝ) * (R ^ 2) ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    have h := (summable_poly_geom hR2_nn hR2_lt 1).mul_left 6
    have h0 := (summable_geometric_of_lt_one hR2_nn hR2_lt).mul_left 6
    have heq : (fun k : ℕ => 6 * ((k + 1 : ℕ) : ℝ) * (R ^ 2) ^ (k + 1 - 1)) =
        fun k : ℕ => 6 * ((k : ℝ) ^ 1 * (R ^ 2) ^ k) + 6 * (R ^ 2) ^ k := by
      ext k; simp only [Nat.add_sub_cancel, pow_one, Nat.cast_add, Nat.cast_one]; ring
    rw [heq]; exact h.add h0
  have hu2_sum : Summable (fun k : ℕ => 12 * ((k : ℝ) ^ 2) * (R ^ 2) ^ (k - 1)) := by
    rw [← summable_nat_add_iff 1]
    have h2 := (summable_poly_geom hR2_nn hR2_lt 2).mul_left 12
    have h1 := (summable_poly_geom hR2_nn hR2_lt 1).mul_left 24
    have h0 := (summable_geometric_of_lt_one hR2_nn hR2_lt).mul_left 12
    have heq : (fun k : ℕ => 12 * (((k + 1 : ℕ) : ℝ) ^ 2) * (R ^ 2) ^ (k + 1 - 1)) =
        fun k : ℕ => (12 * ((k : ℝ) ^ 2 * (R ^ 2) ^ k) + 24 * ((k : ℝ) ^ 1 * (R ^ 2) ^ k)) + 12 * (R ^ 2) ^ k := by
      ext k; simp only [Nat.add_sub_cancel, pow_one, Nat.cast_add, Nat.cast_one]; ring
    rw [heq]; exact (h2.add h1).add h0
  have hf1_deriv : ∀ k t, HasDerivAt (f k) (f1 k t) t := by
    intro k t
    cases k with
    | zero =>
        have hf0 : f 0 = fun _ => aCoeff ε 0 := by ext x; simp [f]
        have hf10 : f1 0 t = 0 := by simp [f1]
        rw [hf0, hf10]; exact hasDerivAt_const t (aCoeff ε 0)
    | succ m =>
        have h := (hasDerivAt_pow (2 * (m + 1)) t).const_mul (aCoeff ε (m + 1))
        have hd : aCoeff ε (m + 1) * (((2 * (m + 1) : ℕ) : ℝ) * t ^ (2 * (m + 1) - 1)) = f1 (m + 1) t := by
          simp only [f1]; push_cast; ring
        rw [hd] at h
        exact h
  have hf2_deriv : ∀ k t, HasDerivAt (f1 k) (f2 k t) t := by
    intro k t
    cases k with
    | zero =>
        have hf10 : f1 0 = fun _ => (0 : ℝ) := by ext x; simp [f1]
        have hf20 : f2 0 t = 0 := by simp [f2]
        rw [hf10, hf20]; exact hasDerivAt_const t (0 : ℝ)
    | succ m =>
        have h := (hasDerivAt_pow (2 * (m + 1) - 1) t).const_mul (aCoeff ε (m + 1) * (2 * ((m + 1 : ℕ) : ℝ)))
        have hd : aCoeff ε (m + 1) * (2 * ((m + 1 : ℕ) : ℝ)) *
            (((2 * (m + 1) - 1 : ℕ) : ℝ) * t ^ (2 * (m + 1) - 1 - 1)) = f2 (m + 1) t := by
          simp only [f2]
          have hsub : 2 * (m + 1) - 1 - 1 = 2 * (m + 1) - 2 := by omega
          have hcast : ((2 * (m + 1) - 1 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) - 1 := by
            have : 1 ≤ 2 * (m + 1) := by omega
            rw [Nat.cast_sub this]; push_cast; ring
          rw [hsub, hcast]; ring
        rw [hd] at h
        exact h
  let F : ℝ → ℝ := fun t => ∑' k, f k t
  let F1 : ℝ → ℝ := fun t => ∑' k, f1 k t
  let F2 : ℝ → ℝ := fun t => ∑' k, f2 k t
  have hF_deriv : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt F (F1 t) t := by
    intro t ht
    exact hasDerivAt_tsum_of_isPreconnected hu1_sum isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => hf1_deriv k y) hf1_bound (by norm_num [R]) (hf_sum 0 (by norm_num [R])) ht
  have hF1_sum0 : Summable (fun k => f1 k 0) :=
    Summable.of_norm_bounded hu1_sum (fun k => hf1_bound k 0 (by norm_num [R]))
  have hF1_deriv : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt F1 (F2 t) t := by
    intro t ht
    exact hasDerivAt_tsum_of_isPreconnected hu2_sum isOpen_Ioo isPreconnected_Ioo
      (fun k y _ => hf2_deriv k y) hf2_bound (by norm_num [R]) hF1_sum0 ht
  -- ODE: (1 - t^2) F2(t) - t F1(t) + 4 ε^2 F(t) = 0 on (-R, R)
  have hODE : ∀ t ∈ Set.Ioo (-R) R, (1 - t ^ 2) * F2 t - t * F1 t + 4 * ε ^ 2 * F t = 0 := by
    intro t ht
    have hsf := hf_sum t ht
    have hsf1 : Summable (fun k => f1 k t) := Summable.of_norm_bounded hu1_sum (fun k => hf1_bound k t ht)
    have hsf2 : Summable (fun k => f2 k t) := Summable.of_norm_bounded hu2_sum (fun k => hf2_bound k t ht)
    have hF2_shift : F2 t = ∑' k, f2 (k + 1) t := by
      dsimp only [F2]
      rw [hsf2.tsum_eq_zero_add]
      simp [f2]
    have hsf2_shift : Summable (fun k => f2 (k + 1) t) :=
      (summable_nat_add_iff (f := fun k => f2 k t) 1).mpr hsf2
    have hterm_eq : ∀ k : ℕ,
        f2 (k + 1) t - t ^ 2 * f2 k t - t * f1 k t + 4 * ε ^ 2 * f k t = 0 := by
      intro k
      cases k with
      | zero =>
          simp only [f, f1, f2, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_sub]
          have h0 : aCoeff ε 1 = -2 * ε ^ 2 := by
            have h := aCoeff_succ ε 0
            have h00 : aCoeff ε 0 = 1 := rfl
            rw [h00] at h
            norm_num at h
            linarith
          rw [h0, aCoeff]; norm_num; ring
      | succ m =>
          simp only [f, f1, f2]
          have hsub1 : 2 * (m + 2) - 2 = 2 * (m + 1) := by omega
          have hsub2 : 2 * (m + 1) - 2 = 2 * m := by omega
          have hsub3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
          rw [hsub1, hsub2, hsub3]
          have hpow1 : t ^ 2 * t ^ (2 * m) = t ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1; omega
          have hpow2 : t * t ^ (2 * m + 1) = t ^ (2 * (m + 1)) := (pow_succ' t (2 * m + 1)).symm
          have hcoeff : ((2 * ((m + 2 : ℕ) : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) * aCoeff ε (m + 2) =
              4 * (((m + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2) * aCoeff ε (m + 1) := by
            have h1 : (2 * ((m + 2 : ℕ) : ℝ)) = 2 * ((m + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
            have h2 : (2 * ((m + 2 : ℕ) : ℝ) - 1) = 2 * ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [h2, h1]; exact aCoeff_succ ε (m + 1)
          have hlhs : aCoeff ε (m + 2) * (2 * ((m + 2 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) * t ^ (2 * (m + 1)) -
              t ^ 2 * (aCoeff ε (m + 1) * (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1)) * t ^ (2 * m)) -
              t * (aCoeff ε (m + 1) * (2 * ((m + 1 : ℕ) : ℝ)) * t ^ (2 * m + 1)) +
              4 * ε ^ 2 * (aCoeff ε (m + 1) * t ^ (2 * (m + 1))) =
              (((2 * ((m + 2 : ℕ) : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) * aCoeff ε (m + 2) -
                4 * (((m + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2) * aCoeff ε (m + 1)) * t ^ (2 * (m + 1)) := by
            calc _ = ((2 * ((m + 2 : ℕ) : ℝ)) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) * aCoeff ε (m + 2) * t ^ (2 * (m + 1)) -
                    aCoeff ε (m + 1) * (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1)) * (t ^ 2 * t ^ (2 * m)) -
                    aCoeff ε (m + 1) * (2 * ((m + 1 : ℕ) : ℝ)) * (t * t ^ (2 * m + 1)) +
                    4 * ε ^ 2 * aCoeff ε (m + 1) * t ^ (2 * (m + 1)) := by ring
              _ = _ := by rw [hpow1, hpow2]; ring
          rw [hlhs, hcoeff, sub_self, zero_mul]
    have hcomb : (1 - t ^ 2) * F2 t - t * F1 t + 4 * ε ^ 2 * F t =
        (∑' k, f2 (k + 1) t) - (∑' k, t ^ 2 * f2 k t) - (∑' k, t * f1 k t) + (∑' k, 4 * ε ^ 2 * f k t) := by
      rw [sub_mul, one_mul]
      nth_rw 1 [hF2_shift]
      dsimp only [F, F1, F2]
      rw [tsum_mul_left, tsum_mul_left, tsum_mul_left]
    rw [hcomb]
    have hs1 := hsf2.mul_left (t ^ 2)
    have hs2 := hsf1.mul_left t
    have hs3 := hsf.mul_left (4 * ε ^ 2)
    have h4 : (∑' k, f2 (k + 1) t) - (∑' k, t ^ 2 * f2 k t) - (∑' k, t * f1 k t) + (∑' k, 4 * ε ^ 2 * f k t) =
        ∑' k, (f2 (k + 1) t - t ^ 2 * f2 k t - t * f1 k t + 4 * ε ^ 2 * f k t) := by
      rw [← hsf2_shift.tsum_sub hs1, ← (hsf2_shift.sub hs1).tsum_sub hs2,
        ← ((hsf2_shift.sub hs1).sub hs2).tsum_add hs3]
    rw [h4]; simp [hterm_eq]
  -- Initial conditions F(0) = 1, F1(0) = 0
  have hF0 : F 0 = 1 := by
    dsimp only [F]
    rw [tsum_eq_single 0]
    · simp [f, aCoeff]
    · intro k hk; simp [f, zero_pow (by omega : 2 * k ≠ 0)]
  have hF10 : F1 0 = 0 := by
    dsimp only [F1]
    have h0 : (fun k => f1 k 0) = fun _ => 0 := by
      ext k; cases k with
      | zero => simp [f1]
      | succ m => simp [f1, zero_pow (by omega : 2 * (m + 1) - 1 ≠ 0)]
    rw [h0, tsum_zero]
  -- Energy argument on w(θ) = F(sin θ) - cos(2 ε θ) for θ ∈ [0, π/6]
  let w : ℝ → ℝ := fun θ => F (Real.sin θ) - Real.cos (2 * ε * θ)
  let w' : ℝ → ℝ := fun θ => F1 (Real.sin θ) * Real.cos θ + 2 * ε * Real.sin (2 * ε * θ)
  have hsin_mem : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6), Real.sin θ ∈ Set.Ioo (-R) R := by
    intro θ hθ
    have h1 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have h2 : Real.sin θ ≤ 1 / 2 := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos])
        (by linarith [Real.pi_pos]) hθ.2
    constructor <;> norm_num [R] <;> linarith
  have hw_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6), HasDerivAt w (w' θ) θ := by
    intro θ hθ
    have h1 := (hF_deriv (Real.sin θ) (hsin_mem θ hθ)).comp θ (Real.hasDerivAt_sin θ)
    have h2 := (Real.hasDerivAt_cos (2 * ε * θ)).comp θ ((hasDerivAt_id θ).const_mul (2 * ε))
    have hd : F1 (Real.sin θ) * Real.cos θ - -(Real.sin (2 * ε * θ)) * (2 * ε * 1) = w' θ := by
      dsimp only [w']; ring
    have hsub := h1.sub h2
    rw [hd] at hsub
    exact hsub
  have hw'_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6), HasDerivAt w' (-4 * ε ^ 2 * w θ) θ := by
    intro θ hθ
    have h1 := ((hF1_deriv (Real.sin θ) (hsin_mem θ hθ)).comp θ (Real.hasDerivAt_sin θ)).mul (Real.hasDerivAt_cos θ)
    have h2 := ((Real.hasDerivAt_sin (2 * ε * θ)).comp θ ((hasDerivAt_id θ).const_mul (2 * ε))).const_mul (2 * ε)
    have hode := hODE (Real.sin θ) (hsin_mem θ hθ)
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := Real.cos_sq' θ
    have hadd := h1.add h2
    have hd : F2 (Real.sin θ) * Real.cos θ * Real.cos θ + (F1 ∘ Real.sin) θ * -(Real.sin θ) +
        2 * ε * (Real.cos (2 * ε * θ) * (2 * ε * 1)) = -4 * ε ^ 2 * w θ := by
      dsimp only [w, Function.comp_apply]
      have hcos2 : F2 (Real.sin θ) * Real.cos θ * Real.cos θ = (1 - Real.sin θ ^ 2) * F2 (Real.sin θ) := by
        rw [mul_assoc, ← sq, hcs, mul_comm]
      rw [hcos2]
      linarith [hode]
    rw [hd] at hadd
    exact hadd
  let E : ℝ → ℝ := fun θ => w' θ ^ 2 + 4 * ε ^ 2 * w θ ^ 2
  have hE_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 6), HasDerivAt E 0 θ := by
    intro θ hθ
    have h1 := (hw'_deriv θ hθ).pow 2
    have h2 := ((hw_deriv θ hθ).pow 2).const_mul (4 * ε ^ 2)
    have hadd := h1.add h2
    have hd : ((2 : ℕ) : ℝ) * w' θ ^ (2 - 1) * (-4 * ε ^ 2 * w θ) +
        4 * ε ^ 2 * (((2 : ℕ) : ℝ) * w θ ^ (2 - 1) * w' θ) = 0 := by
      norm_num; ring
    rw [hd] at hadd
    exact hadd
  have hE_const : E (Real.pi / 6) = E 0 := by
    have hc : ContinuousOn E (Set.Icc 0 (Real.pi / 6)) := fun θ hθ => (hE_deriv θ hθ).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc0⟩ := exists_hasDerivAt_eq_slope E (fun _ => (0 : ℝ))
      (by positivity : (0 : ℝ) < Real.pi / 6) hc
      (fun θ hθ => hE_deriv θ ⟨le_of_lt hθ.1, le_of_lt hθ.2⟩)
    have hden : Real.pi / 6 - 0 ≠ 0 := by rw [sub_zero]; positivity
    have hnum : E (Real.pi / 6) - E 0 = 0 := (div_eq_zero_iff.mp hc0.symm).resolve_right hden
    linarith
  have hE0 : E 0 = 0 := by simp [E, w, w', hF0, hF10]
  have hw_pi6 : w (Real.pi / 6) = 0 := by
    have hEp : E (Real.pi / 6) = 0 := hE_const.trans hE0
    have h1 : 0 ≤ w' (Real.pi / 6) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 4 * ε ^ 2 * w (Real.pi / 6) ^ 2 := by positivity
    have h3 : 4 * ε ^ 2 * w (Real.pi / 6) ^ 2 = 0 := by linarith [hEp]
    have h4 : 4 * ε ^ 2 ≠ 0 := by positivity
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h3).resolve_left h4)
  have hF_half : F (1 / 2) = Real.cos (Real.pi * ε / 3) := by
    have : w (Real.pi / 6) = F (1 / 2) - Real.cos (Real.pi * ε / 3) := by
      simp only [w, Real.sin_pi_div_six]; congr 2; ring
    linarith
  have hsum_half := (hf_sum (1 / 2) (by norm_num [R])).hasSum
  have hsum_shift : HasSum (fun k : ℕ => f (k + 1) (1 / 2)) (F (1 / 2) - f 0 (1 / 2)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum_half
    simpa [F] using h1
  have hf_half_eq : ∀ k : ℕ, f (k + 1) (1 / 2) = -(ε ^ 2) * (uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2)) := by
    intro k
    simp only [f, aCoeff]
    have hpow : (4 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (2 * (k + 1)) = 1 := by
      rw [pow_mul, ← mul_pow]; norm_num
    calc -(ε ^ 2) * (4 : ℝ) ^ (k + 1) * uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (2 * (k + 1))
        = -(ε ^ 2) * ((4 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (2 * (k + 1))) * (uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2)) := by ring
      _ = -(ε ^ 2) * (uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2)) := by rw [hpow, mul_one]
  simp_rw [hf_half_eq] at hsum_shift
  have hval : F (1 / 2) - f 0 (1 / 2) = -(ε ^ 2) * ((1 - Real.cos (Real.pi * ε / 3)) / ε ^ 2) := by
    rw [hF_half]; simp only [f, aCoeff]
    field_simp [hε0]; ring
  rw [hval] at hsum_shift
  exact (hasSum_mul_left_iff (neg_ne_zero.mpr (pow_ne_zero 2 hε0))).mp hsum_shift

/-! ### Part 3: Identity (B1) — Leshchiner / Borwein–Bradley exact telescoping -/

private noncomputable def cTerm (ε : ℝ) (n k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (n - 1 + k) / ((n : ℝ) ^ 2 - ε ^ 2)) *
    ∏ j ∈ Finset.Ico 1 (k + 1), (((j : ℝ) ^ 2 - ε ^ 2) / ((n : ℝ) ^ 2 - (j : ℝ) ^ 2))

private noncomputable def dTerm (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + k) / (2 * ∏ i ∈ Finset.range (2 * k), ((n - k + i : ℕ) : ℝ))

private lemma cTerm_sub {ε : ℝ} {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hε : |ε| < 1) :
    cTerm ε n (k - 1) - cTerm ε n k =
      (-1 : ℝ) ^ (n + k) * (∏ j ∈ Finset.Ico 1 k, ((j : ℝ) ^ 2 - ε ^ 2)) /
        (∏ j ∈ Finset.Ico 1 (k + 1), ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) := by
  have hsub_eq : k - 1 + 1 = k := by omega
  have h1k : 1 ≤ k := hk
  have hn_ne : (n : ℝ) ^ 2 - ε ^ 2 ≠ 0 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [abs_lt.mp hε]
  have hnk_ne : (n : ℝ) ^ 2 - (k : ℝ) ^ 2 ≠ 0 := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    nlinarith
  unfold cTerm
  rw [hsub_eq, Finset.prod_Ico_succ_top h1k]
  have hpow1 : (-1 : ℝ) ^ (n - 1 + (k - 1)) = (-1 : ℝ) ^ (n + k) := by
    have : n - 1 + (k - 1) + 2 = n + k := by omega
    calc (-1 : ℝ) ^ (n - 1 + (k - 1)) = (-1 : ℝ) ^ (n - 1 + (k - 1)) * (-1 : ℝ) ^ 2 := by norm_num
      _ = (-1 : ℝ) ^ (n - 1 + (k - 1) + 2) := (pow_add _ _ _).symm
      _ = (-1 : ℝ) ^ (n + k) := by rw [this]
  have hpow2 : (-1 : ℝ) ^ (n - 1 + k) = -((-1 : ℝ) ^ (n + k)) := by
    have : n - 1 + k + 1 = n + k := by omega
    calc (-1 : ℝ) ^ (n - 1 + k) = -((-1 : ℝ) ^ (n - 1 + k) * (-1 : ℝ)) := by ring
      _ = -((-1 : ℝ) ^ (n - 1 + k + 1)) := by rw [pow_succ]
      _ = -((-1 : ℝ) ^ (n + k)) := by rw [this]
  rw [hpow1, hpow2, Finset.prod_div_distrib, Finset.prod_Ico_succ_top h1k]
  field_simp [hn_ne, hnk_ne]
  ring

private lemma prod_range_two_mul_eq {n k : ℕ} (_hk : 1 ≤ k) (hkn : k < n) :
    (∏ i ∈ Finset.range (2 * k), ((n - k + i : ℕ) : ℝ)) * ((n + k : ℕ) : ℝ) =
      (n : ℝ) * ∏ j ∈ Finset.Ico 1 (k + 1), ((n : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
  -- Both sides equal ∏_{m = n - k}^{n + k} m as a product of 2k+1 consecutive integers!
  have hlhs : (∏ i ∈ Finset.range (2 * k), ((n - k + i : ℕ) : ℝ)) * ((n + k : ℕ) : ℝ) =
      ∏ i ∈ Finset.range (2 * k + 1), ((n - k + i : ℕ) : ℝ) := by
    have hnk : n - k + 2 * k = n + k := by omega
    rw [Finset.prod_range_succ, hnk]
  rw [hlhs]
  -- Induct on k from 1 to n - 1
  clear _hk hlhs
  induction k with
  | zero => simp
  | succ m ih =>
      have hmn : m < n := by omega
      have hstep : ∏ i ∈ Finset.range (2 * (m + 1) + 1), ((n - (m + 1) + i : ℕ) : ℝ) =
          ((n - (m + 1) : ℕ) : ℝ) * (∏ i ∈ Finset.range (2 * m + 1), ((n - m + i : ℕ) : ℝ)) *
            ((n + (m + 1) : ℕ) : ℝ) := by
        have hlen : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
        rw [hlen, Finset.prod_range_succ, Finset.prod_range_succ']
        have h1 : n - (m + 1) + 0 = n - (m + 1) := by omega
        have h2 : n - (m + 1) + ((2 * m + 1) + 1) = n + (m + 1) := by omega
        rw [h1, h2]
        have hcongr : ∏ i ∈ Finset.range (2 * m + 1), ((n - (m + 1) + (i + 1) : ℕ) : ℝ) =
            ∏ i ∈ Finset.range (2 * m + 1), ((n - m + i : ℕ) : ℝ) := by
          apply Finset.prod_congr rfl; intro i _; congr 1; omega
        rw [hcongr]; ring
      rw [hstep, ih hmn, Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]
      have hcast1 : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : m + 1 ≤ n)]
      have hcast2 : ((n + (m + 1) : ℕ) : ℝ) = (n : ℝ) + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast1, hcast2]; ring

private lemma dTerm_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    dTerm n k - dTerm (n + 1) k =
      (-1 : ℝ) ^ (n + k) / (∏ j ∈ Finset.Ico 1 (k + 1), ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)) := by
  unfold dTerm
  have hpow : (-1 : ℝ) ^ (n + 1 + k) = -((-1 : ℝ) ^ (n + k)) := by
    have : n + 1 + k = (n + k) + 1 := by omega
    rw [this, pow_succ]; ring
  rw [hpow]
  set P1 : ℝ := ∏ i ∈ Finset.range (2 * k), ((n - k + i : ℕ) : ℝ)
  set P2 : ℝ := ∏ i ∈ Finset.range (2 * k), ((n + 1 - k + i : ℕ) : ℝ)
  set Q : ℝ := ∏ j ∈ Finset.Ico 1 (k + 1), ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)
  have hP1 : P1 * ((n + k : ℕ) : ℝ) = (n : ℝ) * Q := prod_range_two_mul_eq hk hkn
  have hP2 : ((n - k : ℕ) : ℝ) * P2 = (n : ℝ) * Q := by
    have hshift : ((n - k : ℕ) : ℝ) * P2 = ∏ i ∈ Finset.range (2 * k + 1), ((n - k + i : ℕ) : ℝ) := by
      rw [Finset.prod_range_succ']
      have h0 : n - k + 0 = n - k := by omega
      rw [h0, mul_comm]; congr 1
      apply Finset.prod_congr rfl; intro i _; congr 1; omega
    have hnk : n - k + 2 * k = n + k := by omega
    rw [hshift, ← hP1, Finset.prod_range_succ, hnk]
  have hP1_pos : 0 < P1 := Finset.prod_pos fun i _ => by exact_mod_cast (by omega : 0 < n - k + i)
  have hP2_pos : 0 < P2 := Finset.prod_pos fun i _ => by exact_mod_cast (by omega : 0 < n + 1 - k + i)
  have hQ_pos : 0 < Q := Finset.prod_pos fun j hj => by
    have hjn : (j : ℝ) < n := by exact_mod_cast (show j < n by have := (Finset.mem_Ico.mp hj).2; omega)
    nlinarith
  have hP1_ne : P1 ≠ 0 := ne_of_gt hP1_pos
  have hP2_ne : P2 ≠ 0 := ne_of_gt hP2_pos
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ_pos
  have hadd : ((n - k : ℕ) : ℝ) + ((n + k : ℕ) : ℝ) = 2 * (n : ℝ) := by
    rw [Nat.cast_sub (by omega : k ≤ n)]; push_cast; ring
  have hP12 : (P2 + P1) * Q = 2 * P1 * P2 := by
    have h1 : (n : ℝ) * Q * (P2 + P1) = (n : ℝ) * (2 * P1 * P2) := by
      calc (n : ℝ) * Q * (P2 + P1)
          = ((n : ℝ) * Q) * P2 + ((n : ℝ) * Q) * P1 := by ring
        _ = (P1 * ((n + k : ℕ) : ℝ)) * P2 + (((n - k : ℕ) : ℝ) * P2) * P1 := by
              nth_rw 1 [← hP1]; nth_rw 1 [← hP2]
        _ = (((n - k : ℕ) : ℝ) + ((n + k : ℕ) : ℝ)) * (P1 * P2) := by ring
        _ = (2 * (n : ℝ)) * (P1 * P2) := by rw [hadd]
        _ = (n : ℝ) * (2 * P1 * P2) := by ring
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    exact mul_left_cancel₀ hn_ne (by linarith)
  field_simp [hP1_ne, hP2_ne, hQ_ne]
  nlinarith [hP12]

private lemma dTerm_succ_self (k : ℕ) (_hk : 1 ≤ k) :
    dTerm (k + 1) k = -1 / (2 * ((2 * k).factorial : ℝ)) := by
  unfold dTerm
  have hpow : (-1 : ℝ) ^ (k + 1 + k) = -1 := by
    have : k + 1 + k = 2 * k + 1 := by omega
    rw [this, pow_succ, pow_mul]; norm_num
  have hprod : ∏ i ∈ Finset.range (2 * k), ((k + 1 - k + i : ℕ) : ℝ) = ((2 * k).factorial : ℝ) := by
    have hnat : ∏ i ∈ Finset.range (2 * k), (k + 1 - k + i) = (2 * k).factorial := by
      have : ∀ m : ℕ, ∏ i ∈ Finset.range m, (1 + i) = m.factorial := by
        intro m; induction m with
        | zero => simp
        | succ r ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; ring
      have hcongr : ∏ i ∈ Finset.range (2 * k), (k + 1 - k + i) = ∏ i ∈ Finset.range (2 * k), (1 + i) := by
        apply Finset.prod_congr rfl; intro i _; omega
      rw [hcongr, this (2 * k)]
    exact_mod_cast hnat
  rw [hpow, hprod]

private lemma prod_Ico_k_sq_sub (k : ℕ) (hk : 1 ≤ k) :
    ∏ j ∈ Finset.Ico 1 k, ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) =
      ((2 * k).factorial : ℝ) / (2 * (k : ℝ) ^ 2) := by
  have h1 : ∏ j ∈ Finset.Ico 1 k, ((k : ℝ) ^ 2 - (j : ℝ) ^ 2) =
      (∏ j ∈ Finset.Ico 1 k, ((k - j : ℕ) : ℝ)) * (∏ j ∈ Finset.Ico 1 k, ((k + j : ℕ) : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j hj
    have hjk : j ≤ k := le_of_lt (Finset.mem_Ico.mp hj).2
    rw [Nat.cast_sub hjk]; push_cast; ring
  rw [h1]
  have hnat : (∏ j ∈ Finset.Ico 1 k, (k - j)) * (∏ j ∈ Finset.Ico 1 k, (k + j)) * (2 * k ^ 2) = (2 * k).factorial := by
    have hp1 : ∏ j ∈ Finset.Ico 1 k, (k - j) = (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m =>
          clear hk h1
          have hbij : ∏ j ∈ Finset.Ico 1 (m + 1), (m + 1 - j) = ∏ i ∈ Finset.range m, (i + 1) := by
            apply Finset.prod_bij (fun j _ => m - j)
            · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
            · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
            · intro b hb; simp only [Finset.mem_range] at hb
              exact ⟨m - b, by simp only [Finset.mem_Ico]; omega, by omega⟩
            · intro j hj; simp only [Finset.mem_Ico] at hj; omega
          rw [hbij]
          clear hbij
          simp only [Nat.add_sub_cancel]
          induction m with
          | zero => simp
          | succ r ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; ring
    have hp2 : (k.factorial) * (∏ j ∈ Finset.Ico 1 k, (k + j)) * (2 * k) = (2 * k).factorial := by
      have hfac : ∀ m : ℕ, k.factorial * ∏ i ∈ Finset.range m, (k + 1 + i) = (k + m).factorial := by
        intro m; induction m with
        | zero => simp
        | succ r ih =>
            rw [Finset.prod_range_succ, ← mul_assoc, ih]
            have : k + (r + 1) = (k + r) + 1 := by omega
            rw [this, Nat.factorial_succ]; ring
      have hrange : ∏ j ∈ Finset.Ico 1 k, (k + j) = ∏ i ∈ Finset.range (k - 1), (k + 1 + i) := by
        apply Finset.prod_bij (fun j _ => j - 1)
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro b hb; simp only [Finset.mem_range] at hb
          exact ⟨b + 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      have hstep := hfac (k - 1)
      have h2k : (k + (k - 1)) + 1 = 2 * k := by omega
      calc k.factorial * (∏ j ∈ Finset.Ico 1 k, (k + j)) * (2 * k)
          = (k.factorial * ∏ i ∈ Finset.range (k - 1), (k + 1 + i)) * (2 * k) := by rw [hrange]
        _ = (k + (k - 1)).factorial * (2 * k) := by rw [hstep]
        _ = (2 * k).factorial := by rw [← h2k, Nat.factorial_succ]; ring
    have hkf : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    calc (∏ j ∈ Finset.Ico 1 k, (k - j)) * (∏ j ∈ Finset.Ico 1 k, (k + j)) * (2 * k ^ 2)
        = (k * (k - 1).factorial) * (∏ j ∈ Finset.Ico 1 k, (k + j)) * (2 * k) := by rw [hp1]; ring
      _ = k.factorial * (∏ j ∈ Finset.Ico 1 k, (k + j)) * (2 * k) := by rw [← hkf]
      _ = (2 * k).factorial := hp2
  have hreal : (∏ j ∈ Finset.Ico 1 k, ((k - j : ℕ) : ℝ)) * (∏ j ∈ Finset.Ico 1 k, ((k + j : ℕ) : ℝ)) *
      (2 * (k : ℝ) ^ 2) = ((2 * k).factorial : ℝ) := by exact_mod_cast hnat
  rw [eq_div_iff (by positivity : (2 * (k : ℝ) ^ 2) ≠ 0)]; exact hreal

private lemma cTerm_bound {ε : ℝ} (hε : |ε| ≤ 1 / 2) {n k : ℕ} (hkn : k < n) :
    |cTerm ε n k| ≤ (1 / ((n : ℝ) ^ 2 - 1 / 4)) * (1 / (2 : ℝ) ^ k) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hε]
  have hden_pos : 0 < (n : ℝ) ^ 2 - ε ^ 2 := by nlinarith
  have hden_ge : (n : ℝ) ^ 2 - 1 / 4 ≤ (n : ℝ) ^ 2 - ε ^ 2 := by linarith
  have h14_pos : 0 < (n : ℝ) ^ 2 - 1 / 4 := by nlinarith
  unfold cTerm
  rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hden_pos, Finset.abs_prod]
  have hprod_le : ∏ j ∈ Finset.Ico 1 (k + 1), |((j : ℝ) ^ 2 - ε ^ 2) / ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)| ≤
      1 / (Nat.choose (2 * k) k : ℝ) := by
    have hle1 : ∏ j ∈ Finset.Ico 1 (k + 1), |((j : ℝ) ^ 2 - ε ^ 2) / ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)| ≤
        ∏ j ∈ Finset.Ico 1 (k + 1), ((j : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2)) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      have hjk : j ≤ k := by have := (Finset.mem_Ico.mp hj).2; omega
      have hjn : (k + 1 : ℝ) ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
      have hj_lt : (j : ℝ) < k + 1 := by exact_mod_cast (by omega : j < k + 1)
      have hnum_nn : 0 ≤ (j : ℝ) ^ 2 - ε ^ 2 := by nlinarith
      have hden1 : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 := by push_cast; nlinarith
      have hden2 : ((k + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 - (j : ℝ) ^ 2 := by push_cast; nlinarith
      rw [abs_of_nonneg (div_nonneg hnum_nn (by linarith))]
      exact div_le_div₀ (sq_nonneg _) (by nlinarith) hden1 hden2
    have heq2 : ∏ j ∈ Finset.Ico 1 (k + 1), ((j : ℝ) ^ 2 / (((k + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2)) =
        ((k + 1 : ℝ) / (2 * k + 1 : ℝ)) / (Nat.choose (2 * k) k : ℝ) := by
      rw [Finset.prod_div_distrib, prod_Ico_sq_eq_factorial_sq (k + 1) (by omega),
        prod_Ico_k_sq_sub (k + 1) (by omega)]
      simp only [Nat.add_sub_cancel]
      have hfac2 : ((2 * (k + 1)).factorial : ℝ) =
          ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * ((2 * k).factorial : ℝ) := by
        have hnat : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
        exact_mod_cast hnat
      have hch2 : ((2 * k).factorial : ℝ) = (Nat.choose (2 * k) k : ℝ) * ((k.factorial : ℝ) ^ 2) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
        have hs : 2 * k - k = k := by omega
        rw [hs] at h1
        have hnat : (2 * k).factorial = Nat.choose (2 * k) k * k.factorial ^ 2 := by rw [← h1]; ring
        exact_mod_cast hnat
      rw [hfac2, hch2]
      have hfac_ne : ((k.factorial : ℝ) ^ 2) ≠ 0 := by positivity
      have hch_ne : (Nat.choose (2 * k) k : ℝ) ≠ 0 := ne_of_gt (choose_two_mul_pos k)
      have h2k1_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hfac_ne, hch_ne, h2k1_ne, hk1_ne]
    have hfrac_le : ((k + 1 : ℝ) / (2 * k + 1 : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ∏ j ∈ Finset.Ico 1 (k + 1), |((j : ℝ) ^ 2 - ε ^ 2) / ((n : ℝ) ^ 2 - (j : ℝ) ^ 2)|
        ≤ ((k + 1 : ℝ) / (2 * k + 1 : ℝ)) / (Nat.choose (2 * k) k : ℝ) := heq2 ▸ hle1
      _ ≤ 1 / (Nat.choose (2 * k) k : ℝ) := by gcongr
  have h1 : 1 / ((n : ℝ) ^ 2 - ε ^ 2) ≤ 1 / ((n : ℝ) ^ 2 - 1 / 4) :=
    one_div_le_one_div_of_le h14_pos hden_ge
  have h2 : 1 / (Nat.choose (2 * k) k : ℝ) ≤ 1 / (2 : ℝ) ^ k :=
    one_div_le_one_div_of_le (by positivity) (choose_two_mul_ge_two_pow k)
  exact mul_le_mul h1 (hprod_le.trans h2) (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)

private lemma summable_inv_sq_sub_quarter :
    Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) := by
  have h : Summable (fun n : ℕ => (2 : ℝ) * (1 / (((n + 1 : ℕ) : ℝ) ^ 2))) := by
    have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h2).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => by
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by nlinarith
    positivity) (fun n => ?_) h
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by nlinarith
  have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ h1]
  have : 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * (((n + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) =
      2 - 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by field_simp [ne_of_gt h2]; ring
  rw [this]
  have h3 : 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  linarith

private lemma summable_cTerm_tail {ε : ℝ} (hε : |ε| ≤ 1 / 2) (k : ℕ) :
    Summable (fun m : ℕ => cTerm ε (m + k + 1) k) := by
  apply Summable.of_norm_bounded (g := fun m : ℕ => (1 / (((m + k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) * (1 / (2 : ℝ) ^ k))
  · have hshift : Summable (fun m : ℕ => 1 / (((m + k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) := by
      simpa [Nat.add_right_comm] using (summable_nat_add_iff k).mpr summable_inv_sq_sub_quarter
    exact hshift.mul_right _
  · intro m
    rw [Real.norm_eq_abs]
    exact cTerm_bound hε (by omega)

private lemma cTerm_self_pred {ε : ℝ} {k : ℕ} (hk : 1 ≤ k) (hε : |ε| < 1) :
    cTerm ε k (k - 1) =
      (2 * (k : ℝ) ^ 2 / (((k : ℝ) ^ 2 - ε ^ 2) * ((2 * k).factorial : ℝ))) *
        ∏ j ∈ Finset.Ico 1 k, ((j : ℝ) ^ 2 - ε ^ 2) := by
  unfold cTerm
  have hsub : k - 1 + 1 = k := by omega
  have hpow : (-1 : ℝ) ^ (k - 1 + (k - 1)) = 1 := by
    have : k - 1 + (k - 1) = 2 * (k - 1) := by omega
    rw [this, pow_mul]; norm_num
  rw [hsub, hpow, Finset.prod_div_distrib, prod_Ico_k_sq_sub k hk]
  have hk2 : (k : ℝ) ^ 2 - ε ^ 2 ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [abs_lt.mp hε]
  have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hk0 : (2 * (k : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [hk2, hfac, hk0]

private lemma prod_Ico_sub_sq_eq {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) :
    ∏ j ∈ Finset.Ico 1 k, ((j : ℝ) ^ 2 - ε ^ 2) =
      (((k - 1).factorial : ℝ) ^ 2) * ∏ j ∈ Finset.Ico 1 k, (1 - ε ^ 2 / (j : ℝ) ^ 2) := by
  rw [← prod_Ico_sq_eq_factorial_sq k hk, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j hj
  have hj0 : (j : ℝ) ≠ 0 := by
    have : 1 ≤ j := (Finset.mem_Ico.mp hj).1; positivity
  field_simp

private lemma single_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  rw [← Finset.mul_prod_erase s f ha]
  have hprod : 1 ≤ ∏ i ∈ s.erase a, f i :=
    Finset.one_le_prod (fun i hi => h1 i (Finset.mem_of_mem_erase hi))
  have ha_nn : 0 ≤ f a := le_trans (by norm_num) (h1 a ha)
  nlinarith

lemma hasSum_bb_eq_alt {ε : ℝ} (hε : |ε| ≤ 1 / 2) :
    HasSum
      (fun k : ℕ =>
        (3 * ((k + 1 : ℕ) : ℝ) ^ 2 + ε ^ 2) /
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) * uTerm (k + 1) ε)
      (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) := by
  have hε1 : |ε| < 1 := by linarith
  let T : ℕ → ℝ := fun k => ∑' m : ℕ, cTerm ε (m + k + 1) k
  let bb : ℕ → ℝ := fun k =>
    (3 * ((k + 1 : ℕ) : ℝ) ^ 2 + ε ^ 2) /
      (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) * uTerm (k + 1) ε
  have hT0 : T 0 = ∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2) := by
    dsimp only [T]
    congr 1; ext n
    simp [cTerm]
  have hstep : ∀ k : ℕ, T k - T (k + 1) = bb k := by
    intro k
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hs_k := summable_cTerm_tail hε k
    have hs_k1 := summable_cTerm_tail hε (k + 1)
    -- Split off m = 0 from T k
    have hsplit : T k = cTerm ε (k + 1) k + ∑' m : ℕ, cTerm ε (m + k + 2) k := by
      dsimp only [T]
      rw [hs_k.tsum_eq_zero_add]
      congr 1
      · simp
      · congr 1; ext m; congr 1; omega
    have hs_shift : Summable (fun m : ℕ => cTerm ε (m + k + 2) k) := by
      have h1 : (fun m : ℕ => cTerm ε (m + k + 2) k) = (fun m : ℕ => cTerm ε ((m + 1) + k + 1) k) := by
        ext m; congr 1; omega
      rw [h1]
      exact (summable_nat_add_iff (f := fun m => cTerm ε (m + k + 1) k) 1).mpr hs_k
    have hdiff_tsum : (∑' m : ℕ, cTerm ε (m + k + 2) k) - T (k + 1) =
        ∑' m : ℕ, (cTerm ε (m + k + 2) k - cTerm ε (m + k + 2) (k + 1)) := by
      dsimp only [T]
      have hcongr : (fun m : ℕ => cTerm ε (m + (k + 1) + 1) (k + 1)) = (fun m : ℕ => cTerm ε (m + k + 2) (k + 1)) := rfl
      rw [hcongr]
      exact (hs_shift.tsum_sub (hcongr ▸ hs_k1)).symm
    -- Rewrite each summand using cTerm_sub and dTerm_sub
    let P := ∏ j ∈ Finset.Ico 1 (k + 1), ((j : ℝ) ^ 2 - ε ^ 2)
    have hterm_tele : ∀ m : ℕ,
        cTerm ε (m + k + 2) k - cTerm ε (m + k + 2) (k + 1) =
          P * (dTerm (m + k + 2) (k + 1) - dTerm (m + k + 3) (k + 1)) := by
      intro m
      have h1 := cTerm_sub (ε := ε) (n := m + k + 2) (k := k + 1) hk1 (by omega) hε1
      have h2 := dTerm_sub (n := m + k + 2) (k := k + 1) hk1 (by omega)
      simp only [Nat.add_sub_cancel] at h1
      rw [h1, h2]; dsimp only [P]; ring
    have hd_tend : Tendsto (fun m : ℕ => dTerm (m + k + 2) (k + 1)) atTop (nhds 0) := by
      have hbound : ∀ m : ℕ, |dTerm (m + k + 2) (k + 1)| ≤ 1 / ((m + 1 : ℝ)) := by
        intro m
        unfold dTerm
        have hprod_ge : ((m + 1 : ℕ) : ℝ) ≤ ∏ i ∈ Finset.range (2 * (k + 1)), ((m + k + 2 - (k + 1) + i : ℕ) : ℝ) := by
          have hmem : 0 ∈ Finset.range (2 * (k + 1)) := Finset.mem_range.mpr (by omega)
          have hpos : ∀ i ∈ Finset.range (2 * (k + 1)), (1 : ℝ) ≤ ((m + k + 2 - (k + 1) + i : ℕ) : ℝ) := by
            intro i _; exact_mod_cast (by omega : 1 ≤ m + k + 2 - (k + 1) + i)
          have hle := single_le_prod_real _ _ hpos hmem
          have h0 : m + k + 2 - (k + 1) + 0 = m + 1 := by omega
          rwa [h0] at hle
        have hprod_pos : (0 : ℝ) < 2 * ∏ i ∈ Finset.range (2 * (k + 1)), ((m + k + 2 - (k + 1) + i : ℕ) : ℝ) := by
          have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          linarith
        have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hprod_pos]
        exact one_div_le_one_div_of_le (by positivity) (by linarith [hprod_ge, hm1])
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (g := fun m : ℕ => 1 / ((m : ℝ) + 1)) (fun _ => norm_nonneg _)
          (fun m => by rw [Real.norm_eq_abs]; exact hbound m)
          tendsto_one_div_add_atTop_nhds_zero_nat
    have htele_sum : HasSum (fun m : ℕ => dTerm (m + k + 2) (k + 1) - dTerm (m + k + 3) (k + 1))
        (dTerm (k + 2) (k + 1)) := by
      rw [hasSum_iff_tendsto_nat_of_summable_norm ?_]
      · have hpart : ∀ N : ℕ, ∑ m ∈ Finset.range N, (dTerm (m + k + 2) (k + 1) - dTerm (m + k + 3) (k + 1)) =
            dTerm (k + 2) (k + 1) - dTerm (N + k + 2) (k + 1) := by
          intro N; induction N with
          | zero => simp
          | succ M ih => rw [Finset.sum_range_succ, ih]; ring
        simp_rw [hpart]
        simpa using tendsto_const_nhds.sub hd_tend
      · -- Summable norm: |dTerm (m+k+2) (k+1) - dTerm (m+k+3) (k+1)| ≤ 1 / ((m+1)^2)
        have hdom : Summable (fun m : ℕ => 1 / (((m + 1 : ℕ) : ℝ) ^ 2)) := by
          have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
            (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
          exact (summable_nat_add_iff 1).mpr h2
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hdom
        rw [Real.norm_eq_abs, dTerm_sub hk1 (by omega : k + 1 < m + k + 2), abs_div, abs_pow, abs_neg, abs_one, one_pow]
        have hprod_ge : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ∏ j ∈ Finset.Ico 1 (k + 2), (((m + k + 2 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) := by
          have hmem : k + 1 ∈ Finset.Ico 1 (k + 2) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hge1 : ∀ j ∈ Finset.Ico 1 (k + 2), (1 : ℝ) ≤ ((m + k + 2 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2 := by
            intro j hj
            have h1 : (j : ℝ) + 1 ≤ ((m + k + 2 : ℕ) : ℝ) := by
              have : j + 1 ≤ m + k + 2 := by have := (Finset.mem_Ico.mp hj).2; omega
              exact_mod_cast this
            nlinarith [show (0 : ℝ) ≤ j by positivity]
          have h1 := single_le_prod_real _ _ hge1 hmem
          have h2 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + k + 2 : ℕ) : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2 := by
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) k]
          exact h2.trans h1
        have hprod_pos : 0 < ∏ j ∈ Finset.Ico 1 (k + 2), (((m + k + 2 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) :=
          lt_of_lt_of_le (by positivity) hprod_ge
        rw [abs_of_pos hprod_pos]
        exact one_div_le_one_div_of_le (by positivity) hprod_ge
    have htsum_eq : (∑' m : ℕ, cTerm ε (m + k + 2) k) - T (k + 1) = P * dTerm (k + 2) (k + 1) := by
      rw [hdiff_tsum]
      simp_rw [hterm_tele]
      rw [tsum_mul_left, htele_sum.tsum_eq]
    have hdiag := cTerm_self_pred (ε := ε) hk1 hε1
    simp only [Nat.add_sub_cancel] at hdiag
    have hd_val := dTerm_succ_self (k + 1) hk1
    have hfac := factorial_mul_choose_two_mul (k + 1) hk1
    simp only [Nat.add_sub_cancel] at hfac
    have hP_eq := prod_Ico_sub_sq_eq hk1 ε
    simp only [Nat.add_sub_cancel] at hP_eq
    rw [hsplit, add_sub_assoc, htsum_eq, hdiag, hd_val]
    dsimp only [bb, uTerm, P]
    rw [hP_eq, hfac]
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hch_ne : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ≠ 0 := ne_of_gt (choose_two_mul_pos (k + 1))
    have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hdiff_ne : ((k + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2 ≠ 0 := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hk1
      nlinarith [abs_lt.mp hε1]
    field_simp [hk_ne, hch_ne, hfac_ne, hdiff_ne]
    ring
  -- Telescope in k = 0..M - 1: ∑_{k < M} bb k = T 0 - T M
  have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, bb k = T 0 - T M := by
    intro M; induction M with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih, ← hstep r]; ring
  have hT_zero : Tendsto T atTop (nhds 0) := by
    let C : ℝ := ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)
    have hT_bound : ∀ k : ℕ, |T k| ≤ C * (1 / (2 : ℝ) ^ k) := by
      intro k
      have hs1 := summable_cTerm_tail hε k
      have hs2 : Summable (fun m : ℕ => (1 / (((m + k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) * (1 / (2 : ℝ) ^ k)) := by
        have hshift : Summable (fun m : ℕ => 1 / (((m + k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) := by
          simpa [Nat.add_right_comm] using (summable_nat_add_iff k).mpr summable_inv_sq_sub_quarter
        exact hshift.mul_right _
      have h1 : |T k| ≤ ∑' m : ℕ, |cTerm ε (m + k + 1) k| := by
        simpa [T, Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hs1.norm)
      have h2 : ∑' m : ℕ, |cTerm ε (m + k + 1) k| ≤
          ∑' m : ℕ, (1 / (((m + k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) * (1 / (2 : ℝ) ^ k) :=
        Summable.tsum_le_tsum (fun m => cTerm_bound hε (by omega)) hs1.abs hs2
      have h3 : (∑' m : ℕ, (1 / (((m + k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4)) * (1 / (2 : ℝ) ^ k)) ≤ C * (1 / (2 : ℝ) ^ k) := by
        rw [tsum_mul_right]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hnn : ∀ n : ℕ, 0 ≤ 1 / (((n + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) := fun n => by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by nlinarith
          positivity
        have hsum_eq := summable_inv_sq_sub_quarter.sum_add_tsum_nat_add k
        have hfin_nn : 0 ≤ ∑ i ∈ Finset.range k, 1 / (((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) :=
          Finset.sum_nonneg (fun i _ => hnn i)
        dsimp only [C]
        linarith [hsum_eq, hfin_nn]
      exact (h1.trans h2).trans h3
    have hgeo : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (g := fun k : ℕ => C * (1 / (2 : ℝ) ^ k)) (fun _ => norm_nonneg _)
        (fun k => by rw [Real.norm_eq_abs]; exact hT_bound k)
        (by simpa [one_div, inv_pow] using hgeo.const_mul C)
  have hbb_nn : ∀ k : ℕ, 0 ≤ bb k := by
    intro k
    dsimp only [bb, uTerm]
    have hε2 : ε ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hε]
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico 1 (k + 1), (1 - ε ^ 2 / (j : ℝ) ^ 2) := by
      apply Finset.prod_nonneg; intro j hj
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      have : ε ^ 2 / (j : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have hch_pos := choose_two_mul_pos (k + 1)
    have hdiff_pos : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2 := by nlinarith
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hbb_nn]
  simp_rw [hpart, ← hT0]
  simpa using tendsto_const_nhds.sub hT_zero

/-! ### Part 4: Identity (B2) — `∑_{n ≥ 1} (-1)^{n-1} / (n² - ε²) = (π ε / sin(π ε) - 1) / (2 ε²)` -/

private lemma summable_bernoulli_complex {z : ℂ} (hz : ‖z‖ < 2 * Real.pi) :
    Summable (fun m : ℕ => ((bernoulli m : ℂ) / (m.factorial : ℂ)) * z ^ m) := by
  -- Bound |B_m / m!| ≤ 4 / (2 π)^m for all m ≥ 2 using hasSum_zeta_nat
  have hpi : 0 < 2 * Real.pi := by positivity
  have hq_lt : ‖z‖ / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr hz
  have hq_nn : 0 ≤ ‖z‖ / (2 * Real.pi) := div_nonneg (norm_nonneg z) (le_of_lt hpi)
  have hbound : ∀ m : ℕ, 2 ≤ m →
      ‖((bernoulli m : ℂ) / (m.factorial : ℂ)) * z ^ m‖ ≤ 4 * (‖z‖ / (2 * Real.pi)) ^ m := by
    intro m hm
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · have hk0 : k ≠ 0 := by omega
      have h2k : k + k = 2 * k := by omega
      rw [h2k]
      have hz_sum := hasSum_zeta_nat hk0
      have hz_le : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k) ≤ 2 := by
        have hdom : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
          (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        have hle : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k) ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
          apply Summable.tsum_le_tsum _ hz_sum.summable hdom
          intro n
          cases n with
          | zero => simp [zero_pow (by omega : 2 * k ≠ 0)]
          | succ r =>
              apply one_div_le_one_div_of_le (by positivity)
              exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos r) (by omega)
        have hpi2 : Real.pi ^ 2 / 6 ≤ 2 := by
          have : Real.pi < 3.2 := Real.pi_lt_d2.trans (by norm_num)
          nlinarith [Real.pi_pos]
        rw [hasSum_zeta_two.tsum_eq] at hle
        exact hle.trans hpi2
      have hval := hz_sum.tsum_eq
      have hbn : |(bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| =
          2 * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k)) / (2 * Real.pi) ^ (2 * k) := by
        have hpos_sum : 0 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k) := tsum_nonneg (fun _ => by positivity)
        have hpow_eq : (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) = (2 * Real.pi) ^ (2 * k) / 2 := by
          rw [mul_pow, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)]
          have : (2 : ℝ) ^ (2 * k - 1) * 2 = 2 ^ (2 * k) := by
            rw [← pow_succ]; congr 1; omega
          calc (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * 2
              = ((2 : ℝ) ^ (2 * k - 1) * 2) * Real.pi ^ (2 * k) := by ring
            _ = (2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k) := by rw [this]
        have heq_abs : |∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k)| =
            ((2 * Real.pi) ^ (2 * k) / 2) * |(bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| := by
          rw [hval]
          have h1 : (-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * (bernoulli (2 * k) : ℝ) /
              ((2 * k).factorial : ℝ) =
              (-1 : ℝ) ^ (k + 1) * ((2 * Real.pi) ^ (2 * k) / 2) * ((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
            rw [← hpow_eq]; ring
          rw [h1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi) ^ (2 * k) / 2)]
        rw [abs_of_nonneg hpos_sum] at heq_abs
        have hden_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 := by positivity
        field_simp [hden_ne] at heq_abs ⊢
        linarith
      have hnorm_b : ‖((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ))‖ =
          |(bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)| := by
        have hcast : ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
            (((bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      rw [norm_mul, hnorm_b, norm_pow, hbn, div_pow]
      have h1 : 2 * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k)) / (2 * Real.pi) ^ (2 * k) ≤
          4 / (2 * Real.pi) ^ (2 * k) := by
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc 2 * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (2 * k)) / (2 * Real.pi) ^ (2 * k) * ‖z‖ ^ (2 * k)
          ≤ 4 / (2 * Real.pi) ^ (2 * k) * ‖z‖ ^ (2 * k) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 4 * (‖z‖ ^ (2 * k) / (2 * Real.pi) ^ (2 * k)) := by ring
    · have hb0 : bernoulli m = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
      simp [hb0]; positivity
  rw [← summable_nat_add_iff 2]
  apply Summable.of_norm_bounded (g := fun m : ℕ => 4 * (‖z‖ / (2 * Real.pi)) ^ (m + 2))
  · exact ((summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hq_nn hq_lt)).mul_left 4
  · intro m; exact hbound (m + 2) (by omega)

private lemma bernoulli_tsum_eq {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    (∑' m : ℕ, ((bernoulli m : ℂ) / (m.factorial : ℂ)) * z ^ m) = z / (Complex.exp z - 1) := by
  have hsB : Summable (fun m : ℕ => ‖((bernoulli m : ℂ) / (m.factorial : ℂ)) * z ^ m‖) :=
    (summable_bernoulli_complex hz).norm
  let eTerm : ℕ → ℂ := fun m => if m = 0 then 0 else z ^ m / (m.factorial : ℂ)
  have hsExp : HasSum (fun m : ℕ => z ^ m / (m.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z
  have hsE : HasSum eTerm (Complex.exp z - 1) := by
    have h0 : HasSum (fun m : ℕ => if m = 0 then (1 : ℂ) else 0) 1 := by
      simpa using hasSum_ite_eq (0 : ℕ) (1 : ℂ)
    have hfun : eTerm = fun m => z ^ m / (m.factorial : ℂ) - if m = 0 then 1 else 0 := by
      ext m; cases m <;> simp [eTerm]
    rw [hfun]
    exact hsExp.sub h0
  have hsE_norm : Summable (fun m : ℕ => ‖eTerm m‖) := by
    have hsn : Summable (fun m : ℕ => ‖z ^ m / (m.factorial : ℂ)‖) := by
      simpa [norm_div, norm_pow, Complex.norm_natCast] using
        (Real.summable_pow_div_factorial ‖z‖)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsn
    cases m <;> simp [eTerm]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsB hsE_norm
  rw [hsE.tsum_eq] at hprod
  have hcoeff_B : ∀ m : ℕ, PowerSeries.coeff m (bernoulliPowerSeries ℂ) = (bernoulli m : ℂ) / (m.factorial : ℂ) := by
    intro m
    simp [bernoulliPowerSeries, PowerSeries.coeff_mk]
  have hcoeff_E : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.exp ℂ - 1) =
      if m = 0 then (0 : ℂ) else 1 / (m.factorial : ℂ) := by
    intro m
    rw [map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
    cases m <;> simp
  have hanti : ∀ n : ℕ,
      (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, (((bernoulli kl.1 : ℂ) / (kl.1.factorial : ℂ)) * z ^ kl.1) * eTerm kl.2) =
        (if n = 1 then z else 0) := by
    intro n
    have hmul_ps := congrArg (PowerSeries.coeff n) (bernoulliPowerSeries_mul_exp_sub_one ℂ)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_X] at hmul_ps
    have hfactor : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (((bernoulli kl.1 : ℂ) / (kl.1.factorial : ℂ)) * z ^ kl.1) * eTerm kl.2 =
        (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff kl.1 (bernoulliPowerSeries ℂ) * PowerSeries.coeff kl.2 (PowerSeries.exp ℂ - 1)) * z ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro kl hkl
      have hsum : kl.1 + kl.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
      rw [hcoeff_B, hcoeff_E, ← hsum, pow_add]
      by_cases h2 : kl.2 = 0
      · simp [eTerm, h2]
      · simp [eTerm, h2]; ring
    rw [hfactor, hmul_ps]
    split_ifs with hn <;> simp [hn]
  simp_rw [hanti] at hprod
  have htsum_z : (∑' n : ℕ, if n = 1 then z else 0) = z := by simp
  rw [htsum_z] at hprod
  have hexp_ne : Complex.exp z - 1 ≠ 0 := by
    intro h
    have heq : Complex.exp z = 1 := sub_eq_zero.mp h
    rw [Complex.exp_eq_one_iff] at heq
    rcases heq with ⟨k, hk⟩
    have hnorm : ‖z‖ = |(k : ℝ)| * (2 * Real.pi) := by
      simp only [hk, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one]
    have hk0 : k = 0 := by
      by_contra hkn
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
      have : 2 * Real.pi ≤ ‖z‖ := by rw [hnorm]; nlinarith [Real.pi_pos]
      linarith
    rw [hk0] at hk; simp at hk; exact hz0 hk
  exact eq_div_of_mul_eq hexp_ne hprod

lemma hasSum_alt_eq_pi_div_sin {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| < 1 / 2) :
    HasSum (fun n : ℕ => (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2))
      ((Real.pi * ε / Real.sin (Real.pi * ε) - 1) / (2 * ε ^ 2)) := by
  have hεle : |ε| ≤ 1 / 2 := le_of_lt hε
  have hε2_lt : ε ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp hε]
  -- Summability of LHS
  have hs_lhs : Summable (fun n : ℕ => (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) := by
    apply Summable.of_norm_bounded summable_inv_sq_sub_quarter
    intro n
    have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hpos]
    exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
  suffices htsum : (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) =
      (Real.pi * ε / Real.sin (Real.pi * ε) - 1) / (2 * ε ^ 2) by
    rw [← htsum]; exact hs_lhs.hasSum
  -- Double sum swap: ∑_n (-1)^n / ((n+1)^2 - ε^2) = ∑_m ε^(2m) * ∑_n (-1)^n / (n+1)^(2m+2)
  let F : ℕ × ℕ → ℝ := fun p => (-1 : ℝ) ^ p.1 * ε ^ (2 * p.2) / (((p.1 + 1 : ℕ) : ℝ) ^ (2 * p.2 + 2))
  have hinner_geo : ∀ n : ℕ,
      HasSum (fun m : ℕ => F (n, m)) ((-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) := by
    intro n
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hr_lt : ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    have hgeo := hasSum_geometric_of_lt_one (by positivity : 0 ≤ ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) hr_lt
    have hmul := hgeo.mul_left ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 2)
    have hval : (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 2 * (1 - ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
        (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2) := by
      have hn2 : ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      have hdn : ((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2 ≠ 0 := by nlinarith
      field_simp [hn2, hdn]
    rw [hval] at hmul
    have hfun : (fun m : ℕ => F (n, m)) =
        fun m => (-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) ^ 2 * (ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) ^ m := by
      ext m; dsimp only [F]
      rw [div_pow, ← pow_mul, ← pow_mul, pow_add]
      ring
    rwa [← hfun] at hmul
  have hF_summable : Summable F := by
    rw [← summable_norm_iff]
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun n => ?_, ?_⟩
    · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hgeo := summable_geometric_of_lt_one (by positivity : 0 ≤ ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)
        (by rw [div_lt_one (by positivity)]; nlinarith)
      have hfun : (fun m : ℕ => ‖F (n, m)‖) =
          fun m => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 * (ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) ^ m := by
        ext m
        simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
          pow_mul, sq_abs, div_pow, ← pow_mul, pow_add]; ring
      rw [hfun]
      exact hgeo.mul_left (1 / ((n + 1 : ℕ) : ℝ) ^ 2)
    · have hrow : ∀ n : ℕ, (∑' m : ℕ, ‖F (n, m)‖) = 1 / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2) := by
        intro n
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hgeo := hasSum_geometric_of_lt_one (by positivity : 0 ≤ ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)
          (by rw [div_lt_one (by positivity)]; nlinarith)
        have hmul := hgeo.mul_left (1 / ((n + 1 : ℕ) : ℝ) ^ 2)
        have hval : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 * (1 - ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
            1 / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2) := by
          have hn2 : ((n + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
          have hdn : ((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2 ≠ 0 := by nlinarith
          field_simp [hn2, hdn]
        rw [hval] at hmul
        have hcongr : (fun m : ℕ => ‖F (n, m)‖) = fun m => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 * (ε ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) ^ m := by
          ext m
          simp only [F, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)),
            pow_mul, sq_abs, div_pow, ← pow_mul, pow_add]; ring
        rw [hcongr, hmul.tsum_eq]
      simp_rw [hrow]
      refine Summable.of_nonneg_of_le (fun n => by
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have : 0 < ((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2 := by nlinarith
        positivity) (fun n => by
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        exact one_div_le_one_div_of_le (by nlinarith) (by linarith)) summable_inv_sq_sub_quarter
  have hswap : (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) =
      ∑' m : ℕ, ∑' n : ℕ, F (n, m) := by
    have h1 : (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) = ∑' n : ℕ, ∑' m : ℕ, F (n, m) := by
      congr 1; ext n; exact (hinner_geo n).tsum_eq.symm
    rw [h1]
    exact (Summable.tsum_comm (f := fun n m => F (n, m)) hF_summable).symm
  -- Evaluate inner sum ∑_n (-1)^n / (n+1)^(2k) = (1 - 2^(1 - 2k)) * ζ(2k)
  have halt_zeta : ∀ k : ℕ, 1 ≤ k →
      (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) =
        (1 - 2 / (2 : ℝ) ^ (2 * k)) *
          ((-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
    intro k hk
    have hz := hasSum_zeta_nat (by omega : k ≠ 0)
    have hs1 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) :=
      (summable_nat_add_iff 1).mpr hz.summable
    have hts1 : (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) =
        (-1 : ℝ) ^ (k + 1) * 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * (bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
      rw [← hz.tsum_eq, hz.summable.tsum_eq_zero_add]
      simp [zero_pow (by omega : 2 * k ≠ 0)]
    have heven : Summable (fun j : ℕ => (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ (2 * k))) :=
      hs1.comp_injective (show Function.Injective (fun j : ℕ => 2 * j) from fun _ _ h => by dsimp only at h; omega)
    have hodd : Summable (fun j : ℕ => (1 : ℝ) / (((2 * j + 1 + 1 : ℕ) : ℝ) ^ (2 * k))) :=
      hs1.comp_injective (show Function.Injective (fun j : ℕ => 2 * j + 1) from fun _ _ h => by dsimp only at h; omega)
    have hsplit_pos : (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) =
        (∑' j : ℕ, (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ (2 * k))) +
        (∑' j : ℕ, (1 : ℝ) / (((2 * j + 2 : ℕ) : ℝ) ^ (2 * k))) := by
      have h := tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) heven hodd
      exact h.symm
    have hs_alt : Summable (fun n : ℕ => (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) :=
      Summable.of_norm_bounded hs1 (fun n => by
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (2 * k))])
    have hsplit_alt : (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) =
        (∑' j : ℕ, (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ (2 * k))) -
        (∑' j : ℕ, (1 : ℝ) / (((2 * j + 2 : ℕ) : ℝ) ^ (2 * k))) := by
      have h := tsum_even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (2 * k)))
        (hs_alt.comp_injective (show Function.Injective (fun j : ℕ => 2 * j) from fun _ _ h => by dsimp only at h; omega))
        (hs_alt.comp_injective (show Function.Injective (fun j : ℕ => 2 * j + 1) from fun _ _ h => by dsimp only at h; omega))
      have h1 : (fun j : ℕ => (-1 : ℝ) ^ (2 * j) / (((2 * j + 1 : ℕ) : ℝ) ^ (2 * k))) =
          (fun j : ℕ => (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ (2 * k))) := by
        ext j; rw [pow_mul]; norm_num
      have h2 : (fun j : ℕ => (-1 : ℝ) ^ (2 * j + 1) / (((2 * j + 1 + 1 : ℕ) : ℝ) ^ (2 * k))) =
          (fun j : ℕ => -((1 : ℝ) / (((2 * j + 2 : ℕ) : ℝ) ^ (2 * k)))) := by
        ext j; rw [pow_succ, pow_mul]; norm_num; ring
      rw [← h, h1, h2, tsum_neg, sub_eq_add_neg]
    have h2_scale : (∑' j : ℕ, (1 : ℝ) / (((2 * j + 2 : ℕ) : ℝ) ^ (2 * k))) =
        (1 / (2 : ℝ) ^ (2 * k)) * (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) := by
      rw [← tsum_mul_left]
      congr 1; ext j
      have hcast : ((2 * j + 2 : ℕ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, mul_pow]; ring
    rw [← hts1]
    have heven_eq : (∑' j : ℕ, (1 : ℝ) / (((2 * j + 1 : ℕ) : ℝ) ^ (2 * k))) =
        (∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ (2 * k))) -
          (∑' j : ℕ, (1 : ℝ) / (((2 * j + 2 : ℕ) : ℝ) ^ (2 * k))) := by linarith [hsplit_pos]
    rw [hsplit_alt, heven_eq, h2_scale]; ring
  -- Move into ℂ to apply `bernoulli_tsum_eq` at z = I * π * ε and 2 * I * π * ε
  have hLHS_C : (1 + 2 * ε ^ 2 * (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) : ℂ) =
      2 * (∑' m : ℕ, ((bernoulli m : ℂ) / (m.factorial : ℂ)) * (Complex.I * Real.pi * ε) ^ m) -
      (∑' m : ℕ, ((bernoulli m : ℂ) / (m.factorial : ℂ)) * (2 * Complex.I * Real.pi * ε) ^ m) := by
    have hz1 : ‖(Complex.I * Real.pi * ε : ℂ)‖ < 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
      nlinarith [Real.pi_pos, hε]
    have hz2 : ‖(2 * Complex.I * Real.pi * ε : ℂ)‖ < 2 * Real.pi := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
      nlinarith [Real.pi_pos, hε]
    have hs1 := (summable_bernoulli_complex hz1).mul_left 2
    have hs2 := summable_bernoulli_complex hz2
    rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
    let term : ℕ → ℂ := fun m =>
      2 * (((bernoulli m : ℂ) / (m.factorial : ℂ)) * (Complex.I * Real.pi * ε) ^ m) -
        ((bernoulli m : ℂ) / (m.factorial : ℂ)) * (2 * Complex.I * Real.pi * ε) ^ m
    have hs_term : Summable term := hs1.sub hs2
    -- Split term into even and odd m
    have hodd_zero : ∀ j : ℕ, term (2 * j + 1) = 0 := by
      intro j
      cases j with
      | zero => simp [term]; ring
      | succ r =>
          have hb0 : bernoulli (2 * (r + 1) + 1) = 0 :=
            bernoulli_eq_zero_of_odd ⟨r + 1, rfl⟩ (by omega)
          simp [term, hb0]
    have hs_even : Summable (fun j : ℕ => term (2 * j)) :=
      hs_term.comp_injective (show Function.Injective (fun j : ℕ => 2 * j) from fun _ _ h => by dsimp only at h; omega)
    have heven_split := tsum_even_add_odd (f := term) hs_even
      (hs_term.comp_injective (show Function.Injective (fun j : ℕ => 2 * j + 1) from fun _ _ h => by dsimp only at h; omega))
    have htsum_term : (∑' m : ℕ, term m) = term 0 + ∑' m : ℕ, term (2 * (m + 1)) := by
      rw [← heven_split]
      simp_rw [hodd_zero]
      rw [tsum_zero, add_zero, hs_even.tsum_eq_zero_add]
    have hterm0 : term 0 = 1 := by simp [term]; norm_num
    have hterm_even : ∀ m : ℕ, term (2 * (m + 1)) =
        ((2 * ε ^ 2 * ∑' n : ℕ, F (n, m) : ℝ) : ℂ) := by
      intro m
      have hF_m : (∑' n : ℕ, F (n, m)) =
          ε ^ (2 * m) * ∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (2 * (m + 1))) := by
        rw [← tsum_mul_left]
        congr 1; ext n; dsimp only [F]
        have h2m : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [h2m]; ring
      rw [hF_m, halt_zeta (m + 1) (Nat.succ_pos m)]
      dsimp only [term]
      have hI2 : (Complex.I * Real.pi * ε) ^ (2 * (m + 1)) =
          (-1 : ℂ) ^ (m + 1) * ((Real.pi : ℂ) * ε) ^ (2 * (m + 1)) := by
        rw [mul_assoc, mul_pow, pow_mul, Complex.I_sq]
      have h2I2 : (2 * Complex.I * Real.pi * ε) ^ (2 * (m + 1)) =
          (2 : ℂ) ^ (2 * (m + 1)) * (-1 : ℂ) ^ (m + 1) * ((Real.pi : ℂ) * ε) ^ (2 * (m + 1)) := by
        rw [show (2 : ℂ) * Complex.I * Real.pi * ε = 2 * (Complex.I * Real.pi * ε) by ring,
          mul_pow, hI2]; ring
      rw [hI2, h2I2]
      push_cast
      have h2pow : (2 : ℂ) ^ (2 * (m + 1)) = (2 : ℂ) ^ (2 * (m + 1) - 1) * 2 := by
        have h : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
        nth_rw 1 [h]
        rw [pow_succ]
      have h2ne : (2 : ℂ) ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hfac_ne : ((2 * (m + 1)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hpow_eps : (ε : ℂ) ^ (2 * (m + 1)) = (ε : ℂ) ^ 2 * (ε : ℂ) ^ (2 * m) := by
        rw [← pow_add]; congr 1; omega
      have hneg1 : (-1 : ℂ) ^ (m + 1 + 1) = -((-1 : ℂ) ^ (m + 1)) := by rw [pow_succ]; ring
      rw [hneg1, mul_pow, hpow_eps, h2pow]
      have h2ne' : (2 : ℂ) ^ (2 * (m + 1) - 1) * 2 ≠ 0 := by rwa [← h2pow]
      field_simp [h2ne', hfac_ne]
      ring
    change _ = ∑' m : ℕ, term m
    rw [htsum_term, hterm0]
    simp_rw [hterm_even]
    have hr : (∑' m : ℕ, ((2 * ε ^ 2 * ∑' n : ℕ, F (n, m) : ℝ) : ℂ)) =
        ((2 * ε ^ 2 * ∑' m : ℕ, ∑' n : ℕ, F (n, m) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_tsum, tsum_mul_left]
    rw [hr, ← hswap]
    push_cast; rfl
  -- Now evaluate RHS of hLHS_C via bernoulli_tsum_eq!
  have hz1_ne : (Complex.I * Real.pi * ε : ℂ) ≠ 0 := by
    have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have h2 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0
    exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero h1) h2
  have hz2_ne : (2 * Complex.I * Real.pi * ε : ℂ) ≠ 0 := by
    rw [show (2 : ℂ) * Complex.I * Real.pi * ε = 2 * (Complex.I * Real.pi * ε) by ring]
    exact mul_ne_zero two_ne_zero hz1_ne
  have hz1 : ‖(Complex.I * Real.pi * ε : ℂ)‖ < 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
    nlinarith [Real.pi_pos, hε]
  have hz2 : ‖(2 * Complex.I * Real.pi * ε : ℂ)‖ < 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
    nlinarith [Real.pi_pos, hε]
  rw [bernoulli_tsum_eq hz1_ne hz1, bernoulli_tsum_eq hz2_ne hz2] at hLHS_C
  -- Simplify 2 * (I*π*ε)/(e^(I*π*ε) - 1) - (2*I*π*ε)/(e^(2*I*π*ε) - 1) = (π*ε)/sin(π*ε)
  have htrig : 2 * ((Complex.I * Real.pi * ε : ℂ) / (Complex.exp (Complex.I * Real.pi * ε) - 1)) -
      (2 * Complex.I * Real.pi * ε : ℂ) / (Complex.exp (2 * Complex.I * Real.pi * ε) - 1) =
      ((Real.pi * ε / Real.sin (Real.pi * ε) : ℝ) : ℂ) := by
    set w : ℂ := Complex.exp (Complex.I * Real.pi * ε)
    have hw2 : Complex.exp (2 * Complex.I * Real.pi * ε) = w ^ 2 := by
      dsimp only [w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hwinv : Complex.exp (-(Complex.I * Real.pi * ε)) = w⁻¹ := Complex.exp_neg _
    have hw_ne0 : w ≠ 0 := Complex.exp_ne_zero _
    have hsin_eq : ((Real.sin (Real.pi * ε) : ℝ) : ℂ) = (w - w⁻¹) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : ((Real.pi * ε : ℝ) : ℂ) * Complex.I = Complex.I * Real.pi * ε := by push_cast; ring
      have h2 : -((Real.pi * ε : ℝ) : ℂ) * Complex.I = -(Complex.I * Real.pi * ε) := by push_cast; ring
      rw [h1, h2, hwinv]
      change (w⁻¹ - w) * Complex.I / 2 = (w - w⁻¹) / (2 * Complex.I)
      field_simp [hw_ne0, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hsin_ne : Real.sin (Real.pi * ε) ≠ 0 := by
      have h1 : |Real.pi * ε| < Real.pi := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos, hε]
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      rw [mul_comm Real.pi ε] at hk
      have hk_eq : (k : ℝ) = ε := mul_right_cancel₀ (ne_of_gt Real.pi_pos) hk
      have : |(k : ℝ)| < 1 / 2 := by rwa [hk_eq]
      have hk0 : k = 0 := by
        by_contra hkn
        have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
        linarith
      rw [hk0] at hk_eq; simp only [Int.cast_zero] at hk_eq; exact hε0 hk_eq.symm
    have hsinC_ne : ((Real.sin (Real.pi * ε) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_ne
    have hw_sub1 : w - 1 ≠ 0 := by
      intro h
      have hw1 : w = 1 := sub_eq_zero.mp h
      rw [hw1, inv_one, sub_self, zero_div] at hsin_eq
      exact hsinC_ne hsin_eq
    have hw2_sub1 : w ^ 2 - 1 ≠ 0 := by
      intro h
      have hw2_1 : w ^ 2 = 1 := sub_eq_zero.mp h
      have hsub : w - w⁻¹ = (w ^ 2 - 1) / w := by field_simp [hw_ne0]
      rw [hsub, h, zero_div, zero_div] at hsin_eq
      exact hsinC_ne hsin_eq
    rw [hw2, Complex.ofReal_div, Complex.ofReal_mul, hsin_eq]
    field_simp [hw_ne0, hw_sub1, hw2_sub1, Complex.I_ne_zero]
    ring
  rw [htrig] at hLHS_C
  have hLHS_C' : (((1 + 2 * ε ^ 2 * (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) : ℝ) : ℂ)) =
      ((Real.pi * ε / Real.sin (Real.pi * ε) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] using hLHS_C
  have hreal := Complex.ofReal_injective hLHS_C'
  have h2ε : 2 * ε ^ 2 ≠ 0 := by positivity
  have hmul_eq : (∑' n : ℕ, (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) * (2 * ε ^ 2) =
      Real.pi * ε / Real.sin (Real.pi * ε) - 1 := by linarith [hreal]
  exact eq_div_of_mul_eq h2ε hmul_eq

/-! ### Part 5: Combined closed form for `∑_{k ≥ 1} g(k, ε)` -/

/-- Exact closed form for `∑_{k ≥ 0} g(k + 1, ε)` on `0 < |ε| < 1/2`. -/
theorem hasSum_g_eq {ε : ℝ} (hε0 : ε ≠ 0) (hε : |ε| < 1 / 2) :
    HasSum (fun k : ℕ => OMA.S_mo_508837.g ((k : ℝ) + 1) ε)
      (1 / ε ^ 4 * (Real.pi * ε / Real.sin (Real.pi * ε)) *
        (-1 + (3 / 4) * Real.cos (Real.pi * ε / 3) + (1 / 4) * (Real.pi * ε / Real.sin (Real.pi * ε)))) := by
  have hε1 : |ε| < 1 := by linarith
  have hεle : |ε| ≤ 1 / 2 := le_of_lt hε
  have hA := hasSum_u_div_sq hε0 hε1
  have hB1 := hasSum_bb_eq_alt hεle
  have hB2 := hasSum_alt_eq_pi_div_sin hε0 hε
  rw [hB2.tsum_eq] at hB1
  -- Combine: uTerm(k+1,ε) / ((k+1)^2 * ((k+1)^2 - ε^2))
  --        = (1 / (4 * ε^2)) * (2 * bb(k) - 3 * (uTerm(k+1,ε) / (k+1)^2))
  have hcomb := ((hB1.mul_left 2).sub (hA.mul_left 3)).mul_left ((Real.pi * ε / Real.sin (Real.pi * ε)) / (4 * ε ^ 2))
  have hterm : ∀ k : ℕ,
      (Real.pi * ε / Real.sin (Real.pi * ε)) / (4 * ε ^ 2) *
        (2 * ((3 * ((k + 1 : ℕ) : ℝ) ^ 2 + ε ^ 2) /
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) * uTerm (k + 1) ε) -
         3 * (uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2))) =
      OMA.S_mo_508837.g ((k : ℝ) + 1) ε := by
    intro k
    have hg := g_eq_sin_mul (k := k + 1) (Nat.succ_pos k) hε0 hε1
    push_cast at hg ⊢
    rw [hg]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hd_ne : ((k : ℝ) + 1) ^ 2 - ε ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hε1]
    field_simp [hε0, hk_ne, hd_ne]
    ring
  have hrhs : (Real.pi * ε / Real.sin (Real.pi * ε)) / (4 * ε ^ 2) *
      (2 * ((Real.pi * ε / Real.sin (Real.pi * ε) - 1) / (2 * ε ^ 2)) -
       3 * ((1 - Real.cos (Real.pi * ε / 3)) / ε ^ 2)) =
      1 / ε ^ 4 * (Real.pi * ε / Real.sin (Real.pi * ε)) *
        (-1 + (3 / 4) * Real.cos (Real.pi * ε / 3) + (1 / 4) * (Real.pi * ε / Real.sin (Real.pi * ε))) := by
    field_simp [hε0]; ring
  rw [hrhs] at hcomb
  have hfun : (fun k : ℕ =>
      (Real.pi * ε / Real.sin (Real.pi * ε)) / (4 * ε ^ 2) *
        (2 * ((3 * ((k + 1 : ℕ) : ℝ) ^ 2 + ε ^ 2) /
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2 - ε ^ 2)) * uTerm (k + 1) ε) -
         3 * (uTerm (k + 1) ε / ((k + 1 : ℝ) ^ 2)))) =
      fun k : ℕ => OMA.S_mo_508837.g ((k : ℝ) + 1) ε := funext hterm
  rwa [hfun] at hcomb

/-! ### Part 1: General Holomorphic Calculus Helpers -/

private lemma differentiableOn_iteratedDeriv {f : ℂ → ℂ} {s : Set ℂ}
    (hf : DifferentiableOn ℂ f s) (hs : IsOpen s) :
    ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) s := by
  intro k
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv hs

private lemma contDiffAt_of_differentiableOn_ball {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) {z : ℂ} (hz : z ∈ Metric.ball 0 r) (n : ℕ) :
    ContDiffAt ℂ (n : WithTop ℕ∞) f z :=
  ((hf.analyticOnNhd Metric.isOpen_ball) z hz).contDiffAt

private lemma summableLocallyUniformlyOn_of_norm_le {f : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {s : Set ℂ}
    (hu : Summable u) (hle : ∀ n : ℕ, ∀ z ∈ s, ‖f n z‖ ≤ u n) :
    SummableLocallyUniformlyOn f s := by
  have ht : HasSumUniformlyOn f (fun z => ∑' n, f n z) s :=
    hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr (tendstoUniformlyOn_tsum hu hle)
  exact ht.hasSumLocallyUniformlyOn.summableLocallyUniformlyOn

private lemma iteratedDeriv_tsum_ball {f : ℕ → ℂ → ℂ} {u : ℕ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hu : Summable u)
    (hdiff : ∀ n : ℕ, DifferentiableOn ℂ (f n) (Metric.ball 0 R))
    (hbound : ∀ n : ℕ, ∀ z ∈ Metric.ball 0 R, ‖f n z‖ ≤ u n) (m : ℕ) :
    HasSum (fun n : ℕ => iteratedDeriv m (f n) 0) (iteratedDeriv m (fun z => ∑' n, f n z) 0) := by
  let δ : ℝ := (R - r) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hsub : ∀ w ∈ Metric.ball (0 : ℂ) r, Metric.closedBall w δ ⊆ Metric.ball (0 : ℂ) R := by
    intro w hw z hz
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - w) w
    dsimp only [δ] at hz
    linarith
  have hcauchy : ∀ k : ℕ, ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) r,
      ‖iteratedDeriv k (f n) w‖ ≤ (k.factorial : ℝ) * u n / δ ^ k := by
    intro k n w hw
    have hd_cl : DifferentiableOn ℂ (f n) (Metric.closedBall w δ) :=
      (hdiff n).mono (hsub w hw)
    have hcc : DiffContOnCl ℂ (f n) (Metric.ball w δ) :=
      ⟨hd_cl.mono Metric.ball_subset_closedBall, hd_cl.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
    exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hδ hcc
      (fun z hz => hbound n z (hsub w hw (Metric.sphere_subset_closedBall hz)))
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have hsum_pt : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable (fun n => f n z) := by
    intro z hz
    exact Summable.of_norm_bounded hu (fun n => hbound n z (Metric.ball_subset_ball (le_of_lt hrR) hz))
  have hloc : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      SummableLocallyUniformlyOn (fun n => iteratedDerivWithin k (fun z => f n z) (Metric.ball 0 r))
        (Metric.ball 0 r) := by
    intro k _ _
    have hu_k : Summable (fun n => (k.factorial : ℝ) * u n / δ ^ k) := by
      have : (fun n => (k.factorial : ℝ) * u n / δ ^ k) =
          fun n => ((k.factorial : ℝ) / δ ^ k) * u n := by ext n; ring
      rw [this]; exact hu.mul_left _
    apply summableLocallyUniformlyOn_of_norm_le hu_k
    intro n w hw
    rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball hw]
    exact hcauchy k n w hw
  have hdiff_k : ∀ n : ℕ, ∀ k : ℕ, ∀ w : ℂ, k ≤ m → w ∈ Metric.ball (0 : ℂ) r →
      DifferentiableAt ℂ (iteratedDerivWithin k (fun z => f n z) (Metric.ball 0 r)) w := by
    intro n k w _ hw
    have heq : iteratedDerivWithin k (f n) (Metric.ball 0 r) =ᶠ[nhds w] iteratedDeriv k (f n) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact iteratedDerivWithin_of_isOpen Metric.isOpen_ball hz
    have hd : DifferentiableAt ℂ (iteratedDeriv k (f n)) w :=
      ((differentiableOn_iteratedDeriv ((hdiff n).mono (Metric.ball_subset_ball (le_of_lt hrR)))
        Metric.isOpen_ball k) w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    exact hd.congr_of_eventuallyEq heq
  have heq_tsum := iteratedDerivWithin_tsum m Metric.isOpen_ball h0_mem hsum_pt hloc hdiff_k
  rw [iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0_mem] at heq_tsum
  have hcongr : (∑' n : ℕ, iteratedDerivWithin m (f n) (Metric.ball 0 r) 0) =
      ∑' n : ℕ, iteratedDeriv m (f n) 0 := by
    congr 1; ext n
    exact iteratedDerivWithin_of_isOpen Metric.isOpen_ball h0_mem
  rw [hcongr] at heq_tsum
  have hsum_m : Summable (fun n : ℕ => iteratedDeriv m (f n) 0) := by
    have hu_m : Summable (fun n => (m.factorial : ℝ) * u n / δ ^ m) := by
      have : (fun n => (m.factorial : ℝ) * u n / δ ^ m) =
          fun n => ((m.factorial : ℝ) / δ ^ m) * u n := by ext n; ring
      rw [this]; exact hu.mul_left _
    exact Summable.of_norm_bounded hu_m (fun n => hcauchy m n 0 h0_mem)
  rw [heq_tsum]
  exact hsum_m.hasSum

private lemma iteratedDeriv_re_comp_ofReal {F : ℂ → ℂ} {r : ℝ} (_hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) :
    ∀ m : ℕ, ∀ x : ℝ, |x| < r →
      iteratedDeriv m (fun y : ℝ => (F y).re) x = (iteratedDeriv m F x).re := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hnhds : Set.Ioo (-r) r ∈ nhds x := Ioo_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2
      have hev : iteratedDeriv k (fun y : ℝ => (F y).re) =ᶠ[nhds x]
          fun y : ℝ => (iteratedDeriv k F y).re := by
        filter_upwards [hnhds] with y hy
        exact ih y (abs_lt.mpr hy)
      rw [hev.deriv_eq]
      have hx_mem : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hx
      have hdk : DifferentiableAt ℂ (iteratedDeriv k F) (x : ℂ) :=
        ((differentiableOn_iteratedDeriv hF Metric.isOpen_ball k) (x : ℂ) hx_mem).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx_mem)
      have hd_re : HasDerivAt (fun y : ℝ => (iteratedDeriv k F y).re) (deriv (iteratedDeriv k F) x).re x := by
        have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdk.hasDerivAt.comp_ofReal
        simpa [Function.comp_def, Complex.reCLM_apply] using h1
      exact hd_re.deriv

private lemma iteratedDeriv_comp_const_mul_ball {F : ℂ → ℂ} {r : ℝ} (_hr : 0 < r)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) (c : ℂ) :
    ∀ m : ℕ, ∀ z : ℂ, ‖c * z‖ < r →
      iteratedDeriv m (fun w => F (c * w)) z = c ^ m * iteratedDeriv m F (c * z) := by
  intro m
  induction m with
  | zero => intro z _; simp
  | succ k ih =>
      intro z hz
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hopen : IsOpen {w : ℂ | ‖c * w‖ < r} :=
        isOpen_lt (continuous_const.mul continuous_id).norm continuous_const
      have hev : iteratedDeriv k (fun w => F (c * w)) =ᶠ[nhds z]
          fun w => c ^ k * iteratedDeriv k F (c * w) := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact ih w hw
      rw [hev.deriv_eq]
      have hcz : c * z ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right]; exact hz
      have hdk : DifferentiableAt ℂ (iteratedDeriv k F) (c * z) :=
        ((differentiableOn_iteratedDeriv hF Metric.isOpen_ball k) (c * z) hcz).differentiableAt
          (Metric.isOpen_ball.mem_nhds hcz)
      have hd : HasDerivAt (fun w => c ^ k * iteratedDeriv k F (c * w))
          (c ^ k * (deriv (iteratedDeriv k F) (c * z) * (c * 1))) z :=
        (hdk.hasDerivAt.comp z ((hasDerivAt_id z).const_mul c)).const_mul (c ^ k)
      rw [hd.deriv, pow_succ]; ring

private lemma iteratedDeriv_pow_zero (n m : ℕ) :
    iteratedDeriv m (fun z : ℂ => z ^ n) 0 = if m = n then (n.factorial : ℂ) else 0 := by
  rw [iteratedDeriv_pow]
  by_cases hmn : m = n
  · subst hmn
    simp [Nat.descFactorial_self]
  · simp only [if_neg hmn]
    by_cases hlt : n < m
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · have hpos : n - m ≠ 0 := by omega
      simp [zero_pow hpos]

/-! ### Part 2: `sincC`, `invSincC`, `N_fun`, `PhiC` and Rationality of Derivatives at `0` -/

private noncomputable def sincC (z : ℂ) : ℂ :=
  ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n + 1).factorial : ℂ)

private lemma mul_sincC_eq_sin (z : ℂ) : z * sincC z = Complex.sin z := by
  unfold sincC
  rw [← tsum_mul_left]
  have hcongr : (fun n : ℕ => z * ((-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n + 1).factorial : ℂ))) =
      fun n : ℕ => (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) := by
    ext n; rw [pow_succ]; ring
  rw [hcongr]
  exact (Complex.hasSum_sin z).tsum_eq

private lemma sincC_zero : sincC 0 = 1 := by
  unfold sincC
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow (by omega : 2 * n ≠ 0)]

private lemma differentiableOn_sincC (R : ℝ) (hR : 0 < R) :
    DifferentiableOn ℂ sincC (Metric.ball 0 R) := by
  have hu : Summable (fun n : ℕ => R ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) := by
    have h1 : Summable (fun m : ℕ => R ^ m / (m.factorial : ℝ)) := Real.summable_pow_div_factorial R
    have h2 : Summable (fun n : ℕ => R ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
      h1.comp_injective (fun _ _ h => by omega)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h2
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega : 2 * n ≤ 2 * n + 1)
  refine Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ?_) Metric.isOpen_ball (fun n w hw => ?_)
  · exact ((differentiableOn_const _).mul (differentiableOn_id.pow _)).div_const _
  · rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hw) _) (by positivity)

private lemma sincC_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) Real.pi) : sincC z ≠ 0 := by
  by_cases hz0 : z = 0
  · rw [hz0, sincC_zero]; exact one_ne_zero
  · intro h0
    have hsin0 : Complex.sin z = 0 := by rw [← mul_sincC_eq_sin, h0, mul_zero]
    rw [Complex.sin_eq_zero_iff] at hsin0
    rcases hsin0 with ⟨k, hk⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hnorm : ‖z‖ = |(k : ℝ)| * Real.pi := by
      simp only [hk, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    have hk0 : k = 0 := by
      by_contra hkn
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
      nlinarith [Real.pi_pos]
    rw [hk0] at hk; simp at hk; exact hz0 hk

private lemma iteratedDeriv_sincC_zero (m : ℕ) :
    iteratedDeriv m sincC 0 =
      if Even m then (-1 : ℂ) ^ (m / 2) / ((m + 1 : ℕ) : ℂ) else 0 := by
  have hu : Summable (fun n : ℕ => (2 : ℝ) ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) := by
    have h1 : Summable (fun k : ℕ => (2 : ℝ) ^ k / (k.factorial : ℝ)) := Real.summable_pow_div_factorial 2
    have h2 : Summable (fun n : ℕ => (2 : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ)) :=
      h1.comp_injective (fun _ _ h => by omega)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h2
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.factorial_le (by omega : 2 * n ≤ 2 * n + 1)
  have hsum := iteratedDeriv_tsum_ball (f := fun n z => (-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n + 1).factorial : ℂ))
    (r := 1) (R := 2) (by norm_num) (by norm_num) hu
    (fun n => ((differentiableOn_const _).mul (differentiableOn_id.pow _)).div_const _)
    (fun n w hw => by
      rw [Metric.mem_ball, dist_zero_right] at hw
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) (le_of_lt hw) _) (by positivity)) m
  have hterm : ∀ n : ℕ,
      iteratedDeriv m (fun z : ℂ => (-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n + 1).factorial : ℂ)) 0 =
        if m = 2 * n then (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) else 0 := by
    intro n
    have hfun : (fun z : ℂ => (-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n + 1).factorial : ℂ)) =
        fun z : ℂ => ((-1 : ℂ) ^ n / ((2 * n + 1).factorial : ℂ)) * z ^ (2 * n) := by ext z; ring
    rw [hfun, iteratedDeriv_const_mul _ ((contDiff_id.pow (2 * n)).contDiffAt), iteratedDeriv_pow_zero]
    split_ifs with hm
    · have hfac : ((2 * n + 1).factorial : ℂ) = ((2 * n + 1 : ℕ) : ℂ) * ((2 * n).factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ (2 * n)
      have hne : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne1 : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hfac]; field_simp [hne, hne1]
    · simp
  have hts : iteratedDeriv m sincC 0 = ∑' n : ℕ, if m = 2 * n then (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) else 0 := by
    change iteratedDeriv m (fun z => ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (2 * n) / ((2 * n + 1).factorial : ℂ)) 0 = _
    rw [← hsum.tsum_eq]
    congr 1; ext n; exact hterm n
  rw [hts]
  by_cases he : Even m
  · rw [if_pos he]
    rcases he with ⟨k, rfl⟩
    have h2k : k + k = 2 * k := by omega
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    rw [tsum_eq_single k]
    · simp [h2k]
    · intro n hn
      have : k + k ≠ 2 * n := by omega
      simp [this]
  · rw [if_neg he]
    have hall : (fun n : ℕ => if m = 2 * n then (-1 : ℂ) ^ n / ((2 * n + 1 : ℕ) : ℂ) else 0) = fun _ => 0 := by
      ext n
      have hne : m ≠ 2 * n := fun h => he ⟨n, by omega⟩
      simp [hne]
    rw [hall, tsum_zero]

private lemma exists_rat_iteratedDeriv_sincC (m : ℕ) :
    ∃ q : ℚ, iteratedDeriv m sincC 0 = (q : ℂ) := by
  rw [iteratedDeriv_sincC_zero]
  by_cases he : Even m
  · refine ⟨(-1 : ℚ) ^ (m / 2) / ((m + 1 : ℕ) : ℚ), ?_⟩
    simp [he]
  · exact ⟨0, by simp [he]⟩

private noncomputable def invSincC (z : ℂ) : ℂ := (sincC z)⁻¹

private lemma differentiableOn_invSincC : DifferentiableOn ℂ invSincC (Metric.ball 0 Real.pi) :=
  (differentiableOn_sincC Real.pi Real.pi_pos).inv (fun _ hz => sincC_ne_zero hz)

private lemma invSincC_zero : invSincC 0 = 1 := by
  simp [invSincC, sincC_zero]

private lemma invSincC_eq_div_sin {z : ℂ} (hz : z ≠ 0) : invSincC z = z / Complex.sin z := by
  rw [← mul_sincC_eq_sin, invSincC]
  field_simp [hz]

private lemma iteratedDeriv_invSincC_rec (m : ℕ) :
    iteratedDeriv m invSincC 0 =
      (if m = 0 then (1 : ℂ) else 0) -
        ∑ i ∈ Finset.range m,
          (Nat.choose m i : ℂ) * iteratedDeriv i invSincC 0 * iteratedDeriv (m - i) sincC 0 := by
  have hev : (invSincC * sincC) =ᶠ[nhds (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self Real.pi_pos)] with z hz
    simp only [Pi.mul_apply, invSincC, inv_mul_cancel₀ (sincC_ne_zero hz)]
  have hmul := hev.iteratedDeriv_eq m
  rw [iteratedDeriv_const] at hmul
  have hcd1 : ContDiffAt ℂ (m : WithTop ℕ∞) invSincC 0 :=
    contDiffAt_of_differentiableOn_ball differentiableOn_invSincC (Metric.mem_ball_self Real.pi_pos) m
  have hcd2 : ContDiffAt ℂ (m : WithTop ℕ∞) sincC 0 :=
    contDiffAt_of_differentiableOn_ball (differentiableOn_sincC Real.pi Real.pi_pos) (Metric.mem_ball_self Real.pi_pos) m
  rw [iteratedDeriv_mul hcd1 hcd2, Finset.sum_range_succ] at hmul
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero, sincC_zero, mul_one] at hmul
  exact eq_sub_of_add_eq' hmul

private lemma exists_rat_iteratedDeriv_invSincC (m : ℕ) :
    ∃ q : ℚ, iteratedDeriv m invSincC 0 = (q : ℂ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      rw [iteratedDeriv_invSincC_rec]
      have hsum_rat : ∃ s : ℚ,
          (∑ i ∈ Finset.range m,
            (Nat.choose m i : ℂ) * iteratedDeriv i invSincC 0 * iteratedDeriv (m - i) sincC 0) = (s : ℂ) := by
        have hterm : ∀ i ∈ Finset.range m, ∃ r : ℚ,
            (Nat.choose m i : ℂ) * iteratedDeriv i invSincC 0 * iteratedDeriv (m - i) sincC 0 = (r : ℂ) := by
          intro i hi
          obtain ⟨q1, hq1⟩ := ih i (Finset.mem_range.mp hi)
          obtain ⟨q2, hq2⟩ := exists_rat_iteratedDeriv_sincC (m - i)
          exact ⟨(Nat.choose m i : ℚ) * q1 * q2, by rw [hq1, hq2]; push_cast; ring⟩
        choose r hr using hterm
        refine ⟨∑ i ∈ (Finset.range m).attach, r i.1 i.2, ?_⟩
        rw [Rat.cast_sum, ← Finset.sum_attach (Finset.range m)]
        exact Finset.sum_congr rfl (fun i _ => hr i.1 i.2)
      obtain ⟨s, hs⟩ := hsum_rat
      refine ⟨(if m = 0 then (1 : ℚ) else 0) - s, ?_⟩
      rw [hs]; split_ifs <;> push_cast <;> ring

private lemma iteratedDeriv_invSincC_small :
    iteratedDeriv 0 invSincC 0 = 1 ∧
    iteratedDeriv 1 invSincC 0 = 0 ∧
    iteratedDeriv 2 invSincC 0 = 1 / 3 ∧
    iteratedDeriv 3 invSincC 0 = 0 := by
  have hs0 : iteratedDeriv 0 sincC 0 = 1 := by simp [sincC_zero]
  have hs1 : iteratedDeriv 1 sincC 0 = 0 := by rw [iteratedDeriv_sincC_zero]; norm_num
  have hs2 : iteratedDeriv 2 sincC 0 = -(1 / 3 : ℂ) := by
    rw [iteratedDeriv_sincC_zero]
    have : Even (2 : ℕ) := ⟨1, rfl⟩
    simp [this]; norm_num
  have hs3 : iteratedDeriv 3 sincC 0 = 0 := by
    rw [iteratedDeriv_sincC_zero]
    have : ¬ Even (3 : ℕ) := by decide
    simp [this]
  have h0 : iteratedDeriv 0 invSincC 0 = 1 := by simp [invSincC_zero]
  have h1 : iteratedDeriv 1 invSincC 0 = 0 := by
    rw [iteratedDeriv_invSincC_rec 1, Finset.sum_range_one]; simp [h0, hs1]
  have h2 : iteratedDeriv 2 invSincC 0 = 1 / 3 := by
    rw [iteratedDeriv_invSincC_rec 2, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1, hs1, hs2]
  have h3 : iteratedDeriv 3 invSincC 0 = 0 := by
    rw [iteratedDeriv_invSincC_rec 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1, h2, hs1, hs2, hs3]
  exact ⟨h0, h1, h2, h3⟩

private lemma iteratedDeriv_cos_add_two (m : ℕ) :
    iteratedDeriv (m + 2) Complex.cos = fun z => -iteratedDeriv m Complex.cos z := by
  induction m with
  | zero =>
      ext z
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
      have h1 : deriv Complex.cos = fun w => -Complex.sin w := by
        ext w; exact (Complex.hasDerivAt_cos w).deriv
      rw [h1]
      exact (Complex.hasDerivAt_sin z).neg.deriv
  | succ k ih =>
      ext z
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
      have hdiff : DifferentiableAt ℂ (iteratedDeriv k Complex.cos) z :=
        ((differentiableOn_iteratedDeriv Complex.differentiable_cos.differentiableOn isOpen_univ k)
          z (Set.mem_univ z)).differentiableAt Filter.univ_mem
      exact hdiff.hasDerivAt.neg.deriv

private lemma exists_rat_iteratedDeriv_cos (m : ℕ) :
    ∃ q : ℚ, iteratedDeriv m Complex.cos 0 = (q : ℂ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      match m with
      | 0 => exact ⟨1, by simp⟩
      | 1 =>
          refine ⟨0, ?_⟩
          rw [iteratedDeriv_one, (Complex.hasDerivAt_cos 0).deriv]; simp
      | k + 2 =>
          obtain ⟨q, hq⟩ := ih k (by omega)
          refine ⟨-q, ?_⟩
          rw [iteratedDeriv_cos_add_two]
          dsimp only
          rw [hq]; push_cast; rfl

private lemma iteratedDeriv_cos_small :
    iteratedDeriv 0 Complex.cos 0 = 1 ∧
    iteratedDeriv 1 Complex.cos 0 = 0 ∧
    iteratedDeriv 2 Complex.cos 0 = -1 ∧
    iteratedDeriv 3 Complex.cos 0 = 0 := by
  have h0 : iteratedDeriv 0 Complex.cos 0 = 1 := by simp
  have h1 : iteratedDeriv 1 Complex.cos 0 = 0 := by
    rw [iteratedDeriv_one, (Complex.hasDerivAt_cos 0).deriv]; simp
  have h2 : iteratedDeriv 2 Complex.cos 0 = -1 := by
    rw [iteratedDeriv_cos_add_two 0]; dsimp only; rw [h0]
  have h3 : iteratedDeriv 3 Complex.cos 0 = 0 := by
    rw [iteratedDeriv_cos_add_two 1]; dsimp only; rw [h1, neg_zero]
  exact ⟨h0, h1, h2, h3⟩

private noncomputable def cosThird (u : ℂ) : ℂ := Complex.cos ((1 / 3 : ℂ) * u)

private lemma exists_rat_iteratedDeriv_cosThird (m : ℕ) :
    ∃ q : ℚ, iteratedDeriv m cosThird 0 = (q : ℂ) := by
  have h := iteratedDeriv_comp_const_mul_ball (r := 1) (by norm_num)
    (Complex.differentiable_cos.differentiableOn.mono (Set.subset_univ _)) (1 / 3 : ℂ) m 0 (by simp)
  simp only [mul_zero] at h
  obtain ⟨q, hq⟩ := exists_rat_iteratedDeriv_cos m
  refine ⟨(1 / 3 : ℚ) ^ m * q, ?_⟩
  change iteratedDeriv m (fun w => Complex.cos ((1 / 3 : ℂ) * w)) 0 = _
  rw [h, hq]; push_cast; rfl

private lemma iteratedDeriv_cosThird_small :
    iteratedDeriv 0 cosThird 0 = 1 ∧
    iteratedDeriv 1 cosThird 0 = 0 ∧
    iteratedDeriv 2 cosThird 0 = -(1 / 9 : ℂ) ∧
    iteratedDeriv 3 cosThird 0 = 0 := by
  have hsc : ∀ m, iteratedDeriv m cosThird 0 = (1 / 3 : ℂ) ^ m * iteratedDeriv m Complex.cos 0 := fun m => by
    have h := iteratedDeriv_comp_const_mul_ball (r := 1) (by norm_num)
      (Complex.differentiable_cos.differentiableOn.mono (Set.subset_univ _)) (1 / 3 : ℂ) m 0 (by simp)
    simp only [mul_zero] at h
    exact h
  obtain ⟨h0, h1, h2, h3⟩ := iteratedDeriv_cos_small
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsc 0, h0]; norm_num
  · rw [hsc 1, h1]; norm_num
  · rw [hsc 2, h2]; norm_num
  · rw [hsc 3, h3]; norm_num

private noncomputable def B_fun (u : ℂ) : ℂ :=
  -1 + (3 / 4 : ℂ) * cosThird u + (1 / 4 : ℂ) * invSincC u

private noncomputable def N_fun (u : ℂ) : ℂ := invSincC u * B_fun u

private lemma differentiableOn_B_fun : DifferentiableOn ℂ B_fun (Metric.ball 0 Real.pi) := by
  have hcos : DifferentiableOn ℂ cosThird (Metric.ball 0 Real.pi) :=
    (Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn
  exact ((differentiableOn_const _).add (hcos.const_mul _)).add (differentiableOn_invSincC.const_mul _)

private lemma differentiableOn_N_fun : DifferentiableOn ℂ N_fun (Metric.ball 0 Real.pi) :=
  differentiableOn_invSincC.mul differentiableOn_B_fun

private lemma iteratedDeriv_B_fun_eq (m : ℕ) :
    iteratedDeriv m B_fun 0 =
      (if m = 0 then (-1 : ℂ) else 0) +
        (3 / 4 : ℂ) * iteratedDeriv m cosThird 0 +
        (1 / 4 : ℂ) * iteratedDeriv m invSincC 0 := by
  have hcd_cos : ContDiffAt ℂ (m : WithTop ℕ∞) cosThird 0 :=
    contDiffAt_of_differentiableOn_ball
      ((Complex.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id)).differentiableOn)
      (Metric.mem_ball_self Real.pi_pos) m
  have hcd_inv : ContDiffAt ℂ (m : WithTop ℕ∞) invSincC 0 :=
    contDiffAt_of_differentiableOn_ball differentiableOn_invSincC (Metric.mem_ball_self Real.pi_pos) m
  have hcd_cos_mul : ContDiffAt ℂ (m : WithTop ℕ∞) (fun u => (3 / 4 : ℂ) * cosThird u) 0 :=
    contDiffAt_const.mul hcd_cos
  have hcd1 : ContDiffAt ℂ (m : WithTop ℕ∞) (fun u => (-1 : ℂ) + (3 / 4 : ℂ) * cosThird u) 0 :=
    contDiffAt_const.add hcd_cos_mul
  have hcd2 : ContDiffAt ℂ (m : WithTop ℕ∞) (fun u => (1 / 4 : ℂ) * invSincC u) 0 :=
    contDiffAt_const.mul hcd_inv
  have h1 : iteratedDeriv m B_fun 0 =
      iteratedDeriv m (fun u => (-1 : ℂ) + (3 / 4 : ℂ) * cosThird u) 0 +
      iteratedDeriv m (fun u => (1 / 4 : ℂ) * invSincC u) 0 :=
    iteratedDeriv_add hcd1 hcd2
  have h2 : iteratedDeriv m (fun u => (-1 : ℂ) + (3 / 4 : ℂ) * cosThird u) 0 =
      iteratedDeriv m (fun _ : ℂ => (-1 : ℂ)) 0 + iteratedDeriv m (fun u => (3 / 4 : ℂ) * cosThird u) 0 :=
    iteratedDeriv_add contDiffAt_const hcd_cos_mul
  rw [h1, h2, iteratedDeriv_const, iteratedDeriv_const_mul _ hcd_cos, iteratedDeriv_const_mul _ hcd_inv]

private lemma exists_rat_iteratedDeriv_N_fun (m : ℕ) :
    ∃ q : ℚ, iteratedDeriv m N_fun 0 = (q : ℂ) := by
  have hcd1 : ContDiffAt ℂ (m : WithTop ℕ∞) invSincC 0 :=
    contDiffAt_of_differentiableOn_ball differentiableOn_invSincC (Metric.mem_ball_self Real.pi_pos) m
  have hcd2 : ContDiffAt ℂ (m : WithTop ℕ∞) B_fun 0 :=
    contDiffAt_of_differentiableOn_ball differentiableOn_B_fun (Metric.mem_ball_self Real.pi_pos) m
  have hmul : iteratedDeriv m N_fun 0 =
      ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℂ) * iteratedDeriv i invSincC 0 * iteratedDeriv (m - i) B_fun 0 :=
    iteratedDeriv_mul hcd1 hcd2
  rw [hmul]
  have hterm : ∀ i ∈ Finset.range (m + 1), ∃ r : ℚ,
      (Nat.choose m i : ℂ) * iteratedDeriv i invSincC 0 * iteratedDeriv (m - i) B_fun 0 = (r : ℂ) := by
    intro i _
    obtain ⟨q1, hq1⟩ := exists_rat_iteratedDeriv_invSincC i
    obtain ⟨q2, hq2⟩ := exists_rat_iteratedDeriv_cosThird (m - i)
    obtain ⟨q3, hq3⟩ := exists_rat_iteratedDeriv_invSincC (m - i)
    refine ⟨(Nat.choose m i : ℚ) * q1 * ((if m - i = 0 then (-1 : ℚ) else 0) + (3 / 4 : ℚ) * q2 + (1 / 4 : ℚ) * q3), ?_⟩
    rw [hq1, iteratedDeriv_B_fun_eq, hq2, hq3]
    split_ifs <;> push_cast <;> ring
  choose r hr using hterm
  refine ⟨∑ i ∈ (Finset.range (m + 1)).attach, r i.1 i.2, ?_⟩
  rw [Rat.cast_sum, ← Finset.sum_attach (Finset.range (m + 1))]
  exact Finset.sum_congr rfl (fun i _ => hr i.1 i.2)

private lemma iteratedDeriv_N_fun_small :
    iteratedDeriv 0 N_fun 0 = 0 ∧
    iteratedDeriv 1 N_fun 0 = 0 ∧
    iteratedDeriv 2 N_fun 0 = 0 ∧
    iteratedDeriv 3 N_fun 0 = 0 := by
  obtain ⟨hi0, hi1, hi2, hi3⟩ := iteratedDeriv_invSincC_small
  obtain ⟨hc0, hc1, hc2, hc3⟩ := iteratedDeriv_cosThird_small
  have hB0 : iteratedDeriv 0 B_fun 0 = 0 := by rw [iteratedDeriv_B_fun_eq, hc0, hi0]; norm_num
  have hB1 : iteratedDeriv 1 B_fun 0 = 0 := by rw [iteratedDeriv_B_fun_eq, hc1, hi1]; norm_num
  have hB2 : iteratedDeriv 2 B_fun 0 = 0 := by rw [iteratedDeriv_B_fun_eq, hc2, hi2]; norm_num
  have hB3 : iteratedDeriv 3 B_fun 0 = 0 := by rw [iteratedDeriv_B_fun_eq, hc3, hi3]; norm_num
  have hmul : ∀ m : ℕ, iteratedDeriv m N_fun 0 =
      ∑ i ∈ Finset.range (m + 1), (Nat.choose m i : ℂ) * iteratedDeriv i invSincC 0 * iteratedDeriv (m - i) B_fun 0 := by
    intro m
    have hcd1 : ContDiffAt ℂ (m : WithTop ℕ∞) invSincC 0 :=
      contDiffAt_of_differentiableOn_ball differentiableOn_invSincC (Metric.mem_ball_self Real.pi_pos) m
    have hcd2 : ContDiffAt ℂ (m : WithTop ℕ∞) B_fun 0 :=
      contDiffAt_of_differentiableOn_ball differentiableOn_B_fun (Metric.mem_ball_self Real.pi_pos) m
    exact iteratedDeriv_mul hcd1 hcd2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul 0, Finset.sum_range_one]; simp [hB0]
  · rw [hmul 1, Finset.sum_range_succ, Finset.sum_range_one]; simp [hB0, hB1]
  · rw [hmul 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; simp [hB0, hB1, hB2]
  · rw [hmul 3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hB0, hB1, hB2, hB3]

private noncomputable def PhiC (u : ℂ) : ℂ :=
  ∑' m : ℕ, (iteratedDeriv (m + 4) N_fun 0 / ((m + 4).factorial : ℂ)) * u ^ m

private lemma div_five_halves_pow_mul_two_pow (C : ℝ) (n : ℕ) :
    (C / (5 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n = C * (4 / 5 : ℝ) ^ n := by
  rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
  have h : (2 : ℝ) / (5 / 2 : ℝ) = 4 / 5 := by norm_num
  rw [h]

private lemma N_fun_coeff_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖iteratedDeriv n N_fun 0 / (n.factorial : ℂ)‖ ≤ C / (5 / 2 : ℝ) ^ n := by
  have hsub : Metric.closedBall (0 : ℂ) (5 / 2) ⊆ Metric.ball (0 : ℂ) Real.pi := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have hpi : (5 / 2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (5 / 2)).exists_bound_of_continuousOn
    (differentiableOn_N_fun.mono hsub).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun n => ?_⟩
  have hcc : DiffContOnCl ℂ N_fun (Metric.ball 0 (5 / 2)) :=
    ⟨(differentiableOn_N_fun.mono hsub).mono Metric.ball_subset_closedBall,
      (differentiableOn_N_fun.mono hsub).continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num : (0 : ℝ) < 5 / 2)
    hcc (fun z hz => (hM z (Metric.sphere_subset_closedBall hz)).trans (le_max_left M 0))
  rw [norm_div, Complex.norm_natCast]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac]
  calc ‖iteratedDeriv n N_fun 0‖ ≤ (n.factorial : ℝ) * max M 0 / (5 / 2 : ℝ) ^ n := hc
    _ = max M 0 / (5 / 2 : ℝ) ^ n * (n.factorial : ℝ) := by ring

private lemma differentiableOn_PhiC : DifferentiableOn ℂ PhiC (Metric.ball 0 2) := by
  obtain ⟨C, hC, hcb⟩ := N_fun_coeff_bound
  have hu : Summable (fun m : ℕ => (C / (5 / 2 : ℝ) ^ 4) * ((4 / 5 : ℝ) ^ m)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Complex.differentiableOn_tsum_of_summable_norm hu (fun m => ?_) Metric.isOpen_ball (fun m u hu_mem => ?_)
  · exact (differentiableOn_const _).mul (differentiableOn_id.pow _)
  · rw [Metric.mem_ball, dist_zero_right] at hu_mem
    rw [norm_mul, norm_pow]
    have h1 := hcb (m + 4)
    have hpow : ‖u‖ ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu_mem) _
    calc ‖iteratedDeriv (m + 4) N_fun 0 / ((m + 4).factorial : ℂ)‖ * ‖u‖ ^ m
        ≤ (C / (5 / 2 : ℝ) ^ (m + 4)) * (2 : ℝ) ^ m :=
          mul_le_mul h1 hpow (by positivity) (by positivity)
      _ = ((C / (5 / 2 : ℝ) ^ 4) / (5 / 2 : ℝ) ^ m) * (2 : ℝ) ^ m := by
          rw [pow_add, div_div, mul_comm ((5 / 2 : ℝ) ^ 4)]
      _ = (C / (5 / 2 : ℝ) ^ 4) * (4 / 5 : ℝ) ^ m := div_five_halves_pow_mul_two_pow _ m

private lemma mul_PhiC_eq_N_fun {u : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) 2) :
    u ^ 4 * PhiC u = N_fun u := by
  have hpi : Metric.ball (0 : ℂ) 2 ⊆ Metric.ball (0 : ℂ) Real.pi :=
    Metric.ball_subset_ball (by linarith [Real.pi_gt_three])
  have htay := Complex.taylorSeries_eq_on_ball differentiableOn_N_fun (hpi hu)
  simp only [sub_zero, smul_eq_mul] at htay
  have hcongr : (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * (u ^ n * iteratedDeriv n N_fun 0))) =
      fun n : ℕ => (iteratedDeriv n N_fun 0 / (n.factorial : ℂ)) * u ^ n := by
    ext n; ring
  rw [hcongr] at htay
  obtain ⟨C, hC, hcb⟩ := N_fun_coeff_bound
  have hsum : Summable (fun n : ℕ => (iteratedDeriv n N_fun 0 / (n.factorial : ℂ)) * u ^ n) := by
    have hdom : Summable (fun n : ℕ => C * (4 / 5 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
    apply Summable.of_norm_bounded hdom
    intro n
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [norm_mul, norm_pow]
    calc ‖iteratedDeriv n N_fun 0 / (n.factorial : ℂ)‖ * ‖u‖ ^ n
        ≤ (C / (5 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
          mul_le_mul (hcb n) (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu) _) (by positivity) (by positivity)
      _ = C * (4 / 5 : ℝ) ^ n := div_five_halves_pow_mul_two_pow C n
  have hsplit := hsum.sum_add_tsum_nat_add 4
  obtain ⟨hn0, hn1, hn2, hn3⟩ := iteratedDeriv_N_fun_small
  have hfin : (∑ i ∈ Finset.range 4, (iteratedDeriv i N_fun 0 / (i.factorial : ℂ)) * u ^ i) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [hn0, hn1, hn2, hn3]
  rw [hfin, zero_add, htay] at hsplit
  rw [← hsplit, PhiC, ← tsum_mul_left]
  congr 1; ext m; rw [pow_add]; ring

private lemma exists_rat_iteratedDeriv_PhiC (m : ℕ) :
    ∃ q : ℚ, iteratedDeriv m PhiC 0 = (q : ℂ) := by
  obtain ⟨C, hC, hcb⟩ := N_fun_coeff_bound
  have hu : Summable (fun k : ℕ => (C / (5 / 2 : ℝ) ^ 4) * ((4 / 5 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum := iteratedDeriv_tsum_ball
    (f := fun k u => (iteratedDeriv (k + 4) N_fun 0 / ((k + 4).factorial : ℂ)) * u ^ k)
    (r := 1) (R := 2) (by norm_num) (by norm_num) hu
    (fun k => (differentiableOn_const _).mul (differentiableOn_id.pow _))
    (fun k u hu_mem => by
      rw [Metric.mem_ball, dist_zero_right] at hu_mem
      rw [norm_mul, norm_pow]
      calc ‖iteratedDeriv (k + 4) N_fun 0 / ((k + 4).factorial : ℂ)‖ * ‖u‖ ^ k
          ≤ (C / (5 / 2 : ℝ) ^ (k + 4)) * (2 : ℝ) ^ k :=
            mul_le_mul (hcb (k + 4)) (pow_le_pow_left₀ (norm_nonneg u) (le_of_lt hu_mem) _) (by positivity) (by positivity)
        _ = ((C / (5 / 2 : ℝ) ^ 4) / (5 / 2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
            rw [pow_add, div_div, mul_comm ((5 / 2 : ℝ) ^ 4)]
        _ = (C / (5 / 2 : ℝ) ^ 4) * (4 / 5 : ℝ) ^ k := div_five_halves_pow_mul_two_pow _ k) m
  have hts : iteratedDeriv m PhiC 0 =
      (m.factorial : ℂ) * (iteratedDeriv (m + 4) N_fun 0 / ((m + 4).factorial : ℂ)) := by
    change iteratedDeriv m (fun z => ∑' k : ℕ, (iteratedDeriv (k + 4) N_fun 0 / ((k + 4).factorial : ℂ)) * z ^ k) 0 = _
    rw [← hsum.tsum_eq]
    have hterm : ∀ k : ℕ,
        iteratedDeriv m (fun u => (iteratedDeriv (k + 4) N_fun 0 / ((k + 4).factorial : ℂ)) * u ^ k) 0 =
          if m = k then (m.factorial : ℂ) * (iteratedDeriv (k + 4) N_fun 0 / ((k + 4).factorial : ℂ)) else 0 := by
      intro k
      rw [iteratedDeriv_const_mul _ ((contDiff_id.pow k).contDiffAt), iteratedDeriv_pow_zero]
      split_ifs with hmk
      · subst hmk; ring
      · simp
    simp_rw [hterm]
    rw [tsum_eq_single m]
    · simp
    · intro k hk; simp [Ne.symm hk]
  obtain ⟨q, hq⟩ := exists_rat_iteratedDeriv_N_fun (m + 4)
  refine ⟨(m.factorial : ℚ) * (q / ((m + 4).factorial : ℚ)), ?_⟩
  rw [hts, hq]; push_cast; rfl

/-! ### Part 3: Complex Extension `gC`, Term-by-Term Differentiation, and Main Theorem -/

private noncomputable def gC (k : ℕ) (z : ℂ) : ℂ :=
  invSincC (Real.pi * z) *
    (∏ j ∈ Finset.Ico 1 k, (1 - z ^ 2 / (j : ℂ) ^ 2)) /
    ((Nat.choose (2 * k) k : ℂ) * (k : ℂ) ^ 2 * ((k : ℂ) ^ 2 - z ^ 2))

private lemma prod_Ico_succ_div (k : ℕ) (hk : 1 ≤ k) :
    ∏ j ∈ Finset.Ico 1 k, (((j + 1 : ℕ) : ℝ) / (j : ℝ)) = (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm, ih]
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      field_simp [hm_ne]

private lemma differentiableOn_gC (k : ℕ) (hk : 1 ≤ k) :
    DifferentiableOn ℂ (gC k) (Metric.ball 0 (3 / 4)) := by
  unfold gC
  have h1 : DifferentiableOn ℂ (fun z => invSincC (Real.pi * z)) (Metric.ball 0 (3 / 4)) := by
    have hmap : Set.MapsTo (fun z : ℂ => (Real.pi : ℂ) * z) (Metric.ball 0 (3 / 4)) (Metric.ball 0 Real.pi) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      nlinarith [Real.pi_pos]
    exact differentiableOn_invSincC.comp ((differentiableOn_const _).mul differentiableOn_id) hmap
  have h2 : DifferentiableOn ℂ (fun z => ∏ j ∈ Finset.Ico 1 k, (1 - z ^ 2 / (j : ℂ) ^ 2)) (Metric.ball 0 (3 / 4)) := by
    have hfp : DifferentiableOn ℂ (∏ j ∈ Finset.Ico 1 k, fun z : ℂ => 1 - z ^ 2 / (j : ℂ) ^ 2) (Metric.ball 0 (3 / 4)) :=
      DifferentiableOn.finsetProd (fun j _ =>
        (differentiableOn_const _).sub ((differentiableOn_id.pow 2).div_const _))
    exact hfp.congr (fun z _ => (Finset.prod_apply z (Finset.Ico 1 k) (fun j w => 1 - w ^ 2 / (j : ℂ) ^ 2)).symm)
  have h3 : DifferentiableOn ℂ (fun z : ℂ => (Nat.choose (2 * k) k : ℂ) * (k : ℂ) ^ 2 * ((k : ℂ) ^ 2 - z ^ 2))
      (Metric.ball 0 (3 / 4)) :=
    (differentiableOn_const _).mul ((differentiableOn_const _).sub (differentiableOn_id.pow 2))
  refine (h1.mul h2).div h3 (fun z hz => ?_)
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hch_ne : (Nat.choose (2 * k) k : ℂ) ≠ 0 := by
    have : 0 < (Nat.choose (2 * k) k : ℝ) := choose_two_mul_pos k
    exact_mod_cast (ne_of_gt this)
  have hk_ne : (k : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hdiff_ne : (k : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
    intro h0
    have heq : z ^ 2 = (k : ℂ) ^ 2 := (sub_eq_zero.mp h0).symm
    have hn : ‖z‖ ^ 2 = (k : ℝ) ^ 2 := by
      have := congrArg norm heq
      simpa [norm_pow, Complex.norm_natCast] using this
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [norm_nonneg z]
  exact mul_ne_zero (mul_ne_zero hch_ne hk_ne) hdiff_ne

private lemma gC_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      ‖gC (k + 1) z‖ ≤ M / (2 : ℝ) ^ (k + 1) := by
  have hmap : Set.MapsTo (fun z : ℂ => (Real.pi : ℂ) * z) (Metric.closedBall 0 (1 / 2)) (Metric.ball 0 Real.pi) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
    nlinarith [Real.pi_pos]
  have hcont : ContinuousOn (fun z : ℂ => invSincC (Real.pi * z)) (Metric.closedBall 0 (1 / 2)) :=
    differentiableOn_invSincC.continuousOn.comp
      ((continuous_const.mul continuous_id).continuousOn) hmap
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn hcont
  let M0 : ℝ := max B 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  refine ⟨2 * M0, by positivity, fun k z hz => ?_⟩
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ) (1 / 2) := Metric.ball_subset_closedBall hz
  have hz_le : ‖z‖ ≤ 1 / 2 := by rwa [Metric.mem_closedBall, dist_zero_right] at hz_cl
  have hinv_le : ‖invSincC (Real.pi * z)‖ ≤ M0 := (hB z hz_cl).trans (le_max_left _ _)
  have hprod_le : ‖∏ j ∈ Finset.Ico 1 (k + 1), (1 - z ^ 2 / (j : ℂ) ^ 2)‖ ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [norm_prod, ← prod_Ico_succ_div (k + 1) (Nat.succ_pos k)]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have htri : ‖(1 : ℂ) - z ^ 2 / (j : ℂ) ^ 2‖ ≤ 1 + ‖z‖ ^ 2 / (j : ℝ) ^ 2 := by
      calc ‖(1 : ℂ) - z ^ 2 / (j : ℂ) ^ 2‖
          ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (j : ℂ) ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ ^ 2 / (j : ℝ) ^ 2 := by simp [norm_pow]
    have hstep : 1 + ‖z‖ ^ 2 / (j : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) / (j : ℝ) := by
      have hj_pos : (0 : ℝ) < j := by linarith
      have hj2_pos : (0 : ℝ) < (j : ℝ) ^ 2 := by positivity
      have hz2 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
      rw [le_div_iff₀ hj_pos]
      push_cast
      have : (1 + ‖z‖ ^ 2 / (j : ℝ) ^ 2) * (j : ℝ) = (j : ℝ) + ‖z‖ ^ 2 / (j : ℝ) := by
        field_simp [ne_of_gt hj_pos]
      rw [this]
      have : ‖z‖ ^ 2 / (j : ℝ) ≤ 1 := by rw [div_le_one hj_pos]; linarith
      linarith
    exact htri.trans hstep
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hdiff_ge : (3 / 4 : ℝ) ≤ ‖((k + 1 : ℕ) : ℂ) ^ 2 - z ^ 2‖ := by
    have hkn : ‖((k + 1 : ℕ) : ℂ) ^ 2‖ = ((k + 1 : ℕ) : ℝ) ^ 2 := by
      rw [norm_pow, Complex.norm_natCast]
    have h1 : (((k + 1 : ℕ) : ℝ) ^ 2) - ‖z‖ ^ 2 ≤ ‖((k + 1 : ℕ) : ℂ) ^ 2 - z ^ 2‖ := by
      have htri := norm_sub_norm_le (((k + 1 : ℕ) : ℂ) ^ 2) (z ^ 2)
      rw [hkn, norm_pow] at htri
      exact htri
    nlinarith [norm_nonneg z]
  have hden_ge : (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4) ≤
      ‖(Nat.choose (2 * (k + 1)) (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (((k + 1 : ℕ) : ℂ) ^ 2 - z ^ 2)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
    have hch := choose_two_mul_ge_two_pow (k + 1)
    have h1 : (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hch (by positivity)
    exact mul_le_mul h1 hdiff_ge (by norm_num) (by positivity)
  unfold gC
  rw [norm_div, norm_mul]
  have hnum_le : ‖invSincC (Real.pi * z)‖ * ‖∏ j ∈ Finset.Ico 1 (k + 1), (1 - z ^ 2 / (j : ℂ) ^ 2)‖ ≤
      M0 * ((k + 1 : ℕ) : ℝ) :=
    mul_le_mul hinv_le hprod_le (norm_nonneg _) hM0
  have hden_pos : 0 < (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4) := by positivity
  calc ‖invSincC (Real.pi * z)‖ * ‖∏ j ∈ Finset.Ico 1 (k + 1), (1 - z ^ 2 / (j : ℂ) ^ 2)‖ /
        ‖(Nat.choose (2 * (k + 1)) (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2 * (((k + 1 : ℕ) : ℂ) ^ 2 - z ^ 2)‖
      ≤ (M0 * ((k + 1 : ℕ) : ℝ)) / ((2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 * (3 / 4)) :=
        div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ ≤ (2 * M0) / (2 : ℝ) ^ (k + 1) := by
        rw [div_le_div_iff₀ hden_pos (by positivity)]
        have hfac : (1 : ℝ) ≤ (3 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) := by linarith
        have hnn : 0 ≤ M0 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by positivity
        nlinarith

private lemma gC_ofReal_eq (k : ℕ) {x : ℝ} (hx : |x| < 1 / 2) :
    gC (k + 1) (x : ℂ) = ((OMA.S_mo_508837.g ((k : ℝ) + 1) x : ℝ) : ℂ) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hprod1 : (∏ j ∈ Finset.Ico 1 (k + 1), (1 - (0 : ℂ) ^ 2 / (j : ℂ) ^ 2)) = 1 := by
      apply Finset.prod_eq_one; intro j _; simp
    unfold gC OMA.S_mo_508837.g
    rw [Complex.ofReal_zero, hprod1]
    simp only [mul_zero, invSincC_zero, one_mul, sub_zero, add_zero, zero_pow two_ne_zero]
    have hgam1 : Real.Gamma (2 * ((k : ℝ) + 1) + 1) = ((2 * (k + 1)).factorial : ℝ) := by
      have : 2 * ((k : ℝ) + 1) + 1 = ((2 * (k + 1) : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this, Real.Gamma_nat_eq_factorial]
    have hgam2 : Real.Gamma ((k : ℝ) + 1 + 1) = ((k + 1).factorial : ℝ) := by
      have : (k : ℝ) + 1 + 1 = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [this, Real.Gamma_nat_eq_factorial]
    have hch : ((2 * (k + 1)).factorial : ℝ) / (((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) =
        (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
      have hs : 2 * (k + 1) - (k + 1) = k + 1 := by omega
      rw [hs] at h1
      have hnat : ((2 * (k + 1)).factorial : ℝ) =
          (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) * (((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
        have : (2 * (k + 1)).factorial = Nat.choose (2 * (k + 1)) (k + 1) * ((k + 1).factorial * (k + 1).factorial) := by
          rw [← h1]; ring
        exact_mod_cast this
      have hne : (((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) ≠ 0 := by positivity
      rw [div_eq_iff hne]; exact hnat
    rw [hgam1, hgam2, hch]
    push_cast
    have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have hch_ne : (Nat.choose (2 * (k + 1)) (k + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (choose_two_mul_pos (k + 1)))
    field_simp [hk_ne, hch_ne]
  · have hg := g_eq_sin_mul (k := k + 1) (Nat.succ_pos k) hx0 (by linarith)
    have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast_k] at hg
    rw [hg]
    unfold gC uTerm
    have hpi_ne : ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) (Complex.ofReal_ne_zero.mpr hx0)
    rw [invSincC_eq_div_sin hpi_ne, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    push_cast
    have hch_ne : (Nat.choose (2 * (k + 1)) (k + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (choose_two_mul_pos (k + 1)))
    have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : k + 1 ≠ 0)
    have hdiff_ne : ((k : ℂ) + 1) ^ 2 - (x : ℂ) ^ 2 ≠ 0 := by
      have hreal : ((k : ℝ) + 1) ^ 2 - x ^ 2 ≠ 0 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [abs_lt.mp hx]
      exact_mod_cast hreal
    field_simp [hch_ne, hk_ne, hdiff_ne]

private lemma hasSum_iteratedDeriv_g_pi_pow (n : ℕ) (hn : 2 ≤ n) :
    ∃ q : ℚ, HasSum (fun k : ℕ => iteratedDeriv (2 * n - 4) (OMA.S_mo_508837.g ((k : ℝ) + 1)) 0)
      ((q : ℝ) * Real.pi ^ (2 * n)) := by
  let m : ℕ := 2 * n - 4
  let G : ℂ → ℂ := fun z => ∑' k : ℕ, gC (k + 1) z
  let H : ℂ → ℂ := fun z => (Real.pi : ℂ) ^ 4 * PhiC ((Real.pi : ℂ) * z)
  obtain ⟨M, hM, hgb⟩ := gC_bound
  have hu : Summable (fun k : ℕ => M / (2 : ℝ) ^ (k + 1)) := by
    have h1 : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hfun : (fun k : ℕ => M / (2 : ℝ) ^ (k + 1)) = fun k => (M / 2) * (1 / 2 : ℝ) ^ k := by
      ext k; rw [pow_succ, one_div, inv_pow]; ring
    rw [hfun]; exact h1.mul_left _
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 (1 / 2)) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun k => (differentiableOn_gC (k + 1) (Nat.succ_pos k)).mono (Metric.ball_subset_ball (by norm_num)))
      Metric.isOpen_ball (fun k z hz => hgb k z hz)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 (1 / 2)) := by
    have hmap : Set.MapsTo (fun z : ℂ => (Real.pi : ℂ) * z) (Metric.ball 0 (1 / 2)) (Metric.ball 0 2) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    exact (differentiableOn_PhiC.comp ((differentiableOn_const _).mul differentiableOn_id) hmap).const_mul _
  -- Step 1: Term-by-term m-th derivative of G at 0
  have hG_hasSum := iteratedDeriv_tsum_ball (f := fun k => gC (k + 1)) (u := fun k => M / (2 : ℝ) ^ (k + 1))
    (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num) hu
    (fun k => (differentiableOn_gC (k + 1) (Nat.succ_pos k)).mono (Metric.ball_subset_ball (by norm_num)))
    (fun k z hz => hgb k z hz) m
  -- Step 2: G(x) = H(x) for all real x ∈ (-1/4, 1/4)
  have hGH_nz : ∀ x : ℝ, x ≠ 0 → |x| < 1 / 2 → G (x : ℂ) = H (x : ℂ) := by
    intro x hx0 hx
    have hgs := hasSum_g_eq hx0 hx
    have hG_val : G (x : ℂ) = ((∑' k : ℕ, OMA.S_mo_508837.g ((k : ℝ) + 1) x : ℝ) : ℂ) := by
      dsimp only [G]
      simp_rw [gC_ofReal_eq _ hx]
      rw [Complex.ofReal_tsum]
    rw [hG_val, hgs.tsum_eq]
    have hux : ((Real.pi : ℂ) * (x : ℂ)) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos), Real.norm_eq_abs]
      have hpi : Real.pi < 4 := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    have hPhi := mul_PhiC_eq_N_fun hux
    have hpx_ne : ((Real.pi : ℂ) * (x : ℂ)) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)) (Complex.ofReal_ne_zero.mpr hx0)
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
    have hH_eq : (x : ℂ) ^ 4 * H (x : ℂ) = N_fun ((Real.pi : ℂ) * (x : ℂ)) := by
      dsimp only [H]
      calc (x : ℂ) ^ 4 * ((Real.pi : ℂ) ^ 4 * PhiC ((Real.pi : ℂ) * (x : ℂ)))
          = ((Real.pi : ℂ) * (x : ℂ)) ^ 4 * PhiC ((Real.pi : ℂ) * (x : ℂ)) := by ring
        _ = N_fun ((Real.pi : ℂ) * (x : ℂ)) := hPhi
    have hN_val : N_fun ((Real.pi : ℂ) * (x : ℂ)) =
        (((Real.pi * x / Real.sin (Real.pi * x)) *
          (-1 + (3 / 4) * Real.cos (Real.pi * x / 3) + (1 / 4) * (Real.pi * x / Real.sin (Real.pi * x))) : ℝ) : ℂ) := by
      unfold N_fun B_fun cosThird
      rw [invSincC_eq_div_sin hpx_ne, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
      have hcos : Complex.cos ((1 / 3 : ℂ) * ((Real.pi * x : ℝ) : ℂ)) = ((Real.cos (Real.pi * x / 3) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cos]; congr 1; push_cast; ring
      rw [hcos]; push_cast; ring
    have hH_eq' : H (x : ℂ) = N_fun ((Real.pi : ℂ) * (x : ℂ)) / (x : ℂ) ^ 4 :=
      eq_div_of_mul_eq (pow_ne_zero 4 hx_ne) (by rw [mul_comm]; exact hH_eq)
    rw [hH_eq', hN_val]
    push_cast; field_simp [hx_ne]
  have hGH_zero : G 0 = H 0 := by
    let seq : ℕ → ℂ := fun j => ((1 / (4 * ((j : ℝ) + 1)) : ℝ) : ℂ)
    have hseq_tend : Tendsto seq atTop (nhds 0) := by
      have hr : Tendsto (fun j : ℕ => (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1))) atTop (nhds 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 4 : ℝ)
      have hfun : (fun j : ℕ => (1 / (4 * ((j : ℝ) + 1)) : ℝ)) = fun j : ℕ => (1 / 4 : ℝ) * (1 / ((j : ℝ) + 1)) := by
        ext j
        have hj : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hj]
      rw [← hfun] at hr
      have hc : Tendsto (Complex.ofReal ∘ fun j : ℕ => (1 / (4 * ((j : ℝ) + 1)) : ℝ)) atTop (nhds (0 : ℂ)) := by
        simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hr
      exact hc
    have hG_cont : ContinuousAt G 0 :=
      (hG_diff.continuousOn 0 (Metric.mem_ball_self (by norm_num))).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have hH_cont : ContinuousAt H 0 :=
      (hH_diff.continuousOn 0 (Metric.mem_ball_self (by norm_num))).continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))
    have hG_tend : Tendsto (fun j => G (seq j)) atTop (nhds (G 0)) := hG_cont.tendsto.comp hseq_tend
    have hH_tend : Tendsto (fun j => H (seq j)) atTop (nhds (H 0)) := hH_cont.tendsto.comp hseq_tend
    have heq : (fun j => G (seq j)) = fun j => H (seq j) := by
      ext j
      apply hGH_nz
      · positivity
      · rw [abs_of_pos (by positivity)]
        have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [heq] at hG_tend
    exact tendsto_nhds_unique hG_tend hH_tend
  have hGH_real : ∀ x : ℝ, |x| < 1 / 2 → (G (x : ℂ)).re = (H (x : ℂ)).re := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, Complex.ofReal_zero, hGH_zero]
    · rw [hGH_nz x hx0 hx]
  -- Step 3: Take real parts of hG_hasSum and connect to iteratedDeriv m H 0
  have hSum_re : HasSum (fun k : ℕ => (iteratedDeriv m (gC (k + 1)) 0).re) (iteratedDeriv m G 0).re :=
    hG_hasSum.map Complex.reCLM Complex.reCLM.continuous
  have hterm_re : ∀ k : ℕ, (iteratedDeriv m (gC (k + 1)) 0).re =
      iteratedDeriv m (OMA.S_mo_508837.g ((k : ℝ) + 1)) 0 := by
    intro k
    have h1 := iteratedDeriv_re_comp_ofReal (r := 1 / 2) (by norm_num)
      ((differentiableOn_gC (k + 1) (Nat.succ_pos k)).mono (Metric.ball_subset_ball (by norm_num))) m 0 (by norm_num)
    simp only [Complex.ofReal_zero] at h1
    rw [← h1]
    have hev : (fun y : ℝ => (gC (k + 1) y).re) =ᶠ[nhds (0 : ℝ)] OMA.S_mo_508837.g ((k : ℝ) + 1) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      rw [gC_ofReal_eq k (abs_lt.mpr hy), Complex.ofReal_re]
    exact hev.iteratedDeriv_eq m
  have hGH_deriv : (iteratedDeriv m G 0).re = (iteratedDeriv m H 0).re := by
    have h1 := iteratedDeriv_re_comp_ofReal (r := 1 / 2) (by norm_num) hG_diff m 0 (by norm_num)
    have h2 := iteratedDeriv_re_comp_ofReal (r := 1 / 2) (by norm_num) hH_diff m 0 (by norm_num)
    simp only [Complex.ofReal_zero] at h1 h2
    rw [← h1, ← h2]
    have hev : (fun y : ℝ => (G y).re) =ᶠ[nhds (0 : ℝ)] (fun y : ℝ => (H y).re) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      exact hGH_real y (abs_lt.mpr hy)
    exact hev.iteratedDeriv_eq m
  -- Step 4: Evaluate (iteratedDeriv m H 0).re = q * π^(2n)
  obtain ⟨q, hq⟩ := exists_rat_iteratedDeriv_PhiC m
  have hH_deriv : iteratedDeriv m H 0 = (Real.pi : ℂ) ^ (2 * n) * (q : ℂ) := by
    have hcd_comp : ContDiffAt ℂ (m : WithTop ℕ∞) (fun w => PhiC ((Real.pi : ℂ) * w)) 0 := by
      have hmap : Set.MapsTo (fun z : ℂ => (Real.pi : ℂ) * z) (Metric.ball 0 (1 / 2)) (Metric.ball 0 2) := by
        intro z hz
        rw [Metric.mem_ball, dist_zero_right] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos)]
        nlinarith [Real.pi_pos, Real.pi_lt_four]
      exact contDiffAt_of_differentiableOn_ball
        (differentiableOn_PhiC.comp ((differentiableOn_const _).mul differentiableOn_id) hmap)
        (Metric.mem_ball_self (by norm_num)) m
    have h1 : iteratedDeriv m H 0 = (Real.pi : ℂ) ^ 4 * iteratedDeriv m (fun w => PhiC ((Real.pi : ℂ) * w)) 0 :=
      iteratedDeriv_const_mul _ hcd_comp
    have h2 := iteratedDeriv_comp_const_mul_ball (r := 2) (by norm_num) differentiableOn_PhiC (Real.pi : ℂ) m 0 (by simp)
    simp only [mul_zero] at h2
    rw [h1, h2, hq, ← mul_assoc, ← pow_add]
    have hexp : 4 + m = 2 * n := by dsimp only [m]; omega
    rw [hexp]
  have hH_re : (iteratedDeriv m H 0).re = (q : ℝ) * Real.pi ^ (2 * n) := by
    rw [hH_deriv]
    have hcast : (Real.pi : ℂ) ^ (2 * n) * (q : ℂ) = (((q : ℝ) * Real.pi ^ (2 * n) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  refine ⟨q, ?_⟩
  have hfun : (fun k : ℕ => (iteratedDeriv m (gC (k + 1)) 0).re) =
      fun k : ℕ => iteratedDeriv m (OMA.S_mo_508837.g ((k : ℝ) + 1)) 0 := funext hterm_re
  rw [hfun, hGH_deriv, hH_re] at hSum_re
  exact hSum_re

/-- Main proof of `MO 508837`: for every `n ≥ 2`, the series of `(2n - 4)`-th derivatives
of `g(k + 1, ·)` at `0` converges to a rational multiple of `(riemannZeta (2n)).re`. -/
theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    ∃ s : ℚ, HasSum (fun k : ℕ => iteratedDeriv (2 * n - 4) (OMA.S_mo_508837.g ((k : ℝ) + 1)) 0)
      ((s : ℝ) * (riemannZeta (2 * (n : ℂ))).re) := by
  intro n hn
  obtain ⟨q, hq⟩ := hasSum_iteratedDeriv_g_pi_pow n hn
  have hn0 : n ≠ 0 := by omega
  have hzeta := riemannZeta_two_mul_nat hn0
  let r : ℚ := (-1 : ℚ) ^ (n + 1) * (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ)
  have hzeta_cast : riemannZeta (2 * (n : ℂ)) = (((r : ℝ) * Real.pi ^ (2 * n) : ℝ) : ℂ) := by
    rw [hzeta]
    dsimp only [r]
    push_cast; ring
  have hzeta_re : (riemannZeta (2 * (n : ℂ))).re = (r : ℝ) * Real.pi ^ (2 * n) := by
    rw [hzeta_cast, Complex.ofReal_re]
  have hzeta_ne : riemannZeta (2 * (n : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hre : (2 * (n : ℂ)).re = 2 * (n : ℝ) := by simp
    rw [hre]; linarith
  have hr_ne : (r : ℝ) ≠ 0 := by
    intro hr0
    rw [hr0, zero_mul, Complex.ofReal_zero] at hzeta_cast
    exact hzeta_ne hzeta_cast
  refine ⟨q / r, ?_⟩
  rw [hzeta_re, Rat.cast_div]
  have hmul : (q : ℝ) / (r : ℝ) * ((r : ℝ) * Real.pi ^ (2 * n)) = (q : ℝ) * Real.pi ^ (2 * n) := by
    field_simp [hr_ne]
  rw [hmul]
  exact hq

end MO508837

theorem OMA.solution : type_of% @OMA.S_mo_508837.main := MO508837.main_proof
