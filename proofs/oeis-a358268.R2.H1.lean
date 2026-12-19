-- Credit: @longvvy

import OMAReductions.R_oeis_a358268_R2

open Polynomial Finset Filter OMA.S_oeis_a358268

namespace OMA_A358268_R2_H1

/-! ### Part 1: Elementary `binWeight` lemmas -/

private lemma binWeight_zero : binWeight 0 = 0 := by simp [binWeight]
private lemma binWeight_one : binWeight 1 = 1 := by simp [binWeight]
private lemma binWeight_two : binWeight 2 = 1 := by decide

private lemma binWeight_two_mul_add {x r : ℕ} (hr : r < 2) :
    binWeight (2 * x + r) = r + binWeight x := by
  by_cases h : 2 * x + r = 0
  · have hx : x = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hx; subst hr0; simp [binWeight]
  · unfold binWeight
    rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h), List.sum_cons]
    have hmod : (2 * x + r) % 2 = r := by omega
    have hdiv : (2 * x + r) / 2 = x := by omega
    rw [hmod, hdiv]

private lemma binWeight_pow_mul_add :
    ∀ (t a b : ℕ), b < 2 ^ t → binWeight (2 ^ t * a + b) = binWeight a + binWeight b := by
  intro t
  induction t with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp [binWeight_zero]
  | succ t ih =>
    intro a b hb
    have hb2 : b / 2 < 2 ^ t := by
      rw [pow_succ'] at hb
      omega
    have hrew : 2 ^ (t + 1) * a + b = 2 * (2 ^ t * a + b / 2) + b % 2 := by
      rw [pow_succ', mul_assoc]
      omega
    have hrewb : b = 2 * (b / 2) + b % 2 := by omega
    have hbstep : binWeight b = b % 2 + binWeight (b / 2) := by
      have h := binWeight_two_mul_add (x := b / 2) (Nat.mod_lt b (by decide))
      rwa [← hrewb] at h
    rw [hrew, binWeight_two_mul_add (Nat.mod_lt b (by decide)), ih a (b / 2) hb2, hbstep]
    omega

private lemma binWeight_compl_add :
    ∀ (t x : ℕ), x < 2 ^ t → binWeight (2 ^ t - 1 - x) + binWeight x = t := by
  intro t
  induction t with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp [binWeight_zero]
  | succ t ih =>
    intro x hx
    have hx2 : x / 2 < 2 ^ t := by
      rw [pow_succ'] at hx
      omega
    have h1 : 2 ^ (t + 1) - 1 - x = 2 * (2 ^ t - 1 - x / 2) + (1 - x % 2) := by
      have hpow : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      rw [pow_succ']
      omega
    have h2 : x = 2 * (x / 2) + x % 2 := by omega
    have hr1 : 1 - x % 2 < 2 := by omega
    have hr2 : x % 2 < 2 := Nat.mod_lt x (by decide)
    have hbw1 : binWeight (2 ^ (t + 1) - 1 - x) = (1 - x % 2) + binWeight (2 ^ t - 1 - x / 2) := by
      have h := binWeight_two_mul_add (x := 2 ^ t - 1 - x / 2) hr1
      rwa [← h1] at h
    have hbw2 : binWeight x = x % 2 + binWeight (x / 2) := by
      have h := binWeight_two_mul_add (x := x / 2) hr2
      rwa [← h2] at h
    have hih := ih (x / 2) hx2
    omega

private lemma binWeight_sub_pow {t c : ℕ} (hc0 : 0 < c) (hc : c ≤ 2 ^ t) :
    binWeight (2 ^ t - c) + binWeight (c - 1) = t := by
  have hlt : c - 1 < 2 ^ t := by omega
  have heq : 2 ^ t - 1 - (c - 1) = 2 ^ t - c := by omega
  simpa [heq] using binWeight_compl_add t (c - 1) hlt

private lemma binWeight_le_of_lt_pow {x t : ℕ} (hx : x < 2 ^ t) : binWeight x ≤ t := by
  have h := binWeight_compl_add t x hx
  omega

private lemma one_le_binWeight {x : ℕ} (hx : 0 < x) : 1 ≤ binWeight x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hrew : x = 2 * (x / 2) + x % 2 := by omega
    have hbw : binWeight x = x % 2 + binWeight (x / 2) := by
      have h := binWeight_two_mul_add (x := x / 2) (Nat.mod_lt x (by decide))
      rwa [← hrew] at h
    by_cases hm : x % 2 = 1
    · omega
    · have hd : 0 < x / 2 := by omega
      have hlt : x / 2 < x := Nat.div_lt_self hx (by decide)
      have := ih (x / 2) hlt hd
      omega

private lemma two_le_binWeight_of_add {t a b : ℕ} (ha : 0 < a) (hb0 : 0 < b) (hb : b < 2 ^ t) :
    2 ≤ binWeight (2 ^ t * a + b) := by
  rw [binWeight_pow_mul_add t a b hb]
  have h1 := one_le_binWeight ha
  have h2 := one_le_binWeight hb0
  omega

private lemma binWeight_base_pow_sum (R : ℕ) :
    ∀ (N : ℕ) (d : ℕ → ℕ), (∀ j < N, d j < 2 ^ R) →
      binWeight (∑ j ∈ Finset.range (N + 1), d j * (2 ^ R) ^ j) =
        ∑ j ∈ Finset.range (N + 1), binWeight (d j) := by
  intro N
  induction N with
  | zero =>
    intro d _
    simp
  | succ N ih =>
    intro d hd
    rw [Finset.sum_range_succ' (fun j => d j * (2 ^ R) ^ j) (N + 1),
      Finset.sum_range_succ' (fun j => binWeight (d j)) (N + 1)]
    have hmul :
        ∑ j ∈ Finset.range (N + 1), d (j + 1) * (2 ^ R) ^ (j + 1) =
          2 ^ R * ∑ j ∈ Finset.range (N + 1), d (j + 1) * (2 ^ R) ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
      ring
    rw [hmul, pow_zero, mul_one]
    rw [binWeight_pow_mul_add R _ (d 0) (hd 0 (by omega))]
    rw [ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega))]

/-! ### Part 2: Signed base-`2^R` representation with isolated negative digits -/

private def digitOf (R : ℕ) (c : ℕ → ℤ) (neg : ℕ → Bool) (j : ℕ) : ℕ :=
  if neg j then (((2 ^ R : ℕ) : ℤ) + c j).toNat
  else if 0 < j ∧ neg (j - 1) then (c j - 1).toNat
  else (c j).toNat

private lemma binWeight_signed_eval (R N : ℕ) (c : ℕ → ℤ) (neg : ℕ → Bool)
    (hneg0 : neg 0 = false) (hnegN : neg N = false)
    (hsep : ∀ j ≤ N, neg j = true → neg (j + 1) = false)
    (hneg_bnd : ∀ j ≤ N, neg j = true → -((2 ^ R : ℕ) : ℤ) < c j ∧ c j < 0)
    (hpos_bnd : ∀ j ≤ N, neg j = false → 0 < c j ∧ c j < ((2 ^ R : ℕ) : ℤ)) :
    0 < ∑ j ∈ Finset.range (N + 1), c j * ((2 ^ R : ℕ) : ℤ) ^ j ∧
    (binWeight (∑ j ∈ Finset.range (N + 1), c j * ((2 ^ R : ℕ) : ℤ) ^ j).toNat : ℤ) =
      (((Finset.range (N + 1)).filter (fun j => neg j = true)).card : ℤ) * (R : ℤ)
      + ∑ j ∈ (Finset.range (N + 1)).filter (fun j => neg j = false),
          (binWeight (digitOf R c neg j) : ℤ)
      - ∑ j ∈ (Finset.range (N + 1)).filter (fun j => neg j = true),
          (binWeight ((-c j).toNat - 1) : ℤ) := by
  let d := digitOf R c neg
  let B : ℕ → ℤ := fun j => if neg j then 1 else 0
  have hd_cast : ∀ j ≤ N,
      ((d j : ℕ) : ℤ) = c j + ((2 ^ R : ℕ) : ℤ) * B j - (if 0 < j then B (j - 1) else 0) := by
    intro j hj
    dsimp only [d, digitOf, B]
    by_cases hnj : neg j = true
    · have hprev : (if 0 < j then if neg (j - 1) = true then (1 : ℤ) else 0 else 0) = 0 := by
        split_ifs with hj0 hnp
        · have hsub : j - 1 + 1 = j := by omega
          have := hsep (j - 1) (by omega) hnp
          rw [hsub, hnj] at this
          exact absurd this (by decide)
        · rfl
        · rfl
      have hlo := (hneg_bnd j hj hnj).1
      rw [if_pos hnj, if_pos hnj, hprev]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    · have hnjf : neg j = false := Bool.eq_false_iff.mpr hnj
      have hpos := (hpos_bnd j hj hnjf).1
      rw [if_neg hnj, if_neg hnj]
      by_cases hprev : 0 < j ∧ neg (j - 1) = true
      · rw [if_pos hprev, if_pos hprev.1, if_pos hprev.2]
        rw [Int.toNat_of_nonneg (by omega)]
        ring
      · rw [if_neg hprev]
        have hbz : (if 0 < j then if neg (j - 1) = true then (1 : ℤ) else 0 else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hprev
          · rfl
          · rfl
        rw [hbz, Int.toNat_of_nonneg (by omega)]
        ring
  have hd_lt : ∀ j ≤ N, d j < 2 ^ R := by
    intro j hj
    dsimp only [d, digitOf]
    by_cases hnj : neg j = true
    · rw [if_pos hnj]
      have ⟨h1, h2⟩ := hneg_bnd j hj hnj
      omega
    · have hnjf : neg j = false := Bool.eq_false_iff.mpr hnj
      have ⟨h1, h2⟩ := hpos_bnd j hj hnjf
      rw [if_neg hnj]
      split_ifs <;> omega
  have hsum_eq :
      ((∑ j ∈ Finset.range (N + 1), d j * (2 ^ R) ^ j : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (N + 1), c j * ((2 ^ R : ℕ) : ℤ) ^ j := by
    have hcast_lhs :
        ((∑ j ∈ Finset.range (N + 1), d j * (2 ^ R) ^ j : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (N + 1), (d j : ℤ) * ((2 ^ R : ℕ) : ℤ) ^ j := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.cast_mul, Nat.cast_pow]
    rw [hcast_lhs]
    have hstep :
        ∑ j ∈ Finset.range (N + 1), (d j : ℤ) * ((2 ^ R : ℕ) : ℤ) ^ j =
          ∑ j ∈ Finset.range (N + 1), c j * ((2 ^ R : ℕ) : ℤ) ^ j
          + ∑ j ∈ Finset.range (N + 1),
              (B j * ((2 ^ R : ℕ) : ℤ) ^ (j + 1) -
                (if 0 < j then B (j - 1) else 0) * ((2 ^ R : ℕ) : ℤ) ^ j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j ≤ N := by
        rw [Finset.mem_range] at hj; omega
      rw [hd_cast j hjN, pow_succ']
      ring
    rw [hstep]
    suffices htel :
        ∑ j ∈ Finset.range (N + 1),
          (B j * ((2 ^ R : ℕ) : ℤ) ^ (j + 1) -
            (if 0 < j then B (j - 1) else 0) * ((2 ^ R : ℕ) : ℤ) ^ j) = 0 by
      omega
    rw [Finset.sum_sub_distrib]
    have hBN : B N = 0 := by simp [B, hnegN]
    have hlhs :
        ∑ j ∈ Finset.range (N + 1), B j * ((2 ^ R : ℕ) : ℤ) ^ (j + 1) =
          ∑ j ∈ Finset.range N, B j * ((2 ^ R : ℕ) : ℤ) ^ (j + 1) := by
      rw [Finset.sum_range_succ, hBN, zero_mul, add_zero]
    have hrhs :
        ∑ j ∈ Finset.range (N + 1), (if 0 < j then B (j - 1) else 0) * ((2 ^ R : ℕ) : ℤ) ^ j =
          ∑ j ∈ Finset.range N, B j * ((2 ^ R : ℕ) : ℤ) ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp
    rw [hlhs, hrhs, sub_self]
  have hd0_pos : 0 < d 0 := by
    dsimp only [d, digitOf]
    rw [if_neg (by rw [hneg0]; decide)]
    have : ¬ (0 < 0 ∧ neg (0 - 1) = true) := by omega
    rw [if_neg this]
    have := (hpos_bnd 0 (Nat.zero_le N) hneg0).1
    omega
  have hnat_pos : 0 < ∑ j ∈ Finset.range (N + 1), d j * (2 ^ R) ^ j := by
    have h0mem : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => d j * (2 ^ R) ^ j) (fun _ _ => Nat.zero_le _) h0mem
    simp only [pow_zero, mul_one] at hle
    omega
  refine ⟨by rw [← hsum_eq]; exact_mod_cast hnat_pos, ?_⟩
  rw [← hsum_eq, Int.toNat_natCast]
  rw [binWeight_base_pow_sum R N d (fun j hj => hd_lt j (by omega))]
  have hpart :
      ∑ j ∈ Finset.range (N + 1), (binWeight (d j) : ℤ) =
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j => neg j = true), (binWeight (d j) : ℤ) +
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j => neg j = false), (binWeight (d j) : ℤ) := by
    have h := (Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun j => neg j = true)
      (fun j => (binWeight (d j) : ℤ))).symm
    simpa [Bool.not_eq_true] using h
  rw [Nat.cast_sum, hpart]
  have hneg_sum :
      ∑ j ∈ (Finset.range (N + 1)).filter (fun j => neg j = true), (binWeight (d j) : ℤ) =
        (((Finset.range (N + 1)).filter (fun j => neg j = true)).card : ℤ) * (R : ℤ) -
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j => neg j = true),
          (binWeight ((-c j).toNat - 1) : ℤ) := by
    have heach :
        ∀ j ∈ (Finset.range (N + 1)).filter (fun j => neg j = true),
          (binWeight (d j) : ℤ) = (R : ℤ) - (binWeight ((-c j).toNat - 1) : ℤ) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have ⟨hlo, hhi⟩ := hneg_bnd j (by omega) hj.2
      have hd_eq : d j = 2 ^ R - (-c j).toNat := by
        dsimp only [d, digitOf]
        rw [if_pos hj.2]
        omega
      have hcpos : 0 < (-c j).toNat := by omega
      have hcle : (-c j).toNat ≤ 2 ^ R := by omega
      have hsub := binWeight_sub_pow hcpos hcle
      rw [hd_eq]
      omega
    rw [Finset.sum_congr rfl heach, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hneg_sum]
  dsimp only [d]
  ring

/-! ### Part 3: Polynomial construction `P(Y) = 2^K Y^3 - (2n-3) Y^2 + 2 Y + 1 + ∑_{i<D} Y^{i+4}` -/

private noncomputable def qPoly (D : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range D, (X : ℤ[X]) ^ (i + 4)

private noncomputable def lPoly (n : ℕ) : ℤ[X] :=
  1 + 2 * X - C ((2 * n - 3 : ℕ) : ℤ) * X ^ 2

private noncomputable def rPoly (n D : ℕ) : ℤ[X] :=
  lPoly n + qPoly D

private noncomputable def pPoly (n D K : ℕ) : ℤ[X] :=
  C ((2 ^ K : ℕ) : ℤ) * X ^ 3 + rPoly n D

private lemma coeff_qPoly (D j : ℕ) :
    (qPoly D).coeff j = if 4 ≤ j ∧ j < D + 4 then 1 else 0 := by
  unfold qPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (j - 4)]
    · rw [if_pos (by omega)]
    · intro b _ hne
      rw [if_neg (by omega)]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

private lemma coeff_lPoly (n j : ℕ) :
    (lPoly n).coeff j =
      if j = 0 then 1
      else if j = 1 then 2
      else if j = 2 then -((2 * n - 3 : ℕ) : ℤ)
      else 0 := by
  unfold lPoly
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | j + 3 => simp

private lemma coeff_rPoly (n D j : ℕ) :
    (rPoly n D).coeff j =
      if j = 0 then 1
      else if j = 1 then 2
      else if j = 2 then -((2 * n - 3 : ℕ) : ℤ)
      else if 4 ≤ j ∧ j < D + 4 then 1
      else 0 := by
  unfold rPoly
  rw [Polynomial.coeff_add, coeff_lPoly, coeff_qPoly]
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | j + 4 =>
    have h4 : 4 ≤ j + 4 := by omega
    simp [h4]

private lemma coeff_pPoly (n D K j : ℕ) :
    (pPoly n D K).coeff j =
      if j = 0 then 1
      else if j = 1 then 2
      else if j = 2 then -((2 * n - 3 : ℕ) : ℤ)
      else if j = 3 then ((2 ^ K : ℕ) : ℤ)
      else if 4 ≤ j ∧ j < D + 4 then 1
      else 0 := by
  unfold pPoly
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, coeff_rPoly]
  match j with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | j + 4 =>
    have h4 : 4 ≤ j + 4 := by omega
    simp [h4]

private lemma coeff_rPoly_eq_zero_of_ge {n D j : ℕ} (hj : D + 4 ≤ j) :
    (rPoly n D).coeff j = 0 := by
  rw [coeff_rPoly]
  split_ifs <;> omega

private lemma natDegree_rPoly_le (n D : ℕ) : (rPoly n D).natDegree ≤ D + 3 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  exact coeff_rPoly_eq_zero_of_ge (by omega)

private lemma natDegree_pPoly_le (n D K : ℕ) : (pPoly n D K).natDegree ≤ D + 3 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_pPoly]
  split_ifs <;> omega

private lemma natDegree_lPoly_le (n : ℕ) : (lPoly n).natDegree ≤ 2 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_lPoly]
  split_ifs <;> omega

private lemma natDegree_qPoly_le (D : ℕ) : (qPoly D).natDegree ≤ D + 3 := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_qPoly]
  split_ifs <;> omega

private lemma sum_abs_coeff_rPoly {n D : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.range (D + 4), |(rPoly n D).coeff j| = ((2 * n + D : ℕ) : ℤ) := by
  have hsplit : Finset.range (D + 4) = Finset.range 4 ∪ Finset.Ico 4 (D + 4) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 4) (Finset.Ico 4 (D + 4)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ j ∈ Finset.range 4, |(rPoly n D).coeff j| = (2 * n : ℤ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_rPoly]
    norm_num
    omega
  have h2 : ∑ j ∈ Finset.Ico 4 (D + 4), |(rPoly n D).coeff j| = (D : ℤ) := by
    have heach : ∀ j ∈ Finset.Ico 4 (D + 4), |(rPoly n D).coeff j| = 1 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      rw [coeff_rPoly]
      split_ifs <;> first | omega | norm_num
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico]
    simp
  rw [h1, h2]
  push_cast
  ring

private lemma coeff_mul_range (f g : ℤ[X]) (j : ℕ) :
    (f * g).coeff j = ∑ u ∈ Finset.range (j + 1), f.coeff u * g.coeff (j - u) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => f.coeff u * g.coeff v)]

private lemma abs_coeff_rPoly_pow_le {n D : ℕ} (hn : 2 ≤ n) :
    ∀ (m j : ℕ), |((rPoly n D) ^ m).coeff j| ≤ ((2 * n + D : ℕ) : ℤ) ^ m := by
  intro m
  induction m with
  | zero =>
    intro j
    rw [pow_zero, pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ m ih =>
    intro j
    rw [pow_succ, coeff_mul_range]
    calc
      |∑ u ∈ Finset.range (j + 1), ((rPoly n D) ^ m).coeff u * (rPoly n D).coeff (j - u)|
        ≤ ∑ u ∈ Finset.range (j + 1), |((rPoly n D) ^ m).coeff u * (rPoly n D).coeff (j - u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ Finset.range (j + 1), |((rPoly n D) ^ m).coeff u| * |(rPoly n D).coeff (j - u)| := by
          apply Finset.sum_congr rfl; intro u _; exact abs_mul _ _
      _ ≤ ∑ u ∈ Finset.range (j + 1), ((2 * n + D : ℕ) : ℤ) ^ m * |(rPoly n D).coeff (j - u)| := by
          apply Finset.sum_le_sum
          intro u _
          exact mul_le_mul_of_nonneg_right (ih u) (abs_nonneg _)
      _ = ((2 * n + D : ℕ) : ℤ) ^ m * ∑ u ∈ Finset.range (j + 1), |(rPoly n D).coeff (j - u)| := by
          rw [Finset.mul_sum]
      _ ≤ ((2 * n + D : ℕ) : ℤ) ^ m * ∑ i ∈ Finset.range (D + 4), |(rPoly n D).coeff i| := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hrev :
              ∑ u ∈ Finset.range (j + 1), |(rPoly n D).coeff (j - u)| =
                ∑ i ∈ Finset.range (j + 1), |(rPoly n D).coeff i| := by
            rw [← Finset.sum_range_reflect (fun i => |(rPoly n D).coeff i|) (j + 1)]
            apply Finset.sum_congr rfl
            intro u hu
            rw [Finset.mem_range] at hu
            simp only [Nat.add_sub_cancel]
          rw [hrev]
          by_cases hle : j + 1 ≤ D + 4
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
              (fun _ _ _ => abs_nonneg _)
          · have hsub : Finset.range (D + 4) ⊆ Finset.range (j + 1) := Finset.range_mono (by omega)
            have heq :
                ∑ i ∈ Finset.range (j + 1), |(rPoly n D).coeff i| =
                  ∑ i ∈ Finset.range (D + 4), |(rPoly n D).coeff i| := by
              symm
              apply Finset.sum_subset hsub
              intro i _ hnot
              rw [Finset.mem_range] at hnot
              rw [coeff_rPoly_eq_zero_of_ge (n := n) (D := D) (by omega), abs_zero]
            rw [heq]
      _ = ((2 * n + D : ℕ) : ℤ) ^ (m + 1) := by
          rw [sum_abs_coeff_rPoly hn, pow_succ]

/-! ### Part 4: Exact low-degree coefficients of `rPoly^m` (`r = 0, 1, 2`) and `qPoly^k` -/

private lemma coeff_rPoly_pow_small (n D : ℕ) (hn : 2 ≤ n) :
    ∀ m : ℕ,
      ((rPoly n D) ^ m).coeff 0 = 1 ∧
      ((rPoly n D) ^ m).coeff 1 = 2 * (m : ℤ) ∧
      ((rPoly n D) ^ m).coeff 2 = (m : ℤ) * (2 * (m : ℤ) - 2 * (n : ℤ) + 1) := by
  intro m
  induction m with
  | zero =>
    simp [Polynomial.coeff_one]
  | succ m ih =>
    rcases ih with ⟨h0, h1, h2⟩
    have hr0 : (rPoly n D).coeff 0 = 1 := by simp [coeff_rPoly]
    have hr1 : (rPoly n D).coeff 1 = 2 := by simp [coeff_rPoly]
    have hr2 : (rPoly n D).coeff 2 = -(2 * (n : ℤ) - 3) := by
      simp only [coeff_rPoly]
      norm_num
      omega
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, Polynomial.mul_coeff_zero, h0, hr0, mul_one]
    · rw [pow_succ, coeff_mul_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [h0, h1, hr0, hr1]
      push_cast; ring
    · rw [pow_succ, coeff_mul_range]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [h0, h1, h2, hr0, hr1, hr2]
      push_cast; ring

private lemma coeff_qPoly_pow_nonneg (D : ℕ) :
    ∀ (k j : ℕ), 0 ≤ ((qPoly D) ^ k).coeff j := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    intro j
    rw [pow_succ, coeff_mul_range]
    apply Finset.sum_nonneg
    intro u _
    apply mul_nonneg (ih u)
    rw [coeff_qPoly]; split_ifs <;> norm_num

private lemma coeff_qPoly_pow_pos {D : ℕ} (hD : 1 ≤ D) :
    ∀ (k j : ℕ), 4 * k ≤ j → j ≤ k * (D + 3) → 1 ≤ ((qPoly D) ^ k).coeff j := by
  intro k
  induction k with
  | zero =>
    intro j hj1 hj2
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ k ih =>
    intro j hj1 hj2
    rw [pow_succ, coeff_mul_range]
    have hnonneg : ∀ u ∈ Finset.range (j + 1),
        0 ≤ ((qPoly D) ^ k).coeff u * (qPoly D).coeff (j - u) := by
      intro u _
      apply mul_nonneg (coeff_qPoly_pow_nonneg D k u)
      rw [coeff_qPoly]; split_ifs <;> norm_num
    let b := min (D + 3) (j - 4 * k)
    let a := j - b
    have hb_lo : 4 ≤ b := by dsimp only [b]; omega
    have hb_hi : b < D + 4 := by dsimp only [b]; omega
    have ha_lo : 4 * k ≤ a := by dsimp only [a, b]; omega
    have ha_hi : a ≤ k * (D + 3) := by
      have hmul : (k + 1) * (D + 3) = k * (D + 3) + (D + 3) := by ring
      by_cases hmin : D + 3 ≤ j - 4 * k
      · have hb : b = D + 3 := min_eq_left hmin
        dsimp only [a]; omega
      · have hb : b = j - 4 * k := min_eq_right (by omega)
        have h4k : 4 * k ≤ k * (D + 3) := by nlinarith
        dsimp only [a]; omega
    have ha_mem : a ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by dsimp only [a, b]; omega)
    have hle := Finset.single_le_sum hnonneg ha_mem
    have hja : j - a = b := by dsimp only [a, b]; omega
    have hq_b : (qPoly D).coeff (j - a) = 1 := by
      rw [hja, coeff_qPoly, if_pos ⟨hb_lo, hb_hi⟩]
    have ha_pos := ih a ha_lo ha_hi
    rw [hq_b, mul_one] at hle
    omega

private lemma coeff_rPoly_pow_eq_qPoly_pow {n D k s : ℕ}
    (hk : 1 ≤ k) (hs : (k - 1) * D < s) :
    ((rPoly n D) ^ k).coeff (3 * k + s) = ((qPoly D) ^ k).coeff (3 * k + s) := by
  unfold rPoly
  rw [add_pow, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t ht ht0
    rw [Finset.mem_range] at ht
    have hdeg_l : (lPoly n ^ t).natDegree ≤ 2 * t :=
      le_trans Polynomial.natDegree_pow_le
        ((Nat.mul_le_mul_left t (natDegree_lPoly_le n)).trans (by rw [Nat.mul_comm]))
    have hdeg_q : (qPoly D ^ (k - t)).natDegree ≤ (k - t) * (D + 3) :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (k - t) (natDegree_qPoly_le D))
    have hdeg_prod : (lPoly n ^ t * qPoly D ^ (k - t) * (k.choose t : ℤ[X])).natDegree < 3 * k + s := by
      have h1 := le_trans Polynomial.natDegree_mul_le (add_le_add hdeg_l hdeg_q)
      have h2 : (lPoly n ^ t * qPoly D ^ (k - t) * (k.choose t : ℤ[X])).natDegree ≤
          (lPoly n ^ t * qPoly D ^ (k - t)).natDegree := by
        rw [← Polynomial.C_eq_natCast]
        exact Polynomial.natDegree_mul_C_le _ _
      have hkt : k - t ≤ k - 1 := by omega
      have hmul : (k - t) * D ≤ (k - 1) * D := Nat.mul_le_mul_right D hkt
      have hcalc : 2 * t + (k - t) * (D + 3) = 3 * k + (k - t) * D - t := by
        have : (k - t) * (D + 3) = (k - t) * D + 3 * (k - t) := by ring
        omega
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_prod
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma coeff_rPoly_sq_mid {n D s : ℕ} (hn : 4 ≤ n) (hs1 : 4 * n ≤ s) (hs2 : s + 3 ≤ D) :
    ((rPoly n D) ^ 2).coeff (6 + s) = (s : ℤ) - 4 * (n : ℤ) + 11 := by
  rw [sq, coeff_mul_range]
  have hpart1 :
      Finset.range (6 + s + 1) =
        Finset.range 4 ∪ (Finset.Ico 4 (s + 3) ∪ Finset.Ico (s + 3) (s + 7)) := by
    ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range 4) (Finset.Ico 4 (s + 3) ∪ Finset.Ico (s + 3) (s + 7)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_range] at hu1
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico] at hu2
    omega
  have hd2 : Disjoint (Finset.Ico 4 (s + 3)) (Finset.Ico (s + 3) (s + 7)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [Finset.mem_Ico] at hu1 hu2
    omega
  rw [hpart1, Finset.sum_union hd1, Finset.sum_union hd2]
  have h0 : (rPoly n D).coeff 0 = 1 := by simp [coeff_rPoly]
  have h1 : (rPoly n D).coeff 1 = 2 := by simp [coeff_rPoly]
  have h2 : (rPoly n D).coeff 2 = -((2 * n - 3 : ℕ) : ℤ) := by simp [coeff_rPoly]
  have h3 : (rPoly n D).coeff 3 = 0 := by simp [coeff_rPoly]
  have hlow :
      ∑ u ∈ Finset.range 4, (rPoly n D).coeff u * (rPoly n D).coeff (6 + s - u) =
        3 - ((2 * n - 3 : ℕ) : ℤ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h6 : (rPoly n D).coeff (6 + s - 0) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
    have h5 : (rPoly n D).coeff (6 + s - 1) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
    have h4 : (rPoly n D).coeff (6 + s - 2) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
    rw [h0, h1, h2, h3, h6, h5, h4]
    ring
  have hhigh :
      ∑ u ∈ Finset.Ico (s + 3) (s + 7), (rPoly n D).coeff u * (rPoly n D).coeff (6 + s - u) =
        3 - ((2 * n - 3 : ℕ) : ℤ) := by
    have hset : Finset.Ico (s + 3) (s + 7) = {s + 3, s + 4, s + 5, s + 6} := by
      ext u; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    have hu3 : (rPoly n D).coeff (s + 3) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
    have hu4 : (rPoly n D).coeff (s + 4) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
    have hu5 : (rPoly n D).coeff (s + 5) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
    have hu6 : (rPoly n D).coeff (s + 6) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
    have hv3 : 6 + s - (s + 3) = 3 := by omega
    have hv4 : 6 + s - (s + 4) = 2 := by omega
    have hv5 : 6 + s - (s + 5) = 1 := by omega
    have hv6 : 6 + s - (s + 6) = 0 := by omega
    rw [hv3, hv4, hv5, hv6, hu3, hu4, hu5, hu6, h0, h1, h2, h3]
    ring
  have hmid :
      ∑ u ∈ Finset.Ico 4 (s + 3), (rPoly n D).coeff u * (rPoly n D).coeff (6 + s - u) =
        ((s - 1 : ℕ) : ℤ) := by
    have heach : ∀ u ∈ Finset.Ico 4 (s + 3),
        (rPoly n D).coeff u * (rPoly n D).coeff (6 + s - u) = 1 := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      have ha : (rPoly n D).coeff u = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
      have hb : (rPoly n D).coeff (6 + s - u) = 1 := by rw [coeff_rPoly]; split_ifs <;> omega
      rw [ha, hb, mul_one]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      show s + 3 - 4 = s - 1 by omega]
  rw [hlow, hmid, hhigh]
  omega

/-! ### Part 5: Binomial expansion of `pPoly^n` and dominance of the leading `M^q` term -/

private noncomputable def pTerm (n D K j q : ℕ) : ℤ :=
  ((n.choose q : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ q) *
    (if 3 * q ≤ j then ((rPoly n D) ^ (n - q)).coeff (j - 3 * q) else 0)

private lemma coeff_pPoly_pow (n D K j : ℕ) :
    ((pPoly n D K) ^ n).coeff j = ∑ q ∈ Finset.range (n + 1), pTerm n D K j q := by
  unfold pPoly
  rw [add_pow, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro q _
  unfold pTerm
  have h1 : (C ((2 ^ K : ℕ) : ℤ) * X ^ 3) ^ q = C ((((2 ^ K : ℕ) : ℤ) ^ q)) * X ^ (3 * q) := by
    rw [mul_pow, ← C_pow, ← pow_mul]
  rw [h1, ← Polynomial.C_eq_natCast]
  have h2 :
      C (((2 ^ K : ℕ) : ℤ) ^ q) * X ^ (3 * q) * rPoly n D ^ (n - q) * C ((n.choose q : ℕ) : ℤ) =
        C (((n.choose q : ℕ) : ℤ) * ((2 ^ K : ℕ) : ℤ) ^ q) * (X ^ (3 * q) * rPoly n D ^ (n - q)) := by
    rw [C_mul]
    ring
  rw [h2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']

private lemma abs_sum_pTerm_lt {n D K j q0 : ℕ} (hn : 4 ≤ n) (hq0 : q0 ≤ n)
    (hM : ((2 : ℕ) ^ n * (2 * n + D) ^ n : ℤ) < ((2 ^ K : ℕ) : ℤ)) :
    |∑ q ∈ Finset.range q0, pTerm n D K j q| < (((2 ^ K : ℕ) : ℤ) ^ q0) := by
  by_cases hq : q0 = 0
  · subst hq; simp
  have hMpos : (1 : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  calc
    |∑ q ∈ Finset.range q0, pTerm n D K j q|
      ≤ ∑ q ∈ Finset.range q0, |pTerm n D K j q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.range q0,
          ((n.choose q : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ (q0 - 1)) * ((2 * n + D : ℕ) : ℤ) ^ n := by
        apply Finset.sum_le_sum
        intro q hqmem
        rw [Finset.mem_range] at hqmem
        unfold pTerm
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hpow : (((2 ^ K : ℕ) : ℤ) ^ q) ≤ (((2 ^ K : ℕ) : ℤ) ^ (q0 - 1)) :=
          pow_le_pow_right₀ hMpos (by omega)
        have hcoef :
            |if 3 * q ≤ j then ((rPoly n D) ^ (n - q)).coeff (j - 3 * q) else 0| ≤
              ((2 * n + D : ℕ) : ℤ) ^ n := by
          split_ifs
          · exact le_trans (abs_coeff_rPoly_pow_le (by omega) (n - q) (j - 3 * q))
              (pow_le_pow_right₀ (by omega) (Nat.sub_le n q))
          · simp; positivity
        have hmul1 :
            ((n.choose q : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ q) ≤
              ((n.choose q : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ (q0 - 1)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        exact mul_le_mul hmul1 hcoef (abs_nonneg _) (by positivity)
    _ = (∑ q ∈ Finset.range q0, ((n.choose q : ℕ) : ℤ)) *
          ((2 * n + D : ℕ) : ℤ) ^ n * (((2 ^ K : ℕ) : ℤ) ^ (q0 - 1)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro q _; ring
    _ ≤ ((2 : ℕ) ^ n : ℤ) * ((2 * n + D : ℕ) : ℤ) ^ n * (((2 ^ K : ℕ) : ℤ) ^ (q0 - 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : Finset.range q0 ⊆ Finset.range (n + 1) :=
          Finset.range_mono (by omega)
        calc
          ∑ q ∈ Finset.range q0, ((n.choose q : ℕ) : ℤ)
            ≤ ∑ q ∈ Finset.range (n + 1), ((n.choose q : ℕ) : ℤ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ((∑ q ∈ Finset.range (n + 1), n.choose q : ℕ) : ℤ) := by push_cast; rfl
          _ = ((2 : ℕ) ^ n : ℤ) := by rw [Nat.sum_range_choose]; push_cast; rfl
    _ < (((2 ^ K : ℕ) : ℤ)) * (((2 ^ K : ℕ) : ℤ) ^ (q0 - 1)) := by
        have hpos : (0 : ℤ) < (((2 ^ K : ℕ) : ℤ) ^ (q0 - 1)) := by positivity
        have hM' : ((2 : ℕ) ^ n : ℤ) * ((2 * n + D : ℕ) : ℤ) ^ n < ((2 ^ K : ℕ) : ℤ) := by
          simpa using hM
        exact mul_lt_mul_of_pos_right hM' hpos
    _ = (((2 ^ K : ℕ) : ℤ) ^ q0) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]

private lemma abs_coeff_pPoly_pow_lt {n D K j : ℕ} (hn : 4 ≤ n)
    (hM : ((2 : ℕ) ^ n * (2 * n + D) ^ n : ℤ) < ((2 ^ K : ℕ) : ℤ)) :
    |((pPoly n D K) ^ n).coeff j| < ((2 ^ ((n + 1) * K) : ℕ) : ℤ) := by
  rw [coeff_pPoly_pow]
  have hMpos : (1 : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  calc
    |∑ q ∈ Finset.range (n + 1), pTerm n D K j q|
      ≤ ∑ q ∈ Finset.range (n + 1), |pTerm n D K j q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.range (n + 1),
          ((n.choose q : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ n) * ((2 * n + D : ℕ) : ℤ) ^ n := by
        apply Finset.sum_le_sum
        intro q hqmem
        rw [Finset.mem_range] at hqmem
        unfold pTerm
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hpow : (((2 ^ K : ℕ) : ℤ) ^ q) ≤ (((2 ^ K : ℕ) : ℤ) ^ n) :=
          pow_le_pow_right₀ hMpos (by omega)
        have hcoef :
            |if 3 * q ≤ j then ((rPoly n D) ^ (n - q)).coeff (j - 3 * q) else 0| ≤
              ((2 * n + D : ℕ) : ℤ) ^ n := by
          split_ifs
          · exact le_trans (abs_coeff_rPoly_pow_le (by omega) (n - q) (j - 3 * q))
              (pow_le_pow_right₀ (by omega) (Nat.sub_le n q))
          · simp; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hcoef
          (abs_nonneg _) (by positivity)
    _ = ((2 : ℕ) ^ n : ℤ) * ((2 * n + D : ℕ) : ℤ) ^ n * (((2 ^ K : ℕ) : ℤ) ^ n) := by
        have hsum :
            ∑ q ∈ Finset.range (n + 1),
              ((n.choose q : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ n) * ((2 * n + D : ℕ) : ℤ) ^ n =
            (∑ q ∈ Finset.range (n + 1), ((n.choose q : ℕ) : ℤ)) *
              (((2 ^ K : ℕ) : ℤ) ^ n) * ((2 * n + D : ℕ) : ℤ) ^ n := by
          rw [Finset.sum_mul, Finset.sum_mul]
        rw [hsum]
        have hch : ∑ q ∈ Finset.range (n + 1), ((n.choose q : ℕ) : ℤ) = ((2 : ℕ) ^ n : ℤ) := by
          have := Nat.sum_range_choose n
          have h1 : ((∑ q ∈ Finset.range (n + 1), n.choose q : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by
            exact_mod_cast this
          push_cast at h1 ⊢
          exact h1
        rw [hch]; ring
    _ < ((2 ^ K : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ n) := by
        have hM' : ((2 : ℕ) ^ n : ℤ) * ((2 * n + D : ℕ) : ℤ) ^ n < ((2 ^ K : ℕ) : ℤ) := by
          simpa using hM
        exact mul_lt_mul_of_pos_right hM' (by positivity)
    _ = ((2 ^ ((n + 1) * K) : ℕ) : ℤ) := by
        rw [← pow_succ', ← Nat.cast_pow, ← pow_mul, Nat.mul_comm K (n + 1)]

/-! ### Part 6: Modular sign, weight, and bound lemmas for `pPoly` and `pPoly^n` -/

private lemma mul_three_ge {a b c : ℤ} (ha : 1 ≤ a) (hb : 0 < b) (hc : 1 ≤ c) :
    b ≤ a * b * c := by
  have h1 : b ≤ a * b := le_mul_of_one_le_left hb.le ha
  exact le_trans h1 (le_mul_of_one_le_right (le_trans hb.le h1) hc)

private def negPn (n j : ℕ) : Bool :=
  decide (j % 3 = 2 ∧ 3 ≤ j ∧ j < 3 * n)

private lemma pPoly_pow_signs {n D K : ℕ} (hn : 4 ≤ n) (hD : 2 ≤ D)
    (hM : ((2 : ℕ) ^ n * (2 * n + D) ^ n : ℤ) < ((2 ^ K : ℕ) : ℤ)) :
    ∀ j ≤ n * (D + 3),
      (negPn n j = true → ((pPoly n D K) ^ n).coeff j < 0) ∧
      (negPn n j = false → 0 < ((pPoly n D K) ^ n).coeff j) := by
  intro j hjN
  by_cases hj3n : j ≤ 3 * n
  · let q0 := j / 3
    let r := j % 3
    have hq0_le : q0 ≤ n := by omega
    have htop : ∀ q ∈ Finset.range (n + 1), q0 < q → pTerm n D K j q = 0 := by
      intro q _ hq
      unfold pTerm
      rw [if_neg (by omega)]
      ring
    have hc_eq : ((pPoly n D K) ^ n).coeff j =
        pTerm n D K j q0 + ∑ q ∈ Finset.range q0, pTerm n D K j q := by
      rw [coeff_pPoly_pow]
      have hsplit :
          ∑ q ∈ Finset.range (n + 1), pTerm n D K j q =
            ∑ q ∈ Finset.range (q0 + 1), pTerm n D K j q := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro q hq hnot
        rw [Finset.mem_range] at hnot
        exact htop q hq (by omega)
      rw [hsplit, Finset.sum_range_succ, add_comm]
    have hrem := abs_sum_pTerm_lt (K := K) (j := j) hn hq0_le hM
    have hlead_eq :
        pTerm n D K j q0 =
          ((n.choose q0 : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ q0) *
            ((rPoly n D) ^ (n - q0)).coeff r := by
      unfold pTerm
      rw [if_pos (by omega)]
      congr 2; omega
    have hch_pos : (1 : ℤ) ≤ ((n.choose q0 : ℕ) : ℤ) := by exact_mod_cast Nat.choose_pos hq0_le
    have hMpow_pos : (0 : ℤ) < (((2 ^ K : ℕ) : ℤ) ^ q0) := by positivity
    have hsmall := coeff_rPoly_pow_small n D (by omega) (n - q0)
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr0 | hr1 | hr2
    · have hnegf : negPn n j = false := by unfold negPn; simp [show j % 3 = 0 by omega]
      refine ⟨fun h => absurd h (by rw [hnegf]; decide), fun _ => ?_⟩
      rw [hc_eq, hlead_eq, hr0, hsmall.1]
      have h1 := mul_three_ge hch_pos hMpow_pos (le_refl 1)
      linarith [abs_lt.mp hrem]
    · have hnegf : negPn n j = false := by unfold negPn; simp [show j % 3 = 1 by omega]
      refine ⟨fun h => absurd h (by rw [hnegf]; decide), fun _ => ?_⟩
      have hq0_lt : q0 < n := by omega
      rw [hc_eq, hlead_eq, hr1, hsmall.2.1]
      have h2m : (1 : ℤ) ≤ 2 * ((n - q0 : ℕ) : ℤ) := by omega
      have h1 := mul_three_ge hch_pos hMpow_pos h2m
      linarith [abs_lt.mp hrem]
    · by_cases hq0_zero : q0 = 0
      · have hnegf : negPn n j = false := by unfold negPn; simp; omega
        refine ⟨fun h => absurd h (by rw [hnegf]; decide), fun _ => ?_⟩
        rw [hc_eq, hlead_eq, hr2, hsmall.2.2, hq0_zero]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
          Finset.range_zero, Finset.sum_empty, add_zero]
        omega
      · have hq0_lt : q0 < n := by omega
        have hnegt : negPn n j = true := by unfold negPn; simp; omega
        refine ⟨fun _ => ?_, fun h => absurd h (by rw [hnegt]; decide)⟩
        rw [hc_eq, hlead_eq, hr2, hsmall.2.2]
        have hneg_coef : (1 : ℤ) ≤ -(((n - q0 : ℕ) : ℤ) * (2 * ((n - q0 : ℕ) : ℤ) - 2 * (n : ℤ) + 1)) := by
          have h1 : (1 : ℤ) ≤ ((n - q0 : ℕ) : ℤ) := by omega
          have h2 : (1 : ℤ) ≤ -(2 * ((n - q0 : ℕ) : ℤ) - 2 * (n : ℤ) + 1) := by omega
          nlinarith
        have h1 := mul_three_ge hch_pos hMpow_pos hneg_coef
        linarith [abs_lt.mp hrem]
  · have hnegf : negPn n j = false := by unfold negPn; simp; omega
    refine ⟨fun h => absurd h (by rw [hnegf]; decide), fun _ => ?_⟩
    let s := j - 3 * n
    have hs_pos : 1 ≤ s := by omega
    have hs_le : s ≤ n * D := by
      have : n * (D + 3) = 3 * n + n * D := by ring
      omega
    have hDpos : 0 < D := by omega
    let t := (s - 1) / D
    let k0 := t + 1
    have hk0_ge : 1 ≤ k0 := Nat.le_add_left 1 t
    have hs_lt : s - 1 < n * D := by omega
    have ht_lt : t < n := (Nat.div_lt_iff_lt_mul hDpos).mpr hs_lt
    have hk0_le : k0 ≤ n := by dsimp only [k0]; omega
    have hs_lo : (k0 - 1) * D < s := by
      have hksub : k0 - 1 = t := by dsimp only [k0]; omega
      rw [hksub]
      exact lt_of_le_of_lt (Nat.div_mul_le_self (s - 1) D) (by omega)
    have hs_hi : s ≤ k0 * D := by
      dsimp only [k0, t]
      have h1 : s - 1 < ((s - 1) / D + 1) * D := by
        have := Nat.lt_div_mul_add (a := s - 1) (b := D) hDpos
        linarith
      omega
    let q0 := n - k0
    have hq0_le : q0 ≤ n := Nat.sub_le n k0
    have htop : ∀ q ∈ Finset.range (n + 1), q0 < q → pTerm n D K j q = 0 := by
      intro q hq hqgt
      rw [Finset.mem_range] at hq
      unfold pTerm
      split_ifs with h3q
      · have hdeg : ((rPoly n D) ^ (n - q)).natDegree < j - 3 * q := by
          have h1 : ((rPoly n D) ^ (n - q)).natDegree ≤ (n - q) * (D + 3) :=
            le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left (n - q) (natDegree_rPoly_le n D))
          have hnq : n - q ≤ k0 - 1 := by omega
          have hmul : (n - q) * D ≤ (k0 - 1) * D := Nat.mul_le_mul_right D hnq
          have : (n - q) * (D + 3) = (n - q) * D + 3 * (n - q) := by ring
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      · ring
    have hc_eq : ((pPoly n D K) ^ n).coeff j =
        pTerm n D K j q0 + ∑ q ∈ Finset.range q0, pTerm n D K j q := by
      rw [coeff_pPoly_pow]
      have hsplit :
          ∑ q ∈ Finset.range (n + 1), pTerm n D K j q =
            ∑ q ∈ Finset.range (q0 + 1), pTerm n D K j q := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro q hq hnot
        rw [Finset.mem_range] at hnot
        exact htop q hq (by omega)
      rw [hsplit, Finset.sum_range_succ, add_comm]
    have hrem := abs_sum_pTerm_lt (K := K) (j := j) hn hq0_le hM
    have hsub_eq : j - 3 * q0 = 3 * k0 + s := by omega
    have hnq0 : n - q0 = k0 := by omega
    have hlead_eq :
        pTerm n D K j q0 =
          ((n.choose q0 : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ q0) *
            ((qPoly D) ^ k0).coeff (3 * k0 + s) := by
      unfold pTerm
      rw [if_pos (by omega), hsub_eq, hnq0, coeff_rPoly_pow_eq_qPoly_pow hk0_ge hs_lo]
    have hq_pos : 1 ≤ ((qPoly D) ^ k0).coeff (3 * k0 + s) := by
      apply coeff_qPoly_pow_pos (by omega) k0 (3 * k0 + s)
      · by_cases hk1 : k0 = 1
        · omega
        · have : (k0 - 1) * 2 ≤ (k0 - 1) * D := Nat.mul_le_mul_left (k0 - 1) hD
          omega
      · have : k0 * (D + 3) = 3 * k0 + k0 * D := by ring
        omega
    have hch_pos : (1 : ℤ) ≤ ((n.choose q0 : ℕ) : ℤ) := by exact_mod_cast Nat.choose_pos hq0_le
    have hMpow_pos : (0 : ℤ) < (((2 ^ K : ℕ) : ℤ) ^ q0) := by positivity
    have h1 := mul_three_ge hch_pos hMpow_pos hq_pos
    rw [hc_eq, hlead_eq]
    linarith [abs_lt.mp hrem]

private lemma pPoly_pow_two_le {n D K s : ℕ} (hn : 4 ≤ n) (hs1 : 4 * n ≤ s) (hs2 : s + 3 ≤ D)
    (hM : ((2 : ℕ) ^ n * (2 * n + D) ^ n : ℤ) < ((2 ^ K : ℕ) : ℤ)) :
    2 ≤ binWeight (((pPoly n D K) ^ n).coeff (3 * n + s)).toNat := by
  have hj_eq :
      ((pPoly n D K) ^ n).coeff (3 * n + s) =
        pTerm n D K (3 * n + s) (n - 1) +
        pTerm n D K (3 * n + s) (n - 2) +
        ∑ q ∈ Finset.range (n - 2), pTerm n D K (3 * n + s) q := by
    rw [coeff_pPoly_pow]
    have htop : pTerm n D K (3 * n + s) n = 0 := by
      unfold pTerm
      rw [if_pos (by omega), Nat.sub_self, pow_zero, Polynomial.coeff_one, if_neg (by omega), mul_zero]
    rw [Finset.sum_range_succ, htop, add_zero]
    have hrange : Finset.range n = Finset.range (n - 2 + 2) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : n - 2 + 1 = n - 1 := by omega
    rw [h1]
    ring
  have hlead1 : pTerm n D K (3 * n + s) (n - 1) = (n : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ (n - 1)) := by
    unfold pTerm
    rw [if_pos (by omega), show n - (n - 1) = 1 by omega, pow_one,
      show 3 * n + s - 3 * (n - 1) = 3 + s by omega, coeff_rPoly]
    have hch : n.choose (n - 1) = n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega, Nat.choose_one_right]
    rw [hch]
    split_ifs <;> omega
  have hlead2 :
      pTerm n D K (3 * n + s) (n - 2) =
        ((n.choose (n - 2) : ℕ) : ℤ) * (((2 ^ K : ℕ) : ℤ) ^ (n - 2)) *
          ((s : ℤ) - 4 * (n : ℤ) + 11) := by
    unfold pTerm
    rw [if_pos (by omega), show n - (n - 2) = 2 by omega,
      show 3 * n + s - 3 * (n - 2) = 6 + s by omega, coeff_rPoly_sq_mid hn hs1 hs2]
  have hrem_lo := abs_sum_pTerm_lt (K := K) (j := 3 * n + s) (q0 := n - 2) hn (by omega) hM
  have hrem_hi := abs_sum_pTerm_lt (K := K) (j := 3 * n + s) (q0 := n - 1) hn (by omega) hM
  have htail_eq :
      pTerm n D K (3 * n + s) (n - 2) + ∑ q ∈ Finset.range (n - 2), pTerm n D K (3 * n + s) q =
        ∑ q ∈ Finset.range (n - 1), pTerm n D K (3 * n + s) q := by
    have hrange : Finset.range (n - 1) = Finset.range (n - 2 + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ, add_comm]
  let tail := ∑ q ∈ Finset.range (n - 1), pTerm n D K (3 * n + s) q
  have htail_pos : 0 < tail := by
    dsimp only [tail]
    rw [← htail_eq, hlead2]
    have hch : (1 : ℤ) ≤ ((n.choose (n - 2) : ℕ) : ℤ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hMpow : (0 : ℤ) < (((2 ^ K : ℕ) : ℤ) ^ (n - 2)) := by positivity
    have hs11 : (1 : ℤ) ≤ (s : ℤ) - 4 * (n : ℤ) + 11 := by omega
    have h1 := mul_three_ge hch hMpow hs11
    linarith [abs_lt.mp hrem_lo]
  have htail_lt : tail < (((2 ^ K : ℕ) : ℤ) ^ (n - 1)) := (abs_lt.mp hrem_hi).2
  have hc_nat :
      (((pPoly n D K) ^ n).coeff (3 * n + s)).toNat = 2 ^ ((n - 1) * K) * n + tail.toNat := by
    have hcast :
        (((2 ^ ((n - 1) * K) * n + tail.toNat : ℕ) : ℤ)) = ((pPoly n D K) ^ n).coeff (3 * n + s) := by
      rw [hj_eq, hlead1, add_assoc, htail_eq]
      push_cast
      rw [Int.toNat_of_nonneg htail_pos.le, Nat.mul_comm (n - 1) K, pow_mul]
      ring
    omega
  rw [hc_nat]
  apply two_le_binWeight_of_add (by omega) (by omega)
  have hpow_eq : ((2 ^ ((n - 1) * K) : ℕ) : ℤ) = (((2 ^ K : ℕ) : ℤ) ^ (n - 1)) := by
    rw [Nat.mul_comm (n - 1) K, pow_mul]; push_cast; rfl
  omega

private lemma negPn_card {n D : ℕ} :
    ((Finset.range (n * (D + 3) + 1)).filter (fun j => negPn n j = true)).card = n - 1 := by
  have hbij :
      (Finset.range (n * (D + 3) + 1)).filter (fun j => negPn n j = true) =
        (Finset.Ico 1 n).image (fun q => 3 * q + 2) := by
    ext j
    simp only [negPn, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico,
      decide_eq_true_eq]
    constructor
    · rintro ⟨_, hm, h3, h3n⟩
      exact ⟨j / 3, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
      have : 3 * n ≤ n * (D + 3) := by nlinarith
      exact ⟨by omega, by omega, by omega, by omega⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Nat.card_Ico]

private lemma binWeight_pPoly_eval {n D K R : ℕ} (hn : 4 ≤ n) (hD : 2 ≤ D)
    (h2K : 2 ^ K < 2 ^ R) (hA : 2 * n - 3 < 2 ^ R) :
    0 < (pPoly n D K).eval ((2 ^ R : ℕ) : ℤ) ∧
    (binWeight ((pPoly n D K).eval ((2 ^ R : ℕ) : ℤ)).toNat : ℤ) =
      (R : ℤ) + (K : ℤ) + 2 + (D : ℤ) - (binWeight (2 * n - 4) : ℤ) := by
  let P := pPoly n D K
  let p_neg : ℕ → Bool := fun j => decide (j = 2)
  have hP_eval :
      P.eval ((2 ^ R : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (D + 3 + 1), P.coeff j * ((2 ^ R : ℕ) : ℤ) ^ j := by
    exact Polynomial.eval_eq_sum_range' (n := D + 3 + 1)
      (lt_of_le_of_lt (natDegree_pPoly_le n D K) (by omega)) ((2 ^ R : ℕ) : ℤ)
  have hP_signed :=
    binWeight_signed_eval R (D + 3) (fun j => P.coeff j) p_neg
      (by rfl) (by dsimp only [p_neg]; simp only [decide_eq_false_iff_not]; omega)
      (by intro j _ hj; dsimp only [p_neg] at hj ⊢; simp at hj ⊢; omega)
      (by
        intro j _ hj
        dsimp only [p_neg] at hj; simp at hj; subst hj
        change -((2 ^ R : ℕ) : ℤ) < (pPoly n D K).coeff 2 ∧ (pPoly n D K).coeff 2 < 0
        rw [coeff_pPoly]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
        constructor <;> omega)
      (by
        intro j hj hnf
        dsimp only [p_neg] at hnf; simp at hnf
        change 0 < (pPoly n D K).coeff j ∧ (pPoly n D K).coeff j < ((2 ^ R : ℕ) : ℤ)
        rw [coeff_pPoly]
        have h2K_pos : (0 : ℤ) < ((2 ^ K : ℕ) : ℤ) := by positivity
        split_ifs <;> omega)
  refine ⟨by rw [hP_eval]; exact hP_signed.1, ?_⟩
  rw [hP_eval, hP_signed.2]
  have hfilt_neg : (Finset.range (D + 3 + 1)).filter (fun j => p_neg j = true) = {2} := by
    ext j; simp only [p_neg, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      decide_eq_true_eq]
    constructor
    · exact And.right
    · rintro rfl; exact ⟨by omega, rfl⟩
  have hfilt_pos :
      (Finset.range (D + 3 + 1)).filter (fun j => p_neg j = false) =
        ({0, 1, 3} : Finset ℕ) ∪ Finset.Ico 4 (D + 4) := by
    ext j
    simp only [p_neg, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico, decide_eq_false_iff_not]
    omega
  have hdisj : Disjoint ({0, 1, 3} : Finset ℕ) (Finset.Ico 4 (D + 4)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
    rw [Finset.mem_Ico] at hj2
    omega
  rw [hfilt_neg, hfilt_pos, Finset.card_singleton, Nat.cast_one, one_mul,
    Finset.sum_singleton, Finset.sum_union hdisj]
  have hneg_val : (-P.coeff 2).toNat - 1 = 2 * n - 4 := by
    change (-(pPoly n D K).coeff 2).toNat - 1 = 2 * n - 4
    rw [coeff_pPoly]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]; omega
  rw [hneg_val]
  have hd0 : digitOf R (fun j => P.coeff j) p_neg 0 = 1 := by
    unfold digitOf; simp [P, p_neg, coeff_pPoly]
  have hd1 : digitOf R (fun j => P.coeff j) p_neg 1 = 2 := by
    unfold digitOf; simp [P, p_neg, coeff_pPoly]
  have hd3 : digitOf R (fun j => P.coeff j) p_neg 3 = 2 ^ K - 1 := by
    unfold digitOf
    have h1 : (pPoly n D K).coeff 3 = ((2 ^ K : ℕ) : ℤ) := by
      rw [coeff_pPoly]; simp
    have hpos : (1 : ℤ) ≤ ((2 ^ K : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    rw [if_neg (by dsimp only [p_neg]; decide), if_pos (by dsimp only [p_neg]; decide)]
    change ((pPoly n D K).coeff 3 - 1).toNat = 2 ^ K - 1
    rw [h1]
    omega
  have h3sum :
      ∑ j ∈ ({0, 1, 3} : Finset ℕ), (binWeight (digitOf R (fun j => P.coeff j) p_neg j) : ℤ) =
        2 + (K : ℤ) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hd0, hd1, hd3, binWeight_one, binWeight_two]
    have hbwM : binWeight (2 ^ K - 1) = K := by
      have := binWeight_sub_pow (t := K) (c := 1) (by decide) Nat.one_le_two_pow
      simpa [binWeight_zero] using this
    rw [hbwM]
    push_cast; ring
  have hDsum :
      ∑ j ∈ Finset.Ico 4 (D + 4), (binWeight (digitOf R (fun j => P.coeff j) p_neg j) : ℤ) =
        (D : ℤ) := by
    have heach : ∀ j ∈ Finset.Ico 4 (D + 4),
        (binWeight (digitOf R (fun j => P.coeff j) p_neg j) : ℤ) = 1 := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hdj : digitOf R (fun j => P.coeff j) p_neg j = 1 := by
        unfold digitOf
        have h1 : p_neg j = false := by dsimp only [p_neg]; simp; omega
        have h2 : ¬ (0 < j ∧ p_neg (j - 1) = true) := by dsimp only [p_neg]; simp; omega
        rw [if_neg (by rw [h1]; decide), if_neg h2]
        change ((pPoly n D K).coeff j).toNat = 1
        rw [coeff_pPoly]
        split_ifs <;> omega
      rw [hdj, binWeight_one]; rfl
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.add_sub_cancel]
  rw [h3sum, hDsum]
  ring

/-! ### Part 7: Main construction and verification for all `n ≥ 4` -/

private lemma sixteen_mul_pow_four_le (n : ℕ) (hn : 4 ≤ n) :
    16 * n ^ 4 ≤ 2 ^ (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpow : 2 ^ (4 * (k + 1)) = 16 * 2 ^ (4 * k) := by
      rw [show 4 * (k + 1) = 4 * k + 4 by ring, pow_add]
      ring
    rw [hpow]
    have hstep : (k + 1) ^ 4 ≤ 16 * k ^ 4 := by
      have : k + 1 ≤ 2 * k := by omega
      calc
        (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 * k ^ 4 := by ring
    exact le_trans (Nat.mul_le_mul_left 16 hstep) (Nat.mul_le_mul_left 16 ih)

private lemma constant_lower_bound {n D K : ℕ} (hn : 4 ≤ n) (hD_big : (n ^ 2 + 3 * n + 1) * K + 6 * n + 2 ≤ D)
    (hM : ((2 : ℕ) ^ n * (2 * n + D) ^ n : ℤ) < ((2 ^ K : ℕ) : ℤ)) :
    let N := n * (D + 3)
    let c : ℕ → ℤ := fun j => ((pPoly n D K) ^ n).coeff j
    let negSet := (Finset.range (N + 1)).filter (fun j => negPn n j = true)
    let posSet := (Finset.range (N + 1)).filter (fun j => negPn n j = false)
    let posDigit : ℕ → ℕ := fun j =>
      if 0 < j ∧ negPn n (j - 1) = true then (c j - 1).toNat else (c j).toNat
    (((n + 1) * K : ℕ) : ℤ) ≤
      (∑ j ∈ posSet, (binWeight (posDigit j) : ℤ))
      - (∑ j ∈ negSet, (binWeight ((-c j).toNat - 1) : ℤ))
      - (n : ℤ) * ((K : ℤ) + 2 + (D : ℤ) - (binWeight (2 * n - 4) : ℤ)) := by
  intro N c negSet posSet posDigit
  have hc_signs := pPoly_pow_signs (K := K) hn (by omega) hM
  have hneg_card : negSet.card = n - 1 := negPn_card
  have hpos_lb :
      ((n * D + (D - 4 * n - 2) : ℕ) : ℤ) ≤ ∑ j ∈ posSet, (binWeight (posDigit j) : ℤ) := by
    let S_hi := Finset.Ico (3 * n + 1) (N + 1)
    let S_mid := Finset.Ico (3 * n + 4 * n) (3 * n + D - 2)
    have hShi_sub : S_hi ⊆ posSet := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      simp only [posSet, negPn, Finset.mem_filter, Finset.mem_range, decide_eq_false_iff_not]
      exact ⟨by omega, by omega⟩
    have hSmid_sub : S_mid ⊆ S_hi := by
      intro j hj
      rw [Finset.mem_Ico] at hj ⊢
      have hN_eq : N = 3 * n + n * D := by dsimp only [N]; ring
      have hDle : D ≤ n * D := Nat.le_mul_of_pos_left D (by omega)
      omega
    have hposDigit_hi : ∀ j ∈ S_hi, posDigit j = (c j).toNat := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hnot : ¬ (0 < j ∧ negPn n (j - 1) = true) := by
        unfold negPn; simp; omega
      dsimp only [posDigit]
      rw [if_neg hnot]
    have h1 : ∀ j ∈ S_hi, (1 : ℤ) ≤ (binWeight (posDigit j) : ℤ) := by
      intro j hj
      rw [hposDigit_hi j hj]
      rw [Finset.mem_Ico] at hj
      have hpos : 0 < c j := (hc_signs j (by omega)).2 (by unfold negPn; simp; omega)
      exact_mod_cast one_le_binWeight (by omega : 0 < (c j).toNat)
    have h2 : ∀ j ∈ S_mid, (2 : ℤ) ≤ (binWeight (posDigit j) : ℤ) := by
      intro j hj
      rw [hposDigit_hi j (hSmid_sub hj)]
      rw [Finset.mem_Ico] at hj
      have heq : j = 3 * n + (j - 3 * n) := by omega
      dsimp only [c]
      rw [heq]
      exact_mod_cast pPoly_pow_two_le hn (by omega) (by omega) hM
    have hstep1 :
        ∑ j ∈ S_hi, (binWeight (posDigit j) : ℤ) ≤ ∑ j ∈ posSet, (binWeight (posDigit j) : ℤ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hShi_sub (fun _ _ _ => by positivity)
    have hstep2 :
        (S_hi.card : ℤ) + (S_mid.card : ℤ) ≤ ∑ j ∈ S_hi, (binWeight (posDigit j) : ℤ) := by
      rw [← Finset.sum_sdiff hSmid_sub]
      have ha : ((S_hi \ S_mid).card : ℤ) ≤ ∑ j ∈ S_hi \ S_mid, (binWeight (posDigit j) : ℤ) := by
        calc
          ((S_hi \ S_mid).card : ℤ) = ∑ _j ∈ S_hi \ S_mid, (1 : ℤ) := by simp
          _ ≤ ∑ j ∈ S_hi \ S_mid, (binWeight (posDigit j) : ℤ) :=
            Finset.sum_le_sum (fun j hj => h1 j (Finset.sdiff_subset hj))
      have hb : 2 * (S_mid.card : ℤ) ≤ ∑ j ∈ S_mid, (binWeight (posDigit j) : ℤ) := by
        calc
          2 * (S_mid.card : ℤ) = ∑ _j ∈ S_mid, (2 : ℤ) := by simp [mul_comm]
          _ ≤ ∑ j ∈ S_mid, (binWeight (posDigit j) : ℤ) := Finset.sum_le_sum h2
      have hcard_sd : (S_hi \ S_mid).card + S_mid.card = S_hi.card :=
        Finset.card_sdiff_add_card_eq_card hSmid_sub
      omega
    have hcard_hi : S_hi.card = n * D := by
      dsimp only [S_hi, N]
      rw [Nat.card_Ico]
      have : n * (D + 3) = n * D + 3 * n := by ring
      omega
    have hcard_mid : S_mid.card = D - 4 * n - 2 := by
      dsimp only [S_mid]
      rw [Nat.card_Ico]
      omega
    rw [hcard_hi, hcard_mid] at hstep2
    push_cast at hstep2 ⊢
    linarith
  have hneg_ub :
      ∑ j ∈ negSet, (binWeight ((-c j).toNat - 1) : ℤ) ≤
        ((n - 1 : ℕ) : ℤ) * (((n + 1) * K : ℕ) : ℤ) := by
    have heach : ∀ j ∈ negSet, (binWeight ((-c j).toNat - 1) : ℤ) ≤ (((n + 1) * K : ℕ) : ℤ) := by
      intro j _
      have hlt := abs_coeff_pPoly_pow_lt (K := K) (j := j) hn hM
      have hneg_lt : -c j < ((2 ^ ((n + 1) * K) : ℕ) : ℤ) := by
        dsimp only [c]
        linarith [(abs_lt.mp hlt).1]
      have hpow_pos : 0 < 2 ^ ((n + 1) * K) := by positivity
      have hnat : (-c j).toNat - 1 < 2 ^ ((n + 1) * K) := by omega
      exact_mod_cast binWeight_le_of_lt_pow hnat
    calc
      ∑ j ∈ negSet, (binWeight ((-c j).toNat - 1) : ℤ)
        ≤ ∑ _j ∈ negSet, (((n + 1) * K : ℕ) : ℤ) := Finset.sum_le_sum heach
      _ = (negSet.card : ℤ) * (((n + 1) * K : ℕ) : ℤ) := by simp
      _ = ((n - 1 : ℕ) : ℤ) * (((n + 1) * K : ℕ) : ℤ) := by rw [hneg_card]
  have hbw_nn : (0 : ℤ) ≤ (binWeight (2 * n - 4) : ℤ) := by positivity
  have hcast_big : (((n ^ 2 + 3 * n + 1) * K + 6 * n + 2 : ℕ) : ℤ) ≤ (D : ℤ) := by
    exact_mod_cast hD_big
  push_cast at hpos_lb hneg_ub hcast_big ⊢
  have hsub1 : ((D - 4 * n - 2 : ℕ) : ℤ) = (D : ℤ) - 4 * (n : ℤ) - 2 := by
    have : 4 * n + 2 ≤ D := by omega
    omega
  have hsub2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hsub1] at hpos_lb
  rw [hsub2] at hneg_ub
  nlinarith

private lemma exists_witness_of_ge_four {n : ℕ} (hn : 4 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ binWeight (k ^ n) = n * binWeight k := by
  let D : ℕ := 2 ^ (4 * n)
  let K : ℕ := n * (Nat.log 2 (4 * n + 2 * D) + 2)
  have hD_ge : 65536 ≤ D := by
    dsimp only [D]
    calc 65536 = 2 ^ (4 * 4) := by decide
      _ ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog_bnd : Nat.log 2 (4 * n + 2 * D) ≤ 4 * n + 1 := by
    have hlt : 4 * n + 2 * D < 2 ^ (4 * n + 2) := by
      have h4n : 4 * n < 2 * D := by
        have h16 := sixteen_mul_pow_four_le n hn
        have h1 : n ≤ n ^ 4 := le_self_pow₀ (by omega) (by decide)
        dsimp only [D] at *
        omega
      have hpow : 2 ^ (4 * n + 2) = 4 * D := by
        dsimp only [D]; rw [pow_add]; ring
      omega
    have := Nat.log_lt_of_lt_pow (by omega : 4 * n + 2 * D ≠ 0) hlt
    omega
  have hK_le : K ≤ n * (4 * n + 3) := Nat.mul_le_mul_left n (by omega)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hM : ((2 : ℕ) ^ n * (2 * n + D) ^ n : ℤ) < ((2 ^ K : ℕ) : ℤ) := by
    have hnat : 2 ^ n * (2 * n + D) ^ n < 2 ^ K := by
      have h1 : 4 * n + 2 * D < 2 ^ (Nat.log 2 (4 * n + 2 * D) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      calc
        2 ^ n * (2 * n + D) ^ n = (4 * n + 2 * D) ^ n := by
          rw [← mul_pow]; congr 1; ring
        _ < (2 ^ (Nat.log 2 (4 * n + 2 * D) + 1)) ^ n :=
          Nat.pow_lt_pow_left h1 (by omega)
        _ = 2 ^ (n * (Nat.log 2 (4 * n + 2 * D) + 1)) := by
          rw [← pow_mul, Nat.mul_comm]
        _ < 2 ^ K := Nat.pow_lt_pow_right (by decide) (by dsimp only [K]; nlinarith)
    exact_mod_cast hnat
  have hD_big : (n ^ 2 + 3 * n + 1) * K + 6 * n + 2 ≤ D := by
    have h1 : (n ^ 2 + 3 * n + 1) * K ≤ (n ^ 2 + 3 * n + 1) * (n * (4 * n + 3)) :=
      Nat.mul_le_mul_left _ hK_le
    have h2 : (n ^ 2 + 3 * n + 1) * (n * (4 * n + 3)) + 6 * n + 2 ≤ 16 * n ^ 4 := by
      have hn2 : 4 * n ≤ n ^ 2 := by nlinarith
      have hn3 : 16 * n ^ 2 ≤ n ^ 4 := by nlinarith
      have hn4 : 4 * n ^ 3 ≤ n ^ 4 := by nlinarith
      nlinarith
    exact le_trans (by omega : (n ^ 2 + 3 * n + 1) * K + 6 * n + 2 ≤
        (n ^ 2 + 3 * n + 1) * (n * (4 * n + 3)) + 6 * n + 2)
      (le_trans h2 (sixteen_mul_pow_four_le n hn))
  let P := pPoly n D K
  let N := n * (D + 3)
  let c : ℕ → ℤ := fun j => (P ^ n).coeff j
  let negSet := (Finset.range (N + 1)).filter (fun j => negPn n j = true)
  let posSet := (Finset.range (N + 1)).filter (fun j => negPn n j = false)
  let posDigit : ℕ → ℕ := fun j =>
    if 0 < j ∧ negPn n (j - 1) = true then (c j - 1).toNat else (c j).toNat
  let C : ℤ :=
    (∑ j ∈ posSet, (binWeight (posDigit j) : ℤ))
    - (∑ j ∈ negSet, (binWeight ((-c j).toNat - 1) : ℤ))
    - (n : ℤ) * ((K : ℤ) + 2 + (D : ℤ) - (binWeight (2 * n - 4) : ℤ))
  have hC_ge : (((n + 1) * K : ℕ) : ℤ) ≤ C := constant_lower_bound hn hD_big hM
  let R : ℕ := C.toNat
  have hR_eq : (R : ℤ) = C := Int.toNat_of_nonneg (le_trans (by positivity) hC_ge)
  have hR_ge : (n + 1) * K ≤ R := by omega
  have hpowR_ge : 2 ^ ((n + 1) * K) ≤ 2 ^ R := Nat.pow_le_pow_right (by decide) hR_ge
  have h2K_lt : 2 ^ K < 2 ^ R := Nat.pow_lt_pow_right (by decide) (by nlinarith)
  have hA_lt : 2 * n - 3 < 2 ^ R := by
    have h1 : 2 * n - 3 < 2 ^ n * (2 * n + D) ^ n := by
      have h2n : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      have hbase : 2 * n + D ≤ (2 * n + D) ^ n := le_self_pow₀ (by omega) (by omega)
      have hmul := Nat.mul_le_mul h2n hbase
      omega
    exact lt_trans (lt_trans h1 (by exact_mod_cast hM)) h2K_lt
  have hP := binWeight_pPoly_eval (D := D) (K := K) (R := R) hn (by omega) h2K_lt hA_lt
  let k : ℕ := (P.eval ((2 ^ R : ℕ) : ℤ)).toNat
  have hk_pos : 0 < k := by dsimp only [k, P]; have := hP.1; omega
  have hk_cast : (k : ℤ) = P.eval ((2 ^ R : ℕ) : ℤ) := Int.toNat_of_nonneg hP.1.le
  have hbw_k :
      (binWeight k : ℤ) = (R : ℤ) + (K : ℤ) + 2 + (D : ℤ) - (binWeight (2 * n - 4) : ℤ) := hP.2
  have hc_signs := pPoly_pow_signs (K := K) hn (by omega) hM
  have hPn_eval :
      (P ^ n).eval ((2 ^ R : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (N + 1), c j * ((2 ^ R : ℕ) : ℤ) ^ j := by
    have hdeg : (P ^ n).natDegree ≤ N :=
      le_trans Polynomial.natDegree_pow_le (Nat.mul_le_mul_left n (natDegree_pPoly_le n D K))
    exact Polynomial.eval_eq_sum_range' (n := N + 1) (lt_of_le_of_lt hdeg (by omega)) ((2 ^ R : ℕ) : ℤ)
  have hPn_signed :=
    binWeight_signed_eval R N c (negPn n)
      (by unfold negPn; simp)
      (by
        unfold negPn
        have hN3 : 3 * n ≤ N := by dsimp only [N]; nlinarith
        simp; omega)
      (by intro j _ hj; unfold negPn at hj ⊢; simp at hj ⊢; omega)
      (by
        intro j hj hnj
        have hneg := (hc_signs j hj).1 hnj
        have hlt := abs_coeff_pPoly_pow_lt (K := K) (j := j) hn hM
        have hpow_cast : ((2 ^ ((n + 1) * K) : ℕ) : ℤ) ≤ ((2 ^ R : ℕ) : ℤ) := by
          exact_mod_cast hpowR_ge
        exact ⟨by linarith [(abs_lt.mp hlt).1], hneg⟩)
      (by
        intro j hj hnf
        have hpos := (hc_signs j hj).2 hnf
        have hlt := abs_coeff_pPoly_pow_lt (K := K) (j := j) hn hM
        have hpow_cast : ((2 ^ ((n + 1) * K) : ℕ) : ℤ) ≤ ((2 ^ R : ℕ) : ℤ) := by
          exact_mod_cast hpowR_ge
        exact ⟨hpos, by linarith [(abs_lt.mp hlt).2]⟩)
  have hkn_eq :
      k ^ n = (∑ j ∈ Finset.range (N + 1), c j * ((2 ^ R : ℕ) : ℤ) ^ j).toNat := by
    have hcast : ((k ^ n : ℕ) : ℤ) = ∑ j ∈ Finset.range (N + 1), c j * ((2 ^ R : ℕ) : ℤ) ^ j := by
      rw [← hPn_eval, Polynomial.eval_pow, ← hk_cast]
      push_cast; rfl
    omega
  have hpos_digits_eq :
      ∑ j ∈ posSet, (binWeight (digitOf R c (negPn n) j) : ℤ) =
        ∑ j ∈ posSet, (binWeight (posDigit j) : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_filter] at hj
    dsimp only [digitOf, posDigit]
    rw [if_neg (by rw [hj.2]; decide)]
  have hneg_card : negSet.card = n - 1 := negPn_card
  have hbw_kn : (binWeight (k ^ n) : ℤ) = (n : ℤ) * (binWeight k : ℤ) := by
    rw [hkn_eq, hPn_signed.2, hpos_digits_eq, hneg_card, hbw_k]
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hsub]
    dsimp only [C] at hR_eq
    linarith
  exact ⟨k, hk_pos, by exact_mod_cast hbw_kn⟩

end OMA_A358268_R2_H1

theorem OMA.solution : OMA.R_oeis_a358268_R2.H1 := by
  rw [OMA.R_oeis_a358268_R2.H1, Filter.eventually_atTop]
  exact ⟨4, fun _ hn => OMA_A358268_R2_H1.exists_witness_of_ge_four hn⟩
