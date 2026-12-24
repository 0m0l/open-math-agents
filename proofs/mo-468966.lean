import OMAStatements.S_mo_468966


-- === MO468966/TreeAlgebra.lean ===
section
/-!
# Algebraic Generating-Function Identity for MO 468966

Proves that the recurrence sequence `aSeq` satisfies
`(2 * n - 1) * aSeq n = 3 * (n - 1) * (2 * n - 1).choose (n - 2)` for all `n ≥ 1`,
via formal power series over `ℚ`.
-/

namespace MO468966

def catalan2 (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), catalan k * catalan (m - k)

def catalan4 (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), catalan2 k * catalan2 (m - k)

def aSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    2 * (∑ k : Fin (n + 2), aSeq k.1 * catalan (n + 1 - k.1)) +
      catalan2 n + (if n = 0 then 0 else 2 * catalan4 (n - 1))

private lemma aSeq_succ_succ (n : ℕ) :
    aSeq (n + 2) =
      2 * (∑ k ∈ Finset.range (n + 2), aSeq k * catalan (n + 1 - k)) +
        catalan2 n + (if n = 0 then 0 else 2 * catalan4 (n - 1)) := by
  rw [aSeq, Fin.sum_univ_eq_sum_range (fun k => aSeq k * catalan (n + 1 - k))]

private lemma coeff_mul_range (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

private lemma coeff_zero_X_mul_ps (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]

private noncomputable def psDeriv (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f

private lemma coeff_psDeriv (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f := by
  simp [psDeriv]

private lemma psDeriv_add (f g : PowerSeries ℚ) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  ext n
  simp [coeff_psDeriv, mul_add]

private lemma psDeriv_sub (f g : PowerSeries ℚ) :
    psDeriv (f - g) = psDeriv f - psDeriv g := by
  ext n
  simp [coeff_psDeriv, mul_sub]

private lemma psDeriv_const (c : ℚ) : psDeriv (PowerSeries.C c) = 0 := by
  ext n
  simp [coeff_psDeriv]

private lemma psDeriv_X : psDeriv (PowerSeries.X : PowerSeries ℚ) = 1 := by
  ext n
  cases n <;> simp [coeff_psDeriv, PowerSeries.coeff_X]

private lemma psDeriv_C_mul (c : ℚ) (f : PowerSeries ℚ) :
    psDeriv (PowerSeries.C c * f) = PowerSeries.C c * psDeriv f := by
  ext n
  simp [coeff_psDeriv]
  ring

private lemma psDeriv_mul (f g : PowerSeries ℚ) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  ext n
  rw [coeff_psDeriv, map_add, coeff_mul_range, coeff_mul_range, coeff_mul_range, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℚ) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) =
      (∑ k ∈ Finset.range (n + 2),
        (k : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) +
      (∑ k ∈ Finset.range (n + 2),
        PowerSeries.coeff k f * (((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - k) g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_sub_of_le hk'
    calc
      ((n + 1 : ℕ) : ℚ) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g)
          = ((k : ℚ) + ((n + 1 - k : ℕ) : ℚ)) *
              (PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g) := by rw [hnat]
      _ = (k : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g +
            PowerSeries.coeff k f *
              (((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - k) g) := by ring
  rw [h1]
  have hL : ∑ k ∈ Finset.range (n + 2),
      (k : ℚ) * PowerSeries.coeff k f * PowerSeries.coeff (n + 1 - k) g =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (psDeriv f) * PowerSeries.coeff (n - k) g := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_psDeriv, Nat.succ_sub_succ_eq_sub]
  have hR : ∑ k ∈ Finset.range (n + 2),
      PowerSeries.coeff k f * (((n + 1 - k : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - k) g) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k f * PowerSeries.coeff (n - k) (psDeriv g) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_psDeriv, Nat.sub_add_comm hk']
  rw [hL, hR]

private lemma eq_C_of_psDeriv_eq_zero {f : PowerSeries ℚ} (h : psDeriv f = 0) :
    f = PowerSeries.C (PowerSeries.constantCoeff f) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    have hm := congrArg (PowerSeries.coeff m) h
    rw [coeff_psDeriv, map_zero] at hm
    have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hcoeff : PowerSeries.coeff (m + 1) f = 0 := (mul_eq_zero.mp hm).resolve_left hne
    simpa [PowerSeries.coeff_C] using hcoeff

private lemma eq_zero_of_one_sub_four_X_mul_eq_zero {f : PowerSeries ℚ}
    (h : (1 - 4 * PowerSeries.X) * f = 0) : f = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn := congrArg (PowerSeries.coeff n) h
    rw [map_zero, sub_mul, one_mul, map_sub, mul_assoc,
      show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,
      PowerSeries.coeff_C_mul] at hn
    cases n with
    | zero =>
      rw [coeff_zero_X_mul_ps, mul_zero, sub_zero] at hn
      simpa using hn
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul] at hn
      have hm : PowerSeries.coeff m f = 0 := ih m (Nat.lt_succ_self m)
      rw [hm, mul_zero, sub_zero] at hn
      simpa using hn

private lemma central_binom_succ (n : ℕ) :
    (n + 1) * (2 * (n + 1)).choose (n + 1) = (4 * n + 2) * (2 * n).choose n := by
  have h1 : (2 * n + 2).choose (n + 1) * (n + 1) = (2 * n + 2) * (2 * n + 1).choose n := by
    have := Nat.add_one_mul_choose_eq (2 * n + 1) n
    linarith
  have h2 : (2 * n + 1).choose n * (n + 1) = (2 * n + 1) * (2 * n).choose n := by
    have hsym : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) := by
      have h := Nat.choose_symm (show n + 1 ≤ 2 * n + 1 by omega)
      have hsub : 2 * n + 1 - (n + 1) = n := by omega
      rw [hsub] at h
      exact h
    rw [hsym]
    have := Nat.add_one_mul_choose_eq (2 * n) n
    linarith
  have h3 : (2 * (n + 1)).choose (n + 1) * (n + 1) * (n + 1) =
      (4 * n + 2) * (2 * n).choose n * (n + 1) := by
    have h2n : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2n, h1]
    calc
      (2 * n + 2) * (2 * n + 1).choose n * (n + 1)
          = 2 * (n + 1) * ((2 * n + 1).choose n * (n + 1)) := by ring
      _ = 2 * (n + 1) * ((2 * n + 1) * (2 * n).choose n) := by rw [h2]
      _ = (4 * n + 2) * (2 * n).choose n * (n + 1) := by ring
  have h4 : (2 * (n + 1)).choose (n + 1) * (n + 1) = (4 * n + 2) * (2 * n).choose n :=
    Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h3
  linarith

private noncomputable def C_ps : PowerSeries ℚ :=
  PowerSeries.mk fun n => (catalan n : ℚ)

private noncomputable def B_ps : PowerSeries ℚ :=
  PowerSeries.mk fun n => ((2 * n).choose n : ℚ)

private noncomputable def A_ps : PowerSeries ℚ :=
  PowerSeries.mk fun n => (aSeq n : ℚ)

private noncomputable def D_ps : PowerSeries ℚ :=
  1 - 2 * PowerSeries.X * C_ps

private lemma C_ps_eq : C_ps = 1 + PowerSeries.X * (C_ps * C_ps) := by
  ext n
  cases n with
  | zero =>
    simp [C_ps, catalan_zero]
  | succ m =>
    rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_mul_range]
    simp only [C_ps, PowerSeries.coeff_mk]
    rw [catalan_succ']
    norm_cast
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) m

private lemma D_ps_sq : D_ps * D_ps = 1 - 4 * PowerSeries.X := by
  have h1 : C_ps - PowerSeries.X * (C_ps * C_ps) = 1 := by
    have := C_ps_eq
    linear_combination this
  dsimp [D_ps]
  linear_combination -4 * PowerSeries.X * h1

private lemma one_sub_four_X_mul_psDeriv_B :
    (1 - 4 * PowerSeries.X) * psDeriv B_ps = 2 * B_ps := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc,
    show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    rw [coeff_zero_X_mul_ps]
    simp [coeff_psDeriv, B_ps]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_psDeriv, coeff_psDeriv]
    simp only [B_ps, PowerSeries.coeff_mk]
    have hcb : (((m + 1) + 1 : ℕ) : ℚ) * ((2 * ((m + 1) + 1)).choose ((m + 1) + 1) : ℚ) =
        ((4 * (m + 1) + 2 : ℕ) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) := by
      exact_mod_cast central_binom_succ (m + 1)
    push_cast at hcb ⊢
    linarith

private lemma one_sub_four_X_mul_psDeriv_D :
    (1 - 4 * PowerSeries.X) * psDeriv D_ps = -2 * D_ps := by
  have h1 : psDeriv (D_ps * D_ps) = psDeriv (1 - 4 * PowerSeries.X) := congrArg psDeriv D_ps_sq
  rw [psDeriv_mul, psDeriv_sub,
    show (1 : PowerSeries ℚ) = PowerSeries.C 1 from (map_one PowerSeries.C).symm,
    psDeriv_const,
    show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,
    psDeriv_C_mul, psDeriv_X, mul_one, zero_sub] at h1
  have h2 : 2 * (D_ps * psDeriv D_ps) = -4 := by
    have hC4 : (PowerSeries.C 4 : PowerSeries ℚ) = 4 := map_ofNat PowerSeries.C 4
    calc
      2 * (D_ps * psDeriv D_ps) = psDeriv D_ps * D_ps + D_ps * psDeriv D_ps := by ring
      _ = -PowerSeries.C 4 := h1
      _ = -4 := by rw [hC4]
  have h3 : 2 * ((D_ps * D_ps) * psDeriv D_ps) = -4 * D_ps := by
    calc
      2 * ((D_ps * D_ps) * psDeriv D_ps) = D_ps * (2 * (D_ps * psDeriv D_ps)) := by ring
      _ = D_ps * (-4) := by rw [h2]
      _ = -4 * D_ps := by ring
  rw [D_ps_sq] at h3
  have h4 : PowerSeries.C (2 : ℚ) * ((1 - 4 * PowerSeries.X) * psDeriv D_ps + 2 * D_ps) = 0 := by
    rw [map_ofNat PowerSeries.C 2]
    linear_combination h3
  ext n
  have hn := congrArg (PowerSeries.coeff n) h4
  rw [PowerSeries.coeff_C_mul, map_zero, map_add] at hn
  have hne : (2 : ℚ) ≠ 0 := by norm_num
  have hz := (mul_eq_zero.mp hn).resolve_left hne
  rw [show (-2 : PowerSeries ℚ) * D_ps = -(2 * D_ps) by ring, map_neg]
  linarith

private lemma B_ps_mul_D_ps : B_ps * D_ps = 1 := by
  have h0 : (1 - 4 * PowerSeries.X) * psDeriv (B_ps * D_ps) = 0 := by
    rw [psDeriv_mul, mul_add]
    calc
      (1 - 4 * PowerSeries.X) * (psDeriv B_ps * D_ps) +
          (1 - 4 * PowerSeries.X) * (B_ps * psDeriv D_ps)
          = ((1 - 4 * PowerSeries.X) * psDeriv B_ps) * D_ps +
              B_ps * ((1 - 4 * PowerSeries.X) * psDeriv D_ps) := by ring
      _ = (2 * B_ps) * D_ps + B_ps * (-2 * D_ps) := by
            rw [one_sub_four_X_mul_psDeriv_B, one_sub_four_X_mul_psDeriv_D]
      _ = 0 := by ring
  have hd : psDeriv (B_ps * D_ps) = 0 := eq_zero_of_one_sub_four_X_mul_eq_zero h0
  have hc := eq_C_of_psDeriv_eq_zero hd
  have hconst : PowerSeries.constantCoeff (B_ps * D_ps) = 1 := by
    simp [B_ps, D_ps]
  rw [hc, hconst, map_one]

private lemma coeff_C_ps_sq (m : ℕ) :
    PowerSeries.coeff m (C_ps * C_ps) = (catalan2 m : ℚ) := by
  rw [coeff_mul_range]
  simp [C_ps, catalan2]

private lemma coeff_C_ps_four (m : ℕ) :
    PowerSeries.coeff m ((C_ps * C_ps) * (C_ps * C_ps)) = (catalan4 m : ℚ) := by
  rw [coeff_mul_range]
  simp [coeff_C_ps_sq, catalan4]

private lemma A_ps_mul_D_ps :
    A_ps * D_ps =
      PowerSeries.X ^ 2 * (C_ps * C_ps) +
        2 * PowerSeries.X ^ 3 * ((C_ps * C_ps) * (C_ps * C_ps)) := by
  ext n
  have hLHS : PowerSeries.coeff n (A_ps * D_ps) =
      PowerSeries.coeff n A_ps - 2 * PowerSeries.coeff n (PowerSeries.X * (A_ps * C_ps)) := by
    have : A_ps * D_ps = A_ps - PowerSeries.C 2 * (PowerSeries.X * (A_ps * C_ps)) := by
      rw [map_ofNat PowerSeries.C 2]; dsimp [D_ps]; ring
    rw [this, map_sub, PowerSeries.coeff_C_mul]
  rw [hLHS, map_add, mul_assoc,
    show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul]
  match n with
  | 0 =>
    rw [coeff_zero_X_mul_ps, pow_two, mul_assoc, coeff_zero_X_mul_ps,
      show (PowerSeries.X : PowerSeries ℚ) ^ 3 = PowerSeries.X * PowerSeries.X ^ 2 by ring,
      mul_assoc, coeff_zero_X_mul_ps]
    simp [A_ps, aSeq]
  | 1 =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mul_range,
      pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_zero_X_mul_ps,
      show (PowerSeries.X : PowerSeries ℚ) ^ 3 = PowerSeries.X * (PowerSeries.X * PowerSeries.X) by ring,
      mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_zero_X_mul_ps]
    simp [A_ps, aSeq]
  | m + 2 =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_mul_range]
    have hX2 : PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * (C_ps * C_ps)) =
        (catalan2 m : ℚ) := by
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
        coeff_C_ps_sq]
    have hX3 : PowerSeries.coeff (m + 2) (PowerSeries.X ^ 3 * ((C_ps * C_ps) * (C_ps * C_ps))) =
        if m = 0 then 0 else (catalan4 (m - 1) : ℚ) := by
      rw [show (PowerSeries.X : PowerSeries ℚ) ^ 3 =
            PowerSeries.X * (PowerSeries.X * PowerSeries.X) by ring,
        mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      cases m with
      | zero => rw [coeff_zero_X_mul_ps]; simp
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, coeff_C_ps_four]
        simp
    rw [hX2, hX3]
    simp only [A_ps, C_ps, PowerSeries.coeff_mk, aSeq_succ_succ]
    split_ifs <;> push_cast <;> ring

private lemma four_X_mul_A_ps :
    4 * (PowerSeries.X * A_ps) =
      (4 - 14 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * B_ps +
        (-4 + 6 * PowerSeries.X) := by
  have hXC : 2 * PowerSeries.X * C_ps = 1 - D_ps := by
    dsimp [D_ps]; ring
  have hX2C2 : 4 * (PowerSeries.X ^ 2 * (C_ps * C_ps)) = 2 - 4 * PowerSeries.X - 2 * D_ps := by
    have hsq : (2 * PowerSeries.X * C_ps) * (2 * PowerSeries.X * C_ps) =
        (1 - D_ps) * (1 - D_ps) := by rw [hXC]
    have hl : (2 * PowerSeries.X * C_ps) * (2 * PowerSeries.X * C_ps) =
        4 * (PowerSeries.X ^ 2 * (C_ps * C_ps)) := by ring
    have hr : (1 - D_ps) * (1 - D_ps) = 1 - 2 * D_ps + D_ps * D_ps := by ring
    rw [hl, hr, D_ps_sq] at hsq
    linear_combination hsq
  have hX4C4 : 16 * (PowerSeries.X ^ 4 * ((C_ps * C_ps) * (C_ps * C_ps))) =
      (2 - 4 * PowerSeries.X - 2 * D_ps) * (2 - 4 * PowerSeries.X - 2 * D_ps) := by
    have hsq := congrArg (fun t => t * t) hX2C2
    linear_combination hsq
  have h3 : (2 - 4 * PowerSeries.X - 2 * D_ps) * (2 - 4 * PowerSeries.X - 2 * D_ps) =
      8 - 32 * PowerSeries.X + 16 * PowerSeries.X ^ 2 + (-8 + 16 * PowerSeries.X) * D_ps := by
    linear_combination 4 * D_ps_sq
  have h8 : 8 * (PowerSeries.X ^ 4 * ((C_ps * C_ps) * (C_ps * C_ps))) =
      4 - 16 * PowerSeries.X + 8 * PowerSeries.X ^ 2 + (-4 + 8 * PowerSeries.X) * D_ps := by
    have hcomb : 2 * (8 * (PowerSeries.X ^ 4 * ((C_ps * C_ps) * (C_ps * C_ps))) -
        (4 - 16 * PowerSeries.X + 8 * PowerSeries.X ^ 2 + (-4 + 8 * PowerSeries.X) * D_ps)) = 0 := by
      linear_combination hX4C4 + h3
    ext n
    have hn := congrArg (PowerSeries.coeff n) hcomb
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_C_mul, map_zero, map_sub] at hn
    have hne : (2 : ℚ) ≠ 0 := by norm_num
    linarith [(mul_eq_zero.mp hn).resolve_left hne]
  have hMain : 4 * (PowerSeries.X * A_ps) * D_ps =
      (4 - 14 * PowerSeries.X + 4 * PowerSeries.X ^ 2) + (-4 + 6 * PowerSeries.X) * D_ps := by
    have h1 := congrArg (fun t => 4 * PowerSeries.X * t) A_ps_mul_D_ps
    linear_combination h1 + PowerSeries.X * hX2C2 + h8
  have hBD : B_ps * D_ps = 1 := B_ps_mul_D_ps
  calc
    4 * (PowerSeries.X * A_ps)
        = (4 * (PowerSeries.X * A_ps) * D_ps) * B_ps := by
            calc
              4 * (PowerSeries.X * A_ps) = 4 * (PowerSeries.X * A_ps) * (B_ps * D_ps) := by
                rw [hBD, mul_one]
              _ = (4 * (PowerSeries.X * A_ps) * D_ps) * B_ps := by ring
    _ = ((4 - 14 * PowerSeries.X + 4 * PowerSeries.X ^ 2) +
          (-4 + 6 * PowerSeries.X) * D_ps) * B_ps := by rw [hMain]
    _ = (4 - 14 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * B_ps +
          (-4 + 6 * PowerSeries.X) * (B_ps * D_ps) := by ring
    _ = (4 - 14 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * B_ps +
          (-4 + 6 * PowerSeries.X) := by rw [hBD, mul_one]

private lemma four_aSeq_eq_central_binom (m : ℕ) :
    4 * (aSeq (m + 2) : ℚ) =
      4 * ((2 * (m + 3)).choose (m + 3) : ℚ) -
        14 * ((2 * (m + 2)).choose (m + 2) : ℚ) +
        4 * ((2 * (m + 1)).choose (m + 1) : ℚ) := by
  have h := congrArg (PowerSeries.coeff (m + 3)) four_X_mul_A_ps
  have hL : PowerSeries.coeff (m + 3) (4 * (PowerSeries.X * A_ps)) = 4 * (aSeq (m + 2) : ℚ) := by
    rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [A_ps]
  rw [hL, map_add] at h
  have hpoly : PowerSeries.coeff (m + 3) ((-4 : PowerSeries ℚ) + 6 * PowerSeries.X) = 0 := by
    rw [map_add, map_neg,
      show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,
      show (6 : PowerSeries ℚ) = PowerSeries.C 6 from (map_ofNat PowerSeries.C 6).symm,
      PowerSeries.coeff_C, if_neg (by omega), neg_zero, zero_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero]
  rw [hpoly, add_zero] at h
  have hexp : ((4 : PowerSeries ℚ) - 14 * PowerSeries.X + 4 * PowerSeries.X ^ 2) * B_ps =
      PowerSeries.C (4 : ℚ) * B_ps - PowerSeries.C (14 : ℚ) * (PowerSeries.X * B_ps) +
        PowerSeries.C (4 : ℚ) * (PowerSeries.X * (PowerSeries.X * B_ps)) := by
    rw [map_ofNat PowerSeries.C 4, map_ofNat PowerSeries.C 14]; ring
  rw [hexp, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at h
  simpa [B_ps] using h

private lemma choose_bridge (m : ℕ) :
    (m + 3) * (m + 2) * (2 * m + 3).choose m =
      (2 * m + 3) * (m + 1) * (2 * (m + 1)).choose (m + 1) := by
  have h1 : (2 * m + 3).choose (m + 1) * (m + 1) = (2 * m + 3) * (2 * m + 2).choose m := by
    have := Nat.add_one_mul_choose_eq (2 * m + 2) m
    linarith
  have h2 : (2 * m + 3).choose (m + 1) * (m + 1) = (m + 3) * (2 * m + 3).choose m := by
    have := Nat.choose_succ_right_eq (2 * m + 3) m
    have hsub : 2 * m + 3 - m = m + 3 := by omega
    rw [hsub] at this
    linarith
  have h3 : (2 * m + 2).choose (m + 1) * (m + 1) = (m + 2) * (2 * m + 2).choose m := by
    have := Nat.choose_succ_right_eq (2 * m + 2) m
    have hsub : 2 * m + 2 - m = m + 2 := by omega
    rw [hsub] at this
    linarith
  have h2n : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [h2n]
  have h4 : (m + 3) * (m + 2) * (2 * m + 3).choose m * (m + 1) =
      (2 * m + 3) * (m + 1) * (2 * m + 2).choose (m + 1) * (m + 1) := by
    calc
      (m + 3) * (m + 2) * (2 * m + 3).choose m * (m + 1)
          = ((m + 3) * (2 * m + 3).choose m) * (m + 2) * (m + 1) := by ring
      _ = ((2 * m + 3).choose (m + 1) * (m + 1)) * (m + 2) * (m + 1) := by rw [← h2]
      _ = ((2 * m + 3) * (2 * m + 2).choose m) * (m + 2) * (m + 1) := by rw [h1]
      _ = (2 * m + 3) * ((m + 2) * (2 * m + 2).choose m) * (m + 1) := by ring
      _ = (2 * m + 3) * ((2 * m + 2).choose (m + 1) * (m + 1)) * (m + 1) := by rw [← h3]
      _ = (2 * m + 3) * (m + 1) * (2 * m + 2).choose (m + 1) * (m + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h4

theorem aSeq_closed_form (n : ℕ) (hn : 1 ≤ n) :
    (2 * n - 1) * aSeq n = 3 * (n - 1) * (2 * n - 1).choose (n - 2) := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      simp [aSeq]
    | succ m =>
      have hsub1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      have hsub2 : m + 2 - 1 = m + 1 := by omega
      have hsub3 : m + 2 - 2 = m := by omega
      rw [hsub1, hsub2, hsub3]
      suffices hq : 4 * (((2 * m + 3 : ℕ) : ℚ) * (aSeq (m + 2) : ℚ)) =
          4 * (3 * ((m + 1 : ℕ) : ℚ) * ((2 * m + 3).choose m : ℚ)) by
        have hq' : ((2 * m + 3 : ℕ) : ℚ) * (aSeq (m + 2) : ℚ) =
            3 * ((m + 1 : ℕ) : ℚ) * ((2 * m + 3).choose m : ℚ) := by linarith
        exact_mod_cast hq'
      have h4a := four_aSeq_eq_central_binom m
      have hx1 : ((m + 2 : ℕ) : ℚ) * ((2 * (m + 2)).choose (m + 2) : ℚ) =
          ((4 * (m + 1) + 2 : ℕ) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) := by
        exact_mod_cast central_binom_succ (m + 1)
      have hx2 : ((m + 3 : ℕ) : ℚ) * ((2 * (m + 3)).choose (m + 3) : ℚ) =
          ((4 * (m + 2) + 2 : ℕ) : ℚ) * ((2 * (m + 2)).choose (m + 2) : ℚ) := by
        exact_mod_cast central_binom_succ (m + 2)
      have hc : ((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ) * ((2 * m + 3).choose m : ℚ) =
          ((2 * m + 3 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) * ((2 * (m + 1)).choose (m + 1) : ℚ) := by
        exact_mod_cast choose_bridge m
      have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hm3 : ((m + 3 : ℕ) : ℚ) ≠ 0 := by positivity
      have hx1' : ((2 * (m + 2)).choose (m + 2) : ℚ) =
          ((4 * (m + 1) + 2 : ℕ) : ℚ) / ((m + 2 : ℕ) : ℚ) *
            ((2 * (m + 1)).choose (m + 1) : ℚ) := by
        field_simp [hm2]; linarith
      have hx2' : ((2 * (m + 3)).choose (m + 3) : ℚ) =
          ((4 * (m + 2) + 2 : ℕ) : ℚ) / ((m + 3 : ℕ) : ℚ) *
            ((2 * (m + 2)).choose (m + 2) : ℚ) := by
        field_simp [hm3]; linarith
      have hc' : ((2 * m + 3).choose m : ℚ) =
          ((2 * m + 3 : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) /
            (((m + 3 : ℕ) : ℚ) * ((m + 2 : ℕ) : ℚ)) *
            ((2 * (m + 1)).choose (m + 1) : ℚ) := by
        field_simp [hm2, hm3]; linarith
      have hLHS : 4 * (((2 * m + 3 : ℕ) : ℚ) * (aSeq (m + 2) : ℚ)) =
          ((2 * m + 3 : ℕ) : ℚ) * (4 * (aSeq (m + 2) : ℚ)) := by ring
      rw [hLHS, h4a, hx2', hx1', hc']
      push_cast
      field_simp [hm2, hm3]
      ring

end MO468966
end


-- === MO468966/IntervalModules.lean ===
section
/-!
# Representation Theory of `UT K n` (Interval Modules and Decomposition)

Establishes matrix units in `UT K n`, concrete interval modules `IntervalMod K n a b`,
indecomposability, projectivity of `IntervalMod K n 0 b`, the 2-term short exact sequence
`0 → P(a - 1) → P(b) → I(a, b) → 0`, longest-chain splitting for finite-dimensional modules,
and rank-invariant uniqueness of interval multiplicities.
-/

namespace MO468966

open CategoryTheory ModuleCat OMA.S_mo_468966

/-- Upper-triangular matrix unit `E_{i, j}` in `UT K n` for `i ≤ j`. -/
def matUnit (K : Type) [Field K] (n : ℕ) (i j : Fin n) (hij : i ≤ j) : UT K n :=
  ⟨Matrix.single i j 1, by
    intro a b hab
    simp only [Matrix.single_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact absurd hab (not_lt_of_ge hij)
    · rfl⟩

lemma matUnit_diag (K : Type) [Field K] (n : ℕ) (i : Fin n) :
    matUnit K n i i le_rfl = unit K n i := rfl

lemma matUnit_mul (K : Type) [Field K] (n : ℕ) (i j k l : Fin n) (hij : i ≤ j) (hkl : k ≤ l) :
    matUnit K n i j hij * matUnit K n k l hkl =
      if h : j = k then matUnit K n i l (hij.trans (h ▸ hkl)) else 0 := by
  split_ifs with h
  · subst h
    apply Subtype.ext
    ext a b
    rw [Subalgebra.coe_mul, Matrix.mul_apply]
    simp only [matUnit, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · by_cases h1 : i = a <;> by_cases h2 : l = b <;> simp [h1, h2]
    · intro t _ htj
      have hne : ¬ (i = a ∧ j = t) := fun h => htj h.2.symm
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · apply Subtype.ext
    ext a b
    rw [Subalgebra.coe_mul, Matrix.mul_apply]
    simp only [matUnit, Matrix.single_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases h1 : i = a ∧ j = t
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬ (k = j ∧ l = b) := fun hk => h hk.1.symm
      simp [hne]
    · simp [h1]

lemma unit_mul_unit (K : Type) [Field K] (n : ℕ) (i j : Fin n) :
    unit K n i * unit K n j = if i = j then unit K n i else 0 := by
  have h := matUnit_mul K n i i j j le_rfl le_rfl
  rw [matUnit_diag, matUnit_diag] at h
  rw [h]
  split_ifs with hij
  · subst hij; rfl
  · rfl

lemma sum_unit (K : Type) [Field K] (n : ℕ) :
    (∑ i : Fin n, unit K n i) = 1 := by
  apply Subtype.ext
  ext a b
  rw [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply]
  simp only [unit, Matrix.single_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
    simp [hne]

lemma ut_eq_sum_matUnit (K : Type) [Field K] (n : ℕ) (A : UT K n) :
    A = ∑ i : Fin n, ∑ j : Fin n,
      if h : i ≤ j then algebraMap K (UT K n) (A.1 i j) * matUnit K n i j h else 0 := by
  apply Subtype.ext
  ext a b
  have hsum : ∀ (f : Fin n → Fin n → UT K n),
      (∑ i : Fin n, ∑ j : Fin n, f i j).1 a b = ∑ i : Fin n, ∑ j : Fin n, (f i j).1 a b := by
    intro f
    simp [Matrix.sum_apply]
  rw [hsum]
  have hterm : ∀ i j : Fin n,
      (if h : i ≤ j then algebraMap K (UT K n) (A.1 i j) * matUnit K n i j h else 0).1 a b =
      if i = a ∧ j = b then (if i ≤ j then A.1 i j else 0) else 0 := by
    intro i j
    split_ifs with h1 h2 h3
    · rcases h2 with ⟨rfl, rfl⟩
      rw [Subalgebra.coe_mul, Matrix.mul_apply]
      simp [matUnit, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.single_apply]
    · rw [Subalgebra.coe_mul, Matrix.mul_apply]
      simp only [matUnit, Matrix.single_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      change (algebraMap K (Matrix (Fin n) (Fin n) K) (A.1 i j)) a t * _ = 0
      rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
      by_cases hta : a = t
      · subst hta
        have : ¬ (i = a ∧ j = b) := h2
        simp [this]
      · simp [hta]
    · rcases h3 with ⟨rfl, rfl⟩
      rfl
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp only [true_and, ↓reduceIte]
      by_cases hab : a ≤ b
      · simp [hab]
      · simp only [hab, ↓reduceIte]
        exact A.2 (lt_of_not_ge hab)
    · intro j _ hjb
      simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [hia]
  · intro ha; exact absurd (Finset.mem_univ a) ha

instance finiteDimensional_UT (K : Type) [Field K] (n : ℕ) : FiniteDimensional K (UT K n) := by
  change FiniteDimensional K (UT K n).toSubmodule
  infer_instance

lemma finiteDimensional_of_moduleFinite (K : Type) [Field K] (n : ℕ)
    (M : ModuleCat.{0} (UT K n)) [Module.Finite (UT K n) M] : FiniteDimensional K M :=
  Module.Finite.trans (UT K n) M

/-- The `i`-th vertex subspace `e_i • N` of a `UT K n`-submodule `N` of `M`. -/
def vertexSub (K : Type) [Field K] (n : ℕ) (M : ModuleCat.{0} (UT K n))
    (N : Submodule (UT K n) M) (i : Fin n) : Submodule K M where
  carrier := {y : M | y ∈ N ∧ unit K n i • y = y}
  add_mem' ha hb := ⟨N.add_mem ha.1 hb.1, by rw [smul_add, ha.2, hb.2]⟩
  zero_mem' := ⟨N.zero_mem, smul_zero _⟩
  smul_mem' c x hx := by
    refine ⟨?_, ?_⟩
    · have hmem : algebraMap K (UT K n) c • x ∈ N := N.smul_mem _ hx.1
      simpa [algebraMap_smul] using hmem
    · change unit K n i • (c • x) = c • x
      rw [← algebraMap_smul (UT K n) c x, smul_smul, ← Algebra.commutes, mul_smul, hx.2]

lemma span_unit_image_eq_vertexSub (K : Type) [Field K] (n : ℕ)
    (M : ModuleCat.{0} (UT K n)) (N : Submodule (UT K n) M) (i : Fin n) :
    Submodule.span K ((fun x : M => unit K n i • x) '' (N : Set M)) =
      vertexSub K n M N i := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨N.smul_mem _ hx, ?_⟩
    rw [smul_smul, unit_mul_unit]
    simp
  · intro y hy
    exact Submodule.subset_span ⟨y, hy.1, hy.2⟩

lemma dimVec_eq_finrank_vertexSub (K : Type) [Field K] (n : ℕ)
    (M : ModuleCat.{0} (UT K n)) (N : Submodule (UT K n) M) (i : Fin n) :
    dimVec K n M N i = (Module.finrank K (vertexSub K n M N i) : ℚ) := by
  unfold dimVec
  rw [span_unit_image_eq_vertexSub]

lemma dimVec_submodule_eq (K : Type) [Field K] (n : ℕ)
    (M : ModuleCat.{0} (UT K n)) (N : Submodule (UT K n) M) (i : Fin n) :
    dimVec K n M N i = dimVec K n (ModuleCat.of (UT K n) N) ⊤ i := by
  rw [dimVec_eq_finrank_vertexSub, dimVec_eq_finrank_vertexSub]
  congr 1
  let e : vertexSub K n (ModuleCat.of (UT K n) N) ⊤ i ≃ₗ[K] vertexSub K n M N i :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, congrArg Subtype.val x.2.2⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, ⟨trivial, Subtype.ext y.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.finrank_eq.symm

lemma dimVec_top_iso (K : Type) [Field K] (n : ℕ)
    {M₁ M₂ : ModuleCat.{0} (UT K n)} (e : M₁ ≅ M₂) (i : Fin n) :
    dimVec K n M₁ ⊤ i = dimVec K n M₂ ⊤ i := by
  rw [dimVec_eq_finrank_vertexSub, dimVec_eq_finrank_vertexSub]
  congr 1
  let f : vertexSub K n M₁ ⊤ i ≃ₗ[K] vertexSub K n M₂ ⊤ i :=
    { toFun := fun x => ⟨e.hom x.1, ⟨trivial, by
        have h := map_smul e.hom.hom (unit K n i) x.1
        change e.hom (unit K n i • x.1) = unit K n i • e.hom x.1 at h
        rw [← h, x.2.2]⟩⟩
      invFun := fun y => ⟨e.inv y.1, ⟨trivial, by
        have h := map_smul e.inv.hom (unit K n i) y.1
        change e.inv (unit K n i • y.1) = unit K n i • e.inv y.1 at h
        rw [← h, y.2.2]⟩⟩
      left_inv := fun x => Subtype.ext (by
        change (e.hom ≫ e.inv) x.1 = x.1
        rw [e.hom_inv_id]; rfl)
      right_inv := fun y => Subtype.ext (by
        change (e.inv ≫ e.hom) y.1 = y.1
        rw [e.inv_hom_id]; rfl)
      map_add' := fun x y => Subtype.ext (map_add e.hom.hom x.1 y.1)
      map_smul' := fun c x => Subtype.ext (by
        change e.hom (algebraMap K (UT K n) c • x.1) = algebraMap K (UT K n) c • e.hom x.1
        exact map_smul e.hom.hom (algebraMap K (UT K n) c) x.1) }
  exact f.finrank_eq

/-- Concrete interval module `I(a, b)` over `UT K n`, supported on `{r : Fin n | a ≤ r ≤ b}`. -/
structure IntervalMod (K : Type) [Field K] (n : ℕ) (a b : Fin n) where
  val : {r : Fin n // a ≤ r ∧ r ≤ b} → K

lemma IntervalMod.ext {K : Type} [Field K] {n : ℕ} {a b : Fin n}
    {x y : IntervalMod K n a b} (h : ∀ r, x.val r = y.val r) : x = y := by
  cases x; cases y; congr; funext r; exact h r

def intervalModEquiv (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    IntervalMod K n a b ≃ ({r : Fin n // a ≤ r ∧ r ≤ b} → K) where
  toFun x := x.val
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

instance intervalModAddCommGroup (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    AddCommGroup (IntervalMod K n a b) :=
  (intervalModEquiv K n a b).addCommGroup

lemma intervalMod_zero_val {K : Type} [Field K] {n : ℕ} {a b : Fin n}
    (r : {r : Fin n // a ≤ r ∧ r ≤ b}) :
    (0 : IntervalMod K n a b).val r = 0 := rfl

lemma intervalMod_add_val {K : Type} [Field K] {n : ℕ} {a b : Fin n}
    (x y : IntervalMod K n a b) (r : {r : Fin n // a ≤ r ∧ r ≤ b}) :
    (x + y).val r = x.val r + y.val r := rfl

lemma intervalMod_sum_val {K : Type} [Field K] {n : ℕ} {a b : Fin n} {ι : Type*}
    (s : Finset ι) (f : ι → IntervalMod K n a b) (r : {r : Fin n // a ≤ r ∧ r ≤ b}) :
    (∑ i ∈ s, f i).val r = ∑ i ∈ s, (f i).val r := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, intervalMod_add_val, ih]

def intervalSMul {K : Type} [Field K] {n : ℕ} {a b : Fin n}
    (A : UT K n) (x : IntervalMod K n a b) : IntervalMod K n a b :=
  ⟨fun r => ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, A.1 r.1 s.1 * x.val s⟩

instance intervalModModule (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    Module (UT K n) (IntervalMod K n a b) where
  smul := intervalSMul
  one_smul x := by
    apply IntervalMod.ext; intro r
    change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b},
      (1 : Matrix (Fin n) (Fin n) K) r.1 s.1 * x.val s = x.val r
    rw [Finset.sum_eq_single r]
    · simp
    · intro s _ hsr
      have hne : r.1 ≠ s.1 := fun h => hsr (Subtype.ext h.symm)
      simp [hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  mul_smul A B x := by
    apply IntervalMod.ext; intro r
    change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, (A.1 * B.1) r.1 s.1 * x.val s =
      ∑ t : {t : Fin n // a ≤ t ∧ t ≤ b}, A.1 r.1 t.1 *
        (∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, B.1 t.1 s.1 * x.val s)
    simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : ∑ t : Fin n, ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b},
        A.1 r.1 t * B.1 t s.1 * x.val s =
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => a ≤ t ∧ t ≤ b),
        ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, A.1 r.1 t * B.1 t s.1 * x.val s := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
      rw [Finset.mem_filter] at ht
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hrt : r.1 ≤ t
      · have hts : ¬ t ≤ s.1 := by
          intro hle
          exact ht ⟨Finset.mem_univ t, r.2.1.trans hrt, hle.trans s.2.2⟩
        have hB : B.1 t s.1 = 0 := B.2 (lt_of_not_ge hts)
        simp [hB]
      · have hA : A.1 r.1 t = 0 := A.2 (lt_of_not_ge hrt)
        simp [hA]
    rw [hsplit]
    refine Finset.sum_bij
      (fun t ht => ⟨t, (Finset.mem_filter.mp ht).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun t _ => ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩, rfl⟩)
      (fun t _ => Finset.sum_congr rfl fun s _ => by ring)
  smul_zero A := IntervalMod.ext fun r => by
    change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, A.1 r.1 s.1 * (0 : K) = 0
    simp
  smul_add A x y := IntervalMod.ext fun r => by
    change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, A.1 r.1 s.1 * (x.val s + y.val s) =
      (∑ s, A.1 r.1 s.1 * x.val s) + (∑ s, A.1 r.1 s.1 * y.val s)
    simp_rw [mul_add, Finset.sum_add_distrib]
  add_smul A B x := IntervalMod.ext fun r => by
    change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, (A.1 r.1 s.1 + B.1 r.1 s.1) * x.val s =
      (∑ s, A.1 r.1 s.1 * x.val s) + (∑ s, B.1 r.1 s.1 * x.val s)
    simp_rw [add_mul, Finset.sum_add_distrib]
  zero_smul x := IntervalMod.ext fun r => by
    change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, (0 : K) * x.val s = 0
    simp

/-- `K`-module structure on `IntervalMod K n a b` via scalar restriction from `UT K n`. -/
instance intervalModKModule (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    Module K (IntervalMod K n a b) :=
  Module.compHom (IntervalMod K n a b) (algebraMap K (UT K n))

instance intervalModScalarTower (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    IsScalarTower K (UT K n) (IntervalMod K n a b) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- `I(a, b)` as an object of `ModuleCat.{0} (UT K n)`. -/
abbrev intervalObj (K : Type) [Field K] (n : ℕ) (a b : Fin n) : ModuleCat.{0} (UT K n) :=
  ModuleCat.of (UT K n) (IntervalMod K n a b)

lemma intervalObj_matUnit_val (K : Type) [Field K] (n : ℕ) (a b : Fin n)
    (i j : Fin n) (hij : i ≤ j) (x : IntervalMod K n a b)
    (r : {r : Fin n // a ≤ r ∧ r ≤ b}) :
    (matUnit K n i j hij • x).val r =
      if _hr : r.1 = i then
        if hj : a ≤ j ∧ j ≤ b then x.val ⟨j, hj⟩ else 0
      else 0 := by
  change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, Matrix.single i j (1 : K) r.1 s.1 * x.val s = _
  split_ifs with hr hj
  · subst hr
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro s _ hs
      have hne : j ≠ s.1 := fun h => hs (Subtype.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun s _ => ?_
    have hne : j ≠ s.1 := fun h => hj (h ▸ s.2)
    simp [hne]
  · refine Finset.sum_eq_zero fun s _ => ?_
    have hne : i ≠ r.1 := fun h => hr h.symm
    simp [hne]

lemma intervalObj_algebraMap_smul_val (K : Type) [Field K] (n : ℕ) (a b : Fin n)
    (c : K) (x : IntervalMod K n a b) (r : {r : Fin n // a ≤ r ∧ r ≤ b}) :
    (algebraMap K (UT K n) c • x).val r = c * x.val r := by
  change ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b},
    Matrix.diagonal (fun _ => c) r.1 s.1 * x.val s = c * x.val r
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne : r.1 ≠ s.1 := fun h => hsr (Subtype.ext h.symm)
    simp [hne]
  · intro hr; exact absurd (Finset.mem_univ r) hr

lemma intervalObj_ksmul_val (K : Type) [Field K] (n : ℕ) (a b : Fin n)
    (c : K) (x : intervalObj K n a b) (r : {r : Fin n // a ≤ r ∧ r ≤ b}) :
    (c • x).val r = c * x.val r := by
  rw [← algebraMap_smul (UT K n) c x]
  exact intervalObj_algebraMap_smul_val K n a b c x r

/-- `K`-linear equivalence identifying `intervalObj K n a b` with functions on `[a, b]`. -/
def intervalModEquivFun (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    intervalObj K n a b ≃ₗ[K] ({r : Fin n // a ≤ r ∧ r ≤ b} → K) where
  toFun x := x.val
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv f := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    funext r
    exact intervalObj_ksmul_val K n a b c x r

instance intervalObj_finiteDimensional (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    FiniteDimensional K (intervalObj K n a b) :=
  (intervalModEquivFun K n a b).symm.finiteDimensional

instance intervalObj_moduleFinite (K : Type) [Field K] (n : ℕ) (a b : Fin n) :
    Module.Finite (UT K n) (intervalObj K n a b) :=
  Module.Finite.of_restrictScalars_finite K (UT K n) (intervalObj K n a b)

lemma dimVec_intervalObj (K : Type) [Field K] (n : ℕ) (a b i : Fin n) :
    dimVec K n (intervalObj K n a b) ⊤ i = if a ≤ i ∧ i ≤ b then 1 else 0 := by
  rw [dimVec_eq_finrank_vertexSub]
  split_ifs with hi
  · let e : vertexSub K n (intervalObj K n a b) ⊤ i ≃ₗ[K] K :=
      { toFun := fun y => y.1.val ⟨i, hi⟩
        invFun := fun c => ⟨(⟨fun r => if r.1 = i then c else 0⟩ : intervalObj K n a b), ⟨trivial, by
          apply IntervalMod.ext; intro r
          rw [← matUnit_diag, intervalObj_matUnit_val]
          split_ifs with hr <;> simp [hr]⟩⟩
        left_inv := fun y => by
          apply Subtype.ext
          apply IntervalMod.ext; intro r
          have hy := y.2.2
          have hval := congrArg (fun z : intervalObj K n a b => z.val r) hy
          rw [← matUnit_diag, intervalObj_matUnit_val] at hval
          change (if r.1 = i then y.1.val ⟨i, hi⟩ else 0) = y.1.val r
          split_ifs with hr
          · have hr' : r = ⟨i, hi⟩ := Subtype.ext hr
            subst hr'
            rfl
          · simp only [hr, ↓reduceDIte] at hval
            exact hval
        right_inv := fun c => by simp
        map_add' := fun _ _ => rfl
        map_smul' := fun c y => intervalObj_ksmul_val K n a b c y.1 ⟨i, hi⟩ }
    rw [e.finrank_eq, Module.finrank_self]
    norm_num
  · have hsub : Subsingleton (vertexSub K n (intervalObj K n a b) ⊤ i) := by
      constructor; intro x y
      apply Subtype.ext; apply IntervalMod.ext; intro r
      have hx := congrArg (fun z : intervalObj K n a b => z.val r) x.2.2
      have hy := congrArg (fun z : intervalObj K n a b => z.val r) y.2.2
      rw [← matUnit_diag, intervalObj_matUnit_val] at hx hy
      have hne : r.1 ≠ i := fun h => hi (h ▸ r.2)
      simp only [hne, ↓reduceDIte] at hx hy
      rw [← hx, ← hy]
    rw [Module.finrank_zero_of_subsingleton]
    norm_num

/-- Standard basis generator at vertex `b` of `intervalObj K n a b` (when `a ≤ b`). -/
def intervalGen (K : Type) [Field K] (n : ℕ) (a b : Fin n) : intervalObj K n a b :=
  ⟨fun r => if r.1 = b then 1 else 0⟩

lemma intervalObj_isIndecomposable (K : Type) [Field K] (n : ℕ) (a b : Fin n) (hab : a ≤ b) :
    IsIndecomposable (⊤ : Submodule (UT K n) (intervalObj K n a b)) := by
  have hb : a ≤ b ∧ b ≤ b := ⟨hab, le_rfl⟩
  have hgen_ne : intervalGen K n a b ≠ 0 := by
    intro h
    have hval := congrArg (fun z : intervalObj K n a b => z.val ⟨b, hb⟩) h
    change (if b = b then (1 : K) else 0) = 0 at hval
    simp at hval
  have hgen_span : ∀ N : Submodule (UT K n) (intervalObj K n a b),
      intervalGen K n a b ∈ N → N = ⊤ := by
    intro N hmem
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ r : {r : Fin n // a ≤ r ∧ r ≤ b},
        algebraMap K (UT K n) (x.val r) • (matUnit K n r.1 b r.2.2 • intervalGen K n a b) := by
      apply IntervalMod.ext; intro s
      rw [intervalMod_sum_val]
      rw [Finset.sum_eq_single s]
      · rw [algebraMap_smul, intervalObj_ksmul_val, intervalObj_matUnit_val]
        simp [hb, intervalGen]
      · intro r _ hrs
        rw [algebraMap_smul, intervalObj_ksmul_val, intervalObj_matUnit_val]
        have hne : s.1 ≠ r.1 := fun h => hrs (Subtype.ext h.symm)
        simp [hne]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hx]
    exact N.sum_mem fun r _ => N.smul_mem _ (N.smul_mem _ hmem)
  refine ⟨?_, ?_⟩
  · intro htop
    have hmem : intervalGen K n a b ∈ (⊥ : Submodule (UT K n) (intervalObj K n a b)) := by
      rw [← htop]; trivial
    rw [Submodule.mem_bot] at hmem
    exact hgen_ne hmem
  · intro N₁ N₂ hsup hinf
    have hmem : intervalGen K n a b ∈ N₁ ⊔ N₂ := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
    have hu1 : unit K n b • x₁ = algebraMap K (UT K n) (x₁.val ⟨b, hb⟩) • intervalGen K n a b := by
      apply IntervalMod.ext; intro r
      rw [← matUnit_diag, intervalObj_matUnit_val, algebraMap_smul, intervalObj_ksmul_val]
      split_ifs with hr <;> simp [hr, intervalGen]
    have hu2 : unit K n b • x₂ = algebraMap K (UT K n) (x₂.val ⟨b, hb⟩) • intervalGen K n a b := by
      apply IntervalMod.ext; intro r
      rw [← matUnit_diag, intervalObj_matUnit_val, algebraMap_smul, intervalObj_ksmul_val]
      split_ifs with hr <;> simp [hr, intervalGen]
    have h12 : x₁.val ⟨b, hb⟩ + x₂.val ⟨b, hb⟩ = 1 := by
      have hval := congrArg (fun z : intervalObj K n a b => z.val ⟨b, hb⟩) hsum
      simpa [intervalGen, intervalMod_add_val] using hval
    by_cases hc1 : x₁.val ⟨b, hb⟩ ≠ 0
    · have hgen1 : intervalGen K n a b ∈ N₁ := by
        have hsm : algebraMap K (UT K n) (x₁.val ⟨b, hb⟩)⁻¹ • (unit K n b • x₁) ∈ N₁ :=
          N₁.smul_mem _ (N₁.smul_mem _ hx₁)
        rw [hu1, smul_smul, ← map_mul, inv_mul_cancel₀ hc1, map_one, one_smul] at hsm
        exact hsm
      have hN1 : N₁ = ⊤ := hgen_span N₁ hgen1
      rw [hN1, top_inf_eq] at hinf
      exact Or.inr hinf
    · push Not at hc1
      have hc2 : x₂.val ⟨b, hb⟩ = 1 := by rw [hc1, zero_add] at h12; exact h12
      have hgen2 : intervalGen K n a b ∈ N₂ := by
        have hsm := N₂.smul_mem (unit K n b) hx₂
        rw [hu2, hc2, map_one, one_smul] at hsm
        exact hsm
      have hN2 : N₂ = ⊤ := hgen_span N₂ hgen2
      rw [hN2, inf_top_eq] at hinf
      exact Or.inl hinf

/-- Every projective interval module `I(0, b)` is projective in `ModuleCat (UT K n)`. -/
lemma intervalObj_zero_projective (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (b : Fin n) :
    Projective (intervalObj K n ⟨0, hn⟩ b) := by
  let Robj : ModuleCat.{0} (UT K n) := ModuleCat.of (UT K n) (UT K n)
  have hRproj : Projective Robj := by
    refine ⟨fun {E X} f e he => ?_⟩
    rcases (ModuleCat.epi_iff_surjective e).mp he (f 1) with ⟨u, hu⟩
    refine ⟨ModuleCat.ofHom
      { toFun := fun a => a • u
        map_add' := fun a₁ a₂ => add_smul a₁ a₂ u
        map_smul' := fun a₁ a₂ => mul_smul a₁ a₂ u }, ?_⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro a
    change e (a • u) = f a
    rw [map_smul e.hom a u]
    change a • e u = f a
    rw [hu, ← map_smul f.hom a 1]
    change f (a * 1) = f a
    rw [mul_one]
  let sec : intervalObj K n ⟨0, hn⟩ b ⟶ Robj := ModuleCat.ofHom
    { toFun := fun x =>
        ⟨fun r c => if h : c = b ∧ r ≤ b then x.val ⟨r, ⟨Nat.zero_le r.1, h.2⟩⟩ else 0, by
          intro i j hij
          dsimp only
          split_ifs with h
          · exact absurd hij (not_lt_of_ge (h.1 ▸ h.2))
          · rfl⟩
      map_add' := fun x y => by
        apply Subtype.ext; ext r c
        change (if h : c = b ∧ r ≤ b then x.val _ + y.val _ else 0) =
          (if h : c = b ∧ r ≤ b then x.val _ else 0) + (if h : c = b ∧ r ≤ b then y.val _ else 0)
        split_ifs <;> simp
      map_smul' := fun A x => by
        apply Subtype.ext; ext r c
        change (if h : c = b ∧ r ≤ b then
            ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ b}, A.1 r s.1 * x.val s else 0) =
          ∑ t : Fin n, A.1 r t * (if h : c = b ∧ t ≤ b then x.val ⟨t, ⟨Nat.zero_le t.1, h.2⟩⟩ else 0)
        by_cases hcb : c = b
        · subst c
          by_cases hrb : r ≤ b
          · simp only [true_and, hrb, ↓reduceDIte]
            symm
            have hsub : ∑ t : Fin n, A.1 r t *
                (if h : t ≤ b then x.val ⟨t, ⟨Nat.zero_le t.1, h⟩⟩ else 0) =
              ∑ t ∈ Finset.univ.filter (fun t : Fin n => ⟨0, hn⟩ ≤ t ∧ t ≤ b),
                A.1 r t * (if h : t ≤ b then x.val ⟨t, ⟨Nat.zero_le t.1, h⟩⟩ else 0) := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
              rw [Finset.mem_filter] at ht
              have hnot : ¬ t ≤ b := fun h => ht ⟨Finset.mem_univ t, Nat.zero_le t.1, h⟩
              simp [hnot]
            rw [hsub]
            refine Finset.sum_bij
              (fun t ht => ⟨t, (Finset.mem_filter.mp ht).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun s _ => ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
              (fun t ht => by
                have hle : t ≤ b := (Finset.mem_filter.mp ht).2.2
                simp [hle])
          · simp only [true_and, hrb, ↓reduceDIte]
            symm
            refine Finset.sum_eq_zero fun t _ => ?_
            split_ifs with htb
            · have hrt : t < r := lt_of_le_of_lt htb (lt_of_not_ge hrb)
              rw [A.2 hrt, zero_mul]
            · rw [mul_zero]
        · simp [hcb] }
  let ret : Robj ⟶ intervalObj K n ⟨0, hn⟩ b := ModuleCat.ofHom
    { toFun := fun A => ⟨fun r => A.1 r.1 b⟩
      map_add' := fun _ _ => IntervalMod.ext fun _ => rfl
      map_smul' := fun A B => by
        apply IntervalMod.ext; intro r
        change (A.1 * B.1) r.1 b =
          ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ b}, A.1 r.1 s.1 * B.1 s.1 b
        rw [Matrix.mul_apply]
        have hsub : ∑ t : Fin n, A.1 r.1 t * B.1 t b =
            ∑ t ∈ Finset.univ.filter (fun t : Fin n => ⟨0, hn⟩ ≤ t ∧ t ≤ b),
              A.1 r.1 t * B.1 t b := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
          rw [Finset.mem_filter] at ht
          have hnot : ¬ t ≤ b := fun h => ht ⟨Finset.mem_univ t, Nat.zero_le t.1, h⟩
          rw [B.2 (lt_of_not_ge hnot), mul_zero]
        rw [hsub]
        refine Finset.sum_bij
          (fun t ht => ⟨t, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun s _ => ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
          (fun _ _ => rfl) }
  have hcomp : sec ≫ ret = 𝟙 _ := by
    ext x
    apply IntervalMod.ext; intro r
    change (if h : b = b ∧ r.1 ≤ b then x.val ⟨r.1, ⟨Nat.zero_le r.1.1, h.2⟩⟩ else 0) = x.val r
    simp [r.2.2]
  exact ⟨fun f e _ => ⟨sec ≫ Projective.factorThru (ret ≫ f) e, by
    rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, hcomp, Category.id_comp]⟩⟩

/-- 2-term projective resolution short complex `I(0, a - 1) → I(0, b) → I(a, b)` for `0 < a ≤ b`. -/
def intervalShortComplex (K : Type) [Field K] (n : ℕ) (a b : Fin n)
    (ha : 0 < a.1) (hab : a ≤ b) : ShortComplex (ModuleCat.{0} (UT K n)) where
  X₁ := intervalObj K n ⟨0, by omega⟩ ⟨a.1 - 1, by omega⟩
  X₂ := intervalObj K n ⟨0, by omega⟩ b
  X₃ := intervalObj K n a b
  f := ModuleCat.ofHom
    { toFun := fun x =>
        ⟨fun r => if h : r.1.1 < a.1 then
            x.val ⟨r.1, ⟨Nat.zero_le r.1.1, by
              change r.1.1 ≤ a.1 - 1; omega⟩⟩ else 0⟩
      map_add' := fun x y => IntervalMod.ext fun r => by
        change (if h : r.1.1 < a.1 then x.val _ + y.val _ else 0) =
          (if h : r.1.1 < a.1 then x.val _ else 0) + (if h : r.1.1 < a.1 then y.val _ else 0)
        split_ifs <;> simp
      map_smul' := fun A x => IntervalMod.ext fun r => by
        change (if h : r.1.1 < a.1 then
            ∑ s : {s : Fin n // ⟨0, by omega⟩ ≤ s ∧ s ≤ ⟨a.1 - 1, by omega⟩},
              A.1 r.1 s.1 * x.val s else 0) =
          ∑ s : {s : Fin n // ⟨0, by omega⟩ ≤ s ∧ s ≤ b},
            A.1 r.1 s.1 * (if h : s.1.1 < a.1 then
              x.val ⟨s.1, ⟨Nat.zero_le s.1.1, by change s.1.1 ≤ a.1 - 1; omega⟩⟩ else 0)
        by_cases hra : r.1.1 < a.1
        · simp only [hra, ↓reduceDIte]
          symm
          have hsub : ∑ s : {s : Fin n // ⟨0, by omega⟩ ≤ s ∧ s ≤ b},
              A.1 r.1 s.1 * (if h : s.1.1 < a.1 then
                x.val ⟨s.1, ⟨Nat.zero_le s.1.1, by change s.1.1 ≤ a.1 - 1; omega⟩⟩ else 0) =
            ∑ s ∈ Finset.univ.filter (fun s : {s : Fin n // ⟨0, by omega⟩ ≤ s ∧ s ≤ b} =>
                s.1.1 < a.1),
              A.1 r.1 s.1 * (if h : s.1.1 < a.1 then
                x.val ⟨s.1, ⟨Nat.zero_le s.1.1, by change s.1.1 ≤ a.1 - 1; omega⟩⟩ else 0) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
            rw [Finset.mem_filter] at hs
            have hnot : ¬ s.1.1 < a.1 := fun h => hs ⟨Finset.mem_univ s, h⟩
            simp [hnot]
          rw [hsub]
          refine Finset.sum_bij
            (fun s hs => ⟨s.1, ⟨Nat.zero_le s.1.1, by
              have hlt : s.1.1 < a.1 := (Finset.mem_filter.mp hs).2
              change s.1.1 ≤ a.1 - 1; omega⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun s₁ _ s₂ _ h => Subtype.ext
              (congrArg (fun z : {t : Fin n // ⟨0, by omega⟩ ≤ t ∧ t ≤ ⟨a.1 - 1, by omega⟩} => z.1) h))
            (fun t _ => ⟨⟨t.1, ⟨Nat.zero_le t.1.1, le_trans t.2.2 (by
                change a.1 - 1 ≤ b.1; exact Nat.le_trans (Nat.sub_le _ _) hab)⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only
                have ht : t.1.1 ≤ a.1 - 1 := Fin.le_def.mp t.2.2
                have ha' := ha
                omega⟩,
              rfl⟩)
            (fun s hs => by
              have hlt : s.1.1 < a.1 := (Finset.mem_filter.mp hs).2
              simp [hlt])
        · simp only [hra, ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun s _ => ?_
          split_ifs with hsa
          · have hlt : s.1 < r.1 := by change s.1.1 < r.1.1; omega
            rw [A.2 hlt, zero_mul]
          · rw [mul_zero] }
  g := ModuleCat.ofHom
    { toFun := fun y =>
        ⟨fun r => y.val ⟨r.1, ⟨Nat.zero_le r.1.1, r.2.2⟩⟩⟩
      map_add' := fun _ _ => IntervalMod.ext fun _ => rfl
      map_smul' := fun A y => IntervalMod.ext fun r => by
        change ∑ s : {s : Fin n // ⟨0, by omega⟩ ≤ s ∧ s ≤ b},
            A.1 r.1 s.1 * y.val s =
          ∑ s : {s : Fin n // a ≤ s ∧ s ≤ b},
            A.1 r.1 s.1 * y.val ⟨s.1, ⟨Nat.zero_le s.1.1, s.2.2⟩⟩
        have hsub : ∑ s : {s : Fin n // ⟨0, by omega⟩ ≤ s ∧ s ≤ b},
            A.1 r.1 s.1 * y.val s =
          ∑ s ∈ Finset.univ.filter (fun s : {s : Fin n // ⟨0, by omega⟩ ≤ s ∧ s ≤ b} =>
              a ≤ s.1), A.1 r.1 s.1 * y.val s := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs => ?_
          rw [Finset.mem_filter] at hs
          have hlt : s.1 < r.1 :=
            lt_of_lt_of_le (lt_of_not_ge fun h => hs ⟨Finset.mem_univ s, h⟩) r.2.1
          rw [A.2 hlt, zero_mul]
        rw [hsub]
        refine Finset.sum_bij
          (fun s hs => ⟨s.1, ⟨(Finset.mem_filter.mp hs).2, s.2.2⟩⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun s₁ _ s₂ _ h => Subtype.ext
            (congrArg (fun z : {t : Fin n // a ≤ t ∧ t ≤ b} => z.1) h))
          (fun t _ => ⟨⟨t.1, ⟨Nat.zero_le t.1.1, t.2.2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2.1⟩, rfl⟩)
          (fun _ _ => rfl) }
  zero := by
    ext x
    apply IntervalMod.ext; intro r
    change (if h : r.1.1 < a.1 then _ else (0 : K)) = 0
    have hnot : ¬ r.1.1 < a.1 := not_lt_of_ge r.2.1
    simp [hnot]

lemma intervalShortComplex_shortExact (K : Type) [Field K] (n : ℕ) (a b : Fin n)
    (ha : 0 < a.1) (hab : a ≤ b) :
    (intervalShortComplex K n a b ha hab).ShortExact := by
  have hmono : Mono (intervalShortComplex K n a b ha hab).f := by
    rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    apply IntervalMod.ext; intro r
    have hr_lt : r.1.1 < a.1 := by have hr := r.2.2; change r.1.1 ≤ a.1 - 1 at hr; omega
    have hval := congrArg (fun z : IntervalMod K n ⟨0, by omega⟩ b =>
      z.val ⟨r.1, ⟨Nat.zero_le r.1.1, le_trans r.2.2 (by
        change a.1 - 1 ≤ b.1; exact Nat.le_trans (Nat.sub_le _ _) hab)⟩⟩) hxy
    change (if h : r.1.1 < a.1 then x.val r else 0) =
      (if h : r.1.1 < a.1 then y.val r else 0) at hval
    simpa [hr_lt] using hval
  have hepi : Epi (intervalShortComplex K n a b ha hab).g := by
    rw [ModuleCat.epi_iff_surjective]
    intro z
    refine ⟨⟨fun r => if h : a ≤ r.1 then z.val ⟨r.1, ⟨h, r.2.2⟩⟩ else 0⟩, ?_⟩
    apply IntervalMod.ext; intro r
    change (if h : a ≤ r.1 then z.val ⟨r.1, ⟨h, r.2.2⟩⟩ else 0) = z.val r
    simp [r.2.1]
  have hexact : (intervalShortComplex K n a b ha hab).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    refine ⟨⟨fun r => y.val ⟨r.1, ⟨Nat.zero_le r.1.1, le_trans r.2.2 (by
      change a.1 - 1 ≤ b.1; exact Nat.le_trans (Nat.sub_le _ _) hab)⟩⟩⟩, ?_⟩
    apply IntervalMod.ext; intro r
    change (if h : r.1.1 < a.1 then y.val _ else 0) = y.val r
    split_ifs with hlt
    · rfl
    · have har : a ≤ r.1 := by change a.1 ≤ r.1.1; omega
      have hval := congrArg (fun z : IntervalMod K n a b => z.val ⟨r.1, ⟨har, r.2.2⟩⟩) hy
      exact hval.symm
  exact { exact := hexact, mono_f := hmono, epi_g := hepi }

/-- Splitting off a longest nonzero matrix-unit chain gives an interval direct summand. -/
lemma exists_interval_summand (K : Type) [Field K] (n : ℕ)
    (M : ModuleCat.{0} (UT K n)) [FiniteDimensional K M] (hM : Nontrivial M) :
    ∃ (a b : Fin n) (_ : a ≤ b) (ι : intervalObj K n a b ⟶ M) (π : M ⟶ intervalObj K n a b),
      ι ≫ π = 𝟙 (intervalObj K n a b) := by
  classical
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => ∃ h : p.1 ≤ p.2, ∃ v : M, matUnit K n p.1 p.2 h • v ≠ 0
  have hS_ne : S.Nonempty := by
    rcases exists_ne (0 : M) with ⟨x, hx⟩
    have hsum : ∑ i : Fin n, unit K n i • x = x := by
      rw [← Finset.sum_smul, sum_unit, one_smul]
    have hex : ∃ i : Fin n, unit K n i • x ≠ 0 := by
      by_contra hall
      push Not at hall
      have : ∑ i : Fin n, unit K n i • x = 0 := Finset.sum_eq_zero fun i _ => hall i
      rw [hsum] at this
      exact hx this
    rcases hex with ⟨i, hi⟩
    exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, x, hi⟩⟩
  rcases Finset.exists_max_image S (fun p => p.2.1 - p.1.1) hS_ne with ⟨⟨a, b⟩, hab_mem, hmax⟩
  rcases (Finset.mem_filter.mp hab_mem).2 with ⟨hab, v, hv⟩
  let v₀ : M := unit K n b • v
  have hv₀_eq : matUnit K n a b hab • v₀ = matUnit K n a b hab • v := by
    dsimp [v₀]
    rw [smul_smul, ← matUnit_diag, matUnit_mul]
    simp
  have hu₀_ne : matUnit K n a b hab • v₀ ≠ 0 := by rwa [hv₀_eq]
  have hmax_left : ∀ (r : Fin n) (hr : r < a) (w : M),
      matUnit K n r b (le_trans (le_of_lt hr) hab) • w = 0 := by
    intro r hr w
    by_contra hne
    have hmem : (r, b) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (le_of_lt hr) hab, w, hne⟩
    have hle := hmax (r, b) hmem
    dsimp only at hle
    have : r.1 < a.1 := hr
    have : a.1 ≤ b.1 := hab
    omega
  have hmax_right : ∀ (s : Fin n) (hs : b < s) (w : M),
      matUnit K n a s (le_trans hab (le_of_lt hs)) • w = 0 := by
    intro s hs w
    by_contra hne
    have hmem : (a, s) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hab (le_of_lt hs), w, hne⟩
    have hle := hmax (a, s) hmem
    dsimp only at hle
    have : b.1 < s.1 := hs
    have : a.1 ≤ b.1 := hab
    omega
  -- Choose a K-linear functional φ : M →ₗ[K] K with φ (E_{a, b} • v₀) = 1.
  let u₀ : M := matUnit K n a b hab • v₀
  let L₀ : Submodule K M := Submodule.span K ({u₀} : Set M)
  rcases Submodule.exists_isCompl L₀ with ⟨C₀, hC₀⟩
  let proj : M →ₗ[K] L₀ := Submodule.projectionOnto L₀ C₀ hC₀
  let coord : L₀ →ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K M u₀ hu₀_ne).symm.toLinearMap
  let φ : M →ₗ[K] K := coord.comp proj
  have hφ_u₀ : φ u₀ = 1 := by
    have hmem : u₀ ∈ L₀ := Submodule.subset_span (Set.mem_singleton u₀)
    have hproj : proj u₀ = ⟨u₀, hmem⟩ := Submodule.projectionOnto_apply_left hC₀ ⟨u₀, hmem⟩
    change coord (proj u₀) = 1
    rw [hproj]
    have h1 : LinearEquiv.toSpanNonzeroSingleton K M u₀ hu₀_ne 1 = ⟨u₀, hmem⟩ := by
      apply Subtype.ext; simp
    rw [← h1]
    exact (LinearEquiv.toSpanNonzeroSingleton K M u₀ hu₀_ne).symm_apply_apply 1
  -- Build UT-linear section ι : I(a, b) → M.
  have hι_mat : ∀ (i j : Fin n) (hij : i ≤ j) (x : intervalObj K n a b),
      matUnit K n i j hij •
        (∑ r : {r : Fin n // a ≤ r ∧ r ≤ b}, x.val r • (matUnit K n r.1 b r.2.2 • v₀)) =
      ∑ r : {r : Fin n // a ≤ r ∧ r ≤ b},
        (matUnit K n i j hij • x).val r • (matUnit K n r.1 b r.2.2 • v₀) := by
    intro i j hij x
    rw [Finset.smul_sum]
    have hL : ∀ r : {r : Fin n // a ≤ r ∧ r ≤ b},
        matUnit K n i j hij • (x.val r • (matUnit K n r.1 b r.2.2 • v₀)) =
        if h : j = r.1 then
          if hi : a ≤ i then x.val r • (matUnit K n i b (le_trans hij (h ▸ r.2.2)) • v₀) else 0
        else 0 := by
      intro r
      rw [← algebraMap_smul (UT K n) (x.val r), smul_smul, smul_smul,
        ← Algebra.commutes, mul_assoc, matUnit_mul]
      split_ifs with h hi
      · subst h
        rw [← smul_smul, algebraMap_smul]
      · subst h
        have hlt : i < a := lt_of_not_ge hi
        rw [← smul_smul, hmax_left i hlt v₀, smul_zero]
      · simp
    simp_rw [hL]
    by_cases hj : a ≤ j ∧ j ≤ b
    · rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp only [↓reduceDIte]
        by_cases hi : a ≤ i
        · have hi_mem : a ≤ i ∧ i ≤ b := ⟨hi, le_trans hij hj.2⟩
          simp only [hi, ↓reduceDIte]
          symm
          rw [Finset.sum_eq_single ⟨i, hi_mem⟩]
          · rw [intervalObj_matUnit_val]; simp [hj]
          · intro r _ hri
            rw [intervalObj_matUnit_val]
            have hne : r.1 ≠ i := fun h => hri (Subtype.ext h)
            simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hi, ↓reduceDIte]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [intervalObj_matUnit_val]
          have hne : r.1 ≠ i := fun h => hi (h ▸ r.2.1)
          simp [hne]
      · intro r _ hrj
        have hne : j ≠ r.1 := fun h => hrj (Subtype.ext h.symm)
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hzeroL : ∑ r : {r : Fin n // a ≤ r ∧ r ≤ b},
          (if h : j = r.1 then
            if hi : a ≤ i then x.val r • (matUnit K n i b (le_trans hij (h ▸ r.2.2)) • v₀) else 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : j ≠ r.1 := fun h => hj (h ▸ r.2)
        simp [hne]
      rw [hzeroL]
      symm
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [intervalObj_matUnit_val]
      simp [hj]
  let ι : intervalObj K n a b ⟶ M := ModuleCat.ofHom
    { toFun := fun x =>
        ∑ r : {r : Fin n // a ≤ r ∧ r ≤ b}, x.val r • (matUnit K n r.1 b r.2.2 • v₀)
      map_add' := fun x y => by
        simp_rw [intervalMod_add_val, add_smul, Finset.sum_add_distrib]
      map_smul' := fun A x => by
        change ∑ r : {r : Fin n // a ≤ r ∧ r ≤ b},
            (A • x).val r • (matUnit K n r.1 b r.2.2 • v₀) =
          A • ∑ r : {r : Fin n // a ≤ r ∧ r ≤ b}, x.val r • (matUnit K n r.1 b r.2.2 • v₀)
        conv_lhs => rw [ut_eq_sum_matUnit K n A]
        conv_rhs => rw [ut_eq_sum_matUnit K n A]
        simp_rw [Finset.sum_smul, intervalMod_sum_val, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [mul_smul, mul_smul, algebraMap_smul, hι_mat i j hij x, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [intervalObj_ksmul_val, algebraMap_smul, mul_smul]
        · simp [zero_smul, intervalMod_zero_val] }
  -- Build UT-linear retraction π : M → I(a, b).
  have hπ_mat : ∀ (i j : Fin n) (hij : i ≤ j) (w : M) (r : {r : Fin n // a ≤ r ∧ r ≤ b}),
      φ (matUnit K n a r.1 r.2.1 • (matUnit K n i j hij • w)) =
      (matUnit K n i j hij • (⟨fun s => φ (matUnit K n a s.1 s.2.1 • w)⟩ : intervalObj K n a b)).val r := by
    intro i j hij w r
    rw [intervalObj_matUnit_val, smul_smul, matUnit_mul]
    split_ifs with hri hj
    · subst hri; rfl
    · subst hri
      have hjb : b < j := by
        by_contra hle
        exact hj ⟨le_trans r.2.1 hij, le_of_not_gt hle⟩
      rw [hmax_right j hjb w, map_zero]
    · simp
  let π : M ⟶ intervalObj K n a b := ModuleCat.ofHom
    { toFun := fun w => ⟨fun r => φ (matUnit K n a r.1 r.2.1 • w)⟩
      map_add' := fun w₁ w₂ => IntervalMod.ext fun r => by
        change φ (matUnit K n a r.1 r.2.1 • (w₁ + w₂)) =
          φ (matUnit K n a r.1 r.2.1 • w₁) + φ (matUnit K n a r.1 r.2.1 • w₂)
        rw [smul_add, map_add]
      map_smul' := fun A w => IntervalMod.ext fun r => by
        change φ (matUnit K n a r.1 r.2.1 • (A • w)) =
          (A • (⟨fun s => φ (matUnit K n a s.1 s.2.1 • w)⟩ : intervalObj K n a b)).val r
        conv_lhs => rw [ut_eq_sum_matUnit K n A]
        conv_rhs => rw [ut_eq_sum_matUnit K n A]
        simp_rw [Finset.sum_smul, Finset.smul_sum, map_sum, intervalMod_sum_val]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [mul_smul, mul_smul, intervalObj_algebraMap_smul_val,
            smul_smul, ← Algebra.commutes, ← smul_smul, algebraMap_smul, map_smul,
            smul_eq_mul, hπ_mat i j hij w r]
        · simp [zero_smul, intervalMod_zero_val] }
  refine ⟨a, b, hab, ι, π, ?_⟩
  ext x
  apply IntervalMod.ext; intro r
  change φ (matUnit K n a r.1 r.2.1 •
      (∑ s : {s : Fin n // a ≤ s ∧ s ≤ b}, x.val s • (matUnit K n s.1 b s.2.2 • v₀))) = x.val r
  rw [Finset.smul_sum, map_sum]
  rw [Finset.sum_eq_single r]
  · rw [← algebraMap_smul (UT K n) (x.val r), smul_smul, smul_smul,
      ← Algebra.commutes, mul_assoc, matUnit_mul]
    simp only [↓reduceDIte]
    rw [← smul_smul, algebraMap_smul, map_smul, smul_eq_mul, hφ_u₀, mul_one]
  · intro s _ hsr
    rw [← algebraMap_smul (UT K n) (x.val s), smul_smul, smul_smul,
      ← Algebra.commutes, mul_assoc, matUnit_mul]
    have hne : r.1 ≠ s.1 := fun h => hsr (Subtype.ext h.symm)
    simp [hne]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Every finite-dimensional indecomposable submodule of a `UT K n`-module is isomorphic to an
interval module `I(a, b)` with `a ≤ b`. -/
lemma isIndecomposable_iso_interval (K : Type) [Field K] (n : ℕ)
    (M : ModuleCat.{0} (UT K n)) [FiniteDimensional K M]
    (N : Submodule (UT K n) M) (hN : IsIndecomposable N) :
    ∃ (a b : Fin n), a ≤ b ∧ Nonempty (ModuleCat.of (UT K n) N ≅ intervalObj K n a b) := by
  have hNT : Nontrivial (ModuleCat.of (UT K n) N) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    apply hN.1
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : N) 0)
  have : FiniteDimensional K (ModuleCat.of (UT K n) N) := by
    let incl : ModuleCat.of (UT K n) N →ₗ[K] M :=
      { toFun := fun x => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective incl Subtype.val_injective
  rcases exists_interval_summand K n (ModuleCat.of (UT K n) N) hNT with ⟨a, b, hab, ι, π, hcomp⟩
  let N₁ : Submodule (UT K n) M := (LinearMap.range ι.hom).map N.subtype
  let N₂ : Submodule (UT K n) M := (LinearMap.ker π.hom).map N.subtype
  have hsup : N₁ ⊔ N₂ = N := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨y, _, rfl⟩; exact y.2
      · rintro _ ⟨y, _, rfl⟩; exact y.2
    · intro x hx
      let y : ModuleCat.of (UT K n) N := ⟨x, hx⟩
      have hdecomp : y = ι (π y) + (y - ι (π y)) := (add_sub_cancel _ _).symm
      have h1 : (ι (π y)).1 ∈ N₁ := ⟨ι (π y), ⟨π y, rfl⟩, rfl⟩
      have h2 : (y - ι (π y)).1 ∈ N₂ := by
        refine ⟨y - ι (π y), ?_, rfl⟩
        change π.hom (y - ι (π y)) = 0
        rw [map_sub]
        have hpy : π.hom (ι (π y)) = π.hom y :=
          congrArg (fun g : intervalObj K n a b ⟶ intervalObj K n a b => g (π y)) hcomp
        rw [hpy, sub_self]
      have hx_eq : x = (ι (π y)).1 + (y - ι (π y)).1 := congrArg Subtype.val hdecomp
      rw [hx_eq]
      exact Submodule.add_mem_sup h1 h2
  have hinf : N₁ ⊓ N₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨y₁, ⟨z, rfl⟩, rfl⟩, ⟨y₂, hy₂, heq⟩⟩
    have hy : y₂ = ι z := Subtype.ext heq
    rw [hy] at hy₂
    change π.hom (ι z) = 0 at hy₂
    have hz : z = 0 := by
      have h := congrArg (fun g : intervalObj K n a b ⟶ intervalObj K n a b => g z) hcomp
      change π.hom (ι z) = z at h
      rw [← h]
      exact hy₂
    rw [Submodule.mem_bot]
    change (ι z).1 = 0
    rw [hz, map_zero]; rfl
  have hN₁_ne : N₁ ≠ ⊥ := by
    intro hbot
    have hmem : (ι (intervalGen K n a b)).1 ∈ N₁ := ⟨ι (intervalGen K n a b), ⟨_, rfl⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have hzero : ι (intervalGen K n a b) = 0 := Subtype.ext hmem
    have h1 := congrArg (fun g : intervalObj K n a b ⟶ intervalObj K n a b =>
      g (intervalGen K n a b)) hcomp
    change π (ι (intervalGen K n a b)) = intervalGen K n a b at h1
    rw [hzero, map_zero] at h1
    have hval := congrArg (fun z : intervalObj K n a b => z.val ⟨b, ⟨hab, le_rfl⟩⟩) h1
    change (0 : K) = if b = b then 1 else 0 at hval
    simp at hval
  have hN₂_bot : N₂ = ⊥ := (hN.2 N₁ N₂ hsup hinf).resolve_left hN₁_ne
  have hπ_inj : Function.Injective π.hom := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    have hmem : y.1 ∈ N₂ := ⟨y, hy, rfl⟩
    rw [hN₂_bot, Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    exact Subtype.ext hmem
  have hπ_comp_ι : π ≫ ι = 𝟙 (ModuleCat.of (UT K n) N) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro y
    apply hπ_inj
    have h := congrArg (fun g : intervalObj K n a b ⟶ intervalObj K n a b => g (π y)) hcomp
    simpa using h
  exact ⟨a, b, hab, ⟨{ hom := π, inv := ι, hom_inv_id := hπ_comp_ι, inv_hom_id := hcomp }⟩⟩

/-- Rank of the matrix-unit action `E_{a, b}` on a `UT K n`-module `M`. -/
def matUnitLin (K : Type) [Field K] (n : ℕ) (M : ModuleCat.{0} (UT K n))
    (a b : Fin n) (hab : a ≤ b) : M →ₗ[K] M where
  toFun x := matUnit K n a b hab • x
  map_add' x y := smul_add _ x y
  map_smul' c x := by
    change matUnit K n a b hab • (c • x) = c • (matUnit K n a b hab • x)
    rw [← algebraMap_smul (UT K n) c x, ← algebraMap_smul (UT K n) c,
      smul_smul, smul_smul, Algebra.commutes]

noncomputable def matRank (K : Type) [Field K] (n : ℕ) (M : ModuleCat.{0} (UT K n))
    (a b : Fin n) (hab : a ≤ b) : ℕ :=
  Module.finrank K (LinearMap.range (matUnitLin K n M a b hab))

lemma matRank_iso (K : Type) [Field K] (n : ℕ) {M₁ M₂ : ModuleCat.{0} (UT K n)}
    (e : M₁ ≅ M₂) (a b : Fin n) (hab : a ≤ b) :
    matRank K n M₁ a b hab = matRank K n M₂ a b hab := by
  dsimp [matRank]
  let f : LinearMap.range (matUnitLin K n M₁ a b hab) ≃ₗ[K]
      LinearMap.range (matUnitLin K n M₂ a b hab) :=
    { toFun := fun y => ⟨e.hom y.1, by
        rcases y.2 with ⟨x, hx⟩
        refine ⟨e.hom x, ?_⟩
        rw [← hx]
        change matUnit K n a b hab • e.hom x = e.hom (matUnit K n a b hab • x)
        exact (map_smul e.hom.hom (matUnit K n a b hab) x).symm⟩
      invFun := fun y => ⟨e.inv y.1, by
        rcases y.2 with ⟨x, hx⟩
        refine ⟨e.inv x, ?_⟩
        rw [← hx]
        change matUnit K n a b hab • e.inv x = e.inv (matUnit K n a b hab • x)
        exact (map_smul e.inv.hom (matUnit K n a b hab) x).symm⟩
      left_inv := fun y => Subtype.ext (by
        change (e.hom ≫ e.inv) y.1 = y.1
        rw [e.hom_inv_id]; rfl)
      right_inv := fun y => Subtype.ext (by
        change (e.inv ≫ e.hom) y.1 = y.1
        rw [e.inv_hom_id]; rfl)
      map_add' := fun _ _ => Subtype.ext (map_add e.hom.hom _ _)
      map_smul' := fun c y => Subtype.ext (by
        change e.hom (algebraMap K (UT K n) c • y.1) = algebraMap K (UT K n) c • e.hom y.1
        exact map_smul e.hom.hom (algebraMap K (UT K n) c) y.1) }
  exact f.finrank_eq

lemma matRank_pi (K : Type) [Field K] (n : ℕ) {ι : Type} [Fintype ι]
    (F : ι → ModuleCat.{0} (UT K n)) [∀ i, FiniteDimensional K (F i)]
    (a b : Fin n) (hab : a ≤ b) :
    matRank K n (ModuleCat.of (UT K n) (∀ i, F i)) a b hab =
      ∑ i : ι, matRank K n (F i) a b hab := by
  dsimp [matRank]
  let e : LinearMap.range (matUnitLin K n (ModuleCat.of (UT K n) (∀ i, F i)) a b hab) ≃ₗ[K]
      (∀ i : ι, LinearMap.range (matUnitLin K n (F i) a b hab)) :=
    { toFun := fun y i => ⟨y.1 i, by
        rcases y.2 with ⟨x, hx⟩
        refine ⟨x i, ?_⟩
        exact congrFun hx i⟩
      invFun := fun g => ⟨fun i => (g i).1, by
        choose x hx using fun i => (g i).2
        exact ⟨x, funext hx⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

lemma matRank_intervalObj (K : Type) [Field K] (n : ℕ) (c d a b : Fin n) (hab : a ≤ b) :
    matRank K n (intervalObj K n c d) a b hab = if c ≤ a ∧ b ≤ d then 1 else 0 := by
  dsimp [matRank]
  split_ifs with hcd
  · have ha : c ≤ a ∧ a ≤ d := ⟨hcd.1, le_trans hab hcd.2⟩
    have hb : c ≤ b ∧ b ≤ d := ⟨le_trans hcd.1 hab, hcd.2⟩
    let e : LinearMap.range (matUnitLin K n (intervalObj K n c d) a b hab) ≃ₗ[K] K :=
      { toFun := fun y => y.1.val ⟨a, ha⟩
        invFun := fun t => ⟨(⟨fun r => if r.1 = a then t else 0⟩ : intervalObj K n c d), by
          refine ⟨(⟨fun s => if s.1 = b then t else 0⟩ : intervalObj K n c d), ?_⟩
          apply IntervalMod.ext; intro r
          change (matUnit K n a b hab • (⟨fun s => if s.1 = b then t else 0⟩ : intervalObj K n c d)).val r = _
          rw [intervalObj_matUnit_val]
          split_ifs with hr <;> simp [hr]⟩
        left_inv := fun y => by
          apply Subtype.ext; apply IntervalMod.ext; intro r
          rcases y.2 with ⟨x, hx⟩
          have hval := congrArg (fun z : intervalObj K n c d => z.val r) hx.symm
          have hval_a := congrArg (fun z : intervalObj K n c d => z.val ⟨a, ha⟩) hx.symm
          change y.1.val r = (matUnit K n a b hab • x).val r at hval
          change y.1.val ⟨a, ha⟩ = (matUnit K n a b hab • x).val ⟨a, ha⟩ at hval_a
          rw [intervalObj_matUnit_val] at hval hval_a
          simp only [↓reduceDIte, hb] at hval_a
          change (if r.1 = a then y.1.val ⟨a, ha⟩ else 0) = y.1.val r
          split_ifs with hr
          · simp only [hr, ↓reduceDIte, hb] at hval
            rw [hval_a, hval]
          · simp only [hr, ↓reduceDIte] at hval
            exact hval.symm
        right_inv := fun t => by simp
        map_add' := fun _ _ => rfl
        map_smul' := fun t y => intervalObj_ksmul_val K n c d t y.1 ⟨a, ha⟩ }
    rw [e.finrank_eq, Module.finrank_self]
  · have hsub : Subsingleton (LinearMap.range (matUnitLin K n (intervalObj K n c d) a b hab)) := by
      constructor; intro y₁ y₂
      apply Subtype.ext; apply IntervalMod.ext; intro r
      rcases y₁.2 with ⟨x₁, hx₁⟩
      rcases y₂.2 with ⟨x₂, hx₂⟩
      have h1 := congrArg (fun z : intervalObj K n c d => z.val r) hx₁.symm
      have h2 := congrArg (fun z : intervalObj K n c d => z.val r) hx₂.symm
      change y₁.1.val r = (matUnit K n a b hab • x₁).val r at h1
      change y₂.1.val r = (matUnit K n a b hab • x₂).val r at h2
      rw [intervalObj_matUnit_val] at h1 h2
      have hzero : ∀ x : intervalObj K n c d,
          (if hr : r.1 = a then if hb : c ≤ b ∧ b ≤ d then x.val ⟨b, hb⟩ else 0 else 0) = 0 := by
        intro x
        split_ifs with hr hb
        · exfalso
          exact hcd ⟨hr ▸ r.2.1, hb.2⟩
        · rfl
        · rfl
      rw [h1, h2, hzero x₁, hzero x₂]
    exact Module.finrank_zero_of_subsingleton

/-- 2D triangular inversion: interval multiplicities are uniquely determined by `matRank`. -/
lemma interval_mult_eq_of_sum_eq {n : ℕ} (m₁ m₂ : Fin n → Fin n → ℕ)
    (h1 : ∀ c d, ¬ c ≤ d → m₁ c d = 0) (h2 : ∀ c d, ¬ c ≤ d → m₂ c d = 0)
    (hsum : ∀ a b : Fin n, a ≤ b →
      (∑ c : Fin n, ∑ d : Fin n, if c ≤ a ∧ b ≤ d then m₁ c d else 0) =
      (∑ c : Fin n, ∑ d : Fin n, if c ≤ a ∧ b ≤ d then m₂ c d else 0)) :
    ∀ a b : Fin n, m₁ a b = m₂ a b := by
  have hmain : ∀ k : ℕ, ∀ a b : Fin n, a ≤ b → a.1 + (n - 1 - b.1) = k → m₁ a b = m₂ a b := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a b hab hk
      have heq := hsum a b hab
      have hsplit : ∀ m : Fin n → Fin n → ℕ,
          (∑ c : Fin n, ∑ d : Fin n, if c ≤ a ∧ b ≤ d then m c d else 0) =
          m a b + ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (a, b),
            if p.1 ≤ a ∧ b ≤ p.2 then m p.1 p.2 else 0 := by
        intro m
        rw [← Fintype.sum_prod_type']
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a, b))]
        simp
      rw [hsplit m₁, hsplit m₂] at heq
      have hrest :
          (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (a, b),
            if p.1 ≤ a ∧ b ≤ p.2 then m₁ p.1 p.2 else 0) =
          (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).erase (a, b),
            if p.1 ≤ a ∧ b ≤ p.2 then m₂ p.1 p.2 else 0) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        split_ifs with hle
        · have hne : p ≠ (a, b) := (Finset.mem_erase.mp hp).1
          have hcd : p.1 ≤ p.2 := le_trans hle.1 (le_trans hab hle.2)
          have hlt : p.1.1 + (n - 1 - p.2.1) < k := by
            have hpa : p.1.1 ≤ a.1 := hle.1
            have hbp : b.1 ≤ p.2.1 := hle.2
            have hneq : p.1.1 ≠ a.1 ∨ p.2.1 ≠ b.1 := by
              by_contra hall
              push Not at hall
              exact hne (Prod.ext (Fin.ext hall.1) (Fin.ext hall.2))
            omega
          exact ih _ hlt p.1 p.2 hcd rfl
        · rfl
      rw [hrest] at heq
      exact Nat.add_right_cancel heq
  intro a b
  by_cases hab : a ≤ b
  · exact hmain (a.1 + (n - 1 - b.1)) a b hab rfl
  · rw [h1 a b hab, h2 a b hab]

end MO468966
end


-- === MO468966/TreeDefs.lean ===
section
/-!
# Spanning Trees with Bad Pairs (`Ext0Tree` and `Ext1Tree`)

Basic definitions and graph-theoretic primitives (walk crossing lemmas, tree edge deletion
into two component trees, and order-isomorphic restriction) used by both `ExtCalc` and
`TreeCount`.
-/

namespace MO468966

/-- Ordered pair of vertices `(a, b)` in `Fin (n + 1)` with `a < b`. -/
abbrev OrdEdge (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

/-- An ordered pair of edges `((a, b), (c, d))` in `T` forms a bad pair iff `a < c ≤ b < d`. -/
def isBadPair {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (e₁ e₂ : OrdEdge n) : Prop :=
  T.Adj e₁.1.1 e₁.1.2 ∧ T.Adj e₂.1.1 e₂.1.2 ∧
    e₁.1.1 < e₂.1.1 ∧ e₂.1.1 ≤ e₁.1.2 ∧ e₁.1.2 < e₂.1.2

/-- Number of bad pairs of edges in `T`. -/
noncomputable def badPairCount {n : ℕ} (T : SimpleGraph (Fin (n + 1))) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : OrdEdge n × OrdEdge n => isBadPair T p.1 p.2).card

/-- Spanning trees on `Fin (n + 1)` with zero bad pairs (`Ext¹ = 0`). -/
def Ext0Tree (n : ℕ) : Type :=
  {T : SimpleGraph (Fin (n + 1)) // T.IsTree ∧ badPairCount T = 0}

/-- Spanning trees on `Fin (n + 1)` with exactly one bad pair (`dim Ext¹ = 1`). -/
def Ext1Tree (n : ℕ) : Type :=
  {T : SimpleGraph (Fin (n + 1)) // T.IsTree ∧ badPairCount T = 1}

noncomputable instance instFintypeExt0Tree (n : ℕ) : Fintype (Ext0Tree n) := by
  classical
  unfold Ext0Tree
  infer_instance

noncomputable instance instFintypeExt1Tree (n : ℕ) : Fintype (Ext1Tree n) := by
  classical
  unfold Ext1Tree
  infer_instance

lemma badPairCount_eq_zero_iff {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    badPairCount T = 0 ↔ ∀ e₁ e₂ : OrdEdge n, ¬ isBadPair T e₁ e₂ := by
  classical
  unfold badPairCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, Prod.forall]

lemma badPairCount_eq_one_iff {n : ℕ} (T : SimpleGraph (Fin (n + 1))) :
    badPairCount T = 1 ↔ ∃! p : OrdEdge n × OrdEdge n, isBadPair T p.1 p.2 := by
  classical
  unfold badPairCount
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_, ?_⟩
    · have hmem : p ∈ Finset.univ.filter (fun q : OrdEdge n × OrdEdge n => isBadPair T q.1 q.2) := by
        rw [hp]; exact Finset.mem_singleton_self p
      exact (Finset.mem_filter.mp hmem).2
    · intro q hq
      have hmem : q ∈ ({p} : Finset _) := by
        rw [← hp]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
      exact Finset.mem_singleton.mp hmem
  · rintro ⟨p, hp, huniq⟩
    refine ⟨p, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hq => huniq q hq, fun h => h ▸ hp⟩

/-- If a walk goes from `u < w` to `v > w` without visiting `w`, some edge jumps across `w`. -/
lemma walk_cross_edge {n : ℕ} {T : SimpleGraph (Fin (n + 1))} {u v w : Fin (n + 1)}
    (p : T.Walk u v) (huw : u < w) (hwv : w < v) (hmem : w ∉ p.support) :
    ∃ a b : Fin (n + 1), T.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support ∧ a < w ∧ w < b := by
  induction p with
  | nil =>
    exact absurd (lt_trans huw hwv) (lt_irrefl _)
  | @cons x y z hxy q ih =>
    have hyw : y ≠ w := fun h => hmem (by subst h; simp [SimpleGraph.Walk.start_mem_support])
    have hqmem : w ∉ q.support := fun h => hmem (by simp [h])
    rcases lt_or_gt_of_ne hyw with hylt | hygt
    · rcases ih hylt hwv hqmem with ⟨a, b, hab, ha, hb, haw, hwb⟩
      exact ⟨a, b, hab, by simp [ha], by simp [hb], haw, hwb⟩
    · exact ⟨x, y, hxy, by simp, by simp [SimpleGraph.Walk.start_mem_support], huw, hygt⟩

/-- If a walk goes from `u ≤ t` to `v > t`, some edge steps from `a ≤ t` to `b > t`. -/
lemma walk_first_above {n : ℕ} {T : SimpleGraph (Fin (n + 1))} {u v t : Fin (n + 1)}
    (p : T.Walk u v) (hut : u ≤ t) (htv : t < v) :
    ∃ a b : Fin (n + 1), T.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support ∧ a ≤ t ∧ t < b := by
  induction p with
  | nil =>
    exact absurd (lt_of_le_of_lt hut htv) (lt_irrefl _)
  | @cons x y z hxy q ih =>
    by_cases hty : t < y
    · exact ⟨x, y, hxy, by simp, by simp [SimpleGraph.Walk.start_mem_support], hut, hty⟩
    · rcases ih (le_of_not_gt hty) htv with ⟨a, b, hab, ha, hb, hat, htb⟩
      exact ⟨a, b, hab, by simp [ha], by simp [hb], hat, htb⟩

/-- If a walk goes from `u < t` to `v ≥ t`, some edge steps from `a < t` to `b ≥ t`. -/
lemma walk_first_ge {n : ℕ} {T : SimpleGraph (Fin (n + 1))} {u v t : Fin (n + 1)}
    (p : T.Walk u v) (hut : u < t) (htv : t ≤ v) :
    ∃ a b : Fin (n + 1), T.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support ∧ a < t ∧ t ≤ b := by
  induction p with
  | nil =>
    exact absurd (lt_of_lt_of_le hut htv) (lt_irrefl _)
  | @cons x y z hxy q ih =>
    by_cases hty : t ≤ y
    · exact ⟨x, y, hxy, by simp, by simp [SimpleGraph.Walk.start_mem_support], hut, hty⟩
    · rcases ih (lt_of_not_ge hty) htv with ⟨a, b, hab, ha, hb, hat, htb⟩
      exact ⟨a, b, hab, by simp [ha], by simp [hb], hat, htb⟩

/-- A walk in `T` avoiding the edge `s(u, v)` lifts to a walk in `T.deleteEdges {s(u, v)}`. -/
def walk_to_deleteEdge {V : Type*} {T : SimpleGraph V} {u v : V} :
    ∀ {x y : V} (p : T.Walk x y), s(u, v) ∉ p.edges → (T.deleteEdges {s(u, v)}).Walk x y
  | _, _, SimpleGraph.Walk.nil, _ => SimpleGraph.Walk.nil
  | _, _, @SimpleGraph.Walk.cons _ _ a b _ hab q, havoid =>
    have hne : s(a, b) ≠ s(u, v) := fun h => havoid (by simp [h])
    have hq : s(u, v) ∉ q.edges := fun h => havoid (by simp [h])
    SimpleGraph.Walk.cons (SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using hne⟩)
      (walk_to_deleteEdge q hq)

/-- If a walk in `T` visits `s(u, v)`, then `y` is reachable in `T.deleteEdges {s(u, v)}`
from either `u` or `v`. -/
lemma reachable_deleteEdge_of_walk {V : Type*} {T : SimpleGraph V} {u v x y : V}
    (p : T.Walk x y) (hx : (T.deleteEdges {s(u, v)}).Reachable u x) :
    (T.deleteEdges {s(u, v)}).Reachable u y ∨ (T.deleteEdges {s(u, v)}).Reachable v y := by
  induction p with
  | nil => exact Or.inl hx
  | @cons a b c hab q ih =>
    by_cases he : s(a, b) = s(u, v)
    · have hcase : (a = u ∧ b = v) ∨ (a = v ∧ b = u) := Sym2.eq_iff.mp he
      have hstart : (T.deleteEdges {s(u, v)}).Reachable u b ∨ (T.deleteEdges {s(u, v)}).Reachable v b := by
        rcases hcase with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (SimpleGraph.Reachable.refl _)
        · exact Or.inl (SimpleGraph.Reachable.refl _)
      clear ih hx he hcase hab
      induction q with
      | nil => exact hstart
      | @cons a' b' c' hab' q' ih' =>
        apply ih'
        by_cases he' : s(a', b') = s(u, v)
        · rcases Sym2.eq_iff.mp he' with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (SimpleGraph.Reachable.refl _)
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        · have hadj' : (T.deleteEdges {s(u, v)}).Adj a' b' :=
            SimpleGraph.deleteEdges_adj.mpr ⟨hab', by simpa using he'⟩
          rcases hstart with hu | hv
          · exact Or.inl (hu.trans hadj'.reachable)
          · exact Or.inr (hv.trans hadj'.reachable)
    · have hadj : (T.deleteEdges {s(u, v)}).Adj a b :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hab, by simpa using he⟩
      exact ih (hx.trans hadj.reachable)

/-- Deleting an edge `s(u, v)` from a tree disconnects `u` and `v`. -/
lemma not_reachable_deleteEdge_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    ¬ (T.deleteEdges {s(u, v)}).Reachable u v := by
  classical
  rintro ⟨p⟩
  let q := p.toPath
  let qT : T.Walk u v := q.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hqT_path : qT.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    simp [qT, q.2.support_nodup]
  have h1_path : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    simp [hadj.ne]
  have hqT_eq : qT = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
    (hT.existsUnique_path u v).unique hqT_path h1_path
  have hmem : s(u, v) ∈ qT.edges := by
    rw [hqT_eq]
    simp
  rw [SimpleGraph.Walk.edges_map] at hmem
  rcases List.mem_map.mp hmem with ⟨e, he, hmap⟩
  have he_eq : e = s(u, v) := by simpa using hmap
  subst he_eq
  have hadj' : (T.deleteEdges {s(u, v)}).Adj u v :=
    SimpleGraph.Walk.adj_of_mem_edges q.1 he
  exact (SimpleGraph.deleteEdges_adj.mp hadj').2 (Set.mem_singleton _)

/-- Order-isomorphic pullback of `T` to `Fin (m + 1)` along a nonempty vertex subset `S`. -/
def inducedFinGraph {n m : ℕ} (T : SimpleGraph (Fin (n + 1))) (S : Finset (Fin (n + 1)))
    (hcard : S.card = m + 1) : SimpleGraph (Fin (m + 1)) :=
  T.comap (fun i : Fin (m + 1) => (S.orderIsoOfFin hcard i).1)

lemma inducedFinGraph_adj {n m : ℕ} (T : SimpleGraph (Fin (n + 1))) (S : Finset (Fin (n + 1)))
    (hcard : S.card = m + 1) (i j : Fin (m + 1)) :
    (inducedFinGraph T S hcard).Adj i j ↔
      T.Adj (S.orderIsoOfFin hcard i).1 (S.orderIsoOfFin hcard j).1 := Iff.rfl

/-- Pullback of a tree `T` to a component `S` of `T.deleteEdges E` is a tree on `Fin (m + 1)`. -/
lemma inducedFinGraph_isTree_of_component {n m : ℕ} {T : SimpleGraph (Fin (n + 1))}
    (hT : T.IsTree) {S : Finset (Fin (n + 1))} (hcard : S.card = m + 1)
    (hconn : ∀ x ∈ S, ∀ y ∈ S, ∃ p : T.Walk x y, ∀ z ∈ p.support, z ∈ S) :
    (inducedFinGraph T S hcard).IsTree := by
  let e : Fin (m + 1) ≃o S := S.orderIsoOfFin hcard
  have hinj : Function.Injective (fun i : Fin (m + 1) => (e i).1) :=
    Subtype.val_injective.comp e.injective
  refine ⟨⟨fun i j => ?_⟩, ?_⟩
  · rcases hconn (e i).1 (e i).2 (e j).1 (e j).2 with ⟨p, hp⟩
    -- Lift walk `p` staying inside `S` to a walk in `inducedFinGraph T S hcard`
    have hlift : ∀ {x y : Fin (n + 1)} (w : T.Walk x y), (∀ z ∈ w.support, z ∈ S) →
        ∀ (hx : x ∈ S) (hy : y ∈ S),
          (inducedFinGraph T S hcard).Reachable (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩) := by
      intro x y w hw hx hy
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab q ih =>
        have hb : b ∈ S := hw b (by simp [SimpleGraph.Walk.start_mem_support])
        have hadj : (inducedFinGraph T S hcard).Adj (e.symm ⟨a, hx⟩) (e.symm ⟨b, hb⟩) := by
          rw [inducedFinGraph_adj]
          have ha_eq : (S.orderIsoOfFin hcard (e.symm ⟨a, hx⟩)).1 = a := by
            change (e (e.symm ⟨a, hx⟩)).1 = a
            simp
          have hb_eq : (S.orderIsoOfFin hcard (e.symm ⟨b, hb⟩)).1 = b := by
            change (e (e.symm ⟨b, hb⟩)).1 = b
            simp
          rw [ha_eq, hb_eq]
          exact hab
        exact hadj.reachable.trans (ih (fun z hz => hw z (by simp [hz])) hb hy)
    have hr := hlift p hp (e i).2 (e j).2
    simpa using hr
  · intro i c hc
    let f : inducedFinGraph T S hcard ↪g T :=
      { toFun := fun k => (e k).1
        inj' := hinj
        map_rel_iff' := Iff.rfl }
    exact hT.isAcyclic (c.map f.toHom) (hc.map f.injective)

/-- Any bad pair in `inducedFinGraph T S hcard` corresponds to a bad pair in `T` with both edges
having endpoints in `S`. -/
lemma isBadPair_inducedFinGraph_iff {n m : ℕ} (T : SimpleGraph (Fin (n + 1)))
    (S : Finset (Fin (n + 1))) (hcard : S.card = m + 1) (e₁ e₂ : OrdEdge m) :
    isBadPair (inducedFinGraph T S hcard) e₁ e₂ ↔
      isBadPair T
        ⟨((S.orderIsoOfFin hcard e₁.1.1).1, (S.orderIsoOfFin hcard e₁.1.2).1),
          (S.orderIsoOfFin hcard).strictMono e₁.2⟩
        ⟨((S.orderIsoOfFin hcard e₂.1.1).1, (S.orderIsoOfFin hcard e₂.1.2).1),
          (S.orderIsoOfFin hcard).strictMono e₂.2⟩ := by
  simp only [isBadPair, inducedFinGraph_adj]
  have hlt : ∀ a b : Fin (m + 1),
      (S.orderIsoOfFin hcard a).1 < (S.orderIsoOfFin hcard b).1 ↔ a < b := fun a b =>
    (S.orderIsoOfFin hcard).lt_iff_lt
  have hle : ∀ a b : Fin (m + 1),
      (S.orderIsoOfFin hcard a).1 ≤ (S.orderIsoOfFin hcard b).1 ↔ a ≤ b := fun a b =>
    (S.orderIsoOfFin hcard).le_iff_le
  simp only [hlt, hle]

end MO468966
end


-- === MO468966/ExtCalc.lean ===
section
/-!
# `Ext¹` Calculation and Bijection Between `K₀`-Basis Classes and `Ext1Tree n`

Computes `Module.finrank K (Abelian.Ext.{0} (intervalObj K n a b) (intervalObj K n c d) 1)`
via the 2-term projective resolution `intervalShortComplex`, proves finite-product bilinearity
of `Ext¹`, establishes the spanning-tree equivalence for `LinearIndependent ℚ (dimVec ...)`,
and builds the bijection `K0BasisClass K n ≃ Ext1Tree n`.
-/

namespace MO468966

open CategoryTheory ModuleCat OMA.S_mo_468966

section ExtHelpers

variable {K : Type} [Field K] {n : ℕ}

lemma ext_sum_comp {ι : Type*} (s : Finset ι) {X Y Z : ModuleCat.{0} (UT K n)}
    {a b c : ℕ} (f : ι → Abelian.Ext.{0} X Y a) (β : Abelian.Ext.{0} Y Z b) (h : a + b = c) :
    (∑ i ∈ s, f i).comp β h = ∑ i ∈ s, (f i).comp β h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Abelian.Ext.zero_comp]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Abelian.Ext.add_comp, ih]

lemma ext_comp_sum {ι : Type*} (s : Finset ι) {X Y Z : ModuleCat.{0} (UT K n)}
    {a b c : ℕ} (α : Abelian.Ext.{0} X Y a) (g : ι → Abelian.Ext.{0} Y Z b) (h : a + b = c) :
    α.comp (∑ i ∈ s, g i) h = ∑ i ∈ s, α.comp (g i) h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Abelian.Ext.comp_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Abelian.Ext.comp_add, ih]

lemma ext_mk₀_sum {ι : Type*} (s : Finset ι) {X Y : ModuleCat.{0} (UT K n)}
    (f : ι → (X ⟶ Y)) :
    Abelian.Ext.mk₀ (∑ i ∈ s, f i) = ∑ i ∈ s, Abelian.Ext.mk₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Abelian.Ext.mk₀_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Abelian.Ext.mk₀_add, ih]

lemma ext_mk0_sandwich {A B C D E F : ModuleCat.{0} (UT K n)}
    (f₁ : A ⟶ B) (f₂ : B ⟶ C) (α : Abelian.Ext.{0} C D 1) (g₁ : D ⟶ E) (g₂ : E ⟶ F) :
    ((Abelian.Ext.mk₀ f₁).comp (((Abelian.Ext.mk₀ f₂).comp α (zero_add 1)).comp
      (Abelian.Ext.mk₀ g₁) (add_zero 1)) (zero_add 1)).comp (Abelian.Ext.mk₀ g₂) (add_zero 1) =
    ((Abelian.Ext.mk₀ (f₁ ≫ f₂)).comp α (zero_add 1)).comp (Abelian.Ext.mk₀ (g₁ ≫ g₂)) (add_zero 1) := by
  rw [Abelian.Ext.comp_assoc_of_third_deg_zero (Abelian.Ext.mk₀ f₂) α (Abelian.Ext.mk₀ g₁) (zero_add 1),
    Abelian.Ext.mk₀_comp_mk₀_assoc,
    ← Abelian.Ext.comp_assoc_of_third_deg_zero (Abelian.Ext.mk₀ (f₁ ≫ f₂)) α (Abelian.Ext.mk₀ g₁) (zero_add 1),
    Abelian.Ext.comp_assoc_of_third_deg_zero ((Abelian.Ext.mk₀ (f₁ ≫ f₂)).comp α (zero_add 1))
      (Abelian.Ext.mk₀ g₁) (Abelian.Ext.mk₀ g₂) (add_zero 1),
    Abelian.Ext.mk₀_comp_mk₀]

/-- Isomorphic modules have `K`-linearly equivalent `Ext¹(M, M)`. -/
noncomputable def ext1SelfIso {M₁ M₂ : ModuleCat.{0} (UT K n)} (e : M₁ ≅ M₂) :
    Abelian.Ext.{0} M₁ M₁ 1 ≃ₗ[K] Abelian.Ext.{0} M₂ M₂ 1 where
  toFun α := ((Abelian.Ext.mk₀ e.inv).comp α (zero_add 1)).comp (Abelian.Ext.mk₀ e.hom) (add_zero 1)
  invFun β := ((Abelian.Ext.mk₀ e.hom).comp β (zero_add 1)).comp (Abelian.Ext.mk₀ e.inv) (add_zero 1)
  map_add' α₁ α₂ := by
    rw [Abelian.Ext.comp_add, Abelian.Ext.add_comp]
  map_smul' c α := by
    change ((Abelian.Ext.mk₀ e.inv).comp (c • α) (zero_add 1)).comp (Abelian.Ext.mk₀ e.hom) (add_zero 1) =
      c • (((Abelian.Ext.mk₀ e.inv).comp α (zero_add 1)).comp (Abelian.Ext.mk₀ e.hom) (add_zero 1))
    rw [Abelian.Ext.comp_smul, Abelian.Ext.smul_comp]
  left_inv α := by
    dsimp only
    rw [ext_mk0_sandwich, e.hom_inv_id, Abelian.Ext.mk₀_id_comp, Abelian.Ext.comp_mk₀_id]
  right_inv β := by
    dsimp only
    rw [ext_mk0_sandwich, e.inv_hom_id, Abelian.Ext.mk₀_id_comp, Abelian.Ext.comp_mk₀_id]

/-- Projection and inclusion maps for a finite product in `ModuleCat.{0} (UT K n)`. -/
def piProj {ι : Type} (F : ι → ModuleCat.{0} (UT K n)) (i : ι) :
    ModuleCat.of (UT K n) (∀ k, F k) ⟶ F i :=
  ModuleCat.ofHom
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def piIncl {ι : Type} [DecidableEq ι] (F : ι → ModuleCat.{0} (UT K n)) (i : ι) :
    F i ⟶ ModuleCat.of (UT K n) (∀ k, F k) :=
  ModuleCat.ofHom
    { toFun := fun x k => if h : k = i then h ▸ x else 0
      map_add' := fun x y => by
        funext k
        simp only [Pi.add_apply]
        split_ifs with h
        · subst h; rfl
        · simp
      map_smul' := fun A x => by
        funext k
        simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs with h
        · subst h; rfl
        · simp }

lemma piIncl_comp_piProj {ι : Type} [DecidableEq ι] (F : ι → ModuleCat.{0} (UT K n)) (i j : ι) :
    piIncl F i ≫ piProj F j =
      if h : j = i then eqToHom (by rw [h]) else 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro x
  split_ifs with h
  · subst h; simp [piIncl, piProj]
  · simp [piIncl, piProj, h]

lemma sum_piProj_comp_piIncl {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → ModuleCat.{0} (UT K n)) :
    (∑ i : ι, piProj F i ≫ piIncl F i) = 𝟙 (ModuleCat.of (UT K n) (∀ k, F k)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext; intro x
  have hsum : ∀ s : Finset ι,
      (∑ i ∈ s, piProj F i ≫ piIncl F i).hom x = ∑ i ∈ s, (piProj F i ≫ piIncl F i).hom x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (fun y => (piProj F a ≫ piIncl F a).hom x + y) ih
  rw [hsum]
  change (∑ i : ι, piIncl F i (x i)) = x
  funext k
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single k]
  · simp [piIncl]
  · intro i _ hik
    simp [piIncl, Ne.symm hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Finite-product bilinearity of `Ext¹` as a `K`-linear equivalence. -/
noncomputable def ext1PiLinearEquiv {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → ModuleCat.{0} (UT K n)) :
    Abelian.Ext.{0} (ModuleCat.of (UT K n) (∀ k, F k)) (ModuleCat.of (UT K n) (∀ k, F k)) 1 ≃ₗ[K]
      (∀ i j : ι, Abelian.Ext.{0} (F i) (F j) 1) where
  toFun α i j :=
    ((Abelian.Ext.mk₀ (piIncl F i)).comp α (zero_add 1)).comp (Abelian.Ext.mk₀ (piProj F j)) (add_zero 1)
  invFun g :=
    ∑ i : ι, ∑ j : ι,
      ((Abelian.Ext.mk₀ (piProj F i)).comp (g i j) (zero_add 1)).comp
        (Abelian.Ext.mk₀ (piIncl F j)) (add_zero 1)
  map_add' α₁ α₂ := by
    funext i j
    simp [Abelian.Ext.comp_add, Abelian.Ext.add_comp]
  map_smul' c α := by
    funext i j
    change ((Abelian.Ext.mk₀ (piIncl F i)).comp (c • α) (zero_add 1)).comp
        (Abelian.Ext.mk₀ (piProj F j)) (add_zero 1) =
      c • (((Abelian.Ext.mk₀ (piIncl F i)).comp α (zero_add 1)).comp
        (Abelian.Ext.mk₀ (piProj F j)) (add_zero 1))
    rw [Abelian.Ext.comp_smul, Abelian.Ext.smul_comp]
  left_inv α := by
    dsimp only
    simp_rw [ext_mk0_sandwich]
    have hsum1 : ∀ i : ι,
        (∑ j : ι, ((Abelian.Ext.mk₀ (piProj F i ≫ piIncl F i)).comp α (zero_add 1)).comp
          (Abelian.Ext.mk₀ (piProj F j ≫ piIncl F j)) (add_zero 1)) =
        (Abelian.Ext.mk₀ (piProj F i ≫ piIncl F i)).comp α (zero_add 1) := by
      intro i
      rw [← ext_comp_sum, ← ext_mk₀_sum, sum_piProj_comp_piIncl, Abelian.Ext.comp_mk₀_id]
    simp_rw [hsum1]
    rw [← ext_sum_comp, ← ext_mk₀_sum, sum_piProj_comp_piIncl, Abelian.Ext.mk₀_id_comp]
  right_inv g := by
    funext i j
    dsimp only
    rw [ext_comp_sum, ext_sum_comp]
    rw [Finset.sum_eq_single i]
    · rw [ext_comp_sum, ext_sum_comp]
      rw [Finset.sum_eq_single j]
      · rw [ext_mk0_sandwich, piIncl_comp_piProj, dif_pos rfl, eqToHom_refl,
          Abelian.Ext.mk₀_id_comp, piIncl_comp_piProj, dif_pos rfl, eqToHom_refl,
          Abelian.Ext.comp_mk₀_id]
      · intro j' _ hj'
        rw [ext_mk0_sandwich, piIncl_comp_piProj F j' j, dif_neg (Ne.symm hj'),
          Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro i' _ hi'
      rw [ext_comp_sum, ext_sum_comp]
      refine Finset.sum_eq_zero fun j' _ => ?_
      rw [ext_mk0_sandwich, piIncl_comp_piProj F i i', dif_neg hi',
        Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp, Abelian.Ext.zero_comp]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `Hom_{UT K n}(I(0, r), Y)` is `K`-linearly equivalent to the vertex space `e_r • Y`. -/
def homIntervalZeroEquiv (K : Type) [Field K] (n : ℕ) (hn : 0 < n) (r : Fin n)
    (Y : ModuleCat.{0} (UT K n)) :
    (intervalObj K n ⟨0, hn⟩ r ⟶ Y) ≃ₗ[K] vertexSub K n Y ⊤ r where
  toFun f := ⟨f (intervalGen K n ⟨0, hn⟩ r), ⟨trivial, by
    have hgen : unit K n r • intervalGen K n ⟨0, hn⟩ r = intervalGen K n ⟨0, hn⟩ r := by
      have hr_mem : (⟨0, hn⟩ : Fin n) ≤ r ∧ r ≤ r := ⟨Fin.le_def.mpr (Nat.zero_le r.1), le_rfl⟩
      apply IntervalMod.ext; intro s
      rw [← matUnit_diag, intervalObj_matUnit_val]
      by_cases hs : s.1 = r
      · simp [hs, intervalGen, hr_mem]
      · simp [hs, intervalGen]
    have h := map_smul f.hom (unit K n r) (intervalGen K n ⟨0, hn⟩ r)
    change f (unit K n r • intervalGen K n ⟨0, hn⟩ r) = unit K n r • f (intervalGen K n ⟨0, hn⟩ r) at h
    rw [← h, hgen]⟩⟩
  invFun y := ModuleCat.ofHom
    { toFun := fun x =>
        ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r}, x.val s • (matUnit K n s.1 r s.2.2 • y.1)
      map_add' := fun x₁ x₂ => by
        simp_rw [intervalMod_add_val, add_smul, Finset.sum_add_distrib]
      map_smul' := fun A x => by
        have hmat : ∀ (i j : Fin n) (hij : i ≤ j),
            matUnit K n i j hij •
              (∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r}, x.val s • (matUnit K n s.1 r s.2.2 • y.1)) =
            ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
              (matUnit K n i j hij • x).val s • (matUnit K n s.1 r s.2.2 • y.1) := by
          intro i j hij
          rw [Finset.smul_sum]
          have hL : ∀ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
              matUnit K n i j hij • (x.val s • (matUnit K n s.1 r s.2.2 • y.1)) =
              if h : j = s.1 then x.val s • (matUnit K n i r (le_trans hij (h ▸ s.2.2)) • y.1) else 0 := by
            intro s
            rw [← algebraMap_smul (UT K n) (x.val s), smul_smul, smul_smul,
              ← Algebra.commutes, mul_assoc, matUnit_mul]
            split_ifs with h
            · subst h; rw [← smul_smul, algebraMap_smul]
            · simp
          simp_rw [hL]
          by_cases hj : ⟨0, hn⟩ ≤ j ∧ j ≤ r
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp only [↓reduceDIte]
              have hi_mem : ⟨0, hn⟩ ≤ i ∧ i ≤ r := ⟨Nat.zero_le i.1, le_trans hij hj.2⟩
              symm
              rw [Finset.sum_eq_single ⟨i, hi_mem⟩]
              · rw [intervalObj_matUnit_val]; simp [hj]
              · intro s _ hsi
                rw [intervalObj_matUnit_val]
                have hne : s.1 ≠ i := fun h => hsi (Subtype.ext h)
                simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro s _ hsj
              have hne : j ≠ s.1 := fun h => hsj (Subtype.ext h.symm)
              simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · have hzeroL : ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
                (if h : j = s.1 then x.val s • (matUnit K n i r (le_trans hij (h ▸ s.2.2)) • y.1) else 0) = 0 := by
              refine Finset.sum_eq_zero fun s _ => ?_
              have hne : j ≠ s.1 := fun h => hj (h ▸ s.2)
              simp [hne]
            rw [hzeroL]
            symm
            refine Finset.sum_eq_zero fun s _ => ?_
            rw [intervalObj_matUnit_val]
            simp [hj]
        change ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
            (A • x).val s • (matUnit K n s.1 r s.2.2 • y.1) =
          A • ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r}, x.val s • (matUnit K n s.1 r s.2.2 • y.1)
        conv_lhs => rw [ut_eq_sum_matUnit K n A]
        conv_rhs => rw [ut_eq_sum_matUnit K n A]
        simp_rw [Finset.sum_smul, intervalMod_sum_val, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [mul_smul, mul_smul, algebraMap_smul, hmat i j hij, Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [intervalObj_ksmul_val, algebraMap_smul, mul_smul]
        · simp [zero_smul, intervalMod_zero_val] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro x
    have hx : x = ∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
        algebraMap K (UT K n) (x.val s) • (matUnit K n s.1 r s.2.2 • intervalGen K n ⟨0, hn⟩ r) := by
      apply IntervalMod.ext; intro t
      rw [intervalMod_sum_val]
      rw [Finset.sum_eq_single t]
      · rw [algebraMap_smul, intervalObj_ksmul_val, intervalObj_matUnit_val]
        have hr0 : (⟨0, hn⟩ : Fin n) ≤ r := Fin.le_def.mpr (Nat.zero_le r.1)
        simp [intervalGen, hr0]
      · intro s _ hst
        rw [algebraMap_smul, intervalObj_ksmul_val, intervalObj_matUnit_val]
        have hne : t.1 ≠ s.1 := fun h => hst (Subtype.ext h.symm)
        simp [hne]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    conv_rhs => rw [hx]
    change (∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
        x.val s • (matUnit K n s.1 r s.2.2 • f (intervalGen K n ⟨0, hn⟩ r))) =
      f.hom (∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
        algebraMap K (UT K n) (x.val s) • (matUnit K n s.1 r s.2.2 • intervalGen K n ⟨0, hn⟩ r))
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, map_smul, algebraMap_smul]
  right_inv y := by
    apply Subtype.ext
    change (∑ s : {s : Fin n // ⟨0, hn⟩ ≤ s ∧ s ≤ r},
      (intervalGen K n ⟨0, hn⟩ r).val s • (matUnit K n s.1 r s.2.2 • y.1)) = y.1
    rw [Finset.sum_eq_single ⟨r, ⟨Nat.zero_le r.1, le_rfl⟩⟩]
    · simp only [intervalGen, ↓reduceIte, one_smul, matUnit_diag]
      exact y.2.2
    · intro s _ hsr
      have hne : s.1 ≠ r := fun h => hsr (Subtype.ext h)
      simp [intervalGen, hne]
    · intro hr; exact absurd (Finset.mem_univ _) hr

/-- Exact `K`-dimension and finite-dimensionality of `Ext¹(I(a, b), I(c, d))`. -/
lemma ext1_intervalObj_spec (K : Type) [Field K] (n : ℕ) (a b c d : Fin n)
    (hab : a ≤ b) (_hcd : c ≤ d) :
    FiniteDimensional K (Abelian.Ext.{0} (intervalObj K n a b) (intervalObj K n c d) 1) ∧
      Module.finrank K (Abelian.Ext.{0} (intervalObj K n a b) (intervalObj K n c d) 1) =
        if c.1 < a.1 ∧ a.1 ≤ d.1 + 1 ∧ d.1 < b.1 then 1 else 0 := by
  by_cases ha0 : a.1 = 0
  · have hn : 0 < n := by omega
    have ha_eq : a = ⟨0, hn⟩ := Fin.ext ha0
    subst ha_eq
    have : Projective (intervalObj K n ⟨0, hn⟩ b) := intervalObj_zero_projective K n hn b
    have : Subsingleton (Abelian.Ext.{0} (intervalObj K n ⟨0, hn⟩ b) (intervalObj K n c d) 1) :=
      Abelian.Ext.subsingleton_of_projective (intervalObj K n ⟨0, hn⟩ b) (intervalObj K n c d) 0
    have : Finite (Abelian.Ext.{0} (intervalObj K n ⟨0, hn⟩ b) (intervalObj K n c d) 1) :=
      Finite.of_subsingleton
    have hcond : ¬ (c.1 < (⟨0, hn⟩ : Fin n).1 ∧ (⟨0, hn⟩ : Fin n).1 ≤ d.1 + 1 ∧ d.1 < b.1) := by
      intro h; exact Nat.not_lt_zero c.1 h.1
    rw [if_neg hcond]
    exact ⟨Module.Finite.of_finite, Module.finrank_zero_of_subsingleton⟩
  · have ha : 0 < a.1 := Nat.pos_of_ne_zero ha0
    have hn : 0 < n := by omega
    let S := intervalShortComplex K n a b ha hab
    have hS : S.ShortExact := intervalShortComplex_shortExact K n a b ha hab
    let Y := intervalObj K n c d
    have : Projective S.X₂ := intervalObj_zero_projective K n hn b
    have hsub_X2 : Subsingleton (Abelian.Ext.{0} S.X₂ Y 1) :=
      Abelian.Ext.subsingleton_of_projective S.X₂ Y 0
    -- Connecting K-linear map δ : (S.X₁ ⟶ Y) →ₗ[K] Ext¹(S.X₃, Y)
    let δ : (S.X₁ ⟶ Y) →ₗ[K] Abelian.Ext.{0} S.X₃ Y 1 :=
      { toFun := fun h => hS.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1)
        map_add' := fun h₁ h₂ => by rw [Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]
        map_smul' := fun t h => by
          change hS.extClass.comp (Abelian.Ext.mk₀ (t • h)) (add_zero 1) =
            t • (hS.extClass.comp (Abelian.Ext.mk₀ h) (add_zero 1))
          rw [Abelian.Ext.mk₀_smul, Abelian.Ext.comp_smul] }
    have hδ_surj : Function.Surjective δ := by
      intro x₃
      have hg0 : (Abelian.Ext.mk₀ S.g).comp x₃ (zero_add 1) = 0 := Subsingleton.elim _ _
      rcases Abelian.Ext.contravariant_sequence_exact₃ hS Y x₃ hg0 (add_zero 1) with ⟨x₁, hx₁⟩
      refine ⟨Abelian.Ext.homEquiv₀ x₁, ?_⟩
      change hS.extClass.comp (Abelian.Ext.mk₀ (Abelian.Ext.homEquiv₀ x₁)) (add_zero 1) = x₃
      rw [Abelian.Ext.mk₀_homEquiv₀_apply]
      exact hx₁
    have hδ_ker : ∀ h : S.X₁ ⟶ Y, δ h = 0 ↔ ∃ g : S.X₂ ⟶ Y, S.f ≫ g = h := by
      intro h
      constructor
      · intro h0
        rcases Abelian.Ext.contravariant_sequence_exact₁ hS Y (Abelian.Ext.mk₀ h) (add_zero 1) h0 with
          ⟨x₂, hx₂⟩
        refine ⟨Abelian.Ext.homEquiv₀ x₂, ?_⟩
        apply Abelian.Ext.homEquiv₀.symm.injective
        change Abelian.Ext.mk₀ (S.f ≫ Abelian.Ext.homEquiv₀ x₂) = Abelian.Ext.mk₀ h
        rw [← Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_homEquiv₀_apply]
        exact hx₂
      · rintro ⟨g, rfl⟩
        change hS.extClass.comp (Abelian.Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
        rw [← Abelian.Ext.mk₀_comp_mk₀]
        exact hS.extClass_comp_assoc (Abelian.Ext.mk₀ g)
    let am1 : Fin n := ⟨a.1 - 1, by omega⟩
    let e₁ : (S.X₁ ⟶ Y) ≃ₗ[K] vertexSub K n Y ⊤ am1 := homIntervalZeroEquiv K n hn am1 Y
    let e₂ : (S.X₂ ⟶ Y) ≃ₗ[K] vertexSub K n Y ⊤ b := homIntervalZeroEquiv K n hn b Y
    have hpre_eq : ∀ g : S.X₂ ⟶ Y,
        (e₁ (S.f ≫ g)).1 = matUnit K n am1 b (by change a.1 - 1 ≤ b.1; exact Nat.le_trans (Nat.sub_le _ _) hab) • (e₂ g).1 := by
      intro g
      have hgen_eq : S.f (intervalGen K n ⟨0, hn⟩ am1) =
          matUnit K n am1 b (by change a.1 - 1 ≤ b.1; exact Nat.le_trans (Nat.sub_le _ _) hab) •
            intervalGen K n ⟨0, hn⟩ b := by
        have hb0 : (⟨0, hn⟩ : Fin n) ≤ b ∧ b ≤ b := ⟨Fin.le_def.mpr (Nat.zero_le b.1), le_rfl⟩
        apply IntervalMod.ext; intro r
        rw [intervalObj_matUnit_val]
        change (if r.1.1 < a.1 then (if r.1 = am1 then (1 : K) else 0) else 0) =
          if _ : r.1 = am1 then if _ : ⟨0, hn⟩ ≤ b ∧ b ≤ b then (if b = b then 1 else 0) else 0 else 0
        simp only [hb0, ↓reduceIte]
        by_cases h2 : r.1 = am1
        · have ham1_lt : am1 < a := by change a.1 - 1 < a.1; omega
          simp [h2, ham1_lt]
        · simp [h2]
      change g (S.f (intervalGen K n ⟨0, hn⟩ am1)) = _
      rw [hgen_eq]
      exact map_smul g.hom _ _
    by_cases hmid : c ≤ am1 ∧ am1 ≤ d
    · have hcond_mid : c.1 < a.1 ∧ a.1 ≤ d.1 + 1 := by
        have h1 : c.1 ≤ a.1 - 1 := Fin.le_def.mp hmid.1
        have h2 : a.1 - 1 ≤ d.1 := Fin.le_def.mp hmid.2
        omega
      by_cases hdb : d.1 < b.1
      · -- Case C: c < a ≤ d + 1 ∧ d < b → Ext¹ ≃ₗ[K] K (finrank = 1)
        have hcond : c.1 < a.1 ∧ a.1 ≤ d.1 + 1 ∧ d.1 < b.1 := ⟨hcond_mid.1, hcond_mid.2, hdb⟩
        rw [if_pos hcond]
        have hb_out : ¬ (c ≤ b ∧ b ≤ d) := by
          intro h; have : b.1 ≤ d.1 := Fin.le_def.mp h.2; omega
        have hX2_zero : ∀ g : S.X₂ ⟶ Y, S.f ≫ g = 0 := by
          intro g
          apply e₁.injective
          apply Subtype.ext
          rw [map_zero, hpre_eq g]
          have h0 : (e₂ g).1 = 0 := by
            apply IntervalMod.ext; intro r
            have hy := congrArg (fun z : IntervalMod K n c d => z.val r) (e₂ g).2.2
            rw [← matUnit_diag, intervalObj_matUnit_val] at hy
            have hne : r.1 ≠ b := fun h => hb_out (h ▸ r.2)
            simp only [hne, ↓reduceDIte] at hy
            exact hy.symm
          rw [h0, smul_zero]; rfl
        have hδ_inj : Function.Injective δ := by
          rw [injective_iff_map_eq_zero]
          intro h hh
          rcases (hδ_ker h).mp hh with ⟨g, rfl⟩
          exact hX2_zero g
        let eExt : (S.X₁ ⟶ Y) ≃ₗ[K] Abelian.Ext.{0} S.X₃ Y 1 :=
          LinearEquiv.ofBijective δ ⟨hδ_inj, hδ_surj⟩
        let eV : vertexSub K n Y ⊤ am1 ≃ₗ[K] K :=
          { toFun := fun y => y.1.val ⟨am1, hmid⟩
            invFun := fun t => ⟨(⟨fun r => if r.1 = am1 then t else 0⟩ : intervalObj K n c d), ⟨trivial, by
              apply IntervalMod.ext; intro r
              rw [← matUnit_diag, intervalObj_matUnit_val]
              split_ifs with hr <;> simp [hr]⟩⟩
            left_inv := fun y => by
              apply Subtype.ext; apply IntervalMod.ext; intro r
              have hy := congrArg (fun z : IntervalMod K n c d => z.val r) y.2.2
              rw [← matUnit_diag, intervalObj_matUnit_val] at hy
              change (if r.1 = am1 then y.1.val ⟨am1, hmid⟩ else 0) = y.1.val r
              split_ifs with hr
              · have hr' : r = ⟨am1, hmid⟩ := Subtype.ext hr; subst hr'; rfl
              · simp only [hr, ↓reduceDIte] at hy; exact hy
            right_inv := fun t => by simp
            map_add' := fun _ _ => rfl
            map_smul' := fun t y => intervalObj_ksmul_val K n c d t y.1 ⟨am1, hmid⟩ }
        let eAll : Abelian.Ext.{0} S.X₃ Y 1 ≃ₗ[K] K := eExt.symm.trans (e₁.trans eV)
        change FiniteDimensional K (Abelian.Ext.{0} S.X₃ Y 1) ∧
          Module.finrank K (Abelian.Ext.{0} S.X₃ Y 1) = 1
        exact ⟨eAll.symm.finiteDimensional, by rw [eAll.finrank_eq, Module.finrank_self]⟩
      · -- Case B: c < a ≤ d + 1 ∧ b ≤ d → precomp is surjective, Ext¹ = 0
        have hcond : ¬ (c.1 < a.1 ∧ a.1 ≤ d.1 + 1 ∧ d.1 < b.1) := fun h => hdb h.2.2
        rw [if_neg hcond]
        have hb_in : c ≤ b ∧ b ≤ d := ⟨le_trans hmid.1 (by
          change a.1 - 1 ≤ b.1; exact Nat.le_trans (Nat.sub_le _ _) hab),
          Fin.le_def.mpr (le_of_not_gt hdb)⟩
        have hδ_zero : ∀ h : S.X₁ ⟶ Y, δ h = 0 := by
          intro h
          rw [hδ_ker]
          let t : K := (e₁ h).1.val ⟨am1, hmid⟩
          let y₂ : vertexSub K n Y ⊤ b :=
            ⟨(⟨fun r => if r.1 = b then t else 0⟩ : intervalObj K n c d), ⟨trivial, by
              apply IntervalMod.ext; intro r
              rw [← matUnit_diag, intervalObj_matUnit_val]
              split_ifs with hr <;> simp [hr]⟩⟩
          refine ⟨e₂.symm y₂, ?_⟩
          apply e₁.injective
          apply Subtype.ext
          rw [hpre_eq (e₂.symm y₂), e₂.apply_symm_apply]
          apply IntervalMod.ext; intro r
          rw [intervalObj_matUnit_val]
          have hy := congrArg (fun z : IntervalMod K n c d => z.val r) (e₁ h).2.2
          rw [← matUnit_diag, intervalObj_matUnit_val] at hy
          split_ifs with hr
          · have hr' : r = ⟨am1, hmid⟩ := Subtype.ext hr
            subst hr'
            simp [y₂, t]
          · simp only [hr, ↓reduceDIte] at hy
            exact hy
        have : Subsingleton (Abelian.Ext.{0} S.X₃ Y 1) := by
          constructor; intro x y
          rcases hδ_surj x with ⟨hx, rfl⟩
          rcases hδ_surj y with ⟨hy, rfl⟩
          rw [hδ_zero hx, hδ_zero hy]
        have : Finite (Abelian.Ext.{0} S.X₃ Y 1) := Finite.of_subsingleton
        change FiniteDimensional K (Abelian.Ext.{0} S.X₃ Y 1) ∧
          Module.finrank K (Abelian.Ext.{0} S.X₃ Y 1) = 0
        exact ⟨Module.Finite.of_finite, Module.finrank_zero_of_subsingleton⟩
    · -- Case A: am1 ∉ [c, d] → S.X₁ ⟶ Y is subsingleton → Ext¹ = 0
      have hcond : ¬ (c.1 < a.1 ∧ a.1 ≤ d.1 + 1 ∧ d.1 < b.1) := by
        intro h
        apply hmid
        change c.1 ≤ a.1 - 1 ∧ a.1 - 1 ≤ d.1
        omega
      rw [if_neg hcond]
      have hV_sub : Subsingleton (vertexSub K n Y ⊤ am1) := by
        constructor; intro x y
        apply Subtype.ext; apply IntervalMod.ext; intro r
        have hx := congrArg (fun z : IntervalMod K n c d => z.val r) x.2.2
        have hy := congrArg (fun z : IntervalMod K n c d => z.val r) y.2.2
        rw [← matUnit_diag, intervalObj_matUnit_val] at hx hy
        have hne : r.1 ≠ am1 := fun h => hmid (h ▸ r.2)
        simp only [hne, ↓reduceDIte] at hx hy
        rw [← hx, ← hy]
      have : Subsingleton (Abelian.Ext.{0} S.X₃ Y 1) := by
        constructor; intro x y
        rcases hδ_surj x with ⟨hx, rfl⟩
        rcases hδ_surj y with ⟨hy, rfl⟩
        congr 1
        exact e₁.injective (hV_sub.elim _ _)
      have : Finite (Abelian.Ext.{0} S.X₃ Y 1) := Finite.of_subsingleton
      change FiniteDimensional K (Abelian.Ext.{0} S.X₃ Y 1) ∧
        Module.finrank K (Abelian.Ext.{0} S.X₃ Y 1) = 0
      exact ⟨Module.Finite.of_finite, Module.finrank_zero_of_subsingleton⟩

end ExtHelpers

section SpanningTreeBijection

/-- Convert an ordered edge `e = (u, v)` (`u < v`) on `Fin (n + 1)` to its interval endpoints
`a = u`, `b = v - 1` in `Fin n`. -/
def edgeLeft {n : ℕ} (e : OrdEdge n) : Fin n := ⟨e.1.1.1, by have := e.2; omega⟩
def edgeRight {n : ℕ} (e : OrdEdge n) : Fin n := ⟨e.1.2.1 - 1, by have := e.2; omega⟩

lemma edgeLeft_le_edgeRight {n : ℕ} (e : OrdEdge n) : edgeLeft e ≤ edgeRight e := by
  change e.1.1.1 ≤ e.1.2.1 - 1
  have := e.2
  omega

/-- Convert an interval `a ≤ b` in `Fin n` to its ordered edge `(a, b + 1)` on `Fin (n + 1)`. -/
def intervalToEdge {n : ℕ} (a b : Fin n) (hab : a ≤ b) : OrdEdge n :=
  ⟨(⟨a.1, by omega⟩, ⟨b.1 + 1, by omega⟩), by
    change a.1 < b.1 + 1
    have : a.1 ≤ b.1 := hab
    omega⟩

lemma edge_interval_roundtrip {n : ℕ} (e : OrdEdge n) :
    intervalToEdge (edgeLeft e) (edgeRight e) (edgeLeft_le_edgeRight e) = e := by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext; rfl
  · apply Fin.ext; change e.1.2.1 - 1 + 1 = e.1.2.1; have := e.2; omega

lemma interval_edge_roundtrip_left {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    edgeLeft (intervalToEdge a b hab) = a := by
  apply Fin.ext; rfl

lemma interval_edge_roundtrip_right {n : ℕ} (a b : Fin n) (hab : a ≤ b) :
    edgeRight (intervalToEdge a b hab) = b := by
  apply Fin.ext; change b.1 + 1 - 1 = b.1; omega

/-- Indicator vector of an ordered edge `e = (u, v)` on `Fin n`. -/
def edgeVec {n : ℕ} (e : OrdEdge n) : Fin n → ℚ :=
  fun r => if edgeLeft e ≤ r ∧ r ≤ edgeRight e then 1 else 0

lemma edgeVec_eq_dimVec {K : Type} [Field K] {n : ℕ} (e : OrdEdge n) :
    edgeVec e = dimVec K n (intervalObj K n (edgeLeft e) (edgeRight e)) ⊤ := by
  funext r
  rw [dimVec_intervalObj]
  rfl

/-- Cut functional `φ_S(w) = ∑_{r : Fin n} (1_{r+1 ∈ S} - 1_{r ∈ S}) * w r`. -/
def cutFunctional {n : ℕ} (S : Finset (Fin (n + 1))) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun w :=
    ∑ r : Fin n,
      ((if (⟨r.1 + 1, by omega⟩ : Fin (n + 1)) ∈ S then (1 : ℚ) else 0) -
        (if (⟨r.1, by omega⟩ : Fin (n + 1)) ∈ S then (1 : ℚ) else 0)) * w r
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring

lemma cutFunctional_edgeVec {n : ℕ} (S : Finset (Fin (n + 1))) (e : OrdEdge n) :
    cutFunctional S (edgeVec e) =
      (if e.1.2 ∈ S then (1 : ℚ) else 0) - (if e.1.1 ∈ S then (1 : ℚ) else 0) := by
  let g : ℕ → ℚ := fun k => if hk : k < n + 1 then (if (⟨k, hk⟩ : Fin (n + 1)) ∈ S then 1 else 0) else 0
  have hterm : ∀ r : Fin n,
      ((if (⟨r.1 + 1, by omega⟩ : Fin (n + 1)) ∈ S then (1 : ℚ) else 0) -
        (if (⟨r.1, by omega⟩ : Fin (n + 1)) ∈ S then (1 : ℚ) else 0)) * edgeVec e r =
      if e.1.1.1 ≤ r.1 ∧ r.1 < e.1.2.1 then g (r.1 + 1) - g r.1 else 0 := by
    intro r
    dsimp [edgeVec, edgeLeft, edgeRight, g]
    have hlt : e.1.1.1 < e.1.2.1 := e.2
    have hiff : (e.1.1.1 ≤ r.1 ∧ r.1 ≤ e.1.2.1 - 1) ↔ (e.1.1.1 ≤ r.1 ∧ r.1 < e.1.2.1) := by omega
    have hr1 : r.1 + 1 < n + 1 := by omega
    have hr0 : r.1 < n + 1 := by omega
    simp only [Fin.le_def, hiff, hr1, hr0, ↓reduceDIte]
    split_ifs <;> simp
  change ∑ r : Fin n, _ = _
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => if e.1.1.1 ≤ k ∧ k < e.1.2.1 then g (k + 1) - g k else 0)]
  have htele : ∀ m : ℕ, ∀ a ≤ m, m ≤ n →
      (∑ k ∈ Finset.range n, if a ≤ k ∧ k < m then g (k + 1) - g k else 0) = g m - g a := by
    intro m
    induction m with
    | zero =>
      intro a ha _
      have ha0 : a = 0 := by omega
      subst ha0
      simp
    | succ m ih =>
      intro a ha hmn
      by_cases ham : a ≤ m
      · have hsplit : ∀ k ∈ Finset.range n,
            (if a ≤ k ∧ k < m + 1 then g (k + 1) - g k else 0) =
            (if a ≤ k ∧ k < m then g (k + 1) - g k else 0) +
              (if k = m then g (m + 1) - g m else 0) := by
          intro k _
          by_cases hkm : k = m
          · subst hkm; simp [ham]
          · have hlt_iff : (a ≤ k ∧ k < m + 1) ↔ (a ≤ k ∧ k < m) := by omega
            rw [if_congr hlt_iff rfl rfl, if_neg hkm, add_zero]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ih a ham (by omega)]
        rw [Finset.sum_ite_eq' (Finset.range n) m]
        have hm_mem : m ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        simp only [hm_mem, ↓reduceIte]
        ring
      · have ham' : a = m + 1 := by omega
        subst ham'
        have hzero : ∀ k ∈ Finset.range n, (if m + 1 ≤ k ∧ k < m + 1 then g (k + 1) - g k else 0) = 0 := by
          intro k _; rw [if_neg (by omega)]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, sub_self]
  have he_le : e.1.2.1 ≤ n := by omega
  have he_lt : e.1.1.1 ≤ e.1.2.1 := le_of_lt e.2
  rw [htele e.1.2.1 e.1.1.1 he_lt he_le]
  dsimp [g]
  simp [e.1.2.2, e.1.1.2]

/-- A family of `n` ordered edges whose indicator vectors are `ℚ`-linearly independent forms a
spanning tree on `Fin (n + 1)` with all edges distinct. -/
lemma isTree_of_linearIndependent_edgeVec {n : ℕ} (f : Fin n → OrdEdge n)
    (hli : LinearIndependent ℚ (fun i => edgeVec (f i))) :
    let T : SimpleGraph (Fin (n + 1)) :=
      SimpleGraph.fromEdgeSet (Set.range fun i => s((f i).1.1, (f i).1.2))
    Function.Injective f ∧ T.IsTree ∧
      ∀ e : OrdEdge n, T.Adj e.1.1 e.1.2 ↔ ∃ i, f i = e := by
  classical
  have hinj : Function.Injective f := by
    intro i j hij
    exact hli.injective (congrArg edgeVec hij)
  let T : SimpleGraph (Fin (n + 1)) :=
    SimpleGraph.fromEdgeSet (Set.range fun i => s((f i).1.1, (f i).1.2))
  have hadj_iff : ∀ e : OrdEdge n, T.Adj e.1.1 e.1.2 ↔ ∃ i, f i = e := by
    intro e
    simp only [T, SimpleGraph.fromEdgeSet_adj, Set.mem_range]
    constructor
    · rintro ⟨⟨i, hi⟩, _⟩
      refine ⟨i, Subtype.ext ?_⟩
      rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hlt1 := (f i).2
        have hlt2 := e.2
        rw [h1, h2] at hlt1
        exact lt_asymm hlt1 hlt2
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, rfl⟩, ne_of_lt (f i).2⟩
  have hspan : Submodule.span ℚ (Set.range fun i => edgeVec (f i)) = ⊤ := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [eq_top_iff]; intro x _
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]; exact Submodule.zero_mem _
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
      have hcard : Fintype.card (Fin n) = Module.finrank ℚ (Fin n → ℚ) := by simp
      exact hli.span_eq_top_of_card_eq_finrank hcard
  have hconn : T.Connected := by
    refine ⟨fun x y => ?_⟩
    suffices hall : ∀ z : Fin (n + 1), T.Reachable 0 z by
      exact (hall x).symm.trans (hall y)
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun z => T.Reachable 0 z
    have hS0 : (0 : Fin (n + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
    have hφ_zero_on_f : ∀ i : Fin n, cutFunctional S (edgeVec (f i)) = 0 := by
      intro i
      rw [cutFunctional_edgeVec]
      have hadj : T.Adj (f i).1.1 (f i).1.2 := (hadj_iff (f i)).mpr ⟨i, rfl⟩
      have hiff : (f i).1.2 ∈ S ↔ (f i).1.1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.trans hadj.symm.reachable, fun h => h.trans hadj.reachable⟩
      by_cases hm : (f i).1.1 ∈ S
      · simp [hm, hiff.mpr hm]
      · simp [hm, mt hiff.mp hm]
    have hφ_zero : ∀ w : Fin n → ℚ, cutFunctional S w = 0 := by
      intro w
      have hw : w ∈ Submodule.span ℚ (Set.range fun i => edgeVec (f i)) := by rw [hspan]; trivial
      refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hw
      rintro _ ⟨i, rfl⟩
      exact hφ_zero_on_f i
    have hstep : ∀ k : ℕ, (hk : k < n + 1) → (⟨k, hk⟩ : Fin (n + 1)) ∈ S := by
      intro k
      induction k with
      | zero => intro hk; exact hS0
      | succ k ih =>
        intro hk
        have hprev : (⟨k, by omega⟩ : Fin (n + 1)) ∈ S := ih (by omega)
        have hval := hφ_zero (Pi.single (⟨k, by omega⟩ : Fin n) (1 : ℚ))
        dsimp [cutFunctional] at hval
        rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin n)] at hval
        · simp only [Pi.single_eq_same, mul_one, hprev, ↓reduceIte] at hval
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hval
          norm_num at hval
        · intro r _ hr
          simp [Pi.single_eq_of_ne hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    intro z
    exact (Finset.mem_filter.mp (hstep z.1 z.2)).2
  have hcard_edges : T.edgeFinset.card = n := by
    let emb : Fin n → Sym2 (Fin (n + 1)) := fun i => s((f i).1.1, (f i).1.2)
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      apply hinj
      apply Subtype.ext
      rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have h1' := (f i).2
        have h2' := (f j).2
        rw [h1, h2] at h1'
        exact lt_asymm h1' h2'
    have hset : T.edgeFinset = Finset.univ.image emb := by
      ext e
      refine Sym2.ind (fun u v => ?_) e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [T, SimpleGraph.fromEdgeSet_adj, Set.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and, emb]
      constructor
      · rintro ⟨⟨i, hi⟩, _⟩; exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨⟨i, hi⟩, ?_⟩
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ne_of_lt (f i).2
        · exact ne_of_gt (f i).2
    rw [hset, Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
  have htree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have hcard_nat : Nat.card ↑T.edgeSet = T.edgeFinset.card := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_congr
        { toFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
          invFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }).trans (Fintype.card_coe _)
    rw [hcard_nat, hcard_edges, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨hinj, htree, hadj_iff⟩

/-- The `n` edge indicator vectors of any spanning tree on `Fin (n + 1)` are `ℚ`-linearly
independent. -/
lemma linearIndependent_edgeVec_of_isTree {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    LinearIndependent ℚ (fun e : {e : OrdEdge n // T.Adj e.1.1 e.1.2} => edgeVec e.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc e₀
  let T' := T.deleteEdges {s(e₀.1.1.1, e₀.1.1.2)}
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun z => T'.Reachable e₀.1.1.1 z
  have hu : e₀.1.1.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hv : e₀.1.1.2 ∉ S := by
    intro hmem
    exact not_reachable_deleteEdge_of_isTree hT e₀.2 (Finset.mem_filter.mp hmem).2
  have hval := congrArg (cutFunctional S) hc
  rw [map_sum, map_zero] at hval
  rw [Finset.sum_eq_single e₀] at hval
  · rw [map_smul, cutFunctional_edgeVec, if_neg hv, if_pos hu, smul_eq_mul] at hval
    linarith
  · intro e _ hne
    rw [map_smul, cutFunctional_edgeVec, smul_eq_mul]
    have hsym_ne : s(e.1.1.1, e.1.1.2) ≠ s(e₀.1.1.1, e₀.1.1.2) := by
      intro hsym
      apply hne
      apply Subtype.ext; apply Subtype.ext
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hlt1 := e.1.2
        have hlt2 := e₀.1.2
        rw [h1, h2] at hlt1
        exact lt_asymm hlt1 hlt2
    have hadj' : T'.Adj e.1.1.1 e.1.1.2 := SimpleGraph.deleteEdges_adj.mpr ⟨e.2, by simpa using hsym_ne⟩
    have hiff : e.1.1.2 ∈ S ↔ e.1.1.1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans hadj'.symm.reachable, fun h => h.trans hadj'.reachable⟩
    by_cases hm : e.1.1.1 ∈ S
    · simp [hm, hiff.mpr hm]
    · simp [hm, mt hiff.mp hm]
  · intro hm; exact absurd (Finset.mem_univ e₀) hm

/-- The canonical `UT K n`-module associated to a spanning tree `T` on `Fin (n + 1)`. -/
abbrev treeModule (K : Type) [Field K] (n : ℕ) (T : SimpleGraph (Fin (n + 1))) :
    ModuleCat.{0} (UT K n) :=
  ModuleCat.of (UT K n)
    (∀ e : {e : OrdEdge n // T.Adj e.1.1 e.1.2}, intervalObj K n (edgeLeft e.1) (edgeRight e.1))

lemma card_ordEdges_of_isTree {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    letI := Classical.decRel T.Adj
    Fintype.card {e : OrdEdge n // T.Adj e.1.1 e.1.2} = n := by
  classical
  let φ : {e : OrdEdge n // T.Adj e.1.1 e.1.2} → T.edgeFinset :=
    fun e => ⟨s(e.1.1.1, e.1.1.2), SimpleGraph.mem_edgeFinset.mpr e.2⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro e₁ e₂ h
      have hsym : s(e₁.1.1.1, e₁.1.1.2) = s(e₂.1.1.1, e₂.1.1.2) := congrArg Subtype.val h
      apply Subtype.ext; apply Subtype.ext
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hlt1 := e₁.1.2; have hlt2 := e₂.1.2
        rw [h1, h2] at hlt1
        exact lt_asymm hlt1 hlt2
    · rintro ⟨e, he⟩
      revert he
      refine Sym2.ind (fun u v he => ?_) e
      have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · exact ⟨⟨⟨(u, v), hlt⟩, hadj⟩, rfl⟩
      · refine ⟨⟨⟨(v, u), hgt⟩, hadj.symm⟩, ?_⟩
        apply Subtype.ext; exact Sym2.eq_swap
  rw [Fintype.card_of_bijective hbij, Fintype.card_coe]
  have hc := hT.card_edgeFinset
  rw [Fintype.card_fin] at hc
  omega

lemma treeModule_moduleFinite (K : Type) [Field K] (n : ℕ) (T : SimpleGraph (Fin (n + 1))) :
    Module.Finite (UT K n) (treeModule K n T) := by
  classical
  have : FiniteDimensional K (treeModule K n T) := by
    change FiniteDimensional K
      (∀ e : {e : OrdEdge n // T.Adj e.1.1 e.1.2}, intervalObj K n (edgeLeft e.1) (edgeRight e.1))
    infer_instance
  exact Module.Finite.of_restrictScalars_finite K (UT K n) (treeModule K n T)

lemma treeModule_isK0Basis (K : Type) [Field K] (n : ℕ) (T : SimpleGraph (Fin (n + 1)))
    (hT : T.IsTree) : IsK0Basis K n (treeModule K n T) := by
  classical
  let E := {e : OrdEdge n // T.Adj e.1.1 e.1.2}
  have hcardE : Fintype.card E = n := card_ordEdges_of_isTree T hT
  let idx : Fin n ≃ E := (Fintype.equivFinOfCardEq hcardE).symm
  let F : E → ModuleCat.{0} (UT K n) := fun e => intervalObj K n (edgeLeft e.1) (edgeRight e.1)
  let N : Fin n → Submodule (UT K n) (treeModule K n T) :=
    fun i => LinearMap.range (piIncl F (idx i)).hom
  refine ⟨N, ?_, ?_, ?_⟩
  · -- DirectSum.IsInternal N
    change Function.Bijective (DirectSum.coeLinearMap N)
    constructor
    · intro x₁ x₂ hEq
      ext i : 1
      have hsum : (∑ j : Fin n, (x₁ j).1) = (∑ j : Fin n, (x₂ j).1) := by
        simpa [DirectSum.coeLinearMap_eq_dfinsuppSum] using hEq
      have hval := congrArg (fun z : ∀ e : E, F e => z (idx i)) hsum
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i, Finset.sum_eq_single i] at hval
      · rcases (x₁ i).2 with ⟨w₁, hw₁⟩
        rcases (x₂ i).2 with ⟨w₂, hw₂⟩
        have hw1_eval : (x₁ i).1 (idx i) = w₁ := by
          have := congrArg (fun z : ∀ e : E, F e => z (idx i)) hw₁
          simpa [piIncl] using this.symm
        have hw2_eval : (x₂ i).1 (idx i) = w₂ := by
          have := congrArg (fun z : ∀ e : E, F e => z (idx i)) hw₂
          simpa [piIncl] using this.symm
        have hw_eq : w₁ = w₂ := by rw [← hw1_eval, ← hw2_eval, hval]
        apply Subtype.ext
        rw [← hw₁, ← hw₂, hw_eq]
      · intro j _ hji
        rcases (x₂ j).2 with ⟨w, hw⟩
        rw [← hw]
        have hne : idx i ≠ idx j := fun h => hji (idx.injective h.symm)
        simp [piIncl, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hji
        rcases (x₁ j).2 with ⟨w, hw⟩
        rw [← hw]
        have hne : idx i ≠ idx j := fun h => hji (idx.injective h.symm)
        simp [piIncl, hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro y
      refine ⟨∑ i : Fin n, DirectSum.of (fun i => N i) i ⟨piIncl F (idx i) (y (idx i)), ⟨y (idx i), rfl⟩⟩, ?_⟩
      rw [map_sum]
      funext e
      obtain ⟨j, rfl⟩ := idx.surjective e
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp [DirectSum.coeLinearMap_of, piIncl]
      · intro i _ hi
        have hne : idx j ≠ idx i := fun h => hi (idx.injective h.symm)
        simp [DirectSum.coeLinearMap_of, piIncl, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  · -- Each N i is indecomposable
    intro i
    have hind := intervalObj_isIndecomposable K n (edgeLeft (idx i).1) (edgeRight (idx i).1)
      (edgeLeft_le_edgeRight (idx i).1)
    let incl := piIncl F (idx i)
    let proj := piProj F (idx i)
    let fEquiv : (N i) ≃ₗ[UT K n] F (idx i) :=
      { toFun := fun z => proj z.1
        invFun := fun y => ⟨incl y, ⟨y, rfl⟩⟩
        left_inv := fun z => by
          rcases z with ⟨_, ⟨y, rfl⟩⟩
          apply Subtype.ext
          change incl (proj (incl y)) = incl y
          have h : proj (incl y) = y := by simp [incl, proj, piIncl, piProj]
          rw [h]
        right_inv := fun y => by
          change proj (incl y) = y
          simp [incl, proj, piIncl, piProj]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨?_, ?_⟩
    · intro hbot
      apply hind.1
      rw [eq_bot_iff]
      intro y _
      have hz : (fEquiv.symm y).1 ∈ (⊥ : Submodule (UT K n) (treeModule K n T)) := by
        rw [← hbot]; exact (fEquiv.symm y).2
      rw [Submodule.mem_bot] at hz
      have h0 : fEquiv.symm y = 0 := Subtype.ext hz
      have hy0 : y = 0 := by rw [← fEquiv.apply_symm_apply y, h0, map_zero]
      rw [Submodule.mem_bot]; exact hy0
    · intro N₁ N₂ hsup hinf
      let M₁ : Submodule (UT K n) (F (idx i)) :=
        (N₁.comap (N i).subtype).map fEquiv.toLinearMap
      let M₂ : Submodule (UT K n) (F (idx i)) :=
        (N₂.comap (N i).subtype).map fEquiv.toLinearMap
      have hMsup : M₁ ⊔ M₂ = ⊤ := by
        rw [eq_top_iff]; intro y _
        have hmem : (fEquiv.symm y).1 ∈ N₁ ⊔ N₂ := by rw [hsup]; exact (fEquiv.symm y).2
        rcases Submodule.mem_sup.mp hmem with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
        have hx₁N : x₁ ∈ N i := by rw [← hsup]; exact Submodule.mem_sup_left hx₁
        have hx₂N : x₂ ∈ N i := by rw [← hsup]; exact Submodule.mem_sup_right hx₂
        have hy : y = fEquiv ⟨x₁, hx₁N⟩ + fEquiv ⟨x₂, hx₂N⟩ := by
          rw [← map_add]
          have heq : (⟨x₁, hx₁N⟩ : N i) + ⟨x₂, hx₂N⟩ = fEquiv.symm y := Subtype.ext hsum
          rw [heq, fEquiv.apply_symm_apply]
        rw [hy]
        exact Submodule.add_mem_sup ⟨⟨x₁, hx₁N⟩, hx₁, rfl⟩ ⟨⟨x₂, hx₂N⟩, hx₂, rfl⟩
      have hMinf : M₁ ⊓ M₂ = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨⟨z₁, hz₁, hy₁⟩, ⟨z₂, hz₂, hy₂⟩⟩
        have hz_eq : z₁ = z₂ := fEquiv.injective (hy₁.trans hy₂.symm)
        have hmem : z₁.1 ∈ N₁ ⊓ N₂ := ⟨hz₁, hz_eq ▸ hz₂⟩
        rw [hinf, Submodule.mem_bot] at hmem
        have hz0 : z₁ = 0 := Subtype.ext hmem
        rw [Submodule.mem_bot, ← hy₁, hz0, map_zero]
      rcases hind.2 M₁ M₂ hMsup hMinf with hM1 | hM2
      · left
        rw [eq_bot_iff]; intro x hx
        have hxN : x ∈ N i := by rw [← hsup]; exact Submodule.mem_sup_left hx
        have hmem : fEquiv ⟨x, hxN⟩ ∈ M₁ := ⟨⟨x, hxN⟩, hx, rfl⟩
        rw [hM1, Submodule.mem_bot] at hmem
        have hz0 : (⟨x, hxN⟩ : N i) = 0 := fEquiv.injective (by simpa using hmem)
        rw [Submodule.mem_bot]; exact congrArg Subtype.val hz0
      · right
        rw [eq_bot_iff]; intro x hx
        have hxN : x ∈ N i := by rw [← hsup]; exact Submodule.mem_sup_right hx
        have hmem : fEquiv ⟨x, hxN⟩ ∈ M₂ := ⟨⟨x, hxN⟩, hx, rfl⟩
        rw [hM2, Submodule.mem_bot] at hmem
        have hz0 : (⟨x, hxN⟩ : N i) = 0 := fEquiv.injective (by simpa using hmem)
        rw [Submodule.mem_bot]; exact congrArg Subtype.val hz0
  · -- LinearIndependent ℚ (fun i => dimVec K n (treeModule K n T) (N i))
    have hdim : ∀ i : Fin n, dimVec K n (treeModule K n T) (N i) = edgeVec (idx i).1 := by
      intro i
      funext r
      rw [dimVec_submodule_eq, edgeVec_eq_dimVec (K := K)]
      let incl := piIncl F (idx i)
      let proj := piProj F (idx i)
      let eIso : ModuleCat.of (UT K n) (N i) ≅ F (idx i) :=
        { hom := ModuleCat.ofHom
            { toFun := fun z => proj z.1
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          inv := ModuleCat.ofHom
            { toFun := fun y => ⟨incl y, ⟨y, rfl⟩⟩
              map_add' := fun _ _ => Subtype.ext (map_add incl.hom _ _)
              map_smul' := fun A y => Subtype.ext (map_smul incl.hom A y) }
          hom_inv_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, ⟨y, rfl⟩⟩
            apply Subtype.ext; change incl (proj (incl y)) = incl y
            have h : proj (incl y) = y := by simp [incl, proj, piIncl, piProj]
            rw [h]
          inv_hom_id := by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
            change proj (incl y) = y; simp [incl, proj, piIncl, piProj] }
      change dimVec K n (ModuleCat.of (UT K n) (N i)) ⊤ r = dimVec K n (F (idx i)) ⊤ r
      exact dimVec_top_iso K n eIso r
    simp_rw [hdim]
    exact (linearIndependent_edgeVec_of_isTree T hT).comp idx idx.injective

/-- `dim_K Ext¹(treeModule K n T, treeModule K n T) = badPairCount T`. -/
lemma finrank_ext1_treeModule (K : Type) [Field K] (n : ℕ) (T : SimpleGraph (Fin (n + 1))) :
    Module.finrank K (Abelian.Ext.{0} (treeModule K n T) (treeModule K n T) 1) = badPairCount T := by
  classical
  let E := {e : OrdEdge n // T.Adj e.1.1 e.1.2}
  let F : E → ModuleCat.{0} (UT K n) := fun e => intervalObj K n (edgeLeft e.1) (edgeRight e.1)
  have hspec : ∀ e₁ e₂ : E,
      FiniteDimensional K (Abelian.Ext.{0} (F e₁) (F e₂) 1) ∧
        Module.finrank K (Abelian.Ext.{0} (F e₁) (F e₂) 1) =
          if isBadPair T e₂.1 e₁.1 then 1 else 0 := by
    intro e₁ e₂
    have h := ext1_intervalObj_spec K n (edgeLeft e₁.1) (edgeRight e₁.1)
      (edgeLeft e₂.1) (edgeRight e₂.1) (edgeLeft_le_edgeRight e₁.1) (edgeLeft_le_edgeRight e₂.1)
    refine ⟨h.1, ?_⟩
    rw [h.2]
    have hiff : ((edgeLeft e₂.1).1 < (edgeLeft e₁.1).1 ∧
        (edgeLeft e₁.1).1 ≤ (edgeRight e₂.1).1 + 1 ∧ (edgeRight e₂.1).1 < (edgeRight e₁.1).1) ↔
        isBadPair T e₂.1 e₁.1 := by
      dsimp [isBadPair, edgeLeft, edgeRight]
      have hlt1 : e₁.1.1.1.1 < e₁.1.1.2.1 := e₁.1.2
      have hlt2 : e₂.1.1.1.1 < e₂.1.1.2.1 := e₂.1.2
      simp only [e₁.2, e₂.2, true_and, Fin.lt_def, Fin.le_def]
      omega
    rw [if_congr hiff rfl rfl]
  have : ∀ e₁ e₂ : E, FiniteDimensional K (Abelian.Ext.{0} (F e₁) (F e₂) 1) :=
    fun e₁ e₂ => (hspec e₁ e₂).1
  have ePi := ext1PiLinearEquiv (K := K) (n := n) F
  rw [ePi.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [Module.finrank_pi_fintype, fun e₁ e₂ => (hspec e₁ e₂).2]
  unfold badPairCount
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type', ← Finset.card_filter]
  refine Finset.card_bij
    (fun p _ => (p.1.1, p.2.1))
    (fun p hp => by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩)
    (fun p₁ _ p₂ _ h => by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    (fun q hq => by
      rw [Finset.mem_filter] at hq
      exact ⟨(⟨q.1, hq.2.1⟩, ⟨q.2, hq.2.2.1⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, rfl⟩)

/-- Canonical bijection between `K₀`-basis isomorphism classes and `Ext1Tree n`. -/
theorem k0BasisClass_equiv_ext1Tree (K : Type) [Field K] (n : ℕ) :
    Nonempty (K0BasisClass K n ≃ Ext1Tree n) := by
  classical
  let toClass : Ext1Tree n → K0BasisClass K n := fun T =>
    Quotient.mk (isoSetoid K n)
      ⟨treeModule K n T.1, treeModule_moduleFinite K n T.1,
        treeModule_isK0Basis K n T.1 T.2.1,
        by rw [finrank_ext1_treeModule, T.2.2]⟩
  have hbij : Function.Bijective toClass := by
    constructor
    · -- Injective via matRank 2D inversion
      intro T₁ T₂ hEq
      have hIso : Nonempty (treeModule K n T₁.1 ≅ treeModule K n T₂.1) :=
        Quotient.exact hEq
      rcases hIso with ⟨e⟩
      let m₁ : Fin n → Fin n → ℕ := fun c d =>
        if h : c ≤ d then if T₁.1.Adj (intervalToEdge c d h).1.1 (intervalToEdge c d h).1.2 then 1 else 0 else 0
      let m₂ : Fin n → Fin n → ℕ := fun c d =>
        if h : c ≤ d then if T₂.1.Adj (intervalToEdge c d h).1.1 (intervalToEdge c d h).1.2 then 1 else 0 else 0
      have hrank_tree : ∀ (T : SimpleGraph (Fin (n + 1))) (a b : Fin n) (hab : a ≤ b),
          matRank K n (treeModule K n T) a b hab =
            ∑ c : Fin n, ∑ d : Fin n,
              if c ≤ a ∧ b ≤ d then
                (if h : c ≤ d then if T.Adj (intervalToEdge c d h).1.1 (intervalToEdge c d h).1.2 then 1 else 0 else 0)
              else 0 := by
        intro T a b hab
        let E := {e : OrdEdge n // T.Adj e.1.1 e.1.2}
        let F : E → ModuleCat.{0} (UT K n) := fun e => intervalObj K n (edgeLeft e.1) (edgeRight e.1)
        rw [matRank_pi K n F a b hab]
        dsimp only [F]
        simp_rw [matRank_intervalObj]
        rw [← Fintype.sum_prod_type']
        have hsumL : (∑ x : E, if edgeLeft x.1 ≤ a ∧ b ≤ edgeRight x.1 then 1 else 0) =
            (Finset.univ.filter fun x : E => edgeLeft x.1 ≤ a ∧ b ≤ edgeRight x.1).card :=
          (Finset.card_filter _ _).symm
        have hsumR : (∑ p : Fin n × Fin n,
              if p.1 ≤ a ∧ b ≤ p.2 then
                (if h : p.1 ≤ p.2 then if T.Adj (intervalToEdge p.1 p.2 h).1.1 (intervalToEdge p.1 p.2 h).1.2 then 1 else 0 else 0)
              else 0) =
            (Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 ≤ a ∧ b ≤ p.2 ∧
                ∃ h : p.1 ≤ p.2, T.Adj (intervalToEdge p.1 p.2 h).1.1 (intervalToEdge p.1 p.2 h).1.2).card := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h1 : p.1 ≤ a ∧ b ≤ p.2
          · have hle : p.1 ≤ p.2 := le_trans h1.1 (le_trans hab h1.2)
            simp [h1, hle]
          · rw [if_neg h1, if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
        rw [hsumL, hsumR]
        refine Finset.card_bij
          (fun x _ => (edgeLeft x.1, edgeRight x.1))
          (fun x hx => by
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, hx.2.1, hx.2.2, edgeLeft_le_edgeRight x.1, ?_⟩
            rw [edge_interval_roundtrip]
            exact x.2)
          (fun x₁ _ x₂ _ h => by
            rcases Prod.mk.inj h with ⟨hL, hR⟩
            apply Subtype.ext
            rw [← edge_interval_roundtrip x₁.1, ← edge_interval_roundtrip x₂.1]
            have h1 : intervalToEdge (edgeLeft x₁.1) (edgeRight x₁.1) (edgeLeft_le_edgeRight x₁.1) =
                intervalToEdge (edgeLeft x₂.1) (edgeRight x₂.1) (edgeLeft_le_edgeRight x₂.1) := by
              apply Subtype.ext; apply Prod.ext
              · apply Fin.ext; change (edgeLeft x₁.1).1 = (edgeLeft x₂.1).1; exact congrArg Fin.val hL
              · apply Fin.ext; change (edgeRight x₁.1).1 + 1 = (edgeRight x₂.1).1 + 1
                rw [congrArg Fin.val hR]
            exact h1)
          (fun p hp => by
            rw [Finset.mem_filter] at hp
            rcases hp.2 with ⟨hpa, hbp, hle, hadj⟩
            refine ⟨⟨intervalToEdge p.1 p.2 hle, hadj⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_, ?_⟩
              · rw [interval_edge_roundtrip_left]; exact hpa
              · rw [interval_edge_roundtrip_right]; exact hbp
            · exact Prod.ext (interval_edge_roundtrip_left p.1 p.2 hle)
                (interval_edge_roundtrip_right p.1 p.2 hle))
      have hm_eq : ∀ a b : Fin n, m₁ a b = m₂ a b := by
        refine interval_mult_eq_of_sum_eq m₁ m₂
          (fun c d h => dif_neg h) (fun c d h => dif_neg h) ?_
        intro a b hab
        rw [← hrank_tree T₁.1 a b hab, ← hrank_tree T₂.1 a b hab]
        exact matRank_iso K n e a b hab
      apply Subtype.ext
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · rcases lt_or_gt_of_ne huv with hlt | hgt
        · let e : OrdEdge n := ⟨(u, v), hlt⟩
          have h := hm_eq (edgeLeft e) (edgeRight e)
          dsimp [m₁, m₂] at h
          rw [dif_pos (edgeLeft_le_edgeRight e), dif_pos (edgeLeft_le_edgeRight e),
            edge_interval_roundtrip] at h
          change (if T₁.1.Adj u v then 1 else 0) = (if T₂.1.Adj u v then 1 else 0) at h
          by_cases h1 : T₁.1.Adj u v <;> by_cases h2 : T₂.1.Adj u v <;> simp [h1, h2] at h ⊢
        · let e : OrdEdge n := ⟨(v, u), hgt⟩
          have h := hm_eq (edgeLeft e) (edgeRight e)
          dsimp [m₁, m₂] at h
          rw [dif_pos (edgeLeft_le_edgeRight e), dif_pos (edgeLeft_le_edgeRight e),
            edge_interval_roundtrip] at h
          change (if T₁.1.Adj v u then 1 else 0) = (if T₂.1.Adj v u then 1 else 0) at h
          rw [T₁.1.adj_comm, T₂.1.adj_comm]
          by_cases h1 : T₁.1.Adj v u <;> by_cases h2 : T₂.1.Adj v u <;> simp [h1, h2] at h ⊢
    · -- Surjective via Gabriel decomposition + spanning tree equivalence
      intro q
      refine Quotient.inductionOn q fun M => ?_
      have : Module.Finite (UT K n) M.1 := M.2.1
      have : FiniteDimensional K M.1 := finiteDimensional_of_moduleFinite K n M.1
      rcases M.2.2.1 with ⟨N, hInt, hInd, hLI⟩
      have hdecomp : ∀ i : Fin n, ∃ e : OrdEdge n,
          Nonempty (ModuleCat.of (UT K n) (N i) ≅ intervalObj K n (edgeLeft e) (edgeRight e)) := by
        intro i
        rcases isIndecomposable_iso_interval K n M.1 (N i) (hInd i) with ⟨a, b, hab, hIso⟩
        refine ⟨intervalToEdge a b hab, ?_⟩
        rw [interval_edge_roundtrip_left, interval_edge_roundtrip_right]
        exact hIso
      choose f hfIso using hdecomp
      have hdim_eq : ∀ i : Fin n, dimVec K n M.1 (N i) = edgeVec (f i) := by
        intro i
        rcases hfIso i with ⟨eIso⟩
        funext r
        rw [dimVec_submodule_eq, dimVec_top_iso K n eIso r, edgeVec_eq_dimVec (K := K)]
      have hLI_f : LinearIndependent ℚ (fun i => edgeVec (f i)) := by
        simpa only [hdim_eq] using hLI
      rcases isTree_of_linearIndependent_edgeVec f hLI_f with ⟨hf_inj, hT_tree, hT_adj⟩
      let T : SimpleGraph (Fin (n + 1)) :=
        SimpleGraph.fromEdgeSet (Set.range fun i => s((f i).1.1, (f i).1.2))
      -- Build isomorphism M.1 ≅ treeModule K n T
      let E := {e : OrdEdge n // T.Adj e.1.1 e.1.2}
      let idxEquiv : Fin n ≃ E := Equiv.ofBijective
        (fun i => ⟨f i, (hT_adj (f i)).mpr ⟨i, rfl⟩⟩)
        ⟨fun i j h => hf_inj (congrArg Subtype.val h),
         fun e => by
           rcases (hT_adj e.1).mp e.2 with ⟨i, hi⟩
           exact ⟨i, Subtype.ext hi⟩⟩
      let eIso : ∀ i : Fin n, ModuleCat.of (UT K n) (N i) ≅ intervalObj K n (edgeLeft (f i)) (edgeRight (f i)) :=
        fun i => Classical.choice (hfIso i)
      let equivDS : (DirectSum (Fin n) fun i => N i) ≃ₗ[UT K n] M.1 :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hInt
      let equivPi : (∀ i : Fin n, N i) ≃ₗ[UT K n] (DirectSum (Fin n) fun i => N i) :=
        (DirectSum.linearEquivFunOnFintype (UT K n) (Fin n) (fun i => N i)).symm
      let equivFMap : (∀ e : E, intervalObj K n (edgeLeft e.1) (edgeRight e.1)) →ₗ[UT K n]
          (∀ i : Fin n, N i) :=
        { toFun := fun h i => (eIso i).inv (h (idxEquiv i))
          map_add' := fun h₁ h₂ => by
            funext i
            exact map_add (eIso i).inv.hom (h₁ (idxEquiv i)) (h₂ (idxEquiv i))
          map_smul' := fun A h => by
            funext i
            exact map_smul (eIso i).inv.hom A (h (idxEquiv i)) }
      have hequivF_bij : Function.Bijective equivFMap := by
        constructor
        · intro h₁ h₂ hEq
          funext e
          obtain ⟨i, rfl⟩ := idxEquiv.surjective e
          have hi := congrFun hEq i
          have hi' := congrArg (fun z : N i => (eIso i).hom z) hi
          change ((eIso i).inv ≫ (eIso i).hom) (h₁ (idxEquiv i)) =
            ((eIso i).inv ≫ (eIso i).hom) (h₂ (idxEquiv i)) at hi'
          rw [(eIso i).inv_hom_id] at hi'
          exact hi'
        · intro g
          let h : ∀ e : E, intervalObj K n (edgeLeft e.1) (edgeRight e.1) := fun e =>
            have hEq : f (idxEquiv.symm e) = e.1 := congrArg Subtype.val (idxEquiv.apply_symm_apply e)
            hEq ▸ (eIso (idxEquiv.symm e)).hom (g (idxEquiv.symm e))
          refine ⟨h, ?_⟩
          funext i
          have hval : h (idxEquiv i) = (eIso i).hom (g i) := by
            dsimp [h]
            have hsym : idxEquiv.symm (idxEquiv i) = i := idxEquiv.symm_apply_apply i
            generalize (congrArg Subtype.val (idxEquiv.apply_symm_apply (idxEquiv i)) : f (idxEquiv.symm (idxEquiv i)) = f i) = hEq
            revert hEq
            rw [hsym]
            intro hEq
            rfl
          change (eIso i).inv (h (idxEquiv i)) = g i
          rw [hval]
          change ((eIso i).hom ≫ (eIso i).inv) (g i) = g i
          rw [(eIso i).hom_inv_id]; rfl
      let equivF : (∀ e : E, intervalObj K n (edgeLeft e.1) (edgeRight e.1)) ≃ₗ[UT K n]
          (∀ i : Fin n, N i) :=
        LinearEquiv.ofBijective equivFMap hequivF_bij
      let totalEquiv : treeModule K n T ≃ₗ[UT K n] M.1 :=
        equivF.trans (equivPi.trans equivDS)
      let totalIso : treeModule K n T ≅ M.1 := totalEquiv.toModuleIso
      have hbad1 : badPairCount T = 1 := by
        rw [← finrank_ext1_treeModule K n T, (ext1SelfIso totalIso).finrank_eq, M.2.2.2]
      refine ⟨⟨T, hT_tree, hbad1⟩, Quotient.sound ⟨totalIso⟩⟩
  exact ⟨(Equiv.ofBijective toClass hbij).symm⟩

end SpanningTreeBijection

end MO468966
end


-- === MO468966/Ext0Count.lean ===
section
/-!
# Catalan Enumeration of `Ext0Tree n`

Proves `Fintype.card (Ext0Tree n) = catalan n` by showing every `Ext0Tree (m + 1)` contains
the top edge `(0, last)` and splits upon deleting `(0, last)` into two contiguous `Ext0Tree`
components `[0, k]` and `[k + 1, m + 1]`. Also exports general interval order-iso and
`glue2Graph` primitives reused by `Ext1Count`.
-/

namespace MO468966

/-- Every order automorphism of `Fin m` is the identity. -/
lemma orderIso_fin_eq {m : ℕ} (e : Fin m ≃o Fin m) (i : Fin m) : e i = i := by
  have hle : ∀ (f : Fin m ≃o Fin m) (k : ℕ) (hk : k < m), (⟨k, hk⟩ : Fin m) ≤ f ⟨k, hk⟩ := by
    intro f k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_contra hlt
      have hlt' : f ⟨k, hk⟩ < ⟨k, hk⟩ := lt_of_not_ge hlt
      have hsub := ih (f ⟨k, hk⟩).1 hlt' (f ⟨k, hk⟩).2
      have hle2 : f ⟨k, hk⟩ ≤ f (f ⟨k, hk⟩) := hsub
      exact not_lt_of_ge ((f.le_iff_le).mp hle2) hlt'
  have h1 : i ≤ e i := hle e i.1 i.2
  have h2 : i ≤ e.symm i := hle e.symm i.1 i.2
  have h3 : e i ≤ i := by
    have := (e.le_iff_le).mpr h2
    simpa using this
  exact le_antisymm h3 h1

/-- Cardinality of a contiguous interval subset `[lo, hi]` of `Fin (N + 1)`. -/
lemma card_Icc_fin {N lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ N)
    (S : Finset (Fin (N + 1))) (hS : ∀ x : Fin (N + 1), x ∈ S ↔ lo ≤ x.1 ∧ x.1 ≤ hi) :
    S.card = hi - lo + 1 := by
  let g : Fin (hi - lo + 1) → S := fun i =>
    ⟨⟨lo + i.1, by omega⟩, (hS _).mpr ⟨by change lo ≤ lo + i.1; omega, by change lo + i.1 ≤ hi; omega⟩⟩
  have hbij : Function.Bijective g := by
    constructor
    · intro a b h
      have hv := congrArg (fun z : S => z.1.1) h
      dsimp [g] at hv
      exact Fin.ext (by omega)
    · rintro ⟨x, hx⟩
      have hx' := (hS x).mp hx
      refine ⟨⟨x.1 - lo, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      change lo + (x.1 - lo) = x.1
      omega
  rw [← Fintype.card_coe, ← Fintype.card_of_bijective hbij, Fintype.card_fin]

/-- Explicit value of `S.orderIsoOfFin` when `S` is a contiguous interval `[lo, hi]`. -/
lemma orderIsoOfFin_Icc_val {N lo hi m : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ N) (hm : m = hi - lo + 1)
    (S : Finset (Fin (N + 1))) (hS : ∀ x : Fin (N + 1), x ∈ S ↔ lo ≤ x.1 ∧ x.1 ≤ hi)
    (hcard : S.card = m) (i : Fin m) :
    (S.orderIsoOfFin hcard i).1.1 = lo + i.1 := by
  let g : Fin m ≃o S :=
    { toFun := fun j => ⟨⟨lo + j.1, by omega⟩,
        (hS _).mpr ⟨by change lo ≤ lo + j.1; omega, by change lo + j.1 ≤ hi; omega⟩⟩
      invFun := fun x => ⟨x.1.1 - lo, by have := (hS x.1).mp x.2; omega⟩
      left_inv := fun j => Fin.ext (by change lo + j.1 - lo = j.1; omega)
      right_inv := fun x => Subtype.ext (Fin.ext (by
        have := (hS x.1).mp x.2
        change lo + (x.1.1 - lo) = x.1.1
        omega))
      map_rel_iff' := by
        intro a b
        change lo + a.1 ≤ lo + b.1 ↔ a.1 ≤ b.1
        omega }
  have hEq : (g.trans (S.orderIsoOfFin hcard).symm) i = i := orderIso_fin_eq _ i
  have hEq' : g i = S.orderIsoOfFin hcard i := by
    have := congrArg (S.orderIsoOfFin hcard) hEq
    simpa using this
  have hv := congrArg (fun z : S => z.1.1) hEq'
  exact hv.symm

/-- Glue two graphs on `[0, k]` and `[k + 1, m + 1]` by adding the top edge `(0, last)`. -/
def glue2Graph {m : ℕ} (k : Fin (m + 1)) (T₁ : SimpleGraph (Fin (k.1 + 1)))
    (T₂ : SimpleGraph (Fin (m - k.1 + 1))) : SimpleGraph (Fin (m + 2)) where
  Adj u v :=
    (∃ (hu : u.1 ≤ k.1) (hv : v.1 ≤ k.1),
      T₁.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) ∨
    (∃ (hu : k.1 + 1 ≤ u.1) (hv : k.1 + 1 ≤ v.1),
      T₂.Adj ⟨u.1 - (k.1 + 1), by omega⟩ ⟨v.1 - (k.1 + 1), by omega⟩) ∨
    (u = 0 ∧ v = Fin.last (m + 1)) ∨ (u = Fin.last (m + 1) ∧ v = 0)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hv, hu, h1.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨hu, _, h1⟩ | ⟨hu, _, h2⟩ | ⟨h0, hl⟩ | ⟨hl, h0⟩
    · exact T₁.loopless.irrefl _ h1
    · exact T₂.loopless.irrefl _ h2
    · have : (0 : Fin (m + 2)).1 = (Fin.last (m + 1)).1 := congrArg Fin.val (h0.symm.trans hl)
      simp at this
    · have : (0 : Fin (m + 2)).1 = (Fin.last (m + 1)).1 := congrArg Fin.val (h0.symm.trans hl)
      simp at this⟩

lemma glue2Graph_isTree {m : ℕ} (k : Fin (m + 1))
    {T₁ : SimpleGraph (Fin (k.1 + 1))} {T₂ : SimpleGraph (Fin (m - k.1 + 1))}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) :
    (glue2Graph k T₁ T₂).IsTree := by
  classical
  let G := glue2Graph k T₁ T₂
  have htop : G.Adj 0 (Fin.last (m + 1)) := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let f₁ : T₁ →g G :=
    { toFun := fun i => ⟨i.1, by omega⟩
      map_rel' := fun {a b} hab => Or.inl ⟨by dsimp; omega, by dsimp; omega, hab⟩ }
  let f₂ : T₂ →g G :=
    { toFun := fun i => ⟨k.1 + 1 + i.1, by omega⟩
      map_rel' := fun {a b} hab => Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by
        have ha : (⟨k.1 + 1 + a.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = a := Fin.ext (by dsimp; omega)
        have hb : (⟨k.1 + 1 + b.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = b := Fin.ext (by dsimp; omega)
        simpa [ha, hb] using hab⟩) }
  have hconn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    suffices h0 : ∀ z : Fin (m + 2), G.Reachable 0 z from (h0 x).symm.trans (h0 y)
    intro z
    by_cases hz : z.1 ≤ k.1
    · have hr := hT₁.connected 0 ⟨z.1, by omega⟩
      rcases hr with ⟨w⟩
      have hw : G.Walk (f₁ 0) (f₁ ⟨z.1, by omega⟩) := w.map f₁
      have h0eq : f₁ 0 = (0 : Fin (m + 2)) := Fin.ext rfl
      have hzeq : f₁ ⟨z.1, by omega⟩ = z := Fin.ext rfl
      rw [h0eq, hzeq] at hw
      exact ⟨hw⟩
    · have hr := hT₂.connected (Fin.last (m - k.1)) ⟨z.1 - (k.1 + 1), by omega⟩
      rcases hr with ⟨w⟩
      have hw : G.Walk (f₂ (Fin.last (m - k.1))) (f₂ ⟨z.1 - (k.1 + 1), by omega⟩) := w.map f₂
      have hleq : f₂ (Fin.last (m - k.1)) = Fin.last (m + 1) := Fin.ext (by change k.1 + 1 + (m - k.1) = m + 1; omega)
      have hzeq : f₂ ⟨z.1 - (k.1 + 1), by omega⟩ = z := Fin.ext (by change k.1 + 1 + (z.1 - (k.1 + 1)) = z.1; omega)
      rw [hleq, hzeq] at hw
      exact htop.reachable.trans ⟨hw⟩
  have hcard_edges : G.edgeFinset.card = m + 1 := by
    have hf₁_val : ∀ i : Fin (k.1 + 1), (f₁ i).1 = i.1 := fun _ => rfl
    have hf₂_val : ∀ i : Fin (m - k.1 + 1), (f₂ i).1 = k.1 + 1 + i.1 := fun _ => rfl
    let e₁ : Sym2 (Fin (k.1 + 1)) → Sym2 (Fin (m + 2)) := Sym2.map f₁
    let e₂ : Sym2 (Fin (m - k.1 + 1)) → Sym2 (Fin (m + 2)) := Sym2.map f₂
    have he₁_inj : Function.Injective e₁ := Sym2.map.injective (fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; rw [hf₁_val, hf₁_val] at this; exact this))
    have he₂_inj : Function.Injective e₂ := Sym2.map.injective (fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; rw [hf₂_val, hf₂_val] at this; omega))
    let S₁ := T₁.edgeFinset.image e₁
    let S₂ := T₂.edgeFinset.image e₂
    let S₃ : Finset (Sym2 (Fin (m + 2))) := {s(0, Fin.last (m + 1))}
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
      revert h
      refine Sym2.ind (fun u₁ v₁ => Sym2.ind (fun u₂ v₂ h => ?_) b) a
      simp only [e₁, e₂, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h1; rw [hf₁_val, hf₂_val] at this; omega
      · have := congrArg Fin.val h1; rw [hf₁_val, hf₂_val] at this; omega
    have hdisj13 : Disjoint S₁ S₃ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx3
      rw [Finset.mem_singleton] at hx3
      subst hx3
      rcases Finset.mem_image.mp hx1 with ⟨a, _, h⟩
      revert h
      refine Sym2.ind (fun u₁ v₁ h => ?_) a
      simp only [e₁, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h2; rw [hf₁_val, Fin.val_last] at this; omega
      · have := congrArg Fin.val h1; rw [hf₁_val, Fin.val_last] at this; omega
    have hdisj23 : Disjoint S₂ S₃ := by
      rw [Finset.disjoint_left]
      intro x hx2 hx3
      rw [Finset.mem_singleton] at hx3
      subst hx3
      rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
      revert h
      refine Sym2.ind (fun u₂ v₂ h => ?_) b
      simp only [e₂, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · have := congrArg Fin.val h1; rw [hf₂_val, Fin.val_zero] at this; omega
      · have := congrArg Fin.val h2; rw [hf₂_val, Fin.val_zero] at this; omega
    have hunion : G.edgeFinset = (S₁ ∪ S₂) ∪ S₃ := by
      ext e
      refine Sym2.ind (fun u v => ?_) e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, S₁, S₂, S₃, G, glue2Graph]
      constructor
      · rintro (⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; left
          refine ⟨s(⟨u.1, by omega⟩, ⟨v.1, by omega⟩), SimpleGraph.mem_edgeFinset.mpr h1, ?_⟩
          simp only [e₁, Sym2.map_mk]
          congr 1
        · left; right
          refine ⟨s(⟨u.1 - (k.1 + 1), by omega⟩, ⟨v.1 - (k.1 + 1), by omega⟩),
            SimpleGraph.mem_edgeFinset.mpr h2, ?_⟩
          simp only [e₂, Sym2.map_mk]
          congr 1 <;> exact Fin.ext (by rw [hf₂_val]; dsimp; omega)
        · right; rfl
        · right; exact Sym2.eq_swap
      · rintro ((⟨a, ha, h⟩ | ⟨b, hb, h⟩) | h)
        · revert ha h
          refine Sym2.ind (fun u₁ v₁ ha h => ?_) a
          rw [SimpleGraph.mem_edgeFinset] at ha
          simp only [e₁, Sym2.map_mk, Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨by rw [hf₁_val]; omega, by rw [hf₁_val]; omega, ha⟩
          · exact Or.inl ⟨by rw [hf₁_val]; omega, by rw [hf₁_val]; omega, ha.symm⟩
        · revert hb h
          refine Sym2.ind (fun u₂ v₂ hb h => ?_) b
          rw [SimpleGraph.mem_edgeFinset] at hb
          simp only [e₂, Sym2.map_mk, Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine Or.inr (Or.inl ⟨by rw [hf₂_val]; omega, by rw [hf₂_val]; omega, ?_⟩)
            have hu : (⟨(f₂ u₂).1 - (k.1 + 1), by rw [hf₂_val]; omega⟩ : Fin (m - k.1 + 1)) = u₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            have hv : (⟨(f₂ v₂).1 - (k.1 + 1), by rw [hf₂_val]; omega⟩ : Fin (m - k.1 + 1)) = v₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            simpa [hu, hv] using hb
          · refine Or.inr (Or.inl ⟨by rw [hf₂_val]; omega, by rw [hf₂_val]; omega, ?_⟩)
            have hu : (⟨(f₂ u₂).1 - (k.1 + 1), by rw [hf₂_val]; omega⟩ : Fin (m - k.1 + 1)) = u₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            have hv : (⟨(f₂ v₂).1 - (k.1 + 1), by rw [hf₂_val]; omega⟩ : Fin (m - k.1 + 1)) = v₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            simpa [hu, hv] using hb.symm
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
      Finset.card_union_of_disjoint hdisj12, Finset.card_image_of_injective _ he₁_inj,
      Finset.card_image_of_injective _ he₂_inj, Finset.card_singleton]
    have hc1 := hT₁.card_edgeFinset
    have hc2 := hT₂.card_edgeFinset
    rw [Fintype.card_fin] at hc1 hc2
    omega
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_nat : Nat.card ↑G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr
      { toFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
        invFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (Fintype.card_coe _)
  rw [hcard_nat, hcard_edges, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Bad pairs in `glue2Graph k T₁ T₂` split disjointly into bad pairs in `T₁` and `T₂`. -/
lemma badPairCount_glue2Graph {m : ℕ} (k : Fin (m + 1))
    (T₁ : SimpleGraph (Fin (k.1 + 1))) (T₂ : SimpleGraph (Fin (m - k.1 + 1))) :
    badPairCount (glue2Graph k T₁ T₂) = badPairCount T₁ + badPairCount T₂ := by
  classical
  let G := glue2Graph k T₁ T₂
  let B := Finset.univ.filter fun p : OrdEdge (m + 1) × OrdEdge (m + 1) => isBadPair G p.1 p.2
  let B₁ := Finset.univ.filter fun p : OrdEdge k.1 × OrdEdge k.1 => isBadPair T₁ p.1 p.2
  let B₂ := Finset.univ.filter fun p : OrdEdge (m - k.1) × OrdEdge (m - k.1) => isBadPair T₂ p.1 p.2
  let ι₁ : OrdEdge k.1 → OrdEdge (m + 1) := fun e =>
    ⟨(⟨e.1.1.1, by omega⟩, ⟨e.1.2.1, by omega⟩), e.2⟩
  let ι₂ : OrdEdge (m - k.1) → OrdEdge (m + 1) := fun e =>
    ⟨(⟨k.1 + 1 + e.1.1.1, by omega⟩, ⟨k.1 + 1 + e.1.2.1, by omega⟩), by
      change k.1 + 1 + e.1.1.1 < k.1 + 1 + e.1.2.1; have := e.2; omega⟩
  let f₁ : OrdEdge k.1 × OrdEdge k.1 → OrdEdge (m + 1) × OrdEdge (m + 1) := fun p => (ι₁ p.1, ι₁ p.2)
  let f₂ : OrdEdge (m - k.1) × OrdEdge (m - k.1) → OrdEdge (m + 1) × OrdEdge (m + 1) :=
    fun p => (ι₂ p.1, ι₂ p.2)
  have hf₁_inj : Function.Injective f₁ := by
    intro p q h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have h1' := congrArg Subtype.val h1
    have h2' := congrArg Subtype.val h2
    rcases Prod.mk.inj h1' with ⟨h1a, h1b⟩
    rcases Prod.mk.inj h2' with ⟨h2a, h2b⟩
    have ha1 := congrArg Fin.val h1a; have hb1 := congrArg Fin.val h1b
    have ha2 := congrArg Fin.val h2a; have hb2 := congrArg Fin.val h2b
    dsimp [ι₁] at ha1 hb1 ha2 hb2
    exact Prod.ext
      (Subtype.ext (Prod.ext (Fin.ext ha1) (Fin.ext hb1)))
      (Subtype.ext (Prod.ext (Fin.ext ha2) (Fin.ext hb2)))
  have hf₂_inj : Function.Injective f₂ := by
    intro p q h
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have h1' := congrArg Subtype.val h1
    have h2' := congrArg Subtype.val h2
    rcases Prod.mk.inj h1' with ⟨h1a, h1b⟩
    rcases Prod.mk.inj h2' with ⟨h2a, h2b⟩
    have ha1 := congrArg Fin.val h1a; have hb1 := congrArg Fin.val h1b
    have ha2 := congrArg Fin.val h2a; have hb2 := congrArg Fin.val h2b
    dsimp [ι₂] at ha1 hb1 ha2 hb2
    exact Prod.ext
      (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
      (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
  have hdisj : Disjoint (B₁.image f₁) (B₂.image f₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨q, _, h⟩
    have := congrArg (fun z : OrdEdge (m + 1) × OrdEdge (m + 1) => z.1.1.1.1) h
    dsimp [f₁, f₂, ι₁, ι₂] at this
    omega
  have hunion : B = B₁.image f₁ ∪ B₂.image f₂ := by
    ext ⟨e₁, e₂⟩
    simp only [B, B₁, B₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, hlt1, hle2, hlt3⟩
      have h1lt : e₁.1.1.1 < e₁.1.2.1 := e₁.2
      have h2lt : e₂.1.1.1 < e₂.1.2.1 := e₂.2
      have hac : e₁.1.1.1 < e₂.1.1.1 := hlt1
      have hcb : e₂.1.1.1 ≤ e₁.1.2.1 := hle2
      have hbd : e₁.1.2.1 < e₂.1.2.1 := hlt3
      rcases h1 with ⟨ha1, hb1, hT1⟩ | ⟨ha1, hb1, hT1⟩ | ⟨h0, hl⟩ | ⟨hl, h0⟩
      · rcases h2 with ⟨hc2, hd2, hT2⟩ | ⟨hc2, hd2, hT2⟩ | ⟨h0, hl⟩ | ⟨hl, h0⟩
        · left
          refine ⟨(⟨(⟨e₁.1.1.1, by omega⟩, ⟨e₁.1.2.1, by omega⟩), by exact h1lt⟩,
            ⟨(⟨e₂.1.1.1, by omega⟩, ⟨e₂.1.2.1, by omega⟩), by exact h2lt⟩),
            ⟨hT1, hT2, hac, hcb, hbd⟩, ?_⟩
          exact Prod.ext (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
            (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
        · omega
        · have : e₂.1.1.1 = 0 := congrArg Fin.val h0; omega
        · have : e₂.1.2.1 = 0 := congrArg Fin.val h0; omega
      · rcases h2 with ⟨hc2, hd2, hT2⟩ | ⟨hc2, hd2, hT2⟩ | ⟨h0, hl⟩ | ⟨hl, h0⟩
        · omega
        · right
          refine ⟨(⟨(⟨e₁.1.1.1 - (k.1 + 1), by omega⟩, ⟨e₁.1.2.1 - (k.1 + 1), by omega⟩), by
              change e₁.1.1.1 - (k.1 + 1) < e₁.1.2.1 - (k.1 + 1); omega⟩,
            ⟨(⟨e₂.1.1.1 - (k.1 + 1), by omega⟩, ⟨e₂.1.2.1 - (k.1 + 1), by omega⟩), by
              change e₂.1.1.1 - (k.1 + 1) < e₂.1.2.1 - (k.1 + 1); omega⟩),
            ⟨hT1, hT2, by change e₁.1.1.1 - (k.1 + 1) < e₂.1.1.1 - (k.1 + 1); omega,
              by change e₂.1.1.1 - (k.1 + 1) ≤ e₁.1.2.1 - (k.1 + 1); omega,
              by change e₁.1.2.1 - (k.1 + 1) < e₂.1.2.1 - (k.1 + 1); omega⟩, ?_⟩
          exact Prod.ext
            (Subtype.ext (Prod.ext (Fin.ext (by dsimp [f₂, ι₂]; omega)) (Fin.ext (by dsimp [f₂, ι₂]; omega))))
            (Subtype.ext (Prod.ext (Fin.ext (by dsimp [f₂, ι₂]; omega)) (Fin.ext (by dsimp [f₂, ι₂]; omega))))
        · have : e₂.1.1.1 = 0 := congrArg Fin.val h0; omega
        · have : e₂.1.2.1 = 0 := congrArg Fin.val h0; omega
      · have : e₁.1.2.1 = m + 1 := congrArg Fin.val hl; omega
      · have : e₁.1.1.1 = m + 1 := congrArg Fin.val hl; omega
    · rintro (⟨p, hp, hEq⟩ | ⟨q, hq, hEq⟩)
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨Or.inl ⟨by dsimp [ι₁]; omega, by dsimp [ι₁]; omega, hp.1⟩,
          Or.inl ⟨by dsimp [ι₁]; omega, by dsimp [ι₁]; omega, hp.2.1⟩,
          hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have h1 : G.Adj (ι₂ q.1).1.1 (ι₂ q.1).1.2 := Or.inr (Or.inl ⟨by dsimp [ι₂]; omega, by dsimp [ι₂]; omega, by
          have ha : (⟨(ι₂ q.1).1.1.1 - (k.1 + 1), by dsimp [ι₂]; omega⟩ : Fin (m - k.1 + 1)) = q.1.1.1 :=
            Fin.ext (by dsimp [ι₂]; omega)
          have hb : (⟨(ι₂ q.1).1.2.1 - (k.1 + 1), by dsimp [ι₂]; omega⟩ : Fin (m - k.1 + 1)) = q.1.1.2 :=
            Fin.ext (by dsimp [ι₂]; omega)
          simpa [ha, hb] using hq.1⟩)
        have h2 : G.Adj (ι₂ q.2).1.1 (ι₂ q.2).1.2 := Or.inr (Or.inl ⟨by dsimp [ι₂]; omega, by dsimp [ι₂]; omega, by
          have ha : (⟨(ι₂ q.2).1.1.1 - (k.1 + 1), by dsimp [ι₂]; omega⟩ : Fin (m - k.1 + 1)) = q.2.1.1 :=
            Fin.ext (by dsimp [ι₂]; omega)
          have hb : (⟨(ι₂ q.2).1.2.1 - (k.1 + 1), by dsimp [ι₂]; omega⟩ : Fin (m - k.1 + 1)) = q.2.1.2 :=
            Fin.ext (by dsimp [ι₂]; omega)
          simpa [ha, hb] using hq.2.1⟩)
        exact ⟨h1, h2,
          by change k.1 + 1 + q.1.1.1.1 < k.1 + 1 + q.2.1.1.1; have := hq.2.2.1; omega,
          by change k.1 + 1 + q.2.1.1.1 ≤ k.1 + 1 + q.1.1.2.1; have := hq.2.2.2.1; omega,
          by change k.1 + 1 + q.1.1.2.1 < k.1 + 1 + q.2.1.2.1; have := hq.2.2.2.2; omega⟩
  change B.card = B₁.card + B₂.card
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hf₁_inj, Finset.card_image_of_injective _ hf₂_inj]

/-- Deleting the top edge `(0, last)` from `glue2Graph k T₁ T₂` leaves `[0, k]` as the
connected component of `0`. -/
lemma glue2Graph_deleteTop_left {m : ℕ} (k : Fin (m + 1))
    (T₁ : SimpleGraph (Fin (k.1 + 1))) (T₂ : SimpleGraph (Fin (m - k.1 + 1)))
    (hT₁ : T₁.IsTree) (x : Fin (m + 2)) :
    ((glue2Graph k T₁ T₂).deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 x ↔ x.1 ≤ k.1 := by
  let G' := (glue2Graph k T₁ T₂).deleteEdges {s(0, Fin.last (m + 1))}
  constructor
  · rintro ⟨w⟩
    have hstep : ∀ {a b : Fin (m + 2)}, G'.Walk a b → a.1 ≤ k.1 → b.1 ≤ k.1 := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons u v z huv q ih =>
        intro hu
        apply ih
        have hadj := SimpleGraph.deleteEdges_adj.mp huv
        rcases hadj.1 with ⟨_, hv, _⟩ | ⟨hu', _, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hv
        · omega
        · exact absurd (Set.mem_singleton _) hadj.2
        · exact absurd (by rw [Sym2.eq_swap]; exact Set.mem_singleton _) hadj.2
    exact hstep w (Nat.zero_le k.1)
  · intro hx
    rcases hT₁.connected 0 ⟨x.1, by omega⟩ with ⟨w⟩
    let f : T₁ →g G' :=
      { toFun := fun i => ⟨i.1, by omega⟩
        map_rel' := fun {a b} hab => by
          refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inl ⟨by dsimp; omega, by dsimp; omega, hab⟩, ?_⟩
          intro hmem
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h2; simp at this; omega
          · have := congrArg Fin.val h1; simp at this; omega }
    have hw : G'.Walk (f 0) (f ⟨x.1, by omega⟩) := w.map f
    have h0eq : f 0 = (0 : Fin (m + 2)) := Fin.ext rfl
    have hxeq : f ⟨x.1, by omega⟩ = x := Fin.ext rfl
    rw [h0eq, hxeq] at hw
    exact ⟨hw⟩

/-- Reconstructing `T` as `glue2Graph` when deleting `(0, last)` produces contiguous components. -/
lemma eq_glue2Graph_of_contiguous {m : ℕ} {T : SimpleGraph (Fin (m + 2))} (hT : T.IsTree)
    (htop : T.Adj 0 (Fin.last (m + 1)))
    (hcontig : ∀ x y : Fin (m + 2),
      (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 x →
      ¬ (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 y → x < y) :
    ∃ (k : Fin (m + 1)) (T₁ : SimpleGraph (Fin (k.1 + 1))) (T₂ : SimpleGraph (Fin (m - k.1 + 1))),
      T₁.IsTree ∧ T₂.IsTree ∧ T = glue2Graph k T₁ T₂ := by
  classical
  let T' := T.deleteEdges {s(0, Fin.last (m + 1))}
  let VL := Finset.univ.filter fun x : Fin (m + 2) => T'.Reachable 0 x
  let VR := Finset.univ.filter fun x : Fin (m + 2) => T'.Reachable (Fin.last (m + 1)) x
  have h0L : (0 : Fin (m + 2)) ∈ VL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hlast_not_L : Fin.last (m + 1) ∉ VL := by
    intro hm
    exact not_reachable_deleteEdge_of_isTree hT htop (Finset.mem_filter.mp hm).2
  have hpart : ∀ x : Fin (m + 2), x ∈ VL ↔ x ∉ VR := by
    intro x
    simp only [VL, VR, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hxL hxR
      exact not_reachable_deleteEdge_of_isTree hT htop (hxL.trans hxR.symm)
    · intro hnotR
      rcases hT.connected 0 x with ⟨p⟩
      rcases reachable_deleteEdge_of_walk p (SimpleGraph.Reachable.refl _) with hL | hR
      · exact hL
      · exact absurd hR hnotR
  let kVal : Fin (m + 2) := VL.max' ⟨0, h0L⟩
  have hk_lt : kVal.1 < m + 1 := by
    have hkL : kVal ∈ VL := VL.max'_mem ⟨0, h0L⟩
    have hlt : kVal < Fin.last (m + 1) :=
      hcontig kVal (Fin.last (m + 1)) (Finset.mem_filter.mp hkL).2 (fun h => hlast_not_L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    exact hlt
  let k : Fin (m + 1) := ⟨kVal.1, hk_lt⟩
  have hVL_iff : ∀ x : Fin (m + 2), x ∈ VL ↔ 0 ≤ x.1 ∧ x.1 ≤ k.1 := by
    intro x
    constructor
    · intro hx
      exact ⟨Nat.zero_le _, Finset.le_max' VL x hx⟩
    · intro hx
      by_contra hnotL
      have hkL : kVal ∈ VL := VL.max'_mem ⟨0, h0L⟩
      have hlt : kVal < x :=
        hcontig kVal x (Finset.mem_filter.mp hkL).2 (fun h => hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      have : k.1 < x.1 := hlt
      omega
  have hVR_iff : ∀ x : Fin (m + 2), x ∈ VR ↔ k.1 + 1 ≤ x.1 ∧ x.1 ≤ m + 1 := by
    intro x
    have hiff : x ∈ VR ↔ x ∉ VL := by
      have := hpart x; tauto
    rw [hiff, hVL_iff]
    omega
  have hcardL : VL.card = k.1 + 1 := by
    simpa using card_Icc_fin (Nat.zero_le k.1) (by omega : k.1 ≤ m + 1) VL hVL_iff
  have hcardR : VR.card = m - k.1 + 1 := by
    have h := card_Icc_fin (show k.1 + 1 ≤ m + 1 by omega) (le_refl (m + 1)) VR hVR_iff
    have hsub : m + 1 - (k.1 + 1) + 1 = m - k.1 + 1 := by omega
    rwa [hsub] at h
  let T₁ := inducedFinGraph T VL hcardL
  let T₂ := inducedFinGraph T VR hcardR
  have hT₁ : T₁.IsTree := by
    refine inducedFinGraph_isTree_of_component hT hcardL fun x hx y hy => ?_
    have hr : T'.Reachable x y := (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
    rcases hr with ⟨w⟩
    refine ⟨w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)), ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨z', hz', rfl⟩
    have hreach_xz : T'.Reachable x z' := ⟨w.takeUntil z' hz'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hreach_xz⟩
  have hT₂ : T₂.IsTree := by
    refine inducedFinGraph_isTree_of_component hT hcardR fun x hx y hy => ?_
    have hr : T'.Reachable x y := (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
    rcases hr with ⟨w⟩
    refine ⟨w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)), ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨z', hz', rfl⟩
    have hreach_xz : T'.Reachable x z' := ⟨w.takeUntil z' hz'⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hreach_xz⟩
  have hIsoL : ∀ i : Fin (k.1 + 1), (VL.orderIsoOfFin hcardL i).1 = ⟨i.1, by omega⟩ := fun i =>
    Fin.ext (by
      have := orderIsoOfFin_Icc_val (Nat.zero_le k.1) (by omega : k.1 ≤ m + 1) (by omega) VL hVL_iff hcardL i
      simpa using this)
  have hIsoR : ∀ i : Fin (m - k.1 + 1), (VR.orderIsoOfFin hcardR i).1 = ⟨k.1 + 1 + i.1, by omega⟩ := fun i =>
    Fin.ext (by
      have := orderIsoOfFin_Icc_val (show k.1 + 1 ≤ m + 1 by omega) (le_refl (m + 1)) (by omega) VR hVR_iff hcardR i
      simpa using this)
  refine ⟨k, T₁, T₂, hT₁, hT₂, ?_⟩
  ext u v
  constructor
  · intro huv
    by_cases htop_uv : s(u, v) = s(0, Fin.last (m + 1))
    · rcases Sym2.eq_iff.mp htop_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · have huv' : T'.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, by simpa using htop_uv⟩
      by_cases huL : u ∈ VL
      · have hvL : v ∈ VL :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huL).2.trans huv'.reachable⟩
        have hu_le : u.1 ≤ k.1 := ((hVL_iff u).mp huL).2
        have hv_le : v.1 ≤ k.1 := ((hVL_iff v).mp hvL).2
        refine Or.inl ⟨hu_le, hv_le, ?_⟩
        rw [inducedFinGraph_adj, hIsoL, hIsoL]
        exact huv
      · have huR : u ∈ VR := by have := hpart u; tauto
        have hvR : v ∈ VR :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huR).2.trans huv'.reachable⟩
        have hu_ge : k.1 + 1 ≤ u.1 := ((hVR_iff u).mp huR).1
        have hv_ge : k.1 + 1 ≤ v.1 := ((hVR_iff v).mp hvR).1
        refine Or.inr (Or.inl ⟨hu_ge, hv_ge, ?_⟩)
        rw [inducedFinGraph_adj, hIsoR, hIsoR]
        have hu_eq : (⟨k.1 + 1 + (u.1 - (k.1 + 1)), by omega⟩ : Fin (m + 2)) = u := Fin.ext (by dsimp; omega)
        have hv_eq : (⟨k.1 + 1 + (v.1 - (k.1 + 1)), by omega⟩ : Fin (m + 2)) = v := Fin.ext (by dsimp; omega)
        rwa [hu_eq, hv_eq]
  · rintro (⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [inducedFinGraph_adj, hIsoL, hIsoL] at h1
      exact h1
    · rw [inducedFinGraph_adj, hIsoR, hIsoR] at h2
      have hu_eq : (⟨k.1 + 1 + (u.1 - (k.1 + 1)), by omega⟩ : Fin (m + 2)) = u := Fin.ext (by dsimp; omega)
      have hv_eq : (⟨k.1 + 1 + (v.1 - (k.1 + 1)), by omega⟩ : Fin (m + 2)) = v := Fin.ext (by dsimp; omega)
      rwa [hu_eq, hv_eq] at h2
    · exact htop
    · exact htop.symm

/-- If deleting `(0, last)` from a tree produces non-contiguous components `V_L` and `V_R`,
then there is a bad pair `((a, b), (c, d))` with `a, b ∈ V_L` and `c, d ∈ V_R`. -/
lemma exists_cross_badPair_of_interleave {m : ℕ} {T : SimpleGraph (Fin (m + 2))} (hT : T.IsTree)
    (htop : T.Adj 0 (Fin.last (m + 1)))
    {x₀ y₀ : Fin (m + 2)}
    (hx₀ : (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 x₀)
    (hy₀ : ¬ (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 y₀)
    (hyx : y₀ < x₀) :
    ∃ e₁ e₂ : OrdEdge (m + 1), isBadPair T e₁ e₂ ∧
      (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 e₁.1.1 ∧
      (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 e₁.1.2 ∧
      (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable (Fin.last (m + 1)) e₂.1.1 ∧
      (T.deleteEdges {s(0, Fin.last (m + 1))}).Reachable (Fin.last (m + 1)) e₂.1.2 := by
  classical
  let T' := T.deleteEdges {s(0, Fin.last (m + 1))}
  let VL := Finset.univ.filter fun x : Fin (m + 2) => T'.Reachable 0 x
  let VR := Finset.univ.filter fun x : Fin (m + 2) => T'.Reachable (Fin.last (m + 1)) x
  have hpart : ∀ z : Fin (m + 2), T'.Reachable 0 z ∨ T'.Reachable (Fin.last (m + 1)) z := by
    intro z
    rcases hT.connected 0 z with ⟨p⟩
    exact reachable_deleteEdge_of_walk p (SimpleGraph.Reachable.refl _)
  have hdisj : ∀ z : Fin (m + 2), T'.Reachable 0 z → ¬ T'.Reachable (Fin.last (m + 1)) z := by
    intro z hzL hzR
    exact not_reachable_deleteEdge_of_isTree hT htop (hzL.trans hzR.symm)
  have h0L : (0 : Fin (m + 2)) ∈ VL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hlastR : Fin.last (m + 1) ∈ VR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  let k := VL.max' ⟨0, h0L⟩
  let y := VR.min' ⟨Fin.last (m + 1), hlastR⟩
  have hkL : T'.Reachable 0 k := (Finset.mem_filter.mp (VL.max'_mem ⟨0, h0L⟩)).2
  have hyR : T'.Reachable (Fin.last (m + 1)) y := (Finset.mem_filter.mp (VR.min'_mem ⟨Fin.last (m + 1), hlastR⟩)).2
  have hx₀L : x₀ ∈ VL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
  have hy₀R : y₀ ∈ VR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpart y₀).resolve_left hy₀⟩
  have h0y : (0 : Fin (m + 2)) < y := by
    have hne : y ≠ 0 := by
      intro h0
      exact hdisj 0 (SimpleGraph.Reachable.refl _) (h0 ▸ hyR)
    exact lt_of_le_of_ne (Fin.zero_le y) hne.symm
  have hyk : y < k := lt_of_le_of_lt (VR.min'_le y₀ hy₀R) (lt_of_lt_of_le hyx (VL.le_max' x₀ hx₀L))
  rcases hkL with ⟨pL⟩
  have hy_not_pL : y ∉ pL.support := by
    intro hmem
    have hreach : T'.Reachable 0 y := ⟨pL.takeUntil y hmem⟩
    exact hdisj y hreach hyR
  rcases walk_cross_edge pL h0y hyk hy_not_pL with ⟨a, b, hab', ha_supp, hb_supp, hay, hyb⟩
  have haL : T'.Reachable 0 a := ⟨pL.takeUntil a ha_supp⟩
  have hbL : T'.Reachable 0 b := ⟨pL.takeUntil b hb_supp⟩
  have hblast : b < Fin.last (m + 1) := by
    have hne : b ≠ Fin.last (m + 1) := fun h =>
      hdisj b hbL (h ▸ SimpleGraph.Reachable.refl _)
    exact lt_of_le_of_ne (Fin.le_last b) hne
  rcases hyR.symm with ⟨pR⟩
  have hb_not_pR : b ∉ pR.support := by
    intro hmem
    have hreach : T'.Reachable y b := ⟨pR.takeUntil b hmem⟩
    exact hdisj b hbL (hyR.trans hreach)
  rcases walk_cross_edge pR hyb hblast hb_not_pR with ⟨c, d, hcd', hc_supp, hd_supp, hcb, hbd⟩
  have hcR : T'.Reachable (Fin.last (m + 1)) c := hyR.trans ⟨pR.takeUntil c hc_supp⟩
  have hdR : T'.Reachable (Fin.last (m + 1)) d := hyR.trans ⟨pR.takeUntil d hd_supp⟩
  have hyc : y ≤ c := VR.min'_le c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcR⟩)
  have hab : T.Adj a b := (SimpleGraph.deleteEdges_adj.mp hab').1
  have hcd : T.Adj c d := (SimpleGraph.deleteEdges_adj.mp hcd').1
  refine ⟨⟨(a, b), lt_trans hay hyb⟩, ⟨(c, d), lt_trans hcb hbd⟩,
    ⟨hab, hcd, lt_of_lt_of_le hay hyc, le_of_lt hcb, hbd⟩, haL, hbL, hcR, hdR⟩

/-- Every `Ext0Tree (m + 1)` contains the top edge `(0, last)`. -/
lemma ext0_has_top_edge {m : ℕ} (T : Ext0Tree (m + 1)) : T.1.Adj 0 (Fin.last (m + 1)) := by
  by_contra hnot
  rcases (T.2.1.existsUnique_path 0 (Fin.last (m + 1))).exists with ⟨p, hp⟩
  cases p with
  | @cons _ v₁ _ h01 q =>
    have hv₁_ne_0 : v₁ ≠ 0 := h01.ne.symm
    have hv₁_ne_last : v₁ ≠ Fin.last (m + 1) := fun h => hnot (h ▸ h01)
    have h0v₁ : (0 : Fin (m + 2)) < v₁ := lt_of_le_of_ne (Fin.zero_le v₁) hv₁_ne_0.symm
    have hv₁last : v₁ < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last v₁) hv₁_ne_last
    rcases walk_first_above q (le_refl v₁) hv₁last with ⟨a, b, hab, ha_supp, _, hav₁, hv₁b⟩
    have h0_not_q : (0 : Fin (m + 2)) ∉ q.support := by
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have ha_ne_0 : a ≠ 0 := fun h => h0_not_q (h ▸ ha_supp)
    have h0a : (0 : Fin (m + 2)) < a := lt_of_le_of_ne (Fin.zero_le a) ha_ne_0.symm
    have hbad : isBadPair T.1 ⟨(0, v₁), h0v₁⟩ ⟨(a, b), lt_of_le_of_lt hav₁ hv₁b⟩ :=
      ⟨h01, hab, h0a, hav₁, hv₁b⟩
    exact (badPairCount_eq_zero_iff T.1).mp T.2.2 _ _ hbad

/-- Bijection `Ext0Tree (m + 1) ≃ Σ k : Fin (m + 1), Ext0Tree k.1 × Ext0Tree (m - k.1)`. -/
noncomputable def ext0TreeSuccEquiv (m : ℕ) :
    Ext0Tree (m + 1) ≃ Σ k : Fin (m + 1), Ext0Tree k.1 × Ext0Tree (m - k.1) := by
  let fwd : (Σ k : Fin (m + 1), Ext0Tree k.1 × Ext0Tree (m - k.1)) → Ext0Tree (m + 1) :=
    fun ⟨k, T₁, T₂⟩ =>
      ⟨glue2Graph k T₁.1 T₂.1, glue2Graph_isTree k T₁.2.1 T₂.2.1, by
        rw [badPairCount_glue2Graph, T₁.2.2, T₂.2.2]⟩
  have hbij : Function.Bijective fwd := by
    constructor
    · rintro ⟨k, T₁, T₂⟩ ⟨k', T₁', T₂'⟩ hEq
      have hG : glue2Graph k T₁.1 T₂.1 = glue2Graph k' T₁'.1 T₂'.1 := congrArg Subtype.val hEq
      have hk_eq : k = k' := by
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hR := (glue2Graph_deleteTop_left k' T₁'.1 T₂'.1 T₁'.2.1 ⟨k'.1, by omega⟩).mpr (le_refl k'.1)
          rw [← hG] at hR
          have hL := (glue2Graph_deleteTop_left k T₁.1 T₂.1 T₁.2.1 ⟨k'.1, by omega⟩).mp hR
          change k'.1 ≤ k.1 at hL
          omega
        · have hL := (glue2Graph_deleteTop_left k T₁.1 T₂.1 T₁.2.1 ⟨k.1, by omega⟩).mpr (le_refl k.1)
          rw [hG] at hL
          have hR := (glue2Graph_deleteTop_left k' T₁'.1 T₂'.1 T₁'.2.1 ⟨k.1, by omega⟩).mp hL
          change k.1 ≤ k'.1 at hR
          omega
      subst hk_eq
      have hT1_eq : T₁ = T₁' := by
        apply Subtype.ext; ext a b
        have hadj := congrArg (fun G : SimpleGraph (Fin (m + 2)) =>
          G.Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) hG
        have hiff1 : (glue2Graph k T₁.1 T₂.1).Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ↔ T₁.1.Adj a b := by
          constructor
          · rintro (⟨_, _, h⟩ | ⟨ha, _, _⟩ | ⟨_, hl⟩ | ⟨hl, _⟩)
            · exact h
            · dsimp at ha; omega
            · have : b.1 = m + 1 := congrArg Fin.val hl; omega
            · have : a.1 = m + 1 := congrArg Fin.val hl; omega
          · intro h; exact Or.inl ⟨by dsimp; omega, by dsimp; omega, h⟩
        have hiff2 : (glue2Graph k T₁'.1 T₂'.1).Adj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ↔ T₁'.1.Adj a b := by
          constructor
          · rintro (⟨_, _, h⟩ | ⟨ha, _, _⟩ | ⟨_, hl⟩ | ⟨hl, _⟩)
            · exact h
            · dsimp at ha; omega
            · have : b.1 = m + 1 := congrArg Fin.val hl; omega
            · have : a.1 = m + 1 := congrArg Fin.val hl; omega
          · intro h; exact Or.inl ⟨by dsimp; omega, by dsimp; omega, h⟩
        exact hiff1.symm.trans (hadj.to_iff.trans hiff2)
      have hT2_eq : T₂ = T₂' := by
        apply Subtype.ext; ext a b
        have hadj := congrArg (fun G : SimpleGraph (Fin (m + 2)) =>
          G.Adj ⟨k.1 + 1 + a.1, by omega⟩ ⟨k.1 + 1 + b.1, by omega⟩) hG
        have hiff1 : (glue2Graph k T₁.1 T₂.1).Adj ⟨k.1 + 1 + a.1, by omega⟩ ⟨k.1 + 1 + b.1, by omega⟩ ↔ T₂.1.Adj a b := by
          constructor
          · rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩ | ⟨h0, _⟩ | ⟨_, h0⟩)
            · dsimp at ha; omega
            · have ha' : (⟨k.1 + 1 + a.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = a := Fin.ext (by dsimp; omega)
              have hb' : (⟨k.1 + 1 + b.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = b := Fin.ext (by dsimp; omega)
              simpa [ha', hb'] using h
            · have : k.1 + 1 + a.1 = 0 := congrArg Fin.val h0; omega
            · have : k.1 + 1 + b.1 = 0 := congrArg Fin.val h0; omega
          · intro h
            refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)
            have ha' : (⟨k.1 + 1 + a.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = a := Fin.ext (by dsimp; omega)
            have hb' : (⟨k.1 + 1 + b.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = b := Fin.ext (by dsimp; omega)
            simpa [ha', hb'] using h
        have hiff2 : (glue2Graph k T₁'.1 T₂'.1).Adj ⟨k.1 + 1 + a.1, by omega⟩ ⟨k.1 + 1 + b.1, by omega⟩ ↔ T₂'.1.Adj a b := by
          constructor
          · rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩ | ⟨h0, _⟩ | ⟨_, h0⟩)
            · dsimp at ha; omega
            · have ha' : (⟨k.1 + 1 + a.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = a := Fin.ext (by dsimp; omega)
              have hb' : (⟨k.1 + 1 + b.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = b := Fin.ext (by dsimp; omega)
              simpa [ha', hb'] using h
            · have : k.1 + 1 + a.1 = 0 := congrArg Fin.val h0; omega
            · have : k.1 + 1 + b.1 = 0 := congrArg Fin.val h0; omega
          · intro h
            refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)
            have ha' : (⟨k.1 + 1 + a.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = a := Fin.ext (by dsimp; omega)
            have hb' : (⟨k.1 + 1 + b.1 - (k.1 + 1), by omega⟩ : Fin (m - k.1 + 1)) = b := Fin.ext (by dsimp; omega)
            simpa [ha', hb'] using h
        exact hiff1.symm.trans (hadj.to_iff.trans hiff2)
      subst hT1_eq; subst hT2_eq; rfl
    · intro T
      have htop := ext0_has_top_edge T
      have hcontig : ∀ x y : Fin (m + 2),
          (T.1.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 x →
          ¬ (T.1.deleteEdges {s(0, Fin.last (m + 1))}).Reachable 0 y → x < y := by
        intro x y hx hy
        by_contra hnot
        have hle : y ≤ x := le_of_not_gt hnot
        have hne : y ≠ x := fun h => hy (h ▸ hx)
        rcases exists_cross_badPair_of_interleave T.2.1 htop hx hy (lt_of_le_of_ne hle hne) with
          ⟨e₁, e₂, hbad, _⟩
        exact (badPairCount_eq_zero_iff T.1).mp T.2.2 e₁ e₂ hbad
      rcases eq_glue2Graph_of_contiguous T.2.1 htop hcontig with ⟨k, T₁, T₂, hT₁, hT₂, hEq⟩
      have hbad := T.2.2
      rw [hEq, badPairCount_glue2Graph] at hbad
      have h1 : badPairCount T₁ = 0 := by omega
      have h2 : badPairCount T₂ = 0 := by omega
      exact ⟨⟨k, ⟨T₁, hT₁, h1⟩, ⟨T₂, hT₂, h2⟩⟩, Subtype.ext hEq.symm⟩
  exact (Equiv.ofBijective fwd hbij).symm

/-- Exact Catalan count `|Ext0Tree n| = catalan n`. -/
theorem card_ext0Tree (n : ℕ) : Fintype.card (Ext0Tree n) = catalan n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [catalan_zero, Fintype.card_eq_one_iff]
      refine ⟨⟨⊥, by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨⟨fun a b => ?_⟩, ?_⟩
        · have hab : a = b := Fin.ext (by omega)
          subst hab; exact SimpleGraph.Reachable.refl _
        · have hemp : (⊥ : SimpleGraph (Fin 1)).edgeSet = ∅ := by
            ext e; refine Sym2.ind (fun u v => ?_) e; simp
          rw [hemp]; simp,
        by
          rw [badPairCount_eq_zero_iff]
          intro e₁ e₂ hbad
          exact hbad.1⟩, fun T => by
        apply Subtype.ext; ext a b
        have hab : a = b := Fin.ext (by omega)
        subst hab; simp⟩
    | succ m =>
      rw [Fintype.card_congr (ext0TreeSuccEquiv m), Fintype.card_sigma]
      simp_rw [Fintype.card_prod]
      have hterm : ∀ k : Fin (m + 1),
          Fintype.card (Ext0Tree k.1) * Fintype.card (Ext0Tree (m - k.1)) =
            catalan k.1 * catalan (m - k.1) := fun k => by
        rw [ih k.1 (by omega), ih (m - k.1) (by omega)]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun k => catalan k * catalan (m - k)),
        catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j) m]

end MO468966
end


-- === MO468966/Ext1Glue.lean ===
section
/-!
# Gluing Constructions for `Ext1Tree` (Cases 1b, 2a, 2b)

Defines the 3-part gluing `glue2aGraph` (for path `0 - (k+1) - last`) and the unified 4-part
gluing `glueQuadGraph` (parameterized by `useTop : Bool`, covering both Case 1b with edge
`(0, last)` and Case 2b with edge `(p + 1, r)`), together with their `IsTree`, exact
`badPairCount = 1`, and injectivity/component-recovery lemmas.
-/

namespace MO468966

/-- Four-tuple of `Ext0Tree`s whose indices sum to `m`, counting `catalan4 m`. -/
abbrev Quad0 (m : ℕ) :=
  Σ s : Fin (m + 1),
    (Σ a : Fin (s.1 + 1), Ext0Tree a.1 × Ext0Tree (s.1 - a.1)) ×
    (Σ c : Fin (m - s.1 + 1), Ext0Tree c.1 × Ext0Tree (m - s.1 - c.1))

lemma card_quad0 (m : ℕ) : Fintype.card (Quad0 m) = catalan4 m := by
  unfold Quad0 catalan4 catalan2
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_prod, card_ext0Tree]
  rw [Fin.sum_univ_eq_sum_range (fun s =>
    (∑ a : Fin (s + 1), catalan a.1 * catalan (s - a.1)) *
      (∑ c : Fin (m - s + 1), catalan c.1 * catalan (m - s - c.1)))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun a => catalan a * catalan (s - a)),
    Fin.sum_univ_eq_sum_range (fun c => catalan c * catalan (m - s - c))]

/-- Case 2a gluing: `[0, k]` (`T₀`), singleton `{k + 1}`, `[k + 2, n + 2]` (`T₂`),
joined by edges `(0, k + 1)` and `(k + 1, last)`. -/
def glue2aGraph {n : ℕ} (k : Fin (n + 1)) (T₀ : SimpleGraph (Fin (k.1 + 1)))
    (T₂ : SimpleGraph (Fin (n - k.1 + 1))) : SimpleGraph (Fin (n + 3)) where
  Adj u v :=
    (∃ (hu : u.1 ≤ k.1) (hv : v.1 ≤ k.1),
      T₀.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) ∨
    (∃ (hu : k.1 + 2 ≤ u.1) (hv : k.1 + 2 ≤ v.1),
      T₂.Adj ⟨u.1 - (k.1 + 2), by omega⟩ ⟨v.1 - (k.1 + 2), by omega⟩) ∨
    (u = 0 ∧ v = ⟨k.1 + 1, by omega⟩) ∨ (u = ⟨k.1 + 1, by omega⟩ ∧ v = 0) ∨
    (u = ⟨k.1 + 1, by omega⟩ ∧ v = Fin.last (n + 2)) ∨
    (u = Fin.last (n + 2) ∧ v = ⟨k.1 + 1, by omega⟩)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, h0⟩ | ⟨hu, hv, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hv, hu, h0.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, h2.symm⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, h0⟩ | ⟨_, _, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact T₀.loopless.irrefl _ h0
    · exact T₂.loopless.irrefl _ h2
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this; omega
    · have := congrArg Fin.val (h1.symm.trans h2); simp at this; omega⟩

lemma glue2aGraph_isTree {n : ℕ} (k : Fin (n + 1))
    {T₀ : SimpleGraph (Fin (k.1 + 1))} {T₂ : SimpleGraph (Fin (n - k.1 + 1))}
    (hT₀ : T₀.IsTree) (hT₂ : T₂.IsTree) :
    (glue2aGraph k T₀ T₂).IsTree := by
  classical
  let G := glue2aGraph k T₀ T₂
  let mid : Fin (n + 3) := ⟨k.1 + 1, by omega⟩
  have h0m : G.Adj 0 mid := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have hml : G.Adj mid (Fin.last (n + 2)) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  let f₀ : T₀ →g G :=
    { toFun := fun i => ⟨i.1, by omega⟩
      map_rel' := fun {a b} hab => Or.inl ⟨by dsimp; omega, by dsimp; omega, hab⟩ }
  let f₂ : T₂ →g G :=
    { toFun := fun i => ⟨k.1 + 2 + i.1, by omega⟩
      map_rel' := fun {a b} hab => Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by
        have ha : (⟨k.1 + 2 + a.1 - (k.1 + 2), by omega⟩ : Fin (n - k.1 + 1)) = a := Fin.ext (by dsimp; omega)
        have hb : (⟨k.1 + 2 + b.1 - (k.1 + 2), by omega⟩ : Fin (n - k.1 + 1)) = b := Fin.ext (by dsimp; omega)
        simpa [ha, hb] using hab⟩) }
  have hconn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    suffices hm : ∀ z : Fin (n + 3), G.Reachable mid z from (hm x).symm.trans (hm y)
    intro z
    by_cases hz0 : z.1 ≤ k.1
    · rcases hT₀.connected 0 ⟨z.1, by omega⟩ with ⟨w⟩
      have hw : G.Walk (f₀ 0) (f₀ ⟨z.1, by omega⟩) := w.map f₀
      have h0eq : f₀ 0 = (0 : Fin (n + 3)) := Fin.ext rfl
      have hzeq : f₀ ⟨z.1, by omega⟩ = z := Fin.ext rfl
      rw [h0eq, hzeq] at hw
      exact h0m.symm.reachable.trans ⟨hw⟩
    · by_cases hzm : z.1 = k.1 + 1
      · have : z = mid := Fin.ext hzm
        subst this; exact SimpleGraph.Reachable.refl _
      · rcases hT₂.connected (Fin.last (n - k.1)) ⟨z.1 - (k.1 + 2), by omega⟩ with ⟨w⟩
        have hw : G.Walk (f₂ (Fin.last (n - k.1))) (f₂ ⟨z.1 - (k.1 + 2), by omega⟩) := w.map f₂
        have hleq : f₂ (Fin.last (n - k.1)) = Fin.last (n + 2) :=
          Fin.ext (by change k.1 + 2 + (n - k.1) = n + 2; omega)
        have hzeq : f₂ ⟨z.1 - (k.1 + 2), by omega⟩ = z :=
          Fin.ext (by change k.1 + 2 + (z.1 - (k.1 + 2)) = z.1; omega)
        rw [hleq, hzeq] at hw
        exact hml.reachable.trans ⟨hw⟩
  have hcard_edges : G.edgeFinset.card = n + 2 := by
    have hf₀_val : ∀ i : Fin (k.1 + 1), (f₀ i).1 = i.1 := fun _ => rfl
    have hf₂_val : ∀ i : Fin (n - k.1 + 1), (f₂ i).1 = k.1 + 2 + i.1 := fun _ => rfl
    let e₀ : Sym2 (Fin (k.1 + 1)) → Sym2 (Fin (n + 3)) := Sym2.map f₀
    let e₂ : Sym2 (Fin (n - k.1 + 1)) → Sym2 (Fin (n + 3)) := Sym2.map f₂
    have he₀_inj : Function.Injective e₀ := Sym2.map.injective (fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; rw [hf₀_val, hf₀_val] at this; exact this))
    have he₂_inj : Function.Injective e₂ := Sym2.map.injective (fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; rw [hf₂_val, hf₂_val] at this; omega))
    let S₀ := T₀.edgeFinset.image e₀
    let S₂ := T₂.edgeFinset.image e₂
    let S_conn : Finset (Sym2 (Fin (n + 3))) := {s(0, mid), s(mid, Fin.last (n + 2))}
    have hconn_ne : s((0 : Fin (n + 3)), mid) ≠ s(mid, Fin.last (n + 2)) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h1; simp [mid] at this
      · have := congrArg Fin.val h1; simp at this
    have hdisj02 : Disjoint S₀ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx0 hx2
      rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
      revert h
      refine Sym2.ind (fun u₁ v₁ => Sym2.ind (fun u₂ v₂ h => ?_) b) a
      simp only [e₀, e₂, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h1; rw [hf₀_val, hf₂_val] at this; omega
      · have := congrArg Fin.val h1; rw [hf₀_val, hf₂_val] at this; omega
    have hdisj0c : Disjoint S₀ S_conn := by
      rw [Finset.disjoint_left]
      intro x hx0 hxc
      rcases Finset.mem_image.mp hx0 with ⟨a, _, rfl⟩
      simp only [S_conn, Finset.mem_insert, Finset.mem_singleton] at hxc
      revert hxc
      refine Sym2.ind (fun u₁ v₁ hxc => ?_) a
      rcases hxc with h | h
      · simp only [e₀, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h2; rw [hf₀_val] at this; dsimp [mid] at this; omega
        · have := congrArg Fin.val h1; rw [hf₀_val] at this; dsimp [mid] at this; omega
      · simp only [e₀, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val h1; rw [hf₀_val] at this; dsimp [mid] at this; omega
        · have := congrArg Fin.val h2; rw [hf₀_val] at this; dsimp [mid] at this; omega
    have hdisj2c : Disjoint S₂ S_conn := by
      rw [Finset.disjoint_left]
      intro x hx2 hxc
      rcases Finset.mem_image.mp hx2 with ⟨b, _, rfl⟩
      simp only [S_conn, Finset.mem_insert, Finset.mem_singleton] at hxc
      revert hxc
      refine Sym2.ind (fun u₂ v₂ hxc => ?_) b
      rcases hxc with h | h
      · simp only [e₂, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h2; rw [hf₂_val] at this; dsimp [mid] at this; omega
        · have := congrArg Fin.val h1; rw [hf₂_val] at this; dsimp [mid] at this; omega
      · simp only [e₂, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val h1; rw [hf₂_val] at this; dsimp [mid] at this; omega
        · have := congrArg Fin.val h2; rw [hf₂_val] at this; dsimp [mid] at this; omega
    have hunion : G.edgeFinset = (S₀ ∪ S₂) ∪ S_conn := by
      ext e
      refine Sym2.ind (fun u v => ?_) e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        S₀, S₂, S_conn, G, glue2aGraph]
      constructor
      · rintro (⟨hu, hv, h0⟩ | ⟨hu, hv, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · left; left
          refine ⟨s(⟨u.1, by omega⟩, ⟨v.1, by omega⟩), SimpleGraph.mem_edgeFinset.mpr h0, ?_⟩
          simp only [e₀, Sym2.map_mk]
          congr 1
        · left; right
          refine ⟨s(⟨u.1 - (k.1 + 2), by omega⟩, ⟨v.1 - (k.1 + 2), by omega⟩),
            SimpleGraph.mem_edgeFinset.mpr h2, ?_⟩
          simp only [e₂, Sym2.map_mk]
          congr 1 <;> exact Fin.ext (by rw [hf₂_val]; dsimp; omega)
        · right; left; rfl
        · right; left; exact Sym2.eq_swap
        · right; right; rfl
        · right; right; exact Sym2.eq_swap
      · rintro ((⟨a, ha, h⟩ | ⟨b, hb, h⟩) | (h | h))
        · revert ha h
          refine Sym2.ind (fun u₁ v₁ ha h => ?_) a
          rw [SimpleGraph.mem_edgeFinset] at ha
          simp only [e₀, Sym2.map_mk, Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨by rw [hf₀_val]; omega, by rw [hf₀_val]; omega, ha⟩
          · exact Or.inl ⟨by rw [hf₀_val]; omega, by rw [hf₀_val]; omega, ha.symm⟩
        · revert hb h
          refine Sym2.ind (fun u₂ v₂ hb h => ?_) b
          rw [SimpleGraph.mem_edgeFinset] at hb
          simp only [e₂, Sym2.map_mk, Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine Or.inr (Or.inl ⟨by rw [hf₂_val]; omega, by rw [hf₂_val]; omega, ?_⟩)
            have hu : (⟨(f₂ u₂).1 - (k.1 + 2), by rw [hf₂_val]; omega⟩ : Fin (n - k.1 + 1)) = u₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            have hv : (⟨(f₂ v₂).1 - (k.1 + 2), by rw [hf₂_val]; omega⟩ : Fin (n - k.1 + 1)) = v₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            simpa [hu, hv] using hb
          · refine Or.inr (Or.inl ⟨by rw [hf₂_val]; omega, by rw [hf₂_val]; omega, ?_⟩)
            have hu : (⟨(f₂ u₂).1 - (k.1 + 2), by rw [hf₂_val]; omega⟩ : Fin (n - k.1 + 1)) = u₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            have hv : (⟨(f₂ v₂).1 - (k.1 + 2), by rw [hf₂_val]; omega⟩ : Fin (n - k.1 + 1)) = v₂ :=
              Fin.ext (by dsimp; rw [hf₂_val]; omega)
            simpa [hu, hv] using hb.symm
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj0c, hdisj2c⟩),
      Finset.card_union_of_disjoint hdisj02, Finset.card_image_of_injective _ he₀_inj,
      Finset.card_image_of_injective _ he₂_inj, Finset.card_pair hconn_ne]
    have hc0 := hT₀.card_edgeFinset
    have hc2 := hT₂.card_edgeFinset
    rw [Fintype.card_fin] at hc0 hc2
    omega
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_nat : Nat.card ↑G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr
      { toFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
        invFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (Fintype.card_coe _)
  rw [hcard_nat, hcard_edges, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma glue2aGraph_unique_badPair {n : ℕ} (k : Fin (n + 1))
    {T₀ : SimpleGraph (Fin (k.1 + 1))} {T₂ : SimpleGraph (Fin (n - k.1 + 1))}
    (hb₀ : badPairCount T₀ = 0) (hb₂ : badPairCount T₂ = 0) :
    let mid : Fin (n + 3) := ⟨k.1 + 1, by omega⟩
    let p₀ : OrdEdge (n + 2) × OrdEdge (n + 2) :=
      (⟨(0, mid), by change 0 < k.1 + 1; omega⟩,
       ⟨(mid, Fin.last (n + 2)), by change k.1 + 1 < n + 2; omega⟩)
    ∀ p : OrdEdge (n + 2) × OrdEdge (n + 2), isBadPair (glue2aGraph k T₀ T₂) p.1 p.2 ↔ p = p₀ := by
  intro mid p₀ p
  rcases p with ⟨e₁, e₂⟩
  dsimp only
  constructor
  · rintro ⟨h1, h2, hlt1, hle2, hlt3⟩
    have h1lt : e₁.1.1.1 < e₁.1.2.1 := e₁.2
    have h2lt : e₂.1.1.1 < e₂.1.2.1 := e₂.2
    have hac : e₁.1.1.1 < e₂.1.1.1 := hlt1
    have hcb : e₂.1.1.1 ≤ e₁.1.2.1 := hle2
    have hbd : e₁.1.2.1 < e₂.1.2.1 := hlt3
    rcases h1 with ⟨ha1, hb1, hT0_1⟩ | ⟨ha1, hb1, hT2_1⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · rcases h2 with ⟨hc2, hd2, hT0_2⟩ | ⟨hc2, hd2, _⟩ | ⟨h2a, _⟩ | ⟨_, h2b⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exfalso
        exact (badPairCount_eq_zero_iff T₀).mp hb₀
          ⟨(⟨e₁.1.1.1, by omega⟩, ⟨e₁.1.2.1, by omega⟩), h1lt⟩
          ⟨(⟨e₂.1.1.1, by omega⟩, ⟨e₂.1.2.1, by omega⟩), h2lt⟩
          ⟨hT0_1, hT0_2, hac, hcb, hbd⟩
      · omega
      · have : e₂.1.1.1 = 0 := congrArg Fin.val h2a; omega
      · have : e₂.1.2.1 = 0 := congrArg Fin.val h2b; omega
      · have : e₂.1.1.1 = k.1 + 1 := congrArg Fin.val h2a; omega
      · have : e₂.1.1.1 = n + 2 := congrArg Fin.val h2a; omega
    · rcases h2 with ⟨hc2, hd2, _⟩ | ⟨hc2, hd2, hT2_2⟩ | ⟨h2a, _⟩ | ⟨_, h2b⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · omega
      · exfalso
        exact (badPairCount_eq_zero_iff T₂).mp hb₂
          ⟨(⟨e₁.1.1.1 - (k.1 + 2), by omega⟩, ⟨e₁.1.2.1 - (k.1 + 2), by omega⟩), by
            change e₁.1.1.1 - (k.1 + 2) < e₁.1.2.1 - (k.1 + 2); omega⟩
          ⟨(⟨e₂.1.1.1 - (k.1 + 2), by omega⟩, ⟨e₂.1.2.1 - (k.1 + 2), by omega⟩), by
            change e₂.1.1.1 - (k.1 + 2) < e₂.1.2.1 - (k.1 + 2); omega⟩
          ⟨hT2_1, hT2_2, by change e₁.1.1.1 - (k.1 + 2) < e₂.1.1.1 - (k.1 + 2); omega,
            by change e₂.1.1.1 - (k.1 + 2) ≤ e₁.1.2.1 - (k.1 + 2); omega,
            by change e₁.1.2.1 - (k.1 + 2) < e₂.1.2.1 - (k.1 + 2); omega⟩
      · have : e₂.1.1.1 = 0 := congrArg Fin.val h2a; omega
      · have : e₂.1.2.1 = 0 := congrArg Fin.val h2b; omega
      · have : e₂.1.1.1 = k.1 + 1 := congrArg Fin.val h2a; omega
      · have : e₂.1.1.1 = n + 2 := congrArg Fin.val h2a; omega
    · have h1b' : e₁.1.2.1 = k.1 + 1 := congrArg Fin.val h1b
      rcases h2 with ⟨_, hd2, _⟩ | ⟨hc2, _, _⟩ | ⟨h2a, _⟩ | ⟨_, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, _⟩
      · omega
      · omega
      · have : e₂.1.1.1 = 0 := congrArg Fin.val h2a; omega
      · have : e₂.1.2.1 = 0 := congrArg Fin.val h2b; omega
      · exact Prod.ext (Subtype.ext (Prod.ext h1a h1b)) (Subtype.ext (Prod.ext h2a h2b))
      · have : e₂.1.1.1 = n + 2 := congrArg Fin.val h2a; omega
    · have : e₁.1.2.1 = 0 := congrArg Fin.val h1b; omega
    · have : e₁.1.2.1 = n + 2 := congrArg Fin.val h1b; omega
    · have : e₁.1.1.1 = n + 2 := congrArg Fin.val h1a; omega
  · intro hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    refine ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_, ?_, ?_⟩
    · change 0 < k.1 + 1; omega
    · exact le_rfl
    · change k.1 + 1 < n + 2; omega

lemma badPairCount_glue2aGraph {n : ℕ} (k : Fin (n + 1))
    {T₀ : SimpleGraph (Fin (k.1 + 1))} {T₂ : SimpleGraph (Fin (n - k.1 + 1))}
    (hb₀ : badPairCount T₀ = 0) (hb₂ : badPairCount T₂ = 0) :
    badPairCount (glue2aGraph k T₀ T₂) = 1 := by
  rw [badPairCount_eq_one_iff]
  let mid : Fin (n + 3) := ⟨k.1 + 1, by omega⟩
  let p₀ : OrdEdge (n + 2) × OrdEdge (n + 2) :=
    (⟨(0, mid), by change 0 < k.1 + 1; omega⟩,
     ⟨(mid, Fin.last (n + 2)), by change k.1 + 1 < n + 2; omega⟩)
  refine ⟨p₀, (glue2aGraph_unique_badPair k hb₀ hb₂ p₀).mpr rfl,
    fun p hp => (glue2aGraph_unique_badPair k hb₀ hb₂ p).mp hp⟩

/-- Unified 4-interval gluing on `Fin (m + 4)` for Case 1b (`useTop = true`, edge `(0, last)`)
and Case 2b (`useTop = false`, edge `(p + 1, r)`).
Intervals: `I₀ = [0, a]`, `I₁ = [a + 1, s + 1]`, `I₂ = [s + 2, s + 2 + c]`,
`I₃ = [s + 3 + c, m + 3]`. -/
def glueQuadGraph {m : ℕ} (useTop : Bool)
    (s : Fin (m + 1)) (a : Fin (s.1 + 1)) (c : Fin (m - s.1 + 1))
    (T₀ : SimpleGraph (Fin (a.1 + 1)))
    (T₁ : SimpleGraph (Fin (s.1 - a.1 + 1)))
    (T₂ : SimpleGraph (Fin (c.1 + 1)))
    (T₃ : SimpleGraph (Fin (m - s.1 - c.1 + 1))) : SimpleGraph (Fin (m + 4)) where
  Adj u v :=
    let p := a.1
    let q := s.1 + 1
    let r := s.1 + 2 + c.1
    (∃ (hu : u.1 ≤ p) (hv : v.1 ≤ p),
      T₀.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) ∨
    (∃ (hu : p + 1 ≤ u.1 ∧ u.1 ≤ q) (hv : p + 1 ≤ v.1 ∧ v.1 ≤ q),
      T₁.Adj ⟨u.1 - (p + 1), by omega⟩ ⟨v.1 - (p + 1), by omega⟩) ∨
    (∃ (hu : q + 1 ≤ u.1 ∧ u.1 ≤ r) (hv : q + 1 ≤ v.1 ∧ v.1 ≤ r),
      T₂.Adj ⟨u.1 - (q + 1), by omega⟩ ⟨v.1 - (q + 1), by omega⟩) ∨
    (∃ (hu : r + 1 ≤ u.1) (hv : r + 1 ≤ v.1),
      T₃.Adj ⟨u.1 - (r + 1), by omega⟩ ⟨v.1 - (r + 1), by omega⟩) ∨
    (u = 0 ∧ v = ⟨r, by omega⟩) ∨ (u = ⟨r, by omega⟩ ∧ v = 0) ∨
    (u = ⟨p + 1, by omega⟩ ∧ v = Fin.last (m + 3)) ∨ (u = Fin.last (m + 3) ∧ v = ⟨p + 1, by omega⟩) ∨
    if useTop then
      (u = 0 ∧ v = Fin.last (m + 3)) ∨ (u = Fin.last (m + 3) ∧ v = 0)
    else
      (u = ⟨p + 1, by omega⟩ ∧ v = ⟨r, by omega⟩) ∨ (u = ⟨r, by omega⟩ ∧ v = ⟨p + 1, by omega⟩)
  symm := ⟨fun u v h => by
    rcases h with ⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨hu, hv, h3⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hlast
    · exact Or.inl ⟨hv, hu, h0.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, h1.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hv, hu, h2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, hu, h3.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    · right; right; right; right; right; right; right; right
      cases useTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast ⊢
      · rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, h0⟩ | ⟨_, _, h1⟩ | ⟨_, _, h2⟩ | ⟨_, _, h3⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hlast
    · exact T₀.loopless.irrefl _ h0
    · exact T₁.loopless.irrefl _ h1
    · exact T₂.loopless.irrefl _ h2
    · exact T₃.loopless.irrefl _ h3
    · have := congrArg Fin.val (h1.symm.trans h2); simp only [Fin.val_zero] at this; omega
    · have := congrArg Fin.val (h1.symm.trans h2); simp only [Fin.val_zero] at this; omega
    · have := congrArg Fin.val (h1.symm.trans h2); simp only [Fin.val_last] at this; omega
    · have := congrArg Fin.val (h1.symm.trans h2); simp only [Fin.val_last] at this; omega
    · cases useTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrArg Fin.val (h1.symm.trans h2); dsimp at this; omega)
      · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have := congrArg Fin.val (h1.symm.trans h2); simp only [Fin.val_zero, Fin.val_last] at this; omega)⟩

private lemma glueQuadGraph_card_edgeFinset {m : ℕ} (useTop : Bool)
    (s : Fin (m + 1)) (a : Fin (s.1 + 1)) (c : Fin (m - s.1 + 1))
    {T₀ : SimpleGraph (Fin (a.1 + 1))}
    {T₁ : SimpleGraph (Fin (s.1 - a.1 + 1))}
    {T₂ : SimpleGraph (Fin (c.1 + 1))}
    {T₃ : SimpleGraph (Fin (m - s.1 - c.1 + 1))}
    (hT₀ : T₀.IsTree) (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hT₃ : T₃.IsTree) :
    letI := Classical.decRel (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).Adj
    (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).edgeFinset.card = m + 3 := by
  classical
  let G := glueQuadGraph useTop s a c T₀ T₁ T₂ T₃
  let g₀ : Fin (a.1 + 1) → Fin (m + 4) := fun i => ⟨i.1, by omega⟩
  let g₁ : Fin (s.1 - a.1 + 1) → Fin (m + 4) := fun i => ⟨a.1 + 1 + i.1, by omega⟩
  let g₂ : Fin (c.1 + 1) → Fin (m + 4) := fun i => ⟨s.1 + 2 + i.1, by omega⟩
  let g₃ : Fin (m - s.1 - c.1 + 1) → Fin (m + 4) := fun i => ⟨s.1 + 3 + c.1 + i.1, by omega⟩
  let e₀ := Sym2.map g₀
  let e₁ := Sym2.map g₁
  let e₂ := Sym2.map g₂
  let e₃ := Sym2.map g₃
  have he₀ : Function.Injective e₀ := Sym2.map.injective (fun x y h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [g₀] at hv; exact hv))
  have he₁ : Function.Injective e₁ := Sym2.map.injective (fun x y h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [g₁] at hv; omega))
  have he₂ : Function.Injective e₂ := Sym2.map.injective (fun x y h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [g₂] at hv; omega))
  have he₃ : Function.Injective e₃ := Sym2.map.injective (fun x y h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [g₃] at hv; omega))
  let S₀ := T₀.edgeFinset.image e₀
  let S₁ := T₁.edgeFinset.image e₁
  let S₂ := T₂.edgeFinset.image e₂
  let S₃ := T₃.edgeFinset.image e₃
  let v0 : Fin (m + 4) := 0
  let vp1 : Fin (m + 4) := ⟨a.1 + 1, by omega⟩
  let vr : Fin (m + 4) := ⟨s.1 + 2 + c.1, by omega⟩
  let vlast : Fin (m + 4) := Fin.last (m + 3)
  let eExtra : Sym2 (Fin (m + 4)) := if useTop then s(v0, vlast) else s(vp1, vr)
  let Sc : Finset (Sym2 (Fin (m + 4))) := {s(v0, vr), s(vp1, vlast), eExtra}
  have hmem_S₀ : ∀ u v : Fin (m + 4), s(u, v) ∈ S₀ → u.1 ≤ a.1 ∧ v.1 ≤ a.1 := by
    intro u v h; rcases Finset.mem_image.mp h with ⟨e, _, he⟩
    revert he; refine Sym2.ind (fun x y he => ?_) e
    simp only [e₀, Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp [g₀] at hv1 hv2; omega)
  have hmem_S₁ : ∀ u v : Fin (m + 4), s(u, v) ∈ S₁ →
      a.1 + 1 ≤ u.1 ∧ u.1 ≤ s.1 + 1 ∧ a.1 + 1 ≤ v.1 ∧ v.1 ≤ s.1 + 1 := by
    intro u v h; rcases Finset.mem_image.mp h with ⟨e, _, he⟩
    revert he; refine Sym2.ind (fun x y he => ?_) e
    simp only [e₁, Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp [g₁] at hv1 hv2; omega)
  have hmem_S₂ : ∀ u v : Fin (m + 4), s(u, v) ∈ S₂ →
      s.1 + 2 ≤ u.1 ∧ u.1 ≤ s.1 + 2 + c.1 ∧ s.1 + 2 ≤ v.1 ∧ v.1 ≤ s.1 + 2 + c.1 := by
    intro u v h; rcases Finset.mem_image.mp h with ⟨e, _, he⟩
    revert he; refine Sym2.ind (fun x y he => ?_) e
    simp only [e₂, Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp [g₂] at hv1 hv2; omega)
  have hmem_S₃ : ∀ u v : Fin (m + 4), s(u, v) ∈ S₃ →
      s.1 + 3 + c.1 ≤ u.1 ∧ s.1 + 3 + c.1 ≤ v.1 := by
    intro u v h; rcases Finset.mem_image.mp h with ⟨e, _, he⟩
    revert he; refine Sym2.ind (fun x y he => ?_) e
    simp only [e₃, Sym2.map_mk, Sym2.eq_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp [g₃] at hv1 hv2; omega)
  have hmem_Sc : ∀ u v : Fin (m + 4), s(u, v) ∈ Sc →
      (u.1 ≤ a.1 ∧ s.1 + 2 + c.1 ≤ v.1) ∨ (s.1 + 2 + c.1 ≤ u.1 ∧ v.1 ≤ a.1) ∨
      (a.1 + 1 ≤ u.1 ∧ u.1 ≤ s.1 + 1 ∧ s.1 + 2 + c.1 ≤ v.1) ∨
      (s.1 + 2 + c.1 ≤ u.1 ∧ a.1 + 1 ≤ v.1 ∧ v.1 ≤ s.1 + 1) := by
    intro u v h
    simp only [Sc, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨Nat.zero_le _, le_rfl⟩
      · right; left; exact ⟨le_rfl, Nat.zero_le _⟩
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; right; left; exact ⟨le_rfl, by dsimp [vp1]; omega, by dsimp [vlast]; omega⟩
      · right; right; right; exact ⟨by dsimp [vlast]; omega, le_rfl, by dsimp [vp1]; omega⟩
    · cases useTop <;> simp only [eExtra, Bool.false_eq_true, ↓reduceIte] at h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; right; left; exact ⟨le_rfl, by dsimp [vp1]; omega, le_rfl⟩
        · right; right; right; exact ⟨le_rfl, le_rfl, by dsimp [vp1]; omega⟩
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; exact ⟨Nat.zero_le _, by dsimp [vlast]; omega⟩
        · right; left; exact ⟨by dsimp [vlast]; omega, Nat.zero_le _⟩
  have hcard_Sc : Sc.card = 3 := by
    have h0v : (0 : Fin (m + 4)).1 = 0 := rfl
    have hlv : (Fin.last (m + 3)).1 = m + 3 := rfl
    have hne1 : s(v0, vr) ≠ s(vp1, vlast) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hv := congrArg Fin.val h1; simp only [v0, vp1, h0v] at hv; omega
      · have hv := congrArg Fin.val h1; simp only [v0, vlast, h0v, hlv] at hv; omega
    have hne2 : s(v0, vr) ≠ eExtra := by
      cases useTop <;> simp only [eExtra, Bool.false_eq_true, ↓reduceIte] <;>
      · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2;
           simp only [v0, vp1, vr, vlast, h0v, hlv] at hv1 hv2; omega)
    have hne3 : s(vp1, vlast) ≠ eExtra := by
      cases useTop <;> simp only [eExtra, Bool.false_eq_true, ↓reduceIte] <;>
      · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2;
           simp only [v0, vp1, vr, vlast, h0v, hlv] at hv1 hv2; omega)
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]
    simp [hne1, hne2]
  have hdisj : Disjoint S₀ S₁ ∧ Disjoint (S₀ ∪ S₁) S₂ ∧ Disjoint (S₀ ∪ S₁ ∪ S₂) S₃ ∧
      Disjoint (S₀ ∪ S₁ ∪ S₂ ∪ S₃) Sc := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro e h0 h1; revert h0 h1; refine Sym2.ind (fun u v h0 h1 => ?_) e
      have := hmem_S₀ u v h0; have := hmem_S₁ u v h1; omega
    · rw [Finset.disjoint_left]; intro e h01 h2; revert h01 h2; refine Sym2.ind (fun u v h01 h2 => ?_) e
      have := hmem_S₂ u v h2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := hmem_S₀ u v h0; omega
      · have := hmem_S₁ u v h1; omega
    · rw [Finset.disjoint_left]; intro e h012 h3; revert h012 h3; refine Sym2.ind (fun u v h012 h3 => ?_) e
      have := hmem_S₃ u v h3
      rcases Finset.mem_union.mp h012 with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · have := hmem_S₀ u v h0; omega
        · have := hmem_S₁ u v h1; omega
      · have := hmem_S₂ u v h2; omega
    · rw [Finset.disjoint_left]; intro e h0123 hc; revert h0123 hc; refine Sym2.ind (fun u v h0123 hc => ?_) e
      have hc' := hmem_Sc u v hc
      rcases Finset.mem_union.mp h0123 with h012 | h3
      · rcases Finset.mem_union.mp h012 with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · have := hmem_S₀ u v h0; omega
          · have := hmem_S₁ u v h1; omega
        · have := hmem_S₂ u v h2; omega
      · have := hmem_S₃ u v h3; omega
  have hunion : G.edgeFinset = (((S₀ ∪ S₁) ∪ S₂) ∪ S₃) ∪ Sc := by
    ext e
    refine Sym2.ind (fun u v => ?_) e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      S₀, S₁, S₂, S₃, Sc]
    constructor
    · intro huv
      rcases huv with ⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨hu, hv, h3⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hlast
      · left; left; left; left
        exact ⟨s(⟨u.1, by omega⟩, ⟨v.1, by omega⟩), SimpleGraph.mem_edgeFinset.mpr h0, rfl⟩
      · left; left; left; right
        refine ⟨s(⟨u.1 - (a.1 + 1), by omega⟩, ⟨v.1 - (a.1 + 1), by omega⟩),
          SimpleGraph.mem_edgeFinset.mpr h1, ?_⟩
        simp only [e₁, Sym2.map_mk]
        congr 1 <;> exact Fin.ext (by dsimp [g₁]; omega)
      · left; left; right
        refine ⟨s(⟨u.1 - (s.1 + 2), by omega⟩, ⟨v.1 - (s.1 + 2), by omega⟩),
          SimpleGraph.mem_edgeFinset.mpr h2, ?_⟩
        simp only [e₂, Sym2.map_mk]
        congr 1 <;> exact Fin.ext (by dsimp [g₂]; omega)
      · left; right
        refine ⟨s(⟨u.1 - (s.1 + 2 + c.1 + 1), by omega⟩, ⟨v.1 - (s.1 + 2 + c.1 + 1), by omega⟩),
          SimpleGraph.mem_edgeFinset.mpr h3, ?_⟩
        simp only [e₃, Sym2.map_mk]
        congr 1 <;> exact Fin.ext (by dsimp [g₃]; omega)
      · right; left; rfl
      · right; left; exact Sym2.eq_swap
      · right; right; left; rfl
      · right; right; left; exact Sym2.eq_swap
      · right; right; right
        cases useTop <;> simp only [eExtra, Bool.false_eq_true, ↓reduceIte] at hlast ⊢
        · rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        · rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
    · rintro ((((⟨x, hx, h⟩ | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | (h | h | h))
      · revert hx h; refine Sym2.ind (fun x₁ x₂ hx h => ?_) x
        rw [SimpleGraph.mem_edgeFinset] at hx
        simp only [e₀, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨by dsimp [g₀]; omega, by dsimp [g₀]; omega, hx⟩
        · exact Or.inl ⟨by dsimp [g₀]; omega, by dsimp [g₀]; omega, hx.symm⟩
      · revert hx h; refine Sym2.ind (fun x₁ x₂ hx h => ?_) x
        rw [SimpleGraph.mem_edgeFinset] at hx
        simp only [e₁, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Or.inr (Or.inl ⟨⟨by dsimp [g₁]; omega, by dsimp [g₁]; omega⟩,
            ⟨by dsimp [g₁]; omega, by dsimp [g₁]; omega⟩, ?_⟩)
          have h1 : (⟨(g₁ x₁).1 - (a.1 + 1), by dsimp [g₁]; omega⟩ : Fin (s.1 - a.1 + 1)) = x₁ := Fin.ext (by dsimp [g₁]; omega)
          have h2 : (⟨(g₁ x₂).1 - (a.1 + 1), by dsimp [g₁]; omega⟩ : Fin (s.1 - a.1 + 1)) = x₂ := Fin.ext (by dsimp [g₁]; omega)
          change T₁.Adj ⟨(g₁ x₁).1 - (a.1 + 1), _⟩ ⟨(g₁ x₂).1 - (a.1 + 1), _⟩
          rw [h1, h2]; exact hx
        · refine Or.inr (Or.inl ⟨⟨by dsimp [g₁]; omega, by dsimp [g₁]; omega⟩,
            ⟨by dsimp [g₁]; omega, by dsimp [g₁]; omega⟩, ?_⟩)
          have h1 : (⟨(g₁ x₁).1 - (a.1 + 1), by dsimp [g₁]; omega⟩ : Fin (s.1 - a.1 + 1)) = x₁ := Fin.ext (by dsimp [g₁]; omega)
          have h2 : (⟨(g₁ x₂).1 - (a.1 + 1), by dsimp [g₁]; omega⟩ : Fin (s.1 - a.1 + 1)) = x₂ := Fin.ext (by dsimp [g₁]; omega)
          change T₁.Adj ⟨(g₁ x₂).1 - (a.1 + 1), _⟩ ⟨(g₁ x₁).1 - (a.1 + 1), _⟩
          rw [h1, h2]; exact hx.symm
      · revert hx h; refine Sym2.ind (fun x₁ x₂ hx h => ?_) x
        rw [SimpleGraph.mem_edgeFinset] at hx
        simp only [e₂, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Or.inr (Or.inr (Or.inl ⟨⟨by dsimp [g₂]; omega, by dsimp [g₂]; omega⟩,
            ⟨by dsimp [g₂]; omega, by dsimp [g₂]; omega⟩, ?_⟩))
          have h1 : (⟨(g₂ x₁).1 - (s.1 + 2), by dsimp [g₂]; omega⟩ : Fin (c.1 + 1)) = x₁ := Fin.ext (by dsimp [g₂]; omega)
          have h2 : (⟨(g₂ x₂).1 - (s.1 + 2), by dsimp [g₂]; omega⟩ : Fin (c.1 + 1)) = x₂ := Fin.ext (by dsimp [g₂]; omega)
          change T₂.Adj ⟨(g₂ x₁).1 - (s.1 + 2), _⟩ ⟨(g₂ x₂).1 - (s.1 + 2), _⟩
          rw [h1, h2]; exact hx
        · refine Or.inr (Or.inr (Or.inl ⟨⟨by dsimp [g₂]; omega, by dsimp [g₂]; omega⟩,
            ⟨by dsimp [g₂]; omega, by dsimp [g₂]; omega⟩, ?_⟩))
          have h1 : (⟨(g₂ x₁).1 - (s.1 + 2), by dsimp [g₂]; omega⟩ : Fin (c.1 + 1)) = x₁ := Fin.ext (by dsimp [g₂]; omega)
          have h2 : (⟨(g₂ x₂).1 - (s.1 + 2), by dsimp [g₂]; omega⟩ : Fin (c.1 + 1)) = x₂ := Fin.ext (by dsimp [g₂]; omega)
          change T₂.Adj ⟨(g₂ x₂).1 - (s.1 + 2), _⟩ ⟨(g₂ x₁).1 - (s.1 + 2), _⟩
          rw [h1, h2]; exact hx.symm
      · revert hx h; refine Sym2.ind (fun x₁ x₂ hx h => ?_) x
        rw [SimpleGraph.mem_edgeFinset] at hx
        simp only [e₃, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [g₃]; omega, by dsimp [g₃]; omega, ?_⟩)))
          have h1 : (⟨(g₃ x₁).1 - (s.1 + 2 + c.1 + 1), by dsimp [g₃]; omega⟩ : Fin (m - s.1 - c.1 + 1)) = x₁ := Fin.ext (by dsimp [g₃]; omega)
          have h2 : (⟨(g₃ x₂).1 - (s.1 + 2 + c.1 + 1), by dsimp [g₃]; omega⟩ : Fin (m - s.1 - c.1 + 1)) = x₂ := Fin.ext (by dsimp [g₃]; omega)
          change T₃.Adj ⟨(g₃ x₁).1 - (s.1 + 2 + c.1 + 1), _⟩ ⟨(g₃ x₂).1 - (s.1 + 2 + c.1 + 1), _⟩
          rw [h1, h2]; exact hx
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [g₃]; omega, by dsimp [g₃]; omega, ?_⟩)))
          have h1 : (⟨(g₃ x₁).1 - (s.1 + 2 + c.1 + 1), by dsimp [g₃]; omega⟩ : Fin (m - s.1 - c.1 + 1)) = x₁ := Fin.ext (by dsimp [g₃]; omega)
          have h2 : (⟨(g₃ x₂).1 - (s.1 + 2 + c.1 + 1), by dsimp [g₃]; omega⟩ : Fin (m - s.1 - c.1 + 1)) = x₂ := Fin.ext (by dsimp [g₃]; omega)
          change T₃.Adj ⟨(g₃ x₂).1 - (s.1 + 2 + c.1 + 1), _⟩ ⟨(g₃ x₁).1 - (s.1 + 2 + c.1 + 1), _⟩
          rw [h1, h2]; exact hx.symm
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
      · right; right; right; right; right; right; right; right
        cases useTop <;> simp only [eExtra, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
  rw [show (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).edgeFinset = G.edgeFinset from rfl,
    hunion,
    Finset.card_union_of_disjoint hdisj.2.2.2,
    Finset.card_union_of_disjoint hdisj.2.2.1,
    Finset.card_union_of_disjoint hdisj.2.1,
    Finset.card_union_of_disjoint hdisj.1,
    Finset.card_image_of_injective _ he₀,
    Finset.card_image_of_injective _ he₁,
    Finset.card_image_of_injective _ he₂,
    Finset.card_image_of_injective _ he₃,
    hcard_Sc]
  have hc0 := hT₀.card_edgeFinset
  have hc1 := hT₁.card_edgeFinset
  have hc2 := hT₂.card_edgeFinset
  have hc3 := hT₃.card_edgeFinset
  rw [Fintype.card_fin] at hc0 hc1 hc2 hc3
  omega

lemma glueQuadGraph_isTree {m : ℕ} (useTop : Bool)
    (s : Fin (m + 1)) (a : Fin (s.1 + 1)) (c : Fin (m - s.1 + 1))
    {T₀ : SimpleGraph (Fin (a.1 + 1))}
    {T₁ : SimpleGraph (Fin (s.1 - a.1 + 1))}
    {T₂ : SimpleGraph (Fin (c.1 + 1))}
    {T₃ : SimpleGraph (Fin (m - s.1 - c.1 + 1))}
    (hT₀ : T₀.IsTree) (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (hT₃ : T₃.IsTree) :
    (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).IsTree := by
  classical
  let G := glueQuadGraph useTop s a c T₀ T₁ T₂ T₃
  let p := a.1
  let q := s.1 + 1
  let r := s.1 + 2 + c.1
  let v0 : Fin (m + 4) := 0
  let vp1 : Fin (m + 4) := ⟨p + 1, by omega⟩
  let vr : Fin (m + 4) := ⟨r, by omega⟩
  let vlast : Fin (m + 4) := Fin.last (m + 3)
  have h0r : G.Adj v0 vr := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  have hp1l : G.Adj vp1 vlast := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  have hbridge : G.Reachable v0 vp1 ∧ G.Reachable v0 vr ∧ G.Reachable v0 vlast := by
    cases useTop
    · have hp1r : G.Adj vp1 vr := by
        right; right; right; right; right; right; right; right
        simp [vp1, vr, p, r]
      exact ⟨h0r.reachable.trans hp1r.symm.reachable, h0r.reachable,
        h0r.reachable.trans (hp1r.symm.reachable.trans hp1l.reachable)⟩
    · have h0l : G.Adj v0 vlast := by
        right; right; right; right; right; right; right; right
        simp [v0, vlast]
      exact ⟨h0l.reachable.trans hp1l.symm.reachable, h0r.reachable, h0l.reachable⟩
  let f₀ : T₀ →g G :=
    { toFun := fun i => ⟨i.1, by omega⟩
      map_rel' := fun {x y} h => Or.inl ⟨by dsimp; omega, by dsimp; omega, h⟩ }
  let f₁ : T₁ →g G :=
    { toFun := fun i => ⟨p + 1 + i.1, by omega⟩
      map_rel' := fun {x y} h => Or.inr (Or.inl ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by
        have hx : (⟨p + 1 + x.1 - (a.1 + 1), by omega⟩ : Fin (s.1 - a.1 + 1)) = x := Fin.ext (by dsimp [p]; omega)
        have hy : (⟨p + 1 + y.1 - (a.1 + 1), by omega⟩ : Fin (s.1 - a.1 + 1)) = y := Fin.ext (by dsimp [p]; omega)
        change T₁.Adj ⟨p + 1 + x.1 - (a.1 + 1), _⟩ ⟨p + 1 + y.1 - (a.1 + 1), _⟩
        rw [hx, hy]; exact h⟩) }
  let f₂ : T₂ →g G :=
    { toFun := fun i => ⟨q + 1 + i.1, by omega⟩
      map_rel' := fun {x y} h => Or.inr (Or.inr (Or.inl ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by
        have hx : (⟨q + 1 + x.1 - (s.1 + 1 + 1), by omega⟩ : Fin (c.1 + 1)) = x := Fin.ext (by dsimp [q]; omega)
        have hy : (⟨q + 1 + y.1 - (s.1 + 1 + 1), by omega⟩ : Fin (c.1 + 1)) = y := Fin.ext (by dsimp [q]; omega)
        change T₂.Adj ⟨q + 1 + x.1 - (s.1 + 1 + 1), _⟩ ⟨q + 1 + y.1 - (s.1 + 1 + 1), _⟩
        rw [hx, hy]; exact h⟩)) }
  let f₃ : T₃ →g G :=
    { toFun := fun i => ⟨r + 1 + i.1, by omega⟩
      map_rel' := fun {x y} h => Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by
        have hx : (⟨r + 1 + x.1 - (s.1 + 2 + c.1 + 1), by omega⟩ : Fin (m - s.1 - c.1 + 1)) = x := Fin.ext (by dsimp [r]; omega)
        have hy : (⟨r + 1 + y.1 - (s.1 + 2 + c.1 + 1), by omega⟩ : Fin (m - s.1 - c.1 + 1)) = y := Fin.ext (by dsimp [r]; omega)
        change T₃.Adj ⟨r + 1 + x.1 - (s.1 + 2 + c.1 + 1), _⟩ ⟨r + 1 + y.1 - (s.1 + 2 + c.1 + 1), _⟩
        rw [hx, hy]; exact h⟩))) }
  have hconn : G.Connected := by
    refine ⟨fun x y => ?_⟩
    suffices h0 : ∀ z : Fin (m + 4), G.Reachable v0 z from (h0 x).symm.trans (h0 y)
    intro z
    by_cases hz0 : z.1 ≤ p
    · rcases hT₀.connected 0 ⟨z.1, by omega⟩ with ⟨w⟩
      have hw : G.Walk (f₀ 0) (f₀ ⟨z.1, by omega⟩) := w.map f₀
      have h1 : f₀ 0 = v0 := Fin.ext rfl
      have h2 : f₀ ⟨z.1, by omega⟩ = z := Fin.ext rfl
      rw [h1, h2] at hw; exact ⟨hw⟩
    · by_cases hz1 : z.1 ≤ q
      · rcases hT₁.connected 0 ⟨z.1 - (p + 1), by omega⟩ with ⟨w⟩
        have hw : G.Walk (f₁ 0) (f₁ ⟨z.1 - (p + 1), by omega⟩) := w.map f₁
        have h1 : f₁ 0 = vp1 := Fin.ext (by change p + 1 + 0 = p + 1; omega)
        have h2 : f₁ ⟨z.1 - (p + 1), by omega⟩ = z := Fin.ext (by change p + 1 + (z.1 - (p + 1)) = z.1; omega)
        rw [h1, h2] at hw; exact hbridge.1.trans ⟨hw⟩
      · by_cases hz2 : z.1 ≤ r
        · rcases hT₂.connected (Fin.last c.1) ⟨z.1 - (q + 1), by omega⟩ with ⟨w⟩
          have hw : G.Walk (f₂ (Fin.last c.1)) (f₂ ⟨z.1 - (q + 1), by omega⟩) := w.map f₂
          have h1 : f₂ (Fin.last c.1) = vr := Fin.ext (by change q + 1 + c.1 = r; omega)
          have h2 : f₂ ⟨z.1 - (q + 1), by omega⟩ = z := Fin.ext (by change q + 1 + (z.1 - (q + 1)) = z.1; omega)
          rw [h1, h2] at hw; exact hbridge.2.1.trans ⟨hw⟩
        · rcases hT₃.connected (Fin.last (m - s.1 - c.1)) ⟨z.1 - (r + 1), by omega⟩ with ⟨w⟩
          have hw : G.Walk (f₃ (Fin.last (m - s.1 - c.1))) (f₃ ⟨z.1 - (r + 1), by omega⟩) := w.map f₃
          have h1 : f₃ (Fin.last (m - s.1 - c.1)) = vlast :=
            Fin.ext (by change r + 1 + (m - s.1 - c.1) = m + 3; omega)
          have h2 : f₃ ⟨z.1 - (r + 1), by omega⟩ = z :=
            Fin.ext (by change r + 1 + (z.1 - (r + 1)) = z.1; omega)
          rw [h1, h2] at hw; exact hbridge.2.2.trans ⟨hw⟩
  have hcard_edges : G.edgeFinset.card = m + 3 :=
    glueQuadGraph_card_edgeFinset useTop s a c hT₀ hT₁ hT₂ hT₃
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hcard_nat : Nat.card ↑G.edgeSet = G.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr
      { toFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mpr e.2⟩
        invFun := fun e => ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }).trans (Fintype.card_coe _)
  rw [hcard_nat, hcard_edges, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma glueQuadGraph_unique_badPair {m : ℕ} (useTop : Bool)
    (s : Fin (m + 1)) (a : Fin (s.1 + 1)) (c : Fin (m - s.1 + 1))
    {T₀ : SimpleGraph (Fin (a.1 + 1))}
    {T₁ : SimpleGraph (Fin (s.1 - a.1 + 1))}
    {T₂ : SimpleGraph (Fin (c.1 + 1))}
    {T₃ : SimpleGraph (Fin (m - s.1 - c.1 + 1))}
    (hb₀ : badPairCount T₀ = 0) (hb₁ : badPairCount T₁ = 0)
    (hb₂ : badPairCount T₂ = 0) (hb₃ : badPairCount T₃ = 0) :
    let p₀ : OrdEdge (m + 3) × OrdEdge (m + 3) :=
      (⟨(0, ⟨s.1 + 2 + c.1, by omega⟩), by change 0 < s.1 + 2 + c.1; omega⟩,
       ⟨(⟨a.1 + 1, by omega⟩, Fin.last (m + 3)), by change a.1 + 1 < m + 3; omega⟩)
    ∀ p : OrdEdge (m + 3) × OrdEdge (m + 3),
      isBadPair (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃) p.1 p.2 ↔ p = p₀ := by
  intro p₀ pr
  rcases pr with ⟨e₁, e₂⟩
  dsimp only
  have h0v : (0 : Fin (m + 4)).1 = 0 := rfl
  have hlv : (Fin.last (m + 3)).1 = m + 3 := rfl
  -- Extract numeric characterization of any ordered edge `(u, v)` (`u < v`) in `glueQuadGraph`
  have hedge : ∀ (e : OrdEdge (m + 3)),
      (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).Adj e.1.1 e.1.2 →
      (∃ (hb : e.1.2.1 ≤ a.1),
        T₀.Adj ⟨e.1.1.1, by have := e.2; omega⟩ ⟨e.1.2.1, by omega⟩) ∨
      (∃ (ha : a.1 + 1 ≤ e.1.1.1) (hb : e.1.2.1 ≤ s.1 + 1),
        T₁.Adj ⟨e.1.1.1 - (a.1 + 1), by have := e.2; omega⟩ ⟨e.1.2.1 - (a.1 + 1), by omega⟩) ∨
      (∃ (ha : s.1 + 2 ≤ e.1.1.1) (hb : e.1.2.1 ≤ s.1 + 2 + c.1),
        T₂.Adj ⟨e.1.1.1 - (s.1 + 2), by have := e.2; omega⟩ ⟨e.1.2.1 - (s.1 + 2), by omega⟩) ∨
      (∃ (ha : s.1 + 2 + c.1 + 1 ≤ e.1.1.1),
        T₃.Adj ⟨e.1.1.1 - (s.1 + 2 + c.1 + 1), by have := e.2; omega⟩ ⟨e.1.2.1 - (s.1 + 2 + c.1 + 1), by have := e.2; omega⟩) ∨
      (e.1.1 = 0 ∧ e.1.2 = ⟨s.1 + 2 + c.1, by omega⟩) ∨
      (e.1.1 = ⟨a.1 + 1, by omega⟩ ∧ e.1.2 = Fin.last (m + 3)) ∨
      (e.1.1 = 0 ∧ e.1.2 = Fin.last (m + 3)) ∨
      (e.1.1 = ⟨a.1 + 1, by omega⟩ ∧ e.1.2 = ⟨s.1 + 2 + c.1, by omega⟩) := by
    intro e he
    have hlt : e.1.1.1 < e.1.2.1 := e.2
    rcases he with ⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨hu, hv, h3⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hlast
    · exact Or.inl ⟨hv, h0⟩
    · exact Or.inr (Or.inl ⟨hu.1, hv.2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hu.1, hv.2, h2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, h3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
    · have hv := congrArg Fin.val h2; rw [h0v] at hv; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
    · have hv := congrArg Fin.val h1; rw [hlv] at hv; omega
    · cases useTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))))
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2; dsimp at hv1 hv2; omega
      · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
        · have hv := congrArg Fin.val h1; rw [hlv] at hv; omega
  constructor
  · rintro ⟨h1, h2, hlt1, hle2, hlt3⟩
    have h1lt : e₁.1.1.1 < e₁.1.2.1 := e₁.2
    have h2lt : e₂.1.1.1 < e₂.1.2.1 := e₂.2
    have hac : e₁.1.1.1 < e₂.1.1.1 := hlt1
    have hcb : e₂.1.1.1 ≤ e₁.1.2.1 := hle2
    have hbd : e₁.1.2.1 < e₂.1.2.1 := hlt3
    rcases hedge e₁ h1 with ⟨hb1, hT0_1⟩ | ⟨ha1, hb1, hT1_1⟩ | ⟨ha1, hb1, hT2_1⟩ | ⟨ha1, hT3_1⟩ |
        ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · rcases hedge e₂ h2 with ⟨hd2, hT0_2⟩ | ⟨hc2, _, _⟩ | ⟨hc2, _, _⟩ | ⟨hc2, _⟩ |
          ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · exfalso
        exact (badPairCount_eq_zero_iff T₀).mp hb₀
          ⟨(⟨e₁.1.1.1, by omega⟩, ⟨e₁.1.2.1, by omega⟩), h1lt⟩
          ⟨(⟨e₂.1.1.1, by omega⟩, ⟨e₂.1.2.1, by omega⟩), h2lt⟩
          ⟨hT0_1, hT0_2, hac, hcb, hbd⟩
      · omega
      · omega
      · omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
    · rcases hedge e₂ h2 with ⟨hd2, _⟩ | ⟨hc2, hd2, hT1_2⟩ | ⟨hc2, _, _⟩ | ⟨hc2, _⟩ |
          ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · omega
      · exfalso
        exact (badPairCount_eq_zero_iff T₁).mp hb₁
          ⟨(⟨e₁.1.1.1 - (a.1 + 1), by omega⟩, ⟨e₁.1.2.1 - (a.1 + 1), by omega⟩), by
            change e₁.1.1.1 - (a.1 + 1) < e₁.1.2.1 - (a.1 + 1); omega⟩
          ⟨(⟨e₂.1.1.1 - (a.1 + 1), by omega⟩, ⟨e₂.1.2.1 - (a.1 + 1), by omega⟩), by
            change e₂.1.1.1 - (a.1 + 1) < e₂.1.2.1 - (a.1 + 1); omega⟩
          ⟨hT1_1, hT1_2, by change e₁.1.1.1 - (a.1 + 1) < e₂.1.1.1 - (a.1 + 1); omega,
            by change e₂.1.1.1 - (a.1 + 1) ≤ e₁.1.2.1 - (a.1 + 1); omega,
            by change e₁.1.2.1 - (a.1 + 1) < e₂.1.2.1 - (a.1 + 1); omega⟩
      · omega
      · omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
    · rcases hedge e₂ h2 with ⟨hd2, _⟩ | ⟨_, hd2, _⟩ | ⟨hc2, hd2, hT2_2⟩ | ⟨hc2, _⟩ |
          ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩
      · omega
      · omega
      · exfalso
        exact (badPairCount_eq_zero_iff T₂).mp hb₂
          ⟨(⟨e₁.1.1.1 - (s.1 + 2), by omega⟩, ⟨e₁.1.2.1 - (s.1 + 2), by omega⟩), by
            change e₁.1.1.1 - (s.1 + 2) < e₁.1.2.1 - (s.1 + 2); omega⟩
          ⟨(⟨e₂.1.1.1 - (s.1 + 2), by omega⟩, ⟨e₂.1.2.1 - (s.1 + 2), by omega⟩), by
            change e₂.1.1.1 - (s.1 + 2) < e₂.1.2.1 - (s.1 + 2); omega⟩
          ⟨hT2_1, hT2_2, by change e₁.1.1.1 - (s.1 + 2) < e₂.1.1.1 - (s.1 + 2); omega,
            by change e₂.1.1.1 - (s.1 + 2) ≤ e₁.1.2.1 - (s.1 + 2); omega,
            by change e₁.1.2.1 - (s.1 + 2) < e₂.1.2.1 - (s.1 + 2); omega⟩
      · omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
    · rcases hedge e₂ h2 with ⟨hd2, _⟩ | ⟨_, hd2, _⟩ | ⟨_, hd2, _⟩ | ⟨hc2, hT3_2⟩ |
          ⟨_, h2b⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨_, h2b⟩
      · omega
      · omega
      · omega
      · exfalso
        exact (badPairCount_eq_zero_iff T₃).mp hb₃
          ⟨(⟨e₁.1.1.1 - (s.1 + 2 + c.1 + 1), by omega⟩, ⟨e₁.1.2.1 - (s.1 + 2 + c.1 + 1), by omega⟩), by
            change e₁.1.1.1 - (s.1 + 2 + c.1 + 1) < e₁.1.2.1 - (s.1 + 2 + c.1 + 1); omega⟩
          ⟨(⟨e₂.1.1.1 - (s.1 + 2 + c.1 + 1), by omega⟩, ⟨e₂.1.2.1 - (s.1 + 2 + c.1 + 1), by omega⟩), by
            change e₂.1.1.1 - (s.1 + 2 + c.1 + 1) < e₂.1.2.1 - (s.1 + 2 + c.1 + 1); omega⟩
          ⟨hT3_1, hT3_2, by change e₁.1.1.1 - (s.1 + 2 + c.1 + 1) < e₂.1.1.1 - (s.1 + 2 + c.1 + 1); omega,
            by change e₂.1.1.1 - (s.1 + 2 + c.1 + 1) ≤ e₁.1.2.1 - (s.1 + 2 + c.1 + 1); omega,
            by change e₁.1.2.1 - (s.1 + 2 + c.1 + 1) < e₂.1.2.1 - (s.1 + 2 + c.1 + 1); omega⟩
      · have hv := congrArg Fin.val h2b; dsimp at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2b; dsimp at hv; omega
    · -- e₁ = (0, r)
      have h1b' : e₁.1.2.1 = s.1 + 2 + c.1 := congrArg Fin.val h1b
      rcases hedge e₂ h2 with ⟨hd2, _⟩ | ⟨_, hd2, _⟩ | ⟨_, hd2, _⟩ | ⟨hc2, _⟩ |
          ⟨_, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, _⟩ | ⟨_, h2b⟩
      · omega
      · omega
      · omega
      · omega
      · have hv := congrArg Fin.val h2b; dsimp at hv; omega
      · exact Prod.ext (Subtype.ext (Prod.ext h1a h1b)) (Subtype.ext (Prod.ext h2a h2b))
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2b; dsimp at hv; omega
    · have hv := congrArg Fin.val h1b; rw [hlv] at hv; omega
    · have hv := congrArg Fin.val h1b; rw [hlv] at hv; omega
    · -- e₁ = (p + 1, r)
      have h1a' : e₁.1.1.1 = a.1 + 1 := congrArg Fin.val h1a
      have h1b' : e₁.1.2.1 = s.1 + 2 + c.1 := congrArg Fin.val h1b
      rcases hedge e₂ h2 with ⟨hd2, _⟩ | ⟨_, hd2, _⟩ | ⟨_, hd2, _⟩ | ⟨hc2, _⟩ |
          ⟨_, h2b⟩ | ⟨h2a, _⟩ | ⟨h2a, _⟩ | ⟨_, h2b⟩
      · omega
      · omega
      · omega
      · omega
      · have hv := congrArg Fin.val h2b; dsimp at hv; omega
      · have hv := congrArg Fin.val h2a; dsimp at hv; omega
      · have hv := congrArg Fin.val h2a; rw [h0v] at hv; omega
      · have hv := congrArg Fin.val h2b; dsimp at hv; omega
  · intro hEq
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))), ?_, ?_, ?_⟩
    · change 0 < a.1 + 1; omega
    · change a.1 + 1 ≤ s.1 + 2 + c.1; omega
    · change s.1 + 2 + c.1 < m + 3; omega

lemma badPairCount_glueQuadGraph {m : ℕ} (useTop : Bool)
    (s : Fin (m + 1)) (a : Fin (s.1 + 1)) (c : Fin (m - s.1 + 1))
    {T₀ : SimpleGraph (Fin (a.1 + 1))}
    {T₁ : SimpleGraph (Fin (s.1 - a.1 + 1))}
    {T₂ : SimpleGraph (Fin (c.1 + 1))}
    {T₃ : SimpleGraph (Fin (m - s.1 - c.1 + 1))}
    (hb₀ : badPairCount T₀ = 0) (hb₁ : badPairCount T₁ = 0)
    (hb₂ : badPairCount T₂ = 0) (hb₃ : badPairCount T₃ = 0) :
    badPairCount (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃) = 1 := by
  rw [badPairCount_eq_one_iff]
  let p₀ : OrdEdge (m + 3) × OrdEdge (m + 3) :=
    (⟨(0, ⟨s.1 + 2 + c.1, by omega⟩), by change 0 < s.1 + 2 + c.1; omega⟩,
     ⟨(⟨a.1 + 1, by omega⟩, Fin.last (m + 3)), by change a.1 + 1 < m + 3; omega⟩)
  refine ⟨p₀, (glueQuadGraph_unique_badPair useTop s a c hb₀ hb₁ hb₂ hb₃ p₀).mpr rfl,
    fun p hp => (glueQuadGraph_unique_badPair useTop s a c hb₀ hb₁ hb₂ hb₃ p).mp hp⟩

/-- Deleting the four bridge edges `{s(0, r), s(p+1, last), s(0, last), s(p+1, r)}` from
`glueQuadGraph` isolates the interval `I₁ = [p + 1, s + 1]` as the component of `p + 1`. -/
lemma glueQuadGraph_delete4_I1 {m : ℕ} (useTop : Bool)
    (s : Fin (m + 1)) (a : Fin (s.1 + 1)) (c : Fin (m - s.1 + 1))
    {T₀ : SimpleGraph (Fin (a.1 + 1))}
    {T₁ : SimpleGraph (Fin (s.1 - a.1 + 1))}
    {T₂ : SimpleGraph (Fin (c.1 + 1))}
    {T₃ : SimpleGraph (Fin (m - s.1 - c.1 + 1))}
    (hT₁ : T₁.IsTree) (x : Fin (m + 4)) :
    let p := a.1
    let r := s.1 + 2 + c.1
    let vp1 : Fin (m + 4) := ⟨p + 1, by omega⟩
    let vr : Fin (m + 4) := ⟨r, by omega⟩
    let E : Set (Sym2 (Fin (m + 4))) :=
      {s(0, vr), s(vp1, Fin.last (m + 3)), s(0, Fin.last (m + 3)), s(vp1, vr)}
    ((glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).deleteEdges E).Reachable vp1 x ↔
      p + 1 ≤ x.1 ∧ x.1 ≤ s.1 + 1 := by
  intro p r vp1 vr E
  let G' := (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).deleteEdges E
  constructor
  · rintro ⟨w⟩
    have hstep : ∀ {u v : Fin (m + 4)}, G'.Walk u v →
        (p + 1 ≤ u.1 ∧ u.1 ≤ s.1 + 1) → (p + 1 ≤ v.1 ∧ v.1 ≤ s.1 + 1) := by
      intro u v w
      induction w with
      | nil => exact id
      | @cons x y z hxy q ih =>
        intro hx
        apply ih
        have hadj := SimpleGraph.deleteEdges_adj.mp hxy
        rcases hadj.1 with ⟨hx0, _, _⟩ | ⟨_, hy1, _⟩ | ⟨hx2, _, _⟩ | ⟨hx3, _, _⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hlast
        · omega
        · exact hy1
        · omega
        · omega
        · exfalso; exact hadj.2 (Set.mem_insert _ _)
        · exfalso; exact hadj.2 (by rw [Sym2.eq_swap]; exact Set.mem_insert _ _)
        · exfalso; exact hadj.2 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exfalso; exact hadj.2 (by rw [Sym2.eq_swap]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        · exfalso
          cases useTop <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast
          · rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj.2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
            · exact hadj.2 (by rw [Sym2.eq_swap]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
          · rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj.2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            · exact hadj.2 (by rw [Sym2.eq_swap]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    exact hstep w ⟨le_rfl, by dsimp [vp1, p]; omega⟩
  · rintro ⟨hx1, hx2⟩
    rcases hT₁.connected 0 ⟨x.1 - (p + 1), by omega⟩ with ⟨w⟩
    let f : T₁ →g G' :=
      { toFun := fun i => ⟨p + 1 + i.1, by omega⟩
        map_rel' := fun {u v} huv => by
          refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inr (Or.inl ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, by
            have hu : (⟨p + 1 + u.1 - (a.1 + 1), by omega⟩ : Fin (s.1 - a.1 + 1)) = u := Fin.ext (by dsimp [p]; omega)
            have hv : (⟨p + 1 + v.1 - (a.1 + 1), by omega⟩ : Fin (s.1 - a.1 + 1)) = v := Fin.ext (by dsimp [p]; omega)
            change T₁.Adj ⟨p + 1 + u.1 - (a.1 + 1), _⟩ ⟨p + 1 + v.1 - (a.1 + 1), _⟩
            rw [hu, hv]; exact huv⟩), ?_⟩
          intro hmem
          simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
          rcases hmem with (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨h1, _⟩)
          · have hv := congrArg Fin.val h1; simp only [Fin.val_zero] at hv; omega
          · have hv := congrArg Fin.val h2; simp only [Fin.val_zero] at hv; omega
          · have hv := congrArg Fin.val h2; simp only [Fin.val_last] at hv; omega
          · have hv := congrArg Fin.val h1; simp only [Fin.val_last] at hv; omega
          · have hv := congrArg Fin.val h1; simp only [Fin.val_zero] at hv; omega
          · have hv := congrArg Fin.val h2; simp only [Fin.val_zero] at hv; omega
          · have hv := congrArg Fin.val h2; dsimp [vr, r] at hv; omega
          · have hv := congrArg Fin.val h1; dsimp [vr, r] at hv; omega }
    have hw : G'.Walk (f 0) (f ⟨x.1 - (p + 1), by omega⟩) := w.map f
    have h1 : f 0 = vp1 := Fin.ext (by change p + 1 + 0 = p + 1; omega)
    have h2 : f ⟨x.1 - (p + 1), by omega⟩ = x := Fin.ext (by change p + 1 + (x.1 - (p + 1)) = x.1; omega)
    rw [h1, h2] at hw
    exact ⟨hw⟩

end MO468966
end


-- === MO468966/Ext1Count.lean ===
section
/-!
# Enumeration of `Ext1Tree n` (`Fintype.card (Ext1Tree n) = aSeq n`)

Establishes the exact 4-way disjoint decomposition of `Ext1Tree (m + 3)`:
- Case 1a: `(0, last) ∈ T` with contiguous components (`2 * ∑ aSeq k * catalan (m + 2 - k)`)
- Case 1b: `(0, last) ∈ T` with interleaving components (`Quad0 m`, count `catalan4 m`)
- Case 2a: `(0, last) ∉ T` with touching bad pair `0 - v₁ - last` (`catalan2 (m + 1)`)
- Case 2b: `(0, last) ∉ T` with crossing bad pair `0 - v₁ - v₂ - last` (`Quad0 m`, count `catalan4 m`)
together with base cases `n = 0, 1, 2`, proving `Fintype.card (Ext1Tree n) = aSeq n`.
-/

namespace MO468966

/-- The first element of `S.orderIsoOfFin` is `S.min'`. -/
lemma orderIsoOfFin_zero_eq_min' {N m : ℕ} (S : Finset (Fin (N + 1))) (hcard : S.card = m + 1)
    (hne : S.Nonempty) :
    (S.orderIsoOfFin hcard 0).1 = S.min' hne := by
  let e := S.orderIsoOfFin hcard
  apply le_antisymm
  · exact Finset.le_min' S hne (e 0).1 fun x hx => by
      have h : (e 0).1 ≤ (e (e.symm ⟨x, hx⟩)).1 := (e.le_iff_le).mpr (Fin.zero_le _)
      simpa using h
  · exact Finset.min'_le S (e 0).1 (e 0).2

/-- The last element of `S.orderIsoOfFin` is `S.max'`. -/
lemma orderIsoOfFin_last_eq_max' {N m : ℕ} (S : Finset (Fin (N + 1))) (hcard : S.card = m + 1)
    (hne : S.Nonempty) :
    (S.orderIsoOfFin hcard (Fin.last m)).1 = S.max' hne := by
  let e := S.orderIsoOfFin hcard
  apply le_antisymm
  · exact Finset.le_max' S (e (Fin.last m)).1 (e (Fin.last m)).2
  · exact Finset.max'_le S hne (e (Fin.last m)).1 fun x hx => by
      have h : (e (e.symm ⟨x, hx⟩)).1 ≤ (e (Fin.last m)).1 := (e.le_iff_le).mpr (Fin.le_last _)
      simpa using h

/-- Any tree component `S` of size `≥ 2` containing no bad pair has an edge between `min' S` and
`max' S`. -/
lemma ext0_component_top_edge {N : ℕ} {T : SimpleGraph (Fin (N + 1))} (hT : T.IsTree)
    (S : Finset (Fin (N + 1))) (hne : S.Nonempty) (hcard2 : 2 ≤ S.card)
    (hconn : ∀ x ∈ S, ∀ y ∈ S, ∃ p : T.Walk x y, ∀ z ∈ p.support, z ∈ S)
    (hnobad : ∀ e₁ e₂ : OrdEdge N, isBadPair T e₁ e₂ →
      ¬ (e₁.1.1 ∈ S ∧ e₁.1.2 ∈ S ∧ e₂.1.1 ∈ S ∧ e₂.1.2 ∈ S)) :
    T.Adj (S.min' hne) (S.max' hne) := by
  let k := S.card - 2
  have hcard : S.card = (k + 1) + 1 := by omega
  let TS := inducedFinGraph T S hcard
  have hTS_tree : TS.IsTree := inducedFinGraph_isTree_of_component hT hcard hconn
  have hTS_bad0 : badPairCount TS = 0 := by
    rw [badPairCount_eq_zero_iff]
    intro e₁ e₂ hbad
    rw [isBadPair_inducedFinGraph_iff] at hbad
    exact hnobad _ _ hbad ⟨(S.orderIsoOfFin hcard e₁.1.1).2, (S.orderIsoOfFin hcard e₁.1.2).2,
      (S.orderIsoOfFin hcard e₂.1.1).2, (S.orderIsoOfFin hcard e₂.1.2).2⟩
  have htop := ext0_has_top_edge ⟨TS, hTS_tree, hTS_bad0⟩
  rw [inducedFinGraph_adj] at htop
  rw [orderIsoOfFin_zero_eq_min' S hcard hne, orderIsoOfFin_last_eq_max' S hcard hne] at htop
  exact htop

/-- Helper: if `T` is a tree and `S` is a component of `T.deleteEdges E`, then `S` has internal
walks in `T`. -/
lemma component_internal_walks {N : ℕ} {T : SimpleGraph (Fin (N + 1))}
    (E : Set (Sym2 (Fin (N + 1)))) (root : Fin (N + 1)) (S : Finset (Fin (N + 1)))
    (hS : ∀ z : Fin (N + 1), z ∈ S ↔ (T.deleteEdges E).Reachable root z) :
    ∀ x ∈ S, ∀ y ∈ S, ∃ p : T.Walk x y, ∀ z ∈ p.support, z ∈ S := by
  intro x hx y hy
  have hx' : (T.deleteEdges E).Reachable root x := (hS x).mp hx
  have hy' : (T.deleteEdges E).Reachable root y := (hS y).mp hy
  rcases hx'.symm.trans hy' with ⟨w⟩
  refine ⟨w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)), ?_⟩
  intro z hz
  rw [SimpleGraph.Walk.support_map] at hz
  rcases List.mem_map.mp hz with ⟨z', hz', rfl⟩
  exact (hS z').mpr (hx'.trans ⟨w.takeUntil z' hz'⟩)

lemma ext0Tree_cast_adj {n m : ℕ} (h : n = m) (T : Ext0Tree n) (i j : Fin (m + 1)) :
    (h ▸ T : Ext0Tree m).1.Adj i j ↔ T.1.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  subst h; rfl

/-- Case 1b decomposition: if `T : Ext1Tree (n + 2)` has `(0, last) ∈ T` and interleaving
components `V_L, V_R`, then `1 ≤ n` and `T` equals `glueQuadGraph true` of some `Quad0 (n - 1)`. -/
lemma ext1_case1b_decomp {n : ℕ} (T : Ext1Tree (n + 2))
    (htop : T.1.Adj 0 (Fin.last (n + 2)))
    {x₀ y₀ : Fin (n + 2 + 1)}
    (hx₀ : (T.1.deleteEdges {s(0, Fin.last (n + 2))}).Reachable 0 x₀)
    (hy₀ : ¬ (T.1.deleteEdges {s(0, Fin.last (n + 2))}).Reachable 0 y₀)
    (hyx : y₀ < x₀) :
    ∃ (m : ℕ) (_hnm : n = m + 1) (q : Quad0 m),
      HEq T.1 (glueQuadGraph true q.1 q.2.1.1 q.2.2.1
        q.2.1.2.1.1 q.2.1.2.2.1 q.2.2.2.1.1 q.2.2.2.2.1) := by
  classical
  let top : Fin (n + 3) := Fin.last (n + 2)
  let T' := T.1.deleteEdges {s(0, top)}
  let VL := Finset.univ.filter fun z : Fin (n + 3) => T'.Reachable 0 z
  let VR := Finset.univ.filter fun z : Fin (n + 3) => T'.Reachable top z
  have hpart : ∀ z : Fin (n + 3), z ∈ VL ∨ z ∈ VR := by
    intro z
    rcases T.2.1.connected 0 z with ⟨p⟩
    rcases reachable_deleteEdge_of_walk p (SimpleGraph.Reachable.refl _) with hL | hR
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
  have hdisj : ∀ z : Fin (n + 3), z ∈ VL → z ∉ VR := by
    intro z hzL hzR
    exact not_reachable_deleteEdge_of_isTree T.2.1 htop
      ((Finset.mem_filter.mp hzL).2.trans (Finset.mem_filter.mp hzR).2.symm)
  have h0L : (0 : Fin (n + 3)) ∈ VL :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have htopR : top ∈ VR :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  -- Exists cross bad pair ⇒ no bad pair purely in VL or purely in VR
  rcases exists_cross_badPair_of_interleave T.2.1 htop hx₀ hy₀ hyx with
    ⟨ce₁, ce₂, hcross, hca, hcb, hcc, hcd⟩
  have huniq_all := (badPairCount_eq_one_iff T.1).mp T.2.2
  have hnobadL : ∀ e₁ e₂ : OrdEdge (n + 2), isBadPair T.1 e₁ e₂ →
      ¬ (e₁.1.1 ∈ VL ∧ e₁.1.2 ∈ VL ∧ e₂.1.1 ∈ VL ∧ e₂.1.2 ∈ VL) := by
    intro e₁ e₂ hbad ⟨_, _, hcL, _⟩
    have hEq : (e₁, e₂) = (ce₁, ce₂) := huniq_all.unique hbad hcross
    have hcEq : e₂.1.1 = ce₂.1.1 := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.2.1.1) hEq
    exact hdisj ce₂.1.1 (hcEq ▸ hcL) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcc⟩)
  have hnobadR : ∀ e₁ e₂ : OrdEdge (n + 2), isBadPair T.1 e₁ e₂ →
      ¬ (e₁.1.1 ∈ VR ∧ e₁.1.2 ∈ VR ∧ e₂.1.1 ∈ VR ∧ e₂.1.2 ∈ VR) := by
    intro e₁ e₂ hbad ⟨haR, _, _, _⟩
    have hEq : (e₁, e₂) = (ce₁, ce₂) := huniq_all.unique hbad hcross
    have haEq : e₁.1.1 = ce₁.1.1 := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.1.1.1) hEq
    exact hdisj ce₁.1.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩) (haEq ▸ haR)
  let k := VL.max' ⟨0, h0L⟩
  let y := VR.min' ⟨top, htopR⟩
  have hkL : k ∈ VL := VL.max'_mem ⟨0, h0L⟩
  have hyR : y ∈ VR := VR.min'_mem ⟨top, htopR⟩
  have hx₀L : x₀ ∈ VL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
  have hy₀R : y₀ ∈ VR := (hpart y₀).resolve_left (fun hm => hy₀ (Finset.mem_filter.mp hm).2)
  have h0y : (0 : Fin (n + 3)) < y := by
    have hne : y ≠ 0 := fun h => hdisj 0 h0L (h ▸ hyR)
    exact lt_of_le_of_ne (Fin.zero_le y) hne.symm
  have hyk : y < k := lt_of_le_of_lt (VR.min'_le y₀ hy₀R) (lt_of_lt_of_le hyx (VL.le_max' x₀ hx₀L))
  have hktop : k < top := by
    have hne : k ≠ top := fun h => hdisj top (h ▸ hkL) htopR
    exact lt_of_le_of_ne (Fin.le_last k) hne
  have h0k : (0 : Fin (n + 3)) < k := lt_trans h0y hyk
  have hytop : y < top := lt_trans hyk hktop
  have hnm_pos : 1 ≤ n := by
    have : 0 < y.1 := h0y
    have : y.1 < k.1 := hyk
    have : k.1 < n + 2 := hktop
    omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- Both VL and VR have card ≥ 2, so `(0, k)` and `(y, top)` are edges of T
  have hVL_min : VL.min' ⟨0, h0L⟩ = 0 :=
    le_antisymm (VL.min'_le 0 h0L) (Fin.zero_le _)
  have hVR_max : VR.max' ⟨top, htopR⟩ = top :=
    le_antisymm (Fin.le_last _) (VR.le_max' top htopR)
  have hcardVL : 2 ≤ VL.card := by
    have hsub : ({0, k} : Finset (Fin (m + 4))) ⊆ VL := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hne : (0 : Fin (m + 4)) ≠ k := ne_of_lt h0k
    calc 2 = ({0, k} : Finset (Fin (m + 4))).card := (Finset.card_pair hne).symm
      _ ≤ VL.card := Finset.card_le_card hsub
  have hcardVR : 2 ≤ VR.card := by
    have hsub : ({y, top} : Finset (Fin (m + 4))) ⊆ VR := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hne : y ≠ top := ne_of_lt hytop
    calc 2 = ({y, top} : Finset (Fin (m + 4))).card := (Finset.card_pair hne).symm
      _ ≤ VR.card := Finset.card_le_card hsub
  have h0k_adj : T.1.Adj 0 k := by
    have h := ext0_component_top_edge T.2.1 VL ⟨0, h0L⟩ hcardVL
      (component_internal_walks {s(0, top)} 0 VL (fun z => by simp [VL, T'])) hnobadL
    rwa [hVL_min] at h
  have hytop_adj : T.1.Adj y top := by
    have h := ext0_component_top_edge T.2.1 VR ⟨top, htopR⟩ hcardVR
      (component_internal_walks {s(0, top)} top VR (fun z => by simp [VR, T'])) hnobadR
    rwa [hVR_max] at h
  -- `((0, k), (y, top))` is the UNIQUE bad pair in T!
  let bp₀ : OrdEdge (m + 3) × OrdEdge (m + 3) := (⟨(0, k), h0k⟩, ⟨(y, top), hytop⟩)
  have hbp₀ : isBadPair T.1 bp₀.1 bp₀.2 := ⟨h0k_adj, hytop_adj, h0y, le_of_lt hyk, hktop⟩
  have hbp_uniq : ∀ e₁ e₂ : OrdEdge (m + 3), isBadPair T.1 e₁ e₂ → (e₁, e₂) = bp₀ :=
    fun e₁ e₂ h => huniq_all.unique h hbp₀
  -- Delete `{s(0, top), s(0, k), s(y, top)}` to split into 4 components VL1, VL2, VR1, VR2
  let E3 : Set (Sym2 (Fin (m + 4))) := {s(0, top), s(0, k), s(y, top)}
  let T'' := T.1.deleteEdges E3
  let VL1 := Finset.univ.filter fun z : Fin (m + 4) => T''.Reachable 0 z
  let VL2 := Finset.univ.filter fun z : Fin (m + 4) => T''.Reachable k z
  let VR1 := Finset.univ.filter fun z : Fin (m + 4) => T''.Reachable y z
  let VR2 := Finset.univ.filter fun z : Fin (m + 4) => T''.Reachable top z
  have hT''_le_T' : T'' ≤ T' := by
    intro u v huv
    have h := SimpleGraph.deleteEdges_adj.mp huv
    exact SimpleGraph.deleteEdges_adj.mpr ⟨h.1, fun hm => h.2 (Set.mem_insert_of_mem _ (by
      rw [Set.mem_singleton_iff] at hm; exfalso; exact h.2 (Set.mem_insert_iff.mpr (Or.inl hm))))⟩
  have hVL1_sub : VL1 ⊆ VL := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.mono hT''_le_T'⟩
  have hVL2_sub : VL2 ⊆ VL := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hkL).2.trans
      ((Finset.mem_filter.mp hz).2.mono hT''_le_T')⟩
  have hVR1_sub : VR1 ⊆ VR := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyR).2.trans
      ((Finset.mem_filter.mp hz).2.mono hT''_le_T')⟩
  have hVR2_sub : VR2 ⊆ VR := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.mono hT''_le_T'⟩
  -- Every z ∈ VL is in VL1 or VL2 (exclusively), and every z ∈ VR is in VR1 or VR2 (exclusively)
  have hVL_split : ∀ z ∈ VL, z ∈ VL1 ∨ z ∈ VL2 := by
    intro z hz
    have hreach : T'.Reachable 0 z := (Finset.mem_filter.mp hz).2
    rcases hreach with ⟨w⟩
    -- Lift w in T' (staying inside VL) into T.deleteEdges {s(0, k)} and then into T''
    have hw_in_VL : ∀ u ∈ w.support, u ∈ VL := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w.takeUntil u hu⟩⟩
    have hwT := w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
    have hstep : ∀ {u v : Fin (m + 4)} (p : T'.Walk u v),
        (∀ x ∈ p.support, x ∈ VL) →
        (T''.Reachable 0 u ∨ T''.Reachable k u) → (T''.Reachable 0 v ∨ T''.Reachable k v) := by
      intro u v p hp hu
      induction p with
      | nil => exact hu
      | @cons a b c hab q ih =>
        apply ih (fun x hx => hp x (by simp [hx]))
        by_cases he : s(a, b) = s(0, k)
        · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (SimpleGraph.Reachable.refl _)
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        · have hab' : T''.Adj a b := by
            have hab0 := SimpleGraph.deleteEdges_adj.mp hab
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hab0.1, ?_⟩
            intro hm
            simp only [E3, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            rcases hm with hm1 | hm2 | hm3
            · exact hab0.2 hm1
            · exact he hm2
            · have haL : a ∈ VL := hp a (by simp)
              have hbL : b ∈ VL := hp b (by simp [SimpleGraph.Walk.start_mem_support])
              rcases Sym2.eq_iff.mp hm3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hdisj y haL hyR
              · exact hdisj top haL htopR
          rcases hu with h0 | hk
          · exact Or.inl (h0.trans hab'.reachable)
          · exact Or.inr (hk.trans hab'.reachable)
    rcases hstep w hw_in_VL (Or.inl (SimpleGraph.Reachable.refl _)) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hVR_split : ∀ z ∈ VR, z ∈ VR1 ∨ z ∈ VR2 := by
    intro z hz
    have hreach : T'.Reachable top z := (Finset.mem_filter.mp hz).2
    rcases hreach with ⟨w⟩
    have hw_in_VR : ∀ u ∈ w.support, u ∈ VR := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w.takeUntil u hu⟩⟩
    have hstep : ∀ {u v : Fin (m + 4)} (p : T'.Walk u v),
        (∀ x ∈ p.support, x ∈ VR) →
        (T''.Reachable y u ∨ T''.Reachable top u) → (T''.Reachable y v ∨ T''.Reachable top v) := by
      intro u v p hp hu
      induction p with
      | nil => exact hu
      | @cons a b c hab q ih =>
        apply ih (fun x hx => hp x (by simp [hx]))
        by_cases he : s(a, b) = s(y, top)
        · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (SimpleGraph.Reachable.refl _)
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        · have hab' : T''.Adj a b := by
            have hab0 := SimpleGraph.deleteEdges_adj.mp hab
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hab0.1, ?_⟩
            intro hm
            simp only [E3, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
            rcases hm with hm1 | hm2 | hm3
            · exact hab0.2 hm1
            · have haR : a ∈ VR := hp a (by simp)
              rcases Sym2.eq_iff.mp hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hdisj 0 h0L haR
              · exact hdisj k hkL haR
            · exact he hm3
          rcases hu with hy' | ht'
          · exact Or.inl (hy'.trans hab'.reachable)
          · exact Or.inr (ht'.trans hab'.reachable)
    rcases hstep w hw_in_VR (Or.inr (SimpleGraph.Reachable.refl _)) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  -- No cross-edge in T'' can be `s(0, k)` or `s(y, top)`
  have hT''_ne_0k : ∀ {a b : Fin (m + 4)}, T''.Adj a b → s(a, b) ≠ s(0, k) := fun hab h =>
    (SimpleGraph.deleteEdges_adj.mp hab).2 (Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl h)))
  have hT''_ne_ytop : ∀ {a b : Fin (m + 4)}, T''.Adj a b → s(a, b) ≠ s(y, top) := fun hab h =>
    (SimpleGraph.deleteEdges_adj.mp hab).2 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h)))
  -- Claim 1: every u ∈ VL1 satisfies u < y
  have hVL1_lt_y : ∀ u ∈ VL1, u < y := by
    intro u hu
    by_contra hnot
    have hyu : y < u := lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hdisj y (h ▸ hVL1_sub hu) hyR)
    rcases (Finset.mem_filter.mp hu).2 with ⟨p⟩
    have hy_not : y ∉ p.support := fun hm =>
      hdisj y (hVL1_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil y hm⟩⟩)) hyR
    rcases walk_cross_edge p h0y hyu hy_not with ⟨a, b, hab'', _, hb_supp, hay, hyb⟩
    have hbL : b ∈ VL := hVL1_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil b hb_supp⟩⟩)
    have hbtop : b < top := lt_of_le_of_lt (VL.le_max' b hbL) hktop
    have hbad : isBadPair T.1 ⟨(a, b), lt_trans hay hyb⟩ ⟨(y, top), hytop⟩ :=
      ⟨(SimpleGraph.deleteEdges_adj.mp hab'').1, hytop_adj, hay, le_of_lt hyb, hbtop⟩
    have hEq := hbp_uniq _ _ hbad
    have h1 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.1.1) hEq
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hT''_ne_0k hab'' rfl
  -- Claim 2: every w ∈ VR2 satisfies k < w
  have hVR2_gt_k : ∀ w ∈ VR2, k < w := by
    intro w hw
    by_contra hnot
    have hwk : w < k := lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hdisj k hkL (h ▸ hVR2_sub hw))
    rcases (Finset.mem_filter.mp hw).2.symm with ⟨p⟩
    have hk_not : k ∉ p.support := fun hm =>
      hdisj k hkL (hVR2_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hw).2.trans ⟨p.takeUntil k hm⟩⟩))
    rcases walk_cross_edge p hwk hktop hk_not with ⟨c, d, hcd'', hc_supp, _, hck, hkd⟩
    have hcR : c ∈ VR := hVR2_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hw).2.trans ⟨p.takeUntil c hc_supp⟩⟩)
    have h0c : (0 : Fin (m + 4)) < c := lt_of_lt_of_le h0y (VR.min'_le c hcR)
    have hbad : isBadPair T.1 ⟨(0, k), h0k⟩ ⟨(c, d), lt_trans hck hkd⟩ :=
      ⟨h0k_adj, (SimpleGraph.deleteEdges_adj.mp hcd'').1, h0c, le_of_lt hck, hkd⟩
    have hEq := hbp_uniq _ _ hbad
    have h2 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.2.1) hEq
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact hT''_ne_ytop hcd'' rfl
  -- Claim 3: every u ∈ VR1 satisfies u < k
  have hVR1_lt_k : ∀ u ∈ VR1, u < k := by
    intro u hu
    by_contra hnot
    have hku : k < u := lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hdisj k hkL (h ▸ hVR1_sub hu))
    rcases (Finset.mem_filter.mp hu).2 with ⟨p⟩
    have hk_not : k ∉ p.support := fun hm =>
      hdisj k hkL (hVR1_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil k hm⟩⟩))
    rcases walk_cross_edge p hyk hku hk_not with ⟨c, d, hcd'', hc_supp, _, hck, hkd⟩
    have hcR : c ∈ VR := hVR1_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil c hc_supp⟩⟩)
    have h0c : (0 : Fin (m + 4)) < c := lt_of_lt_of_le h0y (VR.min'_le c hcR)
    have hbad : isBadPair T.1 ⟨(0, k), h0k⟩ ⟨(c, d), lt_trans hck hkd⟩ :=
      ⟨h0k_adj, (SimpleGraph.deleteEdges_adj.mp hcd'').1, h0c, le_of_lt hck, hkd⟩
    have hEq := hbp_uniq _ _ hbad
    have h2 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.2.1) hEq
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact hT''_ne_ytop hcd'' rfl
  -- Claim 4: every v ∈ VL2 satisfies y < v
  have hVL2_gt_y : ∀ v ∈ VL2, y < v := by
    intro v hv
    by_contra hnot
    have hvy : v < y := lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hdisj y (h ▸ hVL2_sub hv) hyR)
    rcases (Finset.mem_filter.mp hv).2.symm with ⟨p⟩
    have hy_not : y ∉ p.support := fun hm =>
      hdisj y (hVL2_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hv).2.trans ⟨p.takeUntil y hm⟩⟩)) hyR
    rcases walk_cross_edge p hvy hyk hy_not with ⟨a, b, hab'', _, hb_supp, hay, hyb⟩
    have hbL : b ∈ VL := hVL2_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hv).2.trans ⟨p.takeUntil b hb_supp⟩⟩)
    have hbtop : b < top := lt_of_le_of_lt (VL.le_max' b hbL) hktop
    have hbad : isBadPair T.1 ⟨(a, b), lt_trans hay hyb⟩ ⟨(y, top), hytop⟩ :=
      ⟨(SimpleGraph.deleteEdges_adj.mp hab'').1, hytop_adj, hay, le_of_lt hyb, hbtop⟩
    have hEq := hbp_uniq _ _ hbad
    have h1 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.1.1) hEq
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hT''_ne_0k hab'' rfl
  -- Claim 5: every u ∈ VR1 and v ∈ VL2 satisfies u < v
  have hy_VR1 : y ∈ VR1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hk_VL2 : k ∈ VL2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hVR1_lt_VL2 : ∀ u ∈ VR1, ∀ v ∈ VL2, u < v := by
    intro u hu v hv
    by_contra hnot
    have hvu : v < u := lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hdisj v (hVL2_sub hv) (h ▸ hVR1_sub hu))
    let v0 := VL2.min' ⟨k, hk_VL2⟩
    let u0 := VR1.max' ⟨y, hy_VR1⟩
    have hv0_mem : v0 ∈ VL2 := VL2.min'_mem ⟨k, hk_VL2⟩
    have hu0_mem : u0 ∈ VR1 := VR1.max'_mem ⟨y, hy_VR1⟩
    have hv0_lt_u0 : v0 < u0 := lt_of_le_of_lt (VL2.min'_le v hv) (lt_of_lt_of_le hvu (VR1.le_max' u hu))
    have hy_lt_v0 : y < v0 := hVL2_gt_y v0 hv0_mem
    rcases (Finset.mem_filter.mp hu0_mem).2 with ⟨pR⟩
    have hv0_not_pR : v0 ∉ pR.support := fun hm =>
      hdisj v0 (hVL2_sub hv0_mem) (hVR1_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨pR.takeUntil v0 hm⟩⟩))
    rcases walk_cross_edge pR hy_lt_v0 hv0_lt_u0 hv0_not_pR with ⟨c, d, hcd'', hc_supp, hd_supp, hcv0, hv0d⟩
    have hcR1 : c ∈ VR1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨pR.takeUntil c hc_supp⟩⟩
    have hdR1 : d ∈ VR1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨pR.takeUntil d hd_supp⟩⟩
    have hdk : d < k := hVR1_lt_k d hdR1
    rcases (Finset.mem_filter.mp hv0_mem).2.symm with ⟨pL⟩
    have hd_not_pL : d ∉ pL.support := fun hm =>
      hdisj d (hVL2_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hv0_mem).2.trans ⟨pL.takeUntil d hm⟩⟩)) (hVR1_sub hdR1)
    rcases walk_cross_edge pL hv0d hdk hd_not_pL with ⟨a, b, hab'', ha_supp, _, had, hdb⟩
    have haL2 : a ∈ VL2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hv0_mem).2.trans ⟨pL.takeUntil a ha_supp⟩⟩
    have hv0a : v0 ≤ a := VL2.min'_le a haL2
    have hca : c < a := lt_of_lt_of_le hcv0 hv0a
    have hbad : isBadPair T.1 ⟨(c, d), lt_trans hcv0 hv0d⟩ ⟨(a, b), lt_trans had hdb⟩ :=
      ⟨(SimpleGraph.deleteEdges_adj.mp hcd'').1, (SimpleGraph.deleteEdges_adj.mp hab'').1,
        hca, le_of_lt had, hdb⟩
    have hEq := hbp_uniq _ _ hbad
    have hc0 : c = 0 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.1.1.1) hEq
    exact hdisj 0 h0L (hc0 ▸ hVR1_sub hcR1)
  -- Now extract the exact 4 contiguous intervals `[0, p]`, `[p+1, q]`, `[q+1, r]`, `[r+1, m+3]`
  let p := y.1 - 1
  let q := (VR1.max' ⟨y, hy_VR1⟩).1
  let r := k.1
  have h0_lt_y : 0 < y.1 := h0y
  have hy_le_q : y.1 ≤ q := VR1.le_max' y hy_VR1
  have hq_lt_r : q < r := hVR1_lt_k _ (VR1.max'_mem ⟨y, hy_VR1⟩)
  have hr_lt_top : r < m + 3 := hktop
  have hp_lt_q : p < q := by omega
  have hVL1_iff : ∀ z : Fin (m + 4), z ∈ VL1 ↔ 0 ≤ z.1 ∧ z.1 ≤ p := by
    intro z
    constructor
    · intro hz; have : z.1 < y.1 := hVL1_lt_y z hz; omega
    · intro hz
      rcases hpart z with hzL | hzR
      · rcases hVL_split z hzL with hz1 | hz2
        · exact hz1
        · have : y.1 < z.1 := hVL2_gt_y z hz2; omega
      · have : y.1 ≤ z.1 := VR.min'_le z hzR; omega
  have hVR1_iff : ∀ z : Fin (m + 4), z ∈ VR1 ↔ p + 1 ≤ z.1 ∧ z.1 ≤ q := by
    intro z
    constructor
    · intro hz
      have h1 : y.1 ≤ z.1 := VR.min'_le z (hVR1_sub hz)
      have h2 : z.1 ≤ q := VR1.le_max' z hz
      omega
    · intro hz
      rcases hpart z with hzL | hzR
      · rcases hVL_split z hzL with hz1 | hz2
        · have : z.1 < y.1 := hVL1_lt_y z hz1; omega
        · have : q < z.1 := hVR1_lt_VL2 _ (VR1.max'_mem ⟨y, hy_VR1⟩) z hz2; omega
      · rcases hVR_split z hzR with hz1 | hz2
        · exact hz1
        · have : k.1 < z.1 := hVR2_gt_k z hz2; omega
  have hVL2_iff : ∀ z : Fin (m + 4), z ∈ VL2 ↔ q + 1 ≤ z.1 ∧ z.1 ≤ r := by
    intro z
    constructor
    · intro hz
      have h1 : q < z.1 := hVR1_lt_VL2 _ (VR1.max'_mem ⟨y, hy_VR1⟩) z hz
      have h2 : z.1 ≤ k.1 := VL.le_max' z (hVL2_sub hz)
      omega
    · intro hz
      rcases hpart z with hzL | hzR
      · rcases hVL_split z hzL with hz1 | hz2
        · have : z.1 < y.1 := hVL1_lt_y z hz1; omega
        · exact hz2
      · rcases hVR_split z hzR with hz1 | hz2
        · have : z.1 ≤ q := VR1.le_max' z hz1; omega
        · have : k.1 < z.1 := hVR2_gt_k z hz2; omega
  have hVR2_iff : ∀ z : Fin (m + 4), z ∈ VR2 ↔ r + 1 ≤ z.1 ∧ z.1 ≤ m + 3 := by
    intro z
    constructor
    · intro hz
      have h1 : k.1 < z.1 := hVR2_gt_k z hz
      omega
    · intro hz
      rcases hpart z with hzL | hzR
      · have : z.1 ≤ k.1 := VL.le_max' z hzL; omega
      · rcases hVR_split z hzR with hz1 | hz2
        · have : z.1 < k.1 := hVR1_lt_k z hz1; omega
        · exact hz2
  -- Build the 4 Fin indices and 4 Ext0Trees
  let sF : Fin (m + 1) := ⟨q - 1, by omega⟩
  let aF : Fin (sF.1 + 1) := ⟨p, by dsimp [sF]; omega⟩
  let cF : Fin (m - sF.1 + 1) := ⟨r - (q + 1), by dsimp [sF]; omega⟩
  have hcard0 : VL1.card = aF.1 + 1 := by
    have := card_Icc_fin (Nat.zero_le p) (by omega : p ≤ m + 3) VL1 hVL1_iff
    simpa [aF] using this
  have hcard1 : VR1.card = sF.1 - aF.1 + 1 := by
    have := card_Icc_fin (show p + 1 ≤ q by omega) (by omega : q ≤ m + 3) VR1 hVR1_iff
    have hsub : q - (p + 1) + 1 = sF.1 - aF.1 + 1 := by dsimp [sF, aF]; omega
    rwa [hsub] at this
  have hcard2 : VL2.card = cF.1 + 1 := by
    have := card_Icc_fin (show q + 1 ≤ r by omega) (by omega : r ≤ m + 3) VL2 hVL2_iff
    have hsub : r - (q + 1) + 1 = cF.1 + 1 := rfl
    rwa [hsub] at this
  have hcard3 : VR2.card = m - sF.1 - cF.1 + 1 := by
    have := card_Icc_fin (show r + 1 ≤ m + 3 by omega) (le_refl (m + 3)) VR2 hVR2_iff
    have hsub : m + 3 - (r + 1) + 1 = m - sF.1 - cF.1 + 1 := by dsimp [sF, cF]; omega
    rwa [hsub] at this
  let T₀ : Ext0Tree aF.1 :=
    ⟨inducedFinGraph T.1 VL1 hcard0,
      inducedFinGraph_isTree_of_component T.2.1 hcard0 (component_internal_walks E3 0 VL1 (fun z => by simp [VL1, T''])),
      by
        rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
        rw [isBadPair_inducedFinGraph_iff] at hb
        exact hnobadL _ _ hb ⟨hVL1_sub (VL1.orderIsoOfFin hcard0 e₁.1.1).2,
          hVL1_sub (VL1.orderIsoOfFin hcard0 e₁.1.2).2,
          hVL1_sub (VL1.orderIsoOfFin hcard0 e₂.1.1).2,
          hVL1_sub (VL1.orderIsoOfFin hcard0 e₂.1.2).2⟩⟩
  let T₁ : Ext0Tree (sF.1 - aF.1) :=
    ⟨inducedFinGraph T.1 VR1 hcard1,
      inducedFinGraph_isTree_of_component T.2.1 hcard1 (component_internal_walks E3 y VR1 (fun z => by simp [VR1, T''])),
      by
        rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
        rw [isBadPair_inducedFinGraph_iff] at hb
        exact hnobadR _ _ hb ⟨hVR1_sub (VR1.orderIsoOfFin hcard1 e₁.1.1).2,
          hVR1_sub (VR1.orderIsoOfFin hcard1 e₁.1.2).2,
          hVR1_sub (VR1.orderIsoOfFin hcard1 e₂.1.1).2,
          hVR1_sub (VR1.orderIsoOfFin hcard1 e₂.1.2).2⟩⟩
  let T₂ : Ext0Tree cF.1 :=
    ⟨inducedFinGraph T.1 VL2 hcard2,
      inducedFinGraph_isTree_of_component T.2.1 hcard2 (component_internal_walks E3 k VL2 (fun z => by simp [VL2, T''])),
      by
        rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
        rw [isBadPair_inducedFinGraph_iff] at hb
        exact hnobadL _ _ hb ⟨hVL2_sub (VL2.orderIsoOfFin hcard2 e₁.1.1).2,
          hVL2_sub (VL2.orderIsoOfFin hcard2 e₁.1.2).2,
          hVL2_sub (VL2.orderIsoOfFin hcard2 e₂.1.1).2,
          hVL2_sub (VL2.orderIsoOfFin hcard2 e₂.1.2).2⟩⟩
  let T₃ : Ext0Tree (m - sF.1 - cF.1) :=
    ⟨inducedFinGraph T.1 VR2 hcard3,
      inducedFinGraph_isTree_of_component T.2.1 hcard3 (component_internal_walks E3 top VR2 (fun z => by simp [VR2, T''])),
      by
        rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
        rw [isBadPair_inducedFinGraph_iff] at hb
        exact hnobadR _ _ hb ⟨hVR2_sub (VR2.orderIsoOfFin hcard3 e₁.1.1).2,
          hVR2_sub (VR2.orderIsoOfFin hcard3 e₁.1.2).2,
          hVR2_sub (VR2.orderIsoOfFin hcard3 e₂.1.1).2,
          hVR2_sub (VR2.orderIsoOfFin hcard3 e₂.1.2).2⟩⟩
  have hIso0 : ∀ i : Fin (aF.1 + 1), (VL1.orderIsoOfFin hcard0 i).1 = ⟨i.1, by omega⟩ := fun i =>
    Fin.ext (by
      have := orderIsoOfFin_Icc_val (Nat.zero_le p) (by omega : p ≤ m + 3) rfl VL1 hVL1_iff hcard0 i
      simpa using this)
  have hIso1 : ∀ i : Fin (sF.1 - aF.1 + 1), (VR1.orderIsoOfFin hcard1 i).1 = ⟨aF.1 + 1 + i.1, by omega⟩ := fun i =>
    Fin.ext (by
      have := orderIsoOfFin_Icc_val (show p + 1 ≤ q by omega) (by omega : q ≤ m + 3) (by dsimp [sF, aF]; omega) VR1 hVR1_iff hcard1 i
      simpa [aF] using this)
  have hIso2 : ∀ i : Fin (cF.1 + 1), (VL2.orderIsoOfFin hcard2 i).1 = ⟨sF.1 + 2 + i.1, by omega⟩ := fun i =>
    Fin.ext (by
      have := orderIsoOfFin_Icc_val (show q + 1 ≤ r by omega) (by omega : r ≤ m + 3) rfl VL2 hVL2_iff hcard2 i
      have hs : sF.1 + 2 = q + 1 := by dsimp [sF]; omega
      simpa [hs] using this)
  have hIso3 : ∀ i : Fin (m - sF.1 - cF.1 + 1), (VR2.orderIsoOfFin hcard3 i).1 = ⟨sF.1 + 3 + cF.1 + i.1, by omega⟩ := fun i =>
    Fin.ext (by
      have := orderIsoOfFin_Icc_val (show r + 1 ≤ m + 3 by omega) (le_refl (m + 3)) (by dsimp [sF, cF]; omega) VR2 hVR2_iff hcard3 i
      have hr' : sF.1 + 3 + cF.1 = r + 1 := by dsimp [sF, cF]; omega
      simpa [hr'] using this)
  suffices hG_eq : T.1 = glueQuadGraph true sF aF cF T₀.1 T₁.1 T₂.1 T₃.1 by
    exact ⟨m, rfl, ⟨sF, ⟨aF, T₀, T₁⟩, ⟨cF, T₂, T₃⟩⟩, heq_of_eq hG_eq⟩
  ext u v
  have hr_eq : sF.1 + 2 + cF.1 = r := by dsimp [sF, cF]; omega
  have hq_eq : sF.1 + 1 = q := by dsimp [sF]; omega
  have hp_eq : aF.1 = p := rfl
  have hk_eq : (⟨sF.1 + 2 + cF.1, by omega⟩ : Fin (m + 4)) = k := Fin.ext (by dsimp; omega)
  have hy_eq : (⟨aF.1 + 1, by omega⟩ : Fin (m + 4)) = y := Fin.ext (by dsimp [aF, p]; omega)
  constructor
  · intro huv
    by_cases hE : s(u, v) ∈ E3
    · simp only [E3, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hE
      rcases hE with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · right; right; right; right; right; right; right; right; exact Or.inl ⟨rfl, rfl⟩
      · right; right; right; right; right; right; right; right; exact Or.inr ⟨rfl, rfl⟩
      · right; right; right; right; left; exact ⟨rfl, hk_eq.symm⟩
      · right; right; right; right; right; left; exact ⟨hk_eq.symm, rfl⟩
      · right; right; right; right; right; right; left; exact ⟨hy_eq.symm, rfl⟩
      · right; right; right; right; right; right; right; left; exact ⟨rfl, hy_eq.symm⟩
    · have huv'' : T''.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hE⟩
      by_cases hu0 : u ∈ VL1
      · have hv0 : v ∈ VL1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu0).2.trans huv''.reachable⟩
        refine Or.inl ⟨((hVL1_iff u).mp hu0).2, ((hVL1_iff v).mp hv0).2, ?_⟩
        rw [inducedFinGraph_adj, hIso0, hIso0]; exact huv
      · by_cases hu1 : u ∈ VR1
        · have hv1 : v ∈ VR1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu1).2.trans huv''.reachable⟩
          have hu' := (hVR1_iff u).mp hu1; have hv' := (hVR1_iff v).mp hv1
          refine Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩)
          rw [inducedFinGraph_adj, hIso1, hIso1]
          have h1 : (⟨aF.1 + 1 + (u.1 - (aF.1 + 1)), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
          have h2 : (⟨aF.1 + 1 + (v.1 - (aF.1 + 1)), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
          rwa [h1, h2]
        · by_cases hu2 : u ∈ VL2
          · have hv2 : v ∈ VL2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu2).2.trans huv''.reachable⟩
            have hu' := (hVL2_iff u).mp hu2; have hv' := (hVL2_iff v).mp hv2
            refine Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩))
            rw [inducedFinGraph_adj, hIso2, hIso2]
            have h1 : (⟨sF.1 + 2 + (u.1 - (sF.1 + 2)), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
            have h2 : (⟨sF.1 + 2 + (v.1 - (sF.1 + 2)), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
            rwa [h1, h2]
          · have hu3 : u ∈ VR2 := by
              rcases hpart u with hL | hR
              · rcases hVL_split u hL with h1 | h2
                · exact absurd h1 hu0
                · exact absurd h2 hu2
              · rcases hVR_split u hR with h1 | h2
                · exact absurd h1 hu1
                · exact h2
            have hv3 : v ∈ VR2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu3).2.trans huv''.reachable⟩
            have hu' := (hVR2_iff u).mp hu3; have hv' := (hVR2_iff v).mp hv3
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩)))
            rw [inducedFinGraph_adj, hIso3, hIso3]
            have h1 : (⟨sF.1 + 3 + cF.1 + (u.1 - (sF.1 + 2 + cF.1 + 1)), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
            have h2 : (⟨sF.1 + 3 + cF.1 + (v.1 - (sF.1 + 2 + cF.1 + 1)), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
            rwa [h1, h2]
  · rintro (⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨hu, hv, h3⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
    · rw [inducedFinGraph_adj, hIso0, hIso0] at h0; exact h0
    · rw [inducedFinGraph_adj, hIso1, hIso1] at h1
      have ha : (⟨aF.1 + 1 + (u.1 - (aF.1 + 1)), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
      have hb : (⟨aF.1 + 1 + (v.1 - (aF.1 + 1)), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
      rwa [ha, hb] at h1
    · rw [inducedFinGraph_adj, hIso2, hIso2] at h2
      have ha : (⟨sF.1 + 2 + (u.1 - (sF.1 + 2)), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
      have hb : (⟨sF.1 + 2 + (v.1 - (sF.1 + 2)), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
      rwa [ha, hb] at h2
    · rw [inducedFinGraph_adj, hIso3, hIso3] at h3
      have ha : (⟨sF.1 + 3 + cF.1 + (u.1 - (sF.1 + 2 + cF.1 + 1)), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
      have hb : (⟨sF.1 + 3 + cF.1 + (v.1 - (sF.1 + 2 + cF.1 + 1)), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
      rwa [ha, hb] at h3
    · rw [hk_eq]; exact h0k_adj
    · rw [hk_eq]; exact h0k_adj.symm
    · rw [hy_eq]; exact hytop_adj
    · rw [hy_eq]; exact hytop_adj.symm
    · exact htop
    · exact htop.symm

/-- For any `T : Ext1Tree (n + 2)` without the top edge `(0, last)`, there exist `v₁, w` with
`0 < w ≤ v₁ < last`, `T.Adj 0 v₁`, `T.Adj w last`, a walk between `v₁` and `w` avoiding
`0` and `last`, and `((0, v₁), (w, last))` is the unique bad pair of `T`. -/
lemma ext1_not_top_unique_badPair {n : ℕ} (T : Ext1Tree (n + 2))
    (hnot : ¬ T.1.Adj 0 (Fin.last (n + 2))) :
    ∃ (v₁ w : Fin (n + 3)) (h0w : 0 < w) (hwv₁ : w ≤ v₁) (hv₁top : v₁ < Fin.last (n + 2)),
      T.1.Adj 0 v₁ ∧ T.1.Adj w (Fin.last (n + 2)) ∧
      (T.1.deleteEdges {s(0, v₁), s(w, Fin.last (n + 2))}).Reachable v₁ w ∧
      ∀ e₁ e₂ : OrdEdge (n + 2), isBadPair T.1 e₁ e₂ →
        (e₁, e₂) = (⟨(0, v₁), lt_of_lt_of_le h0w hwv₁⟩, ⟨(w, Fin.last (n + 2)), lt_of_le_of_lt hwv₁ hv₁top⟩) := by
  rcases (T.2.1.existsUnique_path 0 (Fin.last (n + 2))).exists with ⟨P, hP⟩
  cases P with
  | @cons _ v₁ _ h01 Ptail =>
    have hv₁_ne_0 : v₁ ≠ 0 := h01.ne.symm
    have hv₁_ne_top : v₁ ≠ Fin.last (n + 2) := fun h => hnot (by rw [← h]; exact h01)
    have h0v₁ : (0 : Fin (n + 3)) < v₁ := lt_of_le_of_ne (Fin.zero_le v₁) hv₁_ne_0.symm
    have hv₁top : v₁ < Fin.last (n + 2) := lt_of_le_of_ne (Fin.le_last v₁) hv₁_ne_top
    have h0_not_tail : (0 : Fin (n + 3)) ∉ Ptail.support := by
      have hnd := hP.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hPtail_path : Ptail.IsPath := by
      have hnd := hP.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact SimpleGraph.Walk.IsPath.mk' hnd.2
    -- Reverse `Ptail` to split off the last edge `s(w, top)`
    have hrev_path : Ptail.reverse.IsPath := hPtail_path.reverse
    cases hrev_eq : Ptail.reverse with
    | nil =>
      exact absurd rfl hv₁_ne_top
    | @cons _ w _ htopw PmidRev =>
      have hwtop_adj : T.1.Adj w (Fin.last (n + 2)) := htopw.symm
      have hw_ne_top : w ≠ Fin.last (n + 2) := hwtop_adj.ne
      have hw_in_tail : w ∈ Ptail.support := by
        have : w ∈ Ptail.reverse.support := by rw [hrev_eq]; simp [SimpleGraph.Walk.start_mem_support]
        simpa using this
      have hw_ne_0 : w ≠ 0 := fun h => h0_not_tail (h ▸ hw_in_tail)
      have h0w : (0 : Fin (n + 3)) < w := lt_of_le_of_ne (Fin.zero_le w) hw_ne_0.symm
      have hwtop : w < Fin.last (n + 2) := lt_of_le_of_ne (Fin.le_last w) hw_ne_top
      have htop_not_mid : Fin.last (n + 2) ∉ PmidRev.support := by
        have hnd := hrev_path.support_nodup
        rw [hrev_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have h0_not_mid : (0 : Fin (n + 3)) ∉ PmidRev.support := by
        intro hm
        have : (0 : Fin (n + 3)) ∈ Ptail.reverse.support := by rw [hrev_eq]; simp [hm]
        exact h0_not_tail (by simpa using this)
      let Pmid : T.1.Walk v₁ w := PmidRev.reverse
      have h0_not_Pmid : (0 : Fin (n + 3)) ∉ Pmid.support := by simpa [Pmid] using h0_not_mid
      have htop_not_Pmid : Fin.last (n + 2) ∉ Pmid.support := by simpa [Pmid] using htop_not_mid
      -- First bad pair from `walk_first_above` on `Ptail`
      rcases walk_first_above Ptail (le_refl v₁) hv₁top with ⟨a, b, hab, ha_supp, _, hav₁, hv₁b⟩
      have ha_ne_0 : a ≠ 0 := fun h => h0_not_tail (h ▸ ha_supp)
      have h0a : (0 : Fin (n + 3)) < a := lt_of_le_of_ne (Fin.zero_le a) ha_ne_0.symm
      have hbad1 : isBadPair T.1 ⟨(0, v₁), h0v₁⟩ ⟨(a, b), lt_of_le_of_lt hav₁ hv₁b⟩ :=
        ⟨h01, hab, h0a, hav₁, hv₁b⟩
      -- Second bad pair from `walk_first_ge` on `Pprefix = cons h01 Pmid`
      let Pprefix : T.1.Walk 0 w := SimpleGraph.Walk.cons h01 Pmid
      have htop_not_prefix : Fin.last (n + 2) ∉ Pprefix.support := by
        simp only [Pprefix, SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; simp at this, htop_not_Pmid⟩
      rcases walk_first_ge Pprefix h0w (le_refl w) with ⟨c, d, hcd, _, hd_supp, hcw, hwd⟩
      have hd_ne_top : d ≠ Fin.last (n + 2) := fun h => htop_not_prefix (h ▸ hd_supp)
      have hdtop : d < Fin.last (n + 2) := lt_of_le_of_ne (Fin.le_last d) hd_ne_top
      have hbad2 : isBadPair T.1 ⟨(c, d), lt_of_lt_of_le hcw hwd⟩ ⟨(w, Fin.last (n + 2)), hwtop⟩ :=
        ⟨hcd, hwtop_adj, hcw, hwd, hdtop⟩
      -- By uniqueness of bad pair, `hbad1 = hbad2`!
      have huniq := (badPairCount_eq_one_iff T.1).mp T.2.2
      have hEq : ((⟨(0, v₁), h0v₁⟩, ⟨(a, b), lt_of_le_of_lt hav₁ hv₁b⟩) :
          OrdEdge (n + 2) × OrdEdge (n + 2)) =
          (⟨(c, d), lt_of_lt_of_le hcw hwd⟩, ⟨(w, Fin.last (n + 2)), hwtop⟩) :=
        huniq.unique hbad1 hbad2
      have h1_eq : ((0 : Fin (n + 3)), v₁) = (c, d) :=
        congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.1.1) hEq
      have h2_eq : (a, b) = (w, Fin.last (n + 2)) :=
        congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.2.1) hEq
      have hc_eq : c = 0 := (Prod.mk.inj h1_eq).1.symm
      have hd_eq : d = v₁ := (Prod.mk.inj h1_eq).2.symm
      have ha_eq : a = w := (Prod.mk.inj h2_eq).1
      have hb_eq : b = Fin.last (n + 2) := (Prod.mk.inj h2_eq).2
      subst c; subst d; subst a; subst b
      -- Lift `Pmid` into `T.1.deleteEdges {s(0, v₁), s(w, last)}`
      have hreach_mid : (T.1.deleteEdges {s(0, v₁), s(w, Fin.last (n + 2))}).Reachable v₁ w := by
        have hlift : ∀ {x y : Fin (n + 3)} (q : T.1.Walk x y),
            (0 : Fin (n + 3)) ∉ q.support → Fin.last (n + 2) ∉ q.support →
            (T.1.deleteEdges {s(0, v₁), s(w, Fin.last (n + 2))}).Reachable x y := by
          intro x y q h0q htq
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons u₁ u₂ u₃ hu q' ih =>
            have h0q' : (0 : Fin (n + 3)) ∉ q'.support := fun hm => h0q (by simp [hm])
            have htq' : Fin.last (n + 2) ∉ q'.support := fun hm => htq (by simp [hm])
            have hu_del : (T.1.deleteEdges {s(0, v₁), s(w, Fin.last (n + 2))}).Adj u₁ u₂ := by
              refine SimpleGraph.deleteEdges_adj.mpr ⟨hu, ?_⟩
              intro hm
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hm
              rcases hm with (⟨rfl, _⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨rfl, _⟩)
              · exact h0q (by simp)
              · exact h0q (by simp [SimpleGraph.Walk.start_mem_support])
              · exact htq (by simp [SimpleGraph.Walk.start_mem_support])
              · exact htq (by simp)
            exact hu_del.reachable.trans (ih h0q' htq')
        exact hlift Pmid h0_not_Pmid htop_not_Pmid
      refine ⟨v₁, w, h0w, hav₁, hv₁top, h01, hwtop_adj, hreach_mid, ?_⟩
      intro e₁ e₂ hbad
      exact huniq.unique hbad hbad2

/-- Case 2 decomposition: any `T : Ext1Tree (n + 2)` with `¬ T.1.Adj 0 last` either comes from
`glue2aGraph` (`w = v₁`) or has `n = m + 1` and comes from `glueQuadGraph false` (`w < v₁`). -/
lemma ext1_case2_decomp {n : ℕ} (T : Ext1Tree (n + 2))
    (hnot : ¬ T.1.Adj 0 (Fin.last (n + 2))) :
    (∃ (k : Fin (n + 1)) (T₀ : Ext0Tree k.1) (T₂ : Ext0Tree (n - k.1)),
      T.1 = glue2aGraph k T₀.1 T₂.1) ∨
    (∃ (m : ℕ) (_hnm : n = m + 1) (q : Quad0 m),
      HEq T.1 (glueQuadGraph false q.1 q.2.1.1 q.2.2.1
        q.2.1.2.1.1 q.2.1.2.2.1 q.2.2.2.1.1 q.2.2.2.2.1)) := by
  classical
  let top : Fin (n + 3) := Fin.last (n + 2)
  rcases ext1_not_top_unique_badPair T hnot with
    ⟨v₁, w, h0w, hwv₁, hv₁top, h0v₁_adj, hwtop_adj, hmid_reach, hbp_uniq⟩
  have h0v₁ : (0 : Fin (n + 3)) < v₁ := lt_of_lt_of_le h0w hwv₁
  have hwtop : w < top := lt_of_le_of_lt hwv₁ hv₁top
  let E2 : Set (Sym2 (Fin (n + 3))) := {s(0, v₁), s(w, top)}
  let T2 := T.1.deleteEdges E2
  let V0 := Finset.univ.filter fun z : Fin (n + 3) => T2.Reachable 0 z
  let Vmid := Finset.univ.filter fun z : Fin (n + 3) => T2.Reachable v₁ z
  let Vlast := Finset.univ.filter fun z : Fin (n + 3) => T2.Reachable top z
  have h0_V0 : (0 : Fin (n + 3)) ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hv₁_Vmid : v₁ ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hw_Vmid : w ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmid_reach⟩
  have htop_Vlast : top ∈ Vlast := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
  -- V0, Vmid, Vlast partition Fin (n + 3) pairwise disjointly
  have hdisj_0_mid : ∀ z : Fin (n + 3), z ∈ V0 → z ∉ Vmid := by
    intro z hz0 hzm
    have hr : (T.1.deleteEdges {s(0, v₁)}).Reachable 0 v₁ :=
      ((Finset.mem_filter.mp hz0).2.trans (Finset.mem_filter.mp hzm).2.symm).mono
        (SimpleGraph.deleteEdges_anti (by intro x hx; exact Set.mem_insert_iff.mpr (Or.inl hx)))
    exact not_reachable_deleteEdge_of_isTree T.2.1 h0v₁_adj hr
  have hdisj_mid_last : ∀ z : Fin (n + 3), z ∈ Vmid → z ∉ Vlast := by
    intro z hzm hzl
    have hr : (T.1.deleteEdges {s(w, top)}).Reachable w top :=
      (hmid_reach.symm.trans ((Finset.mem_filter.mp hzm).2.trans (Finset.mem_filter.mp hzl).2.symm)).mono
        (SimpleGraph.deleteEdges_anti (by intro x hx; exact Set.mem_insert_of_mem _ hx))
    exact not_reachable_deleteEdge_of_isTree T.2.1 hwtop_adj hr
  have hdisj_0_last : ∀ z : Fin (n + 3), z ∈ V0 → z ∉ Vlast := by
    intro z hz0 hzl
    -- If 0 reaches top in T2, then since w reaches v₁ in T2 and w-top is an edge, 0 reaches v₁ in T\{s(0,v₁)}!
    have h0_top_del0v1 : (T.1.deleteEdges {s(0, v₁)}).Reachable 0 top :=
      ((Finset.mem_filter.mp hz0).2.trans (Finset.mem_filter.mp hzl).2.symm).mono
        (SimpleGraph.deleteEdges_anti (by intro x hx; exact Set.mem_insert_iff.mpr (Or.inl hx)))
    have hwtop_del0v1 : (T.1.deleteEdges {s(0, v₁)}).Adj w top := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hwtop_adj, ?_⟩
      intro hm
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
      rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ne_of_gt h0w h1
      · have := congrArg Fin.val h2; simp [top] at this
    have hmid_del0v1 : (T.1.deleteEdges {s(0, v₁)}).Reachable w v₁ :=
      hmid_reach.symm.mono (SimpleGraph.deleteEdges_anti (by intro x hx; exact Set.mem_insert_iff.mpr (Or.inl hx)))
    exact not_reachable_deleteEdge_of_isTree T.2.1 h0v₁_adj
      (h0_top_del0v1.trans (hwtop_del0v1.symm.reachable.trans hmid_del0v1))
  have hpart3 : ∀ z : Fin (n + 3), z ∈ V0 ∨ z ∈ Vmid ∨ z ∈ Vlast := by
    intro z
    rcases T.2.1.connected 0 z with ⟨p⟩
    have hstep : ∀ {x y : Fin (n + 3)} (q : T.1.Walk x y),
        (T2.Reachable 0 x ∨ T2.Reachable v₁ x ∨ T2.Reachable top x) →
        (T2.Reachable 0 y ∨ T2.Reachable v₁ y ∨ T2.Reachable top y) := by
      intro x y q hx
      induction q with
      | nil => exact hx
      | @cons a b c hab q' ih =>
        apply ih
        by_cases h1 : s(a, b) = s(0, v₁)
        · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr (Or.inl (SimpleGraph.Reachable.refl _))
          · exact Or.inl (SimpleGraph.Reachable.refl _)
        · by_cases h2 : s(a, b) = s(w, top)
          · rcases Sym2.eq_iff.mp h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact Or.inr (Or.inr (SimpleGraph.Reachable.refl _))
            · exact Or.inr (Or.inl hmid_reach)
          · have hab2 : T2.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, by
              simp [E2, h1, h2]⟩
            rcases hx with h0 | hm | ht
            · exact Or.inl (h0.trans hab2.reachable)
            · exact Or.inr (Or.inl (hm.trans hab2.reachable))
            · exact Or.inr (Or.inr (ht.trans hab2.reachable))
    rcases hstep p (Or.inl (SimpleGraph.Reachable.refl _)) with h0 | hm | ht
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))
  -- Bounds on V0, Vlast, and Vmid
  have hT2_ne_0v1 : ∀ {a b : Fin (n + 3)}, T2.Adj a b → s(a, b) ≠ s(0, v₁) := fun h he =>
    (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_insert_iff.mpr (Or.inl he))
  have hT2_ne_wtop : ∀ {a b : Fin (n + 3)}, T2.Adj a b → s(a, b) ≠ s(w, top) := fun h he =>
    (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr he))
  have hV0_lt_w : ∀ x ∈ V0, x < w := by
    intro x hx
    by_contra hnotx
    have hwx : w < x := lt_of_le_of_ne (le_of_not_gt hnotx) (fun h => hdisj_0_mid w (h ▸ hx) hw_Vmid)
    rcases (Finset.mem_filter.mp hx).2 with ⟨p⟩
    have hw_not : w ∉ p.support := fun hm =>
      hdisj_0_mid w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil w hm⟩⟩) hw_Vmid
    rcases walk_cross_edge p h0w hwx hw_not with ⟨a, b, hab2, _, hb_supp, haw, hwb⟩
    have hb0 : b ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil b hb_supp⟩⟩
    have hbtop : b < top := lt_of_le_of_ne (Fin.le_last b) (fun h => hdisj_0_last top (h ▸ hb0) htop_Vlast)
    have hbad : isBadPair T.1 ⟨(a, b), lt_trans haw hwb⟩ ⟨(w, top), hwtop⟩ :=
      ⟨(SimpleGraph.deleteEdges_adj.mp hab2).1, hwtop_adj, haw, le_of_lt hwb, hbtop⟩
    have h1 := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.1.1) (hbp_uniq _ _ hbad)
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    exact hT2_ne_0v1 hab2 rfl
  have hVlast_gt_v1 : ∀ z ∈ Vlast, v₁ < z := by
    intro z hz
    by_contra hnotz
    have hzv1 : z < v₁ := lt_of_le_of_ne (le_of_not_gt hnotz) (fun h => hdisj_mid_last v₁ hv₁_Vmid (h ▸ hz))
    rcases (Finset.mem_filter.mp hz).2.symm with ⟨p⟩
    have hv1_not : v₁ ∉ p.support := fun hm =>
      hdisj_mid_last v₁ hv₁_Vmid (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hz).2.trans ⟨p.takeUntil v₁ hm⟩⟩)
    rcases walk_cross_edge p hzv1 hv₁top hv1_not with ⟨c, d, hcd2, hc_supp, _, hcv1, hv1d⟩
    have hcL : c ∈ Vlast := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hz).2.trans ⟨p.takeUntil c hc_supp⟩⟩
    have h0c : (0 : Fin (n + 3)) < c := lt_of_le_of_ne (Fin.zero_le c) (fun h => hdisj_0_last 0 h0_V0 (h.symm ▸ hcL))
    have hbad : isBadPair T.1 ⟨(0, v₁), h0v₁⟩ ⟨(c, d), lt_trans hcv1 hv1d⟩ :=
      ⟨h0v₁_adj, (SimpleGraph.deleteEdges_adj.mp hcd2).1, h0c, le_of_lt hcv1, hv1d⟩
    have h2 := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.2.1) (hbp_uniq _ _ hbad)
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact hT2_ne_wtop hcd2 rfl
  have hVmid_bounds : ∀ u ∈ Vmid, w ≤ u ∧ u ≤ v₁ := by
    intro u hu
    constructor
    · by_contra hnotu
      have huw : u < w := lt_of_not_ge hnotu
      rcases ((Finset.mem_filter.mp hu).2.symm.trans hmid_reach) with ⟨p⟩
      rcases walk_first_ge p huw (le_refl w) with ⟨a, b, hab2, ha_supp, hb_supp, haw, hwb⟩
      have haM : a ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans ⟨p.takeUntil a ha_supp⟩⟩
      have hbM : b ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans ⟨p.takeUntil b hb_supp⟩⟩
      have hbtop : b < top := lt_of_le_of_ne (Fin.le_last b) (fun h => hdisj_mid_last top (h ▸ hbM) htop_Vlast)
      have hbad : isBadPair T.1 ⟨(a, b), lt_of_lt_of_le haw hwb⟩ ⟨(w, top), hwtop⟩ :=
        ⟨(SimpleGraph.deleteEdges_adj.mp hab2).1, hwtop_adj, haw, hwb, hbtop⟩
      have ha0 : a = 0 := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.1.1.1) (hbp_uniq _ _ hbad)
      exact hdisj_0_mid 0 h0_V0 (ha0 ▸ haM)
    · by_contra hnotu
      have hv1u : v₁ < u := lt_of_not_ge hnotu
      rcases (Finset.mem_filter.mp hu).2 with ⟨p⟩
      rcases walk_first_above p (le_refl v₁) hv1u with ⟨c, d, hcd2, hc_supp, hd_supp, hcv1, hv1d⟩
      have hcM : c ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil c hc_supp⟩⟩
      have hdM : d ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.takeUntil d hd_supp⟩⟩
      have h0c : (0 : Fin (n + 3)) < c := lt_of_le_of_ne (Fin.zero_le c) (fun h => hdisj_0_mid 0 h0_V0 (h.symm ▸ hcM))
      have hbad : isBadPair T.1 ⟨(0, v₁), h0v₁⟩ ⟨(c, d), lt_of_le_of_lt hcv1 hv1d⟩ :=
        ⟨h0v₁_adj, (SimpleGraph.deleteEdges_adj.mp hcd2).1, h0c, hcv1, hv1d⟩
      have hdtop : d = top := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.2.1.2) (hbp_uniq _ _ hbad)
      exact hdisj_mid_last top (hdtop ▸ hdM) htop_Vlast
  -- Exact interval characterizations of V0, Vmid, Vlast
  have hV0_iff : ∀ z : Fin (n + 3), z ∈ V0 ↔ 0 ≤ z.1 ∧ z.1 ≤ w.1 - 1 := by
    intro z
    constructor
    · intro hz; have : z.1 < w.1 := hV0_lt_w z hz; omega
    · intro hz
      rcases hpart3 z with h0 | hm | hl
      · exact h0
      · have := (hVmid_bounds z hm).1; have : w.1 ≤ z.1 := this; have : 0 < w.1 := h0w; omega
      · have : v₁.1 < z.1 := hVlast_gt_v1 z hl; have : w.1 ≤ v₁.1 := hwv₁; omega
  have hVmid_iff : ∀ z : Fin (n + 3), z ∈ Vmid ↔ w.1 ≤ z.1 ∧ z.1 ≤ v₁.1 := by
    intro z
    constructor
    · intro hz; exact hVmid_bounds z hz
    · intro hz
      rcases hpart3 z with h0 | hm | hl
      · have : z.1 < w.1 := hV0_lt_w z h0; omega
      · exact hm
      · have : v₁.1 < z.1 := hVlast_gt_v1 z hl; omega
  have hVlast_iff : ∀ z : Fin (n + 3), z ∈ Vlast ↔ v₁.1 + 1 ≤ z.1 ∧ z.1 ≤ n + 2 := by
    intro z
    constructor
    · intro hz; have : v₁.1 < z.1 := hVlast_gt_v1 z hz; omega
    · intro hz
      rcases hpart3 z with h0 | hm | hl
      · have : z.1 < w.1 := hV0_lt_w z h0; have : w.1 ≤ v₁.1 := hwv₁; omega
      · have : z.1 ≤ v₁.1 := (hVmid_bounds z hm).2; omega
      · exact hl
  -- No bad pair lies purely inside V0, Vmid, or Vlast
  have hnobad0 : ∀ e₁ e₂ : OrdEdge (n + 2), isBadPair T.1 e₁ e₂ →
      ¬ (e₁.1.1 ∈ V0 ∧ e₁.1.2 ∈ V0 ∧ e₂.1.1 ∈ V0 ∧ e₂.1.2 ∈ V0) := by
    intro e₁ e₂ hb ⟨_, hv, _, _⟩
    have hv_eq : e₁.1.2 = v₁ := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.1.1.2) (hbp_uniq _ _ hb)
    exact hdisj_0_mid v₁ (hv_eq ▸ hv) hv₁_Vmid
  have hnobadM : ∀ e₁ e₂ : OrdEdge (n + 2), isBadPair T.1 e₁ e₂ →
      ¬ (e₁.1.1 ∈ Vmid ∧ e₁.1.2 ∈ Vmid ∧ e₂.1.1 ∈ Vmid ∧ e₂.1.2 ∈ Vmid) := by
    intro e₁ e₂ hb ⟨h0, _, _, _⟩
    have h0_eq : e₁.1.1 = 0 := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.1.1.1) (hbp_uniq _ _ hb)
    exact hdisj_0_mid 0 h0_V0 (h0_eq ▸ h0)
  have hnobadL : ∀ e₁ e₂ : OrdEdge (n + 2), isBadPair T.1 e₁ e₂ →
      ¬ (e₁.1.1 ∈ Vlast ∧ e₁.1.2 ∈ Vlast ∧ e₂.1.1 ∈ Vlast ∧ e₂.1.2 ∈ Vlast) := by
    intro e₁ e₂ hb ⟨h0, _, _, _⟩
    have h0_eq : e₁.1.1 = 0 := congrArg (fun p : OrdEdge (n + 2) × OrdEdge (n + 2) => p.1.1.1) (hbp_uniq _ _ hb)
    exact hdisj_0_last 0 h0_V0 (h0_eq ▸ h0)
  -- Split on w = v₁ (Case 2a) vs w < v₁ (Case 2b)
  rcases eq_or_lt_of_le hwv₁ with hweq | hwlt
  · -- Case 2a: w = v₁
    left
    subst hweq
    have h0w' : 0 < w.1 := h0w
    have hwtop' : w.1 < n + 2 := hv₁top
    let kF : Fin (n + 1) := ⟨w.1 - 1, by omega⟩
    have hcard0 : V0.card = kF.1 + 1 := by
      have := card_Icc_fin (Nat.zero_le (w.1 - 1)) (by omega : w.1 - 1 ≤ n + 2) V0 hV0_iff
      simpa [kF] using this
    have hcardL : Vlast.card = n - kF.1 + 1 := by
      have := card_Icc_fin (show w.1 + 1 ≤ n + 2 by omega) (le_refl (n + 2)) Vlast hVlast_iff
      have hsub : n + 2 - (w.1 + 1) + 1 = n - kF.1 + 1 := by dsimp [kF]; omega
      rwa [hsub] at this
    let T₀ : Ext0Tree kF.1 :=
      ⟨inducedFinGraph T.1 V0 hcard0,
        inducedFinGraph_isTree_of_component T.2.1 hcard0 (component_internal_walks E2 0 V0 (fun z => by simp [V0, T2])),
        by
          rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
          rw [isBadPair_inducedFinGraph_iff] at hb
          exact hnobad0 _ _ hb ⟨(V0.orderIsoOfFin hcard0 e₁.1.1).2, (V0.orderIsoOfFin hcard0 e₁.1.2).2,
            (V0.orderIsoOfFin hcard0 e₂.1.1).2, (V0.orderIsoOfFin hcard0 e₂.1.2).2⟩⟩
    let T₂ : Ext0Tree (n - kF.1) :=
      ⟨inducedFinGraph T.1 Vlast hcardL,
        inducedFinGraph_isTree_of_component T.2.1 hcardL (component_internal_walks E2 top Vlast (fun z => by simp [Vlast, T2])),
        by
          rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
          rw [isBadPair_inducedFinGraph_iff] at hb
          exact hnobadL _ _ hb ⟨(Vlast.orderIsoOfFin hcardL e₁.1.1).2, (Vlast.orderIsoOfFin hcardL e₁.1.2).2,
            (Vlast.orderIsoOfFin hcardL e₂.1.1).2, (Vlast.orderIsoOfFin hcardL e₂.1.2).2⟩⟩
    have hIso0 : ∀ i : Fin (kF.1 + 1), (V0.orderIsoOfFin hcard0 i).1 = ⟨i.1, by omega⟩ := fun i =>
      Fin.ext (by
        have := orderIsoOfFin_Icc_val (Nat.zero_le (w.1 - 1)) (by omega : w.1 - 1 ≤ n + 2) rfl V0 hV0_iff hcard0 i
        simpa using this)
    have hIsoL : ∀ i : Fin (n - kF.1 + 1), (Vlast.orderIsoOfFin hcardL i).1 = ⟨kF.1 + 2 + i.1, by omega⟩ := fun i =>
      Fin.ext (by
        have := orderIsoOfFin_Icc_val (show w.1 + 1 ≤ n + 2 by omega) (le_refl (n + 2)) (by dsimp [kF]; omega) Vlast hVlast_iff hcardL i
        have hk2 : kF.1 + 2 = w.1 + 1 := by dsimp [kF]; omega
        simpa [hk2] using this)
    have hw_eq : (⟨kF.1 + 1, by omega⟩ : Fin (n + 3)) = w := Fin.ext (by dsimp [kF]; omega)
    refine ⟨kF, T₀, T₂, ?_⟩
    ext u v
    constructor
    · intro huv
      by_cases hE : s(u, v) ∈ E2
      · simp only [E2, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hE
        rcases hE with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, hw_eq.symm⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw_eq.symm, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw_eq.symm, rfl⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hw_eq.symm⟩))))
      · have huv2 : T2.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hE⟩
        rcases hpart3 u with hu0 | hum | hul
        · have hv0 : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu0).2.trans huv2.reachable⟩
          have hu' := ((hV0_iff u).mp hu0).2; have hv' := ((hV0_iff v).mp hv0).2
          refine Or.inl ⟨by dsimp [kF]; omega, by dsimp [kF]; omega, ?_⟩
          rw [inducedFinGraph_adj, hIso0, hIso0]; exact huv
        · have hvm : v ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hum).2.trans huv2.reachable⟩
          have huw : u = w := Fin.ext (by have := (hVmid_iff u).mp hum; omega)
          have hvw : v = w := Fin.ext (by have := (hVmid_iff v).mp hvm; omega)
          subst huw; subst hvw; exact absurd huv (T.1.loopless.irrefl _)
        · have hvl : v ∈ Vlast := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hul).2.trans huv2.reachable⟩
          have hu' := ((hVlast_iff u).mp hul).1; have hv' := ((hVlast_iff v).mp hvl).1
          refine Or.inr (Or.inl ⟨by dsimp [kF]; omega, by dsimp [kF]; omega, ?_⟩)
          rw [inducedFinGraph_adj, hIsoL, hIsoL]
          have h1 : (⟨kF.1 + 2 + (u.1 - (kF.1 + 2)), by omega⟩ : Fin (n + 3)) = u := Fin.ext (by dsimp [kF]; omega)
          have h2 : (⟨kF.1 + 2 + (v.1 - (kF.1 + 2)), by omega⟩ : Fin (n + 3)) = v := Fin.ext (by dsimp [kF]; omega)
          rwa [h1, h2]
    · rintro (⟨hu, hv, h0⟩ | ⟨hu, hv, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [inducedFinGraph_adj, hIso0, hIso0] at h0; exact h0
      · rw [inducedFinGraph_adj, hIsoL, hIsoL] at h2
        have h1 : (⟨kF.1 + 2 + (u.1 - (kF.1 + 2)), by omega⟩ : Fin (n + 3)) = u := Fin.ext (by dsimp; omega)
        have h2' : (⟨kF.1 + 2 + (v.1 - (kF.1 + 2)), by omega⟩ : Fin (n + 3)) = v := Fin.ext (by dsimp; omega)
        rwa [h1, h2'] at h2
      · rw [hw_eq]; exact h0v₁_adj
      · rw [hw_eq]; exact h0v₁_adj.symm
      · rw [hw_eq]; exact hwtop_adj
      · rw [hw_eq]; exact hwtop_adj.symm
  · -- Case 2b: w < v₁, so 0 < w < v₁ < n + 2, hence n = m + 1
    right
    have h0w' : 0 < w.1 := h0w
    have hwv1' : w.1 < v₁.1 := hwlt
    have hv1top' : v₁.1 < n + 2 := hv₁top
    have hn_ge1 : 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    -- Vmid is an Ext0Tree of size ≥ 2 with min = w and max = v₁
    have hcardM_eq : Vmid.card = (v₁.1 - w.1 - 1 + 1) + 1 := by
      have := card_Icc_fin (le_of_lt hwv1') (by omega : v₁.1 ≤ m + 3) Vmid hVmid_iff
      omega
    let Tm_len := v₁.1 - w.1 - 1
    let TM : Ext0Tree (Tm_len + 1) :=
      ⟨inducedFinGraph T.1 Vmid hcardM_eq,
        inducedFinGraph_isTree_of_component T.2.1 hcardM_eq (component_internal_walks E2 v₁ Vmid (fun z => by simp [Vmid, T2])),
        by
          rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
          rw [isBadPair_inducedFinGraph_iff] at hb
          exact hnobadM _ _ hb ⟨(Vmid.orderIsoOfFin hcardM_eq e₁.1.1).2,
            (Vmid.orderIsoOfFin hcardM_eq e₁.1.2).2,
            (Vmid.orderIsoOfFin hcardM_eq e₂.1.1).2,
            (Vmid.orderIsoOfFin hcardM_eq e₂.1.2).2⟩⟩
    obtain ⟨⟨kM, TM₁, TM₂⟩, hTM_eq⟩ := (ext0TreeSuccEquiv Tm_len).symm.surjective TM
    have hTM_val : TM.1 = glue2Graph kM TM₁.1 TM₂.1 := (congrArg Subtype.val hTM_eq).symm
    have hIsoM : ∀ i : Fin (Tm_len + 2), (Vmid.orderIsoOfFin hcardM_eq i).1 = ⟨w.1 + i.1, by omega⟩ := fun i =>
      Fin.ext (by
        have := orderIsoOfFin_Icc_val (le_of_lt hwv1') (by omega : v₁.1 ≤ m + 3) (by change Tm_len + 2 = v₁.1 - w.1 + 1; dsimp [Tm_len]; omega) Vmid hVmid_iff hcardM_eq i
        simpa using this)
    let p := w.1 - 1
    let q := w.1 + kM.1
    let r := v₁.1
    have hp_lt_q : p < q := by omega
    have hq_lt_r : q < r := by dsimp [q, r, Tm_len]; omega
    let sF : Fin (m + 1) := ⟨q - 1, by omega⟩
    let aF : Fin (sF.1 + 1) := ⟨p, by dsimp [sF]; omega⟩
    let cF : Fin (m - sF.1 + 1) := ⟨r - (q + 1), by dsimp [sF]; omega⟩
    have hkM_eq : kM.1 = sF.1 - aF.1 := by dsimp [sF, aF, p, q]; omega
    have hTM2_len : Tm_len - kM.1 = cF.1 := by dsimp [Tm_len, cF, q, r]; omega
    have hcard0 : V0.card = aF.1 + 1 := by
      have := card_Icc_fin (Nat.zero_le p) (by omega : p ≤ m + 3) V0 hV0_iff
      simpa [aF] using this
    have hcard3 : Vlast.card = m - sF.1 - cF.1 + 1 := by
      have := card_Icc_fin (show r + 1 ≤ m + 3 by omega) (le_refl (m + 3)) Vlast hVlast_iff
      have hsub : m + 3 - (r + 1) + 1 = m - sF.1 - cF.1 + 1 := by dsimp [sF, cF, r]; omega
      rwa [hsub] at this
    let T₀ : Ext0Tree aF.1 :=
      ⟨inducedFinGraph T.1 V0 hcard0,
        inducedFinGraph_isTree_of_component T.2.1 hcard0 (component_internal_walks E2 0 V0 (fun z => by simp [V0, T2])),
        by
          rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
          rw [isBadPair_inducedFinGraph_iff] at hb
          exact hnobad0 _ _ hb ⟨(V0.orderIsoOfFin hcard0 e₁.1.1).2, (V0.orderIsoOfFin hcard0 e₁.1.2).2,
            (V0.orderIsoOfFin hcard0 e₂.1.1).2, (V0.orderIsoOfFin hcard0 e₂.1.2).2⟩⟩
    let T₁ : Ext0Tree (sF.1 - aF.1) := hkM_eq ▸ TM₁
    let T₂ : Ext0Tree cF.1 := hTM2_len ▸ TM₂
    let T₃ : Ext0Tree (m - sF.1 - cF.1) :=
      ⟨inducedFinGraph T.1 Vlast hcard3,
        inducedFinGraph_isTree_of_component T.2.1 hcard3 (component_internal_walks E2 top Vlast (fun z => by simp [Vlast, T2])),
        by
          rw [badPairCount_eq_zero_iff]; intro e₁ e₂ hb
          rw [isBadPair_inducedFinGraph_iff] at hb
          exact hnobadL _ _ hb ⟨(Vlast.orderIsoOfFin hcard3 e₁.1.1).2, (Vlast.orderIsoOfFin hcard3 e₁.1.2).2,
            (Vlast.orderIsoOfFin hcard3 e₂.1.1).2, (Vlast.orderIsoOfFin hcard3 e₂.1.2).2⟩⟩
    have hIso0 : ∀ i : Fin (aF.1 + 1), (V0.orderIsoOfFin hcard0 i).1 = ⟨i.1, by omega⟩ := fun i =>
      Fin.ext (by
        have := orderIsoOfFin_Icc_val (Nat.zero_le p) (by omega : p ≤ m + 3) rfl V0 hV0_iff hcard0 i
        simpa using this)
    have hIso3 : ∀ i : Fin (m - sF.1 - cF.1 + 1), (Vlast.orderIsoOfFin hcard3 i).1 = ⟨sF.1 + 3 + cF.1 + i.1, by omega⟩ := fun i =>
      Fin.ext (by
        have := orderIsoOfFin_Icc_val (show r + 1 ≤ m + 3 by omega) (le_refl (m + 3)) (by dsimp [sF, cF]; omega) Vlast hVlast_iff hcard3 i
        have hr' : sF.1 + 3 + cF.1 = r + 1 := by dsimp [sF, cF]; omega
        simpa [hr'] using this)
    have hT1_adj : ∀ (i j : Fin (sF.1 - aF.1 + 1)),
        T₁.1.Adj i j ↔ TM₁.1.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ :=
      ext0Tree_cast_adj hkM_eq TM₁
    have hT2_adj : ∀ (i j : Fin (cF.1 + 1)),
        T₂.1.Adj i j ↔ TM₂.1.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ :=
      ext0Tree_cast_adj hTM2_len TM₂
    have hv1_eq : (⟨sF.1 + 2 + cF.1, by omega⟩ : Fin (m + 4)) = v₁ := Fin.ext (by dsimp [sF, cF, r]; omega)
    have hw_eq : (⟨aF.1 + 1, by omega⟩ : Fin (m + 4)) = w := Fin.ext (by dsimp [aF, p]; omega)
    suffices hG_eq : T.1 = glueQuadGraph false sF aF cF T₀.1 T₁.1 T₂.1 T₃.1 by
      exact ⟨m, rfl, ⟨sF, ⟨aF, T₀, T₁⟩, ⟨cF, T₂, T₃⟩⟩, heq_of_eq hG_eq⟩
    ext u v
    have hMidAdj : ∀ (hu : w.1 ≤ u.1 ∧ u.1 ≤ v₁.1) (hv : w.1 ≤ v.1 ∧ v.1 ≤ v₁.1),
        T.1.Adj u v ↔
          (glue2Graph kM TM₁.1 TM₂.1).Adj ⟨u.1 - w.1, by dsimp [Tm_len]; omega⟩
            ⟨v.1 - w.1, by dsimp [Tm_len]; omega⟩ := by
      intro hu hv
      have h1 := congrArg (fun G : SimpleGraph (Fin (Tm_len + 2)) =>
        G.Adj ⟨u.1 - w.1, by dsimp [Tm_len]; omega⟩ ⟨v.1 - w.1, by dsimp [Tm_len]; omega⟩) hTM_val
      have h2 : TM.1.Adj ⟨u.1 - w.1, by dsimp [Tm_len]; omega⟩ ⟨v.1 - w.1, by dsimp [Tm_len]; omega⟩ ↔ T.1.Adj u v := by
        change (inducedFinGraph T.1 Vmid hcardM_eq).Adj _ _ ↔ _
        rw [inducedFinGraph_adj, hIsoM, hIsoM]
        have hu' : (⟨w.1 + (u.1 - w.1), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
        have hv' : (⟨w.1 + (v.1 - w.1), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
        rw [hu', hv']
      exact h2.symm.trans h1.to_iff
    constructor
    · intro huv
      by_cases hE : s(u, v) ∈ E2
      · simp only [E2, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at hE
        rcases hE with (⟨hu, hv⟩ | ⟨hu, hv⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩)
        · right; right; right; right; left; exact ⟨hu, hv.trans hv1_eq.symm⟩
        · right; right; right; right; right; left; exact ⟨hu.trans hv1_eq.symm, hv⟩
        · right; right; right; right; right; right; left; exact ⟨hu.trans hw_eq.symm, hv⟩
        · right; right; right; right; right; right; right; left; exact ⟨hu, hv.trans hw_eq.symm⟩
      · have huv2 : T2.Adj u v := SimpleGraph.deleteEdges_adj.mpr ⟨huv, hE⟩
        rcases hpart3 u with hu0 | hum | hul
        · have hv0 : v ∈ V0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu0).2.trans huv2.reachable⟩
          refine Or.inl ⟨((hV0_iff u).mp hu0).2, ((hV0_iff v).mp hv0).2, ?_⟩
          rw [inducedFinGraph_adj, hIso0, hIso0]; exact huv
        · have hvm : v ∈ Vmid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hum).2.trans huv2.reachable⟩
          have hu' := (hVmid_iff u).mp hum; have hv' := (hVmid_iff v).mp hvm
          have hM := (hMidAdj hu' hv').mp huv
          rcases hM with ⟨hu1, hv1, h1⟩ | ⟨hu2, hv2, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine Or.inr (Or.inl ⟨⟨by dsimp [aF, p]; omega, by dsimp [sF, q]; dsimp at hu1; omega⟩,
              ⟨by dsimp [aF, p]; omega, by dsimp [sF, q]; dsimp at hv1; omega⟩, ?_⟩)
            rw [hT1_adj]
            have ha : (⟨u.1 - (aF.1 + 1), by dsimp [aF, p]; dsimp at hu1; omega⟩ : Fin (kM.1 + 1)) = ⟨u.1 - w.1, by dsimp at hu1; omega⟩ :=
              Fin.ext (by dsimp [aF, p]; omega)
            have hb : (⟨v.1 - (aF.1 + 1), by dsimp [aF, p]; dsimp at hv1; omega⟩ : Fin (kM.1 + 1)) = ⟨v.1 - w.1, by dsimp at hv1; omega⟩ :=
              Fin.ext (by dsimp [aF, p]; omega)
            change TM₁.1.Adj ⟨u.1 - (aF.1 + 1), _⟩ ⟨v.1 - (aF.1 + 1), _⟩
            rw [ha, hb]; exact h1
          · refine Or.inr (Or.inr (Or.inl ⟨⟨by dsimp [sF, q]; dsimp at hu2; omega, by dsimp [sF, cF, r]; omega⟩,
              ⟨by dsimp [sF, q]; dsimp at hv2; omega, by dsimp [sF, cF, r]; omega⟩, ?_⟩))
            rw [hT2_adj]
            have ha : (⟨u.1 - (sF.1 + 1 + 1), by dsimp [sF, q, Tm_len]; omega⟩ : Fin (Tm_len - kM.1 + 1)) =
                ⟨u.1 - w.1 - (kM.1 + 1), by dsimp [Tm_len]; omega⟩ := Fin.ext (by dsimp [sF, q]; omega)
            have hb : (⟨v.1 - (sF.1 + 1 + 1), by dsimp [sF, q, Tm_len]; omega⟩ : Fin (Tm_len - kM.1 + 1)) =
                ⟨v.1 - w.1 - (kM.1 + 1), by dsimp [Tm_len]; omega⟩ := Fin.ext (by dsimp [sF, q]; omega)
            change TM₂.1.Adj ⟨u.1 - (sF.1 + 1 + 1), _⟩ ⟨v.1 - (sF.1 + 1 + 1), _⟩
            rw [ha, hb]; exact h2
          · right; right; right; right; right; right; right; right
            simp only [Bool.false_eq_true, ↓reduceIte]
            left
            have huw : u = ⟨aF.1 + 1, by omega⟩ := Fin.ext (by
              have hv := congrArg Fin.val h1; simp only [Fin.val_zero] at hv; dsimp [aF, p] at hv ⊢; omega)
            have hvv1 : v = ⟨sF.1 + 2 + cF.1, by omega⟩ := Fin.ext (by
              have hv := congrArg Fin.val h2; simp only [Fin.val_last] at hv; dsimp [Tm_len, sF, cF, r] at hv ⊢; omega)
            exact ⟨huw, hvv1⟩
          · right; right; right; right; right; right; right; right
            simp only [Bool.false_eq_true, ↓reduceIte]
            right
            have huv1 : u = ⟨sF.1 + 2 + cF.1, by omega⟩ := Fin.ext (by
              have hv := congrArg Fin.val h1; simp only [Fin.val_last] at hv; dsimp [Tm_len, sF, cF, r] at hv ⊢; omega)
            have hvw : v = ⟨aF.1 + 1, by omega⟩ := Fin.ext (by
              have hv := congrArg Fin.val h2; simp only [Fin.val_zero] at hv; dsimp [aF, p] at hv ⊢; omega)
            exact ⟨huv1, hvw⟩
        · have hvl : v ∈ Vlast := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hul).2.trans huv2.reachable⟩
          have hu' := (hVlast_iff u).mp hul; have hv' := (hVlast_iff v).mp hvl
          refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [sF, cF, r]; omega, by dsimp [sF, cF, r]; omega, ?_⟩)))
          rw [inducedFinGraph_adj, hIso3, hIso3]
          have h1 : (⟨sF.1 + 3 + cF.1 + (u.1 - (sF.1 + 2 + cF.1 + 1)), by dsimp [sF, cF, r]; omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp [sF, cF, r]; omega)
          have h2 : (⟨sF.1 + 3 + cF.1 + (v.1 - (sF.1 + 2 + cF.1 + 1)), by dsimp [sF, cF, r]; omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp [sF, cF, r]; omega)
          rwa [h1, h2]
    · rintro (⟨hu, hv, h0⟩ | ⟨hu, hv, h1⟩ | ⟨hu, hv, h2⟩ | ⟨hu, hv, h3⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hlast)
      · rw [inducedFinGraph_adj, hIso0, hIso0] at h0; exact h0
      · rw [hT1_adj] at h1
        have hu' : w.1 ≤ u.1 ∧ u.1 ≤ v₁.1 := by dsimp [aF, sF, p, q] at hu; omega
        have hv' : w.1 ≤ v.1 ∧ v.1 ≤ v₁.1 := by dsimp [aF, sF, p, q] at hv; omega
        refine (hMidAdj hu' hv').mpr (Or.inl ⟨by dsimp [sF, q] at hu ⊢; omega, by dsimp [sF, q] at hv ⊢; omega, ?_⟩)
        have ha : (⟨u.1 - (aF.1 + 1), by dsimp [aF, p, sF, q] at hu ⊢; omega⟩ : Fin (kM.1 + 1)) = ⟨u.1 - w.1, by dsimp [sF, q] at hu ⊢; omega⟩ :=
          Fin.ext (by dsimp [aF, p]; omega)
        have hb : (⟨v.1 - (aF.1 + 1), by dsimp [aF, p, sF, q] at hv ⊢; omega⟩ : Fin (kM.1 + 1)) = ⟨v.1 - w.1, by dsimp [sF, q] at hv ⊢; omega⟩ :=
          Fin.ext (by dsimp [aF, p]; omega)
        change TM₁.1.Adj ⟨u.1 - w.1, _⟩ ⟨v.1 - w.1, _⟩
        rw [← ha, ← hb]; exact h1
      · rw [hT2_adj] at h2
        have hu' : w.1 ≤ u.1 ∧ u.1 ≤ v₁.1 := by dsimp [sF, cF, q, r] at hu; omega
        have hv' : w.1 ≤ v.1 ∧ v.1 ≤ v₁.1 := by dsimp [sF, cF, q, r] at hv; omega
        refine (hMidAdj hu' hv').mpr (Or.inr (Or.inl ⟨by dsimp [sF, q] at hu ⊢; omega, by dsimp [sF, q] at hv ⊢; omega, ?_⟩))
        have ha : (⟨u.1 - (sF.1 + 1 + 1), by dsimp [sF, q, Tm_len]; omega⟩ : Fin (Tm_len - kM.1 + 1)) =
            ⟨u.1 - w.1 - (kM.1 + 1), by dsimp [Tm_len]; omega⟩ := Fin.ext (by dsimp [sF, q]; omega)
        have hb : (⟨v.1 - (sF.1 + 1 + 1), by dsimp [sF, q, Tm_len]; omega⟩ : Fin (Tm_len - kM.1 + 1)) =
            ⟨v.1 - w.1 - (kM.1 + 1), by dsimp [Tm_len]; omega⟩ := Fin.ext (by dsimp [sF, q]; omega)
        change TM₂.1.Adj ⟨u.1 - w.1 - (kM.1 + 1), _⟩ ⟨v.1 - w.1 - (kM.1 + 1), _⟩
        rw [← ha, ← hb]; exact h2
      · rw [inducedFinGraph_adj, hIso3, hIso3] at h3
        have ha : (⟨sF.1 + 3 + cF.1 + (u.1 - (sF.1 + 2 + cF.1 + 1)), by omega⟩ : Fin (m + 4)) = u := Fin.ext (by dsimp; omega)
        have hb : (⟨sF.1 + 3 + cF.1 + (v.1 - (sF.1 + 2 + cF.1 + 1)), by omega⟩ : Fin (m + 4)) = v := Fin.ext (by dsimp; omega)
        rwa [ha, hb] at h3
      · rw [hv1_eq]; exact h0v₁_adj
      · rw [hv1_eq]; exact h0v₁_adj.symm
      · rw [hw_eq]; exact hwtop_adj
      · rw [hw_eq]; exact hwtop_adj.symm
      · simp only [Bool.false_eq_true, ↓reduceIte] at hlast
        rcases hlast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hw_eq, hv1_eq] at hMidAdj ⊢
          refine (hMidAdj ⟨le_rfl, le_of_lt hwlt⟩ ⟨le_of_lt hwlt, le_rfl⟩).mpr ?_
          right; right; left
          exact ⟨Fin.ext (by simp), Fin.ext (by simp [Tm_len]; omega)⟩
        · rw [hw_eq, hv1_eq] at hMidAdj ⊢
          refine (hMidAdj ⟨le_of_lt hwlt, le_rfl⟩ ⟨le_rfl, le_of_lt hwlt⟩).mpr ?_
          right; right; right
          exact ⟨Fin.ext (by simp [Tm_len]; omega), Fin.ext (by simp)⟩

/-- Base cases `n = 0, 1, 2`. -/
lemma card_ext1Tree_zero : Fintype.card (Ext1Tree 0) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun T => ?_⟩
  have h0 : badPairCount T.1 = 0 := by
    rw [badPairCount_eq_zero_iff]
    intro e₁ e₂ h; have := h.2.2.1; omega
  have := T.2.2; omega

lemma card_ext1Tree_one : Fintype.card (Ext1Tree 1) = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun T => ?_⟩
  have h0 : badPairCount T.1 = 0 := by
    rw [badPairCount_eq_zero_iff]
    intro e₁ e₂ h
    have h1 : e₁.1.1.1 < e₂.1.1.1 := h.2.2.1
    have h2 : e₂.1.1.1 ≤ e₁.1.2.1 := h.2.2.2.1
    have h3 : e₁.1.2.1 < e₂.1.2.1 := h.2.2.2.2
    omega
  have := T.2.2; omega

lemma card_ext1Tree_two : Fintype.card (Ext1Tree 2) = 1 := by
  have h0_tree : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b => ?_⟩, ?_⟩
    · have : a = b := Fin.ext (by omega); subst this; exact SimpleGraph.Reachable.refl _
    · have hemp : (⊥ : SimpleGraph (Fin 1)).edgeSet = ∅ := by
        ext e; refine Sym2.ind (fun u v => ?_) e; simp
      rw [hemp]; simp
  have h0_bad : badPairCount (⊥ : SimpleGraph (Fin 1)) = 0 := by
    rw [badPairCount_eq_zero_iff]; intro e₁ e₂ h; exact h.1
  let Tstar : Ext1Tree 2 :=
    ⟨glue2aGraph (0 : Fin 1) ⊥ ⊥, glue2aGraph_isTree 0 h0_tree h0_tree,
      badPairCount_glue2aGraph 0 h0_bad h0_bad⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨Tstar, fun T => ?_⟩
  by_cases htop : T.1.Adj 0 (Fin.last 2)
  · exfalso
    have hcontig : ∀ x y : Fin 3,
        (T.1.deleteEdges {s(0, Fin.last 2)}).Reachable 0 x →
        ¬ (T.1.deleteEdges {s(0, Fin.last 2)}).Reachable 0 y → x < y := by
      intro x y hx hy
      by_contra hnot
      have hyx : y < x := lt_of_le_of_ne (le_of_not_gt hnot) (fun h => hy (h ▸ hx))
      rcases ext1_case1b_decomp T htop hx hy hyx with ⟨m, hnm, _⟩
      omega
    rcases eq_glue2Graph_of_contiguous T.2.1 htop hcontig with ⟨k, T₁, T₂, hT₁, hT₂, hEq⟩
    have hbad := T.2.2
    rw [hEq, badPairCount_glue2Graph] at hbad
    have hb1 : badPairCount T₁ = 0 := by
      rw [badPairCount_eq_zero_iff]; intro e₁ e₂ h
      have h1 : e₁.1.1.1 < e₂.1.1.1 := h.2.2.1
      have h2 : e₂.1.1.1 ≤ e₁.1.2.1 := h.2.2.2.1
      have h3 : e₁.1.2.1 < e₂.1.2.1 := h.2.2.2.2
      omega
    have hb2 : badPairCount T₂ = 0 := by
      rw [badPairCount_eq_zero_iff]; intro e₁ e₂ h
      have h1 : e₁.1.1.1 < e₂.1.1.1 := h.2.2.1
      have h2 : e₂.1.1.1 ≤ e₁.1.2.1 := h.2.2.2.1
      have h3 : e₁.1.2.1 < e₂.1.2.1 := h.2.2.2.2
      omega
    omega
  · rcases ext1_case2_decomp T htop with ⟨k, T₀, T₂, hEq⟩ | ⟨m, hnm, _⟩
    · apply Subtype.ext
      rw [hEq]
      have hk0 : k = 0 := Fin.ext (by omega)
      subst hk0
      have hT0 : T₀.1 = ⊥ := by
        ext a b; have : a = b := Fin.ext (by omega); subst this; simp
      have hT2 : T₂.1 = ⊥ := by
        ext a b; have : a = b := Fin.ext (by omega); subst this; simp
      rw [hT0, hT2]
    · omega

/-- Full 4-way bijection for `Ext1Tree (m + 3)`. -/
noncomputable def ext1TreeSucc3Equiv (m : ℕ) :
    Ext1Tree (m + 3) ≃
      ((Σ k : Fin (m + 3), Ext1Tree k.1 × Ext0Tree (m + 2 - k.1)) ⊕
       (Σ k : Fin (m + 3), Ext0Tree k.1 × Ext1Tree (m + 2 - k.1))) ⊕
      ((Σ k : Fin (m + 2), Ext0Tree k.1 × Ext0Tree (m + 1 - k.1)) ⊕
       (Bool × Quad0 m)) := by
  let S :=
    ((Σ k : Fin (m + 3), Ext1Tree k.1 × Ext0Tree (m + 2 - k.1)) ⊕
     (Σ k : Fin (m + 3), Ext0Tree k.1 × Ext1Tree (m + 2 - k.1))) ⊕
    ((Σ k : Fin (m + 2), Ext0Tree k.1 × Ext0Tree (m + 1 - k.1)) ⊕
     (Bool × Quad0 m))
  let fwd : S → Ext1Tree (m + 3)
    | Sum.inl (Sum.inl ⟨k, T₁, T₂⟩) =>
      ⟨glue2Graph k T₁.1 T₂.1, glue2Graph_isTree k T₁.2.1 T₂.2.1, by
        rw [badPairCount_glue2Graph, T₁.2.2, T₂.2.2]⟩
    | Sum.inl (Sum.inr ⟨k, T₁, T₂⟩) =>
      ⟨glue2Graph k T₁.1 T₂.1, glue2Graph_isTree k T₁.2.1 T₂.2.1, by
        rw [badPairCount_glue2Graph, T₁.2.2, T₂.2.2]⟩
    | Sum.inr (Sum.inl ⟨k, T₀, T₂⟩) =>
      ⟨glue2aGraph k T₀.1 T₂.1, glue2aGraph_isTree k T₀.2.1 T₂.2.1,
        badPairCount_glue2aGraph k T₀.2.2 T₂.2.2⟩
    | Sum.inr (Sum.inr ⟨useTop, ⟨s, ⟨a, T₀, T₁⟩, ⟨c, T₂, T₃⟩⟩⟩) =>
      ⟨glueQuadGraph useTop s a c T₀.1 T₁.1 T₂.1 T₃.1,
        glueQuadGraph_isTree useTop s a c T₀.2.1 T₁.2.1 T₂.2.1 T₃.2.1,
        badPairCount_glueQuadGraph useTop s a c T₀.2.2 T₁.2.2 T₂.2.2 T₃.2.2⟩
  -- Helper: glue2Graph injectivity for trees
  have hglue2_inj : ∀ (k k' : Fin (m + 3))
      (T₁ : SimpleGraph (Fin (k.1 + 1))) (T₂ : SimpleGraph (Fin (m + 2 - k.1 + 1)))
      (T₁' : SimpleGraph (Fin (k'.1 + 1))) (T₂' : SimpleGraph (Fin (m + 2 - k'.1 + 1))),
      T₁.IsTree → T₁'.IsTree →
      glue2Graph k T₁ T₂ = glue2Graph k' T₁' T₂' →
      k = k' ∧ HEq T₁ T₁' ∧ HEq T₂ T₂' := by
    intro k k' T₁ T₂ T₁' T₂' hT₁ hT₁' hG
    have hk_eq : k = k' := by
      apply Fin.ext; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hR := (glue2Graph_deleteTop_left k' T₁' T₂' hT₁' ⟨k'.1, by omega⟩).mpr (le_refl k'.1)
        rw [← hG] at hR
        have hL := (glue2Graph_deleteTop_left k T₁ T₂ hT₁ ⟨k'.1, by omega⟩).mp hR
        change k'.1 ≤ k.1 at hL; omega
      · have hL := (glue2Graph_deleteTop_left k T₁ T₂ hT₁ ⟨k.1, by omega⟩).mpr (le_refl k.1)
        rw [hG] at hL
        have hR := (glue2Graph_deleteTop_left k' T₁' T₂' hT₁' ⟨k.1, by omega⟩).mp hL
        change k.1 ≤ k'.1 at hR; omega
    subst hk_eq
    have h0v : (0 : Fin (m + 4)).1 = 0 := rfl
    have hlv : (Fin.last (m + 3)).1 = m + 3 := rfl
    have hT1 : T₁ = T₁' := by
      ext u v
      have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) => G.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) hG
      have h1 : (glue2Graph k T₁ T₂).Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ ↔ T₁.Adj u v := by
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hu, _, _⟩ | ⟨_, hl⟩ | ⟨hl, _⟩)
          · exact h
          · dsimp at hu; omega
          · have hv := congrArg Fin.val hl; rw [hlv] at hv; dsimp at hv; omega
          · have hv := congrArg Fin.val hl; rw [hlv] at hv; dsimp at hv; omega
        · intro h; exact Or.inl ⟨by dsimp; omega, by dsimp; omega, h⟩
      have h2 : (glue2Graph k T₁' T₂').Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ ↔ T₁'.Adj u v := by
        constructor
        · rintro (⟨_, _, h⟩ | ⟨hu, _, _⟩ | ⟨_, hl⟩ | ⟨hl, _⟩)
          · exact h
          · dsimp at hu; omega
          · have hv := congrArg Fin.val hl; rw [hlv] at hv; dsimp at hv; omega
          · have hv := congrArg Fin.val hl; rw [hlv] at hv; dsimp at hv; omega
        · intro h; exact Or.inl ⟨by dsimp; omega, by dsimp; omega, h⟩
      exact h1.symm.trans (h.to_iff.trans h2)
    have hT2 : T₂ = T₂' := by
      ext u v
      have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) =>
        G.Adj ⟨k.1 + 1 + u.1, by omega⟩ ⟨k.1 + 1 + v.1, by omega⟩) hG
      have h1 : (glue2Graph k T₁ T₂).Adj ⟨k.1 + 1 + u.1, by omega⟩ ⟨k.1 + 1 + v.1, by omega⟩ ↔ T₂.Adj u v := by
        constructor
        · rintro (⟨hu, _, _⟩ | ⟨_, _, h⟩ | ⟨h0, _⟩ | ⟨_, h0⟩)
          · dsimp at hu; omega
          · have ha : (⟨k.1 + 1 + u.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = u := Fin.ext (by dsimp; omega)
            have hb : (⟨k.1 + 1 + v.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = v := Fin.ext (by dsimp; omega)
            simpa [ha, hb] using h
          · have hv := congrArg Fin.val h0; rw [h0v] at hv; dsimp at hv; omega
          · have hv := congrArg Fin.val h0; rw [h0v] at hv; dsimp at hv; omega
        · intro h; refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)
          have ha : (⟨k.1 + 1 + u.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = u := Fin.ext (by dsimp; omega)
          have hb : (⟨k.1 + 1 + v.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = v := Fin.ext (by dsimp; omega)
          simpa [ha, hb] using h
      have h2 : (glue2Graph k T₁' T₂').Adj ⟨k.1 + 1 + u.1, by omega⟩ ⟨k.1 + 1 + v.1, by omega⟩ ↔ T₂'.Adj u v := by
        constructor
        · rintro (⟨hu, _, _⟩ | ⟨_, _, h⟩ | ⟨h0, _⟩ | ⟨_, h0⟩)
          · dsimp at hu; omega
          · have ha : (⟨k.1 + 1 + u.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = u := Fin.ext (by dsimp; omega)
            have hb : (⟨k.1 + 1 + v.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = v := Fin.ext (by dsimp; omega)
            simpa [ha, hb] using h
          · have hv := congrArg Fin.val h0; rw [h0v] at hv; dsimp at hv; omega
          · have hv := congrArg Fin.val h0; rw [h0v] at hv; dsimp at hv; omega
        · intro h; refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)
          have ha : (⟨k.1 + 1 + u.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = u := Fin.ext (by dsimp; omega)
          have hb : (⟨k.1 + 1 + v.1 - (k.1 + 1), by omega⟩ : Fin (m + 2 - k.1 + 1)) = v := Fin.ext (by dsimp; omega)
          simpa [ha, hb] using h
      exact h1.symm.trans (h.to_iff.trans h2)
    exact ⟨rfl, heq_of_eq hT1, heq_of_eq hT2⟩
  -- Helper: top edge presence on each branch
  have htop_glue2 : ∀ (k : Fin (m + 3)) (T₁ : SimpleGraph (Fin (k.1 + 1))) (T₂ : SimpleGraph (Fin (m + 2 - k.1 + 1))),
      (glue2Graph k T₁ T₂).Adj 0 (Fin.last (m + 3)) :=
    fun _ _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have htop_glue2a : ∀ (k : Fin (m + 2)) (T₀ : SimpleGraph (Fin (k.1 + 1))) (T₂ : SimpleGraph (Fin (m + 1 - k.1 + 1))),
      ¬ (glue2aGraph k T₀ T₂).Adj 0 (Fin.last (m + 3)) := by
    intro k T₀ T₂ h
    rcases h with ⟨_, hv, _⟩ | ⟨hu, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · simp at hv; omega
    · simp at hu
    · have := congrArg Fin.val h2; simp at this; omega
    · have := congrArg Fin.val h1; simp at this
    · have := congrArg Fin.val h1; simp at this
    · have := congrArg Fin.val h1; simp at this
  have htop_quad : ∀ (useTop : Bool) (s : Fin (m + 1)) (a : Fin (s.1 + 1)) (c : Fin (m - s.1 + 1))
      (T₀ : SimpleGraph (Fin (a.1 + 1))) (T₁ : SimpleGraph (Fin (s.1 - a.1 + 1)))
      (T₂ : SimpleGraph (Fin (c.1 + 1))) (T₃ : SimpleGraph (Fin (m - s.1 - c.1 + 1))),
      (glueQuadGraph useTop s a c T₀ T₁ T₂ T₃).Adj 0 (Fin.last (m + 3)) ↔ useTop = true := by
    intro useTop s a c T₀ T₁ T₂ T₃
    constructor
    · intro h
      rcases h with ⟨_, hv, _⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ |
          ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | hlast
      · simp at hv; omega
      · simp at hu
      · simp at hu
      · simp at hu
      · have := congrArg Fin.val h2; simp at this; omega
      · have := congrArg Fin.val h1; simp at this; omega
      · have := congrArg Fin.val h1; simp at this
      · have := congrArg Fin.val h1; simp at this
      · cases useTop
        · simp only [Bool.false_eq_true, ↓reduceIte] at hlast
          rcases hlast with ⟨h1, _⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h1; simp at this
          · have := congrArg Fin.val h1; simp at this; omega
        · rfl
    · rintro rfl
      right; right; right; right; right; right; right; right
      exact Or.inl ⟨rfl, rfl⟩
  -- Helper: glue2Graph cannot equal glueQuadGraph true (contiguous vs interleaving)
  have hdisj_glue2_quad : ∀ (k : Fin (m + 3)) (T₁ : SimpleGraph (Fin (k.1 + 1)))
      (T₂ : SimpleGraph (Fin (m + 2 - k.1 + 1))) (hT₁ : T₁.IsTree)
      (q : Quad0 m),
      glue2Graph k T₁ T₂ ≠
        glueQuadGraph true q.1 q.2.1.1 q.2.2.1 q.2.1.2.1.1 q.2.1.2.2.1 q.2.2.2.1.1 q.2.2.2.2.1 := by
    intro k T₁ T₂ hT₁ ⟨s, ⟨a, Q₀, Q₁⟩, ⟨c, Q₂, Q₃⟩⟩ hEq
    let G := glueQuadGraph true s a c Q₀.1 Q₁.1 Q₂.1 Q₃.1
    let G' := G.deleteEdges {s(0, Fin.last (m + 3))}
    have hr_reach : G'.Reachable 0 ⟨s.1 + 2 + c.1, by omega⟩ := by
      have hadj : G'.Adj 0 ⟨s.1 + 2 + c.1, by omega⟩ := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_⟩
        intro hm; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
        rcases hm with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h2; simp at this; omega
        · have := congrArg Fin.val h1; simp at this
      exact hadj.reachable
    have hp1_reach_last : G'.Reachable (Fin.last (m + 3)) ⟨a.1 + 1, by omega⟩ := by
      have hadj : G'.Adj (Fin.last (m + 3)) ⟨a.1 + 1, by omega⟩ := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))), ?_⟩
        intro hm; rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
        rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val h1; simp at this
        · have := congrArg Fin.val h2; simp at this
      exact hadj.reachable
    have hr_le : s.1 + 2 + c.1 ≤ k.1 := by
      dsimp only [G', G] at hr_reach
      rw [← hEq] at hr_reach
      exact (glue2Graph_deleteTop_left k T₁ T₂ hT₁ ⟨s.1 + 2 + c.1, by omega⟩).mp hr_reach
    have hp1_reach0 : G'.Reachable 0 ⟨a.1 + 1, by omega⟩ := by
      dsimp only [G', G]
      rw [← hEq]
      exact (glue2Graph_deleteTop_left k T₁ T₂ hT₁ ⟨a.1 + 1, by omega⟩).mpr (by dsimp; omega)
    have htreeG : G.IsTree := glueQuadGraph_isTree true s a c Q₀.2.1 Q₁.2.1 Q₂.2.1 Q₃.2.1
    have htopG : G.Adj 0 (Fin.last (m + 3)) := (htop_quad true s a c Q₀.1 Q₁.1 Q₂.1 Q₃.1).mpr rfl
    exact not_reachable_deleteEdge_of_isTree htreeG htopG (hp1_reach0.trans hp1_reach_last.symm)
  have h0v : (0 : Fin (m + 4)).1 = 0 := rfl
  have hlv : (Fin.last (m + 3)).1 = m + 3 := rfl
  have hbij : Function.Bijective fwd := by
    constructor
    · intro x y hEq
      have hG : (fwd x).1 = (fwd y).1 := congrArg Subtype.val hEq
      rcases x with (⟨kx, Tx1, Tx2⟩ | ⟨kx, Tx1, Tx2⟩) | (⟨kx, Tx0, Tx2⟩ | ⟨ux, ⟨sx, ⟨ax, Qx0, Qx1⟩, ⟨cx, Qx2, Qx3⟩⟩⟩) <;>
      rcases y with (⟨ky, Ty1, Ty2⟩ | ⟨ky, Ty1, Ty2⟩) | (⟨ky, Ty0, Ty2⟩ | ⟨uy, ⟨sy, ⟨ay, Qy0, Qy1⟩, ⟨cy, Qy2, Qy3⟩⟩⟩) <;>
      dsimp only [fwd] at hG
      · -- 1aL = 1aL
        rcases hglue2_inj kx ky Tx1.1 Tx2.1 Ty1.1 Ty2.1 Tx1.2.1 Ty1.2.1 hG with ⟨rfl, h1, h2⟩
        have h1' : Tx1 = Ty1 := Subtype.ext (eq_of_heq h1)
        have h2' : Tx2 = Ty2 := Subtype.ext (eq_of_heq h2)
        subst h1'; subst h2'; rfl
      · -- 1aL = 1aR (impossible: badPairCount 1 ≠ 0)
        rcases hglue2_inj kx ky Tx1.1 Tx2.1 Ty1.1 Ty2.1 Tx1.2.1 Ty1.2.1 hG with ⟨rfl, h1, _⟩
        have h1' : Tx1.1 = Ty1.1 := eq_of_heq h1
        have hx1 := Tx1.2.2; have hy1 := Ty1.2.2; rw [h1'] at hx1; omega
      · -- 1aL = 2a (top edge mismatch)
        exact absurd (hG ▸ htop_glue2 kx Tx1.1 Tx2.1) (htop_glue2a ky Ty0.1 Ty2.1)
      · -- 1aL = Quad
        have huy : uy = true := (htop_quad uy sy ay cy Qy0.1 Qy1.1 Qy2.1 Qy3.1).mp (hG ▸ htop_glue2 kx Tx1.1 Tx2.1)
        subst huy
        exact absurd hG (hdisj_glue2_quad kx Tx1.1 Tx2.1 Tx1.2.1 ⟨sy, ⟨ay, Qy0, Qy1⟩, ⟨cy, Qy2, Qy3⟩⟩)
      · -- 1aR = 1aL (impossible)
        rcases hglue2_inj kx ky Tx1.1 Tx2.1 Ty1.1 Ty2.1 Tx1.2.1 Ty1.2.1 hG with ⟨rfl, h1, _⟩
        have h1' : Tx1.1 = Ty1.1 := eq_of_heq h1
        have hx1 := Tx1.2.2; have hy1 := Ty1.2.2; rw [h1'] at hx1; omega
      · -- 1aR = 1aR
        rcases hglue2_inj kx ky Tx1.1 Tx2.1 Ty1.1 Ty2.1 Tx1.2.1 Ty1.2.1 hG with ⟨rfl, h1, h2⟩
        have h1' : Tx1 = Ty1 := Subtype.ext (eq_of_heq h1)
        have h2' : Tx2 = Ty2 := Subtype.ext (eq_of_heq h2)
        subst h1'; subst h2'; rfl
      · -- 1aR = 2a
        exact absurd (hG ▸ htop_glue2 kx Tx1.1 Tx2.1) (htop_glue2a ky Ty0.1 Ty2.1)
      · -- 1aR = Quad
        have huy : uy = true := (htop_quad uy sy ay cy Qy0.1 Qy1.1 Qy2.1 Qy3.1).mp (hG ▸ htop_glue2 kx Tx1.1 Tx2.1)
        subst huy
        exact absurd hG (hdisj_glue2_quad kx Tx1.1 Tx2.1 Tx1.2.1 ⟨sy, ⟨ay, Qy0, Qy1⟩, ⟨cy, Qy2, Qy3⟩⟩)
      · -- 2a = 1aL
        exact absurd (hG.symm ▸ htop_glue2 ky Ty1.1 Ty2.1) (htop_glue2a kx Tx0.1 Tx2.1)
      · -- 2a = 1aR
        exact absurd (hG.symm ▸ htop_glue2 ky Ty1.1 Ty2.1) (htop_glue2a kx Tx0.1 Tx2.1)
      · -- 2a = 2a
        have hbp := (glue2aGraph_unique_badPair kx Tx0.2.2 Tx2.2.2 _).mpr rfl
        rw [hG] at hbp
        have hbp' := (glue2aGraph_unique_badPair ky Ty0.2.2 Ty2.2.2 _).mp hbp
        have hk_eq : kx = ky := Fin.ext (by
          have := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.1.1.2.1) hbp'
          dsimp at this; omega)
        subst hk_eq
        have h0 : Tx0 = Ty0 := by
          apply Subtype.ext; ext u v
          have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) => G.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) hG
          have hiff : ∀ (Q₀ : SimpleGraph (Fin (kx.1 + 1))) (Q₂ : SimpleGraph (Fin (m + 1 - kx.1 + 1))),
              (glue2aGraph kx Q₀ Q₂).Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ ↔ Q₀.Adj u v := by
            intro Q₀ Q₂; constructor
            · rintro (⟨_, _, h⟩ | ⟨hu, _, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact h
              · dsimp at hu; omega
              · have hv := congrArg Fin.val h2; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; rw [hlv] at hv; dsimp at hv; omega
            · intro h; exact Or.inl ⟨by dsimp; omega, by dsimp; omega, h⟩
          exact (hiff Tx0.1 Tx2.1).symm.trans (h.to_iff.trans (hiff Ty0.1 Ty2.1))
        have h2 : Tx2 = Ty2 := by
          apply Subtype.ext; ext u v
          have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) =>
            G.Adj ⟨kx.1 + 2 + u.1, by omega⟩ ⟨kx.1 + 2 + v.1, by omega⟩) hG
          have hiff : ∀ (Q₀ : SimpleGraph (Fin (kx.1 + 1))) (Q₂ : SimpleGraph (Fin (m + 1 - kx.1 + 1))),
              (glue2aGraph kx Q₀ Q₂).Adj ⟨kx.1 + 2 + u.1, by omega⟩ ⟨kx.1 + 2 + v.1, by omega⟩ ↔ Q₂.Adj u v := by
            intro Q₀ Q₂; constructor
            · rintro (⟨hu, _, _⟩ | ⟨_, _, h⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
              · dsimp at hu; omega
              · have ha : (⟨kx.1 + 2 + u.1 - (kx.1 + 2), by omega⟩ : Fin (m + 1 - kx.1 + 1)) = u := Fin.ext (by dsimp; omega)
                have hb : (⟨kx.1 + 2 + v.1 - (kx.1 + 2), by omega⟩ : Fin (m + 1 - kx.1 + 1)) = v := Fin.ext (by dsimp; omega)
                simpa [ha, hb] using h
              · have hv := congrArg Fin.val h1; rw [h0v] at hv; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h2; dsimp at hv; omega
            · intro h; refine Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)
              have ha : (⟨kx.1 + 2 + u.1 - (kx.1 + 2), by omega⟩ : Fin (m + 1 - kx.1 + 1)) = u := Fin.ext (by dsimp; omega)
              have hb : (⟨kx.1 + 2 + v.1 - (kx.1 + 2), by omega⟩ : Fin (m + 1 - kx.1 + 1)) = v := Fin.ext (by dsimp; omega)
              simpa [ha, hb] using h
          exact (hiff Tx0.1 Tx2.1).symm.trans (h.to_iff.trans (hiff Ty0.1 Ty2.1))
        subst h0; subst h2; rfl
      · -- 2a = Quad (bad pair touching vs strict crossing)
        have hbp := (glue2aGraph_unique_badPair kx Tx0.2.2 Tx2.2.2 _).mpr rfl
        rw [hG] at hbp
        have hbp' := (glueQuadGraph_unique_badPair uy sy ay cy Qy0.2.2 Qy1.2.2 Qy2.2.2 Qy3.2.2 _).mp hbp
        have h1 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.1.1.2.1) hbp'
        have h2 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.2.1.1.1) hbp'
        dsimp at h1 h2; omega
      · -- Quad = 1aL
        have hux : ux = true := (htop_quad ux sx ax cx Qx0.1 Qx1.1 Qx2.1 Qx3.1).mp (hG.symm ▸ htop_glue2 ky Ty1.1 Ty2.1)
        subst hux
        exact absurd hG.symm (hdisj_glue2_quad ky Ty1.1 Ty2.1 Ty1.2.1 ⟨sx, ⟨ax, Qx0, Qx1⟩, ⟨cx, Qx2, Qx3⟩⟩)
      · -- Quad = 1aR
        have hux : ux = true := (htop_quad ux sx ax cx Qx0.1 Qx1.1 Qx2.1 Qx3.1).mp (hG.symm ▸ htop_glue2 ky Ty1.1 Ty2.1)
        subst hux
        exact absurd hG.symm (hdisj_glue2_quad ky Ty1.1 Ty2.1 Ty1.2.1 ⟨sx, ⟨ax, Qx0, Qx1⟩, ⟨cx, Qx2, Qx3⟩⟩)
      · -- Quad = 2a
        have hbp := (glue2aGraph_unique_badPair ky Ty0.2.2 Ty2.2.2 _).mpr rfl
        rw [← hG] at hbp
        have hbp' := (glueQuadGraph_unique_badPair ux sx ax cx Qx0.2.2 Qx1.2.2 Qx2.2.2 Qx3.2.2 _).mp hbp
        have h1 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.1.1.2.1) hbp'
        have h2 := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.2.1.1.1) hbp'
        dsimp at h1 h2; omega
      · -- Quad = Quad
        have hu_eq : ux = uy := by
          have h1 := htop_quad ux sx ax cx Qx0.1 Qx1.1 Qx2.1 Qx3.1
          have h2 := htop_quad uy sy ay cy Qy0.1 Qy1.1 Qy2.1 Qy3.1
          rw [hG] at h1
          cases ux <;> cases uy <;> simp at h1 h2 <;> tauto
        subst hu_eq
        -- Unique bad pair recovers `a.1` and `s.1 + 2 + c.1`
        have hbp := (glueQuadGraph_unique_badPair ux sx ax cx Qx0.2.2 Qx1.2.2 Qx2.2.2 Qx3.2.2 _).mpr rfl
        rw [hG] at hbp
        have hbp' := (glueQuadGraph_unique_badPair ux sy ay cy Qy0.2.2 Qy1.2.2 Qy2.2.2 Qy3.2.2 _).mp hbp
        have ha_val : ax.1 = ay.1 := by
          have := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.2.1.1.1) hbp'
          dsimp at this; omega
        have hr_val : sx.1 + 2 + cx.1 = sy.1 + 2 + cy.1 := by
          have := congrArg (fun p : OrdEdge (m + 3) × OrdEdge (m + 3) => p.1.1.2.1) hbp'
          dsimp at this; omega
        -- Deleting the 4 bridge edges recovers `s.1`
        have hs_eq : sx = sy := by
          apply Fin.ext; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hR := (glueQuadGraph_delete4_I1 ux sy ay cy (T₀ := Qy0.1) (T₂ := Qy2.1) (T₃ := Qy3.1) Qy1.2.1 ⟨sy.1 + 1, by omega⟩).mpr ⟨by dsimp; omega, le_rfl⟩
            have hvr : (⟨sy.1 + 2 + cy.1, by omega⟩ : Fin (m + 4)) = ⟨sx.1 + 2 + cx.1, by omega⟩ := Fin.ext hr_val.symm
            have hvp : (⟨ay.1 + 1, by omega⟩ : Fin (m + 4)) = ⟨ax.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [← hG, hvr, hvp] at hR
            have hL := (glueQuadGraph_delete4_I1 ux sx ax cx (T₀ := Qx0.1) (T₂ := Qx2.1) (T₃ := Qx3.1) Qx1.2.1 ⟨sy.1 + 1, by omega⟩).mp hR
            dsimp at hL; omega
          · have hL := (glueQuadGraph_delete4_I1 ux sx ax cx (T₀ := Qx0.1) (T₂ := Qx2.1) (T₃ := Qx3.1) Qx1.2.1 ⟨sx.1 + 1, by omega⟩).mpr ⟨by dsimp; omega, le_rfl⟩
            have hvr : (⟨sx.1 + 2 + cx.1, by omega⟩ : Fin (m + 4)) = ⟨sy.1 + 2 + cy.1, by omega⟩ := Fin.ext hr_val
            have hvp : (⟨ax.1 + 1, by omega⟩ : Fin (m + 4)) = ⟨ay.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hG, hvr, hvp] at hL
            have hR := (glueQuadGraph_delete4_I1 ux sy ay cy (T₀ := Qy0.1) (T₂ := Qy2.1) (T₃ := Qy3.1) Qy1.2.1 ⟨sx.1 + 1, by omega⟩).mp hL
            dsimp at hR; omega
        subst hs_eq
        have ha_eq : ax = ay := Fin.ext ha_val
        have hc_eq : cx = cy := Fin.ext (by omega)
        subst ha_eq; subst hc_eq
        -- Now recover Q0, Q1, Q2, Q3 pointwise from hG
        have hQ0 : Qx0 = Qy0 := by
          apply Subtype.ext; ext u v
          have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) => G.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩) hG
          have hiff : ∀ (Q₀ : SimpleGraph (Fin (ax.1 + 1))) (Q₁ : SimpleGraph (Fin (sx.1 - ax.1 + 1)))
              (Q₂ : SimpleGraph (Fin (cx.1 + 1))) (Q₃ : SimpleGraph (Fin (m - sx.1 - cx.1 + 1))),
              (glueQuadGraph ux sx ax cx Q₀ Q₁ Q₂ Q₃).Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ ↔ Q₀.Adj u v := by
            intro Q₀ Q₁ Q₂ Q₃; constructor
            · rintro (⟨_, _, h⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ |
                ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | hlast)
              · exact h
              · dsimp at hu; omega
              · dsimp at hu; omega
              · dsimp at hu; omega
              · have hv := congrArg Fin.val h2; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; rw [hlv] at hv; dsimp at hv; omega
              · cases ux <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
                · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2;
                     simp only [h0v, hlv] at hv1 hv2; omega)
            · intro h; exact Or.inl ⟨by dsimp; omega, by dsimp; omega, h⟩
          exact (hiff Qx0.1 Qx1.1 Qx2.1 Qx3.1).symm.trans (h.to_iff.trans (hiff Qy0.1 Qy1.1 Qy2.1 Qy3.1))
        have hQ1 : Qx1 = Qy1 := by
          apply Subtype.ext; ext u v
          have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) =>
            G.Adj ⟨ax.1 + 1 + u.1, by omega⟩ ⟨ax.1 + 1 + v.1, by omega⟩) hG
          have hiff : ∀ (Q₀ : SimpleGraph (Fin (ax.1 + 1))) (Q₁ : SimpleGraph (Fin (sx.1 - ax.1 + 1)))
              (Q₂ : SimpleGraph (Fin (cx.1 + 1))) (Q₃ : SimpleGraph (Fin (m - sx.1 - cx.1 + 1))),
              (glueQuadGraph ux sx ax cx Q₀ Q₁ Q₂ Q₃).Adj ⟨ax.1 + 1 + u.1, by omega⟩ ⟨ax.1 + 1 + v.1, by omega⟩ ↔
                Q₁.Adj u v := by
            intro Q₀ Q₁ Q₂ Q₃; constructor
            · rintro (⟨hu, _, _⟩ | ⟨_, _, h⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ |
                ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | hlast)
              · dsimp at hu; omega
              · have ha : (⟨ax.1 + 1 + u.1 - (ax.1 + 1), by omega⟩ : Fin (sx.1 - ax.1 + 1)) = u := Fin.ext (by dsimp; omega)
                have hb : (⟨ax.1 + 1 + v.1 - (ax.1 + 1), by omega⟩ : Fin (sx.1 - ax.1 + 1)) = v := Fin.ext (by dsimp; omega)
                simpa [ha, hb] using h
              · dsimp at hu; omega
              · dsimp at hu; omega
              · have hv := congrArg Fin.val h1; rw [h0v] at hv; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h2; rw [hlv] at hv; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; rw [hlv] at hv; dsimp at hv; omega
              · cases ux <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
                · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2;
                     simp only [h0v, hlv] at hv1 hv2; omega)
            · intro h; refine Or.inr (Or.inl ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩)
              have ha : (⟨ax.1 + 1 + u.1 - (ax.1 + 1), by omega⟩ : Fin (sx.1 - ax.1 + 1)) = u := Fin.ext (by dsimp; omega)
              have hb : (⟨ax.1 + 1 + v.1 - (ax.1 + 1), by omega⟩ : Fin (sx.1 - ax.1 + 1)) = v := Fin.ext (by dsimp; omega)
              simpa [ha, hb] using h
          exact (hiff Qx0.1 Qx1.1 Qx2.1 Qx3.1).symm.trans (h.to_iff.trans (hiff Qy0.1 Qy1.1 Qy2.1 Qy3.1))
        have hQ2 : Qx2 = Qy2 := by
          apply Subtype.ext; ext u v
          have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) =>
            G.Adj ⟨sx.1 + 2 + u.1, by omega⟩ ⟨sx.1 + 2 + v.1, by omega⟩) hG
          have hiff : ∀ (Q₀ : SimpleGraph (Fin (ax.1 + 1))) (Q₁ : SimpleGraph (Fin (sx.1 - ax.1 + 1)))
              (Q₂ : SimpleGraph (Fin (cx.1 + 1))) (Q₃ : SimpleGraph (Fin (m - sx.1 - cx.1 + 1))),
              (glueQuadGraph ux sx ax cx Q₀ Q₁ Q₂ Q₃).Adj ⟨sx.1 + 2 + u.1, by omega⟩ ⟨sx.1 + 2 + v.1, by omega⟩ ↔
                Q₂.Adj u v := by
            intro Q₀ Q₁ Q₂ Q₃; constructor
            · rintro (⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨_, _, h⟩ | ⟨hu, _, _⟩ |
                ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | hlast)
              · dsimp at hu; omega
              · dsimp at hu; omega
              · have ha : (⟨sx.1 + 2 + u.1 - (sx.1 + 1 + 1), by omega⟩ : Fin (cx.1 + 1)) = u := Fin.ext (by dsimp; omega)
                have hb : (⟨sx.1 + 2 + v.1 - (sx.1 + 1 + 1), by omega⟩ : Fin (cx.1 + 1)) = v := Fin.ext (by dsimp; omega)
                simpa [ha, hb] using h
              · dsimp at hu; omega
              · have hv := congrArg Fin.val h1; rw [h0v] at hv; dsimp at hv; omega
              · have hv := congrArg Fin.val h2; rw [h0v] at hv; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; rw [hlv] at hv; dsimp at hv; omega
              · cases ux <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
                · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2;
                     simp only [h0v, hlv] at hv1 hv2; omega)
            · intro h; refine Or.inr (Or.inr (Or.inl ⟨⟨by dsimp; omega, by dsimp; omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩))
              have ha : (⟨sx.1 + 2 + u.1 - (sx.1 + 1 + 1), by omega⟩ : Fin (cx.1 + 1)) = u := Fin.ext (by dsimp; omega)
              have hb : (⟨sx.1 + 2 + v.1 - (sx.1 + 1 + 1), by omega⟩ : Fin (cx.1 + 1)) = v := Fin.ext (by dsimp; omega)
              simpa [ha, hb] using h
          exact (hiff Qx0.1 Qx1.1 Qx2.1 Qx3.1).symm.trans (h.to_iff.trans (hiff Qy0.1 Qy1.1 Qy2.1 Qy3.1))
        have hQ3 : Qx3 = Qy3 := by
          apply Subtype.ext; ext u v
          have h := congrArg (fun G : SimpleGraph (Fin (m + 4)) =>
            G.Adj ⟨sx.1 + 3 + cx.1 + u.1, by omega⟩ ⟨sx.1 + 3 + cx.1 + v.1, by omega⟩) hG
          have hiff : ∀ (Q₀ : SimpleGraph (Fin (ax.1 + 1))) (Q₁ : SimpleGraph (Fin (sx.1 - ax.1 + 1)))
              (Q₂ : SimpleGraph (Fin (cx.1 + 1))) (Q₃ : SimpleGraph (Fin (m - sx.1 - cx.1 + 1))),
              (glueQuadGraph ux sx ax cx Q₀ Q₁ Q₂ Q₃).Adj ⟨sx.1 + 3 + cx.1 + u.1, by omega⟩ ⟨sx.1 + 3 + cx.1 + v.1, by omega⟩ ↔
                Q₃.Adj u v := by
            intro Q₀ Q₁ Q₂ Q₃; constructor
            · rintro (⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨hu, _, _⟩ | ⟨_, _, h⟩ |
                ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | hlast)
              · dsimp at hu; omega
              · dsimp at hu; omega
              · dsimp at hu; omega
              · have ha : (⟨sx.1 + 3 + cx.1 + u.1 - (sx.1 + 2 + cx.1 + 1), by omega⟩ : Fin (m - sx.1 - cx.1 + 1)) = u := Fin.ext (by dsimp; omega)
                have hb : (⟨sx.1 + 3 + cx.1 + v.1 - (sx.1 + 2 + cx.1 + 1), by omega⟩ : Fin (m - sx.1 - cx.1 + 1)) = v := Fin.ext (by dsimp; omega)
                simpa [ha, hb] using h
              · have hv := congrArg Fin.val h1; rw [h0v] at hv; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h1; dsimp at hv; omega
              · have hv := congrArg Fin.val h2; dsimp at hv; omega
              · cases ux <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlast <;>
                · rcases hlast with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                    (have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2;
                     simp only [h0v, hlv] at hv1 hv2; omega)
            · intro h; refine Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, ?_⟩)))
              have ha : (⟨sx.1 + 3 + cx.1 + u.1 - (sx.1 + 2 + cx.1 + 1), by omega⟩ : Fin (m - sx.1 - cx.1 + 1)) = u := Fin.ext (by dsimp; omega)
              have hb : (⟨sx.1 + 3 + cx.1 + v.1 - (sx.1 + 2 + cx.1 + 1), by omega⟩ : Fin (m - sx.1 - cx.1 + 1)) = v := Fin.ext (by dsimp; omega)
              simpa [ha, hb] using h
          exact (hiff Qx0.1 Qx1.1 Qx2.1 Qx3.1).symm.trans (h.to_iff.trans (hiff Qy0.1 Qy1.1 Qy2.1 Qy3.1))
        subst hQ0; subst hQ1; subst hQ2; subst hQ3; rfl
    · -- Surjectivity onto Ext1Tree (m + 3)
      intro T
      by_cases htop : T.1.Adj 0 (Fin.last (m + 3))
      · by_cases hcontig : ∀ x y : Fin (m + 4),
            (T.1.deleteEdges {s(0, Fin.last (m + 3))}).Reachable 0 x →
            ¬ (T.1.deleteEdges {s(0, Fin.last (m + 3))}).Reachable 0 y → x < y
        · rcases eq_glue2Graph_of_contiguous T.2.1 htop hcontig with ⟨k, T₁, T₂, hT₁, hT₂, hEq⟩
          have hbad := T.2.2
          rw [hEq, badPairCount_glue2Graph] at hbad
          by_cases h1 : badPairCount T₁ = 1
          · have h2 : badPairCount T₂ = 0 := by omega
            exact ⟨Sum.inl (Sum.inl ⟨k, ⟨T₁, hT₁, h1⟩, ⟨T₂, hT₂, h2⟩⟩), Subtype.ext hEq.symm⟩
          · have h1' : badPairCount T₁ = 0 := by omega
            have h2' : badPairCount T₂ = 1 := by omega
            exact ⟨Sum.inl (Sum.inr ⟨k, ⟨T₁, hT₁, h1'⟩, ⟨T₂, hT₂, h2'⟩⟩), Subtype.ext hEq.symm⟩
        · push Not at hcontig
          rcases hcontig with ⟨x₀, y₀, hx₀, hy₀, hle⟩
          have hyx : y₀ < x₀ := lt_of_le_of_ne hle (fun h => hy₀ (h ▸ hx₀))
          rcases ext1_case1b_decomp T htop hx₀ hy₀ hyx with ⟨m', hmm', q, hq⟩
          have hmeq : m' = m := by omega
          subst hmeq
          exact ⟨Sum.inr (Sum.inr (true, q)), Subtype.ext (eq_of_heq hq).symm⟩
      · rcases ext1_case2_decomp T htop with ⟨k, T₀, T₂, hEq⟩ | ⟨m', hmm', q, hq⟩
        · exact ⟨Sum.inr (Sum.inl ⟨k, T₀, T₂⟩), Subtype.ext hEq.symm⟩
        · have hmeq : m' = m := by omega
          subst hmeq
          exact ⟨Sum.inr (Sum.inr (false, q)), Subtype.ext (eq_of_heq hq).symm⟩
  exact (Equiv.ofBijective fwd hbij).symm

/-- Exact count `|Ext1Tree n| = aSeq n` for every `n : ℕ`. -/
theorem card_ext1Tree (n : ℕ) : Fintype.card (Ext1Tree n) = aSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [card_ext1Tree_zero]; simp [aSeq]
    | 1 => rw [card_ext1Tree_one]; simp [aSeq]
    | 2 =>
      rw [card_ext1Tree_two]
      change 1 = aSeq 2
      simp [aSeq, catalan2, catalan_zero]
    | m + 3 =>
      rw [Fintype.card_congr (ext1TreeSucc3Equiv m),
        Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_bool, card_quad0]
      simp only [Fintype.card_sigma, Fintype.card_prod, card_ext0Tree]
      have hL : ∀ k : Fin (m + 3),
          Fintype.card (Ext1Tree k.1) * catalan (m + 2 - k.1) = aSeq k.1 * catalan (m + 2 - k.1) :=
        fun k => by rw [ih k.1 (by omega)]
      have hR : ∀ k : Fin (m + 3),
          catalan k.1 * Fintype.card (Ext1Tree (m + 2 - k.1)) = catalan k.1 * aSeq (m + 2 - k.1) :=
        fun k => by rw [ih (m + 2 - k.1) (by omega)]
      simp_rw [hL, hR]
      have hrev : (∑ k : Fin (m + 3), catalan k.1 * aSeq (m + 2 - k.1)) =
          ∑ k : Fin (m + 3), aSeq k.1 * catalan (m + 2 - k.1) := by
        refine Fintype.sum_equiv (Fin.revPerm (n := m + 3)) _ _ fun k => ?_
        have hk : (Fin.revPerm (n := m + 3) k).1 = m + 2 - k.1 := by
          simp [Fin.revPerm, Fin.val_rev]
        have hk2 : m + 2 - (m + 2 - k.1) = k.1 := by omega
        rw [hk, hk2, mul_comm]
      have h2a : (∑ k : Fin (m + 2), catalan k.1 * catalan (m + 1 - k.1)) = catalan2 (m + 1) := by
        unfold catalan2
        exact Fin.sum_univ_eq_sum_range (fun k => catalan k * catalan (m + 1 - k)) (m + 2)
      rw [hrev, h2a, aSeq]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      ring

end MO468966
end


-- === MO468966/Main.lean ===
/-!
# Final Assembly for MO 468966

Combines:
- `MO468966.k0BasisClass_equiv_ext1Tree` (`K0BasisClass K n ≃ Ext1Tree n`),
- `MO468966.card_ext1Tree` (`Fintype.card (Ext1Tree n) = aSeq n`),
- `MO468966.aSeq_closed_form` (`(2 * n - 1) * aSeq n = 3 * (n - 1) * (2 * n - 1).choose (n - 2)`),
to prove `OMA.S_mo_468966.main`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_468966.main := by
  intro K _ n hn
  rcases MO468966.k0BasisClass_equiv_ext1Tree K n with ⟨e⟩
  have hfin : Finite (OMA.S_mo_468966.K0BasisClass K n) :=
    Finite.of_equiv (MO468966.Ext1Tree n) e.symm
  refine ⟨hfin, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, MO468966.card_ext1Tree]
  exact MO468966.aSeq_closed_form n hn
