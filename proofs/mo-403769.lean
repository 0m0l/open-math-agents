import OMAStatements.S_mo_403769
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace MO403769Proof

open OMA.S_mo_403769

/-! ### Helper: `todaCoaction` on `sw d k` -/

private lemma sw_zero (d : ℕ) : sw d 0 = 1 := by simp [sw]

private lemma sw_one (d : ℕ) : sw d 1 = 0 := by simp [sw]

private lemma todaCoaction_sw (d k : ℕ) (hk : k ≤ 2 * d) :
    todaCoaction d (sw d k) =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose (2 * d - j) (k - j) : ℕ) : Polynomial (CohBSO d)) *
          Polynomial.C (sw d j) * Polynomial.X ^ (k - j) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [sw_zero]
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [sw_one, map_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add, Nat.sub_zero, Nat.sub_self, Nat.choose_one_right, sw_zero, map_one, mul_one,
        pow_one, pow_zero, mul_zero, add_zero]
      have h2d : ((2 * d : ℕ) : Polynomial (CohBSO d)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        have h2 : (2 : Polynomial (CohBSO d)) = 0 := by
          have h := congrArg (algebraMap (ZMod 2) (Polynomial (CohBSO d))) (by decide : (2 : ZMod 2) = 0)
          rwa [map_ofNat, map_zero] at h
        rw [h2, zero_mul]
      rw [h2d, zero_mul]
    · have hk2 : 2 ≤ k := by omega
      have hsw : sw d k = MvPolynomial.X ⟨k - 2, by omega⟩ := by
        simp [sw, hk0, hk2, hk]
      rw [hsw, todaCoaction, MvPolynomial.aeval_X]
      have hidx : k - 2 + 3 = k + 1 := by omega
      have hidx2 : k - 2 + 2 = k := by omega
      simp only [hidx, hidx2]

/-! ### Part 1: Hopf Comodule Algebra Axioms -/

private lemma part1_counit (d : ℕ) (f : CohBSO d) :
    Polynomial.eval 0 (todaCoaction d f) = f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    change Polynomial.eval 0 (todaCoaction d (algebraMap (ZMod 2) (CohBSO d) a)) = _
    rw [AlgHom.commutes]
    change Polynomial.eval 0 (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C a
    exact Polynomial.eval_C
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    congr 1
    have hsw : MvPolynomial.X i = sw d (i.1 + 2) := by
      have hi : i.1 + 2 ≤ 2 * d := by omega
      simp [sw, hi]
    rw [hsw, todaCoaction_sw d (i.1 + 2) (by omega)]
    rw [Polynomial.eval_finset_sum]
    rw [Finset.sum_eq_single (i.1 + 2)]
    · simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    · intro j hj hne
      have hlt : j < i.1 + 2 := by
        rw [Finset.mem_range] at hj; omega
      have hpos : i.1 + 2 - j ≠ 0 := by omega
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hpos]
    · intro h
      exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self _))

private lemma part1_coassoc (d : ℕ) (f : CohBSO d) :
    (todaCoaction d f).map (todaCoaction d).toRingHom =
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (todaCoaction d f) := by
  have hmul : ∀ a b : Polynomial (CohBSO d),
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (a * b) =
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) a *
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) b := by
    intro a b
    rw [Polynomial.eval₂_mul_noncomm]
    intro _
    exact mul_comm (_ : Polynomial (Polynomial (CohBSO d))) _
  induction f using MvPolynomial.induction_on with
  | C a =>
    change (todaCoaction d (algebraMap (ZMod 2) (CohBSO d) a)).map (todaCoaction d).toRingHom =
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (todaCoaction d (algebraMap (ZMod 2) (CohBSO d) a))
    rw [AlgHom.commutes]
    change (Polynomial.C (algebraMap (ZMod 2) (CohBSO d) a)).map (todaCoaction d).toRingHom =
      Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (Polynomial.C (algebraMap (ZMod 2) (CohBSO d) a))
    rw [Polynomial.map_C, Polynomial.eval₂_C]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, RingHom.comp_apply]
    rfl
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, hmul, hp]
    congr 1
    have hsw : MvPolynomial.X i = sw d (i.1 + 2) := by
      have hi : i.1 + 2 ≤ 2 * d := by omega
      simp [sw, hi]
    let k := i.1 + 2
    have hk : k ≤ 2 * d := by omega
    rw [hsw, todaCoaction_sw d k hk]
    -- Expand LHS
    rw [Polynomial.map_sum]
    have hL : (∑ j ∈ Finset.range (k + 1),
        Polynomial.map (todaCoaction d).toRingHom
          (((Nat.choose (2 * d - j) (k - j) : ℕ) : Polynomial (CohBSO d)) *
            Polynomial.C (sw d j) * Polynomial.X ^ (k - j))) =
        ∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose (2 * d - j) (k - j) * Nat.choose (2 * d - r) (j - r) : ℕ) :
            Polynomial (Polynomial (CohBSO d))) *
            Polynomial.C (Polynomial.C (sw d r)) *
            (Polynomial.C Polynomial.X) ^ (j - r) * Polynomial.X ^ (k - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ 2 * d := by rw [Finset.mem_range] at hj; omega
      simp only [Polynomial.map_mul, Polynomial.map_natCast, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [todaCoaction_sw d j hjle, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [map_mul, map_natCast, map_pow, Nat.cast_mul]
      ring
    rw [hL]
    -- Expand RHS
    rw [Polynomial.eval₂_finset_sum]
    have hR : (∑ r ∈ Finset.range (k + 1),
        Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
          (Polynomial.C Polynomial.X + Polynomial.X)
          (((Nat.choose (2 * d - r) (k - r) : ℕ) : Polynomial (CohBSO d)) *
            Polynomial.C (sw d r) * Polynomial.X ^ (k - r))) =
        ∑ r ∈ Finset.range (k + 1), ∑ t ∈ Finset.range (k - r + 1),
          ((Nat.choose (2 * d - r) (k - r) * Nat.choose (k - r) t : ℕ) :
            Polynomial (Polynomial (CohBSO d))) *
            Polynomial.C (Polynomial.C (sw d r)) *
            (Polynomial.C Polynomial.X) ^ t * Polynomial.X ^ (k - r - t) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [hmul, Polynomial.eval₂_natCast, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, RingHom.comp_apply]
      have hpow : (Polynomial.C Polynomial.X + Polynomial.X : Polynomial (Polynomial (CohBSO d))) ^ (k - r) =
          ∑ m ∈ Finset.range (k - r + 1),
            (Polynomial.C Polynomial.X : Polynomial (Polynomial (CohBSO d))) ^ m *
              Polynomial.X ^ (k - r - m) * ((k - r).choose m : Polynomial (Polynomial (CohBSO d))) :=
        add_pow (R := Polynomial (Polynomial (CohBSO d))) _ _ _
      rw [hpow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [hR]
    -- Swap sums on LHS: ∑_{j≤k} ∑_{r≤j} = ∑_{r≤k} ∑_{t≤k-r} with j = r + t
    have hswap : (∑ j ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose (2 * d - j) (k - j) * Nat.choose (2 * d - r) (j - r) : ℕ) :
            Polynomial (Polynomial (CohBSO d))) *
            Polynomial.C (Polynomial.C (sw d r)) *
            (Polynomial.C Polynomial.X) ^ (j - r) * Polynomial.X ^ (k - j)) =
        ∑ r ∈ Finset.range (k + 1), ∑ t ∈ Finset.range (k - r + 1),
          ((Nat.choose (2 * d - (r + t)) (k - (r + t)) * Nat.choose (2 * d - r) t : ℕ) :
            Polynomial (Polynomial (CohBSO d))) *
            Polynomial.C (Polynomial.C (sw d r)) *
            (Polynomial.C Polynomial.X) ^ t * Polynomial.X ^ (k - r - t) := by
      -- Reindex via sigma Finsets
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨j, r⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · intro ⟨j₁, r₁⟩ hp₁ ⟨j₂, r₂⟩ hp₂ h
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        rcases h with ⟨rfl, hj⟩
        have hj12 : j₁ = j₂ := by omega
        subst hj12
        rfl
      · intro ⟨r, t⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨r + t, r⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
      · intro ⟨j, r⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have hjr : r + (j - r) = j := Nat.add_sub_cancel' (by omega)
        have hkj : k - r - (j - r) = k - j := by omega
        simp only [hjr, hkj]
    rw [hswap]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_range] at hr ht
    have hbin : Nat.choose (2 * d - (r + t)) (k - (r + t)) * Nat.choose (2 * d - r) t =
        Nat.choose (2 * d - r) (k - r) * Nat.choose (k - r) t := by
      have h1 : 2 * d - (r + t) = (2 * d - r) - t := by omega
      have h2 : k - (r + t) = (k - r) - t := by omega
      rw [h1, h2, mul_comm]
      exact (Nat.choose_mul (n := 2 * d - r) (k := k - r) (s := t) (by omega)).symm
    rw [hbin]

private lemma part1_invol (d : ℕ) (f : CohBSO d) :
    Polynomial.eval Polynomial.X ((todaCoaction d f).map (todaCoaction d).toRingHom) =
      Polynomial.C f := by
  rw [part1_coassoc d f]
  have h2X : (Polynomial.X : Polynomial (CohBSO d)) + Polynomial.X = 0 := by
    have h2 : (2 : Polynomial (CohBSO d)) = 0 := by
      have h := congrArg (algebraMap (ZMod 2) (Polynomial (CohBSO d))) (by decide : (2 : ZMod 2) = 0)
      rwa [map_ofNat, map_zero] at h
    calc (Polynomial.X : Polynomial (CohBSO d)) + Polynomial.X
        = 2 * Polynomial.X := by ring
      _ = 0 := by rw [h2, zero_mul]
  have heval : Polynomial.eval Polynomial.X
      (Polynomial.eval₂ ((Polynomial.C (R := Polynomial (CohBSO d))).comp Polynomial.C)
        (Polynomial.C Polynomial.X + Polynomial.X) (todaCoaction d f)) =
      Polynomial.C (Polynomial.eval 0 (todaCoaction d f)) := by
    induction (todaCoaction d f) using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_monomial, h2X, map_mul, map_pow, map_zero]
  rw [heval, part1_counit d f]

/-! ### Part 2: Odd/Even Dichotomy on `w₂`, `w₃`, `y₅` -/

private lemma natCast_zmod2_eq_zero_of_even {R : Type*} [Ring R] [Algebra (ZMod 2) R]
    {n : ℕ} (hn : Even n) : (n : R) = 0 := by
  rcases hn with ⟨m, rfl⟩
  have h2 : (2 : R) = 0 := by
    have h := congrArg (algebraMap (ZMod 2) R) (by decide : (2 : ZMod 2) = 0)
    rwa [map_ofNat, map_zero] at h
  have : ((m + m : ℕ) : R) = 2 * (m : R) := by push_cast; rw [two_mul]
  rw [this, h2, zero_mul]

private lemma natCast_zmod2_eq_one_of_odd {R : Type*} [Ring R] [Algebra (ZMod 2) R]
    {n : ℕ} (hn : Odd n) : (n : R) = 1 := by
  rcases hn with ⟨m, rfl⟩
  have h2 : (2 : R) = 0 := by
    have h := congrArg (algebraMap (ZMod 2) R) (by decide : (2 : ZMod 2) = 0)
    rwa [map_ofNat, map_zero] at h
  push_cast
  rw [h2, zero_mul, zero_add]

private lemma choose_two_even_parity (d : ℕ) :
    (Odd d → Odd (Nat.choose (2 * d) 2)) ∧ (Even d → Even (Nat.choose (2 * d) 2)) := by
  have h : Nat.choose (2 * d) 2 = d * (2 * d - 1) := by
    rw [Nat.choose_two_right]
    cases d with
    | zero => rfl
    | succ m =>
      have : 2 * (m + 1) * (2 * (m + 1) - 1) / 2 = (m + 1) * (2 * (m + 1) - 1) := by
        rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact this
  rw [h]
  constructor
  · intro hd
    rcases hd with ⟨m, rfl⟩
    have hsub : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
    rw [hsub]
    exact ⟨4 * m * m + 3 * m, by ring⟩
  · intro hd
    rcases hd with ⟨m, rfl⟩
    exact ⟨m * (2 * (m + m) - 1), by ring⟩

private lemma choose_three_even (d : ℕ) : Even (Nat.choose (2 * d) 3) := by
  have h6 : 6 * Nat.choose (2 * d) 3 = 2 * d * (2 * d - 1) * (2 * d - 2) := by
    match d with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (2 * (m + 2)) 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hdesc
      have h1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
      have h2 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
      rw [h1, h2] at hdesc ⊢
      calc 6 * Nat.choose (2 * (m + 2)) 3 = 3 * (2 * (1 * 1)) * Nat.choose (2 * (m + 2)) 3 := by norm_num
        _ = (2 * m + 2) * ((2 * m + 3) * (2 * (m + 2) * 1)) := hdesc.symm
        _ = 2 * (m + 2) * (2 * m + 3) * (2 * m + 2) := by ring
  have h4 : 4 ∣ 6 * Nat.choose (2 * d) 3 := by
    rw [h6]
    by_cases hd : d = 0
    · subst hd; simp
    · refine ⟨d * (2 * d - 1) * (d - 1), ?_⟩
      have : 2 * d - 2 = 2 * (d - 1) := by omega
      rw [this]; ring
  rcases h4 with ⟨m, hm⟩
  have h2 : 2 ∣ Nat.choose (2 * d) 3 := by omega
  rcases h2 with ⟨r, hr⟩
  exact ⟨r, by omega⟩

private lemma part2_w2 (d : ℕ) (hd : 1 ≤ d) :
    todaCoaction d (sw d 2) =
      Polynomial.C (sw d 2) + (if Odd d then Polynomial.X ^ 2 else 0) ∧
    (IsTodaInvariant d (sw d 2) ↔ Even d) := by
  have h2 : todaCoaction d (sw d 2) =
      Polynomial.C (sw d 2) + (if Odd d then Polynomial.X ^ 2 else 0) := by
    rw [todaCoaction_sw d 2 (by omega)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sw_zero, sw_one, map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero,
      Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, pow_zero]
    split_ifs with hodd
    · rw [natCast_zmod2_eq_one_of_odd ((choose_two_even_parity d).1 hodd), one_mul, add_comm]
    · have hev : Even d := Nat.not_odd_iff_even.mp hodd
      rw [natCast_zmod2_eq_zero_of_even ((choose_two_even_parity d).2 hev), zero_mul, zero_add, add_zero]
  refine ⟨h2, ?_⟩
  rw [IsTodaInvariant, h2]
  constructor
  · intro h
    by_contra hnot
    have hodd : Odd d := Nat.not_even_iff_odd.mp hnot
    rw [if_pos hodd] at h
    have hX : (Polynomial.X : Polynomial (CohBSO d)) ^ 2 = 0 := by
      have := congrArg (fun p => p - Polynomial.C (sw d 2)) h
      simpa using this
    have hc := congrArg (fun p => Polynomial.coeff p 2) hX
    simp at hc
  · intro hev
    have hnot : ¬ Odd d := Nat.not_odd_iff_even.mpr hev
    rw [if_neg hnot, add_zero]

private lemma part2_w3 (d : ℕ) (hd : 2 ≤ d) : IsTodaInvariant d (sw d 3) := by
  rw [IsTodaInvariant, todaCoaction_sw d 3 (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    sw_zero, sw_one, map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, pow_zero]
  have h0 : ((Nat.choose (2 * d) 3 : ℕ) : Polynomial (CohBSO d)) = 0 :=
    natCast_zmod2_eq_zero_of_even (choose_three_even d)
  have h1 : ((Nat.choose (2 * d - 2) 1 : ℕ) : Polynomial (CohBSO d)) = 0 := by
    rw [Nat.choose_one_right]
    exact natCast_zmod2_eq_zero_of_even ⟨d - 1, by omega⟩
  rw [h0, h1]
  simp

private lemma part2_w5 (d : ℕ) (hd : 3 ≤ d) (hodd : Odd d) :
    todaCoaction d (sw d 5) =
      Polynomial.C (sw d 5) + Polynomial.C (sw d 3) * Polynomial.X ^ 2 ∧
    IsTodaInvariant d (sw d 5 + sw d 2 * sw d 3) := by
  have h5 : todaCoaction d (sw d 5) =
      Polynomial.C (sw d 5) + Polynomial.C (sw d 3) * Polynomial.X ^ 2 := by
    rw [todaCoaction_sw d 5 (by omega)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      sw_zero, sw_one, map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero,
      Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one, pow_zero]
    rcases hodd with ⟨m, rfl⟩
    have hm : 1 ≤ m := by omega
    have hc5 : ((Nat.choose (2 * (2 * m + 1)) 5 : ℕ) : Polynomial (CohBSO (2 * m + 1))) = 0 := by
      apply natCast_zmod2_eq_zero_of_even
      have hdesc := Nat.descFactorial_eq_factorial_mul_choose (4 * m + 2) 5
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at hdesc
      have h120 : 120 * Nat.choose (4 * m + 2) 5 =
          (4 * m + 2) * (4 * m + 1) * (4 * m) * (4 * m - 1) * (4 * m - 2) := by
        have h1 : 4 * m + 2 - 1 = 4 * m + 1 := by omega
        have h2 : 4 * m + 2 - 2 = 4 * m := by omega
        have h3 : 4 * m + 2 - 3 = 4 * m - 1 := by omega
        have h4 : 4 * m + 2 - 4 = 4 * m - 2 := by omega
        rw [h1, h2, h3, h4] at hdesc
        calc 120 * Nat.choose (4 * m + 2) 5 = 5 * (4 * (3 * (2 * (1 * 1)))) * Nat.choose (4 * m + 2) 5 := by norm_num
          _ = (4 * m - 2) * ((4 * m - 1) * (4 * m * ((4 * m + 1) * ((4 * m + 2) * 1)))) := hdesc.symm
          _ = (4 * m + 2) * (4 * m + 1) * (4 * m) * (4 * m - 1) * (4 * m - 2) := by ring
      have h16 : 16 ∣ 120 * Nat.choose (4 * m + 2) 5 := by
        rw [h120]
        refine ⟨(2 * m + 1) * (4 * m + 1) * m * (4 * m - 1) * (2 * m - 1), ?_⟩
        have h42 : 4 * m - 2 = 2 * (2 * m - 1) := by omega
        rw [h42]; ring
      rcases h16 with ⟨q, hq⟩
      have h2 : 2 ∣ Nat.choose (2 * (2 * m + 1)) 5 := by
        have : 2 * (2 * m + 1) = 4 * m + 2 := by omega
        rw [this]; omega
      rcases h2 with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    have hc3 : ((Nat.choose (2 * (2 * m + 1) - 2) 3 : ℕ) : Polynomial (CohBSO (2 * m + 1))) = 0 := by
      have : 2 * (2 * m + 1) - 2 = 2 * (2 * m) := by omega
      rw [this]
      exact natCast_zmod2_eq_zero_of_even (choose_three_even (2 * m))
    have hc2 : ((Nat.choose (2 * (2 * m + 1) - 3) 2 : ℕ) : Polynomial (CohBSO (2 * m + 1))) = 1 := by
      apply natCast_zmod2_eq_one_of_odd
      rw [Nat.choose_two_right]
      have hsub1 : 2 * (2 * m + 1) - 3 = 4 * m - 1 := by omega
      have hsub2 : 4 * m - 1 - 1 = 2 * (2 * m - 1) := by omega
      rw [hsub1, hsub2, mul_comm (4 * m - 1), mul_assoc,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      exact Odd.mul ⟨m - 1, by omega⟩ ⟨2 * m - 1, by omega⟩
    have hc1 : ((Nat.choose (2 * (2 * m + 1) - 4) 1 : ℕ) : Polynomial (CohBSO (2 * m + 1))) = 0 := by
      rw [Nat.choose_one_right]
      exact natCast_zmod2_eq_zero_of_even ⟨2 * m - 1, by omega⟩
    rw [hc5, hc3, hc2, hc1]
    simp only [zero_mul, one_mul, zero_add, add_zero]
    ring
  refine ⟨h5, ?_⟩
  rw [IsTodaInvariant, map_add, map_mul, h5, (part2_w2 d (by omega)).1, if_pos hodd,
      part2_w3 d (by omega)]
  have h2 : (2 : Polynomial (CohBSO d)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    have h := congrArg (algebraMap (ZMod 2) (Polynomial (CohBSO d))) this
    rwa [map_ofNat, map_zero] at h
  calc Polynomial.C (sw d 5) + Polynomial.C (sw d 3) * Polynomial.X ^ 2 +
        (Polynomial.C (sw d 2) + Polynomial.X ^ 2) * Polynomial.C (sw d 3)
      = Polynomial.C (sw d 5 + sw d 2 * sw d 3) +
        2 * (Polynomial.C (sw d 3) * Polynomial.X ^ 2) := by
          simp only [map_add, map_mul]; ring
    _ = Polynomial.C (sw d 5 + sw d 2 * sw d 3) := by rw [h2, zero_mul, add_zero]

/-! ### Part 3: Exact Invariant Subrings for `d = 1` and `d = 2` -/

private lemma part3_d1 (f : CohBSO 1) :
    IsTodaInvariant 1 f ↔ f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
  constructor
  · intro hinv
    rw [IsTodaInvariant] at hinv
    -- Apply eval (0 : Fin 1 → Polynomial (ZMod 2)) to both sides:
    -- LHS maps X 0 ↦ X^2, RHS maps X 0 ↦ 0 (so C (constantCoeff f))
    let ev0 : CohBSO 1 →ₐ[ZMod 2] ZMod 2 := MvPolynomial.aeval (fun _ => (0 : ZMod 2))
    have hmap := congrArg (Polynomial.map ev0.toRingHom) hinv
    have hRHS : (Polynomial.C f).map ev0.toRingHom = Polynomial.C (MvPolynomial.constantCoeff f) := by
      rw [Polynomial.map_C]
      congr 1
      have hev0 : ∀ g : CohBSO 1, ev0 g = MvPolynomial.constantCoeff g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a => simp [ev0]
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [ev0]
      exact hev0 f
    have hLHS : (todaCoaction 1 f).map ev0.toRingHom =
        MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial (ZMod 2)) ^ 2) f := by
      have h : ∀ g : CohBSO 1, (todaCoaction 1 g).map ev0.toRingHom =
          MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial (ZMod 2)) ^ 2) g := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C a =>
          change (todaCoaction 1 (algebraMap (ZMod 2) (CohBSO 1) a)).map ev0.toRingHom = _
          rw [AlgHom.commutes]
          simp [ev0, Polynomial.algebraMap_eq]
        | add p q hp hq =>
          rw [map_add, Polynomial.map_add, map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, Polynomial.map_mul, map_mul, hp]
          congr 1
          fin_cases i
          have hsw : (MvPolynomial.X ⟨0, by decide⟩ : CohBSO 1) = sw 1 2 := by simp [sw]
          rw [hsw, (part2_w2 1 (le_refl 1)).1, if_pos (by decide : Odd 1)]
          simp [ev0, sw]
      exact h f
    rw [hLHS, hRHS] at hmap
    ext m
    by_cases hm : m = 0
    · subst hm
      simp only [MvPolynomial.coeff_C, if_pos rfl]
      rfl
    · have hm0 : m 0 ≠ 0 := by
        intro h0
        apply hm
        ext i; fin_cases i; exact h0
      have hc := congrArg (fun p => Polynomial.coeff p (2 * m 0)) hmap
      rw [Polynomial.coeff_C, if_neg (by omega : 2 * m 0 ≠ 0)] at hc
      have hcoeff : Polynomial.coeff
          (MvPolynomial.aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial (ZMod 2)) ^ 2) f)
          (2 * m 0) = MvPolynomial.coeff m f := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
        rw [Polynomial.finset_sum_coeff]
        rw [Finset.sum_eq_single m]
        · simp only [Fin.prod_univ_one, ← pow_mul, Polynomial.algebraMap_eq,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
        · intro d _ hdm
          have hd0 : d 0 ≠ m 0 := by
            intro h; apply hdm; ext i; fin_cases i; exact h
          simp only [Fin.prod_univ_one, ← pow_mul, Polynomial.algebraMap_eq,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega : 2 * m 0 ≠ 2 * d 0),
            mul_zero]
        · intro hmnot
          rw [MvPolynomial.notMem_support_iff.mp hmnot]
          simp
      rw [hcoeff] at hc
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
      exact hc
  · intro hf
    rw [hf, IsTodaInvariant, MvPolynomial.algHom_C]
    rfl

private lemma part3_d2 (f : CohBSO 2) :
    IsTodaInvariant 2 f ↔
      ∃ p : MvPolynomial (Fin 2) (ZMod 2),
        f = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then sw 2 2 else sw 2 3) p := by
  let R := MvPolynomial (Fin 2) (ZMod 2)
  let emb : R →ₐ[ZMod 2] CohBSO 2 :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then sw 2 2 else sw 2 3)
  constructor
  · intro hinv
    rw [IsTodaInvariant] at hinv
    -- Identify CohBSO 2 = MvPolynomial (Fin 3) (ZMod 2) with Polynomial R via X 2 ↔ Polynomial.X
    let toPoly : CohBSO 2 →ₐ[ZMod 2] Polynomial R :=
      MvPolynomial.aeval (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => Polynomial.C (MvPolynomial.X 0)
        | ⟨1, _⟩ => Polynomial.C (MvPolynomial.X 1)
        | ⟨2, _⟩ => Polynomial.X)
    let evW4 : CohBSO 2 →ₐ[ZMod 2] R :=
      MvPolynomial.aeval (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => MvPolynomial.X 0
        | ⟨1, _⟩ => MvPolynomial.X 1
        | ⟨2, _⟩ => 0)
    -- Compute todaCoaction 2 on sw 2 4: w₄ + w₃ X + w₂ X² + X⁴
    have hw4 : todaCoaction 2 (sw 2 4) =
        Polynomial.C (sw 2 4) + Polynomial.C (sw 2 3) * Polynomial.X +
        Polynomial.C (sw 2 2) * Polynomial.X ^ 2 + Polynomial.X ^ 4 := by
      rw [todaCoaction_sw 2 4 (by omega)]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        sw_zero, sw_one, map_one, map_zero, mul_zero, zero_mul, add_zero]
      have h0 : ((Nat.choose 4 4 : ℕ) : Polynomial (CohBSO 2)) = 1 := by norm_num
      have h2 : ((Nat.choose 2 2 : ℕ) : Polynomial (CohBSO 2)) = 1 := by norm_num
      have h3 : ((Nat.choose 1 1 : ℕ) : Polynomial (CohBSO 2)) = 1 := by norm_num
      have h4 : ((Nat.choose 0 0 : ℕ) : Polynomial (CohBSO 2)) = 1 := by norm_num
      simp only [Nat.sub_zero, Nat.sub_self, h0, h2, h3, h4, one_mul, mul_one, pow_zero, pow_one]
      ring
    -- Apply Polynomial.map evW4.toRingHom to hinv
    have hmap := congrArg (Polynomial.map evW4.toRingHom) hinv
    -- On LHS: X 0 ↦ C (X 0), X 1 ↦ C (X 1), X 2 ↦ C (X 1) * X + C (X 0) * X^2 + X^4
    let g4 : Polynomial R :=
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 + Polynomial.X ^ 4
    have hLHS : ∀ g : CohBSO 2, (todaCoaction 2 g).map evW4.toRingHom = (toPoly g).comp g4 := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.algHom_C]
        change Polynomial.map evW4.toRingHom (Polynomial.C (MvPolynomial.C a)) =
          (Polynomial.C (MvPolynomial.C a)).comp g4
        rw [Polynomial.map_C, Polynomial.C_comp]
        congr 1
        exact MvPolynomial.aeval_C _ a
      | add p q hp hq =>
        simp only [map_add, Polynomial.map_add, Polynomial.add_comp, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, Polynomial.map_mul, Polynomial.mul_comp, hp]
        congr 1
        fin_cases i
        · simp only [toPoly, MvPolynomial.aeval_X]
          have hsw : (MvPolynomial.X ⟨0, by decide⟩ : CohBSO 2) = sw 2 2 := by simp [sw]
          rw [hsw, (part2_w2 2 (by decide)).1, if_neg (by decide : ¬ Odd 2), add_zero, Polynomial.C_comp]
          simp [evW4, sw]
        · simp only [toPoly, MvPolynomial.aeval_X]
          have hsw : (MvPolynomial.X ⟨1, by decide⟩ : CohBSO 2) = sw 2 3 := by simp [sw]
          rw [hsw, part2_w3 2 (by decide), Polynomial.C_comp]
          simp [evW4, sw]
        · simp only [toPoly, MvPolynomial.aeval_X]
          have hsw : (MvPolynomial.X ⟨2, by decide⟩ : CohBSO 2) = sw 2 4 := by simp [sw]
          rw [hsw, hw4, Polynomial.X_comp]
          simp [evW4, sw, g4]
    have hRHS : (Polynomial.C f).map evW4.toRingHom = Polynomial.C (evW4 f) := by
      rw [Polynomial.map_C]; rfl
    rw [hLHS f, hRHS] at hmap
    have hg4_deg : g4.natDegree = 4 := by
      have hdeg : (Polynomial.C (MvPolynomial.X 1) * Polynomial.X +
          Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 : Polynomial R).natDegree < 4 := by
        have h1 : (Polynomial.C (MvPolynomial.X 1) * Polynomial.X : Polynomial R).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        have h2 : (Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 2 : Polynomial R).natDegree ≤ 2 :=
          (Polynomial.natDegree_mul_le).trans (by simp)
        exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (by omega)
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hdeg),
          Polynomial.natDegree_X_pow]
    have hcomp_deg : (toPoly f).comp g4 = Polynomial.C (evW4 f) := hmap
    have hg4_monic : g4.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hg4_deg]
      simp [g4, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul]
    have hdeg0 : (toPoly f).natDegree = 0 := by
      by_contra hne
      set n := (toPoly f).natDegree
      have hlead : (toPoly f).coeff n ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun h0 => hne (by simp [n, h0]))
      have hc := congrArg (fun p => p.coeff (4 * n)) hcomp_deg
      rw [Polynomial.coeff_C, if_neg (by omega : 4 * n ≠ 0)] at hc
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range, Polynomial.finset_sum_coeff] at hc
      rw [Finset.sum_eq_single n] at hc
      · rw [Polynomial.coeff_C_mul] at hc
        have hpow : (g4 ^ n).coeff (4 * n) = 1 := by
          have h1 := (Polynomial.Monic.pow hg4_monic n).leadingCoeff
          rwa [Polynomial.leadingCoeff, Polynomial.Monic.natDegree_pow hg4_monic, hg4_deg, mul_comm] at h1
        rw [hpow, mul_one] at hc
        exact hlead hc
      · intro k hk hkn
        rw [Finset.mem_range] at hk
        rw [Polynomial.coeff_C_mul]
        have hlt : (g4 ^ k).natDegree < 4 * n :=
          lt_of_le_of_lt Polynomial.natDegree_pow_le (by rw [hg4_deg]; omega)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
      · intro h; exfalso; exact h (Finset.mem_range.mpr (Nat.lt_succ_self n))
    -- Hence toPoly f = Polynomial.C (evW4 f)
    have htoPoly : toPoly f = Polynomial.C (evW4 f) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      have h0 := congrArg (Polynomial.eval 0) hcomp_deg
      rw [Polynomial.eval_comp, Polynomial.eval_C] at h0
      have hg40 : g4.eval 0 = 0 := by simp [g4]
      rw [hg40, ← Polynomial.coeff_zero_eq_eval_zero] at h0
      rw [h0]
    -- Apply (Polynomial.aeval (sw 2 4)).comp (Polynomial.mapAlgHom emb) to htoPoly
    refine ⟨evW4 f, ?_⟩
    have hleft : ∀ g : CohBSO 2,
        Polynomial.eval₂ emb.toRingHom (sw 2 4) (toPoly g) = g := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C a =>
        simp only [toPoly, MvPolynomial.aeval_C, AlgHom.commutes]
        change Polynomial.eval₂ emb.toRingHom (sw 2 4) (Polynomial.C (MvPolynomial.C a)) = MvPolynomial.C a
        rw [Polynomial.eval₂_C]
        exact MvPolynomial.aeval_C _ a
      | add g₁ g₂ hg₁ hg₂ =>
        simp only [map_add, Polynomial.eval₂_add, hg₁, hg₂]
      | mul_X g i hg =>
        simp only [map_mul, Polynomial.eval₂_mul, hg]
        congr 1
        fin_cases i
        · simp [toPoly, emb, sw]
          exact MvPolynomial.aeval_X _ 0
        · simp [toPoly, emb, sw]
          exact MvPolynomial.aeval_X _ 1
        · simp [toPoly, emb, sw]
    have hf := hleft f
    rw [htoPoly, Polynomial.eval₂_C] at hf
    exact hf.symm
  · rintro ⟨p, rfl⟩
    rw [IsTodaInvariant]
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C, AlgHom.commutes]
      rfl
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.aeval_X, hp]
      fin_cases i
      · have h0 : (if (⟨0, by decide⟩ : Fin 2) = 0 then sw 2 2 else sw 2 3) = sw 2 2 := rfl
        rw [h0, (part2_w2 2 (by decide)).1, if_neg (by decide : ¬ Odd 2), add_zero]
      · have h1 : (if (⟨1, by decide⟩ : Fin 2) = 0 then sw 2 2 else sw 2 3) = sw 2 3 := rfl
        rw [h1, part2_w3 2 (by decide)]

/-! ### Part 4: Toda's Theorem 4.10 for `BPSO(6)` (`d = 3`) -/

private lemma todaCoaction_3_sw2 :
    todaCoaction 3 (sw 3 2) = Polynomial.C (sw 3 2) + Polynomial.X ^ 2 := by
  rw [(part2_w2 3 (by decide)).1, if_pos (by decide : Odd 3)]

private lemma todaCoaction_3_sw3 :
    todaCoaction 3 (sw 3 3) = Polynomial.C (sw 3 3) :=
  part2_w3 3 (by decide)

private lemma todaCoaction_3_sw4 :
    todaCoaction 3 (sw 3 4) =
      Polynomial.C (sw 3 4) + Polynomial.C (sw 3 3) * Polynomial.X + Polynomial.X ^ 4 := by
  rw [todaCoaction_sw 3 4 (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    sw_zero, sw_one, map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, pow_zero, pow_one]
  have hc0 : ((Nat.choose 6 4 : ℕ) : Polynomial (CohBSO 3)) = 1 :=
    natCast_zmod2_eq_one_of_odd (by decide)
  have hc2 : ((Nat.choose 4 2 : ℕ) : Polynomial (CohBSO 3)) = 0 :=
    natCast_zmod2_eq_zero_of_even (by decide)
  have hc3 : ((Nat.choose 3 1 : ℕ) : Polynomial (CohBSO 3)) = 1 :=
    natCast_zmod2_eq_one_of_odd (by decide)
  rw [hc0, hc2, hc3]
  simp only [one_mul, mul_one, zero_mul, zero_add, add_zero, Nat.cast_one]
  ring

private lemma todaCoaction_3_sw5 :
    todaCoaction 3 (sw 3 5) =
      Polynomial.C (sw 3 5) + Polynomial.C (sw 3 3) * Polynomial.X ^ 2 :=
  (part2_w5 3 (le_refl 3) (by decide)).1

private lemma todaCoaction_3_sw6 :
    todaCoaction 3 (sw 3 6) =
      Polynomial.C (sw 3 6) + Polynomial.C (sw 3 5) * Polynomial.X +
      Polynomial.C (sw 3 4) * Polynomial.X ^ 2 + Polynomial.C (sw 3 3) * Polynomial.X ^ 3 +
      Polynomial.C (sw 3 2) * Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  rw [todaCoaction_sw 3 6 (by omega)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    sw_zero, sw_one, map_one, map_zero, mul_zero, zero_mul, add_zero, Nat.sub_zero,
    Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, pow_zero, pow_one,
    Nat.cast_one, one_mul, mul_one]
  ring

private lemma zmod2_two_eq_zero {R : Type*} [Ring R] [Algebra (ZMod 2) R] : (2 : R) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  have h := congrArg (algebraMap (ZMod 2) R) this
  rwa [map_ofNat, map_zero] at h

private lemma zmod2_add_sq {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : R) = 0 := zmod2_two_eq_zero
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma part4_inv (i : Fin 6) : IsTodaInvariant 3 (bpso6Gen i) := by
  have h2 : (2 : Polynomial (CohBSO 3)) = 0 := zmod2_two_eq_zero
  fin_cases i
  · simp [IsTodaInvariant, bpso6Gen]
  · exact part2_w3 3 (by decide)
  · exact (part2_w5 3 (le_refl 3) (by decide)).2
  · -- y₈ = w₄² + w₂⁴ + w₂ w₃²
    rw [IsTodaInvariant]
    simp only [bpso6Gen, map_add, map_mul, map_pow, todaCoaction_3_sw2, todaCoaction_3_sw3,
      todaCoaction_3_sw4]
    have h4 : (Polynomial.C (sw 3 2) + Polynomial.X ^ 2) ^ 4 =
        Polynomial.C (sw 3 2) ^ 4 + Polynomial.X ^ 8 := by
      have hsq : (Polynomial.C (sw 3 2) + Polynomial.X ^ 2) ^ 2 =
          Polynomial.C (sw 3 2) ^ 2 + Polynomial.X ^ 4 := by
        rw [zmod2_add_sq]; ring
      calc (Polynomial.C (sw 3 2) + Polynomial.X ^ 2) ^ 4
          = ((Polynomial.C (sw 3 2) + Polynomial.X ^ 2) ^ 2) ^ 2 := by ring
        _ = (Polynomial.C (sw 3 2) ^ 2 + Polynomial.X ^ 4) ^ 2 := by rw [hsq]
        _ = Polynomial.C (sw 3 2) ^ 4 + Polynomial.X ^ 8 := by rw [zmod2_add_sq]; ring
    rw [zmod2_add_sq, zmod2_add_sq, h4]
    calc Polynomial.C (sw 3 4) ^ 2 + (Polynomial.C (sw 3 3) * Polynomial.X) ^ 2 +
          (Polynomial.X ^ 4) ^ 2 + (Polynomial.C (sw 3 2) ^ 4 + Polynomial.X ^ 8) +
          (Polynomial.C (sw 3 2) + Polynomial.X ^ 2) * Polynomial.C (sw 3 3) ^ 2
        = Polynomial.C (sw 3 4) ^ 2 + Polynomial.C (sw 3 2) ^ 4 +
          Polynomial.C (sw 3 2) * Polynomial.C (sw 3 3) ^ 2 +
          2 * (Polynomial.C (sw 3 3) ^ 2 * Polynomial.X ^ 2 + Polynomial.X ^ 8) := by ring
      _ = Polynomial.C (sw 3 4) ^ 2 + Polynomial.C (sw 3 2) ^ 4 +
          Polynomial.C (sw 3 2) * Polynomial.C (sw 3 3) ^ 2 := by rw [h2, zero_mul, add_zero]
  · -- y₉ = w₃ w₆ + w₄ w₅ + w₂² (w₅ + w₂ w₃)
    rw [IsTodaInvariant]
    simp only [bpso6Gen, map_add, map_mul, map_pow, todaCoaction_3_sw2, todaCoaction_3_sw3,
      todaCoaction_3_sw4, todaCoaction_3_sw5, todaCoaction_3_sw6]
    have h4 : (4 : Polynomial (CohBSO 3)) = 0 := by
      rw [show (4 : Polynomial (CohBSO 3)) = 2 * 2 by norm_num, h2, zero_mul]
    have h6 : (6 : Polynomial (CohBSO 3)) = 0 := by
      rw [show (6 : Polynomial (CohBSO 3)) = 2 * 3 by norm_num, h2, zero_mul]
    ring_nf
    simp [h2, h4, h6]
  · -- y₁₂ = w₆² + w₂ w₅² + w₂² w₄² + w₂³ w₃²
    rw [IsTodaInvariant]
    simp only [bpso6Gen, map_add, map_mul, map_pow, todaCoaction_3_sw2, todaCoaction_3_sw3,
      todaCoaction_3_sw4, todaCoaction_3_sw5, todaCoaction_3_sw6]
    have h4 : (4 : Polynomial (CohBSO 3)) = 0 := by
      rw [show (4 : Polynomial (CohBSO 3)) = 2 * 2 by norm_num, h2, zero_mul]
    have h6 : (6 : Polynomial (CohBSO 3)) = 0 := by
      rw [show (6 : Polynomial (CohBSO 3)) = 2 * 3 by norm_num, h2, zero_mul]
    ring_nf
    simp [h2, h4, h6]

private lemma part4_rel :
    bpso6Gen 4 ^ 2 + bpso6Gen 1 ^ 2 * bpso6Gen 5 + bpso6Gen 2 ^ 2 * bpso6Gen 3 = 0 := by
  have h2 : (2 : CohBSO 3) = 0 := zmod2_two_eq_zero
  simp only [bpso6Gen]
  calc (sw 3 3 * sw 3 6 + sw 3 4 * sw 3 5 + sw 3 2 ^ 2 * (sw 3 5 + sw 3 2 * sw 3 3)) ^ 2 +
        sw 3 3 ^ 2 * (sw 3 6 ^ 2 + sw 3 2 * sw 3 5 ^ 2 + sw 3 2 ^ 2 * sw 3 4 ^ 2 + sw 3 2 ^ 3 * sw 3 3 ^ 2) +
        (sw 3 5 + sw 3 2 * sw 3 3) ^ 2 * (sw 3 4 ^ 2 + sw 3 2 ^ 4 + sw 3 2 * sw 3 3 ^ 2)
      = 2 * (sw 3 3 ^ 2 * sw 3 6 ^ 2 + sw 3 4 ^ 2 * sw 3 5 ^ 2 + sw 3 2 ^ 4 * sw 3 5 ^ 2 +
          sw 3 2 ^ 6 * sw 3 3 ^ 2 + sw 3 2 * sw 3 3 ^ 2 * sw 3 5 ^ 2 +
          sw 3 2 ^ 2 * sw 3 3 ^ 2 * sw 3 4 ^ 2 + sw 3 2 ^ 3 * sw 3 3 ^ 4 +
          sw 3 3 * sw 3 6 * sw 3 4 * sw 3 5 + sw 3 3 * sw 3 6 * sw 3 2 ^ 2 * sw 3 5 +
          sw 3 3 ^ 2 * sw 3 6 * sw 3 2 ^ 3 + sw 3 4 * sw 3 5 ^ 2 * sw 3 2 ^ 2 +
          sw 3 4 * sw 3 5 * sw 3 2 ^ 3 * sw 3 3 + sw 3 2 ^ 5 * sw 3 5 * sw 3 3 +
          sw 3 5 * sw 3 2 * sw 3 3 * sw 3 4 ^ 2 + sw 3 5 * sw 3 2 ^ 5 * sw 3 3 +
          sw 3 5 * sw 3 2 ^ 2 * sw 3 3 ^ 3) := by ring
    _ = 0 := by rw [h2, zero_mul]

private lemma part4_hom :
    ∃ ψ : (MvPolynomial (Fin 6) (ZMod 2) ⧸ todaIdealBPSO6) →ₐ[ZMod 2] CohBSO 3,
      (∀ i : Fin 6, ψ (Ideal.Quotient.mk todaIdealBPSO6 (MvPolynomial.X i)) = bpso6Gen i) ∧
      (∀ z, IsTodaInvariant 3 (ψ z)) := by
  let f : MvPolynomial (Fin 6) (ZMod 2) →ₐ[ZMod 2] CohBSO 3 := MvPolynomial.aeval bpso6Gen
  have hf : ∀ a ∈ todaIdealBPSO6, f a = 0 := by
    intro a ha
    rw [todaIdealBPSO6] at ha
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
      (fun r x _ hx => by simp [hx]) ha
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [f, bpso6Gen]
    · simp [f, bpso6Gen]
    · simp [f, bpso6Gen]
    · simp only [f, map_add, map_mul, map_pow, MvPolynomial.aeval_X]
      exact part4_rel
  let ψ : (MvPolynomial (Fin 6) (ZMod 2) ⧸ todaIdealBPSO6) →ₐ[ZMod 2] CohBSO 3 :=
    Ideal.Quotient.liftₐ todaIdealBPSO6 f hf
  refine ⟨ψ, ?_, ?_⟩
  · intro i
    change f (MvPolynomial.X i) = bpso6Gen i
    simp [f]
  · intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    change IsTodaInvariant 3 (f p)
    rw [IsTodaInvariant]
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [f, MvPolynomial.aeval_C, AlgHom.commutes]
      rfl
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [f, map_mul, MvPolynomial.aeval_X] at hp ⊢
      rw [hp, part4_inv i]

private lemma part4_nondeg :
    ¬ ∃ p : MvPolynomial (Fin 4) (ZMod 2),
      bpso6Gen 4 = MvPolynomial.aeval
        (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => bpso6Gen 1
          | ⟨1, _⟩ => bpso6Gen 2
          | ⟨2, _⟩ => bpso6Gen 3
          | ⟨3, _⟩ => bpso6Gen 5) p := by
  rintro ⟨p, hp⟩
  -- Evaluate CohBSO 3 into Polynomial (ZMod 2) via w₂ ↦ 0, w₃ ↦ 0, w₄ ↦ X, w₅ ↦ 1, w₆ ↦ 0
  let ev : CohBSO 3 →ₐ[ZMod 2] Polynomial (ZMod 2) :=
    MvPolynomial.aeval (fun i : Fin 5 =>
      match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => Polynomial.X
      | ⟨3, _⟩ => 1
      | ⟨4, _⟩ => 0)
  have hev4 : ev (bpso6Gen 4) = Polynomial.X := by
    simp [ev, bpso6Gen, sw]
  have hev1 : ev (bpso6Gen 1) = 0 := by simp [ev, bpso6Gen, sw]
  have hev2 : ev (bpso6Gen 2) = 1 := by simp [ev, bpso6Gen, sw]
  have hev3 : ev (bpso6Gen 3) = Polynomial.X ^ 2 := by simp [ev, bpso6Gen, sw]
  have hev5 : ev (bpso6Gen 5) = 0 := by simp [ev, bpso6Gen, sw]
  have h := congrArg ev hp
  rw [hev4] at h
  -- Every element in the image of ev ∘ aeval ![y₃, y₅, y₈, y₁₂] has coeff 1 = 0
  have hcoeff1 : ∀ q : MvPolynomial (Fin 4) (ZMod 2),
      Polynomial.coeff (ev (MvPolynomial.aeval
        (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => bpso6Gen 1
          | ⟨1, _⟩ => bpso6Gen 2
          | ⟨2, _⟩ => bpso6Gen 3
          | ⟨3, _⟩ => bpso6Gen 5) q)) 1 = 0 := by
    intro q
    have hcomp : ev (MvPolynomial.aeval
        (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => bpso6Gen 1
          | ⟨1, _⟩ => bpso6Gen 2
          | ⟨2, _⟩ => bpso6Gen 3
          | ⟨3, _⟩ => bpso6Gen 5) q) =
        MvPolynomial.aeval (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (0 : Polynomial (ZMod 2))
          | ⟨1, _⟩ => 1
          | ⟨2, _⟩ => Polynomial.X ^ 2
          | ⟨3, _⟩ => 0) q := by
      let lhs : MvPolynomial (Fin 4) (ZMod 2) →ₐ[ZMod 2] Polynomial (ZMod 2) :=
        ev.comp (MvPolynomial.aeval (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => bpso6Gen 1
          | ⟨1, _⟩ => bpso6Gen 2
          | ⟨2, _⟩ => bpso6Gen 3
          | ⟨3, _⟩ => bpso6Gen 5))
      let rhs : MvPolynomial (Fin 4) (ZMod 2) →ₐ[ZMod 2] Polynomial (ZMod 2) :=
        MvPolynomial.aeval (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (0 : Polynomial (ZMod 2))
          | ⟨1, _⟩ => 1
          | ⟨2, _⟩ => Polynomial.X ^ 2
          | ⟨3, _⟩ => 0)
      have heq : lhs = rhs := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [lhs, rhs, hev1, hev2, hev3, hev5]
      exact AlgHom.congr_fun heq q
    rw [hcomp]; clear hcomp
    -- Show coeff 1 is 0 by induction on q (even stronger: all odd coeffs are 0)
    suffices ∀ m : ℕ, Odd m → Polynomial.coeff
        (MvPolynomial.aeval (fun i : Fin 4 =>
          match i with
          | ⟨0, _⟩ => (0 : Polynomial (ZMod 2))
          | ⟨1, _⟩ => 1
          | ⟨2, _⟩ => Polynomial.X ^ 2
          | ⟨3, _⟩ => 0) q) m = 0 from this 1 (by decide)
    induction q using MvPolynomial.induction_on with
    | C a =>
      intro m hm
      simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.coeff_C]
      rw [if_neg (by rcases hm with ⟨r, rfl⟩; omega)]
    | add q₁ q₂ hq₁ hq₂ =>
      intro m hm
      simp only [map_add, Polynomial.coeff_add, hq₁ m hm, hq₂ m hm, add_zero]
    | mul_X q i hq =>
      intro m hm
      fin_cases i
      · simp
      · simpa using hq m hm
      · simp only [map_mul, MvPolynomial.aeval_X]
        rw [mul_comm, Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · exact hq (m - 2) (by rcases hm with ⟨r, rfl⟩; exact ⟨r - 1, by omega⟩)
        · rfl
      · simp
  have h1 := congrArg (fun r => Polynomial.coeff r 1) h
  rw [Polynomial.coeff_X_one, hcoeff1 p] at h1
  exact one_ne_zero h1

end MO403769Proof

theorem OMA.solution : type_of% @OMA.S_mo_403769.main :=
  ⟨fun d f => ⟨MO403769Proof.part1_counit d f,
               MO403769Proof.part1_coassoc d f,
               MO403769Proof.part1_invol d f⟩,
   ⟨fun d hd => MO403769Proof.part2_w2 d hd,
    fun d hd => MO403769Proof.part2_w3 d hd,
    fun d hd hodd => MO403769Proof.part2_w5 d hd hodd⟩,
   ⟨fun f => MO403769Proof.part3_d1 f,
    fun f => MO403769Proof.part3_d2 f⟩,
   ⟨fun i => MO403769Proof.part4_inv i,
    MO403769Proof.part4_rel,
    MO403769Proof.part4_hom,
    MO403769Proof.part4_nondeg⟩⟩

