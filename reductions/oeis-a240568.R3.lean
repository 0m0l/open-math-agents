-- Formalizes the proof of Rosser and Schoenfeld’s 1975 Mathematics of Computation paper (DOI 10.1090/S0025-5718-1975-0457373-7) and Dusart’s detailed proof in his 1998 Limoges thesis, §1.9, Théorème 1.14.
-- Credit: @MBimrose
import OMAStatements.S_oeis_a240568
import Mathlib

/-!
# Root reduction `oeis-a240568.R3`

This reduction replaces the exact Dusart lower bound `R1.H2` (equivalently its
explicit π-upper step `R1.H2.R1.H1`) by the genuinely weaker constant-4
π-upper bound `H2` on `x ≥ 10000`, keeping the Massias–Robin upper bound `H1`
and the finite Mandl range `H3` of `R1`.  The proof inlines our own 0-sorry
development `proofs/oeis-a240568.ssr12.assembled.lean` (gap identity, quadratic
sum bound, finite kernel certificate for `n < 32768`, and the weak-`H2`
assembly).
-/

namespace OMA.R_oeis_a240568_R3

open OMA.S_oeis_a240568

/-- Massias–Robin upper bound `p_k ≤ k (log k + log log k - 0.9385)`, `k ≥ 8602`. -/
def H1 : Prop := ∀ k : ℕ, 8602 ≤ k →
  (prime k : ℝ) ≤ k * (Real.log k + Real.log (Real.log k) - 9385 / 10000)

/-- Constant-4 explicit π-upper bound on the analytic tail `x ≥ 10000`. -/
def H2 : Prop := ∀ x : ℝ, 10000 ≤ x →
  (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
    x / (Real.log x - 1 - (4 : ℝ) / Real.log x)

/-- Mandl's inequality on the finite range `8 < n < 90000`. -/
def H3 : Prop := ∀ n : ℕ, 8 < n → n < 90000 → 0 < a n

/-- Dusart lower bound (needed only internally by one unused-in-final legacy lemma). -/
private def R1H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  (k : ℝ) * (Real.log k + Real.log (Real.log k) - 1) ≤ prime k

end OMA.R_oeis_a240568_R3


/-!
# A240568 direct invariants: gap form and weakened quadratic reduction

This file records two direct, self-contained contributions for Mandl's inequality:
* the exact gap-weighted identity for `a n`;
* kernel-checked algebra reducing Mandl to strictly weaker prime-bound constants than
  the ones used in `R_oeis_a240568_R1` (either `H1` may be weakened from `0.9385` to `0.65`,
  or `H2` may be weakened from `1` to `1.3`, keeping the other bound).
-/

namespace OMA.SSR12Direct

open OMA.S_oeis_a240568

noncomputable section

private lemma prime_one : prime 1 = 2 := by
  unfold prime
  norm_num [Nat.nth_prime_zero_eq_two]

private lemma sum_gap (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, ((prime (j + 1) : ℤ) - (prime j : ℤ))) =
      (prime (m + 1) : ℤ) - (prime 1 : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      rw [ih]
      ring

private lemma gap_identity (n : ℕ) (hn : 1 ≤ n) :
    a n =
      (∑ j ∈ Finset.Icc 1 (n - 1),
        (2 * (j : ℤ) - (n : ℤ)) * ((prime (j + 1) : ℤ) - (prime j : ℤ))) -
        2 * (n : ℤ) := by
  induction n, hn using Nat.le_induction with
  | base =>
      norm_num [a, Finset.sum_Icc_succ_top, prime_one]
  | succ n hn ih =>
      have hsum_n : ∑ k ∈ Finset.Icc 1 (n + 1), (prime k : ℤ) =
          (∑ k ∈ Finset.Icc 1 n, (prime k : ℤ)) + (prime (n + 1) : ℤ) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have ha_diff :
          a (n + 1) = a n + ((n : ℤ) - 1) * (prime (n + 1) : ℤ) - (n : ℤ) * (prime n : ℤ) := by
        unfold a
        rw [hsum_n]
        push_cast
        ring
      have hFsplit :
          (∑ j ∈ Finset.Icc 1 ((n + 1) - 1),
            (2 * (j : ℤ) - ((n + 1 : ℕ) : ℤ)) *
              ((prime (j + 1) : ℤ) - (prime j : ℤ))) =
          (∑ j ∈ Finset.Icc 1 (n - 1),
            ((2 * (j : ℤ) - (n : ℤ)) *
              ((prime (j + 1) : ℤ) - (prime j : ℤ)) -
              ((prime (j + 1) : ℤ) - (prime j : ℤ)))) +
          (2 * (n : ℤ) - ((n + 1 : ℕ) : ℤ)) *
            ((prime (n + 1) : ℤ) - (prime n : ℤ)) := by
        have hnsub : n + 1 - 1 = n := by omega
        rw [hnsub]
        have hI : Finset.Icc 1 n = Finset.Icc 1 ((n - 1) + 1) :=
          congrArg (fun t => Finset.Icc 1 t) (by omega : n = (n - 1) + 1)
        rw [hI]
        rw [Finset.sum_Icc_succ_top (show 1 ≤ (n - 1) + 1 by omega)]
        have hnm1 : (n - 1) + 1 = n := by omega
        simp only [hnm1]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        push_cast
        ring
      have hgap := sum_gap (n - 1)
      have hnm1 : n - 1 + 1 = n := by omega
      rw [hnm1] at hgap
      rw [prime_one] at hgap
      have hFdiff :
          ((∑ j ∈ Finset.Icc 1 ((n + 1) - 1),
            (2 * (j : ℤ) - ((n + 1 : ℕ) : ℤ)) *
              ((prime (j + 1) : ℤ) - (prime j : ℤ))) - 2 * ((n + 1 : ℕ) : ℤ)) =
          ((∑ j ∈ Finset.Icc 1 (n - 1),
            (2 * (j : ℤ) - (n : ℤ)) * ((prime (j + 1) : ℤ) - (prime j : ℤ))) -
            2 * (n : ℤ)) +
          ((n : ℤ) - 1) * (prime (n + 1) : ℤ) - (n : ℤ) * (prime n : ℤ) := by
        rw [hFsplit, Finset.sum_sub_distrib, hgap]
        push_cast
        ring
      rw [ha_diff, hFdiff, ih]


/-! ## Elementary numerical log bounds -/

private lemma log8602_upper : Real.log 8602 ≤ 91 / 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h9 : ((271 / 100 : ℝ)) ^ 9 ≤ (Real.exp 1) ^ 9 := by
    gcongr
    linarith [Real.exp_one_gt_d9]
  have h01 : (1 + 1 / 10 : ℝ) ≤ Real.exp (1 / 10) := by
    have := Real.add_one_le_exp (1 / 10)
    linarith
  have he : Real.exp (91 / 10 : ℝ) = (Real.exp 1) ^ 9 * Real.exp (1 / 10) := by
    rw [show (91 / 10 : ℝ) = 9 + 1 / 10 by norm_num, Real.exp_add]
    congr 1
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (8602 : ℝ) ≤ (271 / 100 : ℝ) ^ 9 * (1 + 1 / 10) := by norm_num
    _ ≤ (Real.exp 1) ^ 9 * Real.exp (1 / 10) := by gcongr

private lemma loglog8602_upper : Real.log (Real.log 8602) ≤ 23 / 10 := by
  have hL := log8602_upper
  have hpos : 0 < Real.log 8602 := Real.log_pos (by norm_num)
  calc Real.log (Real.log 8602) ≤ Real.log (91 / 10) :=
        Real.log_le_log hpos hL
    _ ≤ 23 / 10 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2 : ((271 / 100 : ℝ)) ^ 2 ≤ (Real.exp 1) ^ 2 := by
        gcongr
        linarith [Real.exp_one_gt_d9]
      have h03 : (1 + 3 / 10 : ℝ) ≤ Real.exp (3 / 10) := by
        have := Real.add_one_le_exp (3 / 10)
        linarith
      have he : Real.exp (23 / 10 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (3 / 10) := by
        rw [show (23 / 10 : ℝ) = 2 + 3 / 10 by norm_num, Real.exp_add]
        congr 1
        rw [← Real.exp_nat_mul]
        norm_num
      rw [he]
      calc (91 / 10 : ℝ) ≤ (271 / 100 : ℝ) ^ 2 * (1 + 3 / 10) := by norm_num
        _ ≤ (Real.exp 1) ^ 2 * Real.exp (3 / 10) := by gcongr

private lemma log8601_lower : 9 ≤ Real.log 8601 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h9 : (Real.exp 1) ^ 9 ≤ (272 / 100 : ℝ) ^ 9 := by
    gcongr
    linarith [Real.exp_one_lt_d9]
  have he : Real.exp (9 : ℝ) = (Real.exp 1) ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (Real.exp 1) ^ 9 ≤ (272 / 100 : ℝ) ^ 9 := h9
    _ ≤ (8601 : ℝ) := by norm_num

private lemma loglog8601_lower : 2 ≤ Real.log (Real.log 8601) := by
  have hL := log8601_lower
  have hpos : 0 < Real.log 8601 := by linarith
  have h92 : (2 : ℝ) ≤ Real.log 9 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h2 : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := by
      gcongr
      linarith [Real.exp_one_lt_d9]
    have he : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    calc (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := h2
      _ ≤ (9 : ℝ) := by norm_num
  have hlog : Real.log 9 ≤ Real.log (Real.log 8601) :=
    Real.log_le_log (by norm_num) hL
  linarith

private lemma log_lin_sharp (x : ℝ) (hx : 1 ≤ x) : Real.log x ≤ x / 1000 + 10 := by
  have hxpos : 0 < x := by linarith
  have h := Real.log_le_sub_one_of_pos (x := x / 1000) (by positivity)
  rw [Real.log_div hxpos.ne' (by norm_num)] at h
  have h1000 : Real.log 1000 ≤ 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h10 : (271 / 100 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := by
      gcongr
      linarith [Real.exp_one_gt_d9]
    have he : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    calc (1000 : ℝ) ≤ (271 / 100 : ℝ) ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := h10
  linarith


/-! ## The quadratic potential and one-step inequality -/

private def u (x : ℝ) : ℝ := Real.log x + Real.log (Real.log x)

private def G (β x : ℝ) : ℝ := x ^ 2 * (u x - β) / 2

private lemma u_succ_lower (x : ℝ) (hx : 1 < x) : u x + 1 / (x + 1) ≤ u (x + 1) := by
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hL : Real.log x + 1 / (x + 1) ≤ Real.log (x + 1) := by
    have h := Real.log_le_sub_one_of_pos (x := x / (x + 1)) (by positivity)
    rw [Real.log_div hxpos.ne' (by positivity)] at h
    have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by
      field_simp
      ring
    linarith
  have hpos1 : 0 < 1 / (x + 1) := by positivity
  have hM : Real.log (Real.log x) ≤ Real.log (Real.log (x + 1)) :=
    Real.log_le_log hlogx (by linarith)
  unfold u
  linarith

private lemma u_succ_upper (x : ℝ) (hx : 1 < x) :
    u (x + 1) ≤ u x + 1 / x + 1 / (x * Real.log x) := by
  have hxpos : 0 < x := by linarith
  set L : ℝ := Real.log x with hLdef
  have hLpos : 0 < L := Real.log_pos hx
  have hLup : Real.log (x + 1) ≤ L + 1 / x := by
    have hmul : x + 1 = x * (1 + 1 / x) := by field_simp; try ring
    have hlog : Real.log (x + 1) = L + Real.log (1 + 1 / x) := by
      rw [hmul, Real.log_mul hxpos.ne' (by positivity)]
    have h1 : Real.log (1 + 1 / x) ≤ 1 / x := by
      have := Real.log_le_sub_one_of_pos (x := 1 + 1 / x) (by positivity)
      linarith
    linarith
  have hLpos1 : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
  have hratio_pos : 0 < Real.log (x + 1) / L := by positivity
  have hratio_le : Real.log (x + 1) / L ≤ 1 + 1 / (x * L) := by
    rw [div_le_iff₀ hLpos]
    have he : (1 + 1 / (x * L)) * L = L + 1 / x := by
      field_simp [hxpos.ne', hLpos.ne']
      try ring
    linarith
  have hlogratio_le : Real.log (Real.log (x + 1) / L) ≤ 1 / (x * L) := by
    calc Real.log (Real.log (x + 1) / L)
        ≤ Real.log (x + 1) / L - 1 := Real.log_le_sub_one_of_pos hratio_pos
      _ ≤ 1 / (x * L) := by linarith
  have hlogdiv : Real.log (Real.log (x + 1) / L) =
      Real.log (Real.log (x + 1)) - Real.log L :=
    Real.log_div hLpos1.ne' hLpos.ne'
  have hMup : Real.log (Real.log (x + 1)) ≤ Real.log L + 1 / (x * L) := by
    linarith
  unfold u
  rw [hLdef]
  linarith

private lemma G_succ_sub_lower (x β : ℝ) (hx : 1 < x) :
    (x + 1 / 2) * u x + x * (1 / 2 - β) + (1 - β) / 2 ≤ G β (x + 1) - G β x := by
  have hlow := u_succ_lower x hx
  have hv : x + 1 ≤ (x + 1) ^ 2 * (u (x + 1) - u x) := by
    have hm := mul_le_mul_of_nonneg_left hlow (sq_nonneg (x + 1))
    have he : (x + 1) ^ 2 * (1 / (x + 1)) = x + 1 := by
      field_simp [show x + 1 ≠ 0 by linarith]
      try ring
    nlinarith
  unfold G
  nlinarith

private lemma step_of_margin (x α β c : ℝ) (hx : 1 < x)
    (hm : (x + 1) * (u x + 1 / x + 1 / (x * Real.log x) - α) + c * x ≤
      (x + 1 / 2) * u x + x * (1 / 2 - β) + (1 - β) / 2) :
    (x + 1) * (u (x + 1) - α) + c * x ≤ G β (x + 1) - G β x := by
  have hup := u_succ_upper x hx
  have hG := G_succ_sub_lower x β hx
  have hm' := mul_le_mul_of_nonneg_left hup (show 0 ≤ x + 1 by linarith)
  linarith

private lemma crude_step_setup (x : ℝ) (hx : 8601 ≤ x) :
    u x ≤ x / 500 + 20 ∧
      (1 + 1 / x) * (1 + 1 / Real.log x) ≤ 4 := by
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL9 : 9 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 8601) hx
    linarith [log8601_lower]
  have hLpos : 0 < Real.log x := by linarith
  have hlin := log_lin_sharp x hx1
  have hlogL : Real.log (Real.log x) ≤ Real.log x := by
    have := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hu : u x ≤ x / 500 + 20 := by
    unfold u
    linarith
  have hix : 1 + 1 / x ≤ 2 := by
    have h : 1 / x ≤ 1 := by
      rw [div_le_one hxpos]
      linarith
    linarith
  have hiL : 1 + 1 / Real.log x ≤ 2 := by
    have h : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hLpos]
      linarith
    linarith
  have hprod : (1 + 1 / x) * (1 + 1 / Real.log x) ≤ 4 := by
    have hp1 : 0 ≤ 1 + 1 / x := by positivity
    have hp2 : 0 ≤ 1 + 1 / Real.log x := by positivity
    nlinarith [mul_le_mul hix hiL hp2 (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨hu, hprod⟩

private lemma step_weakH1 (x : ℝ) (hx : 8601 ≤ x) :
    (x + 1) * (u (x + 1) - 13 / 20) + (13 / 100) * x ≤
      G 1 (x + 1) - G 1 x := by
  have hx1 : 1 < x := by linarith
  obtain ⟨hu, hprod⟩ := crude_step_setup x hx
  apply step_of_margin x (13 / 20) 1 (13 / 100) hx1
  have hL9 : 9 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 8601) hx
    linarith [log8601_lower]
  have hLpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := by linarith
  have hm' : (x + 1) * (u x + 1 / x + 1 / (x * Real.log x) - 13 / 20) +
      (13 / 100) * x =
      (x + 1) * (u x - 13 / 20) +
        (1 + 1 / x) * (1 + 1 / Real.log x) + (13 / 100) * x := by
    field_simp [hxpos.ne', hLpos.ne']
    try ring
  rw [hm']
  nlinarith [hu, hprod, hx]

private lemma step_weakH2 (x : ℝ) (hx : 8601 ≤ x) :
    (x + 1) * (u (x + 1) - 9385 / 10000) + (13 / 100) * x ≤
      G (13 / 10) (x + 1) - G (13 / 10) x := by
  have hx1 : 1 < x := by linarith
  obtain ⟨hu, hprod⟩ := crude_step_setup x hx
  apply step_of_margin x (9385 / 10000) (13 / 10) (13 / 100) hx1
  have hL9 : 9 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 8601) hx
    linarith [log8601_lower]
  have hLpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := by linarith
  have hm' : (x + 1) * (u x + 1 / x + 1 / (x * Real.log x) - 9385 / 10000) +
      (13 / 100) * x =
      (x + 1) * (u x - 9385 / 10000) +
        (1 + 1 / x) * (1 + 1 / Real.log x) + (13 / 100) * x := by
    field_simp [hxpos.ne', hLpos.ne']
    try ring
  rw [hm']
  nlinarith [hu, hprod, hx]


/-! ## Summation induction and final quadratic comparison -/

private def H1Weak : Prop := ∀ k : ℕ, 8602 ≤ k →
  (prime k : ℝ) ≤ k * (u k - 13 / 20)

private def H2Weak : Prop := ∀ k : ℕ, 2 ≤ k →
  (k : ℝ) * (u k - 13 / 10) ≤ (prime k : ℝ)

private lemma sumBound_general (α β c : ℝ)
    (h1 : ∀ k : ℕ, 8602 ≤ k → (prime k : ℝ) ≤ k * (u k - α))
    (hstep : ∀ x : ℝ, 8601 ≤ x →
      (x + 1) * (u (x + 1) - α) + c * x ≤ G β (x + 1) - G β x)
    (n : ℕ) (hn : 8601 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (prime k : ℝ)) +
        c * (((n : ℝ) * (n - 1) - 8601 * 8600)) / 2 ≤
      8601 * (prime 8602 : ℝ) + G β n - G β 8601 := by
  induction n, hn using Nat.le_induction with
  | base =>
      have h : ∑ k ∈ Finset.Icc 1 8601, (prime k : ℝ) ≤ 8601 * (prime 8602 : ℝ) := by
        have h' := Finset.sum_le_card_nsmul (Finset.Icc 1 8601) (fun k => (prime k : ℝ))
          (prime 8602 : ℝ) (fun k hk => by
            have hk' := Finset.mem_Icc.1 hk
            unfold prime
            exact_mod_cast Nat.nth_monotone Nat.infinite_setOfPred_prime
              (by omega : k - 1 ≤ 8602 - 1))
        simpa using h'
      norm_num
      linarith
  | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hs := hstep (n : ℝ) (by exact_mod_cast hn)
      have hp := h1 (n + 1) (by omega)
      have hcf :
          c * ((((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) - 8601 * 8600)) / 2 =
            c * (((n : ℝ) * (n - 1) - 8601 * 8600)) / 2 + c * (n : ℝ) := by
        ring
      push_cast at hs hp ⊢
      rw [hcf]
      linarith [ih, hs, hp]

private lemma finish_quadratic (n : ℕ) (hn : 90000 ≤ n) (β : ℝ) (hβ : β ≤ 13 / 10)
    (h1p : (prime 8602 : ℝ) ≤ 8602 * (43 / 4))
    (h2n : (n : ℝ) * (u n - β) ≤ (prime n : ℝ))
    (hsum : (∑ k ∈ Finset.Icc 1 n, (prime k : ℝ)) +
        (13 / 100) * (((n : ℝ) * (n - 1) - 8601 * 8600)) / 2 ≤
      8601 * (prime 8602 : ℝ) + G β n - G β 8601) :
    (0 : ℝ) < ((a n : ℤ) : ℝ) := by
  have hnR : (90000 : ℝ) ≤ n := by exact_mod_cast hn
  have hG8601 : (8601 : ℝ) ^ 2 * (97 / 10) / 2 ≤ G β 8601 := by
    have hu : 11 ≤ u 8601 := by
      unfold u
      linarith [log8601_lower, loglog8601_lower]
    unfold G
    nlinarith
  have hbase : 8601 * (prime 8602 : ℝ) - G β 8601 ≤ 8731158933 / 20 := by
    nlinarith [h1p, hG8601]
  have hquad : (521686191 : ℝ) ≤
      (13 / 100) * (((n : ℝ) * (n - 1) - 8601 * 8600)) / 2 := by
    have hdiff : (90000 : ℝ) * (90000 - 1) - 8601 * 8600 ≤
        (n : ℝ) * (n - 1) - 8601 * 8600 := by nlinarith
    nlinarith [hdiff]
  have hGn : G β n ≤ (n : ℝ) * (prime n : ℝ) / 2 := by
    unfold G
    have h := mul_le_mul_of_nonneg_left h2n (show 0 ≤ (n : ℝ) / 2 by positivity)
    nlinarith [h]
  have hkey : 2 * ∑ k ∈ Finset.Icc 1 n, (prime k : ℝ) < n * (prime n : ℝ) := by
    nlinarith [hsum, hbase, hquad, hGn]
  have : (0 : ℝ) < ((a n : ℤ) : ℝ) := by
    unfold a
    push_cast
    linarith
  exact this

private lemma h1p_bound_of_weak (h1 : H1Weak) :
    (prime 8602 : ℝ) ≤ 8602 * (43 / 4) := by
  have huK : u 8602 ≤ 57 / 5 := by
    unfold u
    linarith [log8602_upper, loglog8602_upper]
  have hK := h1 8602 le_rfl
  push_cast at hK ⊢
  nlinarith [hK, huK]

private lemma h1p_bound_of_old (h1 : OMA.R_oeis_a240568_R3.H1) :
    (prime 8602 : ℝ) ≤ 8602 * (43 / 4) := by
  have huK : u 8602 ≤ 57 / 5 := by
    unfold u
    linarith [log8602_upper, loglog8602_upper]
  have hK := h1 8602 le_rfl
  unfold u at hK huK
  push_cast at hK ⊢
  nlinarith [hK, huK]

private theorem main_weakH1 (h1 : H1Weak) (h2 : OMA.R_oeis_a240568_R3.R1H2)
    (h3 : OMA.R_oeis_a240568_R3.H3) :
    ∀ n : ℕ, 8 < n → 0 < a n := by
  intro n hn
  rcases Nat.lt_or_ge n 90000 with hlt | hge
  · exact h3 n hn hlt
  · have hsum := sumBound_general (13 / 20) 1 (13 / 100) h1
      (fun x hx => by simpa using step_weakH1 x hx) n (by omega)
    have h2n : (n : ℝ) * (u n - 1) ≤ (prime n : ℝ) := by
      simpa [u] using h2 n (by omega)
    have hfin := finish_quadratic n hge 1 (by norm_num) (h1p_bound_of_weak h1) h2n hsum
    exact_mod_cast hfin

private theorem main_weakH2 (h1 : OMA.R_oeis_a240568_R3.H1) (h2 : H2Weak)
    (h3 : OMA.R_oeis_a240568_R3.H3) :
    ∀ n : ℕ, 8 < n → 0 < a n := by
  intro n hn
  rcases Nat.lt_or_ge n 90000 with hlt | hge
  · exact h3 n hn hlt
  · have hsum := sumBound_general (9385 / 10000) (13 / 10) (13 / 100) h1
      (fun x hx => by simpa using step_weakH2 x hx) n (by omega)
    have h2n := h2 n (by omega)
    have hfin := finish_quadratic n hge (13 / 10) (by norm_num)
      (h1p_bound_of_old h1) h2n hsum
    exact_mod_cast hfin


/-! ## Transfer: a weaker pi upper bound suffices for the weakened H2 -/

private lemma log_ten_ge_two : (2 : ℝ) ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h2 : (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := by
    gcongr
    linarith [Real.exp_one_lt_d9]
  have he : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (Real.exp 1) ^ 2 ≤ (272 / 100 : ℝ) ^ 2 := h2
    _ ≤ (10 : ℝ) := by norm_num

private lemma log_twenty_le_three : Real.log 20 ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h3 : (2718 / 1000 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by
    gcongr
    linarith [Real.exp_one_gt_d9]
  have he : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := h3

private lemma log_lower_32768 (x : ℝ) (hx : 32768 ≤ x) : (1039 / 100 : ℝ) ≤ Real.log x := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 32768) hx
  have he : (32768 : ℝ) = 2 ^ 15 := by norm_num
  rw [he, Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

private lemma pi_upper_four_implies_nth_lower_weak
    (hpi : ∀ x : ℝ, 10000 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / (Real.log x - 1 - (4 : ℝ) / Real.log x))
    (n : ℕ) (hn : 32768 ≤ n) :
    (n : ℝ) * (u n - 13 / 10) ≤ (Nat.nth Nat.Prime (n - 1) : ℝ) := by
  let k : ℝ := n
  have hk : 32768 ≤ k := by
    change (32768 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hk0 : 0 < k := by linarith
  let y : ℝ := Real.log k
  let z : ℝ := Real.log y - 13 / 10
  have hy : (1039 / 100 : ℝ) ≤ y := log_lower_32768 k hk
  have hy0 : 0 < y := by linarith
  have hy10 : 10 ≤ y := by linarith
  have hlogy2 : (2 : ℝ) ≤ Real.log y := by
    calc (2 : ℝ) ≤ Real.log 10 := log_ten_ge_two
      _ ≤ Real.log y := Real.log_le_log (by norm_num) hy10
  have hz : (7 / 10 : ℝ) ≤ z := by
    dsimp only [z]
    linarith
  have hz0 : 0 < z := by linarith
  have hyz : 11 ≤ y + z := by linarith
  let x : ℝ := k * (y + z)
  have hx : 10000 ≤ x := by
    dsimp only [x]
    have hk327 : (32768 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hyzpos : 0 < y + z := by linarith
  have hxlog : Real.log x = y + Real.log (y + z) := by
    dsimp only [x]
    rw [Real.log_mul (ne_of_gt hk0) (ne_of_gt hyzpos)]
  have hloggap : z / (y + z) ≤ Real.log (y + z) - Real.log y := by
    have h := Real.log_le_sub_one_of_pos (x := y / (y + z)) (by positivity)
    rw [Real.log_div (ne_of_gt hy0) (ne_of_gt hyzpos)] at h
    have hcalc : y / (y + z) - 1 = -(z / (y + z)) := by
      field_simp [ne_of_gt hyzpos]
      ring
    linarith
  have hsmallgap : (4 : ℝ) / Real.log x < 3 / 10 + z / (y + z) := by
    rcases le_or_gt y 20 with hy20 | hy20
    · have hzle : z ≤ 17 / 10 := by
        have hlog20 : Real.log y ≤ 3 := by
          calc Real.log y ≤ Real.log 20 := Real.log_le_log hy0 hy20
            _ ≤ 3 := log_twenty_le_three
        dsimp only [z]
        linarith
      have hyzle : y + z ≤ 217 / 10 := by linarith
      have hgapsmall : (7 / 217 : ℝ) ≤ z / (y + z) := by
        rw [le_div_iff₀ hyzpos]
        nlinarith
      have hlogxlow : (123 / 10 : ℝ) ≤ Real.log x := by
        have hlogyz : (2 : ℝ) ≤ Real.log (y + z) := by
          calc (2 : ℝ) ≤ Real.log 10 := log_ten_ge_two
            _ ≤ Real.log (y + z) := Real.log_le_log (by norm_num) (by linarith)
        rw [hxlog]
        linarith
      have hlogxpos : 0 < Real.log x := by linarith
      have hbound : (4 : ℝ) / Real.log x ≤ 40 / 123 := by
        rw [div_le_div_iff₀ hlogxpos (by norm_num)]
        nlinarith
      have hcmp : (40 / 123 : ℝ) < 3 / 10 + 7 / 217 := by norm_num
      linarith
    · have hy20' : (20 : ℝ) < y := hy20
      have hlogyz_nonneg : 0 ≤ Real.log (y + z) :=
        Real.log_nonneg (by linarith)
      have hlogx_gt : (20 : ℝ) < Real.log x := by
        rw [hxlog]
        linarith
      have hlogxpos : 0 < Real.log x := by linarith
      have hbound : (4 : ℝ) / Real.log x < 1 / 5 := by
        rw [div_lt_div_iff₀ hlogxpos (by norm_num)]
        nlinarith
      have hzfrac : 0 ≤ z / (y + z) := div_nonneg hz0.le hyzpos.le
      linarith
  have hstrict : y + z < Real.log x - 1 - (4 : ℝ) / Real.log x := by
    rw [hxlog] at hsmallgap ⊢
    dsimp only [z] at hsmallgap hloggap ⊢
    linarith
  have hdenpos : 0 < Real.log x - 1 - (4 : ℝ) / Real.log x := by linarith
  have hpibound : ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) < k := by
    refine (hpi x hx).trans_lt ?_
    have hxdiv : x / (y + z) = k := by
      dsimp only [x]
      field_simp [ne_of_gt hyzpos]
    have hltdiv : x / (Real.log x - 1 - (4 : ℝ) / Real.log x) < x / (y + z) := by
      rw [div_lt_div_iff₀ hdenpos hyzpos]
      have hxpos : 0 < x := by
        dsimp only [x]
        positivity
      nlinarith [hstrict]
    calc x / (Real.log x - 1 - (4 : ℝ) / Real.log x)
        < x / (y + z) := hltdiv
      _ = k := hxdiv
  have hn1 : 1 ≤ n := by omega
  have hindex : Nat.primeCounting (Nat.nth Nat.Prime (n - 1)) = n := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    have hcount : Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) = n - 1 :=
      Nat.primeCounting'_nth_eq _
    unfold Nat.primeCounting'
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime _), hcount, Nat.sub_add_cancel hn1]
  have heq : x = (n : ℝ) * (u n - 13 / 10) := by
    dsimp only [x, k, y, z, u]
    ring
  rw [← heq]
  by_contra! hlt
  have hfloor : Nat.nth Nat.Prime (n - 1) ≤ ⌊x⌋₊ := Nat.le_floor hlt.le
  have hcontra : n ≤ Nat.primeCounting ⌊x⌋₊ := hindex ▸ Nat.monotone_primeCounting hfloor
  apply (not_le_of_gt hpibound)
  change (n : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ)
  exact_mod_cast hcontra

private theorem H2Weak_of_pi_upper_four
    (hpi : ∀ x : ℝ, 10000 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / (Real.log x - 1 - (4 : ℝ) / Real.log x))
    (hsmall : ∀ n : ℕ, 2 ≤ n → n < 32768 →
      (n : ℝ) * (u n - 13 / 10) ≤ (prime n : ℝ)) :
    H2Weak := by
  intro n hn
  rcases lt_or_ge n 32768 with hlt | hge
  · exact hsmall n hn hlt
  · exact pi_upper_four_implies_nth_lower_weak hpi n hge


/-- Mandl follows from the old `H1` (constant `0.9385`), the substantially weaker
π-upper bound with second-order constant `4`, the finite weak-`H2` check below `32768`,
and the finite Mandl check below `90000`. -/
private theorem main_of_pi_upper_four
    (h1 : OMA.R_oeis_a240568_R3.H1)
    (hpi : ∀ x : ℝ, 10000 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / (Real.log x - 1 - (4 : ℝ) / Real.log x))
    (hsmall : ∀ n : ℕ, 2 ≤ n → n < 32768 →
      (n : ℝ) * (u n - 13 / 10) ≤ (prime n : ℝ))
    (h3 : OMA.R_oeis_a240568_R3.H3) :
    ∀ n : ℕ, 8 < n → 0 < a n :=
  main_weakH2 h1 (H2Weak_of_pi_upper_four hpi hsmall) h3

end

end OMA.SSR12Direct

namespace SSR12FiniteWeak

private def geom (u n : ℕ) := (2^(u*n)-1)/(2^u-1)

private lemma geom_succ (u n : ℕ) (hu : 0 < u) :
    geom u (n+1) = 2^u * geom u n + 1 := by
  have pos : 1 < (2:ℕ)^u := one_lt_pow₀ (by decide) hu.ne'
  have hd : 2^u-1 ∣ (2:ℕ)^(u*n)-1 := by
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  unfold geom
  apply Nat.div_eq_of_eq_mul_right (by omega)
  rw [Nat.mul_add (2^u-1), mul_one, mul_left_comm, Nat.mul_div_cancel' hd,
    Nat.mul_succ, pow_add, mul_comm (2^(u*n)), Nat.mul_sub, mul_one]
  have h : 2^u ≤ (2:ℕ)^u * 2^(u*n) := Nat.le_mul_of_pos_right _ (by positivity)
  omega

private lemma geom_bit (u n i : ℕ) (hu : 0 < u) (hi : (geom u n).testBit i = true) :
    u ∣ i := by
  induction n generalizing i with
  | zero => simp [geom] at hi
  | succ n ih =>
    rw [geom_succ u n hu, Nat.testBit_two_pow_mul_add _
      (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hu.ne')] at hi
    split at hi
    · have h : i = 0 := by
        by_contra hn
        exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
          (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn)).symm.trans hi)
      simp [h]
    · next h =>
      have hh := dvd_add (ih _ hi) (dvd_refl u)
      rwa [Nat.sub_add_cancel (by omega)] at hh

private def strike (p : ℕ) : ℕ := 2^(19*p*2) * geom (19*p) (390000/p)

private def sound (S : ℕ) := ∀ j : ℕ, S.testBit j = true →
    ∃ k : ℕ, j = 19*k ∧ 2 ≤ k ∧ ¬k.Prime

private lemma strike_sound (p : ℕ) (hp : 2 ≤ p) : sound (strike p) := by
  intro j hj
  rw [strike, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hj
  obtain ⟨t,ht⟩ := geom_bit _ _ _ (by omega) hj.2
  have h : j = 19*p*t + 19*p*2 := by omega
  exact ⟨p*(t+2),by rw [h];ring,by nlinarith,Nat.not_prime_mul (by omega) (by omega)⟩

private def sieve (l : List ℕ) := l.foldr (fun p t => strike p ||| t) 0

private lemma sieve_sound (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) : sound (sieve l) := by
  induction l with
  | nil => simp [sieve,sound]
  | cons p l ih =>
    intro i hi
    change (strike p ||| sieve l).testBit i = true at hi
    rw [Nat.testBit_or,Bool.or_eq_true] at hi
    exact hi.elim (strike_sound _ (hl p (by simp)) i)
      (ih (fun q hq => hl q (by simp [hq])) i)

private lemma trunc (S n : ℕ) (hs : sound S) :
    S % 2^(19*(n+1)) =
      2^(19*n) * (if S.testBit (19*n) then 1 else 0) + S % 2^(19*n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul_add _
    (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]
  by_cases hi : i < 19*n
  · simp [hi,show i < 19*(n+1) by omega]
  rw [if_neg hi]
  by_cases he : i = 19*n
  · subst i
    cases hv : S.testBit (19*n) <;> simp [hv,show 19*n < 19*(n+1) by omega]
  have h0 : (if S.testBit (19*n) then (1:ℕ) else 0).testBit (i-19*n) = false := by
    apply Nat.testBit_lt_two_pow
    have := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (show i-19*n ≠ 0 by omega)
    split <;> omega
  rw [h0]
  by_cases hu : i < 19*(n+1)
  · have hb : S.testBit i = false := by
      by_contra! h
      obtain ⟨k,hk,_⟩ := hs i (by simpa using h)
      omega
    simp [hb]
  · simp [hu]

private def marked (S L : ℕ) := (S % 2^(19*L)) % (2^19-1)

private lemma step (S n : ℕ) (hs : sound S) :
    marked S (n+1) ≤ marked S n + (if S.testBit (19*n) then 1 else 0) := by
  unfold marked
  rw [trunc S n hs, Nat.add_mod, Nat.mul_mod, pow_mul,
    Nat.pow_mod (2^19) n (2^19-1),show 2^19 % (2^19-1) = (1:ℕ) by decide, one_pow]
  have h : (if S.testBit (19*n) then (1:ℕ) else 0) < 2^19-1 := by split <;> decide
  rw [Nat.mod_eq_of_lt (by decide : (1:ℕ) < 2^19-1), one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt h, add_comm]
  exact Nat.mod_le _ _

private lemma upper (S L : ℕ) (hs : sound S) :
    Nat.count Nat.Prime L + marked S L ≤ L - 2 := by
  induction L with
  | zero => simp [marked,Nat.mod_one]
  | succ n ih =>
    rw [Nat.count_succ]
    have hu := step S n hs
    by_cases h : S.testBit (19*n) = true
    · obtain ⟨k,hk,hb,hn⟩ := hs _ h
      have hh : k = n := by omega
      subst k
      rw [if_neg hn]
      rw [if_pos h] at hu
      omega
    · rw [if_neg h] at hu
      split
      · next hp => have := hp.two_le; omega
      · omega

private def divs : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641]

private lemma good : sound (sieve divs) := sieve_sound _ (by decide +kernel)

private def cert (S : ℕ) (a b : ℕ) (q : ℕ × ℕ × ℕ) : Bool :=
  let L := q.1
  let i := q.2.1
  let j := q.2.2
  decide (2 ≤ L ∧ L ≤ 390000 ∧
    L - 2 - ((S % 2^(19*L)) % (2^19-1)) < a ∧
    b^512 ≤ 2^i ∧ (i*693148)^512 ≤ 2^j*(512*1000000)^512 ∧
    10 * b * ((i+j)*693148) ≤ (10*L + 13*b)*(512*1000000))
private def table (S a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => decide (32767 < a)
  | w :: rest => cert S a w.1 w.2 && table S (w.1+1) rest

private lemma log_est (x : ℝ) (i : ℕ) (hx : 0 < x) (hi : x^512 ≤ (2:ℝ)^i) :
    Real.log x * (512*1000000) ≤ i*693148 := by
  have hh := Real.log_le_log (by positivity) hi
  rw [Real.log_pow,Real.log_pow] at hh
  have hu := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) i)
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,hu,Nat.cast_nonneg (α := ℝ) i]

set_option maxRecDepth 8192 in
private lemma row (S a b L i j n : ℕ) (hs : sound S)
    (hc : cert S a b (L,i,j) = true) (hn : 2 ≤ n) (ha : a ≤ n) (hb : n ≤ b) :
    (n : ℝ) * (Real.log n + Real.log (Real.log n) - 13 / 10) ≤ OMA.S_oeis_a240568.prime n := by
  simp only [cert,decide_eq_true_eq] at hc
  obtain ⟨hl,_,hcnt,hi,hj,hbound⟩ := hc
  have hp : L ≤ OMA.S_oeis_a240568.prime n := by
    apply (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOf_prime).mp
    change Nat.count Nat.Prime L ≤ n-1
    clear hi hj hbound
    have hu := upper S L hs
    change L - 2 - marked S L < a at hcnt
    omega
  have hpos : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have he : (n : ℝ)^512 ≤ (2:ℝ)^i := by
    exact_mod_cast ((Nat.pow_le_pow_left hb 512).trans hi)
  have h1 := log_est n i (by linarith) he
  have hlog := Real.log_pos hpos
  have h2 : (Real.log n)^512 ≤ (2:ℝ)^j := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (512*1000000)^512 by positivity)
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) h1 512).trans (by exact_mod_cast hj)
  have h3 := log_est (Real.log n) j hlog h2
  have hboundR : (10 : ℝ) * b * (((i : ℝ) + j) * 693148) ≤
      ((10 : ℝ) * L + 13 * b) * (512 * 1000000 : ℝ) := by
    exact_mod_cast hbound
  have hS : (n : ℝ) * (((i : ℝ) + j) * 693148) ≤
      ((L : ℝ) + (13 / 10) * n) * (512 * 1000000 : ℝ) := by
    let A : ℝ := 10 * (((i : ℝ) + j) * 693148) - 13 * (512 * 1000000 : ℝ)
    have hboundA : (b : ℝ) * A ≤ (10 * L : ℝ) * (512 * 1000000 : ℝ) := by
      dsimp only [A]
      nlinarith [hboundR]
    by_cases hA : 0 ≤ A
    · have hbR : (n : ℝ) ≤ b := by exact_mod_cast hb
      have hle : (n : ℝ) * A ≤ (b : ℝ) * A :=
        mul_le_mul_of_nonneg_right hbR hA
      dsimp only [A] at hle hboundA ⊢
      nlinarith [hle, hboundA]
    · have hAneg : A ≤ 0 := le_of_not_ge hA
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hprod : (n : ℝ) * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn0 hAneg
      have hLK : (0 : ℝ) ≤ (10 * L : ℝ) * (512 * 1000000 : ℝ) := by positivity
      dsimp only [A] at hprod ⊢
      nlinarith [hprod, hLK]
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have hsum : (n : ℝ) * ((Real.log n + Real.log (Real.log n)) * (512 * 1000000))
      ≤ (n : ℝ) * (((i : ℝ) + j) * 693148) := by
    have h1n := mul_le_mul_of_nonneg_left h1 hn0
    have h3n := mul_le_mul_of_nonneg_left h3 hn0
    nlinarith [h1n, h3n]
  have htarget : (n : ℝ) * (Real.log n + Real.log (Real.log n) - 13 / 10) ≤ (L : ℝ) := by
    nlinarith [hsum, hS]
  exact htarget.trans (by exact_mod_cast hp)

private lemma cover (S : ℕ) (hs : sound S) (l : List (ℕ × ℕ × ℕ × ℕ))
    (a n : ℕ) (hc : table S a l = true) (hn : 2 ≤ n) (hu : n < 32768) (ha : a ≤ n) :
    (n : ℝ) * (Real.log n + Real.log (Real.log n) - 13 / 10) ≤ OMA.S_oeis_a240568.prime n := by
  induction l generalizing a with
  | nil => simp only [table,decide_eq_true_eq] at hc; omega
  | cons q l ih =>
    obtain ⟨b,L,i,j⟩ := q
    rw [table,Bool.and_eq_true] at hc
    rcases le_or_gt n b with hh|hh
    · exact row S a b L i j n hs hc.1 hn ha hh
    · exact ih _ hc.2 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private lemma tested : table (sieve divs) 2 [
(4, 3, 1024, 242),
(7, 11, 1438, 493),
(10, 19, 1701, 617),
(13, 31, 1895, 696),
(16, 43, 2048, 754),
(20, 59, 2213, 811),
(24, 73, 2348, 855),
(29, 97, 2488, 898),
(32, 113, 2560, 919),
(37, 137, 2668, 949),
(43, 163, 2779, 979),
(48, 193, 2860, 1000),
(55, 227, 2961, 1026),
(61, 263, 3037, 1045),
(67, 293, 3106, 1061),
(75, 337, 3190, 1081),
(83, 383, 3265, 1098),
(91, 433, 3332, 1113),
(99, 479, 3395, 1127),
(109, 541, 3466, 1142),
(119, 601, 3531, 1156),
(128, 659, 3584, 1167),
(138, 727, 3640, 1179),
(149, 797, 3697, 1190),
(159, 863, 3745, 1200),
(171, 941, 3798, 1210),
(183, 1021, 3849, 1220),
(194, 1097, 3892, 1228),
(207, 1187, 3940, 1237),
(221, 1283, 3988, 1246),
(238, 1399, 4043, 1256),
(252, 1499, 4085, 1264),
(267, 1607, 4128, 1272),
(283, 1721, 4171, 1279),
(302, 1861, 4219, 1288),
(321, 1999, 4264, 1295),
(339, 2137, 4304, 1302),
(359, 2287, 4346, 1310),
(377, 2423, 4382, 1316),
(399, 2593, 4424, 1323),
(419, 2741, 4460, 1329),
(440, 2903, 4497, 1335),
(463, 3083, 4534, 1341),
(491, 3301, 4578, 1348),
(519, 3527, 4619, 1355),
(544, 3727, 4653, 1360),
(569, 3929, 4686, 1365),
(595, 4139, 4719, 1370),
(623, 4363, 4753, 1376),
(655, 4621, 4790, 1381),
(689, 4909, 4828, 1387),
(722, 5179, 4862, 1392),
(758, 5477, 4898, 1398),
(794, 5783, 4933, 1403),
(831, 6091, 4966, 1408),
(864, 6379, 4995, 1412),
(902, 6703, 5027, 1417),
(939, 7019, 5056, 1421),
(984, 7411, 5091, 1426),
(1024, 7759, 5120, 1431),
(1071, 8167, 5154, 1435),
(1121, 8609, 5187, 1440),
(1169, 9029, 5218, 1445),
(1215, 9439, 5247, 1449),
(1262, 9857, 5275, 1453),
(1311, 10301, 5303, 1457),
(1364, 10771, 5332, 1461),
(1420, 11287, 5362, 1465),
(1481, 11839, 5393, 1469),
(1544, 12413, 5424, 1473),
(1605, 12973, 5452, 1477),
(1670, 13577, 5482, 1481),
(1738, 14207, 5511, 1485),
(1806, 14843, 5540, 1489),
(1873, 15467, 5567, 1492),
(1940, 16097, 5592, 1496),
(2017, 16823, 5621, 1500),
(2093, 17551, 5649, 1503),
(2168, 18269, 5675, 1507),
(2254, 19087, 5703, 1510),
(2344, 19949, 5732, 1514),
(2437, 20849, 5761, 1518),
(2529, 21737, 5788, 1521),
(2621, 22643, 5815, 1525),
(2716, 23567, 5841, 1528),
(2809, 24481, 5866, 1531),
(2909, 25471, 5892, 1534),
(3013, 26497, 5918, 1538),
(3126, 27617, 5945, 1541),
(3235, 28703, 5970, 1544),
(3352, 29873, 5996, 1547),
(3477, 31139, 6023, 1551),
(3603, 32411, 6050, 1554),
(3723, 33629, 6074, 1557),
(3847, 34883, 6098, 1560),
(3982, 36263, 6124, 1563),
(4111, 37591, 6147, 1566),
(4253, 39047, 6172, 1569),
(4402, 40583, 6198, 1572),
(4548, 42101, 6222, 1575),
(4698, 43651, 6246, 1577),
(4855, 45293, 6270, 1580),
(5024, 47059, 6295, 1583),
(5196, 48859, 6320, 1586),
(5370, 50707, 6345, 1589),
(5548, 52583, 6369, 1592),
(5732, 54539, 6393, 1595),
(5919, 56527, 6416, 1597),
(6099, 58453, 6439, 1600),
(6291, 60497, 6461, 1602),
(6494, 62683, 6485, 1605),
(6709, 65011, 6509, 1608),
(6927, 67369, 6533, 1611),
(7161, 69899, 6557, 1613),
(7387, 72367, 6580, 1616),
(7620, 74903, 6603, 1618),
(7861, 77557, 6626, 1621),
(8108, 80279, 6649, 1624),
(8358, 83023, 6671, 1626),
(8620, 85931, 6694, 1629),
(8898, 89009, 6718, 1631),
(9180, 92153, 6741, 1634),
(9456, 95233, 6762, 1636),
(9745, 98473, 6785, 1639),
(10039, 101771, 6807, 1641),
(10348, 105239, 6829, 1643),
(10669, 108877, 6852, 1646),
(10997, 112583, 6874, 1648),
(11336, 116437, 6896, 1651),
(11686, 120427, 6919, 1653),
(12037, 124433, 6941, 1655),
(12396, 128563, 6962, 1658),
(12762, 132763, 6984, 1660),
(13138, 137077, 7005, 1662),
(13520, 141509, 7027, 1664),
(13920, 146141, 7048, 1667),
(14328, 150883, 7069, 1669),
(14739, 155657, 7090, 1671),
(15167, 160669, 7111, 1673),
(15613, 165901, 7133, 1676),
(16081, 171401, 7155, 1678),
(16552, 176933, 7176, 1680),
(17037, 182653, 7197, 1682),
(17529, 188473, 7218, 1684),
(18035, 194471, 7239, 1686),
(18554, 200671, 7260, 1689),
(19092, 207079, 7281, 1691),
(19632, 213553, 7302, 1693),
(20187, 220217, 7323, 1695),
(20762, 227113, 7343, 1697),
(21349, 234193, 7364, 1699),
(21958, 241561, 7385, 1701),
(22564, 248893, 7405, 1703),
(23192, 256517, 7425, 1705),
(23854, 264577, 7446, 1707),
(24508, 272563, 7466, 1709),
(25191, 280913, 7486, 1711),
(25896, 289577, 7507, 1713),
(26637, 298681, 7527, 1715),
(27383, 307871, 7548, 1717),
(28150, 317333, 7568, 1719),
(28919, 326863, 7588, 1721),
(29701, 336587, 7608, 1723),
(30499, 346529, 7627, 1725),
(31312, 356663, 7647, 1727),
(32150, 367121, 7666, 1729),
(32767, 378149, 7680, 1730)] = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem finite_weak (n : ℕ) (hn : 2 ≤ n) (hu : n < 32768) :
    (n : ℝ) * (Real.log n + Real.log (Real.log n) - 13 / 10) ≤ OMA.S_oeis_a240568.prime n :=
  cover _ good _ 2 n tested hn hu hn

end SSR12FiniteWeak


namespace OMA.SSR12Direct
open OMA.S_oeis_a240568
/-- `main_of_pi_upper_four` with the finite weak-`H2` hypothesis discharged by
the kernel-checked certificate in `proofs/oeis-a240568.ssr12.finite_weak.lean`.
The two analytic hypotheses remain explicit. -/
private theorem main_of_pi_upper_four_finite
    (h1 : OMA.R_oeis_a240568_R3.H1)
    (hpi : ∀ x : ℝ, 10000 ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      x / (Real.log x - 1 - (4 : ℝ) / Real.log x))
    (h3 : OMA.R_oeis_a240568_R3.H3) :
    ∀ n : ℕ, 8 < n → 0 < a n :=
  main_of_pi_upper_four h1 hpi SSR12FiniteWeak.finite_weak h3
end OMA.SSR12Direct

namespace OMA.R_oeis_a240568_R3

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240568.main := by
  intro h1 h2 h3
  exact OMA.SSR12Direct.main_of_pi_upper_four_finite h1 h2 h3

end OMA.R_oeis_a240568_R3
