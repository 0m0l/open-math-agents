import OMAReductions.R_oeis_a008848_R1_H2_R1

/-!
# Proof of `oeis-a008848.R1.H2.R1.H3`

Ljunggren's square repunit theorem restricted to prime bases and odd lengths:
if `p` and `q` are primes, `e ≥ 1`, `b ≥ 1`, and `sigma 1 (p ^ (2 * e)) = q ^ (2 * b)`,
then `p = 3` and `e = 2`.

Uses the generalized Pell descent for `p * X ^ 2 = (p - 1) * Y ^ 2 + 1` (adapted from
`A208242/H4SquareSubmission.lean`) together with direct odd-power factorization
`XB p j = A * Q` for `2 * j + 1 = p * (2 * j' + 1)` and a mod-`p ^ 2` valuation contradiction.
-/

namespace OMA.H3SquareProof

open Finset

private def pellB (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | j + 1 => ((2 * b - 1) * (pellB b j).1 + 2 * (b - 1) * (pellB b j).2,
              2 * b * (pellB b j).1 + (2 * b - 1) * (pellB b j).2)

private abbrev XB (b j : ℕ) : ℕ := (pellB b j).1
private abbrev YB (b j : ℕ) : ℕ := (pellB b j).2

private lemma pellB_inv {b : ℕ} (hb : 1 < b) (j : ℕ) :
    b * (XB b j) ^ 2 = (b - 1) * (YB b j) ^ 2 + 1 := by
  induction j with
  | zero =>
    change b * 1 ^ 2 = (b - 1) * 1 ^ 2 + 1
    omega
  | succ j ih =>
    change b * ((2 * b - 1) * XB b j + 2 * (b - 1) * YB b j) ^ 2 =
      (b - 1) * (2 * b * XB b j + (2 * b - 1) * YB b j) ^ 2 + 1
    zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at ih ⊢
    linear_combination ih

private lemma pellB_classified {b : ℕ} (hb : 1 < b) :
    ∀ X Y : ℕ, b * X ^ 2 = (b - 1) * Y ^ 2 + 1 → ∃ j : ℕ, X = XB b j ∧ Y = YB b j := by
  intro X
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    intro Y heq
    have hXpos : 0 < X := by
      by_contra! h0
      have hX0 : X = 0 := by omega
      rw [hX0] at heq
      omega
    by_cases hX1 : X = 1
    · subst hX1
      have hY1 : Y = 1 := by
        have hY2 : Y ^ 2 = 1 := Nat.eq_of_mul_eq_mul_left (by omega) (show (b - 1) * Y ^ 2 = (b - 1) * 1 by omega)
        nlinarith
      exact ⟨0, rfl, hY1⟩
    · have hXgt : 1 < X := by omega
      have hXY : X < Y := by
        by_contra! hle
        have hmul : (b - 1) * Y ^ 2 ≤ (b - 1) * X ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2)
        zify [show 1 ≤ b by omega] at heq hmul hXgt ⊢
        nlinarith
      have hX'pos : 2 * (b - 1) * Y < (2 * b - 1) * X := by
        have hsq : (2 * (b - 1) * Y) ^ 2 < ((2 * b - 1) * X) ^ 2 := by
          zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
          nlinarith
        exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
      have hY'pos : 2 * b * X < (2 * b - 1) * Y := by
        by_contra! hle
        have h1 : ((2 * b - 1) * Y) ^ 2 ≤ (2 * b * X) ^ 2 := Nat.pow_le_pow_left hle 2
        have hY2 : Y ^ 2 ≤ 4 * b := by
          zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq h1 ⊢
          have h4b : (4 * (b : ℤ)) * ((b : ℤ) * (X : ℤ) ^ 2) =
              (4 * (b : ℤ)) * (((b : ℤ) - 1) * (Y : ℤ) ^ 2 + 1) := congrArg _ heq
          linarith
        have hYX2 : X ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hXY.le 2
        have hdiff : Y ^ 2 - 1 = b * (Y ^ 2 - X ^ 2) := by
          have hY1 : 1 ≤ Y ^ 2 := by nlinarith
          zify [hYX2, hY1, show 1 ≤ b by omega] at heq ⊢
          linarith
        let k := Y ^ 2 - X ^ 2
        have hkpos : 0 < k := by dsimp [k]; nlinarith
        have hklt : k < 4 := by
          by_contra! hk4
          have h4b : 4 * b ≤ b * k := by nlinarith
          dsimp only [k] at h4b
          omega
        rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with hk | hk | hk
        · have : (Y - X) * (Y + X) = 1 := by
            dsimp [k] at hk; zify [hXY.le, hYX2] at hk ⊢; linear_combination hk
          nlinarith
        · have hmod4 : ∀ n : ℕ, n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := fun n => by
            rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;>
              simp [sq, Nat.mul_mod, h]
          have := hmod4 X; have := hmod4 Y; dsimp [k] at hk; omega
        · have : (Y - X) * (Y + X) = 3 := by
            dsimp [k] at hk; zify [hXY.le, hYX2] at hk ⊢; linear_combination hk
          have : Y + X ≤ 3 := by nlinarith
          omega
      let X' := (2 * b - 1) * X - 2 * (b - 1) * Y
      let Y' := (2 * b - 1) * Y - 2 * b * X
      have hX'lt : X' < X := by
        dsimp [X']; zify [hX'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]; nlinarith
      have heq' : b * X' ^ 2 = (b - 1) * Y' ^ 2 + 1 := by
        dsimp [X', Y']
        zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega] at heq ⊢
        linear_combination heq
      obtain ⟨j, hXj, hYj⟩ := ih X' hX'lt Y' heq'
      refine ⟨j + 1, ?_, ?_⟩
      · change X = (2 * b - 1) * XB b j + 2 * (b - 1) * YB b j
        rw [← hXj, ← hYj]; dsimp [X', Y']
        zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]; ring
      · change Y = 2 * b * XB b j + (2 * b - 1) * YB b j
        rw [← hXj, ← hYj]; dsimp [X', Y']
        zify [hX'pos.le, hY'pos.le, show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]; ring

private lemma pellB_mod_base {b : ℕ} (hb : 1 < b) (j : ℕ) :
    (b : ℤ) ∣ (XB b j : ℤ) - (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ∧
    (b : ℤ) ∣ (YB b j : ℤ) - (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [XB, YB, pellB]
  | succ j ih =>
    obtain ⟨⟨qx, hqx⟩, ⟨qy, hqy⟩⟩ := ih
    constructor
    · refine ⟨2 * (XB b j : ℤ) + 2 * (YB b j : ℤ) - qx - 2 * qy, ?_⟩
      change (((2 * b - 1) * XB b j + 2 * (b - 1) * YB b j : ℕ) : ℤ) - _ = _
      zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
      rw [pow_succ]; linear_combination -hqx - 2 * hqy
    · refine ⟨2 * (XB b j : ℤ) + 2 * (YB b j : ℤ) - qy, ?_⟩
      change ((2 * b * XB b j + (2 * b - 1) * YB b j : ℕ) : ℤ) - _ = _
      zify [show 1 ≤ b by omega, show 1 ≤ 2 * b by omega]
      rw [pow_succ]; linear_combination -hqy

private lemma pellB_real {b : ℕ} (hb : 1 < b) (j : ℕ) :
    (XB b j : ℝ) * Real.sqrt b + (YB b j : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) =
      (Real.sqrt b + Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * j + 1) ∧
    (XB b j : ℝ) * Real.sqrt b - (YB b j : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) =
      (Real.sqrt b - Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * j + 1) := by
  have hsqb : (Real.sqrt b) ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hsqc : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ 2 = ((b - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  induction j with
  | zero => simp [XB, YB, pellB]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
      pow_add _ (2 * j + 1) 2, pow_add _ (2 * j + 1) 2, ← ih.1, ← ih.2]
    change (((2 * b - 1) * XB b j + 2 * (b - 1) * YB b j : ℕ) : ℝ) * Real.sqrt b +
        ((2 * b * XB b j + (2 * b - 1) * YB b j : ℕ) : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) = _ ∧
      (((2 * b - 1) * XB b j + 2 * (b - 1) * YB b j : ℕ) : ℝ) * Real.sqrt b -
        ((2 * b * XB b j + (2 * b - 1) * YB b j : ℕ) : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ) = _
    have h2b : ((2 * b - 1 : ℕ) : ℝ) = (b : ℝ) + ((b - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * b - 1 = b + (b - 1) by omega)
    push_cast
    rw [h2b]
    constructor
    · linear_combination -((XB b j : ℝ) * Real.sqrt b +
          (2 * (XB b j : ℝ) + (YB b j : ℝ)) * Real.sqrt ((b - 1 : ℕ) : ℝ)) * hsqb -
        (((XB b j : ℝ) + 2 * (YB b j : ℝ)) * Real.sqrt b +
          (YB b j : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ)) * hsqc
    · linear_combination -((XB b j : ℝ) * Real.sqrt b -
          (2 * (XB b j : ℝ) + (YB b j : ℝ)) * Real.sqrt ((b - 1 : ℕ) : ℝ)) * hsqb -
        (((XB b j : ℝ) + 2 * (YB b j : ℝ)) * Real.sqrt b -
          (YB b j : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ)) * hsqc

private lemma real_binom_odd_part (m : ℕ) (u v : ℝ) :
    (∑ s ∈ range (m + 1), ((2 * m + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * m - 2 * s)) =
      ((u + v) ^ (2 * m + 1) + (u - v) ^ (2 * m + 1)) / 2 := by
  have hsplit : ∀ k (f : ℕ → ℝ), ∑ i ∈ range (2 * k + 2), f i =
      (∑ s ∈ range (k + 1), f (2 * s)) + ∑ s ∈ range (k + 1), f (2 * s + 1) := by
    intro k f
    induction k with
    | zero => simp [sum_range_succ]
    | succ k ih =>
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, ih,
        sum_range_succ (f := fun s => f (2 * s)) (k + 1),
        sum_range_succ (f := fun s => f (2 * s + 1)) (k + 1),
        show 2 * (k + 1) = 2 * k + 2 by omega,
        show 2 * k + 2 + 1 = 2 * k + 3 by omega]
      ring
  have hadd := add_pow u v (2 * m + 1)
  have hsub : (u - v) ^ (2 * m + 1) =
      ∑ i ∈ range (2 * m + 2), u ^ i * (-v) ^ (2 * m + 1 - i) * ((2 * m + 1).choose i : ℝ) := by
    simpa [sub_eq_add_neg] using add_pow u (-v) (2 * m + 1)
  have h1 := hsplit m (fun i => u ^ i * v ^ (2 * m + 1 - i) * ((2 * m + 1).choose i : ℝ))
  have h2 := hsplit m (fun i => u ^ i * (-v) ^ (2 * m + 1 - i) * ((2 * m + 1).choose i : ℝ))
  have hev : ∀ s ∈ range (m + 1),
      u ^ (2 * s) * (-v) ^ (2 * m + 1 - 2 * s) * ((2 * m + 1).choose (2 * s) : ℝ) =
      -(u ^ (2 * s) * v ^ (2 * m + 1 - 2 * s) * ((2 * m + 1).choose (2 * s) : ℝ)) := by
    intro s hs
    have hsle : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [neg_pow, show 2 * m + 1 - 2 * s = 2 * (m - s) + 1 by omega, Odd.neg_one_pow ⟨m - s, rfl⟩]
    ring
  have hodd : ∀ s ∈ range (m + 1),
      u ^ (2 * s + 1) * (-v) ^ (2 * m + 1 - (2 * s + 1)) * ((2 * m + 1).choose (2 * s + 1) : ℝ) =
      u ^ (2 * s + 1) * v ^ (2 * m + 1 - (2 * s + 1)) * ((2 * m + 1).choose (2 * s + 1) : ℝ) := by
    intro s hs
    have hsle : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [neg_pow, show 2 * m + 1 - (2 * s + 1) = 2 * (m - s) by omega, Even.neg_one_pow ⟨m - s, by ring⟩]
    ring
  rw [sum_congr rfl hev, sum_neg_distrib, sum_congr rfl hodd] at h2
  have heq : ∑ s ∈ range (m + 1), ((2 * m + 1).choose (2 * s + 1) : ℝ) * u ^ (2 * s + 1) * v ^ (2 * m - 2 * s) =
      ∑ s ∈ range (m + 1), u ^ (2 * s + 1) * v ^ (2 * m + 1 - (2 * s + 1)) * ((2 * m + 1).choose (2 * s + 1) : ℝ) := by
    apply sum_congr rfl; intro s _; rw [show 2 * m + 1 - (2 * s + 1) = 2 * m - 2 * s by omega]; ring
  linarith [hadd, hsub, h1, h2, heq]

private lemma XB_mul_odd {b m j j' : ℕ} (hb : 1 < b) (hj : 2 * j + 1 = (2 * m + 1) * (2 * j' + 1)) :
    XB b j = XB b j' * ∑ s ∈ range (m + 1), (2 * m + 1).choose (2 * s + 1) *
      (XB b j') ^ (2 * s) * b ^ s * (YB b j') ^ (2 * m - 2 * s) * (b - 1) ^ (m - s) := by
  let A := XB b j'
  let B := YB b j'
  let u : ℝ := (A : ℝ) * Real.sqrt b
  let v : ℝ := (B : ℝ) * Real.sqrt ((b - 1 : ℕ) : ℝ)
  have hsqb : (Real.sqrt b) ^ 2 = (b : ℝ) := Real.sq_sqrt (by positivity)
  have hsqc : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ 2 = ((b - 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hsb_pos : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  have hr := pellB_real hb j
  have hr' := pellB_real hb j'
  have hpow1 : (u + v) ^ (2 * m + 1) = (Real.sqrt b + Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * j + 1) := by
    rw [show u + v = (Real.sqrt b + Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * j' + 1) from hr'.1,
      ← pow_mul, mul_comm, ← hj]
  have hpow2 : (u - v) ^ (2 * m + 1) = (Real.sqrt b - Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * j + 1) := by
    rw [show u - v = (Real.sqrt b - Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * j' + 1) from hr'.2,
      ← pow_mul, mul_comm, ← hj]
  have hlhs : (XB b j : ℝ) * Real.sqrt b = ((u + v) ^ (2 * m + 1) + (u - v) ^ (2 * m + 1)) / 2 := by
    rw [hpow1, hpow2]; linarith [hr.1, hr.2]
  have hreal : (XB b j : ℝ) * Real.sqrt b =
      ((A * ∑ s ∈ range (m + 1), (2 * m + 1).choose (2 * s + 1) *
        A ^ (2 * s) * b ^ s * B ^ (2 * m - 2 * s) * (b - 1) ^ (m - s) : ℕ) : ℝ) * Real.sqrt b := by
    rw [hlhs, ← real_binom_odd_part m u v]
    push_cast
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro s hs
    have hsle : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
    dsimp only [u, v]
    have hbpow : (Real.sqrt b) ^ (2 * s + 1) = (b : ℝ) ^ s * Real.sqrt b := by
      rw [pow_succ, pow_mul, hsqb]
    have hcpow : (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ (2 * m - 2 * s) = ((b - 1 : ℕ) : ℝ) ^ (m - s) := by
      rw [show 2 * m - 2 * s = 2 * (m - s) by omega, pow_mul, hsqc]
    rw [mul_pow, mul_pow, hbpow, hcpow, pow_succ]
    ring
  exact_mod_cast mul_right_cancel₀ hsb_pos.ne' hreal

end OMA.H3SquareProof

theorem OMA.solution : OMA.R_oeis_a008848_R1_H2_R1.H3 := by
  open OMA.H3SquareProof Finset in
  intro p q e b hp _ he _ hsig
  have hp1 : 1 < p := hp.one_lt
  have hrep : (∑ i ∈ range (2 * e + 1), p ^ i) = (q ^ b) ^ 2 := by
    have h1 := (ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 2 * e)).symm.trans hsig
    rw [mul_comm 2 b, pow_mul] at h1
    exact h1
  have hpell : p * (p ^ e) ^ 2 = (p - 1) * (q ^ b) ^ 2 + 1 := by
    have hid := geom_sum_mul_add (p - 1) (2 * e + 1)
    rw [show p - 1 + 1 = p by omega, hrep] at hid
    calc
      p * (p ^ e) ^ 2 = p ^ (2 * e + 1) := by rw [← pow_mul, mul_comm e 2, pow_succ, mul_comm]
      _ = (p - 1) * (q ^ b) ^ 2 + 1 := by linarith
  obtain ⟨j, hXj, _⟩ := pellB_classified hp1 (p ^ e) (q ^ b) hpell
  have hp_dvd_idx : p ∣ 2 * j + 1 := by
    have hmod := (pellB_mod_base hp1 j).1
    have hpX : (p : ℤ) ∣ (XB p j : ℤ) := by
      rw [← hXj]
      exact_mod_cast dvd_pow_self p (by omega : e ≠ 0)
    have hpmul : (p : ℤ) ∣ (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) := by
      have := dvd_sub hpX hmod
      simpa using this
    have hp2j1 : (p : ℤ) ∣ (2 * (j : ℤ) + 1) := by
      have hmul := dvd_mul_of_dvd_right hpmul ((-1 : ℤ) ^ j)
      have hsq : (-1 : ℤ) ^ j * ((-1 : ℤ) ^ j * (2 * (j : ℤ) + 1)) = 2 * (j : ℤ) + 1 := by
        rw [← mul_assoc, ← mul_pow]; simp
      rwa [hsq] at hmul
    exact_mod_cast hp2j1
  have hp2ne : p ≠ 2 := by
    intro h2; subst h2; omega
  have hm_eq : 2 * ((p - 1) / 2) + 1 = p := by
    have : p % 2 ≠ 0 := fun h0 => hp2ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  let m := (p - 1) / 2
  obtain ⟨t, ht⟩ := hp_dvd_idx
  have hp_odd : p % 2 = 1 := by omega
  have htodd : t % 2 = 1 := by
    have : (p * t) % 2 = 1 := by omega
    rw [Nat.mul_mod, hp_odd] at this
    omega
  let j' := t / 2
  have hj_fac : 2 * j + 1 = (2 * m + 1) * (2 * j' + 1) := by
    dsimp [m, j']; rw [hm_eq, ht, show 2 * (t / 2) + 1 = t by omega]
  let A := XB p j'
  let B := YB p j'
  let Q := ∑ s ∈ range (m + 1), (2 * m + 1).choose (2 * s + 1) *
    A ^ (2 * s) * p ^ s * B ^ (2 * m - 2 * s) * (p - 1) ^ (m - s)
  have hfac : p ^ e = A * Q := by
    rw [hXj]
    exact XB_mul_odd hp1 hj_fac
  have hinv := pellB_inv hp1 j'
  have hApos : 1 ≤ A := by
    by_contra! h0
    have hA0 : A = 0 := by omega
    rw [hA0, zero_mul] at hfac
    exact pow_ne_zero e hp.ne_zero hfac
  have hBpos : 1 ≤ B := by
    by_contra! h0
    have hB0 : B = 0 := by omega
    change p * A ^ 2 = (p - 1) * B ^ 2 + 1 at hinv
    rw [hB0] at hinv
    have : p * A ^ 2 = 1 := by omega
    have : p ≤ p * A ^ 2 := Nat.le_mul_of_pos_right p (by nlinarith)
    omega
  by_cases hp3 : p = 3
  · subst hp3
    have hm1 : m = 1 := by decide
    have hQ3 : Q = 3 * (2 * B ^ 2 + A ^ 2) := by
      dsimp [Q]; rw [hm1]
      simp [sum_range_succ, Nat.choose_one_right]
      ring
    have hQdvd : 2 * B ^ 2 + A ^ 2 ∣ 3 ^ e := ⟨3 * A, by rw [hfac, hQ3]; ring⟩
    obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp hQdvd
    have h3Q : 3 ∣ 2 * B ^ 2 + A ^ 2 := by
      rw [hc]
      exact dvd_pow_self 3 (by intro h0; rw [h0, pow_zero] at hc; nlinarith)
    have hA1 : A = 1 := by
      obtain ⟨u, -, hu⟩ := (Nat.dvd_prime_pow hp).mp (⟨Q, hfac⟩ : A ∣ 3 ^ e)
      rcases Nat.eq_zero_or_pos u with rfl | hupos
      · simpa using hu
      · exfalso
        have h3A : 3 ∣ A := hu ▸ dvd_pow_self 3 hupos.ne'
        have hsum : (2 * B ^ 2 + A ^ 2) + 1 = 4 * A ^ 2 := by
          change 3 * A ^ 2 = (3 - 1) * B ^ 2 + 1 at hinv
          omega
        have h3_4A2 : 3 ∣ 4 * A ^ 2 := dvd_mul_of_dvd_right (dvd_pow h3A (by decide)) 4
        have h3_1 : 3 ∣ 1 := (Nat.dvd_add_right h3Q).mp (hsum ▸ h3_4A2)
        omega
    have hB1 : B = 1 := by
      change 3 * A ^ 2 = (3 - 1) * B ^ 2 + 1 at hinv
      rw [hA1] at hinv
      nlinarith
    have h3e9 : 3 ^ e = 3 ^ 2 := by
      rw [hfac, hQ3, hA1, hB1]; decide
    exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 3) h3e9⟩
  · exfalso
    have hp5 : 5 ≤ p := by
      have hp4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
      omega
    have hm2 : 2 ≤ m := by dsimp [m]; omega
    obtain ⟨c, -, hc⟩ := (Nat.dvd_prime_pow hp).mp (⟨A, by rw [mul_comm]; exact hfac⟩ : Q ∣ p ^ e)
    have hQsplit : Q = p * B ^ (2 * m) * (p - 1) ^ m +
        ∑ s ∈ Ico 1 (m + 1), (2 * m + 1).choose (2 * s + 1) *
          A ^ (2 * s) * p ^ s * B ^ (2 * m - 2 * s) * (p - 1) ^ (m - s) := by
      dsimp [Q]
      rw [show range (m + 1) = {0} ∪ Ico 1 (m + 1) by
        ext s; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega]
      rw [sum_union (by
        rw [disjoint_left]; intro s hs1 hs2
        simp only [mem_singleton] at hs1; simp only [mem_Ico] at hs2; omega)]
      simp only [sum_singleton, mul_zero, zero_add, Nat.choose_one_right, pow_zero, mul_one, Nat.sub_zero]
      rw [show 2 * m + 1 = p from hm_eq]
    have htail : p ^ 2 ∣ ∑ s ∈ Ico 1 (m + 1), (2 * m + 1).choose (2 * s + 1) *
        A ^ (2 * s) * p ^ s * B ^ (2 * m - 2 * s) * (p - 1) ^ (m - s) := by
      apply dvd_sum
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      have hsm : s ≤ m := by have := (mem_Ico.mp hs).2; omega
      by_cases hlt : s < m
      · have hch : p ∣ (2 * m + 1).choose (2 * s + 1) := by
          rw [hm_eq]; exact hp.dvd_choose_self (by omega) (by omega)
        have hps : p ∣ p ^ s := dvd_pow_self p (by omega)
        have hp2 : p ^ 2 ∣ (2 * m + 1).choose (2 * s + 1) * A ^ (2 * s) * p ^ s := by
          rw [sq, show (2 * m + 1).choose (2 * s + 1) * A ^ (2 * s) * p ^ s =
            ((2 * m + 1).choose (2 * s + 1) * p ^ s) * A ^ (2 * s) by ring]
          exact dvd_mul_of_dvd_left (mul_dvd_mul hch hps) _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _
      · have hseq : s = m := by omega
        subst hseq
        have hp2 : p ^ 2 ∣ p ^ m := Nat.pow_dvd_pow p hm2
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) _) _
    have hnot_p2 : ¬ p ^ 2 ∣ Q := by
      intro hd
      have hd_head : p ^ 2 ∣ p * (B ^ (2 * m) * (p - 1) ^ m) := by
        have h1 := (Nat.dvd_add_left htail).mp (hQsplit ▸ hd)
        rwa [mul_assoc] at h1
      rw [sq] at hd_head
      have hd_prod : p ∣ B ^ (2 * m) * (p - 1) ^ m := (mul_dvd_mul_iff_left hp.ne_zero).mp hd_head
      rcases hp.dvd_mul.mp hd_prod with hdB | hdP
      · have hpB : p ∣ B := hp.dvd_of_dvd_pow hdB
        have hp1' : p ∣ 1 := by
          change p * A ^ 2 = (p - 1) * B ^ 2 + 1 at hinv
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hpB (by decide)) _)).mp
            (hinv ▸ dvd_mul_right p _)
        exact hp.ne_one (Nat.dvd_one.mp hp1')
      · have hpP : p ∣ p - 1 := hp.dvd_of_dvd_pow hdP
        have hp1' : p ∣ 1 := (Nat.dvd_add_right hpP).mp
          (show p ∣ (p - 1) + 1 by rw [show p - 1 + 1 = p by omega])
        exact hp.ne_one (Nat.dvd_one.mp hp1')
    have hQle : Q ≤ p := by
      have hcle : c ≤ 1 := by
        by_contra hgt
        exact hnot_p2 (hc ▸ Nat.pow_dvd_pow p (by omega))
      rw [hc]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcle with rfl | rfl <;> simp [hp1.le]
    have hQge : p ^ 2 ≤ Q := by
      have hmem : m ∈ range (m + 1) := mem_range.mpr (Nat.lt_succ_self m)
      have hterm := single_le_sum (f := fun s => (2 * m + 1).choose (2 * s + 1) *
        A ^ (2 * s) * p ^ s * B ^ (2 * m - 2 * s) * (p - 1) ^ (m - s)) (fun _ _ => Nat.zero_le _) hmem
      simp only [Nat.choose_self, one_mul, Nat.sub_self, pow_zero, mul_one] at hterm
      have hA1 : 1 ≤ A ^ (2 * m) := Nat.one_le_pow _ _ hApos
      have hp2m : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm2
      calc
        p ^ 2 ≤ p ^ m := hp2m
        _ = 1 * p ^ m := (one_mul _).symm
        _ ≤ A ^ (2 * m) * p ^ m := Nat.mul_le_mul_right _ hA1
        _ ≤ Q := hterm
    have hp2_le_p : p * p ≤ p * 1 := by simpa [sq] using le_trans hQge hQle
    have hp_le_1 : p ≤ 1 := Nat.le_of_mul_le_mul_left hp2_le_p hp.pos
    omega
