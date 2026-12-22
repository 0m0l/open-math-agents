import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Pampasgras

/-!
# Proof of oeis-a246133.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1

Proves the Granville-Jacobsthal base-`p` digit supercongruence modulo `p ^ 3` for every prime
`p >= 5` and every `m : ℕ` whose base-`p` digits all satisfy `2 * d < p`:
  `(centralBinom m : ZMod (p ^ 3)) = ∏ i ∈ range (digits p m).length, ...`
by proving the 2nd-order product expansion in rings with `ε ^ 3 = 0`, establishing the exact
one-step congruence for `centralBinom (p * q + r)` modulo `p ^ 3` (using Jacobsthal's
`cb_pow_modEq_p3`), and inducting on `m`.
-/

open Nat Finset

private lemma prod_one_add_of_cube_zero {R ι : Type*} [CommRing R] (ε : R) (hε : ε ^ 3 = 0)
    (s : Finset ι) (b : ι → R) :
    2 * ∏ k ∈ s, (1 + ε * b k) =
      2 * (1 + ε * ∑ k ∈ s, b k) + ε ^ 2 * ((∑ k ∈ s, b k) ^ 2 - ∑ k ∈ s, b k ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hmul : 2 * ((1 + ε * b a) * ∏ k ∈ s, (1 + ε * b k)) =
        (2 * ∏ k ∈ s, (1 + ε * b k)) * (1 + ε * b a) := by ring
    rw [hmul, ih]
    linear_combination (b a * ((∑ k ∈ s, b k) ^ 2 - ∑ k ∈ s, b k ^ 2)) * hε

private lemma factorial_add_eq_Ico (a k : ℕ) :
    (a + k).factorial = a.factorial * ∏ j ∈ Ico 1 (k + 1), (a + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
    ring

private lemma factorial_eq_prod_Ico (k : ℕ) :
    k.factorial = ∏ j ∈ Ico 1 (k + 1), j := by
  simp

private lemma centralBinom_add_ident (a r : ℕ) :
    centralBinom (a + r) * (∏ j ∈ Ico 1 (r + 1), (a + j)) ^ 2 * (2 * r).factorial =
      centralBinom a * centralBinom r * (∏ j ∈ Ico 1 (2 * r + 1), (2 * a + j)) * r.factorial ^ 2 := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < a.factorial ^ 2 by positivity)
  have h1 := OMA.R_oeis_a246133_R1_H2_R1.centralBinom_mul_factorial_sq (a + r)
  have h2 := OMA.R_oeis_a246133_R1_H2_R1.centralBinom_mul_factorial_sq a
  have h3 := OMA.R_oeis_a246133_R1_H2_R1.centralBinom_mul_factorial_sq r
  have hf1 := factorial_add_eq_Ico a r
  have hf2 := factorial_add_eq_Ico (2 * a) (2 * r)
  calc
    centralBinom (a + r) * (∏ j ∈ Ico 1 (r + 1), (a + j)) ^ 2 * (2 * r).factorial * a.factorial ^ 2
      = centralBinom (a + r) * (a.factorial * ∏ j ∈ Ico 1 (r + 1), (a + j)) *
          (a.factorial * ∏ j ∈ Ico 1 (r + 1), (a + j)) * (2 * r).factorial := by ring
    _ = centralBinom (a + r) * (a + r).factorial * (a + r).factorial * (2 * r).factorial := by rw [← hf1]
    _ = (2 * (a + r)).factorial * (2 * r).factorial := by rw [h1]
    _ = (2 * a + 2 * r).factorial * (2 * r).factorial := by rw [mul_add]
    _ = ((2 * a).factorial * ∏ j ∈ Ico 1 (2 * r + 1), (2 * a + j)) * (2 * r).factorial := by rw [hf2]
    _ = ((centralBinom a * a.factorial * a.factorial) * ∏ j ∈ Ico 1 (2 * r + 1), (2 * a + j)) *
          (centralBinom r * r.factorial * r.factorial) := by rw [← h2, ← h3]
    _ = centralBinom a * centralBinom r * (∏ j ∈ Ico 1 (2 * r + 1), (2 * a + j)) *
          r.factorial ^ 2 * a.factorial ^ 2 := by ring

private lemma zmod_nat_mul_inv {p j : ℕ} (hp : p.Prime) (hj0 : 0 < j) (hjp : j < p) :
    (j : ZMod (p ^ 3)) * (j : ZMod (p ^ 3))⁻¹ = 1 := by
  have hcop : Nat.Coprime j (p ^ 3) := ((Nat.coprime_of_lt_prime hj0.ne' hjp hp).symm).pow_right 3
  have hp3 : p ≤ p ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) p
  rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast_of_lt (lt_of_lt_of_le hjp hp3),
    hcop.gcd_eq_one, Nat.cast_one]

private lemma zmod_factorial_cancel {p k : ℕ} (hp : p.Prime) (hk : k < p)
    {x y : ZMod (p ^ 3)} (h : x * (k.factorial : ZMod (p ^ 3)) = y * (k.factorial : ZMod (p ^ 3))) :
    x = y := by
  have hcop : Nat.Coprime k.factorial (p ^ 3) :=
    ((hp.coprime_iff_not_dvd.mpr (by
      intro hd
      have := hp.dvd_factorial.mp hd
      omega)).symm).pow_right 3
  have hu : (k.factorial : ZMod (p ^ 3)) * (k.factorial : ZMod (p ^ 3))⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, ZMod.val_natCast, ← Nat.gcd_rec, hcop.symm.gcd_eq_one, Nat.cast_one]
  calc
    x = x * ((k.factorial : ZMod (p ^ 3)) * (k.factorial : ZMod (p ^ 3))⁻¹) := by rw [hu, mul_one]
    _ = (x * (k.factorial : ZMod (p ^ 3))) * (k.factorial : ZMod (p ^ 3))⁻¹ := by ring
    _ = (y * (k.factorial : ZMod (p ^ 3))) * (k.factorial : ZMod (p ^ 3))⁻¹ := by rw [h]
    _ = y * ((k.factorial : ZMod (p ^ 3)) * (k.factorial : ZMod (p ^ 3))⁻¹) := by ring
    _ = y := by rw [hu, mul_one]

private lemma granville_step {p q r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 2 * r < p) :
    let Z := ZMod (p ^ 3)
    let A : Z := ∑ j ∈ Ico (r + 1) (2 * r + 1), (j : Z)⁻¹
    let B : Z :=
      2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * r + 1), (j : Z)⁻¹ ^ 2 +
        ∑ j ∈ Ico 1 (r + 1), (j : Z)⁻¹ ^ 2
    (centralBinom (p * q + r) : Z) =
      (centralBinom q : Z) * (centralBinom r : Z) *
        (1 + 2 * (p : Z) * (q : Z) * A + (p : Z) ^ 2 * (q : Z) ^ 2 * B) := by
  dsimp only
  set Z := ZMod (p ^ 3)
  set A : Z := ∑ j ∈ Ico (r + 1) (2 * r + 1), (j : Z)⁻¹
  set H1 : Z := ∑ j ∈ Ico 1 (r + 1), (j : Z)⁻¹
  set H2 : Z := ∑ j ∈ Ico 1 (2 * r + 1), (j : Z)⁻¹
  set Q1 : Z := ∑ j ∈ Ico 1 (r + 1), (j : Z)⁻¹ ^ 2
  set Q2 : Z := ∑ j ∈ Ico 1 (2 * r + 1), (j : Z)⁻¹ ^ 2
  set B : Z := 2 * A ^ 2 - 2 * Q2 + Q1
  have hH2 : H2 = H1 + A := (Finset.sum_Ico_consecutive (f := fun j => (j : Z)⁻¹) (by omega) (by omega)).symm
  have hp3_zero : (p : Z) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hJac : (centralBinom (p * q) : Z) = (centralBinom q : Z) := by
    have := OMA.R_oeis_a246133_R1_H2_R1_H2_R1.cb_pow_modEq_p3 p hp hp5 1 q
    rw [pow_one] at this
    exact (ZMod.natCast_eq_natCast_iff _ _ (p ^ 3)).mpr this
  have hprod_factor : ∀ (a k : ℕ), k < p →
      ((∏ j ∈ Ico 1 (k + 1), (a + j) : ℕ) : Z) =
        (k.factorial : Z) * ∏ j ∈ Ico 1 (k + 1), (1 + (a : Z) * (j : Z)⁻¹) := by
    intro a k hk
    rw [factorial_eq_prod_Ico k, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Ico.mp hj
    have hinv := zmod_nat_mul_inv hp (by omega) (by omega : j < p)
    push_cast
    linear_combination (a : Z) * hinv.symm
  have hident :
      (centralBinom (p * q + r) : Z) *
          (((∏ j ∈ Ico 1 (r + 1), (p * q + j) : ℕ) : Z)) ^ 2 * ((2 * r).factorial : Z) =
        (centralBinom (p * q) : Z) * (centralBinom r : Z) *
          ((∏ j ∈ Ico 1 (2 * r + 1), (2 * (p * q) + j) : ℕ) : Z) * (r.factorial : Z) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) (centralBinom_add_ident (p * q) r)
    simp only [Nat.cast_mul, Nat.cast_pow] at this
    exact this
  rw [hprod_factor (p * q) r (by omega), hprod_factor (2 * (p * q)) (2 * r) hr, hJac] at hident
  set P1 : Z := ∏ j ∈ Ico 1 (r + 1), (1 + (p : Z) * (q : Z) * (j : Z)⁻¹)
  set P2 : Z := ∏ j ∈ Ico 1 (2 * r + 1), (1 + (2 * (p : Z) * (q : Z)) * (j : Z)⁻¹)
  have hident2 :
      ((centralBinom (p * q + r) : Z) * P1 ^ 2) * (((2 * r).factorial : Z) * (r.factorial : Z) ^ 2) =
        ((centralBinom q : Z) * (centralBinom r : Z) * P2) * (((2 * r).factorial : Z) * (r.factorial : Z) ^ 2) := by
    have hP1 : (∏ j ∈ Ico 1 (r + 1), (1 + ((p * q : ℕ) : Z) * (j : Z)⁻¹)) = P1 :=
      Finset.prod_congr rfl fun j _ => by dsimp only [Z]; push_cast; ring
    have hP2 : (∏ j ∈ Ico 1 (2 * r + 1), (1 + ((2 * (p * q) : ℕ) : Z) * (j : Z)⁻¹)) = P2 :=
      Finset.prod_congr rfl fun j _ => by dsimp only [Z]; push_cast; ring
    rw [hP1, hP2] at hident
    linear_combination hident
  have hrel : (centralBinom (p * q + r) : Z) * P1 ^ 2 = (centralBinom q : Z) * (centralBinom r : Z) * P2 := by
    have h1 : ((centralBinom (p * q + r) : Z) * P1 ^ 2 * ((2 * r).factorial : Z) * (r.factorial : Z)) *
        (r.factorial : Z) =
        ((centralBinom q : Z) * (centralBinom r : Z) * P2 * ((2 * r).factorial : Z) * (r.factorial : Z)) *
        (r.factorial : Z) := by linear_combination hident2
    have h2 := zmod_factorial_cancel hp (by omega : r < p) h1
    have h3 := zmod_factorial_cancel hp (by omega : r < p) h2
    exact zmod_factorial_cancel hp hr h3
  have h2unit : (2 : Z) * (2 : Z)⁻¹ = 1 :=
    zmod_nat_mul_inv (j := 2) hp (by decide) (by omega)
  have heps1 : ((p : Z) * (q : Z)) ^ 3 = 0 := by rw [mul_pow, hp3_zero, zero_mul]
  have heps2 : (2 * (p : Z) * (q : Z)) ^ 3 = 0 := by
    calc
      (2 * (p : Z) * (q : Z)) ^ 3 = 8 * (p : Z) ^ 3 * (q : Z) ^ 3 := by ring
      _ = 0 := by rw [hp3_zero, mul_zero, zero_mul]
  have hP1_exp := prod_one_add_of_cube_zero ((p : Z) * (q : Z)) heps1 (Ico 1 (r + 1)) (fun j => (j : Z)⁻¹)
  have hP2_exp := prod_one_add_of_cube_zero (2 * (p : Z) * (q : Z)) heps2 (Ico 1 (2 * r + 1)) (fun j => (j : Z)⁻¹)
  change 2 * P1 = 2 * (1 + (p : Z) * (q : Z) * H1) + ((p : Z) * (q : Z)) ^ 2 * (H1 ^ 2 - Q1) at hP1_exp
  change 2 * P2 = 2 * (1 + (2 * (p : Z) * (q : Z)) * H2) + (2 * (p : Z) * (q : Z)) ^ 2 * (H2 ^ 2 - Q2) at hP2_exp
  have hP1_sq : P1 ^ 2 = 1 + 2 * (p : Z) * (q : Z) * H1 + (p : Z) ^ 2 * (q : Z) ^ 2 * (2 * H1 ^ 2 - Q1) := by
    have h4 : 4 * P1 ^ 2 = 4 * (1 + 2 * (p : Z) * (q : Z) * H1 + (p : Z) ^ 2 * (q : Z) ^ 2 * (2 * H1 ^ 2 - Q1)) := by
      have hsq : (2 * P1) ^ 2 =
          (2 * (1 + (p : Z) * (q : Z) * H1) + ((p : Z) * (q : Z)) ^ 2 * (H1 ^ 2 - Q1)) ^ 2 := by
        rw [hP1_exp]
      linear_combination hsq +
        (4 * (q : Z) ^ 3 * H1 * (H1 ^ 2 - Q1) + (p : Z) * (q : Z) ^ 4 * (H1 ^ 2 - Q1) ^ 2) * hp3_zero
    have h4inv : (4 : Z) * ((2 : Z)⁻¹ * (2 : Z)⁻¹) = 1 := by
      calc
        (4 : Z) * ((2 : Z)⁻¹ * (2 : Z)⁻¹) = (2 * (2 : Z)⁻¹) * (2 * (2 : Z)⁻¹) := by ring
        _ = 1 := by rw [h2unit, mul_one]
    calc
      P1 ^ 2 = (4 * P1 ^ 2) * ((2 : Z)⁻¹ * (2 : Z)⁻¹) := by
        linear_combination -P1 ^ 2 * h4inv
      _ = (4 * (1 + 2 * (p : Z) * (q : Z) * H1 + (p : Z) ^ 2 * (q : Z) ^ 2 * (2 * H1 ^ 2 - Q1))) *
            ((2 : Z)⁻¹ * (2 : Z)⁻¹) := by rw [h4]
      _ = 1 + 2 * (p : Z) * (q : Z) * H1 + (p : Z) ^ 2 * (q : Z) ^ 2 * (2 * H1 ^ 2 - Q1) := by
        linear_combination (1 + 2 * (p : Z) * (q : Z) * H1 + (p : Z) ^ 2 * (q : Z) ^ 2 * (2 * H1 ^ 2 - Q1)) * h4inv
  have hP2_eq : P2 = 1 + 2 * (p : Z) * (q : Z) * H2 + 2 * (p : Z) ^ 2 * (q : Z) ^ 2 * (H2 ^ 2 - Q2) := by
    have h2' : 2 * P2 = 2 * (1 + 2 * (p : Z) * (q : Z) * H2 + 2 * (p : Z) ^ 2 * (q : Z) ^ 2 * (H2 ^ 2 - Q2)) := by
      linear_combination hP2_exp
    calc
      P2 = (2 * P2) * (2 : Z)⁻¹ := by linear_combination -P2 * h2unit
      _ = (2 * (1 + 2 * (p : Z) * (q : Z) * H2 + 2 * (p : Z) ^ 2 * (q : Z) ^ 2 * (H2 ^ 2 - Q2))) * (2 : Z)⁻¹ := by
        rw [h2']
      _ = 1 + 2 * (p : Z) * (q : Z) * H2 + 2 * (p : Z) ^ 2 * (q : Z) ^ 2 * (H2 ^ 2 - Q2) := by
        linear_combination (1 + 2 * (p : Z) * (q : Z) * H2 + 2 * (p : Z) ^ 2 * (q : Z) ^ 2 * (H2 ^ 2 - Q2)) * h2unit
  have hP1_inv : P1 ^ 2 * (1 - 2 * (p : Z) * (q : Z) * H1 + (p : Z) ^ 2 * (q : Z) ^ 2 * (2 * H1 ^ 2 + Q1)) = 1 := by
    rw [hP1_sq]
    linear_combination (4 * (q : Z) ^ 3 * H1 * Q1 +
      (p : Z) * (q : Z) ^ 4 * (2 * H1 ^ 2 - Q1) * (2 * H1 ^ 2 + Q1)) * hp3_zero
  have hP2_mul : P1 ^ 2 * (1 + 2 * (p : Z) * (q : Z) * A + (p : Z) ^ 2 * (q : Z) ^ 2 * B) = P2 := by
    rw [hP1_sq, hP2_eq, hH2]
    dsimp only [B]
    linear_combination (2 * (q : Z) ^ 3 * (H1 * (2 * A ^ 2 - 2 * Q2 + Q1) + A * (2 * H1 ^ 2 - Q1)) +
      (p : Z) * (q : Z) ^ 4 * (2 * H1 ^ 2 - Q1) * (2 * A ^ 2 - 2 * Q2 + Q1)) * hp3_zero
  set invP1 : Z := 1 - 2 * (p : Z) * (q : Z) * H1 + (p : Z) ^ 2 * (q : Z) ^ 2 * (2 * H1 ^ 2 + Q1)
  calc
    (centralBinom (p * q + r) : Z)
      = ((centralBinom (p * q + r) : Z) * P1 ^ 2) * invP1 := by
        rw [mul_assoc, hP1_inv, mul_one]
    _ = ((centralBinom q : Z) * (centralBinom r : Z) * P2) * invP1 := by rw [hrel]
    _ = (centralBinom q : Z) * (centralBinom r : Z) *
          (1 + 2 * (p : Z) * (q : Z) * A + (p : Z) ^ 2 * (q : Z) ^ 2 * B) * (P1 ^ 2 * invP1) := by
        rw [← hP2_mul]; ring
    _ = (centralBinom q : Z) * (centralBinom r : Z) *
          (1 + 2 * (p : Z) * (q : Z) * A + (p : Z) ^ 2 * (q : Z) ^ 2 * B) := by
        rw [hP1_inv, mul_one]

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro p m hp hp5 hdm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · set q := m / p
      set r := m % p
      have hdig : digits p m = r :: digits p q := Nat.digits_def' hp.one_lt hm
      have hr : 2 * r < p := hdm r (by rw [hdig]; exact List.mem_cons_self)
      have hdm_q : ∀ d ∈ digits p q, 2 * d < p := fun d hd =>
        hdm d (by rw [hdig]; exact List.mem_cons_of_mem _ hd)
      have hih := ih q (Nat.div_lt_self hm hp.one_lt) hdm_q
      have hL : (digits p m).length = (digits p q).length + 1 := by simp [hdig]
      have hm_eq : m = p * q + r := (Nat.div_add_mod m p).symm
      have hstep := granville_step (q := q) hp hp5 hr
      dsimp only at hstep
      rw [← hm_eq] at hstep
      rw [hstep, hih, hL, Finset.prod_range_succ']
      have hdiv_shift : ∀ i : ℕ, m / p ^ (i + 1) = q / p ^ i := fun i => by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have h0 :
          (let d := m / p ^ 0 % p
           let q0 : ZMod (p ^ 3) := (m / p ^ (0 + 1) : ℕ)
           let A : ZMod (p ^ 3) := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : ZMod (p ^ 3))⁻¹
           let B : ZMod (p ^ 3) :=
             2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
               ∑ j ∈ Ico 1 (d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2
           (centralBinom d : ZMod (p ^ 3)) *
             (1 + 2 * p * q0 * A + (p : ZMod (p ^ 3)) ^ 2 * q0 ^ 2 * B)) =
          (centralBinom r : ZMod (p ^ 3)) *
            (1 + 2 * (p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3)) *
                (∑ j ∈ Ico (r + 1) (2 * r + 1), (j : ZMod (p ^ 3))⁻¹) +
              (p : ZMod (p ^ 3)) ^ 2 * (q : ZMod (p ^ 3)) ^ 2 *
                (2 * (∑ j ∈ Ico (r + 1) (2 * r + 1), (j : ZMod (p ^ 3))⁻¹) ^ 2 -
                  2 * ∑ j ∈ Ico 1 (2 * r + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
                  ∑ j ∈ Ico 1 (r + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2)) := by
        simp [r, q]
      have hrest :
          (∏ i ∈ range (digits p q).length,
            let d := m / p ^ (i + 1) % p
            let qi : ZMod (p ^ 3) := (m / p ^ (i + 1 + 1) : ℕ)
            let A : ZMod (p ^ 3) := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : ZMod (p ^ 3))⁻¹
            let B : ZMod (p ^ 3) :=
              2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
                ∑ j ∈ Ico 1 (d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2
            (centralBinom d : ZMod (p ^ 3)) *
              (1 + 2 * p * qi * A + (p : ZMod (p ^ 3)) ^ 2 * qi ^ 2 * B)) =
          ∏ i ∈ range (digits p q).length,
            let d := q / p ^ i % p
            let qi : ZMod (p ^ 3) := (q / p ^ (i + 1) : ℕ)
            let A : ZMod (p ^ 3) := ∑ j ∈ Ico (d + 1) (2 * d + 1), (j : ZMod (p ^ 3))⁻¹
            let B : ZMod (p ^ 3) :=
              2 * A ^ 2 - 2 * ∑ j ∈ Ico 1 (2 * d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2 +
                ∑ j ∈ Ico 1 (d + 1), (j : ZMod (p ^ 3))⁻¹ ^ 2
            (centralBinom d : ZMod (p ^ 3)) *
              (1 + 2 * p * qi * A + (p : ZMod (p ^ 3)) ^ 2 * qi ^ 2 * B) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [hdiv_shift]
      rw [h0, hrest]
      ring
