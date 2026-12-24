import OMAReductions.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
Proof of `OeisA245211.conjecture.R2.H4.R4.H2.R1.H1.R1.H1.R1.H1`.

For an odd fixed point of the form `n = q^6 * r^(4*k)` with distinct odd primes `q, r`,
`k >= 3` odd, the master fixed-point identity `W q 6 * W r (4*k) = q^6 * r^(4*k) * (28*k + 8)`
implies `r >= 28*k + 1`, `q >= 79`, and `4 * r^(4*k) <= W q 6 < 8 * q^6`, hence
`r^(4*k) < 2 * q^6`. Combined with the exact algebraic identity
`(p - 1)^2 * W p e = p^e * ((e + 1) * (p - 1)^2 + e * (p - 1) - 1) + 1`,
both `k = 3` (where `r != 85` is prime so `r >= 87` and `4 * r^2 < 5 * q`) and
`k >= 5` (where `r^3 < q`) yield a strict upper bound below `28*k + 8`.
-/

namespace OMA.Proof_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1_H1_R1_H1

open OMA.R_OeisA245211_conjecture_R2_H4_R4
open scoped BigOperators

private def W (p e : ℕ) : ℕ := ∑ j ∈ Finset.range (e + 1), p ^ j * (j + 1)

private theorem w_prime_coprime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p.Coprime (W p e) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  unfold W at hd
  rw [Finset.sum_range_succ'] at hd
  simp only [pow_zero, zero_add, mul_one] at hd
  have hs : p ∣ ∑ i ∈ Finset.range e, p ^ (i + 1) * (i + 1 + 1) := by
    apply Finset.dvd_sum
    intro i _
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right hs).mpr hd)

private theorem w_closed_form (p e : ℕ) :
    ((p : ℤ) - 1) ^ 2 * (W p e : ℤ) =
      (p : ℤ) ^ e * (((e : ℤ) + 1) * ((p : ℤ) - 1) ^ 2 + (e : ℤ) * ((p : ℤ) - 1) - 1) + 1 := by
  induction e with
  | zero =>
    simp [W]
  | succ e ih =>
    have hstep : W p (e + 1) = W p e + p ^ (e + 1) * (e + 2) := by
      unfold W
      rw [Finset.sum_range_succ]
    rw [hstep]
    push_cast
    rw [mul_add, ih]
    ring

private theorem w_gt_top_term {p e : ℕ} (he : 1 ≤ e) :
    p ^ e * (e + 1) < W p e := by
  unfold W
  rw [Finset.sum_range_succ]
  have hpos : 0 < ∑ j ∈ Finset.range e, p ^ j * (j + 1) := by
    apply Finset.sum_pos'
    · intro j _; positivity
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  omega

private theorem w_gt_top_two {p e : ℕ} (he : 2 ≤ e) :
    p ^ e * (e + 1) + p ^ (e - 1) * e < W p e := by
  unfold W
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 2 := ⟨e - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hpos : 0 < ∑ j ∈ Finset.range (m + 1), p ^ j * (j + 1) := by
    apply Finset.sum_pos'
    · intro j _; positivity
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  linarith only [hpos]

private theorem w_six_lt {q : ℕ} (hq : 79 ≤ q) : W q 6 < 8 * q ^ 6 := by
  have hcf := w_closed_form q 6
  norm_num at hcf
  have hQ1 : (78 : ℤ) ≤ (q : ℤ) - 1 := by omega
  have hQpos : (1 : ℤ) ≤ (q : ℤ) ^ 6 := one_le_pow₀ (by omega)
  have h1 : 7 * ((q : ℤ) - 1) ^ 2 + 6 * ((q : ℤ) - 1) - 1 < 8 * ((q : ℤ) - 1) ^ 2 - 1 := by
    nlinarith only [hQ1]
  have h2 : (q : ℤ) ^ 6 * (7 * ((q : ℤ) - 1) ^ 2 + 6 * ((q : ℤ) - 1) - 1) <
      (q : ℤ) ^ 6 * (8 * ((q : ℤ) - 1) ^ 2 - 1) :=
    mul_lt_mul_of_pos_left h1 (by omega)
  have hlt_z : ((q : ℤ) - 1) ^ 2 * (W q 6 : ℤ) < ((q : ℤ) - 1) ^ 2 * (8 * (q : ℤ) ^ 6) := by
    linarith only [hcf, h2, hQpos]
  have hQ1sq_pos : (0 : ℤ) < ((q : ℤ) - 1) ^ 2 := by nlinarith only [hQ1]
  have hW_z := lt_of_mul_lt_mul_left hlt_z hQ1sq_pos.le
  exact_mod_cast hW_z

private theorem w_six_ub {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℤ) - 1) ^ 2 * (W q 6 : ℤ) <
      (q : ℤ) ^ 6 * (7 * ((q : ℤ) - 1) ^ 2 + 6 * ((q : ℤ) - 1)) := by
  have hcf := w_closed_form q 6
  norm_num at hcf
  have hQ_gt1 : (1 : ℤ) < (q : ℤ) ^ 6 := one_lt_pow₀ (by omega) (by decide)
  linarith only [hcf, hQ_gt1]

private theorem w_twelve_ub {r : ℕ} (hr : 2 ≤ r) :
    ((r : ℤ) - 1) ^ 2 * (W r 12 : ℤ) <
      (r : ℤ) ^ 12 * (13 * ((r : ℤ) - 1) ^ 2 + 12 * ((r : ℤ) - 1)) := by
  have hcf := w_closed_form r 12
  norm_num at hcf
  have hR_gt1 : (1 : ℤ) < (r : ℤ) ^ 12 := one_lt_pow₀ (by omega) (by decide)
  linarith only [hcf, hR_gt1]

private theorem case_k3 {q r : ℕ}
    (hr : r.Prime) (hro : Odd r) (hq79 : 79 ≤ q) (hr85_le : 85 ≤ r)
    (hR_lt : r ^ 12 < 2 * q ^ 6)
    (hw : W q 6 * W r 12 = q ^ 6 * r ^ 12 * 92) : False := by
  have hr85 : r ≠ 85 := by
    intro h; rw [h] at hr; exact (by decide : ¬ Nat.Prime 85) hr
  have hr86 : r ≠ 86 := by
    intro h; rw [h] at hro; exact (by decide : ¬ Odd 86) hro
  have hr87 : 87 ≤ r := by omega
  have h5q : 4 * r ^ 2 < 5 * q := by
    have hpow : (4 * r ^ 2) ^ 6 < (5 * q) ^ 6 := by
      have h1 : (4 * r ^ 2) ^ 6 = 4096 * r ^ 12 := by ring
      have h2 : (5 * q) ^ 6 = 15625 * q ^ 6 := by ring
      omega
    by_contra hle
    have hle' : 5 * q ≤ 4 * r ^ 2 := by omega
    have := Nat.pow_le_pow_left hle' 6
    omega
  set Q1 : ℤ := (q : ℤ) - 1
  set R1 : ℤ := (r : ℤ) - 1
  have hQ1_ge : (78 : ℤ) ≤ Q1 := by omega
  have hR1_ge : (86 : ℤ) ≤ R1 := by omega
  have hWq_ub : Q1 ^ 2 * (W q 6 : ℤ) < (q : ℤ) ^ 6 * (7 * Q1 ^ 2 + 6 * Q1) :=
    w_six_ub (by omega)
  have hWr_ub : R1 ^ 2 * (W r 12 : ℤ) < (r : ℤ) ^ 12 * (13 * R1 ^ 2 + 12 * R1) :=
    w_twelve_ub (by omega)
  have hWq_pos : (0 : ℤ) < Q1 ^ 2 * (W q 6 : ℤ) := by
    have h1 : (0 : ℤ) < Q1 ^ 2 := by nlinarith only [hQ1_ge]
    have h2 : (0 : ℤ) < (W q 6 : ℤ) := by
      have := w_gt_top_term (p := q) (e := 6) (by decide)
      omega
    exact mul_pos h1 h2
  have hWr_rhs_pos : (0 : ℤ) < (r : ℤ) ^ 12 * (13 * R1 ^ 2 + 12 * R1) := by
    have h1 : (0 : ℤ) < (r : ℤ) ^ 12 := pow_pos (by omega) 12
    have h2 : (0 : ℤ) < 13 * R1 ^ 2 + 12 * R1 := by nlinarith only [hR1_ge]
    exact mul_pos h1 h2
  have hstep1 :
      (Q1 ^ 2 * (W q 6 : ℤ)) * (R1 ^ 2 * (W r 12 : ℤ)) <
      (Q1 ^ 2 * (W q 6 : ℤ)) * ((r : ℤ) ^ 12 * (13 * R1 ^ 2 + 12 * R1)) :=
    mul_lt_mul_of_pos_left hWr_ub hWq_pos
  have hstep2 :
      (Q1 ^ 2 * (W q 6 : ℤ)) * ((r : ℤ) ^ 12 * (13 * R1 ^ 2 + 12 * R1)) <
      ((q : ℤ) ^ 6 * (7 * Q1 ^ 2 + 6 * Q1)) * ((r : ℤ) ^ 12 * (13 * R1 ^ 2 + 12 * R1)) :=
    mul_lt_mul_of_pos_right hWq_ub hWr_rhs_pos
  have hprod_lt := lt_trans hstep1 hstep2
  have hhw_z : (W q 6 : ℤ) * (W r 12 : ℤ) = (q : ℤ) ^ 6 * (r : ℤ) ^ 12 * 92 := by
    exact_mod_cast hw
  have hprod_eq :
      (Q1 ^ 2 * (W q 6 : ℤ)) * (R1 ^ 2 * (W r 12 : ℤ)) =
      (q : ℤ) ^ 6 * (r : ℤ) ^ 12 * (Q1 * R1 * (92 * Q1 * R1)) := by
    calc
      (Q1 ^ 2 * (W q 6 : ℤ)) * (R1 ^ 2 * (W r 12 : ℤ))
          = Q1 ^ 2 * R1 ^ 2 * ((W q 6 : ℤ) * (W r 12 : ℤ)) := by ring
      _ = Q1 ^ 2 * R1 ^ 2 * ((q : ℤ) ^ 6 * (r : ℤ) ^ 12 * 92) := by rw [hhw_z]
      _ = (q : ℤ) ^ 6 * (r : ℤ) ^ 12 * (Q1 * R1 * (92 * Q1 * R1)) := by ring
  have hrhs_eq :
      ((q : ℤ) ^ 6 * (7 * Q1 ^ 2 + 6 * Q1)) * ((r : ℤ) ^ 12 * (13 * R1 ^ 2 + 12 * R1)) =
      (q : ℤ) ^ 6 * (r : ℤ) ^ 12 * (Q1 * R1 * ((7 * Q1 + 6) * (13 * R1 + 12))) := by ring
  rw [hprod_eq, hrhs_eq] at hprod_lt
  have hQR_pos : (0 : ℤ) < (q : ℤ) ^ 6 * (r : ℤ) ^ 12 :=
    mul_pos (pow_pos (by omega) 6) (pow_pos (by omega) 12)
  have hcancel1 := lt_of_mul_lt_mul_left hprod_lt hQR_pos.le
  have hQ1R1_pos : (0 : ℤ) < Q1 * R1 := by nlinarith only [hQ1_ge, hR1_ge]
  have hlin := lt_of_mul_lt_mul_left hcancel1 hQ1R1_pos.le
  have h5q_z : 4 * (R1 + 1) ^ 2 < 5 * (Q1 + 1) := by
    have h1 : (4 * r ^ 2 : ℤ) < 5 * q := by exact_mod_cast h5q
    have hqeq : (q : ℤ) = Q1 + 1 := by omega
    have hreq : (r : ℤ) = R1 + 1 := by omega
    rw [hqeq, hreq] at h1
    exact h1
  nlinarith only [hlin, hR1_ge, hQ1_ge, h5q_z]

private theorem case_k5 {q r k : ℕ}
    (hk5 : 5 ≤ k) (hq79 : 79 ≤ q) (hr_lb : 28 * k + 1 ≤ r)
    (hR_lt : r ^ (4 * k) < 2 * q ^ 6)
    (hw : W q 6 * W r (4 * k) = q ^ 6 * r ^ (4 * k) * (28 * k + 8)) : False := by
  have hr141 : 141 ≤ r := by omega
  have hrpos : 0 < r := by omega
  have hr3_lt_q : r ^ 3 < q := by
    have hpow : (r ^ 3) ^ 6 < q ^ 6 := by
      have h2r18 : 2 * r ^ 18 < r ^ 20 := by
        have h2 : 2 < r ^ 2 := by nlinarith only [hr141]
        calc
          2 * r ^ 18 < r ^ 2 * r ^ 18 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos hrpos 18)
          _ = r ^ 20 := by ring
      have hr20_le : r ^ 20 ≤ r ^ (4 * k) := Nat.pow_le_pow_right hrpos (by omega)
      have h1 : (r ^ 3) ^ 6 = r ^ 18 := by ring
      omega
    by_contra hle
    have hle' : q ≤ r ^ 3 := by omega
    have := Nat.pow_le_pow_left hle' 6
    omega
  set Q1 : ℤ := (q : ℤ) - 1
  set R1 : ℤ := (r : ℤ) - 1
  set K : ℤ := (k : ℤ)
  set M : ℤ := (4 * K + 1) * R1 ^ 2 + 4 * K * R1 - 1
  have hQ1_ge : (78 : ℤ) ≤ Q1 := by omega
  have hR1_ge_28K : 28 * K ≤ R1 := by omega
  have hK5 : (5 : ℤ) ≤ K := by omega
  have hR1_ge140 : (140 : ℤ) ≤ R1 := by omega
  have hQ1_ge_r3 : (R1 + 1) ^ 3 ≤ Q1 := by
    have h1 : (r : ℤ) ^ 3 < (q : ℤ) := by exact_mod_cast hr3_lt_q
    have hqeq : (q : ℤ) = Q1 + 1 := by omega
    have hreq : (r : ℤ) = R1 + 1 := by omega
    rw [hqeq, hreq] at h1
    omega
  have hWq_ub : Q1 ^ 2 * (W q 6 : ℤ) < (q : ℤ) ^ 6 * (7 * Q1 ^ 2 + 6 * Q1) :=
    w_six_ub (by omega)
  have hWr_eq : R1 ^ 2 * (W r (4 * k) : ℤ) = (r : ℤ) ^ (4 * k) * M + 1 := by
    have hcf := w_closed_form r (4 * k)
    push_cast at hcf
    exact hcf
  have hM_pos : (0 : ℤ) < M := by
    dsimp only [M]
    nlinarith only [hK5, hR1_ge140]
  have h7M_le : 7 * M ≤ (28 * K + 8) * R1 ^ 2 - 7 := by
    dsimp only [M]
    nlinarith only [hR1_ge_28K, hR1_ge140]
  have h6M_lt : 6 * M < Q1 := by
    have hM_lt : M < (4 * K + 2) * R1 ^ 2 := by
      dsimp only [M]
      nlinarith only [hR1_ge_28K, hK5, hR1_ge140]
    have h6K_lt : 6 * (4 * K + 2) < R1 := by linarith only [hR1_ge_28K, hK5]
    have hR1_sq_pos : (0 : ℤ) < R1 ^ 2 := by nlinarith only [hR1_ge140]
    have h1 : 6 * M < R1 * R1 ^ 2 := by nlinarith only [hM_lt, h6K_lt, hR1_sq_pos]
    have h2 : R1 * R1 ^ 2 < (R1 + 1) ^ 3 := by nlinarith only [hR1_ge140]
    linarith only [h1, h2, hQ1_ge_r3]
  have hRpow_ge : (141 : ℤ) ≤ (r : ℤ) ^ (4 * k) := by
    have h1 : 141 ≤ r ^ (4 * k) := by
      calc
        141 ≤ r := hr141
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (4 * k) := Nat.pow_le_pow_right hrpos (by omega)
    exact_mod_cast h1
  have hWr_pos : (0 : ℤ) < (r : ℤ) ^ (4 * k) * M + 1 := by
    have : (0 : ℤ) < (r : ℤ) ^ (4 * k) * M := mul_pos (by omega) hM_pos
    omega
  have hprod_lt :
      (Q1 ^ 2 * (W q 6 : ℤ)) * (R1 ^ 2 * (W r (4 * k) : ℤ)) <
      ((q : ℤ) ^ 6 * (7 * Q1 ^ 2 + 6 * Q1)) * ((r : ℤ) ^ (4 * k) * M + 1) := by
    rw [hWr_eq]
    exact mul_lt_mul_of_pos_right hWq_ub hWr_pos
  have hhw_z : (W q 6 : ℤ) * (W r (4 * k) : ℤ) =
      (q : ℤ) ^ 6 * (r : ℤ) ^ (4 * k) * (28 * K + 8) := by
    dsimp only [K]
    exact_mod_cast hw
  have hprod_eq :
      (Q1 ^ 2 * (W q 6 : ℤ)) * (R1 ^ 2 * (W r (4 * k) : ℤ)) =
      (q : ℤ) ^ 6 * ((r : ℤ) ^ (4 * k) * (28 * K + 8) * Q1 ^ 2 * R1 ^ 2) := by
    calc
      (Q1 ^ 2 * (W q 6 : ℤ)) * (R1 ^ 2 * (W r (4 * k) : ℤ))
          = Q1 ^ 2 * R1 ^ 2 * ((W q 6 : ℤ) * (W r (4 * k) : ℤ)) := by ring
      _ = Q1 ^ 2 * R1 ^ 2 * ((q : ℤ) ^ 6 * (r : ℤ) ^ (4 * k) * (28 * K + 8)) := by rw [hhw_z]
      _ = (q : ℤ) ^ 6 * ((r : ℤ) ^ (4 * k) * (28 * K + 8) * Q1 ^ 2 * R1 ^ 2) := by ring
  rw [hprod_eq] at hprod_lt
  rw [mul_assoc ((q : ℤ) ^ 6) (7 * Q1 ^ 2 + 6 * Q1)] at hprod_lt
  have hq6_pos : (0 : ℤ) < (q : ℤ) ^ 6 := pow_pos (by omega) 6
  have hcancel := lt_of_mul_lt_mul_left hprod_lt hq6_pos.le
  have hexpand :
      (7 * Q1 ^ 2 + 6 * Q1) * ((r : ℤ) ^ (4 * k) * M + 1) =
      (r : ℤ) ^ (4 * k) * Q1 ^ 2 * (7 * M) +
      (r : ℤ) ^ (4 * k) * Q1 * (6 * M) +
      (7 * Q1 ^ 2 + 6 * Q1) := by ring
  rw [hexpand] at hcancel
  have hterm1 :
      (r : ℤ) ^ (4 * k) * Q1 ^ 2 * (7 * M) ≤
      (r : ℤ) ^ (4 * k) * (28 * K + 8) * Q1 ^ 2 * R1 ^ 2 - 7 * (r : ℤ) ^ (4 * k) * Q1 ^ 2 := by
    have hnonneg : (0 : ℤ) ≤ (r : ℤ) ^ (4 * k) * Q1 ^ 2 :=
      mul_nonneg (by omega) (sq_nonneg Q1)
    have hm1 := mul_le_mul_of_nonneg_left h7M_le hnonneg
    linarith only [hm1]
  have hterm2 : (r : ℤ) ^ (4 * k) * Q1 * (6 * M) < (r : ℤ) ^ (4 * k) * Q1 ^ 2 := by
    have hpos : (0 : ℤ) < (r : ℤ) ^ (4 * k) * Q1 := mul_pos (by omega) (by omega)
    have hm2 := mul_lt_mul_of_pos_left h6M_lt hpos
    linarith only [hm2]
  have hterm3 : 7 * Q1 ^ 2 + 6 * Q1 ≤ 6 * (r : ℤ) ^ (4 * k) * Q1 ^ 2 := by
    have h1 : 6 * Q1 ≤ Q1 ^ 2 := by nlinarith only [hQ1_ge]
    have h2 : 8 * Q1 ^ 2 ≤ 6 * (r : ℤ) ^ (4 * k) * Q1 ^ 2 := by nlinarith only [hRpow_ge, hQ1_ge]
    linarith only [h1, h2]
  linarith only [hcancel, hterm1, hterm2, hterm3]

private theorem two_prime_ne {q r k : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r) (hro : Odd r)
    (hk3 : 3 ≤ k) (hkodd : k % 2 = 1) :
    OeisA245211.a (q ^ 6 * r ^ (4 * k)) ≠ q ^ 6 * r ^ (4 * k) := by
  intro hfix
  let Q := q ^ 6
  let R := r ^ (4 * k)
  have hc : Q.Coprime R := ((Nat.coprime_primes hq hr).mpr hqr).pow _ _
  have hQ : 0 < Q := pow_pos hq.pos _
  have hR : 0 < R := pow_pos hr.pos _
  have hqp : Q.Coprime (W q 6) := (w_prime_coprime hq 6).pow_left 6
  have hrp : R.Coprime (W r (4 * k)) := (w_prime_coprime hr (4 * k)).pow_left _
  have hcard : (Q * R).divisors.card = 7 * (4 * k + 1) := by
    rw [Nat.Coprime.card_divisors_mul hc]
    simp [Q, R, Nat.divisors_prime_pow hq, Nat.divisors_prime_pow hr]
  have hw : W q 6 * W r (4 * k) = Q * R * (28 * k + 8) := by
    have ht := T_eq_a_add (Q * R) (Nat.mul_pos hQ hR)
    change OeisA245211.a (Q * R) = Q * R at hfix
    rw [hfix, T_mul_coprime _ _ hc, T_prime_pow _ _ hq, T_prime_pow _ _ hr, hcard] at ht
    change W q 6 * W r (4 * k) = Q * R + Q * R * (7 * (4 * k + 1)) at ht
    nlinarith only [ht]
  have hRdvd : R ∣ W q 6 := by
    apply hrp.dvd_of_dvd_mul_right
    rw [hw]
    exact ⟨Q * (28 * k + 8), by ring⟩
  have hQdvd : Q ∣ W r (4 * k) := by
    apply hqp.dvd_of_dvd_mul_left
    rw [hw]
    exact ⟨R * (28 * k + 8), by ring⟩
  obtain ⟨x, hx⟩ := hRdvd
  obtain ⟨y, hy⟩ := hQdvd
  have hxy : x * y = 4 * (7 * k + 2) := by
    rw [hx, hy, show (R * x) * (Q * y) = (Q * R) * (x * y) by ring] at hw
    have hmul := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hQ hR) hw
    omega
  have hyo : Odd y := by
    have hwodd : Odd (W r (4 * k)) := (W_odd_iff r (4 * k) hro).mpr (Or.inl (by omega))
    rw [hy] at hwodd
    exact (Nat.odd_mul.mp hwodd).2
  have hx4 : 4 ∣ x := by
    have hc4 : Nat.Coprime 4 y := by
      have hh := ((show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr hyo.not_two_dvd_nat).pow_left 2
      simpa using hh
    exact hc4.dvd_of_dvd_mul_right ⟨7 * k + 2, hxy⟩
  have hxpos : 0 < x := by
    by_contra hx0
    have : x = 0 := by omega
    rw [this, zero_mul] at hxy
    omega
  have hxge4 : 4 ≤ x := Nat.le_of_dvd hxpos hx4
  have h4R_le : 4 * R ≤ W q 6 := by
    rw [hx]
    nlinarith only [hxge4]
  have hq_lb : 79 ≤ q := by
    have hq2 : q ^ 6 * 7 + q ^ 5 * 6 < W q 6 := by
      simpa using w_gt_top_two (p := q) (e := 6) (by decide)
    have hr1 : R * (4 * k + 1) < W r (4 * k) := by
      simpa [R] using w_gt_top_term (p := r) (e := 4 * k) (by omega)
    have hmul : (q ^ 6 * 7 + q ^ 5 * 6) * (R * (4 * k + 1)) < Q * R * (28 * k + 8) := by
      rw [← hw]
      exact Nat.mul_lt_mul_of_lt_of_lt hq2 hr1
    have hrew : (q ^ 6 * 7 + q ^ 5 * 6) * (R * (4 * k + 1)) =
        (q ^ 5 * R) * ((7 * q + 6) * (4 * k + 1)) := by ring
    have hrew2 : Q * R * (28 * k + 8) = (q ^ 5 * R) * (q * (28 * k + 8)) := by
      dsimp only [Q]; ring
    rw [hrew, hrew2] at hmul
    have hcancel := Nat.lt_of_mul_lt_mul_left hmul
    nlinarith only [hcancel, hk3]
  have hr_lb : 28 * k + 1 ≤ r := by
    have hq1 : Q * 7 < W q 6 := by
      simpa [Q] using w_gt_top_term (p := q) (e := 6) (by decide)
    have hr2 : r ^ (4 * k) * (4 * k + 1) + r ^ (4 * k - 1) * (4 * k) < W r (4 * k) :=
      w_gt_top_two (p := r) (e := 4 * k) (by omega)
    have hmul : (Q * 7) * (r ^ (4 * k) * (4 * k + 1) + r ^ (4 * k - 1) * (4 * k)) <
        Q * R * (28 * k + 8) := by
      rw [← hw]
      exact Nat.mul_lt_mul_of_lt_of_lt hq1 hr2
    have hrpow : r ^ (4 * k) = r ^ (4 * k - 1) * r := by
      rw [← pow_succ, show 4 * k - 1 + 1 = 4 * k by omega]
    have hrew : (Q * 7) * (r ^ (4 * k) * (4 * k + 1) + r ^ (4 * k - 1) * (4 * k)) =
        (Q * r ^ (4 * k - 1)) * (7 * (r * (4 * k + 1) + 4 * k)) := by
      rw [hrpow]; ring
    have hrew2 : Q * R * (28 * k + 8) = (Q * r ^ (4 * k - 1)) * (r * (28 * k + 8)) := by
      dsimp only [R]; rw [hrpow]; ring
    rw [hrew, hrew2] at hmul
    have hcancel := Nat.lt_of_mul_lt_mul_left hmul
    nlinarith only [hcancel]
  have hWq6_lt : W q 6 < 8 * Q := w_six_lt hq_lb
  have hR_lt_2Q : R < 2 * Q := by omega
  have hk_cases : k = 3 ∨ 5 ≤ k := by omega
  rcases hk_cases with rfl | hk5
  · exact case_k3 hr hro hq_lb (by omega) hR_lt_2Q hw
  · exact case_k5 hk5 hq_lb hr_lb hR_lt_2Q hw

end OMA.Proof_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1_H1_R1_H1

open OMA.Proof_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H4_R4_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro n hn hodd _hns heven q hqf hq6 hcard1 U hU5 _hU21 _hU69 hv2 _hnot3
  have hq_mem : q ∈ n.primeFactors := by
    have h : q ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) := by
      rw [hqf]; simp
    exact (Finset.mem_filter.mp h).1
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
  have hr_mem_erase : r ∈ n.primeFactors.erase q := by
    rw [hr_eq]; simp
  obtain ⟨hrq, hr_mem⟩ := Finset.mem_erase.mp hr_mem_erase
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr_mem)
  have hrmod4 : n.factorization r % 4 = 0 := by
    have h2 : 2 ∣ n.factorization r := heven r hr_mem
    have hne2 : n.factorization r % 4 ≠ 2 := by
      intro h2'
      have hmem : r ∈ n.primeFactors.filter (fun p => n.factorization p % 4 = 2) :=
        Finset.mem_filter.mpr ⟨hr_mem, h2'⟩
      rw [hqf] at hmem
      exact hrq (Finset.mem_singleton.mp hmem)
    have hm := Nat.mod_eq_zero_of_dvd h2
    omega
  have hU_eq : U = n.factorization r + 1 := by
    change (∏ p ∈ n.primeFactors.erase q, (n.factorization p + 1)) = n.factorization r + 1
    rw [hr_eq, Finset.prod_singleton]
  rw [hU_eq] at hU5 hv2
  have hsub : n.factorization r + 1 - 1 = n.factorization r := by omega
  rw [hsub] at hv2
  set k := n.factorization r / 4
  have hr_exp : n.factorization r = 4 * k := by omega
  have hne0 : n.factorization r ≠ 0 := by omega
  have hnot8 : ¬ 8 ∣ n.factorization r := by
    intro h8
    have hle : 3 ≤ padicValNat 2 (n.factorization r) :=
      (padicValNat_dvd_iff_le hne0).mp (by simpa using h8)
    omega
  have hkodd : k % 2 = 1 := by
    have : ¬ 2 ∣ k := by
      intro ⟨m, hm⟩
      exact hnot8 ⟨m, by omega⟩
    omega
  have hk3 : 3 ≤ k := by omega
  have hn_eq : n = q ^ 6 * r ^ (4 * k) := by
    have hf := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [← Finset.mul_prod_erase _ _ hq_mem, hr_eq, Finset.prod_singleton, hq6, hr_exp] at hf
    exact hf
  rw [hn_eq]
  exact two_prime_ne hqp hrp hrq.symm hro hk3 hkodd
