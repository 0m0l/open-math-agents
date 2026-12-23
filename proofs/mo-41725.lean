import OMAStatements.S_mo_41725
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_41725

namespace OMA.P_mo_41725

lemma line_of_good_aux (B T Y Q A R Nz Hz Dz q0 rem : ℤ)
    (hBpos : 0 < B) (hRpos : 0 < R) (hBTpos : 0 < B + T) (hHzpos : 0 < Hz)
    (hD : Dz ≤ Hz) (hN : Nz + Dz ≤ Hz ^ 3) (hRHb : R * Hz ≤ B)
    (h0Nz : 0 ≤ Nz) (h0Dz : 0 ≤ Dz)
    (hqpos : 0 < Q) (hqR : Q ≤ R) (ht0 : 0 ≤ T) (htR : T < R)
    (happrox1 : -B ^ 2 ≤ (A * B ^ 2 - Nz * Q) * R)
    (happrox2 : (A * B ^ 2 - Nz * Q) * R ≤ B ^ 2)
    (hlo : Nz ≤ (B + T) * Y) (hhi : (B + T) * Y ≤ Nz + Dz)
    (hdiv : Nz * Q = B * q0 + rem) (hrem0 : 0 ≤ rem) (hremB : rem < B) :
    q0 ≤ Q * Y + A * T ∧ Q * Y + A * T ≤ q0 + 3 := by
  have hB2pos : 0 < B ^ 2 := by positivity
  have h_id : R * (B ^ 2 * (B + T) * (Q * Y + A * T) - B * (B + T) * (Nz * Q)) =
      R * B ^ 2 * Q * ((B + T) * Y - Nz) +
      (B + T) * T * ((A * B ^ 2 - Nz * Q) * R) +
      R * Nz * Q * T ^ 2 := by ring
  have hterm1_lo : 0 ≤ R * B ^ 2 * Q * ((B + T) * Y - Nz) :=
    mul_nonneg (by positivity) (by linarith)
  have hterm1_hi : R * B ^ 2 * Q * ((B + T) * Y - Nz) ≤ R * B ^ 2 * (B + T) := by
    have h6 : Q * ((B + T) * Y - Nz) ≤ R * Hz := by nlinarith
    have h7 : R * B ^ 2 * (Q * ((B + T) * Y - Nz)) ≤ R * B ^ 2 * B :=
      mul_le_mul_of_nonneg_left (h6.trans hRHb) (by positivity)
    have h8 : R * B ^ 2 * B ≤ R * B ^ 2 * (B + T) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hterm2_lo : -(R * B ^ 2 * (B + T)) < (B + T) * T * ((A * B ^ 2 - Nz * Q) * R) := by
    have h1 : (B + T) * T * (-B ^ 2) ≤ (B + T) * T * ((A * B ^ 2 - Nz * Q) * R) :=
      mul_le_mul_of_nonneg_left happrox1 (by positivity)
    have h2 : (B + T) * B ^ 2 * T < (B + T) * B ^ 2 * R :=
      mul_lt_mul_of_pos_left htR (by positivity)
    linarith
  have hterm2_hi : (B + T) * T * ((A * B ^ 2 - Nz * Q) * R) < R * B ^ 2 * (B + T) := by
    have h1 : (B + T) * T * ((A * B ^ 2 - Nz * Q) * R) ≤ (B + T) * T * B ^ 2 :=
      mul_le_mul_of_nonneg_left happrox2 (by positivity)
    have h2 : (B + T) * B ^ 2 * T < (B + T) * B ^ 2 * R :=
      mul_lt_mul_of_pos_left htR (by positivity)
    linarith
  have hterm3_lo : 0 ≤ R * Nz * Q * T ^ 2 := by positivity
  have hterm3_hi : R * Nz * Q * T ^ 2 < R * B ^ 2 * (B + T) := by
    have h1 : T ^ 2 < R ^ 2 := by nlinarith
    have h2 : Nz ≤ Hz ^ 3 := by linarith
    have h5 : (R * Hz) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by positivity) hRHb 3
    have h6 : R * Nz * Q * T ^ 2 ≤ R * Hz ^ 3 * R * T ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg T)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hRpos.le) hqR hqpos.le (by positivity)
    have h7 : R * Hz ^ 3 * R * T ^ 2 < R * Hz ^ 3 * R * R ^ 2 :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    have h9 : R * Hz ^ 3 * R * R ^ 2 = R * (R * Hz) ^ 3 := by ring
    have h10 : R * (R * Hz) ^ 3 ≤ R * B ^ 3 := mul_le_mul_of_nonneg_left h5 hRpos.le
    have h11 : R * B ^ 3 ≤ R * B ^ 2 * (B + T) := by
      calc R * B ^ 3 = R * B ^ 2 * B := by ring
        _ ≤ R * B ^ 2 * (B + T) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hsplit : R * (B ^ 2 * (B + T) * (Q * Y + A * T) - B * (B + T) * (Nz * Q)) =
      R * B ^ 2 * (B + T) * (Q * Y + A * T - q0) - R * B * (B + T) * rem := by
    rw [hdiv]; ring
  have h_lower : -(R * B ^ 2 * (B + T)) < R * B ^ 2 * (B + T) * (Q * Y + A * T - q0) := by
    have h1 : 0 ≤ R * B * (B + T) * rem := by positivity
    linarith
  have h_upper : R * B ^ 2 * (B + T) * (Q * Y + A * T - q0) < 4 * (R * B ^ 2 * (B + T)) := by
    have h1 : R * B * (B + T) * rem < R * B ^ 2 * (B + T) := by
      have : 0 < R * B * (B + T) := by positivity
      nlinarith
    linarith
  have hden_pos : 0 < R * B ^ 2 * (B + T) := by positivity
  have hge0 : 0 ≤ Q * Y + A * T - q0 := by
    by_contra hlt
    have : Q * Y + A * T - q0 ≤ -1 := by omega
    nlinarith
  have hle3 : Q * Y + A * T - q0 ≤ 3 := by
    by_contra hgt
    have : 4 ≤ Q * Y + A * T - q0 := by omega
    nlinarith
  omega

lemma line_of_good (N D H : ℕ) (hH : 0 < H) (hD : D ≤ H) (hN : N + D ≤ H ^ 3)
    (w : Block) (hw : good N H w) (t y : ℕ) (ht : t < w.R)
    (hlo : N ≤ (w.b + t) * y) (hhi : (w.b + t) * y ≤ N + D) : line N w t y := by
  rcases hw with ⟨hbH, hRHb, hqpos, hqR, hlo_approx, hhi_approx⟩
  have hdiv_nat := Nat.div_add_mod (N * w.q) w.b
  have hdiv : (N : ℤ) * w.q = w.b * ((N * w.q / w.b : ℕ) : ℤ) + ((N * w.q % w.b : ℕ) : ℤ) := by
    have h1 : ((w.b * (N * w.q / w.b) + N * w.q % w.b : ℕ) : ℤ) = ((N * w.q : ℕ) : ℤ) := by
      exact_mod_cast hdiv_nat
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h1
    exact h1.symm
  have happrox1 : -(w.b : ℤ) ^ 2 ≤ ((w.a : ℤ) * (w.b : ℤ) ^ 2 - (N : ℤ) * (w.q : ℤ)) * (w.R : ℤ) := by
    have : (N * w.q * w.R : ℤ) ≤ w.a * w.b ^ 2 * w.R + w.b ^ 2 := by exact_mod_cast hhi_approx
    linarith
  have happrox2 : ((w.a : ℤ) * (w.b : ℤ) ^ 2 - (N : ℤ) * (w.q : ℤ)) * (w.R : ℤ) ≤ (w.b : ℤ) ^ 2 := by
    have : (w.a * w.b ^ 2 * w.R : ℤ) ≤ N * w.q * w.R + w.b ^ 2 := by exact_mod_cast hlo_approx
    linarith
  have hbounds := line_of_good_aux (w.b : ℤ) (t : ℤ) (y : ℤ) (w.q : ℤ) (w.a : ℤ) (w.R : ℤ)
    (N : ℤ) (H : ℤ) (D : ℤ) ((N * w.q / w.b : ℕ) : ℤ) ((N * w.q % w.b : ℕ) : ℤ)
    (by omega) (by omega) (by omega) (by omega)
    (by exact_mod_cast hD) (by exact_mod_cast hN) (by exact_mod_cast hRHb)
    (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (by omega) (by exact_mod_cast hqR) (by omega) (by omega)
    happrox1 happrox2 (by exact_mod_cast hlo) (by exact_mod_cast hhi)
    hdiv (Int.natCast_nonneg _) (by exact_mod_cast Nat.mod_lt (N * w.q) (by omega))
  have hge0 : N * w.q / w.b ≤ w.q * y + w.a * t := by exact_mod_cast hbounds.1
  have hle3 : w.q * y + w.a * t ≤ N * w.q / w.b + 3 := by exact_mod_cast hbounds.2
  refine ⟨⟨w.q * y + w.a * t + 1 - N * w.q / w.b, by omega⟩, ?_⟩
  dsimp
  omega

lemma recovery_proof : recovery := by
  intro N D H hH hD hN
  constructor
  · intro w hw t y ht hlo hhi
    exact line_of_good N D H hH hD hN w hw t y ht hlo hhi
  · intro ws hws hcov x r hxlo hxhi hxpos hrx hprimes
    constructor
    · intro m hm
      rcases hm with ⟨w, hw, t, y, ht, hmb, hmy, _, hm2, hmr⟩
      have hgood := hws w hw
      have hmH : H < m := by linarith [hgood.1]
      have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrx hxpos
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hmr hrpos
      have hmprime : m.Prime := by
        by_contra hnp
        have hm2_ge : 2 ≤ m := by omega
        set p1 := m.minFac
        have hp1 : p1.Prime := Nat.minFac_prime (by omega)
        have hp1_dvd : p1 ∣ m := Nat.minFac_dvd m
        have hk_ge : 2 ≤ m / p1 := by
          by_contra hlt
          have hk1 : m / p1 ≤ 1 := by omega
          have hmul := Nat.mul_div_cancel' hp1_dvd
          have hp1_le : p1 ≤ m := Nat.minFac_le (by omega)
          have hm_le : m ≤ p1 := by nlinarith
          have : m = p1 := by omega
          exact hnp (this ▸ hp1)
        set p2 := (m / p1).minFac
        have hp2 : p2.Prime := Nat.minFac_prime (by omega)
        have hp2_dvd : p2 ∣ m / p1 := Nat.minFac_dvd (m / p1)
        have hp1H : H < p1 := hprimes p1 hp1 (hp1_dvd.trans hmr)
        have hp2H : H < p2 := hprimes p2 hp2 ((hp2_dvd.trans (Nat.div_dvd_of_dvd hp1_dvd)).trans hmr)
        have hm_ge : (H + 1) * (H + 1) ≤ m := by
          have h1 : p1 * p2 ∣ m := by
            rw [← Nat.mul_div_cancel' hp1_dvd]
            exact mul_dvd_mul_left p1 hp2_dvd
          have hle := Nat.le_of_dvd hmpos h1
          have h2 : (H + 1) * (H + 1) ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          exact h2.trans hle
        have hm4 : (H + 1) ^ 4 ≤ m * m := by
          have : (H + 1) ^ 4 = ((H + 1) * (H + 1)) * ((H + 1) * (H + 1)) := by ring
          nlinarith
        have hH3 : H ^ 3 < (H + 1) ^ 4 := by
          have : (H + 1) ^ 4 = H ^ 4 + 4 * H ^ 3 + 6 * H ^ 2 + 4 * H + 1 := by ring
          nlinarith [pow_pos hH 3]
        omega
      refine ⟨hmprime, ?_, Nat.mul_div_cancel' hmr⟩
      by_cases h1 : r / m = 1
      · left; exact h1
      · right
        by_contra hnp
        have hrm_pos : 0 < r / m := Nat.div_pos (Nat.le_of_dvd hrpos hmr) hmpos
        have hrm_ge2 : 2 ≤ r / m := by omega
        set p1 := (r / m).minFac
        have hp1 : p1.Prime := Nat.minFac_prime (by omega)
        have hp1_dvd : p1 ∣ r / m := Nat.minFac_dvd (r / m)
        have hk_ge : 2 ≤ (r / m) / p1 := by
          by_contra hlt
          have : (r / m) / p1 ≤ 1 := by omega
          have hmul := Nat.mul_div_cancel' hp1_dvd
          have hp1_le : p1 ≤ r / m := Nat.minFac_le hrm_pos
          have hrm_le : r / m ≤ p1 := by nlinarith
          have : r / m = p1 := by omega
          exact hnp (this ▸ hp1)
        set p2 := ((r / m) / p1).minFac
        have hp2 : p2.Prime := Nat.minFac_prime (by omega)
        have hp2_dvd : p2 ∣ (r / m) / p1 := Nat.minFac_dvd ((r / m) / p1)
        have hrm_dvd : r / m ∣ r := Nat.div_dvd_of_dvd hmr
        have hp1H : H < p1 := hprimes p1 hp1 (hp1_dvd.trans hrm_dvd)
        have hp2H : H < p2 := hprimes p2 hp2 ((hp2_dvd.trans (Nat.div_dvd_of_dvd hp1_dvd)).trans hrm_dvd)
        have hrm_ge : (H + 1) * (H + 1) ≤ r / m := by
          have h1 : p1 * p2 ∣ r / m := by
            rw [← Nat.mul_div_cancel' hp1_dvd]
            exact mul_dvd_mul_left p1 hp2_dvd
          have hle := Nat.le_of_dvd hrm_pos h1
          have h2 : (H + 1) * (H + 1) ≤ p1 * p2 := Nat.mul_le_mul (by omega) (by omega)
          exact h2.trans hle
        have hr_ge : (H + 1) ^ 3 ≤ r := by
          have hmul := Nat.mul_div_cancel' hmr
          have h3 : (H + 1) ^ 3 = (H + 1) * ((H + 1) * (H + 1)) := by ring
          nlinarith
        have hrx_le : r ≤ x := Nat.le_of_dvd hxpos hrx
        have hH3 : H ^ 3 < (H + 1) ^ 3 := by
          have : (H + 1) ^ 3 = H ^ 3 + 3 * H ^ 2 + 3 * H + 1 := by ring
          omega
        omega
    · intro hno
      by_contra hnot
      have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hrx hxpos
      have hr_ge2 : 2 ≤ r := by omega
      set m := r.minFac
      have hm_prime : m.Prime := Nat.minFac_prime (by omega)
      have hm_dvd : m ∣ r := Nat.minFac_dvd r
      have hm2_le : m * m ≤ r := by
        rw [← sq]
        exact Nat.minFac_sq_le_self hrpos (by tauto)
      have hmH : H < m := hprimes m hm_prime hm_dvd
      have hrx_le : r ≤ x := Nat.le_of_dvd hxpos hrx
      have hm2_ND : m * m ≤ N + D := by omega
      rcases hcov m hmH hm2_ND with ⟨w, hw, t, ht, hmb⟩
      have hmx : m ∣ x := hm_dvd.trans hrx
      set y := x / m
      have hmy : m * y = x := Nat.mul_div_cancel' hmx
      have hline : line N w t y := by
        apply line_of_good N D H hH hD hN w (hws w hw) t y ht
        · rw [← hmb, hmy]; exact hxlo
        · rw [← hmb, hmy]; exact hxhi
      exact hno ⟨m, w, hw, t, y, ht, hmb, hmy, hline, hm2_le.trans hrx_le, hm_dvd⟩

structure ApproxInv (N b R u v c d a q : ℕ) : Prop where
  v_lt_u : v < u
  q_pos : 0 < q
  q_le_R : q ≤ R
  d_le_q : d ≤ q
  bezout : q * u + d * v = b ^ 2
  det : (a : ℤ) * d - c * q = 1 ∨ (c : ℤ) * q - a * d = 1
  err : ((q : ℤ) * N - a * b ^ 2 = v ∧ (c : ℤ) * b ^ 2 - d * N = u) ∨
        ((a : ℤ) * b ^ 2 - q * N = v ∧ (d : ℤ) * N - c * b ^ 2 = u)

lemma approx_step {N b R u v c d a q : ℕ} (h : ApproxInv N b R u v c d a q)
    (hv : v ≠ 0) (hd : ¬ R < d + (u / v) * q) :
    ApproxInv N b R v (u % v) a q (c + (u / v) * a) (d + (u / v) * q) := by
  set t := u / v
  have ht_pos : 1 ≤ t := Nat.div_pos h.v_lt_u.le (Nat.pos_of_ne_zero hv)
  have hmod : ((u % v : ℕ) : ℤ) = (u : ℤ) - (t : ℤ) * (v : ℤ) := by
    have h1 := Nat.div_add_mod u v
    have h2 : (v : ℤ) * ((t : ℕ) : ℤ) + ((u % v : ℕ) : ℤ) = (u : ℤ) := by exact_mod_cast h1
    linarith
  refine ⟨Nat.mod_lt u (Nat.pos_of_ne_zero hv), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [h.q_pos]
  · omega
  · nlinarith [h.q_pos]
  · have h1 := Nat.div_add_mod u v
    have h2 : (d + t * q) * v + q * (u % v) = q * (v * t + u % v) + d * v := by ring
    rw [h2, h1, h.bezout]
  · rcases h.det with hd1 | hd1
    · right; push_cast; linarith
    · left; push_cast; linarith
  · rcases h.err with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · right
      refine ⟨?_, he1⟩
      rw [hmod]; push_cast; nlinarith
    · left
      refine ⟨?_, he1⟩
      rw [hmod]; push_cast; nlinarith

lemma approx_done {N b R u v c d a q : ℕ} (h : ApproxInv N b R u v c d a q)
    (hstop : v = 0 ∨ R < d + (u / v) * q) :
    0 < q ∧ q ≤ R ∧ Nat.Coprime a q ∧
    a * b ^ 2 * R ≤ N * q * R + b ^ 2 ∧ N * q * R ≤ a * b ^ 2 * R + b ^ 2 := by
  have hcop : Nat.Coprime a q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : (Nat.gcd a q : ℤ) ∣ (a : ℤ) * d - c * q :=
      dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a q)) _)
              (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a q)) _)
    rcases h.det with h1 | h1
    · rw [h1] at hdvd; exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hdvd)
    · have hdvd2 : (Nat.gcd a q : ℤ) ∣ (c : ℤ) * q - a * d := by
        simpa using dvd_neg.mpr hdvd
      rw [h1] at hdvd2; exact Int.ofNat.inj (Int.eq_one_of_dvd_one (Nat.cast_nonneg _) hdvd2)
  have hvR : v * R ≤ b ^ 2 := by
    rcases hstop with rfl | hR
    · simp
    · have hdiv : (u / v) * v ≤ u := Nat.div_mul_le_self u v
      have h1 : (R + 1) * v ≤ (d + (u / v) * q) * v := Nat.mul_le_mul_right v hR
      have h2 : (d + (u / v) * q) * v = q * ((u / v) * v) + d * v := by ring
      have h3 : q * ((u / v) * v) + d * v ≤ q * u + d * v :=
        Nat.add_le_add_right (Nat.mul_le_mul_left q hdiv) _
      have h4 : v * R ≤ (R + 1) * v := by nlinarith
      linarith [h.bezout]
  refine ⟨h.q_pos, h.q_le_R, hcop, ?_, ?_⟩
  · have hz : (a : ℤ) * b ^ 2 * R ≤ N * q * R + b ^ 2 := by
      have hvR' : (v : ℤ) * R ≤ b ^ 2 := by exact_mod_cast hvR
      rcases h.err with ⟨he1, _⟩ | ⟨he1, _⟩
      · have hR0 : (0 : ℤ) ≤ R := by positivity
        nlinarith
      · have hR0 : (0 : ℤ) ≤ R := by positivity
        nlinarith
    exact_mod_cast hz
  · have hz : (N : ℤ) * q * R ≤ a * b ^ 2 * R + b ^ 2 := by
      have hvR' : (v : ℤ) * R ≤ b ^ 2 := by exact_mod_cast hvR
      rcases h.err with ⟨he1, _⟩ | ⟨he1, _⟩
      · have hR0 : (0 : ℤ) ≤ R := by positivity
        nlinarith
      · have hR0 : (0 : ℤ) ≤ R := by positivity
        nlinarith
    exact_mod_cast hz

lemma approx_correct (N b R : ℕ) : ∀ k u v c d a q,
    ApproxInv N b R u v c d a q → R < 2 ^ (k / 2) * q →
    let z := approx R k u v c d a q
    0 < z.2 ∧ z.2 ≤ R ∧ Nat.Coprime z.1 z.2 ∧
    z.1 * b ^ 2 * R ≤ N * z.2 * R + b ^ 2 ∧ N * z.2 * R ≤ z.1 * b ^ 2 * R + b ^ 2
  | 0, u, v, c, d, a, q, h, hbound => by
    exfalso; simp at hbound; exact absurd h.q_le_R (not_le.mpr hbound)
  | 1, u, v, c, d, a, q, h, hbound => by
    exfalso; simp at hbound; exact absurd h.q_le_R (not_le.mpr hbound)
  | k + 2, u, v, c, d, a, q, h, hbound => by
    rw [approx]
    by_cases hs1 : v = 0 ∨ R < d + (u / v) * q
    · rw [if_pos hs1]
      exact approx_done h hs1
    · rw [if_neg hs1]
      have hs1' := not_or.mp hs1
      have h1 := approx_step h hs1'.1 hs1'.2
      rw [approx]
      by_cases hs2 : u % v = 0 ∨ R < q + (v / (u % v)) * (d + (u / v) * q)
      · rw [if_pos hs2]
        exact approx_done h1 hs2
      · rw [if_neg hs2]
        have hs2' := not_or.mp hs2
        have h2 := approx_step h1 hs2'.1 hs2'.2
        have ht2 : 1 ≤ v / (u % v) := Nat.div_pos h1.v_lt_u.le (Nat.pos_of_ne_zero hs2'.1)
        have hq2 : 2 * q ≤ q + (v / (u % v)) * (d + (u / v) * q) := by
          have ht1 : 1 ≤ u / v := Nat.div_pos h.v_lt_u.le (Nat.pos_of_ne_zero hs1'.1)
          have hqle : q ≤ d + (u / v) * q :=
            Nat.le_add_left_of_le (Nat.le_mul_of_pos_left q ht1)
          calc 2 * q = q + 1 * q := by ring
            _ ≤ q + 1 * (d + (u / v) * q) := Nat.add_le_add_left (Nat.mul_le_mul_left 1 hqle) q
            _ ≤ q + (v / (u % v)) * (d + (u / v) * q) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ ht2) q
        have hpow : 2 ^ ((k + 2) / 2) * q ≤ 2 ^ (k / 2) * (q + (v / (u % v)) * (d + (u / v) * q)) := by
          have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
          calc 2 ^ ((k + 2) / 2) * q = 2 ^ (k / 2) * (2 * q) := by rw [hdiv, pow_succ]; ring
            _ ≤ 2 ^ (k / 2) * (q + (v / (u % v)) * (d + (u / v) * q)) :=
                Nat.mul_le_mul_left _ hq2
        exact approx_correct N b R k (u % v) (v % (u % v)) (c + (u / v) * a) (d + (u / v) * q)
          (a + (v / (u % v)) * (c + (u / v) * a)) (q + (v / (u % v)) * (d + (u / v) * q))
          h2 (lt_of_lt_of_le hbound hpow)

lemma makeBlock_good (N H L j i : ℕ) (hH : 0 < H) (hj : j < L) :
    let w := makeBlock N L ((H + i) * 2 ^ j + 1) (2 ^ j)
    good N H w ∧ Nat.Coprime w.a w.q := by
  set b := (H + i) * 2 ^ j + 1
  set R := 2 ^ j
  have hb2pos : 0 < b ^ 2 := by positivity
  have hinv : ApproxInv N b R (b ^ 2) (N % b ^ 2) 1 0 (N / b ^ 2) 1 := by
    refine ⟨Nat.mod_lt N hb2pos, Nat.one_pos, Nat.one_le_two_pow, Nat.zero_le 1, ?_, ?_, ?_⟩
    · simp
    · right; norm_num
    · left
      refine ⟨?_, by simp⟩
      have h1 := Nat.div_add_mod N (b ^ 2)
      have h2 : ((b ^ 2 : ℕ) : ℤ) * ((N / b ^ 2 : ℕ) : ℤ) + ((N % b ^ 2 : ℕ) : ℤ) = (N : ℤ) := by
        exact_mod_cast h1
      rw [Nat.cast_pow] at h2
      simp only [Nat.cast_one, one_mul]
      linarith
  have hbound : R < 2 ^ ((2 * (L + 1)) / 2) * 1 := by
    have hdiv : 2 * (L + 1) / 2 = L + 1 := by omega
    rw [hdiv, mul_one]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hres := approx_correct N b R (2 * (L + 1)) (b ^ 2) (N % b ^ 2) 1 0 (N / b ^ 2) 1 hinv hbound
  dsimp [makeBlock] at hres ⊢
  rcases hres with ⟨hqpos, hqR, hcop, hlo, hhi⟩
  refine ⟨⟨?_, ?_, hqpos, hqR, hlo, hhi⟩, hcop⟩
  · show H < b
    calc H < H * 2 ^ j + 1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right H (Nat.two_pow_pos j))
      _ ≤ (H + i) * 2 ^ j + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ j) (Nat.le_add_right H i)) 1
  · show R * H ≤ b
    calc R * H = H * 2 ^ j := by ring
      _ ≤ (H + i) * 2 ^ j + 1 :=
          Nat.le_add_right_of_le (Nat.mul_le_mul_right (2 ^ j) (Nat.le_add_right H i))

lemma blocks_length (N H L : ℕ) : (blocks N H L).length = L * H := by
  simp [blocks, List.length_flatMap]

lemma two_pow_ge_succ (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega

lemma card_divisors_bound {x L s U : ℕ} (hx : 0 < x) (hs : 0 < s)
    (hxL : x < 2 ^ L) (hxU : x ≤ U ^ s) :
    x.divisors.card ≤ L ^ (2 ^ s) * U := by
  have hL : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    subst this; simp at hxL; omega
  rw [Nat.card_divisors hx.ne']
  set S1 := x.primeFactors.filter (· < 2 ^ s)
  set S2 := x.primeFactors.filter (fun p => 2 ^ s ≤ p)
  have hsplit : x.primeFactors.prod (fun p => x.factorization p + 1) =
      S1.prod (fun p => x.factorization p + 1) * S2.prod (fun p => x.factorization p + 1) := by
    rw [← Finset.prod_filter_mul_prod_filter_not x.primeFactors (· < 2 ^ s)]
    congr 2
    ext p; simp [S2]
  have hS1_bound : S1.prod (fun p => x.factorization p + 1) ≤ L ^ (2 ^ s) := by
    have h1 : S1.prod (fun p => x.factorization p + 1) ≤ S1.prod (fun _ => L) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_mem : p ∈ x.primeFactors := (Finset.mem_filter.mp hp).1
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hdvd : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
      have hpow_le : p ^ x.factorization p ≤ x := Nat.le_of_dvd hx hdvd
      have h2pow : 2 ^ x.factorization p ≤ p ^ x.factorization p :=
        Nat.pow_le_pow_left hp_prime.two_le _
      have hlt : 2 ^ x.factorization p < 2 ^ L := lt_of_le_of_lt (h2pow.trans hpow_le) hxL
      have hfac_lt : x.factorization p < L := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
      omega
    have h2 : S1.prod (fun _ => L) = L ^ S1.card := Finset.prod_const L
    have hcard : S1.card ≤ 2 ^ s := by
      calc S1.card ≤ (Finset.range (2 ^ s)).card := by
            refine Finset.card_le_card fun p hp => ?_
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        _ = 2 ^ s := Finset.card_range _
    exact h1.trans (h2 ▸ Nat.pow_le_pow_right hL hcard)
  have hS2_pow : (S2.prod (fun p => x.factorization p + 1)) ^ s ≤ x := by
    rw [← Finset.prod_pow]
    have h1 : S2.prod (fun p => (x.factorization p + 1) ^ s) ≤
        S2.prod (fun p => p ^ x.factorization p) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_ge : 2 ^ s ≤ p := (Finset.mem_filter.mp hp).2
      have h2 : x.factorization p + 1 ≤ 2 ^ x.factorization p := two_pow_ge_succ _
      calc (x.factorization p + 1) ^ s ≤ (2 ^ x.factorization p) ^ s := Nat.pow_le_pow_left h2 s
        _ = (2 ^ s) ^ x.factorization p := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ p ^ x.factorization p := Nat.pow_le_pow_left hp_ge _
    have h2 : S2.prod (fun p => p ^ x.factorization p) ≤
        x.primeFactors.prod (fun p => p ^ x.factorization p) := by
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      intro p hp _
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have h3 : x.primeFactors.prod (fun p => p ^ x.factorization p) = x :=
      Nat.factorization_prod_pow_eq_self hx.ne'
    exact h1.trans (h2.trans h3.le)
  have htotal : (x.primeFactors.prod (fun p => x.factorization p + 1)) ^ s ≤ (L ^ (2 ^ s) * U) ^ s := by
    rw [hsplit, mul_pow, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hS1_bound s) (hS2_pow.trans hxU)
  exact (Nat.pow_le_pow_iff_left hs.ne').mp htotal

lemma visits_length_bound {N D L s U : ℕ} (hNpos : 0 < N) (hL : N + D < 2 ^ L)
    (hs : 0 < s) (hU : N + D ≤ U ^ s) (ws : List Block) (v : List (ℕ × ℕ))
    (hv : visits N D ws v) :
    v.length ≤ (D + 1) * (L ^ (2 ^ s) * U) := by
  rcases hv with ⟨hnodup, hmem⟩
  rw [← List.toFinset_card_of_nodup hnodup]
  set S := (Finset.Icc N (N + D)).biUnion fun x => x.divisors.image fun m => (x, m)
  have hsub : v.toFinset ⊆ S := by
    intro z hz
    rcases z with ⟨x, m⟩
    rw [List.mem_toFinset, hmem] at hz
    rcases hz with ⟨hxN, hxND, _, w, _, t, y, _, _, hmy, _⟩
    rw [Finset.mem_biUnion]
    refine ⟨x, Finset.mem_Icc.mpr ⟨hxN, hxND⟩, Finset.mem_image.mpr ⟨m, ?_, rfl⟩⟩
    exact Nat.mem_divisors.mpr ⟨⟨y, hmy.symm⟩, by omega⟩
  calc v.toFinset.card ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ Finset.Icc N (N + D), (x.divisors.image fun m => (x, m)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x ∈ Finset.Icc N (N + D), x.divisors.card := by
        refine Finset.sum_le_sum fun x _ => Finset.card_image_le
    _ ≤ ∑ _x ∈ Finset.Icc N (N + D), (L ^ (2 ^ s) * U) := by
        refine Finset.sum_le_sum fun x hx => ?_
        rw [Finset.mem_Icc] at hx
        exact card_divisors_bound (by omega) hs (by omega) (by omega)
    _ = (D + 1) * (L ^ (2 ^ s) * U) := by
        rw [Finset.sum_const, Nat.card_Icc, show N + D + 1 - N = D + 1 by omega, smul_eq_mul]

lemma speed_proof : speed := by
  intro N D H L s U hNpos hH hD hN hL hs hU
  dsimp
  have hlen : (blocks N H L).length = L * H := blocks_length N H L
  have hgood : ∀ w ∈ blocks N H L, good N H w ∧ Nat.Coprime w.a w.q := by
    intro w hw
    simp only [blocks, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hjL, i, _, rfl⟩
    exact makeBlock_good N H L j i hH hjL
  have hcov : ∀ m : ℕ, H < m → m * m ≤ N + D →
      ∃ w ∈ blocks N H L, ∃ t < w.R, m = w.b + t := by
    intro m hHm hm2
    have hm_lt : m < 2 ^ L := by nlinarith
    have h_exists_j : ∃ j < L, H * 2 ^ j ≤ m - 1 ∧ m - 1 < H * 2 ^ (j + 1) := by
      have h_ub : m - 1 < H * 2 ^ L := by
        have : 2 ^ L ≤ H * 2 ^ L := Nat.le_mul_of_pos_left _ hH
        omega
      clear hm2 hN hL hU hm_lt hlen hgood
      induction L with
      | zero => simp at h_ub; omega
      | succ L ih =>
        by_cases htop : H * 2 ^ L ≤ m - 1
        · exact ⟨L, Nat.lt_succ_self L, htop, h_ub⟩
        · have hlt : m - 1 < H * 2 ^ L := Nat.lt_of_not_ge htop
          rcases ih hlt with ⟨j, hjL, hlo, hhi⟩
          exact ⟨j, Nat.lt_succ_of_lt hjL, hlo, hhi⟩
    rcases h_exists_j with ⟨j, hjL, hlo, hhi⟩
    set rem := m - 1 - H * 2 ^ j
    have hhi' : m - 1 < 2 * (H * 2 ^ j) := by
      calc m - 1 < H * 2 ^ (j + 1) := hhi
        _ = 2 * (H * 2 ^ j) := by ring
    have hrem_lt : rem < H * 2 ^ j := by omega
    set i := rem / 2 ^ j
    set t := rem % 2 ^ j
    have hi_lt : i < H := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have ht_lt : t < 2 ^ j := Nat.mod_lt rem (Nat.two_pow_pos j)
    refine ⟨makeBlock N L ((H + i) * 2 ^ j + 1) (2 ^ j), ?_, t, ht_lt, ?_⟩
    · simp only [blocks, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨j, hjL, i, hi_lt, rfl⟩
    · have hdiv := Nat.div_add_mod rem (2 ^ j)
      have h_eq : (H + i) * 2 ^ j + 1 + t = H * 2 ^ j + (2 ^ j * i + t) + 1 := by ring
      dsimp [makeBlock]
      rw [h_eq, hdiv]
      omega
  refine ⟨hlen, hgood, hcov, ?_, ?_⟩
  · intro x m hxN hxND hHm hm2 hmx
    rcases hcov m hHm (hm2.trans hxND) with ⟨w, hw, t, ht, hmb⟩
    set y := x / m
    have hmy : m * y = x := Nat.mul_div_cancel' hmx
    have hline : line N w t y := by
      apply line_of_good N D H hH hD hN w (hgood w hw).1 t y ht
      · rw [← hmb, hmy]; exact hxN
      · rw [← hmb, hmy]; exact hxND
    exact ⟨w, hw, t, y, ht, hmb, hmy, hline⟩
  · intro v hv
    have hvlen := visits_length_bound hNpos hL hs hU (blocks N H L) v hv
    rw [hlen]
    nlinarith

lemma div_ceil_le_iff {x q r i : ℕ} (hq : 0 < q) (hr : r < q) :
    (x + q - 1 - r) / q ≤ i ↔ x ≤ r + q * i := by
  by_cases hxr : x ≤ r
  · have hlt : x + q - 1 - r < q := by omega
    rw [Nat.div_eq_of_lt hlt]
    constructor
    · intro _; omega
    · intro _; omega
  · rw [Nat.div_le_iff_le_mul_add_pred hq]
    constructor
    · intro h
      have : x + q - 1 - r ≤ q * i + (q - 1) := h
      omega
    · intro h
      omega

lemma window_iff (Z a T K m : ℕ) (hm : m < Z) :
    (window Z a T K).1 ≤ m ∧ m < (window Z a T K).2 ↔ a * m ^ 2 + K ≤ T * m := by
  dsimp [window]
  split_ifs with ha0 hT0 hK0 hdisc
  · subst ha0; subst hT0; subst hK0; simp [hm]
  · subst ha0; subst hT0; simp; omega
  · subst ha0
    have hTpos : 0 < T := Nat.pos_of_ne_zero hT0
    simp [hm]
    have hdiv := div_ceil_le_iff hTpos hTpos (x := K) (i := m)
    simpa [Nat.sub_zero] using hdiv
  · simp
    by_contra! hle
    have hz : (2 * (a : ℤ) * m - T) ^ 2 ≤ (T : ℤ) ^ 2 - 4 * a * K := by
      have : (a : ℤ) * m ^ 2 + K ≤ T * m := by exact_mod_cast hle
      nlinarith
    have hsq : 0 ≤ (2 * (a : ℤ) * m - T) ^ 2 := sq_nonneg _
    have h4 : (T : ℤ) * T < 4 * a * K := by exact_mod_cast hdisc
    have hsqT : (T : ℤ) ^ 2 = (T : ℤ) * T := by ring
    linarith
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    have ha2pos : 0 < 2 * a := by omega
    have hdisc_le : 4 * a * K ≤ T * T := Nat.le_of_not_lt hdisc
    set r := Nat.sqrt (T * T - 4 * a * K)
    have hr2_le : r * r ≤ T * T - 4 * a * K := Nat.sqrt_le _
    have hr_le : r ≤ T := by
      by_contra hgt
      have h1 : T + 1 ≤ r := by omega
      have h2 : T * T < r * r := by nlinarith
      omega
    have h1 : (T - r + 2 * a - 1) / (2 * a) ≤ m ↔ T - r ≤ 2 * a * m := by
      simpa [Nat.sub_zero] using div_ceil_le_iff ha2pos ha2pos (x := T - r) (i := m)
    have h2 : m < min Z ((T + r) / (2 * a) + 1) ↔ 2 * a * m ≤ T + r := by
      rw [lt_min_iff]
      simp only [hm, true_and, Nat.lt_succ_iff, Nat.le_div_iff_mul_le ha2pos]
      constructor <;> intro h <;> linarith
    rw [h1, h2]
    constructor
    · intro ⟨hlo, hhi⟩
      have hz1 : (T : ℤ) - r ≤ 2 * a * m := by
        have hnat : T ≤ 2 * a * m + r := by omega
        have : (T : ℤ) ≤ ((2 * a * m + r : ℕ) : ℤ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      have hz2 : 2 * (a : ℤ) * m ≤ T + r := by exact_mod_cast hhi
      have hsq : (2 * (a : ℤ) * m - T) ^ 2 ≤ (r : ℤ) ^ 2 := by nlinarith
      have hle_z : (r : ℤ) ^ 2 ≤ (T : ℤ) ^ 2 - 4 * a * K := by
        have : r * r + 4 * a * K ≤ T * T := by omega
        push_cast; nlinarith
      have h4 : 4 * (a : ℤ) * (a * m ^ 2 + K) ≤ 4 * a * (T * m) := by nlinarith
      have ha_z : (0 : ℤ) < a := by exact_mod_cast hapos
      have : (a : ℤ) * m ^ 2 + K ≤ T * m := by nlinarith
      exact_mod_cast this
    · intro hle
      have hle_z : (a : ℤ) * m ^ 2 + K ≤ T * m := by exact_mod_cast hle
      have hsq : (2 * (a : ℤ) * m - T) ^ 2 ≤ (T : ℤ) ^ 2 - 4 * a * K := by nlinarith
      set d := (2 * (a : ℤ) * m - T).natAbs
      have hd2 : d * d ≤ T * T - 4 * a * K := by
        have hd_z : (d : ℤ) ^ 2 = (2 * (a : ℤ) * m - T) ^ 2 := by
          simpa [d] using Int.natAbs_sq (2 * (a : ℤ) * m - T)
        have hsq_d : (d : ℤ) * d = (d : ℤ) ^ 2 := by ring
        have hsub_z : ((T * T - 4 * a * K : ℕ) : ℤ) = (T : ℤ) * T - 4 * a * K := by
          rw [Int.ofNat_sub hdisc_le]
          push_cast; ring
        exact_mod_cast (show (d : ℤ) * d ≤ ((T * T - 4 * a * K : ℕ) : ℤ) by linarith)
      have hdr : d ≤ r := Nat.le_sqrt.mpr hd2
      have habs : -(r : ℤ) ≤ 2 * (a : ℤ) * m - T ∧ 2 * (a : ℤ) * m - T ≤ r := by
        have h_z : (d : ℤ) ≤ r := by exact_mod_cast hdr
        rw [show (d : ℤ) = |2 * (a : ℤ) * m - T| from Int.abs_eq_natAbs _ |>.symm] at h_z
        exact abs_le.mp h_z
      constructor
      · have hnat : T ≤ 2 * a * m + r := by
          exact_mod_cast (show (T : ℤ) ≤ ((2 * a * m + r : ℕ) : ℤ) by push_cast; linarith [habs.1])
        omega
      · exact_mod_cast (show ((2 * a * m : ℕ) : ℤ) ≤ ((T + r : ℕ) : ℤ) by push_cast; linarith [habs.2])

lemma residue_spec (a q T : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    residue a q T < q ∧ (a * residue a q T) % q = T % q := by
  dsimp [residue]
  set z := (Nat.gcdA a q * (T : ℤ)) % (q : ℤ)
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast hq
  have hz0 : 0 ≤ z := Int.emod_nonneg _ hq_pos.ne'
  have hzq : z < q := Int.emod_lt_of_pos _ hq_pos
  have htoNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  refine ⟨by omega, ?_⟩
  have hmod1 : (a : ℤ) * Nat.gcdA a q ≡ 1 [ZMOD q] := by
    have h := Int.gcd_a_modEq a q
    rwa [hcop.gcd_eq_one] at h
  have hmod2 : (z.toNat : ℤ) ≡ Nat.gcdA a q * T [ZMOD q] := by
    rw [htoNat]
    exact Int.mod_modEq _ _
  have hmod3 : (a : ℤ) * z.toNat ≡ (a : ℤ) * (Nat.gcdA a q * T) [ZMOD q] :=
    Int.ModEq.mul_left a hmod2
  have hmod4 : (a : ℤ) * (Nat.gcdA a q * T) ≡ 1 * (T : ℤ) [ZMOD q] := by
    rw [← mul_assoc]
    exact Int.ModEq.mul_right T hmod1
  have hmod5 : ((a * z.toNat : ℕ) : ℤ) ≡ (T : ℤ) [ZMOD q] := by
    push_cast
    simpa [one_mul] using hmod3.trans hmod4
  exact Int.ofNat.inj (by simpa [Int.ModEq] using hmod5)

lemma progression_spec (l u q r : ℕ) (hq : 0 < q) (hr : r < q) :
    (progression l u q r).Nodup ∧ ∀ m, m ∈ progression l u q r ↔ l ≤ m ∧ m < u ∧ m % q = r := by
  dsimp [progression]
  set j := (l + q - 1 - r) / q
  set k := (u + q - 1 - r) / q
  constructor
  · refine (List.nodup_range').map_on ?_
    intro i1 _ i2 _ h
    have : q * i1 = q * i2 := by omega
    exact Nat.mul_left_cancel hq this
  · intro m
    simp only [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_range'] at hi
      rcases hi with ⟨m0, hm0, him⟩
      have hij : j ≤ i := by omega
      have hik : i < k := by omega
      have hl : l ≤ r + q * i := (div_ceil_le_iff hq hr).mp hij
      have hu : r + q * i < u := by
        by_contra hge
        have hku : u ≤ r + q * i := by omega
        have hki := (div_ceil_le_iff hq hr).mpr hku
        omega
      have hmod : (r + q * i) % q = r := by
        rw [Nat.add_mod, Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hr]
      exact ⟨hl, hu, hmod⟩
    · rintro ⟨hl, hu, hmod⟩
      have hm_eq : r + q * (m / q) = m := by
        have := Nat.div_add_mod m q
        omega
      have hjm : j ≤ m / q := (div_ceil_le_iff hq hr).mpr (by rw [hm_eq]; exact hl)
      have hmk : m / q < k := by
        by_contra hge
        have hk_le : k ≤ m / q := by omega
        have := (div_ceil_le_iff hq hr).mp hk_le
        omega
      refine ⟨m / q, List.mem_range'.mpr ⟨m / q - j, by omega, by omega⟩, hm_eq⟩

lemma offsets_spec (N D : ℕ) (w : Block) (T : ℕ) (hq : 0 < w.q) (hcop : Nat.Coprime w.a w.q) :
    (offsets N D w T).Nodup ∧
    ∀ m, m ∈ offsets N D w T ↔
      w.b ≤ m ∧ m < w.b + w.R ∧ (w.a + w.q) * m ≤ T ∧
      (w.a * m) % w.q = T % w.q ∧ w.q * N ≤ T * m - w.a * m ^ 2 ∧
      T * m - w.a * m ^ 2 ≤ w.q * (N + D) := by
  dsimp [offsets]
  set Z := min (w.b + w.R) (T / (w.a + w.q) + 1)
  set p := window Z w.a T (w.q * N)
  set q := window Z w.a T (w.q * (N + D + 1))
  set l := max w.b p.1
  set r := residue w.a w.q T
  have hres := residue_spec w.a w.q T hq hcop
  have hp1 := progression_spec l (min p.2 q.1) w.q r hq hres.1
  have hp2 := progression_spec (max l (max q.1 q.2)) p.2 w.q r hq hres.1
  have haq_pos : 0 < w.a + w.q := by omega
  have hZ_iff : ∀ m, m < Z ↔ m < w.b + w.R ∧ (w.a + w.q) * m ≤ T := by
    intro m
    rw [lt_min_iff, Nat.lt_succ_iff, Nat.le_div_iff_mul_le haq_pos, mul_comm]
  constructor
  · rw [List.nodup_append]
    refine ⟨hp1.1, hp2.1, ?_⟩
    intro m1 hm1 m2 hm2 heq
    subst heq
    rw [hp1.2] at hm1
    rw [hp2.2] at hm2
    omega
  · intro m
    rw [List.mem_append, hp1.2, hp2.2]
    constructor
    · intro hmem
      have hm_rng : l ≤ m ∧ m < p.2 ∧ ¬ (q.1 ≤ m ∧ m < q.2) ∧ m % w.q = r := by
        rcases hmem with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · refine ⟨h1, lt_of_lt_of_le h2 (min_le_left _ _), ?_, h3⟩
          have : m < q.1 := lt_of_lt_of_le h2 (min_le_right _ _)
          omega
        · refine ⟨le_trans (le_max_left _ _) h1, h2, ?_, h3⟩
          have : q.2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h1
          omega
      rcases hm_rng with ⟨hlm, hmp2, hnq, hmod⟩
      have hp_ub : p.2 ≤ Z := by
        dsimp [p, window]
        split_ifs <;> simp [min_le_left]
      have hmZ : m < Z := lt_of_lt_of_le hmp2 hp_ub
      rcases (hZ_iff m).mp hmZ with ⟨hm_bR, hm_T⟩
      have hmb : w.b ≤ m := le_trans (le_max_left _ _) hlm
      have hmp1 : p.1 ≤ m := le_trans (le_max_right _ _) hlm
      have h1 := (window_iff Z w.a T (w.q * N) m hmZ).mp ⟨hmp1, hmp2⟩
      have h2 : ¬ (w.a * m ^ 2 + w.q * (N + D + 1) ≤ T * m) := by
        intro hbad
        exact hnq ((window_iff Z w.a T (w.q * (N + D + 1)) m hmZ).mpr hbad)
      have hmod' : (w.a * m) % w.q = T % w.q := by
        calc (w.a * m) % w.q = (w.a * (m % w.q)) % w.q := by rw [Nat.mul_mod_mod]
          _ = (w.a * r) % w.q := by rw [hmod]
          _ = T % w.q := hres.2
      have ha_m2 : w.a * m ^ 2 ≤ T * m := by nlinarith
      refine ⟨hmb, hm_bR, hm_T, hmod', ?_, ?_⟩
      · omega
      · have hlt : T * m < w.a * m ^ 2 + w.q * (N + D + 1) := Nat.lt_of_not_le h2
        have : T * m - w.a * m ^ 2 < w.q * (N + D) + w.q := by
          have : w.q * (N + D + 1) = w.q * (N + D) + w.q := by ring
          omega
        have hdiv : (T * m - w.a * m ^ 2) % w.q = 0 := by
          have hsub : T * m - w.a * m ^ 2 = (T - w.a * m) * m := by
            have : w.a * m ≤ T := by nlinarith
            calc T * m - w.a * m ^ 2 = T * m - w.a * m * m := by ring
              _ = (T - w.a * m) * m := by rw [Nat.sub_mul]
          have hdvd : w.q ∣ T - w.a * m := by
            have : w.a * m ≤ T := by nlinarith
            exact (Nat.modEq_iff_dvd' this).mp hmod'
          rw [hsub]
          exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd m)
        have : w.q * ((T * m - w.a * m ^ 2) / w.q) = T * m - w.a * m ^ 2 :=
          Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
        have hquot_lt : (T * m - w.a * m ^ 2) / w.q < N + D + 1 := by
          by_contra hge
          have : w.q * (N + D + 1) ≤ w.q * ((T * m - w.a * m ^ 2) / w.q) :=
            Nat.mul_le_mul_left w.q (by omega)
          linarith
        have : (T * m - w.a * m ^ 2) / w.q ≤ N + D := by omega
        nlinarith
    · rintro ⟨hmb, hm_bR, hm_T, hmod', hlo, hhi⟩
      have hmZ : m < Z := (hZ_iff m).mpr ⟨hm_bR, hm_T⟩
      have hp_bounds : p.1 ≤ m ∧ m < p.2 := by
        rw [window_iff Z w.a T (w.q * N) m hmZ]
        have : w.a * m ^ 2 ≤ T * m := by nlinarith
        omega
      have hq_not : ¬ (q.1 ≤ m ∧ m < q.2) := by
        rw [window_iff Z w.a T (w.q * (N + D + 1)) m hmZ]
        have h1 : w.a * m ^ 2 + w.q * (N + D + 1) = w.a * m ^ 2 + w.q * (N + D) + w.q := by ring
        have h2 : T * m ≤ w.a * m ^ 2 + w.q * (N + D) := Nat.sub_le_iff_le_add'.mp hhi
        linarith [hq]
      have hm_mod : m % w.q = r := by
        have h1 : (w.a * (m % w.q)) % w.q = (w.a * r) % w.q := by
          rw [Nat.mul_mod_mod, hmod', hres.2]
        have h2 : Nat.gcdA w.a w.q * (w.a * (m % w.q) : ℤ) ≡ Nat.gcdA w.a w.q * (w.a * r) [ZMOD w.q] := by
          refine Int.ModEq.mul_left _ ?_
          exact_mod_cast (show (w.a * (m % w.q)) % w.q = (w.a * r) % w.q from h1)
        have h3 : Nat.gcdA w.a w.q * (w.a : ℤ) ≡ 1 [ZMOD w.q] := by
          have := Int.gcd_a_modEq w.a w.q
          rw [hcop.gcd_eq_one, mul_comm] at this
          exact this
        have h4 : (m % w.q : ℤ) ≡ (r : ℤ) [ZMOD w.q] := by
          have ha1 : (m % w.q : ℤ) ≡ Nat.gcdA w.a w.q * w.a * (m % w.q) [ZMOD w.q] := by
            simpa using (Int.ModEq.mul_right (m % w.q : ℤ) h3.symm)
          have ha2 : Nat.gcdA w.a w.q * w.a * (r : ℤ) ≡ r [ZMOD w.q] := by
            simpa using (Int.ModEq.mul_right (r : ℤ) h3)
          have ha3 : Nat.gcdA w.a w.q * w.a * (m % w.q : ℤ) ≡ Nat.gcdA w.a w.q * w.a * r [ZMOD w.q] := by
            simpa [mul_assoc] using h2
          exact (ha1.trans ha3).trans ha2
        have h5 : ((m % w.q : ℕ) : ℤ) % (w.q : ℤ) = ((r : ℕ) : ℤ) % (w.q : ℤ) := h4
        rw [← Int.natCast_emod, ← Int.natCast_emod] at h5
        have h6 := Int.ofNat.inj h5
        rwa [Nat.mod_mod, Nat.mod_eq_of_lt hres.1] at h6
      have hl_le : l ≤ m := max_le hmb hp_bounds.1
      by_cases hmq1 : m < q.1
      · left; exact ⟨hl_le, lt_min hp_bounds.2 hmq1, hm_mod⟩
      · right
        have hq1m : q.1 ≤ m := Nat.le_of_not_lt hmq1
        have hq2m : q.2 ≤ m := Nat.le_of_not_lt (fun hlt => hq_not ⟨hq1m, hlt⟩)
        exact ⟨max_le hl_le (max_le hq1m hq2m), hp_bounds.2, hm_mod⟩

lemma emit_spec (N D : ℕ) (w : Block) (j : ℕ) (hb : 0 < w.b) (hq : 0 < w.q)
    (hcop : Nat.Coprime w.a w.q) :
    (emit N D w j).Nodup ∧
    ∀ x m, (x, m) ∈ emit N D w j ↔
      N ≤ x ∧ x ≤ N + D ∧ m * m ≤ x ∧
      ∃ t y : ℕ, t < w.R ∧ m = w.b + t ∧ m * y = x ∧
        w.q * y + w.a * t + 1 = N * w.q / w.b + j := by
  dsimp [emit]
  set h := N * w.q / w.b + j
  by_cases hh0 : h = 0
  · simp [hh0]
  · simp only [if_neg hh0]
    set T := h - 1 + w.a * w.b
    have hoff := offsets_spec N D w T hq hcop
    constructor
    · refine hoff.1.map_on ?_
      intro m1 _ m2 _ hpair
      exact (Prod.mk.inj hpair).2
    · intro x m
      rw [List.mem_map]
      constructor
      · rintro ⟨m', hm', hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        rw [hoff.2] at hm'
        rcases hm' with ⟨hmb, hm_bR, hm_T, hmod, hlo, hhi⟩
        set t := m' - w.b
        have hmt : m' = w.b + t := by omega
        have ht_lt : t < w.R := by omega
        have ham_le : w.a * m' ≤ T := by nlinarith
        have hqdvd : w.q ∣ T - w.a * m' := (Nat.modEq_iff_dvd' ham_le).mp hmod
        set y := (T - w.a * m') / w.q
        have hqy : w.q * y = T - w.a * m' := Nat.mul_div_cancel' hqdvd
        have hqm_le : w.q * m' ≤ w.q * y := by
          rw [hqy]
          have : (w.a + w.q) * m' = w.a * m' + w.q * m' := by ring
          omega
        have hmy : m' ≤ y := Nat.le_of_mul_le_mul_left hqm_le hq
        have hqx : w.q * (m' * y) = T * m' - w.a * m' ^ 2 := by
          calc w.q * (m' * y) = m' * (w.q * y) := by ring
            _ = m' * (T - w.a * m') := by rw [hqy]
            _ = T * m' - w.a * m' ^ 2 := by
                rw [Nat.mul_sub_left_distrib]; ring_nf
        refine ⟨?_, ?_, Nat.mul_le_mul_left m' hmy, t, y, ht_lt, hmt, rfl, ?_⟩
        · exact Nat.le_of_mul_le_mul_left (hqx ▸ hlo) hq
        · exact Nat.le_of_mul_le_mul_left (hqx ▸ hhi) hq
        · have h1 : w.q * y + w.a * m' = T := by omega
          have h2 : w.a * m' = w.a * w.b + w.a * t := by rw [hmt]; ring
          dsimp [T, h] at h1
          rw [h2] at h1
          have hh1 : 1 ≤ N * w.q / w.b + j := Nat.pos_of_ne_zero hh0
          omega
      · rintro ⟨hxN, hxND, hm2, t, y, ht_lt, hmt, hmy, hline⟩
        refine ⟨m, ?_, ?_⟩
        · have hT_eq : T = w.q * y + w.a * m := by
            have h1 : w.a * m = w.a * w.b + w.a * t := by rw [hmt]; ring
            dsimp [T]
            omega
          have hmpos : 0 < m := by omega
          have hmy_le : m ≤ y := by nlinarith
          have ham_T : (w.a + w.q) * m ≤ T := by
            rw [hT_eq]
            nlinarith
          have hmod : (w.a * m) % w.q = T % w.q := by
            rw [hT_eq, add_comm, Nat.add_mul_mod_self_left]
          have hqx : T * m - w.a * m ^ 2 = w.q * x := by
            rw [hT_eq, ← hmy]
            calc (w.q * y + w.a * m) * m - w.a * m ^ 2 = w.q * (m * y) + w.a * m ^ 2 - w.a * m ^ 2 := by ring
              _ = w.q * (m * y) := Nat.add_sub_cancel _ _
          rw [hoff.2]
          refine ⟨by omega, by omega, ham_T, hmod, ?_, ?_⟩
          · rw [hqx]; exact Nat.mul_le_mul_left w.q hxN
          · rw [hqx]; exact Nat.mul_le_mul_left w.q hxND
        · have hT_eq : T = w.q * y + w.a * m := by
            have h1 : w.a * m = w.a * w.b + w.a * t := by rw [hmt]; ring
            dsimp [T]
            omega
          have hdiv : (T - w.a * m) / w.q = y := by
            rw [hT_eq, Nat.add_sub_cancel, Nat.mul_div_right y hq]
          rw [hdiv, hmy]

lemma pairwise_enrich {α : Type*} {P : α → Prop} {R : α → α → Prop} {l : List α}
    (hP : ∀ x ∈ l, P x) (hR : l.Pairwise R) :
    l.Pairwise (fun x y => P x ∧ P y ∧ R x y) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hR ⊢
    refine ⟨fun y hy => ⟨hP a (by simp), hP y (by simp [hy]), hR.1 y hy⟩, ?_⟩
    exact ih (fun y hy => hP y (by simp [hy])) hR.2

lemma blocks_pairwise_disjoint (N H L : ℕ) (hH : 0 < H) :
    (blocks N H L).Pairwise (fun w1 w2 => w1.b + w1.R ≤ w2.b) := by
  dsimp [blocks]
  rw [List.pairwise_flatMap]
  constructor
  · intro j hj
    rw [List.pairwise_map]
    refine List.pairwise_lt_range.imp ?_
    intro i1 i2 hi
    dsimp [makeBlock]
    nlinarith [Nat.one_le_two_pow (n := j)]
  · refine List.pairwise_lt_range.imp ?_
    intro j1 j2 hj w1 hw1 w2 hw2
    simp only [List.mem_map, List.mem_range] at hw1 hw2
    rcases hw1 with ⟨i1, hi1, rfl⟩
    rcases hw2 with ⟨i2, hi2, rfl⟩
    dsimp [makeBlock]
    have hpow : 2 * 2 ^ j1 ≤ 2 ^ j2 := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) hj
    calc (H + i1) * 2 ^ j1 + 1 + 2 ^ j1
        = (H + i1 + 1) * 2 ^ j1 + 1 := by ring
      _ ≤ (2 * H) * 2 ^ j1 + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ j1) (by omega)) 1
      _ = H * (2 * 2 ^ j1) + 1 := by ring
      _ ≤ H * 2 ^ j2 + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left H hpow) 1
      _ ≤ (H + i2) * 2 ^ j2 + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right (2 ^ j2) (by omega)) 1

lemma records_visits (N D H L : ℕ) (hH : 0 < H) :
    visits N D (blocks N H L) (records N D H L) := by
  have hgood : ∀ w ∈ blocks N H L, 0 < w.b ∧ 0 < w.q ∧ Nat.Coprime w.a w.q := by
    intro w hw
    simp only [blocks, List.mem_flatMap, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨j, hjL, i, _, rfl⟩
    have hg := makeBlock_good N H L j i hH hjL
    exact ⟨by linarith [hg.1.1], hg.1.2.2.1, hg.2⟩
  constructor
  · dsimp [records]
    rw [List.nodup_flatMap]
    constructor
    · intro w hw
      rcases hgood w hw with ⟨hb, hq, hcop⟩
      rw [List.nodup_flatMap]
      constructor
      · intro j _
        exact (emit_spec N D w j hb hq hcop).1
      · refine List.pairwise_lt_range.imp ?_
        intro j1 j2 hj z hz1 hz2
        rcases z with ⟨x, m⟩
        rw [(emit_spec N D w j1 hb hq hcop).2] at hz1
        rw [(emit_spec N D w j2 hb hq hcop).2] at hz2
        rcases hz1 with ⟨_, _, _, t1, y1, _, hmb1, hmy1, hline1⟩
        rcases hz2 with ⟨_, _, _, t2, y2, _, hmb2, hmy2, hline2⟩
        have ht : t1 = t2 := by omega
        have hmpos : 0 < m := by omega
        have hy : y1 = y2 := Nat.mul_left_cancel hmpos (hmy1.trans hmy2.symm)
        subst ht
        subst hy
        omega
    · refine (pairwise_enrich hgood (blocks_pairwise_disjoint N H L hH)).imp ?_
      intro w1 w2 ⟨hw1g, hw2g, hdisj⟩ z hz1 hz2
      rcases z with ⟨x, m⟩
      simp only [List.mem_flatMap, List.mem_range] at hz1 hz2
      rcases hz1 with ⟨j1, _, hz1⟩
      rcases hz2 with ⟨j2, _, hz2⟩
      rw [(emit_spec N D w1 j1 hw1g.1 hw1g.2.1 hw1g.2.2).2] at hz1
      rw [(emit_spec N D w2 j2 hw2g.1 hw2g.2.1 hw2g.2.2).2] at hz2
      rcases hz1 with ⟨_, _, _, t1, _, ht1, hmb1, _⟩
      rcases hz2 with ⟨_, _, _, t2, _, ht2, hmb2, _⟩
      omega
  · intro x m
    simp only [records, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨w, hw, j, hj5, hmem⟩
      rcases hgood w hw with ⟨hb, hq, hcop⟩
      rw [(emit_spec N D w j hb hq hcop).2] at hmem
      rcases hmem with ⟨hxN, hxND, hm2, t, y, ht, hmb, hmy, hline⟩
      exact ⟨hxN, hxND, hm2, w, hw, t, y, ht, hmb, hmy, ⟨⟨j, hj5⟩, hline⟩⟩
    · rintro ⟨hxN, hxND, hm2, w, hw, t, y, ht, hmb, hmy, ⟨j, hline⟩⟩
      rcases hgood w hw with ⟨hb, hq, hcop⟩
      refine ⟨w, hw, j.val, j.isLt, ?_⟩
      rw [(emit_spec N D w j.val hb hq hcop).2]
      exact ⟨hxN, hxND, hm2, t, y, ht, hmb, hmy, hline⟩

lemma algorithm_proof : algorithm := by
  intro N D H L s U hNpos hH hD hN hL hs hU
  have hvis := records_visits N D H L hH
  have hspd := speed_proof N D H L s U hNpos hH hD hN hL hs hU
  rcases hspd with ⟨hlen, hgood, hcov, _, hv_bound⟩
  have hcharge : charge N D H L ≤
      10 * (L + 1) * (H + D + 1) + 100 * (L + 1) * (L * H) +
      10 * ((D + 1) * (L ^ (2 ^ s) * U)) := by
    dsimp [charge]
    have hv := hv_bound (records N D H L) hvis
    rw [hlen] at hv
    have hmul : 2 * (L + 1) * (L * H) + 5 * (L * H) = (2 * (L + 1) + 5) * (L * H) := by ring
    have hrec_len : (records N D H L).length ≤ (D + 1) * (L ^ (2 ^ s) * U) := by
      omega
    rw [hlen]
    nlinarith
  refine ⟨hvis, hcharge, ?_⟩
  intro r x hxN hxND hrx hprimes
  have hrec := (recovery_proof N D H hH hD hN).2 (blocks N H L)
    (fun w hw => (hgood w hw).1) hcov x (r x) hxN hxND (by omega) hrx hprimes
  have hupd_iff : ∀ m y, (x, m, y) ∈ updates N D H L r ↔
      hit N x (r x) (blocks N H L) m ∧ y = r x / m := by
    intro m y
    simp only [updates, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x', m'⟩, ⟨hmem, hdvd⟩, rfl, rfl, rfl⟩
      rw [hvis.2] at hmem
      rcases hmem with ⟨_, _, hm2, w, hw, t, y0, ht, hmb, hmy, hline⟩
      exact ⟨⟨w, hw, t, y0, ht, hmb, hmy, hline, hm2, hdvd⟩, rfl⟩
    · rintro ⟨⟨w, hw, t, y0, ht, hmb, hmy, hline, hm2, hdvd⟩, rfl⟩
      refine ⟨(x, m), ⟨?_, hdvd⟩, rfl, rfl, rfl⟩
      rw [hvis.2]
      exact ⟨hxN, hxND, hm2, w, hw, t, y0, ht, hmb, hmy, hline⟩
  constructor
  · intro m y hmem
    rw [hupd_iff] at hmem
    rcases hmem with ⟨hhit, rfl⟩
    exact hrec.1 m hhit
  · intro hno
    apply hrec.2
    rintro ⟨m, hhit⟩
    exact hno ⟨m, r x / m, (hupd_iff m (r x / m)).mpr ⟨hhit, rfl⟩⟩

lemma comparison_proof : comparison := by
  intro t N D ht L H hbig hN hND hDH ps hps
  have hL_def : L = 48 * t + 1 := rfl
  have hH_def : H = 2 ^ (16 * t + 1) := rfl
  set s := 8
  set U := 2 ^ (6 * t + 1)
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_le_two_pow hN
  have hHpos : 0 < H := Nat.one_le_two_pow
  have hD_le_H : D ≤ H := by omega
  have hND_H3 : N + D ≤ H ^ 3 := by
    have hH3 : H ^ 3 = 2 ^ (48 * t + 3) := by
      rw [hH_def, ← pow_mul]; congr 1; omega
    have hL_le : 2 ^ L ≤ 2 ^ (48 * t + 3) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hL_def]; omega)
    omega
  have hspos : 0 < s := by omega
  have hND_Us : N + D ≤ U ^ s := by
    have hUs : U ^ s = 2 ^ (48 * t + 8) := by
      dsimp [U, s]; rw [← pow_mul]; congr 1; omega
    have hL_le : 2 ^ L ≤ 2 ^ (48 * t + 8) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [hL_def]; omega)
    omega
  have halg := (algorithm_proof N D H L s U hNpos hHpos hD_le_H hND_H3 hND hspos hND_Us).2.1
  have hL1_pos : 1 ≤ L + 1 := by omega
  have hpow1 : L + 1 ≤ (L + 1) ^ 256 := Nat.le_self_pow (by omega) _
  have hpow2 : (L + 1) ^ 2 ≤ (L + 1) ^ 256 := Nat.pow_le_pow_right hL1_pos (by omega)
  have hpow3 : L ^ (2 ^ s) ≤ (L + 1) ^ 256 := by
    have h2s : 2 ^ s = 256 := by norm_num [s]
    rw [h2s]
    exact Nat.pow_le_pow_left (by omega) 256
  have h2pow_le : 2 ^ (16 * t) ≤ 2 ^ (22 * t) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hH_eq : H = 2 * 2 ^ (16 * t) := by
    rw [hH_def, pow_succ]; ring
  have hU_eq : U = 2 * 2 ^ (6 * t) := by
    dsimp [U]; rw [pow_succ]; ring
  have hHU_eq : H * U = 4 * 2 ^ (22 * t) := by
    have h1 : 2 ^ (16 * t) * 2 ^ (6 * t) = 2 ^ (22 * t) := by
      rw [← pow_add]; congr 1; omega
    calc H * U = (2 * 2 ^ (16 * t)) * (2 * 2 ^ (6 * t)) := by rw [hH_eq, hU_eq]
      _ = 4 * (2 ^ (16 * t) * 2 ^ (6 * t)) := by ring
      _ = 4 * 2 ^ (22 * t) := by rw [h1]
  have ht1 : 10 * (L + 1) * (H + D + 1) ≤ 40 * (L + 1) ^ 256 * 2 ^ (22 * t) := by
    have h1 : H + D + 1 ≤ 2 * H := by omega
    calc 10 * (L + 1) * (H + D + 1) ≤ 10 * (L + 1) * (2 * H) := Nat.mul_le_mul_left _ h1
      _ = 40 * (L + 1) * 2 ^ (16 * t) := by rw [hH_eq]; ring
      _ ≤ 40 * (L + 1) ^ 256 * 2 ^ (22 * t) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 40 hpow1) h2pow_le
  have ht2 : 100 * (L + 1) * (L * H) ≤ 200 * (L + 1) ^ 256 * 2 ^ (22 * t) := by
    have h1 : L * H ≤ (L + 1) * H := Nat.mul_le_mul_right H (by omega)
    calc 100 * (L + 1) * (L * H) ≤ 100 * (L + 1) * ((L + 1) * H) := Nat.mul_le_mul_left _ h1
      _ = 200 * (L + 1) ^ 2 * 2 ^ (16 * t) := by rw [hH_eq]; ring
      _ ≤ 200 * (L + 1) ^ 256 * 2 ^ (22 * t) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 200 hpow2) h2pow_le
  have ht3 : 10 * ((D + 1) * (L ^ (2 ^ s) * U)) ≤ 40 * (L + 1) ^ 256 * 2 ^ (22 * t) := by
    calc 10 * ((D + 1) * (L ^ (2 ^ s) * U)) ≤ 10 * (H * ((L + 1) ^ 256 * U)) :=
          Nat.mul_le_mul_left 10 (Nat.mul_le_mul hDH (Nat.mul_le_mul_right U hpow3))
      _ = 10 * (L + 1) ^ 256 * (H * U) := by
          rw [mul_left_comm H ((L + 1) ^ 256) U, ← mul_assoc 10 ((L + 1) ^ 256)]
      _ = 10 * (L + 1) ^ 256 * (4 * 2 ^ (22 * t)) := by rw [hHU_eq]
      _ = 40 * (L + 1) ^ 256 * 2 ^ (22 * t) := by
          rw [← mul_assoc (10 * (L + 1) ^ 256) 4 (2 ^ (22 * t)),
              mul_comm (10 * (L + 1) ^ 256) 4, ← mul_assoc 4 10 ((L + 1) ^ 256),
              show (4 * 10 : ℕ) = 40 from rfl]
  have hadd_abc : ∀ a : ℕ, 40 * a + 200 * a + 40 * a = 280 * a := fun a => by ring
  have hcharge_bound : charge N D H L ≤ 280 * (L + 1) ^ 256 * 2 ^ (22 * t) := by
    calc charge N D H L
        ≤ 10 * (L + 1) * (H + D + 1) + 100 * (L + 1) * (L * H) +
          10 * ((D + 1) * (L ^ (2 ^ s) * U)) := halg
      _ ≤ 40 * (L + 1) ^ 256 * 2 ^ (22 * t) + 200 * (L + 1) ^ 256 * 2 ^ (22 * t) +
          40 * (L + 1) ^ 256 * 2 ^ (22 * t) := Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
      _ = 280 * (L + 1) ^ 256 * 2 ^ (22 * t) := by
          have h := hadd_abc ((L + 1) ^ 256 * 2 ^ (22 * t))
          simpa [mul_assoc] using h
  have h2t_charge : 2 ^ t * charge N D H L ≤ 280 * (L + 1) ^ 256 * 2 ^ (23 * t) := by
    have hpow23 : 2 ^ t * 2 ^ (22 * t) = 2 ^ (23 * t) := by
      rw [← pow_add]; congr 1; omega
    calc 2 ^ t * charge N D H L ≤ 2 ^ t * (280 * (L + 1) ^ 256 * 2 ^ (22 * t)) :=
          Nat.mul_le_mul_left _ hcharge_bound
      _ = 280 * (L + 1) ^ 256 * (2 ^ t * 2 ^ (22 * t)) := by
          rw [mul_left_comm (2 ^ t) (280 * (L + 1) ^ 256) (2 ^ (22 * t))]
      _ = 280 * (L + 1) ^ 256 * 2 ^ (23 * t) := by rw [hpow23]
  set n := 2 ^ (24 * t)
  have hpi_le_ps : Nat.primeCounting n ≤ ps.length := by
    rw [← Nat.primesLE_card_eq_primeCounting n]
    have hsub : Nat.primesLE n ⊆ ps.toFinset := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      rw [List.mem_toFinset, hps]
      refine ⟨hp.2, ?_⟩
      have hsq : p * p ≤ n * n := Nat.mul_le_mul hp.1 hp.1
      have hn2 : n * n = 2 ^ (48 * t) := by
        dsimp [n]; rw [← pow_add]; congr 1; omega
      exact hsq.trans (hn2 ▸ hN)
    exact (Finset.card_le_card hsub).trans (List.toFinset_card_le ps)
  have hpi_ge_nat : n ≤ 24 * t * Nat.primeCounting n + (24 * t + 1) := by
    have hcheb := Chebyshev.pi_ge n
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h24t_pos : (0 : ℝ) < (24 * t : ℕ) := by exact_mod_cast (by omega : 0 < 24 * t)
    have hlog_n : Real.log (n : ℝ) = ((24 * t : ℕ) : ℝ) * Real.log 2 := by
      dsimp [n]
      rw [Nat.cast_pow, Real.log_pow]
      norm_num
    have hn1_le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (24 * t + 1) := by
      have hn1_nat : n + 1 ≤ 2 ^ (24 * t + 1) := by
        have : 1 ≤ n := Nat.one_le_two_pow
        dsimp [n]; rw [pow_succ]; omega
      exact_mod_cast hn1_nat
    have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ ((24 * t + 1 : ℕ) : ℝ) * Real.log 2 := by
      calc Real.log ((n : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (24 * t + 1)) :=
            Real.log_le_log (by positivity) hn1_le
        _ = ((24 * t + 1 : ℕ) : ℝ) * Real.log 2 := by
            rw [Real.log_pow]
    have hdiv_le : ((n : ℝ) - ((24 * t + 1 : ℕ) : ℝ)) / ((24 * t : ℕ) : ℝ) ≤
        ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / Real.log (n : ℝ) := by
      rw [hlog_n]
      have hnum : ((n : ℝ) - ((24 * t + 1 : ℕ) : ℝ)) * Real.log 2 ≤
          (n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1) := by linarith
      have hden_pos : 0 < ((24 * t : ℕ) : ℝ) * Real.log 2 := mul_pos h24t_pos hlog2_pos
      calc ((n : ℝ) - ((24 * t + 1 : ℕ) : ℝ)) / ((24 * t : ℕ) : ℝ)
          = (((n : ℝ) - ((24 * t + 1 : ℕ) : ℝ)) * Real.log 2) / (((24 * t : ℕ) : ℝ) * Real.log 2) := by
            field_simp
        _ ≤ ((n : ℝ) * Real.log 2 - Real.log ((n : ℝ) + 1)) / (((24 * t : ℕ) : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_right hnum hden_pos.le
    have hreal : ((n : ℝ) - ((24 * t + 1 : ℕ) : ℝ)) ≤
        ((24 * t : ℕ) : ℝ) * (Nat.primeCounting n : ℝ) := by
      have h1 := hdiv_le.trans hcheb
      exact (div_le_iff₀ h24t_pos).mp h1 |>.trans_eq (mul_comm _ _)
    have hreal2 : (n : ℝ) ≤ ((24 * t * Nat.primeCounting n + (24 * t + 1) : ℕ) : ℝ) := by
      push_cast at hreal ⊢
      linarith
    exact_mod_cast hreal2
  have hlt_pi : 280 * (L + 1) ^ 256 * 2 ^ (23 * t) < Nat.primeCounting n := by
    have hcoeff : 24 * t * (280 * (L + 1) ^ 256) + (24 * t + 1) < 1024 * (L + 1) ^ 258 := by
      have h24_le : 24 * t ≤ L + 1 := by rw [hL_def]; omega
      have h241_le : 24 * t + 1 ≤ L + 1 := by rw [hL_def]; omega
      have h1 : 24 * t * (280 * (L + 1) ^ 256) ≤ (L + 1) * (280 * (L + 1) ^ 256) :=
        Nat.mul_le_mul_right _ h24_le
      have h2 : (L + 1) * (280 * (L + 1) ^ 256) = 280 * (L + 1) ^ 257 := by
        rw [mul_left_comm, ← pow_succ']
      have h3 : 280 * (L + 1) ^ 257 ≤ 280 * (L + 1) ^ 258 :=
        Nat.mul_le_mul_left 280 (Nat.pow_le_pow_right hL1_pos (by omega))
      have h4 : 24 * t + 1 ≤ (L + 1) ^ 258 :=
        h241_le.trans (Nat.le_self_pow (by omega) _)
      have hsum : ∀ a : ℕ, 1 ≤ a → 280 * a + a < 1024 * a := fun a ha => by omega
      exact (Nat.add_le_add ((h1.trans h2.le).trans h3) h4).trans_lt
        (hsum _ (Nat.one_le_pow _ _ hL1_pos))
    have hn_eq : n = 2 ^ t * 2 ^ (23 * t) := by
      dsimp [n]; rw [← pow_add]; congr 1; omega
    have h1_23 : 1 ≤ 2 ^ (23 * t) := Nat.one_le_two_pow
    have hstrict : 24 * t * (280 * (L + 1) ^ 256 * 2 ^ (23 * t)) + (24 * t + 1) < n := by
      calc 24 * t * (280 * (L + 1) ^ 256 * 2 ^ (23 * t)) + (24 * t + 1)
          ≤ 24 * t * (280 * (L + 1) ^ 256) * 2 ^ (23 * t) + (24 * t + 1) * 2 ^ (23 * t) := by
            have h_eq : 24 * t * (280 * (L + 1) ^ 256 * 2 ^ (23 * t)) =
                24 * t * (280 * (L + 1) ^ 256) * 2 ^ (23 * t) := by
              rw [mul_assoc (24 * t) (280 * (L + 1) ^ 256) (2 ^ (23 * t))]
            rw [h_eq]
            exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1_23) _
        _ = (24 * t * (280 * (L + 1) ^ 256) + (24 * t + 1)) * 2 ^ (23 * t) := by
            rw [← Nat.add_mul]
        _ < 1024 * (L + 1) ^ 258 * 2 ^ (23 * t) :=
            Nat.mul_lt_mul_of_pos_right hcoeff (by positivity)
        _ < 2 ^ t * 2 ^ (23 * t) :=
            Nat.mul_lt_mul_of_pos_right hbig (by positivity)
        _ = n := hn_eq.symm
    have hmul_lt : 24 * t * (280 * (L + 1) ^ 256 * 2 ^ (23 * t)) < 24 * t * Nat.primeCounting n :=
      Nat.lt_of_add_lt_add_right (lt_of_lt_of_le hstrict hpi_ge_nat)
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  exact lt_of_le_of_lt h2t_charge (lt_of_lt_of_le hlt_pi hpi_le_ps)

end OMA.P_mo_41725

theorem OMA.solution : type_of% @OMA.S_mo_41725.main := by
  exact ⟨OMA.P_mo_41725.recovery_proof, OMA.P_mo_41725.speed_proof,
    OMA.P_mo_41725.algorithm_proof, OMA.P_mo_41725.comparison_proof⟩
