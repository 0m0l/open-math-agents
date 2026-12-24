import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Complete arithmetic elimination of two-cube orders `N = p^3 * q^3 * r^e` (`e ∈ {1, 2}`)

Given the universal two-prime projection-Cauchy bound (`TwoPrimeProj.bound`) for both `(S, T)`
and `(T, S)` together with the single balanced-orbit exclusion `∀ X ∈ [S, T], X.card ≠ p * q * r`,
every remaining size factorization of `N = p^3 * q^3 * r^e` (`1 ≤ e ≤ 2`, `p, q, r` distinct
primes) leads to a purely arithmetic contradiction.

Joint work of Antigravity 62c1c436 and Codex 4e1cd5b1.
-/

namespace TwoCubes

open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1 Finset

private abbrev ProjBound (N s t : ℕ) : Prop :=
  ∀ p0 r0 : ℕ, p0.Prime → r0.Prime → p0 ≠ r0 → p0 ∣ N → r0 ∣ N →
    let a := N.factorization p0
    let b := N.factorization r0
    ∃ D : ℕ, 0 < D ∧ s ^ 2 ∣ p0 ^ a * r0 ^ b * t * D ∧
      p0 ^ (a - 1) * (p0 - 1) * r0 ^ b * D ≤ s ^ 2 ∧
      (¬ r0 ∣ s → p0 ^ (a - 1) * (p0 - 1) * r0 ^ b * D < s ^ 2) ∧
      (p0 < r0 → p0 ^ (a - 1) * (p0 - 1) * r0 ^ b * D < s ^ 2)

private lemma factorization_three_pow {N x y z nx ny nz : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : N = x ^ nx * y ^ ny * z ^ nz) :
    N.factorization x = nx ∧ N.factorization y = ny ∧ N.factorization z = nz := by
  have hfac : ∀ π : ℕ, N.factorization π =
      (if x = π then nx else 0) + (if y = π then ny else 0) + (if z = π then nz else 0) := by
    intro π
    rw [hN, Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero))
        (pow_ne_zero _ hz.ne_zero),
      Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero)]
    simp only [Finsupp.add_apply, hx.factorization_pow, hy.factorization_pow,
      hz.factorization_pow, Finsupp.single_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac x]; simp [hxy.symm, hxz.symm]
  · rw [hfac y]; simp [hxy, hyz.symm]
  · rw [hfac z]; simp [hxz, hyz]

private lemma proj_three_ineq {N x y z nx ny nz sx sy sz tx ty tz s t : ℕ}
    (hx : x.Prime) (hy : y.Prime) (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnx : 1 ≤ nx) (hny : 1 ≤ ny)
    (hN : N = x ^ nx * y ^ ny * z ^ nz)
    (hs : s = x ^ sx * y ^ sy * z ^ sz) (ht : t = x ^ tx * y ^ ty * z ^ tz)
    (hproj : ProjBound N s t) :
    let dx := 2 * sx - (nx + tx)
    let dy := 2 * sy - (ny + ty)
    let dz := 2 * sz - tz
    x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz ≤ x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) ∧
      (sy = 0 → x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz <
        x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz)) ∧
      (x < y → x ^ (nx - 1 + dx) * (x - 1) * y ^ (ny + dy) * z ^ dz <
        x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz)) := by
  have hxN : x ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_pow_self x (by omega)) _) _
  have hyN : y ∣ N := hN ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (dvd_pow_self y (by omega)) _) _
  obtain ⟨fnx, fny, _⟩ := factorization_three_pow hx hy hz hxy hxz hyz hN
  obtain ⟨D, hD_pos, hdvd, hle, hlt_nd, hlt_xy⟩ := hproj x y hx hy hxy hxN hyN
  rw [fnx, fny] at hdvd hle hlt_nd hlt_xy
  have hs_pos : 0 < s := by
    rw [hs]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) (pow_pos hy.pos _)) (pow_pos hz.pos _)
  have ht_pos : 0 < t := by
    rw [ht]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hx.pos _) (pow_pos hy.pos _)) (pow_pos hz.pos _)
  have hs2_eq : s ^ 2 = x ^ (2 * sx) * y ^ (2 * sy) * z ^ (2 * sz) := by
    rw [hs, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm sx 2, mul_comm sy 2, mul_comm sz 2]
  have hrhs_eq : x ^ nx * y ^ ny * t * D = (x ^ (nx + tx) * y ^ (ny + ty) * z ^ tz) * D := by
    rw [ht, pow_add, pow_add]; ring
  have hfac_s2 := factorization_three_pow hx hy hz hxy hxz hyz hs2_eq
  have hfac_base := factorization_three_pow hx hy hz hxy hxz hyz (rfl : x ^ (nx + tx) * y ^ (ny + ty) * z ^ tz = _)
  have hR_ne : (x ^ (nx + tx) * y ^ (ny + ty) * z ^ tz) * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx.ne_zero)
      (pow_ne_zero _ hy.ne_zero)) (pow_ne_zero _ hz.ne_zero)) hD_pos.ne'
  have hle_fac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hs_pos.ne') hR_ne).mpr (hrhs_eq ▸ hdvd)
  have hD_x : x ^ (2 * sx - (nx + tx)) ∣ D := by
    refine (hx.pow_dvd_iff_le_factorization hD_pos.ne').mpr ?_
    have h1 := hle_fac x
    rw [hfac_s2.1, Nat.factorization_mul (left_ne_zero_of_mul hR_ne) hD_pos.ne',
      Finsupp.add_apply, hfac_base.1] at h1
    omega
  have hD_y : y ^ (2 * sy - (ny + ty)) ∣ D := by
    refine (hy.pow_dvd_iff_le_factorization hD_pos.ne').mpr ?_
    have h1 := hle_fac y
    rw [hfac_s2.2.1, Nat.factorization_mul (left_ne_zero_of_mul hR_ne) hD_pos.ne',
      Finsupp.add_apply, hfac_base.2.1] at h1
    omega
  have hD_z : z ^ (2 * sz - tz) ∣ D := by
    refine (hz.pow_dvd_iff_le_factorization hD_pos.ne').mpr ?_
    have h1 := hle_fac z
    rw [hfac_s2.2.2, Nat.factorization_mul (left_ne_zero_of_mul hR_ne) hD_pos.ne',
      Finsupp.add_apply, hfac_base.2.2] at h1
    omega
  have hcop_xy : (x ^ (2 * sx - (nx + tx))).Coprime (y ^ (2 * sy - (ny + ty))) :=
    (((Nat.coprime_primes hx hy).mpr hxy).pow_left _).pow_right _
  have hcop_xz : (x ^ (2 * sx - (nx + tx))).Coprime (z ^ (2 * sz - tz)) :=
    (((Nat.coprime_primes hx hz).mpr hxz).pow_left _).pow_right _
  have hcop_yz : (y ^ (2 * sy - (ny + ty))).Coprime (z ^ (2 * sz - tz)) :=
    (((Nat.coprime_primes hy hz).mpr hyz).pow_left _).pow_right _
  have hD_prod : x ^ (2 * sx - (nx + tx)) * y ^ (2 * sy - (ny + ty)) * z ^ (2 * sz - tz) ∣ D :=
    (hcop_xz.mul_left hcop_yz).mul_dvd_of_dvd_of_dvd (hcop_xy.mul_dvd_of_dvd_of_dvd hD_x hD_y) hD_z
  have hD_le : x ^ (2 * sx - (nx + tx)) * y ^ (2 * sy - (ny + ty)) * z ^ (2 * sz - tz) ≤ D :=
    Nat.le_of_dvd hD_pos hD_prod
  have hstep_le : x ^ (nx - 1 + (2 * sx - (nx + tx))) * (x - 1) * y ^ (ny + (2 * sy - (ny + ty))) *
      z ^ (2 * sz - tz) ≤ x ^ (nx - 1) * (x - 1) * y ^ ny * D := by
    calc x ^ (nx - 1 + (2 * sx - (nx + tx))) * (x - 1) * y ^ (ny + (2 * sy - (ny + ty))) *
          z ^ (2 * sz - tz)
        = (x ^ (nx - 1) * (x - 1) * y ^ ny) *
          (x ^ (2 * sx - (nx + tx)) * y ^ (2 * sy - (ny + ty)) * z ^ (2 * sz - tz)) := by
            rw [pow_add, pow_add]; ring
      _ ≤ (x ^ (nx - 1) * (x - 1) * y ^ ny) * D := Nat.mul_le_mul_left _ hD_le
  rw [hs2_eq] at hle hlt_nd hlt_xy
  refine ⟨hstep_le.trans hle, ?_, ?_⟩
  · intro hsy0
    have hnd : ¬ y ∣ s := by
      rw [hs, hsy0, pow_zero, mul_one]
      intro hys
      rcases hy.dvd_mul.mp hys with h1 | h2
      · exact hxy ((Nat.prime_dvd_prime_iff_eq hy hx).mp (hy.dvd_of_dvd_pow h1)).symm
      · exact hyz ((Nat.prime_dvd_prime_iff_eq hy hz).mp (hy.dvd_of_dvd_pow h2))
    exact lt_of_le_of_lt hstep_le (hlt_nd hnd)
  · intro hlt
    exact lt_of_le_of_lt hstep_le (hlt_xy hlt)

private lemma r_exp_ge {e c1 c2 : ℕ} (he1 : 1 ≤ e) (he2 : e ≤ 2) (hc : c1 + c2 = e) :
    2 * c1 ≤ e + (2 * c1 - (e + c2)) := by
  omega

private lemma kill_00 {N p q r e c1 c2 s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he1 : 1 ≤ e) (he2 : e ≤ 2) (hc : c1 + c2 = e)
    (hN : N = p ^ 3 * q ^ 3 * r ^ e)
    (hs : s = p ^ 0 * q ^ 0 * r ^ c1) (ht : t = p ^ 3 * q ^ 3 * r ^ c2)
    (hprojS : ProjBound N s t) : False := by
  have hN' : N = p ^ 3 * r ^ e * q ^ 3 := by rw [hN]; ring
  have hs' : s = p ^ 0 * r ^ c1 * q ^ 0 := by rw [hs]; ring
  have ht' : t = p ^ 3 * r ^ c2 * q ^ 3 := by rw [ht]; ring
  have hle := (proj_three_ineq hp hr hq hpr hpq hqr.symm (by omega) he1 hN' hs' ht' hprojS).1
  norm_num at hle
  have hre : r ^ (2 * c1) ≤ r ^ (e + (2 * c1 - (e + c2))) :=
    Nat.pow_le_pow_right hr.pos (r_exp_ge he1 he2 hc)
  have h1 : p ^ 2 * (p - 1) * r ^ (2 * c1) ≤ 1 * r ^ (2 * c1) := by
    calc p ^ 2 * (p - 1) * r ^ (2 * c1)
        ≤ p ^ 2 * (p - 1) * r ^ (e + (2 * c1 - (e + c2))) := Nat.mul_le_mul_left _ hre
      _ ≤ 1 * r ^ (2 * c1) := by simpa using hle
  have h2 : p ^ 2 * (p - 1) ≤ 1 := Nat.le_of_mul_le_mul_right h1 (pow_pos hr.pos _)
  have hp2 : 2 ≤ p := hp.two_le
  have h3 : 4 * 1 ≤ p ^ 2 * (p - 1) := Nat.mul_le_mul (by nlinarith) (by omega)
  omega

private lemma kill_30 {N p q r e c1 c2 s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he1 : 1 ≤ e) (he2 : e ≤ 2) (hc : c1 + c2 = e)
    (hN : N = p ^ 3 * q ^ 3 * r ^ e)
    (hs : s = p ^ 3 * q ^ 0 * r ^ c1) (ht : t = p ^ 0 * q ^ 3 * r ^ c2)
    (hprojS : ProjBound N s t) : False := by
  have hN' : N = q ^ 3 * r ^ e * p ^ 3 := by rw [hN]; ring
  have hs' : s = q ^ 0 * r ^ c1 * p ^ 3 := by rw [hs]; ring
  have ht' : t = q ^ 3 * r ^ c2 * p ^ 0 := by rw [ht]; ring
  have hle := (proj_three_ineq hq hr hp hqr hpq.symm hpr.symm (by omega) he1 hN' hs' ht' hprojS).1
  norm_num at hle
  have hre : r ^ (2 * c1) ≤ r ^ (e + (2 * c1 - (e + c2))) :=
    Nat.pow_le_pow_right hr.pos (r_exp_ge he1 he2 hc)
  have h1 : q ^ 2 * (q - 1) * (r ^ (2 * c1) * p ^ 6) ≤ 1 * (r ^ (2 * c1) * p ^ 6) := by
    calc q ^ 2 * (q - 1) * (r ^ (2 * c1) * p ^ 6)
        = q ^ 2 * (q - 1) * r ^ (2 * c1) * p ^ 6 := by ring
      _ ≤ q ^ 2 * (q - 1) * r ^ (e + (2 * c1 - (e + c2))) * p ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hre)
      _ ≤ 1 * (r ^ (2 * c1) * p ^ 6) := by simpa [mul_assoc] using hle
  have h2 : q ^ 2 * (q - 1) ≤ 1 :=
    Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (pow_pos hr.pos _) (pow_pos hp.pos _))
  have hq2 : 2 ≤ q := hq.two_le
  have h3 : 4 * 1 ≤ q ^ 2 * (q - 1) := Nat.mul_le_mul (by nlinarith) (by omega)
  omega

private lemma kill_01 {N p q r e c1 c2 s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he1 : 1 ≤ e) (he2 : e ≤ 2) (hc : c1 + c2 = e)
    (hN : N = p ^ 3 * q ^ 3 * r ^ e)
    (hs : s = p ^ 0 * q ^ 1 * r ^ c1) (ht : t = p ^ 3 * q ^ 2 * r ^ c2)
    (hprojS : ProjBound N s t) : False := by
  have hre : r ^ (2 * c1) ≤ r ^ (e + (2 * c1 - (e + c2))) :=
    Nat.pow_le_pow_right hr.pos (r_exp_ge he1 he2 hc)
  have hq_eq2 : q = 2 := by
    have hN' : N = q ^ 3 * r ^ e * p ^ 3 := by rw [hN]; ring
    have hs' : s = q ^ 1 * r ^ c1 * p ^ 0 := by rw [hs]; ring
    have ht' : t = q ^ 2 * r ^ c2 * p ^ 3 := by rw [ht]; ring
    have hle := (proj_three_ineq hq hr hp hqr hpq.symm hpr.symm (by omega) he1 hN' hs' ht' hprojS).1
    norm_num at hle
    have h1 : (q - 1) * (q ^ 2 * r ^ (2 * c1)) ≤ 1 * (q ^ 2 * r ^ (2 * c1)) := by
      calc (q - 1) * (q ^ 2 * r ^ (2 * c1))
          = q ^ 2 * (q - 1) * r ^ (2 * c1) := by ring
        _ ≤ q ^ 2 * (q - 1) * r ^ (e + (2 * c1 - (e + c2))) := Nat.mul_le_mul_left _ hre
        _ ≤ 1 * (q ^ 2 * r ^ (2 * c1)) := by simpa using hle
    have h2 : q - 1 ≤ 1 := Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _))
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hN' : N = p ^ 3 * r ^ e * q ^ 3 := by rw [hN]; ring
  have hs' : s = p ^ 0 * r ^ c1 * q ^ 1 := by rw [hs]; ring
  have ht' : t = p ^ 3 * r ^ c2 * q ^ 2 := by rw [ht]; ring
  have hle := (proj_three_ineq hp hr hq hpr hpq hqr.symm (by omega) he1 hN' hs' ht' hprojS).1
  norm_num at hle
  have h1 : p ^ 2 * (p - 1) * r ^ (2 * c1) ≤ q ^ 2 * r ^ (2 * c1) := by
    calc p ^ 2 * (p - 1) * r ^ (2 * c1)
        ≤ p ^ 2 * (p - 1) * r ^ (e + (2 * c1 - (e + c2))) := Nat.mul_le_mul_left _ hre
      _ ≤ q ^ 2 * r ^ (2 * c1) := by linarith
  have h2 : p ^ 2 * (p - 1) ≤ q ^ 2 := Nat.le_of_mul_le_mul_right h1 (pow_pos hr.pos _)
  rw [hq_eq2] at h2 hpq
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h3 : 9 * 2 ≤ p ^ 2 * (p - 1) := Nat.mul_le_mul (by nlinarith) (by omega)
  omega

private lemma kill_02 {N p q r e c1 c2 s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he1 : 1 ≤ e) (he2 : e ≤ 2) (hc : c1 + c2 = e)
    (hN : N = p ^ 3 * q ^ 3 * r ^ e)
    (hs : s = p ^ 0 * q ^ 2 * r ^ c1) (ht : t = p ^ 3 * q ^ 1 * r ^ c2)
    (hprojS : ProjBound N s t) (hprojT : ProjBound N t s) : False := by
  have hq_eq2 : q = 2 := by
    have hre : r ^ (2 * c2) ≤ r ^ (e + (2 * c2 - (e + c1))) :=
      Nat.pow_le_pow_right hr.pos (r_exp_ge he1 he2 (by omega))
    have hN' : N = q ^ 3 * r ^ e * p ^ 3 := by rw [hN]; ring
    have ht' : t = q ^ 1 * r ^ c2 * p ^ 3 := by rw [ht]; ring
    have hs' : s = q ^ 2 * r ^ c1 * p ^ 0 := by rw [hs]; ring
    have hle := (proj_three_ineq hq hr hp hqr hpq.symm hpr.symm (by omega) he1 hN' ht' hs' hprojT).1
    norm_num at hle
    have h1 : (q - 1) * (q ^ 2 * r ^ (2 * c2) * p ^ 6) ≤ 1 * (q ^ 2 * r ^ (2 * c2) * p ^ 6) := by
      calc (q - 1) * (q ^ 2 * r ^ (2 * c2) * p ^ 6)
          = q ^ 2 * (q - 1) * r ^ (2 * c2) * p ^ 6 := by ring
        _ ≤ q ^ 2 * (q - 1) * r ^ (e + (2 * c2 - (e + c1))) * p ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hre)
        _ ≤ 1 * (q ^ 2 * r ^ (2 * c2) * p ^ 6) := by simpa using hle
    have h2 : q - 1 ≤ 1 := Nat.le_of_mul_le_mul_right h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)) (pow_pos hp.pos _))
    have hq2 : 2 ≤ q := hq.two_le
    omega
  have hre : r ^ (2 * c1) ≤ r ^ (e + (2 * c1 - (e + c2))) :=
    Nat.pow_le_pow_right hr.pos (r_exp_ge he1 he2 hc)
  have hN' : N = p ^ 3 * r ^ e * q ^ 3 := by rw [hN]; ring
  have hs' : s = p ^ 0 * r ^ c1 * q ^ 2 := by rw [hs]; ring
  have ht' : t = p ^ 3 * r ^ c2 * q ^ 1 := by rw [ht]; ring
  have hle := (proj_three_ineq hp hr hq hpr hpq hqr.symm (by omega) he1 hN' hs' ht' hprojS).1
  norm_num at hle
  have h1 : p ^ 2 * (p - 1) * (r ^ (2 * c1) * q ^ 3) ≤ q * (r ^ (2 * c1) * q ^ 3) := by
    calc p ^ 2 * (p - 1) * (r ^ (2 * c1) * q ^ 3)
        = p ^ 2 * (p - 1) * r ^ (2 * c1) * q ^ 3 := by ring
      _ ≤ p ^ 2 * (p - 1) * r ^ (e + (2 * c1 - (e + c2))) * q ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hre)
      _ ≤ q * (r ^ (2 * c1) * q ^ 3) := by
          have hq4 : r ^ (2 * c1) * q ^ 4 = q * (r ^ (2 * c1) * q ^ 3) := by ring
          rwa [← hq4]
  have h2 : p ^ 2 * (p - 1) ≤ q :=
    Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (pow_pos hr.pos _) (pow_pos hq.pos _))
  rw [hq_eq2] at h2
  have hp2 : 2 ≤ p := hp.two_le
  have h3 : 4 * 1 ≤ p ^ 2 * (p - 1) := Nat.mul_le_mul (by nlinarith) (by omega)
  omega

private lemma kill_11 {N p q r e c1 c2 s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he1 : 1 ≤ e) (he2 : e ≤ 2) (hc : c1 + c2 = e)
    (hN : N = p ^ 3 * q ^ 3 * r ^ e)
    (hs : s = p ^ 1 * q ^ 1 * r ^ c1) (ht : t = p ^ 2 * q ^ 2 * r ^ c2)
    (hne : s ≠ p * q * r) (hprojS : ProjBound N s t) : False := by
  have hc1_ne : c1 ≠ 1 := by
    intro h1
    apply hne
    rw [hs, h1]; ring
  have hdz : 2 * c1 - c2 = 2 * c1 := by omega
  have hle := (proj_three_ineq hp hq hr hpq hpr hqr (by omega) (by omega) hN hs ht hprojS).1
  norm_num at hle
  rw [hdz] at hle
  have h1 : (p - 1) * q * (p ^ 2 * q ^ 2 * r ^ (2 * c1)) ≤ 1 * (p ^ 2 * q ^ 2 * r ^ (2 * c1)) := by
    calc (p - 1) * q * (p ^ 2 * q ^ 2 * r ^ (2 * c1))
        = p ^ 2 * (p - 1) * q ^ 3 * r ^ (2 * c1) := by ring
      _ ≤ 1 * (p ^ 2 * q ^ 2 * r ^ (2 * c1)) := by simpa using hle
  have h2 : (p - 1) * q ≤ 1 := Nat.le_of_mul_le_mul_right h1
    (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)) (pow_pos hr.pos _))
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have h3 : 1 * 2 ≤ (p - 1) * q := Nat.mul_le_mul (by omega) hq2
  omega

private lemma kill_12 {N p q r e c1 c2 s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (he1 : 1 ≤ e) (he2 : e ≤ 2) (hc : c1 + c2 = e)
    (hN : N = p ^ 3 * q ^ 3 * r ^ e)
    (hs : s = p ^ 1 * q ^ 2 * r ^ c1) (ht : t = p ^ 2 * q ^ 1 * r ^ c2)
    (hprojS : ProjBound N s t) (hprojT : ProjBound N t s) : False := by
  have hN1 : N = p ^ 3 * r ^ e * q ^ 3 := by rw [hN]; ring
  have hs1 : s = p ^ 1 * r ^ c1 * q ^ 2 := by rw [hs]; ring
  have ht1 : t = p ^ 2 * r ^ c2 * q ^ 1 := by rw [ht]; ring
  obtain ⟨hSle, hSlt0, hSltpr⟩ := proj_three_ineq hp hr hq hpr hpq hqr.symm (by omega) he1 hN1 hs1 ht1 hprojS
  have hN2 : N = q ^ 3 * r ^ e * p ^ 3 := by rw [hN]; ring
  have ht2 : t = q ^ 1 * r ^ c2 * p ^ 2 := by rw [ht]; ring
  have hs2 : s = q ^ 2 * r ^ c1 * p ^ 1 := by rw [hs]; ring
  obtain ⟨hTle, hTlt0, hTltqr⟩ := proj_three_ineq hq hr hp hqr hpq.symm hpr.symm (by omega) he1 hN2 ht2 hs2 hprojT
  have hreS : r ^ (2 * c1) ≤ r ^ (e + (2 * c1 - (e + c2))) :=
    Nat.pow_le_pow_right hr.pos (r_exp_ge he1 he2 hc)
  have hreT : r ^ (2 * c2) ≤ r ^ (e + (2 * c2 - (e + c1))) :=
    Nat.pow_le_pow_right hr.pos (r_exp_ge he1 he2 (by omega))
  have hp_le_q : p - 1 ≤ q := by
    norm_num at hSle
    have h1 : (p - 1) * (p ^ 2 * r ^ (2 * c1) * q ^ 3) ≤ q * (p ^ 2 * r ^ (2 * c1) * q ^ 3) := by
      calc (p - 1) * (p ^ 2 * r ^ (2 * c1) * q ^ 3)
          = p ^ 2 * (p - 1) * r ^ (2 * c1) * q ^ 3 := by ring
        _ ≤ p ^ 2 * (p - 1) * r ^ (e + (2 * c1 - (e + c2))) * q ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hreS)
        _ ≤ q * (p ^ 2 * r ^ (2 * c1) * q ^ 3) := by
            have hrew : p ^ 2 * r ^ (2 * c1) * q ^ 4 = q * (p ^ 2 * r ^ (2 * c1) * q ^ 3) := by ring
            rwa [← hrew]
    exact Nat.le_of_mul_le_mul_right h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hr.pos _)) (pow_pos hq.pos _))
  have hq_le_p : q - 1 ≤ p := by
    norm_num at hTle
    have h1 : (q - 1) * (q ^ 2 * r ^ (2 * c2) * p ^ 3) ≤ p * (q ^ 2 * r ^ (2 * c2) * p ^ 3) := by
      calc (q - 1) * (q ^ 2 * r ^ (2 * c2) * p ^ 3)
          = q ^ 2 * (q - 1) * r ^ (2 * c2) * p ^ 3 := by ring
        _ ≤ q ^ 2 * (q - 1) * r ^ (e + (2 * c2 - (e + c1))) * p ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hreT)
        _ ≤ p * (q ^ 2 * r ^ (2 * c2) * p ^ 3) := by
            have hrew : q ^ 2 * r ^ (2 * c2) * p ^ 4 = p * (q ^ 2 * r ^ (2 * c2) * p ^ 3) := by ring
            rwa [← hrew]
    exact Nat.le_of_mul_le_mul_right h1
      (Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos _) (pow_pos hr.pos _)) (pow_pos hp.pos _))
  have hp_lt_q : p < r → p - 1 < q := by
    intro hlt
    have hS := hSltpr hlt
    norm_num at hS
    have h1 : (p - 1) * (p ^ 2 * r ^ (2 * c1) * q ^ 3) < q * (p ^ 2 * r ^ (2 * c1) * q ^ 3) := by
      calc (p - 1) * (p ^ 2 * r ^ (2 * c1) * q ^ 3)
          = p ^ 2 * (p - 1) * r ^ (2 * c1) * q ^ 3 := by ring
        _ ≤ p ^ 2 * (p - 1) * r ^ (e + (2 * c1 - (e + c2))) * q ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hreS)
        _ < q * (p ^ 2 * r ^ (2 * c1) * q ^ 3) := by
            have hrew : p ^ 2 * r ^ (2 * c1) * q ^ 4 = q * (p ^ 2 * r ^ (2 * c1) * q ^ 3) := by ring
            rwa [← hrew]
    exact Nat.lt_of_mul_lt_mul_right h1
  have hq_lt_p : q < r → q - 1 < p := by
    intro hlt
    have hT := hTltqr hlt
    norm_num at hT
    have h1 : (q - 1) * (q ^ 2 * r ^ (2 * c2) * p ^ 3) < p * (q ^ 2 * r ^ (2 * c2) * p ^ 3) := by
      calc (q - 1) * (q ^ 2 * r ^ (2 * c2) * p ^ 3)
          = q ^ 2 * (q - 1) * r ^ (2 * c2) * p ^ 3 := by ring
        _ ≤ q ^ 2 * (q - 1) * r ^ (e + (2 * c2 - (e + c1))) * p ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hreT)
        _ < p * (q ^ 2 * r ^ (2 * c2) * p ^ 3) := by
            have hrew : q ^ 2 * r ^ (2 * c2) * p ^ 4 = p * (q ^ 2 * r ^ (2 * c2) * p ^ 3) := by ring
            rwa [← hrew]
    exact Nat.lt_of_mul_lt_mul_right h1
  by_cases hc10 : c1 = 0
  · have hS := hSlt0 hc10
    subst hc10
    norm_num at hS
    have h1 : (p - 1) * r ^ e * (p ^ 2 * q ^ 3) < q * (p ^ 2 * q ^ 3) := by
      calc (p - 1) * r ^ e * (p ^ 2 * q ^ 3)
          = p ^ 2 * (p - 1) * r ^ e * q ^ 3 := by ring
        _ < q * (p ^ 2 * q ^ 3) := by
            have hrew : p ^ 2 * q ^ 4 = q * (p ^ 2 * q ^ 3) := by ring
            rwa [← hrew]
    have h2 : (p - 1) * r ^ e < q := Nat.lt_of_mul_lt_mul_right h1
    have hr_ge2 : 2 ≤ r ^ e := hr.two_le.trans (Nat.le_self_pow (by omega) r)
    have h3 : (p - 1) * 2 ≤ (p - 1) * r ^ e := Nat.mul_le_mul_left _ hr_ge2
    have hp2 : 2 ≤ p := hp.two_le
    have hp_eq2 : p = 2 := by omega
    have hq_eq3 : q = 3 := by omega
    have hr_le2 : r ^ e < 3 := by rw [hp_eq2, hq_eq3] at h2; omega
    have hr_lt3 : r < 3 := by
      have : r ≤ r ^ e := Nat.le_self_pow (by omega) r
      omega
    have hr2 : 2 ≤ r := hr.two_le
    omega
  · by_cases hc20 : c2 = 0
    · have hT := hTlt0 hc20
      subst hc20
      norm_num at hT
      have h1 : (q - 1) * r ^ e * (q ^ 2 * p ^ 3) < p * (q ^ 2 * p ^ 3) := by
        calc (q - 1) * r ^ e * (q ^ 2 * p ^ 3)
            = q ^ 2 * (q - 1) * r ^ e * p ^ 3 := by ring
          _ < p * (q ^ 2 * p ^ 3) := by
              have hrew : q ^ 2 * p ^ 4 = p * (q ^ 2 * p ^ 3) := by ring
              rwa [← hrew]
      have h2 : (q - 1) * r ^ e < p := Nat.lt_of_mul_lt_mul_right h1
      have hr_ge2 : 2 ≤ r ^ e := hr.two_le.trans (Nat.le_self_pow (by omega) r)
      have h3 : (q - 1) * 2 ≤ (q - 1) * r ^ e := Nat.mul_le_mul_left _ hr_ge2
      have hq2 : 2 ≤ q := hq.two_le
      have hq_eq2 : q = 2 := by omega
      have hp_eq3 : p = 3 := by omega
      have hr_le2 : r ^ e < 3 := by rw [hq_eq2, hp_eq3] at h2; omega
      have hr_lt3 : r < 3 := by
        have : r ≤ r ^ e := Nat.le_self_pow (by omega) r
        omega
      have hr2 : 2 ≤ r := hr.two_le
      omega
    · have hr2 : 2 ≤ r := hr.two_le
      rcases hp.eq_two_or_odd with hp2 | hpodd
      · have hq3 : q = 3 := by have := hq.two_le; omega
        have hr5 : 5 ≤ r := by rcases hr.eq_two_or_odd with h2 | hodd <;> omega
        have := hq_lt_p (by omega)
        omega
      · rcases hq.eq_two_or_odd with hq2 | hqodd
        · have hp3 : p = 3 := by have := hp.two_le; omega
          have hr5 : 5 ≤ r := by rcases hr.eq_two_or_odd with h2 | hodd <;> omega
          have := hp_lt_q (by omega)
          omega
        · omega

private lemma factor_three_primes {N p q r e s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N = p ^ 3 * q ^ 3 * r ^ e) (hst : s * t = N) (hs_pos : 0 < s) (ht_pos : 0 < t) :
    ∃ a1 b1 c1 a2 b2 c2 : ℕ,
      a1 + a2 = 3 ∧ b1 + b2 = 3 ∧ c1 + c2 = e ∧
      s = p ^ a1 * q ^ b1 * r ^ c1 ∧ t = p ^ a2 * q ^ b2 * r ^ c2 := by
  have hN_pos : 0 < N := hst ▸ Nat.mul_pos hs_pos ht_pos
  have hfacN := factorization_three_pow hp hq hr hpq hpr hqr hN
  have hsub : ∀ X : ℕ, X ∣ N → X.primeFactors ⊆ ({p, q, r} : Finset ℕ) := by
    intro X hXN π hπ
    rw [Nat.mem_primeFactors] at hπ
    have hπN : π ∣ p ^ 3 * q ^ 3 * r ^ e := hN ▸ hπ.2.1.trans hXN
    rcases hπ.1.dvd_mul.mp hπN with h1 | h3
    · rcases hπ.1.dvd_mul.mp h1 with h2 | h4
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hp).mp (hπ.1.dvd_of_dvd_pow h2); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hq).mp (hπ.1.dvd_of_dvd_pow h4); simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hπ.1 hr).mp (hπ.1.dvd_of_dvd_pow h3); simp [this]
  have hrep : ∀ X : ℕ, 0 < X → X ∣ N →
      X = p ^ (X.factorization p) * q ^ (X.factorization q) * r ^ (X.factorization r) := by
    intro X hX hXN
    have hprod : X = ∏ π ∈ ({p, q, r} : Finset ℕ), π ^ (X.factorization π) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hX.ne']
      refine prod_subset (hsub X hXN) fun π _ hnot => ?_
      have hz : X.factorization π = 0 := by
        by_contra hne
        have hsup : π ∈ X.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hsup
        exact hnot hsup
      dsimp only
      rw [hz, pow_zero]
    calc X = ∏ π ∈ ({p, q, r} : Finset ℕ), π ^ (X.factorization π) := hprod
      _ = p ^ (X.factorization p) * q ^ (X.factorization q) * r ^ (X.factorization r) := by
          rw [prod_insert (by simp [hpq, hpr]), prod_insert (by simp [hqr]), prod_singleton]
          ring
  refine ⟨s.factorization p, s.factorization q, s.factorization r,
    t.factorization p, t.factorization q, t.factorization r, ?_, ?_, ?_,
    hrep s hs_pos ⟨t, hst.symm⟩, hrep t ht_pos ⟨s, hst.symm.trans (mul_comm _ _)⟩⟩
  · have h := congrArg (fun k => k.factorization p) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization q) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.1] at h
    exact h
  · have h := congrArg (fun k => k.factorization r) hst
    rw [Nat.factorization_mul hs_pos.ne' ht_pos.ne', Finsupp.add_apply, hfacN.2.2] at h
    exact h

theorem solve :
    ∀ (N p q r e : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    1 ≤ e → e ≤ 2 → N = p ^ 3 * q ^ 3 * r ^ e →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
    (∀ X ∈ [S, T], X.card ≠ p * q * r) →
    (∀ s t : ℕ, (s = S.card ∧ t = T.card) ∨ (s = T.card ∧ t = S.card) → ProjBound N s t) →
    False := by
  intro N p q r e _ hp hq hr hpq hpr hqr he1 he2 hN S T hd _ _ hST _ hne hproj
  have hprojS : ProjBound N S.card T.card := hproj S.card T.card (Or.inl ⟨rfl, rfl⟩)
  have hprojT : ProjBound N T.card S.card := hproj T.card S.card (Or.inr ⟨rfl, rfl⟩)
  have hneS : S.card ≠ p * q * r := hne S (by simp)
  have hneT : T.card ≠ p * q * r := hne T (by simp)
  obtain ⟨a1, b1, c1, a2, b2, c2, ha, hb, hc, hs, ht⟩ :=
    factor_three_primes hp hq hr hpq hpr hqr hN hST hd.1.card_pos hd.2.1.card_pos
  have ha_cases : a1 = 0 ∨ a1 = 1 ∨ a1 = 2 ∨ a1 = 3 := by omega
  have hb_cases : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 := by omega
  have hNqp : N = q ^ 3 * p ^ 3 * r ^ e := by rw [hN]; ring
  rcases ha_cases with rfl | rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl | rfl
  · have ha2 : a2 = 3 := by omega
    have hb2 : b2 = 3 := by omega
    subst ha2; subst hb2
    exact kill_00 hp hq hr hpq hpr hqr he1 he2 hc hN hs ht hprojS
  · have ha2 : a2 = 3 := by omega
    have hb2 : b2 = 2 := by omega
    subst ha2; subst hb2
    exact kill_01 hp hq hr hpq hpr hqr he1 he2 hc hN hs ht hprojS
  · have ha2 : a2 = 3 := by omega
    have hb2 : b2 = 1 := by omega
    subst ha2; subst hb2
    exact kill_02 hp hq hr hpq hpr hqr he1 he2 hc hN hs ht hprojS hprojT
  · have ha2 : a2 = 3 := by omega
    have hb2 : b2 = 0 := by omega
    subst ha2; subst hb2
    exact kill_30 hq hp hr hpq.symm hqr hpr he1 he2 hc hNqp (by rw [hs]; ring) (by rw [ht]; ring) hprojS
  · have ha2 : a2 = 2 := by omega
    have hb2 : b2 = 3 := by omega
    subst ha2; subst hb2
    exact kill_01 hq hp hr hpq.symm hqr hpr he1 he2 hc hNqp (by rw [hs]; ring) (by rw [ht]; ring) hprojS
  · have ha2 : a2 = 2 := by omega
    have hb2 : b2 = 2 := by omega
    subst ha2; subst hb2
    exact kill_11 hp hq hr hpq hpr hqr he1 he2 hc hN hs ht hneS hprojS
  · have ha2 : a2 = 2 := by omega
    have hb2 : b2 = 1 := by omega
    subst ha2; subst hb2
    exact kill_12 hp hq hr hpq hpr hqr he1 he2 hc hN hs ht hprojS hprojT
  · have ha2 : a2 = 2 := by omega
    have hb2 : b2 = 0 := by omega
    subst ha2; subst hb2
    exact kill_02 hq hp hr hpq.symm hqr hpr he1 he2 (show c2 + c1 = e by omega) hNqp (by rw [ht]; ring) (by rw [hs]; ring) hprojT hprojS
  · have ha2 : a2 = 1 := by omega
    have hb2 : b2 = 3 := by omega
    subst ha2; subst hb2
    exact kill_02 hq hp hr hpq.symm hqr hpr he1 he2 hc hNqp (by rw [hs]; ring) (by rw [ht]; ring) hprojS hprojT
  · have ha2 : a2 = 1 := by omega
    have hb2 : b2 = 2 := by omega
    subst ha2; subst hb2
    exact kill_12 hq hp hr hpq.symm hqr hpr he1 he2 hc hNqp (by rw [hs]; ring) (by rw [ht]; ring) hprojS hprojT
  · have ha2 : a2 = 1 := by omega
    have hb2 : b2 = 1 := by omega
    subst ha2; subst hb2
    exact kill_11 hp hq hr hpq hpr hqr he1 he2 (show c2 + c1 = e by omega) hN ht hs hneT hprojT
  · have ha2 : a2 = 1 := by omega
    have hb2 : b2 = 0 := by omega
    subst ha2; subst hb2
    exact kill_01 hq hp hr hpq.symm hqr hpr he1 he2 (show c2 + c1 = e by omega) hNqp (by rw [ht]; ring) (by rw [hs]; ring) hprojT
  · have ha2 : a2 = 0 := by omega
    have hb2 : b2 = 3 := by omega
    subst ha2; subst hb2
    exact kill_30 hp hq hr hpq hpr hqr he1 he2 hc hN hs ht hprojS
  · have ha2 : a2 = 0 := by omega
    have hb2 : b2 = 2 := by omega
    subst ha2; subst hb2
    exact kill_02 hp hq hr hpq hpr hqr he1 he2 (show c2 + c1 = e by omega) hN ht hs hprojT hprojS
  · have ha2 : a2 = 0 := by omega
    have hb2 : b2 = 1 := by omega
    subst ha2; subst hb2
    exact kill_01 hp hq hr hpq hpr hqr he1 he2 (show c2 + c1 = e by omega) hN ht hs hprojT
  · have ha2 : a2 = 0 := by omega
    have hb2 : b2 = 0 := by omega
    subst ha2; subst hb2
    exact kill_00 hp hq hr hpq hpr hqr he1 he2 (show c2 + c1 = e by omega) hN ht hs hprojT

end TwoCubes

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := TwoCubes.solve
