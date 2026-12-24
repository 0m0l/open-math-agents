import OMAReductions.R_OeisA256544_conjecture_R2
import Mathlib

/-!
# Local congruences for three square residues

The square of the odd part of the modulus supplies the third residue.
The reduction to a sum of two squares modulo an odd prime follows @MattGaiser's
local argument in `OeisA256544.conjecture.R1.H1.R1`.
-/

private lemma exists_admissible_residue (m : ℕ) (hm : 0 < m) :
    ∃ r < m, Nat.Coprime (8 * r + 3) m ∧
      ∃ d : ℕ, Nat.ModEq (8 * m) (d ^ 2) (8 * r + 1) := by
  let d := ordCompl[2] m
  have hd : Nat.Coprime 2 d := Nat.coprime_ordCompl Nat.prime_two hm.ne'
  obtain ⟨t, ht⟩ := hd.odd_of_left
  let r := Nat.triangular t % m
  have htri : 8 * Nat.triangular t + 1 = d ^ 2 := by
    rw [ht]
    nlinarith only [OMA.R_OeisA256544_conjecture_R2.twiceTri t]
  have hres : Nat.ModEq (8 * m) (d ^ 2) (8 * r + 1) := by
    rw [← htri]
    exact ((Nat.mod_modEq (Nat.triangular t) m).symm.mul_left' 8).add_right 1
  have htwo : Nat.Coprime (8 * r + 3) 2 :=
    Odd.coprime_two_right ⟨4 * r + 1, by omega⟩
  have hdiv : d ∣ 8 * m := (Nat.ordCompl_dvd m 2).trans (dvd_mul_left m 8)
  have hcong : Nat.ModEq d (d ^ 2 + 2) (8 * r + 3) := by
    simpa only [add_assoc] using (hres.of_dvd hdiv).add_right 2
  have hrem : Nat.ModEq d (d ^ 2 + 2) 2 := by
    have hzero : Nat.ModEq d (d ^ 2) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (by rw [pow_two]; exact dvd_mul_right d d)
    simpa only [zero_add] using hzero.add_right 2
  have hoddPart : Nat.Coprime (8 * r + 3) d :=
    (hcong.symm.trans hrem).gcd_eq.trans hd
  have hcop := (htwo.pow_right (m.factorization 2)).mul_right hoddPart
  rw [show 2 ^ m.factorization 2 * d = m from Nat.ordProj_mul_ordCompl_eq_self m 2] at hcop
  exact ⟨r, Nat.mod_lt _ hm, hcop, d, hres⟩

/-- Iterating `t ↦ q - D * t ^ 2` increases the precision by one power of `p`. -/
private lemma exists_quadratic_modEq {p D : ℤ} (hD : p ∣ D) (q : ℤ) (k : ℕ) :
    ∃ t : ℤ, Int.ModEq (p ^ k) (t + D * t ^ 2) q := by
  induction k with
  | zero => exact ⟨0, by rw [pow_zero]; exact Int.modEq_one⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    let u := q - D * t ^ 2
    have hu : Int.ModEq (p ^ k) u t := by
      convert (ht.sub_right (D * t ^ 2)).symm using 1
      ring
    obtain ⟨e, he⟩ := hD
    have hsq : Int.ModEq (p ^ (k + 1)) (D * u ^ 2) (D * t ^ 2) := by
      apply ((hu.pow 2).mul_left' (c := D)).of_dvd
      refine ⟨e, ?_⟩
      rw [he, pow_succ]
      ring
    exact ⟨u, by simpa only [u, sub_add_cancel] using hsq.add_left u⟩

/-- Vary the first square by taking its root to be `1 + 4 * m * u * t`. -/
private lemma lift_first_square {m u p b c N : ℤ} (hdiv : p ∣ 2 * m * u)
    (hbase : Int.ModEq (8 * m * u) (1 + b ^ 2 + c ^ 2) N) (k : ℕ) :
    ∃ a : ℤ, Int.ModEq (8 * m) (a ^ 2) 1 ∧
      Int.ModEq (p ^ k) (a ^ 2 + b ^ 2 + c ^ 2) N := by
  obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp hbase
  obtain ⟨t, ht⟩ := exists_quadratic_modEq hdiv q k
  let a := 1 + 4 * m * u * t
  let v := t + (2 * m * u) * t ^ 2
  have ha : a ^ 2 = 1 + (8 * m * u) * v := by
    dsimp [a, v]
    ring
  refine ⟨a, ?_, ?_⟩
  · rw [ha, mul_assoc (8 * m) u v]
    exact Int.modEq_add_fac_self
  · rw [hq, ha]
    convert (ht.mul_left (8 * m * u)).add_left (1 + b ^ 2 + c ^ 2) using 1
    ring

theorem OMA.solution : OMA.R_OeisA256544_conjecture_R2.H1 := by
  intro m hm n
  obtain ⟨r, hr, hcop, d, hd⟩ := exists_admissible_residue m hm
  refine ⟨r, hr, hcop, ?_⟩
  intro p hp k
  let N : ℤ := 8 * ((m : ℤ) * n + r) + 3
  have hdM : Int.ModEq (8 * (m : ℤ)) ((d : ℤ) ^ 2) (8 * (r : ℤ) + 1) := by
    exact_mod_cast hd
  have htarget : Int.ModEq (8 * (m : ℤ)) (1 + 1 + (d : ℤ) ^ 2) N := by
    refine (hdM.add_left 2).trans (Int.modEq_iff_add_fac.mpr ⟨n, ?_⟩)
    dsimp [N]
    ring
  by_cases hpm : p ∣ 8 * m
  · have hdiv_nat : p ∣ 2 * m := by
      rcases hp.dvd_mul.mp hpm with h8 | hm'
      · have hpow : p ∣ 2 ^ 3 := h8
        exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow hpow) m
      · exact dvd_mul_of_dvd_right hm' 2
    have hdiv : (p : ℤ) ∣ 2 * (m : ℤ) * 1 := by
      rw [mul_one]
      exact_mod_cast hdiv_nat
    have hbase : Int.ModEq (8 * (m : ℤ) * 1) (1 + 1 ^ 2 + (d : ℤ) ^ 2) N := by
      simpa only [mul_one, one_pow] using htarget
    obtain ⟨a, ha, hsum⟩ := lift_first_square hdiv hbase k
    exact ⟨a, 1, d, ha, by simp, hdM, hsum⟩
  · have hMp : Nat.Coprime (8 * m) p := (hp.coprime_iff_not_dvd.mpr hpm).symm
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨x, y, _, _, hxy⟩ := Nat.sq_add_sq_zmodEq p (N - 1)
    obtain ⟨b, hb_mod, hb_p⟩ := Nat.chineseRemainder hMp 1 x
    obtain ⟨c, hc_mod, hc_p⟩ := Nat.chineseRemainder hMp d y
    have hbM : Int.ModEq (8 * (m : ℤ)) ((b : ℤ) ^ 2) 1 := by
      have hb : Int.ModEq (8 * (m : ℤ)) (b : ℤ) 1 := by exact_mod_cast hb_mod
      simpa only [one_pow] using hb.pow 2
    have hcM : Int.ModEq (8 * (m : ℤ)) ((c : ℤ) ^ 2) ((d : ℤ) ^ 2) := by
      exact_mod_cast hc_mod.pow 2
    have hbaseM : Int.ModEq (8 * (m : ℤ)) (1 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2) N :=
      ((hbM.add_left 1).add hcM).trans htarget
    have hbaseP : Int.ModEq (p : ℤ) (1 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2) N := by
      have hx := (Int.natCast_modEq_iff.mpr hb_p).pow 2
      have hy := (Int.natCast_modEq_iff.mpr hc_p).pow 2
      convert ((hx.add hy).trans hxy).add_left 1 using 1 <;> ring
    have hcopZ : Nat.Coprime (8 * (m : ℤ)).natAbs (p : ℤ).natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast, show (8 : ℤ).natAbs = 8 by rfl] using hMp
    have hbase := (Int.modEq_and_modEq_iff_modEq_mul hcopZ).mp ⟨hbaseM, hbaseP⟩
    have hdiv : (p : ℤ) ∣ 2 * (m : ℤ) * (p : ℤ) := dvd_mul_left _ _
    obtain ⟨a, ha, hsum⟩ := lift_first_square hdiv hbase k
    exact ⟨a, b, c, ha, hbM, hcM.trans hdM, hsum⟩
