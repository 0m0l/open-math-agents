import OMAStatements.S_mo_77614
import Mathlib

open OMA.S_mo_77614

namespace QuadProof

lemma scale {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R) :
    (BinQuad.act M Q).disc = (M.det * M.det) * Q.disc := by
  simp only [BinQuad.disc, BinQuad.act, Mat2.det]
  ring

lemma impossible (x y : ℤ) (h : x * x + 11 * (y * y) = 3) : False := by
  have hy : y = 0 := by
    by_contra hn
    have hpos : 0 < y * y := mul_self_pos.mpr hn
    nlinarith [mul_self_nonneg x]
  subst y
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor
    · by_contra! hlt
      nlinarith [show x ≤ -2 by omega]
    · by_contra! hgt
      nlinarith [show 2 ≤ x by omega]
  nlinarith [mul_nonneg (show 0 ≤ x + 1 by omega) (show 0 ≤ 1 - x by omega)]

lemma exponent {p n : ℤ} (hp : p ≠ 0) {k : ℕ} {u : ℤ}
    (h : n = p ^ k * u) (hu : ¬ p ∣ u) : multiplicity p n = k := by
  apply multiplicity_eq_of_dvd_of_not_dvd ⟨u, h⟩
  rintro ⟨v, hv⟩
  rw [h, pow_succ, mul_assoc] at hv
  exact hu ⟨v, mul_left_cancel₀ (pow_ne_zero k hp) hv⟩

end QuadProof

open QuadProof

theorem OMA.solution : type_of% @OMA.S_mo_77614.main := by
  refine ⟨@scale, ?_, ?_, ?_, ?_, ?_⟩
  · rintro R _ Q₁ Q₂ ⟨M, hd, rfl⟩
    rw [scale, hd, one_mul]
  · intro Q
    have h : Q.disc = (Q.b % 2) ^ 2 +
        4 * (Q.b / 2 * (Q.b / 2 + Q.b % 2) - Q.a * Q.c) := by
      unfold BinQuad.disc
      have hb : Q.b = Q.b % 2 + 2 * (Q.b / 2) := by omega
      linear_combination (Q.b + Q.b % 2 + 2 * (Q.b / 2)) * hb
    rw [h]
    rcases (show Q.b % 2 = 0 ∨ Q.b % 2 = 1 by omega) with hb | hb <;>
      rw [hb] <;> norm_num <;> omega
  · intro R _ H u a b
    have hs : H.sym (u * u * a) b = H.sym a b := by
      rw [H.sym_mul_L, H.sym_mul_L]
      cases H.sym u b <;> cases H.sym a b <;> rfl
    simp [hasseWitt, hs, H.sym_one_L]
  · refine ⟨⟨1, 0, 11⟩, ⟨3, 2, 4⟩, ⟨3, -10, 3, 2⟩, 6, by decide,
      by decide, by decide, ?_, ⟨1, 0, by decide⟩, ?_, ?_⟩
    · intro u v
      simp only [BinQuad.eval]
      ring
    · rintro ⟨u, v, h⟩
      simp only [BinQuad.eval] at h
      apply impossible (3 * u + v) v
      linear_combination 3 * h
    · rintro ⟨M, _, h⟩
      have ha := congrArg BinQuad.a h
      exact impossible M.m11 M.m21 (by simpa [BinQuad.act] using ha)
  · intro p hp n hn
    simp only [Int.ofNat_eq_coe, Nat.cast_pow]
    have hp0 : (p : ℤ) ≠ 0 := by omega
    have hf : FiniteMultiplicity (p : ℤ) n := by
      rw [Int.finiteMultiplicity_iff_finiteMultiplicity_natAbs, Nat.finiteMultiplicity_iff]
      omega
    obtain ⟨u, h, hu⟩ := hf.exists_eq_pow_mul_and_not_dvd
    let k := multiplicity (p : ℤ) n
    refine ⟨k, u, h, hu, ?_⟩
    intro l v hv hnv
    have he := (exponent hp0 hv hnv).symm.trans (exponent hp0 h hu)
    subst l
    exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero k hp0) (hv.symm.trans h)⟩
