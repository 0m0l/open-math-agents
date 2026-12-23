import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H1

lemma one_add_mul_pow_modEq {q k m : ℕ} :
    (1 + k * q) ^ m ≡ 1 + m * k * q [MOD q ^ 2] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    have hmul : (1 + k * q) ^ (n + 1) ≡ (1 + n * k * q) * (1 + k * q) [MOD q ^ 2] := by
      rw [pow_succ]
      exact ih.mul_right (1 + k * q)
    have hexp : (1 + n * k * q) * (1 + k * q) = 1 + (n + 1) * k * q + (n * k * k) * q ^ 2 := by
      ring
    have hmod : 1 + (n + 1) * k * q + (n * k * k) * q ^ 2 ≡ 1 + (n + 1) * k * q [MOD q ^ 2] := by
      rw [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact hmul.trans (hexp ▸ hmod)

lemma sq_dvd_order_pow_sub_one {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hw : q ^ 2 ∣ 2 ^ (q - 1) - 1) :
    0 < orderOf (2 : ZMod q) ∧ orderOf (2 : ZMod q) ∣ q - 1 ∧
      q ^ 2 ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  set d := orderOf (2 : ZMod q)
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h2d : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) h2d
    omega
  have hfermat : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hd_dvd : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_dvd_iff] at hd_dvd
    omega
  have hpowd_z : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
  have h1le : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hq_dvd_d : q ∣ 2 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        hpowd_z, sub_self]
  obtain ⟨k, hk⟩ := hq_dvd_d
  have h2d_eq : 2 ^ d = 1 + k * q := by rw [mul_comm k q]; omega
  obtain ⟨m, hm⟩ := hd_dvd
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  have hm_lt : m < q := by
    have : m ≤ d * m := Nat.le_mul_of_pos_left m hd_pos
    omega
  have hq_not_m : ¬ q ∣ m := fun h => by
    have := Nat.le_of_dvd hm_pos h
    omega
  have hmod_big : 2 ^ (q - 1) ≡ 1 [MOD q ^ 2] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow (q - 1) 2 (by decide))).mpr hw).symm
  have hmod_lift : 2 ^ (q - 1) ≡ 1 + m * k * q [MOD q ^ 2] := by
    rw [hm, pow_mul, h2d_eq]
    exact one_add_mul_pow_modEq
  have hmod_mk : 1 + m * k * q ≡ 1 [MOD q ^ 2] := hmod_lift.symm.trans hmod_big
  have hdvd_mkq : q ^ 2 ∣ m * k * q := by
    have h1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + m * k * q)).mp hmod_mk.symm
    rwa [Nat.add_sub_cancel_left] at h1
  have hdvd_mk : q ∣ m * k := by
    rw [pow_two] at hdvd_mkq
    exact (mul_dvd_mul_iff_right hq.ne_zero).mp hdvd_mkq
  have hdvd_k : q ∣ k := (hq.dvd_mul.mp hdvd_mk).resolve_left hq_not_m
  obtain ⟨j, rfl⟩ := hdvd_k
  refine ⟨hd_pos, ⟨m, hm⟩, ⟨j, ?_⟩⟩
  have : 2 ^ d - 1 = q * j * q := by omega
  rw [this]
  ring

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H1

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1.H1 := by
  intro q hq5 hq hw
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by omega
  have hq_odd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd hq).resolve_left hq_ne2
  obtain ⟨hd_pos, hd_dvd, hsq_d⟩ := sq_dvd_order_pow_sub_one hq hq5 hw
  set d := orderOf (2 : ZMod q)
  rcases Nat.even_or_odd d with ⟨e, he⟩ | hd_odd
  · have hd_eq : d = 2 * e := by omega
    have he_pos : 0 < e := by omega
    have hnot_dvd : ¬ q ∣ 2 ^ e - 1 := by
      intro hdiv
      have h1le : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      have hz : (2 : ZMod q) ^ e = 1 := by
        have h0 : ((2 ^ e - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdiv
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h0
        exact h0
      have hdvd_e : d ∣ e := orderOf_dvd_of_pow_eq_one hz
      have := Nat.le_of_dvd he_pos hdvd_e
      omega
    have hfac : 2 ^ d - 1 = (2 ^ e - 1) * (2 ^ e + 1) := by
      have h1le : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      have h1le2 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      zify [h1le, h1le2]
      rw [hd_eq, pow_mul']
      ring
    have hsq_d' : q ^ 2 ∣ (2 ^ e - 1) * (2 ^ e + 1) := hfac ▸ hsq_d
    have hcop : Nat.Coprime (q ^ 2) (2 ^ e - 1) :=
      (hq.coprime_iff_not_dvd.mpr hnot_dvd).pow_left 2
    have hsq_add : q ^ 2 ∣ 2 ^ e + 1 := hcop.dvd_of_dvd_mul_left hsq_d'
    have hq_add : q ∣ 2 ^ e + 1 := dvd_trans (dvd_pow_self q (by decide)) hsq_add
    have hpow_neg1 : (2 : ZMod q) ^ e = -1 := by
      have h0 : ((2 ^ e + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_add
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hrec : (Even e ∧ q % 4 = 1) ∨ (Odd e ∧ (q % 8 = 1 ∨ q % 8 = 3)) := by
      rcases Nat.even_or_odd e with ⟨f, hf⟩ | ⟨f, hf⟩
      · left
        refine ⟨⟨f, hf⟩, ?_⟩
        have hsq_neg1 : IsSquare (-1 : ZMod q) := by
          refine ⟨(2 : ZMod q) ^ f, ?_⟩
          rw [← pow_add, ← hf, hpow_neg1]
        have h4ne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq_neg1
        omega
      · right
        refine ⟨⟨f, hf⟩, ?_⟩
        have hsq_neg2 : IsSquare (-2 : ZMod q) := by
          refine ⟨(2 : ZMod q) ^ (f + 1), ?_⟩
          calc
            (-2 : ZMod q) = (-1 : ZMod q) * (2 : ZMod q) := by ring
            _ = (2 : ZMod q) ^ e * (2 : ZMod q) := by rw [hpow_neg1]
            _ = (2 : ZMod q) ^ (f + 1) * (2 : ZMod q) ^ (f + 1) := by
                rw [← pow_add, ← pow_succ]
                congr 1
                omega
        exact (ZMod.exists_sq_eq_neg_two_iff hq_ne2).mp hsq_neg2
    exact Or.inr ⟨e, he_pos, hd_eq, hd_eq ▸ hd_dvd, hrec, hsq_add⟩
  · have hd_half : d ∣ (q - 1) / 2 := by
      have hcop2 : Nat.Coprime d 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => by
          obtain ⟨k, hk⟩ := h2d
          obtain ⟨j, hj⟩ := hd_odd
          omega).symm
      have h2mul : d ∣ 2 * ((q - 1) / 2) := by
        rwa [show 2 * ((q - 1) / 2) = q - 1 by omega]
      exact hcop2.dvd_of_dvd_mul_left h2mul
    have hsq2 : IsSquare (2 : ZMod q) := by
      obtain ⟨j, hj⟩ := hd_odd
      refine ⟨(2 : ZMod q) ^ (j + 1), ?_⟩
      have hpow : (2 : ZMod q) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod q)
      calc
        (2 : ZMod q) = 1 * (2 : ZMod q) := (one_mul _).symm
        _ = (2 : ZMod q) ^ d * (2 : ZMod q) := by rw [hpow]
        _ = (2 : ZMod q) ^ (j + 1) * (2 : ZMod q) ^ (j + 1) := by
            rw [← pow_add, hj, ← pow_succ]
            congr 1
            omega
    have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq_ne2).mp hsq2
    exact Or.inl ⟨hd_pos, hd_odd, hd_half, hmod8, hsq_d⟩
