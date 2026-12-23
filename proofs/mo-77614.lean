import OMAStatements.S_mo_77614
import Mathlib

open OMA.S_mo_77614

theorem OMA.solution : type_of% @OMA.S_mo_77614.main := by
  have h1 : ∀ {R : Type} [CommRing R] (M : Mat2 R) (Q : BinQuad R),
      (BinQuad.act M Q).disc = (M.det * M.det) * Q.disc := by
    intro R _ M Q
    simp only [BinQuad.disc, BinQuad.act, Mat2.det]
    ring
  refine ⟨@h1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro R _ Q1 Q2 ⟨M, hdet, hact⟩
    subst hact
    rw [h1 M Q1, hdet, one_mul]
  · intro Q
    obtain ⟨a, b, c⟩ := Q
    show (b * b - 4 * a * c) % 4 = 0 ∨ (b * b - 4 * a * c) % 4 = 1
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' b
    · left
      have h : 2 * m * (2 * m) - 4 * a * c = 4 * (m * m - a * c) := by ring
      rw [h]
      exact Int.mul_emod_right 4 _
    · right
      have h : (2 * m + 1) * (2 * m + 1) - 4 * a * c = 1 + 4 * (m * m + m - a * c) := by ring
      rw [h, Int.add_mul_emod_self_left]
      rfl
  · intro R _ H u a b
    have e1 : H.sym (u * u * a) b = H.sym a b := by
      rw [H.sym_mul_L, H.sym_mul_L]
      cases H.sym u b <;> cases H.sym a b <;> rfl
    refine ⟨e1, ?_, ?_⟩
    · show xor (xor (H.sym (u * u * a) b) false) (xor false false) =
        xor (xor (H.sym a b) false) (xor false false)
      rw [e1]
    · show xor (xor (H.sym 1 (-1)) (xor (H.sym 1 a) false))
          (xor (xor (H.sym (-1) a) false) (xor false false)) =
        xor (H.sym (-1) a) (H.sym 1 (-1))
      rw [H.sym_one_L, H.sym_one_L]
      cases H.sym (-1) a <;> rfl
  · refine ⟨⟨1, 0, 11⟩, ⟨3, 2, 4⟩, ⟨3, -10, 3, 2⟩, 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [BinQuad.disc]
    · norm_num [Mat2.det]
    · norm_num
    · intro u v
      simp only [BinQuad.eval]
      ring
    · exact ⟨1, 0, by norm_num [BinQuad.eval]⟩
    · rintro ⟨u, v, h⟩
      have h' : 3 * (u * u) + 2 * (u * v) + 4 * (v * v) = 1 := h
      have h1' : (3 * u + v) * (3 * u + v) + 11 * (v * v) = 3 := by linear_combination 3 * h'
      have h2 : 0 ≤ (3 * u + v) * (3 * u + v) := mul_self_nonneg _
      have h3 : 0 ≤ v * v := mul_self_nonneg _
      have h4 : v * v = 0 := by omega
      have h5 : v = 0 := mul_self_eq_zero.mp h4
      rw [h5] at h'
      omega
    · rintro ⟨⟨m11, m12, m21, m22⟩, -, hact⟩
      have ha : 1 * (m11 * m11) + 0 * (m11 * m21) + 11 * (m21 * m21) = 3 :=
        congrArg BinQuad.a hact
      have h2 : 0 ≤ m11 * m11 := mul_self_nonneg _
      have h3 : 0 ≤ m21 * m21 := mul_self_nonneg _
      have h4 : m21 * m21 = 0 := by omega
      have h5 : m11 * m11 = 3 := by omega
      have h6 : m11 ≤ 1 := by nlinarith
      have h7 : -1 ≤ m11 := by nlinarith
      interval_cases m11 <;> omega
  · intro p hp n hn
    have hp0 : (p : ℤ) ≠ 0 := by
      have : p ≠ 0 := by omega
      exact_mod_cast this
    have cast : ∀ k : ℕ, Int.ofNat (p ^ k) = (p : ℤ) ^ k := fun k => Nat.cast_pow p k
    have key : ∀ (a b : ℕ) (x y : ℤ), (p : ℤ) ^ a * x = (p : ℤ) ^ b * y →
        ¬ (p : ℤ) ∣ y → a ≤ b := by
      intro a b x y h hy
      by_contra hlt
      push_neg at hlt
      apply hy
      have hpb : (p : ℤ) ^ b ≠ 0 := pow_ne_zero _ hp0
      have e : (p : ℤ) ^ b * ((p : ℤ) ^ (a - b) * x) = (p : ℤ) ^ b * y := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
        exact h
      have e2 : (p : ℤ) ^ (a - b) * x = y := mul_left_cancel₀ hpb e
      rw [← e2]
      exact Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
    have hfin : FiniteMultiplicity (p : ℤ) n :=
      Int.finiteMultiplicity_iff.2 ⟨by
        have : p ≠ 1 := by omega
        simpa using this, hn⟩
    obtain ⟨u, hu, hnu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    refine ⟨multiplicity (p : ℤ) n, u, ?_, hnu, ?_⟩
    · rw [cast]
      exact hu
    · intro k' u' h' hnu'
      rw [cast] at h'
      have hnu'' : ¬ (p : ℤ) ∣ u' := hnu'
      have e : (p : ℤ) ^ k' * u' = (p : ℤ) ^ multiplicity (p : ℤ) n * u := h'.symm.trans hu
      have hk : k' = multiplicity (p : ℤ) n :=
        le_antisymm (key _ _ _ _ e hnu) (key _ _ _ _ e.symm hnu'')
      refine ⟨hk, ?_⟩
      rw [hk] at e
      exact mul_left_cancel₀ (pow_ne_zero _ hp0) e
