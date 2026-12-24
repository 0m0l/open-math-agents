import OMAStatements.S_mo_289213
import Mathlib.Tactic

namespace OMA.S_mo_289213_proof

open OMA.S_mo_289213

private lemma rat_sq_ne_two (s : ℚ) : s ^ 2 ≠ 2 := by
  intro h
  have hq : (s.num : ℚ) ^ 2 = 2 * (s.den : ℚ) ^ 2 := by
    have hs : s = s.num / s.den := (Rat.num_div_den s).symm
    rw [hs] at h
    field_simp at h
    linear_combination h
  have hz : s.num ^ 2 = 2 * (s.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hn : s.num.natAbs ^ 2 = 2 * s.den ^ 2 := by
    zify
    simpa [sq_abs] using hz
  have hdvd1 : 2 ∣ s.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨s.den ^ 2, hn⟩
  rcases hdvd1 with ⟨k, hk⟩
  have hn2 : s.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hn
    linarith
  have hdvd2 : 2 ∣ s.den :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨k ^ 2, hn2⟩
  exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) ⟨k, hk⟩ hdvd2 s.reduced

private lemma disc_aff {K : Type*} [CommRing K] {d : K} (z : QuadExt K d) :
    discForm (phiAff z) = 4 * d * z.im ^ 2 := by
  simp only [discForm, phiAff, qNorm, qTrace]
  ring

private lemma disc_of_image {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {d : K}
    {P : K × K × K} (h : ∃ z : QuadExt K d, z.im ≠ 0 ∧ ProjEq P (phiAff z)) :
    ∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2 := by
  rcases h with ⟨z, hz, c, hc, hP⟩
  refine ⟨2 * z.im / c, div_ne_zero (mul_ne_zero h2 hz) hc, ?_⟩
  have hdisc := disc_aff z
  rw [hP] at hdisc
  have hscaled : c ^ 2 * discForm P = 4 * d * z.im ^ 2 := by
    simp only [discForm] at hdisc ⊢
    linear_combination hdisc
  field_simp [hc]
  linear_combination hscaled

private lemma image_of_disc {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {d : K}
    {P : K × K × K} (hZ : P.2.2 ≠ 0) (h : ∃ y : K, y ≠ 0 ∧ discForm P = d * y ^ 2) :
    ∃ z : QuadExt K d, z.im ≠ 0 ∧ ProjEq P (phiAff z) := by
  rcases h with ⟨y, hy, hdisc⟩
  set c : K := P.2.2⁻¹
  have hc : c ≠ 0 := inv_ne_zero hZ
  have hcZ : c * P.2.2 = 1 := inv_mul_cancel₀ hZ
  refine ⟨⟨c * P.2.1 / 2, c * y / 2⟩, div_ne_zero (mul_ne_zero hc hy) h2, c, hc, ?_⟩
  simp only [phiAff, qNorm, qTrace, Prod.mk.injEq]
  refine ⟨?_, mul_div_cancel₀ _ h2, hcZ.symm⟩
  have hd : P.2.1 ^ 2 - d * y ^ 2 = 4 * P.1 * P.2.2 := by
    simp only [discForm] at hdisc
    linear_combination hdisc
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  calc
    (c * P.2.1 / 2) ^ 2 - d * (c * y / 2) ^ 2
        = c ^ 2 * (P.2.1 ^ 2 - d * y ^ 2) / 4 := by
          field_simp [h2, h4]
          ring
    _ = c ^ 2 * (4 * P.1 * P.2.2) / 4 := by rw [hd]
    _ = c * P.1 * (c * P.2.2) := by field_simp [h4]
    _ = c * P.1 := by rw [hcZ, mul_one]

end OMA.S_mo_289213_proof

open OMA.S_mo_289213 OMA.S_mo_289213_proof in
theorem OMA.solution : type_of% @OMA.S_mo_289213.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K _ h2 d hd
    have hd0 : d ≠ 0 := fun h0 => hd 0 (by simpa using h0.symm)
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by norm_num]
      exact mul_ne_zero h2 h2
    have hconj : ∀ z : QuadExt K d, phiAff (qConj z) = phiAff z := by
      intro z
      simp [phiAff, qConj, qNorm, qTrace]
    refine ⟨hconj, ?_, ?_, ?_⟩
    · intro z₁ z₂
      constructor
      · intro h
        rcases z₁ with ⟨x₁, y₁⟩
        rcases z₂ with ⟨x₂, y₂⟩
        simp only [phiAff, qNorm, qTrace, Prod.mk.injEq] at h
        rcases h with ⟨hnorm, htrace, _⟩
        have hx : x₂ = x₁ := (mul_left_cancel₀ h2 htrace).symm
        have hy_prod : d * ((y₂ - y₁) * (y₂ + y₁)) = 0 := by
          rw [hx] at hnorm
          linear_combination hnorm
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hy_prod).resolve_left hd0) with hy | hy
        · left
          simp [hx, sub_eq_zero.mp hy]
        · right
          simp [qConj, hx, eq_neg_of_add_eq_zero_left hy]
      · rintro (rfl | rfl)
        · rfl
        · exact (hconj z₁).symm
    · intro z
      refine ⟨disc_aff z, ?_⟩
      rw [disc_aff]
      constructor
      · intro h
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero h4 hd0))
      · intro hz
        simp [hz]
    · intro P hZ
      exact ⟨disc_of_image h2, image_of_disc h2 hZ⟩
  · intro K _ h2 d
    refine ⟨?_, ?_, ?_⟩
    · intro p q z
      simp only [shuffledExpr, secantLine, phiAff, qAdd, qMul, qSub, qConj, qOfBase, qNorm, qTrace]
      constructor <;> ring
    · intro p q hpq
      refine ⟨?_, ?_, ?_⟩
      · simp only [secantLine, phiAff, qOfBase, qNorm, qTrace]
        ring
      · simp only [secantLine, phiAff, qOfBase, qNorm, qTrace]
        ring
      · intro α β γ hp hq
        simp only [phiAff, qOfBase, qNorm, qTrace] at hp hq
        have hdiff : (p - q) * (α * (p + q) + 2 * β) = 0 := by
          linear_combination hp - hq
        have hlin : α * (p + q) + 2 * β = 0 :=
          (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hpq)
        have hα : 2 * (α / 2) = α := mul_div_cancel₀ _ h2
        have hβ : β = -(p + q) * (α / 2) := by
          apply mul_left_cancel₀ h2
          linear_combination hlin + (p + q) * hα
        have hγ : γ = α * p * q := by
          linear_combination hp - p * hlin
        refine ⟨α / 2, hα.symm, hβ, ?_⟩
        linear_combination hγ - p * q * hα
    · intro α β γ
      constructor
      · simp [phiHom, qOfBase, qNorm, qAdd, qMul, qConj]
      · intro hα z
        simp [hα, phiAff]
  · intro K _ d a b c e
    constructor
    · intro u v
      simp only [phiHom, mobiusAct, pgl3Act, qAdd, qSmul, qConj, qMul, qNorm, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · intro P
      simp only [discForm, pgl3Act]
      ring
  · intro K _ h2 d₁ d₂ _ _ hsep P ⟨h₁, h₂⟩
    obtain ⟨y₁, _, hy₁⟩ := disc_of_image h2 h₁
    obtain ⟨y₂, hy₂, hy₂'⟩ := disc_of_image h2 h₂
    apply hsep (y₁ / y₂)
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hy₂)]
    calc
      y₁ ^ 2 * d₁ = discForm P := by rw [hy₁, mul_comm]
      _ = d₂ * y₂ ^ 2 := hy₂'
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      nlinarith [sq_nonneg s]
    · intro s hs
      nlinarith [sq_nonneg s]
    · norm_num [discForm]
    · refine ⟨⟨0, 1 / 2⟩, by norm_num, 1 / 2, by norm_num, ?_⟩
      norm_num [phiAff, qNorm, qTrace]
    · intro h
      obtain ⟨y, _, hy⟩ := disc_of_image (by norm_num : (2 : ℚ) ≠ 0) h
      apply rat_sq_ne_two (y / 2)
      norm_num [discForm] at hy
      linear_combination -hy / 4
