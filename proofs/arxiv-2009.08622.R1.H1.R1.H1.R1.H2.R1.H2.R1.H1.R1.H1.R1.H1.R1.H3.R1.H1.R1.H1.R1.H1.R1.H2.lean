import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Gauss parity in `ℚ(T)`: clear denominators to `ℤ[T]`, take contents (Gauss lemma
`Polynomial.content_mul`) and `p`-adic valuations: `3 v_p(q)` is even. -/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

open Polynomial

lemma cont_ne {F : ℤ[X]} (h : F ≠ 0) : F.content ≠ 0 := by
  rwa [Ne, Polynomial.content_eq_zero_iff]

lemma pval_cont_zero (p : ℕ) (b : ℤ[X]) (hb : b.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ¬ (p : ℤ) ∣ b.content := by
  intro hd
  apply hb
  rw [Polynomial.dvd_content_iff_C_dvd, Polynomial.C_dvd_iff_dvd_coeff] at hd
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hd i

lemma clear (F : ℚ[X]) : ∃ m : ℤ, m ≠ 0 ∧ ∃ F₀ : ℤ[X], F₀.map (Int.castRingHom ℚ) = C (m : ℚ) * F := by
  obtain ⟨m, hm, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) F
  refine ⟨m, nonZeroDivisors.ne_zero hm, IsLocalization.integerNormalization (nonZeroDivisors ℤ) F, ?_⟩
  rw [← algebraMap_int_eq, h]
  simp [Polynomial.smul_eq_C_mul]


lemma nat_val (p : ℕ) (z : ℤ) : padicValInt p z = padicValNat p z.natAbs := rfl

theorem gauss_parity : ∀ p : ℕ, p.Prime → ∀ q : ℚ, q ≠ 0 → ∀ f b : ℤ[X],
    f.map (Int.castRingHom (ZMod p)) ≠ 0 → b.map (Int.castRingHom (ZMod p)) ≠ 0 →
    ∀ h : RatFunc ℚ,
      h ^ 2 * (algebraMap ℚ[X] (RatFunc ℚ)) (b.map (Int.castRingHom ℚ)) ^ 3 =
        (q : RatFunc ℚ) ^ 3 * (algebraMap ℚ[X] (RatFunc ℚ)) (f.map (Int.castRingHom ℚ)) →
      Even (padicValRat p q) := by
  intro p hp q hq f b hf hb h heq
  have := Fact.mk hp
  have hinj := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  set N := h.num with hNdef
  set D := h.denom with hDdef
  set B := b.map (Int.castRingHom ℚ) with hBdef
  set F := f.map (Int.castRingHom ℚ) with hFdef
  have hD : D ≠ 0 := RatFunc.denom_ne_zero h
  have haD : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 := by
    intro h0; exact hD (hinj (h0.trans (map_zero _).symm))
  have hh : h = algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D :=
    (RatFunc.num_div_denom h).symm
  have hqC : (q : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) (C q) := by
    rw [RatFunc.algebraMap_C]; exact (eq_ratCast RatFunc.C q).symm
  have hx : (algebraMap ℚ[X] (RatFunc ℚ) N / algebraMap ℚ[X] (RatFunc ℚ) D) ^ 2 *
      algebraMap ℚ[X] (RatFunc ℚ) D ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) N ^ 2 := by
    field_simp
  have heq2 : algebraMap ℚ[X] (RatFunc ℚ) (N ^ 2 * B ^ 3) =
      algebraMap ℚ[X] (RatFunc ℚ) (C q ^ 3 * F * D ^ 2) := by
    rw [hh, hqC] at heq
    simp only [map_mul, map_pow]
    linear_combination (algebraMap ℚ[X] (RatFunc ℚ) D ^ 2) * heq -
      (algebraMap ℚ[X] (RatFunc ℚ) B ^ 3) * hx
  have heq3 : N ^ 2 * B ^ 3 = C q ^ 3 * F * D ^ 2 := hinj heq2
  have hf0 : f ≠ 0 := by rintro rfl; exact hf (Polynomial.map_zero _)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (Polynomial.map_zero _)
  have hF0 : F ≠ 0 := fun h0 => hf0 (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int
    (h0.trans (Polynomial.map_zero _).symm))
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, zero_mul] at heq3
    have : C q ^ 3 * F * D ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by rwa [Ne, Polynomial.C_eq_zero])) hF0)
        (pow_ne_zero _ hD)
    exact this heq3.symm
  obtain ⟨m₁, hm₁, N₀, hN₀⟩ := clear N
  obtain ⟨m₂, hm₂, D₀, hD₀⟩ := clear D
  have key : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hZ : C (m₂ ^ 2 * (q.den : ℤ) ^ 3) * N₀ ^ 2 * b ^ 3 =
      C (m₁ ^ 2 * q.num ^ 3) * f * D₀ ^ 2 := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, hN₀, hD₀,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_natCast, ← hBdef, ← hFdef, key]
    simp only [map_mul, map_pow]
    linear_combination (C (m₁ : ℚ) ^ 2 * C (m₂ : ℚ) ^ 2 * C (q.den : ℚ) ^ 3) * heq3
  have hN₀0 : N₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hN₀
    exact mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]) hN0 hN₀.symm
  have hD₀0 : D₀ ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hD₀
    exact mul_ne_zero (by rwa [Ne, Polynomial.C_eq_zero, Int.cast_eq_zero]) hD hD₀.symm
  have hc := congrArg (fun P => (Polynomial.content P).natAbs) hZ
  simp only [Polynomial.content_mul, Polynomial.content_C_mul, Polynomial.content_C, pow_succ, pow_zero,
    one_mul, Int.natAbs_mul, ← Int.abs_eq_normalize, Int.natAbs_abs] at hc
  have hden0 : (q.den : ℤ).natAbs ≠ 0 := by simp [q.den_nz]
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have h1 : m₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm₁
  have h2 : m₂.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm₂
  have c1 : N₀.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hN₀0)
  have c2 : D₀.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hD₀0)
  have c3 : b.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hb0)
  have c4 : f.content.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (cont_ne hf0)
  have v3 : padicValNat p b.content.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => pval_cont_zero p b hb (Int.ofNat_dvd_left.mpr hd))
  have v4 : padicValNat p f.content.natAbs = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => pval_cont_zero p f hf (Int.ofNat_dvd_left.mpr hd))
  have hv := congrArg (padicValNat p) hc
  have hden1 : q.den ≠ 0 := q.den_nz
  have hm₁' : m₁.natAbs ≠ 0 := h1
  simp only [Int.natAbs_natCast] at hv hden0
  repeat rw [padicValNat.mul (by first | positivity | assumption | simp [*]) (by first | positivity | assumption | simp [*])] at hv
  have hr : padicValRat p q = padicValInt p q.num - padicValNat p q.den := rfl
  rw [hr, nat_val]
  rw [v3, v4] at hv
  rw [Int.even_iff]
  omega

end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.gauss_parity
