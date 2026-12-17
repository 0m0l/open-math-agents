import OMAStatements.S_arxiv_2508_17485
import Mathlib

namespace OMA.P_arxiv_2508_17485

open Polynomial

lemma poly_key (A B D : ℂ[X]) (hA : A ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0)
    (h : A ^ 3 + B ^ 3 = D ^ 3) : ∃ z : ℂ, A = Polynomial.C z * D := by
  obtain ⟨d, a', b', c', ⟨ea, eb, ec⟩, ua, ub, uc⟩ :=
    fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3) (by norm_num) (by norm_num)
      A B D hA hB hD h
  obtain ⟨α, -, rfl⟩ := Polynomial.isUnit_iff.mp ua
  obtain ⟨γ, hγ, rfl⟩ := Polynomial.isUnit_iff.mp uc
  refine ⟨α / γ, ?_⟩
  rw [ea, ec, ← mul_assoc, ← Polynomial.C_mul, div_mul_cancel₀ _ hγ.ne_zero]

lemma algebraMap_const (z : ℂ) :
    algebraMap ℂ (RatFunc ℂ) z = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C z) := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ) z, Polynomial.algebraMap_apply]
  simp

lemma num_eq (x : RatFunc ℂ) :
    algebraMap ℂ[X] (RatFunc ℂ) x.num = x * algebraMap ℂ[X] (RatFunc ℂ) x.denom := by
  have h := RatFunc.num_div_denom x
  rwa [div_eq_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x))] at h

lemma rat_key (x y u : RatFunc ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0)
    (h : x ^ 3 + y ^ 3 = u ^ 3) : ∃ z : ℂ, x = algebraMap ℂ (RatFunc ℂ) z * u := by
  set φ := algebraMap ℂ[X] (RatFunc ℂ) with hφ
  set P := φ x.denom * φ y.denom * φ u.denom with hP
  have hP0 : P ≠ 0 := by
    simp only [hP, hφ, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x),
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero y)⟩,
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero u)⟩
  have ex := num_eq x
  have ey := num_eq y
  have eu := num_eq u
  set A := x.num * y.denom * u.denom
  set B := y.num * x.denom * u.denom
  set D := u.num * x.denom * y.denom
  have hA : φ A = x * P := by simp only [A, map_mul, hP]; rw [ex]; ring
  have hB : φ B = y * P := by simp only [B, map_mul, hP]; rw [ey]; ring
  have hD : φ D = u * P := by simp only [D, map_mul, hP]; rw [eu]; ring
  have hA0 : A ≠ 0 := by
    intro h0; apply mul_ne_zero hx hP0; rw [← hA, h0, map_zero]
  have hB0 : B ≠ 0 := by
    intro h0; apply mul_ne_zero hy hP0; rw [← hB, h0, map_zero]
  have hD0 : D ≠ 0 := by
    intro h0; apply mul_ne_zero hu hP0; rw [← hD, h0, map_zero]
  have heq : A ^ 3 + B ^ 3 = D ^ 3 := by
    apply RatFunc.algebraMap_injective
    rw [map_add, map_pow, map_pow, map_pow, hA, hB, hD]
    linear_combination P ^ 3 * h
  obtain ⟨z, hz⟩ := poly_key A B D hA0 hB0 hD0 heq
  refine ⟨z, ?_⟩
  have h1 : φ A = φ (Polynomial.C z * D) := by rw [hz]
  rw [hA, map_mul, hD, ← algebraMap_const, ← mul_assoc] at h1
  apply mul_right_cancel₀ hP0
  simp only [hP] at h1 ⊢
  linear_combination h1

theorem fermat_cubic_main : ∀ x : RatFunc ℂ,
    (∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z = x) ↔
      ∃ y : RatFunc ℂ, x ^ 3 + y ^ 3 = 1 := by
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - z ^ 3) (by norm_num : 0 < 3)
    refine ⟨algebraMap ℂ (RatFunc ℂ) w, ?_⟩
    rw [← map_pow, ← map_pow, ← map_add, hw, add_sub_cancel, map_one]
  · rintro ⟨y, hxy⟩
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, map_zero]⟩
    by_cases hy : y = 0
    · obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (by norm_num : 0 < 3)
      have hc0 : c ≠ 0 := by
        rintro rfl; norm_num at hc
      have hcu : algebraMap ℂ (RatFunc ℂ) c ≠ 0 := by
        rw [ne_eq, map_eq_zero]; exact hc0
      have h2 : x ^ 3 + 1 ^ 3 = (algebraMap ℂ (RatFunc ℂ) c) ^ 3 := by
        rw [← map_pow, hc, map_ofNat]
        rw [hy] at hxy
        norm_num at hxy
        rw [hxy]; norm_num
      obtain ⟨z, hz⟩ := rat_key x 1 _ hx one_ne_zero hcu h2
      exact ⟨z * c, by rw [map_mul, hz]⟩
    · obtain ⟨z, hz⟩ := rat_key x y 1 hx hy one_ne_zero (by rw [hxy, one_pow])
      exact ⟨z, by rw [hz, mul_one]⟩

end OMA.P_arxiv_2508_17485

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485.main :=
  OMA.P_arxiv_2508_17485.fermat_cubic_main
