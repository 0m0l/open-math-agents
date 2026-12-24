import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Local part of the two-descent over `K = ℚ(T)`.  Write `x = p / q` in lowest terms.
Take `z = q (p - q θ)` and `w = 1 / q`.  Then `y q²` is integral (its square is
`q (p³ + A p q² + B q³)`), and `(y q²)² = z z'` with `z' = p² + p q θ + q² (θ² + A)`.
With the ideal `a = (z, y q²)` we get `a² = z (z, y q², z')`, and the discriminant
`d = -(4 A³ + 27 B²)` lies in `(z, z')` (explicit Bezout identities), so
`d (z) ≤ a² ≤ (z)`.
-/

namespace OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

open Polynomial

theorem key {R : Type*} [CommRing R] (θ A Bc p q α β Y : R)
    (hθ : θ ^ 3 + A * θ + Bc = 0) (hαβ : α * p + β * q = 1)
    (hY : Y ^ 2 = q * (p - q * θ) * (p ^ 2 + p * q * θ + q ^ 2 * (θ ^ 2 + A))) :
    Ideal.span {-(4 * A ^ 3 + 27 * Bc ^ 2)} * Ideal.span {q * (p - q * θ)} ≤
        (Ideal.span {q * (p - q * θ), Y}) ^ 2 ∧
      Ideal.span {-(4 * A ^ 3 + 27 * Bc ^ 2)} * (Ideal.span {q * (p - q * θ), Y}) ^ 2 ≤
        Ideal.span {q * (p - q * θ)} := by
  set z := q * (p - q * θ) with hz
  set z' := p ^ 2 + p * q * θ + q ^ 2 * (θ ^ 2 + A) with hz'
  set d := -(4 * A ^ 3 + 27 * Bc ^ 2) with hd
  set v := -(6 * A * θ ^ 2 - 9 * Bc * θ + 4 * A ^ 2) with hv
  set γ := 2 * β - β ^ 2 * q - α ^ 2 * (p * θ + q * (θ ^ 2 + A)) with hγ
  have e1 : q ^ 3 * d = v * (q * z' - z * (p + 2 * q * θ)) := by
    linear_combination q ^ 3 * (18 * A * θ - 27 * Bc) * hθ
  have e2 : α ^ 2 * z' + q * γ = 1 := by
    linear_combination (α * p + 1 - β * q) * hαβ
  set S := d * (α ^ 6 * z' ^ 2 + 3 * α ^ 4 * z' * q * γ + 3 * α ^ 2 * q ^ 2 * γ ^ 2) +
    γ ^ 3 * v * q with hS
  set T := -(γ ^ 3 * v * (p + 2 * q * θ)) with hT
  have e3 : d = z' * S + z * T := by
    linear_combination γ ^ 3 * e1 -
      d * ((α ^ 2 * z' + q * γ) ^ 2 + (α ^ 2 * z' + q * γ) + 1) * e2
  have e4 : d * z = Y * Y * S + z * z * T := by
    linear_combination z * e3 - S * hY
  have hzI : z ∈ Ideal.span {z, Y} := Ideal.subset_span (Set.mem_insert _ _)
  have hYI : Y ∈ Ideal.span {z, Y} :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  constructor
  · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem, pow_two, e4]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hYI hYI))
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hzI hzI))
  · refine le_trans (show Ideal.span {d} * (Ideal.span {z, Y}) ^ 2 ≤ (Ideal.span {z, Y}) ^ 2 by
      first | exact Ideal.mul_le_left | exact Ideal.mul_le_right) ?_
    rw [pow_two, Ideal.span_pair_mul_span_pair, Ideal.span_le]
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    rcases ht with rfl | rfl | rfl | rfl
    · exact Dvd.intro _ rfl
    · exact Dvd.intro _ rfl
    · exact Dvd.intro_left _ rfl
    · exact ⟨z', by rw [← pow_two, hY]⟩


end OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

open Polynomial
open OMA.S_arxiv_2009_08622

open Classical in
theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro P hP g
  set A' : ℚ[X] := P.1.map (Int.castRingHom ℚ) with hA'
  set B' : ℚ[X] := P.2.map (Int.castRingHom ℚ) with hB'
  have hg : g = X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ := rfl
  have ha4 : (genericCurve P).a₄ = algebraMap ℚ[X] (RatFunc ℚ) A' := rfl
  have ha6 : (genericCurve P).a₆ = algebraMap ℚ[X] (RatFunc ℚ) B' := rfl
  refine ⟨-(4 * A' ^ 3 + 27 * B' ^ 2), ?_, ?_⟩
  · intro h0
    apply hP
    have hΔ : (genericCurve P).Δ =
        algebraMap ℚ[X] (RatFunc ℚ) (16 * (-(4 * A' ^ 3 + 27 * B' ^ 2))) := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha4, ha6, map_mul, map_neg, map_add, map_pow,
        map_ofNat]
      have h1 : (genericCurve P).a₁ = 0 := rfl
      have h2 : (genericCurve P).a₂ = 0 := rfl
      have h3 : (genericCurve P).a₃ = 0 := rfl
      rw [h1, h2, h3]
      ring
    rw [hΔ, h0, mul_zero, map_zero]
  intro x y hxy hy
  have heq : y ^ 2 = x ^ 3 + algebraMap ℚ[X] (RatFunc ℚ) A' * x + algebraMap ℚ[X] (RatFunc ℚ) B' := by
    have he := (WeierstrassCurve.Affine.equation_iff x y).mp hxy.1
    have h1 : (genericCurve P).a₁ = 0 := rfl
    have h2 : (genericCurve P).a₂ = 0 := rfl
    have h3 : (genericCurve P).a₃ = 0 := rfl
    rw [h1, h2, h3, ha4, ha6] at he
    linear_combination he
  set p := x.num with hp
  set q := x.denom with hq
  have hq0 : algebraMap ℚ[X] (RatFunc ℚ) q ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  have hx : algebraMap ℚ[X] (RatFunc ℚ) q * x = algebraMap ℚ[X] (RatFunc ℚ) p := by
    have := RatFunc.num_div_denom x
    rw [div_eq_iff hq0] at this
    rw [this]; ring
  obtain ⟨α, β, hαβ⟩ := RatFunc.isCoprime_num_denom x
  let L := AdjoinRoot g
  let O := integralClosure ℚ[X] L
  let iL : ℚ[X] →+* L := algebraMap ℚ[X] L
  have hiL : ∀ r, iL r = AdjoinRoot.of g (algebraMap ℚ[X] (RatFunc ℚ) r) := fun r => rfl
  set θ : L := AdjoinRoot.root g with hθdef
  have hθL : θ ^ 3 + iL A' * θ + iL B' = 0 := by
    have := AdjoinRoot.eval₂_root g
    rw [hg] at this
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at this
    rw [hiL, hiL, ← ha4, ← ha6]
    exact this
  have hθint : IsIntegral ℚ[X] θ := by
    refine ⟨X ^ 3 + C A' * X + C B', by monicity!, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact hθL
  set N : ℚ[X] := q * (p ^ 3 + A' * p * q ^ 2 + B' * q ^ 3) with hN
  set YL : L := AdjoinRoot.of g y * iL q ^ 2 with hYLdef
  have hK : (y * algebraMap ℚ[X] (RatFunc ℚ) q ^ 2) ^ 2 = algebraMap ℚ[X] (RatFunc ℚ) N := by
    simp only [hN, map_mul, map_add, map_pow]
    linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q) ^ 4 * heq +
      (algebraMap ℚ[X] (RatFunc ℚ) q * ((algebraMap ℚ[X] (RatFunc ℚ) q) ^ 2 * x ^ 2 +
        algebraMap ℚ[X] (RatFunc ℚ) q * x * algebraMap ℚ[X] (RatFunc ℚ) p +
        (algebraMap ℚ[X] (RatFunc ℚ) p) ^ 2) +
        algebraMap ℚ[X] (RatFunc ℚ) A' * (algebraMap ℚ[X] (RatFunc ℚ) q) ^ 3) * hx
  have hYL : YL ^ 2 = iL N := by
    rw [hYLdef, hiL, hiL, ← map_pow, ← map_mul, ← map_pow, hK]
  have hYint : IsIntegral ℚ[X] YL := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hYL]; exact isIntegral_algebraMap
  let θO : O := ⟨θ, hθint⟩
  let YO : O := ⟨YL, hYint⟩
  let iO : ℚ[X] →+* O := algebraMap ℚ[X] O
  have hcoe : ∀ r, ((iO r : O) : L) = iL r := fun r => rfl
  have hθO : θO ^ 3 + iO A' * θO + iO B' = 0 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_zero]
    rw [hcoe, hcoe]
    exact hθL
  have hpxL : iL q * AdjoinRoot.of g x = iL p := by
    rw [hiL, hiL, ← map_mul, hx]
  have hYO : YO ^ 2 = iO q * (iO p - iO q * θO) *
      (iO p ^ 2 + iO p * iO q * θO + iO q ^ 2 * (θO ^ 2 + iO A')) := by
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub]
    rw [hcoe, hcoe, hcoe]
    have hθc : (θO : L) = θ := rfl
    show YL ^ 2 = _
    rw [hθc, hYL, hN]
    simp only [map_mul, map_add, map_pow]
    linear_combination (iL q) ^ 4 * hθL
  have hαβO : iO α * iO p + iO β * iO q = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hαβ]
    exact map_one _
  obtain ⟨k1, k2⟩ := OMA.P_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.key θO (iO A') (iO B') (iO p) (iO q) (iO α) (iO β) YO hθO hαβO hYO
  set ZO : O := iO q * (iO p - iO q * θO) with hZO
  have hZL : (ZO : L) = iL q * (iL p - iL q * θ) := by
    rw [hZO]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub]
    rw [hcoe, hcoe]
  have hqL : IsUnit (iL q) := by
    rw [hiL]; exact (isUnit_iff_ne_zero.mpr hq0).map _
  have hYunit : IsUnit YL := by
    rw [hYLdef]
    exact ((isUnit_iff_ne_zero.mpr hy).map _).mul (hqL.pow 2)
  have hZZ' : (ZO : L) * (iL p ^ 2 + iL p * iL q * θ + iL q ^ 2 * (θ ^ 2 + iL A')) = YL ^ 2 := by
    have := congrArg Subtype.val hYO
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_sub] at this
    rw [hcoe, hcoe, hcoe] at this
    rw [hZL]
    exact this.symm
  have hZunit : IsUnit (ZO : L) := by
    have h2 : IsUnit ((ZO : L) * (iL p ^ 2 + iL p * iL q * θ + iL q ^ 2 * (θ ^ 2 + iL A'))) := by
      rw [hZZ']; exact hYunit.pow 2
    exact isUnit_of_mul_isUnit_left h2
  have hZeta : (⟨(ZO : L), ZO.2⟩ : O) = ZO := rfl
  have hdmap : algebraMap ℚ[X] O (-(4 * A' ^ 3 + 27 * B' ^ 2)) =
      -(4 * iO A' ^ 3 + 27 * iO B' ^ 2) := by
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    rfl
  refine ⟨(ZO : L), AdjoinRoot.of g (algebraMap ℚ[X] (RatFunc ℚ) q)⁻¹, hZunit, ?_, ZO.2,
    Ideal.span {ZO, YO}, 1, ?_, ?_⟩
  · have hqi : iL q * AdjoinRoot.of g (algebraMap ℚ[X] (RatFunc ℚ) q)⁻¹ = 1 := by
      rw [hiL, ← map_mul, mul_inv_cancel₀ hq0, map_one]
    rw [hZL]
    linear_combination (-(AdjoinRoot.of g x - θ) * (1 + iL q *
      AdjoinRoot.of g (algebraMap ℚ[X] (RatFunc ℚ) q)⁻¹)) * hqi +
      (iL q * (AdjoinRoot.of g (algebraMap ℚ[X] (RatFunc ℚ) q)⁻¹) ^ 2) * hpxL
  · rw [pow_one, hdmap, hZeta]
    exact k1
  · rw [pow_one, hdmap, hZeta]
    exact k2

