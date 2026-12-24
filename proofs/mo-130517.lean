import OMAStatements.S_mo_130517
import Mathlib

namespace OMA.S_mo_130517

open Polynomial

private theorem matrix_method : matrixMethod := by
  intro K _ _ _ n basis a b c d hd
  let L := Algebra.leftMulMatrix basis
  let q := (a - b*c)/d
  have hq : L d * L q = L a - L b * L c := by
    rw [← map_mul]
    have h : d*q = a-b*c := by dsimp [q]; field_simp
    rw [h, map_sub, map_mul]
  have inverse : L d⁻¹ * L d = 1 := by rw [← map_mul, inv_mul_cancel₀ hd, map_one]
  have hm : minpoly ℚ (L q) = minpoly ℚ q :=
    minpoly.algHom_eq L (Algebra.leftMulMatrix_injective basis) q
  refine ⟨L q, ?_, hm, ?_⟩
  · intro B
    constructor
    · intro h
      have hb : L d * B = L d * L q := h.trans hq.symm
      calc
        B = (L d⁻¹ * L d) * B := by rw [inverse, one_mul]
        _ = L d⁻¹ * (L d * L q) := by rw [mul_assoc, hb]
        _ = L q := by rw [← mul_assoc, inverse, one_mul]
    · rintro rfl
      exact hq
  · rw [hm]
    have h := minpoly.natDegree_le (A := ℚ) q
    rw [Module.finrank_eq_card_basis basis, Fintype.card_fin] at h
    exact h

private theorem deg_one_sub (z : ℂ) : degree (1-z) = degree z := by
  have scale (f : ℚ[X]) :
      (((-1 : ℚ[X]) ^ f.natDegree) * f.comp (-X)).natDegree = f.natDegree := by
    have hc : (-1 : ℚ[X]) ^ f.natDegree = C ((-1 : ℚ)^f.natDegree) := by simp
    rw [hc, natDegree_C_mul (by exact pow_ne_zero _ (by norm_num)), natDegree_comp]
    simp
  have hz : 1 - z = -z + algebraMap ℚ ℂ 1 := by simp; ring
  rw [degree, hz, minpoly.add_algebraMap, natDegree_comp, natDegree_X_sub_C,
    mul_one, minpoly.neg, scale, degree]

private theorem primitive_degree {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (hn : 0 < n) :
    degree z = n.totient := by
  rw [degree, ← cyclotomic_eq_minpoly_rat h hn, natDegree_cyclotomic]

private theorem input_output {z : ℂ} (hz : IsPrimitiveRoot z 288) (d k m : ℕ)
    (hd : IsPrimitiveRoot (z^d) 144) (he : d+k=31)
    (hk : degree (z^k) = m) : occurs m := by
  have hb : IsPrimitiveRoot (z^3) 96 := hz.pow_of_dvd (by decide) (by decide)
  have h4 : IsPrimitiveRoot (z^4) 72 := hz.pow_of_dvd (by decide) (by decide)
  have hc : IsPrimitiveRoot (z^28) 72 := by
    convert h4.pow_of_coprime 7 (by decide) using 1
    norm_num [← pow_mul]
  have hn : z ≠ 0 := hz.ne_zero (by decide)
  have hi : IsIntegral ℤ z := hz.isIntegral (by decide)
  have eqn : (z^d-z^3*z^28)/z^d = 1-z^k := by
    apply (div_eq_iff (pow_ne_zero _ hn)).mpr
    rw [sub_mul, one_mul, ← pow_add, ← pow_add, Nat.add_comm k d, he]
  refine ⟨z^d, z^3, z^28, z^d, pow_ne_zero _ hn, hi.pow _, hi.pow _, hi.pow _, hi.pow _,
    (primitive_degree hd (by decide)).trans (by decide +kernel),
    (primitive_degree hb (by decide)).trans (by decide +kernel),
    (primitive_degree hc (by decide)).trans (by decide +kernel),
    (primitive_degree hd (by decide)).trans (by decide +kernel), ?_, ?_⟩
  · rw [eqn]
    exact isIntegral_one.sub (hi.pow _)
  · rw [eqn, deg_one_sub, hk]

private theorem examples : occurs 32 ∧ occurs 96 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / 288)
  have hz : IsPrimitiveRoot z 288 := Complex.isPrimitiveRoot_exp 288 (by decide)
  have ht : IsPrimitiveRoot (z^2) 144 := hz.pow_of_dvd (by decide) (by decide)
  have h3 : IsPrimitiveRoot (z^3) 96 := hz.pow_of_dvd (by decide) (by decide)
  have hd10 : IsPrimitiveRoot (z^10) 144 := by
    convert ht.pow_of_coprime 5 (by decide) using 1
    norm_num [← pow_mul]
  have h21 : IsPrimitiveRoot (z^21) 96 := by
    convert h3.pow_of_coprime 7 (by decide) using 1
    norm_num [← pow_mul]
  exact ⟨input_output hz 10 21 32 hd10 (by decide)
      ((primitive_degree h21 (by decide)).trans (by decide +kernel)),
    input_output hz 2 29 96 ht (by decide)
      ((primitive_degree (hz.pow_of_coprime 29 (by decide)) (by decide)).trans (by decide +kernel))⟩

end OMA.S_mo_130517

theorem OMA.solution : type_of% @OMA.S_mo_130517.main :=
  ⟨OMA.S_mo_130517.matrix_method, OMA.S_mo_130517.examples⟩
