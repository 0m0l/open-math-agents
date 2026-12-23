import OMAStatements.S_mo_302161

open Polynomial

namespace OMA.S_mo_302161

private theorem cusp_not_closed : ¬ IsIntegrallyClosed CuspRing := by
  intro hc
  let A := ↥CuspRing
  let : IsIntegrallyClosed A := hc
  let F := FractionRing A
  let i : A →+* F := algebraMap A F
  let p : A := ⟨X ^ 2, by
    change (X ^ 2 : Polynomial ℂ).coeff 1 = 0
    simp [coeff_X_pow]⟩
  let q : A := ⟨X ^ 3, by
    change (X ^ 3 : Polynomial ℂ).coeff 1 = 0
    simp [coeff_X_pow]⟩
  have hp : p ≠ 0 := by
    intro h
    have e := congrArg Subtype.val h
    change (X : Polynomial ℂ) ^ 2 = 0 at e
    exact (pow_ne_zero _ X_ne_zero) e
  have hi : Function.Injective i := IsFractionRing.injective A F
  have hip : i p ≠ 0 := fun h => hp (hi (h.trans (map_zero i).symm))
  let z : F := i q / i p
  have hz : z ^ 2 = i p := by
    dsimp only [z]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hip)]
    simp only [← map_pow, ← map_mul]
    apply congrArg i
    apply Subtype.ext
    change ((X : Polynomial ℂ) ^ 3) ^ 2 = X ^ 2 * (X ^ 2) ^ 2
    ring
  have hzInt : IsIntegral A z := by
    refine ⟨X ^ 2 - C p, monic_X_pow_sub_C p (by decide), ?_⟩
    change aeval z (X ^ 2 - C p) = 0
    simpa only [map_sub, aeval_X_pow, aeval_C] using sub_eq_zero.mpr hz
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hzInt
  change i r = i q / i p at hr
  have hprod : r * p = q := hi (by
    rw [map_mul]
    exact (eq_div_iff hip).mp hr)
  have he : (r : Polynomial ℂ) * X ^ 2 = X ^ 3 :=
    congrArg Subtype.val hprod
  have hrX : (r : Polynomial ℂ) = X := by
    apply mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero)
    calc
      (r : Polynomial ℂ) * X ^ 2 = X ^ 3 := he
      _ = X * X ^ 2 := by ring
  have hm : (r : Polynomial ℂ).coeff 1 = 0 := r.property
  rw [hrX, coeff_X_one] at hm
  exact one_ne_zero hm

end OMA.S_mo_302161

theorem OMA.solution : type_of% @OMA.S_mo_302161.main := by
  constructor
  · intro K _ _ t ht
    let f : K →+* Polynomial (Polynomial K) := C.comp C
    let x : Polynomial (Polynomial K) := C X
    let y : Polynomial (Polynomial K) := X
    simp only [map_pow]
    change ∃ a b c : Polynomial (Polynomial K),
      a * (y ^ 2 - x ^ 3 - f t) +
        b * (-(3 : Polynomial (Polynomial K)) * x ^ 2) +
        c * ((2 : Polynomial (Polynomial K)) * y) = 1
    have h3 : f ((3 : K)⁻¹) * 3 = 1 := by
      simpa only [map_mul, map_one, map_ofNat] using
        congrArg f (inv_mul_cancel₀ (show (3 : K) ≠ 0 by norm_num))
    have h2 : f ((2 : K)⁻¹) * 2 = 1 := by
      simpa only [map_mul, map_one, map_ofNat] using
        congrArg f (inv_mul_cancel₀ (show (2 : K) ≠ 0 by norm_num))
    refine ⟨-f t⁻¹, f t⁻¹ * f ((3 : K)⁻¹) * x, f t⁻¹ * f ((2 : K)⁻¹) * y, ?_⟩
    calc
      _ = f t⁻¹ * (f t + (1 - f ((3 : K)⁻¹) * 3) * x ^ 3 +
          (f ((2 : K)⁻¹) * 2 - 1) * y ^ 2) := by ring
      _ = 1 := by
        rw [h3, h2]
        simp only [sub_self, zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ ht, map_one]
  · exact OMA.S_mo_302161.cusp_not_closed
