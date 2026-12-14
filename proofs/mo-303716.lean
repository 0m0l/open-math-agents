import OMAStatements.S_mo_303716
import Mathlib

theorem OMA.ne0 (p : Polynomial (ZMod 2)) (k : ℕ) (hk : p.coeff k ≠ 0) :
    (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) p) ≠ 0 := by
  intro h
  apply hk
  have : p = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective (ZMod 2))).mp h
  simp [this]

theorem OMA.key {K : Type} [Field K] (X : K) (h2 : (2 : K) = 0) (hX : X ≠ 0)
    (hQ : (1 + X^8 + X^12 : K) ≠ 0) (hD : (1 + X^4 + X^6 : K) ≠ 0)
    (hE : (1 + X^2 + X^3 : K) ≠ 0) (hH : (1 + X + X^3 : K) ≠ 0)
    (hG : (X + X^3 + X^7 : K) ≠ 0) (hP : (X^2 + X^6 + X^14 : K) ≠ 0) :
    (X^2+X^6+X^14)/(1 + X^8 + X^12) + X = ((X+X^5+X^6+X^7)/(1+X^4+X^6))^2 + (X+X^5+X^6+X^7)/(1+X^4+X^6) ∧
    (X+X^5+X^6+X^7)/(1+X^4+X^6) = (X^3/(1+X^2+X^3))^2 + X ∧
    ((X^2+X^6+X^14)/(1 + X^8 + X^12))⁻¹ + X⁻¹ = ((1+X+X^2+X^6)/(X+X^3+X^7))^2 + (1+X+X^2+X^6)/(X+X^3+X^7) ∧
    (1+X+X^2+X^6)/(X+X^3+X^7) = (1/(1+X+X^3))^2 + X⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_add_div _ _ (pow_ne_zero 2 hD) hD, div_add' _ _ _ hQ,
      div_eq_div_iff hQ (mul_ne_zero (pow_ne_zero 2 hD) hD)]
    linear_combination (-X^31 - X^30 - 2*X^29 - 2*X^28 - 2*X^27 - 3*X^26 - 4*X^25 - 4*X^24 - 3*X^23 - 2*X^22 - 2*X^21 - 3*X^20 - 4*X^19 - 2*X^18 - 2*X^17 - 2*X^15 - X^14 - 2*X^13 - 2*X^11 - X^7) * h2
  · rw [div_pow, div_add' _ _ _ (pow_ne_zero 2 hE), div_eq_div_iff hD (pow_ne_zero 2 hE)]
    linear_combination (X^11 + X^9 + X^8) * h2
  · rw [inv_div, inv_eq_one_div, div_add_div _ _ hP hX, div_pow,
      div_add_div _ _ (pow_ne_zero 2 hG) hG,
      div_eq_div_iff (mul_ne_zero hP hX) (mul_ne_zero (pow_ne_zero 2 hG) hG)]
    linear_combination (-X^29 - 2*X^25 - 2*X^23 - X^22 - 2*X^21 - 2*X^19 - 2*X^18 - 4*X^17 - 3*X^16 - 2*X^15 - 2*X^14 - 3*X^13 - 4*X^12 - 4*X^11 - 3*X^10 - 2*X^9 - 2*X^8 - 2*X^7 - X^6 - X^5) * h2
  · rw [inv_eq_one_div, div_pow, div_add_div _ _ (pow_ne_zero 2 hH) hX,
      div_eq_div_iff hG (mul_ne_zero (pow_ne_zero 2 hH) hX)]
    linear_combination (X^6 + X^5 + X^3) * h2

theorem OMA.solution : type_of% @OMA.S_mo_303716.main := by
  intro h
  have hQ : (1 + RatFunc.X^8 + RatFunc.X^12 : RatFunc (ZMod 2)) ≠ 0 := by
    have := OMA.ne0 (1 + Polynomial.X^8 + Polynomial.X^12) 0 (by simp)
    simpa [RatFunc.algebraMap_X] using this
  have hD : (1 + RatFunc.X^4 + RatFunc.X^6 : RatFunc (ZMod 2)) ≠ 0 := by
    have := OMA.ne0 (1 + Polynomial.X^4 + Polynomial.X^6) 0 (by simp)
    simpa [RatFunc.algebraMap_X] using this
  have hE : (1 + RatFunc.X^2 + RatFunc.X^3 : RatFunc (ZMod 2)) ≠ 0 := by
    have := OMA.ne0 (1 + Polynomial.X^2 + Polynomial.X^3) 0 (by simp)
    simpa [RatFunc.algebraMap_X] using this
  have hH : (1 + RatFunc.X + RatFunc.X^3 : RatFunc (ZMod 2)) ≠ 0 := by
    have := OMA.ne0 (1 + Polynomial.X + Polynomial.X^3) 0 (by simp)
    simpa [RatFunc.algebraMap_X] using this
  have hG : (RatFunc.X + RatFunc.X^3 + RatFunc.X^7 : RatFunc (ZMod 2)) ≠ 0 := by
    have := OMA.ne0 (Polynomial.X + Polynomial.X^3 + Polynomial.X^7) 1 (by simp [Polynomial.coeff_X])
    simpa [RatFunc.algebraMap_X] using this
  have hP : (RatFunc.X^2 + RatFunc.X^6 + RatFunc.X^14 : RatFunc (ZMod 2)) ≠ 0 := by
    have := OMA.ne0 (Polynomial.X^2 + Polynomial.X^6 + Polynomial.X^14) 2 (by simp [Polynomial.coeff_X_pow])
    simpa [RatFunc.algebraMap_X] using this
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := by
    have : (algebraMap (ZMod 2) (RatFunc (ZMod 2))) 2 = 0 := by
      rw [show (2:ZMod 2) = 0 by decide, map_zero]
    rwa [map_ofNat] at this
  have hX : (RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨e1, e2, e3, e4⟩ := OMA.key (RatFunc.X : RatFunc (ZMod 2)) h2 hX hQ hD hE hH hG hP
  obtain ⟨n, hn, hx⟩ := (h (ZMod 2) _).mpr ⟨_, _, _, _, e1, e2, e3, e4⟩
  rw [div_eq_iff hQ] at hx
  have h4 : (Polynomial.X^2+Polynomial.X^6+Polynomial.X^14 : Polynomial (ZMod 2)) =
      Polynomial.X^(2^n) * (1+Polynomial.X^8+Polynomial.X^12) := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    simpa [RatFunc.algebraMap_X] using hx
  rcases n with _ | _ | n
  · omega
  · have := congrArg (fun p => Polynomial.coeff p 6) h4
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one] at this
  · have h5 : ¬ 2 ^ (n + 2) ≤ 2 := by
      have : 2 ^ 2 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have := congrArg (fun p => Polynomial.coeff p 2) h4
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul', h5] at this
