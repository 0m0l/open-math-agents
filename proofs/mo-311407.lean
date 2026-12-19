import OMAStatements.S_mo_311407
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_311407

noncomputable section

private def affineFiberEquiv {L : Type*} [Field L] {P Q : L → Prop}
    (a b : L) (ha : a ≠ 0) (h : ∀ x, Q (a * x + b) ↔ P x) :
    { x : L // P x } ≃ { z : L // Q z } where
  toFun x := ⟨a * x.val + b, (h _).2 x.property⟩
  invFun z := ⟨(z.val - b) / a, (h _).1 (by
    have heq : a * ((z.val - b) / a) + b = z.val := by
      field_simp [ha]
      ring
    rw [heq]
    exact z.property)⟩
  left_inv x := by
    apply Subtype.ext
    change (a * x.val + b - b) / a = x.val
    field_simp [ha]
    ring
  right_inv z := by
    apply Subtype.ext
    change a * ((z.val - b) / a) + b = z.val
    field_simp [ha]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_311407.main := by
  constructor
  · intro K _ htwo
    have hfour : (4 : K) ≠ 0 := by
      have heq : (4 : K) = 2 * 2 := by ring
      rw [heq]
      exact mul_ne_zero htwo htwo
    refine ⟨?_, ?_, ?_⟩
    · intro d q hq
      rcases hq with ⟨hb, hc⟩
      constructor
      · simp [discriminantTransform]
      · change (-discriminant q).natDegree ≤ 2 * d
        rw [Polynomial.natDegree_neg]
        change (q.1 * q.1 - Polynomial.C 4 * q.2).natDegree ≤ 2 * d
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact Polynomial.natDegree_mul_le.trans (by omega)
        · exact (Polynomial.natDegree_C_mul_le _ _).trans hc
    · intro q
      have heq : discriminant (discriminantTransform q) = Polynomial.C 4 * discriminant q := by
        simp [discriminant, discriminantTransform]
        ring
      rw [heq]
      exact ⟨fun h hn => h (by simp [hn]), mul_ne_zero (Polynomial.C_ne_zero.mpr hfour)⟩
    · intro L _ φ q y
      have htwoL : (2 : L) ≠ 0 := by
        simpa only [map_ofNat] using (map_ne_zero φ).2 htwo
      let b := q.1.eval₂ φ y
      have h (x : L) :
          quadraticValue φ (discriminantTransform q) (2 * x + b) y =
            (2 * 2 : L) * quadraticValue φ q x y := by
        simp [quadraticValue, discriminantTransform, discriminant, b,
          Polynomial.eval₂_zero, Polynomial.eval₂_sub, Polynomial.eval₂_mul, map_ofNat]
        ring
      have hr (x : L) :
          quadraticValue φ (discriminantTransform q) (2 * x + b) y = 0 ↔
            quadraticValue φ q x y = 0 := by
        rw [h, mul_eq_zero]
        simp [htwoL]
      exact ⟨affineFiberEquiv 2 b htwoL hr, fun _ => rfl, fun _ => rfl⟩
  · intro K _ htwo
    constructor
    · intro q
      constructor
      · exact Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero 2 q.property))
      · apply Subtype.ext
        simp [artinSchreierTransform]
    · intro L _ φ q y
      have htwoL : (2 : L) = 0 := by
        simpa only [map_ofNat, map_zero] using congrArg (fun a : K => φ a) htwo
      let b := φ q.val.1
      have hb : b ≠ 0 := (map_ne_zero φ).2 q.property
      have hinv : b⁻¹ ≠ 0 := inv_ne_zero hb
      have h (x : L) :
          quadraticValue φ (asQuadratic (artinSchreierTransform q)) (b⁻¹ * x + 0) y =
            (b ^ 2)⁻¹ * quadraticValue φ (asQuadratic q) x y := by
        simp only [quadraticValue, asQuadratic, artinSchreierTransform, Polynomial.eval₂_C,
          Polynomial.eval₂_mul, Polynomial.eval₂_one, map_one, map_inv₀, map_pow, one_mul,
          add_zero]
        change (b⁻¹ * x) ^ 2 + b⁻¹ * x + (b ^ 2)⁻¹ * q.val.2.eval₂ φ y =
          (b ^ 2)⁻¹ * (x ^ 2 + b * x + q.val.2.eval₂ φ y)
        field_simp [hb] <;> ring
      have hr (x : L) :
          quadraticValue φ (asQuadratic (artinSchreierTransform q)) (b⁻¹ * x + 0) y = 0 ↔
            quadraticValue φ (asQuadratic q) x y = 0 := by
        rw [h, mul_eq_zero]
        simp [hb]
      refine ⟨affineFiberEquiv b⁻¹ 0 hinv hr, ?_, ?_, ?_⟩
      · intro x
        change b⁻¹ * x.val + 0 = b⁻¹ * x.val
        exact add_zero _
      · intro z
        change (z.val - 0) / b⁻¹ = b * z.val
        simp [div_eq_mul_inv, mul_comm]
      · intro z
        refine ⟨fun heq => one_ne_zero (add_left_cancel (heq.trans (add_zero _).symm)), ?_⟩
        have hz : quadraticValue φ (asQuadratic (artinSchreierTransform q)) z.val y = 0 :=
          z.property
        calc
          _ = quadraticValue φ (asQuadratic (artinSchreierTransform q)) z.val y +
              (2 : L) * (z.val + 1) := by
                simp [quadraticValue, asQuadratic, artinSchreierTransform, Polynomial.eval₂_C]
                ring
          _ = 0 := by rw [hz, htwoL, zero_mul, zero_add]
