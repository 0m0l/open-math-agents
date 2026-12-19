import OMAStatements.S_mo_401026
import Mathlib

-- Problem: mo-401026
-- Upstream: https://mathoverflow.net/questions/401026
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_401026

theorem OMA.solution : type_of% @OMA.S_mo_401026.main := by
  have eqOf (M : Type) [CommMonoid M] (x y : M) :
      of M x = of M y ↔ ∃ z : M, x * z = y * z := by
    change Quotient.mk (grothSetoid M) (x, 1) = Quotient.mk (grothSetoid M) (y, 1) ↔ _
    rw [Quotient.eq]
    change (∃ z : M, x * 1 * z = y * 1 * z) ↔ _
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M N _ _ i hi a
    induction a using Quotient.ind with
    | _ p =>
      obtain ⟨x, hx⟩ := hi p.1
      obtain ⟨y, hy⟩ := hi p.2
      refine ⟨Quotient.mk (grothSetoid M) (x, y), ?_⟩
      change Quotient.mk (grothSetoid N) (i x, i y) = _
      rw [hx, hy]
  · intro M _ x y
    refine ⟨eqOf M x y, fun h => ?_⟩
    rw [mul_pow, inv_pow, ← map_pow, ← map_pow, h, mul_inv_cancel]
  · refine ⟨ℤ, inferInstance, 1, -1, by norm_num, by norm_num, ?_⟩
    rw [(eqOf ℤ 1 (-1)).mpr ⟨0, by simp⟩, mul_inv_cancel]
  · intro M G _ _ P
    let Q : Groth M →* G :=
      { toFun := Quotient.lift (fun p : M × M => P p.1 / P p.2)
          (fun p q ⟨c, hc⟩ => by
            apply div_eq_div_iff_mul_eq_mul.mpr
            apply mul_right_cancel (b := P c)
            simpa only [map_mul] using congrArg P hc)
        map_one' := by
          change P 1 / P 1 = 1
          simp
        map_mul' := by
          intro a b
          induction a using Quotient.ind with
          | _ p =>
            induction b using Quotient.ind with
            | _ q =>
              change P (p.1 * q.1) / P (p.2 * q.2) = P p.1 / P p.2 * (P q.1 / P q.2)
              rw [map_mul, map_mul, div_mul_div_comm] }
    refine ⟨Q, ?_, ?_⟩
    · ext x
      change P x / P 1 = P x
      simp
    · intro R hR
      have hr (x : M) : R (of M x) = P x := DFunLike.congr_fun hR x
      ext a
      induction a using Quotient.ind with
      | _ p =>
        have hp : Quotient.mk (grothSetoid M) p = of M p.1 * (of M p.2)⁻¹ := by
          exact Quotient.sound ⟨1, by simp⟩
        change R (Quotient.mk (grothSetoid M) p) = P p.1 / P p.2
        rw [hp, map_mul, map_inv, hr, hr, div_eq_mul_inv]
