import OMAStatements.S_mo_265797
import Mathlib

open OMA.S_mo_265797

theorem OMA.solution : type_of% @OMA.S_mo_265797.main := by
  classical
  refine ⟨fun R _ _ _ => ?_, fun k _ _ => ?_⟩
  · have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hz (x : R) (hx : x ^ 2 = 0) : x = 0 := IsNilpotent.eq_zero ⟨2, hx⟩
    have hu (u : Mu R) : u.val = 1 := Units.ext (by
      have : (u.val : R) ^ 2 = 1 := by simpa using congrArg (fun a : Rˣ => (a : R)) u.2
      rw [Units.val_one]; exact sub_eq_zero.1 (hz _ (by linear_combination this - ((u.val : R) - 1) * h2)))
    exact ⟨⟨fun x y => Subtype.ext ((hz _ x.2).trans (hz _ y.2).symm)⟩, ⟨fun x y => Subtype.ext ((hu x).trans (hu y).symm)⟩⟩
  · have h2 : (2 : DualNumber k) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (TrivSqZeroExt.inlAlgHom k k k) (show (2 : k) = 0 from CharP.cast_eq_zero k 2)
    have he : (DualNumber.eps : DualNumber k) ≠ 0 := fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)
    have hs : (1 + DualNumber.eps : DualNumber k) * (1 + DualNumber.eps) = 1 := by
      linear_combination (DualNumber.eps : DualNumber k) * h2 + DualNumber.eps_mul_eps (R := k)
    refine ⟨⟨⟨⟨DualNumber.eps, by rw [sq, DualNumber.eps_mul_eps]⟩, ⟨0, by simp⟩, fun h => he (congrArg Subtype.val h)⟩⟩,
      ⟨⟨⟨Units.mkOfMulEqOne _ _ hs, Units.ext (by simpa [sq] using hs)⟩, ⟨1, by simp⟩,
        fun h => he (by simpa using congrArg (fun a : Mu (DualNumber k) => (a.val : DualNumber k)) h)⟩⟩,
      ⟨⟨fun x => x.1 = 1, fun b => ⟨if b then 1 else 0, by cases b <;> simp⟩, fun ⟨x, hx⟩ => Subtype.ext (by
          rcases IsIdempotentElem.iff_eq_zero_or_one.1 (show x * x = x by rw [← sq, hx]) with rfl | rfl <;> simp),
        fun b => by cases b <;> simp⟩⟩⟩
