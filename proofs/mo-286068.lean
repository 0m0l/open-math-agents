import OMAStatements.S_mo_286068
import Mathlib
namespace OMA.P_mo_286068
open OMA.S_mo_286068
/-- The carries telescope: `carries d f j = j*f/d`. -/
theorem carries_eq (d f : Nat) (hd : 0 < d) : ∀ j, carries d f j = j * f / d
  | 0 => by simp [carries]
  | j + 1 => by
    rw [carries, carries_eq d f hd j]
    have h1 : (j + 1) * f = (j * f % d + f) + d * (j * f / d) := by
      have := Nat.mod_add_div (j * f) d; rw [Nat.succ_mul]; omega
    rw [h1, Nat.add_mul_div_left _ _ hd]; ring
end OMA.P_mo_286068
/-- The carries telescope to f, so restriction multiplies by ef; corestriction is read off at denominator d·ef where cls m d = cls (ef·m) (d·ef). -/
theorem OMA.solution : type_of% @OMA.S_mo_286068.main := by
  have hr : ∀ d e f m : Nat, 0 < d → OMA.S_mo_286068.restricted d e f m = (e*f)*m := by
    intro d e f m hd
    simp only [OMA.S_mo_286068.restricted, OMA.P_mo_286068.carries_eq d f hd,
      Nat.mul_div_cancel_left _ hd]
    ring
  refine ⟨fun d e f m hd => ⟨hr d e f m hd, fun k => ?_⟩, ?_⟩
  · rw [hr d e f m hd]
    exact ⟨0, k, by ring⟩
  · intro e f he hf Q cls cor hcls hcor m d hd
    have hef : 0 < e * f := Nat.mul_pos he hf
    have hd' : 0 < d * (e * f) := Nat.mul_pos hd hef
    have key := hcor m (d * (e * f)) hd'
    rw [hr _ _ _ _ hd'] at key
    have hs : cls (e * f * m) (d * (e * f)) = cls m d :=
      hcls _ _ _ _ hd' hd ⟨0, 0, by ring⟩
    rw [hs] at key
    exact key
