import OMAStatements.S_mo_286068
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_286068

theorem carries_eq (d f : Nat) (hd : 0 < d) : ∀ n, carries d f n = n*f/d
  | 0 => by simp [carries]
  | n+1 => by
    rw [carries, carries_eq d f hd n]
    have h : (n+1)*f = (n*f%d + f) + d*(n*f/d) := by
      have := Nat.mod_add_div (n*f) d
      rw [Nat.add_one_mul]; linarith
    rw [h, Nat.add_mul_div_left _ _ hd]; ring

end OMA_Helpers

open OMA.S_mo_286068 in
theorem OMA.solution : type_of% @OMA.S_mo_286068.main := by
  have hr : ∀ d e f m : Nat, 0 < d → restricted d e f m = (e*f)*m := by
    intro d e f m hd
    simp only [restricted, OMA_Helpers.carries_eq d f hd, Nat.mul_div_cancel_left _ hd]
    ring
  refine ⟨fun d e f m hd => ⟨hr d e f m hd, fun k => ?_⟩, ?_⟩
  · rw [hr d e f m hd]
    exact ⟨0, k, by ring⟩
  · intro e f he hf Q cls cor hsame hcor m d hd
    have hd' : 0 < e*f*d := by positivity
    have h1 : cls m d = cls ((e*f)*m) (e*f*d) :=
      hsame _ _ _ _ hd hd' ⟨0, 0, by ring⟩
    have h2 := hcor m (e*f*d) hd'
    rw [hr _ _ _ _ hd'] at h2
    rw [h1, h2]
