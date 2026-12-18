import OMAStatements.S_mo_203435

-- Use Mathlib Pell sequences for a = 55 (d = 3024 = 21*12^2): x = 2 xn, y = z = 24 yn gives x^2 = 4 + 21 y^2.
open Pell in
theorem OMA.solution : type_of% @OMA.S_mo_203435.main :=
  have a : 1 < 55 := by omega
  Set.infinite_of_injective_forall_mem (f := fun n => (2 * xn a (n+1), 24 * yn a (n+1), 24 * yn a (n+1)))
    (fun m n h => Nat.succ_injective <| (strictMono_y a).injective <| mul_left_cancel₀ (by omega) (congrArg (·.2.1) h)) fun n => by
    have h : _ - 3024 * _ * _ = 1 := pell_eq a (n+1)
    have := x_pos a (n+1)
    have := yn_ge_n a (n+1)
    refine ⟨?_, ?_, rfl, ?_⟩ <;> ring_nf at * <;> omega
