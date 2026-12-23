import OMAReductions.R_mse_5097283_R2

/-!
Finite part of Lhachimi's question https://math.stackexchange.com/questions/5097283.
Statement by @Dugongue, integer reduction by @bigdegenenergy.
The two indices are the quotient and remainder of n - 1 on division by 100.
This keeps each list short while checking the full interval in the kernel.
-/

private def matchesList (n : ℕ) : Bool :=
  decide ((2 ^ n - (3 ^ (n + 1) % 2 ^ n)) * 2 ^ n < 3 ^ n ↔
    n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 10)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table :
    (List.range 100).all (fun q =>
      (List.range 100).all (fun r => matchesList (100 * q + r + 1))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_5097283_R2.H1 := by
  intro n hn hu
  have hq : (n - 1) / 100 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have hr : (n - 1) % 100 ∈ List.range 100 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp table _ hq) _ hr
  rw [Nat.div_add_mod, Nat.sub_add_cancel hn] at h
  exact of_decide_eq_true h
