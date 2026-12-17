import OMAReductions.R_OeisA166944_conjecture_R2_H2_R2

open OeisA166944

namespace A166944Finite

/-- Between nonunit increments the difference between the sequence and its
index is constant. The numerical certificate checks every transition. -/
private def offset (n : ℕ) : ℕ :=
  if n < 317 then
    if n < 45 then
      if n < 9 then
        if n < 2 then
          if n < 1 then
            0
          else
            1
        else
          if n < 5 then
            2
          else
            if n < 6 then
              4
            else
              6
      else
        if n < 18 then
          if n < 15 then
            12
          else
            if n < 17 then
              24
            else
              28
        else
          if n < 20 then
            36
          else
            if n < 24 then
              40
            else
              42
    else
      if n < 66 then
        if n < 48 then
          if n < 47 then
            84
          else
            88
        else
          if n < 51 then
            90
          else
            if n < 60 then
              96
            else
              100
      else
        if n < 150 then
          if n < 79 then
            132
          else
            if n < 141 then
              138
            else
              276
        else
          if n < 156 then
            300
          else
            if n < 315 then
              312
            else
              624
  else
    if n < 2667 then
      if n < 348 then
        if n < 340 then
          if n < 318 then
            628
          else
            630
        else
          if n < 342 then
            646
          else
            if n < 343 then
              648
            else
              658
      else
        if n < 1326 then
          if n < 663 then
            660
          else
            if n < 1323 then
              1320
            else
              2640
        else
          if n < 1339 then
            2652
          else
            if n < 2661 then
              2658
            else
              5316
    else
      if n < 2682 then
        if n < 2675 then
          if n < 2674 then
            5328
          else
            5334
        else
          if n < 2676 then
            5344
          else
            if n < 2680 then
              5346
            else
              5350
      else
        if n < 2710 then
          if n < 2705 then
            5352
          else
            if n < 2706 then
              5404
            else
              5406
        else
          if n < 2711 then
            5410
          else
            if n < 2712 then
              5416
            else
              5418

private def value (n : ℕ) : ℕ := n + offset n
private def jump (n : ℕ) : ℕ := value n - value (n - 1)

private def checks (n : ℕ) : Bool :=
  decide (2 ≤ n → value n = value (n - 1) +
    (if n % 2 = 0 then n else n - 2).gcd (value (n - 1))) &&
  decide (661 ≤ n → n ≤ 2659 → jump (n + 2) = n →
    n = 661 ∨ n = 1321 ∨ n = 2659)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem checked (n : ℕ) (hn : n ≤ 5318) : checks n = true := by
  have h : (List.range 5319).all checks = true := by decide +kernel
  exact List.all_eq_true.mp h n (List.mem_range.mpr (by omega))

private theorem value_correct (n : ℕ) (hn : n ≤ 5318) : a n = value n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ j =>
      rw [OMA.R_OeisA166944_conjecture_R2_H2_R2.RowlandJumpBudget.step (by omega)]
      have prev : j.succ.succ - 1 = j.succ := by omega
      rw [prev, ih (by omega)]
      have both := checked j.succ.succ hn
      simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at both
      simpa only [prev] using (both.1 (by omega)).symm

private theorem jump_correct (n : ℕ) (hn : n ≤ 5318) : d n = jump n := by
  unfold d jump
  rw [value_correct n hn, value_correct (n - 1) (by omega)]

private def oddCount (r : ℕ) : ℕ :=
  (((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < jump n)).filter
    (fun n ↦ n % 2 ≠ 0)).card

end A166944Finite

open A166944Finite

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA166944_conjecture_R2_H2_R2.H1 := by
  intro r hr₀ hr₁ hrecord
  have both := checked r (by omega)
  simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at both
  rw [jump_correct (r + 2) (by omega)] at hrecord
  have casesR := both.2 hr₀ hr₁ hrecord
  have same : ((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < d n)) =
      ((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < jump n)) := by
    apply Finset.filter_congr
    intro n hn
    obtain ⟨_, h⟩ := Finset.mem_Ioc.mp hn
    rw [jump_correct n (by omega)]
  dsimp only
  rw [same]
  change oddCount r ≤ (r-2)/(2*(4*r+1).sqrt) - 2*((r-2)/(2*(4*r+1).sqrt))/3
  rcases casesR with rfl | rfl | rfl <;> decide +kernel
