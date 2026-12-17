import OMAReductions.R_OeisA166944_conjecture_R2_H2_R2

/-! The finite odd-jump bound from #168994, following Shevelev's A166944
and the recurrence analysis of #19450. Shevelev lists the three record
values in arXiv:0910.4676, equation (3.1). Between nonunit jumps a(n)-n is
constant. Check its changes against the recurrence, then count on the
three qualifying intervals (r = 661, 1321, 2659). -/

namespace FiniteRowlandJumps

open OeisA166944
open OMA.R_OeisA166944_conjecture_R2_H2_R2.RowlandJumpBudget

private def changes : List (ℕ × ℕ) :=
  [(2712,5418), (2711,5416), (2710,5410), (2706,5406), (2705,5404),
   (2682,5352), (2680,5350), (2676,5346), (2675,5344), (2674,5334),
   (2667,5328), (2661,5316), (1339,2658), (1326,2652), (1323,2640),
   (663,1320), (348,660), (343,658), (342,648), (340,646),
   (318,630), (317,628), (315,624), (156,312), (150,300),
   (141,276), (79,138), (66,132), (60,100), (51,96),
   (48,90), (47,88), (45,84), (24,42), (20,40),
   (18,36), (17,28), (15,24), (9,12), (6,6),
   (5,4), (2,2), (1,1)]

private def value (n : ℕ) : ℕ :=
  n + ((changes.find? fun e => e.1 ≤ n).getD (0,0)).2

private def jump (n : ℕ) : ℕ := value n - value (n-1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem transitions : ∀ i < 5317,
    value (i+2) = value (i+1) + (if (i+2)%2 = 0 then i+2 else i).gcd (value (i+1)) := by
  decide +kernel

private theorem values (n : ℕ) (hn : n ≤ 5318) : a n = value n := by
  induction n with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ i =>
      rw [step (by omega), show i+1+1-1 = i+1 by omega, ih (by omega)]
      simpa only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel] using
        (transitions i (by omega)).symm

private theorem jumps {n : ℕ} (hn : n ≤ 5318) : d n = jump n := by
  unfold d jump
  rw [values n hn, values (n-1) (by omega)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem bounds : ∀ r < 2660, 661 ≤ r → jump (r+2) = r →
    let b := (r-2)/(2*(4*r+1).sqrt)
    (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < jump n)).filter
      (fun n => n%2 ≠ 0)).card ≤ b-2*b/3 := by
  decide +kernel

theorem verified : OMA.R_OeisA166944_conjecture_R2_H2_R2.H1 := by
  intro r hr hlo hd
  dsimp only
  have hf : ((Finset.Ioc (r+2) (2*r)).filter fun n => 1 < d n) =
      ((Finset.Ioc (r+2) (2*r)).filter fun n => 1 < jump n) := by
    apply Finset.filter_congr
    intro n hn
    have := (Finset.mem_Ioc.mp hn).2
    rw [jumps (by omega)]
  rw [hf]
  exact bounds r (by omega) hr ((jumps (by omega)).symm.trans hd)

end FiniteRowlandJumps

theorem OMA.solution : OMA.R_OeisA166944_conjecture_R2_H2_R2.H1 :=
  FiniteRowlandJumps.verified
