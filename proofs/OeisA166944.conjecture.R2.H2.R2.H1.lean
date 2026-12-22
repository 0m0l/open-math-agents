import OMAReductions.R_OeisA166944_conjecture_R2_H2_R2

-- Step OeisA166944.conjecture.R2.H2.R2.H1: hypothesis H1 of reduction OeisA166944.conjecture.R2.H2.R2
-- Credit: @markgoho
-- H1 := ∀ r : ℕ, 661 ≤ r → r ≤ 2659 → d (r+2) = r →     let b := (r-2)/(2*(4*r+1).sqrt)     (((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < d n)).filter       (fun n ↦ n%2 ≠ 0)).card ≤ b-2*b/3

namespace OMAaux

open OeisA166944 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem aux : ∀ r : ℕ, r < 2660 → 661 ≤ r → d (r+2) = r →
    (((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < d n)).filter
      (fun n ↦ n%2 ≠ 0)).card ≤ (r-2)/(2*(4*r+1).sqrt)-2*((r-2)/(2*(4*r+1).sqrt))/3 := by
  decide +kernel

end OMAaux

theorem OMA.solution : OMA.R_OeisA166944_conjecture_R2_H2_R2.H1 := by
  intro r h1 h2 h3
  exact OMAaux.aux r (by omega) h1 h3
