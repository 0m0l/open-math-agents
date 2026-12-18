import OMAStatements.S_mo_470757
import Mathlib
open OMA.S_mo_470757
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_470757.main := by
 refine ⟨-1,1,by omega, ⟨![0,0,1,0], by unfold wt; decide, by decide⟩, ?_⟩
 rintro m ⟨h1,h2⟩
 by_cases P : 0 ≤ m 0 <;> by_cases Q : 0 ≤ m 1 <;> by_cases R : 0 ≤ m 2 <;> by_cases S : 0 ≤ m 3 <;> try omega
 all_goals simp only [block, P,Q,R,S, not_true_eq_false, not_false_eq_true, false_implies, true_and, and_true, and_false, forall_const]
 all_goals constructor
 all_goals first
 | (intro A B C D; intros; subst_vars; first | (use 0,A,C,A+D <;> grind) | (use 0,0,0,0 <;> grind) | (use 0,0,C,D <;> grind) | (use -C,-D,0,0 <;> grind) | (use 0,A,0,0 <;> grind) | (use 0,A,0,B <;> grind) | (use -A,0,-B,0 <;> grind) | (use -A,0,0,0 <;> grind) | (use 0,0,C,0 <;> grind) | (use 0,0,0,B <;> grind))
 | (intro F; first | (use F,0,0,0 <;> grind) | (use 0,-F,0,0 <;> grind) | (use 0,0,-F,0 <;> grind) | (use 0,0,0,F <;> grind))
