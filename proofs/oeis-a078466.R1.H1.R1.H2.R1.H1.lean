import OMAReductions.R_oeis_a078466_R1_H1_R1_H2_R1

open OMA.S_oeis_a078466

private def pair (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,n)
  | i+1 => let w := pair n i; (w.2, step w.1 w.2)

private theorem pair_eq (n i : ℕ) : pair n i = (x n (i+1), x n (i+2)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pair,ih]
    change (_,step _ _) = (_,x n (i+3))
    rw [x]

private def entry : List ℕ := [0,0,2,11,16,4,8,27,85,77,4,10,17,17,94,63,38,33,18,46,41,27,19,24,66,92,10,37,50,50,53,154,37,19,87,85,123,43,47,73,259,232,6,87,41,23,138,130,16,100,19,77,43,33,44,136,108,96,96,29,36,138,56,138,97,102,40,76,51,85,30,212,25,78,20,49,101,153,29,43,135,37,43,294,56,27,48,65,53,90,21,177,116,80,165,78,168,134,68,130]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
private theorem cert : ∀ j : Fin 100, let n := j.val+1; let s := entry[j.val]?.getD 0
    pair n s = pair n (s+12) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a078466_R1_H1_R1_H2_R1.H1 := by
  intro n hl hu
  let s := entry[n-1]?.getD 0
  have h := cert ⟨n-1,by omega⟩
  change pair (n-1+1) s = pair (n-1+1) (s+12) at h
  rw [Nat.sub_add_cancel hl] at h
  refine ⟨s,12,by decide,?_⟩
  intro i hi
  have hp : pair n i = pair n (i+12) := by
    induction i,hi using Nat.le_induction with
    | base => exact h
    | succ i _ ih =>
      rw [show i+1+12 = i+12+1 by omega]
      rw [pair]
      exact (congrArg (fun t : ℕ × ℕ => (t.2,step t.1 t.2)) ih).trans (pair.eq_2 n (i+12)).symm
  rw [pair_eq,pair_eq,Prod.mk.injEq] at hp
  rw [hp.1,hp.2]
