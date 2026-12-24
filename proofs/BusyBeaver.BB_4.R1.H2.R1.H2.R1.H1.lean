import OMAReductions.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1
open Turing Turing.BusyBeaver

theorem OMA.solution : OMA.R_BusyBeaver_BB_4_R1_H2_R1_H2_R1.H1 := by
  rintro M _ ⟨i,j,z6,_,c,hi,_,hj,_⟩ z3
  obtain ⟨n,hn⟩ := (Machine.isHalting_iff_exists_haltsAt M).mp z3
  let F (x : Option (Cfg (Fin 2) (Fin 4))) := x.bind M.step
  let z0 : Option (Cfg (Fin 2) (Fin 4)) := some (Machine.init [])
  change F^[i] z0 = some c at hi
  change F^[j] z0 = some c at hj
  let d := j-i
  have hd : 0 < d := Nat.sub_pos_of_lt z6
  have z4 : F^[d] (some c) = some c := by
    rw [← hi, ← Function.iterate_add_apply, show d+i=j by dsimp [d]; omega]
    exact hj.trans hi.symm
  have z2 (r : ℕ) : F^[d*r+i] z0 = some c := by
    induction r with
    | zero => simpa using hi
    | succ r ih =>
      rw [show d*(r+1)+i = d+(d*r+i) by ring, Function.iterate_add_apply, ih, z4]
  have z5 : n+1 ≤ d*(n+1)+i := by
    have := Nat.le_mul_of_pos_left (n+1) hd
    omega
  have z1 := Machine.multiStep_eq_none_mono (M:=M) hn z5
  change F^[d*(n+1)+i] z0 = none at z1
  rw [z2] at z1
  contradiction
