import OMAReductions.R_oeis_a228574_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a228574_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a228574_R1_H2_R1_H2_R1.H1
  intro h
  have hA : (Matrix.of fun i j : Fin 10 => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0) =
      !![1,0,1,1,0,0,1,0,1,1;
         0,1,1,0,0,1,0,1,1,0;
         1,1,0,0,1,0,1,1,0,0;
         1,0,0,1,0,1,1,0,0,1;
         0,0,1,0,1,1,0,0,1,0;
         0,1,0,1,1,0,0,1,0,1;
         1,0,1,1,0,0,1,0,1,0;
         0,1,1,0,0,1,0,1,0,0;
         1,1,0,0,1,0,1,0,0,1;
         1,0,0,1,0,1,0,0,1,0] := by
    decide +kernel
  rw [hA] at h
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  have e4 := congrFun e 4
  have e5 := congrFun e 5
  have e6 := congrFun e 6
  have e7 := congrFun e 7
  have e8 := congrFun e 8
  have e9 := congrFun e 9
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  funext i
  fin_cases i <;> (try simp) <;> omega
