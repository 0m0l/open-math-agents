import OMAReductions.R_oeis_a317357_R1_H2_R1_H2_R1

-- Credit: @vavo

private def factors : List ℕ :=
  [ 0, 0, 0, 0, 2, 0, 3, 0, 2, 3, 5, 0, 2, 0, 7, 3, 2, 0, 3, 0,
    2, 7, 11, 0, 2, 5, 13, 3, 2, 0, 3, 0, 2, 3, 17, 5, 2, 0, 19, 13,
    2, 0, 3, 0, 2, 3, 23, 0, 2, 7, 5, 3, 2, 0, 3, 5, 2, 19, 29, 0,
    2, 0, 31, 3, 2, 5, 3, 0, 2, 3, 5, 0, 2, 0, 37, 5, 2, 7, 3, 0,
    2, 3, 41, 0, 2, 5, 43, 3, 2, 0, 3, 7, 2, 31, 47, 5, 2, 0, 7, 3,
    2, 0, 3, 0, 2, 3, 53, 0, 2, 0, 5, 37, 2, 0, 3, 5, 2, 3, 59, 7,
    2, 11, 61, 3, 2, 5, 3, 0, 2, 43, 5, 0, 2, 7, 67, 3, 2, 0, 3, 0,
    2, 3, 71, 11, 2, 5, 73, 7, 2, 0, 3, 0, 2, 3, 7, 5, 2, 0, 79, 3,
    2, 7, 3, 0, 2, 5, 83, 0, 2, 13, 5, 3, 2, 0, 3, 5, 2, 3, 89, 0,
    2, 0, 7, 61, 2, 5, 3, 11, 2, 3, 5, 0, 2, 0, 97, 3, 2, 0, 3, 0,
    2, 67, 101, 7, 2, 41, 103, 3, 2, 11, 3, 0, 2, 3, 107, 5, 2, 7, 109, 73,
    2, 13, 3, 0, 2, 3, 113, 0, 2, 0, 5, 3, 2, 0, 3, 5, 2, 79, 7, 0,
    2, 0, 11, 3, 2, 5, 3, 13, 2, 3, 5, 0, 2, 11, 127, 5, 2, 0, 3, 7,
    2, 3, 131, 0, 2, 5, 7, 3, 2, 0, 3, 0, 2, 7, 137, 5, 2, 0, 139, 3,
    2, 0, 3, 0, 2, 3, 11, 7, 2, 17, 5, 97, 2, 0, 3, 5, 2, 3, 149, 13,
    2 ]

private def valid (m : ℕ) : Bool :=
  let p := factors.getD m 0
  decide (m < 2 ∨ m.Prime ∨ (p.Prime ∧ p ∣ m ∧ ¬ ((p-1) ∣ (m-1) ∧ m/p ≡ 1 [MOD p])))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 301).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a317357_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi composite _ h hdvd
  have hc := List.all_eq_true.mp checked m (List.mem_range.mpr (by omega))
  simp only [valid, decide_eq_true_eq] at hc
  rcases hc with hl | hp | ⟨hp,hd,hbad⟩
  · omega
  · exact composite hp
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
    exact hbad ⟨dvd_trans (Finset.dvd_lcm (f := fun p : ℕ => p - 1) hm) hdvd, h _ hm⟩
