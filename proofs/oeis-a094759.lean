import OMAStatements.S_oeis_a094759

open OMA.S_oeis_a094759 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a094759.main := by
  apply Set.infinite_of_forall_exists_gt
  intro j
  -- A full arithmetic progression of friendly pairs.
  have c : Nat.Coprime 84 (j*84+1) := by simp [Nat.Coprime,add_comm]
  refine ⟨28*(j*84+1),⟨by omega,?_⟩,by omega⟩
  refine lt_of_le_of_lt (Nat.sInf_le (m:=6*(j*84+1)) ⟨by omega,by omega,?_⟩) (by omega)
  have f {d} (p : d ∣ 84) :=
    (isMultiplicative_sigma (k:=1)).map_mul_of_coprime (c.coprime_dvd_left p)
  rw [f (by decide : 6 ∣ 84), f (by decide : 28 ∣ 84)]
  change _ * (12 * _) = _ * (56 * _)
  ring
