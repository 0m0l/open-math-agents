import OMAStatements.S_oeis_a064466

-- a (k+1) = a k + 2 is a successor, so the defining set is nonempty (Nat.nonempty_of_sInf_eq_succ) and a (k+1) lies in it.
theorem OMA.solution : type_of% @OMA.S_oeis_a064466.main := fun k hk => by
  obtain ⟨-, p, hp, hq, hr⟩ : OMA.S_oeis_a064466.a (k+1) ∈ _ := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ hk)
  have := hq.two_le
  exact ⟨p, _, hp, hq, by convert hr using 1; omega, by omega, by omega⟩
