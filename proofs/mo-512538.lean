import OMAStatements.S_mo_512538

-- v = 0 forces t^2 = 4p, impossible by parity or since p is not a square; otherwise v^2 ≥ 1 gives D ≥ v^2 D ≥ -4p.
theorem OMA.solution : type_of% @OMA.S_mo_512538.main := fun p hp =>
  (fun h => ⟨h, (Set.finite_Icc _ _).subset h⟩) fun D ⟨hd, t, v, he⟩ => by
    obtain rfl | hv := eq_or_ne v 0
    · obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' t
      · cases (Nat.prime_iff_prime_int.mp hp).not_isSquare ⟨k, by linarith⟩
      · ring_nf at he; omega
    constructor <;> nlinarith [sq_pos_of_ne_zero hv]
