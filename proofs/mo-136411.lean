import OMAStatements.S_mo_136411

theorem OMA.solution : type_of% @OMA.S_mo_136411.main := by
  constructor
  · intro F tens I hI rel hrel
    constructor
    · intro h3 P Q M N
      exact (h3 P Q P Q M N).mp (hrel.refl (P, Q))
    · intro h2 M N
      have h := h2 I I M N
      rwa [hI M, hI N] at h
  · refine ⟨fun x y => (x.2 : ℤ) - (x.1 : ℤ) = (y.2 : ℤ) - (y.1 : ℤ), ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    · intro m n
      omega
    · intro p q m n
      omega
    · intro p q r s m n
      omega
    · omega
