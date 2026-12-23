import OMAReductions.R_oeis_a397155_R1

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 15634116 && Nat.gcd p (min (p - 1) 3953).factorial == 1

theorem P {p : ℕ} (h : Q p) : p.Prime := by
  simp only [Q, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one] at h
  obtain ⟨⟨d, e⟩, f⟩ := h
  rw [Nat.coprime_factorial_iff (by omega)] at f
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  rcases min_lt_iff.1 f with g | g
  · omega
  nlinarith

theorem OMA.solution : OMA.R_oeis_a397155_R1.H1 := by
  have h : (List.range' 2 249).all fun n => ((List.range' 0 12).filter Q).any fun p => ((List.range' 0 158).filter Q).any fun q => Q (n ^ 3 - p * q) := by decide +kernel
  intro n a b
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range'_1, List.mem_filter, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨p, ⟨-, c⟩, q, ⟨-, d⟩, e⟩ := h n ⟨a, by omega⟩
  have := (P e).pos
  exact ⟨p, q, _, P c, P d, P e, by omega⟩
