import OMAReductions.R_oeis_a230194_R1

def Q (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 6241 && Nat.gcd p (min (p - 1) 78).factorial == 1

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

def T (n : ℕ) : Bool := ((List.range' 1 147).filter fun x => Q (6 * x - 1) && Q (6 * x + 1) && Q (6 * x - 5) && Q (6 * x + 5)).any fun x => ((List.range' 1 977).filter fun y => Q (6 * y - 1) && Q (6 * y - 5) && Q (6 * y + 5)).any fun y => Nat.blt y (n - x) && Q (6 * (x + y) + 5) && Q (6 * (n - x - y) - 1) && Q (6 * (n - x - y) - 5) && Q (6 * (n - x - y) + 5)

theorem OMA.solution : OMA.R_oeis_a230194_R1.H1 := by
  have h (k) (_ : k < 8) : (List.range' (6 + 125 * k) 125).all T := by interval_cases k <;> decide +kernel
  intro n a b
  have := List.all_eq_true.1 (h ((n - 6) / 125) (by omega)) n (List.mem_range'_1.2 (by omega))
  simp only [T, List.any_eq_true, List.mem_filter, List.mem_range'_1, Bool.and_eq_true, Nat.blt_eq] at this
  obtain ⟨x, c, y, d, e⟩ := this
  refine ⟨x, y, n - x - y, ?_⟩
  casesm* _ ∧ _
  and_intros <;> first | omega | exact P ‹_›
