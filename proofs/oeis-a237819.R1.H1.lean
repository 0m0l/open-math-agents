import OMAReductions.R_oeis_a237819_R1

def G (n : ℕ) : ℕ := Nat.rec 1 (fun k r => Nat.mul (k + 1) r) n

def Q p := Nat.blt 1 p && Nat.gcd p (G (p - 1)) == 1

theorem H {p : ℕ} (h : Q p) : p.Prime := by
  have e n : G n = Nat.factorial n := by induction n <;> simp_all [G, Nat.factorial_succ]
  simp only [Q, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one, e] at h
  rw [Nat.coprime_factorial_iff (by omega)] at h
  exact Nat.prime_def_minFac.2 ⟨h.1, by have := Nat.minFac_le (by omega : 0 < p); omega⟩

theorem OMA.solution : OMA.R_oeis_a237819_R1.H1 := by
  intro n a b
  have := List.all_eq_true.1 (by decide +kernel : (List.range' 6 1000).all fun n => (List.range' 4 n).any fun m => [2, 3, 5, 11, 23, 29].any fun s => Nat.ble (s * s) m && Nat.blt m ((s + 1) * (s + 1)) && Q (n - m) && Q s && Q (2 * s + 1)) n (List.mem_range'_1.2 ⟨a, by omega⟩)
  simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at this
  obtain ⟨m, hm, s, -, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  have e : Nat.sqrt (n - (n - m)) = s := by rw [show n - (n - m) = m by have := (H h3).two_le; omega]; exact (Nat.eq_sqrt.2 ⟨h1, h2⟩).symm
  exact ⟨_, H h3, by omega, e ▸ H h4, e ▸ H h5⟩
