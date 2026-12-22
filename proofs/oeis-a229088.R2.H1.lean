import OMAReductions.R_oeis_a229088_R2

/-! The even case of A229088 by parity and the Euclidean algorithm. Credit: @blakewest. -/

open OMA.R_oeis_a229088_R2 OMA.S_oeis_a229088

private theorem gcd_odd_four (d : ℕ) : Nat.gcd (3*d) (4*d) = d := by
  rw [Nat.gcd_mul_right]
  simp

private theorem even_case (h s a : ℕ) (hh : 0 < h) (sum : s + a = h * (2*h + 1)) :
    (s % (2*h) = a % (2*h)) ↔ 4 * Nat.gcd s (2*h) = 2*h := by
  let r := s % (2*h)
  let t := a % (2*h)
  have hr : r < 2*h := Nat.mod_lt _ (by omega)
  have ht : t < 2*h := Nat.mod_lt _ (by omega)
  have hsum : (r+t) % (2*h) = h := by
    dsimp [r,t]
    rw [← Nat.add_mod, sum, show h * (2*h + 1) = h + h*(2*h) by ring]
    simp [Nat.mod_eq_of_lt (show h < 2*h by omega)]
  have hrt : r+t = h ∨ r+t = 3*h := by
    rcases rem_options (k := 2*h) (u := r+t) (by omega) (by omega) with h' | ⟨h',hle⟩ <;> omega
  have gcd_eq : Nat.gcd s (2*h) = Nat.gcd r (2*h) := by
    rw [Nat.gcd_comm s, Nat.gcd_rec]
  change (r = t) ↔ _
  rw [gcd_eq]
  constructor
  · intro heq
    have heven : 2 ∣ h := by omega
    obtain ⟨d, hd⟩ := heven
    have cases : r=d ∨ r=3*d := by omega
    have hk : 2*h=4*d := by omega
    rcases cases with hr'|hr'
    · rw [hr', hk, Nat.gcd_eq_left (by exact dvd_mul_left d 4)]
    · rw [hr', hk, gcd_odd_four]
  · intro hg
    let d := Nat.gcd r (2*h)
    have hd : 4*d = 2*h := hg
    obtain ⟨j,hj⟩ := Nat.gcd_dvd_left r (2*h)
    change r = d*j at hj
    have hpos : 0 < d := by omega
    have hjlt : j < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left d h
      nlinarith
    interval_cases j
    · have hr0 : r = 0 := by simpa using hj
      rw [hr0, Nat.gcd_zero_left] at hg
      omega
    · simp at hj
      omega
    · have heq : Nat.gcd r (2*h) = r := by
        apply Nat.gcd_eq_left
        exact ⟨2, by omega⟩
      change d = r at heq
      omega
    · omega


theorem OMA.solution : OMA.R_oeis_a229088_R2.H1 := by
  intro k hk he
  obtain ⟨j,hj⟩ := he
  have eqn : k = 2*j := by omega
  clear hj
  subst k
  have hsum := total (k := 2*j) (by omega)
  rw [IsTerm, and_iff_right (by omega : 0 < 2*j)]
  apply even_case j _ _ (by omega)
  have : 2*j*(2*j+1) = (j*(2*j+1))*2 := by ring
  simpa [this] using hsum
