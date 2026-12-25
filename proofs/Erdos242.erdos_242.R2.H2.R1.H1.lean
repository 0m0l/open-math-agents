import OMAReductions.R_Erdos242_erdos_242_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_R2_H2_R1.H1 := by
  intro p hp h3 h24
  have hpp := hp.pos
  have split (x a : ℕ) (hx : 0 < x) (ha : 4*x = p+a) :
      (4 / p : ℚ) = 1 / x + a / (p*x : ℚ) := by
    have hq : 4*(x : ℚ) = p+a := by exact_mod_cast ha
    field_simp
    linarith only [hq]
  by_cases h4 : p % 4 = 3
  · let x := (p+1)/4
    have hx : 0 < x := by unfold x; omega
    have he : 4*x = p+1 := by unfold x; omega
    let b := p*x
    have hb : x < b := by unfold b; nlinarith
    refine ⟨x, b+1, b*(b+1), hx, by omega, ?_, ?_⟩
    · nlinarith
    rw [split x 1 hx he, add_assoc]
    congr 1
    have hb0 : 0 < b := by omega
    rw [← Nat.cast_mul, show p*x = b from rfl]
    push_cast
    field_simp
    <;> ring
  by_cases hm : p % 3 = 2
  · let x := (p+1)/3
    have hx : 1 < x := by unfold x; omega
    have he : 4*x = p+(x+1) := by unfold x; omega
    refine ⟨x, p, p*x, by omega, by omega, by nlinarith, ?_⟩
    rw [split x (x+1) (by omega) he, add_assoc]
    congr 1
    push_cast
    have hx0 : 0 < x := by omega
    field_simp
    <;> ring
  have h2 := hp.eq_two_or_odd
  have hn : p % 3 ≠ 0 := by
    intro h
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h8 : p % 8 = 5 := by omega
  let k := (p+3)/8
  have hk : 0 < k := by unfold k; omega
  have he : 4*(2*k) = p+3 := by unfold k; omega
  refine ⟨2*k, p*k, p*(2*k), by omega, by nlinarith, by nlinarith, ?_⟩
  rw [split (2*k) 3 (by omega) he, add_assoc]
  congr 1
  push_cast
  field_simp
  <;> ring
