import OMAStatements.S_mo_364892
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_364892.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [OMA.S_mo_364892.twistP]
      push_cast
      ring
    · simp only [OMA.S_mo_364892.twistP]
      have h : (4 * n + 1) % 2 = 1 := by omega
      rw [Nat.gcd_comm, Nat.gcd_rec, h]
      decide
    · simp only [OMA.S_mo_364892.twistP]
      omega
    · simp only [OMA.S_mo_364892.twistP]
      have h : 2 % (4 * n + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      omega
    · simp only [OMA.S_mo_364892.twistP]
      have h : 2 % (4 * n + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      omega
  · intro b1 b2 h1 h2
    omega
  · intro w bC hw hbC
    have h4 : 4 ≤ w * bC := by nlinarith
    omega
  · intro n t
    simp only [OMA.S_mo_364892.twistAlex, OMA.S_mo_364892.alexPoly, OMA.S_mo_364892.det2]
    ring
  · intro n
    simp only [OMA.S_mo_364892.twistAlex, OMA.S_mo_364892.alexPoly, OMA.S_mo_364892.det2,
      OMA.S_mo_364892.twistP]
    constructor <;> push_cast <;> ring
  · intro r s hr hrs
    constructor
    · intro h
      have hle : r ≤ 3 := by
        by_contra hc
        have := Nat.mul_le_mul (show 3 ≤ r - 1 by omega) (show 3 ≤ s - 1 by omega)
        omega
      interval_cases r
      · omega
      · exfalso
        have h2 : 3 ≤ s - 1 := by omega
        have := Nat.mul_le_mul (show 2 ≤ 3 - 1 by omega) h2
        omega
    · rintro ⟨rfl, rfl⟩
      decide
  · intro t
    simp only [OMA.S_mo_364892.trefoilAlex, OMA.S_mo_364892.alexPoly, OMA.S_mo_364892.det2]
    ring
  · intro n hn
    simp only [OMA.S_mo_364892.trefoilAlex, OMA.S_mo_364892.twistAlex,
      OMA.S_mo_364892.alexPoly, OMA.S_mo_364892.det2]
    omega
  · decide
