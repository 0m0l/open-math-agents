import OMAReductions.R_mse_2161989_R1

open OMA.S_mse_2161989

theorem OMA.solution : OMA.R_mse_2161989_R1.H1 := fun p t hp ht hc => by
  obtain ⟨s, _, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (by exact_mod_cast hp.pos : (0 : ℤ) < p) (Nat.prime_iff_prime_int.1 hp).not_isSquare
  obtain ⟨h0, a, ha⟩ : 0 < f p ∧ IsSquare (p * f p ^ 2 + 1) := Nat.sInf_mem (s := {b | 0 < b ∧ IsSquare (p * b ^ 2 + 1)})
    ⟨s.y.toNat, by omega, Int.isSquare_natCast_iff.1 ⟨s.x, by push_cast; rw [Int.toNat_of_nonneg hy.le, ← sq, s.prop_x, add_comm]⟩⟩
  have D (c x : ℕ) (hc : 0 < c) (hlt : c < f p) (hx : p * t ^ 2 * c ^ 2 + 1 = x * x) : f (p * t ^ 2) < f p :=
    (Nat.sInf_le (show c ∈ {b | 0 < b ∧ IsSquare (p * t ^ 2 * b ^ 2 + 1)} from ⟨hc, x, hx⟩)).trans_lt hlt
  rcases hc with ⟨c, e⟩ | ⟨v, hv, htv, c, e⟩
  · exact D c a (by_contra fun _ => by simp_all) (by nlinarith) (by rw [← ha, e]; ring)
  · have : 0 < v := by nlinarith
    exact D c (2 * p * f p ^ 2 + 1) (by_contra fun _ => by simp_all; omega) (by nlinarith) (by rw [show p * t ^ 2 * c ^ 2 = p * (t * c) ^ 2 by ring, ← e]; nlinarith)
