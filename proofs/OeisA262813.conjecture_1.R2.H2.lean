import OMAReductions.R_OeisA262813_conjecture_1_R2
import Mathlib

theorem OMA.solution : OMA.R_OeisA262813_conjecture_1_R2.H2 := by
  intro p hp h8
  haveI := Fact.mk hp
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff (by rintro rfl; omega)).mpr h8
  set k := Nat.sqrt p with hk
  have hk1 : k * k ≤ p := Nat.sqrt_le p
  have hk2 : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  have hkk : k * k < p := hk1.lt_of_ne fun h => hp.not_isSquare ⟨k, h.symm⟩
  obtain ⟨x, hx, y, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))) (t := Finset.univ)
    (f := fun q : ℕ × ℕ => (q.1 : ZMod p) - a * (q.2 : ZMod p)) (by simpa using hk2)
    (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_product, Finset.mem_range] at hx hy hf
  have hdvd : (p : ℤ) ∣ ((x.1 : ℤ) - y.1) ^ 2 + 2 * ((x.2 : ℤ) - y.2) ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination ((x.1 : ZMod p) - y.1 + a * ((x.2 : ZMod p) - y.2)) * hf +
      (-((x.2 : ZMod p) - y.2) ^ 2) * ha
  generalize hX : (x.1 : ℤ) - y.1 = X at hdvd
  generalize hY : (x.2 : ℤ) - y.2 = Y at hdvd
  have hkkz : (k : ℤ) * k < p := by exact_mod_cast hkk
  have hup : X ^ 2 + 2 * Y ^ 2 < 3 * p := by nlinarith
  have hpos : 0 < X ^ 2 + 2 * Y ^ 2 := by
    have : X ≠ 0 ∨ Y ≠ 0 := by
      by_contra! h
      exact hxy (Prod.ext (by omega) (by omega))
    rcases this with h | h <;> positivity
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hc0 : 0 < c := by by_contra! h; nlinarith
  have hc3 : c < 3 := by by_contra! h; nlinarith
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · exact ⟨X, Y, by linarith⟩
  · obtain ⟨X', hX'⟩ := Int.prime_two.dvd_of_dvd_pow (⟨p - Y ^ 2, by linarith⟩ : (2 : ℤ) ∣ X ^ 2)
    exact ⟨Y, X', by nlinarith⟩
