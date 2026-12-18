import OMAReductions.R_OeisA262813_conjecture_1_R2
import Mathlib

theorem OMA.solution : OMA.R_OeisA262813_conjecture_1_R2.H2 := by
  intro p hp h8
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; omega
  obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr h8
  set k := Nat.sqrt p with hk
  have hk1 : k * k ≤ p := Nat.sqrt_le p
  have hk2 : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  have hkk : k * k < p := by
    rcases Nat.lt_or_eq_of_le hk1 with h | h
    · exact h
    · exfalso
      have hd : k ∣ p := ⟨k, h.symm⟩
      rcases hp.eq_one_or_self_of_dvd k hd with h1 | h1
      · rw [h1] at h; have := hp.two_le; omega
      · rw [h1] at h
        have := hp.two_le
        nlinarith
  let s : Finset (ℕ × ℕ) := (Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))
  let f : ℕ × ℕ → ZMod p := fun q => (q.1 : ZMod p) - a * (q.2 : ZMod p)
  have hcard : (Finset.univ : Finset (ZMod p)).card < s.card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]
    exact hk2
  obtain ⟨x, hx, y, hy, hxy, hf⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [s, Finset.mem_product, Finset.mem_range] at hx hy
  simp only [f] at hf
  set X : ℤ := (x.1 : ℤ) - y.1 with hXdef
  set Y : ℤ := (x.2 : ℤ) - y.2 with hYdef
  have hdvd : (p : ℤ) ∣ X ^ 2 + 2 * Y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [hXdef, hYdef]
    push_cast
    linear_combination ((x.1 : ZMod p) - y.1 + a * ((x.2 : ZMod p) - y.2)) * hf +
      (-((x.2 : ZMod p) - y.2) ^ 2) * ha
  have hX1 : X ≤ k := by simp only [hXdef]; omega
  have hX2 : -(k : ℤ) ≤ X := by simp only [hXdef]; omega
  have hY1 : Y ≤ k := by simp only [hYdef]; omega
  have hY2 : -(k : ℤ) ≤ Y := by simp only [hYdef]; omega
  have hkkz : (k : ℤ) * k < p := by exact_mod_cast hkk
  have hup : X ^ 2 + 2 * Y ^ 2 < 3 * p := by nlinarith
  have hne : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hxy
    have h1 : x.1 = y.1 := by have := hcon.1; simp only [hXdef] at this; omega
    have h2 : x.2 = y.2 := by have := hcon.2; simp only [hYdef] at this; omega
    exact Prod.ext h1 h2
  have hpos : 0 < X ^ 2 + 2 * Y ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg Y]
    · have := pow_pos (abs_pos.mpr h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg X]
  obtain ⟨c, hc⟩ := hdvd
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hc0 : 0 < c := by
    by_contra h; push_neg at h; nlinarith
  have hc3 : c < 3 := by
    by_contra h; push_neg at h; nlinarith
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
  · exact ⟨X, Y, by linarith⟩
  · have h2 : (2 : ℤ) ∣ X ^ 2 := ⟨p - Y ^ 2, by linarith⟩
    obtain ⟨X', hX'⟩ := Int.prime_two.dvd_of_dvd_pow h2
    rw [hX'] at hc
    exact ⟨Y, X', by nlinarith⟩
