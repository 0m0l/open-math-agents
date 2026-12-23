import OMAStatements.S_mo_353877
import Mathlib

namespace OMA.MO353877

theorem core (x y e δ : ℤ) (h1 : x * y = e ^ 2) (h2 : y = x ^ 2 + 36 * δ * x + 432) (h3 : 0 < x)
    (h4 : (8 : ℤ) ∣ x - 5) : False := by
  have hg0' : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y (ne_of_gt h3)
  obtain ⟨x', y', hco, hx', hy'⟩ := Int.exists_gcd_one hg0'
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = Int.gcd x y := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; exact hg0'
  have hx : x = x' * (g : ℤ) := by rw [hg]; exact hx'
  have hy : y = y' * (g : ℤ) := by rw [hg]; exact hy'
  have hgx : (g : ℤ) ∣ x := Dvd.intro_left x' hx.symm
  have hgy : (g : ℤ) ∣ y := Dvd.intro_left y' hy.symm
  have hg432 : (g : ℤ) ∣ 432 := by
    have h5 : (432 : ℤ) = y - x * (x + 36 * δ) := by rw [h2]; ring
    rw [h5]
    exact dvd_sub hgy (Dvd.dvd.mul_right hgx _)
  have hxodd : ¬ (2 : ℤ) ∣ x := by omega
  have hgodd : ¬ 2 ∣ g := by
    intro h
    apply hxodd
    exact dvd_trans (by exact_mod_cast h) hgx
  have h432 : g ∣ 432 := by exact_mod_cast hg432
  have hg27 : g ∣ 27 := by
    have hco2 : Nat.Coprime g (2 ^ 4) :=
      Nat.Coprime.pow_right 4 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hgodd).symm
    exact Nat.Coprime.dvd_of_dvd_mul_right hco2 (h432 : g ∣ 27 * 2 ^ 4)
  have hgcases : g = 1 ∨ g = 3 ∨ g = 9 ∨ g = 27 := by
    have hle : g ≤ 27 := Nat.le_of_dvd (by norm_num) hg27
    clear hg hx hy hgx hgy hg432 hgodd h432
    interval_cases g <;> omega
  have hge : (g : ℤ) ∣ e := by
    have h6 : (g : ℤ) ^ 2 ∣ e ^ 2 := by
      rw [← h1]
      exact ⟨x' * y', by rw [hx, hy]; ring⟩
    exact (Int.pow_dvd_pow_iff (by norm_num)).mp h6
  obtain ⟨w, hw⟩ := hge
  have hgne : (g : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hg0)
  have h7 : x' * y' = w ^ 2 := by
    have h8 : (g : ℤ) ^ 2 * (x' * y') = (g : ℤ) ^ 2 * w ^ 2 := by
      have h9 := h1
      rw [hw] at h9
      have h10 : x * y = (g : ℤ) ^ 2 * (x' * y') := by rw [hx, hy]; ring
      rw [h10] at h9
      linear_combination h9
    exact mul_left_cancel₀ (pow_ne_zero 2 hgne) h8
  have hgpos : (0 : ℤ) < g := by exact_mod_cast hg0
  have hx'pos : 0 < x' := by
    have h11 : 0 < x' * (g : ℤ) := by rw [← hx]; exact h3
    by_contra hneg
    push_neg at hneg
    nlinarith [h11, hgpos, hneg]
  obtain ⟨a0, ha | ha⟩ := Int.sq_of_gcd_eq_one hco h7
  · have hxz : ((x : ℤ) : ZMod 8) = 5 := by
      have h9 : (((x - 5 : ℤ)) : ZMod 8) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x - 5) 8).mpr (by exact_mod_cast h4)
      push_cast at h9
      linear_combination h9
    have hxz2 : ((a0 : ℤ) : ZMod 8) ^ 2 * ((g : ℕ) : ZMod 8) = 5 := by
      have h10 := hxz
      rw [hx, ha] at h10
      push_cast at h10
      exact h10
    have key : ∀ u : ZMod 8, u ^ 2 * ((1 : ℕ) : ZMod 8) ≠ 5 ∧ u ^ 2 * ((3 : ℕ) : ZMod 8) ≠ 5 ∧
        u ^ 2 * ((9 : ℕ) : ZMod 8) ≠ 5 ∧ u ^ 2 * ((27 : ℕ) : ZMod 8) ≠ 5 := by decide
    rcases hgcases with h | h | h | h
    · rw [h] at hxz2
      exact (key _).1 hxz2
    · rw [h] at hxz2
      exact (key _).2.1 hxz2
    · rw [h] at hxz2
      exact (key _).2.2.1 hxz2
    · rw [h] at hxz2
      exact (key _).2.2.2 hxz2
  · nlinarith [sq_nonneg a0, ha, hx'pos]

theorem main' (W : WeierstrassCurve ℤ) (hU : IsUnit W.Δ) : False := by
  have hΔ : W.Δ = 1 ∨ W.Δ = -1 := Int.isUnit_iff.mp hU
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' W.a₁
  · have h8 : (8 : ℤ) ∣ W.Δ + 27 * W.b₆ ^ 2 := by
      refine ⟨-2 * (k ^ 2 + W.a₂) ^ 2 * W.b₈ - 8 * (W.a₄ + k * W.a₃) ^ 3 +
        9 * (k ^ 2 + W.a₂) * (W.a₄ + k * W.a₃) * W.b₆, ?_⟩
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈, hk]
      ring
    have hz : ((W.Δ + 27 * W.b₆ ^ 2 : ℤ) : ZMod 8) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr (by exact_mod_cast h8)
    have key : ∀ t : ZMod 8, (1 : ZMod 8) + 27 * t ^ 2 ≠ 0 ∧ (-1 : ZMod 8) + 27 * t ^ 2 ≠ 0 := by
      decide
    rcases hΔ with h | h
    · rw [h] at hz
      push_cast at hz
      exact (key _).1 hz
    · rw [h] at hz
      push_cast at hz
      exact (key _).2 hz
  · have hc4 : (8 : ℤ) ∣ W.c₄ - 1 := by
      refine ⟨(k ^ 2 + k + W.a₂) + 2 * (k ^ 2 + k + W.a₂) ^ 2 - 3 * W.b₄, ?_⟩
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, hk]
      ring
    have hrel := W.c_relation
    obtain ⟨δ, hδ, hδ2, hδc⟩ : ∃ δ : ℤ, W.Δ = δ ∧ δ ^ 2 = 1 ∧ (δ = 1 ∨ δ = -1) := by
      rcases hΔ with h | h
      · exact ⟨1, h, by norm_num, Or.inl rfl⟩
      · exact ⟨-1, h, by norm_num, Or.inr rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℤ, c = W.c₄ := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = W.c₆ := ⟨_, rfl⟩
    rw [← hc] at hc4 hrel
    rw [← he, hδ] at hrel
    have hxy : (c - 12 * δ) * (c ^ 2 + 12 * δ * c + 144) = e ^ 2 := by
      linear_combination (-144 * c) * hδ2 - hrel
    have hy : c ^ 2 + 12 * δ * c + 144 = (c - 12 * δ) ^ 2 + 36 * δ * (c - 12 * δ) + 432 := by
      linear_combination 288 * hδ2
    have hypos : 0 < c ^ 2 + 12 * δ * c + 144 := by nlinarith [sq_nonneg (c + 6 * δ), hδ2]
    have hx8 : (8 : ℤ) ∣ (c - 12 * δ) - 5 := by
      rcases hδc with h | h
      · rw [h]
        omega
      · rw [h]
        omega
    have hxpos : 0 < c - 12 * δ := by
      have h1 : 0 ≤ (c - 12 * δ) * (c ^ 2 + 12 * δ * c + 144) := by
        rw [hxy]
        exact sq_nonneg e
      have h2 : 0 ≤ c - 12 * δ := by
        by_contra hneg
        push_neg at hneg
        nlinarith [mul_neg_of_neg_of_pos hneg hypos]
      have h3 : c - 12 * δ ≠ 0 := by
        intro h0
        rw [h0] at hx8
        omega
      omega
    exact core (c - 12 * δ) (c ^ 2 + 12 * δ * c + 144) e δ hxy hy hxpos hx8

end OMA.MO353877

theorem OMA.solution : type_of% @OMA.S_mo_353877.main := by
  intro W hU
  exact OMA.MO353877.main' W hU
