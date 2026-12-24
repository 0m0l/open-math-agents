import OMAStatements.S_mo_353877
import Mathlib
open WeierstrassCurve
lemma C (x y e δ : ℤ) (h1 : x*y = e^2) (h2 : y = x^2+36*δ*x+432) (h3 : 0 < x)
    (h4 : (8:ℤ) ∣ x-5) : False := by
  obtain ⟨a, b, c, hx, hy⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left y h3.ne')
  have h0 := Int.gcd_pos_of_ne_zero_left y h3.ne'
  generalize x.gcd y = g at *
  have hd : (g:ℤ) ∣ 432 := ⟨b - a*(x+36*δ), by linear_combination hy - (x+36*δ)*hx - h2⟩
  have hg : (g:ℤ) ∣ x := Dvd.intro_left a hx.symm
  have ho : ¬2∣g := fun h => by
    have : (2:ℤ) ∣ x := dvd_trans (by exact_mod_cast h) hg
    omega
  have hc : ∀ n : ℕ, n ∣ 432 → ¬2∣n → n=1∨n=3∨n=9∨n=27 := fun n h h' => by
    have := Nat.le_of_dvd (by norm_num) h
    interval_cases n <;> omega
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff (by norm_num)).mp
    (⟨a*b, by rw [← h1, hx, hy]; ring⟩ : (g:ℤ)^2 ∣ e^2)
  have h7 : a*b = w^2 := mul_left_cancel₀ (pow_ne_zero 2 (by omega : (g:ℤ) ≠ 0))
    (by rw [hw, hx, hy] at h1; linear_combination h1)
  obtain ⟨u, hu | hu⟩ := Int.sq_of_gcd_eq_one c h7
  · subst hu hx
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (u^2*g-5) 8).2 (by exact_mod_cast h4)
    push_cast at this
    rcases hc g (by exact_mod_cast hd) ho with rfl|rfl|rfl|rfl <;>
      (revert this; generalize (u:ZMod 8) = v; revert v; decide)
  · rw [hx, hu] at h3
    nlinarith [mul_nonneg (sq_nonneg u) (Nat.cast_nonneg g)]

theorem OMA.solution : type_of% @OMA.S_mo_353877.main := by
  intro W hU
  have hΔ := Int.isUnit_iff.mp hU
  have hr := W.c_relation
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' W.a₁
  · have h8 : (8:ℤ) ∣ W.Δ + 27*W.b₆^2 :=
      ⟨-2*(k^2+W.a₂)^2*W.b₈ - 8*(W.a₄+k*W.a₃)^3 + 9*(k^2+W.a₂)*(W.a₄+k*W.a₃)*W.b₆, by
        simp only [Δ, b₂, b₄, b₆, b₈, hk]; ring⟩
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (W.Δ+27*W.b₆^2) 8).2 (by exact_mod_cast h8)
    rcases hΔ with h|h <;> rw [h] at hz <;> push_cast at hz <;> revert hz <;>
      generalize (W.b₆:ZMod 8) = t <;> revert t <;> decide
  · have hc4 : (8:ℤ) ∣ W.c₄ - 1 :=
      ⟨(k^2+k+W.a₂) + 2*(k^2+k+W.a₂)^2 - 3*W.b₄, by simp only [c₄, b₂, b₄, hk]; ring⟩
    generalize W.c₄ = c at *
    generalize W.c₆ = e at *
    generalize W.Δ = d at *
    have hd : d^2 = 1 := by rcases hΔ with rfl|rfl <;> norm_num
    have hy : 0 < c^2+12*d*c+144 := by nlinarith [sq_nonneg (c+6*d)]
    have hxy : (c-12*d)*(c^2+12*d*c+144) = e^2 := by linear_combination (-144*c)*hd - hr
    exact C (c-12*d) _ e d hxy (by linear_combination 288*hd)
      (by by_contra h; nlinarith [mul_pos (by omega : 0 < 12*d-c) hy, sq_nonneg e]) (by omega)
