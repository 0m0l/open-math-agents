import OMAStatements.S_mo_155698
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_155698.main := by
  intro K _ _ _
  intro E₀ E₀K
  have hinj : Function.Injective (algebraMap GaussianInt K) := IsFractionRing.injective _ _
  have h2 : (2 : K) ≠ 0 := by
    have : (2 : GaussianInt) ≠ 0 := by decide
    intro h
    apply this
    apply hinj
    rw [map_ofNat, map_zero]; exact h
  have hΔ : E₀K.Δ = -64 := by
    simp [E₀K, E₀, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have h64 : (-64 : K) ≠ 0 := by
    have : (-64 : K) = -(2^6) := by norm_num
    rw [this]; exact neg_ne_zero.mpr (pow_ne_zero _ h2)
  have hE₀ : E₀K.IsElliptic := ⟨by rw [hΔ]; exact isUnit_iff_ne_zero.mpr h64⟩
  refine ⟨hE₀, ?_, ?_, ?_⟩
  · have hc4 : E₀K.c₄ = -48 := by
      simp [E₀K, E₀, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      norm_num
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ, hc4, inv_mul_eq_div, div_eq_iff h64]
    norm_num
  · intro x y h
    rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
    simp [E₀] at h ⊢
    have hs : (Zsqrtd.sqrtd : GaussianInt) * Zsqrtd.sqrtd = -1 := by decide
    linear_combination (-1 : GaussianInt) * h + y^2 * hs
  · intro E hE hj
    have hE' : (E.map (algebraMap GaussianInt K)).IsElliptic := by
      rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
      exact hE.isUnit.map _
    have hu : IsUnit E.Δ := hE.isUnit
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div,
      div_eq_iff (by rw [WeierstrassCurve.map_Δ]; exact (hu.map _).ne_zero),
      WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ] at hj
    have hR : E.c₄^3 = 1728 * E.Δ := by
      apply hinj
      rw [map_pow, map_mul, map_ofNat]; exact hj
    have hc6 : E.c₆^2 = 0 := by
      have := E.c_relation
      linear_combination this + hR
    have hc6' : E.c₆ = 0 := pow_eq_zero_iff two_ne_zero |>.mp hc6
    have hN : E.Δ.norm = 1 := by
      have h1 := (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1:ℤ) ≤ 0) E.Δ).mpr hu
      exact h1
    have hN4 : E.c₄.norm = 144 := by
      have h1 := congrArg (Zsqrtd.normMonoidHom) hR
      rw [map_pow, map_mul] at h1
      change E.c₄.norm ^ 3 = (1728 : GaussianInt).norm * E.Δ.norm at h1
      rw [hN, show (1728 : GaussianInt).norm = 144^3 by decide, mul_one] at h1
      exact (pow_left_inj₀ (Zsqrtd.norm_nonneg (by norm_num) _) (by norm_num) (by norm_num : (3:ℕ) ≠ 0)).mp h1
    have hw : ∃ wr wi : ℤ, E.c₄.re = 12 * wr ∧ E.c₄.im = 12 * wi ∧ ((wr = 1 ∨ wr = -1) ∧ wi = 0 ∨ wr = 0 ∧ (wi = 1 ∨ wi = -1)) := by
      rw [Zsqrtd.norm_def] at hN4
      generalize E.c₄.re = x at hN4 ⊢
      generalize E.c₄.im = y at hN4 ⊢
      have h1 : x ≤ 12 := by nlinarith [mul_self_nonneg y, mul_self_nonneg (x-12)]
      have h2 : -12 ≤ x := by nlinarith [mul_self_nonneg y, mul_self_nonneg (x+12)]
      have h3 : y ≤ 12 := by nlinarith [mul_self_nonneg x, mul_self_nonneg (y-12)]
      have h4 : -12 ≤ y := by nlinarith [mul_self_nonneg x, mul_self_nonneg (y+12)]
      have : (x = 12 ∨ x = -12) ∧ y = 0 ∨ x = 0 ∧ (y = 12 ∨ y = -12) := by
        interval_cases x <;> interval_cases y <;> omega
      exact ⟨x/12, y/12, by omega, by omega, by omega⟩
    obtain ⟨wr, wi, hwr, hwi, hww⟩ := hw
    have e4 : E.b₂^2 - 24 * E.b₄ = E.c₄ := rfl
    have e6 : -E.b₂^3 + 36 * E.b₂ * E.b₄ - 216 * E.b₆ = 0 := hc6'
    have e2 : E.a₁^2 + 4 * E.a₂ = E.b₂ := rfl
    have eb4 : 2 * E.a₄ + E.a₁ * E.a₃ = E.b₄ := rfl
    have eb6 : E.a₃^2 + 4 * E.a₆ = E.b₆ := rfl
    have r4 := congrArg Zsqrtd.re e4
    have i4 := congrArg Zsqrtd.im e4
    simp [pow_two] at r4 i4
    rw [hwr] at r4
    rw [hwi] at i4
    have hb2 : (6:ℤ) ∣ E.b₂.re ∧ (6:ℤ) ∣ E.b₂.im := by
      generalize E.b₂.re = x at r4 i4 ⊢
      generalize E.b₂.im = y at r4 i4 ⊢
      have A : (x*x + -1*(y*y)) % 12 = 0 := by
        have : x*x + -1*(y*y) = 12 * (wr + 2 * E.b₄.re) := by linarith
        omega
      have B : (x*y + y*x) % 12 = 0 := by
        have : x*y + y*x = 12 * (wi + 2 * E.b₄.im) := by linarith
        omega
      have key : ∀ a b : ZMod 12, a*a + -1*(b*b) = 0 → a*b+b*a = 0 → (a = 0 ∨ a = 6) ∧ (b = 0 ∨ b = 6) := by decide
      have := key x y (by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mpr (Int.dvd_of_emod_eq_zero A)
        push_cast at this ⊢; exact this) (by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mpr (Int.dvd_of_emod_eq_zero B)
        push_cast at this ⊢; exact this)
      have g : ∀ z : ℤ, ((z : ZMod 12) = 0 ∨ (z : ZMod 12) = 6) → (6:ℤ) ∣ z := by
        intro z hz
        have h6 : ((z : ZMod 12)) * 2 = 0 := by
          rcases hz with h | h <;> rw [h] <;> decide
        have : ((z*2 : ℤ) : ZMod 12) = 0 := by push_cast; exact h6
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
        omega
      exact ⟨g x this.1, g y this.2⟩
    obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hb2
    obtain ⟨m, hm⟩ : ∃ m : GaussianInt, m = ⟨p, q⟩ := ⟨_, rfl⟩
    have hb2m : E.b₂ = 6 * m := by
      subst hm; apply Zsqrtd.ext <;> simp [hp, hq]
    have h216 : (216 : GaussianInt) ≠ 0 := by decide
    have f6 : E.b₆ = m * E.b₄ - m^3 := by
      rw [hb2m] at e6
      have : (216:GaussianInt) * (E.b₆ - (m * E.b₄ - m^3)) = 0 := by linear_combination (-1 : GaussianInt) * e6
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h216)
    have r2 := congrArg Zsqrtd.re (e2.trans hb2m)
    have i2 := congrArg Zsqrtd.im (e2.trans hb2m)
    have r6 := congrArg Zsqrtd.im (eb6.trans f6)
    have rb := congrArg Zsqrtd.re eb4
    have ib := congrArg Zsqrtd.im eb4
    rw [hb2m] at r4 i4
    subst hm
    simp [pow_succ] at r2 i2 r4 i4 r6 rb ib
    generalize E.a₁.re = s at *
    generalize E.a₁.im = t at *
    generalize E.a₃.re = c at *
    generalize E.a₃.im = d at *
    generalize E.a₂.re = a2r at *
    generalize E.a₂.im = a2i at *
    generalize E.a₄.re = a4r at *
    generalize E.a₄.im = a4i at *
    generalize E.a₆.im = a6i at *
    generalize E.b₄.re = br at *
    generalize E.b₄.im = bi at *
    have cst : ∀ z : ℤ, ∃ k, z = 2*k ∨ z = 2*k+1 := fun z => ⟨z/2, by omega⟩
    obtain ⟨s', hs | hs⟩ := cst s <;> obtain ⟨t', ht | ht⟩ := cst t <;> obtain ⟨p', hp' | hp'⟩ := cst p <;> obtain ⟨q', hq' | hq'⟩ := cst q <;> subst s t p q <;> ring_nf at r2 i2 r4 i4 <;> try omega
    all_goals
      obtain ⟨c', hc | hc⟩ := cst c <;> obtain ⟨d', hd | hd⟩ := cst d <;> subst c d <;> ring_nf at r6 rb ib <;> omega
