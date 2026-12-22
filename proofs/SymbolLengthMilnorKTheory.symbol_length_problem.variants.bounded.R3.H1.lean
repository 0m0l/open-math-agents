import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3

/-!
# Vanishing of higher Milnor symbols over the complex rational function field

Factor both entries of a pair into constants and monic linear factors. Distinct
linear factors differ by a constant, so a rescaling gives a Steinberg pair.
-/

-- Credit: @longvvy

open MilnorK Polynomial

namespace OMA.OneVariable

variable {F : Type*} [Field F] {p : ℕ}

private lemma constant_zero (hp : 0 < p) (ι : ℂ →+* F) (u : Fˣ) (c : ℂ)
    (hu : (u : F) = ι c) : of p u = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hp
  have h : ι z ^ p = (u : F) := by rw [← map_pow, hz, hu]
  have hn : ι z ≠ 0 := fun e ↦ u.ne_zero (by rw [← h, e, zero_pow hp.ne'])
  have he : (Units.mk0 (ι z) hn) ^ p = u := Units.ext (by simpa using h)
  rw [← he, of_pow, nsmul_eq_mul, natCast_eq_zero, zero_mul]

private lemma square_of_relations {R : Type*} [Ring R] (a b : R) (h : a * b = 0)
    (h' : -a * (b + -a) = 0) : a * a = 0 := by
  rwa [_root_.neg_mul, mul_add, h, zero_add, _root_.mul_neg, neg_neg] at h'

-- Apply Steinberg to x and its inverse, using that the class of -1 vanishes.
private lemma square_zero (hp : 0 < p) (ι : ℂ →+* F) (x : Fˣ) :
    of p x * of p x = 0 := by
  by_cases hx : (x : F) = 1
  · rw [show x = 1 from Units.ext hx, of_one, zero_mul]
  let d := Units.mk0 ((x : F) - 1) (sub_ne_zero.mpr hx)
  have ha := of_mul_of_eq_zero p x ((-1 : Fˣ) * d) (by simp [d])
  have hb := of_mul_of_eq_zero p x⁻¹ (d * x⁻¹) (by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, d, Units.val_mk0]
    rw [sub_mul, mul_inv_cancel₀ x.ne_zero, one_mul, add_sub_cancel])
  rw [of_mul, constant_zero hp ι (-1) (-1) (by simp), zero_add] at ha
  rw [of_inv, of_mul, of_inv] at hb
  exact square_of_relations (of p x) (of p d) ha hb

private lemma pair_zero (hp : 0 < p) (ι : ℂ →+* F) (x y : Fˣ) (c : ℂ)
    (h : (x : F) - y = ι c) : of p x * of p y = 0 := by
  by_cases he : (x : F) = y
  · rw [Units.ext he]
    exact square_zero hp ι y
  let d := Units.mk0 ((x : F) - y) (sub_ne_zero.mpr he)
  have hd : of p d = 0 := constant_zero hp ι d c h
  have hn : of p (-d) = 0 := constant_zero hp ι (-d) (-c) (by rw [map_neg, ← h]; rfl)
  have hs := of_mul_of_eq_zero p (x / d) (y / -d) (by
    simp only [Units.val_div_eq_div_val, Units.val_neg, div_neg, ← sub_eq_add_neg,
      ← sub_div, d, Units.val_mk0, div_self (sub_ne_zero.mpr he)])
  simpa only [div_eq_mul_inv, of_mul, of_inv, hd, hn, neg_zero, add_zero] using hs

-- Test an additive map on monic linear factors, then extend to fractions.
private lemma on_fractions (hp : 0 < p) (φ : ℂ[X] →+* F)
    (L : MilnorK F p →+ MilnorK F p)
    (hl : ∀ (x : Fˣ) (c : ℂ), (x : F) = φ (X + C c) → L (of p x) = 0)
    (u : Fˣ) (f g : ℂ[X]) (hu : φ f / φ g = (u : F)) : L (of p u) = 0 := by
  have poly (q : ℂ[X]) : ∀ h : φ q ≠ 0, L (of p (Units.mk0 (φ q) h)) = 0 := by
    have hq := IsAlgClosed.splits q
    induction hq using Submonoid.closure_induction with
    | mem q hq =>
      intro h
      obtain (⟨c, rfl⟩ | ⟨c, rfl⟩) := hq
      · rw [constant_zero hp (φ.comp C) _ c rfl, map_zero]
      · exact hl _ c rfl
    | one =>
      intro h
      rw [show Units.mk0 (φ 1) h = 1 from Units.ext (map_one φ), of_one, map_zero]
    | mul a b _ _ ia ib =>
      intro h
      have hab := mul_ne_zero_iff.mp (show φ a * φ b ≠ 0 by rwa [← map_mul])
      rw [show Units.mk0 (φ (a * b)) h =
        Units.mk0 (φ a) hab.1 * Units.mk0 (φ b) hab.2 from Units.ext (map_mul φ a b),
        of_mul, map_add, ia hab.1, ib hab.2, add_zero]
  have hf : φ f ≠ 0 := fun e ↦ u.ne_zero (by rw [← hu, e, zero_div])
  have hg : φ g ≠ 0 := fun e ↦ u.ne_zero (by rw [← hu, e, div_zero])
  have he : u = Units.mk0 (φ f) hf / Units.mk0 (φ g) hg := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact hu.symm
  rw [he, div_eq_mul_inv, of_mul, of_inv, map_add, map_neg, poly f hf, poly g hg,
    neg_zero, add_zero]

private abbrev K := MvRatFunc (Fin 1) ℂ

private lemma vanish (hp : 0 < p) (u v : Kˣ) : of p u * of p v = 0 := by
  let A := MvPolynomial (Fin 1) ℂ
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let φ : ℂ[X] →+* K := (algebraMap A K).comp e.symm.toRingEquiv.toRingHom
  have frac (w : Kˣ) : ∃ f g, φ f / φ g = (w : K) := by
    obtain ⟨f, g, _, h⟩ := IsFractionRing.div_surjective A (w : K)
    exact ⟨e f, e g, by simpa [φ] using h⟩
  obtain ⟨f, g, hu⟩ := frac u
  obtain ⟨r, s, hv⟩ := frac v
  refine on_fractions hp φ (AddMonoidHom.mulRight (of p v)) ?_ u f g hu
  intro x a hx
  refine on_fractions hp φ (AddMonoidHom.mulLeft (of p x)) ?_ v r s hv
  intro y b hy
  apply pair_zero hp (φ.comp C) x y (a - b)
  change (x : K) - y = φ (C (a - b))
  rw [hx, hy, ← map_sub φ, add_sub_add_left_eq_sub, map_sub C]

end OMA.OneVariable

theorem OMA.solution : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_bounded_R3.H1 := by
  intro n p hn hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [eq_bot_iff, MilnorK.grade, AddSubgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot, symbol_succ, symbol_succ, ← mul_assoc,
    OMA.OneVariable.vanish hp.pos, zero_mul]
