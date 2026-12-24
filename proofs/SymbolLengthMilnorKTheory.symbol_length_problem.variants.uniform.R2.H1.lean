import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The one-variable vanishing of Milnor K-theory modulo a prime in degrees at least two. -/

-- Credit: @bigdegenenergy

open MilnorK

private abbrev F := MvRatFunc (Fin 1) ℂ

private noncomputable def polyMap : Polynomial ℂ →+* F :=
  (algebraMap (MvPolynomial (Fin 1) ℂ) F).comp
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm.toRingHom

private theorem polyMap_injective : Function.Injective polyMap :=
  (IsFractionRing.injective (MvPolynomial (Fin 1) ℂ) F).comp
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm.injective

private theorem polyMap_C (a : ℂ) : polyMap (Polynomial.C a) = algebraMap ℂ F a := by
  change algebraMap (MvPolynomial (Fin 1) ℂ) F
    ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (algebraMap ℂ (Polynomial ℂ) a)) = _
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

private noncomputable def cUnit (a : ℂ) (ha : a ≠ 0) : Fˣ :=
  Units.mk0 (algebraMap ℂ F a) ((map_ne_zero _).2 ha)

private theorem cUnit_val (a : ℂ) (ha : a ≠ 0) : (cUnit a ha : F) = algebraMap ℂ F a := rfl

private noncomputable def lin (a : ℂ) : Fˣ :=
  Units.mk0 (polyMap (Polynomial.X - Polynomial.C a))
    (by simpa only [map_zero] using
      polyMap_injective.ne (sub_ne_zero.mpr (Polynomial.X_ne_C a)))

private theorem lin_val (a : ℂ) : (lin a : F) = polyMap Polynomial.X - algebraMap ℂ F a := by
  change polyMap (Polynomial.X - Polynomial.C a) = _
  rw [map_sub, polyMap_C]

private theorem cUnit_zero (p : ℕ) (hp : 0 < p) (a : ℂ) (ha : a ≠ 0) :
    of p (cUnit a ha) = 0 := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp
  have hb0 : b ≠ 0 := by
    intro h
    exact ha (by rw [← hb, h, zero_pow hp.ne'])
  have hpow : cUnit b hb0 ^ p = cUnit a ha := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, cUnit_val, cUnit_val, ← map_pow, hb]
  rw [← hpow, of_pow, nsmul_eq_mul, natCast_eq_zero, zero_mul]

-- Any subgroup containing constants and linear factors contains all rational functions.
private theorem mem_of_generators (S : Subgroup Fˣ)
    (hc : ∀ (a : ℂ) (ha : a ≠ 0), cUnit a ha ∈ S)
    (hl : ∀ a : ℂ, lin a ∈ S) (u : Fˣ) : u ∈ S := by
  have hprod (s : Multiset ℂ) : ∃ v ∈ S,
      (v : F) = polyMap (s.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, S.one_mem, by simp⟩
    | cons a s ih =>
      obtain ⟨v, hv, hvval⟩ := ih
      refine ⟨lin a * v, S.mul_mem (hl a) hv, ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Units.val_mul, hvval]
      rfl
  have hpoly (f : Polynomial ℂ) (hf : f ≠ 0) : ∃ v ∈ S, (v : F) = polyMap f := by
    obtain ⟨v, hv, hvval⟩ := hprod f.roots
    have hc0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    refine ⟨cUnit f.leadingCoeff hc0 * v, S.mul_mem (hc _ hc0) hv, ?_⟩
    rw [Units.val_mul, cUnit_val, hvval, ← polyMap_C, ← map_mul]
    exact congrArg polyMap (IsAlgClosed.splits f).eq_prod_roots.symm
  obtain ⟨f, g, hg, he⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 1) ℂ) (u : F)
  have hf : f ≠ 0 := by
    intro h
    exact u.ne_zero (by rw [← he, h, map_zero, zero_div])
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  obtain ⟨v, hv, hvval⟩ := hpoly (e f) (by simpa using e.injective.ne hf)
  obtain ⟨w, hw, hwval⟩ := hpoly (e g) (by simpa using e.injective.ne hg0)
  have hu : u = v / w := by
    apply Units.ext
    rw [Units.val_div_eq_div_val, hvval, hwval, ← he]
    change _ = algebraMap (MvPolynomial (Fin 1) ℂ) F (e.symm (e f)) /
      algebraMap (MvPolynomial (Fin 1) ℂ) F (e.symm (e g))
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rw [hu]
  exact S.div_mem hv hw

private theorem lin_mul_lin (p : ℕ) (hp : 0 < p) (a b : ℂ) :
    of p (lin a) * of p (lin b) = 0 := by
  by_cases hab : a = b
  · subst b
    let u := lin a
    change of p u * of p u = 0
    by_cases hu : (u : F) = 1
    · have he : u = 1 := Units.ext hu
      simp [he]
    let v := Units.mk0 (1 - (u : F)) (sub_ne_zero.mpr (Ne.symm hu))
    let c := cUnit (-1) (neg_ne_zero.mpr one_ne_zero)
    let w := c * v * u⁻¹
    have h₁ : (u : F) + (v : F) = 1 := by
      change (u : F) + (1 - (u : F)) = 1
      ring
    have h₂ : ((u⁻¹ : Fˣ) : F) + (w : F) = 1 := by
      simp only [w, c, Units.val_mul, Units.val_inv_eq_inv_val, cUnit_val, map_neg, map_one]
      change (u : F)⁻¹ + -(1 : F) * (1 - (u : F)) * (u : F)⁻¹ = 1
      field_simp [u.ne_zero] <;> ring
    have h := of_mul_of_eq_zero p u⁻¹ w h₂
    simp only [w, c, of_mul, of_inv, cUnit_zero p hp, zero_add, mul_add] at h
    erw [neg_mul (of p u) (of p v), neg_mul (of p u) (-of p u), mul_neg (of p u) (of p u),
      of_mul_of_eq_zero p u v h₁, neg_zero, neg_neg, zero_add] at h
    exact h
  · let d := cUnit (b - a) (sub_ne_zero.mpr (Ne.symm hab))
    let c := cUnit (-1) (neg_ne_zero.mpr one_ne_zero)
    let t := lin a * d⁻¹
    let s := c * lin b * d⁻¹
    have h : (t : F) + (s : F) = 1 := by
      simp only [t, s, c, Units.val_mul, Units.val_inv_eq_inv_val, cUnit_val, map_neg, map_one]
      rw [← add_mul, lin_val, lin_val]
      have he : polyMap Polynomial.X - algebraMap ℂ F a +
          -(1 : F) * (polyMap Polynomial.X - algebraMap ℂ F b) = (d : F) := by
        rw [show (d : F) = algebraMap ℂ F (b - a) from rfl, map_sub]
        ring
      rw [he, mul_inv_cancel₀ d.ne_zero]
    simpa only [t, s, d, c, of_mul, of_inv, cUnit_zero p hp, neg_zero, zero_add,
      add_zero] using of_mul_of_eq_zero p t s h

private theorem all_pairs (p : ℕ) (hp : 0 < p) (u v : Fˣ) : of p u * of p v = 0 := by
  have hright (a : ℂ) (v : Fˣ) : of p (lin a) * of p v = 0 := by
    let S : Subgroup Fˣ := {
      carrier := {v | of p (lin a) * of p v = 0}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change of p (lin a) * of p x = 0 at hx
        change of p (lin a) * of p y = 0 at hy
        change of p (lin a) * of p (x * y) = 0
        rw [of_mul, mul_add, hx, hy, add_zero]
      inv_mem' := by
        intro x hx
        change of p (lin a) * of p x = 0 at hx
        change of p (lin a) * of p x⁻¹ = 0
        rw [of_inv]
        erw [mul_neg (of p (lin a)) (of p x), hx, neg_zero] }
    exact mem_of_generators S (fun b hb ↦ by
      change of p (lin a) * of p (cUnit b hb) = 0
      rw [cUnit_zero p hp, mul_zero]) (lin_mul_lin p hp a) v
  let S : Subgroup Fˣ := {
    carrier := {u | of p u * of p v = 0}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change of p x * of p v = 0 at hx
      change of p y * of p v = 0 at hy
      change of p (x * y) * of p v = 0
      rw [of_mul, add_mul, hx, hy, add_zero]
    inv_mem' := by
      intro x hx
      change of p x * of p v = 0 at hx
      change of p x⁻¹ * of p v = 0
      rw [of_inv]
      erw [neg_mul (of p x) (of p v), hx, neg_zero] }
  exact mem_of_generators S (fun b hb ↦ by
    change of p (cUnit b hb) * of p v = 0
    rw [cUnit_zero p hp, zero_mul]) (fun a ↦ hright a v) u

theorem OMA.solution : OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_uniform_R2.H1 := by
  intro n p hn hp
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 + 1 := ⟨n - 2, by omega⟩
  rw [eq_bot_iff, MilnorK.grade, AddSubgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_bot, symbol_succ, symbol_succ, ← mul_assoc,
    all_pairs p hp.pos, zero_mul]
