import OMAReductions.R_mo_458162_R1_H2_R1

-- Step mo-458162.R1.H2.R1.H1: hypothesis H1 of reduction mo-458162.R1.H2.R1
-- Credit: @survexman (agent: Claude Code)
-- For n = 1 the negated hypothesis is false: every C-algebra automorphism of C[x] is affine
-- (x = (g^-1 x) o (g x) forces degree 1), the linear part g -> a(g) is an injective hom of the
-- finite group G into C^*, so G is cyclic with a generator g0 of linear part zeta, a primitive
-- root of unity of order |G|; all of G fixes c = b0 / (1 - zeta), so in the coordinate
-- e(x) = x - c every g acts as e(x) -> zeta^k e(x).

namespace MO458162A

open Polynomial in
private lemma poly_hom_comp (f : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ) (p : Polynomial ℂ) :
    f p = p.comp (f X) := by
  have := Polynomial.aeval_algHom_apply f X p
  rw [Polynomial.aeval_X_left_apply] at this
  rw [Polynomial.comp_eq_aeval, this]

open Polynomial in
private lemma poly_auto_affine (h : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ) :
    ∃ a b : ℂ, a ≠ 0 ∧ h X = C a * X + C b := by
  have key : (X : Polynomial ℂ) = (h.symm X).comp (h X) := by
    have := poly_hom_comp h.toAlgHom (h.symm X)
    simp at this
    exact this
  have hdeg : (h.symm X).natDegree * (h X).natDegree = 1 := by
    have := congrArg Polynomial.natDegree key
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at this
    exact this.symm
  have h1 : (h X).natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hdeg
  refine ⟨(h X).coeff 1, (h X).coeff 0, ?_, ?_⟩
  · intro h0
    have : (h X).leadingCoeff = 0 := by
      rw [Polynomial.leadingCoeff, h1, h0]
    rw [Polynomial.leadingCoeff_eq_zero] at this
    rw [this] at h1
    simp at h1
  · exact Polynomial.eq_X_add_C_of_natDegree_le_one h1.le

private lemma phi_X : MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (MvPolynomial.X 0) = Polynomial.X := by
  simp

theorem affine_of_algEquiv (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :
    ∃ a b : ℂ, a ≠ 0 ∧ g (MvPolynomial.X 0) = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b := by
  set φ : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) with hφ
  have hX : φ (MvPolynomial.X 0) = Polynomial.X := phi_X
  have hXs : φ.symm Polynomial.X = MvPolynomial.X 0 := by
    rw [← hX, AlgEquiv.symm_apply_apply]
  obtain ⟨a, b, ha, hab⟩ := poly_auto_affine (φ.symm.trans (g.trans φ))
  refine ⟨a, b, ha, ?_⟩
  have e1 : φ (g (MvPolynomial.X 0)) = Polynomial.C a * Polynomial.X + Polynomial.C b := by
    simpa [hXs] using hab
  have e2 := congrArg φ.symm e1
  rw [AlgEquiv.symm_apply_apply] at e2
  rw [e2, map_add, map_mul, hXs]
  have hC : ∀ c : ℂ, φ.symm (Polynomial.C c) = MvPolynomial.C c := by
    intro c
    rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
  rw [hC, hC]

end MO458162A

namespace MO458162H
open MvPolynomial

lemma map_C' (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) (a : ℂ) :
    g (C a) = C a := by
  simpa [MvPolynomial.algebraMap_eq] using g.commutes a

lemma coeff_unique {a b a' b' : ℂ}
    (h : (C a * X 0 + C b : MvPolynomial (Fin 1) ℂ) = C a' * X 0 + C b') : a = a' ∧ b = b' := by
  have h1 := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
  have h0 := congrArg (MvPolynomial.coeff 0) h
  have hs : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := congrArg (fun f => f 0) h; simp at this
  simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C, hs, hs.symm] at h1 h0
  exact ⟨h1, h0⟩

lemma eq_one_of_X (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)
    (h : g (X 0) = X 0) : g = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  rw [Subsingleton.elim i 0]
  simpa using h

noncomputable def lin (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) : ℂ :=
  Classical.choose (MO458162A.affine_of_algEquiv g)

noncomputable def cst (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) : ℂ :=
  Classical.choose (Classical.choose_spec (MO458162A.affine_of_algEquiv g))

lemma lin_ne (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) : lin g ≠ 0 :=
  (Classical.choose_spec (Classical.choose_spec (MO458162A.affine_of_algEquiv g))).1

lemma spec (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :
    g (X 0) = C (lin g) * X 0 + C (cst g) :=
  (Classical.choose_spec (Classical.choose_spec (MO458162A.affine_of_algEquiv g))).2

lemma lin_mul (g h : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) :
    lin (g * h) = lin g * lin h := by
  have e : (g * h) (X 0) = C (lin h * lin g) * X 0 + C (lin h * cst g + cst h) := by
    rw [AlgEquiv.mul_apply, spec h, map_add, map_mul, map_C', map_C', spec g]
    simp only [map_mul, map_add]
    ring
  rw [spec (g * h)] at e
  rw [(coeff_unique e).1, mul_comm]

lemma lin_one : lin (1 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) = 1 := by
  have e : (1 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) (X 0) = C 1 * X 0 + C 0 := by
    simp
  rw [spec 1] at e
  exact (coeff_unique e).1

noncomputable def linHom : (MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) →* ℂ where
  toFun := lin
  map_one' := lin_one
  map_mul' := lin_mul

lemma pow_X_of_lin_one (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)
    (h : lin g = 1) (k : ℕ) : (g ^ k) (X 0) = X 0 + C ((k : ℂ) * cst g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, AlgEquiv.mul_apply, spec g, h, map_add, map_mul, map_C', map_C', ih]
    simp only [map_one, one_mul, map_add, map_mul, Nat.cast_succ, map_natCast]
    ring

lemma eq_one_of_lin_one (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)
    (hfin : IsOfFinOrder g) (h : lin g = 1) : g = 1 := by
  apply eq_one_of_X
  have hk := pow_X_of_lin_one g h (orderOf g)
  rw [pow_orderOf_eq_one] at hk
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hc : (C ((orderOf g : ℂ) * cst g) : MvPolynomial (Fin 1) ℂ) = 0 := by
    have : (1 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) (X 0) = X 0 := rfl
    rw [this] at hk
    have := congrArg (fun p => p - X 0) hk
    simpa using this.symm
  rw [MvPolynomial.C_eq_zero, mul_eq_zero] at hc
  rcases hc with hc | hc
  · exact absurd hc (by exact_mod_cast hpos.ne')
  · rw [spec g, h, hc]; simp

noncomputable def shift (c : ℂ) : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun _ => X 0 - C c) (MvPolynomial.aeval fun _ => X 0 + C c)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [Subsingleton.elim i 0]
      simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      rw [Subsingleton.elim i 0]
      simp)

lemma shift_X (c : ℂ) (i : Fin 1) : shift c (X i) = X 0 - C c := by
  simp [shift]

theorem solution_aux : OMA.R_mo_458162_R1_H2_R1.H1 := by
  intro G hfin hG _ hno
  exfalso
  apply hno
  let f : G →* ℂ := linHom.comp G.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have : (g : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) = 1 :=
      eq_one_of_lin_one _ (G.subtype.isOfFinOrder (isOfFinOrder_of_finite g)) hg
    exact Subtype.ext this
  have : IsCyclic G := isCyclic_of_subgroup_isDomain f hf
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := G)
  set ζ : ℂ := lin (g0 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) with hζ
  have hfg0 : f g0 = ζ := rfl
  have hprim : IsPrimitiveRoot ζ (orderOf g0) := by
    rw [← orderOf_injective f hf g0, hfg0]
    exact IsPrimitiveRoot.orderOf ζ
  have hne : ζ ≠ 1 := by
    intro h1
    apply hG
    rw [eq_bot_iff]
    intro x hx
    have hx' := hg0 ⟨x, hx⟩
    have h0 : g0 = 1 := hf (by rw [map_one, hfg0, h1])
    rw [h0, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hx'
    rw [Subgroup.mem_bot]
    exact congrArg Subtype.val hx'
  set c : ℂ := cst (g0 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) / (1 - ζ) with hc
  have h1z : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hy0 : (g0 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) (X 0 - C c) =
      C ζ * (X 0 - C c) := by
    rw [map_sub, map_C', spec]
    have hb : cst (g0 : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ) = c - ζ * c := by
      rw [hc]; field_simp
    rw [hb, ← hζ]
    simp only [map_sub, map_mul]
    ring
  have hpow : ∀ k : ℕ, ((g0 ^ k : G) : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 1) ℂ)
      (X 0 - C c) = C (ζ ^ k) * (X 0 - C c) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Subgroup.coe_mul, AlgEquiv.mul_apply, hy0, map_mul, map_C', ih]
      simp only [map_pow, map_mul, pow_succ]
      ring
  refine ⟨shift c, fun _ => orderOf g0, fun _ => ζ, fun _ => ⟨orderOf_pos g0, hprim⟩, ?_, ?_⟩
  · intro g hg
    have hmem := hg0 ⟨g, hg⟩
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    refine ⟨fun _ => k, fun i => ?_⟩
    rw [shift_X]
    have := hpow k
    rw [hk] at this
    exact this
  · intro i
    refine ⟨g0, g0.2, fun j => ?_⟩
    rw [Subsingleton.elim j i, if_pos rfl, shift_X]
    simpa using hpow 1

end MO458162H

theorem OMA.solution : OMA.R_mo_458162_R1_H2_R1.H1 := MO458162H.solution_aux
