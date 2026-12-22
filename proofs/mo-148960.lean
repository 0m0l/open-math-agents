import OMAStatements.S_mo_148960

/-!
# Disproof for mo-148960: A non-CM quartic field inside `End_HS(H)` of degree equal to `dim_ℚ H`

We construct an explicit counterexample:
- `H₀` is the weight-1 polarizable pure rational Hodge structure `ℚ⁴ ≅ ℚ(i) × ℚ(i)`
  (coming from `H¹(E × E, ℚ)` for `E = ℂ / ℤ[i]`), with `H^{1,0}` and `H^{0,1}` each
  2-dimensional and polarization `Q₀(x, y) = x₁ y₀ - x₀ y₁ + x₃ y₂ - x₂ y₃`.
- `F₀ = ℚ[X] / (X⁴ - 4 X² + 5) ≅ ℚ(√(2 + i))` is a quartic number field (`[F₀ : ℚ] = 4 = dim H₀`).
- The matrix `[[0, 2 + i], [1, 0]] ∈ M₂(ℚ(i)) ⊆ End_HS(H₀)` satisfies `(A² - 2I)² + I = 0`,
  giving a ring homomorphism `F₀ →+* H₀.EndHS`.
- `F₀` has no totally real quadratic subfield, hence is not a CM field.
-/

namespace OMA.P_mo_148960

open scoped TensorProduct
open OMA.S_mo_148960

section HodgeCounterexample

private noncomputable def eC : (ℂ ⊗[ℚ] (Fin 4 → ℚ)) ≃ₗ[ℂ] (Fin 4 → ℂ) :=
  ((Pi.basisFun ℚ (Fin 4)).baseChange ℂ).equivFun

private lemma eC_tmul (z : ℂ) (v : Fin 4 → ℚ) (k : Fin 4) :
    eC (z ⊗ₜ v) k = z * (v k : ℂ) := by
  simp [eC, Algebra.smul_def, mul_comm]

private lemma eC_conjC (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) (k : Fin 4) :
    eC (conjC (Fin 4 → ℚ) u) k = star (eC u k) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z v => simp [conjC, eC_tmul]
  | add x y hx hy => simp [hx, hy]

private noncomputable def piece10 : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) where
  carrier := { u | eC u 1 = -Complex.I * eC u 0 ∧ eC u 3 = -Complex.I * eC u 2 }
  add_mem' ha hb := ⟨by simp [ha.1, hb.1]; ring, by simp [ha.2, hb.2]; ring⟩
  zero_mem' := by simp
  smul_mem' c x hx := ⟨by simp [hx.1]; ring, by simp [hx.2]; ring⟩

private noncomputable def piece01 : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) where
  carrier := { u | eC u 1 = Complex.I * eC u 0 ∧ eC u 3 = Complex.I * eC u 2 }
  add_mem' ha hb := ⟨by simp [ha.1, hb.1]; ring, by simp [ha.2, hb.2]; ring⟩
  zero_mem' := by simp
  smul_mem' c x hx := ⟨by simp [hx.1]; ring, by simp [hx.2]; ring⟩

private noncomputable def piece₀ (p q : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (Fin 4 → ℚ)) :=
  if p = 1 ∧ q = 0 then piece10 else if p = 0 ∧ q = 1 then piece01 else ⊥

private lemma mem_piece₀_10 {u : ℂ ⊗[ℚ] (Fin 4 → ℚ)} :
    u ∈ piece₀ 1 0 ↔ eC u 1 = -Complex.I * eC u 0 ∧ eC u 3 = -Complex.I * eC u 2 := by
  simp [piece₀, piece10]

private lemma mem_piece₀_01 {u : ℂ ⊗[ℚ] (Fin 4 → ℚ)} :
    u ∈ piece₀ 0 1 ↔ eC u 1 = Complex.I * eC u 0 ∧ eC u 3 = Complex.I * eC u 2 := by
  simp [piece₀, piece01]

private lemma conjC_eq_zero_iff (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    conjC (Fin 4 → ℚ) u = 0 ↔ u = 0 := by
  constructor
  · intro h
    apply eC.injective
    ext k
    have hk := congrFun (congrArg eC h) k
    rw [eC_conjC, map_zero, Pi.zero_apply, star_eq_zero] at hk
    exact hk
  · intro h
    subst h
    simp

private lemma star_I_eq : star Complex.I = -Complex.I := by
  simp

private noncomputable def H₀ : PureHodgeStructure where
  carrier := Fin 4 → ℚ
  addCommGroup := inferInstance
  moduleQ := inferInstance
  finiteDimensional := inferInstance
  weight := 1
  piece := piece₀
  pure_support p q h := by
    dsimp [piece₀]
    split_ifs with h1 h2
    · exfalso; omega
    · exfalso; omega
    · rfl
  hodge_symm p q u := by
    by_cases h1 : p = 1 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h1
      rw [mem_piece₀_10, mem_piece₀_01, eC_conjC, eC_conjC, eC_conjC, eC_conjC]
      constructor
      · rintro ⟨ha, hb⟩
        exact ⟨by rw [ha, star_mul, star_neg, star_I_eq, neg_neg, mul_comm],
          by rw [hb, star_mul, star_neg, star_I_eq, neg_neg, mul_comm]⟩
      · rintro ⟨ha, hb⟩
        have ha' := congrArg star ha
        have hb' := congrArg star hb
        rw [star_star, star_mul, star_I_eq, star_star] at ha'
        rw [star_star, star_mul, star_I_eq, star_star] at hb'
        exact ⟨by rw [ha']; ring, by rw [hb']; ring⟩
    · by_cases h2 : p = 0 ∧ q = 1
      · obtain ⟨rfl, rfl⟩ := h2
        rw [mem_piece₀_01, mem_piece₀_10, eC_conjC, eC_conjC, eC_conjC, eC_conjC]
        constructor
        · rintro ⟨ha, hb⟩
          exact ⟨by rw [ha, star_mul, star_I_eq]; ring,
            by rw [hb, star_mul, star_I_eq]; ring⟩
        · rintro ⟨ha, hb⟩
          have ha' := congrArg star ha
          have hb' := congrArg star hb
          rw [star_star, star_mul, star_neg, star_I_eq, neg_neg, star_star] at ha'
          rw [star_star, star_mul, star_neg, star_I_eq, neg_neg, star_star] at hb'
          exact ⟨by rw [ha']; ring, by rw [hb']; ring⟩
      · have hqp1 : ¬ (q = 1 ∧ p = 0) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        have hqp2 : ¬ (q = 0 ∧ p = 1) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        have hpq_bot : piece₀ p q = ⊥ := by simp [piece₀, h1, h2]
        have hqp_bot : piece₀ q p = ⊥ := by simp [piece₀, hqp1, hqp2]
        rw [hpq_bot, hqp_bot, Submodule.mem_bot, Submodule.mem_bot, conjC_eq_zero_iff]
  hodge_indep := by
    rw [iSupIndep_def]
    intro p
    rw [disjoint_iff, eq_bot_iff]
    intro u hu
    simp only [Submodule.mem_inf] at hu
    rcases hu with ⟨hu1, hu2⟩
    by_cases hp1 : p = 1
    · subst hp1
      have hle : (⨆ (j : ℤ) (_ : j ≠ 1), piece₀ j (1 - j)) ≤ piece₀ 0 1 := by
        refine iSup₂_le fun j hj => ?_
        by_cases hj0 : j = 0
        · subst hj0; exact le_rfl
        · have hbot : piece₀ j (1 - j) = ⊥ := by
            simp only [piece₀]
            split_ifs with a b
            · exfalso; exact hj a.1
            · exfalso; exact hj0 b.1
            · rfl
          rw [hbot]
          exact bot_le
      have hu2' := hle hu2
      rw [show (1 - 1 : ℤ) = 0 by rfl, mem_piece₀_10] at hu1
      rw [mem_piece₀_01] at hu2'
      apply eC.injective
      ext k
      have hk0 : eC u 0 = 0 := by
        have : Complex.I * eC u 0 = -Complex.I * eC u 0 := hu2'.1.symm.trans hu1.1
        have h2 : (2 * Complex.I) * eC u 0 = 0 := by linear_combination this
        exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
      have hk2 : eC u 2 = 0 := by
        have : Complex.I * eC u 2 = -Complex.I * eC u 2 := hu2'.2.symm.trans hu1.2
        have h2 : (2 * Complex.I) * eC u 2 = 0 := by linear_combination this
        exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
      fin_cases k <;> simp [hk0, hk2, hu1.1, hu1.2]
    · by_cases hp0 : p = 0
      · subst hp0
        have hle : (⨆ (j : ℤ) (_ : j ≠ 0), piece₀ j (1 - j)) ≤ piece₀ 1 0 := by
          refine iSup₂_le fun j hj => ?_
          by_cases hj1 : j = 1
          · subst hj1; exact le_rfl
          · have hbot : piece₀ j (1 - j) = ⊥ := by
              simp only [piece₀]
              split_ifs with a b
              · exfalso; exact hj1 a.1
              · exfalso; exact hj b.1
              · rfl
            rw [hbot]
            exact bot_le
        have hu2' := hle hu2
        rw [show (1 - 0 : ℤ) = 1 by rfl, mem_piece₀_01] at hu1
        rw [mem_piece₀_10] at hu2'
        apply eC.injective
        ext k
        have hk0 : eC u 0 = 0 := by
          have : Complex.I * eC u 0 = -Complex.I * eC u 0 := hu1.1.symm.trans hu2'.1
          have h2 : (2 * Complex.I) * eC u 0 = 0 := by linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
        have hk2 : eC u 2 = 0 := by
          have : Complex.I * eC u 2 = -Complex.I * eC u 2 := hu1.2.symm.trans hu2'.2
          have h2 : (2 * Complex.I) * eC u 2 = 0 := by linear_combination this
          exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
        fin_cases k <;> simp [hk0, hk2, hu1.1, hu1.2]
      · have hbot : piece₀ p (1 - p) = ⊥ := by
          simp only [piece₀]
          split_ifs with a b
          · exfalso; exact hp1 a.1
          · exfalso; exact hp0 b.1
          · rfl
        rw [hbot] at hu1
        exact hu1
  hodge_top := by
    rw [eq_top_iff]
    intro u _
    let u₁ : ℂ ⊗[ℚ] (Fin 4 → ℚ) :=
      eC.symm ![(eC u 0 + Complex.I * eC u 1) / 2,
        -Complex.I * ((eC u 0 + Complex.I * eC u 1) / 2),
        (eC u 2 + Complex.I * eC u 3) / 2,
        -Complex.I * ((eC u 2 + Complex.I * eC u 3) / 2)]
    let u₀ : ℂ ⊗[ℚ] (Fin 4 → ℚ) :=
      eC.symm ![(eC u 0 - Complex.I * eC u 1) / 2,
        Complex.I * ((eC u 0 - Complex.I * eC u 1) / 2),
        (eC u 2 - Complex.I * eC u 3) / 2,
        Complex.I * ((eC u 2 - Complex.I * eC u 3) / 2)]
    have hu₁ : u₁ ∈ piece₀ 1 (1 - 1) := by
      rw [show (1 - 1 : ℤ) = 0 by rfl, mem_piece₀_10]
      simp [u₁]
    have hu₀ : u₀ ∈ piece₀ 0 (1 - 0) := by
      rw [show (1 - 0 : ℤ) = 1 by rfl, mem_piece₀_01]
      simp [u₀]
    have hsum : u₁ + u₀ = u := by
      apply eC.injective
      ext k
      fin_cases k <;> simp [u₁, u₀] <;> ring_nf <;> simp [Complex.I_sq]
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 1 hu₁) (Submodule.mem_iSup_of_mem 0 hu₀)

private lemma H₀_effective : H₀.IsEffective := by
  intro p q hpq
  dsimp [H₀, piece₀]
  split_ifs with h1 h2
  · exfalso; omega
  · exfalso; omega
  · rfl

private lemma H₀_nontate : ∃ p q : ℤ, p ≠ q ∧ H₀.piece p q ≠ ⊥ := by
  refine ⟨1, 0, by omega, ?_⟩
  intro hbot
  let w : ℂ ⊗[ℚ] (Fin 4 → ℚ) := eC.symm ![1, -Complex.I, 0, 0]
  have hw_mem : w ∈ piece₀ 1 0 := by
    rw [mem_piece₀_10]
    simp [w]
  have hbot' : piece₀ 1 0 = ⊥ := hbot
  rw [hbot', Submodule.mem_bot] at hw_mem
  have h0 := congrFun (congrArg eC hw_mem) 0
  simp [w] at h0

private noncomputable def Q₀ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => x 1 * y 0 - x 0 * y 1 + x 3 * y 2 - x 2 * y 3)
    (fun a b y => by simp; ring)
    (fun c a y => by simp; ring)
    (fun x a b => by simp; ring)
    (fun c x y => by simp; ring)

private lemma complexifyBilin_Q₀ (u v : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    complexifyBilin Q₀ u v =
      eC u 1 * eC v 0 - eC u 0 * eC v 1 + eC u 3 * eC v 2 - eC u 2 * eC v 3 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z₁ x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul z₂ y =>
      simp only [complexifyBilin, TensorProduct.lift.tmul, LinearMap.mk₂_apply, Q₀, eC_tmul]
      push_cast
      ring
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂, Pi.add_apply]
      ring
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂, Pi.add_apply]
    ring

private lemma Q₀_alt (x y : Fin 4 → ℚ) : Q₀ x y = (-1 : ℚ) ^ (1 : ℤ) * Q₀ y x := by
  simp [Q₀]
  ring

private lemma Q₀_orthog (p₁ q₁ p₂ q₂ : ℤ) (hneq : p₁ ≠ q₂ ∨ q₁ ≠ p₂)
    (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) (hu : u ∈ piece₀ p₁ q₁)
    (v : ℂ ⊗[ℚ] (Fin 4 → ℚ)) (hv : v ∈ piece₀ p₂ q₂) :
    complexifyBilin Q₀ u v = 0 := by
  by_cases h1a : p₁ = 1 ∧ q₁ = 0
  · obtain ⟨rfl, rfl⟩ := h1a
    rw [mem_piece₀_10] at hu
    by_cases h2a : p₂ = 1 ∧ q₂ = 0
    · obtain ⟨rfl, rfl⟩ := h2a
      rw [mem_piece₀_10] at hv
      rw [complexifyBilin_Q₀, hu.1, hu.2, hv.1, hv.2]
      ring
    · by_cases h2b : p₂ = 0 ∧ q₂ = 1
      · exfalso; obtain ⟨rfl, rfl⟩ := h2b; exact hneq.elim (fun h => h rfl) (fun h => h rfl)
      · have hv_bot : piece₀ p₂ q₂ = ⊥ := by simp [piece₀, h2a, h2b]
        rw [hv_bot, Submodule.mem_bot] at hv
        rw [hv, map_zero]
  · by_cases h1b : p₁ = 0 ∧ q₁ = 1
    · obtain ⟨rfl, rfl⟩ := h1b
      rw [mem_piece₀_01] at hu
      by_cases h2a : p₂ = 1 ∧ q₂ = 0
      · exfalso; obtain ⟨rfl, rfl⟩ := h2a; exact hneq.elim (fun h => h rfl) (fun h => h rfl)
      · by_cases h2b : p₂ = 0 ∧ q₂ = 1
        · obtain ⟨rfl, rfl⟩ := h2b
          rw [mem_piece₀_01] at hv
          rw [complexifyBilin_Q₀, hu.1, hu.2, hv.1, hv.2]
          ring
        · have hv_bot : piece₀ p₂ q₂ = ⊥ := by simp [piece₀, h2a, h2b]
          rw [hv_bot, Submodule.mem_bot] at hv
          rw [hv, map_zero]
    · have hu_bot : piece₀ p₁ q₁ = ⊥ := by simp [piece₀, h1a, h1b]
      rw [hu_bot, Submodule.mem_bot] at hu
      rw [hu, map_zero, LinearMap.zero_apply]

private lemma Q₀_pos (p q : ℤ) (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) (hu : u ∈ piece₀ p q) (hne : u ≠ 0) :
    (Complex.I ^ (p - q) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).im = 0 ∧
    0 < (Complex.I ^ (p - q) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).re := by
  by_cases h1a : p = 1 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h1a
    rw [mem_piece₀_10] at hu
    have him : (Complex.I ^ (1 - 0 : ℤ) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).im = 0 := by
      rw [sub_zero, zpow_one, complexifyBilin_Q₀, eC_conjC, eC_conjC, eC_conjC, eC_conjC,
        hu.1, hu.2]
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
    have hre : 0 < (Complex.I ^ (1 - 0 : ℤ) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).re := by
      have hval : (Complex.I ^ (1 - 0 : ℤ) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).re =
          2 * ((eC u 0).re ^ 2 + (eC u 0).im ^ 2 + (eC u 2).re ^ 2 + (eC u 2).im ^ 2) := by
        rw [sub_zero, zpow_one, complexifyBilin_Q₀, eC_conjC, eC_conjC, eC_conjC, eC_conjC,
          hu.1, hu.2]
        simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [hval]
      have hnz : eC u 0 ≠ 0 ∨ eC u 2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hne
        apply eC.injective
        ext k
        fin_cases k <;> simp [hboth.1, hboth.2, hu.1, hu.2]
      rcases hnz with h0 | h2
      · have hpos : 0 < (eC u 0).re ^ 2 + (eC u 0).im ^ 2 := by
          by_contra hle
          have : (eC u 0).re = 0 ∧ (eC u 0).im = 0 := ⟨by nlinarith, by nlinarith⟩
          exact h0 (Complex.ext this.1 this.2)
        nlinarith [sq_nonneg (eC u 2).re, sq_nonneg (eC u 2).im]
      · have hpos : 0 < (eC u 2).re ^ 2 + (eC u 2).im ^ 2 := by
          by_contra hle
          have : (eC u 2).re = 0 ∧ (eC u 2).im = 0 := ⟨by nlinarith, by nlinarith⟩
          exact h2 (Complex.ext this.1 this.2)
        nlinarith [sq_nonneg (eC u 0).re, sq_nonneg (eC u 0).im]
    exact ⟨him, hre⟩
  · by_cases h1b : p = 0 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := h1b
      rw [mem_piece₀_01] at hu
      have him : (Complex.I ^ (0 - 1 : ℤ) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).im = 0 := by
        rw [zero_sub, zpow_neg_one, Complex.inv_I, complexifyBilin_Q₀, eC_conjC, eC_conjC,
          eC_conjC, eC_conjC, hu.1, hu.2]
        simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hre : 0 < (Complex.I ^ (0 - 1 : ℤ) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).re := by
        have hval : (Complex.I ^ (0 - 1 : ℤ) * complexifyBilin Q₀ u (conjC (Fin 4 → ℚ) u)).re =
            2 * ((eC u 0).re ^ 2 + (eC u 0).im ^ 2 + (eC u 2).re ^ 2 + (eC u 2).im ^ 2) := by
          rw [zero_sub, zpow_neg_one, Complex.inv_I, complexifyBilin_Q₀, eC_conjC, eC_conjC,
            eC_conjC, eC_conjC, hu.1, hu.2]
          simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
        rw [hval]
        have hnz : eC u 0 ≠ 0 ∨ eC u 2 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hne
          apply eC.injective
          ext k
          fin_cases k <;> simp [hboth.1, hboth.2, hu.1, hu.2]
        rcases hnz with h0 | h2
        · have hpos : 0 < (eC u 0).re ^ 2 + (eC u 0).im ^ 2 := by
            by_contra hle
            have : (eC u 0).re = 0 ∧ (eC u 0).im = 0 := ⟨by nlinarith, by nlinarith⟩
            exact h0 (Complex.ext this.1 this.2)
          nlinarith [sq_nonneg (eC u 2).re, sq_nonneg (eC u 2).im]
        · have hpos : 0 < (eC u 2).re ^ 2 + (eC u 2).im ^ 2 := by
            by_contra hle
            have : (eC u 2).re = 0 ∧ (eC u 2).im = 0 := ⟨by nlinarith, by nlinarith⟩
            exact h2 (Complex.ext this.1 this.2)
          nlinarith [sq_nonneg (eC u 0).re, sq_nonneg (eC u 0).im]
      exact ⟨him, hre⟩
    · exfalso
      have hu_bot : piece₀ p q = ⊥ := by simp [piece₀, h1a, h1b]
      rw [hu_bot, Submodule.mem_bot] at hu
      exact hne hu

private lemma H₀_polarizable : H₀.IsPolarizable :=
  ⟨Q₀, Q₀_alt, Q₀_orthog, Q₀_pos⟩

private lemma H₀_dim : Module.finrank ℚ H₀.carrier = 4 := by
  change Module.finrank ℚ (Fin 4 → ℚ) = 4
  simp

end HodgeCounterexample

section QuarticField

private noncomputable def polyPZ : Polynomial ℤ :=
  Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 5

private noncomputable def polyP : Polynomial ℚ :=
  Polynomial.X ^ 4 - 4 * Polynomial.X ^ 2 + 5

private lemma polyPZ_eq : polyPZ = Polynomial.X ^ 4 - (4 * Polynomial.X ^ 2 - 5) := by
  dsimp [polyPZ]; ring

private lemma polyPZ_monic : polyPZ.Monic := by
  rw [polyPZ_eq]
  refine (Polynomial.monic_X_pow 4).sub_of_left ?_
  compute_degree!

private lemma polyPZ_natDegree : polyPZ.natDegree = 4 := by
  rw [polyPZ_eq]
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · rw [Polynomial.natDegree_X_pow]
    compute_degree!

private lemma polyP_natDegree : polyP.natDegree = 4 := by
  have hsub : polyP = Polynomial.X ^ 4 - (4 * Polynomial.X ^ 2 - 5) := by
    dsimp [polyP]; ring
  rw [hsub, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · rw [Polynomial.natDegree_X_pow]
    compute_degree!

private lemma polyPZ_irreducible : Irreducible polyPZ := by
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [polyPZ_natDegree] at hdeg
    omega
  · intro a b hab
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨ha_nu, hb_nu⟩
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab]
      exact polyPZ_monic
    have ha_lead : a.leadingCoeff = 1 ∨ a.leadingCoeff = -1 :=
      Int.mul_eq_one_iff_eq_one_or_neg_one.mp hlead |>.imp And.left And.left
    suffices hmono : ∀ (p q : Polynomial ℤ), polyPZ = p * q →
        p.Monic → q.Monic → ¬ IsUnit p → ¬ IsUnit q → False by
      rcases ha_lead with ha1 | ha1
      · have hb1 : b.leadingCoeff = 1 := by rw [ha1, one_mul] at hlead; exact hlead
        exact hmono a b hab ha1 hb1 ha_nu hb_nu
      · have hb1 : b.leadingCoeff = -1 := by rw [ha1] at hlead; omega
        refine hmono (-a) (-b) (by rw [hab]; ring) ?_ ?_ (by simpa using ha_nu)
          (by simpa using hb_nu)
        · change (-a).leadingCoeff = 1
          rw [Polynomial.leadingCoeff_neg, ha1]; ring
        · change (-b).leadingCoeff = 1
          rw [Polynomial.leadingCoeff_neg, hb1]; ring
    intro p q hpq hp_mon hq_mon hp_nu hq_nu
    have hdeg_sum : p.natDegree + q.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul hp_mon.ne_zero hq_mon.ne_zero, ← hpq, polyPZ_natDegree]
    have hp_pos : 1 ≤ p.natDegree := by
      by_contra hlt
      have h0 : p.natDegree = 0 := by omega
      have hp1 : p = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        have hl : p.coeff 0 = 1 := by rw [← h0]; exact hp_mon.coeff_natDegree
        simp [hl]
      exact hp_nu (hp1 ▸ isUnit_one)
    have hq_pos : 1 ≤ q.natDegree := by
      by_contra hlt
      have h0 : q.natDegree = 0 := by omega
      have hq1 : q = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
        have hl : q.coeff 0 = 1 := by rw [← h0]; exact hq_mon.coeff_natDegree
        simp [hl]
      exact hq_nu (hq1 ▸ isUnit_one)
    have h1_or_2 : p.natDegree = 1 ∨ q.natDegree = 1 ∨ (p.natDegree = 2 ∧ q.natDegree = 2) := by
      omega
    have monic_deg1 : ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 1 →
        f = Polynomial.X + Polynomial.C (f.coeff 0) := by
      intro f hf_mon hf1
      have hl : f.coeff 1 = 1 := by rw [← hf1]; exact hf_mon.coeff_natDegree
      ext n
      rcases n with _ | _ | n
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C, hl]; norm_num
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs <;> first | contradiction | omega
    have monic_deg2 : ∀ f : Polynomial ℤ, f.Monic → f.natDegree = 2 →
        f = Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X +
          Polynomial.C (f.coeff 0) := by
      intro f hf_mon hf2
      have hl : f.coeff 2 = 1 := by rw [← hf2]; exact hf_mon.coeff_natDegree
      ext n
      rcases n with _ | _ | _ | n
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
      · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, hl]; norm_num
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs <;> first | contradiction | omega
    rcases h1_or_2 with hp1 | hq1 | ⟨hp2, hq2⟩
    · have hf := monic_deg1 p hp_mon hp1
      let r : ℤ := -p.coeff 0
      have hrp : p.eval r = 0 := by rw [hf]; simp [r]
      have hr : polyPZ.eval r = 0 := by rw [hpq, Polynomial.eval_mul, hrp, zero_mul]
      simp [polyPZ] at hr
      nlinarith [sq_nonneg (r ^ 2 - 2)]
    · have hf := monic_deg1 q hq_mon hq1
      let r : ℤ := -q.coeff 0
      have hrq : q.eval r = 0 := by rw [hf]; simp [r]
      have hr : polyPZ.eval r = 0 := by rw [hpq, Polynomial.eval_mul, hrq, mul_zero]
      simp [polyPZ] at hr
      nlinarith [sq_nonneg (r ^ 2 - 2)]
    · have hp_eq := monic_deg2 p hp_mon hp2
      have hq_eq := monic_deg2 q hq_mon hq2
      let a₁ := p.coeff 1
      let a₀ := p.coeff 0
      let b₁ := q.coeff 1
      let b₀ := q.coeff 0
      have hmul_eq : (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) *
          (Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀) =
          Polynomial.X ^ 4 + Polynomial.C (a₁ + b₁) * Polynomial.X ^ 3 +
            Polynomial.C (a₀ + b₀ + a₁ * b₁) * Polynomial.X ^ 2 +
            Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X + Polynomial.C (a₀ * b₀) := by
        simp only [map_add, map_mul]
        ring
      have hpoly : Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 5 =
          Polynomial.X ^ 4 + Polynomial.C (a₁ + b₁) * Polynomial.X ^ 3 +
            Polynomial.C (a₀ + b₀ + a₁ * b₁) * Polynomial.X ^ 2 +
            Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X + Polynomial.C (a₀ * b₀) := by
        calc
          Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 5
              = polyPZ := by simp [polyPZ]
          _ = p * q := hpq
          _ = (Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀) *
                (Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀) := by
              rw [hp_eq, hq_eq]
          _ = _ := hmul_eq
      have hc0 := congrArg (fun f : Polynomial ℤ => f.coeff 0) hpoly
      have hc1 := congrArg (fun f : Polynomial ℤ => f.coeff 1) hpoly
      have hc2 := congrArg (fun f : Polynomial ℤ => f.coeff 2) hpoly
      have hc3 := congrArg (fun f : Polynomial ℤ => f.coeff 3) hpoly
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X] at hc0 hc1 hc2 hc3
      norm_num at hc0 hc1 hc2 hc3
      have hmul5 : a₀ * b₀ = 5 := hc0.symm
      have hlin1 : a₀ * b₁ + a₁ * b₀ = 0 := hc1.symm
      have hsum4 : a₀ + b₀ + a₁ * b₁ = -4 := hc2.symm
      have hlin3 : a₁ + b₁ = 0 := hc3.symm
      have hb1 : b₁ = -a₁ := by linarith
      rw [hb1] at hlin1 hsum4
      have hfac : a₁ * (b₀ - a₀) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with ha1_0 | hba
      · rw [ha1_0] at hsum4
        nlinarith [sq_nonneg (a₀ - b₀)]
      · have ha0b0 : b₀ = a₀ := by linarith
        rw [ha0b0] at hmul5
        have hbd1 : a₀ ≤ 2 := by nlinarith
        have hbd2 : -2 ≤ a₀ := by nlinarith
        interval_cases a₀ <;> norm_num at hmul5

private lemma polyP_irreducible : Irreducible polyP := by
  have hcast : polyP = polyPZ.map (Int.castRingHom ℚ) := by
    ext n
    simp [polyP, polyPZ]
  rw [hcast]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    polyPZ_monic.isPrimitive).mp polyPZ_irreducible

private noncomputable abbrev F₀ : Type := AdjoinRoot polyP

private instance : Fact (Irreducible polyP) := ⟨polyP_irreducible⟩

private noncomputable def F₀_pb : PowerBasis ℚ F₀ :=
  AdjoinRoot.powerBasis polyP_irreducible.ne_zero

private lemma F₀_pb_dim : F₀_pb.dim = 4 := by
  change polyP.natDegree = 4
  exact polyP_natDegree

private noncomputable def F₀_basis : Module.Basis (Fin 4) ℚ F₀ :=
  F₀_pb.basis.reindex (finCongr F₀_pb_dim)

private lemma F₀_basis_apply (i : Fin 4) :
    F₀_basis i = AdjoinRoot.root polyP ^ i.1 := by
  rw [F₀_basis, Module.Basis.reindex_apply, F₀_pb.basis_eq_pow]
  rfl

private lemma F₀_basis_0 : F₀_basis 0 = 1 := by
  rw [F₀_basis_apply]
  exact pow_zero _

private lemma F₀_basis_1 : F₀_basis 1 = AdjoinRoot.root polyP := by
  rw [F₀_basis_apply]
  exact pow_one _

private lemma F₀_basis_2 : F₀_basis 2 = AdjoinRoot.root polyP ^ 2 := by
  rw [F₀_basis_apply]
  rfl

private lemma F₀_basis_3 : F₀_basis 3 = AdjoinRoot.root polyP ^ 3 := by
  rw [F₀_basis_apply]
  rfl

private instance : NumberField F₀ where
  to_charZero := inferInstance
  to_finiteDimensional := F₀_pb.finite

private lemma F₀_finrank : Module.finrank ℚ F₀ = 4 := by
  rw [F₀_pb.finrank, F₀_pb_dim]

private noncomputable def A₀ : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun v := ![2 * v 2 - v 3, v 2 + 2 * v 3, v 0, v 1]
  map_add' x y := by ext k; fin_cases k <;> simp <;> ring
  map_smul' c x := by ext k; fin_cases k <;> simp <;> ring

private lemma eC_A₀_0 (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    eC (A₀.baseChange ℂ u) 0 = 2 * eC u 2 - eC u 3 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [LinearMap.baseChange_tmul, eC_tmul, eC_tmul, eC_tmul]
    simp [A₀]
    ring
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    ring

private lemma eC_A₀_1 (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    eC (A₀.baseChange ℂ u) 1 = eC u 2 + 2 * eC u 3 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [LinearMap.baseChange_tmul, eC_tmul, eC_tmul, eC_tmul]
    simp [A₀]
    ring
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    ring

private lemma eC_A₀_2 (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    eC (A₀.baseChange ℂ u) 2 = eC u 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [LinearMap.baseChange_tmul, eC_tmul, eC_tmul]
    simp [A₀]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

private lemma eC_A₀_3 (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) :
    eC (A₀.baseChange ℂ u) 3 = eC u 1 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    rw [LinearMap.baseChange_tmul, eC_tmul, eC_tmul]
    simp [A₀]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]

private lemma A₀_mem_piece₀ (p q : ℤ) (u : ℂ ⊗[ℚ] (Fin 4 → ℚ)) (hu : u ∈ piece₀ p q) :
    A₀.baseChange ℂ u ∈ piece₀ p q := by
  by_cases h1 : p = 1 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h1
    rw [mem_piece₀_10] at hu ⊢
    rcases hu with ⟨ha, hb⟩
    refine ⟨?_, ?_⟩
    · rw [eC_A₀_1, eC_A₀_0, hb]
      ring_nf
      simp [Complex.I_sq]
      ring
    · rw [eC_A₀_3, eC_A₀_2, ha]
  · by_cases h2 : p = 0 ∧ q = 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [mem_piece₀_01] at hu ⊢
      rcases hu with ⟨ha, hb⟩
      refine ⟨?_, ?_⟩
      · rw [eC_A₀_1, eC_A₀_0, hb]
        ring_nf
        simp [Complex.I_sq]
        ring
      · rw [eC_A₀_3, eC_A₀_2, ha]
    · have hbot : piece₀ p q = ⊥ := by simp [piece₀, h1, h2]
      rw [hbot, Submodule.mem_bot] at hu
      rw [hu, map_zero]
      exact Submodule.zero_mem _

private noncomputable def A_HS : H₀.EndHS :=
  ⟨A₀, fun p q u hu => A₀_mem_piece₀ p q u hu⟩

private lemma aeval_A_HS : Polynomial.aeval A_HS polyP = 0 := by
  apply Subtype.ext
  ext v
  funext k
  rw [polyP]
  simp only [map_add, map_sub, map_pow, map_mul, map_ofNat, Polynomial.aeval_X]
  change (A₀ (A₀ (A₀ (A₀ v))) k - 4 * A₀ (A₀ v) k + 5 * v k) = 0
  fin_cases k <;> simp [A₀] <;> ring

private noncomputable def F₀_toEndHS : F₀ →+* H₀.EndHS :=
  Ideal.Quotient.lift (Ideal.span {polyP}) (Polynomial.aeval A_HS).toRingHom fun p hp => by
    rcases Ideal.mem_span_singleton.mp hp with ⟨q, hq⟩
    rw [hq]
    change (Polynomial.aeval A_HS) (polyP * q) = 0
    rw [map_mul, aeval_A_HS, zero_mul]

private lemma F₀_not_CM : ¬ NumberField.IsCMField F₀ := by
  intro hcm
  let K₀ := NumberField.maximalRealSubfield F₀
  have hquad : Module.finrank K₀ F₀ = 2 := NumberField.IsCMField.isQuadraticExtension (K := F₀)
    |>.finrank_eq_two
  have hK₀_fin : Module.finrank ℚ K₀ = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ K₀ F₀
    rw [hquad, F₀_finrank] at hmul
    omega
  have hx_exists : ∃ x : K₀, ∀ q : ℚ, algebraMap ℚ K₀ q ≠ x := by
    by_contra h
    push Not at h
    have hspan : Submodule.span ℚ ({(1 : K₀)} : Set K₀) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨q, hq⟩ := h x
      rw [← hq, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hle : Module.finrank ℚ K₀ ≤ 1 := by
      rw [← finrank_top, ← hspan]
      simpa using finrank_span_le_card ({(1 : K₀)} : Set K₀)
    omega
  obtain ⟨x, hx⟩ := hx_exists
  have hnot_ind : ¬ LinearIndependent ℚ ![1, x, x ^ 2] := by
    intro hind
    have hle := hind.fintype_card_le_finrank
    simp [hK₀_fin] at hle
  rw [Fintype.not_linearIndependent_iff] at hnot_ind
  obtain ⟨g, hsum, i₀, hi₀⟩ := hnot_ind
  rw [Fin.sum_univ_three] at hsum
  have hg2 : g 2 ≠ 0 := by
    intro hg2_0
    rw [hg2_0, zero_smul, add_zero] at hsum
    by_cases hg1 : g 1 = 0
    · rw [hg1, Matrix.cons_val_one, zero_smul, add_zero] at hsum
      have hg0 : g 0 = 0 := by
        by_contra h0
        have h10 : (1 : K₀) = 0 := (smul_eq_zero.mp hsum).resolve_left h0
        exact one_ne_zero h10
      fin_cases i₀
      · exact hi₀ hg0
      · exact hi₀ hg1
      · exact hi₀ hg2_0
    · refine hx (-g 0 / g 1) ?_
      have h1 : g 1 • x = -(g 0 • (1 : K₀)) := by
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using
          eq_neg_of_add_eq_zero_right hsum
      apply smul_right_injective K₀ hg1
      dsimp only
      rw [Algebra.algebraMap_eq_smul_one, smul_smul, h1]
      have hdiv : g 1 * (-g 0 / g 1) = -g 0 := mul_div_cancel₀ (-g 0) hg1
      rw [hdiv, neg_smul]
  let b : ℚ := g 1 / g 2
  let c : ℚ := g 0 / g 2
  have hquad_eq : x ^ 2 + b • x + c • (1 : K₀) = 0 := by
    have hs := congrArg ((g 2)⁻¹ • ·) hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_add, smul_smul,
      inv_mul_cancel₀ hg2, one_smul, smul_zero] at hs
    have hb : (g 2)⁻¹ * g 1 = b := by dsimp [b]; ring
    have hc : (g 2)⁻¹ * g 0 = c := by dsimp [c]; ring
    rw [hb, hc] at hs
    linear_combination hs
  let u' : K₀ := x + (b / 2) • (1 : K₀)
  let d : ℚ := b ^ 2 / 4 - c
  have hu'_sq : u' ^ 2 = algebraMap ℚ K₀ d := by
    have hu'_eq : u' = x + algebraMap ℚ K₀ (b / 2) := by
      dsimp [u']
      rw [Algebra.algebraMap_eq_smul_one]
    have hx2 : x ^ 2 = -(algebraMap ℚ K₀ b * x + algebraMap ℚ K₀ c) := by
      have hq := hquad_eq
      simp only [Algebra.smul_def, mul_one] at hq
      linear_combination hq
    have hb2 : algebraMap ℚ K₀ b = (2 : K₀) * algebraMap ℚ K₀ (b / 2) := by
      rw [show (2 : K₀) = algebraMap ℚ K₀ 2 by simp, ← map_mul]
      congr 1
      ring
    have hd_eq : algebraMap ℚ K₀ d = algebraMap ℚ K₀ (b / 2) ^ 2 - algebraMap ℚ K₀ c := by
      dsimp [d]
      rw [← map_pow, ← map_sub]
      congr 1
      ring
    rw [hu'_eq, add_sq, hx2, hb2, hd_eq]
    ring
  have hu'_ne : u' ≠ 0 := by
    intro hu0
    apply hx (-b / 2)
    rw [Algebra.algebraMap_eq_smul_one]
    have hxu : x = -((b / 2) • (1 : K₀)) := eq_neg_of_add_eq_zero_left hu0
    rw [hxu, neg_div, neg_smul]
  have hd_pos : 0 < d := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (K₀ →+* ℂ))
    have hreal : NumberField.ComplexEmbedding.IsReal φ :=
      NumberField.IsTotallyReal.complexEmbedding_isReal φ
    have him : (φ u').im = 0 := by
      have hconj := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp hreal) u'
      have him' : -(φ u').im = (φ u').im := by simpa [Complex.ext_iff] using hconj
      linarith
    have hre_ne : (φ u').re ≠ 0 := by
      intro hre0
      have h0 : φ u' = 0 := Complex.ext hre0 him
      exact hu'_ne ((RingHom.injective φ) (by simpa using h0))
    have hsqC : ((d : ℚ) : ℂ) = (φ u') ^ 2 := by
      rw [← map_ratCast φ d, ← map_pow]
      exact congrArg φ hu'_sq.symm
    have hre_eq : (d : ℝ) = (φ u').re ^ 2 := by
      have h := congrArg Complex.re hsqC
      simpa [pow_two, Complex.mul_re, him] using h
    have hposR : (0 : ℝ) < (d : ℝ) := by rw [hre_eq]; positivity
    exact Rat.cast_pos.mp hposR
  let u : F₀ := u'
  have hu_sq : u ^ 2 = algebraMap ℚ F₀ d := by
    have hcoe : ∀ z : K₀, (z : F₀) = algebraMap K₀ F₀ z := fun _ => rfl
    have h1 : algebraMap K₀ F₀ (u' ^ 2) = algebraMap ℚ F₀ d := by
      rw [hu'_sq, ← IsScalarTower.algebraMap_apply ℚ K₀ F₀]
    change (algebraMap K₀ F₀ u') ^ 2 = algebraMap ℚ F₀ d
    rw [← map_pow]
    exact h1
  have hu_not_rat : ∀ q : ℚ, algebraMap ℚ F₀ q ≠ u := by
    intro q hq
    apply hx (q - b / 2)
    have hux : (u' : F₀) = algebraMap K₀ F₀ x + algebraMap ℚ F₀ (b / 2) := by
      have h1 : u' = x + algebraMap ℚ K₀ (b / 2) := by
        dsimp [u']
        rw [Algebra.algebraMap_eq_smul_one]
      have h2 : algebraMap K₀ F₀ u' = algebraMap K₀ F₀ x + algebraMap ℚ F₀ (b / 2) := by
        rw [h1, map_add, ← IsScalarTower.algebraMap_apply ℚ K₀ F₀]
      exact h2
    have hsub_eq : algebraMap K₀ F₀ (algebraMap ℚ K₀ (q - b / 2)) = algebraMap K₀ F₀ x := by
      rw [← IsScalarTower.algebraMap_apply ℚ K₀ F₀, map_sub, hq]
      change (u' : F₀) - algebraMap ℚ F₀ (b / 2) = algebraMap K₀ F₀ x
      rw [hux, add_sub_cancel_right]
    exact RingHom.injective (algebraMap K₀ F₀) hsub_eq
  let α : F₀ := AdjoinRoot.root polyP
  have hα_gen : F₀_pb.gen = α := rfl
  have hα4 : α ^ 4 = 4 * α ^ 2 - 5 := by
    have hroot : polyP.eval₂ (algebraMap ℚ F₀) α = 0 := AdjoinRoot.eval₂_root polyP
    simp only [polyP, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_ofNat] at hroot
    linear_combination hroot
  let c0 := F₀_basis.repr u 0
  let c1 := F₀_basis.repr u 1
  let c2 := F₀_basis.repr u 2
  let c3 := F₀_basis.repr u 3
  have hu_exp : u = algebraMap ℚ F₀ c0 + algebraMap ℚ F₀ c1 * α +
      algebraMap ℚ F₀ c2 * α ^ 2 + algebraMap ℚ F₀ c3 * α ^ 3 := by
    have hsum := F₀_basis.sum_repr u
    rw [Fin.sum_univ_four, F₀_basis_0, F₀_basis_1, F₀_basis_2, F₀_basis_3] at hsum
    change _ = u at hsum
    simp only [Algebra.smul_def, mul_one] at hsum
    exact hsum.symm
  let p : ℚ := c0 + 2 * c2
  let q : ℚ := c2
  let r : ℚ := c1 + 2 * c3
  let s : ℚ := c3
  let k0 : ℚ := p ^ 2 - q ^ 2 + 2 * (r ^ 2 - s ^ 2) - 2 * r * s - d -
    2 * (2 * p * q + (r ^ 2 - s ^ 2) + 4 * r * s)
  let k1 : ℚ := 2 * (p * r - q * s) - 4 * (p * s + q * r)
  let k2 : ℚ := 2 * p * q + (r ^ 2 - s ^ 2) + 4 * r * s
  let k3 : ℚ := 2 * (p * s + q * r)
  have hlin_eq : k0 • F₀_basis 0 + k1 • F₀_basis 1 +
      k2 • F₀_basis 2 + k3 • F₀_basis 3 = 0 := by
    rw [F₀_basis_0, F₀_basis_1, F₀_basis_2, F₀_basis_3]
    change k0 • (1 : F₀) + k1 • α + k2 • α ^ 2 + k3 • α ^ 3 = 0
    simp only [Algebra.smul_def, mul_one]
    have hα5 : α ^ 5 = 4 * α ^ 3 - 5 * α := by linear_combination α * hα4
    have hα6 : α ^ 6 = 11 * α ^ 2 - 20 := by linear_combination α * hα5 + 4 * hα4
    have hsq_zero : u ^ 2 - algebraMap ℚ F₀ d = 0 := by rw [hu_sq, sub_self]
    have hpow : u ^ 2 = (algebraMap ℚ F₀ c0) ^ 2 +
        2 * (algebraMap ℚ F₀ c0) * (algebraMap ℚ F₀ c1) * α +
        ((algebraMap ℚ F₀ c1) ^ 2 + 2 * (algebraMap ℚ F₀ c0) * (algebraMap ℚ F₀ c2)) * α ^ 2 +
        (2 * (algebraMap ℚ F₀ c0) * (algebraMap ℚ F₀ c3) +
          2 * (algebraMap ℚ F₀ c1) * (algebraMap ℚ F₀ c2)) * α ^ 3 +
        ((algebraMap ℚ F₀ c2) ^ 2 + 2 * (algebraMap ℚ F₀ c1) * (algebraMap ℚ F₀ c3)) * α ^ 4 +
        (2 * (algebraMap ℚ F₀ c2) * (algebraMap ℚ F₀ c3)) * α ^ 5 +
        (algebraMap ℚ F₀ c3) ^ 2 * α ^ 6 := by
      rw [hu_exp]; ring
    rw [hα6, hα5, hα4] at hpow
    have hgoal : algebraMap ℚ F₀ k0 + algebraMap ℚ F₀ k1 * α +
        algebraMap ℚ F₀ k2 * α ^ 2 + algebraMap ℚ F₀ k3 * α ^ 3 =
        u ^ 2 - algebraMap ℚ F₀ d := by
      rw [hpow]
      dsimp [k0, k1, k2, k3, p, q, r, s]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
      ring
    exact hgoal.trans hsq_zero
  have hcoeff : ![k0, k1, k2, k3] = 0 := by
    funext i
    apply Fintype.linearIndependent_iff.mp F₀_basis.linearIndependent ![k0, k1, k2, k3]
    simpa [Fin.sum_univ_four] using hlin_eq
  have hk0 : k0 = 0 := congrFun hcoeff 0
  have hk1 : k1 = 0 := congrFun hcoeff 1
  have hk2 : k2 = 0 := congrFun hcoeff 2
  have hk3 : k3 = 0 := congrFun hcoeff 3
  have hpsqr : p * s + q * r = 0 := by
    have h2 : 2 * (p * s + q * r) = 0 := hk3
    have h := congrArg (· / 2) h2
    simpa using h
  have hprqs : p * r - q * s = 0 := by
    have h1 : 2 * (p * r - q * s) - 4 * (p * s + q * r) = 0 := hk1
    rw [hpsqr, mul_zero, sub_zero] at h1
    have h := congrArg (· / 2) h1
    simpa using h
  have hprod0 : (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2) = 0 := by
    calc (p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2)
        = (p * r - q * s) ^ 2 + (p * s + q * r) ^ 2 := by ring
      _ = 0 ^ 2 + 0 ^ 2 := by rw [hprqs, hpsqr]
      _ = 0 := by norm_num
  rcases mul_eq_zero.mp hprod0 with hpq0 | hrs0
  · have hp0 : p = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg p) (sq_nonneg q)).mp hpq0).1
    have hq0 : q = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg p) (sq_nonneg q)).mp hpq0).2
    let A : ℚ := r ^ 2 - s ^ 2
    let B : ℚ := 2 * r * s
    have hk2' : A + 2 * B = 0 := by
      calc A + 2 * B = k2 := by dsimp [A, B, k2]; rw [hp0, hq0]; ring
      _ = 0 := hk2
    have hk0' : 2 * A - B - d = 0 := by
      calc 2 * A - B - d = k0 + 2 * k2 := by dsimp [A, B, k0, k2]; rw [hp0, hq0]; ring
      _ = 0 := by rw [hk0, hk2]; ring
    have hB_eq : -5 * B = d := by
      calc -5 * B = (2 * A - B - d) - 2 * (A + 2 * B) + d := by ring
      _ = d := by rw [hk0', hk2']; ring
    have hB_ne : B ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hB_eq
      exact hd_pos.ne hB_eq
    have hsq5 : ((r ^ 2 + s ^ 2) / B) ^ 2 = 5 := by
      have hAB : A ^ 2 + B ^ 2 = (r ^ 2 + s ^ 2) ^ 2 := by dsimp [A, B]; ring
      have hA_eq : A = -2 * B := by linear_combination hk2'
      have h5 : 5 * B ^ 2 = (r ^ 2 + s ^ 2) ^ 2 := by
        calc 5 * B ^ 2 = (-2 * B) ^ 2 + B ^ 2 := by ring
        _ = A ^ 2 + B ^ 2 := by rw [← hA_eq]
        _ = (r ^ 2 + s ^ 2) ^ 2 := hAB
      rw [div_pow, ← h5, mul_div_cancel_right₀ _ (pow_ne_zero 2 hB_ne)]
    have h5sq : IsSquare (5 : ℚ) := ⟨(r ^ 2 + s ^ 2) / B, by rw [← pow_two]; exact hsq5.symm⟩
    rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, Rat.isSquare_natCast_iff] at h5sq
    exact (show Nat.Prime 5 by norm_num).not_isSquare h5sq
  · have hr0 : r = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg r) (sq_nonneg s)).mp hrs0).1
    have hs0 : s = 0 :=
      sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg (sq_nonneg r) (sq_nonneg s)).mp hrs0).2
    have hpq_mul : p * q = 0 := by
      have hk2' : 2 * p * q = 0 := by
        calc 2 * p * q = k2 := by dsimp [k2]; rw [hr0, hs0]; ring
        _ = 0 := hk2
      have h := congrArg (· / 2) hk2'
      simpa using h
    rcases mul_eq_zero.mp hpq_mul with hp0 | hq0
    · have hqd : q ^ 2 + d = 0 := by
        calc q ^ 2 + d = -k0 := by dsimp [k0]; rw [hr0, hs0, hp0]; ring
        _ = 0 := by rw [hk0, neg_zero]
      exact (add_pos_of_nonneg_of_pos (sq_nonneg q) hd_pos).ne' hqd
    · have hc1 : c1 = 0 := by
        have hr_eq : c1 + 2 * c3 = 0 := hr0
        have hs_eq : c3 = 0 := hs0
        rw [hs_eq, mul_zero, add_zero] at hr_eq
        exact hr_eq
      have hc2 : c2 = 0 := hq0
      have hc3 : c3 = 0 := hs0
      apply hu_not_rat c0
      rw [hu_exp, hc1, hc2, hc3]
      simp

end QuarticField

end OMA.P_mo_148960

open OMA.S_mo_148960 OMA.P_mo_148960

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148960.main) := by
  intro hmain
  have hcm : NumberField.IsCMField F₀ :=
    hmain H₀ F₀ H₀_effective H₀_polarizable H₀_nontate ⟨F₀_toEndHS⟩ (by rw [F₀_finrank, H₀_dim])
  exact F₀_not_CM hcm
