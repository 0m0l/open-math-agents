import OMAStatements.S_arxiv_2210_17001
import Mathlib

open scoped RealInnerProductSpace
open OMA.S_arxiv_2210_17001

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_17001.main := by
  intro V _ _ I J K h
  obtain ⟨hI, hJ, hK, hIJK, iI, iJ, iK⟩ := h
  have I2 : ∀ u, I (I u) = -u := fun u => by simpa using LinearMap.congr_fun hI u
  have J2 : ∀ u, J (J u) = -u := fun u => by simpa using LinearMap.congr_fun hJ u
  have K2 : ∀ u, K (K u) = -u := fun u => by simpa using LinearMap.congr_fun hK u
  have T : ∀ u, I (J (K u)) = -u := fun u => by simpa using LinearMap.congr_fun hIJK u
  have JK : ∀ u, J (K u) = I u := fun u => by
    have := congrArg I (T u)
    rw [I2, map_neg] at this
    exact neg_injective this
  have IJ : ∀ u, I (J u) = K u := fun u => by
    have := T (K u)
    rw [K2, map_neg, map_neg] at this
    exact neg_injective this
  have sk : ∀ (A : V →ₗ[ℝ] V), (∀ u, A (A u) = -u) → (∀ u v : V, ⟪A u, A v⟫ = ⟪u, v⟫) →
      ∀ u v : V, ⟪A u, v⟫ = -⟪u, A v⟫ := by
    intro A a2 ai u v
    have := ai u (A v)
    rw [a2, inner_neg_right] at this
    linarith
  have sI := sk I I2 iI
  have sJ := sk J J2 iJ
  have sK := sk K K2 iK
  have JI : ∀ u, J (I u) = -K u := fun u => by
    rw [← JK u, J2]
  have KJ : ∀ u, K (J u) = -I u := fun u => by
    apply ext_inner_right ℝ
    intro v
    rw [sK, sJ, JK, neg_neg, inner_neg_left, sI, neg_neg]
  have IK : ∀ u, I (K u) = -J u := fun u => by
    rw [← IJ u, I2]
  have KI : ∀ u, K (I u) = J u := fun u => by
    rw [← JK u, KJ, IK, neg_neg]
  have tw : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 1 →
      let T := a • I + b • J + c • K
      T.comp T = -LinearMap.id ∧
      (∀ u v : V, ⟪T u, T v⟫ = ⟪u, v⟫) ∧
      (∀ u v : V, ⟪T u, v⟫ = -⟪u, T v⟫) := by
    intro a b c habc S
    have S2 : ∀ u, S (S u) = -u := by
      intro u
      have : S (S u) = -((a ^ 2 + b ^ 2 + c ^ 2) • u) := by
        simp only [S, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, I2, J2, K2, IJ, JI, JK, KJ, IK, KI]
        module
      rw [this, habc, one_smul]
    have Ss : ∀ u v : V, ⟪S u, v⟫ = -⟪u, S v⟫ := by
      intro u v
      simp only [S, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sI u v, sJ u v, sK u v]
      ring
    refine ⟨LinearMap.ext fun u => by simpa using S2 u, fun u v => ?_, Ss⟩
    rw [Ss, S2, inner_neg_right, neg_neg]
  have un : ∀ ζ : ℂ, ‖ζ‖ = 1 → ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    intro ζ hz
    have := Complex.sq_norm ζ
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have A3 : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      (∀ u, twistorEq J K ζ (twistorEq J K ζ u) = -u) ∧
      (∀ u v : V, ⟪twistorEq J K ζ u, twistorEq J K ζ v⟫ = ⟪u, v⟫) ∧
      (∀ u v : V, ⟪twistorEq J K ζ u, v⟫ = -⟪u, twistorEq J K ζ v⟫) := by
    intro ζ hz
    have := tw 0 ζ.re ζ.im (by have := un ζ hz; linarith)
    simp only [zero_smul, zero_add] at this
    obtain ⟨h1, h2, h3⟩ := this
    exact ⟨fun u => by simpa [twistorEq] using LinearMap.congr_fun h1 u, h2, h3⟩
  have ap : ∀ (ζ : ℂ) u, twistorEq J K ζ u = ζ.re • J u + ζ.im • K u := fun ζ u => rfl
  refine ⟨tw, ?_, ?_, ?_, ?_, ?_⟩
  · intro ζ hz
    refine ⟨fun u v => ?_, fun u v => ?_, fun L hL u hu v hv => ?_⟩
    · have : ζ⁻¹ = (starRingEnd ℂ) ζ := by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
      rw [this]
      simp [kahlerForm, holSymp, ap, inner_add_left, real_inner_smul_left]
    · exact (A3 ζ hz).2.2 u v
    · have := hL u hu v hv
      have h1 := congrArg Complex.re this
      have h2 := congrArg Complex.im this
      simp [holSymp] at h1 h2
      simp only [kahlerForm] at h1 h2 ⊢
      rw [ap, inner_add_left, real_inner_smul_left, real_inner_smul_left, h1, h2]
      ring
  · intro u v
    refine ⟨?_, ?_, ?_⟩
    · have a : ⟪J v, u⟫ = -⟪J u, v⟫ := by rw [sJ, real_inner_comm]
      have b : ⟪K v, u⟫ = -⟪K u, v⟫ := by rw [sK, real_inner_comm]
      simp only [holSymp, kahlerForm, a, b]
      push_cast; ring
    · simp only [holSymp, kahlerForm, JI, KI, inner_neg_left]
      push_cast
      linear_combination (-(⟪K u, v⟫ : ℂ)) * Complex.I_sq
    · have a : ⟪J u, I v⟫ = -⟪K u, v⟫ := by
        have := sI (J u) v
        rw [IJ] at this; linarith
      have b : ⟪K u, I v⟫ = ⟪J u, v⟫ := by
        have := sI (K u) v
        rw [IK, inner_neg_left] at this; linarith
      simp only [holSymp, kahlerForm, a, b]
      push_cast
      linear_combination (-(⟪K u, v⟫ : ℂ)) * Complex.I_sq
  · intro ζ hz ux uy cx cy
    obtain ⟨_, _, As⟩ := A3 ζ hz
    have cont : ∀ (A : V →ₗ[ℝ] V), (∀ u v : V, ⟪A u, A v⟫ = ⟪u, v⟫) → Continuous A :=
      fun A hA => (A.isometryOfInner hA).continuous
    have cA : Continuous fun y => twistorEq J K ζ (uy y) := by
      simp only [ap]
      exact (((cont J iJ).comp cy).const_smul _).add (((cont K iK).comp cy).const_smul _)
    have e : ∀ ξ : ℝ → V, -(∫ y in (0 : ℝ)..1, kahlerForm (twistorEq J K ζ) (ξ y) (uy y)) =
        ∫ y in (0 : ℝ)..1, ⟪ξ y, twistorEq J K ζ (uy y)⟫ := by
      intro ξ
      rw [← intervalIntegral.integral_neg]
      congr 1; funext y
      simp only [kahlerForm, As (ξ y), neg_neg]
    refine ⟨fun ξ _ => e ξ, ?_⟩
    have s : ∀ ξ : ℝ → V, Continuous ξ →
        (∫ y in (0 : ℝ)..1, ⟪ξ y, ux y⟫) - (∫ y in (0 : ℝ)..1, kahlerForm (twistorEq J K ζ) (ξ y) (uy y))
        = ∫ y in (0 : ℝ)..1, ⟪ξ y, ux y + twistorEq J K ζ (uy y)⟫ := by
      intro ξ hξ
      rw [sub_eq_add_neg, e ξ, ← intervalIntegral.integral_add]
      · simp only [inner_add_right]
      · exact (hξ.inner cx).intervalIntegrable _ _
      · exact (hξ.inner cA).intervalIntegrable _ _
    constructor
    · intro H y hy
      have cw : Continuous fun y => ux y + twistorEq J K ζ (uy y) := cx.add cA
      have H0 := H _ cw
      rw [s _ cw] at H0
      by_contra hne
      have : 0 < ∫ y in (0 : ℝ)..1, ⟪ux y + twistorEq J K ζ (uy y), ux y + twistorEq J K ζ (uy y)⟫ :=
        intervalIntegral.integral_pos zero_lt_one (cw.inner cw).continuousOn
          (fun _ _ => real_inner_self_nonneg) ⟨y, hy, real_inner_self_pos.2 hne⟩
      linarith
    · intro H ξ hξ
      rw [s ξ hξ]
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun y hy => ?_
      rw [Set.uIoc_of_le zero_le_one] at hy
      rw [H y ⟨hy.1.le, hy.2⟩, inner_zero_right]
  · intro ζ hz
    have C : I.comp (twistorEq J K ζ) = twistorEq J K (Complex.I * ζ) := by
      apply LinearMap.ext
      intro u
      simp only [LinearMap.comp_apply, ap, map_add, map_smul, IJ, IK, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      module
    refine ⟨C, fun ut ux uy => ?_⟩
    have C' : I (twistorEq J K ζ uy) = twistorEq J K (Complex.I * ζ) uy := LinearMap.congr_fun C uy
    have e : ut + I (ux + twistorEq J K ζ uy) = ut + I ux + twistorEq J K (Complex.I * ζ) uy := by
      rw [map_add, C', add_assoc]
    refine ⟨e, ?_⟩
    have hz' : ‖Complex.I * ζ‖ = 1 := by simp [hz]
    have n1 : ∀ (A : V →ₗ[ℝ] V), (∀ u v : V, ⟪A u, A v⟫ = ⟪u, v⟫) → ∀ u, ‖A u‖ ^ 2 = ‖u‖ ^ 2 :=
      fun A hA u => by rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hA]
    have x : ⟪I ux, twistorEq J K (Complex.I * ζ) uy⟫ = ⟪twistorEq J K ζ uy, ux⟫ := by
      rw [← C', iI, real_inner_comm]
    rw [e, norm_add_sq_real, norm_add_sq_real, n1 I iI, n1 _ (A3 _ hz').2.1, inner_add_left, x]
    simp only [kahlerForm]
    rw [real_inner_comm ut (I ux), real_inner_comm ut (twistorEq J K (Complex.I * ζ) uy)]
    ring
  · intro ζ hz
    obtain ⟨A2, Ai, As⟩ := A3 ζ hz
    have P : ∀ ux uy : V, ux + twistorEq J K ζ uy = 0 →
          ‖ux‖ = ‖uy‖ ∧
          ⟪ux, uy⟫ = 0 ∧
          holSymp J K ux uy = ζ * ((‖uy‖ ^ 2 : ℝ) : ℂ) ∧
          kahlerForm (twistorEq J K ζ) ux uy =
            Real.sqrt (‖ux‖ ^ 2 * ‖uy‖ ^ 2 - ⟪ux, uy⟫ ^ 2) := by
      intro ux uy H
      have hx : ux = -twistorEq J K ζ uy := eq_neg_of_add_eq_zero_left H
      have n : ‖ux‖ = ‖uy‖ := by
        rw [hx, norm_neg, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner uy, Ai]
      have o : ⟪ux, uy⟫ = 0 := by
        rw [hx, inner_neg_left]
        have := As uy uy
        rw [real_inner_comm (twistorEq J K ζ uy) uy] at this
        linarith
      have z : ∀ (B : V →ₗ[ℝ] V), (∀ u v : V, ⟪B u, v⟫ = -⟪u, B v⟫) → ∀ u, ⟪B u, u⟫ = 0 := by
        intro B hB u
        have := hB u u
        rw [real_inner_comm (B u) u] at this
        linarith
      have KJ0 : ⟪K uy, J uy⟫ = 0 := by
        have := sJ (K uy) uy
        rw [JK, z I sI] at this; linarith
      have a : ⟪J ux, uy⟫ = ζ.re * ‖uy‖ ^ 2 := by
        rw [sJ, hx, inner_neg_left, neg_neg, ap, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          iJ, KJ0, real_inner_self_eq_norm_sq]
        ring
      have b : ⟪K ux, uy⟫ = ζ.im * ‖uy‖ ^ 2 := by
        rw [sK, hx, inner_neg_left, neg_neg, ap, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          iK, real_inner_comm (K uy) (J uy), KJ0, real_inner_self_eq_norm_sq]
        ring
      refine ⟨n, o, ?_, ?_⟩
      · simp only [holSymp, kahlerForm, a, b]
        conv_rhs => rw [← Complex.re_add_im ζ]
        push_cast; ring
      · have : twistorEq J K ζ ux = uy := by rw [hx, map_neg, A2, neg_neg]
        rw [o, n, kahlerForm, this, real_inner_self_eq_norm_sq]
        rw [show ‖uy‖ ^ 2 * ‖uy‖ ^ 2 - (0:ℝ) ^ 2 = (‖uy‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    refine ⟨fun ux uy => ?_, P, ?_⟩
    · have key : ‖ux + twistorEq J K ζ uy‖ ^ 2 = ‖ux‖ ^ 2 + ‖uy‖ ^ 2 - 2 * kahlerForm (twistorEq J K ζ) ux uy := by
        have : ‖twistorEq J K ζ uy‖ ^ 2 = ‖uy‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Ai]
        have h2 : ⟪ux, twistorEq J K ζ uy⟫ = -kahlerForm (twistorEq J K ζ) ux uy := by
          rw [kahlerForm, As, neg_neg]
        rw [norm_add_sq_real, this, h2]; ring
      refine ⟨by nlinarith [sq_nonneg ‖ux + twistorEq J K ζ uy‖], fun H => ?_, fun H => ?_⟩
      · have : ‖ux + twistorEq J K ζ uy‖ ^ 2 = 0 := by rw [key, H]; ring
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      · rw [H, norm_zero] at key
        linarith
    · intro a b ux uy hab _ _ H Z area
      have hZ : Z = ζ * (area : ℂ) := by
        simp only [Z, area]
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hab] at hx
        simp only
        rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le zero_le_one] at hy
        obtain ⟨n, o, hs, hk⟩ := P _ _ (H x hx y hy)
        simp only
        rw [hs, ← hk, kahlerForm]
        have : twistorEq J K ζ (ux x y) = uy x y := by
          rw [eq_neg_of_add_eq_zero_left (H x hx y hy), map_neg, A2, neg_neg]
        rw [this, real_inner_self_eq_norm_sq]
      have h0 : 0 ≤ area :=
        intervalIntegral.integral_nonneg hab fun x _ =>
          intervalIntegral.integral_nonneg zero_le_one fun y _ => Real.sqrt_nonneg _
      have hn : ‖Z‖ = area := by
        rw [hZ, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg h0]
      refine ⟨hZ, hn, fun hne => ?_⟩
      have : (area : ℂ) ≠ 0 := fun c => hne (by rw [hZ, c, mul_zero])
      rw [hn, hZ, mul_div_cancel_right₀ _ this]
