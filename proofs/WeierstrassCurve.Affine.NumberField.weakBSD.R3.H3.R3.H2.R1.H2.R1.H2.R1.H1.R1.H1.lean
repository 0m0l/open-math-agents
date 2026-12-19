import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1`

Division by three on an elliptic curve `E` over the algebraic closure `L = AlgebraicClosure K`
of a number field `K`:
1. Since `CharZero L`, an explicit unit-scale change of variables `C = ⟨1, r, s, t⟩` puts
   `W = (E.baseChange L).toAffine` into short Weierstrass form `W' : y^2 = x^3 + A x + B`
   with `4 A^3 + 27 B^2 ≠ 0`, and induces a surjective group homomorphism `W'.Point → W.Point`.
2. For any affine target `Q = (x₀, y₀) ∈ W'(L)`, the 3-multiplication `x`-coordinate equation
   `φ₃(x) - x₀ ψ₃(x)^2 = 0` is a monic degree-9 polynomial over the algebraically closed field `L`,
   hence has a root `x ∈ L`.
3. An explicit integer Bezout identity `U(x) φ₃(x) + V(x) ψ₃(x) = 64 (4 A^3 + 27 B^2)^2 ≠ 0`
   rules out `ψ₃(x) = 0`. Choosing `y ∈ L` with `y^2 = x^3 + A x + B` yields `P = (x, y) ∈ W'(L)`
   with `x(3 • P) = x₀`, whence `3 • P = Q` or `3 • (-P) = Q`.
-/

namespace WeakBSD_DivByThree

open WeierstrassCurve Polynomial

section ShortForm

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] [DecidableEq F]

private def psi3 (A B x : F) : F :=
  3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2

private def phi3 (A B x : F) : F :=
  x ^ 9 - 12 * A * x ^ 7 - 96 * B * x ^ 6 + 30 * A ^ 2 * x ^ 5 - 24 * A * B * x ^ 4 +
    (36 * A ^ 3 + 48 * B ^ 2) * x ^ 3 + 48 * A ^ 2 * B * x ^ 2 +
    (9 * A ^ 4 + 96 * A * B ^ 2) * x + (8 * A ^ 3 * B + 64 * B ^ 3)

private lemma bezout_phi3_psi3 (A B x : F) :
    (189 * x ^ 3 + 405 * A * x + 729 * B) * phi3 A B x +
      (-63 * x ^ 8 + 747 * A * x ^ 6 + 6057 * B * x ^ 5 - 1785 * A ^ 2 * x ^ 4 +
        2286 * A * B * x ^ 3 + (-2499 * A ^ 3 - 3924 * B ^ 2) * x ^ 2 -
        2487 * A ^ 2 * B * x - 1024 * A ^ 4 - 7992 * A * B ^ 2) * psi3 A B x =
    64 * (4 * A ^ 3 + 27 * B ^ 2) ^ 2 := by
  unfold phi3 psi3
  ring

private lemma phi3_sub_x_psi3_sq (A B x : F) :
    phi3 A B x - x * (psi3 A B x) ^ 2 =
      (x ^ 3 + A * x + B) *
        (-8 * x ^ 6 - 40 * A * x ^ 4 - 160 * B * x ^ 3 + 40 * A ^ 2 * x ^ 2 +
          32 * A * B * x + 8 * A ^ 3 + 64 * B ^ 2) := by
  unfold phi3 psi3
  ring

private lemma exists_root_phi3_sub (A B x₀ : F) :
    ∃ x : F, phi3 A B x = x₀ * (psi3 A B x) ^ 2 := by
  let pPsi : F[X] :=
    C 3 * X ^ 4 + C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2)
  let pPhi : F[X] :=
    X ^ 9 - C (12 * A) * X ^ 7 - C (96 * B) * X ^ 6 + C (30 * A ^ 2) * X ^ 5 -
      C (24 * A * B) * X ^ 4 + C (36 * A ^ 3 + 48 * B ^ 2) * X ^ 3 +
      C (48 * A ^ 2 * B) * X ^ 2 + C (9 * A ^ 4 + 96 * A * B ^ 2) * X +
      C (8 * A ^ 3 * B + 64 * B ^ 3)
  let pF : F[X] := pPhi - C x₀ * pPsi ^ 2
  have hpPsi_deg : pPsi.natDegree ≤ 4 := by
    dsimp only [pPsi]
    compute_degree!
  have hpPsi2_deg : (C x₀ * pPsi ^ 2).natDegree ≤ 8 := by
    calc (C x₀ * pPsi ^ 2).natDegree
        ≤ (C x₀).natDegree + (pPsi ^ 2).natDegree := natDegree_mul_le
      _ ≤ 0 + 2 * pPsi.natDegree := by
          rw [natDegree_C]
          exact Nat.add_le_add_left (natDegree_pow_le) 0
      _ ≤ 8 := by omega
  have hpPhi_coeff9 : pPhi.coeff 9 = 1 := by
    simp only [pPhi, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have hpPsi2_coeff9 : (C x₀ * pPsi ^ 2).coeff 9 = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hpF_coeff9 : pF.coeff 9 = 1 := by
    simp [pF, hpPhi_coeff9, hpPsi2_coeff9]
  have hpF_deg : pF.degree ≠ 0 := by
    have hge : 9 ≤ pF.natDegree := le_natDegree_of_ne_zero (by rw [hpF_coeff9]; exact one_ne_zero)
    intro h0
    have : pF.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root pF hpF_deg
  refine ⟨x, ?_⟩
  have heval : pF.eval x = 0 := hx
  have hpPsi_eval : pPsi.eval x = psi3 A B x := by
    simp [pPsi, psi3]
  have hpPhi_eval : pPhi.eval x = phi3 A B x := by
    simp [pPhi, phi3]
  simp only [pF, eval_sub, eval_mul, eval_C, eval_pow, hpPhi_eval, hpPsi_eval] at heval
  exact sub_eq_zero.mp heval

private lemma exists_sqrt_field (c : F) : ∃ y : F, y ^ 2 = c := by
  let q : F[X] := X ^ 2 - C c
  have hcoeff2 : q.coeff 2 = 1 := by simp [q, coeff_X_pow]
  have hdeg : q.degree ≠ 0 := by
    have hge : 2 ≤ q.natDegree := le_natDegree_of_ne_zero (by rw [hcoeff2]; exact one_ne_zero)
    intro h0
    have : q.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hdeg
  refine ⟨y, ?_⟩
  have : y ^ 2 - c = 0 := by simpa [q] using hy
  exact sub_eq_zero.mp this

private lemma short_surj_three (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) :
    Function.Surjective (fun P : W.Point => (3 : ℕ) • P) := by
  intro Q
  cases Q with
  | zero => exact ⟨0, smul_zero 3⟩
  | some x₀ y₀ hQ =>
    set A : F := W.a₄
    set B : F := W.a₆
    have hΔ_ne : W.Δ ≠ 0 := W.coe_Δ' ▸ W.Δ'.ne_zero
    have hΔ_eq : W.Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha₁, ha₂, ha₃, A, B]
      ring
    have hD_ne : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
      intro h0
      apply hΔ_ne
      rw [hΔ_eq, h0, mul_zero]
    obtain ⟨x, hx⟩ := exists_root_phi3_sub A B x₀
    have hpsi_ne : psi3 A B x ≠ 0 := by
      intro h0
      have hphi0 : phi3 A B x = 0 := by rw [hx, h0]; ring
      have hbez := bezout_phi3_psi3 A B x
      rw [hphi0, h0, mul_zero, mul_zero, add_zero] at hbez
      have h64 : (64 : F) ≠ 0 := by norm_num
      exact mul_ne_zero h64 (pow_ne_zero 2 hD_ne) hbez.symm
    obtain ⟨y, hy_sq⟩ := exists_sqrt_field (x ^ 3 + A * x + B)
    have hEqP : W.Equation x y := by
      rw [WeierstrassCurve.Affine.equation_iff, ha₁, ha₂, ha₃]
      simp only [zero_mul, add_zero]
      exact hy_sq
    have hP : W.Nonsingular x y := W.equation_iff_nonsingular.mp hEqP
    let P : W.Point := .some x y hP
    have h3P_eq : ∀ R : W.Point, (3 : ℕ) • R = (R + R) + R := fun R => by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
    by_cases hy0 : y = 0
    · have hf0 : x ^ 3 + A * x + B = 0 := by rw [← hy_sq, hy0]; ring
      have hphi_eq : phi3 A B x = x * (psi3 A B x) ^ 2 := by
        have h := phi3_sub_x_psi3_sq A B x
        rw [hf0, zero_mul] at h
        exact sub_eq_zero.mp h
      have hxx₀ : x = x₀ := by
        have h1 : x * (psi3 A B x) ^ 2 = x₀ * (psi3 A B x) ^ 2 := hphi_eq.symm.trans hx
        exact mul_right_cancel₀ (pow_ne_zero 2 hpsi_ne) h1
      have hnegY : y = W.negY x y := by
        simp [WeierstrassCurve.Affine.negY, ha₁, ha₃, hy0]
      have h2P : P + P = 0 := WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hnegY
      have h3P : (3 : ℕ) • P = P := by rw [h3P_eq, h2P, zero_add]
      have hXor := WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hP) (h₂ := hQ) |>.mp hxx₀
      rcases hXor with hPQ | hPnegQ
      · exact ⟨P, by dsimp only; rw [h3P]; exact hPQ⟩
      · exact ⟨-P, by dsimp only; rw [smul_neg, h3P]; exact neg_eq_iff_eq_neg.mpr hPnegQ⟩
    · have h2_ne : (2 : F) ≠ 0 := by norm_num
      have hnegY_ne : y ≠ W.negY x y := by
        intro h
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₃, zero_mul, sub_zero] at h
        have h2y : 2 * y = 0 := by linear_combination h
        exact hy0 ((mul_eq_zero.mp h2y).resolve_left h2_ne)
      have h2y_ne : 2 * y ≠ 0 := mul_ne_zero h2_ne hy0
      have h2P_eq : P + P = .some (W.addX x x (W.slope x x y y))
          (W.addY x x y (W.slope x x y y))
          (WeierstrassCurve.Affine.nonsingular_add hP hP (fun hxy => hnegY_ne hxy.2)) :=
        WeierstrassCurve.Affine.Point.add_self_of_Y_ne hnegY_ne
      set ℓ₁ : F := W.slope x x y y
      set x₂ : F := W.addX x x ℓ₁
      set y₂ : F := W.addY x x y ℓ₁
      have hℓ₁ : ℓ₁ = (3 * x ^ 2 + A) / (2 * y) := by
        dsimp only [ℓ₁]
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hnegY_ne]
        simp only [WeierstrassCurve.Affine.negY, ha₁, ha₂, ha₃, zero_mul, sub_zero, add_zero, A]
        congr 1 <;> ring
      have hx₂ : x₂ = ℓ₁ ^ 2 - 2 * x := by
        dsimp only [x₂]
        simp only [WeierstrassCurve.Affine.addX, ha₁, ha₂, zero_mul, add_zero, sub_zero]
        ring
      have hy₂ : y₂ = -(ℓ₁ * (x₂ - x) + y) := by
        dsimp only [y₂]
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, ha₁, ha₃, zero_mul, sub_zero]
        rfl
      have hx₂_sub_x : x₂ - x = -(psi3 A B x) / (4 * y ^ 2) := by
        rw [hx₂, hℓ₁]
        have h4y2 : (4 * y ^ 2 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
        have hsq : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
        rw [div_pow, hsq]
        field_simp [h4y2]
        unfold psi3
        linear_combination -12 * x * hy_sq
      have hx₂_ne : x₂ ≠ x := by
        intro h
        have hsub : x₂ - x = 0 := sub_eq_zero.mpr h
        rw [hx₂_sub_x, div_eq_zero_iff] at hsub
        rcases hsub with hneg | hden
        · exact hpsi_ne (neg_eq_zero.mp hneg)
        · exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0) hden
      have h2P_ns : W.Nonsingular x₂ y₂ :=
        WeierstrassCurve.Affine.nonsingular_add hP hP (fun hxy => hnegY_ne hxy.2)
      have h3P_some : (3 : ℕ) • P =
          .some (W.addX x₂ x (W.slope x₂ x y₂ y))
            (W.addY x₂ x y₂ (W.slope x₂ x y₂ y))
            (WeierstrassCurve.Affine.nonsingular_add h2P_ns hP (fun hxy => hx₂_ne hxy.1)) := by
        rw [h3P_eq, h2P_eq]
        exact WeierstrassCurve.Affine.Point.add_of_X_ne hx₂_ne
      set ℓ₂ : F := W.slope x₂ x y₂ y
      set x₃ : F := W.addX x₂ x ℓ₂
      have hℓ₂ : ℓ₂ = (y₂ - y) / (x₂ - x) := WeierstrassCurve.Affine.slope_of_X_ne hx₂_ne
      have hx₃ : x₃ = ℓ₂ ^ 2 - x₂ - x := by
        dsimp only [x₃]
        simp only [WeierstrassCurve.Affine.addX, ha₁, ha₂, zero_mul, add_zero, sub_zero]
      have h4y2_ne : (4 * y ^ 2 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)
      have h8y3_ne : (8 * y ^ 3 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy0)
      have h2y_psi_ne : (2 * y * psi3 A B x : F) ≠ 0 := mul_ne_zero h2y_ne hpsi_ne
      have hy₂_sub_y : y₂ - y = ((3 * x ^ 2 + A) * psi3 A B x - 16 * y ^ 4) / (8 * y ^ 3) := by
        rw [hy₂, hx₂_sub_x, hℓ₁]
        field_simp [h2y_ne, h4y2_ne, h8y3_ne]
        ring
      have hℓ₂_eq : ℓ₂ = (16 * y ^ 4 - (3 * x ^ 2 + A) * psi3 A B x) / (2 * y * psi3 A B x) := by
        rw [hℓ₂, hy₂_sub_y, hx₂_sub_x]
        field_simp [h8y3_ne, h4y2_ne, hpsi_ne, h2y_psi_ne]
        ring
      have hx₃_eq : x₃ = phi3 A B x / (psi3 A B x) ^ 2 := by
        rw [hx₃, hℓ₂_eq, hx₂, hℓ₁]
        field_simp [h2y_psi_ne, h2y_ne, hpsi_ne]
        have hf := hy_sq
        unfold phi3 psi3
        have hpoly :
            (16 * (x ^ 3 + A * x + B) ^ 2 -
              (3 * x ^ 2 + A) * (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2)) ^ 2 -
            (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) ^ 2 *
              ((3 * x ^ 2 + A) ^ 2 - 4 * x * (x ^ 3 + A * x + B)) =
            4 * (x ^ 3 + A * x + B) *
              (x ^ 9 - 12 * A * x ^ 7 - 96 * B * x ^ 6 + 30 * A ^ 2 * x ^ 5 -
                24 * A * B * x ^ 4 + (36 * A ^ 3 + 48 * B ^ 2) * x ^ 3 +
                48 * A ^ 2 * B * x ^ 2 + (9 * A ^ 4 + 96 * A * B ^ 2) * x +
                (8 * A ^ 3 * B + 64 * B ^ 3)) := by
          ring
        have hy4 : y ^ 4 = (x ^ 3 + A * x + B) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hf]
        have hsub : (16 * y ^ 4 - (3 * x ^ 2 + A) * (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2)) ^ 2 -
            (3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2) ^ 2 * ((3 * x ^ 2 + A) ^ 2 - 4 * x * y ^ 2) =
            4 * y ^ 2 * (x ^ 9 - 12 * A * x ^ 7 - 96 * B * x ^ 6 + 30 * A ^ 2 * x ^ 5 -
              24 * A * B * x ^ 4 + (36 * A ^ 3 + 48 * B ^ 2) * x ^ 3 +
              48 * A ^ 2 * B * x ^ 2 + (9 * A ^ 4 + 96 * A * B ^ 2) * x +
              (8 * A ^ 3 * B + 64 * B ^ 3)) := by
          rw [hy4, hf]
          exact hpoly
        linear_combination hsub
      have hx₃_x₀ : x₃ = x₀ := by
        rw [hx₃_eq, hx]
        field_simp [hpsi_ne]
      have h3P_ns : W.Nonsingular x₃ (W.addY x₂ x y₂ ℓ₂) :=
        WeierstrassCurve.Affine.nonsingular_add h2P_ns hP (fun hxy => hx₂_ne hxy.1)
      have hXor := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h3P_ns) (h₂ := hQ)).mp hx₃_x₀
      rcases hXor with h3Q | h3negQ
      · exact ⟨P, h3P_some.trans h3Q⟩
      · exact ⟨-P, by dsimp only; rw [smul_neg, h3P_some, h3negQ, neg_neg]⟩

end ShortForm

section VariableChangeHom

variable {F : Type*} [Field F] [CharZero F] [DecidableEq F]

private lemma unit_vc_equation (W : WeierstrassCurve.Affine F) (r s t x y : F) :
    let C : WeierstrassCurve.VariableChange F := ⟨1, r, s, t⟩
    (C • W).Equation x y ↔ W.Equation (x + r) (y + s * x + t) := by
  intro C
  simp only [WeierstrassCurve.Affine.equation_iff,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, C, inv_one, Units.val_one, one_pow, one_mul]
  constructor <;> intro h <;> linear_combination h

private lemma unit_vc_negY (W : WeierstrassCurve.Affine F) (r s t x y : F) :
    let C : WeierstrassCurve.VariableChange F := ⟨1, r, s, t⟩
    W.negY (x + r) (y + s * x + t) =
      (C • W).negY x y + s * x + t := by
  intro C
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₃, C, inv_one, Units.val_one, one_pow, one_mul]
  ring

private lemma unit_vc_slope_ne (W : WeierstrassCurve.Affine F) (r s t x₁ x₂ y₁ y₂ : F)
    (hx : x₁ ≠ x₂) :
    let C : WeierstrassCurve.VariableChange F := ⟨1, r, s, t⟩
    W.slope (x₁ + r) (x₂ + r) (y₁ + s * x₁ + t) (y₂ + s * x₂ + t) =
      (C • W).slope x₁ x₂ y₁ y₂ + s := by
  intro C
  have hx' : x₁ + r ≠ x₂ + r := fun h => hx (add_right_cancel h)
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hsub' : (x₁ + r) - (x₂ + r) ≠ 0 := by simpa [add_sub_add_right_eq_sub] using hsub
  field_simp [hsub, hsub']
  ring

private lemma unit_vc_slope_eq (W : WeierstrassCurve.Affine F) (r s t x y : F)
    (hy : y ≠ ((⟨1, r, s, t⟩ : WeierstrassCurve.VariableChange F) • W).negY x y) :
    let C : WeierstrassCurve.VariableChange F := ⟨1, r, s, t⟩
    W.slope (x + r) (x + r) (y + s * x + t) (y + s * x + t) =
      (C • W).slope x x y y + s := by
  intro C
  have hy' : y + s * x + t ≠ W.negY (x + r) (y + s * x + t) := by
    intro h
    rw [unit_vc_negY] at h
    exact hy (add_right_cancel (add_right_cancel h))
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy', WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
  have hden : y - (C • W).negY x y ≠ 0 := sub_ne_zero.mpr hy
  rw [unit_vc_negY]
  have hden_eq : (y + s * x + t) - ((C • W).negY x y + s * x + t) = y - (C • W).negY x y := by ring
  rw [hden_eq, div_add' _ _ _ hden, div_eq_div_iff hden hden]
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, WeierstrassCurve.variableChange_a₃,
    WeierstrassCurve.variableChange_a₄, C, inv_one, Units.val_one, one_pow, one_mul]
  ring

private lemma unit_vc_addX (W : WeierstrassCurve.Affine F) (r s t x₁ x₂ ℓ : F) :
    let C : WeierstrassCurve.VariableChange F := ⟨1, r, s, t⟩
    W.addX (x₁ + r) (x₂ + r) (ℓ + s) =
      (C • W).addX x₁ x₂ ℓ + r := by
  intro C
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, C, inv_one, Units.val_one, one_pow, one_mul]
  ring

private lemma unit_vc_addY (W : WeierstrassCurve.Affine F) (r s t x₁ x₂ y₁ ℓ : F) :
    let C : WeierstrassCurve.VariableChange F := ⟨1, r, s, t⟩
    W.addY (x₁ + r) (x₂ + r) (y₁ + s * x₁ + t) (ℓ + s) =
      (C • W).addY x₁ x₂ y₁ ℓ + s * (C • W).addX x₁ x₂ ℓ + t := by
  intro C
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, C, inv_one, Units.val_one, one_pow, one_mul]
  ring

private lemma surj_three_of_isAlgClosed [IsAlgClosed F]
    (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    Function.Surjective (fun P : W.Point => (3 : ℕ) • P) := by
  let s : F := -W.a₁ / 2
  let r : F := -(W.a₂ - s * W.a₁ - s ^ 2) / 3
  let t : F := -(W.a₃ + r * W.a₁) / 2
  let C : WeierstrassCurve.VariableChange F := ⟨1, r, s, t⟩
  let W' : WeierstrassCurve.Affine F := C • W
  have h2 : (2 : F) ≠ 0 := by norm_num
  have h3 : (3 : F) ≠ 0 := by norm_num
  have ha₁ : W'.a₁ = 0 := by
    simp only [W', C, WeierstrassCurve.variableChange_a₁, inv_one, Units.val_one, one_mul, s]
    field_simp [h2]; ring
  have ha₂ : W'.a₂ = 0 := by
    simp only [W', C, WeierstrassCurve.variableChange_a₂, inv_one, Units.val_one, one_pow,
      one_mul, r]
    field_simp [h3]; ring
  have ha₃ : W'.a₃ = 0 := by
    simp only [W', C, WeierstrassCurve.variableChange_a₃, inv_one, Units.val_one, one_pow,
      one_mul, t]
    field_simp [h2]; ring
  have : W'.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : W'.Δ = W.Δ := by
      simp [W', C, WeierstrassCurve.variableChange_Δ]
    rw [hΔ]
    exact W.isElliptic_iff.mp inferInstance
  have hns_fwd : ∀ x y : F, W'.Nonsingular x y → W.Nonsingular (x + r) (y + s * x + t) := by
    intro x y h
    exact W.equation_iff_nonsingular.mp ((unit_vc_equation W r s t x y).mp h.1)
  let φ : W'.Point → W.Point := fun P =>
    match P with
    | .zero => .zero
    | .some x y h => .some (x + r) (y + s * x + t) (hns_fwd x y h)
  have hφ_add : ∀ P Q : W'.Point, φ (P + Q) = φ P + φ Q := by
    intro P Q
    cases P with
    | zero =>
      change φ (0 + Q) = 0 + φ Q
      rw [zero_add, zero_add]
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero =>
        change φ (.some x₁ y₁ h₁ + 0) = φ (.some x₁ y₁ h₁) + 0
        rw [add_zero, add_zero]
      | some x₂ y₂ h₂ =>
        by_cases hx : x₁ = x₂
        · by_cases hy : y₁ = W'.negY x₂ y₂
          · have hy' : y₁ + s * x₁ + t = W.negY (x₂ + r) (y₂ + s * x₂ + t) := by
              rw [unit_vc_negY, hx, hy]
            rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy]
            change (0 : W.Point) =
              WeierstrassCurve.Affine.Point.some (x₁ + r) (y₁ + s * x₁ + t) (hns_fwd x₁ y₁ h₁) +
                WeierstrassCurve.Affine.Point.some (x₂ + r) (y₂ + s * x₂ + t) (hns_fwd x₂ y₂ h₂)
            rw [WeierstrassCurve.Affine.Point.add_of_Y_eq (congrArg (· + r) hx) hy']
          · have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
            subst hx; subst hy12
            have hy' : y₁ + s * x₁ + t ≠ W.negY (x₁ + r) (y₁ + s * x₁ + t) := by
              intro h
              rw [unit_vc_negY] at h
              exact hy (add_right_cancel (add_right_cancel h))
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
            change WeierstrassCurve.Affine.Point.some _ _ _ =
              WeierstrassCurve.Affine.Point.some (x₁ + r) (y₁ + s * x₁ + t) (hns_fwd x₁ y₁ h₁) +
                WeierstrassCurve.Affine.Point.some (x₁ + r) (y₁ + s * x₁ + t) (hns_fwd x₁ y₁ h₁)
            rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy']
            rw [WeierstrassCurve.Affine.Point.some.injEq]
            rw [unit_vc_slope_eq W r s t x₁ y₁ hy]
            exact ⟨(unit_vc_addX W r s t x₁ x₁ _).symm, (unit_vc_addY W r s t x₁ x₁ y₁ _).symm⟩
        · have hx' : x₁ + r ≠ x₂ + r := fun h => hx (add_right_cancel h)
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
          change WeierstrassCurve.Affine.Point.some _ _ _ =
            WeierstrassCurve.Affine.Point.some (x₁ + r) (y₁ + s * x₁ + t) (hns_fwd x₁ y₁ h₁) +
              WeierstrassCurve.Affine.Point.some (x₂ + r) (y₂ + s * x₂ + t) (hns_fwd x₂ y₂ h₂)
          rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx']
          rw [WeierstrassCurve.Affine.Point.some.injEq]
          rw [unit_vc_slope_ne W r s t x₁ x₂ y₁ y₂ hx]
          exact ⟨(unit_vc_addX W r s t x₁ x₂ _).symm, (unit_vc_addY W r s t x₁ x₂ y₁ _).symm⟩
  have hφ_surj : Function.Surjective φ := by
    intro Q
    cases Q with
    | zero => exact ⟨.zero, rfl⟩
    | some x y h =>
      let x' : F := x - r
      let y' : F := y - s * (x - r) - t
      have hx' : x' + r = x := by dsimp [x']; ring
      have hy' : y' + s * x' + t = y := by dsimp [x', y']; ring
      have hEq' : W'.Equation x' y' :=
        (unit_vc_equation W r s t x' y').mpr (by rw [hx', hy']; exact h.1)
      have hns' : W'.Nonsingular x' y' := W'.equation_iff_nonsingular.mp hEq'
      refine ⟨.some x' y' hns', ?_⟩
      change WeierstrassCurve.Affine.Point.some (x' + r) (y' + s * x' + t) _ = .some x y h
      rw [WeierstrassCurve.Affine.Point.some.injEq]
      exact ⟨hx', hy'⟩
  have hφ_three : ∀ P : W'.Point, φ ((3 : ℕ) • P) = (3 : ℕ) • φ P := fun P => by
    rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul,
      add_nsmul, two_nsmul, one_nsmul, hφ_add, hφ_add]
  intro Q
  obtain ⟨Q', rfl⟩ := hφ_surj Q
  obtain ⟨P', hP'⟩ := short_surj_three W' ha₁ ha₂ ha₃ Q'
  dsimp only at hP'
  exact ⟨φ P', by dsimp only; rw [← hφ_three, hP']⟩

end VariableChangeHom

private theorem target_proof :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro K _ _ _ E _
  classical
  let L := AlgebraicClosure K
  have : (E.baseChange L).toAffine.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : (E.baseChange L).toAffine.Δ = algebraMap K L E.Δ := by
      simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hΔ]
    exact (E.isElliptic_iff.mp inferInstance).map (algebraMap K L)
  exact surj_three_of_isAlgClosed (E.baseChange L).toAffine

end WeakBSD_DivByThree

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  WeakBSD_DivByThree.target_proof
