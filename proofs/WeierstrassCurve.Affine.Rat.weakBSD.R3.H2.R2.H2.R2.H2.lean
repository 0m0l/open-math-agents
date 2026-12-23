import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2
import Mathlib

/-! Quartic-to-infinitude proof by @theopavlove on the shared Left to Solve board.
Reproduced from notes #632660, #632670, #632685, and #632712. The valuation and point constructions below come from the canonical proof of the neighboring quartic step, Git blob cb7c4478f80ecfb776b14f2b0da1906d66dc5323. Here we prove that a constructed point has infinite additive order. -/

namespace BSDQuarticInfinite8

open WeierstrassCurve WeierstrassCurve.Affine
open scoped WithZero

abbrev curve (m : ℚ) : Affine ℚ := ⟨0, 0, 0, -m^2, 0⟩

lemma elliptic {m : ℚ} (hm : m ≠ 0) : (curve m).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have h : (curve m).Δ = 64*m^6 := by
    simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
    ring
  rw [h]
  positivity

lemma eqn {m x y : ℚ} : (curve m).Equation x y ↔ y^2 = x^3 - m^2*x := by
  simp [curve, Affine.equation_iff, sub_eq_add_neg, mul_comm]

private instance two_prime_fact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private noncomputable abbrev V := Rat.padicValuation 2

private lemma odd_val {a : ℤ} (ha : ¬ (2 : ℤ) ∣ a) : V (a : ℚ) = 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_eq_one_iff.mpr ha

private lemma even_val {a : ℤ} (ha : (2 : ℤ) ∣ a) : V (a : ℚ) < 1 := by
  rw [Rat.padicValuation_cast]
  exact Int.padicValuation_lt_one_iff.mpr ha

noncomputable def xval {m : ℚ} : (curve m).Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => V x

private lemma plus_val {m x : ℚ} (h : V m < V x) : V (x^2 + m^2) = V x ^ 2 := by
  rw [V.map_add_eq_of_lt_left, map_pow]
  simp only [map_pow]
  exact pow_lt_pow_left₀ h zero_le (by decide : (2:ℕ) ≠ 0)

private lemma minus_val {m x : ℚ} (h : V m < V x) : V (x^2 - m^2) = V x ^ 2 := by
  rw [V.map_sub_eq_of_lt_left, map_pow]
  simp only [map_pow]
  exact pow_lt_pow_left₀ h zero_le (by decide : (2:ℕ) ≠ 0)

private lemma v_four_pos : 0 < V (4 : ℚ) := by
  exact zero_lt_iff.mpr (V.ne_zero_iff.mpr (by norm_num))

private lemma v_four_lt : V (4 : ℚ) < 1 := by
  simpa using (even_val (a := 4) (by decide))

private lemma double_x {m x y : ℚ} (h : y^2 = x^3-m^2*x) (hy : y ≠ 0)
    (hn : y ≠ (curve m).negY x y) :
    (curve m).addX x x ((curve m).slope x x y y) = (x^2+m^2)^2/(4*y^2) := by
  have key : (3*x^2-m^2)^2-8*x*y^2 = (x^2+m^2)^2 := by linear_combination -8*x*h
  rw [Affine.slope_of_Y_ne rfl hn]
  simp only [Affine.addX, Affine.negY, zero_mul, sub_zero, add_zero, mul_zero]
  rw [show y - -y = 2*y by ring, ← sub_eq_add_neg]
  calc
    ((3*x^2-m^2)/(2*y))^2-x-x = ((3*x^2-m^2)^2-8*x*y^2)/(4*y^2) := by field_simp; ring
    _ = _ := by rw [key]

lemma doubling_strict {m : ℚ} [(curve m).IsElliptic] (P : (curve m).Point)
    (h : V m < xval P) : xval P < xval (P+P) := by
  cases P with
  | zero => exact (not_lt_of_ge zero_le h).elim
  | some x y nonsing =>
    change V m < V x at h
    have hvx : 0 < V x := lt_of_le_of_lt zero_le h
    have he : y^2 = x^3-m^2*x := eqn.mp nonsing.1
    have hyv : V (y^2) = V x ^ 3 := by
      rw [he, show x^3-m^2*x = x*(x^2-m^2) by ring, map_mul, minus_val h, pow_succ' (V x) 2]
    have hy : y ≠ 0 := by
      rintro rfl
      simp at hyv
      exact (pow_ne_zero _ hvx.ne') hyv.symm
    have hn : y ≠ (curve m).negY x y := by
      simp only [Affine.negY, zero_mul, sub_zero]
      exact fun h ↦ hy (by linarith)
    rw [Point.add_self_of_Y_ne hn]
    change V x < V ((curve m).addX x x ((curve m).slope x x y y))
    rw [double_x he hy hn, map_div₀, map_pow, plus_val h, map_mul, hyv]
    calc
      V x < V x / V 4 := (lt_div_iff₀ v_four_pos).mpr (by simpa using mul_lt_mul_of_pos_left v_four_lt hvx)
      _ = (V x ^ 2)^2 / (V 4 * V x ^ 3) := by
        rw [← mul_div_mul_right (V x) (V 4) (pow_ne_zero 3 hvx.ne')]
        rw [← pow_succ', ← pow_mul]

lemma infiniteOrder_of_dominant_x {m : ℚ} [(curve m).IsElliptic] (P : (curve m).Point)
    (h : V m < xval P) : ¬ IsOfFinAddOrder P := by
  let Q : ℕ → (curve m).Point := Nat.rec P (fun _ Q ↦ Q + Q)
  have ha (k : ℕ) : V m < xval (Q k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact ih.trans (doubling_strict _ ih)
  have hmono : StrictMono (fun k ↦ xval (Q k)) := strictMono_nat_of_lt_succ fun k ↦ doubling_strict _ (ha k)
  have inj : Function.Injective Q := fun i j hq ↦ hmono.injective (congrArg xval hq)
  have multiples (k : ℕ) : Q k ∈ AddSubmonoid.multiples P := by
    induction k with
    | zero => exact (AddSubmonoid.mem_multiples_iff _ _).2 ⟨1, one_nsmul P⟩
    | succ k ih => exact (AddSubmonoid.multiples P).add_mem ih ih
  intro hTorsion
  classical
  have finiteMultiples : (↑(AddSubmonoid.multiples P) : Set (curve m).Point).Finite := by
    rw [hTorsion.multiples_eq_image_range_addOrderOf]
    exact Finset.finite_toSet _
  apply (Set.infinite_range_of_injective inj).not_finite
  apply finiteMultiples.subset
  rintro _ ⟨k, rfl⟩
  exact multiples k

private lemma val_ratio {m : ℚ} (hm : m ≠ 0) {a b : ℤ} (hb0 : b ≠ 0)
    (ha : ¬ (2:ℤ) ∣ a) (hb : (2:ℤ) ∣ b) : V m < V (m * (a : ℚ) / (b : ℚ)) := by
  rw [map_div₀, map_mul, odd_val ha, mul_one]
  have hm' : 0 < V m := zero_lt_iff.mpr (V.ne_zero_iff.mpr hm)
  have hb' : 0 < V (b : ℚ) := zero_lt_iff.mpr (V.ne_zero_iff.mpr (by exact_mod_cast hb0))
  exact (lt_div_iff₀ hb').mpr (by simpa using mul_lt_mul_of_pos_left (even_val hb) hm')

set_option maxHeartbeats 800000 in
theorem infinitePoint_of_quartic {n : ℕ} (hn : n ≠ 0) {r s w : ℤ} (hs : 0 < s) (hr : s < r)
    (hodd : Odd (r-s)) (h : r*s*(r-s)*(r+s) = (n:ℤ)*w^2) : ∃ P : (curve (n:ℚ)).Point, ¬ IsOfFinAddOrder P := by
  let m := (n:ℚ)
  have hm : m ≠ 0 := by dsimp only [m]; exact_mod_cast hn
  have : (curve m).IsElliptic := elliptic hm
  have hr0 : r ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  have hQ : (r:ℚ)*s*((r:ℚ)-s)*((r:ℚ)+s) = m*(w:ℚ)^2 := by
    dsimp only [m]
    exact_mod_cast h
  have hpar : (¬ (2:ℤ) ∣ r) ∧ (2:ℤ) ∣ s ∨ (2:ℤ) ∣ r ∧ ¬ (2:ℤ) ∣ s := by
    obtain ⟨k,hk⟩ := hodd
    omega
  rcases hpar with ⟨hra, hsb⟩ | ⟨hrb, hsa⟩
  · let x := m * (r:ℚ) / (s:ℚ)
    let y := m^2 * (w:ℚ) / (s:ℚ)^2
    have he : y^2 = x^3-m^2*x := by
      dsimp only [x,y]
      field_simp [show (s:ℚ) ≠ 0 by exact_mod_cast hs0]
      linear_combination -hQ
    let P : (curve m).Point := Point.mk (eqn.mpr he)
    exact ⟨P, infiniteOrder_of_dominant_x P (val_ratio hm hs0 hra hsb)⟩
  · let x := -(m * (s:ℚ) / (r:ℚ))
    let y := m^2 * (w:ℚ) / (r:ℚ)^2
    have he : y^2 = x^3-m^2*x := by
      dsimp only [x,y]
      field_simp [show (r:ℚ) ≠ 0 by exact_mod_cast hr0]
      linear_combination -hQ
    let P : (curve m).Point := Point.mk (eqn.mpr he)
    refine ⟨P, infiniteOrder_of_dominant_x P ?_⟩
    change V m < V (-(m * (s:ℚ) / (r:ℚ)))
    rw [Valuation.map_neg]
    exact val_ratio hm hr0 hsa hrb

end BSDQuarticInfinite8

/- Coordinate-change group law from the canonical reduction
WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1 (blob 69da7aac64a2d54bdd52ce7c18a5ce9531b95890).
That Apache-2.0 reduction adapts PR #143719, commit
46f352b3075138397c179bcf00fe340d8fe0f565. -/

namespace BSDQuarticTransport

open WeierstrassCurve WeierstrassCurve.Affine

section VariableChangeEquiv

variable {F : Type*} [Field F]

lemma vc_equation_iff (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hu6 : (C.u : F) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  have hrel :
      (((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * ((C.u : F) ^ 2 * x + C.r) * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) +
        W.a₃ * ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
        (((C.u : F) ^ 2 * x + C.r) ^ 3 + W.a₂ * ((C.u : F) ^ 2 * x + C.r) ^ 2 +
          W.a₄ * ((C.u : F) ^ 2 * x + C.r) + W.a₆)) =
      (C.u : F) ^ 6 *
        (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
          (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    simp only [variableChange_def, Units.val_inv_eq_inv_val]
    field_simp
    ring
  change _ = 0 ↔ _ = 0
  rw [hrel, mul_eq_zero, or_iff_right hu6]

lemma vc_nonsingular_iff (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) (x y : F) :
    W.toAffine.Nonsingular ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔
    (C • W).toAffine.Nonsingular x y := by
  have : (C • W).IsElliptic := inferInstance
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
      ← WeierstrassCurve.Affine.equation_iff_nonsingular]
  exact vc_equation_iff W C x y

lemma vc_negY (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) =
    (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
  change -((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) -
      W.a₁ * ((C.u : F) ^ 2 * x + C.r) - W.a₃ =
    (C.u : F) ^ 3 * (-y - (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * x -
      (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t)) +
      (C.u : F) ^ 2 * C.s * x + C.t
  field_simp
  ring

lemma vc_slope [DecidableEq F] (W : WeierstrassCurve F) (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
      ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) =
    (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t ≠
        W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
          ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [vc_negY]
      intro heq
      apply hy
      have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
    have hden : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hden_rel :
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) -
          W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
        (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      rw [vc_negY]; ring
    have hnum_rel :
        (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) =
        (C.u : F) ^ 4 * (3 * x₁ ^ 2 + 2 * (C • W).a₂ * x₁ + (C • W).a₄ - (C • W).a₁ * y₁) +
          C.s * ((C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁)) := by
      simp only [WeierstrassCurve.Affine.negY, variableChange_def, Units.val_inv_eq_inv_val]
      field_simp
      ring
    rw [hden_rel]
    change (3 * ((C.u : F) ^ 2 * x₁ + C.r) ^ 2 + 2 * W.a₂ * ((C.u : F) ^ 2 * x₁ + C.r) + W.a₄ -
          W.a₁ * ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)) / _ = _
    rw [hnum_rel]
    field_simp
  · have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      intro heq
      apply hx
      have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hsub' : ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) ≠ 0 := sub_ne_zero.mpr hx'
    field_simp
    ring

lemma vc_addX (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [WeierstrassCurve.Affine.addX, variableChange_def, Units.val_inv_eq_inv_val]
  change ((C.u : F) * ℓ + C.s) ^ 2 + W.a₁ * ((C.u : F) * ℓ + C.s) - W.a₂ -
      ((C.u : F) ^ 2 * x₁ + C.r) - ((C.u : F) ^ 2 * x₂ + C.r) =
    (C.u : F) ^ 2 * (ℓ ^ 2 + (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ℓ -
      (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) - x₁ - x₂) + C.r
  field_simp
  ring

lemma vc_addY (W : WeierstrassCurve F) (C : VariableChange F) (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
      ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s) =
    (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ +
      (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY]
  rw [vc_addX]
  have hneg :
      ((C.u : F) * ℓ + C.s) * (((C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r) -
        ((C.u : F) ^ 2 * x₁ + C.r)) +
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) =
      (C.u : F) ^ 3 * (ℓ * ((C • W).toAffine.addX x₁ x₂ ℓ - x₁) + y₁) +
        (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by ring
  rw [hneg, vc_negY]

lemma exists_variableChangeAddEquiv [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (C : VariableChange F) :
    ∃ e : (C • W).toAffine.Point ≃+ W.toAffine.Point,
      ∀ x y (h : (C • W).toAffine.Nonsingular x y),
        ∃ h' : W.toAffine.Nonsingular ((C.u : F)^2*x + C.r)
          ((C.u : F)^3*y + (C.u : F)^2*C.s*x + C.t),
          e (Point.some x y h) = Point.some _ _ h' := by
  let e : (C • W).toAffine.Point ≃+ W.toAffine.Point := {
    toFun P := match P with
      | 0 => 0
      | Point.some x y h =>
        Point.some ((C.u : F) ^ 2 * x + C.r)
          ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
          ((vc_nonsingular_iff W C x y).mpr h)
    invFun Q := match Q with
      | 0 => 0
      | Point.some x y h =>
        Point.some ((C.u : F)⁻¹ ^ 2 * (x - C.r))
          ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t))
          ((vc_nonsingular_iff W C _ _).mp (by
            have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have hx : (C.u : F) ^ 2 * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.r = x := by
              field_simp; ring
            have hy : (C.u : F) ^ 3 * ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
                (C.u : F) ^ 2 * C.s * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) + C.t = y := by
              field_simp; ring
            rw [hx, hy]
            exact h))
    left_inv P := by
      cases P with
      | zero => rfl
      | some x y h =>
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        simp only [Point.some.injEq]
        constructor <;> (field_simp; ring)
    right_inv Q := by
      cases Q with
      | zero => rfl
      | some x y h =>
        have hu : (C.u : F) ≠ 0 := C.u.ne_zero
        simp only [Point.some.injEq]
        constructor <;> (field_simp; ring)
    map_add' P Q := by
      cases P with
      | zero =>
        change _ = 0 + _
        rw [zero_add]; rfl
      | some x₁ y₁ h₁ =>
        cases Q with
        | zero =>
          change _ = _ + 0
          rw [add_zero]; rfl
        | some x₂ y₂ h₂ =>
          by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
          · rw [Point.add_of_Y_eq hxy.1 hxy.2]
            have hx' : (C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r := by rw [hxy.1]
            have hy' : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
                W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                  ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t) := by
              rw [vc_negY, hxy.1, hxy.2]
            exact (Point.add_of_Y_eq hx' hy').symm
          · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
            have hxy' : ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
                (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t =
                  W.toAffine.negY ((C.u : F) ^ 2 * x₂ + C.r)
                    ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
              rintro ⟨hx', hy'⟩
              apply hxy
              have hx : x₁ = x₂ := by
                have : (C.u : F) ^ 2 * (x₁ - x₂) = 0 := by linear_combination hx'
                exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu))
              refine ⟨hx, ?_⟩
              rw [vc_negY, hx] at hy'
              have : (C.u : F) ^ 3 * (y₁ - (C • W).toAffine.negY x₂ y₂) = 0 := by
                linear_combination hy'
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu))
            rw [Point.add_some hxy]
            dsimp only
            rw [Point.add_some hxy']
            simp only [Point.some.injEq]
            rw [vc_slope W C h₁.1 h₂.1 hxy]
            exact ⟨(vc_addX W C x₁ x₂ _).symm, (vc_addY W C x₁ x₂ y₁ _).symm⟩
  }
  exact ⟨e, fun _ _ h => ⟨(vc_nonsingular_iff W C _ _).mpr h, rfl⟩⟩

end VariableChangeEquiv

lemma transportInfinite {W : WeierstrassCurve ℚ} [W.IsElliptic] (C : VariableChange ℚ)
    (h : ∃ P : W.toAffine.Point, ¬ IsOfFinAddOrder P) :
    ∃ Q : (C • W).toAffine.Point, ¬ IsOfFinAddOrder Q := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨e, _⟩ := exists_variableChangeAddEquiv W C
  refine ⟨e.symm P, fun hQ => hP ?_⟩
  obtain ⟨k, hk, hz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hQ
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, ?_⟩
  simpa only [map_nsmul, AddEquiv.apply_symm_apply, map_zero] using congrArg e hz

end BSDQuarticTransport

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2 := by
  rintro n v hn ⟨r, s, w, hs, hr, _, hodd, heq⟩
  have : (BSDQuarticInfinite8.curve (n : ℚ)).IsElliptic :=
    BSDQuarticInfinite8.elliptic (by exact_mod_cast hn.ne_zero)
  exact BSDQuarticTransport.transportInfinite (W := BSDQuarticInfinite8.curve (n : ℚ)) v
    (BSDQuarticInfinite8.infinitePoint_of_quartic hn.ne_zero hs hr hodd heq)
