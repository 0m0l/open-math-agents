/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @antonumias24-tech (upstream commit 8b48200a4136fc0d7b86c006aac9ec357f0e1233).
Proof from @pankajarm (PR #180224, commit 7e87add3e75b0fcba4279b4b826cc28b3ef5a7b6).
Source: https://github.com/pankajarm/open-math-agents/blob/7e87add3e75b0fcba4279b4b826cc28b3ef5a7b6/proofs/mo-235173.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_235173
import Mathlib

namespace OMA.W264
open OMA.S_mo_235173 WeierstrassCurve
open scoped Classical

abbrev K0 := RatFunc (ZMod 2)
noncomputable def t0 : K0 := RatFunc.X

instance instCharK0 : CharP K0 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K0).injective 2

theorem two0 : (2 : K0) = 0 := by
  have := CharP.cast_eq_zero K0 2
  exact_mod_cast this

theorem t0_ne : t0 ≠ 0 := RatFunc.X_ne_zero

theorem no_sqrt (d : K0) : d ^ 2 ≠ t0 := by
  intro h
  have hd : d ≠ 0 := by
    rintro rfl
    exact t0_ne (by rw [← h]; ring)
  have h1 : RatFunc.intDegree (d * d) = RatFunc.intDegree d + RatFunc.intDegree d :=
    RatFunc.intDegree_mul hd hd
  have h2 : RatFunc.intDegree (d * d) = 1 := by
    rw [← pow_two, h]; exact RatFunc.intDegree_X
  omega

theorem no_as (d : K0) : d ^ 2 + d + t0 ≠ 0 := by
  intro h
  have hd : d ≠ 0 := by
    rintro rfl
    exact t0_ne (by rw [← h]; ring)
  have ht : RatFunc.intDegree t0 = 1 := RatFunc.intDegree_X
  have h1 : RatFunc.intDegree (d * d) = RatFunc.intDegree d + RatFunc.intDegree d :=
    RatFunc.intDegree_mul hd hd
  have e1 : t0 = -(d * d + d) := by linear_combination h
  have hne1 : d * d + d ≠ 0 := by
    intro h0; rw [h0, neg_zero] at e1; exact t0_ne e1
  have h2 := RatFunc.intDegree_add_le (x := d * d) hd hne1
  have h3 : RatFunc.intDegree (d * d + d) = 1 := by
    rw [← RatFunc.intDegree_neg, ← e1]; exact ht
  have e2 : d * d = -(d + t0) := by linear_combination h
  have hne2 : d + t0 ≠ 0 := by
    intro h0; rw [h0, neg_zero] at e2
    exact hd (mul_self_eq_zero.mp e2)
  have h4 := RatFunc.intDegree_add_le (x := d) t0_ne hne2
  have h5 : RatFunc.intDegree (d * d) = RatFunc.intDegree (d + t0) := by
    rw [e2, RatFunc.intDegree_neg]
  rcases le_max_iff.mp h2 with h | h <;> rcases le_max_iff.mp h4 with h' | h' <;> omega

theorem not_perfect : ¬ PerfectField K0 := by
  intro hperf
  have : PerfectRing K0 2 := PerfectField.toPerfectRing 2
  obtain ⟨d, hd⟩ := surjective_frobenius K0 2 t0
  exact no_sqrt d (by rw [← hd, frobenius_def])

noncomputable def W0 : WeierstrassCurve K0 := ⟨1, 1 + t0, 0, 0, t0 ^ 2⟩

theorem W0_Δ : W0.Δ = t0 ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, W0]
  linear_combination (-32*t0^5 - 336*t0^4 - 150*t0^3 - 63*t0^2) * two0

instance instEllW0 : W0.IsElliptic := ⟨by rw [W0_Δ]; exact (pow_ne_zero 2 t0_ne).isUnit⟩

abbrev L0 := AlgebraicClosure K0
noncomputable def T : L0 := algebraMap K0 L0 t0
noncomputable abbrev WL : WeierstrassCurve L0 := W0.baseChange L0

theorem two : (2 : L0) = 0 := by
  have := congrArg (algebraMap K0 L0) two0
  rw [map_ofNat, map_zero] at this
  exact this

theorem T_ne : T ≠ 0 := by
  intro h
  exact t0_ne ((algebraMap K0 L0).injective (by rw [map_zero]; exact h))

instance instEllWL : WL.IsElliptic := by
  unfold WL WeierstrassCurve.baseChange; infer_instance

theorem ca1 : WL.a₁ = 1 := by simp [WL, WeierstrassCurve.baseChange, W0]
theorem ca2 : WL.a₂ = 1 + T := by simp [WL, WeierstrassCurve.baseChange, W0, T]
theorem ca3 : WL.a₃ = 0 := by simp [WL, WeierstrassCurve.baseChange, W0]
theorem ca4 : WL.a₄ = 0 := by simp [WL, WeierstrassCurve.baseChange, W0]
theorem ca6 : WL.a₆ = T ^ 2 := by simp [WL, WeierstrassCurve.baseChange, W0, T]

theorem eq_iff (X Y : L0) :
    WL.toAffine.Equation X Y ↔ Y ^ 2 + X * Y = X ^ 3 + (1 + T) * X ^ 2 + T ^ 2 := by
  rw [Affine.equation_iff, ca1, ca2, ca3, ca4, ca6]
  constructor <;> intro h <;> linear_combination h

theorem ns (X Y : L0) (h : Y ^ 2 + X * Y = X ^ 3 + (1 + T) * X ^ 2 + T ^ 2) :
    WL.toAffine.Nonsingular X Y :=
  Affine.equation_iff_nonsingular.mp ((eq_iff X Y).mpr h)

theorem negY_eq (X Y : L0) : WL.toAffine.negY X Y = -Y - X := by
  simp only [Affine.negY, ca1, ca3]; ring

theorem slope_eq (X Y : L0) (hy : Y ≠ WL.toAffine.negY X Y) :
    WL.toAffine.slope X X Y Y = (3 * X ^ 2 + 2 * (1 + T) * X - Y) / (2 * Y + X) := by
  rw [Affine.slope_of_Y_ne rfl hy, negY_eq, ca1, ca2, ca4]
  congr 1 <;> ring

theorem addX_eq (X l : L0) : WL.toAffine.addX X X l = l ^ 2 + l - (1 + T) - 2 * X := by
  simp only [Affine.addX, ca1, ca2]; ring

theorem addY_eq (X Y l : L0) : WL.toAffine.addY X X Y l =
    -(l * (l ^ 2 + l - (1 + T) - 2 * X - X) + Y) - (l ^ 2 + l - (1 + T) - 2 * X) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, ca1, ca2, ca3]; ring

theorem some_eq {X Y X' Y' : L0} (h : WL.toAffine.Nonsingular X Y)
    (h' : WL.toAffine.Nonsingular X' Y') (hx : X = X') (hy : Y = Y') :
    Affine.Point.some X Y h = Affine.Point.some X' Y' h' := by
  subst hx hy; rfl

theorem eqP : (algebraMap K0 L0 (t0 + 1)) ^ 2 + algebraMap K0 L0 1 * algebraMap K0 L0 (t0 + 1) =
    (algebraMap K0 L0 1) ^ 3 + (1 + T) * (algebraMap K0 L0 1) ^ 2 + T ^ 2 := by
  simp only [map_add, map_one]
  change (T + 1) ^ 2 + 1 * (T + 1) = 1 ^ 3 + (1 + T) * 1 ^ 2 + T ^ 2
  linear_combination T * two

noncomputable def q0 : Polynomial K0 := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C t0

theorem q0_sep : q0.Separable := by
  rw [Polynomial.separable_def]
  have h2 : (2 : Polynomial K0) = 0 := by
    have := congrArg (Polynomial.C) two0
    rw [map_ofNat, map_zero] at this
    exact this
  have h11 : (1 : Polynomial K0) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
  have h11' : (1 : K0) + 1 = 0 := by rw [one_add_one_eq_two]; exact two0
  have : Polynomial.derivative q0 = 1 := by
    simp [q0, h11']
  rw [this]
  exact isCoprime_one_right

theorem exists_x : ∃ x : L0, x ^ 2 + x + T = 0 ∧ IsSeparable K0 x := by
  have hdeg : q0.natDegree = 2 := by
    unfold q0; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective L0
    (algebraMap K0 L0).injective q0
    (Polynomial.degree_ne_of_natDegree_ne (n := 0) (by rw [hdeg]; norm_num))
  refine ⟨x, ?_, Polynomial.Separable.of_dvd q0_sep (minpoly.dvd K0 x hx)⟩
  simpa [q0, T] using hx

theorem doubling (X Y : L0) (h : WL.toAffine.Nonsingular X Y)
    (hP : WL.toAffine.Nonsingular (algebraMap K0 L0 1) (algebraMap K0 L0 (t0 + 1)))
    (hd : 2 • (Affine.Point.some X Y h : WL.toAffine.Point) = Affine.Point.some _ _ hP) :
    X ^ 2 + X + T = 0 := by
  have heq := (eq_iff X Y).mp h.1
  rw [two_nsmul] at hd
  by_cases hy : Y = WL.toAffine.negY X Y
  · rw [Affine.Point.add_self_of_Y_eq hy] at hd
    exact absurd hd.symm (Affine.Point.some_ne_zero _)
  · rw [Affine.Point.add_self_of_Y_ne hy] at hd
    have hA := (Affine.Point.some.inj hd).1
    rw [addX_eq, slope_eq X Y hy, map_one] at hA
    have hD : 2 * Y + X ≠ 0 := by
      intro h0
      apply hy
      rw [negY_eq]
      linear_combination h0
    set l := (3 * X ^ 2 + 2 * (1 + T) * X - Y) / (2 * Y + X) with hl
    have hlD : l * (2 * Y + X) = 3 * X ^ 2 + 2 * (1 + T) * X - Y := by
      rw [hl, div_mul_cancel₀ _ hD]
    have hG : (l * (2 * Y + X)) ^ 2 + (l * (2 * Y + X)) * (2 * Y + X)
        - (2 + T + 2 * X) * (2 * Y + X) ^ 2 = 0 := by
      linear_combination (2 * Y + X) ^ 2 * hA
    rw [hlD] at hG
    have hsq : (X ^ 2 + X + T) ^ 2 = 0 := by
      linear_combination hG - heq + (-2*T^2*X^2 - 6*T*X^3 - 4*T*X^2 + 2*T*X*Y + T*X + 2*T*Y^2 - 4*X^4 - 6*X^3 + 4*X^2*Y - 2*X^2 + 4*X*Y^2 + 5*X*Y + 5*Y^2) * two
    exact pow_eq_zero_iff (by norm_num) |>.mp hsq

end OMA.W264

open OMA.S_mo_235173 OMA.W264 WeierstrassCurve in
open scoped Classical in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235173.main) := by
  intro hmain
  obtain ⟨x, hx, hxsep⟩ := exists_x
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply T_ne
    linear_combination hx
  have hP : WL.toAffine.Nonsingular (algebraMap K0 L0 1) (algebraMap K0 L0 (t0 + 1)) :=
    ns _ _ eqP
  have hR : WL.toAffine.Nonsingular x 0 := ns _ _ (by linear_combination (-T + x) * hx + (-x^3 - x^2) * two)
  have hT : WL.toAffine.Nonsingular 0 T := ns _ _ (by ring)
  have hy : (0 : L0) ≠ WL.toAffine.negY x 0 := by
    rw [negY_eq]; intro h0; apply hx0; linear_combination h0
  have hsl : WL.toAffine.slope x x 0 0 = x := by
    rw [slope_eq x 0 hy, div_eq_iff (by simpa using hx0)]
    linear_combination (x ^ 2 + (1 + T) * x) * two
  have key := hmain K0 2 not_perfect W0
    ⟨Affine.Point.some 0 T hT, Affine.Point.some_ne_zero _, by
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (by rw [negY_eq]; linear_combination T * two)⟩
    1 (t0 + 1) hP
    (by
      rintro ⟨R, hrat, hR2⟩
      rcases hrat with rfl | ⟨x', y', h', rfl⟩
      · rw [two_nsmul] at hR2
        exact Affine.Point.some_ne_zero _ ((zero_add _).symm.trans hR2).symm
      · have := doubling _ _ h' hP hR2
        apply no_as x'
        apply (algebraMap K0 L0).injective
        rw [map_zero, map_add, map_add, map_pow]
        exact this)
    (by
      rintro ⟨-, ⟨d, hd⟩⟩
      apply no_sqrt (d + 1)
      linear_combination hd + (d + 1) * two0)
    1 le_rfl x 0 hR
    (by
      rw [pow_one, two_nsmul, Affine.Point.add_self_of_Y_ne hy]
      apply some_eq
      · rw [hsl, addX_eq, map_one]
        linear_combination hx - (T + x + 1) * two
      · rw [hsl, addY_eq, map_add, map_one]
        change _ = T + 1
        linear_combination x * hx + (-x^3 + x) * two)
  have hsepA : Algebra.IsSeparable K0 (IntermediateField.adjoin K0 ({x, 0} : Set L0)) := by
    rw [IntermediateField.isSeparable_adjoin_iff_isSeparable]
    intro z hz
    rcases hz with rfl | hz
    · exact hxsep
    · rw [Set.mem_singleton_iff.mp hz]
      simpa using isSeparable_algebraMap (F := K0) (K := L0) 0
  have h1 : Field.finInsepDegree K0 (IntermediateField.adjoin K0 ({x, 0} : Set L0)) = 1 :=
    (isSeparable_iff_finInsepDegree_eq_one _ _).mp hsepA
  rw [h1] at key
  norm_num at key
