import OMAStatements.S_mo_131700
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finite

/-
Crux, existence of independent n-torsion points in characteristic zero:
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ), 2 < n →
    ∃ P Q : (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
      n • P = 0 ∧ n • Q = 0 ∧
      Function.Injective (fun ij : Fin n × Fin n => ij.1.val • P + ij.2.val • Q).
Weighted translations of the Miller functions give a primitive root
in the torsion field from such a pair.
-/

open WeierstrassCurve Polynomial
open WeierstrassCurve.Affine.CoordinateRing

namespace OMA.Mo131700

open scoped Classical Polynomial.Bivariate

private noncomputable def lineQuotient {K : Type*} [Field K] {W : Affine K} :
    W.Point → W.Point → W.Point → K
  | .some xp yp _, .some xq yq _, .some xt yt _ =>
    if xp = xq ∧ yp = W.negY xq yq then xt - xp
    else
      let s := W.slope xp xq yp yq
      (yt - yp - s * (xt - xp)) / (xt - W.addX xp xq s)
  | _, _, _ => 1

private noncomputable def miller {K : Type*} [Field K] {W : Affine K}
    (P T : W.Point) : ℕ → K
  | 0 => 1
  | k + 1 => miller P T k * lineQuotient (k • P) P T

private noncomputable def pairingValue {K : Type*} [Field K] {W : Affine K}
    (n : ℕ) (P Q : W.Point) : K :=
  (-1) ^ n * miller P Q n / miller Q P n

variable {F : Type*} [Field F] {W : Affine F}

private noncomputable def pointIdeal : W.Point → Ideal W.CoordinateRing
  | .zero => 1
  | .some x y _ => XYIdeal W x (C y)

private noncomputable def lineFactors :
    W.Point → W.Point → W.CoordinateRing × W.CoordinateRing
  | .some xp yp _, .some xq yq _ =>
    if xp = xq ∧ yp = W.negY xq yq then (XClass W xp, 1)
    else
      let slope := W.slope xp xq yp yq
      (YClass W (Affine.linePolynomial xp yp slope), XClass W (W.addX xp xq slope))
  | _, _ => (1, 1)

private theorem lineFactors_ideal (P Q : W.Point) :
    Ideal.span {(lineFactors P Q).2} * (pointIdeal P * pointIdeal Q) =
      Ideal.span {(lineFactors P Q).1} * pointIdeal (P + Q) := by
  cases P with
  | zero =>
    change Ideal.span {(1 : W.CoordinateRing)} * (1 * pointIdeal Q) =
      Ideal.span {(1 : W.CoordinateRing)} * pointIdeal (0 + Q)
    simp
  | some x y h =>
    cases Q with
    | zero =>
      change Ideal.span {(1 : W.CoordinateRing)} * (pointIdeal (Affine.Point.some x y h) * 1) =
        Ideal.span {(1 : W.CoordinateRing)} * pointIdeal (Affine.Point.some x y h + 0)
      simp
    | some u v j =>
      by_cases hxy : x = u ∧ y = W.negY u v
      · rw [Affine.Point.add_of_Y_eq (h₁ := h) (h₂ := j) hxy.1 hxy.2]
        simp only [lineFactors, pointIdeal, if_pos hxy, Affine.Point.zero_def,
          Ideal.span_singleton_one, mul_one]
        rcases hxy with ⟨rfl, rfl⟩
        rw [Ideal.top_mul]
        exact XYIdeal_neg_mul (W := W) j
      · rw [Affine.Point.add_some (h₁ := h) (h₂ := j) hxy]
        simp only [lineFactors, if_neg hxy, pointIdeal]
        change XIdeal W _ * _ = YIdeal W _ * _
        exact XYIdeal_mul_XYIdeal (W := W) h.1 j.1 hxy

private noncomputable def millerFactors (P : W.Point) :
    ℕ → W.CoordinateRing × W.CoordinateRing
  | 0 => (1, 1)
  | k + 1 =>
    let running := millerFactors P k
    let line := lineFactors (k • P) P
    (running.1 * line.1, running.2 * line.2)

private theorem millerFactors_ideal (P : W.Point) (k : ℕ) :
    Ideal.span {(millerFactors P k).2} * pointIdeal P ^ k =
      Ideal.span {(millerFactors P k).1} * pointIdeal (k • P) := by
  induction k with
  | zero => simp [millerFactors, Affine.Point.zero_def, pointIdeal]
  | succ k ih =>
    simp only [millerFactors, ← Ideal.span_singleton_mul_span_singleton, pow_succ, succ_nsmul]
    let d := Ideal.span {(millerFactors P k).2}
    let a := Ideal.span {(millerFactors P k).1}
    let d' := Ideal.span {(lineFactors (k • P) P).2}
    let a' := Ideal.span {(lineFactors (k • P) P).1}
    change (d * d') * (pointIdeal P ^ k * pointIdeal P) =
      (a * a') * pointIdeal (k • P + P)
    calc
      _ = (d * pointIdeal P ^ k) * (d' * pointIdeal P) := by ac_rfl
      _ = (a * pointIdeal (k • P)) * (d' * pointIdeal P) := by rw [show d * pointIdeal P ^ k = _ from ih]
      _ = a * (d' * (pointIdeal (k • P) * pointIdeal P)) := by ac_rfl
      _ = a * (a' * pointIdeal (k • P + P)) := by rw [show d' * _ = _ from lineFactors_ideal (k • P) P]
      _ = _ := by ac_rfl

private theorem lineFactors_nonzero (P Q : W.Point) :
    (lineFactors P Q).1 ≠ 0 ∧ (lineFactors P Q).2 ≠ 0 := by
  cases P <;> cases Q <;> simp only [lineFactors]
  · exact ⟨one_ne_zero, one_ne_zero⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩
  · exact ⟨one_ne_zero, one_ne_zero⟩
  · split
    · exact ⟨XClass_ne_zero _, one_ne_zero⟩
    · exact ⟨YClass_ne_zero _, XClass_ne_zero _⟩

private theorem millerFactors_nonzero (P : W.Point) (k : ℕ) :
    (millerFactors P k).1 ≠ 0 ∧ (millerFactors P k).2 ≠ 0 := by
  induction k with
  | zero => exact ⟨one_ne_zero, one_ne_zero⟩
  | succ k ih =>
    obtain ⟨hNum, hDen⟩ := lineFactors_nonzero (k • P) P
    exact ⟨mul_ne_zero ih.1 hNum, mul_ne_zero ih.2 hDen⟩

private theorem millerFactors_principal (P : W.Point) (n : ℕ) (hP : n • P = 0) :
    ∃ f : W.CoordinateRing, f ≠ 0 ∧
      (millerFactors P n).1 = (millerFactors P n).2 * f ∧
      Ideal.span {f} = pointIdeal P ^ n := by
  have h := millerFactors_ideal P n
  rw [hP, Affine.Point.zero_def, pointIdeal, mul_one] at h
  have hg : (millerFactors P n).1 ∈
      pointIdeal P ^ n * Ideal.span {(millerFactors P n).2} := by
    rw [mul_comm, h]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨f, hf, hfn⟩ := Ideal.mem_mul_span_singleton.mp hg
  have hd := (millerFactors_nonzero P n).2
  have hnum : (millerFactors P n).1 = (millerFactors P n).2 * f := by
    simpa [mul_comm] using hfn.symm
  have hf0 : f ≠ 0 := by
    intro hf0
    exact (millerFactors_nonzero P n).1 (by simp [hnum, hf0])
  refine ⟨f, hf0, hnum, le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr hf) ?_⟩
  intro z hz
  have hz' : (millerFactors P n).2 * z ∈ Ideal.span {(millerFactors P n).1} := by
    rw [← h, mul_comm]
    exact Ideal.mem_mul_span_singleton.mpr ⟨z, hz, mul_comm _ _⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hz'
  apply Ideal.mem_span_singleton.mpr
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ hd
  simpa only [hnum, mul_assoc] using hc

private noncomputable def poleDegree (f : W.CoordinateRing) : ℕ :=
  (Algebra.norm F[X] f).natDegree

private theorem poleDegree_mul {f g : W.CoordinateRing} (hf : f ≠ 0) (hg : g ≠ 0) :
    poleDegree (f * g) = poleDegree f + poleDegree g := by
  letI : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
  unfold poleDegree
  rw [map_mul, natDegree_mul (Algebra.norm_ne_zero_iff.mpr hf) (Algebra.norm_ne_zero_iff.mpr hg)]

@[simp] private theorem poleDegree_one :
    poleDegree (1 : W.CoordinateRing) = 0 := by
  simp [poleDegree]

private theorem poleDegree_XClass (u : F) : poleDegree (XClass W u) = 2 := by
  have hx : XClass W u = (X - C u) • (1 : W.CoordinateRing) + (0 : F[X]) • mk W (Y : F[X][Y]) := by
    simp only [XClass, zero_smul, add_zero, Affine.CoordinateRing.smul, mul_one]
  have hd : (Algebra.norm F[X] (XClass W u)).degree = 2 := by
    rw [hx, degree_norm_smul_basis, degree_X_sub_C]
    simp
  exact (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 2)).mp hd

private theorem poleDegree_YClass (l : F[X]) (hl : l.degree ≤ 1) :
    poleDegree (YClass W l) = 3 := by
  have hx : YClass W l = (-l) • (1 : W.CoordinateRing) + (1 : F[X]) • mk W (Y : F[X][Y]) := by
    simp only [YClass, Affine.CoordinateRing.smul, mul_one, one_smul, map_sub, map_neg]
    exact sub_eq_neg_add _ _
  have hd : (Algebra.norm F[X] (YClass W l)).degree = 3 := by
    rw [hx, degree_norm_smul_basis, degree_neg, degree_one, nsmul_zero, zero_add, max_eq_right]
    have hk : 2 • l.degree ≤ 2 • (1 : WithBot ℕ) :=
      nsmul_le_nsmul_right hl _
    exact hk.trans (by decide)
  exact (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)).mp hd

private noncomputable def affineWeight (P : W.Point) : ℕ :=
  if P = 0 then 0 else 1

private theorem lineFactors_degree (P Q : W.Point) :
    poleDegree (lineFactors P Q).1 + affineWeight (P + Q) =
      poleDegree (lineFactors P Q).2 + affineWeight P + affineWeight Q := by
  cases P with
  | zero => simp [lineFactors, affineWeight, ← Affine.Point.zero_def]
  | some x y h =>
    cases Q with
    | zero => simp [lineFactors, affineWeight, ← Affine.Point.zero_def, Affine.Point.some_ne_zero]
    | some u v j =>
      by_cases hxy : x = u ∧ y = W.negY u v
      · rw [Affine.Point.add_of_Y_eq (h₁ := h) (h₂ := j) hxy.1 hxy.2]
        simp [lineFactors, affineWeight, hxy, poleDegree_XClass, Affine.Point.some_ne_zero]
      · rw [Affine.Point.add_some (h₁ := h) (h₂ := j) hxy]
        simp only [lineFactors, if_neg hxy, affineWeight, Affine.Point.some_ne_zero, poleDegree_XClass]
        rw [poleDegree_YClass]
        · rfl
        · unfold Affine.linePolynomial
          refine (degree_add_le _ _).trans (max_le ?_ ?_)
          · rw [degree_mul, degree_X_sub_C]
            simpa [add_comm] using add_le_add_right (degree_C_le (a := W.slope x u y v)) (1 : WithBot ℕ)
          · exact degree_C_le.trans (by decide)

private theorem millerFactors_degree (P : W.Point) (k : ℕ) :
    poleDegree (millerFactors P k).1 + affineWeight (k • P) =
      poleDegree (millerFactors P k).2 + k * affineWeight P := by
  induction k with
  | zero => simp [millerFactors, affineWeight]
  | succ k ih =>
    obtain ⟨ha, hd⟩ := millerFactors_nonzero P k
    obtain ⟨ha', hd'⟩ := lineFactors_nonzero (k • P) P
    have hs := lineFactors_degree (k • P) P
    simp only [millerFactors, succ_nsmul, Nat.succ_mul, poleDegree_mul ha ha', poleDegree_mul hd hd']
    omega

private theorem millerFactors_principal_degree (P : W.Point) (n : ℕ)
    (hP : P ≠ 0) (hPn : n • P = 0) :
    ∃ f : W.CoordinateRing, f ≠ 0 ∧ Ideal.span {f} = pointIdeal P ^ n ∧ poleDegree f = n ∧
      (millerFactors P n).1 = (millerFactors P n).2 * f := by
  obtain ⟨f, hf, hmul, hspan⟩ := millerFactors_principal P n hPn
  refine ⟨f, hf, hspan, ?_, hmul⟩
  have hd := millerFactors_degree P n
  rwa [hPn, hmul, poleDegree_mul (millerFactors_nonzero P n).2 hf, affineWeight,
    if_pos rfl, add_zero, affineWeight, if_neg hP, mul_one, Nat.add_left_cancel_iff] at hd

private noncomputable def evalAt {x y : F} (h : W.Nonsingular x y) : W.CoordinateRing →+* F :=
  AdjoinRoot.evalEval h.1

private theorem evalAt_XClass {x y : F} (h : W.Nonsingular x y) (u : F) :
    evalAt h (XClass W u) = x - u := by
  change AdjoinRoot.evalEval h.1 (AdjoinRoot.mk W.polynomial (C (X - C u))) = _
  rw [AdjoinRoot.evalEval_mk h.1]
  simp [evalEval_C]

private theorem evalAt_YClass {x y : F} (h : W.Nonsingular x y) (l : F[X]) :
    evalAt h (YClass W l) = y - l.eval x := by
  change AdjoinRoot.evalEval h.1 (AdjoinRoot.mk W.polynomial (X - C l)) = _
  rw [AdjoinRoot.evalEval_mk h.1, evalEval_sub, evalEval_X, evalEval_C]

private theorem pointIdeal_le_ker_iff {x y : F} (h : W.Nonsingular x y) (P : W.Point) :
    pointIdeal P ≤ RingHom.ker (evalAt h) ↔ P = .some x y h := by
  cases P with
  | zero =>
    have htop : ¬ (⊤ : Ideal W.CoordinateRing) ≤ RingHom.ker (evalAt h) := by
      exact fun hh => RingHom.ker_ne_top _ (top_le_iff.mp hh)
    have hne : (0 : W.Point) ≠ .some x y h := (Affine.Point.some_ne_zero h).symm
    simpa only [pointIdeal, Ideal.one_eq_top, ← Affine.Point.zero_def, hne, iff_false] using htop
  | some u v hu =>
    simp only [pointIdeal, XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
      SetLike.mem_coe, RingHom.mem_ker, evalAt_XClass, evalAt_YClass, eval_C, sub_eq_zero,
      Affine.Point.some.injEq, eq_comm (a := x), eq_comm (a := y)]

private theorem evalAt_miller_den_nonzero (P : W.Point) {x y : F} (h : W.Nonsingular x y)
    (hT : ∀ i : ℤ, i • P ≠ .some x y h) (k : ℕ) :
    evalAt h (millerFactors P k).2 ≠ 0 := by
  have hx (j : ℕ) (u v : F) (huv : W.Nonsingular u v)
      (hj : j • P = Affine.Point.some u v huv) : x ≠ u := by
    intro hxu
    have hj' : (j : ℤ) • P = .some u v huv := by exact_mod_cast hj
    rcases (Affine.Y_eq_of_X_eq h.1 huv.1 hxu) with hy | hy
    · exact hT (j : ℤ) (by simpa [hxu, hy] using hj')
    · apply hT (-(j : ℤ))
      rw [neg_smul, hj', Affine.Point.neg_some]
      simp [hxu, hy]
  induction k with
  | zero =>
    change evalAt h 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  | succ k ih =>
    simp only [millerFactors, map_mul, ne_eq, mul_eq_zero, not_or]
    refine ⟨ih, ?_⟩
    cases hk : k • P with
    | zero => simp [lineFactors]
    | some u v huv =>
      cases hp : P with
      | zero => simp [lineFactors]
      | some a b hab =>
        by_cases hxy : u = a ∧ v = W.negY a b
        · simp [lineFactors, hxy]
        · simp only [lineFactors, if_neg hxy, evalAt_XClass, ne_eq, sub_eq_zero]
          have hs := Affine.Point.add_some (h₁ := huv) (h₂ := hab) hxy
          apply hx (k + 1) _ _ (Affine.nonsingular_add huv hab hxy)
          rwa [succ_nsmul, hk, hp]

private theorem lineQuotient_eq_eval (P Q : W.Point) {x y : F}
    (h : W.Nonsingular x y) :
    lineQuotient P Q (.some x y h) =
      evalAt h (lineFactors P Q).1 / evalAt h (lineFactors P Q).2 := by
  cases P with
  | zero => simp [lineQuotient, lineFactors]
  | some u v hu =>
    cases Q with
    | zero => simp [lineQuotient, lineFactors]
    | some a b hab =>
      by_cases hxy : u = a ∧ v = W.negY a b
      · simp [lineQuotient, lineFactors, hxy, evalAt_XClass]
      · simp only [lineQuotient, lineFactors, if_neg hxy, evalAt_XClass, evalAt_YClass,
          Affine.linePolynomial, eval_add, eval_mul, eval_sub, eval_C, eval_X]
        congr 1
        ring

private theorem miller_eq_eval (P : W.Point) {x y : F} (h : W.Nonsingular x y) (n : ℕ) :
    miller P (.some x y h) n =
      evalAt h (millerFactors P n).1 / evalAt h (millerFactors P n).2 := by
  induction n with
  | zero => simp [miller, millerFactors]
  | succ n ih =>
    rw [miller, ih, lineQuotient_eq_eval]
    simp only [millerFactors, map_mul, div_mul_div_comm]

private theorem miller_eval_principal (P : W.Point) {x y : F} (h : W.Nonsingular x y)
    (hT : ∀ i : ℤ, i • P ≠ .some x y h) (n : ℕ) (hP : n • P = 0) :
    ∃ f : W.CoordinateRing, Ideal.span {f} = pointIdeal P ^ n ∧
      evalAt h f ≠ 0 ∧
      miller P (.some x y h) n = evalAt h f := by
  obtain ⟨f, _, hnum, hf⟩ := millerFactors_principal P n hP
  have hker : (RingHom.ker (evalAt h)).IsPrime := RingHom.ker_isPrime _
  have hnot : ∀ k : ℕ, ¬ pointIdeal P ^ k ≤ RingHom.ker (evalAt h) := by
    intro k
    induction k with
    | zero => simpa only [pow_zero, Ideal.one_eq_top, top_le_iff] using RingHom.ker_ne_top (evalAt h)
    | succ k ih =>
      rw [pow_succ, hker.mul_le, pointIdeal_le_ker_iff h]
      exact not_or_intro ih (by simpa using hT 1)
  refine ⟨f, hf, ?_, ?_⟩
  · intro hz
    exact hnot n (by
      rw [← hf, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hz)
  · rw [miller_eq_eval, hnum, map_mul, mul_comm,
      mul_div_cancel_right₀ _ (evalAt_miller_den_nonzero P h hT n)]

open OMA.S_mo_131700 (torsionField)

private abbrev K := AlgebraicClosure ℚ

private theorem torsion_coords_mem {E : WeierstrassCurve ℚ} {n : ℕ} {x y : K}
    {h : (E.baseChange K).toAffine.Nonsingular x y}
    (hn : n • Affine.Point.some x y h = 0) :
    x ∈ torsionField E n ∧ y ∈ torsionField E n := by
  constructor
  · exact IntermediateField.subset_adjoin ℚ _ ⟨x, y, h, hn, Or.inl rfl⟩
  · exact IntermediateField.subset_adjoin ℚ _ ⟨x, y, h, hn, Or.inr rfl⟩

private theorem lineQuotient_mem (E : WeierstrassCurve ℚ) (n : ℕ)
    (P Q T : (E.baseChange K).toAffine.Point)
    (hP : n • P = 0) (hQ : n • Q = 0) (hT : n • T = 0) :
    lineQuotient P Q T ∈ torsionField E n := by
  cases P with
  | zero => exact (torsionField E n).one_mem
  | some xp yp hp =>
    cases Q with
    | zero => exact (torsionField E n).one_mem
    | some xq yq hq =>
      cases T with
      | zero => exact (torsionField E n).one_mem
      | some xt yt ht =>
        obtain ⟨hxp, hyp⟩ := torsion_coords_mem hP
        obtain ⟨hxq, hyq⟩ := torsion_coords_mem hQ
        obtain ⟨hxt, hyt⟩ := torsion_coords_mem hT
        let L := torsionField E n
        change lineQuotient _ _ _ ∈ L
        have ha1 : (E.baseChange K).a₁ ∈ L := L.algebraMap_mem E.a₁
        have ha2 : (E.baseChange K).a₂ ∈ L := L.algebraMap_mem E.a₂
        have ha3 : (E.baseChange K).a₃ ∈ L := L.algebraMap_mem E.a₃
        have ha4 : (E.baseChange K).a₄ ∈ L := L.algebraMap_mem E.a₄
        have hneg : (E.baseChange K).toAffine.negY xp yp ∈ L :=
          L.sub_mem (L.sub_mem (L.neg_mem hyp) (L.mul_mem ha1 hxp)) ha3
        have hs : (E.baseChange K).toAffine.slope xp xq yp yq ∈ L := by
          unfold Affine.slope
          split
          · split
            · exact L.zero_mem
            · have htwo : (2 : K) ∈ L := L.natCast_mem 2
              have hthree : (3 : K) ∈ L := L.natCast_mem 3
              exact L.div_mem
                (L.sub_mem (L.add_mem (L.add_mem (L.mul_mem hthree (pow_mem hxp 2))
                  (L.mul_mem (L.mul_mem htwo ha2) hxp)) ha4) (L.mul_mem ha1 hyp))
                (L.sub_mem hyp hneg)
          · exact L.div_mem (L.sub_mem hyp hyq) (L.sub_mem hxp hxq)
        simp only [lineQuotient]
        split
        · exact L.sub_mem hxt hxp
        · exact L.div_mem (L.sub_mem (L.sub_mem hyt hyp) (L.mul_mem hs (L.sub_mem hxt hxp)))
            (L.sub_mem hxt
              (L.sub_mem (L.sub_mem (L.sub_mem (L.add_mem (pow_mem hs 2)
                (L.mul_mem ha1 hs)) ha2) hxp) hxq))

private theorem miller_mem (E : WeierstrassCurve ℚ) (n : ℕ)
    (P T : (E.baseChange K).toAffine.Point)
    (hP : n • P = 0) (hT : n • T = 0) (k : ℕ) :
    miller P T k ∈ torsionField E n := by
  induction k with
  | zero => exact (torsionField E n).one_mem
  | succ k ih =>
    have hk : n • (k • P) = 0 := by rw [smul_comm, hP, nsmul_zero]
    exact (torsionField E n).mul_mem ih (lineQuotient_mem E n (k • P) P T hk hP hT)

private theorem pairingValue_mem (E : WeierstrassCurve ℚ) (n : ℕ)
    (P Q : (E.baseChange K).toAffine.Point) (hP : n • P = 0) (hQ : n • Q = 0) :
    pairingValue n P Q ∈ torsionField E n := by
  let L := torsionField E n
  exact L.div_mem (L.mul_mem (pow_mem (L.neg_mem L.one_mem) n) (miller_mem E n P Q hP hQ n))
    (miller_mem E n Q P hQ hP n)

section FunctionFieldTranslation

private noncomputable abbrev ffX(W : Affine F) : W.FunctionField :=
  algebraMap F[X] W.FunctionField X

private noncomputable abbrev ffY (W : Affine F) : W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField (mk W Y)

private theorem ffX_transcendental (W : Affine F) : Transcendental F (ffX W) := by
  apply transcendental_iff_injective.mpr
  have he : aeval (ffX W) = IsScalarTower.toAlgHom F F[X] W.FunctionField := by
    ext
    simp [ffX]
  rw [he]
  change Function.Injective (algebraMap F[X] W.FunctionField)
  rw [IsScalarTower.algebraMap_eq F[X] W.CoordinateRing W.FunctionField]
  exact (IsFractionRing.injective W.CoordinateRing W.FunctionField).comp (FaithfulSMul.algebraMap_injective _ _)

private theorem eval_curve_polynomial {L : Type*} [Field L] [Algebra F L] (x y : L) :
    W.polynomial.eval₂ (eval₂RingHom (algebraMap F L) x) y =
      (W.baseChange L).polynomial.evalEval x y := by
  change _ = (W.map (algebraMap F L)).polynomial.evalEval x y
  rw [Affine.map_polynomial]
  rw [← eval₂_evalRingHom, eval₂_map]
  congr 1
  ext p <;> simp [eval₂RingHom]

private theorem ff_equation (W : Affine F) :
    (W.baseChange W.FunctionField).Equation (ffX W) (ffY W) := by
  rw [Affine.Equation, ← eval_curve_polynomial]
  have hx : eval₂RingHom (algebraMap F W.FunctionField) (ffX W) =
      algebraMap F[X] W.FunctionField := by
    ext
    · simp [ffX, IsScalarTower.algebraMap_apply F F[X]]
    · simp [ffX]
  rw [hx, IsScalarTower.algebraMap_eq F[X] W.CoordinateRing W.FunctionField]
  rw [← hom_eval₂]
  change (algebraMap W.CoordinateRing W.FunctionField)
    (W.polynomial.eval₂ (AdjoinRoot.of _) (AdjoinRoot.root _)) = _
  rw [AdjoinRoot.eval₂_root, map_zero]

private noncomputable def genericPoint (W : Affine F) [W.IsElliptic] :
    (W.baseChange W.FunctionField).Point :=
  .some (ffX W) (ffY W) ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (by
    change (W.map (algebraMap F W.FunctionField)).Δ ≠ 0
    rw [map_Δ]
    exact (map_ne_zero_iff _ (algebraMap F W.FunctionField).injective).mpr (W.coe_Δ' ▸ W.Δ'.ne_zero)
  )).mp (ff_equation W))

variable [DecidableEq F]

private noncomputable def constantPoint (W : Affine F) [DecidableEq W.FunctionField] :
    W.Point →+ (W.baseChange W.FunctionField).Point :=
  Affine.Point.baseChange (W' := W) F W.FunctionField

private theorem constantPoint_some (W : Affine F) [DecidableEq W.FunctionField] {u v : F} (h : W.Nonsingular u v) :
    constantPoint W (.some u v h) =
      .some (algebraMap F W.FunctionField u) (algebraMap F W.FunctionField v)
        ((W.map_nonsingular (algebraMap F W.FunctionField).injective u v).mpr h) :=
  rfl

private theorem genericPoint_not_constant (W : Affine F) [W.IsElliptic] [DecidableEq W.FunctionField]
    (P : W.Point) : genericPoint W ≠ constantPoint W P := by
  cases P with
  | zero => exact Affine.Point.some_ne_zero _
  | some u v h =>
    intro he
    rw [constantPoint_some, genericPoint] at he
    have hx : ffX W = algebraMap F W.FunctionField u :=
      (Affine.Point.some.inj he).1
    exact ffX_transcendental W (hx.symm ▸ isAlgebraic_algebraMap (R := F) (A := W.FunctionField) u)

private theorem exists_constant_of_isAlgebraic [IsAlgClosed F] {L : Type*} [Field L] [Algebra F L]
    {x : L} (hx : IsAlgebraic F x) : ∃ u : F, algebraMap F L u = x := by
  let S : IntermediateField F L := IntermediateField.adjoin F {x}
  letI : Algebra.IsAlgebraic F S := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have he := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic S
  have hx' : x ∈ S := IntermediateField.subset_adjoin F _ rfl
  rwa [he, IntermediateField.mem_bot] at hx'

private theorem translate_generic_exists (W : Affine F) [W.IsElliptic] [IsAlgClosed F]
    [DecidableEq W.FunctionField] (P : W.Point) :
    ∃ (x y : W.FunctionField) (h : (W.baseChange W.FunctionField).Nonsingular x y),
      genericPoint W + constantPoint W P = .some x y h ∧ Transcendental F x := by
  have hnot (Q : W.Point) : genericPoint W + constantPoint W P ≠ constantPoint W Q := by
    intro he
    apply genericPoint_not_constant W (Q - P)
    rw [map_sub, ← he, add_sub_cancel_right]
  cases hPQ : genericPoint W + constantPoint W P with
  | zero =>
    exact (hnot 0 (by rw [map_zero]; exact hPQ)).elim
  | some x y h =>
    refine ⟨x, y, h, rfl, ?_⟩
    intro hxa
    obtain ⟨u, hu⟩ := exists_constant_of_isAlgebraic hxa
    have hye : IsIntegral F y := by
      let p : F[X] := W.polynomial.map (evalRingHom u)
      refine ⟨p, (Affine.monic_polynomial (W := W)).map _, ?_⟩
      dsimp [p]
      rw [eval₂_map]
      have he : (algebraMap F W.FunctionField).comp (evalRingHom u) =
          eval₂RingHom (algebraMap F W.FunctionField) x := by
        ext <;> simp [hu]
      rw [he, eval_curve_polynomial]
      exact h.1
    obtain ⟨v, hv⟩ := exists_constant_of_isAlgebraic hye.isAlgebraic
    have h' : W.Nonsingular u v := by
      apply (W.map_nonsingular (algebraMap F W.FunctionField).injective u v).mp
      rwa [hu, hv]
    apply hnot (.some u v h')
    rw [hPQ, constantPoint_some]
    subst x
    subst y
    rfl

private noncomputable def substitution {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (W.baseChange L).Equation x y) : W.CoordinateRing →+* L :=
  AdjoinRoot.lift (eval₂RingHom (algebraMap F L) x) y ((eval_curve_polynomial (W := W) x y).trans h)

private theorem substitution_mk {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (W.baseChange L).Equation x y) (p : F[X][Y]) :
    substitution h (mk W p) = p.eval₂ (eval₂RingHom (algebraMap F L) x) y := by
  exact AdjoinRoot.lift_mk _ p

private theorem substitution_map_poly {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (W.baseChange L).Equation x y) (p : F[X]) :
    substitution h (algebraMap F[X] W.CoordinateRing p) = aeval x p := by
  change substitution h (mk W (C p)) = _
  rw [substitution_mk, eval₂_C, aeval_def]
  rfl

private theorem substitution_injective {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (W.baseChange L).Equation x y) (hx : Transcendental F x) :
    Function.Injective (substitution h) := by
  letI : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h0 : substitution h (algebraMap F[X] W.CoordinateRing (Algebra.norm F[X] f)) = 0 := by
    obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
    change substitution h (AdjoinRoot.of W.polynomial
      (Algebra.norm F[X] (p • 1 + q • mk W Y))) = 0
    rw [coe_norm_smul_basis]
    have hrepr : Affine.CoordinateRing.mk W (C p + C q * X) = p • 1 + q • mk W Y := by
      simp [Affine.CoordinateRing.smul, map_add, map_mul]
    rw [map_mul, hrepr, map_mul, hf, zero_mul]
  rw [substitution_map_poly] at h0
  exact Algebra.norm_eq_zero_iff.mp (transcendental_iff.mp hx _ h0)

private noncomputable def ffSubstitution {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (W.baseChange L).Equation x y) (hx : Transcendental F x) : W.FunctionField →ₐ[F] L := by
  let f : W.FunctionField →+* L :=
    IsFractionRing.lift (substitution_injective h hx)
  refine { toRingHom := f, commutes' := ?_ }
  intro u
  change IsFractionRing.lift (K := W.FunctionField) (substitution_injective h hx)
      (algebraMap F W.FunctionField u) = _
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField, IsFractionRing.lift_algebraMap,
    IsScalarTower.algebraMap_apply F F[X] W.CoordinateRing, substitution_map_poly]
  exact aeval_C (x := x) u

private theorem ffSubstitution_X {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (W.baseChange L).Equation x y) (hx : Transcendental F x) :
    ffSubstitution h hx (ffX W) = x := by
  change IsFractionRing.lift (substitution_injective h hx) (algebraMap F[X] W.FunctionField X) = x
  rw [IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField,
    IsFractionRing.lift_algebraMap, substitution_map_poly, aeval_X]

private theorem ffSubstitution_Y {L : Type*} [Field L] [Algebra F L] {x y : L}
    (h : (W.baseChange L).Equation x y) (hx : Transcendental F x) :
    ffSubstitution h hx (ffY W) = y := by
  change IsFractionRing.lift (substitution_injective h hx) (algebraMap W.CoordinateRing W.FunctionField (mk W Y)) = y
  rw [IsFractionRing.lift_algebraMap, substitution_mk, eval₂_X]

variable [DecidableEq W.FunctionField]

private noncomputable def ffPointMap {L : Type*} [Field L] [Algebra F L] [DecidableEq L] (f : W.FunctionField →ₐ[F] L) :
    (W.baseChange W.FunctionField).Point →+ (W.baseChange L).Point :=
  Affine.Point.map (W' := W) f

private theorem ffPointMap_generic {L : Type*} [Field L] [Algebra F L] [DecidableEq L] [W.IsElliptic]
    (f : W.FunctionField →ₐ[F] L) {x y : L} (h : (W.baseChange L).Nonsingular x y)
    (hx : f (ffX W) = x) (hy : f (ffY W) = y) :
    ffPointMap f (genericPoint W) = .some x y h := by
  subst x
  subst y
  rfl

private theorem ff_hom_ext {L : Type*} [Field L] [Algebra F L]
    {f g : W.FunctionField →ₐ[F] L} (hx : f (ffX W) = g (ffX W)) (hy : f (ffY W) = g (ffY W)) :
    f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := W.CoordinateRing)
  intro z
  change f (algebraMap W.CoordinateRing W.FunctionField z) =
    g (algebraMap W.CoordinateRing W.FunctionField z)
  have hgen : aeval (ffX W) = IsScalarTower.toAlgHom F F[X] W.FunctionField := by
    ext
    simp [ffX]
  have hp (p : F[X]) : f (algebraMap F[X] W.FunctionField p) = g (algebraMap F[X] W.FunctionField p) := by
    change f (IsScalarTower.toAlgHom F F[X] W.FunctionField p) =
      g (IsScalarTower.toAlgHom F F[X] W.FunctionField p)
    rw [← hgen]
    exact (aeval_algHom_apply f _ p).symm.trans
      ((congrArg (fun z : L => aeval z p) hx).trans (aeval_algHom_apply g _ p))
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq z
  simp only [Algebra.smul_def, AlgHom.toRingHom_eq_coe, map_add, map_mul, map_one, mul_one,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField, hp]
  exact congrArg (_ + _ * ·) hy

private theorem ffPointMap_generic_injective {L : Type*} [Field L] [Algebra F L] [DecidableEq L] [W.IsElliptic]
    {f g : W.FunctionField →ₐ[F] L} (h : ffPointMap f (genericPoint W) = ffPointMap g (genericPoint W)) :
    f = g := by
  have he : f (ffX W) = g (ffX W) ∧ f (ffY W) = g (ffY W) := Affine.Point.some.inj h
  exact ff_hom_ext he.1 he.2

private noncomputable def translateFF [W.IsElliptic] [IsAlgClosed F] (P : W.Point) :
    W.FunctionField →ₐ[F] W.FunctionField :=
  let h := translate_generic_exists W P
  let hy := h.choose_spec
  let hxy := hy.choose_spec
  ffSubstitution hxy.choose.1 hxy.choose_spec.2

private theorem translateFF_generic [W.IsElliptic] [IsAlgClosed F] (P : W.Point) :
    ffPointMap (translateFF P) (genericPoint W) = genericPoint W + constantPoint W P := by
  let h := translate_generic_exists W P
  let hy := h.choose_spec
  let hxy := hy.choose_spec
  rw [hxy.choose_spec.1]
  exact ffPointMap_generic _ hxy.choose
    (ffSubstitution_X hxy.choose.1 hxy.choose_spec.2)
    (ffSubstitution_Y hxy.choose.1 hxy.choose_spec.2)

private theorem ffPointMap_constant {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
    (f : W.FunctionField →ₐ[F] L) (P : W.Point) :
    ffPointMap f (constantPoint W P) = Affine.Point.baseChange (W' := W) F L P :=
  Affine.Point.map_baseChange (W' := W) f P

private theorem translateFF_zero [W.IsElliptic] [IsAlgClosed F] :
    translateFF (0 : W.Point) = AlgHom.id F W.FunctionField := by
  apply ffPointMap_generic_injective
  rw [translateFF_generic, map_zero, add_zero]
  exact (Affine.Point.map_id _).symm

private theorem translateFF_add [W.IsElliptic] [IsAlgClosed F] (P Q : W.Point) :
    translateFF (P + Q) = (translateFF P).comp (translateFF Q) := by
  apply ffPointMap_generic_injective
  have hc := Affine.Point.map_map (W' := W) (translateFF Q) (translateFF P) (genericPoint W)
  change ffPointMap (translateFF P) (ffPointMap (translateFF Q) (genericPoint W)) =
    ffPointMap ((translateFF P).comp (translateFF Q)) (genericPoint W) at hc
  have hm := (ffPointMap (translateFF P)).map_add (genericPoint W) (constantPoint W Q)
  have hq : ffPointMap (translateFF P) (constantPoint W Q) = constantPoint W Q :=
    ffPointMap_constant (translateFF P) Q
  have hsum : constantPoint W (P + Q) = constantPoint W P + constantPoint W Q :=
    (constantPoint W).map_add P Q
  calc
    _ = genericPoint W + constantPoint W (P + Q) := translateFF_generic (P + Q)
    _ = genericPoint W + (constantPoint W P + constantPoint W Q) := congrArg _ hsum
    _ = (genericPoint W + constantPoint W P) + constantPoint W Q := (add_assoc _ _ _).symm
    _ = ffPointMap (translateFF P) (genericPoint W) +
        ffPointMap (translateFF P) (constantPoint W Q) :=
      congrArg₂ (· + ·) (translateFF_generic P).symm hq.symm
    _ = ffPointMap (translateFF P) (genericPoint W + constantPoint W Q) := hm.symm
    _ = ffPointMap (translateFF P) (ffPointMap (translateFF Q) (genericPoint W)) :=
      congrArg (ffPointMap (translateFF P)) (translateFF_generic Q).symm
    _ = _ := hc


private noncomputable def translationEquiv [W.IsElliptic] [IsAlgClosed F] (P : W.Point) :
    W.FunctionField ≃ₐ[F] W.FunctionField :=
  AlgEquiv.ofAlgHom (translateFF P) (translateFF (-P))
    (by rw [← translateFF_add, add_neg_cancel, translateFF_zero])
    (by rw [← translateFF_add, neg_add_cancel, translateFF_zero])

private theorem translationEquiv_nsmul [W.IsElliptic] [IsAlgClosed F] (P : W.Point) (n : ℕ) :
    translateFF (n • P) = ((translationEquiv P) ^ n).toAlgHom := by
  induction n with
  | zero => exact translateFF_zero
  | succ n ih =>
    rw [succ_nsmul, translateFF_add, ih, pow_succ]
    rfl

end FunctionFieldTranslation

section TranslationFormula



variable {F : Type*} [Field F] {W : Affine F}

private theorem translatedX_sub_mul_sq [DecidableEq F] {a b x y : F}
    (h : W.Equation a b) (h' : W.Equation x y) (hx : a ≠ x) :
    (W.addX a x (W.slope a x b y) - a) * (a - x) ^ 2 =
      (3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b) * (x - a) -
        (2 * b + W.a₁ * a + W.a₃) * (y - b) := by
  have h0 := (Affine.equation_iff _ _).mp h
  have h1 := (Affine.equation_iff _ _).mp h'
  have hd : a - x ≠ 0 := sub_ne_zero.mpr hx
  rw [Affine.slope_of_X_ne hx, Affine.addX]
  field_simp
  linear_combination h1 - h0

private theorem translatedY_sub {a b x l : F} :
    W.addY a x b l - b =
      -(l + W.a₁) * (W.addX a x l - a) - (2 * b + W.a₁ * a + W.a₃) := by
  rw [Affine.addY, Affine.negY, Affine.negAddY]
  ring

end TranslationFormula

section MaxIdeal

open scoped Polynomial.Bivariate nonZeroDivisors

private theorem maximal_is_XYIdeal {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F}
    [W.IsElliptic] (I : Ideal W.CoordinateRing) [I.IsMaximal] :
    ∃ (x y : F) (_ : W.Nonsingular x y), I = XYIdeal W x (C y) := by
  let L := W.CoordinateRing ⧸ I
  letI : Field L := Ideal.Quotient.field I
  haveI : Module.Finite F L := finite_of_finite_type_of_isJacobsonRing F L
  let e : F ≃ₐ[F] L := AlgEquiv.ofBijective (Algebra.ofId F L)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f : W.CoordinateRing →ₐ[F] F := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F I)
  let x := f (algebraMap F[X] W.CoordinateRing X)
  let y := f (mk W Y)
  have he : (f : W.CoordinateRing →+* F).comp (AdjoinRoot.of W.polynomial) = evalRingHom x := by
    ext u
    · change f (algebraMap F W.CoordinateRing u) = (C u).eval x
      simpa using f.commutes u
    · change x = X.eval x
      rw [eval_X]
  have hEq : W.Equation x y := by
    rw [Affine.Equation, ← eval₂_evalRingHom, ← he]
    change W.polynomial.eval₂ ((f : W.CoordinateRing →+* F).comp (AdjoinRoot.of W.polynomial))
      ((f : W.CoordinateRing →+* F) (AdjoinRoot.root _)) = 0
    rw [← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  have h := Affine.equation_iff_nonsingular.mp hEq
  refine ⟨x, y, h, ?_⟩
  have hker : RingHom.ker f.toRingHom = I := by
    ext z
    change e.symm (Ideal.Quotient.mk I z) = 0 ↔ z ∈ I
    rw [← map_zero e.symm, e.symm.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hle : XYIdeal W x (C y) ≤ I := by
    rw [← hker, XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    constructor
    · change f (XClass W x) = 0
      rw [XClass, map_sub C, map_sub (Affine.CoordinateRing.mk W), map_sub f]
      change x - f (algebraMap F W.CoordinateRing x) = 0
      rw [f.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    · change f (YClass W (C y)) = 0
      rw [YClass, map_sub (Affine.CoordinateRing.mk W), map_sub f]
      change y - f (algebraMap F W.CoordinateRing y) = 0
      rw [f.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  letI : (XYIdeal W x (C y)).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _
      ((quotientXYIdealEquiv hEq).toRingEquiv.toMulEquiv.isField (Field.toIsField F))
  exact (Ideal.IsMaximal.eq_of_le (I := XYIdeal W x (C y)) inferInstance ‹I.IsMaximal›.ne_top hle).symm


private theorem coeIdeal_isUnit_of_maximal_isUnit {A K : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    (hMax : ∀ M : Ideal A, M.IsMaximal → IsUnit (M : FractionalIdeal A⁰ K))
    (I : Ideal A) (hI : I ≠ ⊥) : IsUnit (I : FractionalIdeal A⁰ K) := by
  induction I using (wellFounded_gt : WellFounded ((· > ·) : Ideal A → Ideal A → Prop)).induction with
  | h I ih =>
    by_cases htop : I = ⊤
    · simp [htop]
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I htop
    have hunit := hMax M hM
    have hmul := (FractionalIdeal.mul_inv_cancel_iff_isUnit K).mpr hunit
    have hle : (M : FractionalIdeal A⁰ K)⁻¹ * I ≤ 1 := by
      calc
        _ ≤ (M : FractionalIdeal A⁰ K)⁻¹ * M := by
          gcongr
        _ = 1 := (mul_comm _ _).trans hmul
    obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
    have heq : M * J = I := by
      apply FractionalIdeal.coeIdeal_injective (K := K)
      change ((M * J : Ideal A) : FractionalIdeal A⁰ K) = I
      rw [FractionalIdeal.coeIdeal_mul, hJ, ← mul_assoc, hmul, one_mul]
    have hIJ : I ≤ J := by
      rw [← heq]
      exact Ideal.mul_le_right
    have hlt : I < J := lt_of_le_of_ne hIJ (fun hi => by
      rw [← hi] at heq
      obtain ⟨a, ha, hact⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul
        M I (IsNoetherian.noetherian I) (by rw [Ideal.smul_eq_mul, heq])
      obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have h1 : a = 1 := mul_right_cancel₀ hz0 ((hact z hz).trans (one_mul z).symm)
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (h1 ▸ ha)))
    have hJ0 : J ≠ ⊥ := fun h => hI (bot_unique (h ▸ hIJ))
    rw [← heq, FractionalIdeal.coeIdeal_mul]
    exact hunit.mul (ih J hlt hJ0)

private theorem coordinateRing_isDedekind {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F}
    [W.IsElliptic] : IsDedekindDomain W.CoordinateRing := by
  apply (isDedekindDomain_iff_mul_inv_cancel (K := W.FunctionField)).mpr
  intro I hI
  apply (FractionalIdeal.mul_inv_cancel_iff_isUnit W.FunctionField).mpr
  obtain ⟨a, J, ha, rfl⟩ := FractionalIdeal.exists_eq_spanSingleton_mul I
  have hJ : J ≠ ⊥ := FractionalIdeal.coeIdeal_ne_zero.mp (right_ne_zero_of_mul hI)
  apply IsUnit.mul
  · apply isUnit_iff_exists_inv.mpr
    refine ⟨FractionalIdeal.spanSingleton _ (algebraMap _ _ a), ?_⟩
    rw [FractionalIdeal.spanSingleton_mul_spanSingleton,
      inv_mul_cancel₀ (by simpa using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne ha),
      FractionalIdeal.spanSingleton_one]
  · apply coeIdeal_isUnit_of_maximal_isUnit (fun M hM => ?_) J hJ
    letI := hM
    obtain ⟨x, y, h, rfl⟩ := maximal_is_XYIdeal M
    exact ⟨XYIdeal' h, XYIdeal'_eq h⟩

end MaxIdeal

section Eigenpair



private theorem exists_common_eigenvector {F V : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    {f g : Module.End F V} (h : Commute f g) :
    ∃ (a b : F) (v : V), v ≠ 0 ∧ f v = a • v ∧ g v = b • v := by
  obtain ⟨a, ha⟩ := f.exists_eigenvalue
  let S := f.eigenspace a
  haveI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr ha
  have hg (v : V) (hv : v ∈ S) : g v ∈ S := by
    apply Module.End.mem_eigenspace_iff.mpr
    have hfg : f (g v) = g (f v) := LinearMap.congr_fun h.eq v
    rw [hfg, Module.End.mem_eigenspace_iff.mp hv, map_smul]
  let gS : Module.End F S := g.restrict hg
  obtain ⟨b, hb⟩ := gS.exists_eigenvalue
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  refine ⟨a, b, v, ?_, Module.End.mem_eigenspace_iff.mp v.property, ?_⟩
  · exact fun he => hv0 (Subtype.ext he)
  · exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)

end Eigenpair

section InfinityValuation

open scoped WithZero nonZeroDivisors

variable {F : Type*} [Field F] {W : Affine F}

private theorem norm_degree_add_le_max (f g : W.CoordinateRing) :
    (Algebra.norm F[X] (f + g)).degree ≤
      max (Algebra.norm F[X] f).degree (Algebra.norm F[X] g).degree := by
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  obtain ⟨r, s, rfl⟩ := exists_smul_basis_eq g
  rw [show p • (1 : W.CoordinateRing) + q • mk W Y + (r • 1 + s • mk W Y) =
      (p + r) • 1 + (q + s) • mk W Y by simp only [add_smul]; ac_rfl]
  simp only [degree_norm_smul_basis]
  refine max_le ?_ ?_
  · apply (nsmul_le_nsmul_right (degree_add_le p r) 2).trans
    rcases le_total p.degree r.degree with h | h
    · rw [max_eq_right h]
      exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (le_max_left _ _).trans (le_max_left _ _)
  · apply (add_le_add_left (nsmul_le_nsmul_right (degree_add_le q s) 2) _).trans
    rcases le_total q.degree s.degree with h | h
    · rw [max_eq_right h]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · rw [max_eq_left h]
      exact (le_max_right _ _).trans (le_max_left _ _)

private noncomputable def coordValFun (f : W.CoordinateRing) : ℤᵐ⁰ :=
  if f = 0 then 0 else WithZero.exp ((Algebra.norm F[X] f).natDegree : ℤ)

private noncomputable def coordInfinityVal (W : Affine F) : Valuation W.CoordinateRing ℤᵐ⁰ where
  toFun := coordValFun
  map_zero' := by simp [coordValFun]
  map_one' := by simp [coordValFun]
  map_mul' f g := by
    letI : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
    by_cases hf : f = 0
    · simp [hf, coordValFun]
    by_cases hg : g = 0
    · simp [hg, coordValFun]
    simp only [coordValFun, if_neg hf, if_neg hg, if_neg (mul_ne_zero hf hg), map_mul]
    rw [natDegree_mul ((Algebra.norm_ne_zero_iff (R := F[X])).mpr hf)
      ((Algebra.norm_ne_zero_iff (R := F[X])).mpr hg), Nat.cast_add, WithZero.exp_add]
  map_add_le_max' f g := by
    by_cases hf : f = 0
    · simp [hf]
    by_cases hg : g = 0
    · simp [hg]
    by_cases hfg : f + g = 0
    · simp [hfg, coordValFun]
    simp only [coordValFun, if_neg hf, if_neg hg, if_neg hfg, le_max_iff, WithZero.exp_le_exp,
      Int.ofNat_le]
    rcases le_max_iff.mp (norm_degree_add_le_max f g) with h | h
    · exact Or.inl (natDegree_le_natDegree h)
    · exact Or.inr (natDegree_le_natDegree h)

private noncomputable def functionInfinityVal (W : Affine F) : Valuation W.FunctionField ℤᵐ⁰ :=
  (coordInfinityVal W).extendToLocalization (S := W.CoordinateRing⁰) (fun f hf => by
    change coordValFun f ≠ 0
    simp [coordValFun, mem_nonZeroDivisors_iff_ne_zero.mp hf]) W.FunctionField

end InfinityValuation

section PointValuation

open scoped WithZero nonZeroDivisors

variable {F : Type*} [Field F] {W : Affine F}

private theorem functionInfinityVal_map (f : W.CoordinateRing) :
    functionInfinityVal W (algebraMap W.CoordinateRing W.FunctionField f) =
      coordValFun f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ f

private theorem functionInfinityVal_X :
    functionInfinityVal W (ffX W) = WithZero.exp (2 : ℤ) := by
  have h : algebraMap W.CoordinateRing W.FunctionField (XClass W 0) = ffX W := by
    rw [XClass, map_zero, sub_zero]
    exact (IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField X).symm
  rw [← h, functionInfinityVal_map]
  rw [show coordValFun (XClass W 0) = WithZero.exp (poleDegree (XClass W 0) : ℤ) by
    simp [coordValFun, poleDegree, XClass_ne_zero], poleDegree_XClass]
  rfl

private theorem functionInfinityVal_Y :
    functionInfinityVal W (ffY W) = WithZero.exp (3 : ℤ) := by
  have h : YClass W 0 = mk W (Y : F[X][Y]) := by simp [YClass]
  change functionInfinityVal W (algebraMap W.CoordinateRing W.FunctionField (mk W Y)) = _
  rw [← h, functionInfinityVal_map]
  rw [show coordValFun (YClass W 0) = WithZero.exp (poleDegree (YClass W 0) : ℤ) by
    simp [coordValFun, poleDegree, YClass_ne_zero]]
  rw [poleDegree_YClass _ (by simp)]
  rfl

private theorem functionInfinityVal_const_le (c : F) :
    functionInfinityVal W (algebraMap F W.FunctionField c) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing, functionInfinityVal_map]
  by_cases hc : c = 0
  · simp [hc, coordValFun]
  · have hne := (algebraMap F W.CoordinateRing).injective.ne hc
    rw [map_zero] at hne
    simp only [coordValFun, if_neg hne]
    rw [IsScalarTower.algebraMap_apply F F[X], Algebra.norm_algebraMap]
    simp

private theorem functionInfinityVal_exp_le {v : Valuation W.FunctionField ℤᵐ⁰}
    {f g : W.FunctionField} {i j : ℤ} (hf : v f ≤ WithZero.exp i)
    (hg : v g ≤ WithZero.exp j) :
    v (f * g) ≤ WithZero.exp (i + j) := by
  rw [map_mul, WithZero.exp_add]
  exact mul_le_mul' hf hg

private theorem translatedY_sub_mul_cube [DecidableEq F] {a b x y : F}
    (h : W.Equation a b) (h' : W.Equation x y) (hx : a ≠ x) :
    let A := 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b
    let B := 2 * b + W.a₁ * a + W.a₃
    let d := x - a
    let z := y - b
    (W.addY a x b (W.slope a x b y) - b) * d ^ 3 =
      -(A * d) * (z + W.a₁ * d) +
        B * ((3 * a + W.a₂) * d ^ 2 + A * d - B * z) := by
  dsimp only
  have h0 := (Affine.equation_iff _ _).mp h
  have h1 := (Affine.equation_iff _ _).mp h'
  have hx' : x - a ≠ 0 := sub_ne_zero.mpr hx.symm
  have hs : W.slope a x b y = (y - b) / (x - a) := by
    rw [Affine.slope_of_X_ne hx, ← neg_sub x a, ← neg_sub y b, neg_div_neg_eq]
  have hX := translatedX_sub_mul_sq h h' hx
  rw [show (a - x) ^ 2 = (x - a) ^ 2 by ring] at hX
  rw [translatedY_sub]
  calc
    _ = -(W.slope a x b y + W.a₁) * ((W.addX a x (W.slope a x b y) - a) * (x - a) ^ 2) *
          (x - a) - (2 * b + W.a₁ * a + W.a₃) * (x - a) ^ 3 := by ring
    _ = _ := by
      rw [hX, hs]
      have he : (y - b) / (x - a) * (x - a) = y - b := div_mul_cancel₀ _ hx'
      linear_combination (2 * b + W.a₁ * a + W.a₃) * (h1 - h0) -
        ((3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b) * (x - a) -
          (2 * b + W.a₁ * a + W.a₃) * (y - b)) * he

variable [W.IsElliptic] [IsAlgClosed F]

private theorem translateFF_XY (a b : F) (h : W.Nonsingular a b) :
    let L := W.FunctionField
    let c := algebraMap F L
    let U := W.baseChange L
    let s := U.slope (c a) (ffX W) (c b) (ffY W)
    translateFF (.some a b h) (ffX W) = U.addX (c a) (ffX W) s ∧
      translateFF (.some a b h) (ffY W) = U.addY (c a) (ffX W) (c b) s := by
  dsimp only
  have hx : algebraMap F W.FunctionField a ≠ ffX W := fun he =>
    ffX_transcendental W (he ▸ isAlgebraic_algebraMap (R := F) (A := W.FunctionField) a)
  have he := translateFF_generic (.some a b h)
  rw [add_comm, constantPoint_some, genericPoint] at he
  have hxy : ¬ (algebraMap F W.FunctionField a = ffX W ∧
      algebraMap F W.FunctionField b = (W.baseChange W.FunctionField).negY (ffX W) (ffY W)) :=
    fun hh => hx hh.1
  simp only [Affine.Point.add_def, Affine.Point.add, dif_neg hxy] at he
  exact Affine.Point.some.inj he

private theorem translateFF_coord_close (a b : F) (h : W.Nonsingular a b) :
    functionInfinityVal W (translateFF (.some a b h) (ffX W) -
      algebraMap F W.FunctionField a) < 1 ∧
    functionInfinityVal W (translateFF (.some a b h) (ffY W) -
      algebraMap F W.FunctionField b) < 1 := by
  let L := W.FunctionField
  let c := algebraMap F L
  let U := W.baseChange L
  let v := functionInfinityVal W
  let x := ffX W
  let y := ffY W
  let d := x - c a
  let z := y - c b
  let A := c (3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b)
  let B := c (2 * b + W.a₁ * a + W.a₃)
  let C' := c (3 * a + W.a₂)
  let s := U.slope (c a) x (c b) y
  let X' := U.addX (c a) x s - c a
  let Y' := U.addY (c a) x (c b) s - c b
  have hvX : v x = WithZero.exp (2 : ℤ) := functionInfinityVal_X
  have hvY : v y = WithZero.exp (3 : ℤ) := functionInfinityVal_Y
  have hc (u : F) : v (c u) ≤ WithZero.exp (0 : ℤ) :=
    functionInfinityVal_const_le u
  have h_two : v (c a) < v x := by rw [hvX]; exact (hc a).trans_lt (by decide)
  have h_three : v (c b) < v y := by rw [hvY]; exact (hc b).trans_lt (by decide)
  have hd : v d = WithZero.exp (2 : ℤ) := by
    calc
      _ = v x := by
        rw [show d = x + -(c a) by rfl]
        exact v.map_add_eq_of_lt_left (by rwa [v.map_neg])
      _ = _ := hvX
  have hz : v z = WithZero.exp (3 : ℤ) := by
    calc
      _ = v y := by
        rw [show z = y + -(c b) by rfl]
        exact v.map_add_eq_of_lt_left (by rwa [v.map_neg])
      _ = _ := hvY
  have ha : v A ≤ WithZero.exp (0 : ℤ) := hc _
  have hb : v B ≤ WithZero.exp (0 : ℤ) := hc _
  have hc' : v C' ≤ WithZero.exp (0 : ℤ) := hc _
  have ha₁ : v (c W.a₁) ≤ WithZero.exp (0 : ℤ) := hc _
  have hAD : v (A * d) ≤ WithZero.exp (2 : ℤ) :=
    functionInfinityVal_exp_le ha hd.le
  have hBZ : v (B * z) ≤ WithZero.exp (3 : ℤ) :=
    functionInfinityVal_exp_le hb hz.le
  have hDpow (k : ℕ) : v (d ^ k) = WithZero.exp ((k : ℤ) * 2) := by
    rw [map_pow, hd, ← WithZero.exp_nsmul]
    congr 1
  have hXd : v (A * d - B * z) ≤ WithZero.exp (3 : ℤ) :=
    v.map_sub_le (hAD.trans (by decide)) hBZ
  have hYd :
      v (-(A * d) * (z + c W.a₁ * d) + B * (C' * d ^ 2 + A * d - B * z)) ≤
        WithZero.exp (5 : ℤ) := by
    have h1 : v (z + c W.a₁ * d) ≤ WithZero.exp (3 : ℤ) :=
      v.map_add_le hz.le ((functionInfinityVal_exp_le ha₁ hd.le).trans (by decide))
    have h2 : v (C' * d ^ 2) ≤ WithZero.exp (4 : ℤ) :=
      functionInfinityVal_exp_le hc' (hDpow 2).le
    have h3 : v (C' * d ^ 2 + A * d - B * z) ≤ WithZero.exp (4 : ℤ) :=
      v.map_sub_le (v.map_add_le h2 (hAD.trans (by decide))) (hBZ.trans (by decide))
    exact v.map_add_le (functionInfinityVal_exp_le (f := -(A * d)) (by simpa only [v.map_neg] using hAD) h1)
      ((functionInfinityVal_exp_le hb h3).trans (by decide))
  have hx' : c a ≠ x := fun e => h_two.ne (congrArg v e)
  have hEq : U.Equation (c a) (c b) :=
    (W.map_equation (algebraMap F L).injective a b).mpr h.1
  have hX : X' * d ^ 2 = A * d - B * z := by
    have hh := translatedX_sub_mul_sq hEq (ff_equation W) hx'
    rw [show (c a - x) ^ 2 = d ^ 2 by dsimp [d]; ring] at hh
    simpa [X', A, B, U, c, s, d, z, map_add, map_sub, map_mul, map_pow, map_ofNat] using hh
  have hY : Y' * d ^ 3 = -(A * d) * (z + c W.a₁ * d) +
        B * (C' * d ^ 2 + A * d - B * z) := by
    have hh := translatedY_sub_mul_cube hEq (ff_equation W) hx'
    simpa [Y', A, B, C', U, c, s, d, z, map_add, map_sub, map_mul, map_pow, map_ofNat] using hh
  rw [← hX, map_mul, hDpow] at hXd
  rw [← hY, map_mul, hDpow] at hYd
  obtain ⟨hTX, hTY⟩ := translateFF_XY a b h
  rw [hTX, hTY]
  change v X' < 1 ∧ v Y' < 1
  constructor
  · rw [← mul_lt_mul_iff_left₀ (WithZero.exp_pos (a := (2 : ℤ) * 2)), one_mul]
    exact hXd.trans_lt (by decide)
  · rw [← mul_lt_mul_iff_left₀ (WithZero.exp_pos (a := (3 : ℤ) * 2)), one_mul]
    exact hYd.trans_lt (by decide)

end PointValuation

section AffinePointValuation

open scoped WithZero nonZeroDivisors

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private noncomputable def pointVal (P : W.Point) : Valuation W.FunctionField ℤᵐ⁰ :=
  (functionInfinityVal W).comap (translateFF P).toRingHom

@[simp] private theorem pointVal_zero :
    pointVal (0 : W.Point) = functionInfinityVal W := by
  ext f
  simp [pointVal, Valuation.comap_apply, translateFF_zero]

private theorem pointVal_translate (P Q : W.Point) (f : W.FunctionField) :
    pointVal P (translateFF Q f) = pointVal (P + Q) f := by
  change functionInfinityVal W (translateFF P (translateFF Q f)) = _
  simp [pointVal, Valuation.comap_apply, translateFF_add]

private theorem pointVal_const_le (P : W.Point) (a : F) :
    pointVal P (algebraMap F W.FunctionField a) ≤ 1 := by
  change functionInfinityVal W (translateFF P (algebraMap F W.FunctionField a)) ≤ 1
  rw [AlgHom.commutes]
  exact functionInfinityVal_const_le a

private theorem pointVal_affine_le (a b : F) (h : W.Nonsingular a b)
    (f : W.CoordinateRing) :
    pointVal (.some a b h) (algebraMap W.CoordinateRing W.FunctionField f) ≤ 1 := by
  let v := pointVal (.some a b h)
  let B := v.valuationSubring.toSubring
  let j := algebraMap W.CoordinateRing W.FunctionField
  let c := algebraMap F W.FunctionField
  have hc (u : F) : c u ∈ B := pointVal_const_le _ _
  have hxy := translateFF_coord_close a b h
  have hsmall : v (ffX W - c a) < 1 ∧ v (ffY W - c b) < 1 := by
    simpa only [v, c, pointVal, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, AlgHom.commutes] using hxy
  have hx : ffX W ∈ B := by
    change v (ffX W) ≤ 1
    rw [← sub_add_cancel (ffX W) (c a)]
    exact v.map_add_le hsmall.1.le (hc a)
  have hy : ffY W ∈ B := by
    change v (ffY W) ≤ 1
    rw [← sub_add_cancel (ffY W) (c b)]
    exact v.map_add_le hsmall.2.le (hc b)
  have hpoly (p : F[X]) : algebraMap F[X] W.FunctionField p ∈ B := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
    | monomial n r =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      change algebraMap F[X] W.FunctionField (algebraMap F F[X] r) *
        ffX W ^ n ∈ B
      rw [← IsScalarTower.algebraMap_apply F F[X] W.FunctionField r]
      exact B.mul_mem (hc r) (B.pow_mem hx _)
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  change j (p • (1 : W.CoordinateRing) + q • mk W Y) ∈ B
  simp only [Algebra.smul_def, map_add, map_mul, map_one, mul_one, j,
    ← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField]
  exact B.add_mem (hpoly p) (B.mul_mem (hpoly q) hy)

private theorem pointVal_affine_lt (a b : F) (h : W.Nonsingular a b)
    (f : W.CoordinateRing) :
    pointVal (.some a b h) (algebraMap W.CoordinateRing W.FunctionField f) < 1 ↔
      f ∈ XYIdeal W a (C b) := by
  let j := algebraMap W.CoordinateRing W.FunctionField
  let v := pointVal (.some a b h)
  let I : Ideal W.CoordinateRing :=
    { carrier := {g | v (j g) < 1}
      zero_mem' := by simp
      add_mem' := fun {g k} hg hk => by
        change v (j (g + k)) < 1
        rw [map_add]
        exact v.map_add_lt hg hk
      smul_mem' := fun g k hk => by
        change v (j (g * k)) < 1
        rw [map_mul, map_mul]
        calc
          _ ≤ 1 * v (j k) := mul_le_mul' (pointVal_affine_le a b h g) le_rfl
          _ < 1 := by simpa using hk }
  have hI : I ≠ ⊤ := by
    intro he
    have hh : (1 : W.CoordinateRing) ∈ I := (Ideal.eq_top_iff_one I).mp he
    change v (j 1) < 1 at hh
    simpa using hh
  have hxy := translateFF_coord_close a b h
  have hX : j (XClass W a) = ffX W - algebraMap F W.FunctionField a := by
    change j (algebraMap F[X] W.CoordinateRing (X - C a)) = _
    rw [← IsScalarTower.algebraMap_apply F[X] W.CoordinateRing W.FunctionField, map_sub]
    congr 1
  have hY : j (YClass W (C b)) = ffY W - algebraMap F W.FunctionField b := by
    change j (mk W (Y - C (C b))) = _
    rw [map_sub, map_sub]
    congr 1
  have hle : XYIdeal W a (C b) ≤ I := by
    rw [XYIdeal, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    change v (j (XClass W a)) < 1 ∧ v (j (YClass W (C b))) < 1
    rw [hX, hY]
    simpa only [v, pointVal, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, AlgHom.commutes] using hxy
  letI : (XYIdeal W a (C b)).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _
      ((quotientXYIdealEquiv h.1).toRingEquiv.toMulEquiv.isField (Field.toIsField F))
  have he := Ideal.IsMaximal.eq_of_le (I := XYIdeal W a (C b)) inferInstance hI hle
  change f ∈ I ↔ _
  rw [he]

private theorem functionInfinityVal_surjective :
    Function.Surjective (functionInfinityVal W) := by
  let v := functionInfinityVal W
  intro z
  obtain rfl | hz := eq_or_ne z 0
  · exact ⟨0, map_zero _⟩
  let t := ffX W / ffY W
  have ht : v t = WithZero.exp (-1 : ℤ) := by
    rw [show t = ffX W / ffY W by rfl, map_div₀, functionInfinityVal_X, functionInfinityVal_Y,
      ← WithZero.exp_sub]
    rfl
  refine ⟨t ^ (-WithZero.log z), ?_⟩
  rw [map_zpow₀, ht, ← WithZero.exp_zsmul]
  simpa using WithZero.exp_log hz

private theorem valuation_eq_of_equiv_of_surj {L : Type*} [Field L]
    {v w : Valuation L ℤᵐ⁰} (h : v.IsEquiv w)
    (hv : Function.Surjective v) (hw : Function.Surjective w) : v = w := by
  obtain ⟨x, hx⟩ := hv (WithZero.exp (-1 : ℤ))
  obtain ⟨y, hy⟩ := hw (WithZero.exp (-1 : ℤ))
  have hlt : WithZero.exp (-1 : ℤ) < (1 : ℤᵐ⁰) := by decide
  have hsmall (z : ℤᵐ⁰) (hz : z < 1) : z ≤ WithZero.exp (-1 : ℤ) := by
    apply (WithZero.lt_mul_exp_iff_le (y := WithZero.exp (-1 : ℤ)) WithZero.exp_ne_zero).mp
    rw [← WithZero.exp_add]
    exact hz
  have hwy := hsmall _ ((h.lt_one_iff_lt_one).mp (hx ▸ hlt))
  have hvx := hsmall _ ((h.lt_one_iff_lt_one).mpr (hy ▸ hlt))
  have hxe : w x = WithZero.exp (-1 : ℤ) := by
    apply le_antisymm hwy
    rw [← hy]
    apply (h y x).mp
    rwa [hx]
  ext f
  by_cases hf : f = 0
  · simp [hf]
  let j := -WithZero.log (v f)
  have hpow : v (x ^ j) = v f := by
    rw [map_zpow₀, hx, ← WithZero.exp_zsmul]
    simpa [j] using WithZero.exp_log (v.ne_zero_iff.mpr hf)
  have hwf : w (x ^ j) = w f := (h.eq_iff).mp hpow
  rw [← hpow, ← hwf, map_zpow₀, map_zpow₀, hx, hxe]

private theorem pointIdeal_maximal (a b : F) (h : W.Nonsingular a b) :
    (XYIdeal W a (C b)).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    ((quotientXYIdealEquiv h.1).toRingEquiv.toMulEquiv.isField (Field.toIsField F))

private noncomputable def pointHeight (a b : F) (h : W.Nonsingular a b) :
    IsDedekindDomain.HeightOneSpectrum W.CoordinateRing where
  asIdeal := XYIdeal W a (C b)
  isPrime := (pointIdeal_maximal a b h).isPrime
  ne_bot := fun he => by
    have hm : XClass W a ∈ XYIdeal W a (C b) := Ideal.subset_span (by simp)
    exact XClass_ne_zero a (by simpa [he] using hm)

private theorem pointVal_eq_adic (a b : F) (h : W.Nonsingular a b) :
    letI : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekind
    pointVal (.some a b h) = (pointHeight a b h).valuation W.FunctionField := by
  letI : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekind
  let v := pointVal (.some a b h)
  let J := pointHeight a b h
  let w := J.valuation W.FunctionField
  let j := algebraMap W.CoordinateRing W.FunctionField
  have hv : Function.Surjective v :=
    functionInfinityVal_surjective.comp (translationEquiv (.some a b h)).surjective
  apply valuation_eq_of_equiv_of_surj _ hv (J.valuation_surjective _)
  rw [Valuation.isEquiv_iff_valuationSubring]
  symm
  apply ValuationSubring.eq_of_le_of_ne_top
  · intro f hf
    change w f ≤ 1 at hf
    change v f ≤ 1
    obtain ⟨r, s, he⟩ := J.exists_primeCompl_mul_eq_of_integer f hf
    have hs : v (j s) = 1 := by
      apply le_antisymm (pointVal_affine_le a b h s)
      exact le_of_not_gt (fun hs => s.property ((pointVal_affine_lt a b h s).mp hs))
    change v (algebraMap W.CoordinateRing W.FunctionField s) = 1 at hs
    simpa only [map_mul, hs, mul_one] using
      (congrArg v he).trans_le (pointVal_affine_le a b h r)
  · intro he
    obtain ⟨f, hf⟩ := hv (WithZero.exp (1 : ℤ))
    have ht : f ∈ v.valuationSubring := by rw [he]; trivial
    change v f ≤ 1 at ht
    rw [hf] at ht
    exact (by decide : ¬ WithZero.exp (1 : ℤ) ≤ (1 : ℤᵐ⁰)) ht

private theorem function_regular_coord (f : W.FunctionField)
    (hf : ∀ P : W.Point, P ≠ 0 → pointVal P f ≤ 1) :
    ∃ g : W.CoordinateRing, algebraMap W.CoordinateRing W.FunctionField g = f := by
  letI : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekind
  apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro J
  letI : J.asIdeal.IsMaximal := J.isMaximal
  obtain ⟨a, b, h, hh⟩ := maximal_is_XYIdeal J.asIdeal
  have hJ : J = pointHeight a b h := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    exact hh
  rw [hJ, ← pointVal_eq_adic a b h]
  exact hf (.some a b h) (Affine.Point.some_ne_zero h)

end AffinePointValuation

-- ThetaBase
section ThetaFunctions

open scoped WithZero nonZeroDivisors

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private noncomputable abbrev intoFF : W.CoordinateRing →+* W.FunctionField :=
  algebraMap W.CoordinateRing W.FunctionField

private theorem poleDegree_zero_constant {f : W.CoordinateRing} (hf : f ≠ 0)
    (hd : poleDegree f = 0) : ∃ c : F, f = algebraMap F W.CoordinateRing c := by
  letI : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
  have hd' : (Algebra.norm F[X] f).degree = 0 := by
    rw [degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr hf)]
    exact_mod_cast hd
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [degree_norm_smul_basis] at hd'
  have hq : q = 0 := by
    by_contra hq
    have hle := le_max_right (2 • p.degree) (2 • q.degree + 3)
    rw [hd', degree_eq_natDegree hq, two_nsmul] at hle
    change ((q.natDegree : WithBot ℕ) + q.natDegree + (↑(3 : ℕ) : WithBot ℕ)) ≤
      (↑(0 : ℕ) : WithBot ℕ) at hle
    have hle' : q.natDegree + q.natDegree + 3 ≤ 0 := by exact_mod_cast hle
    omega
  have hp : p.degree ≤ 0 := by
    by_cases hp : p = 0
    · simp [hp]
    · have hle := le_max_left (2 • p.degree) (2 • q.degree + 3)
      rw [hd', degree_eq_natDegree hp, two_nsmul] at hle
      change (p.natDegree : WithBot ℕ) + p.natDegree ≤ (↑(0 : ℕ) : WithBot ℕ) at hle
      have hle' : p.natDegree + p.natDegree ≤ 0 := by exact_mod_cast hle
      rw [degree_eq_natDegree hp]
      have hz : p.natDegree = 0 := by omega
      simp [hz]
  refine ⟨p.coeff 0, ?_⟩
  rw [hq, zero_smul, add_zero, Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply F F[X]]
  exact congrArg (algebraMap F[X] W.CoordinateRing) (eq_C_of_degree_le_zero hp)

private theorem functionInfinityVal_map_nonzero {f : W.CoordinateRing} (hf : f ≠ 0) :
    functionInfinityVal W (intoFF f) = WithZero.exp (poleDegree f : ℤ) := by
  rw [functionInfinityVal_map]
  simp [coordValFun, hf, poleDegree]

private theorem constant_of_pointVal_le_one {f : W.FunctionField} (hf : f ≠ 0)
    (h : ∀ R : W.Point, pointVal R f ≤ 1) :
    ∃ c : F, c ≠ 0 ∧ f = algebraMap F W.FunctionField c := by
  obtain ⟨g, rfl⟩ := function_regular_coord f (fun R _ => h R)
  have hg : g ≠ 0 := by
    intro hg
    exact hf (by rw [hg, map_zero])
  have h0 := h 0
  rw [pointVal_zero, functionInfinityVal_map_nonzero hg, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at h0
  obtain ⟨c, hc⟩ := poleDegree_zero_constant hg (by omega)
  refine ⟨c, ?_, ?_⟩
  · intro he
    exact hg (by rw [hc, he, map_zero])
  · rw [hc, ← IsScalarTower.algebraMap_apply]

private theorem pointVal_const (R : W.Point) {c : F} (hc : c ≠ 0) :
    pointVal R (algebraMap F W.FunctionField c) = 1 := by
  apply le_antisymm (pointVal_const_le _ _)
  have h := pointVal_const_le (W := W) R c⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀] at h
  · exact h
  · exact (pointVal R).pos_iff.mpr (by simpa only [map_zero] using (algebraMap F W.FunctionField).injective.ne hc)

private theorem pointIdeal_maximal_of_ne_zero {P : W.Point} (hP : P ≠ 0) :
    (pointIdeal P).IsMaximal := by
  cases P with
  | zero => exact (hP rfl).elim
  | some a b h => exact pointIdeal_maximal a b h

private theorem pointIdeal_ne_of_ne {P Q : W.Point} (hQ : Q ≠ 0) (hPQ : P ≠ Q) :
    pointIdeal P ≠ pointIdeal Q := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some a b h =>
    intro he
    apply hPQ
    apply (pointIdeal_le_ker_iff h P).mp
    rw [he]
    exact (pointIdeal_le_ker_iff h (.some a b h)).mpr rfl

private theorem pointVal_miller_affine {P : W.Point} {n : ℕ} {f : W.CoordinateRing}
    (hf : f ≠ 0) (hspan : Ideal.span {f} = pointIdeal P ^ n)
    (a b : F) (h : W.Nonsingular a b) :
    pointVal (.some a b h) (intoFF f) =
      WithZero.exp (if P = .some a b h then -(n : ℤ) else 0) := by
  letI : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekind
  let J := pointHeight a b h
  rw [pointVal_eq_adic a b h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  by_cases hp : P = .some a b h
  · rw [if_pos hp, J.intValuation_eq_exp_neg_multiplicity hf, hspan, hp]
    change WithZero.exp (-(multiplicity J.asIdeal (J.asIdeal ^ n) : ℤ)) = _
    rw [multiplicity_pow_self_of_prime J.prime]
  · rw [if_neg hp, WithZero.exp_zero]
    apply J.intValuation_eq_one_iff.mpr
    intro hmem
    have hle : pointIdeal P ^ n ≤ J.asIdeal := by
      rw [← hspan, Ideal.span_singleton_le_iff_mem]
      exact hmem
    have hle' : pointIdeal P ≤ J.asIdeal := by
      intro g hg
      exact J.isPrime.mem_of_pow_mem _ (hle (Ideal.pow_mem_pow hg n))
    have hker : J.asIdeal ≤ RingHom.ker (evalAt h) :=
      (pointIdeal_le_ker_iff h (.some a b h)).mpr rfl
    exact hp ((pointIdeal_le_ker_iff h P).mp (hle'.trans hker))

private noncomputable def poleAllowance (n : ℕ) (P : W.Point) : ℤ :=
  if P = 0 then n else 0

private theorem pointVal_miller {P : W.Point} {n : ℕ} {f : W.CoordinateRing}
    (hP : P ≠ 0) (hf : f ≠ 0) (hspan : Ideal.span {f} = pointIdeal P ^ n)
    (hd : poleDegree f = n) (R : W.Point) :
    pointVal R (intoFF f) =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)) := by
  cases R with
  | zero =>
    rw [← Affine.Point.zero_def, pointVal_zero, functionInfinityVal_map_nonzero hf, hd]
    simp [poleAllowance, hP]
  | some a b h =>
    rw [pointVal_miller_affine hf hspan]
    simp only [poleAllowance, Affine.Point.some_ne_zero, if_neg, sub_eq_zero]
    by_cases hp : P = Affine.Point.some a b h
    · simp [hp]
    · simp [hp, Ne.symm hp]

private theorem pointVal_eval {a b : F} (h : W.Nonsingular a b)
    (f : W.CoordinateRing) :
    pointVal (.some a b h) (intoFF f - algebraMap F W.FunctionField (evalAt h f)) < 1 := by
  let c := evalAt h f
  have hker : RingHom.ker (evalAt h) = XYIdeal W a (C b) := by
    apply (Ideal.IsMaximal.eq_of_le (I := XYIdeal W a (C b))
      (pointIdeal_maximal a b h) (RingHom.ker_ne_top _)
      ((pointIdeal_le_ker_iff h (.some a b h)).mpr rfl)).symm
  rw [IsScalarTower.algebraMap_apply F W.CoordinateRing W.FunctionField c, ← map_sub]
  apply (pointVal_affine_lt a b h _).mpr
  rw [← hker, RingHom.mem_ker, map_sub]
  have hc (u : F) : evalAt h (algebraMap F W.CoordinateRing u) = u := by
    change AdjoinRoot.evalEval h.1 (AdjoinRoot.mk _ (C (C u))) = u
    rw [AdjoinRoot.evalEval_mk h.1, evalEval_C, eval_C]
  simp [hc, c]

private theorem pointVal_translate_eval {a b : F} (h : W.Nonsingular a b)
    (R : W.Point) (f : W.CoordinateRing) :
    pointVal R (translateFF (.some a b h - R) (intoFF f) -
      algebraMap F W.FunctionField (evalAt h f)) < 1 := by
  rw [← AlgHom.commutes (translateFF (.some a b h - R)), ← map_sub, pointVal_translate]
  rw [show R + (Affine.Point.some a b h - R) = .some a b h by abel]
  exact pointVal_eval h f

private theorem zero_coords_bound {ι : Type*} [Fintype ι]
    (P : ι → W.Point) (hP : Function.Injective P) (h0 : ∀ i, P i ≠ 0)
    {f : W.CoordinateRing} (hf : f ≠ 0)
    (hvan : ∀ i, pointVal (P i) (intoFF f) < 1) :
    Fintype.card ι ≤ poleDegree f := by
  let I := Ideal.span {f}
  let J := fun i => pointIdeal (P i)
  have hmax (i : ι) : (J i).IsMaximal := pointIdeal_maximal_of_ne_zero (h0 i)
  have hcop : Pairwise (fun i j => IsCoprime (J i) (J j)) := by
    intro i j hij
    letI := hmax i
    letI := hmax j
    exact Ideal.isCoprime_of_isMaximal (pointIdeal_ne_of_ne (h0 j) (hP.ne hij))
  have hle (i : ι) : I ≤ J i := by
    rw [Ideal.span_singleton_le_iff_mem]
    have hi := hvan i
    unfold J
    generalize he : P i = Q at hi ⊢
    cases Q with
    | zero => exact (h0 i he).elim
    | some a b h => exact (pointVal_affine_lt a b h f).mp hi
  let l : W.CoordinateRing →ₗ[F] ∀ i, W.CoordinateRing ⧸ J i :=
    LinearMap.pi fun i => (J i).mkQ.restrictScalars F
  have hsurj : Function.Surjective l := by
    intro x
    obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop x
    exact ⟨r, funext hr⟩
  let l' : (W.CoordinateRing ⧸ I) →ₗ[F] ∀ i, W.CoordinateRing ⧸ J i :=
    (I.restrictScalars F).liftQ l (fun x hx => by
      apply LinearMap.mem_ker.mpr
      funext i
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle i hx))
  have hsurj' : Function.Surjective l' := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨Ideal.Quotient.mk I x, rfl⟩
  have hequiv (i : ι) : Nonempty ((W.CoordinateRing ⧸ J i) ≃ₗ[F] F) := by
    have hi := h0 i
    unfold J
    generalize he : P i = Q
    cases Q with
    | zero => exact (hi he).elim
    | some a b h =>
      exact ⟨(quotientXYIdealEquiv h.1).toLinearEquiv⟩
  haveI (i : ι) : Module.Finite F (W.CoordinateRing ⧸ J i) :=
    Module.Finite.of_injective (hequiv i).some.toLinearMap (hequiv i).some.injective
  have hfin (i : ι) : Module.finrank F (W.CoordinateRing ⧸ J i) = 1 :=
    (hequiv i).some.finrank_eq.trans (Module.finrank_self F)
  let b := Affine.CoordinateRing.basis W
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hf
  haveI (i : Fin 2) : Module.Finite F (F[X] ⧸ Ideal.span {I.smithCoeffs b hI i}) :=
    (AdjoinRoot.powerBasis (I.smithCoeffs_ne_zero b hI i)).finite
  haveI : Module.Finite F (W.CoordinateRing ⧸ I) :=
    Module.Finite.of_injective ((I.quotientEquivPiSpan b hI).restrictScalars F).toLinearMap
      ((I.quotientEquivPiSpan b hI).restrictScalars F).injective
  have hh := LinearMap.finrank_le_finrank_of_surjective hsurj'
  rw [Module.finrank_pi_fintype, finrank_quotient_span_eq_natDegree_norm (Affine.CoordinateRing.basis W) hf]
    at hh
  simpa [hfin, poleDegree] using hh

end ThetaFunctions


-- ThetaOp
section ThetaOperators

open scoped WithZero

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private noncomputable def sectionsAtInfinity (n : ℕ) : Submodule F W.FunctionField where
  carrier := { f | ∀ R : W.Point, pointVal R f ≤ WithZero.exp (poleAllowance n R) }
  zero_mem' := by intro R; simp
  add_mem' {f g} hf hg := by
    intro R
    exact ((pointVal R).map_add f g).trans (max_le (hf R) (hg R))
  smul_mem' c f hf := by
    intro R
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_mul' (pointVal_const_le R c) (hf R)).trans_eq (one_mul _)

private theorem one_mem_sections (n : ℕ) : (1 : W.FunctionField) ∈ sectionsAtInfinity n := by
  intro R
  rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]
  by_cases h : R = 0 <;> simp [poleAllowance, h]

private theorem sections_representation {n : ℕ} {f : W.FunctionField}
    (hf : f ∈ sectionsAtInfinity n) :
    ∃ g : W.CoordinateRing, f = intoFF g ∧ poleDegree g ≤ n := by
  obtain ⟨g, rfl⟩ := function_regular_coord f (fun R hR => by
    have h := hf R
    simpa [poleAllowance, hR] using h)
  refine ⟨g, rfl, ?_⟩
  by_cases hg : g = 0
  · letI : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
    simp [hg, poleDegree, Algebra.norm_zero]
  · have h := hf (0 : W.Point)
    rw [pointVal_zero, functionInfinityVal_map_nonzero hg, poleAllowance, if_pos rfl,
      WithZero.exp_le_exp] at h
    exact_mod_cast h

private theorem bounded_polynomial_representation {n : ℕ} {f : W.CoordinateRing}
    (hf : poleDegree f ≤ n) :
    ∃ p q : degreeLT F (n + 1), f = (p : F[X]) • 1 + (q : F[X]) • mk W Y := by
  letI : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
  by_cases hz : f = 0
  · exact ⟨0, 0, by simp [hz]⟩
  have hdeg : (Algebra.norm F[X] f).degree ≤ (n : WithBot ℕ) := by
    rw [degree_eq_natDegree (Algebra.norm_ne_zero_iff.mpr hz)]
    exact_mod_cast hf
  obtain ⟨p, q, rfl⟩ := exists_smul_basis_eq f
  rw [degree_norm_smul_basis, max_le_iff] at hdeg
  refine ⟨⟨p, mem_degreeLT.mpr ?_⟩, ⟨q, mem_degreeLT.mpr ?_⟩, rfl⟩
  · by_cases h : p = 0
    · simp [h]
    rw [degree_eq_natDegree h, Nat.cast_succ]
    change (p.natDegree : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ)
    have hp := hdeg.1
    rw [degree_eq_natDegree h, two_nsmul] at hp
    have h' : p.natDegree + p.natDegree ≤ n := by exact_mod_cast hp
    exact WithBot.coe_lt_coe.mpr (show p.natDegree < n+1 by omega)
  · by_cases h : q = 0
    · simp [h]
    rw [degree_eq_natDegree h, Nat.cast_succ]
    change (q.natDegree : WithBot ℕ) < ((n + 1 : ℕ) : WithBot ℕ)
    have hq := hdeg.2
    rw [degree_eq_natDegree h, two_nsmul] at hq
    change (q.natDegree : WithBot ℕ) + q.natDegree + ((3 : ℕ) : WithBot ℕ) ≤
      ((n : ℕ) : WithBot ℕ) at hq
    have h' : q.natDegree + q.natDegree + 3 ≤ n := by exact_mod_cast hq
    exact WithBot.coe_lt_coe.mpr (show q.natDegree < n+1 by omega)

private theorem sections_finite (n : ℕ) : Module.Finite F (sectionsAtInfinity (W := W) n) := by
  let D := degreeLT F (n + 1)
  letI : Module.Finite F D := Module.Finite.of_basis (degreeLT.basis F (n + 1))
  let L : D × D →ₗ[F] W.FunctionField :=
    (Algebra.linearMap W.CoordinateRing W.FunctionField).restrictScalars F ∘ₗ
      (((LinearMap.id : F[X] →ₗ[F[X]] F[X]).smulRight (1 : W.CoordinateRing)).restrictScalars F ∘ₗ
        D.subtype ∘ₗ LinearMap.fst F D D +
      ((LinearMap.id : F[X] →ₗ[F[X]] F[X]).smulRight (mk W Y)).restrictScalars F ∘ₗ
        D.subtype ∘ₗ LinearMap.snd F D D)
  have hle : sectionsAtInfinity n ≤ L.range := by
    intro f hf
    obtain ⟨g, rfl, hg⟩ := sections_representation hf
    obtain ⟨p, q, rfl⟩ := bounded_polynomial_representation hg
    exact ⟨(p, q), rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private noncomputable def thetaOp {n : ℕ} {P : W.Point} {w : W.FunctionField}
    (hw : ∀ R, pointVal R w =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P))) :
    Module.End F (sectionsAtInfinity (W := W) n) where
  toFun g := ⟨w * translateFF (-P) g, by
    intro R
    rw [map_mul, hw, pointVal_translate, ← sub_eq_add_neg]
    calc
      _ ≤ WithZero.exp (poleAllowance n R - poleAllowance n (R - P)) *
            WithZero.exp (poleAllowance n (R - P)) := mul_le_mul' le_rfl (g.property (R - P))
      _ = _ := by rw [← WithZero.exp_add, sub_add_cancel]⟩
  map_add' g h := by ext; simp [mul_add]
  map_smul' c g := by
    apply Subtype.ext
    change w * translateFF (-P) (c • (g : W.FunctionField)) = c • (w * translateFF (-P) g)
    simp [Algebra.smul_def, mul_left_comm w]

private theorem thetaOp_val {n : ℕ} {P : W.Point} {w : W.FunctionField}
    (hw : ∀ R, pointVal R w =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    (g : sectionsAtInfinity (W := W) n) (k : ℕ) (R : W.Point) :
    pointVal R (((thetaOp hw ^ k) g : sectionsAtInfinity (W := W) n) : W.FunctionField) =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - k • P)) *
        pointVal (R - k • P) (g : W.FunctionField) := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change pointVal R (w * translateFF (-P) _) = _
    rw [map_mul, hw, pointVal_translate, ← sub_eq_add_neg, ih, ← mul_assoc,
      ← WithZero.exp_add, succ_nsmul]
    rw [show R - (k • P + P) = R - P - k • P by abel]
    congr 2
    ring

private theorem thetaOp_injective {n : ℕ} {P : W.Point} {w : W.FunctionField}
    (hw : ∀ R, pointVal R w =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P))) :
    Function.Injective (thetaOp hw) := by
  have hw0 : w ≠ 0 := by
    intro he
    have h := hw 0
    rw [he, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  intro f g h
  exact Subtype.ext ((translateFF (-P)).injective
    (mul_left_cancel₀ hw0 (congrArg Subtype.val h)))

private theorem thetaOp_zero_iff {n : ℕ} {P : W.Point} {w : W.FunctionField}
    (hw : ∀ R, pointVal R w =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    (g : sectionsAtInfinity (W := W) n) (k : ℕ) (R : W.Point) :
    pointVal R (((thetaOp hw ^ k) g : sectionsAtInfinity (W := W) n) : W.FunctionField) <
      WithZero.exp (poleAllowance n R) ↔
      pointVal (R - k • P) (g : W.FunctionField) < WithZero.exp (poleAllowance n (R - k • P)) := by
  rw [thetaOp_val hw]
  conv_lhs => rhs; rw [← sub_add_cancel (poleAllowance n R) (poleAllowance n (R - k • P)),
    WithZero.exp_add]
  exact mul_lt_mul_iff_of_pos_left WithZero.exp_pos

private theorem section_has_zero {n : ℕ} (hn : 0 < n)
    (g : sectionsAtInfinity (W := W) n) (hg : g ≠ 0) :
    ∃ R : W.Point, pointVal R (g : W.FunctionField) < WithZero.exp (poleAllowance n R) := by
  obtain ⟨f, hf, _⟩ := sections_representation g.property
  rw [hf]
  by_cases hu : IsUnit f
  · have hfn : f ≠ 0 := hu.ne_zero
    letI : Module.Finite F[X] W.CoordinateRing := Module.Finite.of_basis (Affine.CoordinateRing.basis W)
    have hd : poleDegree f = 0 := natDegree_eq_zero_of_isUnit (hu.map (Algebra.norm F[X]))
    refine ⟨0, ?_⟩
    rw [pointVal_zero, functionInfinityVal_map_nonzero hfn, hd, poleAllowance, if_pos rfl,
      WithZero.exp_lt_exp]
    exact_mod_cast hn
  · have htop : Ideal.span {f} ≠ ⊤ := Ideal.span_singleton_eq_top.not.mpr hu
    obtain ⟨I, hI, hfI⟩ := Ideal.exists_le_maximal _ htop
    letI : I.IsMaximal := hI
    obtain ⟨a, b, h, rfl⟩ := maximal_is_XYIdeal I
    refine ⟨.some a b h, ?_⟩
    rw [poleAllowance, if_neg (Affine.Point.some_ne_zero h), WithZero.exp_zero]
    exact (pointVal_affine_lt a b h f).mpr (hfI (Ideal.subset_span (Set.mem_singleton f)))

end ThetaOperators

-- ThetaComm
section ThetaCommutator

open scoped WithZero

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]
variable {n : ℕ} {P Q : W.Point} {u v : W.FunctionField}

private theorem theta_weight_ne_zero {P : W.Point} {u : W.FunctionField}
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P))) : u ≠ 0 := by
  intro he
  have h := hu 0
  rw [he, map_zero] at h
  exact WithZero.exp_ne_zero h.symm

private theorem theta_ratio_constant
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    (hv : ∀ R, pointVal R v =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - Q))) :
    ∃ c : F, c ≠ 0 ∧ u * translateFF (-P) v =
      algebraMap F W.FunctionField c * (v * translateFF (-Q) u) := by
  have hu0 := theta_weight_ne_zero hu
  have hv0 := theta_weight_ne_zero hv
  have hA : u * translateFF (-P) v ≠ 0 :=
    mul_ne_zero hu0 ((map_ne_zero_iff _ (translateFF (-P)).injective).mpr hv0)
  have hB : v * translateFF (-Q) u ≠ 0 :=
    mul_ne_zero hv0 ((map_ne_zero_iff _ (translateFF (-Q)).injective).mpr hu0)
  have hval (R : W.Point) :
      pointVal R (u * translateFF (-P) v) =
        pointVal R (v * translateFF (-Q) u) := by
    simp only [map_mul, pointVal_translate, ← sub_eq_add_neg, hu, hv, ← WithZero.exp_add]
    rw [show R - P - Q = R - Q - P by abel]
    congr 1
    ring
  obtain ⟨c, hc, he⟩ := constant_of_pointVal_le_one (div_ne_zero hA hB) (fun R => by
    rw [map_div₀, hval, div_self ((pointVal R).pos_iff.mpr hB).ne'])
  exact ⟨c, hc, (div_eq_iff hB).mp he⟩

private theorem thetaOp_commutator
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    (hv : ∀ R, pointVal R v =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - Q)))
    {c : F} (hc : u * translateFF (-P) v =
      algebraMap F W.FunctionField c * (v * translateFF (-Q) u)) :
    thetaOp hu * thetaOp hv = c • (thetaOp hv * thetaOp hu) := by
  ext g
  change u * translateFF (-P) (v * translateFF (-Q) (g : W.FunctionField)) =
    c • (v * translateFF (-Q) (u * translateFF (-P) (g : W.FunctionField)))
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, Algebra.smul_def, hc]
  rw [← AlgHom.comp_apply, ← translateFF_add, ← AlgHom.comp_apply, ← translateFF_add,
    add_comm (-P) (-Q), mul_assoc]

private noncomputable def thetaWeight (P : W.Point) (u : W.FunctionField) : ℕ → W.FunctionField
  | 0 => 1
  | k+1 => u * translateFF (-P) (thetaWeight P u k)

private theorem thetaOp_pow_apply
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    (k : ℕ) (g : sectionsAtInfinity (W := W) n) :
    (((thetaOp hu ^ k) g : sectionsAtInfinity (W := W) n) : W.FunctionField) =
      thetaWeight P u k * translateFF (-(k • P)) (g : W.FunctionField) := by
  induction k with
  | zero => simp [thetaWeight, translateFF_zero]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change u * translateFF (-P) _ = thetaWeight P u (k + 1) * _
    rw [ih, map_mul, ← AlgHom.comp_apply, ← translateFF_add, thetaWeight,
      succ_nsmul, neg_add_rev, mul_assoc]

private theorem thetaOp_pow_n_scalar
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P))) (hP : n • P = 0) :
    ∃ b : F, b ≠ 0 ∧ thetaOp hu ^ n = b • (1 : Module.End F (sectionsAtInfinity (W := W) n)) := by
  let e : sectionsAtInfinity (W := W) n := ⟨1, one_mem_sections n⟩
  have he : (((thetaOp hu ^ n) e : sectionsAtInfinity (W := W) n) : W.FunctionField) =
      thetaWeight P u n := by
    rw [thetaOp_pow_apply]
    simp [e]
  have hval (R : W.Point) : pointVal R (thetaWeight P u n) = 1 := by
    rw [← he, thetaOp_val, hP, sub_zero, sub_self, WithZero.exp_zero, one_mul]
    exact (pointVal R).map_one
  have hw : thetaWeight P u n ≠ 0 := by
    intro hz
    have hh := hval 0
    rw [hz, map_zero] at hh
    exact zero_ne_one hh
  obtain ⟨b, hb, hwb⟩ := constant_of_pointVal_le_one hw (fun R => (hval R).le)
  refine ⟨b, hb, ?_⟩
  ext g
  rw [thetaOp_pow_apply hu, hP, neg_zero, translateFF_zero, AlgHom.id_apply, hwb]
  exact (Algebra.smul_def b (g : W.FunctionField)).symm

private theorem scalar_commutator_pow {V : Type*} [AddCommGroup V] [Module F V]
    {S T : Module.End F V} {c : F} (h : S * T = c • (T * S)) (k : ℕ) :
    S * T ^ k = c ^ k • (T ^ k * S) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm,
      smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

private theorem theta_root_of_unity
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    (hv : ∀ R, pointVal R v =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - Q)))
    (hQ : n • Q = 0) {c : F}
    (hc : thetaOp hu * thetaOp hv = c • (thetaOp hv * thetaOp hu)) : c ^ n = 1 := by
  obtain ⟨b, hb, he⟩ := thetaOp_pow_n_scalar hv hQ
  have h := scalar_commutator_pow hc n
  rw [he, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h
  let e : sectionsAtInfinity (W := W) n := ⟨1, one_mem_sections n⟩
  have he' : e ≠ 0 := fun hh => one_ne_zero (congrArg Subtype.val hh)
  have hw : b • thetaOp hu e ≠ 0 :=
    smul_ne_zero hb (fun hh => he' ((thetaOp_injective hu) (by simpa using hh)))
  have h' : (1 : F) • (b • thetaOp hu e) = c ^ n • (b • thetaOp hu e) := by
    simpa using LinearMap.congr_fun h e
  exact (smul_left_injective F hw h').symm

end ThetaCommutator

-- ThetaOrbit
section ThetaOrbit

open scoped WithZero

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]
variable {n : ℕ} {P Q : W.Point} {u v : W.FunctionField}

private theorem theta_eigen_zero_shift
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    {g : sectionsAtInfinity (W := W) n} (hg : g ≠ 0) {a : F} {k : ℕ}
    (ha : (thetaOp hu ^ k) g = a • g) {R : W.Point}
    (hR : pointVal R (g : W.FunctionField) < WithZero.exp (poleAllowance n R)) :
    pointVal (R + k • P) (g : W.FunctionField) <
      WithZero.exp (poleAllowance n (R + k • P)) := by
  have hinj (j : ℕ) : Function.Injective (thetaOp hu ^ j) := by
    induction j with
    | zero => exact fun _ _ h => h
    | succ k ih =>
      intro x y hh
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply] at hh
      exact ih (thetaOp_injective hu hh)
  have ha0 : a ≠ 0 := by
    intro h
    apply hg
    apply hinj k
    rw [ha, h, zero_smul, map_zero]
  have h := (thetaOp_zero_iff hu g k (R + k • P)).mpr (by simpa using hR)
  rw [ha] at h
  change pointVal _ (a • (g : W.FunctionField)) < _ at h
  rwa [Algebra.smul_def, map_mul, pointVal_const _ ha0, one_mul] at h

private theorem thetaOp_eigen_pow {V : Type*} [AddCommGroup V] [Module F V]
    {L : Module.End F V} {g : V} {a : F} (h : L g = a • g) (k : ℕ) :
    (L ^ k) g = (a ^ k) • g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ']

private theorem theta_root_primitive (hn : 2 < n)
    (hQ : n • Q = 0)
    (hind : Function.Injective (fun ij : Fin n × Fin n => ij.1.val • P + ij.2.val • Q))
    (hu : ∀ R, pointVal R u =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - P)))
    (hv : ∀ R, pointVal R v =
      WithZero.exp (poleAllowance n R - poleAllowance n (R - Q)))
    {c : F} (hc : thetaOp hu * thetaOp hv = c • (thetaOp hv * thetaOp hu)) :
    IsPrimitiveRoot c n := by
  have hcn := theta_root_of_unity hu hv hQ hc
  let d := orderOf c
  have hdpos : 0 < d :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hcn⟩)
  have hdle : d ≤ n := orderOf_le_of_pow_eq_one (by omega) hcn
  suffices he : d = n by
    rw [← he]
    exact IsPrimitiveRoot.orderOf c
  by_contra he
  have hdlt : d < n := lt_of_le_of_ne hdle he
  have hcd : c ^ d = 1 := pow_orderOf_eq_one c
  have hcomm : Commute (thetaOp hu) (thetaOp hv ^ d) := by
    exact (show thetaOp hu * thetaOp hv ^ d = thetaOp hv ^ d * thetaOp hu by
      simpa only [hcd, one_smul] using scalar_commutator_pow hc d)
  letI := sections_finite (W := W) n
  let e : sectionsAtInfinity (W := W) n := ⟨1, one_mem_sections n⟩
  haveI : Nontrivial (sectionsAtInfinity (W := W) n) :=
    ⟨⟨e, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  obtain ⟨a, b, g, hg, ha, hb⟩ := exists_common_eigenvector hcomm
  obtain ⟨R, hR⟩ := section_has_zero (by omega : 0 < n) g hg
  let jmap (j : Fin 2) : Fin n :=
    if j.val = 0 then ⟨0, by omega⟩ else ⟨d, hdlt⟩
  have hj : Function.Injective jmap := by
    intro i j hij
    have h := congrArg Fin.val hij
    simp only [jmap, apply_ite Fin.val] at h
    apply Fin.ext
    split at h <;> split at h <;> omega
  let orbit (ij : Fin n × Fin 2) : W.Point := R + (ij.1.val • P + (jmap ij.2).val • Q)
  have hi : Function.Injective orbit := by
    intro i j hij
    have he := hind (a₁ := (i.1, jmap i.2)) (a₂ := (j.1, jmap j.2)) (add_left_cancel hij :
      i.1.val • P + (jmap i.2).val • Q = j.1.val • P + (jmap j.2).val • Q)
    exact Prod.ext (congrArg (Prod.fst : Fin n × Fin n → Fin n) he)
      (hj (congrArg (Prod.snd : Fin n × Fin n → Fin n) he))
  have horb (ij : Fin n × Fin 2) :
      pointVal (orbit ij) (g : W.FunctionField) < WithZero.exp (poleAllowance n (orbit ij)) := by
    have hP := theta_eigen_zero_shift hu hg (thetaOp_eigen_pow ha ij.1.val) hR
    by_cases hz : ij.2.val = 0
    · simpa only [orbit, jmap, hz, if_pos, Fin.val_mk, zero_nsmul, add_zero] using hP
    · have h := theta_eigen_zero_shift hv hg hb hP
      simpa only [orbit, jmap, hz, if_false, Fin.val_mk, add_assoc] using h
  let I := {i : Fin n × Fin 2 // orbit i ≠ 0}
  have hsmall : Fintype.card {i : Fin n × Fin 2 // orbit i = 0} ≤ 1 := by
    apply Fintype.card_le_one_iff_subsingleton.mpr
    exact ⟨fun i j => Subtype.ext (hi (i.property.trans j.property.symm))⟩
  have hlarge : n < Fintype.card I := by
    change n < Fintype.card {i : Fin n × Fin 2 // ¬ orbit i = 0}
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨f, hf, hdf⟩ := sections_representation g.property
  have hf0 : f ≠ 0 := by
    intro hz
    apply hg
    apply Subtype.ext
    simp [hf, hz]
  have hbound := zero_coords_bound (ι := I) (orbit ∘ Subtype.val)
    (hi.comp Subtype.val_injective) (fun i => i.property) hf0 (fun i => by
      have h := horb i
      rwa [hf, poleAllowance, if_neg i.property, WithZero.exp_zero] at h)
  omega

end ThetaOrbit

-- ThetaResidue
section ThetaResidue

open scoped WithZero

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private theorem pointVal_residue_mul (R : W.Point) {f g : W.FunctionField} {a b : F}
    (hf : pointVal R (f - algebraMap F W.FunctionField a) < 1)
    (hg : pointVal R (g - algebraMap F W.FunctionField b) < 1) :
    pointVal R (f * g - algebraMap F W.FunctionField (a * b)) < 1 := by
  let C := algebraMap F W.FunctionField
  have hg' : pointVal R g ≤ 1 := by
    rw [show g = (g - C b) + C b by ring]
    exact ((pointVal R).map_add _ _).trans (max_le hg.le (pointVal_const_le R b))
  rw [map_mul, show f * g - C a * C b = (f - C a) * g + C a * (g - C b) by ring]
  refine ((pointVal R).map_add _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩)
  · rw [map_mul]
    exact (mul_le_mul' le_rfl hg').trans_lt (by simpa using hf)
  · rw [map_mul]
    exact (mul_le_mul' (pointVal_const_le R a) le_rfl).trans_lt (by simpa using hg)

private theorem pointVal_residue_unique (R : W.Point) {f : W.FunctionField} {a b : F}
    (ha : pointVal R (f - algebraMap F W.FunctionField a) < 1)
    (hb : pointVal R (f - algebraMap F W.FunctionField b) < 1) :
    a = b := by
  by_contra he
  have hlt := ((pointVal R).map_sub _ _).trans_lt (max_lt_iff.mpr ⟨hb, ha⟩)
  rw [show f - algebraMap F W.FunctionField b - (f - algebraMap F W.FunctionField a) =
    algebraMap F W.FunctionField (a - b) by rw [map_sub]; ring,
    pointVal_const _ (sub_ne_zero.mpr he)] at hlt
  exact (lt_irrefl 1) hlt

private theorem theta_miller_residue {P R S : W.Point} {n : ℕ} {f : W.CoordinateRing}
    (hnum : (millerFactors P n).1 = (millerFactors P n).2 * f)
    (havoid : ∀ i : ℤ, i • P ≠ S) :
    pointVal R (translateFF (S - R) (intoFF f) -
      algebraMap F W.FunctionField (miller P S n)) < 1 := by
  cases S with
  | zero => exact (havoid 0 (zero_smul _ _)).elim
  | some x y h =>
    rw [miller_eq_eval, hnum, map_mul, mul_comm,
      mul_div_cancel_right₀ _ (evalAt_miller_den_nonzero P h havoid n)]
    exact pointVal_translate_eval h R f

private theorem zsmul_fin_of_nsmul_zero {n : ℕ} (hn : 0 < n) {P : W.Point}
    (hP : n • P = 0) (z : ℤ) : ∃ i : Fin n, z • P = i.val • P := by
  let r := z % (n : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hrn : r < (n : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  have hr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  refine ⟨⟨r.toNat, by exact_mod_cast (show (r.toNat : ℤ) < n by rwa [hr])⟩, ?_⟩
  change z • P = r.toNat • P
  rw [← natCast_zsmul, hr]
  calc
    z • P = ((n : ℤ) * (z / n) + r) • P := by dsimp [r]; rw [add_comm, Int.emod_add_mul_ediv]
    _ = r • P := by rw [add_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hP, smul_zero, zero_add]

private theorem primitive_torsion_scalar_of_independent
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {n : ℕ} (hn : 2 < n)
    (P Q : (E.baseChange K).toAffine.Point) (hP : n • P = 0) (hQ : n • Q = 0)
    (hind : Function.Injective (fun ij : Fin n × Fin n => ij.1.val • P + ij.2.val • Q)) :
    ∃ c : K, IsPrimitiveRoot c n ∧ c ∈ torsionField E n := by
  let W := (E.baseChange K).toAffine
  letI : W.IsElliptic := by
    change (E.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, hn⟩
  let A (i j : Fin n) : W.Point := i.val • P + j.val • Q
  have hA {i j i' j' : Fin n} (h : A i j = A i' j') : i = i' ∧ j = j' := by
    have hh := hind (a₁ := (i, j)) (a₂ := (i', j')) h
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  have hp0 : P ≠ 0 := by
    intro he
    have hh : A i1 i0 = A i0 i0 := by simp [A, i1, i0, he]
    exact (by simp [i1, i0] : i1.val ≠ i0.val) (congrArg Fin.val (hA hh).1)
  have hq0 : Q ≠ 0 := by
    intro he
    have hh : A i0 i1 = A i0 i0 := by simp [A, i1, i0, he]
    exact (by simp [i1, i0] : i1.val ≠ i0.val) (congrArg Fin.val (hA hh).2)
  have hPA {i j : Fin n} (hj : j ≠ i0) (z : ℤ) : z • P ≠ A i j := by
    obtain ⟨k, hk⟩ := zsmul_fin_of_nsmul_zero (by omega : 0 < n) hP z
    intro he
    have hh : A k i0 = A i j := by simpa [A, i0, hk] using he
    exact hj (hA hh).2.symm
  have hQA {i j : Fin n} (hi : i ≠ i0) (z : ℤ) : z • Q ≠ A i j := by
    obtain ⟨k, hk⟩ := zsmul_fin_of_nsmul_zero (by omega : 0 < n) hQ z
    intro he
    have hh : A i0 k = A i j := by simpa [A, i0, hk] using he
    exact hi (hA hh).1.symm
  have h10 : i1 ≠ i0 := fun h => (by simp [i1, i0] : i1.val ≠ i0.val) (congrArg Fin.val h)
  have h20 : i2 ≠ i0 := fun h => (by simp [i2, i0] : i2.val ≠ i0.val) (congrArg Fin.val h)
  let R := A i2 i2
  have hRP : R - P = A i1 i2 := by simp [R, A, i1, i2, two_nsmul]; abel
  have hRQ : R - Q = A i2 i1 := by simp [R, A, i1, i2, two_nsmul]; abel
  have havoidRP : ∀ i : ℤ, i • Q ≠ R - P := by rw [hRP]; exact hQA h10
  have havoidRQ : ∀ i : ℤ, i • P ≠ R - Q := by rw [hRQ]; exact hPA h10
  obtain ⟨f, hf, hsf, hdf, hnf⟩ := millerFactors_principal_degree P n hp0 hP
  obtain ⟨g, hg, hsg, hdg, hng⟩ := millerFactors_principal_degree Q n hq0 hQ
  have huf := pointVal_miller hp0 hf hsf hdf
  have hug := pointVal_miller hq0 hg hsg hdg
  obtain ⟨c, hc0, hc⟩ := theta_ratio_constant huf hug
  refine ⟨c, theta_root_primitive hn hQ hind huf hug (thetaOp_commutator huf hug hc), ?_⟩
  have hfR := theta_miller_residue (R := R) (S := R) hnf (hPA h20)
  have hgR := theta_miller_residue (R := R) (S := R) hng (hQA h20)
  have hPg := theta_miller_residue (R := R) hng havoidRP
  have hQf := theta_miller_residue (R := R) hnf havoidRQ
  rw [sub_self, translateFF_zero, AlgHom.id_apply] at hfR hgR
  rw [show R - P - R = -P by abel] at hPg
  rw [show R - Q - R = -Q by abel] at hQf
  have ha := pointVal_residue_mul R hfR hPg
  have hb := pointVal_residue_mul R hgR hQf
  have hb' := pointVal_residue_mul R
    (f := algebraMap K W.FunctionField c) (a := c) (by simp) hb
  rw [← hc] at hb'
  have he := pointVal_residue_unique R ha hb'
  have heval (S : W.Point) {T : W.Point} {w : W.CoordinateRing}
      (hnum : (millerFactors T n).1 = (millerFactors T n).2 * w)
      (ht : ∀ i : ℤ, i • T ≠ S)
      (hw : ∀ R, pointVal R (intoFF w) =
        WithZero.exp (poleAllowance n R - poleAllowance n (R - T))) :
      miller T S n ≠ 0 := by
    have hres := theta_miller_residue (R := S) hnum ht
    rw [sub_self, translateFF_zero, AlgHom.id_apply] at hres
    intro hz
    rw [hz, map_zero, sub_zero, hw, poleAllowance, poleAllowance,
      if_neg (fun he => ht 0 (by simpa using he.symm)),
      if_neg (sub_ne_zero.mpr (fun he => ht 1 (by simpa using he.symm))),
      sub_zero, WithZero.exp_zero] at hres
    exact lt_irrefl 1 hres
  have hb0 : miller Q R n * miller P (R - Q) n ≠ 0 :=
    mul_ne_zero (heval R hng (hQA h20) hug) (heval (R - Q) hnf havoidRQ huf)
  have hR : n • R = 0 := by
    simp [R, A, i2, two_nsmul, nsmul_add, hP, hQ]
  have hRP0 : n • (R - P) = 0 := by rw [nsmul_sub, hR, hP, sub_zero]
  have hRQ0 : n • (R - Q) = 0 := by rw [nsmul_sub, hR, hQ, sub_zero]
  rw [← (div_eq_iff hb0).mpr he]
  exact (torsionField E n).div_mem
    ((torsionField E n).mul_mem (miller_mem E n P R hP hR n)
      (miller_mem E n Q (R - P) hQ hRP0 n))
    ((torsionField E n).mul_mem (miller_mem E n Q R hQ hR n)
      (miller_mem E n P (R - Q) hP hRQ0 n))

end ThetaResidue

section ProductFormula

open scoped WithZero

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private theorem pointIdeal_principal_only_zero {R : W.Point} {w : W.CoordinateRing}
    (hw : w ≠ 0) (hs : pointIdeal R = Ideal.span {w}) : R = 0 := by
  cases R with
  | zero => rfl
  | some x y h =>
    exfalso
    have hd := finrank_quotient_span_eq_natDegree_norm (Affine.CoordinateRing.basis W) hw
    change XYIdeal W x (C y) = Ideal.span {w} at hs
    rw [← hs, (quotientXYIdealEquiv h.1).toLinearEquiv.finrank_eq, Module.finrank_self] at hd
    exact (natDegree_norm_ne_one w) hd.symm

private theorem multiset_lineFactors (s : Multiset W.Point) :
    ∃ a b : W.CoordinateRing, a ≠ 0 ∧ b ≠ 0 ∧
      Ideal.span {b} * (s.map pointIdeal).prod = Ideal.span {a} * pointIdeal s.sum ∧
      poleDegree a + affineWeight s.sum = poleDegree b + (s.map affineWeight).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp [pointIdeal, Affine.Point.zero_def],
      by simp [affineWeight]⟩
  | cons R s ih =>
    obtain ⟨a, b, ha, hb, he, hd⟩ := ih
    let l := lineFactors R s.sum
    obtain ⟨hl, hl'⟩ := lineFactors_nonzero R s.sum
    refine ⟨a * l.1, b * l.2, mul_ne_zero ha hl, mul_ne_zero hb hl', ?_, ?_⟩
    · simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
        ← Ideal.span_singleton_mul_span_singleton]
      calc
        _ = (Ideal.span {b} * (s.map pointIdeal).prod) *
            (Ideal.span {l.2} * pointIdeal R) := by ac_rfl
        _ = Ideal.span {a} * (Ideal.span {l.2} * (pointIdeal R * pointIdeal s.sum)) := by
          rw [he]
          ac_rfl
        _ = _ := by rw [lineFactors_ideal, mul_assoc]
    · have h := lineFactors_degree R s.sum
      simp only [Multiset.map_cons, Multiset.sum_cons]
      change poleDegree (a * (lineFactors R s.sum).1) + affineWeight (R + s.sum) =
        poleDegree (b * (lineFactors R s.sum).2) + (affineWeight R + (s.map affineWeight).sum)
      rw [poleDegree_mul ha hl, poleDegree_mul hb hl']
      omega

private theorem multiset_affineWeight_sum (s : Multiset W.Point) (h0 : ∀ R ∈ s, R ≠ 0) :
    (s.map affineWeight).sum = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons R s ih =>
    have hR := h0 R (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
      ih (fun T hT => h0 T (Multiset.mem_cons_of_mem hT)), affineWeight, if_neg hR, add_comm]

private theorem poleDegree_eq_card_of_factorization (s : Multiset W.Point)
    {f : W.CoordinateRing} (hf : f ≠ 0) (hfac : (s.map pointIdeal).prod = Ideal.span {f})
    (h0 : ∀ R ∈ s, R ≠ 0) : poleDegree f = s.card := by
  obtain ⟨a, b, ha, hb, hi, hd⟩ := multiset_lineFactors s
  rw [hfac, Ideal.span_singleton_mul_span_singleton] at hi
  have hm : b * f ∈ Ideal.span {a} * pointIdeal s.sum :=
    hi ▸ Ideal.mem_span_singleton_self (b * f)
  obtain ⟨d, hdI, hed⟩ := Ideal.mem_mul_span_singleton.mp (by simpa only [mul_comm] using hm :
    b * f ∈ pointIdeal s.sum * Ideal.span {a})
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hed
    exact mul_ne_zero hb hf hed.symm
  have hs : Ideal.span {d} = pointIdeal s.sum := by
    apply Ideal.span_singleton_mul_right_injective ha
    change Ideal.span {a} * Ideal.span {d} = Ideal.span {a} * pointIdeal s.sum
    rw [Ideal.span_singleton_mul_span_singleton, mul_comm a d, hed, hi]
  have hz := pointIdeal_principal_only_zero hd0 hs.symm
  have hweight := multiset_affineWeight_sum s h0
  have he : (Ideal.span ({b * f} : Set W.CoordinateRing)) = Ideal.span {a} := by
    simpa [hz, Affine.Point.zero_def, pointIdeal] using hi
  have hdeg := (finrank_quotient_span_eq_natDegree_norm (Affine.CoordinateRing.basis W)
    (mul_ne_zero hb hf)).symm
  rw [he, finrank_quotient_span_eq_natDegree_norm (Affine.CoordinateRing.basis W) ha] at hdeg
  change poleDegree (b * f) = poleDegree a at hdeg
  rw [poleDegree_mul hb hf] at hdeg
  rw [hz, affineWeight, if_pos rfl, add_zero, hweight] at hd
  omega

end ProductFormula


section ProductFormulaFinish

open scoped WithZero
open UniqueFactorizationMonoid

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private theorem exists_affine_factorization {f : W.CoordinateRing} (hf : f ≠ 0) :
    letI : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekind
    ∃ s : Multiset W.Point,
      s.map pointIdeal = normalizedFactors (Ideal.span {f}) ∧ ∀ P ∈ s, P ≠ 0 := by
  letI : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekind
  let I : Ideal W.CoordinateRing := Ideal.span {f}
  have hI : I ≠ ⊥ := fun h => hf (Ideal.span_singleton_eq_bot.mp h)
  let factors := normalizedFactors I
  have hpoint (J : {J // J ∈ factors}) : ∃ P : W.Point, pointIdeal P = J.val ∧ P ≠ 0 := by
    have hJI := Ideal.mem_normalizedFactors_iff hI |>.mp J.property
    have hJ : J.val ≠ ⊥ := ne_bot_of_le_ne_bot hI hJI.2
    letI : J.val.IsPrime := hJI.1
    letI : J.val.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hJ hJI.1
    obtain ⟨a, b, h, he⟩ := maximal_is_XYIdeal J.val
    exact ⟨.some a b h, he.symm, Affine.Point.some_ne_zero h⟩
  choose point hpoint using hpoint
  refine ⟨factors.attach.map point, ?_, ?_⟩
  · rw [Multiset.map_map]
    have he : pointIdeal ∘ point = Subtype.val := funext fun J => (hpoint J).1
    rw [he, Multiset.attach_map_val]
  · intro P hP
    obtain ⟨J, _, rfl⟩ := Multiset.mem_map.mp hP
    exact (hpoint J).2

private theorem affine_product_formula_coord {f : W.CoordinateRing} (hf : f ≠ 0) :
    ∃ s : Multiset W.Point, poleDegree f = s.card ∧ (∀ R ∈ s, R ≠ 0) ∧
      ∀ R, R ≠ 0 → WithZero.log (pointVal R (intoFF f)) = -(s.count R : ℤ) := by
  classical
  letI : IsDedekindDomain W.CoordinateRing := coordinateRing_isDedekind
  obtain ⟨s, hs, h0⟩ := exists_affine_factorization hf
  have hI : (Ideal.span {f} : Ideal W.CoordinateRing) ≠ ⊥ :=
    fun h => hf (Ideal.span_singleton_eq_bot.mp h)
  have hprod : (s.map pointIdeal).prod = Ideal.span {f} := by
    rw [hs, Ideal.prod_normalizedFactors_eq_self hI]
  refine ⟨s, poleDegree_eq_card_of_factorization s hf hprod h0, h0, ?_⟩
  intro R hR
  cases R with
  | zero => exact (hR rfl).elim
  | some a b h =>
    let J := pointHeight a b h
    rw [pointVal_eq_adic a b h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      J.intValuation_eq_exp_neg_multiplicity hf, WithZero.log_exp,
      UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors J.prime.irreducible hI,
      normalize_eq, ← hs]
    change -( ((s.map pointIdeal).count (pointIdeal (.some a b h))) : ℤ) = _
    rw [Multiset.count_map_eq_count' pointIdeal s]
    intro P Q he
    apply Classical.byContradiction
    intro hne
    by_cases hQ : Q = 0
    · subst Q
      exact pointIdeal_ne_of_ne hne (fun e => hne e.symm) he.symm
    · exact pointIdeal_ne_of_ne hQ hne he

private theorem function_product_formula_of_coord {f : W.CoordinateRing} (hf : f ≠ 0) :
    (Function.support (fun R => WithZero.log (pointVal R (intoFF f)))).Finite ∧
      (∑ᶠ R, WithZero.log (pointVal R (intoFF f))) = 0 := by
  classical
  obtain ⟨s, hdeg, h0, h⟩ := affine_product_formula_coord hf
  let T : Finset W.Point := insert 0 s.toFinset
  have hsupport : Function.support (fun R => WithZero.log (pointVal R (intoFF f))) ⊆ T := by
    intro R hR
    by_contra ht
    have hR0 : R ≠ 0 := fun he => ht (by simp [T, he])
    have hRS : R ∉ s := fun he => ht (by simp [T, he])
    apply hR
    change WithZero.log (pointVal R (intoFF f)) = 0
    rw [h R hR0, Multiset.count_eq_zero_of_notMem hRS]
    simp
  refine ⟨T.finite_toSet.subset hsupport, ?_⟩
  rw [finsum_eq_finsetSum_of_support_subset _ hsupport]
  have hz : (0 : W.Point) ∉ s.toFinset := fun he =>
    h0 0 (Multiset.mem_toFinset.mp he) rfl
  rw [Finset.sum_insert hz, pointVal_zero, functionInfinityVal_map_nonzero hf, WithZero.log_exp]
  have he : (∑ R ∈ s.toFinset, WithZero.log (pointVal R (intoFF f))) =
      ∑ R ∈ s.toFinset, -(s.count R : ℤ) := by
    apply Finset.sum_congr rfl
    intro R hR
    exact h R (h0 R (Multiset.mem_toFinset.mp hR))
  rw [he, Finset.sum_neg_distrib, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, hdeg, add_neg_cancel]

private theorem function_product_formula {f : W.FunctionField} (hf : f ≠ 0) :
    (Function.support (fun R => WithZero.log (pointVal R f))).Finite ∧
      (∑ᶠ R, WithZero.log (pointVal R f)) = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := W.CoordinateRing) f
  have ha : a ≠ 0 := fun e => hf (by rw [e, map_zero, zero_div])
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  obtain ⟨haS, haD⟩ := function_product_formula_of_coord (W := W) ha
  obtain ⟨hbS, hbD⟩ := function_product_formula_of_coord (W := W) hb0
  have ha0 : intoFF a ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne ha
  have hb0' : intoFF b ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective W.CoordinateRing W.FunctionField).ne hb0
  have he : (fun R => WithZero.log (pointVal R (intoFF a / intoFF b))) =
      (fun R => WithZero.log (pointVal R (intoFF a))) -
      (fun R => WithZero.log (pointVal R (intoFF b))) := by
    funext R
    rw [Pi.sub_apply, map_div₀, WithZero.log_div
      (((pointVal R).pos_iff.mpr ha0).ne')
      (((pointVal R).pos_iff.mpr hb0').ne')]
  change (Function.support (fun R => WithZero.log (pointVal R (intoFF a / intoFF b)))).Finite ∧
      _ = 0
  rw [he]
  refine ⟨(haS.union hbS).subset (Function.support_sub _ _), ?_⟩
  change finsum (fun R => WithZero.log (pointVal R (intoFF a)) -
    WithZero.log (pointVal R (intoFF b))) = 0
  rw [finsum_sub_distrib haS hbS, haD, hbD, sub_zero]

end ProductFormulaFinish


section LeadingTerms

open scoped WithZero

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private def infinityResidue (f : W.FunctionField) (c : F) : Prop :=
  pointVal 0 (f - algebraMap F W.FunctionField c) < 1

private theorem infinityResidue.const (a : F) :
    infinityResidue (algebraMap F W.FunctionField a) a := by
  simp [infinityResidue]

private theorem infinityResidue.add {f g : W.FunctionField} {a b : F}
    (hf : infinityResidue f a) (hg : infinityResidue g b) :
    infinityResidue (f + g) (a + b) := by
  unfold infinityResidue at *
  rw [map_add, show f + g - (algebraMap F W.FunctionField a + algebraMap F W.FunctionField b) =
    (f - algebraMap F W.FunctionField a) + (g - algebraMap F W.FunctionField b) by ring]
  exact (pointVal 0).map_add_lt hf hg

private theorem infinityResidue.sub {f g : W.FunctionField} {a b : F}
    (hf : infinityResidue f a) (hg : infinityResidue g b) :
    infinityResidue (f - g) (a - b) := by
  unfold infinityResidue at *
  rw [map_sub (algebraMap F W.FunctionField), show f - g - (algebraMap F W.FunctionField a - algebraMap F W.FunctionField b) =
    (f - algebraMap F W.FunctionField a) - (g - algebraMap F W.FunctionField b) by ring]
  exact (pointVal 0).map_sub_lt hf hg

private theorem infinityResidue.mul {f g : W.FunctionField} {a b : F}
    (hf : infinityResidue f a) (hg : infinityResidue g b) :
    infinityResidue (f * g) (a * b) :=
  pointVal_residue_mul 0 hf hg

private theorem infinityResidue.val {f : W.FunctionField} {a : F}
    (hf : infinityResidue f a) (ha : a ≠ 0) : pointVal 0 f = 1 := by
  have h := pointVal_const (W := W) 0 ha
  have hf' : pointVal 0 (f - algebraMap F W.FunctionField a) < 1 := hf
  have hh := (pointVal (0 : W.Point)).map_add_eq_of_lt_right (hf'.trans_eq h.symm)
  simpa only [sub_add_cancel, h] using hh

private theorem infinityResidue.div {f g : W.FunctionField} {a b : F}
    (hf : infinityResidue f a) (hg : infinityResidue g b) (hb : b ≠ 0) :
    infinityResidue (f / g) (a / b) := by
  let C := algebraMap F W.FunctionField
  have hgb := hg.val hb
  have hg0 : g ≠ 0 := fun h => by simp [h] at hgb
  have hc : infinityResidue (C (a / b) * g) a := by
    convert (infinityResidue.const (W := W) (a / b)).mul hg using 1
    field_simp
  have h := hf.sub hc
  change pointVal 0 ((f - C (a / b) * g) - C (a - a)) < 1 at h
  simp only [sub_self, map_zero, sub_zero] at h
  change pointVal 0 (f / g - C (a / b)) < 1
  rw [show f / g - C (a / b) = (f - C (a / b) * g) / g by field_simp,
    map_div₀, hgb, div_one]
  exact h

private theorem infinityResidue.small {f : W.FunctionField}
    (hf : functionInfinityVal W f < 1) : infinityResidue f (0 : F) := by
  simpa [infinityResidue, pointVal_zero] using hf

private theorem ffX_nonzero : ffX W ≠ 0 := by
  intro h
  have hval := functionInfinityVal_X (W := W)
  simp only [h, map_zero] at hval
  exact WithZero.exp_ne_zero hval.symm

private theorem ffY_nonzero : ffY W ≠ 0 := by
  intro h
  have hval := functionInfinityVal_Y (W := W)
  change functionInfinityVal W (ffY W) = _ at hval
  rw [h, map_zero] at hval
  exact WithZero.exp_ne_zero hval.symm

private theorem infinityResidue_monomial {i j : ℤ} (h : 2 * i + 3 * j < 0) :
    infinityResidue (ffX W ^ i * ffY W ^ j) (0 : F) := by
  apply infinityResidue.small
  rw [map_mul, map_zpow₀, map_zpow₀, functionInfinityVal_X, functionInfinityVal_Y,
    ← WithZero.exp_zsmul, ← WithZero.exp_zsmul, ← WithZero.exp_add,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  simpa [mul_comm] using h

private theorem infinityResidue_balance :
    infinityResidue (ffY W ^ 2 / ffX W ^ 3) (1 : F) := by
  let xx := ffX W
  let yy := ffY W
  let C := algebraMap F W.FunctionField
  have hx : xx ≠ 0 := ffX_nonzero
  have hy : yy ≠ 0 := ffY_nonzero
  have h := ff_equation W
  rw [Affine.equation_iff] at h
  change yy ^ 2 + C W.a₁ * xx * yy + C W.a₃ * yy =
    xx ^ 3 + C W.a₂ * xx ^ 2 + C W.a₄ * xx + C W.a₆ at h
  have e : yy ^ 2 / xx ^ 3 - 1 =
      C W.a₂ * (xx ^ (-1 : ℤ) * yy ^ (0 : ℤ)) +
      C W.a₄ * (xx ^ (-2 : ℤ) * yy ^ (0 : ℤ)) +
      C W.a₆ * (xx ^ (-3 : ℤ) * yy ^ (0 : ℤ)) -
      C W.a₁ * (xx ^ (-2 : ℤ) * yy ^ (1 : ℤ)) -
      C W.a₃ * (xx ^ (-3 : ℤ) * yy ^ (1 : ℤ)) := by
    simp only [zpow_neg, zpow_natCast, pow_one, pow_zero, mul_one]
    field_simp
    linear_combination h
  have ha := (infinityResidue.const (W := W) W.a₂).mul
    (infinityResidue_monomial (W := W) (i := -1) (j := 0) (by decide))
  have hb := (infinityResidue.const (W := W) W.a₄).mul
    (infinityResidue_monomial (W := W) (i := -2) (j := 0) (by decide))
  have hc := (infinityResidue.const (W := W) W.a₆).mul
    (infinityResidue_monomial (W := W) (i := -3) (j := 0) (by decide))
  have hd := (infinityResidue.const (W := W) W.a₁).mul
    (infinityResidue_monomial (W := W) (i := -2) (j := 1) (by decide))
  have he := (infinityResidue.const (W := W) W.a₃).mul
    (infinityResidue_monomial (W := W) (i := -3) (j := 1) (by decide))
  change pointVal 0 (yy ^ 2 / xx ^ 3 - C 1) < 1
  rw [map_one, e]
  have hlast := ((((ha.add hb).add hc).sub hd).sub he)
  unfold infinityResidue at hlast
  simpa only [mul_zero, add_zero, sub_zero, map_zero] using hlast

end LeadingTerms


section LeadingAddition

open scoped WithZero

variable {F : Type*} [Field F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private theorem infinityResidue_add_formula
    {x y u slope : W.FunctionField} {a b c l : F}
    (hx : infinityResidue (x / ffX W) a) (hy : infinityResidue (y / ffY W) b)
    (hu : infinityResidue (u / ffX W) c)
    (hl : infinityResidue (slope * ffX W / ffY W) l) :
    infinityResidue ((W.baseChange W.FunctionField).addX x u slope / ffX W) (l ^ 2 - a - c) ∧
    infinityResidue ((W.baseChange W.FunctionField).addY x u y slope / ffY W)
      (l * (a - (l ^ 2 - a - c)) - b) := by
  let xx := ffX W
  let yy := ffY W
  let C := algebraMap F W.FunctionField
  let ll := slope * xx / yy
  let xxNew := (W.baseChange W.FunctionField).addX x u slope
  let yyNew := (W.baseChange W.FunctionField).addY x u y slope
  have hx0 : xx ≠ 0 := ffX_nonzero
  have hy0 : yy ≠ 0 := ffY_nonzero
  have hs : infinityResidue (yy / xx ^ 2) (0 : F) := by
    convert infinityResidue_monomial (W := W) (i := -2) (j := 1) (by decide) using 1
    simp [xx, yy, zpow_neg, div_eq_mul_inv, mul_comm]
  have ht : infinityResidue (1 / xx : W.FunctionField) (0 : F) := by
    convert infinityResidue_monomial (W := W) (i := -1) (j := 0) (by decide) using 1
    simp [xx, zpow_neg]
  have hU : infinityResidue (xxNew / xx) (l ^ 2 - a - c) := by
    have e : xxNew / xx = ll * ll * (yy ^ 2 / xx ^ 3) + C W.a₁ * ll * (yy / xx ^ 2) -
        C W.a₂ * (1 / xx) - x / xx - u / xx := by
      change (slope ^ 2 + C W.a₁ * slope - C W.a₂ - x - u) / xx = _
      dsimp only [ll]
      field_simp <;> ring
    rw [e]
    have h := (((((hl.mul hl).mul (infinityResidue_balance (W := W))).add
      (((infinityResidue.const (W := W) W.a₁).mul hl).mul hs)).sub
      ((infinityResidue.const (W := W) W.a₂).mul ht)).sub hx).sub hu
    simpa only [mul_one, mul_zero, add_zero, sub_zero, pow_two] using h
  refine ⟨hU, ?_⟩
  change infinityResidue (yyNew / yy) _
  have hq : infinityResidue (xx / yy) (0 : F) := by
    convert infinityResidue_monomial (W := W) (i := 1) (j := -1) (by decide) using 1
    simp [xx, yy, zpow_neg, div_eq_mul_inv]
  have hr : infinityResidue (1 / yy : W.FunctionField) (0 : F) := by
    convert infinityResidue_monomial (W := W) (i := 0) (j := -1) (by decide) using 1
    simp [yy, zpow_neg]
  have e : yyNew / yy = ll * (x / xx - xxNew / xx) - y / yy -
      C W.a₁ * (xxNew / xx) * (xx / yy) - C W.a₃ * (1 / yy) := by
    change (-(slope * (xxNew - x) + y) - C W.a₁ * xxNew - C W.a₃) / yy = _
    dsimp only [ll]
    field_simp
    ring
  rw [e]
  have h := (((hl.mul (hx.sub hU)).sub hy).sub
    (((infinityResidue.const (W := W) W.a₁).mul hU).mul hq)).sub
    ((infinityResidue.const (W := W) W.a₃).mul hr)
  simpa only [mul_zero, sub_zero] using h

private theorem infinityResidue_secant {x y u v : W.FunctionField} {a b c d : F}
    (hx : infinityResidue (x / ffX W) a) (hy : infinityResidue (y / ffY W) b)
    (hu : infinityResidue (u / ffX W) c) (hv : infinityResidue (v / ffY W) d)
    (hac : a ≠ c) :
    x ≠ u ∧ infinityResidue
      (((y - v) / (x - u)) * ffX W / ffY W) ((b - d) / (a - c)) := by
  let xx := ffX W
  let yy := ffY W
  have hx0 : xx ≠ 0 := ffX_nonzero
  have hy0 : yy ≠ 0 := ffY_nonzero
  have hxu : x ≠ u := by
    intro he
    have hh := (hx.sub hu).val (sub_ne_zero.mpr hac)
    simp [he] at hh
  refine ⟨hxu, ?_⟩
  have he : (y - v) / (x - u) * xx / yy = (y / yy - v / yy) / (x / xx - u / xx) := by
    rw [← sub_div, ← sub_div]
    field_simp
  change infinityResidue ((y - v) / (x - u) * xx / yy) _
  rw [he]
  exact (hy.sub hv).div (hx.sub hu) (sub_ne_zero.mpr hac)

end LeadingAddition

section LeadingMultiples

open scoped WithZero

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private theorem infinityResidue_tangent [DecidableEq W.FunctionField] :
    ffY W ≠ (W.baseChange W.FunctionField).negY (ffX W) (ffY W) ∧
      infinityResidue
        ((W.baseChange W.FunctionField).slope (ffX W) (ffX W) (ffY W) (ffY W) *
          ffX W / ffY W) ((3 : F) / 2) := by
  let xx := ffX W
  let yy := ffY W
  let coeff := algebraMap F W.FunctionField
  let D := 2 * yy + coeff W.a₁ * xx + coeff W.a₃
  have hx : xx ≠ 0 := ffX_nonzero
  have hy : yy ≠ 0 := ffY_nonzero
  have hs : infinityResidue (yy / xx ^ 2) (0 : F) := by
    convert infinityResidue_monomial (W := W) (i := -2) (j := 1) (by decide) using 1
    simp [xx, yy, zpow_neg, div_eq_mul_inv, mul_comm]
  have ht : infinityResidue (1 / xx : W.FunctionField) (0 : F) := by
    convert infinityResidue_monomial (W := W) (i := -1) (j := 0) (by decide) using 1
    simp [xx, zpow_neg]
  have hu := ht.mul ht
  have hv := hs.mul ht
  rw [show yy / xx ^ 2 * (1 / xx) = yy / xx ^ 3 by field_simp] at hv
  rw [show (1 / xx : W.FunctionField) * (1 / xx) = 1 / xx ^ 2 by field_simp] at hu
  have hD : infinityResidue (D * yy / xx ^ 3) (2 : F) := by
    rw [show D * yy / xx ^ 3 = coeff 2 * (yy ^ 2 / xx ^ 3) +
      coeff W.a₁ * (yy / xx ^ 2) + coeff W.a₃ * (yy / xx ^ 3) by
        dsimp only [D]; rw [map_ofNat]; field_simp <;> ring]
    have h := (((infinityResidue.const (W := W) 2).mul (infinityResidue_balance (W := W))).add
      ((infinityResidue.const (W := W) W.a₁).mul hs)).add
      ((infinityResidue.const (W := W) W.a₃).mul hv)
    simpa only [mul_one, mul_zero, add_zero] using h
  have hD0 : D ≠ 0 := by
    intro hd
    have h := hD.val (by norm_num : (2 : F) ≠ 0)
    simp [hd] at h
  have hY : yy ≠ (W.baseChange W.FunctionField).negY xx yy := by
    intro h
    apply hD0
    change yy = -yy - coeff W.a₁ * xx - coeff W.a₃ at h
    dsimp [D]
    linear_combination h
  refine ⟨hY, ?_⟩
  change infinityResidue ((W.baseChange W.FunctionField).slope xx xx yy yy * xx / yy) _
  rw [Affine.slope_of_Y_ne rfl hY]
  let N := 3 * xx ^ 2 + 2 * coeff W.a₂ * xx + coeff W.a₄ - coeff W.a₁ * yy
  change infinityResidue (N / (yy - (-yy - coeff W.a₁ * xx - coeff W.a₃)) * xx / yy) _
  rw [show yy - (-yy - coeff W.a₁ * xx - coeff W.a₃) = D by dsimp [D]; ring]
  rw [show N / D * xx / yy = (N / xx ^ 2) / (D * yy / xx ^ 3) by field_simp]
  apply infinityResidue.div _ hD (by norm_num)
  rw [show N / xx ^ 2 = coeff 3 + (coeff 2 * coeff W.a₂) * (1 / xx) +
    coeff W.a₄ * (1 / xx ^ 2) - coeff W.a₁ * (yy / xx ^ 2) by
      dsimp only [N]; rw [map_ofNat, map_ofNat]; field_simp <;> ring]
  have h := (((infinityResidue.const (W := W) 3).add
    (((infinityResidue.const (W := W) 2).mul (infinityResidue.const (W := W) W.a₂)).mul ht)).add
    ((infinityResidue.const (W := W) W.a₄).mul hu)).sub
    ((infinityResidue.const (W := W) W.a₁).mul hs)
  simpa only [mul_zero, add_zero, sub_zero] using h

private theorem genericPoint_leading [DecidableEq W.FunctionField] (n : ℕ) (hn : 0 < n) :
    ∃ (x y : W.FunctionField) (h : (W.baseChange W.FunctionField).Nonsingular x y),
      n • genericPoint W = .some x y h ∧
      infinityResidue (x / ffX W) ((n : F)⁻¹ ^ 2) ∧
      infinityResidue (y / ffY W) ((n : F)⁻¹ ^ 3) := by
  let xx := ffX W
  let yy := ffY W
  have hxx : infinityResidue (xx / xx) (1 : F) := by
    rw [div_self (ffX_nonzero (W := W))]
    simpa only [map_one] using infinityResidue.const (W := W) (1 : F)
  have hyy : infinityResidue (yy / yy) (1 : F) := by
    rw [div_self (ffY_nonzero (W := W))]
    simpa only [map_one] using infinityResidue.const (W := W) (1 : F)
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | h0
    · have hxy : (W.baseChange W.FunctionField).Nonsingular xx yy := by
        apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp (ff_equation W)
        change (W.map (algebraMap F W.FunctionField)).Δ ≠ 0
        rw [map_Δ]
        exact (map_ne_zero_iff _ (algebraMap F W.FunctionField).injective).mpr
          (W.coe_Δ' ▸ W.Δ'.ne_zero)
      exact ⟨xx, yy, hxy, by simp [genericPoint, xx, yy], by simpa using hxx, by simpa using hyy⟩
    rcases eq_or_ne n 1 with rfl | h1
    · obtain ⟨hY, hSlope⟩ := infinityResidue_tangent (W := W)
      obtain ⟨hX, hYY⟩ := infinityResidue_add_formula (u := xx) hxx hyy hxx hSlope
      rw [succ_nsmul, one_nsmul]
      unfold genericPoint
      rw [Affine.Point.add_some (fun h => hY h.2)]
      exact ⟨_, _, _, rfl, by norm_num at hX ⊢; exact hX, by norm_num at hYY ⊢; exact hYY⟩
    have hn2 : 2 ≤ n := by omega
    have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hnS : (n : F) + 1 ≠ 0 := by exact_mod_cast show n + 1 ≠ 0 by omega
    have hS : (n : F)⁻¹ ^ 2 ≠ 1 := by
      intro h
      have h' : (n : F) ^ 2 = 1 := by field_simp at h; linear_combination -h
      have h'' : n ^ 2 = 1 := by exact_mod_cast h'
      nlinarith
    obtain ⟨x, y, hxy, hp, hx, hy⟩ := ih (by omega)
    obtain ⟨hneq, hSlope⟩ := infinityResidue_secant hx hy hxx hyy hS
    let l := ((n : F)⁻¹ ^ 3 - 1) / ((n : F)⁻¹ ^ 2 - 1)
    have hl : l = ((n : F) ^ 2 + (n : F) + 1) / ((n : F) * ((n : F) + 1)) := by
      have hnSq : (1 : F) - (n : F)^2 ≠ 0 := by
        intro he
        have he' : (n : F)^2 = 1 := (sub_eq_zero.mp he).symm
        have he'' : n^2 = 1 := by exact_mod_cast he'
        nlinarith
      dsimp [l]
      field_simp [sub_ne_zero.mpr hS, hnSq]
      ring
    have hxcoeff : l ^ 2 - (n : F)⁻¹ ^ 2 - 1 = ((n : F) + 1)⁻¹ ^ 2 := by
      rw [hl]
      field_simp
      ring
    have hycoeff : l * ((n : F)⁻¹ ^ 2 - (l ^ 2 - (n : F)⁻¹ ^ 2 - 1)) - (n : F)⁻¹ ^ 3 =
        ((n : F) + 1)⁻¹ ^ 3 := by
      rw [hxcoeff, hl]
      field_simp
      ring
    have hSlope' : infinityResidue
        ((W.baseChange W.FunctionField).slope x xx y yy * xx / yy) l := by
      rw [Affine.slope_of_X_ne hneq]
      exact hSlope
    obtain ⟨hX, hY⟩ := infinityResidue_add_formula hx hy hxx hSlope'
    rw [hxcoeff] at hX
    rw [hycoeff] at hY
    rw [succ_nsmul, hp]
    unfold genericPoint
    rw [Affine.Point.add_some (fun h => hneq h.1)]
    exact ⟨_, _, _, rfl, by simpa only [Nat.cast_succ] using hX,
      by simpa only [Nat.cast_succ] using hY⟩

end LeadingMultiples

end OMA.Mo131700

namespace OMA.Mo131700

open scoped Classical WithZero

section TorsionLocal

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private def pointX {L : Type*} [Field L] {U : Affine L} : U.Point → L
  | .zero => 0
  | .some x _ _ => x

private noncomputable def multipleX (W : Affine F) [W.IsElliptic] (n : ℕ) :
    W.FunctionField := pointX (n • genericPoint W)

private theorem multipleX_translate (n : ℕ) (R : W.Point) :
    translateFF R (multipleX W n) =
      pointX (n • genericPoint W + constantPoint W (n • R)) := by
  have hx (P : (W.baseChange W.FunctionField).Point) :
      translateFF R (pointX P) = pointX (ffPointMap (translateFF R) P) := by
    cases P <;> simp [pointX, ffPointMap, Affine.Point.map]
  rw [multipleX, hx, map_nsmul, translateFF_generic, nsmul_add, map_nsmul]

private theorem multipleX_residue (n : ℕ) (hn : 0 < n) :
    infinityResidue (multipleX W n / ffX W) ((n : F)⁻¹ ^ 2) := by
  obtain ⟨x, y, h, hp, hx, _⟩ := genericPoint_leading (W := W) n hn
  rw [multipleX, hp]
  exact hx

private theorem shiftedMultipleX_residues (n : ℕ) (hn : 0 < n) {a b : F}
    (h : W.Nonsingular a b) :
    let X := ffX W
    let Y := ffY W
    let C := algebraMap F W.FunctionField
    let f := pointX (n • genericPoint W + constantPoint W (.some a b h))
    let A := 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b
    let B := 2 * b + W.a₁ * a + W.a₃
    infinityResidue f a ∧
      infinityResidue ((f - C a) / (Y / X ^ 2)) (-(B * (n : F))) ∧
      (B = 0 → infinityResidue ((f - C a) / (1 / X)) (A * (n : F) ^ 2)) := by
  dsimp only
  let X := ffX W
  let Y := ffY W
  let C := algebraMap F W.FunctionField
  let U := W.baseChange W.FunctionField
  let A := 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b
  let B := 2 * b + W.a₁ * a + W.a₃
  let m : F := n
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hX : X ≠ 0 := ffX_nonzero
  have hY : Y ≠ 0 := ffY_nonzero
  obtain ⟨x, y, hxy, hp, hx, hy⟩ := genericPoint_leading (W := W) n hn
  let d := x - C a
  let z := y - C b
  have h1X : infinityResidue (1 / X) (0 : F) := by
    simpa only [zpow_neg_one, zpow_zero, mul_one, one_div] using
      (infinityResidue_monomial (W := W) (i := -1) (j := 0) (by decide))
  have h1Y : infinityResidue (1 / Y) (0 : F) := by
    simpa only [zpow_zero, zpow_neg_one, one_mul, one_div] using
      (infinityResidue_monomial (W := W) (i := 0) (j := -1) (by decide))
  have hXY : infinityResidue (X / Y) (0 : F) := by
    simpa only [zpow_one, zpow_neg_one, div_eq_mul_inv] using
      (infinityResidue_monomial (W := W) (i := 1) (j := -1) (by decide))
  have hYX : infinityResidue (Y / X ^ 2) (0 : F) := by
    apply infinityResidue.small
    change functionInfinityVal W (ffY W / ffX W ^ 2) < 1
    rw [map_div₀, map_pow, functionInfinityVal_Y, functionInfinityVal_X,
      ← WithZero.exp_nsmul, ← WithZero.exp_sub]
    decide
  have hd : infinityResidue (d / X) (m⁻¹ ^ 2) := by
    rw [show d / X = x / X - C a * (1 / X) by dsimp [d]; rw [sub_div, mul_one_div]]
    simpa only [mul_zero, sub_zero] using hx.sub ((infinityResidue.const a).mul h1X)
  have hz : infinityResidue (z / Y) (m⁻¹ ^ 3) := by
    rw [show z / Y = y / Y - C b * (1 / Y) by dsimp [z]; rw [sub_div, mul_one_div]]
    simpa only [mul_zero, sub_zero] using hy.sub ((infinityResidue.const b).mul h1Y)
  have ha : m⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hm)
  have hd0 : d ≠ 0 := by
    intro e
    have hd' := hd.val ha
    simp [e] at hd'
  have hax : C a ≠ x := fun e => hd0 (sub_eq_zero.mpr e.symm)
  have heq : U.Equation (C a) (C b) :=
    (W.map_equation C.injective a b).mpr h.1
  let s := U.slope (C a) x (C b) y
  let u := U.addX (C a) x s
  have hu : pointX (n • genericPoint W + constantPoint W (.some a b h)) = u := by
    rw [hp, add_comm, constantPoint_some]
    erw [Affine.Point.add_some (fun e => hax e.1)]
    rfl
  have hformula : (u - C a) * d ^ 2 = C A * d - C B * z := by
    have hh := translatedX_sub_mul_sq heq hxy.1 hax
    rw [show (C a - x) ^ 2 = d ^ 2 by dsimp [d]; ring] at hh
    simpa [u, A, B, U, C, s, d, z, map_add, map_sub, map_mul, map_pow, map_ofNat] using hh
  have hrewrite : u - C a = (C A * d - C B * z) / d ^ 2 :=
    (eq_div_iff (pow_ne_zero _ hd0)).mpr hformula
  have hfirst : infinityResidue ((u - C a) / (Y / X ^ 2)) (-(B * m)) := by
    rw [hrewrite, show (C A * d - C B * z) / d ^ 2 / (Y / X ^ 2) =
      (C A * (d / X) * (X / Y) - C B * (z / Y)) / ((d / X) * (d / X)) by
        field_simp [hX, hY, hd0] <;> field_simp [hX, hY, hd0] <;> ring]
    have hr := (((infinityResidue.const A).mul hd).mul hXY).sub
      ((infinityResidue.const B).mul hz)
    have hres := hr.div (hd.mul hd) (mul_ne_zero ha ha)
    convert hres using 1
    simp only [mul_zero, zero_sub]
    field_simp
  rw [hu]
  refine ⟨?_, hfirst, ?_⟩
  · have hr := (infinityResidue.const (W := W) a).add (hfirst.mul hYX)
    change infinityResidue (C a + ((u - C a) / (Y / X ^ 2)) * (Y / X ^ 2)) _ at hr
    rw [div_mul_cancel₀ _ (div_ne_zero hY (pow_ne_zero _ hX)), add_sub_cancel] at hr
    simpa only [mul_zero, add_zero] using hr
  · intro hB
    change B = 0 at hB
    change infinityResidue ((u - C a) / (1 / X)) (A * m ^ 2)
    rw [hrewrite, hB, map_zero, zero_mul, sub_zero,
      show C A * d / d ^ 2 / (1 / X) = C A / (d / X) by field_simp [hX, hd0] <;> field_simp [hX, hd0] <;> ring]
    convert (infinityResidue.const (W := W) A).div hd ha using 1
    field_simp

end TorsionLocal

section TorsionOrders

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private theorem infinityResidue.log_div {f g : W.FunctionField} {c : F} {k : ℤ}
    (h : infinityResidue (f / g) c) (hc : c ≠ 0) (hg : pointVal 0 g = WithZero.exp k) :
    WithZero.log (pointVal 0 f) = k := by
  have he := h.val hc
  rw [map_div₀, hg, div_eq_one_iff_eq WithZero.exp_ne_zero] at he
  rw [he, WithZero.log_exp]

private theorem infinityResidue.log {f : W.FunctionField} {c : F}
    (h : infinityResidue f c) (hc : c ≠ 0) :
    WithZero.log (pointVal 0 f) = 0 := by rw [h.val hc, WithZero.log_one]

private theorem infinityVal_localScales :
    pointVal 0 (ffY W / ffX W ^ 2) = WithZero.exp (-1 : ℤ) ∧
      pointVal 0 (1 / ffX W) = WithZero.exp (-2 : ℤ) := by
  constructor
  · rw [pointVal_zero, map_div₀, map_pow, functionInfinityVal_Y, functionInfinityVal_X,
      ← WithZero.exp_nsmul, ← WithZero.exp_sub]
    rfl
  · rw [pointVal_zero, map_div₀, map_one, functionInfinityVal_X, ← WithZero.exp_zero,
      ← WithZero.exp_sub]
    rfl

private theorem natCast_sq_ne_one (n : ℕ) (hn : 2 ≤ n) : (n : F) ^ 2 ≠ 1 := by
  intro he
  have he' : n ^ 2 = 1 := by exact_mod_cast he
  nlinarith

private theorem natCast_inv_sq_ne_one (n : ℕ) (hn : 2 ≤ n) : (n : F)⁻¹ ^ 2 ≠ 1 := by
  intro h
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply natCast_sq_ne_one (F := F) n hn
  field_simp at h
  linear_combination -h

private theorem shiftedMultipleX_log_sub (n : ℕ) (hn : 2 ≤ n) {a b c d : F}
    (h : W.Nonsingular a b) (h' : W.Nonsingular c d) :
    let R : W.Point := .some a b h
    let S : W.Point := .some c d h'
    let f := pointX (n • genericPoint W + constantPoint W S)
    let g := pointX (genericPoint W + constantPoint W R)
    WithZero.log (pointVal 0 (f - g)) =
      -(if S = R then 1 else 0) - (if S = -R then 1 else 0) := by
  let R : W.Point := .some a b h
  let S : W.Point := .some c d h'
  let f := pointX (n • genericPoint W + constantPoint W S)
  let g := pointX (genericPoint W + constantPoint W R)
  let X := ffX W
  let Y := ffY W
  let C := algebraMap F W.FunctionField
  let A := 3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * b
  let B := 2 * b + W.a₁ * a + W.a₃
  let D := 2 * d + W.a₁ * c + W.a₃
  let m : F := n
  have hm1 : m ≠ 1 := by
    change (n : F) ≠ 1
    exact_mod_cast show n ≠ 1 by omega
  have hmp : m + 1 ≠ 0 := by
    change (n : F) + 1 ≠ 0
    exact_mod_cast show n + 1 ≠ 0 by omega
  have he : c = a ↔ S = R ∨ S = -R := Affine.Point.X_eq_iff
  have hf := shiftedMultipleX_residues n (by omega) h'
  have hg := shiftedMultipleX_residues 1 (by decide) h
  change infinityResidue f c ∧ infinityResidue ((f - C c) / (Y / X ^ 2)) (-(D * m)) ∧ _ at hf
  change infinityResidue g a ∧ infinityResidue ((g - C a) / (Y / X ^ 2)) (-(B * (↑(1 : ℕ) : F))) ∧ _ at hg
  change WithZero.log (pointVal 0 (f - g)) = -(if S = R then 1 else 0) - (if S = -R then 1 else 0)
  by_cases hca : c = a
  · subst c
    have hdifference (t : W.FunctionField) :
        (f - g) / t = (f - C a) / t - (g - C a) / t := by rw [← sub_div]; ring
    have hneg : -R = R ↔ B = 0 := by
      change -(Affine.Point.some a b h) = Affine.Point.some a b h ↔ B = 0
      simp only [Affine.Point.neg_some, Affine.Point.some.injEq, true_and]
      change -b - W.a₁ * a - W.a₃ = b ↔ B = 0
      dsimp [B]
      constructor <;> intro hh <;> linear_combination -hh
    by_cases hB : B = 0
    · have hR := hneg.mpr hB
      have hSR : S = R := (he.mp rfl).elim id (fun hh => hh.trans hR)
      have hD : D = 0 := by
        have hdb : d = b := (Affine.Point.some.inj hSR).2
        simpa only [D, hdb] using hB
      have hf2 := hf.2.2 hD
      have hg2 := hg.2.2 hB
      have hdb : d = b := (Affine.Point.some.inj hSR).2
      change infinityResidue ((f - C a) / (1 / X))
        ((3 * a ^ 2 + 2 * W.a₂ * a + W.a₄ - W.a₁ * d) * m ^ 2) at hf2
      rw [hdb] at hf2
      change infinityResidue ((f - C a) / (1 / X)) (A * m ^ 2) at hf2
      change infinityResidue ((g - C a) / (1 / X)) (A * (↑(1 : ℕ) : F) ^ 2) at hg2
      have hA : A ≠ 0 := by
        rcases (Affine.nonsingular_iff' a b).mp h |>.2 with hA | hB'
        · apply sub_ne_zero.mpr
          exact Ne.symm (sub_ne_zero.mp hA)
        · exact False.elim (hB' hB)
      have hh : infinityResidue ((f - g) / (1 / X)) (A * (m ^ 2 - 1)) := by
        rw [hdifference]
        convert hf2.sub hg2 using 1
        push_cast
        ring
      rw [hh.log_div (mul_ne_zero hA (sub_ne_zero.mpr (natCast_sq_ne_one n hn)))
        (infinityVal_localScales (W := W)).2, if_pos hSR, if_pos (hSR.trans hR.symm)]
      norm_num
    · have hR : -R ≠ R := fun hR => hB (hneg.mp hR)
      rcases he.mp rfl with hSR | hSR
      · have hdb : d = b := (Affine.Point.some.inj hSR).2
        have hD : D = B := by simp [D, B, hdb]
        have hh : infinityResidue ((f - g) / (Y / X ^ 2)) (-(B * (m - 1))) := by
          rw [hdifference]
          convert hf.2.1.sub hg.2.1 using 1
          rw [hD]
          push_cast
          ring
        rw [hh.log_div (neg_ne_zero.mpr (mul_ne_zero hB (sub_ne_zero.mpr hm1)))
          (infinityVal_localScales (W := W)).1, if_pos hSR,
          if_neg (fun h' => hR (h'.symm.trans hSR))]
        norm_num
      · have hdb : d = W.negY a b := (Affine.Point.some.inj (by
          simpa only [R, S, Affine.Point.neg_some] using hSR)).2
        have hD : D = -B := by simp only [D, B, hdb, Affine.negY]; ring
        have hh : infinityResidue ((f - g) / (Y / X ^ 2)) (B * (m + 1)) := by
          rw [hdifference]
          convert hf.2.1.sub hg.2.1 using 1
          rw [hD]
          push_cast
          ring
        rw [hh.log_div (mul_ne_zero hB hmp) (infinityVal_localScales (W := W)).1,
          if_neg (fun h' => hR (hSR.symm.trans h')), if_pos hSR]
        norm_num
  · have hSR : S ≠ R := fun hh => hca (he.mpr (Or.inl hh))
    have hSR' : S ≠ -R := fun hh => hca (he.mpr (Or.inr hh))
    rw [(hf.1.sub hg.1).log (sub_ne_zero.mpr hca), if_neg hSR, if_neg hSR']
    norm_num

private noncomputable def torsionDifference (W : Affine F) [W.IsElliptic] (n : ℕ) :
    W.FunctionField := multipleX W n - multipleX W 1

private theorem normalizedTorsionDifference (n : ℕ) (hn : 2 ≤ n) :
    infinityResidue (torsionDifference W n / ffX W) ((n : F)⁻¹ ^ 2 - 1) := by
  unfold torsionDifference
  rw [sub_div]
  have h := (multipleX_residue (W := W) n (by omega)).sub (multipleX_residue (W := W) 1 (by decide))
  simpa only [Nat.cast_one, inv_one, one_pow] using h

private theorem torsionDifference_ne_zero (n : ℕ) (hn : 2 ≤ n) :
    torsionDifference W n ≠ 0 := by
  intro h
  have hh := (normalizedTorsionDifference (W := W) n hn).val
    (sub_ne_zero.mpr (natCast_inv_sq_ne_one n hn))
  simp [h] at hh

private theorem torsionDifference_log (n : ℕ) (hn : 2 ≤ n) (R : W.Point) :
    WithZero.log (pointVal R (torsionDifference W n)) =
      2 * (if n • R = 0 then 1 else 0) -
        (if (n - 1) • R = 0 then 1 else 0) -
        (if (n + 1) • R = 0 then 1 else 0) + 2 * (if R = 0 then 1 else 0) := by
  have hminus : (n - 1) • R = 0 ↔ n • R = R := by
    have he : n • R = (n - 1) • R + R := by
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [he]
    exact ⟨fun h => by rw [h, zero_add], fun h => add_right_cancel (h.trans (zero_add R).symm)⟩
  have hplus : (n + 1) • R = 0 ↔ n • R = -R := by rw [succ_nsmul, eq_neg_iff_add_eq_zero]
  rw [if_congr hminus rfl rfl, if_congr hplus rfl rfl]
  have hX : pointVal (0 : W.Point) (ffX W) = WithZero.exp (2 : ℤ) := by
    rw [pointVal_zero, functionInfinityVal_X]
  by_cases hR : R = 0
  · subst R
    rw [(normalizedTorsionDifference (W := W) n hn).log_div
      (sub_ne_zero.mpr (natCast_inv_sq_ne_one n hn)) hX]
    simp
  · rw [if_neg hR, mul_zero, add_zero]
    have ht : pointVal R (torsionDifference W n) =
        pointVal 0 (translateFF R (torsionDifference W n)) := by rw [pointVal_translate, zero_add]
    rw [ht, torsionDifference, map_sub,
      multipleX_translate, multipleX_translate, one_nsmul, one_nsmul]
    cases R with
    | zero => exact (hR rfl).elim
    | some a b hab =>
      have hg := (shiftedMultipleX_residues (W := W) 1 (by decide) hab).1
      simp only [one_nsmul] at hg
      cases hS : n • (Affine.Point.some a b hab) with
      | zero =>
        change WithZero.log (pointVal 0 (pointX (n • genericPoint W + constantPoint W 0) -
          pointX (genericPoint W + constantPoint W (.some a b hab)))) =
          2 * (if (0 : W.Point) = 0 then 1 else 0) -
          (if (0 : W.Point) = .some a b hab then 1 else 0) -
          (if (0 : W.Point) = -(.some a b hab) then 1 else 0)
        have hneg : (0 : W.Point) ≠ -Affine.Point.some a b hab := by
          intro h
          exact hR (neg_eq_zero.mp h.symm)
        rw [if_pos rfl, if_neg (fun he => hR he.symm), if_neg hneg, map_zero, add_zero]
        let g := pointX (genericPoint W + constantPoint W (.some a b hab))
        have hsmall : infinityResidue (1 / ffX W) (0 : F) := by
          apply infinityResidue.small
          rw [← pointVal_zero, (infinityVal_localScales (W := W)).2]
          decide
        have hz : infinityResidue (g / ffX W) (0 : F) := by
          have hp := hg.mul hsmall
          simpa only [mul_zero, mul_one_div] using hp
        have h := (multipleX_residue (W := W) n (by omega)).sub hz
        rw [← sub_div, sub_zero] at h
        change WithZero.log (pointVal 0 (multipleX W n - g)) = 2
        exact h.log_div (pow_ne_zero _ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))) hX
      | some c d hcd =>
        rw [if_neg (Affine.Point.some_ne_zero hcd), mul_zero, zero_sub]
        simpa only [one_nsmul] using shiftedMultipleX_log_sub n hn hab hcd

end TorsionOrders

section TorsionGroupPrelude

variable {G : Type*} [AddCommGroup G]

private abbrev nTorsion (G : Type*) [AddCommGroup G] (n : ℕ) := AddSubgroup.torsionBy G (n : ℤ)

private theorem bezout_zsmul {m n : ℕ} (h : m.Coprime n) :
    ∃ a b : ℤ, ∀ x : G, a • (m • x) + b • (n • x) = x := by
  refine ⟨Int.gcdA m n, Int.gcdB m n, fun x => ?_⟩
  have he := Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)
  rw [Int.gcd_natCast_natCast, h.gcd_eq_one, Nat.cast_one] at he
  rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm _ (m : ℤ),
    mul_comm _ (n : ℤ), ← add_zsmul, ← he, one_zsmul]

private theorem torsionCard_coprime {m n : ℕ} (h : m.Coprime n) :
    Nat.card (nTorsion G (m * n)) = Nat.card (nTorsion G m) * Nat.card (nTorsion G n) := by
  obtain ⟨a, b, hab⟩ := bezout_zsmul (G := G) h
  let add : nTorsion G m × nTorsion G n → nTorsion G (m * n) := fun u =>
    ⟨(u.1 : G) + (u.2 : G), AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [nsmul_add]
      have hm := AddSubgroup.torsionBy.nsmul_iff.mp u.1.property
      have hn := AddSubgroup.torsionBy.nsmul_iff.mp u.2.property
      have hm' : (m * n) • (u.1 : G) = 0 := by rw [mul_comm, mul_nsmul', hm, smul_zero]
      have hn' : (m * n) • (u.2 : G) = 0 := by rw [mul_nsmul', hn, smul_zero]
      rw [hm', hn', add_zero])⟩
  have hinj : Function.Injective add := by
    intro u v huv
    have he : (u.1 : G) + (u.2 : G) = (v.1 : G) + (v.2 : G) := congrArg Subtype.val huv
    have hd : (u.1 : G) - v.1 = (v.2 : G) - u.2 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (v.2 : G)]
      exact he
    have hm : m • ((u.1 : G) - v.1) = 0 := by
      rw [nsmul_sub, AddSubgroup.torsionBy.nsmul_iff.mp u.1.property,
        AddSubgroup.torsionBy.nsmul_iff.mp v.1.property, sub_zero]
    have hn : n • ((u.1 : G) - v.1) = 0 := by
      rw [hd, nsmul_sub, AddSubgroup.torsionBy.nsmul_iff.mp u.2.property,
        AddSubgroup.torsionBy.nsmul_iff.mp v.2.property, sub_zero]
    have hh := hab ((u.1 : G) - v.1)
    rw [hm, hn, smul_zero, smul_zero, add_zero] at hh
    have h1 := sub_eq_zero.mp hh.symm
    have h2 := add_left_cancel (h1 ▸ he)
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hsurj : Function.Surjective add := by
    intro u
    have hu := AddSubgroup.torsionBy.nsmul_iff.mp u.property
    refine ⟨(⟨b • (n • (u : G)), AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩,
      ⟨a • (m • (u : G)), AddSubgroup.torsionBy.nsmul_iff.mpr ?_⟩), Subtype.ext ?_⟩
    · rw [smul_comm m b, ← mul_nsmul', hu, smul_zero]
    · rw [smul_comm n a, ← mul_nsmul', mul_comm n m, hu, smul_zero]
    · change b • (n • (u : G)) + a • (m • (u : G)) = u
      rw [add_comm, hab]
  rw [← Nat.card_congr (Equiv.ofBijective add ⟨hinj, hsurj⟩), Nat.card_prod]

end TorsionGroupPrelude

section TorsionCount

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {W : Affine F} [W.IsElliptic]

private theorem torsionOne_card {G : Type*} [AddCommGroup G] :
    Nat.card (nTorsion G 1) = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨0⟩⟩
  have hx : (x : G) = 0 := by
    simpa only [one_nsmul] using AddSubgroup.torsionBy.nsmul_iff.mp x.property
  have hy : (y : G) = 0 := by
    simpa only [one_nsmul] using AddSubgroup.torsionBy.nsmul_iff.mp y.property
  exact hx.trans hy.symm

private theorem torsionSet_finite (n : ℕ) (hn : 0 < n) :
    {R : W.Point | n • R = 0}.Finite := by
  rcases eq_or_ne n 1 with rfl | h1
  · simpa only [one_nsmul, Set.ofPred_eq_eq_singleton] using Set.finite_singleton (0 : W.Point)
  have hn' : 2 ≤ n := by omega
  have hS := (function_product_formula (torsionDifference_ne_zero (W := W) n hn')).1
  apply hS.subset
  intro R hR
  change n • R = 0 at hR
  have hR' : WithZero.log (pointVal R (torsionDifference W n)) = 2 := by
    rcases eq_or_ne R 0 with rfl | h0
    · rw [torsionDifference_log n hn']
      simp
    · have hm : (n - 1) • R ≠ 0 := by
        intro hm
        have he : n • R = (n - 1) • R + R := by
          rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        exact h0 (by rw [hm, zero_add, hR] at he; exact he.symm)
      have hp : (n + 1) • R ≠ 0 := by rw [succ_nsmul, hR, zero_add]; exact h0
      rw [torsionDifference_log n hn', if_pos hR, if_neg h0, if_neg hm, if_neg hp]
      norm_num
  change WithZero.log (pointVal R (torsionDifference W n)) ≠ 0
  rw [hR']
  decide

private theorem torsionIndicator_finsum (n : ℕ) (hn : 0 < n) :
    (∑ᶠ R : W.Point, (if n • R = 0 then (1 : ℤ) else 0)) = Nat.card (nTorsion W.Point n) := by
  let T := {R : W.Point | n • R = 0}
  have hT : T.Finite := torsionSet_finite n hn
  have hs : Function.support (fun R : W.Point => if n • R = 0 then (1 : ℤ) else 0) = T := by
    ext R
    by_cases hh : n • R = 0 <;> simp [T, Function.mem_support, hh]
  rw [finsum_eq_finsetSum_of_support_subset _ (by rw [hs, hT.coe_toFinset])]
  have hcard : Nat.card (nTorsion W.Point n) = T.ncard := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun R => AddSubgroup.torsionBy.nsmul_iff)
  rw [hcard, Set.ncard_eq_toFinset_card T hT]
  rw [show (∑ R ∈ hT.toFinset, if n • R = 0 then (1 : ℤ) else 0) =
    ∑ _ ∈ hT.toFinset, (1 : ℤ) by
      apply Finset.sum_congr rfl
      intro R hR
      have he : n • R = 0 := hT.mem_toFinset.mp hR
      rw [if_pos he]]
  simp

/- The product formula sums the orders of x(nP) minus x(P). Local orders come
   from the kernels of multiplication by n, n - 1, and n + 1. -/
private theorem torsionCard_recurrence (n : ℕ) (hn : 2 ≤ n) :
    2 * (Nat.card (nTorsion W.Point n) : ℤ) -
      (Nat.card (nTorsion W.Point (n - 1)) : ℤ) -
      (Nat.card (nTorsion W.Point (n + 1)) : ℤ) + 2 = 0 := by
  let I (k : ℕ) (R : W.Point) : ℤ := if k • R = 0 then 1 else 0
  have hI (k : ℕ) (hk : 0 < k) : (Function.support (I k)).Finite := by
    apply (torsionSet_finite (W := W) k hk).subset
    intro R hR
    by_contra hh
    exact hR (if_neg hh)
  let A : W.Point → ℤ := fun R => 2 * I n R
  have hA : (Function.support A).Finite := by
    apply (hI n (by omega)).subset
    intro R hR he
    exact hR (by change 2 * I n R = 0; rw [show I n R = 0 from he, mul_zero])
  have hm := hI (n - 1) (by omega)
  have hp := hI (n + 1) (by omega)
  have h1 := hI 1 (by decide)
  let B : W.Point → ℤ := fun R => 2 * I 1 R
  have hB : (Function.support B).Finite := by
    apply h1.subset
    intro R hR he
    exact hR (by change 2 * I 1 R = 0; rw [show I 1 R = 0 from he, mul_zero])
  have h := (function_product_formula (torsionDifference_ne_zero (W := W) n hn)).2
  have he : (fun R => WithZero.log (pointVal R (torsionDifference W n))) =
      ((A - I (n - 1)) - I (n + 1)) + B := by
    funext R
    simpa only [Pi.add_apply, Pi.sub_apply, A, B, I, one_nsmul] using torsionDifference_log n hn R
  have hAM : (Function.support (A - I (n - 1))).Finite :=
    (hA.union hm).subset (Function.support_sub _ _)
  have hAMP : (Function.support ((A - I (n - 1)) - I (n + 1))).Finite :=
    (hAM.union hp).subset (Function.support_sub _ _)
  rw [he] at h
  change (∑ᶠ R, (((A - I (n - 1)) - I (n + 1)) R + B R)) = 0 at h
  rw [finsum_add_distrib hAMP hB] at h
  change (∑ᶠ R, ((A - I (n - 1)) R - I (n + 1) R)) + (∑ᶠ R, B R) = 0 at h
  rw [finsum_sub_distrib hAM hp] at h
  change (∑ᶠ R, (A R - I (n - 1) R)) - (∑ᶠ R, I (n + 1) R) + (∑ᶠ R, B R) = 0 at h
  rw [finsum_sub_distrib hA hm] at h
  change (∑ᶠ R, 2 * I n R) - (∑ᶠ R, I (n - 1) R) - (∑ᶠ R, I (n + 1) R) +
    (∑ᶠ R, 2 * I 1 R) = 0 at h
  rw [← mul_finsum' _ _ (hI n (by omega)), ← mul_finsum' _ _ h1] at h
  have hcount (k : ℕ) (hk : 0 < k) :
      (∑ᶠ R, I k R) = (Nat.card (nTorsion W.Point k) : ℤ) := torsionIndicator_finsum k hk
  rw [hcount n (by omega), hcount (n - 1) (by omega), hcount (n + 1) (by omega),
    hcount 1 (by decide), torsionOne_card, Nat.cast_one, mul_one] at h
  exact h

/- Coprime decomposition at six determines the initial count at two. -/
private theorem torsionTwo_card : Nat.card (nTorsion W.Point 2) = 4 := by
  let N (k : ℕ) := Nat.card (nTorsion W.Point k)
  have h1 : N 1 = 1 := torsionOne_card
  have hrec (k : ℕ) (hk : 2 ≤ k) :
      2 * (N k : ℤ) - (N (k - 1) : ℤ) - (N (k + 1) : ℤ) + 2 = 0 :=
    torsionCard_recurrence k hk
  have h2 := hrec 2 (by decide)
  have h3 := hrec 3 (by decide)
  have h4 := hrec 4 (by decide)
  have h5 := hrec 5 (by decide)
  norm_num [h1] at h2 h3 h4 h5
  have hthree : (N 3 : ℤ) = 2 * (N 2 : ℤ) + 1 := by linarith only [h2]
  have hsix : (N 6 : ℤ) = 5 * (N 2 : ℤ) + 16 := by linarith only [h2, h3, h4, h5]
  have hcop : N 6 = N 2 * N 3 := torsionCard_coprime (G := W.Point) (m := 2) (n := 3) (by decide)
  have hcop' : (N 6 : ℤ) = (N 2 : ℤ) * (N 3 : ℤ) := by exact_mod_cast hcop
  rw [hthree, hsix] at hcop'
  have hfactor : ((N 2 : ℤ) - 4) * ((N 2 : ℤ) + 2) = 0 := by nlinarith only [hcop']
  change N 2 = 4
  rcases mul_eq_zero.mp hfactor with h | h <;> omega

private theorem torsionCard_eq_sq (n : ℕ) (hn : 0 < n) :
    Nat.card (nTorsion W.Point n) = n ^ 2 := by
  let N (k : ℕ) := Nat.card (nTorsion W.Point k)
  have h (k : ℕ) : N (k + 1) = (k + 1) ^ 2 ∧ N (k + 2) = (k + 2) ^ 2 := by
    induction k with
    | zero => exact ⟨torsionOne_card, torsionTwo_card⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr : 2 * (N (k + 2) : ℤ) - (N (k + 1) : ℤ) -
          (N (k + 3) : ℤ) + 2 = 0 := torsionCard_recurrence (k + 2) (by omega)
      rw [ih.1, ih.2] at hr
      have hh : (N (k + 3) : ℤ) = ((k + 3 : ℕ) : ℤ) ^ 2 := by
        push_cast at hr ⊢
        nlinarith only [hr]
      exact_mod_cast hh
  simpa only [Nat.sub_add_cancel hn] using (h (n - 1)).1

end TorsionCount

section TorsionGroup

variable {G : Type*} [AddCommGroup G]

private theorem torsionLift_exists {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hc : ∀ n : ℕ, 0 < n → Nat.card (nTorsion G n) = n ^ 2) (P : G) (hP : m • P = 0) :
    ∃ Q : G, (m * p) • Q = 0 ∧ p • Q = P := by
  let f : nTorsion G (m * p) →+ nTorsion G m :=
    { toFun := fun x => ⟨p • (x : G), AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← mul_nsmul']
        exact AddSubgroup.torsionBy.nsmul_iff.mp x.property)⟩
      map_zero' := Subtype.ext (nsmul_zero _)
      map_add' := fun x y => Subtype.ext (nsmul_add ..) }
  let e : f.ker ≃ nTorsion G p :=
    { toFun := fun x => ⟨x.1.1, AddSubgroup.torsionBy.nsmul_iff.mpr
        (congrArg Subtype.val (AddMonoidHom.mem_ker.mp x.property))⟩
      invFun := fun x =>
        ⟨⟨x.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
            rw [mul_nsmul', AddSubgroup.torsionBy.nsmul_iff.mp x.property, smul_zero])⟩,
          AddMonoidHom.mem_ker.mpr (Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Finite (nTorsion G (m * p)) := Nat.finite_of_card_ne_zero (by
    rw [hc _ (Nat.mul_pos hm hp)]; positivity)
  letI : Finite (nTorsion G m) := Nat.finite_of_card_ne_zero (by rw [hc _ hm]; positivity)
  have hs := AddMonoidHom.surjective_of_card_ker_le_div f (by
    rw [Nat.card_congr e, hc _ hp, hc _ hm, hc _ (Nat.mul_pos hm hp), mul_pow,
      Nat.mul_div_cancel_left _ (pow_pos hm _)])
  obtain ⟨Q, hQ⟩ := hs ⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩
  exact ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mp Q.property, congrArg Subtype.val hQ⟩

private theorem torsionPair_prime {p : ℕ} (hp : p.Prime)
    (hc : Nat.card (nTorsion G p) = p ^ 2) :
    ∃ P Q : G, p • P = 0 ∧ p • Q = 0 ∧
      ∀ i j : ℤ, i • P + j • Q = 0 → (p : ℤ) ∣ i ∧ (p : ℤ) ∣ j := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let T := nTorsion G p
  letI : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  letI : Finite T := Nat.finite_of_card_ne_zero (by change Nat.card (nTorsion G p) ≠ 0; rw [hc]; exact pow_ne_zero _ hp.ne_zero)
  letI : Fintype T := Fintype.ofFinite T
  have hdim : Module.finrank (ZMod p) T = 2 := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := T)
    rw [← Nat.card_eq_fintype_card, ZMod.card] at h
    change Nat.card (nTorsion G p) = _ at h
    rw [hc] at h
    exact Nat.pow_right_injective hp.two_le h.symm
  let b := Module.finBasisOfFinrankEq (ZMod p) T hdim
  let P : T := b 0
  let Q : T := b 1
  refine ⟨P, Q, AddSubgroup.torsionBy.nsmul_iff.mp P.property,
    AddSubgroup.torsionBy.nsmul_iff.mp Q.property, ?_⟩
  intro i j h
  have h' : i • P + j • Q = (0 : T) := Subtype.ext h
  rw [← Int.cast_smul_eq_zsmul (ZMod p), ← Int.cast_smul_eq_zsmul (ZMod p)] at h'
  have hi := congrArg (fun x : T => b.repr x 0) h'
  have hj := congrArg (fun x : T => b.repr x 1) h'
  change b.repr ((i : ZMod p) • b 0 + (j : ZMod p) • b 1) 0 = b.repr 0 0 at hi
  change b.repr ((i : ZMod p) • b 0 + (j : ZMod p) • b 1) 1 = b.repr 0 1 at hj
  simp [Finsupp.single_apply, Fin.isValue] at hi hj
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd i p).mp hi,
    (ZMod.intCast_zmod_eq_zero_iff_dvd j p).mp hj⟩

private theorem torsionPair_coprime {m p : ℕ} (h : m.Coprime p)
    {P Q U V : G} (hP : m • P = 0) (hQ : m • Q = 0) (hU : p • U = 0) (hV : p • V = 0)
    (hm : ∀ i j : ℤ, i • P + j • Q = 0 → (m : ℤ) ∣ i ∧ (m : ℤ) ∣ j)
    (hp : ∀ i j : ℤ, i • U + j • V = 0 → (p : ℤ) ∣ i ∧ (p : ℤ) ∣ j) :
    (m * p) • (P + U) = 0 ∧ (m * p) • (Q + V) = 0 ∧
      ∀ i j : ℤ, i • (P + U) + j • (Q + V) = 0 →
        ((m * p : ℕ) : ℤ) ∣ i ∧ ((m * p : ℕ) : ℤ) ∣ j := by
  have kill {X Y : G} (hx : m • X = 0) (hy : p • Y = 0) : (m * p) • (X + Y) = 0 := by
    have hx' : (m * p) • X = 0 := by rw [mul_comm, mul_nsmul', hx, smul_zero]
    have hy' : (m * p) • Y = 0 := by rw [mul_nsmul', hy, smul_zero]
    rw [nsmul_add, hx', hy', add_zero]
  refine ⟨kill hP hU, kill hQ hV, ?_⟩
  intro i j hr
  have he : (i • P + j • Q) + (i • U + j • V) = 0 := by
    rw [zsmul_add, zsmul_add] at hr
    convert hr using 1
    abel
  have hz : i • P + j • Q = -(i • U + j • V) := eq_neg_iff_add_eq_zero.mpr he
  obtain ⟨a, b, hab⟩ := bezout_zsmul (G := G) h
  have hnsmul {n : ℕ} {X Y : G} (hx : n • X = 0) (hy : n • Y = 0) :
      n • (i • X + j • Y) = 0 := by
    rw [nsmul_add, smul_comm n i, smul_comm n j, hx, hy, smul_zero, smul_zero, add_zero]
  have hl := hnsmul hP hQ
  have hr' := hnsmul hU hV
  have hp' : p • (i • P + j • Q) = 0 := by rw [hz, smul_neg, hr', neg_zero]
  have hleft := hab (i • P + j • Q)
  rw [hl, hp', smul_zero, smul_zero, add_zero] at hleft
  have hright : i • U + j • V = 0 := by simpa only [← hleft, zero_add] using he
  obtain ⟨hi, hj⟩ := hm i j hleft.symm
  obtain ⟨hi', hj'⟩ := hp i j hright
  have hc : IsCoprime (m : ℤ) (p : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast, h.gcd_eq_one])
  rw [Nat.cast_mul]
  exact ⟨hc.mul_dvd hi hi', hc.mul_dvd hj hj'⟩

private theorem torsionPair_of_card (hc : ∀ n : ℕ, 0 < n → Nat.card (nTorsion G n) = n ^ 2)
    (n : ℕ) (hn : 0 < n) :
    ∃ P Q : G, n • P = 0 ∧ n • Q = 0 ∧
      ∀ i j : ℤ, i • P + j • Q = 0 → (n : ℤ) ∣ i ∧ (n : ℤ) ∣ j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst n
      exact ⟨0, 0, by simp, by simp, fun i j _ => by simp⟩
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
    rw [mul_comm] at hn ⊢
    have hm : 0 < m := Nat.pos_of_ne_zero (fun he => by simp [he] at hn)
    have hp' : 0 < p := hp.pos
    by_cases hm1 : m = 1
    · subst m
      simpa only [one_mul] using torsionPair_prime hp (hc p hp')
    have hlt : m < p * m := by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    obtain ⟨P, Q, hP, hQ, hPQ⟩ := ih m hlt hm
    by_cases hdiv : p ∣ m
    · obtain ⟨P', hP', hpP⟩ := torsionLift_exists hm hp' hc P hP
      obtain ⟨Q', hQ', hpQ⟩ := torsionLift_exists hm hp' hc Q hQ
      refine ⟨P', Q', hP', hQ', ?_⟩
      intro i j h
      have hsmall : i • P + j • Q = 0 := by
        have ht := congrArg (fun X : G => p • X) h
        rwa [nsmul_add, smul_comm p i, smul_comm p j, hpP, hpQ, smul_zero] at ht
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hPQ i j hsmall
      obtain ⟨k, hk⟩ := hdiv
      have hk0 : (k : ℤ) ≠ 0 := by
        have hk' : k ≠ 0 := by intro he; simp [hk, he] at hm
        exact_mod_cast hk'
      have hcast : (m : ℤ) = (k : ℤ) * (p : ℤ) := by rw [hk, Nat.cast_mul, mul_comm]
      have hshift (t : ℤ) (X Y : G) (hXY : p • X = Y) :
          ((m : ℤ) * t) • X = ((k : ℤ) * t) • Y := by
        rw [hcast, mul_right_comm, mul_zsmul, natCast_zsmul, hXY]
      rw [ha, hb, hshift a P' P hpP, hshift b Q' Q hpQ] at h
      obtain ⟨ha', hb'⟩ := hPQ _ _ h
      rw [hcast] at ha' hb'
      rw [Nat.cast_mul, ha, hb]
      exact ⟨mul_dvd_mul_left _ (Int.dvd_of_mul_dvd_mul_left hk0 ha'),
        mul_dvd_mul_left _ (Int.dvd_of_mul_dvd_mul_left hk0 hb')⟩
    · obtain ⟨U, V, hU, hV, hUV⟩ := torsionPair_prime hp (hc p hp')
      exact ⟨P + U, Q + V,
        torsionPair_coprime ((hp.coprime_iff_not_dvd.mpr hdiv).symm) hP hQ hU hV hPQ hUV⟩

private theorem torsionPair_fin (hc : ∀ n : ℕ, 0 < n → Nat.card (nTorsion G n) = n ^ 2)
    (n : ℕ) (hn : 0 < n) :
    ∃ P Q : G, n • P = 0 ∧ n • Q = 0 ∧
      Function.Injective (fun ij : Fin n × Fin n => ij.1.val • P + ij.2.val • Q) := by
  obtain ⟨P, Q, hP, hQ, hrel⟩ := torsionPair_of_card hc n hn
  refine ⟨P, Q, hP, hQ, ?_⟩
  intro u v he
  have he' : u.1.val • P + u.2.val • Q = v.1.val • P + v.2.val • Q := he
  have hz : ((u.1.val : ℤ) - (v.1.val : ℤ)) • P +
      ((u.2.val : ℤ) - (v.2.val : ℤ)) • Q = 0 := by
    rw [sub_zsmul, sub_zsmul, natCast_zsmul, natCast_zsmul, natCast_zsmul, natCast_zsmul]
    rw [show u.1.val • P + -(v.1.val • P) + (u.2.val • Q + -(v.2.val • Q)) =
      (u.1.val • P + u.2.val • Q) - (v.1.val • P + v.2.val • Q) by abel, he', sub_self]
  have hdvd := hrel _ _ hz
  have heq {a b : Fin n} (hd : (n : ℤ) ∣ (a.val : ℤ) - (b.val : ℤ)) : a = b := by
    have hh : (b.val : ℤ) ≡ (a.val : ℤ) [ZMOD (n : ℤ)] := Int.modEq_iff_dvd.mpr hd
    change (b.val : ℤ) % (n : ℤ) = (a.val : ℤ) % (n : ℤ) at hh
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b.isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast a.isLt)] at hh
    exact Fin.ext (by exact_mod_cast hh.symm)
  exact Prod.ext (heq hdvd.1) (heq hdvd.2)

end TorsionGroup

private theorem exists_independent_torsion (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (n : ℕ) (hn : 2 < n) :
    ∃ P Q : (E.baseChange K).toAffine.Point, n • P = 0 ∧ n • Q = 0 ∧
      Function.Injective (fun ij : Fin n × Fin n => ij.1.val • P + ij.2.val • Q) := by
  let W := (E.baseChange K).toAffine
  letI : W.IsElliptic := by
    change (E.map (algebraMap ℚ K)).IsElliptic
    infer_instance
  exact torsionPair_fin (G := W.Point) (fun k hk => torsionCard_eq_sq (W := W) k hk) n (by omega)

end OMA.Mo131700

open OMA.S_mo_131700 (torsionField)

theorem OMA.solution : type_of% @OMA.S_mo_131700.main := by
  intro E hE n hn ζ hζ
  apply IntermediateField.adjoin_le_iff.mpr
  rw [Set.singleton_subset_iff]
  rcases lt_or_ge 2 n with h | h
  · obtain ⟨P, Q, hP, hQ, hind⟩ := Mo131700.exists_independent_torsion E n h
    obtain ⟨c, hc, hmem⟩ :=
      Mo131700.primitive_torsion_scalar_of_independent E h P Q hP hQ hind
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨k, _, rfl⟩ := hc.eq_pow_of_pow_eq_one hζ.pow_eq_one
    exact pow_mem hmem k
  · have he : n = 1 ∨ n = 2 := by omega
    rcases he with he | he
    · subst n
      rw [IsPrimitiveRoot.one_right_iff.mp hζ]
      exact (torsionField E 1).one_mem
    · subst n
      rw [hζ.eq_neg_one_of_two_right]
      exact (torsionField E 2).neg_mem (torsionField E 2).one_mem
