import OMAStatements.S_mo_18722
import Mathlib

open TensorProduct Quaternion

namespace OMA.P_mo_18722

/-! ## Step 1: The quadratic field Q(sqrt 2) -/

structure QSqrt2 : Type where
  re : ℚ
  im : ℚ
  deriving DecidableEq

namespace QSqrt2

lemma ext {x y : QSqrt2} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QSqrt2 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QSqrt2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QSqrt2 :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma q110 : (0 : QSqrt2).re = 0 := rfl
@[simp] lemma q46 : (0 : QSqrt2).im = 0 := rfl
@[simp] lemma re_one : (1 : QSqrt2).re = 1 := rfl
@[simp] lemma q44 : (1 : QSqrt2).im = 0 := rfl
@[simp] lemma q103 (x y : QSqrt2) : (x + y).re = x.re + y.re := rfl
@[simp] lemma q41 (x y : QSqrt2) : (x + y).im = x.im + y.im := rfl
@[simp] lemma q106 (x : QSqrt2) : (-x).re = -x.re := rfl
@[simp] lemma q43 (x : QSqrt2) : (-x).im = -x.im := rfl
@[simp] lemma q109 (x y : QSqrt2) : (x - y).re = x.re - y.re := rfl
@[simp] lemma q45 (x y : QSqrt2) : (x - y).im = x.im - y.im := rfl
@[simp] lemma q105 (x y : QSqrt2) : (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl
@[simp] lemma q42 (x y : QSqrt2) : (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing QSqrt2 where
  add_assoc a b c := by apply ext <;> simp <;> ring
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp <;> ring
  neg_add_cancel a := by apply ext <;> simp
  sub_eq_add_neg a b := by apply ext <;> simp <;> ring
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  mul_comm a b := by apply ext <;> simp <;> ring
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Nontrivial QSqrt2 :=
  ⟨⟨0, 1, fun h => by have := congrArg QSqrt2.re h; norm_num at this⟩⟩

noncomputable def toReal : QSqrt2 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [q105, q42, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination -((x.im : ℝ) * (y.im : ℝ) * hsq)

lemma toReal_injective : Function.Injective toReal := by
  intro x y h
  have h0 : toReal (x - y) = 0 := by rw [map_sub, h, sub_self]
  simp only [toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, q109, q45] at h0
  by_cases him : x.im - y.im = 0
  · have hre : x.re - y.re = 0 := by
      have himR : ((x.im - y.im : ℚ) : ℝ) = 0 := by exact_mod_cast him
      rw [himR, zero_mul, add_zero] at h0
      exact_mod_cast h0
    apply ext <;> linarith
  · exfalso
    have hsqrt : Real.sqrt 2 = (((-(x.re - y.re) / (x.im - y.im) : ℚ)) : ℝ) := by
      have himR : (x.im : ℝ) - (y.im : ℝ) ≠ 0 := by exact_mod_cast him
      push_cast at h0 ⊢
      field_simp [himR]
      linarith
    exact absurd hsqrt (irrational_sqrt_two.ne_rat _)

lemma q65 {x : QSqrt2} (hx : x ≠ 0) : x.re ^ 2 - 2 * x.im ^ 2 ≠ 0 := by
  intro h
  have hreal : toReal x * toReal ⟨x.re, -x.im⟩ = 0 := by
    have hre : ((x.re : ℝ) ^ 2 - 2 * (x.im : ℝ) ^ 2) = 0 := by exact_mod_cast h
    simp only [toReal, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Rat.cast_neg]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination hre - (x.im : ℝ) ^ 2 * hsq
  rcases mul_eq_zero.mp hreal with h1 | h2
  · exact hx (toReal_injective (by simpa using h1))
  · have hconj : (⟨x.re, -x.im⟩ : QSqrt2) = 0 := toReal_injective (by simpa using h2)
    have hre : x.re = 0 := congrArg QSqrt2.re hconj
    have him : -x.im = 0 := congrArg QSqrt2.im hconj
    exact hx (ext hre (neg_eq_zero.mp him))

noncomputable instance : Inv QSqrt2 :=
  ⟨fun x => let n := x.re ^ 2 - 2 * x.im ^ 2; ⟨x.re / n, -x.im / n⟩⟩

noncomputable instance : Field QSqrt2 where
  inv_zero := by apply ext <;> simp [Inv.inv]
  mul_inv_cancel x hx := by
    have hn := q65 hx
    apply ext <;> simp [Inv.inv] <;> field_simp [hn] <;> ring
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

instance : CharZero QSqrt2 :=
  ⟨fun m n h => by have := congrArg toReal h; simpa using this⟩

lemma q145 {a b c d : QSqrt2}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hr : (toReal a) ^ 2 + (toReal b) ^ 2 + (toReal c) ^ 2 + (toReal d) ^ 2 = 0 := by
    have := congrArg toReal h
    simpa [map_add, map_pow, map_zero] using this
  have hsa := sq_nonneg (toReal a)
  have hsb := sq_nonneg (toReal b)
  have hsc := sq_nonneg (toReal c)
  have hsd := sq_nonneg (toReal d)
  have ha : toReal a = 0 := by nlinarith
  have hb : toReal b = 0 := by nlinarith
  have hc : toReal c = 0 := by nlinarith
  have hd : toReal d = 0 := by nlinarith
  refine ⟨toReal_injective (by simpa using ha), toReal_injective (by simpa using hb),
    toReal_injective (by simpa using hc), toReal_injective (by simpa using hd)⟩

def q49 : ℚ →+* QSqrt2 where
  toFun q := ⟨q, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := by apply ext <;> simp
  map_mul' _ _ := by apply ext <;> simp

lemma q50 : Function.Injective q49 := by
  intro a b h
  exact congrArg QSqrt2.re h

def q127 : QSqrt2 ≃+* QSqrt2 where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := by apply ext <;> simp
  right_inv x := by apply ext <;> simp
  map_mul' x y := by apply ext <;> simp; ring
  map_add' x y := by apply ext <;> simp; ring

@[simp] lemma q131 (x : QSqrt2) : q127 (q127 x) = x := by
  apply ext <;> simp [q127]

@[simp] lemma q130 (q : ℚ) : q127 (q49 q) = q49 q := by
  apply ext <;> simp [q127, q49]

@[simp] lemma q132 : q127 ⟨0, 1⟩ = -⟨0, 1⟩ := by
  apply ext <;> simp [q127]

end QSqrt2

/-! ## Step 2: Rational function fields Z = Q(t) and F2 = Q(sqrt 2)(t) -/

abbrev Z : Type := RatFunc ℚ
abbrev F2 : Type := RatFunc QSqrt2

section Fields

open scoped nonZeroDivisors Polynomial

noncomputable def q47 : Z →+* F2 :=
  RatFunc.mapRingHom (Polynomial.mapRingHom QSqrt2.q49) (by
    intro p hp
    rw [Submonoid.mem_comap]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    intro h0
    apply hp
    exact Polynomial.map_injective QSqrt2.q49 QSqrt2.q50 (by simpa using h0))

lemma q48 : Function.Injective q47 := by
  intro a b h
  induction a using RatFunc.induction_on with | f p1 q1 hq1 =>
  induction b using RatFunc.induction_on with | f p2 q2 hq2 =>
  simp only [q47, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div_ne_zero _ _ _ _ hq1,
    RatFunc.map_apply_div_ne_zero _ _ _ _ hq2] at h
  have hq1' : Polynomial.map QSqrt2.q49 q1 ≠ 0 :=
    fun h0 => hq1 (Polynomial.map_injective _ QSqrt2.q50 (by simpa using h0))
  have hq2' : Polynomial.map QSqrt2.q49 q2 ≠ 0 :=
    fun h0 => hq2 (Polynomial.map_injective _ QSqrt2.q50 (by simpa using h0))
  have h1 := (div_eq_div_iff (RatFunc.algebraMap_ne_zero hq1') (RatFunc.algebraMap_ne_zero hq2')).mp h
  rw [← map_mul, ← map_mul] at h1
  have h2 := RatFunc.algebraMap_injective QSqrt2 h1
  simp only [Polynomial.coe_mapRingHom, ← Polynomial.map_mul] at h2
  have h3 := Polynomial.map_injective _ QSqrt2.q50 h2
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero hq1) (RatFunc.algebraMap_ne_zero hq2)]
  rw [← map_mul, ← map_mul, h3]

noncomputable def q122 : Polynomial QSqrt2 ≃+* Polynomial QSqrt2 :=
  Polynomial.mapEquiv QSqrt2.q127

@[simp] lemma q126 (p : Polynomial QSqrt2) : q122 (q122 p) = p := by
  simp only [q122, Polynomial.mapEquiv_apply, Polynomial.map_map]
  rw [show (QSqrt2.q127 : QSqrt2 →+* QSqrt2).comp (QSqrt2.q127 : QSqrt2 →+* QSqrt2) =
      RingHom.id _ from RingHom.ext (fun x => by simp)]
  simp

@[simp] lemma q124 : q122 Polynomial.X = Polynomial.X := by
  simp [q122]

@[simp] lemma q123 (c : QSqrt2) : q122 (Polynomial.C c) = Polynomial.C (QSqrt2.q127 c) := by
  simp [q122]

noncomputable def q115 : F2 →+* F2 :=
  RatFunc.mapRingHom q122.toRingHom (by
    intro p hp
    rw [Submonoid.mem_comap]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp ⊢
    intro h0
    apply hp
    exact q122.injective (by simpa using h0))

lemma q116 (x : F2) : q115 (q115 x) = x := by
  induction x using RatFunc.induction_on with | f p q hq =>
  have hq' : q122 q ≠ 0 := fun h => hq (q122.injective (by simpa using h))
  simp only [q115, RatFunc.coe_mapRingHom_eq_coe_map, RingEquiv.toRingHom_eq_coe,
    RatFunc.map_apply_div_ne_zero _ _ _ _ hq, RatFunc.map_apply_div_ne_zero _ _ _ _ hq',
    RingHom.coe_coe, q126]

noncomputable def q114 : F2 ≃+* F2 where
  toFun := q115
  invFun := q115
  left_inv := q116
  right_inv := q116
  map_mul' := q115.map_mul
  map_add' := q115.map_add

@[simp] lemma q121 (x : F2) : q114 (q114 x) = x := q116 x

@[simp] lemma q118 : q114 RatFunc.X = RatFunc.X := by
  change q115 (algebraMap (Polynomial QSqrt2) F2 Polynomial.X) = _
  rw [← div_one (algebraMap (Polynomial QSqrt2) F2 Polynomial.X),
    ← map_one (algebraMap (Polynomial QSqrt2) F2),
    q115, RatFunc.coe_mapRingHom_eq_coe_map,
    RatFunc.map_apply_div_ne_zero _ _ _ _ (one_ne_zero : (1 : Polynomial QSqrt2) ≠ 0)]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, q124, map_one, div_one]
  rfl

@[simp] lemma q117 (c : QSqrt2) : q114 (RatFunc.C c) = RatFunc.C (QSqrt2.q127 c) := by
  change q115 (algebraMap (Polynomial QSqrt2) F2 (Polynomial.C c)) = _
  rw [← div_one (algebraMap (Polynomial QSqrt2) F2 (Polynomial.C c)),
    ← map_one (algebraMap (Polynomial QSqrt2) F2),
    q115, RatFunc.coe_mapRingHom_eq_coe_map,
    RatFunc.map_apply_div_ne_zero _ _ _ _ (one_ne_zero : (1 : Polynomial QSqrt2) ≠ 0)]
  simp [q123]

@[simp] lemma q119 (p : Polynomial QSqrt2) :
    q114 (algebraMap (Polynomial QSqrt2) F2 p) = algebraMap (Polynomial QSqrt2) F2 (q122 p) := by
  rw [← div_one (algebraMap (Polynomial QSqrt2) F2 p),
    ← map_one (algebraMap (Polynomial QSqrt2) F2)]
  change q115 _ = _
  rw [q115, RatFunc.coe_mapRingHom_eq_coe_map,
    RatFunc.map_apply_div_ne_zero _ _ _ _ (one_ne_zero : (1 : Polynomial QSqrt2) ≠ 0)]
  simp

@[simp] lemma q125 (r : Polynomial ℚ) :
    q122 (Polynomial.map QSqrt2.q49 r) = Polynomial.map QSqrt2.q49 r := by
  simp only [q122, Polynomial.mapEquiv_apply, Polynomial.map_map]
  rw [show (QSqrt2.q127 : QSqrt2 →+* QSqrt2).comp QSqrt2.q49 = QSqrt2.q49 from
    RingHom.ext (fun x => by simp)]

@[simp] lemma q120 (z : Z) : q114 (q47 z) = q47 z := by
  induction z using RatFunc.induction_on with | f p q hq =>
  have h1 : q47 (algebraMap (Polynomial ℚ) Z p / algebraMap (Polynomial ℚ) Z q) =
      algebraMap (Polynomial QSqrt2) F2 (Polynomial.map QSqrt2.q49 p) /
        algebraMap (Polynomial QSqrt2) F2 (Polynomial.map QSqrt2.q49 q) := by
    rw [q47, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div_ne_zero _ _ _ _ hq]
    rfl
  rw [h1, map_div₀, q119, q119, q125, q125]

lemma q67 (p : Polynomial QSqrt2) :
    ∃ p1 p2 : Polynomial ℚ,
      p = Polynomial.map QSqrt2.q49 p1 + Polynomial.C ⟨0, 1⟩ * Polynomial.map QSqrt2.q49 p2 := by
  refine ⟨∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).re,
    ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).im, ?_⟩
  ext n
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  by_cases hn : n ∈ p.support
  · simp only [hn, ↓reduceIte]
    dsimp [QSqrt2.q49]
    apply QSqrt2.ext <;> simp only [QSqrt2.q103, QSqrt2.q41, QSqrt2.q105, QSqrt2.q42] <;> ring
  · simp only [hn, ↓reduceIte, mul_zero, add_zero]
    rw [Polynomial.notMem_support_iff] at hn
    exact hn

lemma q68 {p : Polynomial QSqrt2} (hp : q122 p = p) :
    ∃ p0 : Polynomial ℚ, p = Polynomial.map QSqrt2.q49 p0 := by
  rcases q67 p with ⟨p1, p2, rfl⟩
  refine ⟨p1, ?_⟩
  have hsig : q122 (Polynomial.map QSqrt2.q49 p1 +
      Polynomial.C ⟨0, 1⟩ * Polynomial.map QSqrt2.q49 p2) =
      Polynomial.map QSqrt2.q49 p1 -
        Polynomial.C ⟨0, 1⟩ * Polynomial.map QSqrt2.q49 p2 := by
    simp only [map_add, map_mul, q123, QSqrt2.q132, Polynomial.C_neg,
      q125]
    ring
  rw [hsig] at hp
  have hzero : 2 * (Polynomial.C (⟨0, 1⟩ : QSqrt2) * Polynomial.map QSqrt2.q49 p2) = 0 := by
    linear_combination -hp
  have hc2 : (2 : Polynomial QSqrt2) ≠ 0 := two_ne_zero
  have hcs : Polynomial.C (⟨0, 1⟩ : QSqrt2) ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial QSqrt2 => q.coeff 0) h
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero (congrArg QSqrt2.im this)
  have hm0 : Polynomial.map QSqrt2.q49 p2 = 0 := by
    rcases mul_eq_zero.mp hzero with h2 | hrest
    · exact absurd h2 hc2
    · rcases mul_eq_zero.mp hrest with hs | hm
      · exact absurd hs hcs
      · exact hm
  simp [hm0]

lemma q16 {x : F2} (hx : q114 x = x) :
    ∃ z : Z, q47 z = x := by
  let d : Polynomial QSqrt2 := x.denom * q122 x.denom
  have hd_ne : d ≠ 0 := mul_ne_zero (RatFunc.denom_ne_zero x)
    (fun h => RatFunc.denom_ne_zero x (q122.injective (by simpa using h)))
  have hd_fix : q122 d = d := by
    simp [d, map_mul, mul_comm]
  let n : Polynomial QSqrt2 := x.num * q122 x.denom
  have hx_eq : x = algebraMap _ F2 n / algebraMap _ F2 d := by
    rw [← RatFunc.num_div_denom x]
    have hs_ne : algebraMap (Polynomial QSqrt2) F2 (q122 x.denom) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (fun h => RatFunc.denom_ne_zero x (q122.injective (by simpa using h)))
    simp only [n, d, map_mul]
    field_simp [hs_ne, RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)]
  have hn_fix : q122 n = n := by
    have hsig : q114 x = algebraMap _ F2 (q122 n) / algebraMap _ F2 d := by
      conv_lhs => rw [hx_eq, map_div₀, q119, q119, hd_fix]
    rw [hx, hx_eq] at hsig
    have hda : algebraMap (Polynomial QSqrt2) F2 d ≠ 0 := RatFunc.algebraMap_ne_zero hd_ne
    exact RatFunc.algebraMap_injective QSqrt2 ((div_eq_div_iff hda hda).mp hsig.symm |> fun h =>
      mul_right_cancel₀ hda h)
  rcases q68 hn_fix with ⟨n0, hn0⟩
  rcases q68 hd_fix with ⟨d0, hd0⟩
  have hd0_ne : d0 ≠ 0 := fun h => hd_ne (by simp [hd0, h])
  refine ⟨algebraMap (Polynomial ℚ) Z n0 / algebraMap (Polynomial ℚ) Z d0, ?_⟩
  simp only [q47, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div_ne_zero _ _ _ _ hd0_ne,
    Polynomial.coe_mapRingHom, ← hn0, ← hd0, hx_eq]

lemma q14 (x : F2) :
    ∃ z1 z2 : Z, x = q47 z1 + RatFunc.C ⟨0, 1⟩ * q47 z2 := by
  let y1 : F2 := (x + q114 x) / 2
  let y2 : F2 := (x - q114 x) / (2 * RatFunc.C ⟨0, 1⟩)
  have hy1 : q114 y1 = y1 := by
    simp [y1, map_div₀, map_add, map_ofNat, add_comm]
  have hy2 : q114 y2 = y2 := by
    simp only [y2, map_div₀, map_sub, map_mul, map_ofNat, q117, QSqrt2.q132,
      map_neg, q121]
    have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
      rw [← map_zero RatFunc.C]
      exact RatFunc.C_injective.ne (fun h => one_ne_zero (congrArg QSqrt2.im h))
    field_simp [hc]
    ring
  rcases q16 hy1 with ⟨z1, hz1⟩
  rcases q16 hy2 with ⟨z2, hz2⟩
  refine ⟨z1, z2, ?_⟩
  rw [hz1, hz2]
  have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
    rw [← map_zero RatFunc.C]
    exact RatFunc.C_injective.ne (fun h => one_ne_zero (congrArg QSqrt2.im h))
  dsimp [y1, y2]
  field_simp [hc]
  ring

lemma q15 {z1 z2 : Z}
    (h : q47 z1 + RatFunc.C ⟨0, 1⟩ * q47 z2 = 0) : z1 = 0 ∧ z2 = 0 := by
  have hs := congrArg q114 h
  simp only [map_add, map_mul, q120, q117, QSqrt2.q132, map_neg, map_zero] at hs
  have h1 : 2 * q47 z1 = 0 := by linear_combination h + hs
  have hz1 : z1 = 0 := q48 (by
    rcases mul_eq_zero.mp h1 with h2 | hz
    · exact absurd h2 two_ne_zero
    · simpa using hz)
  rw [hz1, map_zero, zero_add] at h
  have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
    rw [← map_zero RatFunc.C]
    exact RatFunc.C_injective.ne (fun h => one_ne_zero (congrArg QSqrt2.im h))
  have hz2 : z2 = 0 := q48 (by
    rcases mul_eq_zero.mp h with hc0 | hz
    · exact absurd hc0 hc
    · simpa using hz)
  exact ⟨hz1, hz2⟩

lemma q71 {p0 p1 p2 p3 : Polynomial QSqrt2}
    (h : p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + p3 ^ 2 = 0) :
    p0 = 0 ∧ p1 = 0 ∧ p2 = 0 ∧ p3 = 0 := by
  by_contra hne
  let N := max (max p0.natDegree p1.natDegree) (max p2.natDegree p3.natDegree)
  have hcoeff := congrArg (fun p : Polynomial QSqrt2 => p.coeff (N + N)) h
  have hsq : ∀ p : Polynomial QSqrt2, p.natDegree ≤ N →
      (p ^ 2).coeff (N + N) = (p.coeff N) ^ 2 := by
    intro p hp
    rw [sq, sq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (N, N)]
    · intro ⟨i, j⟩ hij hne_ij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      by_cases hi : N < i
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
      · have hne' : i ≠ N ∨ j ≠ N := by contrapose! hne_ij; exact Prod.ext hne_ij.1 hne_ij.2
        have hj : N < j := by rcases hne' with h | h <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hj), mul_zero]
    · simp
  have hc0 : (p0.coeff N) ^ 2 + (p1.coeff N) ^ 2 + (p2.coeff N) ^ 2 + (p3.coeff N) ^ 2 = 0 := by
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hcoeff
    rw [hsq p0 (le_trans (le_max_left _ _) (le_max_left _ _)),
      hsq p1 (le_trans (le_max_right _ _) (le_max_left _ _)),
      hsq p2 (le_trans (le_max_left _ _) (le_max_right _ _)),
      hsq p3 (le_trans (le_max_right _ _) (le_max_right _ _))] at hcoeff
    exact hcoeff
  obtain ⟨c0, c1, c2, c3⟩ := QSqrt2.q145 hc0
  have hzero_of : ∀ p : Polynomial QSqrt2, p.natDegree = N → p.coeff N = 0 → p = 0 := by
    intro p hdeg hcz
    by_contra hp0
    rw [← hdeg] at hcz
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hcz
  by_cases hN : N = 0
  · have hd0 : p0.natDegree = N := by dsimp [N] at hN ⊢; omega
    have hd1 : p1.natDegree = N := by dsimp [N] at hN ⊢; omega
    have hd2 : p2.natDegree = N := by dsimp [N] at hN ⊢; omega
    have hd3 : p3.natDegree = N := by dsimp [N] at hN ⊢; omega
    exact hne ⟨hzero_of p0 hd0 c0, hzero_of p1 hd1 c1,
      hzero_of p2 hd2 c2, hzero_of p3 hd3 c3⟩
  · have hpos : p0.natDegree = N ∨ p1.natDegree = N ∨ p2.natDegree = N ∨ p3.natDegree = N := by
      dsimp [N]; omega
    rcases hpos with hp | hp | hp | hp
    · exact absurd (hzero_of p0 hp c0) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of p1 hp c1) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of p2 hp c2) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of p3 hp c3) (fun h0 => by simp [h0] at hp; exact hN hp.symm)

lemma q17 {a b c d : F2}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let D := a.denom * b.denom * c.denom * d.denom
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (RatFunc.denom_ne_zero a) (RatFunc.denom_ne_zero b))
    (RatFunc.denom_ne_zero c)) (RatFunc.denom_ne_zero d)
  have hDa : algebraMap (Polynomial QSqrt2) F2 D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hmul : (D * (a.num * (b.denom * c.denom * d.denom))) = 0 ∨ True := Or.inr trivial
  let pa := a.num * (b.denom * c.denom * d.denom)
  let pb := b.num * (a.denom * c.denom * d.denom)
  let pc := c.num * (a.denom * b.denom * d.denom)
  let pd := d.num * (a.denom * b.denom * c.denom)
  have ha_eq : algebraMap (Polynomial QSqrt2) F2 D * a = algebraMap _ F2 pa := by
    conv_lhs => rw [← RatFunc.num_div_denom a]
    simp only [D, pa, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero a)]
  have hb_eq : algebraMap (Polynomial QSqrt2) F2 D * b = algebraMap _ F2 pb := by
    conv_lhs => rw [← RatFunc.num_div_denom b]
    simp only [D, pb, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero b)]
  have hc_eq : algebraMap (Polynomial QSqrt2) F2 D * c = algebraMap _ F2 pc := by
    conv_lhs => rw [← RatFunc.num_div_denom c]
    simp only [D, pc, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero c)]
  have hd_eq : algebraMap (Polynomial QSqrt2) F2 D * d = algebraMap _ F2 pd := by
    conv_lhs => rw [← RatFunc.num_div_denom d]
    simp only [D, pd, map_mul]
    field_simp [RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero d)]
  have hsumF : algebraMap (Polynomial QSqrt2) F2 (pa ^ 2 + pb ^ 2 + pc ^ 2 + pd ^ 2) = 0 := by
    simp only [map_add, map_pow, ← ha_eq, ← hb_eq, ← hc_eq, ← hd_eq]
    linear_combination (algebraMap (Polynomial QSqrt2) F2 D) ^ 2 * h
  have hsumP : pa ^ 2 + pb ^ 2 + pc ^ 2 + pd ^ 2 = 0 :=
    RatFunc.algebraMap_injective QSqrt2 (by simpa using hsumF)
  obtain ⟨hpa, hpb, hpc, hpd⟩ := q71 hsumP
  have ha0 : a = 0 := mul_left_cancel₀ hDa (by rw [ha_eq, hpa, map_zero, mul_zero])
  have hb0 : b = 0 := mul_left_cancel₀ hDa (by rw [hb_eq, hpb, map_zero, mul_zero])
  have hc0 : c = 0 := mul_left_cancel₀ hDa (by rw [hc_eq, hpc, map_zero, mul_zero])
  have hd0 : d = 0 := mul_left_cancel₀ hDa (by rw [hd_eq, hpd, map_zero, mul_zero])
  exact ⟨ha0, hb0, hc0, hd0⟩

end Fields

/-! ## Step 3: Quaternion algebras and the twisted algebra DAlg -/

abbrev Q : Type := Quaternion F2
abbrev QP : Type := Quaternion (Polynomial QSqrt2)

noncomputable def mapQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    Quaternion R →+* Quaternion S where
  toFun q := ⟨f q.re, f q.imI, f q.imJ, f q.imK⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> rfl
  map_mul' x y := by
    ext
    · simp only [Quaternion.re_mul, map_sub, map_mul]
      erw [Quaternion.re_mul]
    · simp only [Quaternion.imI_mul, map_sub, map_add, map_mul]
      erw [Quaternion.imI_mul]
    · simp only [Quaternion.imJ_mul, map_sub, map_add, map_mul]
      erw [Quaternion.imJ_mul]
    · simp only [Quaternion.imK_mul, map_sub, map_add, map_mul]
      erw [Quaternion.imK_mul]

@[simp] lemma q104 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).re = f q.re := rfl
@[simp] lemma q35 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).imI = f q.imI := rfl
@[simp] lemma q37 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).imJ = f q.imJ := rfl
@[simp] lemma q39 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : Quaternion R) :
    (mapQ f q).imK = f q.imK := rfl

lemma q57 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) (q : Quaternion R) :
    mapQ f (r • q) = f r • mapQ f q := by
  ext <;> simp

lemma q56 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : R) :
    mapQ f (algebraMap R (Quaternion R) r) = algebraMap S (Quaternion S) (f r) := by
  ext <;> simp

noncomputable def q133 : Q ≃+* Q where
  toFun := mapQ q114.toRingHom
  invFun := mapQ q114.toRingHom
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' := (mapQ q114.toRingHom).map_mul
  map_add' := (mapQ q114.toRingHom).map_add

@[simp] lemma q108 (q : Q) : (q133 q).re = q114 q.re := rfl
@[simp] lemma q36 (q : Q) : (q133 q).imI = q114 q.imI := rfl
@[simp] lemma q38 (q : Q) : (q133 q).imJ = q114 q.imJ := rfl
@[simp] lemma q40 (q : Q) : (q133 q).imK = q114 q.imK := rfl

lemma q135 (q : Q) :
    q133 q = ⟨q114 q.re, q114 q.imI, q114 q.imJ, q114 q.imK⟩ := rfl

@[simp] lemma q136 (q : Q) : q133 (q133 q) = q := by
  ext <;> simp

@[simp] lemma q137 (f : F2) (q : Q) :
    q133 (f • q) = q114 f • q133 q := by
  ext <;> simp

@[simp] lemma q134 (f : F2) :
    q133 (algebraMap F2 Q f) = algebraMap F2 Q (q114 f) := by
  ext <;> simp

structure DAlg : Type where
  fst : Q
  snd : Q

namespace DAlg

lemma ext {x y : DAlg} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

noncomputable instance : Zero DAlg := ⟨⟨0, 0⟩⟩
noncomputable instance : One DAlg := ⟨⟨1, 0⟩⟩
noncomputable instance : Add DAlg := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
noncomputable instance : Neg DAlg := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
noncomputable instance : Sub DAlg := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
noncomputable instance : Mul DAlg :=
  ⟨fun x y => ⟨x.fst * y.fst + (RatFunc.X : F2) • (x.snd * q133 y.snd),
    x.fst * y.snd + x.snd * q133 y.fst⟩⟩

@[simp] lemma q34 : (0 : DAlg).fst = 0 := rfl
@[simp] lemma q144 : (0 : DAlg).snd = 0 := rfl
@[simp] lemma q31 : (1 : DAlg).fst = 1 := rfl
@[simp] lemma q141 : (1 : DAlg).snd = 0 := rfl
@[simp] lemma q28 (x y : DAlg) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma q138 (x y : DAlg) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma q30 (x : DAlg) : (-x).fst = -x.fst := rfl
@[simp] lemma q140 (x : DAlg) : (-x).snd = -x.snd := rfl
@[simp] lemma q33 (x y : DAlg) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma q143 (x y : DAlg) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma q29 (x y : DAlg) :
    (x * y).fst = x.fst * y.fst + (RatFunc.X : F2) • (x.snd * q133 y.snd) := rfl
@[simp] lemma q139 (x y : DAlg) :
    (x * y).snd = x.fst * y.snd + x.snd * q133 y.fst := rfl

noncomputable instance : Ring DAlg where
  add_assoc a b c := by apply ext <;> simp [add_assoc]
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp [add_comm]
  neg_add_cancel a := by apply ext <;> simp
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    have q_smul_mul : ∀ (r : F2) (p q : Q), (r • p) * q = r • (p * q) := by
      intro r p q
      ext <;> simp <;> ring
    have q_mul_smul : ∀ (r : F2) (p q : Q), p * (r • q) = r • (p * q) := by
      intro r p q
      ext <;> simp <;> ring
    apply ext
    · simp only [q29, q139, map_add, map_mul,
        q136, add_mul, mul_add, smul_add, q_smul_mul, q_mul_smul, mul_assoc]
      abel
    · simp only [q29, q139, map_add, map_mul, q137, q118,
        q136, add_mul, mul_add, q_smul_mul, q_mul_smul, mul_assoc]
      abel
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  left_distrib a b c := by
    apply ext <;> simp only [q29, q139, q28, q138, map_add, mul_add, smul_add] <;> abel
  right_distrib a b c := by
    apply ext <;> simp only [q29, q139, q28, q138, add_mul, smul_add] <;> abel
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Nontrivial DAlg :=
  ⟨⟨0, 1, fun h => zero_ne_one (congrArg DAlg.fst h)⟩⟩

noncomputable instance : SMul Z DAlg :=
  ⟨fun z x => ⟨(q47 z) • x.fst, (q47 z) • x.snd⟩⟩

@[simp] lemma q32 (z : Z) (x : DAlg) : (z • x).fst = (q47 z) • x.fst := rfl
@[simp] lemma q142 (z : Z) (x : DAlg) : (z • x).snd = (q47 z) • x.snd := rfl

noncomputable instance : Algebra Z DAlg where
  algebraMap :=
    { toFun := fun z => ⟨algebraMap F2 Q (q47 z), 0⟩
      map_one' := by apply ext <;> simp
      map_zero' := by apply ext <;> simp
      map_add' := fun x y => by apply ext <;> simp
      map_mul' := fun x y => by apply ext <;> simp }
  commutes' z x := by
    apply ext
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, q29, mul_zero,
        map_zero, smul_zero, add_zero, zero_mul]
      exact Algebra.commutes _ _
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, q139, mul_zero,
        zero_mul, add_zero, zero_add, q134, q120]
      exact Algebra.commutes _ _
  smul_def' z x := by
    have hsm : ∀ (r : F2) (q : Q), r • q = algebraMap F2 Q r * q := by
      intro r q
      ext <;> simp
    apply ext
    · simpa [q29, map_zero, mul_zero, smul_zero, add_zero] using hsm (q47 z) x.fst
    · simpa [q139, map_zero, zero_mul, add_zero] using hsm (q47 z) x.snd

/-! ## Step 4: No zero divisors and DivisionRing DAlg -/

lemma q102 {a b : Quaternion QSqrt2} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have hnorm : a.normSq * b.normSq = 0 := by
    rw [← map_mul Quaternion.normSq a b, h, map_zero]
  have hn_nz : ∀ q : Quaternion QSqrt2, q ≠ 0 → q.normSq ≠ 0 := by
    intro q hq hqz
    have hsum : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 0 := by
      simpa [Quaternion.normSq_def', sq] using hqz
    obtain ⟨h1, h2, h3, h4⟩ := QSqrt2.q145 hsum
    exact hq (QuaternionAlgebra.ext h1 h2 h3 h4)
  rcases mul_eq_zero.mp hnorm with hna | hnb
  · exact hn_nz a ha hna
  · exact hn_nz b hb hnb

structure DPoly : Type where
  fst : QP
  snd : QP

lemma DPoly.ext {x y : DPoly} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h1; cases h2; rfl

noncomputable def q128 : QP →+* QP := mapQ q122.toRingHom

noncomputable def q60 (x y : DPoly) : DPoly :=
  ⟨x.fst * y.fst + (Polynomial.X : Polynomial QSqrt2) • (x.snd * q128 y.snd),
    x.fst * y.snd + x.snd * q128 y.fst⟩

noncomputable def q146 (x : DPoly) : DAlg :=
  ⟨mapQ (algebraMap (Polynomial QSqrt2) F2) x.fst,
    mapQ (algebraMap (Polynomial QSqrt2) F2) x.snd⟩

lemma q148 (x y : DPoly) : q146 (q60 x y) = q146 x * q146 y := by
  have hsig : ∀ q : QP,
      mapQ (algebraMap (Polynomial QSqrt2) F2) (q128 q) =
        q133 (mapQ (algebraMap (Polynomial QSqrt2) F2) q) := by
    intro q
    rw [q135]
    exact QuaternionAlgebra.ext
      (by simp [q128]) (by simp [q128]) (by simp [q128]) (by simp [q128])
  apply ext
  · simp only [q146, q60, map_add, map_mul, q57, RatFunc.algebraMap_X, q29, hsig]
  · simp only [q146, q60, map_add, map_mul, q139, hsig]

lemma q147 (x : DPoly) : q146 x = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    have h1 := congrArg DAlg.fst h
    have h2 := congrArg DAlg.snd h
    apply DPoly.ext
    · exact QuaternionAlgebra.ext
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.re h1))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.imI h1))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.imJ h1))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.imK h1))
    · exact QuaternionAlgebra.ext
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.re h2))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.imI h2))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.imJ h2))
        (RatFunc.algebraMap_injective QSqrt2 (by simpa [q146] using congrArg QuaternionAlgebra.imK h2))
  · intro h
    subst h
    apply ext <;> exact QuaternionAlgebra.ext (by simp [q146]) (by simp [q146])
      (by simp [q146]) (by simp [q146])

noncomputable def qdeg (q : QP) : ℕ :=
  max (max q.re.natDegree q.imI.natDegree) (max q.imJ.natDegree q.imK.natDegree)

noncomputable def q72 (q : QP) (n : ℕ) : Quaternion QSqrt2 :=
  ⟨q.re.coeff n, q.imI.coeff n, q.imJ.coeff n, q.imK.coeff n⟩

lemma q87 (q : QP) : q.re.natDegree ≤ qdeg q := le_trans (le_max_left _ _) (le_max_left _ _)
lemma q83 (q : QP) : q.imI.natDegree ≤ qdeg q := le_trans (le_max_right _ _) (le_max_left _ _)
lemma q84 (q : QP) : q.imJ.natDegree ≤ qdeg q := le_trans (le_max_left _ _) (le_max_right _ _)
lemma q85 (q : QP) : q.imK.natDegree ≤ qdeg q := le_trans (le_max_right _ _) (le_max_right _ _)

lemma q82 (n : ℕ) : q72 0 n = 0 :=
  QuaternionAlgebra.ext rfl rfl rfl rfl

lemma q76 (p q : QP) (n : ℕ) : q72 (p + q) n = q72 p n + q72 q n := by
  have h1 : (q72 (p + q) n).re = (q72 p n + q72 q n).re := by
    rw [Quaternion.re_add]; rfl
  have h2 : (q72 (p + q) n).imI = (q72 p n + q72 q n).imI := by
    rw [Quaternion.imI_add]; rfl
  have h3 : (q72 (p + q) n).imJ = (q72 p n + q72 q n).imJ := by
    rw [Quaternion.imJ_add]; rfl
  have h4 : (q72 (p + q) n).imK = (q72 p n + q72 q n).imK := by
    rw [Quaternion.imK_add]; rfl
  exact QuaternionAlgebra.ext h1 h2 h3 h4

lemma q73 (q : QP) (n : ℕ) :
    q72 ((Polynomial.X : Polynomial QSqrt2) • q) (n + 1) = q72 q n := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · change ((Polynomial.X : Polynomial QSqrt2) * q.re).coeff (n + 1) = q.re.coeff n
    exact Polynomial.coeff_X_mul q.re n
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imI).coeff (n + 1) = q.imI.coeff n
    exact Polynomial.coeff_X_mul q.imI n
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imJ).coeff (n + 1) = q.imJ.coeff n
    exact Polynomial.coeff_X_mul q.imJ n
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imK).coeff (n + 1) = q.imK.coeff n
    exact Polynomial.coeff_X_mul q.imK n

lemma q75 (q : QP) :
    q72 ((Polynomial.X : Polynomial QSqrt2) • q) 0 = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · change ((Polynomial.X : Polynomial QSqrt2) * q.re).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.re
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imI).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.imI
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imJ).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.imJ
  · change ((Polynomial.X : Polynomial QSqrt2) * q.imK).coeff 0 = 0
    exact Polynomial.coeff_X_mul_zero q.imK

lemma q77 (q : QP) {n : ℕ} (hn : qdeg q < n) : q72 q n = 0 := by
  exact QuaternionAlgebra.ext
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (q87 q) hn))
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (q83 q) hn))
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (q84 q) hn))
    (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (q85 q) hn))

lemma q74 (q : QP) {n : ℕ} (hn : qdeg q + 1 < n) :
    q72 ((Polynomial.X : Polynomial QSqrt2) • q) n = 0 := by
  cases n with
  | zero => exact q75 q
  | succ m =>
    rw [q73]
    exact q77 q (by omega)

lemma q81 (q : QP) (n : ℕ) :
    q72 (q128 q) n = mapQ QSqrt2.q127.toRingHom (q72 q n) := by
  have h1 : (q72 (q128 q) n).re = (mapQ QSqrt2.q127.toRingHom (q72 q n)).re := by
    rw [q104]; simp [q72, q128, q122, Polynomial.coeff_map]
  have h2 : (q72 (q128 q) n).imI = (mapQ QSqrt2.q127.toRingHom (q72 q n)).imI := by
    rw [q35]; simp [q72, q128, q122, Polynomial.coeff_map]
  have h3 : (q72 (q128 q) n).imJ = (mapQ QSqrt2.q127.toRingHom (q72 q n)).imJ := by
    rw [q37]; simp [q72, q128, q122, Polynomial.coeff_map]
  have h4 : (q72 (q128 q) n).imK = (mapQ QSqrt2.q127.toRingHom (q72 q n)).imK := by
    rw [q39]; simp [q72, q128, q122, Polynomial.coeff_map]
  exact QuaternionAlgebra.ext h1 h2 h3 h4

lemma q88 (q : QP) : qdeg (q128 q) = qdeg q := by
  simp only [qdeg, q128, q104, q35, q37, q39, RingEquiv.toRingHom_eq_coe]
  have hnd : ∀ p : Polynomial QSqrt2, (q122 p).natDegree = p.natDegree := fun p =>
    Polynomial.natDegree_map_eq_of_injective QSqrt2.q127.injective p
  simp [hnd]

lemma q129 {q : QP} (hq : q ≠ 0) : q128 q ≠ 0 := by
  intro h
  apply hq
  exact QuaternionAlgebra.ext
    (q122.injective (by simpa [q128] using congrArg QuaternionAlgebra.re h))
    (q122.injective (by simpa [q128] using congrArg QuaternionAlgebra.imI h))
    (q122.injective (by simpa [q128] using congrArg QuaternionAlgebra.imJ h))
    (q122.injective (by simpa [q128] using congrArg QuaternionAlgebra.imK h))

private lemma q69 {a b : Polynomial QSqrt2} {N1 N2 : ℕ}
    (ha : a.natDegree ≤ N1) (hb : b.natDegree ≤ N2) :
    (a * b).coeff (N1 + N2) = a.coeff N1 * b.coeff N2 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (N1, N2)]
  · intro ⟨i, j⟩ hij hne
    have hij' : i + j = N1 + N2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hne' : ¬ (i = N1 ∧ j = N2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    by_cases hi : N1 < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha hi), zero_mul]
    · have hj : N2 < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hj), mul_zero]
  · simp

private lemma q70 {a b : Polynomial QSqrt2} {N1 N2 n : ℕ}
    (ha : a.natDegree ≤ N1) (hb : b.natDegree ≤ N2) (hn : N1 + N2 < n) :
    (a * b).coeff n = 0 := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_zero]
  intro ⟨i, j⟩ hij
  have hij' : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : N1 < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha hi), zero_mul]
  · have hj : N2 < j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hj), mul_zero]

lemma q78 (p q : QP) :
    q72 (p * q) (qdeg p + qdeg q) = q72 p (qdeg p) * q72 q (qdeg q) := by
  have h1 : (q72 (p * q) (qdeg p + qdeg q)).re = (q72 p (qdeg p) * q72 q (qdeg q)).re := by
    rw [Quaternion.re_mul (q72 p (qdeg p)) (q72 q (qdeg q))]
    dsimp [q72]
    rw [Quaternion.re_mul p q]
    simp [q69 (q87 p) (q87 q),
      q69 (q83 p) (q83 q),
      q69 (q84 p) (q84 q),
      q69 (q85 p) (q85 q)]
  have h2 : (q72 (p * q) (qdeg p + qdeg q)).imI = (q72 p (qdeg p) * q72 q (qdeg q)).imI := by
    rw [Quaternion.imI_mul (q72 p (qdeg p)) (q72 q (qdeg q))]
    dsimp [q72]
    rw [Quaternion.imI_mul p q]
    simp [q69 (q87 p) (q83 q),
      q69 (q83 p) (q87 q),
      q69 (q84 p) (q85 q),
      q69 (q85 p) (q84 q)]
  have h3 : (q72 (p * q) (qdeg p + qdeg q)).imJ = (q72 p (qdeg p) * q72 q (qdeg q)).imJ := by
    rw [Quaternion.imJ_mul (q72 p (qdeg p)) (q72 q (qdeg q))]
    dsimp [q72]
    rw [Quaternion.imJ_mul p q]
    simp [q69 (q87 p) (q84 q),
      q69 (q83 p) (q85 q),
      q69 (q84 p) (q87 q),
      q69 (q85 p) (q83 q)]
  have h4 : (q72 (p * q) (qdeg p + qdeg q)).imK = (q72 p (qdeg p) * q72 q (qdeg q)).imK := by
    rw [Quaternion.imK_mul (q72 p (qdeg p)) (q72 q (qdeg q))]
    dsimp [q72]
    rw [Quaternion.imK_mul p q]
    simp [q69 (q87 p) (q85 q),
      q69 (q83 p) (q84 q),
      q69 (q84 p) (q83 q),
      q69 (q85 p) (q87 q)]
  exact QuaternionAlgebra.ext h1 h2 h3 h4

lemma q79 (p q : QP) {n : ℕ} (hn : qdeg p + qdeg q < n) :
    q72 (p * q) n = 0 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · dsimp [q72]
    rw [Quaternion.re_mul p q]
    simp [q70 (q87 p) (q87 q) hn,
      q70 (q83 p) (q83 q) hn,
      q70 (q84 p) (q84 q) hn,
      q70 (q85 p) (q85 q) hn]
  · dsimp [q72]
    rw [Quaternion.imI_mul p q]
    simp [q70 (q87 p) (q83 q) hn,
      q70 (q83 p) (q87 q) hn,
      q70 (q84 p) (q85 q) hn,
      q70 (q85 p) (q84 q) hn]
  · dsimp [q72]
    rw [Quaternion.imJ_mul p q]
    simp [q70 (q87 p) (q84 q) hn,
      q70 (q83 p) (q85 q) hn,
      q70 (q84 p) (q87 q) hn,
      q70 (q85 p) (q83 q) hn]
  · dsimp [q72]
    rw [Quaternion.imK_mul p q]
    simp [q70 (q87 p) (q85 q) hn,
      q70 (q83 p) (q84 q) hn,
      q70 (q84 p) (q83 q) hn,
      q70 (q85 p) (q87 q) hn]

lemma q86 (p q : QP) : qdeg (p * q) ≤ qdeg p + qdeg q := by
  have hle : ∀ a : Polynomial QSqrt2,
      (∀ n, qdeg p + qdeg q < n → a.coeff n = 0) → a.natDegree ≤ qdeg p + qdeg q := by
    intro a ha
    by_contra hlt
    have hgt : qdeg p + qdeg q < a.natDegree := by omega
    by_cases ha0 : a = 0
    · simp [ha0] at hgt
    · exact Polynomial.leadingCoeff_ne_zero.mpr ha0 (ha a.natDegree hgt)
  refine max_le (max_le (hle _ ?_) (hle _ ?_)) (max_le (hle _ ?_) (hle _ ?_))
  · intro n hn; exact congrArg QuaternionAlgebra.re (q79 p q hn)
  · intro n hn; exact congrArg QuaternionAlgebra.imI (q79 p q hn)
  · intro n hn; exact congrArg QuaternionAlgebra.imJ (q79 p q hn)
  · intro n hn; exact congrArg QuaternionAlgebra.imK (q79 p q hn)

lemma q80 {q : QP} (hq : q ≠ 0) : q72 q (qdeg q) ≠ 0 := by
  intro hcz
  have hzero_of : ∀ p : Polynomial QSqrt2, p.natDegree = qdeg q → p.coeff (qdeg q) = 0 → p = 0 := by
    intro p hp hpc
    by_contra hp0
    rw [← hp] at hpc
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hpc
  have c0 : q.re.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.re hcz
  have c1 : q.imI.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.imI hcz
  have c2 : q.imJ.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.imJ hcz
  have c3 : q.imK.coeff (qdeg q) = 0 := congrArg QuaternionAlgebra.imK hcz
  by_cases hN : qdeg q = 0
  · apply hq
    exact QuaternionAlgebra.ext
      (hzero_of q.re (by have := q87 q; omega) c0)
      (hzero_of q.imI (by have := q83 q; omega) c1)
      (hzero_of q.imJ (by have := q84 q; omega) c2)
      (hzero_of q.imK (by have := q85 q; omega) c3)
  · have hpos : q.re.natDegree = qdeg q ∨ q.imI.natDegree = qdeg q ∨
        q.imJ.natDegree = qdeg q ∨ q.imK.natDegree = qdeg q := by
      dsimp [qdeg]; omega
    rcases hpos with hp | hp | hp | hp
    · exact absurd (hzero_of q.re hp c0) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of q.imI hp c1) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of q.imJ hp c2) (fun h0 => by simp [h0] at hp; exact hN hp.symm)
    · exact absurd (hzero_of q.imK hp c3) (fun h0 => by simp [h0] at hp; exact hN hp.symm)

lemma q61 {x y : DPoly} (hx : x ≠ ⟨0, 0⟩) (hy : y ≠ ⟨0, 0⟩) :
    q60 x y ≠ ⟨0, 0⟩ := by
  classical
  intro hmul
  have hf := congrArg DPoly.fst hmul
  have hs := congrArg DPoly.snd hmul
  have hfc : x.fst * y.fst + (Polynomial.X : Polynomial QSqrt2) • (x.snd * q128 y.snd) = 0 := hf
  have hsc : x.fst * y.snd + x.snd * q128 y.fst = 0 := hs
  let wx1 : ℕ := if x.fst = 0 then 0 else 2 * qdeg x.fst + 1
  let wx2 : ℕ := if x.snd = 0 then 0 else 2 * qdeg x.snd + 2
  let wy1 : ℕ := if y.fst = 0 then 0 else 2 * qdeg y.fst + 1
  let wy2 : ℕ := if y.snd = 0 then 0 else 2 * qdeg y.snd + 2
  have hx1_or_2 : x.fst ≠ 0 ∨ x.snd ≠ 0 := by
    by_contra h; push Not at h; exact hx (DPoly.ext h.1 h.2)
  have hy1_or_2 : y.fst ≠ 0 ∨ y.snd ≠ 0 := by
    by_contra h; push Not at h; exact hy (DPoly.ext h.1 h.2)
  by_cases hxf : wx2 < wx1 <;> by_cases hyf : wy2 < wy1
  · -- Both first-dominant (odd + odd -> fst at qdeg x.fst + qdeg y.fst)
    have hxf0 : x.fst ≠ 0 := by intro h0; dsimp [wx1] at hxf; rw [if_pos h0] at hxf; omega
    have hyf0 : y.fst ≠ 0 := by intro h0; dsimp [wy1] at hyf; rw [if_pos h0] at hyf; omega
    have hc := congrArg (fun q => q72 q (qdeg x.fst + qdeg y.fst)) hfc
    rw [q76, q78] at hc
    have hvan : q72 ((Polynomial.X : Polynomial QSqrt2) • (x.snd * q128 y.snd))
        (qdeg x.fst + qdeg y.fst) = 0 := by
      by_cases hxs0 : x.snd = 0
      · rw [hxs0, zero_mul, smul_zero, q82]
      · by_cases hys0 : y.snd = 0
        · rw [hys0, map_zero, mul_zero, smul_zero, q82]
        · have hxdeg : qdeg x.snd + 1 ≤ qdeg x.fst := by
            dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
          have hydeg : qdeg y.snd + 1 ≤ qdeg y.fst := by
            dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
          apply q74
          have := q86 x.snd (q128 y.snd)
          rw [q88] at this
          omega
    rw [hvan, add_zero, q82] at hc
    exact q102 (q80 hxf0) (q80 hyf0) hc
  · -- x first-dominant, y second-dominant (odd + even -> snd at qdeg x.fst + qdeg y.snd)
    have hxf0 : x.fst ≠ 0 := by intro h0; dsimp [wx1] at hxf; rw [if_pos h0] at hxf; omega
    have hys0 : y.snd ≠ 0 := by
      intro h0
      dsimp [wy1, wy2] at hyf
      rw [if_pos h0] at hyf
      rcases hy1_or_2 with h | h
      · rw [if_neg h] at hyf; omega
      · exact h h0
    have hydeg : qdeg y.fst < qdeg y.snd + 1 := by
      by_cases hyf0 : y.fst = 0
      · simp [hyf0, qdeg]
      · dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
    have hc := congrArg (fun q => q72 q (qdeg x.fst + qdeg y.snd)) hsc
    rw [q76, q78] at hc
    have hvan : q72 (x.snd * q128 y.fst) (qdeg x.fst + qdeg y.snd) = 0 := by
      by_cases hxs0 : x.snd = 0
      · rw [hxs0, zero_mul, q82]
      · have hxdeg : qdeg x.snd + 1 ≤ qdeg x.fst := by
          dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
        apply q79
        rw [q88]
        omega
    rw [hvan, add_zero, q82] at hc
    exact q102 (q80 hxf0) (q80 hys0) hc
  · -- x second-dominant, y first-dominant (even + odd -> snd at qdeg x.snd + qdeg y.fst)
    have hxs0 : x.snd ≠ 0 := by
      intro h0
      dsimp [wx1, wx2] at hxf
      rw [if_pos h0] at hxf
      rcases hx1_or_2 with h | h
      · rw [if_neg h] at hxf; omega
      · exact h h0
    have hyf0 : y.fst ≠ 0 := by intro h0; dsimp [wy1] at hyf; rw [if_pos h0] at hyf; omega
    have hxdeg : qdeg x.fst < qdeg x.snd + 1 := by
      by_cases hxf0 : x.fst = 0
      · simp [hxf0, qdeg]
      · dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
    have hc := congrArg (fun q => q72 q (qdeg x.snd + qdeg y.fst)) hsc
    have hq := q78 x.snd (q128 y.fst)
    rw [q88] at hq
    rw [q76, hq] at hc
    have hvan : q72 (x.fst * y.snd) (qdeg x.snd + qdeg y.fst) = 0 := by
      by_cases hys0 : y.snd = 0
      · rw [hys0, mul_zero, q82]
      · have hydeg : qdeg y.snd + 1 ≤ qdeg y.fst := by
          dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
        apply q79
        omega
    rw [hvan, zero_add, q82] at hc
    have hsig : q72 (q128 y.fst) (qdeg (q128 y.fst)) ≠ 0 :=
      q80 (q129 hyf0)
    rw [q88] at hsig
    exact q102 (q80 hxs0) hsig hc
  · -- Both second-dominant (even + even -> fst at qdeg x.snd + qdeg y.snd + 1)
    have hxs0 : x.snd ≠ 0 := by
      intro h0
      dsimp [wx1, wx2] at hxf
      rw [if_pos h0] at hxf
      rcases hx1_or_2 with h | h
      · rw [if_neg h] at hxf; omega
      · exact h h0
    have hys0 : y.snd ≠ 0 := by
      intro h0
      dsimp [wy1, wy2] at hyf
      rw [if_pos h0] at hyf
      rcases hy1_or_2 with h | h
      · rw [if_neg h] at hyf; omega
      · exact h h0
    have hxdeg : qdeg x.fst < qdeg x.snd + 1 := by
      by_cases hxf0 : x.fst = 0
      · simp [hxf0, qdeg]
      · dsimp [wx1, wx2] at hxf; rw [if_neg hxf0, if_neg hxs0] at hxf; omega
    have hydeg : qdeg y.fst < qdeg y.snd + 1 := by
      by_cases hyf0 : y.fst = 0
      · simp [hyf0, qdeg]
      · dsimp [wy1, wy2] at hyf; rw [if_neg hyf0, if_neg hys0] at hyf; omega
    have hc := congrArg (fun q => q72 q (qdeg x.snd + qdeg y.snd + 1)) hfc
    have hq := q78 x.snd (q128 y.snd)
    rw [q88] at hq
    rw [q76, q73, hq] at hc
    have hvan : q72 (x.fst * y.fst) (qdeg x.snd + qdeg y.snd + 1) = 0 := by
      apply q79
      omega
    rw [hvan, zero_add, q82] at hc
    have hsig : q72 (q128 y.snd) (qdeg (q128 y.snd)) ≠ 0 :=
      q80 (q129 hys0)
    rw [q88] at hsig
    exact q102 (q80 hxs0) hsig hc

noncomputable def sd (f : F2) : Polynomial QSqrt2 := f.denom * q122 f.denom

lemma q113 (f : F2) : sd f ≠ 0 :=
  mul_ne_zero (RatFunc.denom_ne_zero f) (fun h => RatFunc.denom_ne_zero f (q122.injective (by simpa using h)))

lemma q112 (f : F2) : q122 (sd f) = sd f := by
  simp [sd, map_mul, mul_comm]

lemma q111 (f : F2) (d : Polynomial QSqrt2) (hd : sd f ∣ d) :
    ∃ p : Polynomial QSqrt2, algebraMap (Polynomial QSqrt2) F2 d * f = algebraMap (Polynomial QSqrt2) F2 p := by
  rcases hd with ⟨m, hdm⟩
  refine ⟨m * f.num * q122 f.denom, ?_⟩
  have hfn : algebraMap (Polynomial QSqrt2) F2 f.denom * f = algebraMap (Polynomial QSqrt2) F2 f.num := by
    conv_lhs => arg 2; rw [← RatFunc.num_div_denom f]
    rw [mul_div_cancel₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))]
  rw [hdm, sd]
  simp only [map_mul]
  calc algebraMap _ F2 f.denom * algebraMap _ F2 (q122 f.denom) * algebraMap _ F2 m * f
      = algebraMap _ F2 (q122 f.denom) * algebraMap _ F2 m * (algebraMap _ F2 f.denom * f) := by ring
    _ = algebraMap _ F2 (q122 f.denom) * algebraMap _ F2 m * algebraMap _ F2 f.num := by rw [hfn]
    _ = algebraMap _ F2 m * algebraMap _ F2 f.num * algebraMap _ F2 (q122 f.denom) := by ring

lemma q6 (q : Q) :
    ∃ (d : Polynomial QSqrt2) (qp : QP),
      d ≠ 0 ∧ q122 d = d ∧
      mapQ (algebraMap (Polynomial QSqrt2) F2) qp = algebraMap (Polynomial QSqrt2) F2 d • q := by
  refine ⟨sd q.re * sd q.imI * sd q.imJ * sd q.imK, ?_⟩
  have hd_ne : sd q.re * sd q.imI * sd q.imJ * sd q.imK ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (q113 _) (q113 _)) (q113 _)) (q113 _)
  have hd_fix : q122 (sd q.re * sd q.imI * sd q.imJ * sd q.imK) =
      sd q.re * sd q.imI * sd q.imJ * sd q.imK := by
    simp [map_mul, q112]
  rcases q111 q.re _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) with ⟨p1, hp1⟩
  rcases q111 q.imI _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) with ⟨p2, hp2⟩
  rcases q111 q.imJ _ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) with ⟨p3, hp3⟩
  rcases q111 q.imK _ (dvd_mul_left _ _) with ⟨p4, hp4⟩
  refine ⟨⟨p1, p2, p3, p4⟩, hd_ne, hd_fix, ?_⟩
  ext
  · exact hp1.symm
  · exact hp2.symm
  · exact hp3.symm
  · exact hp4.symm

lemma q5 (x : DAlg) :
    ∃ (d : Polynomial QSqrt2) (xp : DPoly),
      d ≠ 0 ∧ q122 d = d ∧
      q146 xp = ⟨algebraMap (Polynomial QSqrt2) F2 d • x.fst,
        algebraMap (Polynomial QSqrt2) F2 d • x.snd⟩ := by
  rcases q6 x.fst with ⟨d1, qp1, hd1_ne, hd1_fix, hq1⟩
  rcases q6 x.snd with ⟨d2, qp2, hd2_ne, hd2_fix, hq2⟩
  refine ⟨d1 * d2, ⟨d2 • qp1, d1 • qp2⟩,
    mul_ne_zero hd1_ne hd2_ne, by simp [map_mul, hd1_fix, hd2_fix], ?_⟩
  apply ext
  · simp only [q146, q57, hq1, map_mul]
    rw [mul_comm (algebraMap _ F2 d1) (algebraMap _ F2 d2), mul_smul]
  · simp only [q146, q57, hq2, map_mul]
    rw [mul_smul]

lemma q63 (x y : DAlg) (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra hne
  push Not at hne
  rcases q5 x with ⟨dx, xp, hdx, hdx_fix, hxp⟩
  rcases q5 y with ⟨dy, yp, hdy, hdy_fix, hyp⟩
  have hxp0 : xp ≠ ⟨0, 0⟩ := by
    intro h0
    rw [h0] at hxp
    have h0' : q146 ⟨0, 0⟩ = 0 := (q147 ⟨0, 0⟩).mpr rfl
    rw [h0'] at hxp
    have hda : algebraMap (Polynomial QSqrt2) F2 dx ≠ 0 := RatFunc.algebraMap_ne_zero hdx
    have hf0 : algebraMap (Polynomial QSqrt2) F2 dx • x.fst = 0 :=
      (congrArg DAlg.fst hxp).symm
    have hs0 : algebraMap (Polynomial QSqrt2) F2 dx • x.snd = 0 :=
      (congrArg DAlg.snd hxp).symm
    apply hne.1
    apply ext
    · exact smul_right_injective Q hda (hf0.trans (smul_zero _).symm)
    · exact smul_right_injective Q hda (hs0.trans (smul_zero _).symm)
  have hyp0 : yp ≠ ⟨0, 0⟩ := by
    intro h0
    rw [h0] at hyp
    have h0' : q146 ⟨0, 0⟩ = 0 := (q147 ⟨0, 0⟩).mpr rfl
    rw [h0'] at hyp
    have hda : algebraMap (Polynomial QSqrt2) F2 dy ≠ 0 := RatFunc.algebraMap_ne_zero hdy
    have hf0 : algebraMap (Polynomial QSqrt2) F2 dy • y.fst = 0 :=
      (congrArg DAlg.fst hyp).symm
    have hs0 : algebraMap (Polynomial QSqrt2) F2 dy • y.snd = 0 :=
      (congrArg DAlg.snd hyp).symm
    apply hne.2
    apply ext
    · exact smul_right_injective Q hda (hf0.trans (smul_zero _).symm)
    · exact smul_right_injective Q hda (hs0.trans (smul_zero _).symm)
  have q_smul_mul : ∀ (r : F2) (a b : Q), (r • a) * b = r • (a * b) := by
    intro r a b; ext <;> simp <;> ring
  have q_mul_smul : ∀ (r : F2) (a b : Q), a * (r • b) = r • (a * b) := by
    intro r a b; ext <;> simp <;> ring
  have q_smul_comm : ∀ (r s : F2) (a : Q), r • (s • a) = s • (r • a) := by
    intro r s a; ext <;> simp <;> ring
  have q_smul_add : ∀ (r : F2) (a b : Q), r • a + r • b = r • (a + b) :=
    fun r a b => (smul_add r a b).symm
  have hprod0 : q146 (q60 xp yp) = 0 := by
    rw [q148, hxp, hyp]
    have hdy_sig : q114 (algebraMap (Polynomial QSqrt2) F2 dy) = algebraMap _ F2 dy := by
      rw [q119, hdy_fix]
    let dxf := algebraMap (Polynomial QSqrt2) F2 dx
    let dyf := algebraMap (Polynomial QSqrt2) F2 dy
    apply ext
    · have hf := congrArg DAlg.fst h
      simp only [q29, q34] at hf
      simp only [q29, q137, hdy_sig]
      change (dxf • x.fst) * (dyf • y.fst) +
          (RatFunc.X : F2) • ((dxf • x.snd) * (dyf • q133 y.snd)) = 0
      rw [q_smul_mul, q_mul_smul, q_smul_mul, q_mul_smul,
        q_smul_comm (RatFunc.X : F2) dxf, q_smul_comm (RatFunc.X : F2) dyf,
        q_smul_add, q_smul_add, hf, smul_zero, smul_zero]
    · have hs := congrArg DAlg.snd h
      simp only [q139, q144] at hs
      simp only [q139, q137, hdy_sig]
      change (dxf • x.fst) * (dyf • y.snd) + (dxf • x.snd) * (dyf • q133 y.fst) = 0
      rw [q_smul_mul, q_mul_smul, q_smul_mul, q_mul_smul, q_smul_add, q_smul_add,
        hs, smul_zero, smul_zero]
  exact q61 hxp0 hyp0 ((q147 _).mp hprod0)

instance : NoZeroDivisors DAlg where
  eq_zero_or_eq_zero_of_mul_eq_zero := q63 _ _

noncomputable local instance instAlgZF2 : Algebra Z F2 := RingHom.toAlgebra q47

noncomputable def q13 : (Z × Z) →ₗ[Z] F2 where
  toFun p := q47 p.1 + RatFunc.C ⟨0, 1⟩ * q47 p.2
  map_add' p q := by simp [map_add]; ring
  map_smul' z p := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
    change q47 z * q47 p.1 + RatFunc.C ⟨0, 1⟩ * (q47 z * q47 p.2) =
      q47 z * (q47 p.1 + RatFunc.C ⟨0, 1⟩ * q47 p.2)
    ring

noncomputable def q12 : (Z × Z) ≃ₗ[Z] F2 :=
  LinearEquiv.ofBijective q13
    ⟨fun p q hpq => by
      have h0 : q13 (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      obtain ⟨h1, h2⟩ := q15 h0
      exact sub_eq_zero.mp (Prod.ext h1 h2),
     fun x => by
      rcases q14 x with ⟨z1, z2, rfl⟩
      exact ⟨(z1, z2), rfl⟩⟩

lemma q24 : Module.finrank Z F2 = 2 := by
  rw [← q12.finrank_eq, Module.finrank_prod]
  norm_num

noncomputable def q101 : Q ≃ₗ[Z] (F2 × F2 × F2 × F2) where
  toFun q := (q.re, q.imI, q.imJ, q.imK)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv q := by ext <;> rfl
  right_inv t := by rfl
  map_add' x y := rfl
  map_smul' z x := rfl

noncomputable def q10 : DAlg ≃ₗ[Z] (Q × Q) where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by apply ext <;> rfl
  right_inv p := by rfl
  map_add' x y := rfl
  map_smul' z x := rfl

lemma q19 : Module.Finite Z F2 :=
  Module.Finite.equiv q12

lemma q22 : Module.Finite Z Q := by
  have := q19
  exact Module.Finite.equiv q101.symm

lemma q18 : Module.Finite Z DAlg := by
  have := q22
  exact Module.Finite.equiv q10.symm

lemma q27 : Module.finrank Z Q = 8 := by
  have := q19
  rw [q101.finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, q24]

lemma q23 : Module.finrank Z DAlg = 16 := by
  have := q22
  rw [q10.finrank_eq, Module.finrank_prod, q27]

lemma q11 {x : DAlg} (hx : x ≠ 0) : ∃ y : DAlg, x * y = 1 := by
  have := q18
  let L : DAlg →ₗ[Z] DAlg :=
    { toFun := fun y => x * y
      map_add' := fun a b => mul_add x a b
      map_smul' := fun z a => by
        simp only [RingHom.id_apply, Algebra.smul_def, ← mul_assoc]
        rw [← Algebra.commutes z x] }
  have hinj : Function.Injective L := by
    intro a b hab
    have h0 : x * (a - b) = 0 := by rw [mul_sub, sub_eq_zero]; exact hab
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h0 with h | h
    · exact absurd h hx
    · exact sub_eq_zero.mp h
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  exact hsurj 1

open scoped Classical in
noncomputable instance : Inv DAlg :=
  ⟨fun x => if hx : x = 0 then 0 else Classical.choose (q11 hx)⟩

open scoped Classical in
noncomputable instance : DivisionRing DAlg where
  inv_zero := by
    change (if hx : (0 : DAlg) = 0 then 0 else Classical.choose (q11 hx)) = 0
    exact dif_pos rfl
  mul_inv_cancel x hx := by
    change x * (if hx' : x = 0 then 0 else Classical.choose (q11 hx')) = 1
    rw [dif_neg hx]
    exact Classical.choose_spec (q11 hx)
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

/-! ## Step 5: Center, non-commutativity, K, u, L, K ∩ L = Z, and non-injectivity -/

noncomputable def qi : Q := ⟨0, 1, 0, 0⟩
noncomputable def qj : Q := ⟨0, 0, 1, 0⟩
noncomputable def qi2 : Q := ⟨RatFunc.C ⟨0, 1⟩, 0, 0, 0⟩

lemma q3 {a b : Q} (h1 : a.re = b.re) (h2 : a.imI = b.imI)
    (h3 : a.imJ = b.imJ) (h4 : a.imK = b.imK) : a = b :=
  QuaternionAlgebra.ext h1 h2 h3 h4

@[simp] lemma q92 : qi.re = 0 := rfl
@[simp] lemma q89 : qi.imI = 1 := rfl
@[simp] lemma q90 : qi.imJ = 0 := rfl
@[simp] lemma q91 : qi.imK = 0 := rfl
@[simp] lemma q96 : qj.re = 0 := rfl
@[simp] lemma q93 : qj.imI = 0 := rfl
@[simp] lemma q94 : qj.imJ = 1 := rfl
@[simp] lemma q95 : qj.imK = 0 := rfl

noncomputable def i1 : DAlg := ⟨qi, 0⟩
noncomputable def j1 : DAlg := ⟨qj, 0⟩
noncomputable def i2 : DAlg := ⟨qi2, 0⟩
noncomputable def j2 : DAlg := ⟨0, 1⟩

lemma q149 : (2 : F2) ≠ 0 := by
  intro h
  have h2q : (2 : QSqrt2) = ⟨2, 0⟩ := by
    rw [← one_add_one_eq_two]
    exact QSqrt2.ext (by simp; norm_num) (by simp)
  have h2c : RatFunc.C (2 : QSqrt2) = RatFunc.C 0 := by rw [map_ofNat, map_zero]; exact h
  have h20 : (2 : QSqrt2) = 0 := RatFunc.C_injective h2c
  rw [h2q] at h20
  have hre := congrArg QSqrt2.re h20
  norm_num at hre

lemma q64 : i1 * j1 ≠ j1 * i1 := by
  intro h
  have hk := congrArg (fun x : DAlg => x.fst.imK) h
  simp only [i1, j1, q29, map_zero, mul_zero, smul_zero, add_zero] at hk
  rw [Quaternion.imK_mul qi qj, Quaternion.imK_mul qj qi] at hk
  simp only [q92, q89, q90, q91, q96, q93, q94, q95,
    mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub] at hk
  have h2 : (2 : F2) = 0 := by linear_combination hk
  exact q149 h2

lemma q7 (x : DAlg) :
    x * i1 = i1 * x ↔ x.fst.imJ = 0 ∧ x.fst.imK = 0 ∧ x.snd.imJ = 0 ∧ x.snd.imK = 0 := by
  have hsig : q133 qi = qi := by
    rw [q135]
    exact q3 (map_zero _) (map_one _) (map_zero _) (map_zero _)
  have h1 : x * i1 = i1 * x ↔ x.fst * qi = qi * x.fst ∧ x.snd * qi = qi * x.snd := by
    constructor
    · intro h
      have hf := congrArg DAlg.fst h
      have hs := congrArg DAlg.snd h
      simp only [i1, q29, q139, map_zero, mul_zero, smul_zero, add_zero, zero_mul, zero_add] at hf hs
      rw [hsig] at hs
      exact ⟨hf, hs⟩
    · intro ⟨hf, hs⟩
      apply ext
      · simpa [i1, q29] using hf
      · simpa [i1, q139, hsig] using hs
  rw [h1]
  have hq : ∀ q : Q, q * qi = qi * q ↔ q.imJ = 0 ∧ q.imK = 0 := by
    intro q
    constructor
    · intro h
      have hj := congrArg QuaternionAlgebra.imJ h
      have hk := congrArg QuaternionAlgebra.imK h
      rw [Quaternion.imJ_mul q qi, Quaternion.imJ_mul qi q] at hj
      rw [Quaternion.imK_mul q qi, Quaternion.imK_mul qi q] at hk
      simp only [q92, q89, q90, q91, mul_zero, sub_zero, add_zero, zero_add,
        mul_one, one_mul, zero_mul, zero_sub] at hj hk
      have hk2 : (2 : F2) * q.imJ = 0 := by linear_combination -hk
      have hj2 : (2 : F2) * q.imK = 0 := by linear_combination hj
      exact ⟨mul_eq_zero.mp hk2 |>.resolve_left q149,
        mul_eq_zero.mp hj2 |>.resolve_left q149⟩
    · intro ⟨hj, hk⟩
      exact q3
        (by rw [Quaternion.re_mul q qi, Quaternion.re_mul qi q]; simp [hj, hk])
        (by rw [Quaternion.imI_mul q qi, Quaternion.imI_mul qi q]; simp [hj, hk])
        (by rw [Quaternion.imJ_mul q qi, Quaternion.imJ_mul qi q]; simp [hj, hk])
        (by rw [Quaternion.imK_mul q qi, Quaternion.imK_mul qi q]; simp [hj, hk])
  rw [hq x.fst, hq x.snd]
  tauto

lemma q8 (x : DAlg) : x * i2 = i2 * x ↔ x.snd = 0 := by
  have hc : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) ≠ 0 := by
    intro h
    have h0 := RatFunc.C_injective (by simpa using h : RatFunc.C (⟨0, 1⟩ : QSqrt2) = RatFunc.C 0)
    exact one_ne_zero (congrArg QSqrt2.im h0)
  have hq2 : qi2 = algebraMap F2 Q (RatFunc.C ⟨0, 1⟩) :=
    q3 rfl (by simp [qi2]) (by simp [qi2]) (by simp [qi2])
  have hsig : q133 qi2 = -(algebraMap F2 Q (RatFunc.C ⟨0, 1⟩)) := by
    rw [q135]
    exact q3 (by simp [qi2]) (by simp [qi2]) (by simp [qi2]) (by simp [qi2])
  constructor
  · intro h
    have hs := congrArg DAlg.snd h
    simp only [i2, q139, mul_zero, add_zero, zero_mul, zero_add] at hs
    rw [hsig, hq2] at hs
    have hmn : ∀ a b : Q, a * (-b) = -(a * b) := fun a b => mul_neg a b
    have hcomm : ∀ (f : F2) (q : Q), q * algebraMap F2 Q f = algebraMap F2 Q f * q :=
      fun f q => (Algebra.commutes f q).symm
    rw [hmn, hcomm, ← Algebra.smul_def] at hs
    have hs' : (RatFunc.C (⟨0, 1⟩ : QSqrt2)) • x.snd + (RatFunc.C (⟨0, 1⟩ : QSqrt2)) • x.snd = 0 :=
      eq_neg_iff_add_eq_zero.mp hs.symm
    rw [← two_smul F2, ← mul_smul] at hs'
    exact smul_right_injective Q (mul_ne_zero q149 hc) (hs'.trans (smul_zero _).symm)
  · intro h
    apply ext
    · simp only [i2, q29, h, map_zero, mul_zero, smul_zero, add_zero]
      rw [hq2]
      exact (Algebra.commutes _ _).symm
    · simp [i2, q139, h]

lemma q4 : ∀ x : DAlg, x ∈ Subring.center DAlg → x ∈ (⊥ : Subalgebra Z DAlg) := by
  intro x hx
  have hi1 : x * i1 = i1 * x := (Subring.mem_center_iff.mp hx i1).symm
  have hj1 : x * j1 = j1 * x := (Subring.mem_center_iff.mp hx j1).symm
  have hi2 : x * i2 = i2 * x := (Subring.mem_center_iff.mp hx i2).symm
  have hj2 : x * j2 = j2 * x := (Subring.mem_center_iff.mp hx j2).symm
  have hsnd : x.snd = 0 := (q8 x).mp hi2
  obtain ⟨hJ, hK, _, _⟩ := (q7 x).mp hi1
  have hI : x.fst.imI = 0 := by
    have hjf := congrArg DAlg.fst hj1
    simp only [j1, q29, hsnd, map_zero, mul_zero, smul_zero, add_zero] at hjf
    have hk := congrArg QuaternionAlgebra.imK hjf
    rw [Quaternion.imK_mul x.fst qj, Quaternion.imK_mul qj x.fst] at hk
    simp only [q96, q93, q94, q95, mul_zero, zero_mul, add_zero, sub_zero,
      mul_one, one_mul, zero_sub] at hk
    rw [zero_add] at hk
    have h2 : (2 : F2) * x.fst.imI = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp hk
    exact mul_eq_zero.mp h2 |>.resolve_left q149
  have hfix : q114 x.fst.re = x.fst.re := by
    have hj2s := congrArg DAlg.snd hj2
    simp only [j2, q139, hsnd, mul_one, zero_mul, add_zero, one_mul, zero_add] at hj2s
    have hr := congrArg QuaternionAlgebra.re hj2s
    rw [q135] at hr
    exact hr.symm
  rcases q16 hfix with ⟨z, hz⟩
  rw [Algebra.mem_bot]
  refine ⟨z, ?_⟩
  apply ext
  · exact q3 (show (algebraMap F2 Q (q47 z)).re = x.fst.re by simpa using hz)
      (show (algebraMap F2 Q (q47 z)).imI = x.fst.imI by simpa using hI.symm)
      (show (algebraMap F2 Q (q47 z)).imJ = x.fst.imJ by simpa using hJ.symm)
      (show (algebraMap F2 Q (q47 z)).imK = x.fst.imK by simpa using hK.symm)
  · exact hsnd.symm

noncomputable def K : Subalgebra Z DAlg where
  carrier := {x : DAlg | x.snd = 0 ∧ x.fst.imJ = 0 ∧ x.fst.imK = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, q29, q139, ha.1, hb.1, map_zero, mul_zero,
      smul_zero, add_zero, zero_mul, true_and]
    rw [Quaternion.imJ_mul a.fst b.fst, Quaternion.imK_mul a.fst b.fst]
    simp [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  one_mem' := by simp
  add_mem' {a b} ha hb := by simp [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2, hb.2.2]
  zero_mem' := by simp
  algebraMap_mem' z := by simp [Algebra.algebraMap_eq_smul_one]

lemma q52 : IsField K where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm a b := by
    apply Subtype.ext
    apply ext
    · refine q3 ?_ ?_ ?_ ?_
      · simp only [Subalgebra.coe_mul, q29, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.re_mul a.1.fst b.1.fst, Quaternion.re_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]; ring
      · simp only [Subalgebra.coe_mul, q29, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.imI_mul a.1.fst b.1.fst, Quaternion.imI_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]; ring
      · simp only [Subalgebra.coe_mul, q29, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.imJ_mul a.1.fst b.1.fst, Quaternion.imJ_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]
      · simp only [Subalgebra.coe_mul, q29, a.2.1, b.2.1, map_zero, mul_zero, smul_zero, add_zero]
        rw [Quaternion.imK_mul a.1.fst b.1.fst, Quaternion.imK_mul b.1.fst a.1.fst]
        simp [a.2.2.1, a.2.2.2, b.2.2.1, b.2.2.2]
    · simp [a.2.1, b.2.1]
  mul_inv_cancel := fun {a} ha => by
    have ha0 : (a : DAlg) ≠ 0 := fun h => ha (Subtype.ext h)
    let n : F2 := (a : DAlg).fst.re ^ 2 + (a : DAlg).fst.imI ^ 2
    have hn : n ≠ 0 := by
      intro hnz
      have h4 : (a : DAlg).fst.re ^ 2 + (a : DAlg).fst.imI ^ 2 + 0 ^ 2 + 0 ^ 2 = 0 := by
        simpa [n] using hnz
      obtain ⟨hre, him, _, _⟩ := q17 h4
      apply ha0
      apply ext
      · exact q3 (by simpa using hre) (by simpa using him) (by simpa using a.2.2.1)
          (by simpa using a.2.2.2)
      · exact a.2.1
    let bq : Q := ⟨(a : DAlg).fst.re / n, -(a : DAlg).fst.imI / n, 0, 0⟩
    let b : DAlg := ⟨bq, 0⟩
    have hbK : b ∈ K := by simp [K, b, bq]
    refine ⟨⟨b, hbK⟩, Subtype.ext ?_⟩
    apply ext
    · refine q3 ?_ ?_ ?_ ?_
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, q29, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, q31]
        rw [Quaternion.re_mul a.1.fst bq]
        simp only [bq, a.2.2.1, a.2.2.2, mul_zero, sub_zero, re_one]
        dsimp [n] at hn ⊢
        field_simp [hn]
        ring
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, q29, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, q31]
        rw [Quaternion.imI_mul a.1.fst bq]
        simp only [bq, a.2.2.1, a.2.2.2, mul_zero, add_zero, sub_zero, imI_one]
        dsimp [n] at hn ⊢
        field_simp [hn]
        ring
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, q29, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, q31]
        rw [Quaternion.imJ_mul a.1.fst bq]
        simp [bq, a.2.2.1, a.2.2.2]
      · simp only [Subalgebra.coe_mul, Subalgebra.coe_one, q29, a.2.1, b,
          map_zero, mul_zero, smul_zero, add_zero, q31]
        rw [Quaternion.imK_mul a.1.fst bq]
        simp [bq, a.2.2.1, a.2.2.2]
    · simp [b, a.2.1]

lemma q58 : ∀ M : Subalgebra Z DAlg, IsField M → K ≤ M → M = K := by
  intro M hM hKM
  apply le_antisymm _ hKM
  intro m hm
  have hi1K : i1 ∈ K := by simp [K, i1]
  have hi2K : i2 ∈ K := by simp [K, i2, qi2]
  have h1 : m * i1 = i1 * m := by
    simpa using congrArg Subtype.val (hM.mul_comm ⟨m, hm⟩ ⟨i1, hKM hi1K⟩)
  have h2 : m * i2 = i2 * m := by
    simpa using congrArg Subtype.val (hM.mul_comm ⟨m, hm⟩ ⟨i2, hKM hi2K⟩)
  obtain ⟨hJ, hK, _, _⟩ := (q7 m).mp h1
  have hsnd := (q8 m).mp h2
  exact ⟨hsnd, hJ, hK⟩

noncomputable def qu : Q := ⟨1, 0, 1, 0⟩
@[simp] lemma q100 : qu.re = 1 := rfl
@[simp] lemma q97 : qu.imI = 0 := rfl
@[simp] lemma q98 : qu.imJ = 1 := rfl
@[simp] lemma q99 : qu.imK = 0 := rfl

noncomputable def u : DAlg := ⟨qu, 1⟩

lemma q150 : u ≠ 0 := by
  intro h
  have := congrArg DAlg.snd h
  simp [u] at this

noncomputable def q9 : DAlg ≃ₐ[Z] DAlg where
  toFun x := u * x * u⁻¹
  invFun x := u⁻¹ * x * u
  left_inv x := by
    simp only [mul_assoc, inv_mul_cancel₀ q150, mul_one]
    rw [← mul_assoc, inv_mul_cancel₀ q150, one_mul]
  right_inv x := by
    simp only [mul_assoc, mul_inv_cancel₀ q150, mul_one]
    rw [← mul_assoc, mul_inv_cancel₀ q150, one_mul]
  map_mul' x y := by
    calc u * (x * y) * u⁻¹ = u * (x * (1 * (y * u⁻¹))) := by simp only [one_mul, mul_assoc]
      _ = u * (x * ((u⁻¹ * u) * (y * u⁻¹))) := by rw [inv_mul_cancel₀ q150]
      _ = (u * x * u⁻¹) * (u * y * u⁻¹) := by simp only [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' z := by
    rw [← Algebra.commutes z u, mul_assoc, mul_inv_cancel₀ q150, mul_one]

noncomputable def L : Subalgebra Z DAlg := K.map q9.toAlgHom

lemma q53 : IsField L :=
  { exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
    mul_comm := fun a b => by
      rcases a.2 with ⟨a0, ha0, ha_eq⟩
      rcases b.2 with ⟨b0, hb0, hb_eq⟩
      apply Subtype.ext
      change (a : DAlg) * (b : DAlg) = (b : DAlg) * (a : DAlg)
      rw [← ha_eq, ← hb_eq]
      change q9 a0 * q9 b0 = q9 b0 * q9 a0
      rw [← map_mul, ← map_mul]
      congr 1
      simpa using congrArg Subtype.val (q52.mul_comm ⟨a0, ha0⟩ ⟨b0, hb0⟩)
    mul_inv_cancel := fun {a} ha => by
      rcases a.2 with ⟨a0, ha0, h_eq⟩
      have ha0_ne : (⟨a0, ha0⟩ : K) ≠ 0 := by
        intro h0
        apply ha
        apply Subtype.ext
        have h0' : a0 = 0 := congrArg Subtype.val h0
        change (a : DAlg) = 0
        rw [← h_eq]
        change q9 a0 = 0
        rw [h0', map_zero]
      obtain ⟨b0, hb0⟩ := q52.mul_inv_cancel ha0_ne
      refine ⟨⟨q9 b0.1, b0.1, b0.2, rfl⟩, Subtype.ext ?_⟩
      change (a : DAlg) * q9 b0.1 = 1
      rw [← h_eq]
      change q9 a0 * q9 b0.1 = 1
      rw [← map_mul]
      have hmul : a0 * b0.1 = 1 := by simpa using congrArg Subtype.val hb0
      rw [hmul, map_one] }

lemma q59 : ∀ M : Subalgebra Z DAlg, IsField M → L ≤ M → M = L := by
  intro M hM hLM
  let M' : Subalgebra Z DAlg := M.map q9.symm.toAlgHom
  have hKM' : K ≤ M' := by
    intro k hk
    refine ⟨q9 k, hLM ⟨k, hk, rfl⟩, ?_⟩
    exact q9.symm_apply_apply k
  have hM' : IsField M' :=
    { exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
      mul_comm := fun a b => by
        rcases a.2 with ⟨a0, ha0, ha_eq⟩
        rcases b.2 with ⟨b0, hb0, hb_eq⟩
        apply Subtype.ext
        change (a : DAlg) * (b : DAlg) = (b : DAlg) * (a : DAlg)
        rw [← ha_eq, ← hb_eq]
        change q9.symm a0 * q9.symm b0 = q9.symm b0 * q9.symm a0
        rw [← map_mul, ← map_mul]
        congr 1
        simpa using congrArg Subtype.val (hM.mul_comm ⟨a0, ha0⟩ ⟨b0, hb0⟩)
      mul_inv_cancel := fun {a} ha => by
        rcases a.2 with ⟨a0, ha0, h_eq⟩
        have ha0_ne : (⟨a0, ha0⟩ : M) ≠ 0 := by
          intro h0
          apply ha
          apply Subtype.ext
          have h0' : a0 = 0 := congrArg Subtype.val h0
          change (a : DAlg) = 0
          rw [← h_eq]
          change q9.symm a0 = 0
          rw [h0', map_zero]
        obtain ⟨b0, hb0⟩ := hM.mul_inv_cancel ha0_ne
        refine ⟨⟨q9.symm b0.1, b0.1, b0.2, rfl⟩, Subtype.ext ?_⟩
        change (a : DAlg) * q9.symm b0.1 = 1
        rw [← h_eq]
        change q9.symm a0 * q9.symm b0.1 = 1
        rw [← map_mul]
        have hmul : a0 * b0.1 = 1 := by simpa using congrArg Subtype.val hb0
        rw [hmul, map_one] }
  have heq : M' = K := q58 M' hM' hKM'
  apply le_antisymm _ hLM
  intro m hm
  have hm' : q9.symm m ∈ M' := ⟨m, hm, rfl⟩
  rw [heq] at hm'
  exact ⟨q9.symm m, hm', q9.apply_symm_apply m⟩

lemma q51 : K ⊓ L = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hxK, y, hyK, hyx⟩ := hx
  have hxy : x * u = u * y := by
    have : q9 y = x := hyx
    change u * y * u⁻¹ = x at this
    rw [← this, mul_assoc, inv_mul_cancel₀ q150, mul_one]
  have h1 := congrArg (fun d : DAlg => d.fst.imI) hxy
  have h2 := congrArg (fun d : DAlg => d.fst.imK) hxy
  have h3 := congrArg (fun d : DAlg => d.fst.re) hxy
  have h4 := congrArg (fun d : DAlg => d.snd.re) hxy
  simp only [q29, q139, u, hxK.1, hyK.1, zero_mul, map_zero, mul_zero, smul_zero,
    add_zero, zero_add] at h1 h2 h3 h4
  rw [Quaternion.imI_mul x.fst qu, Quaternion.imI_mul qu y.fst] at h1
  rw [Quaternion.imK_mul x.fst qu, Quaternion.imK_mul qu y.fst] at h2
  rw [Quaternion.re_mul x.fst qu, Quaternion.re_mul qu y.fst] at h3
  rw [mul_one, one_mul, q135] at h4
  simp only [q100, q97, q98, q99, hxK.2.1, hxK.2.2, hyK.2.1, hyK.2.2,
    mul_zero, mul_one, one_mul, sub_zero, zero_sub, zero_add, add_zero] at h1 h2 h3 h4
  have hxI : x.fst.imI = 0 := by
    have : (2 : F2) * x.fst.imI = 0 := by linear_combination h1 + h2
    exact mul_eq_zero.mp this |>.resolve_left q149
  have hfix : q114 x.fst.re = x.fst.re := by
    rw [zero_mul, sub_zero] at h3
    rw [← h3] at h4
    exact h4.symm
  rcases q16 hfix with ⟨z, hz⟩
  rw [Algebra.mem_bot]
  refine ⟨z, ?_⟩
  apply ext
  · exact q3 (show (algebraMap F2 Q (q47 z)).re = x.fst.re by simpa using hz)
      (show (algebraMap F2 Q (q47 z)).imI = x.fst.imI by simpa using hxI.symm)
      (show (algebraMap F2 Q (q47 z)).imJ = x.fst.imJ by simpa using hxK.2.1.symm)
      (show (algebraMap F2 Q (q47 z)).imK = x.fst.imK by simpa using hxK.2.2.symm)
  · exact hxK.1.symm

noncomputable def q54 : K ≃ₗ[Z] (F2 × F2) where
  toFun k := (k.1.fst.re, k.1.fst.imI)
  invFun p := ⟨⟨⟨p.1, p.2, 0, 0⟩, 0⟩, by simp [K]⟩
  left_inv k := by
    apply Subtype.ext
    apply ext
    · exact q3 rfl rfl k.2.2.1.symm k.2.2.2.symm
    · exact k.2.1.symm
  right_inv p := by rfl
  map_add' x y := rfl
  map_smul' z x := rfl

lemma q20 : Module.Finite Z K := by
  have := q19
  exact Module.Finite.equiv q54.symm

lemma q25 : Module.finrank Z K = 4 := by
  have := q19
  rw [q54.finrank_eq, Module.finrank_prod, q24]

noncomputable def q55 : K ≃ₗ[Z] L where
  toFun k := ⟨q9 k.1, k.1, k.2, rfl⟩
  invFun l := ⟨q9.symm l.1, by
    rcases l.2 with ⟨k0, hk0, h_eq⟩
    change q9 k0 = l.1 at h_eq
    rw [← h_eq, q9.symm_apply_apply]
    exact hk0⟩
  left_inv k := by apply Subtype.ext; exact q9.symm_apply_apply k.1
  right_inv l := by apply Subtype.ext; exact q9.apply_symm_apply l.1
  map_add' x y := by apply Subtype.ext; exact map_add q9 x.1 y.1
  map_smul' z x := by apply Subtype.ext; exact map_smul q9 z x.1

lemma q21 : Module.Finite Z L := by
  have := q20
  exact Module.Finite.equiv q55

lemma q26 : Module.finrank Z L = 4 := by
  have := q20
  rw [← q55.finrank_eq, q25]

lemma q62 (w : K ⊗[Z] L) :
    ((OMA.S_mo_18722.mulMap K L w) * u).snd.imJ = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul k l =>
    rcases l.2 with ⟨y, hyK, hyl⟩
    have hl_eq : (l : DAlg) = q9 y := hyl.symm
    change ((k : DAlg) * (l : DAlg) * u).snd.imJ = 0
    rw [hl_eq]
    have hconj : q9 y * u = u * y := by
      change u * y * u⁻¹ * u = u * y
      rw [mul_assoc, inv_mul_cancel₀ q150, mul_one]
    rw [mul_assoc, hconj, ← mul_assoc]
    simp only [u, q29, q139, k.2.1, hyK.1, mul_zero, smul_zero, add_zero,
      zero_mul, mul_one, zero_add]
    rw [Quaternion.imJ_mul k.1.fst (q133 y.fst), q135]
    simp [k.2.2.1, k.2.2.2, hyK.2.1, hyK.2.2]
  | add x y hx hy =>
    simp only [map_add, add_mul, q138]
    rw [Quaternion.imJ_add, hx, hy, add_zero]

lemma q66 : ¬ Function.Injective (OMA.S_mo_18722.mulMap K L) := by
  have := q20
  have := q21
  have := q18
  have hfin : Module.finrank Z (K ⊗[Z] L) = Module.finrank Z DAlg := by
    rw [Module.finrank_tensorProduct, q25, q26, q23]
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin]
  intro hsurj
  let target : DAlg := (⟨0, qj⟩ : DAlg) * u⁻¹
  rcases hsurj target with ⟨w, hw⟩
  have h0 := q62 w
  rw [hw] at h0
  have h1 : (target * u).snd.imJ = 1 := by
    change ((⟨0, qj⟩ : DAlg) * u⁻¹ * u).snd.imJ = 1
    rw [mul_assoc, inv_mul_cancel₀ q150, mul_one]
    rfl
  rw [h0] at h1
  exact zero_ne_one h1

end DAlg

end OMA.P_mo_18722

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_18722.main) := by
  intro h
  exact OMA.P_mo_18722.DAlg.q66
    (h OMA.P_mo_18722.DAlg OMA.P_mo_18722.Z
      OMA.P_mo_18722.DAlg.q4
      OMA.P_mo_18722.DAlg.q18
      ⟨OMA.P_mo_18722.DAlg.i1, OMA.P_mo_18722.DAlg.j1, OMA.P_mo_18722.DAlg.q64⟩
      OMA.P_mo_18722.DAlg.K OMA.P_mo_18722.DAlg.L
      OMA.P_mo_18722.DAlg.q52 OMA.P_mo_18722.DAlg.q53
      OMA.P_mo_18722.DAlg.q58 OMA.P_mo_18722.DAlg.q59
      OMA.P_mo_18722.DAlg.q51)
