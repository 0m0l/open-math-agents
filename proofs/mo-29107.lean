import OMAStatements.S_mo_29107
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Disproof of MathOverflow 29107

We disprove both parts of MathOverflow 29107 in every universe `u` by constructing a smooth
affine base scheme `X = Spec F[x, u, u⁻¹]` (with `F = ULift.{u} ℚ`), a degree-`2` finite étale
cover `Q = Spec F[x, w, w⁻¹] ⟶ X` (`u ↦ -w²`), a further degree-`2` finite étale cover
`U = Spec K[x, y, y⁻¹] ⟶ Q` (`K = F(i)`, `i² = -1`, `w ↦ i y`) with `Q`-automorphism `τ` acting by
`i ↦ -i`, `x ↦ x`, `y ↦ -y`, and the dense open subscheme `V = D(x) ⊆ U` equipped with the two
open immersions `p₁ = incl : V ⟶ U` and `p₂ = τ ∘ incl : V ⟶ U`.

For every integer `c ≥ 1`, the closed point `𝔪_c = (x, w² + c²)` of `Q` splits in `U` into two
distinct closed points `P_c⁺ = (x, y - c)` and `P_c⁻ = (x, y + c) = τ(P_c⁺)`. Gluing two copies of
`Q` along the open complement `Q \ {𝔪_c}` yields an étale scheme `T_c ⟶ X` and an `X`-morphism
`h_c : U ⟶ T_c` satisfying `p₁ ≫ h_c = p₂ ≫ h_c` and `h_c(P_c⁺) ≠ h_c(P_c⁻)`.

Any scheme morphism `q : U ⟶ Z` with `p₁ ≫ q = p₂ ≫ q` sends the generic point `η₀ = (x)` of the
divisor `{x = 0}` into some affine open `W ⊆ Z`. Choosing `g ∈ K[x, y, y⁻¹]` with
`η₀ ∈ D(g) ⊆ q⁻¹(W)`, the reduction of `g` modulo `x` is a nonzero Laurent polynomial in `y`, so
some integer `c ≥ 1` gives `P_c⁺, P_c⁻ ∈ D(g)` and hence `P_c⁺, P_c⁻ ∈ D(h)` for the `τ`-invariant
element `h = g · τ(g)`. Because `K[x, y, y⁻¹]` is a domain and `p₁ ≫ q = p₂ ≫ q` on `D(x h)`, the
induced ring map `Γ(Z, W) ⟶ K[x, y, y⁻¹][h⁻¹]` is `τ`-invariant, forcing `q(P_c⁺) = q(P_c⁻)`.
Thus `p₁, p₂ : V ⇉ U` admits no coequalizer either in `Scheme.{u}` or in `X.Etale`.
-/

namespace Mo29107

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-! ### Section 1: Base field `F0 = ULift.{u} ℚ` and Gaussian extension `GF = F0(i)` -/

private abbrev F0 : Type u := ULift.{u} ℚ

private lemma f0_ext {a b : F0.{u}} (h : a.down = b.down) : a = b := ULift.ext _ _ h

private lemma f0_sq_add_sq_eq_zero {a b : F0.{u}} (h : a * a + b * b = 0) : a = 0 ∧ b = 0 := by
  have hq : a.down * a.down + b.down * b.down = 0 := congr_arg ULift.down h
  have ha : 0 ≤ a.down * a.down := mul_self_nonneg a.down
  have hb : 0 ≤ b.down * b.down := mul_self_nonneg b.down
  have ha0 : a.down * a.down = 0 :=
    le_antisymm (by
      calc a.down * a.down ≤ a.down * a.down + b.down * b.down := le_add_of_nonneg_right hb
      _ = 0 := hq) ha
  have hb0 : b.down * b.down = 0 :=
    le_antisymm (by
      calc b.down * b.down ≤ a.down * a.down + b.down * b.down := le_add_of_nonneg_left ha
      _ = 0 := hq) hb
  exact ⟨f0_ext (mul_self_eq_zero.mp ha0), f0_ext (mul_self_eq_zero.mp hb0)⟩

private structure GF : Type u where
  re : F0.{u}
  im : F0.{u}

private lemma gf_ext {z w : GF.{u}} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; cases h1; cases h2; rfl

private instance instZeroGF : Zero GF.{u} := ⟨⟨0, 0⟩⟩
private instance instOneGF : One GF.{u} := ⟨⟨1, 0⟩⟩
private instance instAddGF : Add GF.{u} := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
private instance instNegGF : Neg GF.{u} := ⟨fun z => ⟨-z.re, -z.im⟩⟩
private instance instSubGF : Sub GF.{u} := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
private instance instMulGF : Mul GF.{u} :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
private instance instInvGF : Inv GF.{u} :=
  ⟨fun z =>
    let d := z.re * z.re + z.im * z.im
    ⟨z.re * d⁻¹, -(z.im * d⁻¹)⟩⟩
private instance instNatCastGF : NatCast GF.{u} := ⟨fun n => ⟨(n : F0.{u}), 0⟩⟩
private instance instIntCastGF : IntCast GF.{u} := ⟨fun n => ⟨(n : F0.{u}), 0⟩⟩

private lemma gf_zero_re : (0 : GF.{u}).re = 0 := rfl
private lemma gf_zero_im : (0 : GF.{u}).im = 0 := rfl
private lemma gf_one_re : (1 : GF.{u}).re = 1 := rfl
private lemma gf_one_im : (1 : GF.{u}).im = 0 := rfl
private lemma gf_add_re (a b : GF.{u}) : (a + b).re = a.re + b.re := rfl
private lemma gf_add_im (a b : GF.{u}) : (a + b).im = a.im + b.im := rfl
private lemma gf_mul_re (a b : GF.{u}) : (a * b).re = a.re * b.re - a.im * b.im := rfl
private lemma gf_mul_im (a b : GF.{u}) : (a * b).im = a.re * b.im + a.im * b.re := rfl

private instance instCommRingGF : CommRing GF.{u} where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  natCast := Nat.cast
  intCast := Int.cast
  add_assoc a b c := gf_ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero_add a := gf_ext (zero_add a.re) (zero_add a.im)
  add_zero a := gf_ext (add_zero a.re) (add_zero a.im)
  neg_add_cancel a := gf_ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  add_comm a b := gf_ext (add_comm a.re b.re) (add_comm a.im b.im)
  sub_eq_add_neg a b := gf_ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  left_distrib a b c := gf_ext (by simp only [gf_mul_re, gf_add_re, gf_add_im]; ring)
    (by simp only [gf_mul_im, gf_add_re, gf_add_im]; ring)
  right_distrib a b c := gf_ext (by simp only [gf_mul_re, gf_add_re, gf_add_im]; ring)
    (by simp only [gf_mul_im, gf_add_re, gf_add_im]; ring)
  zero_mul a := gf_ext (by simp only [gf_mul_re, gf_zero_re, gf_zero_im]; ring)
    (by simp only [gf_mul_im, gf_zero_re, gf_zero_im]; ring)
  mul_zero a := gf_ext (by simp only [gf_mul_re, gf_zero_re, gf_zero_im]; ring)
    (by simp only [gf_mul_im, gf_zero_re, gf_zero_im]; ring)
  mul_assoc a b c := gf_ext (by simp only [gf_mul_re, gf_mul_im]; ring)
    (by simp only [gf_mul_re, gf_mul_im]; ring)
  one_mul a := gf_ext (by simp only [gf_mul_re, gf_one_re, gf_one_im]; ring)
    (by simp only [gf_mul_im, gf_one_re, gf_one_im]; ring)
  mul_one a := gf_ext (by simp only [gf_mul_re, gf_one_re, gf_one_im]; ring)
    (by simp only [gf_mul_im, gf_one_re, gf_one_im]; ring)
  mul_comm a b := gf_ext (by simp only [gf_mul_re]; ring)
    (by simp only [gf_mul_im]; ring)
  natCast_zero := gf_ext Nat.cast_zero rfl
  natCast_succ n := gf_ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := gf_ext (Int.cast_natCast n) rfl
  intCast_negSucc n := gf_ext (Int.cast_negSucc n) neg_zero.symm

private noncomputable instance instFieldGF : Field GF.{u} :=
  { instCommRingGF with
    inv := Inv.inv
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congr_arg GF.re h)⟩
    mul_inv_cancel := fun z hz => by
      have hd : z.re * z.re + z.im * z.im ≠ 0 := fun h0 => by
        obtain ⟨hr, hi⟩ := f0_sq_add_sq_eq_zero h0
        exact hz (gf_ext hr hi)
      refine gf_ext ?_ ?_
      · change z.re * (z.re * (z.re * z.re + z.im * z.im)⁻¹) -
          z.im * -(z.im * (z.re * z.re + z.im * z.im)⁻¹) = 1
        have heq : z.re * (z.re * (z.re * z.re + z.im * z.im)⁻¹) -
            z.im * -(z.im * (z.re * z.re + z.im * z.im)⁻¹) =
          (z.re * z.re + z.im * z.im) * (z.re * z.re + z.im * z.im)⁻¹ := by ring
        rw [heq, mul_inv_cancel₀ hd]
      · change z.re * -(z.im * (z.re * z.re + z.im * z.im)⁻¹) +
          z.im * (z.re * (z.re * z.re + z.im * z.im)⁻¹) = 0
        ring
    inv_zero := gf_ext (by change (0 : F0.{u}) * _ = 0; rw [zero_mul])
      (by change -((0 : F0.{u}) * _) = 0; rw [zero_mul, neg_zero]) }

private def ofF0 : F0.{u} →+* GF.{u} where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := gf_ext (by simp only [gf_mul_re]; ring)
    (by simp only [gf_mul_im]; ring)
  map_zero' := rfl
  map_add' a b := gf_ext rfl (add_zero 0).symm

private def gI : GF.{u} := ⟨0, 1⟩

private lemma gI_sq : gI.{u} * gI.{u} = -1 :=
  gf_ext (by change (0 : F0.{u}) * 0 - 1 * 1 = -1; ring)
    (by change (0 : F0.{u}) * 1 + 1 * 0 = -(0 : F0.{u}); ring)

private lemma gf_decomp (z : GF.{u}) : z = ofF0 z.re + ofF0 z.im * gI :=
  gf_ext (by change z.re = z.re + (z.im * 0 - 0 * 1); ring)
    (by change z.im = 0 + (z.im * 1 + 0 * 0); ring)

private def gConj : GF.{u} →+* GF.{u} where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := gf_ext rfl neg_zero
  map_mul' z w := gf_ext (by simp only [gf_mul_re]; ring) (by simp only [gf_mul_im]; ring)
  map_zero' := gf_ext rfl neg_zero
  map_add' z w := gf_ext rfl (neg_add z.im w.im)

private lemma gConj_invol (z : GF.{u}) : gConj (gConj z) = z := gf_ext rfl (neg_neg z.im)
private lemma gConj_ofF0 (a : F0.{u}) : gConj (ofF0 a) = ofF0 a := gf_ext rfl neg_zero
private lemma gConj_gI : gConj gI.{u} = -gI.{u} := gf_ext neg_zero.symm rfl
private lemma gConj_eq_zero {z : GF.{u}} : gConj z = 0 ↔ z = 0 :=
  ⟨fun h => by rw [← gConj_invol z, h, map_zero], fun h => by rw [h, map_zero]⟩

private lemma gf_natCast_ne_zero {c : ℕ} (hc : 1 ≤ c) : (c : GF.{u}) ≠ 0 := by
  intro h
  have hq : (c : ℚ) = 0 := congr_arg ULift.down (congr_arg GF.re h)
  exact (Nat.cast_ne_zero.mpr (by omega)) hq

private lemma f0_two_ne_zero : (2 : F0.{u}) ≠ 0 := fun h =>
  two_ne_zero (congr_arg ULift.down h)

private instance instCharZeroGF : CharZero GF.{u} where
  cast_injective m n h := by
    have hq : (m : ℚ) = (n : ℚ) := congr_arg ULift.down (congr_arg GF.re h)
    exact Nat.cast_injective hq

/-! ### Section 2: Coordinate rings, étale ring maps `φXQ` and `φQU`, and involution `τRing` -/

private abbrev P0 : Type u := MvPolynomial (Fin 2) F0.{u}
private abbrev PU : Type u := MvPolynomial (Fin 2) GF.{u}
private abbrev RQ : Type u := Localization.Away (MvPolynomial.X 1 : P0.{u})
private abbrev RU : Type u := Localization.Away (MvPolynomial.X 1 : PU.{u})

private noncomputable def xQ : RQ.{u} := algebraMap P0 RQ (MvPolynomial.X 0)
private noncomputable def wQ : RQ.{u} := algebraMap P0 RQ (MvPolynomial.X 1)
private noncomputable def wQInv : RQ.{u} :=
  IsLocalization.Away.invSelf (MvPolynomial.X 1 : P0.{u})

private lemma wQ_mul_inv : wQ.{u} * wQInv.{u} = 1 :=
  IsLocalization.Away.mul_invSelf (MvPolynomial.X 1 : P0.{u})

private lemma isUnit_wQ : IsUnit wQ.{u} := IsUnit.of_mul_eq_one wQInv wQ_mul_inv

private lemma isUnit_two_RQ : IsUnit (2 : RQ.{u}) := by
  have h2 : IsUnit (2 : F0.{u}) := Ne.isUnit f0_two_ne_zero
  simpa [map_ofNat] using h2.map ((algebraMap P0 RQ).comp MvPolynomial.C)

private noncomputable def xU : RU.{u} := algebraMap PU RU (MvPolynomial.X 0)
private noncomputable def yU : RU.{u} := algebraMap PU RU (MvPolynomial.X 1)
private noncomputable def yUInv : RU.{u} :=
  IsLocalization.Away.invSelf (MvPolynomial.X 1 : PU.{u})

private lemma yU_mul_inv : yU.{u} * yUInv.{u} = 1 :=
  IsLocalization.Away.mul_invSelf (MvPolynomial.X 1 : PU.{u})

private lemma isUnit_yU : IsUnit yU.{u} := IsUnit.of_mul_eq_one yUInv yU_mul_inv

private noncomputable def cU (z : GF.{u}) : RU.{u} := algebraMap PU RU (MvPolynomial.C z)

private lemma cU_def (z : GF.{u}) : algebraMap PU RU (MvPolynomial.C z) = cU z := rfl
private lemma xU_def : algebraMap PU RU (MvPolynomial.X 0) = xU := rfl
private lemma yU_def : algebraMap PU RU (MvPolynomial.X 1) = yU := rfl
private lemma cU_mul (z w : GF.{u}) : cU z * cU w = cU (z * w) := by
  simp only [cU, ← map_mul]
private lemma cU_gI_sq : cU gI.{u} * cU gI.{u} = -1 := by
  rw [cU_mul, gI_sq, cU, map_neg, map_one, map_neg, map_one]

private noncomputable def liftRQ {S : Type u} [CommRing S] (fc : F0.{u} →+* S)
    (sx sw : S) (hsw : IsUnit sw) : RQ.{u} →+* S :=
  IsLocalization.Away.lift (MvPolynomial.X 1 : P0.{u}) (g := MvPolynomial.eval₂Hom fc
    (fun i => if i = 0 then sx else sw)) (by simpa using hsw)

private lemma liftRQ_C {S : Type u} [CommRing S] (fc : F0.{u} →+* S) (sx sw : S)
    (hsw : IsUnit sw) (a : F0.{u}) :
    liftRQ fc sx sw hsw (algebraMap P0 RQ (MvPolynomial.C a)) = fc a := by
  simp [liftRQ, IsLocalization.Away.lift_eq]

private lemma liftRQ_x {S : Type u} [CommRing S] (fc : F0.{u} →+* S) (sx sw : S)
    (hsw : IsUnit sw) : liftRQ fc sx sw hsw xQ = sx := by
  simp [liftRQ, xQ, IsLocalization.Away.lift_eq]

private lemma liftRQ_w {S : Type u} [CommRing S] (fc : F0.{u} →+* S) (sx sw : S)
    (hsw : IsUnit sw) : liftRQ fc sx sw hsw wQ = sw := by
  simp [liftRQ, wQ, IsLocalization.Away.lift_eq]

private lemma rq_hom_ext {S : Type u} [CommRing S] {f g : RQ.{u} →+* S}
    (hc : ∀ a : F0.{u}, f (algebraMap P0 RQ (MvPolynomial.C a)) =
      g (algebraMap P0 RQ (MvPolynomial.C a)))
    (hx : f xQ = g xQ) (hw : f wQ = g wQ) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : P0.{u})) ?_
  refine MvPolynomial.ringHom_ext (fun a => hc a) (fun i => ?_)
  fin_cases i
  · exact hx
  · exact hw

private noncomputable def liftRU {S : Type u} [CommRing S] (fc : GF.{u} →+* S)
    (sx sy : S) (hsy : IsUnit sy) : RU.{u} →+* S :=
  IsLocalization.Away.lift (MvPolynomial.X 1 : PU.{u}) (g := MvPolynomial.eval₂Hom fc
    (fun i => if i = 0 then sx else sy)) (by simpa using hsy)

private lemma liftRU_c {S : Type u} [CommRing S] (fc : GF.{u} →+* S) (sx sy : S)
    (hsy : IsUnit sy) (z : GF.{u}) : liftRU fc sx sy hsy (cU z) = fc z := by
  simp [liftRU, cU, IsLocalization.Away.lift_eq]

private lemma liftRU_x {S : Type u} [CommRing S] (fc : GF.{u} →+* S) (sx sy : S)
    (hsy : IsUnit sy) : liftRU fc sx sy hsy xU = sx := by
  simp [liftRU, xU, IsLocalization.Away.lift_eq]

private lemma liftRU_y {S : Type u} [CommRing S] (fc : GF.{u} →+* S) (sx sy : S)
    (hsy : IsUnit sy) : liftRU fc sx sy hsy yU = sy := by
  simp [liftRU, yU, IsLocalization.Away.lift_eq]

private lemma ru_hom_ext {S : Type u} [CommRing S] {f g : RU.{u} →+* S}
    (hc : ∀ z : GF.{u}, f (cU z) = g (cU z)) (hx : f xU = g xU) (hy : f yU = g yU) : f = g := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.X 1 : PU.{u})) ?_
  refine MvPolynomial.ringHom_ext (fun z => hc z) (fun i => ?_)
  fin_cases i
  · exact hx
  · exact hy

private lemma isUnit_cU_gI : IsUnit (cU gI.{u}) :=
  IsUnit.of_mul_eq_one (-cU gI.{u}) (by rw [mul_neg, cU_gI_sq, neg_neg])

private noncomputable def φXQ : RQ.{u} →+* RQ.{u} :=
  liftRQ ((algebraMap P0 RQ).comp MvPolynomial.C) xQ (-(wQ ^ 2)) (isUnit_wQ.pow 2).neg

private noncomputable def φQU : RQ.{u} →+* RU.{u} :=
  liftRQ ((algebraMap PU RU).comp (MvPolynomial.C.comp ofF0)) xU
    (cU gI * yU) (isUnit_cU_gI.mul isUnit_yU)

private noncomputable def τEnd : RU.{u} →+* RU.{u} :=
  liftRU ((algebraMap PU RU).comp (MvPolynomial.C.comp gConj)) xU (-yU) isUnit_yU.neg

private lemma τEnd_comp_self : τEnd.{u}.comp τEnd.{u} = RingHom.id RU.{u} := by
  refine ru_hom_ext (fun z => ?_) ?_ ?_
  · simp [τEnd, liftRU_c, cU_def, gConj_invol]
  · simp [τEnd, liftRU_x]
  · simp [τEnd, liftRU_y]

private lemma τEnd_invol (r : RU.{u}) : τEnd (τEnd r) = r :=
  RingHom.congr_fun τEnd_comp_self r

private lemma τEnd_comp_φQU : τEnd.{u}.comp φQU.{u} = φQU.{u} := by
  refine rq_hom_ext (fun a => ?_) ?_ ?_
  · simp [φQU, τEnd, liftRQ_C, liftRU_c, cU_def, gConj_ofF0]
  · simp [φQU, τEnd, liftRQ_x, liftRU_x]
  · simp [φQU, τEnd, liftRQ_w, liftRU_c, liftRU_y, cU_def, gConj_gI]

private lemma τEnd_φQU (r : RQ.{u}) : τEnd (φQU r) = φQU r :=
  RingHom.congr_fun τEnd_comp_φQU r

/-- A quadratic extension `R[T]/(T² + a)` is standard étale whenever `2` and `a` are units in `R`.
-/
private noncomputable def sqEtalePair {R : Type u} [CommRing R] (a : R)
    (h2 : IsUnit (2 : R)) (ha : IsUnit a) : StandardEtalePair R where
  f := Polynomial.X ^ 2 + Polynomial.C a
  g := 1
  monic_f := Polynomial.monic_X_pow_add_C a two_ne_zero
  cond := by
    let i2 : R := ↑(h2.unit⁻¹)
    let ia : R := ↑(ha.unit⁻¹)
    have hi2 : (2 : R) * i2 = 1 := h2.mul_val_inv
    have hia : a * ia = 1 := ha.mul_val_inv
    refine ⟨Polynomial.C (-i2 * ia) * Polynomial.X, Polynomial.C ia, 1, ?_⟩
    rw [one_pow, map_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero]
    have h2x : Polynomial.C ((2 : ℕ) : R) * Polynomial.X ^ (2 - 1) =
        Polynomial.C (2 : R) * Polynomial.X := by simp
    rw [h2x]
    calc Polynomial.C 2 * Polynomial.X * (Polynomial.C (-i2 * ia) * Polynomial.X) +
          (Polynomial.X ^ 2 + Polynomial.C a) * Polynomial.C ia
        = Polynomial.C (ia * (1 - 2 * i2)) * Polynomial.X ^ 2 + Polynomial.C (a * ia) := by
          simp only [map_sub, map_mul, map_one, map_ofNat, map_neg]
          ring
      _ = 1 := by rw [hi2, sub_self, mul_zero, map_zero, zero_mul, zero_add, hia, map_one]

private lemma sqEtalePair_X_sq {R : Type u} [CommRing R] (a : R) (h2 : IsUnit (2 : R))
    (ha : IsUnit a) :
    (sqEtalePair a h2 ha).X ^ 2 = -algebraMap R (sqEtalePair a h2 ha).Ring a := by
  have h : Polynomial.aeval (sqEtalePair a h2 ha).X
      (Polynomial.X ^ 2 + Polynomial.C a : Polynomial R) = 0 :=
    (sqEtalePair a h2 ha).hasMap_X.1
  simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma sqEtalePair_isUnit_X {R : Type u} [CommRing R] (a : R) (h2 : IsUnit (2 : R))
    (ha : IsUnit a) : IsUnit (sqEtalePair a h2 ha).X := by
  set P := sqEtalePair a h2 ha
  refine IsUnit.of_mul_eq_one (-algebraMap R P.Ring (↑(ha.unit⁻¹)) * P.X) ?_
  have hmul : P.X * (-algebraMap R P.Ring (↑(ha.unit⁻¹)) * P.X) =
      -algebraMap R P.Ring (↑(ha.unit⁻¹)) * P.X ^ 2 := by ring
  rw [hmul, sqEtalePair_X_sq, mul_neg, neg_mul, neg_neg, ← map_mul, ha.val_inv_mul, map_one]

private lemma φXQ_etale : RingHom.Etale φXQ.{u} := by
  let _ : Algebra RQ.{u} RQ.{u} := φXQ.{u}.toAlgebra
  let P := sqEtalePair wQ.{u} isUnit_two_RQ isUnit_wQ
  have hmap : P.HasMap wQ.{u} := by
    refine ⟨?_, by simp [P, sqEtalePair]⟩
    simp only [P, sqEtalePair, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change wQ ^ 2 + φXQ wQ = 0
    simp [φXQ, liftRQ_w]
  let fwd : P.Ring →ₐ[RQ.{u}] RQ.{u} := P.lift wQ hmap
  let bwdRing : RQ.{u} →+* P.Ring :=
    liftRQ ((algebraMap RQ P.Ring).comp ((algebraMap P0 RQ).comp MvPolynomial.C))
      (algebraMap RQ P.Ring xQ) P.X (sqEtalePair_isUnit_X wQ isUnit_two_RQ isUnit_wQ)
  have hbwd_comm : bwdRing.comp φXQ = algebraMap RQ P.Ring := by
    refine rq_hom_ext (fun a => ?_) ?_ ?_
    · simp [bwdRing, φXQ, liftRQ_C]
    · simp [bwdRing, φXQ, liftRQ_x]
    · simp [bwdRing, φXQ, liftRQ_w, P, sqEtalePair_X_sq]
  let bwd : RQ.{u} →ₐ[RQ.{u}] P.Ring := { bwdRing with commutes' := RingHom.congr_fun hbwd_comm }
  have hfb : bwd.comp fwd = AlgHom.id RQ P.Ring :=
    P.hom_ext (by simp [fwd, bwd, bwdRing, liftRQ_w])
  have hbf : fwd.toRingHom.comp bwdRing = RingHom.id RQ := by
    refine rq_hom_ext (fun a => ?_) ?_ ?_
    · change fwd (bwdRing _) = _
      rw [liftRQ_C, RingHom.comp_apply, AlgHom.commutes]
      exact liftRQ_C _ _ _ (isUnit_wQ.pow 2).neg a
    · change fwd (bwdRing xQ) = xQ
      rw [liftRQ_x, AlgHom.commutes]
      exact liftRQ_x _ _ _ (isUnit_wQ.pow 2).neg
    · change fwd (bwdRing wQ) = wQ
      simp [bwdRing, liftRQ_w, fwd]
  let eqv : P.Ring ≃ₐ[RQ.{u}] RQ.{u} :=
    AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext fun r => RingHom.congr_fun hbf r)
      (AlgHom.ext fun r => AlgHom.congr_fun hfb r)
  exact Algebra.Etale.of_equiv eqv

private lemma φQU_etale : RingHom.Etale φQU.{u} := by
  let _ : Algebra RQ.{u} RU.{u} := φQU.{u}.toAlgebra
  let P := sqEtalePair (1 : RQ.{u}) isUnit_two_RQ isUnit_one
  have hmap : P.HasMap (cU gI.{u}) := by
    refine ⟨?_, by simp [P, sqEtalePair]⟩
    simp only [P, sqEtalePair, map_add, map_pow, Polynomial.aeval_X, map_one]
    have hsq : cU gI.{u} ^ 2 = -1 := by
      rw [sq, cU, ← map_mul, ← map_mul, gI_sq, map_neg, map_one, map_neg, map_one]
    rw [hsq, neg_add_cancel]
  let fwd : P.Ring →ₐ[RQ.{u}] RU.{u} := P.lift (cU gI) hmap
  have hPX_sq : P.X * P.X = -1 := by
    simpa [sq, P] using sqEtalePair_X_sq (1 : RQ.{u}) isUnit_two_RQ isUnit_one
  let fcP : GF.{u} →+* P.Ring :=
    { toFun := fun z =>
        algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C z.re)) +
          algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C z.im)) * P.X
      map_one' := by simp [gf_one_re, gf_one_im]
      map_zero' := by simp [gf_zero_re, gf_zero_im]
      map_add' := fun z w => by
        change algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C (z.re + w.re))) +
            algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C (z.im + w.im))) * P.X = _
        simp only [map_add]; ring
      map_mul' := fun z w => by
        change algebraMap RQ P.Ring
              (algebraMap P0 RQ (MvPolynomial.C (z.re * w.re - z.im * w.im))) +
            algebraMap RQ P.Ring
              (algebraMap P0 RQ (MvPolynomial.C (z.re * w.im + z.im * w.re))) * P.X = _
        simp only [map_sub, map_add, map_mul]
        set ar := algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C z.re))
        set ai := algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C z.im))
        set br := algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C w.re))
        set bi := algebraMap RQ P.Ring (algebraMap P0 RQ (MvPolynomial.C w.im))
        calc ar * br - ai * bi + (ar * bi + ai * br) * P.X
            = ar * br + ai * bi * (-1) + (ar * bi + ai * br) * P.X := by ring
          _ = (ar + ai * P.X) * (br + bi * P.X) := by rw [← hPX_sq]; ring }
  have huY : IsUnit (-P.X * algebraMap RQ P.Ring wQ) :=
    (sqEtalePair_isUnit_X (1 : RQ.{u}) isUnit_two_RQ isUnit_one).neg.mul
      (isUnit_wQ.map (algebraMap RQ P.Ring))
  let bwdRing : RU.{u} →+* P.Ring := liftRU fcP (algebraMap RQ P.Ring xQ)
    (-P.X * algebraMap RQ P.Ring wQ) huY
  have hbwd_comm : bwdRing.comp φQU = algebraMap RQ P.Ring := by
    refine rq_hom_ext (fun a => ?_) ?_ ?_
    · simp [bwdRing, φQU, liftRQ_C, cU_def, liftRU_c, fcP, ofF0]
    · simp [bwdRing, φQU, liftRQ_x, liftRU_x]
    · simp only [RingHom.comp_apply, φQU, liftRQ_w, map_mul, bwdRing, liftRU_c, liftRU_y]
      have hfcI : fcP gI = P.X := by simp [fcP, gI]
      rw [hfcI]
      calc P.X * (-P.X * algebraMap RQ P.Ring wQ)
          = -(P.X * P.X) * algebraMap RQ P.Ring wQ := by ring
        _ = algebraMap RQ P.Ring wQ := by rw [hPX_sq, neg_neg, one_mul]
  let bwd : RU.{u} →ₐ[RQ.{u}] P.Ring := { bwdRing with commutes' := RingHom.congr_fun hbwd_comm }
  have hfb : bwd.comp fwd = AlgHom.id RQ P.Ring :=
    P.hom_ext (by simp [fwd, bwd, bwdRing, liftRU_c, fcP, gI])
  have hbf : fwd.toRingHom.comp bwdRing = RingHom.id RU := by
    refine ru_hom_ext (fun z => ?_) ?_ ?_
    · change fwd (bwdRing (cU z)) = cU z
      simp only [bwdRing, liftRU_c, fcP, map_add, map_mul, AlgHom.commutes, fwd,
        StandardEtalePair.lift_X, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      change φQU (algebraMap P0 RQ (MvPolynomial.C z.re)) +
        φQU (algebraMap P0 RQ (MvPolynomial.C z.im)) * cU gI = cU z
      simp only [φQU, liftRQ_C, RingHom.comp_apply, cU_def]
      rw [cU_mul]; simp only [cU, ← map_add, ← gf_decomp z]
    · change fwd (bwdRing xU) = xU
      simp only [bwdRing, liftRU_x, AlgHom.commutes]
      exact liftRQ_x _ _ _ (isUnit_cU_gI.mul isUnit_yU)
    · change fwd (bwdRing yU) = yU
      simp only [bwdRing, liftRU_y, map_mul, map_neg, AlgHom.commutes, fwd,
        StandardEtalePair.lift_X]
      change -cU gI * φQU wQ = yU
      rw [φQU, liftRQ_w]
      have hI2 : cU gI.{u} * cU gI.{u} = -1 := by
        rw [cU, ← map_mul, ← map_mul, gI_sq, map_neg, map_one, map_neg, map_one]
      calc -cU gI * (cU gI * yU) = -(cU gI * cU gI) * yU := by ring
        _ = yU := by rw [hI2, neg_neg, one_mul]
  let eqv : P.Ring ≃ₐ[RQ.{u}] RU.{u} :=
    AlgEquiv.ofAlgHom fwd bwd (AlgHom.ext fun r => RingHom.congr_fun hbf r)
      (AlgHom.ext fun r => AlgHom.congr_fun hfb r)
  exact Algebra.Etale.of_equiv eqv

/-! ### Section 3: Schemes `X, Q, U, V`, étale morphisms, and split closed points -/

private noncomputable def schX : Scheme.{u} := Spec (CommRingCat.of RQ.{u})
private noncomputable def schQ : Scheme.{u} := Spec (CommRingCat.of RQ.{u})
private noncomputable def schU : Scheme.{u} := Spec (CommRingCat.of RU.{u})
private noncomputable def schV : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.Away xU.{u}))

private noncomputable def fQ : schQ.{u} ⟶ schX.{u} := Spec.map (CommRingCat.ofHom φXQ.{u})
private noncomputable def q0 : schU.{u} ⟶ schQ.{u} := Spec.map (CommRingCat.ofHom φQU.{u})
private noncomputable def fU : schU.{u} ⟶ schX.{u} := q0.{u} ≫ fQ.{u}
private noncomputable def τHom : schU.{u} ⟶ schU.{u} := Spec.map (CommRingCat.ofHom τEnd.{u})

private lemma fQ_etale : Etale fQ.{u} :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr φXQ_etale

private lemma q0_etale : Etale q0.{u} :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr φQU_etale

private lemma fU_etale : Etale fU.{u} := by
  have := q0_etale.{u}; have := fQ_etale.{u}
  exact inferInstanceAs (Etale (q0.{u} ≫ fQ.{u}))

private lemma τHom_comp_self : τHom.{u} ≫ τHom.{u} = 𝟙 schU.{u} := by
  have h : CommRingCat.ofHom τEnd.{u} ≫ CommRingCat.ofHom τEnd.{u} =
      𝟙 (CommRingCat.of RU.{u}) := by
    rw [← CommRingCat.ofHom_comp, τEnd_comp_self, CommRingCat.ofHom_id]
  exact (Spec.map_comp _ _).symm.trans ((congr_arg Spec.map h).trans (Spec.map_id _))

private lemma τHom_isIso : IsIso τHom.{u} := ⟨τHom.{u}, τHom_comp_self, τHom_comp_self⟩

private lemma τHom_comp_q0 : τHom.{u} ≫ q0.{u} = q0.{u} := by
  have h : CommRingCat.ofHom φQU.{u} ≫ CommRingCat.ofHom τEnd.{u} =
      CommRingCat.ofHom φQU.{u} := by
    rw [← CommRingCat.ofHom_comp, τEnd_comp_φQU]
  exact (Spec.map_comp _ _).symm.trans (congr_arg Spec.map h)

private noncomputable def p1Hom : schV.{u} ⟶ schU.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap RU.{u} (Localization.Away xU.{u})))

private noncomputable def p2Hom : schV.{u} ⟶ schU.{u} := p1Hom.{u} ≫ τHom.{u}

private instance p1Hom_isOpenImmersion : IsOpenImmersion p1Hom.{u} :=
  IsOpenImmersion.of_isLocalization xU.{u}

private instance p2Hom_isOpenImmersion : IsOpenImmersion p2Hom.{u} := by
  have := τHom_isIso.{u}
  exact inferInstanceAs (IsOpenImmersion (p1Hom.{u} ≫ τHom.{u}))

private lemma p1_comp_q0_eq : p1Hom.{u} ≫ q0.{u} = p2Hom.{u} ≫ q0.{u} := by
  rw [p2Hom, Category.assoc, τHom_comp_q0]

private lemma p1_comp_fU_eq : p1Hom.{u} ≫ fU.{u} = p2Hom.{u} ≫ fU.{u} := by
  rw [fU, ← Category.assoc, p1_comp_q0_eq, Category.assoc]

private lemma isUnit_c_mul_gI {c : ℕ} (hc : 1 ≤ c) : IsUnit ((c : GF.{u}) * gI.{u}) :=
  (Ne.isUnit (gf_natCast_ne_zero hc)).mul (Ne.isUnit fun h =>
    one_ne_zero (congr_arg GF.im h))

private noncomputable def epsC (c : ℕ) (hc : 1 ≤ c) : RQ.{u} →+* GF.{u} :=
  liftRQ ofF0 0 ((c : GF.{u}) * gI) (isUnit_c_mul_gI hc)

private noncomputable def evSign (s : GF.{u}) (hs : s ≠ 0) : RU.{u} →+* GF.{u} :=
  liftRU (RingHom.id GF.{u}) 0 s (Ne.isUnit hs)

private noncomputable def evPlus (c : ℕ) (hc : 1 ≤ c) : RU.{u} →+* GF.{u} :=
  evSign (c : GF.{u}) (gf_natCast_ne_zero hc)

private noncomputable def evMinus (c : ℕ) (hc : 1 ≤ c) : RU.{u} →+* GF.{u} :=
  evSign (-(c : GF.{u})) (neg_ne_zero.mpr (gf_natCast_ne_zero hc))

private lemma epsC_surj (c : ℕ) (hc : 1 ≤ c) : Function.Surjective (epsC.{u} c hc) := by
  intro z
  have hc0 : (c : F0.{u}) ≠ 0 := fun h =>
    (Nat.cast_ne_zero.mpr (by omega)) (congr_arg ULift.down h)
  refine ⟨algebraMap P0 RQ (MvPolynomial.C z.re) +
    algebraMap P0 RQ (MvPolynomial.C (z.im * (c : F0.{u})⁻¹)) * wQ, ?_⟩
  simp only [epsC, map_add, map_mul, liftRQ_C, liftRQ_w]
  have hci : (c : GF.{u}) = ofF0 (c : F0.{u}) := rfl
  have hinv : ofF0 (c : F0.{u})⁻¹ * ofF0 (c : F0.{u}) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
  rw [hci,
    show ofF0 z.im * ofF0 (c : F0.{u})⁻¹ * (ofF0 (c : F0.{u}) * gI) =
      ofF0 z.im * (ofF0 (c : F0.{u})⁻¹ * ofF0 (c : F0.{u})) * gI by ring,
    hinv, mul_one]
  exact (gf_decomp z).symm

private lemma evSign_surj (s : GF.{u}) (hs : s ≠ 0) : Function.Surjective (evSign s hs) :=
  fun z => ⟨cU z, liftRU_c _ _ _ _ z⟩

private lemma ker_isMaximal {R : Type u} [CommRing R] (φ : R →+* GF.{u})
    (hφ : Function.Surjective φ) : (RingHom.ker φ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective φ hφ

private noncomputable def ptQ (c : ℕ) (hc : 1 ≤ c) : schQ.{u} :=
  (⟨RingHom.ker (epsC.{u} c hc), (ker_isMaximal _ (epsC_surj c hc)).isPrime⟩ :
    PrimeSpectrum RQ.{u})

private noncomputable def ptPlus (c : ℕ) (hc : 1 ≤ c) : schU.{u} :=
  (⟨RingHom.ker (evPlus.{u} c hc), (ker_isMaximal _ (evSign_surj _ _)).isPrime⟩ :
    PrimeSpectrum RU.{u})

private noncomputable def ptMinus (c : ℕ) (hc : 1 ≤ c) : schU.{u} :=
  (⟨RingHom.ker (evMinus.{u} c hc), (ker_isMaximal _ (evSign_surj _ _)).isPrime⟩ :
    PrimeSpectrum RU.{u})

private lemma isClosed_ptQ (c : ℕ) (hc : 1 ≤ c) : IsClosed ({ptQ.{u} c hc} : Set schQ.{u}) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (ptQ c hc)).mpr
    (ker_isMaximal _ (epsC_surj c hc))

private lemma isClosed_ptPlus (c : ℕ) (hc : 1 ≤ c) :
    IsClosed ({ptPlus.{u} c hc} : Set schU.{u}) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (ptPlus c hc)).mpr
    (ker_isMaximal _ (evSign_surj _ _))

private lemma isClosed_ptMinus (c : ℕ) (hc : 1 ≤ c) :
    IsClosed ({ptMinus.{u} c hc} : Set schU.{u}) :=
  (PrimeSpectrum.isClosed_singleton_iff_isMaximal (ptMinus c hc)).mpr
    (ker_isMaximal _ (evSign_surj _ _))

private lemma ptPlus_ne_ptMinus (c : ℕ) (hc : 1 ≤ c) : ptPlus.{u} c hc ≠ ptMinus.{u} c hc := by
  intro h
  have hmem : yU - cU (c : GF.{u}) ∈ (ptPlus.{u} c hc).asIdeal := by
    change evPlus c hc (yU - cU (c : GF.{u})) = 0
    simp [evPlus, evSign, liftRU_y, liftRU_c]
  rw [h] at hmem
  change evMinus c hc (yU - cU (c : GF.{u})) = 0 at hmem
  simp only [evMinus, evSign, map_sub, liftRU_y, liftRU_c, RingHom.id_apply] at hmem
  have h2c : (2 * c : ℕ) = 0 := by
    have h0 : ((2 * c : ℕ) : GF.{u}) = 0 := by
      push_cast
      calc (2 : GF.{u}) * (c : GF.{u}) = -(-(c : GF.{u}) - (c : GF.{u})) := by ring
        _ = 0 := by rw [hmem, neg_zero]
    exact Nat.cast_eq_zero.mp h0
  omega

private lemma evMinus_comp_τEnd (c : ℕ) (hc : 1 ≤ c) :
    (evMinus.{u} c hc).comp τEnd.{u} = gConj.comp (evPlus.{u} c hc) := by
  refine ru_hom_ext (fun z => ?_) ?_ ?_
  · simp [evMinus, evPlus, evSign, τEnd, liftRU_c, cU_def]
  · simp [evMinus, evPlus, evSign, τEnd, liftRU_x]
  · simp only [RingHom.comp_apply, τEnd, map_neg, liftRU_y, evMinus, evPlus, evSign, neg_neg]
    exact (gConj_ofF0 (c : F0.{u})).symm

private lemma evPlus_comp_τEnd (c : ℕ) (hc : 1 ≤ c) :
    (evPlus.{u} c hc).comp τEnd.{u} = gConj.comp (evMinus.{u} c hc) := by
  ext r
  have h := RingHom.congr_fun (evMinus_comp_τEnd c hc) (τEnd r)
  simp only [RingHom.comp_apply, τEnd_invol] at h
  simpa only [RingHom.comp_apply, gConj_invol] using (congr_arg gConj h).symm

private lemma evPlus_comp_φQU (c : ℕ) (hc : 1 ≤ c) :
    (evPlus.{u} c hc).comp φQU.{u} = epsC.{u} c hc := by
  refine rq_hom_ext (fun a => ?_) ?_ ?_
  · simp [evPlus, evSign, φQU, epsC, liftRQ_C, cU_def, liftRU_c]
  · simp [evPlus, evSign, φQU, epsC, liftRQ_x, liftRU_x]
  · simp [evPlus, evSign, φQU, epsC, liftRQ_w, liftRU_c, liftRU_y, mul_comm]

private lemma q0_ptPlus (c : ℕ) (hc : 1 ≤ c) : q0.{u} (ptPlus.{u} c hc) = ptQ.{u} c hc := by
  apply PrimeSpectrum.ext
  ext r
  change evPlus c hc (φQU r) = 0 ↔ epsC c hc r = 0
  rw [← RingHom.comp_apply, evPlus_comp_φQU]

private lemma q0_ptMinus (c : ℕ) (hc : 1 ≤ c) : q0.{u} (ptMinus.{u} c hc) = ptQ.{u} c hc := by
  apply PrimeSpectrum.ext
  ext r
  change evMinus c hc (φQU r) = 0 ↔ epsC c hc r = 0
  rw [← τEnd_φQU r, ← RingHom.comp_apply (evMinus c hc), evMinus_comp_τEnd,
    RingHom.comp_apply, gConj_eq_zero, ← RingHom.comp_apply, evPlus_comp_φQU]

private lemma ker_evSign_le {s : GF.{u}} (hs : s ≠ 0) {I : Ideal RU.{u}}
    (hx : xU ∈ I) (hy : yU - cU s ∈ I) : RingHom.ker (evSign s hs) ≤ I := by
  intro r hr
  obtain ⟨⟨p, _, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (MvPolynomial.X 1 : PU.{u})) r
  have hmk : IsLocalization.mk' RU.{u} p
      (⟨MvPolynomial.X 1 ^ k, k, rfl⟩ : Submonoid.powers (MvPolynomial.X 1 : PU.{u})) =
      algebraMap PU RU p * yUInv ^ k := by
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    congr 1
    symm
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    rw [map_pow, yU_def, ← mul_pow, mul_comm yUInv yU, yU_mul_inv, one_pow, map_one]
  have hquot : Ideal.Quotient.mk I (algebraMap PU RU p) =
      Ideal.Quotient.mk I (cU (evSign s hs (algebraMap PU RU p))) := by
    let f1 : PU.{u} →+* RU.{u} ⧸ I := (Ideal.Quotient.mk I).comp (algebraMap PU RU)
    let f2 : PU.{u} →+* RU.{u} ⧸ I :=
      ((Ideal.Quotient.mk I).comp ((algebraMap PU RU).comp MvPolynomial.C)).comp
        ((evSign s hs).comp (algebraMap PU RU))
    have heq : f1 = f2 := by
      refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
      · change Ideal.Quotient.mk I (cU z) = Ideal.Quotient.mk I (cU (evSign s hs (cU z)))
        rw [evSign, liftRU_c, RingHom.id_apply]
      · fin_cases i
        · change Ideal.Quotient.mk I xU = Ideal.Quotient.mk I (cU (evSign s hs xU))
          rw [evSign, liftRU_x, cU, map_zero, map_zero, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
        · change Ideal.Quotient.mk I yU = Ideal.Quotient.mk I (cU (evSign s hs yU))
          rw [evSign, liftRU_y]
          exact Ideal.Quotient.eq.mpr hy
    exact RingHom.congr_fun heq p
  have hp0 : evSign s hs (algebraMap PU RU p) = 0 := by
    have hr' : evSign s hs (algebraMap PU RU p * yUInv ^ k) = 0 := by
      rw [← hmk]; exact hr
    rw [map_mul, map_pow] at hr'
    have hinv : evSign s hs yUInv ≠ 0 := fun h0 => by
      have h1 := congr_arg (evSign s hs) yU_mul_inv
      simp [h0] at h1
    exact (mul_eq_zero.mp hr').resolve_right (pow_ne_zero k hinv)
  rw [hp0, cU, map_zero, map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem] at hquot
  change IsLocalization.mk' RU p
      (⟨MvPolynomial.X 1 ^ k, k, rfl⟩ : Submonoid.powers (MvPolynomial.X 1 : PU.{u})) ∈ I
  rw [hmk]
  exact I.mul_mem_right _ hquot

private lemma eq_ptPlus_or_ptMinus {c : ℕ} (hc : 1 ≤ c) {p : schU.{u}}
    (hp : q0.{u} p = ptQ.{u} c hc) : p = ptPlus.{u} c hc ∨ p = ptMinus.{u} c hc := by
  have hmem : ∀ r : RQ.{u}, epsC c hc r = 0 → φQU r ∈ p.asIdeal := fun r hr => by
    have h1 : r ∈ (ptQ c hc).asIdeal := hr
    rw [← hp] at h1
    exact h1
  have hx : xU ∈ p.asIdeal := by
    simpa [φQU, liftRQ_x] using hmem xQ (by simp [epsC, liftRQ_x])
  have hw2 : φQU (wQ ^ 2 + algebraMap P0 RQ (MvPolynomial.C ((c : F0.{u}) ^ 2))) ∈ p.asIdeal := by
    refine hmem _ ?_
    simp only [epsC, map_add, map_pow, liftRQ_w, liftRQ_C]
    have hci : ofF0 (c : F0.{u}) = (c : GF.{u}) := rfl
    rw [hci, mul_pow, sq gI, gI_sq]
    ring
  have hfac : φQU (wQ ^ 2 + algebraMap P0 RQ (MvPolynomial.C ((c : F0.{u}) ^ 2))) =
      -((yU - cU (c : GF.{u})) * (yU + cU (c : GF.{u}))) := by
    simp only [φQU, map_add, map_pow, liftRQ_w, liftRQ_C, RingHom.comp_apply, cU_def]
    have hcc : ofF0 (c : F0.{u}) = (c : GF.{u}) := rfl
    have hI2 : cU gI.{u} ^ 2 = -1 := by rw [sq, cU_gI_sq]
    rw [hcc, mul_pow, hI2]; ring
  rw [hfac, p.asIdeal.neg_mem_iff] at hw2
  rcases p.isPrime.mem_or_mem hw2 with h1 | h2
  · left
    apply PrimeSpectrum.ext
    exact ((ker_isMaximal _ (evSign_surj _ _)).eq_of_le p.isPrime.ne_top
      (ker_evSign_le _ hx h1)).symm
  · right
    apply PrimeSpectrum.ext
    have h2' : yU - cU (-(c : GF.{u})) ∈ p.asIdeal := by
      simpa [cU, sub_eq_add_neg] using h2
    exact ((ker_isMaximal _ (evSign_surj _ _)).eq_of_le p.isPrime.ne_top
      (ker_evSign_le _ hx h2')).symm

/-! ### Section 4: Glued étale test schemes `T_c` separating `P_c⁺` and `P_c⁻` -/

private lemma exists_separating_test (c : ℕ) (hc : 1 ≤ c) :
    ∃ (T : Scheme.{u}) (πT : T ⟶ schX.{u}) (h : schU.{u} ⟶ T),
      Etale πT ∧ h ≫ πT = fU.{u} ∧ p1Hom.{u} ≫ h = p2Hom.{u} ≫ h ∧
      h (ptPlus.{u} c hc) ≠ h (ptMinus.{u} c hc) := by
  let Ω : schQ.{u}.Opens := ⟨{ptQ.{u} c hc}ᶜ, (isClosed_ptQ c hc).isOpen_compl⟩
  let T : Scheme.{u} := pushout Ω.ι Ω.ι
  let inl : schQ.{u} ⟶ T := pushout.inl Ω.ι Ω.ι
  let inr : schQ.{u} ⟶ T := pushout.inr Ω.ι Ω.ι
  let πT : T ⟶ schX.{u} := pushout.desc fQ.{u} fQ.{u} rfl
  have hπT : Etale πT := by
    have := fQ_etale.{u}
    let 𝒰 := Scheme.IsLocallyDirected.openCover (span Ω.ι Ω.ι)
    have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
    refine IsZariskiLocalAtSource.of_openCover (P := @Etale) 𝒰 (fun j => ?_)
    rcases j with (_ | (_ | _))
    · change Etale (colimit.ι (span Ω.ι Ω.ι) WalkingSpan.zero ≫ πT)
      have heq : colimit.ι (span Ω.ι Ω.ι) WalkingSpan.zero ≫ πT = Ω.ι ≫ fQ := by
        simpa using (colimit.w_assoc (span Ω.ι Ω.ι) WalkingSpan.Hom.fst πT).symm.trans
          (by change Ω.ι ≫ (inl ≫ πT) = Ω.ι ≫ fQ; rw [pushout.inl_desc])
      rw [heq]; exact inferInstanceAs (Etale (Ω.ι ≫ fQ))
    · change Etale (inl ≫ πT)
      rw [pushout.inl_desc]; infer_instance
    · change Etale (inr ≫ πT)
      rw [pushout.inr_desc]; infer_instance
  have hne : inl (ptQ c hc) ≠ inr (ptQ c hc) := by
    intro heq
    obtain ⟨k, fi, fj, z, hzi, _⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := span Ω.ι Ω.ι)
        (i := WalkingSpan.left) (j := WalkingSpan.right)).mp heq
    rcases k with (_ | (_ | _))
    · have hfi : fi = WalkingSpan.Hom.fst := by cases fi; rfl
      subst hfi
      exact z.2 hzi
    · cases fj
    · cases fi
  let U1 : schU.{u}.Opens := ⟨{ptMinus.{u} c hc}ᶜ, (isClosed_ptMinus c hc).isOpen_compl⟩
  let U2 : schU.{u}.Opens := ⟨{ptPlus.{u} c hc}ᶜ, (isClosed_ptPlus c hc).isOpen_compl⟩
  let fam : Bool → schU.{u}.Opens := fun b => if b then U1 else U2
  have htop : iSup fam = ⊤ := by
    rw [eq_top_iff]
    intro p _
    rw [TopologicalSpace.Opens.mem_iSup]
    by_cases hp : p = ptMinus c hc
    · refine ⟨false, ?_⟩
      change p ≠ ptPlus c hc
      rw [hp]; exact (ptPlus_ne_ptMinus c hc).symm
    · exact ⟨true, hp⟩
  have hsup_cov : ∀ p : schU.{u}, ∃ b : Bool, p ∈ fam b := fun p =>
    TopologicalSpace.Opens.mem_iSup.mp (htop ▸ TopologicalSpace.Opens.mem_top p)
  let 𝒲 : schU.{u}.OpenCover :=
    { I₀ := Bool
      X := fun b => (fam b : Scheme.{u})
      f := fun b => (fam b).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun p => ?_, fun b => inferInstance⟩
        obtain ⟨b, hb⟩ := hsup_cov p
        exact ⟨b, ⟨p, hb⟩, rfl⟩ }
  let fm : ∀ b : Bool, 𝒲.X b ⟶ T := fun b =>
    match b with
    | true => U1.ι ≫ q0 ≫ inl
    | false => U2.ι ≫ q0 ≫ inr
  have hagree : ∀ (W : Scheme.{u}) (a1 : W ⟶ U1) (a2 : W ⟶ U2),
      a1 ≫ U1.ι = a2 ≫ U2.ι → a1 ≫ U1.ι ≫ q0 ≫ inl = a2 ≫ U2.ι ≫ q0 ≫ inr := by
    intro W a1 a2 ha
    have hrange : Set.range (a1 ≫ U1.ι ≫ q0).base ⊆ (Ω : Set schQ.{u}) := by
      rintro _ ⟨w, rfl⟩
      change q0 ((a1 ≫ U1.ι) w) ≠ ptQ c hc
      intro hq
      rcases eq_ptPlus_or_ptMinus hc hq with hpos | hneg
      · have hw2 : (a2 ≫ U2.ι) w ≠ ptPlus c hc := (a2 w).2
        rw [← ha] at hw2
        exact hw2 hpos
      · exact (a1 w).2 hneg
    have hrange' : Set.range (a1 ≫ U1.ι ≫ q0).base ⊆ Set.range Ω.ι.base := by
      rwa [Ω.range_ι]
    let lft : W ⟶ Ω := IsOpenImmersion.lift Ω.ι (a1 ≫ U1.ι ≫ q0) hrange'
    have hlft : lft ≫ Ω.ι = a1 ≫ U1.ι ≫ q0 := IsOpenImmersion.lift_fac Ω.ι _ hrange'
    calc a1 ≫ U1.ι ≫ q0 ≫ inl = (a1 ≫ U1.ι ≫ q0) ≫ inl := by simp [Category.assoc]
      _ = lft ≫ (Ω.ι ≫ inl) := by rw [← hlft, Category.assoc]
      _ = lft ≫ (Ω.ι ≫ inr) := by rw [pushout.condition]
      _ = (a1 ≫ U1.ι ≫ q0) ≫ inr := by rw [← Category.assoc, hlft]
      _ = a2 ≫ U2.ι ≫ q0 ≫ inr := by simp only [← Category.assoc, ha]
  let h : schU.{u} ⟶ T := 𝒲.glueMorphisms fm (fun b1 b2 => by
    cases b1 <;> cases b2
    · exact pullback.condition_assoc (q0 ≫ inr)
    · symm
      exact hagree _ (pullback.snd _ _) (pullback.fst _ _) pullback.condition.symm
    · exact hagree _ (pullback.fst _ _) (pullback.snd _ _) pullback.condition
    · exact pullback.condition_assoc (q0 ≫ inl))
  have hh_true : U1.ι ≫ h = U1.ι ≫ q0 ≫ inl := 𝒲.ι_glueMorphisms fm _ true
  have hh_false : U2.ι ≫ h = U2.ι ≫ q0 ≫ inr := 𝒲.ι_glueMorphisms fm _ false
  refine ⟨T, πT, h, hπT, ?_, ?_, ?_⟩
  · refine 𝒲.hom_ext _ _ (fun b => ?_)
    cases b
    · change (U2.ι ≫ h) ≫ πT = U2.ι ≫ fU
      rw [hh_false, Category.assoc, Category.assoc, pushout.inr_desc]; rfl
    · change (U1.ι ≫ h) ≫ πT = U1.ι ≫ fU
      rw [hh_true, Category.assoc, Category.assoc, pushout.inl_desc]; rfl
  · have hx_in : xU ∈ (ptMinus.{u} c hc).asIdeal := by
      change evMinus c hc xU = 0
      simp [evMinus, evSign, liftRU_x]
    have hv_not : ∀ v : schV.{u}, p1Hom v ≠ ptMinus c hc ∧ p2Hom v ≠ ptMinus c hc := by
      intro v
      have hxu : IsUnit (algebraMap RU (Localization.Away xU) xU) :=
        IsLocalization.Away.algebraMap_isUnit xU
      refine ⟨fun h1 => ?_, fun h2 => ?_⟩
      · have hm : xU ∈ (p1Hom v).asIdeal := h1 ▸ hx_in
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hm hxu)
      · have hτx : τEnd xU = xU := liftRU_x _ _ _ _
        have hm : xU ∈ (p2Hom v).asIdeal := h2 ▸ hx_in
        have hm' : algebraMap RU (Localization.Away xU) (τEnd xU) ∈ v.asIdeal := hm
        rw [hτx] at hm'
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hm' hxu)
    have hr1 : Set.range p1Hom.base ⊆ Set.range U1.ι.base := by
      rw [U1.range_ι]; rintro _ ⟨v, rfl⟩; exact (hv_not v).1
    have hr2 : Set.range p2Hom.base ⊆ Set.range U1.ι.base := by
      rw [U1.range_ι]; rintro _ ⟨v, rfl⟩; exact (hv_not v).2
    have h1 : p1Hom ≫ h = p1Hom ≫ q0 ≫ inl := by
      calc p1Hom ≫ h = (IsOpenImmersion.lift U1.ι p1Hom hr1 ≫ U1.ι) ≫ h := by
            rw [IsOpenImmersion.lift_fac]
        _ = IsOpenImmersion.lift U1.ι p1Hom hr1 ≫ (U1.ι ≫ q0 ≫ inl) := by
            rw [Category.assoc, hh_true]
        _ = p1Hom ≫ q0 ≫ inl := by
            rw [← Category.assoc, IsOpenImmersion.lift_fac]
    have h2 : p2Hom ≫ h = p2Hom ≫ q0 ≫ inl := by
      calc p2Hom ≫ h = (IsOpenImmersion.lift U1.ι p2Hom hr2 ≫ U1.ι) ≫ h := by
            rw [IsOpenImmersion.lift_fac]
        _ = IsOpenImmersion.lift U1.ι p2Hom hr2 ≫ (U1.ι ≫ q0 ≫ inl) := by
            rw [Category.assoc, hh_true]
        _ = p2Hom ≫ q0 ≫ inl := by
            rw [← Category.assoc, IsOpenImmersion.lift_fac]
    rw [h1, h2, ← Category.assoc, p1_comp_q0_eq, Category.assoc]
  · have hp_mem : ptPlus c hc ∈ U1 := ptPlus_ne_ptMinus c hc
    have hm_mem : ptMinus c hc ∈ U2 := (ptPlus_ne_ptMinus c hc).symm
    have hpos : h (ptPlus c hc) = inl (ptQ c hc) := by
      change (U1.ι ≫ h) ⟨ptPlus c hc, hp_mem⟩ = _
      rw [hh_true]
      change inl (q0 (ptPlus c hc)) = inl (ptQ c hc)
      rw [q0_ptPlus]
    have hneg : h (ptMinus c hc) = inr (ptQ c hc) := by
      change (U2.ι ≫ h) ⟨ptMinus c hc, hm_mem⟩ = _
      rw [hh_false]
      change inr (q0 (ptMinus c hc)) = inr (ptQ c hc)
      rw [q0_ptMinus]
    rw [hpos, hneg]
    exact hne

/-! ### Section 5: Affine-open obstruction on `Z` and refutation of both clauses -/

private lemma isDomain_RU : IsDomain RU.{u} := by
  have hX1 : (MvPolynomial.X 1 : PU.{u}) ≠ 0 := MvPolynomial.X_ne_zero 1
  have hle : Submonoid.powers (MvPolynomial.X 1 : PU.{u}) ≤ nonZeroDivisors PU.{u} := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hX1)
  exact IsLocalization.isDomain_localization hle

private abbrev LaurGF : Type u := Localization.Away (Polynomial.X : Polynomial GF.{u})

private lemma isDomain_LaurGF : IsDomain LaurGF.{u} := by
  have hX : (Polynomial.X : Polynomial GF.{u}) ≠ 0 := Polynomial.X_ne_zero
  have hle : Submonoid.powers (Polynomial.X : Polynomial GF.{u}) ≤
      nonZeroDivisors (Polynomial GF.{u}) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hX)
  exact IsLocalization.isDomain_localization hle

private noncomputable def modXHom : RU.{u} →+* LaurGF.{u} :=
  liftRU ((algebraMap (Polynomial GF.{u}) LaurGF.{u}).comp Polynomial.C) 0
    (algebraMap (Polynomial GF.{u}) LaurGF.{u} Polynomial.X)
    (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Polynomial GF.{u}))

private lemma exists_c_nonvanishing {g : RU.{u}} (hg : modXHom.{u} g ≠ 0) :
    ∃ (c : ℕ) (hc : 1 ≤ c), evPlus.{u} c hc g ≠ 0 ∧ evMinus.{u} c hc g ≠ 0 := by
  obtain ⟨⟨p, _, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (MvPolynomial.X 1 : PU.{u})) g
  let toPoly : PU.{u} →+* Polynomial GF.{u} :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then 0 else Polynomial.X)
  let P : Polynomial GF.{u} := toPoly p
  have hmod_p : modXHom (algebraMap PU RU p) = algebraMap (Polynomial GF.{u}) LaurGF P := by
    have hcomp : modXHom.comp (algebraMap PU RU) =
        (algebraMap (Polynomial GF.{u}) LaurGF).comp toPoly := by
      refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
      · simp [modXHom, toPoly, cU_def, liftRU_c]
      · fin_cases i <;> simp [modXHom, toPoly, xU_def, yU_def, liftRU_x, liftRU_y]
    exact RingHom.congr_fun hcomp p
  have hmk : IsLocalization.mk' RU.{u} p
      (⟨MvPolynomial.X 1 ^ k, k, rfl⟩ : Submonoid.powers (MvPolynomial.X 1 : PU.{u})) =
      algebraMap PU RU p * yUInv ^ k := by
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    congr 1
    symm
    apply IsLocalization.eq_mk'_iff_mul_eq.mpr
    rw [map_pow, yU_def, ← mul_pow, mul_comm yUInv yU, yU_mul_inv, one_pow, map_one]
  have hP0 : P ≠ 0 := fun h0 => hg (by
    change modXHom (IsLocalization.mk' RU p
      (⟨MvPolynomial.X 1 ^ k, k, rfl⟩ : Submonoid.powers (MvPolynomial.X 1 : PU.{u}))) = 0
    rw [hmk, map_mul, hmod_p, h0, map_zero, zero_mul])
  have hev_p : ∀ (s : GF.{u}) (hs : s ≠ 0),
      evSign s hs (algebraMap PU RU p) = P.eval s := by
    intro s hs
    have hcomp : (evSign s hs).comp (algebraMap PU RU) =
        (Polynomial.evalRingHom s).comp toPoly := by
      refine MvPolynomial.ringHom_ext (fun z => ?_) (fun i => ?_)
      · simp [evSign, toPoly, cU_def, liftRU_c]
      · fin_cases i <;> simp [evSign, toPoly, xU_def, yU_def, liftRU_x, liftRU_y]
    exact RingHom.congr_fun hcomp p
  classical
  let bad : Finset GF.{u} := P.roots.toFinset ∪ P.roots.toFinset.image Neg.neg
  have hfin : (Set.preimage (fun n : ℕ => (n : GF.{u})) (bad : Set GF.{u})).Finite :=
    bad.finite_toSet.preimage Nat.cast_injective.injOn
  have hinf : (Set.Ici (1 : ℕ)).Infinite := Set.Ici_infinite 1
  obtain ⟨c, hc_mem, hc_not⟩ := (Set.Infinite.sdiff hinf hfin).nonempty
  have hc : 1 ≤ c := hc_mem
  have hcp : P.eval (c : GF.{u}) ≠ 0 := fun h0 =>
    hc_not (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr h0)))
  have hcm : P.eval (-(c : GF.{u})) ≠ 0 := fun h0 =>
    hc_not (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨-(c : GF.{u}), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr h0),
        neg_neg _⟩))
  have hne_of : ∀ (s : GF.{u}) (hs : s ≠ 0), P.eval s ≠ 0 →
      evSign s hs (algebraMap PU RU p * yUInv ^ k) ≠ 0 := by
    intro s hs hPs
    rw [map_mul, map_pow, hev_p s hs]
    have hinv : evSign s hs yUInv ≠ 0 := fun h0 => by
      have h1 := congr_arg (evSign s hs) yU_mul_inv
      simp [h0] at h1
    exact mul_ne_zero hPs (pow_ne_zero k hinv)
  refine ⟨c, hc, ?_, ?_⟩
  · change evPlus c hc (IsLocalization.mk' RU p
      (⟨MvPolynomial.X 1 ^ k, k, rfl⟩ : Submonoid.powers (MvPolynomial.X 1 : PU.{u}))) ≠ 0
    rw [hmk]; exact hne_of _ _ hcp
  · change evMinus c hc (IsLocalization.mk' RU p
      (⟨MvPolynomial.X 1 ^ k, k, rfl⟩ : Submonoid.powers (MvPolynomial.X 1 : PU.{u}))) ≠ 0
    rw [hmk]; exact hne_of _ _ hcm

private lemma away_to_mul_injective {R : Type u} [CommRing R] [IsDomain R] {x h : R}
    (hx : x ≠ 0) (hh : h ≠ 0)
    (hu : IsUnit (algebraMap R (Localization.Away (x * h)) h)) :
    Function.Injective (IsLocalization.Away.lift (S := Localization.Away h) h hu) := by
  set f : Localization.Away h →+* Localization.Away (x * h) := IsLocalization.Away.lift h hu
  have hfeq : ∀ a : R, f (algebraMap R (Localization.Away h) a) =
      algebraMap R (Localization.Away (x * h)) a :=
    IsLocalization.Away.lift_eq (S := Localization.Away h) h hu
  have hle : Submonoid.powers (x * h) ≤ nonZeroDivisors R := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (mul_ne_zero hx hh))
  have hinj : Function.Injective (algebraMap R (Localization.Away (x * h))) :=
    IsLocalization.injective (Localization.Away (x * h)) hle
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨r, _, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) z
  let hk : Submonoid.powers h := ⟨h ^ k, k, rfl⟩
  have hmul : f (IsLocalization.mk' (Localization.Away h) r hk) *
      algebraMap R (Localization.Away (x * h)) (h ^ k) =
      algebraMap R (Localization.Away (x * h)) r := by
    rw [← hfeq (h ^ k), ← map_mul]
    exact (congr_arg f (IsLocalization.mk'_spec (Localization.Away h) r hk)).trans (hfeq r)
  rw [hz, zero_mul] at hmul
  have hr0 : r = 0 := hinj (by simpa using hmul.symm)
  simp [hr0]

private lemma spec_hom_inv_of_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : CommRingCat.of A ⟶ CommRingCat.of B) (τ : B →+* B) (j : B →+* C)
    (hj : Function.Injective j)
    (heq : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom τ) ≫ Spec.map φ =
      Spec.map (CommRingCat.ofHom j) ≫ Spec.map φ) :
    Spec.map (CommRingCat.ofHom τ) ≫ Spec.map φ = Spec.map φ := by
  have h1a : Spec.map (CommRingCat.ofHom τ) ≫ Spec.map φ =
      Spec.map (φ ≫ CommRingCat.ofHom τ) := (Spec.map_comp φ (CommRingCat.ofHom τ)).symm
  have h1b : Spec.map (CommRingCat.ofHom j) ≫ Spec.map (φ ≫ CommRingCat.ofHom τ) =
      Spec.map ((φ ≫ CommRingCat.ofHom τ) ≫ CommRingCat.ofHom j) :=
    (Spec.map_comp _ (CommRingCat.ofHom j)).symm
  have h1c : Spec.map (CommRingCat.ofHom j) ≫ Spec.map φ =
      Spec.map (φ ≫ CommRingCat.ofHom j) := (Spec.map_comp φ (CommRingCat.ofHom j)).symm
  have hspec := h1b.symm.trans ((congr_arg (Spec.map (CommRingCat.ofHom j) ≫ ·) h1a.symm).trans
    (heq.trans h1c))
  have hring := congr_arg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hφ : τ.comp φ.hom = φ.hom := RingHom.ext fun a => hj (RingHom.congr_fun hring a)
  exact h1a.trans (congr_arg Spec.map (CommRingCat.hom_ext hφ))

private lemma exists_swap_preimages (c : ℕ) (hc : 1 ≤ c) (h : RU.{u})
    (hτh_unit : IsUnit (algebraMap RU (Localization.Away h) (τEnd h)))
    (hhp : evPlus c hc h ≠ 0) (hhm : evMinus c hc h ≠ 0) :
    ∃ uPlus uMinus : Spec (CommRingCat.of (Localization.Away h)),
      Spec.map (CommRingCat.ofHom (algebraMap RU (Localization.Away h))) uPlus = ptPlus c hc ∧
      Spec.map (CommRingCat.ofHom (algebraMap RU (Localization.Away h))) uMinus = ptMinus c hc ∧
      Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift h
        (g := (algebraMap RU (Localization.Away h)).comp τEnd) hτh_unit)) uMinus = uPlus := by
  let Lh := Localization.Away h
  let τLh : Lh →+* Lh :=
    IsLocalization.Away.lift h (g := (algebraMap RU Lh).comp τEnd) hτh_unit
  let Eplus : Lh →+* GF.{u} := IsLocalization.Away.lift h (g := evPlus c hc) (Ne.isUnit hhp)
  let Eminus : Lh →+* GF.{u} := IsLocalization.Away.lift h (g := evMinus c hc) (Ne.isUnit hhm)
  let uPlus : Spec (CommRingCat.of Lh) :=
    (⟨RingHom.ker Eplus, RingHom.ker_isPrime Eplus⟩ : PrimeSpectrum Lh)
  let uMinus : Spec (CommRingCat.of Lh) :=
    (⟨RingHom.ker Eminus, RingHom.ker_isPrime Eminus⟩ : PrimeSpectrum Lh)
  refine ⟨uPlus, uMinus, ?_, ?_, ?_⟩
  · apply PrimeSpectrum.ext; ext r
    change Eplus (algebraMap RU Lh r) = 0 ↔ evPlus c hc r = 0
    exact iff_of_eq (congr_arg (· = 0) (IsLocalization.Away.lift_eq h (Ne.isUnit hhp) r))
  · apply PrimeSpectrum.ext; ext r
    change Eminus (algebraMap RU Lh r) = 0 ↔ evMinus c hc r = 0
    exact iff_of_eq (congr_arg (· = 0) (IsLocalization.Away.lift_eq h (Ne.isUnit hhm) r))
  · have hE_τ : Eminus.comp τLh = gConj.comp Eplus := by
      refine IsLocalization.ringHom_ext (Submonoid.powers h) ?_
      ext r
      change Eminus (τLh (algebraMap RU Lh r)) = gConj (Eplus (algebraMap RU Lh r))
      rw [IsLocalization.Away.lift_eq h hτh_unit r, RingHom.comp_apply,
        IsLocalization.Away.lift_eq h (Ne.isUnit hhm) (τEnd r),
        IsLocalization.Away.lift_eq h (Ne.isUnit hhp) r]
      exact RingHom.congr_fun (evMinus_comp_τEnd c hc) r
    apply PrimeSpectrum.ext; ext z
    change Eminus (τLh z) = 0 ↔ Eplus z = 0
    rw [← RingHom.comp_apply, hE_τ, RingHom.comp_apply, gConj_eq_zero]

private lemma no_universal_cocone (Z : Scheme.{u}) (q : schU.{u} ⟶ Z)
    (hq : p1Hom.{u} ≫ q = p2Hom.{u} ≫ q)
    (hsep : ∀ (c : ℕ) (hc : 1 ≤ c), q (ptPlus.{u} c hc) ≠ q (ptMinus.{u} c hc)) : False := by
  have : IsDomain RU.{u} := isDomain_RU.{u}
  have : IsDomain LaurGF.{u} := isDomain_LaurGF.{u}
  let η0 : schU.{u} :=
    (⟨RingHom.ker modXHom.{u}, RingHom.ker_isPrime modXHom.{u}⟩ : PrimeSpectrum RU.{u})
  obtain ⟨_, ⟨W : Z.Opens, hW, rfl⟩, hηW, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q η0)) isOpen_univ
  have hη_pre : η0 ∈ (q ⁻¹ᵁ W : Set schU.{u}) := hηW
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hηg, hgW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hη_pre (q ⁻¹ᵁ W).isOpen
  have hg_mod : modXHom g ≠ 0 := hηg
  obtain ⟨c, hc, hgp, hgm⟩ := exists_c_nonvanishing hg_mod
  let h : RU.{u} := g * τEnd g
  have hτh : τEnd h = h := by simp [h, map_mul, τEnd_invol, mul_comm]
  have hhp : evPlus c hc h ≠ 0 := by
    rw [map_mul]
    have h2 : evPlus c hc (τEnd g) = gConj (evMinus c hc g) :=
      RingHom.congr_fun (evPlus_comp_τEnd c hc) g
    rw [h2]
    exact mul_ne_zero hgp (mt gConj_eq_zero.mp hgm)
  have hhm : evMinus c hc h ≠ 0 := by
    rw [map_mul]
    have h2 : evMinus c hc (τEnd g) = gConj (evPlus c hc g) :=
      RingHom.congr_fun (evMinus_comp_τEnd c hc) g
    rw [h2]
    exact mul_ne_zero hgm (mt gConj_eq_zero.mp hgp)
  have hh0 : h ≠ 0 := fun h0 => hhp (by rw [h0, map_zero])
  have hxU0 : xU.{u} ≠ 0 := fun h0 => by
    have hle : Submonoid.powers (MvPolynomial.X 1 : PU.{u}) ≤ nonZeroDivisors PU.{u} := by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (MvPolynomial.X_ne_zero 1))
    have hinj := IsLocalization.injective RU.{u} hle
    exact MvPolynomial.X_ne_zero (0 : Fin 2) (hinj (by simpa [xU] using h0))
  let Lh := Localization.Away h
  let Lxh := Localization.Away (xU.{u} * h)
  let locH : Spec (CommRingCat.of Lh) ⟶ schU.{u} :=
    Spec.map (CommRingCat.ofHom (algebraMap RU Lh))
  have hτh_unit : IsUnit (algebraMap RU Lh (τEnd h)) := by
    rw [hτh]; exact IsLocalization.Away.algebraMap_isUnit h
  let τLh : Lh →+* Lh :=
    IsLocalization.Away.lift h (g := (algebraMap RU Lh).comp τEnd) hτh_unit
  have hτLh_comm : τLh.comp (algebraMap RU Lh) = (algebraMap RU Lh).comp τEnd :=
    IsLocalization.Away.lift_comp h hτh_unit
  let τLhHom : Spec (CommRingCat.of Lh) ⟶ Spec (CommRingCat.of Lh) :=
    Spec.map (CommRingCat.ofHom τLh)
  have hτLh_loc : τLhHom ≫ locH = locH ≫ τHom := by
    have hc : CommRingCat.ofHom (algebraMap RU Lh) ≫ CommRingCat.ofHom τLh =
        CommRingCat.ofHom τEnd ≫ CommRingCat.ofHom (algebraMap RU Lh) := by
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hτLh_comm]
    exact (Spec.map_comp _ _).symm.trans ((congr_arg Spec.map hc).trans (Spec.map_comp _ _))
  let wEmb : Spec Γ(Z, W) ⟶ Z := hW.isoSpec.inv ≫ W.ι
  have : IsOpenImmersion wEmb := inferInstanceAs (IsOpenImmersion (hW.isoSpec.inv ≫ W.ι))
  have hrange_wEmb : Set.range wEmb.base = (W : Set Z) := by
    ext z; constructor
    · rintro ⟨s, rfl⟩; exact ((IsAffineOpen.isoSpec hW).inv s).2
    · intro hz
      refine ⟨(IsAffineOpen.isoSpec hW).hom ⟨z, hz⟩, ?_⟩
      change W.ι (((IsAffineOpen.isoSpec hW).hom ≫ (IsAffineOpen.isoSpec hW).inv) ⟨z, hz⟩) = z
      rw [Iso.hom_inv_id]; rfl
  have hlocH_range : Set.range (locH ≫ q).base ⊆ Set.range wEmb.base := by
    rw [hrange_wEmb]
    rintro _ ⟨u, rfl⟩
    refine hgW ?_
    change g ∉ (locH u).asIdeal
    intro hgu
    have hhu : h ∈ (locH u).asIdeal := (locH u).asIdeal.mul_mem_right (τEnd g) hgu
    have hhu' : IsUnit (algebraMap RU Lh h) := IsLocalization.Away.algebraMap_isUnit h
    exact u.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem u.asIdeal hhu hhu')
  let qH : Spec (CommRingCat.of Lh) ⟶ Spec Γ(Z, W) :=
    IsOpenImmersion.lift wEmb (locH ≫ q) hlocH_range
  have hqH : qH ≫ wEmb = locH ≫ q := IsOpenImmersion.lift_fac wEmb (locH ≫ q) hlocH_range
  have hh_in_xh : IsUnit (algebraMap RU Lxh h) :=
    isUnit_of_dvd_unit
      ⟨algebraMap RU Lxh xU, by rw [← map_mul]; exact congr_arg _ (mul_comm xU h)⟩
      (IsLocalization.Away.algebraMap_isUnit (xU * h))
  have hx_in_xh : IsUnit (algebraMap RU Lxh xU) :=
    isUnit_of_dvd_unit ⟨algebraMap RU Lxh h, by rw [← map_mul]⟩
      (IsLocalization.Away.algebraMap_isUnit (xU * h))
  let toLxh : Lh →+* Lxh := IsLocalization.Away.lift h hh_in_xh
  let vxToLxh : Localization.Away xU →+* Lxh := IsLocalization.Away.lift xU hx_in_xh
  let jH : Spec (CommRingCat.of Lxh) ⟶ Spec (CommRingCat.of Lh) :=
    Spec.map (CommRingCat.ofHom toLxh)
  let jV : Spec (CommRingCat.of Lxh) ⟶ schV.{u} :=
    Spec.map (CommRingCat.ofHom vxToLxh)
  have hj_eq : jH ≫ locH = jV ≫ p1Hom := by
    have hc : CommRingCat.ofHom (algebraMap RU Lh) ≫ CommRingCat.ofHom toLxh =
        CommRingCat.ofHom (algebraMap RU (Localization.Away xU)) ≫
          CommRingCat.ofHom vxToLxh := by
      rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congr_arg CommRingCat.ofHom ((IsLocalization.Away.lift_comp h hh_in_xh).trans
        (IsLocalization.Away.lift_comp xU hx_in_xh).symm)
    exact (Spec.map_comp _ _).symm.trans ((congr_arg Spec.map hc).trans (Spec.map_comp _ _))
  have hqH_w : (jH ≫ τLhHom ≫ qH) ≫ wEmb = (jH ≫ qH) ≫ wEmb := by
    calc (jH ≫ τLhHom ≫ qH) ≫ wEmb = jH ≫ τLhHom ≫ (qH ≫ wEmb) := by simp [Category.assoc]
      _ = jH ≫ (τLhHom ≫ locH) ≫ q := by rw [hqH, Category.assoc]
      _ = (jH ≫ locH) ≫ τHom ≫ q := by rw [hτLh_loc, Category.assoc, Category.assoc]
      _ = jV ≫ (p2Hom ≫ q) := by rw [hj_eq, Category.assoc]; rfl
      _ = jV ≫ (p1Hom ≫ q) := by rw [hq]
      _ = (jH ≫ locH) ≫ q := by rw [← Category.assoc, ← hj_eq]
      _ = (jH ≫ qH) ≫ wEmb := by rw [Category.assoc, ← hqH, Category.assoc]
  have hqH_j : jH ≫ τLhHom ≫ qH = jH ≫ qH := (cancel_mono wEmb).mp hqH_w
  obtain ⟨φ, hφ⟩ := Spec.map_surjective qH
  rw [← hφ] at hqH hqH_j
  have hqH_inv : τLhHom ≫ Spec.map φ = Spec.map φ :=
    spec_hom_inv_of_comp φ τLh toLxh (away_to_mul_injective hxU0 hh0 hh_in_xh) hqH_j
  obtain ⟨uPlus, uMinus, huPlus, huMinus, hτ_u⟩ :=
    exists_swap_preimages c hc h hτh_unit hhp hhm
  have heq_q : q (ptMinus c hc) = q (ptPlus c hc) := by
    calc q (ptMinus c hc) = (locH ≫ q) uMinus := by rw [← huMinus]; rfl
      _ = (Spec.map φ ≫ wEmb) uMinus := by rw [hqH]
      _ = ((τLhHom ≫ Spec.map φ) ≫ wEmb) uMinus := by rw [hqH_inv]
      _ = (Spec.map φ ≫ wEmb) (τLhHom uMinus) := rfl
      _ = (locH ≫ q) uPlus := by rw [hτ_u, hqH]
      _ = q (ptPlus c hc) := by rw [← huPlus]; rfl
  exact hsep c hc heq_q.symm

private abbrev PairCat : Type u := ULift.{u} WalkingParallelPair

private instance instSmallCatPairCat : SmallCategory PairCat.{u} where
  Hom i j := ULift.{u} (i.down ⟶ j.down)
  id i := ⟨𝟙 i.down⟩
  comp f g := ⟨f.down ≫ g.down⟩

private lemma not_all_etale_diagrams_have_colimits :
    ¬ (∀ (J : Type u) [SmallCategory J] (F : J ⥤ Scheme.{u}),
        (∀ {i j : J} (f : i ⟶ j), Etale (F.map f)) → HasColimit F) := by
  intro hall
  let G : PairCat.{u} ⥤ WalkingParallelPair :=
    { obj := ULift.down
      map := ULift.down }
  let F : PairCat.{u} ⥤ Scheme.{u} := G ⋙ parallelPair p1Hom.{u} p2Hom.{u}
  have hEt : ∀ {i j : PairCat.{u}} (f : i ⟶ j), Etale (F.map f) := by
    rintro ⟨i⟩ ⟨j⟩ ⟨f⟩
    cases f
    · exact inferInstanceAs (Etale p1Hom.{u})
    · exact inferInstanceAs (Etale p2Hom.{u})
    · cases i
      · exact inferInstanceAs (Etale (𝟙 schV.{u}))
      · exact inferInstanceAs (Etale (𝟙 schU.{u}))
  have : HasColimit F := hall PairCat.{u} F hEt
  let Z : Scheme.{u} := colimit F
  let j0 : PairCat.{u} := ⟨WalkingParallelPair.zero⟩
  let j1 : PairCat.{u} := ⟨WalkingParallelPair.one⟩
  let q : schU.{u} ⟶ Z := colimit.ι F j1
  have hq : p1Hom.{u} ≫ q = p2Hom.{u} ≫ q := by
    let fl : j0 ⟶ j1 := ⟨WalkingParallelPairHom.left⟩
    let fr : j0 ⟶ j1 := ⟨WalkingParallelPairHom.right⟩
    have hl : p1Hom.{u} ≫ q = colimit.ι F j0 := by
      simpa [F, G, q, j0, j1, fl] using colimit.w F fl
    have hr : p2Hom.{u} ≫ q = colimit.ι F j0 := by
      simpa [F, G, q, j0, j1, fr] using colimit.w F fr
    exact hl.trans hr.symm
  refine no_universal_cocone Z q hq (fun c hc => ?_)
  obtain ⟨T, _, h, _, _, hph, hne⟩ := exists_separating_test.{u} c hc
  let cc : Cocone F :=
    { pt := T
      ι :=
        { app := fun j =>
            match j with
            | ⟨WalkingParallelPair.zero⟩ => p1Hom.{u} ≫ h
            | ⟨WalkingParallelPair.one⟩ => h
          naturality := by
            rintro ⟨i⟩ ⟨j⟩ ⟨f⟩
            cases f
            · change p1Hom.{u} ≫ h = (p1Hom.{u} ≫ h) ≫ 𝟙 T; simp
            · change p2Hom.{u} ≫ h = (p1Hom.{u} ≫ h) ≫ 𝟙 T; simpa using hph.symm
            · cases i <;> simp [F, G] } }
  let ψ : Z ⟶ T := colimit.desc F cc
  have hfac : q ≫ ψ = h := colimit.ι_desc cc j1
  intro heq
  apply hne
  calc h (ptPlus c hc) = ψ (q (ptPlus c hc)) := by rw [← hfac]; rfl
    _ = ψ (q (ptMinus c hc)) := by rw [heq]
    _ = h (ptMinus c hc) := by rw [← hfac]; rfl

private lemma not_all_etale_over_cocomplete :
    ¬ (∀ X : Scheme.{u}, HasColimits X.Etale) := by
  intro hall
  have : HasColimits schX.{u}.Etale := hall schX.{u}
  have : HasColimitsOfSize.{0, 0} schX.{u}.Etale :=
    hasColimitsOfSizeShrink.{0, 0} schX.{u}.Etale
  have : Etale fU.{u} := fU_etale.{u}
  have : Etale (p1Hom.{u} ≫ fU.{u}) := inferInstance
  let Uet : schX.{u}.Etale := Scheme.Etale.mk fU.{u}
  let Vet : schX.{u}.Etale := Scheme.Etale.mk (p1Hom.{u} ≫ fU.{u})
  let p1Et : Vet ⟶ Uet :=
    (Scheme.Etale.forgetFullyFaithful schX.{u}).preimage (Over.homMk p1Hom.{u} rfl)
  let p2Et : Vet ⟶ Uet :=
    (Scheme.Etale.forgetFullyFaithful schX.{u}).preimage
      (Over.homMk p2Hom.{u} p1_comp_fU_eq.{u}.symm)
  let D : WalkingParallelPair ⥤ schX.{u}.Etale := parallelPair p1Et p2Et
  let Zet : schX.{u}.Etale := colimit D
  let qEt : Uet ⟶ Zet := colimit.ι D WalkingParallelPair.one
  have hqEt : p1Et ≫ qEt = p2Et ≫ qEt :=
    (colimit.w D WalkingParallelPairHom.left).trans
      (colimit.w D WalkingParallelPairHom.right).symm
  have hleft : ∀ {A B : schX.{u}.Etale} (m : A ⟶ B),
      ((Scheme.Etale.forget schX.{u}).map m).left = m.left := fun _ => rfl
  have hp1_left : p1Et.left = p1Hom.{u} := by
    rw [← hleft, (Scheme.Etale.forgetFullyFaithful schX.{u}).map_preimage]; rfl
  have hp2_left : p2Et.left = p2Hom.{u} := by
    rw [← hleft, (Scheme.Etale.forgetFullyFaithful schX.{u}).map_preimage]; rfl
  have hq : p1Hom.{u} ≫ qEt.left = p2Hom.{u} ≫ qEt.left := by
    have hc := congr_arg (fun m : Vet ⟶ Zet => ((Scheme.Etale.forget schX.{u}).map m).left) hqEt
    rw [Functor.map_comp, Functor.map_comp] at hc
    change p1Et.left ≫ qEt.left = p2Et.left ≫ qEt.left at hc
    rwa [hp1_left, hp2_left] at hc
  refine no_universal_cocone Zet.left qEt.left hq (fun c hc => ?_)
  obtain ⟨T, πT, h, hπT, hhπ, hph, hne⟩ := exists_separating_test.{u} c hc
  let Tet : schX.{u}.Etale := Scheme.Etale.mk πT
  let hEt : Uet ⟶ Tet :=
    (Scheme.Etale.forgetFullyFaithful schX.{u}).preimage (Over.homMk h hhπ)
  have hh_left : hEt.left = h := by
    rw [← hleft, (Scheme.Etale.forgetFullyFaithful schX.{u}).map_preimage]; rfl
  have hphEt : p1Et ≫ hEt = p2Et ≫ hEt := by
    apply (Scheme.Etale.forgetFullyFaithful schX.{u}).map_injective
    apply Over.OverMorphism.ext
    change p1Et.left ≫ hEt.left = p2Et.left ≫ hEt.left
    rwa [hp1_left, hp2_left, hh_left]
  let ψEt : Zet ⟶ Tet := colimit.desc D (Cofork.ofπ hEt hphEt)
  have hfacEt : qEt ≫ ψEt = hEt := colimit.ι_desc (Cofork.ofπ hEt hphEt) WalkingParallelPair.one
  have hfac : qEt.left ≫ ψEt.left = h := by
    have hc := congr_arg (fun m : Uet ⟶ Tet => ((Scheme.Etale.forget schX.{u}).map m).left) hfacEt
    rw [Functor.map_comp] at hc
    change qEt.left ≫ ψEt.left = hEt.left at hc
    rwa [hh_left] at hc
  intro heq
  apply hne
  have h1 : h (ptPlus c hc) = ψEt.left (qEt.left (ptPlus c hc)) := by rw [← hfac]; rfl
  have h2 : h (ptMinus c hc) = ψEt.left (qEt.left (ptMinus c hc)) := by rw [← hfac]; rfl
  rw [h1, h2]; exact congr_arg ψEt.left heq

private theorem disproof : ¬ (type_of% @OMA.S_mo_29107.main.{u}) := by
  rintro (h1 | h2)
  · exact not_all_etale_diagrams_have_colimits.{u} h1
  · exact not_all_etale_over_cocomplete.{u} h2

end Mo29107

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29107.main) := Mo29107.disproof
