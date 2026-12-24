import OMAReductions.R_oeis_a054767_R1_H2_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
Credit @parton69 (Codex, gpt-6) and PARI/GP for generating the elliptic-curve certificate data.
The checker verifies each point operation and reduces it modulo a hypothetical small prime factor.
-/

namespace EllipticPrimeCertificate

open WeierstrassCurve

private abbrev Triple (R : Type*) := R × R × R
private abbrev RawPoint := Option (Triple ℤ)

private def shortCurve {F : Type*} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, a, b⟩

-- Homogeneous coordinates encode the affine point (x / z, y / z).
private def pointFormula {R : Type*} [CommRing R]
    (x₁ y₁ z₁ x₂ z₂ u v : R) : Triple R :=
  let d := v^2*z₁*z₂
  let g := u^2*z₁*z₂-v^2*(x₁*z₂+x₂*z₁)
  (v*z₁*g, (x₁*d-z₁*g)*u-y₁*v*d, v*z₁*d)

private def reducePoint (n : ℤ) (P : Triple ℤ) : Triple ℤ := (P.1%n,P.2.1%n,P.2.2%n)

private def affineAdd (n a : ℤ) (P Q : RawPoint) : Option RawPoint :=
  match P,Q with
  | none,Q => some Q
  | P,none => some P
  | some (x,y,z),some (X,Y,Z) =>
    let dx := x*Z-X*z
    let dy := y*Z-Y*z
    if dx%n=0 then
      if (y*Z+Y*z)%n=0 then some none
      else
        let v := 2*y*z
        if dy%n=0 ∧ v.gcd n=1 then
          some (some (reducePoint n (pointFormula x y z X Z (3*x^2+a*z^2) v)))
        else none
    else if dx.gcd n=1 then some (some (reducePoint n (pointFormula x y z X Z dy dx)))
    else none

private def scalarMul (n a : ℤ) (P : RawPoint) : ℕ → ℕ → Option RawPoint
  | 0,k => if k=0 then some none else none
  | fuel+1,k => do
    let half ← scalarMul n a P fuel (k/2)
    let twice ← affineAdd n a half half
    if k%2=0 then some twice else affineAdd n a twice P

private theorem castMod {p : ℕ} {n : ℤ} (hn : (p:ℤ) ∣ n) (a : ℤ) :
    ((a%n:ℤ):ZMod p)=(a:ZMod p) := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mpr
  exact (Int.mod_modEq a n).of_dvd hn

private theorem castBezout {p : ℕ} {n : ℤ} [Fact p.Prime] (hn : (p:ℤ) ∣ n) {a : ℤ}
    (g : a.gcd n=1) : (a:ZMod p)*(Int.gcdA a n:ZMod p)=1 := by
  have hz : (n:ZMod p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  have h := congrArg (fun t : ℤ => (t:ZMod p)) (Int.gcd_eq_gcd_ab a n)
  rw [g] at h
  push_cast at h
  simpa only [hz,zero_mul,add_zero] using h.symm

private theorem castGcdNeZero {p : ℕ} {n : ℤ} [Fact p.Prime] (hn : (p:ℤ) ∣ n) {a : ℤ}
    (g : a.gcd n=1) : (a:ZMod p) ≠ 0 := by
  intro e
  have := castBezout hn g
  rw [e,zero_mul] at this
  exact zero_ne_one this

private theorem pointCoordinates {p : ℕ} [Fact p.Prime] (a b : ℤ)
    (x₁ x₂ y₁ l : ZMod p) :
    let W := (shortCurve (a:ZMod p) (b:ZMod p)).toAffine
    W.addX x₁ x₂ l=l^2-x₁-x₂ ∧
    W.addY x₁ x₂ y₁ l=(x₁-(l^2-x₁-x₂))*l-y₁ := by
  dsimp [shortCurve,Affine.addX,Affine.addY,Affine.negAddY,Affine.negY]
  constructor <;> ring

private def Represents {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p))
    (R : RawPoint) (P : W.toAffine.Point) : Prop :=
  match R with
  | none => P=0
  | some (x,y,z) => (z:ZMod p) ≠ 0 ∧
    ∃ h : W.toAffine.Nonsingular ((x:ZMod p)/(z:ZMod p)) ((y:ZMod p)/(z:ZMod p)),
      P=Affine.Point.some _ _ h

private theorem formulaRational {F : Type*} [Field F] (x₁ y₁ z₁ x₂ z₂ u v : F)
    (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (hv : v ≠ 0) :
    let Q := pointFormula x₁ y₁ z₁ x₂ z₂ u v
    let x₃ := (u/v)^2-x₁/z₁-x₂/z₂
    Q.2.2 ≠ 0 ∧ Q.1/Q.2.2=x₃ ∧ Q.2.1/Q.2.2=(x₁/z₁-x₃)*(u/v)-y₁/z₁ := by
  dsimp [pointFormula]
  refine ⟨mul_ne_zero (mul_ne_zero hv h₁) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hv) h₁) h₂),?_,?_⟩
  · field_simp
    ring
  · field_simp
    ring

private def castPoint (p : ℕ) (P : Triple ℤ) : Triple (ZMod p) := (P.1,P.2.1,P.2.2)

private theorem castFormula {p : ℕ} {n : ℤ} (hn : (p:ℤ) ∣ n) (x₁ y₁ z₁ x₂ z₂ u v : ℤ) :
    castPoint p (reducePoint n (pointFormula x₁ y₁ z₁ x₂ z₂ u v)) =
      pointFormula (x₁:ZMod p) (y₁:ZMod p) (z₁:ZMod p) (x₂:ZMod p) (z₂:ZMod p) (u:ZMod p) (v:ZMod p) := by
  simp only [castPoint,reducePoint,pointFormula,castMod hn]
  push_cast
  rfl

private theorem sameFraction {p : ℕ} {n : ℤ} [Fact p.Prime] (hn : (p:ℤ) ∣ n) {a b c d : ℤ}
    (hb : (b:ZMod p) ≠ 0) (hd : (d:ZMod p) ≠ 0) (h : (a*d-c*b)%n=0) :
    (a:ZMod p)/(b:ZMod p)=(c:ZMod p)/(d:ZMod p) := by
  have h' := congrArg (fun j : ℤ => (j:ZMod p)) h
  rw [castMod hn] at h'
  push_cast at h'
  exact (div_eq_div_iff hb hd).mpr (sub_eq_zero.mp h')

private theorem tangentFraction {p : ℕ} [Fact p.Prime] (a x y z : ℤ)
    (hz : (z:ZMod p) ≠ 0) (hv : ((2*y*z:ℤ):ZMod p) ≠ 0) :
    ((3*x^2+a*z^2:ℤ):ZMod p)/((2*y*z:ℤ):ZMod p) =
      (3*((x:ZMod p)/(z:ZMod p))^2+(a:ZMod p))/(2*((y:ZMod p)/(z:ZMod p))) := by
  push_cast at hv ⊢
  have h₂ : (2:ZMod p) ≠ 0 := fun he => hv (by simp [he])
  have hy : (y:ZMod p) ≠ 0 := fun he => hv (by simp [he])
  field_simp

private theorem secantFraction {p : ℕ} [Fact p.Prime] (x₁ y₁ z₁ x₂ y₂ z₂ : ℤ)
    (h₁ : (z₁:ZMod p) ≠ 0) (h₂ : (z₂:ZMod p) ≠ 0)
    (_hv : ((x₁*z₂-x₂*z₁:ℤ):ZMod p) ≠ 0) :
    ((y₁*z₂-y₂*z₁:ℤ):ZMod p)/((x₁*z₂-x₂*z₁:ℤ):ZMod p) =
      ((y₁:ZMod p)/(z₁:ZMod p)-(y₂:ZMod p)/(z₂:ZMod p))/
        ((x₁:ZMod p)/(z₁:ZMod p)-(x₂:ZMod p)/(z₂:ZMod p)) := by
  push_cast at _hv ⊢
  have hx : (x₁:ZMod p)/(z₁:ZMod p)-(x₂:ZMod p)/(z₂:ZMod p) =
      ((x₁:ZMod p)*(z₂:ZMod p)-(x₂:ZMod p)*(z₁:ZMod p))/((z₁:ZMod p)*(z₂:ZMod p)) := by
    field_simp
  have hy : (y₁:ZMod p)/(z₁:ZMod p)-(y₂:ZMod p)/(z₂:ZMod p) =
      ((y₁:ZMod p)*(z₂:ZMod p)-(y₂:ZMod p)*(z₁:ZMod p))/((z₁:ZMod p)*(z₂:ZMod p)) := by
    field_simp
  rw [hx,hy]
  field_simp [_hv]

private theorem interpretFormula {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : (p:ℤ) ∣ n)
    (a b x₁ y₁ z₁ x₂ y₂ z₂ u v : ℤ)
    (h₁ : (z₁:ZMod p) ≠ 0) (h₂ : (z₂:ZMod p) ≠ 0) (hv : (v:ZMod p) ≠ 0)
    {hp : (shortCurve (a:ZMod p) (b:ZMod p)).toAffine.Nonsingular
      ((x₁:ZMod p)/(z₁:ZMod p)) ((y₁:ZMod p)/(z₁:ZMod p))}
    {hq : (shortCurve (a:ZMod p) (b:ZMod p)).toAffine.Nonsingular
      ((x₂:ZMod p)/(z₂:ZMod p)) ((y₂:ZMod p)/(z₂:ZMod p))}
    (hxy : ¬((x₁:ZMod p)/(z₁:ZMod p)=(x₂:ZMod p)/(z₂:ZMod p) ∧
      (y₁:ZMod p)/(z₁:ZMod p) = (shortCurve (a:ZMod p) (b:ZMod p)).toAffine.negY
        ((x₂:ZMod p)/(z₂:ZMod p)) ((y₂:ZMod p)/(z₂:ZMod p))))
    (hl : (u:ZMod p)/(v:ZMod p) = (shortCurve (a:ZMod p) (b:ZMod p)).toAffine.slope
      ((x₁:ZMod p)/(z₁:ZMod p)) ((x₂:ZMod p)/(z₂:ZMod p))
      ((y₁:ZMod p)/(z₁:ZMod p)) ((y₂:ZMod p)/(z₂:ZMod p))) :
    Represents (shortCurve (a:ZMod p) (b:ZMod p))
      (some (reducePoint n (pointFormula x₁ y₁ z₁ x₂ z₂ u v)))
      (Affine.Point.some _ _ hp + Affine.Point.some _ _ hq) := by
  let W := (shortCurve (a:ZMod p) (b:ZMod p)).toAffine
  let T := reducePoint n (pointFormula x₁ y₁ z₁ x₂ z₂ u v)
  let x := (x₁:ZMod p)/(z₁:ZMod p)
  let X := (x₂:ZMod p)/(z₂:ZMod p)
  let y := (y₁:ZMod p)/(z₁:ZMod p)
  let Y := (y₂:ZMod p)/(z₂:ZMod p)
  let l := W.slope x X y Y
  have hcast := castFormula (p:=p) hn x₁ y₁ z₁ x₂ z₂ u v
  obtain ⟨hz,hx,hy⟩ := formulaRational (x₁:ZMod p) (y₁:ZMod p) (z₁:ZMod p)
    (x₂:ZMod p) (z₂:ZMod p) (u:ZMod p) (v:ZMod p) h₁ h₂ hv
  have hf := pointCoordinates a b x X y ((u:ZMod p)/(v:ZMod p))
  have hZ : (T.2.2:ZMod p) ≠ 0 := by
    change (castPoint p T).2.2 ≠ 0
    rwa [hcast]
  have hX : (T.1:ZMod p)/(T.2.2:ZMod p)=W.addX x X l := by
    change (castPoint p T).1/(castPoint p T).2.2 = _
    rw [hcast,hx,← hf.1,hl]
  have hY : (T.2.1:ZMod p)/(T.2.2:ZMod p)=W.addY x X y l := by
    change (castPoint p T).2.1/(castPoint p T).2.2 = _
    rw [hcast,hy,← hf.2,hl]
  change (T.2.2:ZMod p) ≠ 0 ∧ ∃ h : W.Nonsingular _ _, _ = Affine.Point.some _ _ h
  refine ⟨hZ,?_,?_⟩
  · change W.Nonsingular ((T.1:ZMod p)/(T.2.2:ZMod p)) ((T.2.1:ZMod p)/(T.2.2:ZMod p))
    rw [hX,hY]
    exact Affine.nonsingular_add hp hq hxy
  · rw [Affine.Point.add_some hxy]
    simp only [Affine.Point.some.injEq]
    exact ⟨hX.symm,hY.symm⟩

private theorem affineAddSound {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : (p:ℤ) ∣ n) (a b : ℤ)
    {x y out : RawPoint} {P Q : (shortCurve (a:ZMod p) (b:ZMod p)).toAffine.Point}
    (hx : Represents _ x P) (hy : Represents _ y Q) (h : affineAdd n a x y=some out) :
    Represents (shortCurve (a:ZMod p) (b:ZMod p)) out (P+Q) := by
  let W := (shortCurve (a:ZMod p) (b:ZMod p)).toAffine
  rcases x with _ | ⟨x₁,y₁,z₁⟩
  · simp only [Represents] at hx
    subst P
    simp only [affineAdd,Option.some.injEq] at h
    subst out
    simpa using hy
  rcases y with _ | ⟨x₂,y₂,z₂⟩
  · simp only [Represents] at hy
    subst Q
    simp only [affineAdd,Option.some.injEq] at h
    subst out
    simpa using hx
  obtain ⟨h₁,hp,rfl⟩ := hx
  obtain ⟨h₂,hq,rfl⟩ := hy
  simp only [affineAdd] at h
  by_cases he : (x₁*z₂-x₂*z₁)%n=0
  · rw [if_pos he] at h
    have hX := sameFraction hn h₁ h₂ he
    by_cases hOpp : (y₁*z₂+y₂*z₁)%n=0
    · rw [if_pos hOpp,Option.some.injEq] at h
      subst out
      have hCross := congrArg (fun j : ℤ => (j:ZMod p)) hOpp
      rw [castMod hn] at hCross
      push_cast at hCross
      have hnY : (y₁:ZMod p)/(z₁:ZMod p) = -((y₂:ZMod p)/(z₂:ZMod p)) := by
        rw [← neg_div]
        exact (div_eq_div_iff h₁ h₂).mpr (by
          rw [neg_mul]
          exact eq_neg_of_add_eq_zero_left hCross)
      have hY : (y₁:ZMod p)/(z₁:ZMod p) =
          W.negY ((x₂:ZMod p)/(z₂:ZMod p)) ((y₂:ZMod p)/(z₂:ZMod p)) := by
        simpa [W,shortCurve,Affine.negY] using hnY
      exact Affine.Point.add_of_Y_eq hX hY
    · rw [if_neg hOpp] at h
      by_cases hgood : (y₁*z₂-y₂*z₁)%n=0 ∧ (2*y₁*z₁).gcd n=1
      · rw [if_pos hgood,Option.some.injEq] at h
        subst out
        have hY := sameFraction hn h₁ h₂ hgood.1
        have hv := castGcdNeZero hn hgood.2
        have hNot : (y₁:ZMod p)/(z₁:ZMod p) ≠ 
            W.negY ((x₂:ZMod p)/(z₂:ZMod p)) ((y₂:ZMod p)/(z₂:ZMod p)) := by
          intro heq
          have hh : (y₁:ZMod p)/(z₁:ZMod p) = -((y₁:ZMod p)/(z₁:ZMod p)) := by
            simpa [W,shortCurve,Affine.negY,← hY] using heq
          have hzero : (2:ZMod p)*((y₁:ZMod p)/(z₁:ZMod p))=0 := by
            rw [two_mul]
            exact eq_neg_iff_add_eq_zero.mp hh
          have hnY : (2:ZMod p)*(y₁:ZMod p)=0 := by
            rw [← mul_div_assoc] at hzero
            exact (div_eq_zero_iff.mp hzero).resolve_right h₁
          apply hv
          push_cast
          simp [hnY]
        apply interpretFormula hn a b x₁ y₁ z₁ x₂ y₂ z₂ _ _ h₁ h₂ hv (fun hh => hNot hh.2)
        rw [Affine.slope_of_Y_ne hX hNot,tangentFraction a x₁ y₁ z₁ h₁ hv]
        dsimp [W,shortCurve,Affine.negY]
        simp only [zero_mul,mul_zero,add_zero,sub_zero,sub_neg_eq_add,two_mul]
      · rw [if_neg hgood] at h
        contradiction
  · rw [if_neg he] at h
    by_cases hgood : (x₁*z₂-x₂*z₁).gcd n=1
    · rw [if_pos hgood,Option.some.injEq] at h
      subst out
      have hv := castGcdNeZero hn hgood
      have hX : (x₁:ZMod p)/(z₁:ZMod p) ≠ (x₂:ZMod p)/(z₂:ZMod p) := by
        intro heq
        apply hv
        push_cast
        exact sub_eq_zero.mpr ((div_eq_div_iff h₁ h₂).mp heq)
      apply interpretFormula hn a b x₁ y₁ z₁ x₂ y₂ z₂ _ _ h₁ h₂ hv (fun hh => hX hh.1)
      rw [Affine.slope_of_X_ne hX]
      exact secantFraction x₁ y₁ z₁ x₂ y₂ z₂ h₁ h₂ hv
    · rw [if_neg hgood] at h
      contradiction

private theorem scalarMulSound {p : ℕ} [Fact p.Prime] {n : ℤ} (hn : (p:ℤ) ∣ n) (a b : ℤ)
    {x : RawPoint} {P : (shortCurve (a:ZMod p) (b:ZMod p)).toAffine.Point}
    (hx : Represents _ x P) (fuel k : ℕ) {z : RawPoint}
    (h : scalarMul n a x fuel k=some z) : Represents (shortCurve (a:ZMod p) (b:ZMod p)) z (k • P) := by
  classical
  induction fuel generalizing k z with
  | zero =>
    by_cases hk : k=0
    · simp only [scalarMul,hk,if_pos,Option.some.injEq] at h
      subst z
      simp [Represents,hk]
    · simp [scalarMul,hk] at h
  | succ fuel ih =>
    cases hh : scalarMul n a x fuel (k/2) with
    | none => simp [scalarMul,hh] at h
    | some half =>
      have hHalf := ih (k/2) hh
      cases ht : affineAdd n a half half with
      | none => simp [scalarMul,hh,ht] at h
      | some twice =>
        have hTwice := affineAddSound hn a b hHalf hHalf ht
        rw [← two_nsmul,← mul_nsmul] at hTwice
        by_cases hk : k%2=0
        · simp [scalarMul,hh,ht,hk] at h
          subst z
          rwa [show (k/2)*2=k by omega] at hTwice
        · simp [scalarMul,hh,ht,hk] at h
          have hRes := affineAddSound hn a b hTwice hx h
          have hSum : ((k/2)*2) • P + P = k • P := by
            calc
              _ = (((k/2)*2)+1) • P := by simp only [add_nsmul,one_nsmul]
              _ = _ := by congr 1; omega
          rwa [hSum] at hRes

private theorem shortEquation {p : ℕ} [Fact p.Prime] (a b x y : ZMod p) :
    (shortCurve a b).toAffine.Equation x y ↔ y^2=x^3+a*x+b := by
  rw [Affine.equation_iff]
  simp [shortCurve]

private def pointTag {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (shortCurve a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x,decide (y.val ≤ (-y).val))

private theorem pointTagInjective {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointTag a b) := by
  intro P Q h
  cases P with
  | zero => cases Q <;> simp [pointTag] at h ⊢
  | some x y hyp =>
    cases Q with
    | zero => simp [pointTag] at h
    | some u v hyq =>
      simp only [pointTag,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,hs⟩ := h
      have he : y^2=v^2 := ((shortEquation a b x y).mp hyp.1).trans ((shortEquation a b x v).mp hyq.1).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with rfl | hy
      · rfl
      · have heq : y.val=v.val := by
          subst y
          rw [neg_neg] at hs
          by_cases hl : (-v).val ≤ v.val
          · have hr : v.val ≤ (-v).val := by simpa [hl] using hs.symm
            exact le_antisymm hl hr
          · have hr : v.val ≤ (-v).val := Nat.le_of_lt (Nat.lt_of_not_ge hl)
            simp [hl,hr] at hs
        have : y=v := ZMod.val_injective p heq
        subst v
        rfl

private theorem smallPrimeFactor {n : ℕ} (hn : 1 < n) (h : ¬ n.Prime) :
    n.minFac.Prime ∧ n.minFac ∣ n ∧ n.minFac ≤ n.sqrt := by
  exact ⟨Nat.minFac_prime (by omega), n.minFac_dvd,
    (Nat.le_sqrt).mpr (by simpa [pow_two] using Nat.minFac_sq_le_self (by omega) h)⟩

private theorem primeOfPoint {n q s : ℕ} (a b x y : ℤ) (R : Triple ℤ)
    (hn : 1 < n) (hq : q.Prime) (hBig : 2*n.sqrt+1 < q)
    (hDisc : (-16*(4*a^3+27*b^2)).gcd (n:ℤ) = 1)
    (hOn : (y^2-(x^3+a*x+b))%(n:ℤ) = 0)
    (hS : scalarMul (n:ℤ) a (some (x,y,1)) (s.log2+1) s=some (some R))
    (hQ : scalarMul (n:ℤ) a (some R) (q.log2+1) q=some none) : n.Prime := by
  by_contra hComp
  obtain ⟨hPrime,hDvd,hLe⟩ := smallPrimeFactor hn hComp
  let p := n.minFac
  let : Fact p.Prime := ⟨hPrime⟩
  have hpd : (p:ℤ) ∣ (n:ℤ) := Int.natCast_dvd_natCast.mpr hDvd
  let W := shortCurve (a:ZMod p) (b:ZMod p)
  have hΔ : W.toAffine.Δ ≠ 0 := by
    have h := castGcdNeZero hpd hDisc
    convert h using 1
    push_cast
    simp only [W,shortCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    ring
  have hone : W.toAffine.Equation (x:ZMod p) (y:ZMod p) := by
    apply (shortEquation _ _ _ _).mpr
    have he := congrArg (fun i : ℤ => (i:ZMod p)) hOn
    rw [castMod hpd] at he
    push_cast at he
    exact sub_eq_zero.mp he
  have hns := (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hone
  let P : W.toAffine.Point := Affine.Point.some _ _ hns
  have hrep : Represents W (some (x,y,1)) P := by
    refine ⟨by simp,?_⟩
    simpa only [Int.cast_one,div_one] using
      (show ∃ h : W.toAffine.Nonsingular (x:ZMod p) (y:ZMod p), P=Affine.Point.some _ _ h from ⟨hns,rfl⟩)
  have hh := scalarMulSound hpd a b hrep _ _ hS
  have hneq : s • P ≠ 0 := by
    obtain ⟨_,hR,heq⟩ := hh
    rw [heq]
    intro hz
    contradiction
  have hz := scalarMulSound hpd a b hh _ _ hQ
  change q • (s • P) = 0 at hz
  let : Fact q.Prime := ⟨hq⟩
  have ho : addOrderOf (s • P) = q := addOrderOf_eq_prime_iff.mpr ⟨hz,hneq⟩
  let e : Fin q → Option (ZMod p × Bool) := fun i => pointTag (a:ZMod p) (b:ZMod p) (i.val • (s • P))
  have he : Function.Injective e := by
    intro i j hij
    have same := pointTagInjective _ _ hij
    have same := nsmul_eq_nsmul_iff_modEq.mp same
    rw [ho] at same
    apply Fin.ext
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using same
  have hc := Fintype.card_le_of_injective e he
  simp only [Fintype.card_fin,Fintype.card_option,Fintype.card_prod,ZMod.card,Fintype.card_bool] at hc
  omega

private theorem primeDvdMem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hpr : ∀ r ∈ fs, r.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hd
    exact (hq.ne_one hd).elim
  | cons r rs ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hr := hpr r (by simp)
      have he := (Nat.prime_dvd_prime_iff_eq hq hr).mp h
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun u hu => hpr u (List.mem_cons_of_mem _ hu)) h)

private def modPower (n a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | t+1,k =>
    let c := modPower n a t (k/2)
    if k%2=0 then c*c%n else c*c*a%n

private theorem modPowerSound (n a t k : ℕ) (h : k < 2^t) :
    (modPower n a t k : ZMod n) = (a : ZMod n)^k := by
  induction t generalizing k with
  | zero =>
    have hz : k=0 := by simpa using h
    simp [modPower,hz]
  | succ t ih =>
    rw [pow_succ] at h
    have hhalf : k/2 < 2^t := by omega
    have hc := ih (k/2) hhalf
    rw [modPower]
    split
    · rename_i even
      rw [ZMod.natCast_mod,Nat.cast_mul,hc,← pow_add]
      congr 1
      omega
    · rename_i odd
      rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,hc,← pow_add,← pow_succ]
      congr 1
      omega

private theorem lucasFromFactors {n a : ℕ} (fs : List ℕ) (hn : 1 < n) (hf : fs.prod=n-1)
    (hpr : ∀ r ∈ fs, r.Prime)
    (hPow : modPower n a (n.log2+1) (n-1) = 1)
    (hRem : ∀ r ∈ fs, modPower n a (n.log2+1) ((n-1)/r) % n ≠ 1 % n) : n.Prime := by
  have hLt : n-1 < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact lt_trans (by omega : n-1 < n) (Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  apply lucas_primality n (a:ZMod n)
  · rw [← modPowerSound n a _ _ hLt,hPow,Nat.cast_one]
  · intro q hq hqd heq
    rw [← hf] at hqd
    have hm := primeDvdMem hq fs hpr hqd
    have hh : (n-1)/q < 2^(n.log2+1) := (Nat.div_le_self _ _).trans_lt hLt
    rw [← modPowerSound n a _ _ hh] at heq
    apply hRem q hm
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_one] using heq

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verifiedPrimes : Nat.Prime 38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583 ∧ Nat.Prime 58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617 := by
  have prime_2 : Nat.Prime 2 := by norm_num

  have prime_3 : Nat.Prime 3 := by norm_num

  have prime_5 : Nat.Prime 5 := by norm_num

  have prime_11 : Nat.Prime 11 := by norm_num

  have prime_53 : Nat.Prime 53 := by norm_num

  have prime_7 : Nat.Prime 7 := by norm_num

  have prime_83 : Nat.Prime 83 := by norm_num

  have prime_1163 : Nat.Prime 1163 := by
    apply lucasFromFactors (a:=5) [2, 7, 83] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact prime_2
      · exact prime_7
      · exact prime_83
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> decide +kernel

  have prime_616391 : Nat.Prime 616391 := by
    apply lucasFromFactors (a:=17) [2, 5, 53, 1163] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_53
      · exact prime_1163
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_271 : Nat.Prime 271 := by norm_num

  have prime_13 : Nat.Prime 13 := by norm_num

  have prime_227 : Nat.Prime 227 := by norm_num

  have prime_147551 : Nat.Prime 147551 := by
    apply lucasFromFactors (a:=23) [2, 5, 5, 13, 227] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_5
      · exact prime_5
      · exact prime_13
      · exact prime_227
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_1919343409 : Nat.Prime 1919343409 := by
    apply lucasFromFactors (a:=19) [2, 2, 2, 2, 3, 271, 147551] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_3
      · exact prime_271
      · exact prime_147551
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_7808235621231665401 : Nat.Prime 7808235621231665401 := by
    apply lucasFromFactors (a:=21) [2, 2, 2, 3, 5, 5, 11, 616391, 1919343409] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_5
      · exact prime_11
      · exact prime_616391
      · exact prime_1919343409
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_231686273927942133583824945109 : Nat.Prime 231686273927942133583824945109 := by
    refine primeOfPoint (q:=7808235621231665401) (s:=29672039263)
      (0) (215570697883775278134338604174) (69568532364042258705869106708) (72914927283495037312637695859)
      (188781954194564185495390986933, 22785154338471144971449347957, 56370390020528290593149117678) (by decide +kernel) prime_7808235621231665401 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_56946400955022824796944546302078621 : Nat.Prime 56946400955022824796944546302078621 := by
    refine primeOfPoint (q:=231686273927942133583824945109) (s:=245791)
      (0) (17784037143591837675842808879808190) (18236973351297117949153132554415636) (2888410477309409951897122504218487)
      (19401786681268012835929309955305366, 52145400069690603489715191029073545, 36532380554323603834032841848277195) (by decide +kernel) prime_231686273927942133583824945109 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_21418167809594589657496122920743160843401 : Nat.Prime 21418167809594589657496122920743160843401 := by
    refine primeOfPoint (q:=56946400955022824796944546302078621) (s:=376111)
      (0) (1742296566827779524974792659838995013742) (11064916673149219847157595870146694903987) (9996681126824517859464558730009276556341)
      (6941014728976747004090196786591452343323, 4737718522145186336154396272635653054040, 10120746680126588841169471375719907862053) (by decide +kernel) prime_56946400955022824796944546302078621 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_265312210593865855439140515191482943031236367404021 : Nat.Prime 265312210593865855439140515191482943031236367404021 := by
    refine primeOfPoint (q:=21418167809594589657496122920743160843401) (s:=12387250532)
      (1) (0) (203022790321085092659057046853580663345639066287923) (62192929151335795733396502987385726288581185145942)
      (67039764218277609193020492231228631570617194651224, 88337714928575660813117258440684637918409321470372, 251159303206171351861760379433587309104947631743218) (by decide +kernel) prime_21418167809594589657496122920743160843401 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_49511136514457674728130329807325607857964046633036562747692211 : Nat.Prime 49511136514457674728130329807325607857964046633036562747692211 := by
    refine primeOfPoint (q:=265312210593865855439140515191482943031236367404021) (s:=186614616808)
      (49511136514457674728130329807325607857964046633036562696024336) (49511136514457674728130329807325607857964046633036386973581461) (27905064738855623464753213359802590874815335401155612614145900) (13202290703040845666709440277729555513632105179708465903194368)
      (30189079460775059719995492511674466860427746129953266821183367, 176280149317550882229719553094160966208530368183514168657956, 26940220763441259017327054219807367215735990622233090672827471) (by decide +kernel) prime_265312210593865855439140515191482943031236367404021 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_2869714704073626797318045880394818127893019276387823692026839294183133059 : Nat.Prime 2869714704073626797318045880394818127893019276387823692026839294183133059 := by
    refine primeOfPoint (q:=49511136514457674728130329807325607857964046633036562747692211) (s:=57960994356)
      (2869714704073626797318045880394818127893019276387823692026839290792038275) (2869714704073626797318045880394818127893019276387823692026761308046020483) (1270273956874674915503753396057317602147272697709323743058797356941116984) (623478581470899080406493431034985423620907022821581414424515164803800928)
      (1832850782327424480099514285488315292424846489792616962613296323252918261, 1330931447479276144003341871948460339140955190688956938911137284066563226, 1658174466082926349116834766928037799700082556969750355436581239069525659) (by decide +kernel) prime_49511136514457674728130329807325607857964046633036562747692211 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_644187946478201279521566182451332601480012399241431090926155704093299476657589467 : Nat.Prime 644187946478201279521566182451332601480012399241431090926155704093299476657589467 := by
    refine primeOfPoint (q:=2869714704073626797318045880394818127893019276387823692026839294183133059) (s:=224478045)
      (644187946478201279521566182451332601480012399241431090926155704093299473266494683) (644187946478201279521566182451332601480012399241431090926155704093221490520476891) (551211969106643959410927080846735979220353973312283704516415571642904532915127864) (61466115821922551349546005056309707595855462463981346930336828243541934201698053)
      (89514419114462537942902542967594417587145377081579101590901632220238699271253567, 441842791368444227556221684263432540187932038940250757309250563409860393582264988, 170366088098943738354123779611694342182553593991068533851734895147351274392448790) (by decide +kernel) prime_2869714704073626797318045880394818127893019276387823692026839294183133059 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_210771854208202676646661239236251513878245230847611898950394354098128007855997965722731 : Nat.Prime 210771854208202676646661239236251513878245230847611898950394354098128007855997965722731 := by
    refine primeOfPoint (q:=644187946478201279521566182451332601480012399241431090926155704093299476657589467) (s:=327190)
      (83030234886934404232103042886780568859091139404721942330514985273898401939104345495060) (36060695946382088257204458163503784558382214260368158518206467170540151226154941682773) (149134863952575052745472133126504821993931377690131058947224007195310899091231174455757) (99079116599575308213231437653006474618178007360457749403308786597825241262769391498875)
      (158853455556748031103041756430990687057665011326741666510246414801628262145264959918936, 123761389598594511116998994907396865026807144532782287859774766726039010407261754108381, 107723265824563199976612582474592048459149260319501167426443958428523962961197048145805) (by decide +kernel) prime_644187946478201279521566182451332601480012399241431090926155704093299476657589467 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_166598499775101767877730623378357157851156473624551992374844745181229816214178048291289581231 : Nat.Prime 166598499775101767877730623378357157851156473624551992374844745181229816214178048291289581231 := by
    refine primeOfPoint (q:=210771854208202676646661239236251513878245230847611898950394354098128007855997965722731) (s:=790421)
      (166598499775101767877730623378357157851156473624551992374637967502121488185477854272076269231) (36191251243309190333816863458093815778056469479424000) (30670646658703118355171761409835709179182706105415535099905667981562105156886549180890577807) (67507607405642881570375920677534223259596228608506240155992565118376413300920227632415885258)
      (115780288139905607360205932876824803361530323942930681595888354129707918948323910202056248070, 149652489444877364926814348288937255105737391330804928886744702122652064342733470904854409024, 35710673127894948221139143006380684045020870034473486911241756161048662692349701201315075067) (by decide +kernel) prime_210771854208202676646661239236251513878245230847611898950394354098128007855997965722731 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_585586329033713424519900316562735102625852635942395677771269195705251544333824193146083913773291465529751 : Nat.Prime 585586329033713424519900316562735102625852635942395677771269195705251544333824193146083913773291465529751 := by
    refine primeOfPoint (q:=166598499775101767877730623378357157851156473624551992374844745181229816214178048291289581231) (s:=3514955595784)
      (38871433632957416729977962721981032059814150850516141510237539721849728869275613455295682583442401707704) (414651514911121870375795331199256055794931425051574262385398758848774073982615475954710203171184392459950) (147995959148936648580424703205376378123054656549340041908166651611435316120933281391561354948034059205910) (112193945458924536355275573347595496876508991590187258810365313427660743381012241649604824714329552501860)
      (58848347598249137944650266779442294647611192997846694264073348195716289990369952776619178186164007253451, 122474870421926247246734941896455934501391528057877522359862094025079537025709810709675465758093183829709, 305711902378631333578377907548107197415702760716606955396070752693639786517078610270559868118507033817589) (by decide +kernel) prime_166598499775101767877730623378357157851156473624551992374844745181229816214178048291289581231 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_3300503326781367573237494881763896291303071449109976120441858575097058873369232820647811014238454592812698546305677 : Nat.Prime 3300503326781367573237494881763896291303071449109976120441858575097058873369232820647811014238454592812698546305677 := by
    refine primeOfPoint (q:=585586329033713424519900316562735102625852635942395677771269195705251544333824193146083913773291465529751) (s:=5636236987)
      (820121122934015687548464699344249228273912509729177731735126673630037172976132543501975661289145237682970814617492) (2670881085654557982379827642785150107613898022608598734592430525710846766900396747748266101966116594887386536658378) (762168104793443464749908287227371688677643319921627278163894739591366884268827899969158214915858841374002210971891) (1172603795516922777632450908839477997221865831298323477462934922881025867291602772817748737002308412470269178030044)
      (2833559701120786964819531725882019543537882526345340215645567125990535734575032628211070988469282800141340913431737, 834774644277261713330631861573477277053318208882897343876595230050222421712230266010754621966044400037785765398069, 2651416439116089225167082039405835160868038305028451057995590892347698732480067867887356754509852300342122784806878) (by decide +kernel) prime_585586329033713424519900316562735102625852635942395677771269195705251544333824193146083913773291465529751 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_659149846456384357932897999114756069725326827089721274837666428587743449350971509840764435680722276402371398008790332376451 : Nat.Prime 659149846456384357932897999114756069725326827089721274837666428587743449350971509840764435680722276402371398008790332376451 := by
    refine primeOfPoint (q:=3300503326781367573237494881763896291303071449109976120441858575097058873369232820647811014238454592812698546305677) (s:=199711917)
      (539311255871453940245346507242901348345654758934512025275329066511139263892073816696674193825271925315159982756166734811693) (2105161615421260944597627327697918448319573427863256345210900626664735916262590202559915731299745193302336973591901855701) (215817967232460568943650875681613353388607999359510097359305566603319055209857232820131308674389822563603988699876602821544) (144841937308434848997279073292580541768813400249992384902282152568518024424891685708394564209280254864742531513547382430775)
      (540032547138772516393213757691574383043308985781112956157975452199868708644634460950001374402290574220157414676765193532124, 167138181612247114413002105323070364195706468214629188263494842732678369594617538460485729130331136149636729183297162468125, 404634014622298552605140594655224349197392514392095487631697661400237565926633086021642358969844922080156106543104523947915) (by decide +kernel) prime_3300503326781367573237494881763896291303071449109976120441858575097058873369232820647811014238454592812698546305677 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_4563953536864005294327385745870571026778162950769230106976002354425265777514637619733064470916930067369327632391710657391551897 : Nat.Prime 4563953536864005294327385745870571026778162950769230106976002354425265777514637619733064470916930067369327632391710657391551897 := by
    refine primeOfPoint (q:=659149846456384357932897999114756069725326827089721274837666428587743449350971509840764435680722276402371398008790332376451) (s:=6924)
      (4212336615621427578046761124266658780163487827877214643049621781971459019498006506065223705940800007488591276694647146290907918) (3278155956343642606217128877081379550832023091833678176546150834176647070298096854734939476065512926107135437416717563901711569) (2914087238624715006011339267803844680156592602172955290376789407386843220567734199934572569834876990885175972913925959767600429) (1248377741689325383919084170767257455181556750128962573508572112895461178142186188922464629205155842446672983299860875751517678)
      (2326514531253906744295952695623607161850153683483770624313138578430828486218968181265222120911107558379794166593117939064552728, 2118354552342526840707074067794108171064719871214615671254566244176371259708393972462780235854200235518140874896016252058610475, 652896055887827745044725241095545573723150145270509065576448957757321905338571425601837891761407336825862716892319971950901315) (by decide +kernel) prime_659149846456384357932897999114756069725326827089721274837666428587743449350971509840764435680722276402371398008790332376451 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_9127907073728010588654771491741142053556325901538460213952004706098577202259944619102744562666332440355403363880599445664914263 : Nat.Prime 9127907073728010588654771491741142053556325901538460213952004706098577202259944619102744562666332440355403363880599445664914263 := by
    refine primeOfPoint (q:=4563953536864005294327385745870571026778162950769230106976002354425265777514637619733064470916930067369327632391710657391551897) (s:=2)
      (3382912646812833896723840938653053644122272728811421086270624748393904231701892572613312487588046192067337662801464164953665940) (4702182512697170628813584490078881367375825854078629601733426088915386682905210674769805984712279906874574133671079233838068807) (4824501723854883201130454512015768531415183111684691108481029995537437277298598289170195122776993527475233943396899086534776445) (895271750713815966539760599986624616179189241057725938377266646672277038494951306454219858549794482959755253340197110514687893)
      (7995620361339571461575809444112871019488801053311467719111785869055746734171396336256180074950368677324598447071099998435972970, 6105385300156012672152028026267855168271456343128327089443462113173354707185599921526202164503609756208077265993927424455660869, 2346256479340418181137325609089395793040246657186601621730127610481879481263949104861789313288063427522094952443165426367747515) (by decide +kernel) prime_4563953536864005294327385745870571026778162950769230106976002354425265777514637619733064470916930067369327632391710657391551897 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_1028103557435207016631952877429280052918209655267981389278056146061242901819921246672215146559540759065561707524254125730603627687553 : Nat.Prime 1028103557435207016631952877429280052918209655267981389278056146061242901819921246672215146559540759065561707524254125730603627687553 := by
    refine primeOfPoint (q:=9127907073728010588654771491741142053556325901538460213952004706098577202259944619102744562666332440355403363880599445664914263) (s:=112633)
      (0) (299672522872478562073037535265540997627280587096243001613462256041229819480165616957756249601125501388123264612890862766512448096933) (23372512331698119293960538361497821662235020393067011834475588470829331520584101896376160145578061051142299190128307650369717747444) (114146293096105359410697206085713305705577820765806375895015386520255412785703125185826150374655535014951488169336174391975593328738)
      (549760165556262313300647382766655769321450736279055661698742758793062231770022488339258010643748540495777623790809703807399917890263, 480354000052797480367235549458152150767365426016945027977928663719316702630031712535014948437263828028379095347616086542870935450475, 289160120193859369122144341022133082749497552118313876761903333044516651634064077465432019733576193874840415576208731637580793801500) (by decide +kernel) prime_9127907073728010588654771491741142053556325901538460213952004706098577202259944619102744562666332440355403363880599445664914263 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_2356474106336910443373462810427342932305423572719162439781559905666151877282491612162036107009039888974906845936030870705857737188571010241653 : Nat.Prime 2356474106336910443373462810427342932305423572719162439781559905666151877282491612162036107009039888974906845936030870705857737188571010241653 := by
    refine primeOfPoint (q:=1028103557435207016631952877429280052918209655267981389278056146061242901819921246672215146559540759065561707524254125730603627687553) (s:=2292059092)
      (557900589619218172663224620903612197447594758399331790174431498050534570594236790578515247312159312572446357692687250189157444464036669439578) (809811819166907375567395254404506195758907196861251627872071726143878387773591549832403573192134746481855890003983723023952421653057055818142) (671518339964209325781021149315647845014542049140301386455436939953452663178535649234698171417628921288970584930533573503198204519619716824883) (837248175887186245257727298544249354927365220000296947266196048461921569758133849616109966505226337604144131453586052392089107144252857839177)
      (544567634741758327059474202969272633243739226434786092330189056618185535071353335455103213752860735010032751734470833474879807913024371438652, 2246084318289112672204626533590954558328326208526506425763857515250868103543932619918045679293499992792594418600341659386791645883400919931180, 1947119139100714389641194538908300340058446075983204252198537763151130555010453980676561090144499906220044146230935365836367972690731962097187) (by decide +kernel) prime_1028103557435207016631952877429280052918209655267981389278056146061242901819921246672215146559540759065561707524254125730603627687553 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_2583807876323444867666587514674889559670792395626525478672166552885576881278049555729855962889187651397022235158496408029010276016177837195582967569 : Nat.Prime 2583807876323444867666587514674889559670792395626525478672166552885576881278049555729855962889187651397022235158496408029010276016177837195582967569 := by
    refine primeOfPoint (q:=2356474106336910443373462810427342932305423572719162439781559905666151877282491612162036107009039888974906845936030870705857737188571010241653) (s:=1096472)
      (1208901011285100180957076754941460254237702366094156168489636705520827645308425617318210380425146003218525135650597955607996800427928403773622716694) (344504245068540992539133495672666513710330610029954015205949262076332235024711733385343524513886220929225292290611553112840264401281349880543036349) (1434770915603744532230974674819219809451318166323331098490697703584556689465067258018405733326509260806248197816117072560070588735146174485862739476) (308772307498004323199565647282085673428144924595067827649886613228217083177711415852445848597502640260835829480213705503884027888749290103397227084)
      (2270485669691406349453424253064734933051273185790538704345244083078266865113739385727341408715884601724796383740429737539263790257417046015639968002, 2213359523584144695972633560045142418287970157120286474886432897810792015483393518296316919427649006720143536991239985182291813038600021867917453664, 846749342327575050673494299315810681309182190759203357519531470052807943979845279602450925755523991666681240623253607411037731548271813002798286804) (by decide +kernel) prime_2356474106336910443373462810427342932305423572719162439781559905666151877282491612162036107009039888974906845936030870705857737188571010241653 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_20670463010587558941332700117399116477366339165012203829377332423084615050227015834917166476639840434749172528700606965602979754544635301837128891973 : Nat.Prime 20670463010587558941332700117399116477366339165012203829377332423084615050227015834917166476639840434749172528700606965602979754544635301837128891973 := by
    refine primeOfPoint (q:=2583807876323444867666587514674889559670792395626525478672166552885576881278049555729855962889187651397022235158496408029010276016177837195582967569) (s:=8)
      (2948421124833419889487432152185993248755030472337049799353496610327833261354539518468938312318141615217644380248204392769469898220244073813488954775) (14789649843442760192941711713196848663873941771294801514944526768927452686735181214779489992468361484824619228652152998361603042387495066734984843564) (18055826458235006483475050567091879461382079094055061888849566104065516218724195796022561169545273893385354263427649922011238241468965383159211582571) (5106885000170759638200585291737435839203312115328995165857062228674855264788745763411901247189440909182958731775205202702506663727410466262596920285)
      (15984837558873679797688761675546339863644043134899593523862977430924251490682370105877758620670932341771712899455556823969946883270600203655670505689, 19515603293420351669504810217341435084172812345783555205101879122443212615241089319459511716846293754054742977660760505657054781272512035818792875647, 11643084762520557725457529453770327275219748487614892978711229228473762689174081366697261405702531339989854512971266521113623700776847539148405117710) (by decide +kernel) prime_2583807876323444867666587514674889559670792395626525478672166552885576881278049555729855962889187651397022235158496408029010276016177837195582967569 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_7053298832477786090863541572944027631930545081662957643541402410834163008759546554695976526642340434322936597779702971111570990784671647827610602171046221577 : Nat.Prime 7053298832477786090863541572944027631930545081662957643541402410834163008759546554695976526642340434322936597779702971111570990784671647827610602171046221577 := by
    refine primeOfPoint (q:=20670463010587558941332700117399116477366339165012203829377332423084615050227015834917166476639840434749172528700606965602979754544635301837128891973) (s:=341225972)
      (234315678538059815824554748863510660722571877534933731809339680193953206428290544630734125756100382793359429999563123411211735416115998457684010158159017011) (0) (1498931104775987748597386671813696040081034541007657145953169556591845759683255713717094434399656298295081169573775093689322105634518697402791260200826067848) (3477173314587380990212268194727563798430551140814257579702293140902916604551330393475164995281618513234649304185136777373456537727045054857981502240198741715)
      (2659292024042385591142994735647839496268951480885859480423320665668057731418914910925904094415729562340079915401842969630863341132393510758119860080495659761, 6312090866914497324853690562713893651329547608828887021342509313995947208981644505681189801173824939946333257620994874502373031460375888952573224817768957050, 3609422596257129737946069926341916073444648226442510653239437660937802907552739268999208915951803388050369373149712324347861813300678697470245112917645902894) (by decide +kernel) prime_20670463010587558941332700117399116477366339165012203829377332423084615050227015834917166476639840434749172528700606965602979754544635301837128891973 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_27889364273914424248450439371079104331084985140862520862835336775850433942980017907314877144282001163615182723311617546525747938452957920525152195696246814509587117 : Nat.Prime 27889364273914424248450439371079104331084985140862520862835336775850433942980017907314877144282001163615182723311617546525747938452957920525152195696246814509587117 := by
    refine primeOfPoint (q:=7053298832477786090863541572944027631930545081662957643541402410834163008759546554695976526642340434322936597779702971111570990784671647827610602171046221577) (s:=3954088)
      (27889364273914424248450439371079104331084985140862520862835336775850433942980017907314877144282001163615182723311617546525747938452957920525152195696246814509587116) (0) (3286379362452074898722669852978267411874323735383335675216156208442348937853332361826492504568108376228670218728841562326297369586786159895595410746348877114063467) (9486588795569995361306556347044345506735070925817647516560364253201128450296491984026442616215058105718599216667196064007321503908377170683258715604392202920739786)
      (13839796613793988025990434380974802273523680216473909523999110135760088057976927394886567989450831444474394296611092520744756131848803526000822909053038236311563546, 7273752566383516443921810940648980207583950110689462415975162953460215299673449446994002973059965793942586883776721769049565699795038496295601036538635886100325760, 8798627883769849545831512749146098556127223948608262722998609230438153840330572683725588049280941480242006649381500666519901386640837986168272164762295114372897869) (by decide +kernel) prime_7053298832477786090863541572944027631930545081662957643541402410834163008759546554695976526642340434322936597779702971111570990784671647827610602171046221577 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_557787285478288484969008787421582086621699702817250417256706735517008678859600358192995599171374510261297756703198192207701118362830214976136171523923891262590595477 : Nat.Prime 557787285478288484969008787421582086621699702817250417256706735517008678859600358192995599171374510261297756703198192207701118362830214976136171523923891262590595477 := by
    refine primeOfPoint (q:=27889364273914424248450439371079104331084985140862520862835336775850433942980017907314877144282001163615182723311617546525747938452957920525152195696246814509587117) (s:=20)
      (1) (0) (105164139588851067156199733151645760694699326275365526221072663198177786618822953620705463855529308919436300674699970243091659100984393786928856948930875277282458219) (272868657391526551121437441238812177842431779542999078105090202847417154317830466133161949989144179625946289872804230633178306734891243001901439188975580339249731385)
      (446298336248235203439016643137766382689536399016211129731935910436225873640043163669756368553876181524961451196317084107511548701659222297977351902795749274917189444, 229824832768394543722489525790473100572037141547683612590063057577476160048207018037756254618758182963302216390156623067177419395703538224743949068975875775504762646, 339686099978774119269277520441811761149148594974920684090578710352381104880022233259783574391958396393853735039145404221662328276187875584434105111850034528165037904) (by decide +kernel) prime_27889364273914424248450439371079104331084985140862520862835336775850433942980017907314877144282001163615182723311617546525747938452957920525152195696246814509587117 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583 : Nat.Prime 38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583 := by
    refine primeOfPoint (q:=557787285478288484969008787421582086621699702817250417256706735517008678859600358192995599171374510261297756703198192207701118362830214976136171523923891262590595477) (s:=68780767950)
      (17267049241923144077165152451041104383104658397044457161067243216906329065826817188762401175177503538106568652581294232089906083012914538265128784448620874139670399521369006224) (27372573508365760614517364809649508786961376773787766095903067196278450953740140399358154278967749557455559327793159750940058205097050364057598490052164556781796551799940900219) (13921272892729235024611076708234887662064312424134224823661539883512635503780039433999654317651139955414444300460062840195747841277792835874749823104308180211564769150196087695) (1011381271645057846949584649222108584178208645559854831731114903734523599145440899188380315760285339687636516373386193398987884177084127904511637732366682140741815003283533216)
      (5100333929031082535946389458702943303545393461512652069925501301717156958457500554716360119034470812928961985602938315946308799249234472745940408862715602432564692172178355756, 38201443772841607667330414395078224486385679247777737833442992048614571540868083804138794624199645231907214221385875850835704383510391738846747597942949665090295189230193307559, 22482922794606403386094410989204595213957438520616207301490286448489560006586130196248495023354614567146920810111326876901062906942075606674976250888572407626055073702166961754) (by decide +kernel) prime_557787285478288484969008787421582086621699702817250417256706735517008678859600358192995599171374510261297756703198192207701118362830214976136171523923891262590595477 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_23 : Nat.Prime 23 := by norm_num

  have prime_691 : Nat.Prime 691 := by
    apply lucasFromFactors (a:=3) [2, 3, 5, 23] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_5
      · exact prime_23
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_47 : Nat.Prime 47 := by norm_num

  have prime_1223 : Nat.Prime 1223 := by
    apply lucasFromFactors (a:=5) [2, 13, 47] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact prime_2
      · exact prime_13
      · exact prime_47
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> decide +kernel

  have prime_49393 : Nat.Prime 49393 := by
    apply lucasFromFactors (a:=5) [2, 2, 2, 2, 3, 3, 7, 7, 7] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_3
      · exact prime_3
      · exact prime_7
      · exact prime_7
      · exact prime_7
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_790289 : Nat.Prime 790289 := by
    apply lucasFromFactors (a:=3) [2, 2, 2, 2, 49393] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_49393
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_14225203 : Nat.Prime 14225203 := by
    apply lucasFromFactors (a:=2) [2, 3, 3, 790289] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_3
      · exact prime_3
      · exact prime_790289
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_288518867493097 : Nat.Prime 288518867493097 := by
    apply lucasFromFactors (a:=7) [2, 2, 2, 3, 691, 1223, 14225203] (by decide +kernel) (by decide +kernel)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_2
      · exact prime_2
      · exact prime_2
      · exact prime_3
      · exact prime_691
      · exact prime_1223
      · exact prime_14225203
    · decide +kernel
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

  have prime_382801928532559469413 : Nat.Prime 382801928532559469413 := by
    refine primeOfPoint (q:=288518867493097) (s:=1326783)
      (0) (153047473999566939862) (265443305533077517760) (45558519955450247259)
      (51901900597488229706, 315678617636673752478, 165815345203927061367) (by decide +kernel) prime_288518867493097 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_3927745280383824425539421967931 : Nat.Prime 3927745280383824425539421967931 := by
    refine primeOfPoint (q:=382801928532559469413) (s:=10260515916)
      (0) (1) (2077340952021116752024449386040) (598601043920366884676255075312)
      (243322909389947708706253748869, 2362445396679141615658405747122, 2953029727122125666347887128569) (by decide +kernel) prime_382801928532559469413 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_7265241773059219524456104695926831823483 : Nat.Prime 7265241773059219524456104695926831823483 := by
    refine primeOfPoint (q:=3927745280383824425539421967931) (s:=1849723252)
      (0) (7265241773059219524456104695926831823482) (74698642846912997559653832607325416980) (3221700593382518965596588326930651581863)
      (5565599210448241663679520101293672060284, 2048533984077358697882968325853865319059, 7041163856944611515183736371790869359059) (by decide +kernel) prime_3927745280383824425539421967931 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_169374581455329584773620042060302302864044301 : Nat.Prime 169374581455329584773620042060302302864044301 := by
    refine primeOfPoint (q:=7265241773059219524456104695926831823483) (s:=23313)
      (0) (157237881415845259320623583598339982715865301) (5442210592809415759167309750488876331232788) (23439082040576248463668689738871804326375911)
      (39775878389477154321017937350166046146676597, 133061077206967260310346245384985786150974876, 21271349594413391712475576750962809079361329) (by decide +kernel) prime_7265241773059219524456104695926831823483 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_15909487867870007173335048940430914401316984827833563759 : Nat.Prime 15909487867870007173335048940430914401316984827833563759 := by
    refine primeOfPoint (q:=169374581455329584773620042060302302864044301) (s:=93930787791)
      (15909487867870007173335048940430914401316984824442468975) (15909487867870007173335048940430914401316906841696451183) (2884253750669765377633370576089268800121866337220113332) (4111479067771082238775286390656797249028143561406592149)
      (5460423029749736629300198630312952669821017518700510085, 12851661577838771053282209905069098875190422570426527315, 2385992288301181938729426547353829663671857084721165126) (by decide +kernel) prime_169374581455329584773620042060302302864044301 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_520040939215340559118188558858983103203324144203381291791708649 : Nat.Prime 520040939215340559118188558858983103203324144203381291791708649 := by
    refine primeOfPoint (q:=15909487867870007173335048940430914401316984827833563759) (s:=32687472)
      (0) (1) (446449654250968723435795980520443372167688191727128505865025388) (197225052653123023694647801034009728144406230779031757958372153)
      (207342699912795560763630413114335533457484117858577177285010094, 154229393725079418543320328801081811710685706932131038037657084, 320054530191852066627724240322878434477853215587285604386369409) (by decide +kernel) prime_15909487867870007173335048940430914401316984827833563759 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_3511316421581979455166009149415855928074750477608830483192862123197 : Nat.Prime 3511316421581979455166009149415855928074750477608830483192862123197 := by
    refine primeOfPoint (q:=520040939215340559118188558858983103203324144203381291791708649) (s:=6752)
      (51667875) (1886343749606357365370205142952056098464380612310251657156614088243) (1767627095777180593650483091374855318804749012232155489382037142246) (287011614246286835261246663390830313508735223042389242498111619781)
      (1989010380367185214946359482144015947396841469171519436404258629269, 1680634151102547095974230606306336140240601451978619190030132028321, 658263129760556790266582916958635141838688001027484999840504081081) (by decide +kernel) prime_520040939215340559118188558858983103203324144203381291791708649 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_14045265686327917820664036597663427742790813622330521934801939143089 : Nat.Prime 14045265686327917820664036597663427742790813622330521934801939143089 := by
    refine primeOfPoint (q:=3511316421581979455166009149415855928074750477608830483192862123197) (s:=4)
      (14045265686327917820664036597663427742790813622330521934801887475214) (14045265686327917820664036597663427742790813622330521934626165032339) (9691421179303842044110428102176236634330246860385650469484845139512) (6393822435879164312322472882024271321531213711774418351881226236634)
      (4618181047431141998645177985201273330953294537600360886076486222320, 8163725263637105953198128779486604158014348237304892246309841886463, 3357792626766278075735879916580021853578389145155678421278452438138) (by decide +kernel) prime_3511316421581979455166009149415855928074750477608830483192862123197 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_1825884539222629316686324757696245553008399577907908390734343437712693 : Nat.Prime 1825884539222629316686324757696245553008399577907908390734343437712693 := by
    refine primeOfPoint (q:=14045265686327917820664036597663427742790813622330521934801939143089) (s:=130)
      (872715969028881193463868707196389283275685853971056711941242637320446) (0) (1224194277004376473926862164583153259588702069045085956089708131727979) (820521476814103043572651313928345004742417125286376855091613242372382)
      (1213009629532459972258470877566668264804615258374479497107840592262093, 263410542380840726803117473361170746439406620726316720669476400041989, 527310029654717066092994224833574968815638465839427246794592779171463) (by decide +kernel) prime_14045265686327917820664036597663427742790813622330521934801939143089 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_24313478524288531980995100473483205775888545638441853756149808779990183393 : Nat.Prime 24313478524288531980995100473483205775888545638441853756149808779990183393 := by
    refine primeOfPoint (q:=1825884539222629316686324757696245553008399577907908390734343437712693) (s:=13316)
      (24313478524288531980995100473483205775888545638441853756149806427130342881) (24313478524288531980995100473483205775888545638441853754759325082883763681) (6205720457453462681084972869751894906856766967369813721973978542193549555) (8857048361968876252203432682970684688115550354838083606141381189177018877)
      (8420363459698958663936955276703388857402763029254528756411394040815457671, 7879810195971131504550951202266406509586676500241668666540030856556604648, 6816058249538185012127419815595967508336522622912464814083606601253851301) (by decide +kernel) prime_1825884539222629316686324757696245553008399577907908390734343437712693 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_437642613437193575657911808522697703935240978653736252131320599994759456489 : Nat.Prime 437642613437193575657911808522697703935240978653736252131320599994759456489 := by
    refine primeOfPoint (q:=24313478524288531980995100473483205775888545638441853756149808779990183393) (s:=18)
      (60354230820062960560259466206531854036173127139259754341839632099564171653) (0) (231012040583966309758157809839154852309922959401995322816438025637886351924) (112067633719350272203005927424561541094631058250986925974747987818307623485)
      (63061813297089736595893191538231922217642857460689157970557807882682692318, 381813631705249750772110882241881692274654486369159200400821863966935357179, 67124159669642173189427576678693353622195056333433217167022572770693092390) (by decide +kernel) prime_24313478524288531980995100473483205775888545638441853756149808779990183393 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_348083866666019719528852393938421368499649802557571995284793282294598193477289533 : Nat.Prime 348083866666019719528852393938421368499649802557571995284793282294598193477289533 := by
    refine primeOfPoint (q:=437642613437193575657911808522697703935240978653736252131320599994759456489) (s:=795361)
      (0) (247608831600779070663057722219060367791064242588630392946841731644007229865453258) (143289868005298072993317616470343612864065192555892629956740768076915298024322201) (169996668463667958936677666909365808245272310628951612743127710285457561336265752)
      (203185218869091759653129619259034903992072776389513776125098833397097155687082121, 151701929713592069908661627674788028361270904435028152795048660643864247719793112, 257972435023744366203151383391425554090810737766857532269966892773475168478678286) (by decide +kernel) prime_437642613437193575657911808522697703935240978653736252131320599994759456489 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_44102274566272671307200250408860693222643996642413351359094989061223262073776627654950172407 : Nat.Prime 44102274566272671307200250408860693222643996642413351359094989061223262073776627654950172407 := by
    refine primeOfPoint (q:=348083866666019719528852393938421368499649802557571995284793282294598193477289533) (s:=126700139793)
      (0) (10410181626060772147803023309444047322618450266232882917015104249178283135113091776087672234) (23124376089073108444228023976003933233644404259430762320957799147213174193653165651336235856) (9207730280798869792608107862483491579809719936143941917250358150476329748838917784500502849)
      (36956418101308683978432417520155462299952178189189211537095886974600497180715668155461490162, 10766396120438915860997854093202098897991675047557057879751064926345224124268998083390077069, 26344974163443575646536549503888035868258868744510258759709551796330071135825923493246807248) (by decide +kernel) prime_348083866666019719528852393938421368499649802557571995284793282294598193477289533 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_30474671725294415873275373032522739016847001679618270397166703314691529991005617962517302841907 : Nat.Prime 30474671725294415873275373032522739016847001679618270397166703314691529991005617962517302841907 := by
    refine primeOfPoint (q:=44102274566272671307200250408860693222643996642413351359094989061223262073776627654950172407) (s:=691)
      (30474671725294415873275373032522739016847001679618270397166703314691529926003905980460207673907) (30474671725294415873275373032522739016847001679618270397166696935945534940589977433613045305907) (19395044710106997515344023961787103381637737947731297048051833535402159200078691239689140110904) (3773983915825982831099785810053245197533413033098314618213699783138589962164760554631245783817)
      (16516061972709955026996753547940413553715955441126056250688713228054655164744228915076659666147, 22442576254772375602668826924133183747331255105370288081548229605932678347625586426898228358217, 13147511248273685940779987708364428332433288019318061677500388233900583085316988015462700124869) (by decide +kernel) prime_44102274566272671307200250408860693222643996642413351359094989061223262073776627654950172407 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_809681553069347335337053386101096652938607987625721692500004790090918671267495833516039909164881639 : Nat.Prime 809681553069347335337053386101096652938607987625721692500004790090918671267495833516039909164881639 := by
    refine primeOfPoint (q:=30474671725294415873275373032522739016847001679618270397166703314691529991005617962517302841907) (s:=26569)
      (0) (758320515692904196980900300831632802608063969529539714836354237449539038431934741012988986798756195) (52394535307433071913229023091324714934552155124793285599620468021497859688894927928606775808948456) (280565572024856741451433975044544422869483405976207345730808703876350560777798880183944593950159204)
      (727098876746086834170485457971715053868710578636644981232838794901806561760404191510675358469996106, 255538809123656848365019722178884736993517133624348843234177662786017508790265162937761042575861659, 614090600509679035835188219687263961580634931249640553659582452949281863864829625385678424033725665) (by decide +kernel) prime_30474671725294415873275373032522739016847001679618270397166703314691529991005617962517302841907 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_2891372826010639334488617641767016147643769123811449556947262970156167730915364538802081678186304864123 : Nat.Prime 2891372826010639334488617641767016147643769123811449556947262970156167730915364538802081678186304864123 := by
    refine primeOfPoint (q:=809681553069347335337053386101096652938607987625721692500004790090918671267495833516039909164881639) (s:=3571)
      (0) (1026294988934992675594933617486625228971116048725107361041947470757644916265662595470097870027367687489) (1174790345270780328836401474898267356816806746973071654836372644688209072124499842939189755693709772608) (802717407454805429058363230565123332029948890828682620243480897270043103342690828809555493654172013566)
      (1727568453875712850563229121346140643243850598662642238308975851163184801511172909330260699488506875186, 2413415976477521765228999709957999344657042771282793254017261605304860982499474307125154671491297963647, 2803131838640189614911069261782644792043286529446104478950530297495715383345900016300754324951734860623) (by decide +kernel) prime_809681553069347335337053386101096652938607987625721692500004790090918671267495833516039909164881639 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_1405207193441170716561468173898769847754871794172364559591053310712986386514982179301167868929382203331339 : Nat.Prime 1405207193441170716561468173898769847754871794172364559591053310712986386514982179301167868929382203331339 := by
    refine primeOfPoint (q:=2891372826010639334488617641767016147643769123811449556947262970156167730915364538802081678186304864123) (s:=486)
      (1405207193441170716561468173898769847754871794172364559591053310712986386514982179301167868929382052803339) (629407744000) (1308123130715607011761676848392322933595602557334143899826948162315569655779506552171410338489173636102763) (391167650945705302404275831468131851592451313082891606195287960846418071294755603778305971277692537960708)
      (985356272443584757073733384311316066134321468575084638970759758229613136135667628940263589248382319784338, 981111503267968157693405884817492273703495396640508615386284346828334187750783196762539257326090091527975, 560364487819546090955135339800198736958083432051032876918584559664088678578510442345560502414037456186543) (by decide +kernel) prime_2891372826010639334488617641767016147643769123811449556947262970156167730915364538802081678186304864123 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_184588151830322755679903249224287101482985343350174049095550766959688274336946159707421221044495833231901579729421 : Nat.Prime 184588151830322755679903249224287101482985343350174049095550766959688274336946159707421221044495833231901579729421 := by
    refine primeOfPoint (q:=1405207193441170716561468173898769847754871794172364559591053310712986386514982179301167868929382203331339) (s:=131360096)
      (51667875) (35069172338965974442355751897217587919458649932256609651598205273185306930693346653422412450351703996092395179131) (175573314729459384015388486014243702945793642648204040331888851384844959714733543629892294880972127242344935012971) (28435138812031737049010618673473817923898461968138471923712124842803233359060174669060384887568352021568094602531)
      (67725124200186740364998790590852278498244456554285660420024344454334336777896454431271586527795424158426812121209, 27851176810379424979423156058382600698436208960735881108031496492519673901242360830705524986686165959871002151520, 33353556214656973308053969019394196933410584535950276852817653921443376811791081506260236065454615879999467728662) (by decide +kernel) prime_1405207193441170716561468173898769847754871794172364559591053310712986386514982179301167868929382203331339 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_154500283081980146504079019600728303941258732384095679092979365837103346009180334506874567560421166625710051409334061 : Nat.Prime 154500283081980146504079019600728303941258732384095679092979365837103346009180334506874567560421166625710051409334061 := by
    refine primeOfPoint (q:=184588151830322755679903249224287101482985343350174049095550766959688274336946159707421221044495833231901579729421) (s:=837)
      (3391094784) (23410569641879255373481227239789060398068774016762223709914930621793980560565440437431988901024992745774993269892650) (62039928391711919272028910487008426045859356760973343816799753568064094837607390417386725547024793729082009684296411) (59858109165598460947932846092010556475830000389826487508708581838822824515434609335634631917833113437637276495122291)
      (130571982063402832001762742783175955575164969746926413743732000638293242157552119614305408061316057474671545455524274, 10440040889844525847433613500924890735066844603412615957210298392786509432080821470817775904987083525971834559064909, 14479130891939361081986857532159893913893919303887366407148040676690800173427615208062849808264970217235146111728981) (by decide +kernel) prime_184588151830322755679903249224287101482985343350174049095550766959688274336946159707421221044495833231901579729421 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_37436924173465382064496927309706940280582566047589691128543692276343541646128072870656123831886167261731471011173146078963295013 : Nat.Prime 37436924173465382064496927309706940280582566047589691128543692276343541646128072870656123831886167261731471011173146078963295013 := by
    refine primeOfPoint (q:=154500283081980146504079019600728303941258732384095679092979365837103346009180334506874567560421166625710051409334061) (s:=242309744854)
      (21570907204614428263350257573673487168937303668015081937961264916837098680198403854439294371874910502990323928884182881670739828) (1679042370591215901702861154181570073553668165575826671495513206312420929845276894737815999521586270485771893003885366124183220) (6704101548323585948291341013001374915643780374448755008164548936672323933095715368636991123967904349368242493325448284281287525) (8783702409328840429692293565286698684275855992129728655226747894873723802761829724442059513856418483490176444875009867723977015)
      (37427340402259146470939753831794957932857767672729224043038072806350546126643766393998902950345235384465065955621850686967008082, 24621808800693382683721073403919831847747118032542883543749271918682846571051539291492943325968980003231920652934254476783044547, 16824675831376733362268977583072514446872788558746680710548040197418375199440285850809154810403617344587730535657960876331819567) (by decide +kernel) prime_154500283081980146504079019600728303941258732384095679092979365837103346009180334506874567560421166625710051409334061 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_1622179361360428470236716357256911429297923169408108906290926730028780915619009892887354476073764142918313704742671498400450187955711 : Nat.Prime 1622179361360428470236716357256911429297923169408108906290926730028780915619009892887354476073764142918313704742671498400450187955711 := by
    refine primeOfPoint (q:=37436924173465382064496927309706940280582566047589691128543692276343541646128072870656123831886167261731471011173146078963295013) (s:=43331)
      (1622179361360428470236716357256911429297923169408108906290926730028780915619009892887354476073764142918313704677669786418393092787711) (6378745995050415640528904257536000) (1527820970153965900663413585106061397218997346044643476218327431589305211347250871884793286256511184620629326086183948428115020393773) (6616650145888921288596407478207782282885489840018076328389218978127097851455849122165471126315224847966867389878052343282824755300)
      (1465052248411279211164161793804596515501300037979120451339940526650228261738331023885757724818707306977506060245165778136065010424647, 934215022556080199783496619103113433947624653759058488840798710684443730727633996248898962559922103082151325033309320906290135137749, 64605607125362834637093360601059891441658417658962243416019265486502984669447257449989723698726394807654628728274924252153010402766) (by decide +kernel) prime_37436924173465382064496927309706940280582566047589691128543692276343541646128072870656123831886167261731471011173146078963295013 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_110308196572509135976096712293469977192258775519751405627783017641973425514526777319568784121337868107556776113130299722374366270413171 : Nat.Prime 110308196572509135976096712293469977192258775519751405627783017641973425514526777319568784121337868107556776113130299722374366270413171 := by
    refine primeOfPoint (q:=1622179361360428470236716357256911429297923169408108906290926730028780915619009892887354476073764142918313704742671498400450187955711) (s:=68)
      (87634971115617800549063692203178326499228547409730393435428364213800333880165567775521965749420672413688710771260859550003700749592747) (88221272308493872780835763829657706245807756625201384722549989240340188027171162460060457591236127743248004186617270572425588961426451) (5683728487216403180507198909824600483686367659286527332026191621684911732853043124182731655528825265517159895755779310332258757040692) (51581814382472059452214343455608484507955038580006091268050842632474940684399282360712534399878726667416164691610091061038104748601361)
      (103419906648926510364526898537189596549613946879042638093591382998815438065608190159512245568050282091560231553925868825383754291341604, 66305657962569919119897990330492545016876568742626617883260549931452889183019627608597253769553928274943175356473764601860402215039523, 18004679556590941816411591520558721960932333345123427283291233545450852846293187984708332720706041755898362275265363818034664423214588) (by decide +kernel) prime_1622179361360428470236716357256911429297923169408108906290926730028780915619009892887354476073764142918313704742671498400450187955711 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_109209526934646944981774789039027016219423878115574681627730298786259378893828513829525853726172521618885877641305144994999139842766887474191 : Nat.Prime 109209526934646944981774789039027016219423878115574681627730298786259378893828513829525853726172521618885877641305144994999139842766887474191 := by
    refine primeOfPoint (q:=110308196572509135976096712293469977192258775519751405627783017641973425514526777319568784121337868107556776113130299722374366270413171) (s:=990040)
      (5649295981185304389015634386499053886265828724904281377461955152729135561435013442853275002970788240722129305566591367143510697526839275510) (24883271342075888061295225041218852534351287422771498333292646774403103711945354141386846417520595914755088300507185603311278400500051151997) (85518673879801782785088477817780057390880275930369141126208447088784153031784074286626264616899858416605335913785146766427160817904749833748) (50689899125929387950191570048562935405069039513269720460865001110619031142258695314303638670739130624566583080165923869014459837210864455115)
      (106520703006108388248775148110328611448788652516288366446954901174532074435412529330379789597519410731371698510252939624077332662727909085854, 33257608187511707613944250499809132983874003574443583402018710649924837718191407812798714619526845117681033226240452850968660116313211206537, 17189970674029999538058575013489508341966263988046605000390476018985669605863956476398448925308682825270029192619456686893495320694992875334) (by decide +kernel) prime_110308196572509135976096712293469977192258775519751405627783017641973425514526777319568784121337868107556776113130299722374366270413171 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_2865496793503380297430977364795447301721742692108581057681560510230437583372985113816658623476266336807417098521149470494005888974413579058263237971 : Nat.Prime 2865496793503380297430977364795447301721742692108581057681560510230437583372985113816658623476266336807417098521149470494005888974413579058263237971 := by
    refine primeOfPoint (q:=109209526934646944981774789039027016219423878115574681627730298786259378893828513829525853726172521618885877641305144994999139842766887474191) (s:=26238524)
      (941696170287530804938481852337832065848983033266360630038936635912838002030039033363016739440468059003023140895105487240627185002989672838077136617) (314491009022810017033435878322622599671070115599408853432053521767654148663721233655502730010281923041675827989611001931999148879884271881863694903) (769189683053446517262456307947346825212282038228247602449336267802969207526075970869659550147254419256525365603216478868435113298001121623161084118) (241563768358261206144025530377857325174070554527953054849917275020576595088301848301170585189417149447078018263884802634419458700729320869989097336)
      (269824125836952174852980301770291148929244330492283201017634990598076654594655158493272939372321111869939550577117969996080563336291461288297959474, 2245968037985774886227052053560173488690832017603914684942861381265146208709009545310894920940358063071986389645182486873489580394837196306620370670, 864391624457418842071577645772493454633612537629650747003058934008262511064667575820074205365468443846022521715521633962268539751704883173752424134) (by decide +kernel) prime_109209526934646944981774789039027016219423878115574681627730298786259378893828513829525853726172521618885877641305144994999139842766887474191 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_541578893972138876214454721946339540025409368808521819901814936433552703257133314911579178457456590079038376324318556461669492811678539210692592028187 : Nat.Prime 541578893972138876214454721946339540025409368808521819901814936433552703257133314911579178457456590079038376324318556461669492811678539210692592028187 := by
    refine primeOfPoint (q:=2865496793503380297430977364795447301721742692108581057681560510230437583372985113816658623476266336807417098521149470494005888974413579058263237971) (s:=189)
      (0) (62982867092123314512863723326945478043641889029057769133026393758136752347213765572845336912779967511345109937165203078654460676150340030362312516635) (110248785141739607529056772040422447548772580651667388978338259394688343195901941408120755588715592834592485533548940242710456481120780344678771043185) (6724782935272158974161945142109047544107497565599662035765764996020265878442474595806774911545506266125440701814210770588580275339049316298713576981)
      (430753045861077036256788565280861563932351039355303346870269538700709299727737497939495446953239142428914081648419777701493745638798488223617665281068, 383426201213034836000780355999149709479822396960175656960381950324729128903995739450361105951427684404502644557224069228999091436966747684701235901567, 243337898632694514684651835322916960583653453408888042513315276343220513183735152967987082809125987591700227258820105281074435923451251732710287730111) (by decide +kernel) prime_2865496793503380297430977364795447301721742692108581057681560510230437583372985113816658623476266336807417098521149470494005888974413579058263237971 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_12958658672707004937386003930921077554506208705005866453632756629401387848810039194693878370055847478899814830954024865713691856156839473653839940339571513339873 : Nat.Prime 12958658672707004937386003930921077554506208705005866453632756629401387848810039194693878370055847478899814830954024865713691856156839473653839940339571513339873 := by
    refine primeOfPoint (q:=541578893972138876214454721946339540025409368808521819901814936433552703257133314911579178457456590079038376324318556461669492811678539210692592028187) (s:=23927554816)
      (12958658672707004937386003930921077554506208705005866453632756629401387848810039194693878370055847478899814830954024865713691856156839473653839940339571362811873) (629407744000) (12181180877559445301263042203886205942591307068757618876751347492398346042695284821857754712499571408535625316501444477375888872323709939860131508465958380439096) (5514348935530294999377945377381739380018685233715023991453984398224108118179753834547679787361176346488558970249272375586852045719139277359121722091009123135750)
      (9475613004799886271449684915098466033386176069019746916145524754457017468633859975872257588337716879596539076307221164816978246437357010235954135516569150899404, 7948870449620528169221239029158022768359210614200367797422027211191780558990777597634958687862942078396971647464882628902945378800825355482591368905888273116952, 2301844503319466139384842175624933072995035244620679025242614255454641897412854749718352334059772257515670172062244594756529701479663432542880158027394539342514) (by decide +kernel) prime_541578893972138876214454721946339540025409368808521819901814936433552703257133314911579178457456590079038376324318556461669492811678539210692592028187 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_258601942821188501263075166179142619070443985914191965473512547043047114398437388555836686516770928482056184539079960033952483865139619823187265468703729767767315858981 : Nat.Prime 258601942821188501263075166179142619070443985914191965473512547043047114398437388555836686516770928482056184539079960033952483865139619823187265468703729767767315858981 := by
    refine primeOfPoint (q:=12958658672707004937386003930921077554506208705005866453632756629401387848810039194693878370055847478899814830954024865713691856156839473653839940339571513339873) (s:=19955919)
      (258601942821188501263075166179142619070443985914191965473512547043047114398437388555836686516770928482056184539079960033952483865139619823187265468703729767763924764197) (258601942821188501263075166179142619070443985914191965473512547043047114398437388555836686516770928482056184539079960033952483865139619823187265468703729689781178746405) (220290577888941229715853193106394872567295955391290689350203453852038136557230291611790351631941176052446435342141700102175633213119218776076043700736490641982445174579) (25061580053374059133047337543192747435536587628345506559910119493454030930166321052262237805677368520244175797234484288179591309541295861307852301611933194081388424762)
      (90375820402457086491740889511115906721285919923227714210013975929050093333561448930954713608318180991187038935530696685175076714573399779883998984286466373474152623365, 206219285676703846789875414453024539208807480873443635357036204915152371573291058372482356303218886735264790589566558944349556317311061889658401425870339197882073450956, 17298292240288160099034043398962708155039084481460108681195010848704885738711328029130165081978228425498279170733861088132981143158072587087319117161331834536116992336) (by decide +kernel) prime_12958658672707004937386003930921077554506208705005866453632756629401387848810039194693878370055847478899814830954024865713691856156839473653839940339571513339873 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel

  have prime_58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617 : Nat.Prime 58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617 := by
    refine primeOfPoint (q:=258601942821188501263075166179142619070443985914191965473512547043047114398437388555836686516770928482056184539079960033952483865139619823187265468703729767767315858981) (s:=224362944)
      (31390501565539025407200570178226740111302189460661388008984160007209685648473746937268723626904519556964352578758991352776324706612843831801278789305052478870311038541554574176) (55682209800742705452352384263697321163309278302079191515821512843583411219568752564264178149791669528037477411657950180938861408621265587859814545193556995631258678918917603642) (16773482225850575652590179640402248843692598213022823109708076986500771773322442125130405910333312120586931120850718029911426760356465957404135694788799448426877029072731621343) (10574328096894302651262289586516527555147967199337656405616409554955758126052089732769463492901381202735361165099930951045473276500961418790790321275942799663729812247785776708)
      (40984314048398251681274008198044680335475490082518010531519816632626281934570453554095674820996660862721802382515485335512719343627401065521248964470698545072721354136388098552, 31428150697785617682980483900430857015733240478559814346711963343793315767295576302064547421305413764951574906928825983951247381597574089242851418579558435889697529794341631, 34313447708855078080256457843859888249861279804021765322808572224041890265804184759961369825421024839797442904646379206386587512598455411178351114007740722299748655295517940264) (by decide +kernel) prime_258601942821188501263075166179142619070443985914191965473512547043047114398437388555836686516770928482056184539079960033952483865139619823187265468703729767767315858981 ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  exact ⟨prime_38365037847942565047810456349154716321803926694057262206374221556797397218778242866609302970439995466570367810318334113014603361545400456535426784304363904648485449091988246583,prime_58020693215481517722331262777241669410515356066802640754783629075516545317138201496059436956494785420255856965280024547853305278652844916424762135374579066565480258302670183617⟩

end EllipticPrimeCertificate

theorem OMA.solution : OMA.R_oeis_a054767_R1_H2_R1_H2_R1.H2 :=
  EllipticPrimeCertificate.verifiedPrimes
