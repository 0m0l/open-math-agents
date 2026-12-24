-- Credit: @longvvy
import OMAReductions.R_wpc_lang_trotter_conjecture_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.Basic
section S_A
private abbrev WCr:=WeierstrassCurve
private abbrev AgC (K:Type*) [Field K]:=AlgebraicClosure K
private abbrev DVR (R:Type*) [CommRing R] [IsDomain R]:=IsDiscreteValuationRing R
private abbrev H1s (R:Type*) [CommRing R] [IsDomain R]:=IsDedekindDomain.HeightOneSpectrum R
private abbrev aMp (R S:Type*) [CommSemiring R] [Semiring S] [Algebra R S]:=algebraMap R S
open IsLocalization.AtPrime renaming isDiscreteValuationRing_of_dedekind_domain → lDV, equivQuotMaximalIdeal_apply_mk → eQa, to_map_mem_maximal_iff → tMM, equivQuotMaximalIdeal → eQM, map_eq_maximalIdeal → mEm
open WeierstrassCurve.Affine.CoordinateRing renaming quotientXYIdealEquiv → qXY, XClass → cXX, mk → cMk
open IsFractionRing renaming isFractionRing_of_isDomain_of_isLocalization → iFR, div_surjective → dSj, injective → fIj
open IsDiscreteValuationRing renaming irreducible_iff_uniformizer → iIu, eq_unit_mul_pow_irreducible → eUm, exists_irreducible → eIr
open WeierstrassCurve.Affine renaming equation_iff_nonsingular → eNs, CoordinateRing → WCR, slope_of_X_ne → sXn, equation_iff → eIf, negAddY → nAY, Point → WPt, negY → nYY, addY → aYY, addX → aXX
open WeierstrassCurve.Affine.Point renaming some → pSm, map → pMp
open Polynomial renaming C_mul_X_pow_eq_monomial → pCm, degree_eq_natDegree → pDe, induction_on' → pIo, natDegree → pNd, map_mul → pmM, aeval_C → pAC, map_C → pmC, aeval → pAe, eval → pEv, X → pXX, C → pCC
open IsLocalRing renaming residue_eq_zero_iff → rEz, maximalIdeal → mId, ResidueField → rFd, residue → rSd
open IntermediateField renaming subset_adjoin → iSa, adjoin → iAd
open IsScalarTower renaming of_algebraMap_eq → sOe, algebraMap_apply → sAp
open Ideal.Quotient renaming eq_zero_iff_mem → qZr, mk_surjective → qSj, mk → qMk
open WithZero renaming ne_zero_iff_exists → wNz, coe_injective → wCi, coe_unzero → wCu, coe_lt_coe → wLt, coe_le_coe → wLe, unzero → wUz
open WeierstrassCurve renaming baseChange → wBc, map_a₆ → ma6, map_a₄ → ma4, map_a₃ → ma3, map_a₂ → ma2, map_a₁ → ma1
open MulSemiringAction renaming toAlgHom → mAH
open Ideal renaming eq_top_of_isUnit_mem → iEt, mem_span_singleton → iMs, subset_span → iSs, mem_comap → iMc, span → iSp
open Finsupp renaming sum_single_index → fSs
open FractionalIdeal renaming count → fIc
open Multiplicative renaming toAdd → mTa, ofAdd → mOa
open Matrix renaming cons_val_zero → mCz, cons_val_one → mCo
open Localization renaming AtPrime → lAt
open Function renaming Surjective → fSu, Injective → fIn
open Subalgebra renaming coe_mul → sCm, coe_add → sCa
open RingHom renaming comp_apply → rCa
open Set renaming mem_singleton → sMs
open AlgHom renaming comp_apply → aCa
open Algebra renaming smul_def → aSd
open IsDedekindDomain.HeightOneSpectrum renaming valuation_of_algebraMap → vOA
section S_Part1_Height
open Polynomial MvPolynomial
namespace HeliumLT.Height
section AddSubMapIdentity
variable {K:Type*} [Field K] (W:WCr K)
private lemma b9 (v:Fin 3→K) :
  (fun i=>(W.addSubMap i).eval v) =
   ![v 0^2-W.b₄*v 0*v 2-W.b₆*v 1*v 2-W.b₈*v 2^2,2*v 1*v 0+W.b₂*v 0*v 2+W.b₄*v 1*v 2+W.b₆*v 2^2,v 1^2-4*v 0*v 2]:=by
 ext i
 fin_cases i <;> simp [WeierstrassCurve.addSubMap]
private lemma bv (v:Fin 3→K) (i:Fin 3) :
  (W.addSubMap i).eval v =
   (![v 0^2-W.b₄*v 0*v 2-W.b₆*v 1*v 2-W.b₈*v 2^2,
    2*v 1*v 0+W.b₂*v 0*v 2+W.b₄*v 1*v 2+W.b₆*v 2^2,
    v 1^2-4*v 0*v 2]:Fin 3→K) i :=
 congrFun (b9 W v) i
variable [DecidableEq K] [W.IsElliptic]
private lemma e4 {x y:K} (h:W.toAffine.Nonsingular x y)
  (hy:y≠W.toAffine.negY x y) :
  let x2:=W.toAffine.addX x x (W.toAffine.slope x x y y);let ψ2sq:=(2*y+W.a₁*x+W.a₃)^2
  ψ2sq≠0 ∧
  (4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆=ψ2sq) ∧
  (x^4-W.b₄*x^2-2*W.b₆*x-W.b₈=x2*ψ2sq):=by
 have heq:y^2+W.a₁*x*y+W.a₃*y=x^3+W.a₂*x^2+W.a₄*x+W.a₆:=by
  have:=(W.toAffine.equation_iff x y).mp h.1
  linear_combination this
 have hne:2*y+W.a₁*x+W.a₃≠0:=by
  intro hh
  apply hy
  rw [nYY]
  linear_combination hh
 have hψ:4*x^3+W.b₂*x^2+2*W.b₄*x+W.b₆=(2*y+W.a₁*x+W.a₃)^2:=by
  simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
  linear_combination -4*heq
 refine ⟨pow_ne_zero 2 hne,hψ,?_⟩
 have hslope:W.toAffine.slope x x y y =
   (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)/(2*y+W.a₁*x+W.a₃):=by
  rw [W.toAffine.slope_of_Y_ne rfl hy]
  congr 1
  rw [nYY];ring
 rw [aXX,hslope];simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈];set N:=3*x^2+2*W.a₂*x+W.a₄-W.a₁*y;set D:=2*y+W.a₁*x+W.a₃
 have hcalc:(N/D)^2*D^2=N^2:=by rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 hne)]
 have hcalc2:W.a₁*(N/D)*D^2=W.a₁*N*D:=by
  field_simp [hne]
 rw [show ((N/D)^2+W.a₁*(N/D)-W.a₂-x - x)*D^2 =
   N^2+W.a₁*N*D-(W.a₂+2*x)*D^2 by
  linear_combination hcalc+hcalc2]
 dsimp only [N,D]
 linear_combination (W.a₁^2+4*W.a₂+8*x)*heq
private lemma dq {x₁ y₁ x₂ y₂:K}
  (h₁:W.toAffine.Nonsingular x₁ y₁) (h₂:W.toAffine.Nonsingular x₂ y₂)
  (hx:x₁≠x₂) :
  let x_add:=W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂);let x_sub:=W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂));let s:=x₁*x₂;let t:=x₁+x₂;let d:=(x₁-x₂)^2
  d≠0 ∧
  (t^2-4*s=d) ∧
  (2*t*s+W.b₂*s+W.b₄*t+W.b₆=(x_add+x_sub)*d) ∧
  (s^2-W.b₄*s-W.b₆*t-W.b₈=(x_add*x_sub)*d):=by
 have heq₁:y₁^2+W.a₁*x₁*y₁+W.a₃*y₁ =
   x₁^3+W.a₂*x₁^2+W.a₄*x₁+W.a₆:=by
  have:=(W.toAffine.equation_iff x₁ y₁).mp h₁.1
  linear_combination this
 have heq₂:y₂^2+W.a₁*x₂*y₂+W.a₃*y₂ =
   x₂^3+W.a₂*x₂^2+W.a₄*x₂+W.a₆:=by
  have:=(W.toAffine.equation_iff x₂ y₂).mp h₂.1
  linear_combination this
 have hne:x₁-x₂≠0:=sub_ne_zero.mpr hx;have hs1:W.toAffine.slope x₁ x₂ y₁ y₂=(y₁-y₂)/(x₁-x₂):=W.toAffine.slope_of_X_ne hx
 have hs2:W.toAffine.slope x₁ x₂ y₁ (W.toAffine.negY x₂ y₂) =
   (y₁-W.toAffine.negY x₂ y₂)/(x₁-x₂):=W.toAffine.slope_of_X_ne hx
 refine ⟨pow_ne_zero 2 hne,by ring,?_,?_⟩
 ·
  rw [aXX,aXX,hs1,hs2,nYY];simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆];field_simp [hne]
  linear_combination -2*heq₁-2*heq₂
 ·
  rw [aXX,aXX,hs1,hs2,nYY];simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈];set N1:=y₁-y₂;set N2:=y₁+y₂+W.a₁*x₂+W.a₃;set d:=x₁-x₂
  have h0:((N1/d)^2+W.a₁*(N1/d)-W.a₂-x₁-x₂)*d^2 =
    N1^2+W.a₁*N1*d-(W.a₂+x₁+x₂)*d^2:=by
   field_simp [hne]; ring
  have hcalc2:((N2/d)^2+W.a₁*(N2/d)-W.a₂-x₁-x₂)*d^2 =
    N2^2+W.a₁*N2*d-(W.a₂+x₁+x₂)*d^2:=by
   field_simp [hne]; ring
  have hN2:y₁-(-y₂-W.a₁*x₂-W.a₃)=N2:=by dsimp only [N2]; ring
  rw [hN2];apply mul_right_cancel₀ (pow_ne_zero 2 hne)
  rw [show (((N1/d)^2+W.a₁*(N1/d)-W.a₂-x₁-x₂) *
     ((N2/d)^2+W.a₁*(N2/d)-W.a₂-x₁-x₂)*d^2)*d^2 =
    (((N1/d)^2+W.a₁*(N1/d)-W.a₂-x₁-x₂)*d^2) *
    (((N2/d)^2+W.a₁*(N2/d)-W.a₂-x₁-x₂)*d^2) by ring,
   h0,hcalc2]
  dsimp only [N1,N2,d]
  linear_combination
   -(W.a₁^2*x₁*x₂-W.a₁^2*x₂^2+W.a₁*W.a₃*x₁-W.a₁*W.a₃*x₂ +
    W.a₁*x₁*y₁-2*W.a₁*x₂*y₂-W.a₂*x₁^2+4*W.a₂*x₁*x₂ -
    2*W.a₂*x₂^2+W.a₃*y₁-2*W.a₃*y₂+W.a₄*x₁+W.a₆ -
    x₁^3+2*x₁^2*x₂+2*x₁*x₂^2-2*x₂^3+y₁^2-2*y₂^2)*heq₁ -
   (-W.a₁^2*x₁^2+W.a₁^2*x₁*x₂-W.a₁*W.a₃*x₁+W.a₁*W.a₃*x₂ +
    W.a₁*x₂*y₂-4*W.a₂*x₁^2+4*W.a₂*x₁*x₂-W.a₂*x₂^2 +
    W.a₃*y₂-2*W.a₄*x₁+W.a₄*x₂-W.a₆ -
    4*x₁^3+2*x₁^2*x₂+2*x₁*x₂^2-x₂^3+y₂^2)*heq₂
theorem dr (P Q:W.toAffine.Point) :
  ∃ c:K,c≠0∧∀ i:Fin 3,
   (W.addSubMap i).eval (P.sym2x Q)=c*((P+Q).sym2x (P-Q) i):=by
 cases P with
 | zero =>
  refine ⟨1,one_ne_zero,fun i=>?_⟩
  rw [← WPt.zero_def,zero_add,zero_sub,WPt.sym2x_neg_right]
  cases Q with
  | zero =>
   rw [← WPt.zero_def,WPt.sym2x_zero_zero,bv]
   fin_cases i <;> simp
  | some x y h =>
   rw [WPt.sym2x_zero_some,WPt.sym2x_some_some,bv]
   fin_cases i <;> simp [sq,mul_comm] <;> ring
 | some x₁ y₁ h₁ =>
  cases Q with
  | zero =>
   refine ⟨1,one_ne_zero,fun i=>?_⟩
   rw [← WPt.zero_def,add_zero,sub_zero,WPt.sym2x_some_zero,WPt.sym2x_some_some,bv]
   fin_cases i <;> simp [sq,mul_comm] <;> ring
  | some x₂ y₂ h₂ =>
   by_cases hx:x₁=x₂
   ·
    subst hx;have hY:=WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl
    have h0:∀ (hy2:y₁=W.toAffine.negY x₁ y₁),
      ∃ c:K,c≠0∧∀ i:Fin 3,
       (W.addSubMap i).eval ![x₁*x₁,x₁+x₁,1]=c*(![1,0,0]:Fin 3→K) i:=by
     intro hy2
     have hψ0:2*y₁+W.a₁*x₁+W.a₃=0:=by
      rw [nYY] at hy2; linear_combination hy2
     have heq:y₁^2+W.a₁*x₁*y₁+W.a₃*y₁ =
       x₁^3+W.a₂*x₁^2+W.a₄*x₁+W.a₆:=by
      have:=(W.toAffine.equation_iff x₁ y₁).mp h₁.1; linear_combination this
     have ht0:2*(x₁+x₁)*(x₁*x₁)+W.b₂*(x₁*x₁)+W.b₄*(x₁+x₁)+W.b₆ =
       0:=by
      simp only [WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
      linear_combination -4*heq+(2*y₁+W.a₁*x₁+W.a₃)*hψ0
     have hne:=WeierstrassCurve.addSubMap_ne_zero W
      (WPt.sym2x_ne_zero
       (pSm x₁ y₁ h₁)
       (pSm x₁ y₁ h₁))
     have hs_ne:(x₁*x₁)^2-W.b₄*(x₁*x₁)-W.b₆*(x₁+x₁)-W.b₈≠0:=by
      intro hs0; apply hne
      rw [WPt.sym2x_some_some,b9]
      ext i; fin_cases i
      · simpa using hs0
      · simpa using ht0
      · simp; ring
     refine ⟨(x₁*x₁)^2-W.b₄*(x₁*x₁)-W.b₆*(x₁+x₁)-W.b₈,hs_ne,fun i=>?_⟩
     rw [bv]
     fin_cases i
     · simp
     · simpa using ht0
     · simp; ring
    have h1:∀ (hy2:y₁≠W.toAffine.negY x₁ y₁),
      ∃ c:K,c≠0∧∀ i:Fin 3,
       (W.addSubMap i).eval ![x₁*x₁,x₁+x₁,1] =
        c*(![W.toAffine.addX x₁ x₁ (W.toAffine.slope x₁ x₁ y₁ y₁),1,0]:Fin 3→K) i:=by
     intro hy2
     obtain ⟨hψne,hψ,hs_eq⟩:=e4 W h₁ hy2
     refine ⟨(2*y₁+W.a₁*x₁+W.a₃)^2,hψne,fun i=>?_⟩
     rw [bv]
     fin_cases i
     ·
      simp only [Fin.zero_eta,Fin.isValue,mCz,mCo,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
      linear_combination hs_eq
     ·
      simp only [Fin.mk_one,Fin.isValue,mCz,mCo,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,mul_one]
      linear_combination hψ
     ·
      simp only [Fin.reduceFinMk,Fin.isValue,mCz,mCo,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,mul_zero];ring
    rcases hY with rfl|hyneg
    ·
     by_cases hy2:y₁=W.toAffine.negY x₁ y₁
     ·
      rw [WPt.add_of_Y_eq rfl hy2,sub_self,WPt.sym2x_zero_zero,WPt.sym2x_some_some];exact h0 hy2
     ·
      rw [WPt.add_self_of_Y_ne (h₁:=h₁) hy2,sub_self,WPt.sym2x_some_zero,WPt.sym2x_some_some];exact h1 hy2
    ·
     have hQ:pSm x₁ y₂ h₂ =
       -pSm x₁ y₁ h₁:=by
      rw [WPt.neg_some,pSm.injEq]
      refine ⟨rfl,?_⟩
      rw [nYY] at hyneg ⊢
      linear_combination hyneg
     by_cases hy2:y₁=W.toAffine.negY x₁ y₁
     ·
      have h2:pSm x₁ y₂ h₂ =
        pSm x₁ y₁ h₁:=by
       rw [hQ,WPt.neg_some]; congr 1; exact hy2.symm
      rw [h2,WPt.add_of_Y_eq rfl hy2,sub_self,WPt.sym2x_zero_zero,WPt.sym2x_some_some];exact h0 hy2
     ·
      rw [hQ,add_neg_cancel,sub_neg_eq_add,WPt.add_self_of_Y_ne (h₁:=h₁) hy2,WPt.sym2x_zero_some,WPt.sym2x_neg_right,WPt.sym2x_some_some];exact h1 hy2
   ·
    obtain ⟨hdne,hu,ht,hs⟩:=dq W h₁ h₂ hx
    have hadd:=WPt.add_of_X_ne (h₁:=h₁) (h₂:=h₂) hx
    have hsub:pSm x₁ y₁ h₁ -
      pSm x₂ y₂ h₂ =
      pSm _ _
       (W.toAffine.nonsingular_add h₁ ((W.toAffine.nonsingular_neg x₂ y₂).mpr h₂)
        (fun hh=>hx hh.1)):=by
     rw [sub_eq_add_neg,WPt.neg_some];exact WPt.add_of_X_ne hx
    rw [hadd,hsub,WPt.sym2x_some_some,WPt.sym2x_some_some]
    refine ⟨(x₁-x₂)^2,hdne,fun i=>?_⟩
    rw [bv]
    fin_cases i
    ·
     simp only [Fin.zero_eta,Fin.isValue,mCz,mCo,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
     linear_combination hs
    ·
     simp only [Fin.mk_one,Fin.isValue,mCz,mCo,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]
     linear_combination ht
    ·
     simp only [Fin.reduceFinMk,Fin.isValue,mCz,mCo,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,mul_one]
     linear_combination hu
end AddSubMapIdentity
section PolyVecHeight
variable {F:Type*} [Field F]
noncomputable def fn {n:ℕ} (v:Fin n→F[X]):ℕ :=
 Finset.univ.sup (fun i=>(v i).natDegree)
def e5 {n:ℕ} (v:Fin n→F[X]):Prop :=
 ∀ q:F[X],Irreducible q→¬ ∀ i:Fin n,q∣v i
lemma a6 {n:ℕ} (v:Fin n→F[X]) (i:Fin n) :
  (v i).natDegree≤fn v :=
 Finset.le_sup (f:=fun j=>(v j).natDegree) (Finset.mem_univ i)
lemma cz {n:ℕ} (v:Fin n→F[X]) (d:ℕ) :
  fn v≤d↔∀ i:Fin n,(v i).natDegree≤d :=
 Finset.sup_le_iff.trans (by simp)
lemma cn {n:ℕ} {c:F} (hc:c≠0) (v:Fin n→F[X]) :
  fn (fun i=>pCC c*v i)=fn v:=by
 simp only [fn]
 congr 1; ext i
 exact natDegree_C_mul hc
lemma a7 {a b:F[X]} (h:IsCoprime a b) :
  e5 ![a,b]:=by
 intro q hq hdvd
 obtain ⟨u,v,huv⟩:=h
 have h1:q∣u*a:=dvd_mul_of_dvd_right (hdvd 0) u;have h2:q∣v*b:=dvd_mul_of_dvd_right (hdvd 1) v;exact hq.not_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add h1 h2))
lemma ca {a b:F[X]} (h:a≠0∨b≠0) :
  ∃ (a' b' g:F[X]),g≠0∧IsCoprime a' b'∧a=g*a'∧b=g*b':=by
 classical
 let g:=EuclideanDomain.gcd a b
 have hg:g≠0:=by
  intro hg0
  rw [EuclideanDomain.gcd_eq_zero_iff] at hg0
  rcases h with ha|hb
  · exact ha hg0.1
  · exact hb hg0.2
 obtain ⟨a',ha'⟩:=EuclideanDomain.gcd_dvd_left a b
 obtain ⟨b',hb'⟩:=EuclideanDomain.gcd_dvd_right a b
 refine ⟨a',b',g,hg,?_,ha',hb'⟩
 have h0:=EuclideanDomain.gcd_eq_gcd_ab a b
 refine ⟨EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
 apply mul_left_cancel₀ hg
 calc
  g*(EuclideanDomain.gcdA a b*a'+EuclideanDomain.gcdB a b*b')
   = (g*a')*EuclideanDomain.gcdA a b+(g*b')*EuclideanDomain.gcdB a b:=by ring
  _ = a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by rw [← ha',← hb']
  _ = g:=h0.symm
  _ = g*1:=(mul_one g).symm
lemma ai {p:MvPolynomial (Fin 3) F} {d:ℕ}
  (hp:p.IsHomogeneous d) (v:Fin 3→F[X]) :
  (MvPolynomial.eval₂ (pCC:F →+* F[X]) v p).natDegree≤d*fn v:=by
 rw [MvPolynomial.eval₂_eq']
 refine (Polynomial.natDegree_sum_le _ _).trans ?_
 rw [Finset.fold_max_le]
 refine ⟨Nat.zero_le _,fun s hs=>?_⟩
 have hcoeff:p.coeff s≠0:=MvPolynomial.mem_support_iff.mp hs
 have hdeg:s.sum (fun _ e=>e)=d:=by
  simpa [Finsupp.weight_apply,Finsupp.sum] using hp hcoeff
 calc
  (pCC (p.coeff s)*∏ i:Fin 3,v i^s i).natDegree
   ≤ (∏ i:Fin 3,v i^s i).natDegree:=Polynomial.natDegree_C_mul_le _ _
  _≤∑ i:Fin 3,(v i^s i).natDegree:=Polynomial.natDegree_prod_le _ _
  _≤∑ i:Fin 3,s i*(v i).natDegree :=
    Finset.sum_le_sum fun i _=>Polynomial.natDegree_pow_le
  _≤∑ i:Fin 3,s i*fn v :=
    Finset.sum_le_sum fun i _=>Nat.mul_le_mul_left _ (a6 v i)
  _ = (∑ i:Fin 3,s i)*fn v:=(Finset.sum_mul _ _ _).symm
  _ = d*fn v:=by
    congr 1
    simpa [Finsupp.sum_fintype] using hdeg
private lemma d9 (W:WCr F) (k:Fin 3) :
  (W.map (pCC:F →+* F[X])).addSubMap k =
   MvPolynomial.map (pCC:F →+* F[X]) (W.addSubMap k):=by
 fin_cases k <;> simp [WeierstrassCurve.addSubMap,MvPolynomial.map_C,WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₄,WeierstrassCurve.map_b₆,WeierstrassCurve.map_b₈,map_ofNat]
private lemma co (W:WCr F) (ij:Fin 3 × Fin 3) :
  (W.map (pCC:F →+* F[X])).addSubMapCoeff ij =
   MvPolynomial.map (pCC:F →+* F[X]) (W.addSubMapCoeff ij):=by
 have hb₂:(W.map pCC).b₂=pCC W.b₂:=W.map_b₂ _;have hb₄:(W.map pCC).b₄=pCC W.b₄:=W.map_b₄ _;have hb₆:(W.map pCC).b₆=pCC W.b₆:=W.map_b₆ _;have hb₈:(W.map pCC).b₈=pCC W.b₈:=W.map_b₈ _
 have h0:∀ c:F,MvPolynomial.map (σ:=Fin 3) (pCC:F →+* F[X])
   (MvPolynomial.C c)=MvPolynomial.C (pCC c):=fun _=>MvPolynomial.map_C _ _
 have h1:∀ i:Fin 3,MvPolynomial.map (σ:=Fin 3) (pCC:F →+* F[X])
   (MvPolynomial.X i)=MvPolynomial.X i:=fun _=>MvPolynomial.map_X _ _
 simp only [WeierstrassCurve.addSubMapCoeff]
 fin_cases ij <;>
  simp only [Nat.succ_eq_add_one,Nat.reduceAdd,Fin.isValue,Function.uncurry_apply_pair,Matrix.cons_val',mCz,Matrix.cons_val_fin_one,Fin.mk_one,mCo,Fin.reduceFinMk,Matrix.cons_val,Fin.zero_eta,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,hb₂,hb₄,hb₆,hb₈,h0,h1]
theorem bw (W:WCr F) [W.IsElliptic] (v:Fin 3→F[X]) :
  let out:Fin 3→F[X] :=
   fun i=>MvPolynomial.eval₂ (pCC:F →+* F[X]) v (W.addSubMap i)
  fn out=2*fn v∧(e5 v→e5 out):=by
 intro out
 have h0:(W.map (pCC:F →+* F[X])).IsElliptic:=by
  rw [WeierstrassCurve.isElliptic_iff,WeierstrassCurve.map_Δ];exact W.Δ'.isUnit.map pCC
 letI:=h0
 have hΔinv:(↑(W.map (pCC:F →+* F[X])).Δ'⁻¹:F[X])=pCC (↑W.Δ'⁻¹:F):=by
  apply mul_left_cancel₀ (show (W.map (pCC:F →+* F[X])).Δ≠0 by
   rw [WeierstrassCurve.map_Δ]; exact Polynomial.C_ne_zero.mpr W.Δ'.ne_zero)
  have h1:(W.map (pCC:F →+* F[X])).Δ *
    (↑(W.map (pCC:F →+* F[X])).Δ'⁻¹:F[X])=1 :=
   Units.mul_inv (W.map (pCC:F →+* F[X])).Δ'
  have h2:(W.map (pCC:F →+* F[X])).Δ*pCC (↑W.Δ'⁻¹:F)=1:=by
   rw [WeierstrassCurve.map_Δ,← map_mul];simpa using congrArg pCC (Units.mul_inv W.Δ')
  exact h1.trans h2.symm
 have h3:∀ i:Fin 3,
   ∑ j:Fin 3,
    (pCC (↑W.Δ'⁻¹:F) *
     MvPolynomial.eval₂ (pCC:F →+* F[X]) v (W.addSubMapCoeff (i,j))) *
    out j=v i^4:=by
  intro i
  have hbase:=(W.map (pCC:F →+* F[X])).addSubMapCoeff_condition v i;rw [← hbase]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [hΔinv,d9 W j,co W (i,j)];simp only [MvPolynomial.eval_mul,MvPolynomial.eval_C,MvPolynomial.eval_map,out]
 have hle:fn out≤2*fn v:=by
  rw [cz]; intro i;exact ai (W.isHomogeneous_addSubMap i) v
 have hge:2*fn v≤fn out:=by
  have h4:4*fn v≤2*fn v+fn out:=by
   have hi:∀ i:Fin 3,4*(v i).natDegree≤2*fn v+fn out:=by
    intro i
    rw [← Polynomial.natDegree_pow (v i) 4,← h3 i]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _,fun j _=>?_⟩
    calc
     ((pCC (↑W.Δ'⁻¹:F) *
        MvPolynomial.eval₂ (pCC:F →+* F[X]) v (W.addSubMapCoeff (i,j))) *
        out j).natDegree
      ≤ (pCC (↑W.Δ'⁻¹:F) *
        MvPolynomial.eval₂ (pCC:F →+* F[X]) v (W.addSubMapCoeff (i,j))).natDegree +
       (out j).natDegree:=Polynomial.natDegree_mul_le
     _≤(MvPolynomial.eval₂ (pCC:F →+* F[X]) v (W.addSubMapCoeff (i,j))).natDegree +
       (out j).natDegree:=Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
     _≤2*fn v+fn out :=
       add_le_add
        (ai (W.isHomogeneous_addSubMapCoeff (i,j)) v)
        (a6 out j)
   obtain ⟨k,_,hk⟩:=Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i=>(v i).natDegree)
   have hkeq:(v k).natDegree=fn v:=hk.symm
   calc
    4*fn v=4*(v k).natDegree:=by rw [hkeq]
    _≤2*fn v+fn out:=hi k
  omega
 refine ⟨le_antisymm hle hge,fun hprim q hq hdvd=>hprim q hq fun i=>?_⟩
 have hq4:q∣v i^4:=by
  rw [← h3 i]
  exact Finset.dvd_sum fun j _=>dvd_mul_of_dvd_right (hdvd j) _
 exact hq.prime.dvd_of_dvd_pow hq4
theorem a8 {a₁ b₁ a₂ b₂:F[X]}
  (h1:IsCoprime a₁ b₁) (h2:IsCoprime a₂ b₂) :
  let v:Fin 3→F[X]:=![a₁*a₂,a₁*b₂+b₁*a₂,b₁*b₂]
  e5 v∧fn v=max a₁.natDegree b₁.natDegree+max a₂.natDegree b₂.natDegree:=by
 intro v
 have hprim:e5 v:=by
  intro q hq hdvd
  have h0:q∣a₁*a₂:=hdvd 0;have h1':q∣a₁*b₂+b₁*a₂:=hdvd 1;have h2':q∣b₁*b₂:=hdvd 2
  rcases hq.prime.dvd_or_dvd h0 with ha1|ha2
  ·
   have h9:¬ q∣b₁:=fun hb1=>a7 h1 q hq (by
    intro i; fin_cases i <;> assumption)
   have hb2:q∣b₂:=(hq.prime.dvd_or_dvd h2').resolve_left h9
   exact a7 h2 q hq (by
    intro i; fin_cases i
    ·
     have:q∣b₁*a₂:=by
      have:=dvd_sub h1' (dvd_mul_of_dvd_left ha1 b₂)
      simpa using this
     exact (hq.prime.dvd_or_dvd this).resolve_left h9
    · exact hb2)
  ·
   have ha:¬ q∣b₂:=fun hb2=>a7 h2 q hq (by
    intro i; fin_cases i <;> assumption)
   have hb1:q∣b₁:=(hq.prime.dvd_or_dvd h2').resolve_right ha
   exact a7 h1 q hq (by
    intro i; fin_cases i
    ·
     have:q∣a₁*b₂:=by
      have:=dvd_sub h1' (dvd_mul_of_dvd_right ha2 b₁)
      simpa using this
     exact (hq.prime.dvd_or_dvd this).resolve_right ha
    · exact hb1)
 have hdeg:fn v=max a₁.natDegree b₁.natDegree+max a₂.natDegree b₂.natDegree:=by
  apply le_antisymm
  ·
   rw [cz]; intro i
   fin_cases i
   · exact Polynomial.natDegree_mul_le.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
   ·
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
    · exact Polynomial.natDegree_mul_le.trans (add_le_add (le_max_right _ _) (le_max_left _ _))
   · exact Polynomial.natDegree_mul_le.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  ·
   have hb:a₁≠0∨b₁≠0:=by
    by_contra h; push Not at h
    obtain ⟨u,w,huw⟩:=h1; simp [h.1,h.2] at huw
   have hc:a₂≠0∨b₂≠0:=by
    by_contra h; push Not at h
    obtain ⟨u,w,huw⟩:=h2; simp [h.1,h.2] at huw
   have h5:(a₁*a₂).natDegree≤fn v:=a6 v 0;have h6:(a₁*b₂+b₁*a₂).natDegree≤fn v:=a6 v 1;have h7:(b₁*b₂).natDegree≤fn v:=a6 v 2
   have h4:∀ (x y z w:F[X]),(x≠0∨y≠0)→(z≠0∨w≠0) →
     x.degree≥y.degree→z.degree≥w.degree →
     max x.natDegree y.natDegree+max z.natDegree w.natDegree≤(x*z).natDegree:=by
    intro x y z w hxy hzw h1' h2'
    have hx:x≠0:=by
     intro hx0; subst hx0
     rcases hxy with h|hy; · exact h rfl
     exact hy (Polynomial.degree_eq_bot.mp (le_bot_iff.mp (by simpa using h1')))
    have hz:z≠0:=by
     intro hz0; subst hz0
     rcases hzw with h|hw; · exact h rfl
     exact hw (Polynomial.degree_eq_bot.mp (le_bot_iff.mp (by simpa using h2')))
    rw [max_eq_left (Polynomial.natDegree_le_natDegree h1'),max_eq_left (Polynomial.natDegree_le_natDegree h2'),Polynomial.natDegree_mul hx hz]
   have h3:∀ (x y z w:F[X]),x≠0 →
     x.degree≥y.degree→z.degree<w.degree →
     max x.natDegree y.natDegree+max z.natDegree w.natDegree≤(x*w+y*z).natDegree:=by
    intro x y z w hx h1' h2'
    have hw:w≠0:=by intro hw0; subst hw0; simp at h2'
    rw [max_eq_left (Polynomial.natDegree_le_natDegree h1'),max_eq_right (Polynomial.natDegree_le_natDegree h2'.le)]
    have hlt:(y*z).degree<(x*w).degree:=by
     rw [Polynomial.degree_mul,Polynomial.degree_mul]
     have h1'':y.degree+z.degree≤x.degree+z.degree:=by
      rw [add_comm y.degree,add_comm x.degree];exact add_le_add_right h1' z.degree
     refine lt_of_le_of_lt h1'' ?_
     rw [pDe hx,pDe hw]
     by_cases hz:z=0
     · simp [hz]
     ·
      rw [pDe hz] at h2' ⊢;rw [pDe hw] at h2';have h8:z.natDegree<w.natDegree:=WithBot.coe_lt_coe.mp h2'
      exact_mod_cast Nat.add_lt_add_left h8 x.natDegree
    rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),Polynomial.natDegree_mul hx hw]
   rcases le_or_gt b₁.degree a₁.degree with h1'|h1' <;>
    rcases le_or_gt b₂.degree a₂.degree with h2'|h2'
   · exact (h4 a₁ b₁ a₂ b₂ hb hc h1' h2').trans h5
   ·
    by_cases ha1:a₁=0
    ·
     subst ha1
     have hb1:b₁=0:=Polynomial.degree_eq_bot.mp (le_bot_iff.mp (by simpa using h1'))
     exact absurd hb1 (by rcases hb with h|h; exact absurd rfl h; exact h)
    · exact (h3 a₁ b₁ a₂ b₂ ha1 h1' h2').trans h6
   ·
    by_cases ha2:a₂=0
    ·
     subst ha2
     have hb2:b₂=0:=Polynomial.degree_eq_bot.mp (le_bot_iff.mp (by simpa using h2'))
     exact absurd hb2 (by rcases hc with h|h; exact absurd rfl h; exact h)
    ·
     have:=h3 a₂ b₂ a₁ b₁ ha2 h2' h1'
     rw [add_comm (max a₂.natDegree _),add_comm (a₂*b₁),mul_comm a₂ b₁,mul_comm b₂ a₁] at this;exact this.trans h6
   ·
    have:=h4 b₁ a₁ b₂ a₂ hb.symm hc.symm h1'.le h2'.le
    rw [max_comm b₁.natDegree,max_comm b₂.natDegree] at this;exact this.trans h7
 exact ⟨hprim,hdeg⟩
lemma av {n:ℕ} {u v:Fin n→F[X]}
  (hu:e5 u) (hv:e5 v)
  (hunz:u≠0) (hvnz:v≠0)
  {c:RatFunc F} (hc:c≠0)
  (hproj:∀ i:Fin n,aMp F[X] (RatFunc F) (u i) =
   c*aMp F[X] (RatFunc F) (v i)) :
  fn u=fn v:=by
 have hunit:∀ {a b:F[X]},IsCoprime a b →
   (∀ i,a*u i=b*v i)→IsUnit a∧IsUnit b:=by
  intro a b hab heq
  have h2:IsUnit a:=by
   by_contra hnu
   have ha0:a≠0:=by
    intro ha0; subst ha0
    have hb:IsUnit b:=by
     obtain ⟨r,s,hrs⟩:=hab
     exact IsUnit.of_mul_eq_one s (by linear_combination hrs)
    obtain ⟨j,hj⟩:=Function.ne_iff.mp hvnz
    exact absurd (by simpa [hb.ne_zero] using heq j) hj
   obtain ⟨r,hr_irr,hr_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnu ha0
   refine hv r hr_irr fun i=>?_
   have hrb:¬ r∣b:=fun hrb=>by
    obtain ⟨s,t,hst⟩:=hab
    exact hr_irr.not_isUnit (isUnit_of_dvd_one (hst ▸ dvd_add
     (dvd_mul_of_dvd_right hr_dvd s) (dvd_mul_of_dvd_right hrb t)))
   exact (hr_irr.prime.dvd_or_dvd (dvd_trans hr_dvd ⟨u i,(heq i).symm⟩)).resolve_left hrb
  have hb_unit:IsUnit b:=by
   by_contra hnu
   have hb0:b≠0:=by
    intro hb0; subst hb0
    obtain ⟨j,hj⟩:=Function.ne_iff.mp hunz
    exact absurd (by simpa [h2.ne_zero] using heq j) hj
   obtain ⟨r,hr_irr,hr_dvd⟩:=WfDvdMonoid.exists_irreducible_factor hnu hb0
   refine hu r hr_irr fun i=>?_
   have hra:¬ r∣a:=fun hra=>by
    obtain ⟨s,t,hst⟩:=hab
    exact hr_irr.not_isUnit (isUnit_of_dvd_one (hst ▸ dvd_add
     (dvd_mul_of_dvd_right hra s) (dvd_mul_of_dvd_right hr_dvd t)))
   exact (hr_irr.prime.dvd_or_dvd (dvd_trans hr_dvd ⟨v i,heq i⟩)).resolve_left hra
  exact ⟨h2,hb_unit⟩
 obtain ⟨a,b,hb_mem,hceq⟩:=dSj (A:=F[X]) c
 have hb0:b≠0:=nonZeroDivisors.ne_zero hb_mem
 have ha0:a≠0:=by intro h0; subst h0; simp [hceq.symm] at hc
 obtain ⟨a',b',g,hg0,hab',haeq,hbeq⟩:=ca (b:=b) (Or.inl ha0)
 have hb'0:b'≠0:=fun h0=>hb0 (by rw [hbeq,h0,mul_zero])
 have hmul:∀ i,b'*u i=a'*v i:=by
  intro i
  apply fIj F[X] (RatFunc F)
  have hgi:aMp F[X] (RatFunc F) g≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj F[X] (RatFunc F))
    (mem_nonZeroDivisors_of_ne_zero hg0)
  have hbi':aMp F[X] (RatFunc F) b'≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj F[X] (RatFunc F))
    (mem_nonZeroDivisors_of_ne_zero hb'0)
  have hi:=hproj i;rw [← hceq,haeq,hbeq,map_mul,map_mul,mul_div_mul_left _ _ hgi] at hi;rw [map_mul,map_mul,hi];field_simp [hbi']
 obtain ⟨hb_u,ha_u⟩:=hunit hab'.symm hmul
 have h1:∀ {w:Fin n→F[X]} {x:F[X]},x≠0→x.natDegree=0→w≠0 →
   fn (fun i=>x*w i)=fn w:=by
  intro w x hx hxd hw
  have hxC:x=pCC (x.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero hxd
  have hc0:x.coeff 0≠0:=by intro h0; apply hx; rw [hxC,h0,map_zero]
  conv_lhs=>rw [hxC]
  exact cn hc0 w
 calc
  fn u
   = fn (fun i=>b'*u i) :=
     (h1 hb_u.ne_zero (Polynomial.natDegree_eq_zero_of_isUnit hb_u) hunz).symm
  _ = fn (fun i=>a'*v i):=by simp_rw [hmul]
  _ = fn v :=
     h1 ha_u.ne_zero (Polynomial.natDegree_eq_zero_of_isUnit ha_u) hvnz
end PolyVecHeight
section GenericHeight
variable {F K:Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W:WCr F) [W.IsElliptic]
variable (ι:RatFunc F →ₐ[F] K)
def HasRatX (P:(W.baseChange K).toAffine.Point) (a b:F[X]):Prop :=
 IsCoprime a b∧∃ c:K,c≠0 ∧
  (∀ i:Fin 2,P.xRep i=c*ι (aMp F[X] (RatFunc F) (![a,b] i)))
noncomputable def pairHeight (a b:F[X]):ℕ:=max a.natDegree b.natDegree
lemma ep:HasRatX W ι 0 1 0:=by
 refine ⟨isCoprime_one_left,1,one_ne_zero,fun i=>?_⟩
 fin_cases i <;> simp
theorem bm
  {P Q:(W.baseChange K).toAffine.Point}
  {aP bP aQ bQ aM bM:F[X]}
  (hP:HasRatX W ι P aP bP)
  (hQ:HasRatX W ι Q aQ bQ)
  (hM:HasRatX W ι (P-Q) aM bM) :
  ∃ aA bA:F[X],HasRatX W ι (P+Q) aA bA ∧
   pairHeight aA bA+pairHeight aM bM=2*pairHeight aP bP+2*pairHeight aQ bQ:=by
 let v:Fin 3→F[X]:=![aP*aQ,aP*bQ+bP*aQ,bP*bQ]
 obtain ⟨hvp,hvd⟩:=a8 hP.1 hQ.1
 let out:Fin 3→F[X] :=
  fun i=>MvPolynomial.eval₂ (pCC:F →+* F[X]) v (W.addSubMap i)
 obtain ⟨hout_deg,hout_prim⟩:=bw W v
 have hop:=hout_prim hvp
 obtain ⟨cP,hcP,hxP⟩:=hP.2
 obtain ⟨cQ,hcQ,hxQ⟩:=hQ.2
 obtain ⟨cM,hcM,hxM⟩:=hM.2
 have h7:∀ i:Fin 3,
   P.sym2x Q i=(cP*cQ)*ι (aMp F[X] (RatFunc F) (v i)):=by
  intro i; fin_cases i
  ·
   simp only [WPt.sym2x,Fin.zero_eta,Fin.isValue,mCz,hxP 0,hxQ 0,v,map_mul]; ring
  ·
   simp only [WPt.sym2x,Fin.mk_one,Fin.isValue,mCo,mCz,hxP 0,hxP 1,hxQ 0,hxQ 1,v,map_add,map_mul]; ring
  ·
   simp only [WPt.sym2x,Fin.reduceFinMk,Fin.isValue,Matrix.cons_val,mCo,hxP 1,hxQ 1,v,map_mul]; ring
 have h4:(W.baseChange K).IsElliptic:=by
  rw [wBc,WeierstrassCurve.isElliptic_iff,WeierstrassCurve.map_Δ];exact W.Δ'.isUnit.map (aMp F K)
 letI:=h4
 obtain ⟨c0,hc0,hadd⟩:=dr (W.baseChange K) P Q
 let f:F[X] →ₐ[F] K:=ι.comp (IsScalarTower.toAlgHom F F[X] (RatFunc F))
 have h6:∀ p:F[X],f p=ι (aMp F[X] (RatFunc F) p):=fun _=>rfl
 have h3:∀ i:Fin 3,
   ((W.baseChange K).addSubMap i).eval (P.sym2x Q)=(cP*cQ)^2*f (out i):=by
  intro i
  have hmap:(W.baseChange K).addSubMap i =
    MvPolynomial.map (aMp F K) (W.addSubMap i):=by
   fin_cases i <;> simp [wBc,WeierstrassCurve.addSubMap,MvPolynomial.map_C,WeierstrassCurve.map_b₂,WeierstrassCurve.map_b₄,WeierstrassCurve.map_b₆,WeierstrassCurve.map_b₈,map_ofNat]
  rw [hmap,MvPolynomial.eval_map]
  have h1:MvPolynomial.eval₂ (aMp F K) (P.sym2x Q) (W.addSubMap i) =
    MvPolynomial.eval₂ (aMp F K) (fun j=>(cP*cQ)*f (v j)) (W.addSubMap i):=by
   congr 1; ext j; exact h7 j
  rw [h1,MvPolynomial.eval₂_eq'];dsimp only [out];rw [MvPolynomial.eval₂_eq'];simp only [out,map_sum,map_mul,map_prod,map_pow,f.commutes,aCa,IsScalarTower.coe_toAlgHom']
  have hd:∀ x:F,f (pCC x)=aMp F K x:=fun x=>by
   change ι (aMp F[X] (RatFunc F) (pCC x))=aMp F K x;rw [← Polynomial.algebraMap_eq,← sAp F F[X] (RatFunc F),ι.commutes]
  simp_rw [hd]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs=>?_
  have hcoeff:(W.addSubMap i).coeff s≠0:=MvPolynomial.mem_support_iff.mp hs
  have hdeg:s.sum (fun _ e=>e)=2:=by
   simpa [Finsupp.weight_apply,Finsupp.sum] using (W.isHomogeneous_addSubMap i) hcoeff
  have hprod:∏ j:Fin 3,((cP*cQ)*f (v j))^s j =
    (cP*cQ)^2*∏ j:Fin 3,f (v j)^s j:=by
   have hm:∀ j:Fin 3,(cP*cQ*f (v j))^s j=(cP*cQ)^s j*f (v j)^s j :=
    fun j=>mul_pow _ _ _
   simp_rw [hm]
   rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
   have hsum:∑ j:Fin 3,s j=2:=by
    simpa [Finsupp.sum_fintype] using hdeg
   rw [hsum]
  rw [hprod]; ring
 have hrel:∀ i:Fin 3,f (out i) =
   (c0/(cP*cQ)^2)*((P+Q).sym2x (P-Q) i):=by
  intro i
  have h1:=(h3 i).symm.trans (hadd i);have hne:(cP*cQ)^2≠0:=pow_ne_zero 2 (mul_ne_zero hcP hcQ);field_simp [hne]; linear_combination h1
 have h5:∃ (p q:F[X]),(p≠0∨q≠0) ∧
   ∃ cA:K,cA≠0∧∀ i:Fin 2,(P+Q).xRep i=cA*f (![p,q] i):=by
  let r0:=c0/(cP*cQ)^2*cM;have hr0:r0≠0:=mul_ne_zero (div_ne_zero hc0 (pow_ne_zero 2 (mul_ne_zero hcP hcQ))) hcM
  have e0:f (out 0)=r0*(P+Q).xRep 0*f aM:=by
   have:=hrel 0; simp [WPt.sym2x,hxM 0,r0,f] at this ⊢; linear_combination this
  have e1:f (out 1)=r0*((P+Q).xRep 0*f bM+(P+Q).xRep 1*f aM):=by
   have:=hrel 1; simp [WPt.sym2x,hxM 0,hxM 1,r0,f] at this ⊢; linear_combination this
  have e2:f (out 2)=r0*(P+Q).xRep 1*f bM:=by
   have:=hrel 2; simp [WPt.sym2x,hxM 1,r0,f] at this ⊢; linear_combination this
  by_cases haM:aM=0
  ·
   have hbM:bM≠0:=by
    intro hb0; obtain ⟨u,w,huw⟩:=hM.1; simp [haM,hb0] at huw
   have he:f bM≠0:=by
    intro h0; exact hbM (fIj F[X] (RatFunc F) (ι.injective (by simpa [h6] using h0)))
   refine ⟨out 1,out 2,?_,(r0*f bM)⁻¹,inv_ne_zero (mul_ne_zero hr0 he),fun i=>?_⟩
   ·
    by_contra h; push Not at h
    have hnz:=(P+Q).xRep_ne_zero;apply hnz; ext i; fin_cases i
    ·
     have:r0*f bM*(P+Q).xRep 0=0:=by
      rw [haM,map_zero,mul_zero,add_zero] at e1
      have h1':f (out 1)=0:=by simp [h.1]
      linear_combination -e1+h1'
     exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hr0 he)
    ·
     have:r0*f bM*(P+Q).xRep 1=0:=by
      have h2':f (out 2)=0:=by simp [h.2]
      linear_combination -e2+h2'
     exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hr0 he)
   ·
    fin_cases i
    ·
     rw [haM,map_zero,mul_zero,add_zero] at e1;simp only [Fin.zero_eta,Fin.isValue,mCz];field_simp [hr0,he]; linear_combination -e1
    ·
     simp only [Fin.mk_one,Fin.isValue,mCo,mCz];field_simp [hr0,he]; linear_combination -e2
  ·
   have hf:f aM≠0:=by
    intro h0; exact haM (fIj F[X] (RatFunc F) (ι.injective (by simpa [h6] using h0)))
   by_cases hbM:bM=0
   ·
    refine ⟨out 0,out 1,?_,(r0*f aM)⁻¹,inv_ne_zero (mul_ne_zero hr0 hf),fun i=>?_⟩
    ·
     by_contra h; push Not at h
     apply (P+Q).xRep_ne_zero; ext i; fin_cases i
     ·
      have:r0*f aM*(P+Q).xRep 0=0:=by
       linear_combination -e0+(by simp [h.1]:f (out 0)=0)
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hr0 hf)
     ·
      rw [hbM,map_zero,mul_zero,zero_add] at e1
      have:r0*f aM*(P+Q).xRep 1=0:=by
       linear_combination -e1+(by simp [h.2]:f (out 1)=0)
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hr0 hf)
    ·
     fin_cases i
     ·
      simp only [Fin.zero_eta,Fin.isValue,mCz];field_simp [hr0,hf]; linear_combination -e0
     ·
      rw [hbM,map_zero,mul_zero,zero_add] at e1;simp only [Fin.mk_one,Fin.isValue,mCo,mCz];field_simp [hr0,hf]; linear_combination -e1
   ·
    have he:f bM≠0:=by
     intro h0; exact hbM (fIj F[X] (RatFunc F) (ι.injective (by simpa [h6] using h0)))
    refine ⟨bM*out 0,aM*out 2,?_,(r0*f aM*f bM)⁻¹,
     inv_ne_zero (mul_ne_zero (mul_ne_zero hr0 hf) he),fun i=>?_⟩
    ·
     by_contra h; push Not at h
     apply (P+Q).xRep_ne_zero; ext i; fin_cases i
     ·
      have:r0*f aM*f bM*(P+Q).xRep 0=0:=by
       have h0':f (bM*out 0)=0:=by simp [h.1]
       rw [map_mul] at h0'
       linear_combination -f bM*e0+h0'
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hr0 hf) he)
     ·
      have:r0*f aM*f bM*(P+Q).xRep 1=0:=by
       have h2':f (aM*out 2)=0:=by simp [h.2]
       rw [map_mul] at h2'
       linear_combination -f aM*e2+h2'
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero hr0 hf) he)
    ·
     fin_cases i
     ·
      simp only [Fin.zero_eta,Fin.isValue,mCz,map_mul];field_simp [hr0,hf,he]; linear_combination -e0
     ·
      simp only [Fin.mk_one,Fin.isValue,mCo,mCz,map_mul];field_simp [hr0,hf,he]; linear_combination -e2
 obtain ⟨p,q,hpq_nz,cA,hcA,hxA⟩:=h5
 obtain ⟨aA,bA,g,hg0,habA,hpeq,hqeq⟩:=ca hpq_nz
 have hfg:f g≠0:=by
  intro h0; exact hg0 (fIj F[X] (RatFunc F) (ι.injective (by simpa [h6] using h0)))
 have hA:HasRatX W ι (P+Q) aA bA:=by
  refine ⟨habA,cA*f g,mul_ne_zero hcA hfg,fun i=>?_⟩
  rw [hxA i]
  fin_cases i
  · simp only [Fin.zero_eta,Fin.isValue,mCz,hpeq,map_mul,h6]; ring
  ·
   simp only [Fin.mk_one,Fin.isValue,mCo,mCz,hqeq,map_mul,h6]; ring
 refine ⟨aA,bA,hA,?_⟩
 let w:Fin 3→F[X]:=![aA*aM,aA*bM+bA*aM,bA*bM]
 obtain ⟨hwp,hwd⟩:=a8 habA hM.1
 have hw_eq:∀ i:Fin 3,
   (P+Q).sym2x (P-Q) i=(cA*f g*cM)*f (w i):=by
  intro i
  have hA0:=hA.2; obtain ⟨_,_,_⟩:=hA0
  fin_cases i
  ·
   have ha0:(P+Q).xRep 0=cA*f g*f aA:=by
    simpa [hpeq,map_mul,h6,mul_assoc] using hxA 0
   simp only [WPt.sym2x,Fin.zero_eta,Fin.isValue,mCz,ha0,hxM 0,w,map_mul,h6]; ring
  ·
   have ha0:(P+Q).xRep 0=cA*f g*f aA:=by
    simpa [hpeq,map_mul,h6,mul_assoc] using hxA 0
   have ha1:(P+Q).xRep 1=cA*f g*f bA:=by
    simpa [hqeq,map_mul,h6,mul_assoc] using hxA 1
   simp only [WPt.sym2x,Fin.mk_one,Fin.isValue,mCo,mCz,ha0,ha1,hxM 0,hxM 1,w,map_add,map_mul,h6]; ring
  ·
   have ha1:(P+Q).xRep 1=cA*f g*f bA:=by
    simpa [hqeq,map_mul,h6,mul_assoc] using hxA 1
   simp only [WPt.sym2x,Fin.reduceFinMk,Fin.isValue,Matrix.cons_val,mCo,ha1,hxM 1,w,map_mul,h6]; ring
 have h8:out≠0:=by
  intro hz
  have hzero:∀ i:Fin 3,(c0/(cP*cQ)^2)*((P+Q).sym2x (P-Q) i)=0:=by
   intro i
   have hi:=(hrel i).symm;rw [show out i=0 from congrFun hz i,map_zero] at hi;exact hi
  have hc_ne:c0/(cP*cQ)^2≠0:=div_ne_zero hc0 (pow_ne_zero 2 (mul_ne_zero hcP hcQ));apply WPt.sym2x_ne_zero (P+Q) (P-Q)
  ext i
  exact (mul_eq_zero.mp (hzero i)).resolve_left hc_ne
 have hb:w≠0:=by
  intro hz
  apply WPt.sym2x_ne_zero (P+Q) (P-Q)
  ext i; simp [hw_eq i,hz]
 have ha:∃ cr:RatFunc F,cr≠0∧∀ i:Fin 3,
   aMp F[X] (RatFunc F) (out i)=cr*aMp F[X] (RatFunc F) (w i):=by
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hb
  have hfj:aMp F[X] (RatFunc F) (w j)≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj F[X] (RatFunc F))
    (mem_nonZeroDivisors_of_ne_zero hj)
  refine ⟨aMp F[X] (RatFunc F) (out j)/aMp F[X] (RatFunc F) (w j),?_,fun i=>?_⟩
  ·
   intro h0
   have hc:out j=0:=fIj F[X] (RatFunc F)
    (by simpa [hfj] using (div_eq_zero_iff.mp h0).resolve_right hfj)
   have h1:=hrel j;rw [hc,map_zero,hw_eq j] at h1
   have:f (w j)=0:=by
    have hc_ne:c0/(cP*cQ)^2*(cA*f g*cM)≠0 :=
     mul_ne_zero (div_ne_zero hc0 (pow_ne_zero 2 (mul_ne_zero hcP hcQ)))
      (mul_ne_zero (mul_ne_zero hcA hfg) hcM)
    exact (mul_eq_zero.mp (by linear_combination -h1)).resolve_left hc_ne
   exact hj (fIj F[X] (RatFunc F) (ι.injective (by simpa [h6] using this)))
  ·
   apply ι.injective
   change ι (aMp F[X] (RatFunc F) (out i)) =
    ι (aMp F[X] (RatFunc F) (out j)/aMp F[X] (RatFunc F) (w j) *
     aMp F[X] (RatFunc F) (w i))
   rw [map_mul,map_div₀]
   have h1:∀ k,ι (aMp F[X] (RatFunc F) (out k)) =
     (c0/(cP*cQ)^2*(cA*f g*cM))*ι (aMp F[X] (RatFunc F) (w k)):=by
    intro k
    have:=(hrel k).trans (congrArg _ (hw_eq k))
    simpa [h6,mul_assoc] using this
   have hfj':ι (aMp F[X] (RatFunc F) (w j))≠0:=fun h0=>hfj (ι.injective (by simpa using h0))
   rw [h1 i,h1 j];field_simp [hfj']
 obtain ⟨cr,hcr_ne,hcr⟩:=ha
 have h9:=av hop hwp h8 hb hcr_ne hcr
 have:pairHeight aA bA+pairHeight aM bM=fn w:=hwd.symm
 rw [this,← h9,hout_deg,hvd];simp [pairHeight]; ring
theorem exists_hasRatX_nsmul_gen
  (gen:(W.baseChange K).toAffine.Point)
  (hgen:HasRatX W ι gen pXX 1) :
  ∀ n:ℕ,∃ a b:F[X],HasRatX W ι (n•gen) a b∧pairHeight a b=n^2:=by
 have step:∀ n:ℕ,
   (∃ a b:F[X],HasRatX W ι (n•gen) a b∧pairHeight a b=n^2) ∧
   (∃ a b:F[X],HasRatX W ι ((n+1)•gen) a b∧pairHeight a b=(n+1)^2):=by
  intro n
  induction n with
  | zero =>
   refine ⟨⟨1,0,by simpa using ep W ι,by simp [pairHeight]⟩,
    ⟨pXX,1,by simpa using hgen,by simp [pairHeight]⟩⟩
  | succ k ih =>
   obtain ⟨⟨a0,b0,h0,hd0⟩,⟨a1,b1,h1,hd1⟩⟩:=ih
   have hsub:(k+1)•gen-gen=k•gen:=by
    rw [add_nsmul,one_nsmul,add_sub_cancel_right]
   have hadd:(k+1)•gen+gen=(k+2)•gen:=(succ_nsmul gen (k+1)).symm
   obtain ⟨a2,b2,h2,hpar⟩:=bm W ι h1 hgen (hsub.symm ▸ h0)
   have hX:pairHeight (pXX:F[X]) 1=1:=by simp [pairHeight]
   have hd2:pairHeight a2 b2=(k+2)^2:=by
    rw [hd0,hd1,hX] at hpar; nlinarith
   exact ⟨⟨a1,b1,h1,hd1⟩,⟨a2,b2,hadd ▸ h2,hd2⟩⟩
 exact fun n=>(step n).1
end GenericHeight
end HeliumLT.Height
end S_Part1_Height
section S_LocalFormalGroup
open Polynomial
namespace HeliumLT.FormalGroup
variable {K Γ₀:Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable (v:Valuation K Γ₀) (W:WCr K)
structure IsIntegralVal:Prop where
 a₁:v W.a₁≤1
 a₂:v W.a₂≤1
 a₃:v W.a₃≤1
 a₄:v W.a₄≤1
 a₆:v W.a₆≤1
noncomputable def paramT:W.toAffine.Point→K
 | 0=>0
 | .some x y _=>-x/y
noncomputable def gc:W.toAffine.Point→K
 | 0=>0
 | .some _ y _=>-1/y
@[simp] lemma paramT_zero:paramT W 0=0:=rfl
@[simp] lemma paramW_zero:gc W 0=0:=rfl
@[simp] lemma paramT_some {x y:K} (h:W.toAffine.Nonsingular x y) :
 paramT W (.some x y h)=-x/y:=rfl
@[simp] lemma paramW_some {x y:K} (h:W.toAffine.Nonsingular x y) :
 gc W (.some x y h)=-1/y:=rfl
def InFormal (P:W.toAffine.Point):Prop :=
 match P with
 | 0=>True
 | .some x _ _=>1<v x
section Main
variable {v W} (hI:IsIntegralVal v W)
private lemma e6 {a b:K} (h:v b<v a):v (a+b)=v a:=by
 rw [v.map_add_of_distinct_val h.ne',max_eq_left h.le]
private lemma ds {z:K} (hz:v z<1):v (1+z)=1:=by
 rw [e6 (by simpa using hz),map_one]
private lemma dt {z:K} (hz:v z<1):v (1-z)=1:=by
 rw [sub_eq_add_neg]; exact ds (by rwa [v.map_neg])
private lemma v_mul_le_of_le_one {a z:K} {δ:Γ₀} (ha:v a≤1) (hz:v z≤δ) :
  v (a*z)≤δ:=by
 rw [map_mul];simpa using mul_le_mul' ha hz
private lemma es {a z:K} (ha:v a≤1) (hz:v z<1):v (a*z)<1:=by
 rw [map_mul]
 exact lt_of_le_of_lt (mul_le_mul_left ha _) (by simpa using hz)
private lemma v_nat_le_one (n:ℕ):v (n:K)≤1:=by
 induction n with
 | zero=>simp
 | succ k ih =>
  rw [Nat.cast_succ]
  exact (v.map_add _ _).trans (max_le ih (by simp))
private lemma cp {a b:Γ₀} (ha:a≤1) (hb:b<1):a*b<1 :=
 lt_of_le_of_lt (mul_le_mul_left ha b) (by simpa using hb)
private lemma bx {δ:Γ₀} (hδ:δ≤1) {a b:ℕ} (h:b≤a) :
  δ^a≤δ^b:=by
 have:a=b+(a-b):=by omega
 rw [this,pow_add];simpa using mul_le_mul_right (pow_le_one₀ zero_le hδ) (δ^b)
include hI
lemma val_y_sq_eq_val_x_cube {x y:K} (h:W.toAffine.Equation x y) (hx:1<v x) :
  v y^2=v x^3:=by
 have heq:y^2+W.a₁*x*y+W.a₃*y=x^3+W.a₂*x^2+W.a₄*x+W.a₆:=by
  have:=(W.toAffine.equation_iff x y).mp h
  linear_combination this
 have hxpos:0<v x:=lt_trans zero_lt_one hx
 have hx2_lt:v x^2<v x^3:=by
  rw [pow_succ (v x) 2];simpa using mul_lt_mul_of_pos_left hx (pow_pos hxpos 2)
 have hx1_lt:v x<v x^3:=lt_trans (by
  rw [sq]
  simpa using mul_lt_mul_of_pos_left hx hxpos) hx2_lt
 have h0:(1:Γ₀)<v x^3:=lt_trans hx hx1_lt
 have hRHS:v (x^3+W.a₂*x^2+W.a₄*x+W.a₆)=v x^3:=by
  have hlow:v (W.a₂*x^2+W.a₄*x+W.a₆)<v (x^3):=by
   rw [map_pow]
   refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (lt_of_le_of_lt hI.a₆ h0))
   refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
   · exact lt_of_le_of_lt (v_mul_le_of_le_one hI.a₂ (by rw [map_pow])) hx2_lt
   · exact lt_of_le_of_lt (v_mul_le_of_le_one hI.a₄ le_rfl) hx1_lt
  have:x^3+W.a₂*x^2+W.a₄*x+W.a₆ =
    x^3+(W.a₂*x^2+W.a₄*x+W.a₆):=by ring
  rw [this,e6 hlow,map_pow]
 have hxy:v x<v y:=by
  by_contra hle; push Not at hle
  have hLHS:v (y^2+W.a₁*x*y+W.a₃*y)<v x^3:=by
   refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
   ·
    refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
    ·
     rw [map_pow];exact lt_of_le_of_lt (pow_le_pow_left' hle 2) hx2_lt
    ·
     rw [mul_assoc]
     exact lt_of_le_of_lt (v_mul_le_of_le_one hI.a₁ (by
      rw [map_mul,sq]; exact mul_le_mul_right hle _)) hx2_lt
   · exact lt_of_le_of_lt (v_mul_le_of_le_one hI.a₃ hle) hx1_lt
  rw [heq,hRHS] at hLHS;exact lt_irrefl _ hLHS
 have h1y:1<v y:=lt_trans hx hxy
 have hLHS:v (y^2+W.a₁*x*y+W.a₃*y)=v y^2:=by
  have hlow:v (W.a₁*x*y+W.a₃*y)<v (y^2):=by
   rw [map_pow];have hypos:0<v y:=lt_trans zero_lt_one h1y
   refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
   ·
    rw [mul_assoc]
    refine lt_of_le_of_lt (v_mul_le_of_le_one hI.a₁ (by rw [map_mul])) ?_
    rw [sq]; exact mul_lt_mul_of_pos_right hxy hypos
   ·
    refine lt_of_le_of_lt (v_mul_le_of_le_one hI.a₃ le_rfl) ?_
    rw [sq]; simpa using mul_lt_mul_of_pos_right h1y hypos
  have:y^2+W.a₁*x*y+W.a₃*y=y^2+(W.a₁*x*y+W.a₃*y):=by ring
  rw [this,e6 hlow,map_pow]
 rw [← hLHS,heq,hRHS]
lemma formal_y_ne_zero {x y:K} (h:W.toAffine.Equation x y) (hx:1<v x):y≠0:=by
 intro hy0
 have hv:=val_y_sq_eq_val_x_cube hI h hx;rw [hy0,map_zero,zero_pow two_ne_zero] at hv;exact (pow_pos (lt_trans zero_lt_one hx) 3).ne' hv.symm
lemma formal_val_x_lt_val_y {x y:K} (h:W.toAffine.Equation x y) (hx:1<v x) :
  v x<v y:=by
 have hv:=val_y_sq_eq_val_x_cube hI h hx
 by_contra hle; push Not at hle
 have h1:v y^2≤v x^2:=pow_le_pow_left' hle 2
 have h2:v x^2<v x^3:=by
  rw [pow_succ (v x) 2];simpa using mul_lt_mul_of_pos_left hx (pow_pos (lt_trans zero_lt_one hx) 2)
 exact not_lt_of_ge (hv ▸ h1) h2
lemma formal_val_t_lt_one {x y:K} (h:W.toAffine.Nonsingular x y) (hx:1<v x) :
  v (paramT W (.some x y h))<1:=by
 rw [paramT_some,map_div₀,v.map_neg];have hy:=formal_y_ne_zero hI h.1 hx;have hypos:0<v y:=zero_lt_iff.mpr ((v.ne_zero_iff).mpr hy);exact (div_lt_one₀ hypos).mpr (formal_val_x_lt_val_y hI h.1 hx)
lemma formal_val_w_eq_t_cube {x y:K} (h:W.toAffine.Nonsingular x y) (hx:1<v x) :
  v (gc W (.some x y h))=v (paramT W (.some x y h))^3:=by
 have hv:=val_y_sq_eq_val_x_cube hI h.1 hx;have hy:=formal_y_ne_zero hI h.1 hx;have hvy:v y≠0:=(v.ne_zero_iff).mpr hy;simp only [paramW_some,paramT_some,map_div₀,v.map_neg,map_one,div_pow,one_div];rw [← hv];have h3:v y^3=v y*v y^2:=pow_succ' (v y) 2;rw [h3,div_eq_mul_inv,mul_inv_rev]
 calc
  (v y)⁻¹=(v y)⁻¹*(v y^2*(v y^2)⁻¹):=by
   rw [mul_inv_cancel₀ (pow_ne_zero 2 hvy),mul_one]
  _ = v y^2*((v y^2)⁻¹*(v y)⁻¹):=by rw [mul_left_comm,mul_comm (v y^2)⁻¹]
lemma bz {x y:K} (h:W.toAffine.Nonsingular x y) (hx:1<v x) :
  paramT W (.some x y h)≠0:=by
 rw [paramT_some]
 have hx0:x≠0:=fun h0=>by simp [h0] at hx
 have hy0:y≠0:=formal_y_ne_zero hI h.1 hx;exact div_ne_zero (neg_ne_zero.mpr hx0) hy0
lemma formal_x_gt_one_of_y_gt_one {x y:K} (h:W.toAffine.Equation x y) (hy:1<v y) :
  1<v x:=by
 by_contra hle; push Not at hle
 have heq:y^2+W.a₁*x*y+W.a₃*y=x^3+W.a₂*x^2+W.a₄*x+W.a₆:=by
  have:=(W.toAffine.equation_iff x y).mp h
  linear_combination this
 have hRHS:v (x^3+W.a₂*x^2+W.a₄*x+W.a₆)≤1:=by
  refine (v.map_add _ _).trans (max_le ?_ hI.a₆)
  refine (v.map_add _ _).trans (max_le ?_ (v_mul_le_of_le_one hI.a₄ hle))
  refine (v.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_pow]; exact pow_le_one₀ zero_le hle
  · exact v_mul_le_of_le_one hI.a₂ (by rw [map_pow]; exact pow_le_one₀ zero_le hle)
 have hlow:v (W.a₁*x*y+W.a₃*y)<v (y^2):=by
  rw [map_pow];have hypos:0<v y:=lt_trans zero_lt_one hy
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
  ·
   rw [mul_assoc]
   have h0:v (x*y)≤v y:=by
    rw [map_mul]; simpa using mul_le_mul_of_nonneg_right hle (zero_le (a:=v y))
   refine lt_of_le_of_lt (v_mul_le_of_le_one hI.a₁ h0) ?_
   rw [sq]; simpa using mul_lt_mul_of_pos_right hy hypos
  ·
   refine lt_of_le_of_lt (v_mul_le_of_le_one hI.a₃ le_rfl) ?_
   rw [sq]; simpa using mul_lt_mul_of_pos_right hy hypos
 have hLHS:v (y^2+W.a₁*x*y+W.a₃*y)=v y^2:=by
  have:y^2+W.a₁*x*y+W.a₃*y=y^2+(W.a₁*x*y+W.a₃*y):=by ring
  rw [this,e6 hlow,map_pow]
 rw [heq] at hLHS
 have h1:1<v y^2:=by
  rw [sq]; exact lt_trans hy (by simpa using mul_lt_mul_of_pos_left hy (lt_trans zero_lt_one hy))
 exact not_lt_of_ge hRHS (hLHS ▸ h1)
lemma cq {x y:K} (h:W.toAffine.Equation x y) (hy:y≠0) :
  let t:=-x/y;let w:=-1/y
  w=t^3+W.a₁*t*w+W.a₂*t^2*w+W.a₃*w^2+W.a₄*t*w^2 +
   W.a₆*w^3:=by
 have heq:y^2+W.a₁*x*y+W.a₃*y=x^3+W.a₂*x^2+W.a₄*x+W.a₆:=by
  have:=(W.toAffine.equation_iff x y).mp h
  linear_combination this
 dsimp only
 field_simp [hy]
 linear_combination -heq
lemma bb {x₁ y₁ x₂ y₂:K}
  (h₁:W.toAffine.Nonsingular x₁ y₁) (hx₁:1<v x₁)
  (h₂:W.toAffine.Nonsingular x₂ y₂) (hx₂:1<v x₂)
  (ht:paramT W (.some x₁ y₁ h₁)=paramT W (.some x₂ y₂ h₂)) :
  x₁=x₂∧y₁=y₂:=by
 set t:=-x₁/y₁ with ht_def;set w₁:=-1/y₁ with hw₁_def;set w₂:=-1/y₂ with hw₂_def;have hy₁:y₁≠0:=formal_y_ne_zero hI h₁.1 hx₁;have hy₂:y₂≠0:=formal_y_ne_zero hI h₂.1 hx₂
 have hvt:v t<1:=by simpa [paramT_some,ht_def] using formal_val_t_lt_one hI h₁ hx₁
 have hvw₁:v w₁<1:=by
  have:=formal_val_w_eq_t_cube hI h₁ hx₁
  simp only [paramW_some,paramT_some] at this;rw [hw₁_def,this,← ht_def]
  exact pow_lt_one₀ zero_le hvt (by norm_num)
 have hvw₂:v w₂<1:=by
  have:=formal_val_w_eq_t_cube hI h₂ hx₂
  simp only [paramW_some,paramT_some] at this
  have ht2:-x₂/y₂=t:=by simpa [paramT_some,ht_def] using ht.symm
  rw [hw₂_def,this,ht2]
  exact pow_lt_one₀ zero_le hvt (by norm_num)
 have heq₁:=cq hI h₁.1 hy₁;have heq₂:=cq hI h₂.1 hy₂
 have ht2:-x₂/y₂=t:=by simpa [paramT_some,ht_def] using ht.symm
 dsimp only at heq₁ heq₂
 rw [← ht_def,← hw₁_def] at heq₁;rw [ht2,← hw₂_def] at heq₂
 have hfac:(w₁-w₂) *
   (1-(W.a₁*t+W.a₂*t^2+W.a₃*(w₁+w₂)+W.a₄*t*(w₁+w₂) +
    W.a₆*(w₁^2+w₁*w₂+w₂^2)))=0:=by
  linear_combination heq₁-heq₂
 have hsum_w:v (w₁+w₂)<1:=lt_of_le_of_lt (v.map_add _ _) (max_lt hvw₁ hvw₂)
 have hsq_w:v (w₁^2+w₁*w₂+w₂^2)<1:=by
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (by
   rw [map_pow]; exact pow_lt_one₀ zero_le hvw₂ two_ne_zero))
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt (by
   rw [map_pow]; exact pow_lt_one₀ zero_le hvw₁ two_ne_zero) ?_)
  rw [map_mul]; exact cp hvw₁.le hvw₂
 have h2:v (W.a₁*t+W.a₂*t^2+W.a₃*(w₁+w₂)+W.a₄*t*(w₁+w₂) +
   W.a₆*(w₁^2+w₁*w₂+w₂^2))<1:=by
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (es hI.a₆ hsq_w))
  refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
  ·
   refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (es hI.a₃ hsum_w))
   exact lt_of_le_of_lt (v.map_add _ _) (max_lt (es hI.a₁ hvt)
    (es hI.a₂ (by rw [map_pow]; exact pow_lt_one₀ zero_le hvt two_ne_zero)))
  ·
   rw [mul_assoc]
   exact es hI.a₄ (by rw [map_mul]; exact cp hvt.le hsum_w)
 have h0:1-(W.a₁*t+W.a₂*t^2+W.a₃*(w₁+w₂)+W.a₄*t*(w₁+w₂) +
   W.a₆*(w₁^2+w₁*w₂+w₂^2))≠0:=by
  intro hz
  have h1:=dt h2;rw [hz,map_zero] at h1;exact zero_ne_one h1
 have hw_eq:w₁=w₂:=sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right h0)
 have hy_eq:y₁=y₂:=by
  rw [hw₁_def,hw₂_def] at hw_eq;field_simp [hy₁,hy₂] at hw_eq
  linear_combination hw_eq
 refine ⟨?_,hy_eq⟩
 have h3:-x₁/y₁=-x₂/y₂:=by simpa [paramT_some] using ht
 rw [hy_eq] at h3;field_simp [hy₂] at h3;exact neg_inj.mp h3
lemma formal_neg_props {P:W.toAffine.Point} (hP:InFormal v W P) :
  InFormal v W (-P) ∧
  v (paramT W (-P)+paramT W P)≤v (paramT W P)^2 ∧
  v (paramT W (-P))=v (paramT W P):=by
 cases P with
 | zero =>
  rw [← WPt.zero_def,WPt.neg_zero];simp [InFormal,paramT,zero_le]
 | some x y h =>
  change 1<v x at hP;rw [WPt.neg_some]
  refine ⟨hP,?_,?_⟩
  ·
   have hy:y≠0:=formal_y_ne_zero hI h.1 hP
   have hvt:v (-x/y)<1:=by simpa [paramT_some] using formal_val_t_lt_one hI h hP
   have hvw:v (-1/y)=v (-x/y)^3:=by
    simpa [paramW_some,paramT_some] using formal_val_w_eq_t_cube hI h hP
   have h0:v (-1/y)≤v (-x/y):=by
    rw [hvw,pow_succ' _ 2]
    exact (mul_le_mul_right (pow_le_one₀ zero_le hvt.le) _).trans (by simp)
   set u:=W.a₁*(-x/y)+W.a₃*(-1/y)
   have hden_eq:W.toAffine.negY x y=-y*(1-u):=by
    rw [nYY]; dsimp only [u]; field_simp [hy]; ring
   have hden_val:v (1-u)=1 :=
    dt (lt_of_le_of_lt (v.map_add _ _)
     (max_lt (es hI.a₁ hvt) (es hI.a₃ (lt_of_le_of_lt h0 hvt))))
   have hden_ne:1-u≠0:=by
    intro hz; rw [hz,map_zero] at hden_val; exact zero_ne_one hden_val
   have hsum_eq:-x/W.toAffine.negY x y+-x/y=-((-x/y)*u)/(1-u):=by
    rw [hden_eq]; field_simp [hy,hden_ne]; ring
   simp only [paramT_some];rw [hsum_eq,map_div₀,v.map_neg,hden_val,div_one,map_mul,sq]
   exact mul_le_mul_right ((v.map_add _ _).trans (max_le
    (v_mul_le_of_le_one hI.a₁ le_rfl) (v_mul_le_of_le_one hI.a₃ h0))) _
  ·
   have hv1:=val_y_sq_eq_val_x_cube hI h.1 hP;have hv2:=val_y_sq_eq_val_x_cube hI ((W.toAffine.nonsingular_neg x y).mpr h).1 hP
   have hveq:v (W.toAffine.negY x y)=v y:=by
    have hsq:v (W.toAffine.negY x y)^2=v y^2:=hv2.trans hv1.symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · exact (pow_lt_pow_left₀ hlt zero_le two_ne_zero).ne hsq
    · exact (pow_lt_pow_left₀ hgt zero_le two_ne_zero).ne' hsq
   simp only [paramT_some,map_div₀,v.map_neg];rw [hveq]
omit [LinearOrderedCommGroupWithZero Γ₀] hI in
private lemma cb {e₁ e₂ e₃ x₁ x₂ x₃:K}
  (hsum:x₁+x₂+x₃=e₁)
  (hdvd:((X-C x₁)*(X-C x₂)) ∣
   (X^3-C e₁*X^2+C e₂*X-C e₃)) :
  (e₂=x₁*x₂+x₁*x₃+x₂*x₃)∧(e₃=x₁*x₂*x₃):=by
 set F:K[X]:=X^3-C e₁*X^2+C e₂*X-C e₃
 obtain ⟨R,hR⟩:=hdvd
 have h12:((X-C x₁)*(X-C x₂)).Monic:=(monic_X_sub_C x₁).mul (monic_X_sub_C x₂)
 have hd1:(C e₁*X^2).degree<(X^3:K[X]).degree :=
  (degree_C_mul_X_pow_le 2 e₁).trans_lt (by norm_num [degree_X_pow])
 have hd2:(C e₂*X).degree<(X^3-C e₁*X^2).degree:=by
  rw [degree_sub_eq_left_of_degree_lt hd1]
  exact (degree_C_mul_X_le e₂).trans_lt (by simp)
 have hd3:(C e₃).degree<(X^3-C e₁*X^2+C e₂*X).degree:=by
  rw [degree_add_eq_left_of_degree_lt hd2,degree_sub_eq_left_of_degree_lt hd1]
  exact degree_C_le.trans_lt (by simp)
 have h3:F.natDegree=3:=by
  have:F.degree=3:=by
   simp only [F];rw [degree_sub_eq_left_of_degree_lt hd3,degree_add_eq_left_of_degree_lt hd2,degree_sub_eq_left_of_degree_lt hd1]
   simp
  exact natDegree_eq_of_degree_eq_some this
 have h4:F.Monic :=
  (((monic_X_pow 3).sub_of_left hd1).add_of_left hd2).sub_of_left hd3
 have h8:R.leadingCoeff=1:=by
  have:=congrArg Polynomial.leadingCoeff hR
  rw [h4.leadingCoeff,leadingCoeff_mul,h12.leadingCoeff,one_mul] at this;exact this.symm
 have h9:R≠0:=fun h0=>by simp [h0] at h8
 have h5:R.natDegree=1:=by
  have:=congrArg pNd hR
  rw [h3,natDegree_mul h12.ne_zero h9,natDegree_mul (monic_X_sub_C x₁).ne_zero (monic_X_sub_C x₂).ne_zero,natDegree_X_sub_C,natDegree_X_sub_C] at this;omega
 have hR_eq:R=X+C (R.coeff 0):=by
  have ha:=Polynomial.eq_X_add_C_of_natDegree_le_one h5.le
  have h2:R.coeff 1=1:=by rw [← h5]; exact h8
  simpa [h2] using ha
 set c:=-R.coeff 0
 have h6:F=(X-C x₁)*(X-C x₂)*(X-C c):=by
  rw [hR,hR_eq]; simp [c,sub_eq_add_neg]
 have h7:F=X^3-C (x₁+x₂+c)*X^2 +
   C (x₁*x₂+x₁*c+x₂*c)*X-C (x₁*x₂*c):=by
  rw [h6]; simp only [map_add,map_mul]; ring
 have hc2:F.coeff 2=-e₁:=by
  simp only [F,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]; norm_num
 have hc2':F.coeff 2=-(x₁+x₂+c):=by
  rw [h7];simp only [coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]; norm_num
 have hc_eq:c=x₃:=by linear_combination -(hc2'.symm.trans hc2)-hsum
 rw [hc_eq] at h7
 constructor
 ·
  have h1:F.coeff 1=e₂:=by
   simp only [F,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]; norm_num
  have h1':F.coeff 1=x₁*x₂+x₁*x₃+x₂*x₃:=by
   rw [h7];simp only [coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]; norm_num
  exact h1.symm.trans h1'
 ·
  have h0:F.coeff 0=-e₃:=by
   simp only [F,coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]; norm_num
  have h0':F.coeff 0=-(x₁*x₂*x₃):=by
   rw [h7];simp only [coeff_sub,coeff_add,coeff_X_pow,coeff_C_mul,coeff_X,coeff_C]; norm_num
  linear_combination h0'.symm.trans h0
omit [LinearOrderedCommGroupWithZero Γ₀] hI in
private lemma e7 {x₁ y₁ x₂ y₂ l ν:K}
  (hy₁:y₁=l*x₁+ν) (hy₂:y₂=l*x₂+ν)
  (hy₁_ne:y₁≠0) (hy₂_ne:y₂≠0) (hν:ν≠0)
  (hdvd:((X-C x₁)*(X-C x₂)) ∣
   (X^3-C (l^2+W.a₁*l-W.a₂)*X^2 +
    C (W.a₄-2*l*ν - W.a₁*ν - W.a₃*l)*X-C (ν^2+W.a₃*ν - W.a₆)))
  (hP₃_y:l*W.toAffine.addX x₁ x₂ l+ν≠0) :
  let x₃:=W.toAffine.addX x₁ x₂ l;let y₃:=l*x₃+ν;let t₁:=-x₁/y₁; let t₂:=-x₂/y₂; let t₃:=-x₃/y₃;let α:=-l/ν; let β:=-1/ν
  (1+W.a₂*α+W.a₄*α^2+W.a₆*α^3)*(t₁+t₂+t₃) +
  (W.a₁*α+W.a₂*β+W.a₃*α^2+2*W.a₄*α*β+3*W.a₆*α^2*β)=0:=by
 intro x₃ y₃ t₁ t₂ t₃ α β
 have he1:x₁+x₂+x₃=l^2+W.a₁*l-W.a₂:=by
  dsimp only [x₃,aXX]; ring
 obtain ⟨he2,he3⟩:=cb he1 hdvd
 have hsum_t:t₁+t₂+t₃ =
   -(3*l^2*(x₁*x₂*x₃)+2*l*ν*(x₁*x₂+x₁*x₃+x₂*x₃) +
    ν^2*(x₁+x₂+x₃)) /
   (l^3*(x₁*x₂*x₃)+l^2*ν*(x₁*x₂+x₁*x₃+x₂*x₃) +
    l*ν^2*(x₁+x₂+x₃)+ν^3):=by
  have hden_eq:l^3*(x₁*x₂*x₃)+l^2*ν*(x₁*x₂+x₁*x₃+x₂*x₃) +
    l*ν^2*(x₁+x₂+x₃)+ν^3=y₁*y₂*y₃:=by
   rw [hy₁,hy₂]; dsimp only [y₃]; ring
  rw [hden_eq];dsimp only [t₁,t₂,t₃];have hy3':y₃≠0:=hP₃_y;field_simp [hy₁_ne,hy₂_ne,hy3'];rw [hy₁,hy₂]; dsimp only [y₃]; ring
 rw [hsum_t,he1,← he2,← he3]
 have h2:l^3*(ν^2+W.a₃*ν - W.a₆) +
   l^2*ν*(W.a₄-2*l*ν - W.a₁*ν - W.a₃*l) +
   l*ν^2*(l^2+W.a₁*l-W.a₂)+ν^3 =
   ν^3*(1+W.a₂*α+W.a₄*α^2+W.a₆*α^3):=by
  dsimp only [α]; field_simp [hν]; ring
 rw [h2]
 have hden_ne:1+W.a₂*α+W.a₄*α^2+W.a₆*α^3≠0:=by
  intro h0
  have h3:y₁*y₂*y₃=0:=by
   rw [hy₁,hy₂]; dsimp only [y₃]
   have:l^3*(x₁*x₂*x₃)+l^2*ν*(x₁*x₂+x₁*x₃+x₂*x₃) +
     l*ν^2*(x₁+x₂+x₃)+ν^3 =
     ν^3*(1+W.a₂*α+W.a₄*α^2+W.a₆*α^3):=by
    rw [← he3,← he2,he1]; exact h2
   rw [h0,mul_zero] at this
   linear_combination this
  exact mul_ne_zero (mul_ne_zero hy₁_ne hy₂_ne) hP₃_y h3
 have h1:ν^3*(1+W.a₂*α+W.a₄*α^2+W.a₆*α^3)≠0 :=
  mul_ne_zero (pow_ne_zero 3 hν) hden_ne
 apply mul_left_cancel₀ h1
 rw [mul_zero,mul_add]
 have hcancel:ν^3*(1+W.a₂*α+W.a₄*α^2+W.a₆*α^3) *
   ((1+W.a₂*α+W.a₄*α^2+W.a₆*α^3) *
    (-(3*l^2*(ν^2+W.a₃*ν - W.a₆) +
      2*l*ν*(W.a₄-2*l*ν - W.a₁*ν - W.a₃*l) +
      ν^2*(l^2+W.a₁*l-W.a₂)) /
     (ν^3*(1+W.a₂*α+W.a₄*α^2+W.a₆*α^3)))) =
   (1+W.a₂*α+W.a₄*α^2+W.a₆*α^3) *
    -(3*l^2*(ν^2+W.a₃*ν - W.a₆) +
      2*l*ν*(W.a₄-2*l*ν - W.a₁*ν - W.a₃*l) +
      ν^2*(l^2+W.a₁*l-W.a₂)):=by
  field_simp [h1]
 rw [hcancel];dsimp only [α,β];field_simp [hν];ring
theorem formal_add_props [DecidableEq K] {P Q:W.toAffine.Point} {δ:Γ₀}
  (hP:InFormal v W P) (hQ:InFormal v W Q)
  (htP:v (paramT W P)≤δ) (htQ:v (paramT W Q)≤δ) (hδ:δ<1) :
  InFormal v W (P+Q) ∧
  v (paramT W (P+Q))≤δ ∧
  v (paramT W (P+Q)-(paramT W P+paramT W Q))≤δ^2:=by
 cases P with
 | zero =>
  rw [← WPt.zero_def,zero_add,paramT_zero,zero_add,sub_self,map_zero]
  exact ⟨hQ,htQ,zero_le⟩
 | some x₁ y₁ h₁ =>
  cases Q with
  | zero =>
   rw [← WPt.zero_def,add_zero,paramT_zero,add_zero,sub_self,map_zero]
   exact ⟨hP,htP,zero_le⟩
  | some x₂ y₂ h₂ =>
   change 1<v x₁ at hP;change 1<v x₂ at hQ
   by_cases hxy:x₁=x₂∧y₁=W.toAffine.negY x₂ y₂
   ·
    rw [WPt.add_of_Y_eq hxy.1 hxy.2,paramT_zero,zero_sub,v.map_neg]
    refine ⟨trivial,by simp,?_⟩
    have hk:pSm x₂ y₂ h₂ =
      -pSm x₁ y₁ h₁:=by
     rw [WPt.neg_some]
     congr 1
     · exact hxy.1.symm
     · rw [hxy.2,hxy.1,nYY,nYY]; ring
    rw [hk,add_comm]
    exact (formal_neg_props hI (P:=pSm x₁ y₁ h₁) hP).2.1.trans
     (pow_le_pow_left' htP 2)
   ·
    have hy₁_ne:y₁≠0:=formal_y_ne_zero hI h₁.1 hP;have hy₂_ne:y₂≠0:=formal_y_ne_zero hI h₂.1 hQ;set t₁:=-x₁/y₁ with ht₁_def;set t₂:=-x₂/y₂ with ht₂_def;set w₁:=-1/y₁ with hw₁_def;set w₂:=-1/y₂ with hw₂_def
    have hvt₁:v t₁≤δ:=by simpa [paramT_some,ht₁_def] using htP
    have hvt₂:v t₂≤δ:=by simpa [paramT_some,ht₂_def] using htQ
    have hvw₁:v w₁≤δ^3:=by
     have:=formal_val_w_eq_t_cube hI h₁ hP
     simp only [paramW_some,paramT_some] at this;rw [hw₁_def,this,← ht₁_def];exact pow_le_pow_left' hvt₁ 3
    have hvw₂:v w₂≤δ^3:=by
     have:=formal_val_w_eq_t_cube hI h₂ hQ
     simp only [paramW_some,paramT_some] at this;rw [hw₂_def,this,← ht₂_def];exact pow_le_pow_left' hvt₂ 3
    have hδ2_le_δ:δ^2≤δ:=by simpa using bx hδ.le (show 1≤2 by omega)
    have hδ3_le_δ2:δ^3≤δ^2:=bx hδ.le (by omega)
    have hδ2_lt_1:δ^2<1:=pow_lt_one₀ zero_le hδ two_ne_zero
    have hδ3_lt_1:δ^3<1:=pow_lt_one₀ zero_le hδ (by norm_num)
    set l:=W.toAffine.slope x₁ x₂ y₁ y₂;set ν:=y₁-l*x₁
    have hline₁:y₁=l*x₁+ν:=by ring
    have hline₂:y₂=l*x₂+ν:=by
     by_cases hx:x₁=x₂
     ·
      have hy:y₁≠W.toAffine.negY x₂ y₂:=fun h=>hxy ⟨hx,h⟩
      have:=WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
      subst hx; subst this; ring
     ·
      have hs:=W.toAffine.slope_of_X_ne (y₁:=y₁) (y₂:=y₂) hx;dsimp only [ν,l];rw [hs]; field_simp [sub_ne_zero.mpr hx]; ring
    set F:K[X]:=X^3-C (l^2+W.a₁*l-W.a₂)*X^2 +
     C (W.a₄-2*l*ν - W.a₁*ν - W.a₃*l)*X-C (ν^2+W.a₃*ν - W.a₆)
    have h7:∀ x:K,F.eval x =
      -((l*x+ν)^2+W.a₁*x*(l*x+ν)+W.a₃*(l*x+ν) -
       (x^3+W.a₂*x^2+W.a₄*x+W.a₆)):=by
     intro x; simp [F]; ring
    have hF1:F.eval x₁=0:=by
     rw [h7,← hline₁]; have:=(W.toAffine.equation_iff x₁ y₁).mp h₁.1
     linear_combination -this
    have hF2:F.eval x₂=0:=by
     rw [h7,← hline₂]; have:=(W.toAffine.equation_iff x₂ y₂).mp h₂.1
     linear_combination -this
    have h9:((X-C x₁)*(X-C x₂))∣F:=by
     by_cases hx:x₁=x₂
     ·
      subst hx
      have hy:y₁≠W.toAffine.negY x₁ y₂:=fun h=>hxy ⟨rfl,h⟩
      have heqy:=WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl hy;subst heqy
      have hD_ne:2*y₁+W.a₁*x₁+W.a₃≠0:=by
       intro h0; apply hy; rw [nYY]; linear_combination h0
      have hslope:l=(3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
        (2*y₁+W.a₁*x₁+W.a₃):=by
       dsimp only [l]; rw [W.toAffine.slope_of_Y_ne rfl hy]
       congr 1; rw [nYY]; ring
      obtain ⟨Q,hQ⟩:=dvd_iff_isRoot.mpr hF1
      have hFd:(derivative F).eval x₁=0:=by
       have ha:(derivative F).eval x₁ =
         3*x₁^2-2*(l^2+W.a₁*l-W.a₂)*x₁ +
         (W.a₄-2*l*ν - W.a₁*ν - W.a₃*l):=by
        simp [F,derivative_sub,derivative_add,derivative_mul,derivative_pow,derivative_C,derivative_X]; ring
       rw [ha,show ν=y₁-l*x₁ from rfl,hslope]
       have hb:(2*y₁+W.a₁*x₁+W.a₃) *
         (3*x₁^2-2*(((3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
          (2*y₁+W.a₁*x₁+W.a₃))^2 +
          W.a₁*((3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
          (2*y₁+W.a₁*x₁+W.a₃))-W.a₂)*x₁ +
         (W.a₄-2*((3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
          (2*y₁+W.a₁*x₁+W.a₃)) *
          (y₁-((3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
          (2*y₁+W.a₁*x₁+W.a₃))*x₁) -
          W.a₁*(y₁-((3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
          (2*y₁+W.a₁*x₁+W.a₃))*x₁) -
          W.a₃*((3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
          (2*y₁+W.a₁*x₁+W.a₃))))=0:=by
        field_simp [hD_ne]; ring
       exact (mul_eq_zero.mp hb).resolve_left hD_ne
      have hQ1:Q.eval x₁=0:=by
       have:=congrArg (fun p:K[X]=>(derivative p).eval x₁) hQ
       simp [derivative_mul,hF1,hFd] at this;exact this.symm
      obtain ⟨R,hR⟩:=dvd_iff_isRoot.mpr hQ1
      exact ⟨R,by rw [hQ,hR]; ring⟩
     ·
      obtain ⟨Q,hQ⟩:=dvd_iff_isRoot.mpr hF1
      have hQ2:Q.eval x₂=0:=by
       have:=congrArg (pEv x₂) hQ
       simp [hF2] at this;exact this.resolve_left (sub_ne_zero.mpr (Ne.symm hx))
      obtain ⟨R,hR⟩:=dvd_iff_isRoot.mpr hQ2
      exact ⟨R,by rw [hQ,hR]; ring⟩
    have hαβ:∃ (α β:K),ν≠0∧α=-l/ν∧β=-1/ν∧v α≤δ^2∧v β≤δ^3:=by
     by_cases hx:x₁=x₂
     ·
      have hy:y₁≠W.toAffine.negY x₂ y₂:=fun h=>hxy ⟨hx,h⟩
      have heqy:=WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy;subst hx; subst heqy
      have hD_ne:2*y₁+W.a₁*x₁+W.a₃≠0:=by
       intro h0; apply hy; rw [nYY]; linear_combination h0
      have hslope:l=(3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁) /
        (2*y₁+W.a₁*x₁+W.a₃):=by
       dsimp only [l]; rw [W.toAffine.slope_of_Y_ne rfl hy]
       congr 1; rw [nYY]; ring
      set num_a:=3*t₁^2+W.a₁*w₁+2*W.a₂*t₁*w₁+W.a₄*w₁^2
      set den_a:=1-(W.a₁*t₁+W.a₂*t₁^2+2*W.a₃*w₁ +
       2*W.a₄*t₁*w₁+3*W.a₆*w₁^2)
      have heq₁:y₁^2+W.a₁*x₁*y₁+W.a₃*y₁ =
        x₁^3+W.a₂*x₁^2+W.a₄*x₁+W.a₆:=by
       have:=(W.toAffine.equation_iff x₁ y₁).mp h₁.1; linear_combination this
      have hnum_eq:num_a*y₁^2=3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁:=by
       dsimp only [num_a,t₁,w₁]; field_simp [hy₁_ne]; ring
      have hden_eq:den_a*y₁^2 =
        -(y₁*(2*y₁+W.a₁*x₁+W.a₃) -
         x₁*(3*x₁^2+2*W.a₂*x₁+W.a₄-W.a₁*y₁)):=by
       dsimp only [den_a,t₁,w₁]; field_simp [hy₁_ne]; linear_combination 3*heq₁
      have hl:v (t₁*w₁)≤δ^4:=by
       rw [map_mul]
       exact (mul_le_mul' hvt₁ hvw₁).trans (by rw [pow_succ' δ 3])
      have h5:v (W.a₁*t₁+W.a₂*t₁^2+2*W.a₃*w₁ +
        2*W.a₄*t₁*w₁+3*W.a₆*w₁^2)<1:=by
       have h2:=v_nat_le_one (v:=v) 2; have h3:=v_nat_le_one (v:=v) 3
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (by
        rw [mul_assoc]
        have hc:v (w₁^2)<1:=by
         rw [map_pow];exact pow_lt_one₀ (zero_le (a:=v w₁)) (lt_of_le_of_lt hvw₁ hδ3_lt_1) two_ne_zero
        exact es h3 (es hI.a₆ hc)))
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (by
        rw [mul_assoc,mul_assoc]
        exact es h2 (es hI.a₄
         (lt_of_le_of_lt hl (pow_lt_one₀ zero_le hδ (by norm_num))))))
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ (by
        rw [mul_assoc]
        exact es h2 (es hI.a₃ (lt_of_le_of_lt hvw₁ hδ3_lt_1))))
       exact lt_of_le_of_lt (v.map_add _ _) (max_lt
        (es hI.a₁ (lt_of_le_of_lt hvt₁ hδ))
        (es hI.a₂ (by
         rw [map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hvt₁ 2) hδ2_lt_1)))
      have hden_val:v den_a=1:=dt h5
      have hden_ne:den_a≠0:=by intro h0; rw [h0,map_zero] at hden_val; exact zero_ne_one hden_val
      have hν_eq:ν=-den_a*y₁^2/(2*y₁+W.a₁*x₁+W.a₃):=by
       rw [eq_div_iff hD_ne];dsimp only [ν]
       rw [hslope,show -den_a*y₁^2=-(den_a*y₁^2) by ring,hden_eq,sub_mul,mul_right_comm,div_mul_cancel₀ _ hD_ne]
       ring
      have hν_ne:ν≠0:=by
       rw [hν_eq];exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hden_ne) (pow_ne_zero 2 hy₁_ne)) hD_ne
      have hα_eq:-l/ν=num_a/den_a:=by
       rw [hslope,hν_eq,← hnum_eq]
       rw [div_eq_div_iff (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hden_ne)
        (pow_ne_zero 2 hy₁_ne)) hD_ne) hden_ne]
       field_simp [hD_ne]
      have hα_val:v (-l/ν)≤δ^2:=by
       rw [hα_eq,map_div₀,hden_val,div_one];have h2:=v_nat_le_one (v:=v) 2; have h3:=v_nat_le_one (v:=v) 3
       refine (v.map_add _ _).trans (max_le ?_ (v_mul_le_of_le_one hI.a₄ (by
        rw [map_pow]
        exact (pow_le_pow_left' hvw₁ 2).trans (by
         rw [← pow_mul]; exact bx hδ.le (by omega)))))
       refine (v.map_add _ _).trans (max_le ?_ (by
        rw [mul_assoc,mul_assoc]
        exact v_mul_le_of_le_one h2 (v_mul_le_of_le_one hI.a₂
         (hl.trans (bx hδ.le (by omega))))))
       exact (v.map_add _ _).trans (max_le
        (v_mul_le_of_le_one h3 (by rw [map_pow]; exact pow_le_pow_left' hvt₁ 2))
        (v_mul_le_of_le_one hI.a₁ (hvw₁.trans hδ3_le_δ2)))
      have hβ_eq:-1/ν=w₁-(-l/ν)*t₁:=by
       rw [ht₁_def,hw₁_def]; field_simp [hν_ne,hy₁_ne]; rw [hline₁]; ring
      have hβ_val:v (-1/ν)≤δ^3:=by
       rw [hβ_eq]
       refine (v.map_sub _ _).trans (max_le hvw₁ ?_)
       rw [map_mul]
       exact (mul_le_mul' hα_val hvt₁).trans (by rw [pow_succ δ 2])
      exact ⟨-l/ν,-1/ν,hν_ne,rfl,rfl,hα_val,hβ_val⟩
     ·
      have ht_ne:t₁≠t₂:=fun hteq =>
       hx (bb hI h₁ hP h₂ hQ (by
        simpa [paramT_some,ht₁_def,ht₂_def] using hteq)).1
      have hν_ne:ν≠0:=by
       intro hν0; apply ht_ne
       rw [hν0,add_zero] at hline₁ hline₂;rw [ht₁_def,ht₂_def,hline₁,hline₂]
       have hl_ne:l≠0:=fun hl0=>hy₁_ne (by simpa [hl0] using hline₁)
       have hx1_ne:x₁≠0:=fun h0=>by simp [h0] at hP
       have hd:x₂≠0:=fun h0=>by simp [h0] at hQ
       field_simp [hl_ne,hx1_ne,hd]
      set α:=-l/ν;set β:=-1/ν
      have hα_eq:α=(w₂-w₁)/(t₂-t₁):=by
       have hdt:t₂-t₁=ν*(x₁-x₂)/(y₁*y₂):=by
        rw [ht₁_def,ht₂_def]; field_simp [hy₁_ne,hy₂_ne]; rw [hline₁,hline₂]; ring
       have hdw:w₂-w₁=l*(x₂-x₁)/(y₁*y₂):=by
        rw [hw₁_def,hw₂_def]; field_simp [hy₁_ne,hy₂_ne]; rw [hline₁,hline₂]; ring
       rw [hdw,hdt];have hm:x₁-x₂≠0:=sub_ne_zero.mpr hx;have hxne':x₂-x₁≠0:=sub_ne_zero.mpr (Ne.symm hx)
       have hsub:l*(x₂-x₁)/(y₁*y₂)/(ν*(x₁-x₂)/(y₁*y₂)) =
         l*(x₂-x₁)/(ν*(x₁-x₂)) :=
        div_div_div_cancel_right₀ (mul_ne_zero hy₁_ne hy₂_ne) _ _
       rw [hsub];dsimp only [α]; field_simp [hν_ne,hm]; ring
      have heq₁:=cq hI h₁.1 hy₁_ne;have heq₂:=cq hI h₂.1 hy₂_ne
      dsimp only at heq₁ heq₂
      rw [← ht₁_def,← hw₁_def] at heq₁;rw [← ht₂_def,← hw₂_def] at heq₂
      set d_fac:=1-(W.a₁*t₂+W.a₂*t₂^2+W.a₃*(w₁+w₂) +
       W.a₄*t₂*(w₁+w₂)+W.a₆*(w₁^2+w₁*w₂+w₂^2))
      set n_fac:=(t₁^2+t₁*t₂+t₂^2)+W.a₁*w₁+W.a₂*(t₁+t₂)*w₁ +
       W.a₄*w₁^2
      have hα_lin:α*d_fac=n_fac:=by
       rw [hα_eq]; field_simp [sub_ne_zero.mpr ht_ne.symm];dsimp only [d_fac,n_fac]; linear_combination heq₂-heq₁
      have hsum_w:v (w₁+w₂)≤δ^3:=(v.map_add _ _).trans (max_le hvw₁ hvw₂)
      have hsq_w:v (w₁^2+w₁*w₂+w₂^2)≤δ^6:=by
       refine (v.map_add _ _).trans (max_le ?_ (by
        rw [map_pow]; exact (pow_le_pow_left' hvw₂ 2).trans (by rw [← pow_mul])))
       refine (v.map_add _ _).trans (max_le (by
        rw [map_pow]; exact (pow_le_pow_left' hvw₁ 2).trans (by rw [← pow_mul])) ?_)
       rw [map_mul]; exact (mul_le_mul' hvw₁ hvw₂).trans (by rw [← pow_add])
      have h8:v (t₂*(w₁+w₂))≤δ^4:=by
       rw [map_mul]
       exact (mul_le_mul' hvt₂ hsum_w).trans (by rw [pow_succ' δ 3])
      have h5:v (W.a₁*t₂+W.a₂*t₂^2+W.a₃*(w₁+w₂) +
        W.a₄*t₂*(w₁+w₂)+W.a₆*(w₁^2+w₁*w₂+w₂^2))<1:=by
       have h4:v (W.a₄*t₂*(w₁+w₂))<1:=by
        rw [mul_assoc]
        exact es hI.a₄
         (lt_of_le_of_lt h8 (pow_lt_one₀ zero_le hδ (by norm_num)))
       have h6:v (W.a₆*(w₁^2+w₁*w₂+w₂^2))<1 :=
        es hI.a₆ (lt_of_le_of_lt hsq_w (pow_lt_one₀ zero_le hδ (by norm_num)))
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ h6)
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ h4)
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_
        (es hI.a₃ (lt_of_le_of_lt hsum_w hδ3_lt_1)))
       exact lt_of_le_of_lt (v.map_add _ _) (max_lt
        (es hI.a₁ (lt_of_le_of_lt hvt₂ hδ))
        (es hI.a₂ (by
         rw [map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hvt₂ 2) hδ2_lt_1)))
      have he:v d_fac=1:=dt h5
      have hd_ne:d_fac≠0:=by intro h0; rw [h0,map_zero] at he; exact zero_ne_one he
      have hα_val:v α≤δ^2:=by
       have:α=n_fac/d_fac:=eq_div_of_mul_eq hd_ne hα_lin
       rw [this,map_div₀,he,div_one]
       refine (v.map_add _ _).trans (max_le ?_ (v_mul_le_of_le_one hI.a₄ (by
        rw [map_pow]
        exact (pow_le_pow_left' hvw₁ 2).trans (by
         rw [← pow_mul]; exact bx hδ.le (by omega)))))
       refine (v.map_add _ _).trans (max_le ?_ (by
        rw [mul_assoc]
        exact v_mul_le_of_le_one hI.a₂ (by
         rw [map_mul]
         exact (mul_le_mul' ((v.map_add _ _).trans (max_le hvt₁ hvt₂)) hvw₁).trans
          (by rw [← pow_succ' δ 3]; exact bx hδ.le (by omega)))))
       refine (v.map_add _ _).trans (max_le ?_ (v_mul_le_of_le_one hI.a₁ (hvw₁.trans hδ3_le_δ2)))
       refine (v.map_add _ _).trans (max_le ?_ (by rw [map_pow]; exact pow_le_pow_left' hvt₂ 2))
       refine (v.map_add _ _).trans (max_le (by rw [map_pow]; exact pow_le_pow_left' hvt₁ 2) ?_)
       rw [map_mul]; exact (mul_le_mul' hvt₁ hvt₂).trans (by rw [sq])
      have hβ_eq:β=w₁ - α*t₁:=by
       dsimp only [β,α]; rw [ht₁_def,hw₁_def,hline₁];have hy1':l*x₁+ν≠0:=hline₁ ▸ hy₁_ne;field_simp [hν_ne,hy1']; ring
      have hβ_val:v β≤δ^3:=by
       rw [hβ_eq]
       refine (v.map_sub _ _).trans (max_le hvw₁ ?_)
       rw [map_mul]; exact (mul_le_mul' hα_val hvt₁).trans (by rw [pow_succ δ 2])
      exact ⟨α,β,hν_ne,rfl,rfl,hα_val,hβ_val⟩
    obtain ⟨α,β,hν_ne,hα_def,hβ_def,hα_val,hβ_val⟩:=hαβ
    set x₃:=W.toAffine.addX x₁ x₂ l;set y₃:=l*x₃+ν;set c₃:=1+W.a₂*α+W.a₄*α^2+W.a₆*α^3;set c₂:=W.a₁*α+W.a₂*β+W.a₃*α^2+2*W.a₄*α*β+3*W.a₆*α^2*β
    have hc₃_val:v c₃=1:=by
     have:c₃=1+(W.a₂*α+W.a₄*α^2+W.a₆*α^3):=by dsimp only [c₃]; ring
     rw [this]; apply ds
     refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_
      (es hI.a₆ (by
       rw [map_pow]; exact pow_lt_one₀ zero_le (lt_of_le_of_lt hα_val hδ2_lt_1) (by norm_num))))
     exact lt_of_le_of_lt (v.map_add _ _) (max_lt
      (es hI.a₂ (lt_of_le_of_lt hα_val hδ2_lt_1))
      (es hI.a₄ (by
       rw [map_pow]; exact pow_lt_one₀ zero_le (lt_of_le_of_lt hα_val hδ2_lt_1) two_ne_zero)))
    have hc₂_val:v c₂≤δ^2:=by
     have h2:=v_nat_le_one (v:=v) 2; have h3:=v_nat_le_one (v:=v) 3
     have hα2:v (α^2)≤δ^2:=by
      rw [map_pow]
      exact (pow_le_pow_left' hα_val 2).trans (by
       rw [← pow_mul]; exact bx hδ.le (by omega))
     refine (v.map_add _ _).trans (max_le ?_ (by
      rw [mul_assoc,mul_assoc]
      exact v_mul_le_of_le_one h3 (v_mul_le_of_le_one hI.a₆ (by
       rw [map_mul]
       exact (mul_le_mul' hα2 hβ_val).trans (by
        rw [← pow_add]; exact bx hδ.le (by omega))))))
     refine (v.map_add _ _).trans (max_le ?_ (by
      rw [mul_assoc,mul_assoc]
      exact v_mul_le_of_le_one h2 (v_mul_le_of_le_one hI.a₄ (by
       rw [map_mul]
       exact (mul_le_mul' hα_val hβ_val).trans (by
        rw [← pow_add]; exact bx hδ.le (by omega))))))
     refine (v.map_add _ _).trans (max_le ?_ (v_mul_le_of_le_one hI.a₃ hα2))
     exact (v.map_add _ _).trans (max_le (v_mul_le_of_le_one hI.a₁ hα_val)
      (v_mul_le_of_le_one hI.a₂ (hβ_val.trans hδ3_le_δ2)))
    have hc₃_ne:c₃≠0:=by intro h0; rw [h0,map_zero] at hc₃_val; exact zero_ne_one hc₃_val
    have hP₃_ns:W.toAffine.Nonsingular x₃ y₃:=by
     have hns:=W.toAffine.nonsingular_negAdd h₁ h₂ hxy
     have hf:W.toAffine.negAddY x₁ x₂ y₁ l=y₃:=by
      dsimp only [nAY,y₃];rw [hline₁]; ring
     rwa [hf] at hns
    have hP₃_y:y₃≠0:=by
     intro hy30
     have hg:v x₃≤1:=by
      have hn:x₃^3+W.a₂*x₃^2+W.a₄*x₃+W.a₆=0:=by
       have:=(W.toAffine.equation_iff x₃ y₃).mp hP₃_ns.1
       rw [hy30] at this; linear_combination -this
      by_contra hgt; push Not at hgt
      have hxpos:0<v x₃:=lt_trans zero_lt_one hgt
      have hx2_lt:v x₃^2<v x₃^3:=by
       rw [pow_succ (v x₃) 2]; simpa using mul_lt_mul_of_pos_left hgt (pow_pos hxpos 2)
      have hx1_lt:v x₃<v x₃^3:=lt_trans (by
       rw [sq]; simpa using mul_lt_mul_of_pos_left hgt hxpos) hx2_lt
      have hlow:v (W.a₂*x₃^2+W.a₄*x₃+W.a₆)<v (x₃^3):=by
       rw [map_pow]
       refine lt_of_le_of_lt (v.map_add _ _)
        (max_lt ?_ (lt_of_le_of_lt hI.a₆ (lt_trans hgt hx1_lt)))
       exact lt_of_le_of_lt (v.map_add _ _) (max_lt
        (lt_of_le_of_lt (v_mul_le_of_le_one hI.a₂ (by rw [map_pow])) hx2_lt)
        (lt_of_le_of_lt (v_mul_le_of_le_one hI.a₄ le_rfl) hx1_lt))
      have:x₃^3+(W.a₂*x₃^2+W.a₄*x₃+W.a₆)=0:=by linear_combination hn
      have hval:=e6 hlow;rw [this,map_zero,map_pow] at hval;exact (pow_pos hxpos 3).ne' hval.symm
     have h1:α*x₃=1:=by
      rw [hα_def]; field_simp [hν_ne]; linear_combination -hy30
     have hv1:v α*v x₃=1:=by rw [← map_mul,h1,map_one]
     have hlt1:v α*v x₃<1:=lt_of_le_of_lt
      (mul_le_mul' hα_val hg) (by simpa using hδ2_lt_1)
     exact hlt1.ne hv1
    have hh:=e7 hline₁ hline₂ hy₁_ne hy₂_ne hν_ne h9 hP₃_y
    dsimp only at hh
    rw [← hα_def,← hβ_def] at hh;set t₃:=-x₃/y₃
    have hsum_val:v (t₁+t₂+t₃)≤δ^2:=by
     have:t₁+t₂+t₃=-c₂/c₃:=eq_div_of_mul_eq hc₃_ne (by linear_combination hh)
     rw [this,map_div₀,v.map_neg,hc₃_val,div_one];exact hc₂_val
    have ht₃_val:v t₃≤δ:=by
     have:t₃=(t₁+t₂+t₃)-(t₁+t₂):=by ring
     rw [this]
     exact (v.map_sub _ _).trans (max_le (hsum_val.trans hδ2_le_δ)
      ((v.map_add _ _).trans (max_le hvt₁ hvt₂)))
    have hw₃_val:v (-1/y₃)≤δ^3:=by
     have hi:-1/y₃=α*t₃+β:=by
      rw [hα_def,hβ_def]; dsimp only [t₃];have hy3':y₃≠0:=hP₃_y;field_simp [hν_ne,hy3']; dsimp only [y₃]; ring
     rw [hi]
     exact (v.map_add _ _).trans (max_le
      (by rw [map_mul]; exact (mul_le_mul' hα_val ht₃_val).trans (by rw [pow_succ δ 2]))
      hβ_val)
    have hy₃_gt:1<v y₃:=by
     have hj:v (-1/y₃)<1:=lt_of_le_of_lt hw₃_val hδ3_lt_1;rw [map_div₀,v.map_neg,map_one] at hj;have hypos:0<v y₃:=zero_lt_iff.mpr ((v.ne_zero_iff).mpr hP₃_y);exact (div_lt_one₀ hypos).mp hj
    have hP₃_formal:InFormal v W (.some x₃ y₃ hP₃_ns) :=
     formal_x_gt_one_of_y_gt_one hI hP₃_ns.1 hy₃_gt
    have hadd_eq:pSm x₁ y₁ h₁ +
      pSm x₂ y₂ h₂ =
      -pSm x₃ y₃ hP₃_ns:=by
     rw [WPt.add_some hxy,WPt.neg_some]
     congr 1
     simp only [aYY,nAY,nYY,y₃,l,ν];ring
    rw [hadd_eq]
    obtain ⟨hnegI,hneg_mod,hneg_val⟩:=formal_neg_props hI hP₃_formal
    refine ⟨hnegI,?_,?_⟩
    · rw [hneg_val]; exact ht₃_val
    ·
     have hdiff:paramT W (-pSm x₃ y₃ hP₃_ns)-(t₁+t₂) =
       (paramT W (-pSm x₃ y₃ hP₃_ns) +
        paramT W (.some x₃ y₃ hP₃_ns)) -
       (t₁+t₂+t₃):=by
      simp only [paramT_some,t₃]; ring
     change v (paramT W (-pSm x₃ y₃ hP₃_ns)-(t₁+t₂))≤δ^2;rw [hdiff]
     exact (v.map_sub _ _).trans (max_le
      (hneg_mod.trans (by simpa [paramT_some,t₃] using pow_le_pow_left' ht₃_val 2))
      hsum_val)
theorem formal_t_nsmul_mod [DecidableEq K] {P:W.toAffine.Point} {δ:Γ₀}
  (hP:InFormal v W P) (htP:v (paramT W P)≤δ) (hδ:δ<1) :
  ∀ m:ℕ,InFormal v W (m•P) ∧
   v (paramT W (m•P))≤δ ∧
   v (paramT W (m•P)-(m:K)*paramT W P)≤δ^2:=by
 intro m
 induction m with
 | zero=>simp [InFormal,paramT]
 | succ k ih =>
  obtain ⟨hkI,hkt,hkmod⟩:=ih
  have hadd:=formal_add_props hI hkI hP hkt htP hδ;rw [succ_nsmul]
  refine ⟨hadd.1,hadd.2.1,?_⟩
  have hdiff:paramT W (k•P+P)-((k+1:ℕ):K)*paramT W P =
    (paramT W (k•P+P)-(paramT W (k•P)+paramT W P)) +
    (paramT W (k•P)-(k:K)*paramT W P):=by
   push_cast; ring
  rw [hdiff];exact (v.map_add _ _).trans (max_le hadd.2.2 hkmod)
theorem formal_nsmul_eq_zero_imp [DecidableEq K] {P:W.toAffine.Point} {m:ℕ}
  (hP:InFormal v W P) (hPne:P≠0) (hm:m•P=0) (hvm:v (m:K)=1) :
  False:=by
 cases P with
 | zero=>exact hPne rfl
 | some x y h =>
  set δ:=v (paramT W (.some x y h));have hδ_lt:δ<1:=formal_val_t_lt_one hI h hP;have hδ_pos:0<δ:=zero_lt_iff.mpr ((v.ne_zero_iff).mpr (bz hI h hP));have hmod:=(formal_t_nsmul_mod hI hP le_rfl hδ_lt m).2.2;rw [hm,paramT_zero,zero_sub,v.map_neg,map_mul,hvm,one_mul] at hmod
  have hδ2_lt:δ^2<δ:=by
   rw [sq]; simpa using mul_lt_mul_of_pos_left hδ_lt hδ_pos
  exact not_lt_of_ge hmod hδ2_lt
end Main
end HeliumLT.FormalGroup
end S_LocalFormalGroup
section S_Part2_CurveDivisors
open Polynomial Ideal Module
open scoped Polynomial.Bivariate nonZeroDivisors
namespace HeliumLT.CurveDiv
variable {F:Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
variable (W:WCr F) [W.IsElliptic]
abbrev fw:=W.toAffine.CoordinateRing
abbrev fz:=W.toAffine.FunctionField
instance instIsNoetherianCoordinateRing:IsNoetherianRing (fw W) :=
 isNoetherianRing_of_surjective F[X][Y] (fw W)
  (cMk W.toAffine) AdjoinRoot.mk_surjective
lemma au:Algebra.IsIntegral F[X] (fw W):=by
 haveI:Module.Finite F[X] (fw W) :=
  Module.Finite.of_basis (WCR.basis W.toAffine)
 exact Algebra.IsIntegral.of_finite F[X] (fw W)
lemma am (P:Ideal (fw W)) [P.IsPrime] (hP:P≠⊥) :
  P.IsMaximal:=by
 haveI:=au W
 have hp_ne:P.comap (aMp F[X] (fw W))≠⊥:=by
  intro hp0
  obtain ⟨a,haP,ha0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hP
  have h0:Algebra.norm F[X] a ∈ P.comap (aMp F[X] (fw W)):=by
   rw [iMc]
   obtain ⟨p,q,rfl⟩:=WCR.exists_smul_basis_eq a
   set conj:=(p-q*(C W.a₁*X+C W.a₃))•(1:fw W) +
    (-q)•cMk W.toAffine Y
   have hmul:(p•(1:fw W)+q•cMk W.toAffine Y) *
     conj=aMp F[X] (fw W) (Algebra.norm F[X]
      (p•(1:fw W)+q•cMk W.toAffine Y)):=by
    rw [WCR.norm_smul_basis];have h1:=WCR.smul_basis_mul_Y (W':=W.toAffine);dsimp only [conj]
    have hY2:(cMk W.toAffine Y)^2 =
      cMk W.toAffine
        (C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆) -
         C (C W.a₁*X+C W.a₃)*Y) :=
     AdjoinRoot.mk_eq_mk.mpr ⟨1,by rw [WeierstrassCurve.Affine.polynomial]; ring⟩
    have hY2':(cMk W.toAffine Y)^2 =
      (aMp F[X] (fw W)) X^3 +
      (aMp F[X] (fw W)) (C W.a₂)*(aMp F[X] (fw W)) X^2 +
      (aMp F[X] (fw W)) (C W.a₄)*(aMp F[X] (fw W)) X +
      (aMp F[X] (fw W)) (C W.a₆) -
      ((aMp F[X] (fw W)) (C W.a₁)*(aMp F[X] (fw W)) X +
       (aMp F[X] (fw W)) (C W.a₃)) *
        cMk W.toAffine Y:=by
     simpa [map_sub,map_mul,map_add,map_pow,cMk,WeierstrassCurve.toAffine] using hY2
    simp only [aSd,map_sub,map_mul,map_pow,map_add,map_neg,WeierstrassCurve.toAffine]
    linear_combination (-(aMp F[X] (fw W) q)^2)*hY2'
   rw [← hmul];exact P.mul_mem_right conj haP
  rw [hp0,Ideal.mem_bot] at h0;have hna:Algebra.norm F[X] a=0:=h0
  exact ha0 ((Algebra.norm_eq_zero_iff_of_basis
   (WCR.basis W.toAffine)).mp hna)
 haveI hp_prime:(P.comap (aMp F[X] (fw W))).IsPrime:=Ideal.IsPrime.comap _
 haveI hp_max:(P.comap (aMp F[X] (fw W))).IsMaximal :=
  Ideal.IsPrime.isMaximal hp_prime hp_ne
 exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P hp_max
theorem af (M:Ideal (fw W)) [hM:M.IsMaximal] :
  ∃ (x y:F) (h:W.toAffine.Nonsingular x y),
   M=WCR.XYIdeal W.toAffine x (C y):=by
 have:=au W
 have hp_max:(M.comap (aMp F[X] (fw W))).IsMaximal :=
  Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
 obtain ⟨g,hg⟩:=IsPrincipalIdealRing.principal (M.comap (aMp F[X] (fw W)))
 have hg_prime:Prime g:=by
  have hp_prime:(M.comap (aMp F[X] (fw W))).IsPrime:=hp_max.isPrime;rw [hg] at hp_prime
  have hg0:g≠0:=by
   intro h0; rw [h0,Submodule.span_zero_singleton] at hg
   have:(M.comap (aMp F[X] (fw W)))≠⊥:=by
    intro hb
    have h3:(⊥:Ideal F[X]).IsMaximal:=hb ▸ hp_max
    have htop:iSp ({X}:Set F[X])=⊤:=by
     by_contra hne
     have:=h3.eq_of_le hne bot_le
     have hX0:(X:F[X]) ∈ (⊥:Ideal F[X]):=this ▸ iSs (sMs X);exact X_ne_zero (Ideal.mem_bot.mp hX0)
    have h1:(1:F[X]) ∈ iSp ({X}:Set F[X]):=by rw [htop]; trivial
    exact not_isUnit_X (isUnit_of_dvd_one (iMs.mp h1))
   exact this hg
  exact (Ideal.span_singleton_prime hg0).mp hp_prime
 obtain ⟨x,hx_assoc⟩:∃ x:F,Associated g (X-C x):=by
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root g (by
   intro h0
   have hnd:g.natDegree=0:=by
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero,h0]
   exact hg_prime.not_isUnit (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hnd]
    exact (isUnit_iff_ne_zero.mpr (by
     intro hc; apply hg_prime.ne_zero
     rw [Polynomial.eq_C_of_natDegree_eq_zero hnd,hc,map_zero])).map C))
  have hdvd:(X-C x)∣g:=dvd_iff_isRoot.mpr hx
  obtain ⟨q,hq⟩:=hdvd
  have h4:IsUnit q:=by
   rcases hg_prime.irreducible.isUnit_or_isUnit hq with h1|h2
   · exact absurd h1 (Polynomial.not_isUnit_X_sub_C x)
   · exact h2
  exact ⟨x,h4.unit⁻¹,by rw [hq,mul_assoc]; simp⟩
 have hX_mem:cXX W.toAffine x ∈ M:=by
  have hmem:X-C x ∈ M.comap (aMp F[X] (fw W)):=by
   rw [hg,iMs];exact hx_assoc.dvd
  exact hmem
 letI:Field (fw W⧸M):=Ideal.Quotient.field M
 haveI:Module.Finite F (fw W⧸M):=by
  classical
  have:Module.Finite F[X] (fw W) :=
   Module.Finite.of_basis (WCR.basis W.toAffine)
  let ybar:fw W⧸M:=qMk M
   (cMk W.toAffine Y)
  refine ⟨⟨({1,ybar}:Finset (fw W⧸M)),?_⟩⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨a,rfl⟩:=qSj z
  obtain ⟨p,q,rfl⟩:=WCR.exists_smul_basis_eq a
  have h6:qMk M (aMp F[X] (fw W) p) =
    algebraMap F (fw W⧸M) (p.eval x):=by
   have hdiv:(X-C x)∣(p-C (p.eval x)):=dvd_iff_isRoot.mpr (by simp)
   obtain ⟨r,hr⟩:=hdiv
   have hsub:p=C (p.eval x)+(X-C x)*r:=by linear_combination hr
   conv_lhs=>rw [hsub]
   rw [map_add,map_mul,map_add,map_mul,show qMk M (aMp F[X] (fw W) (X-C x))=0 from
     qZr.mpr hX_mem,zero_mul,add_zero]
   rfl
  have h7:qMk M (aMp F[X] (fw W) q) =
    algebraMap F (fw W⧸M) (q.eval x):=by
   have hdiv:(X-C x)∣(q-C (q.eval x)):=dvd_iff_isRoot.mpr (by simp)
   obtain ⟨r,hr⟩:=hdiv
   have hsub:q=C (q.eval x)+(X-C x)*r:=by linear_combination hr
   conv_lhs=>rw [hsub]
   rw [map_add,map_mul,map_add,map_mul,show qMk M (aMp F[X] (fw W) (X-C x))=0 from
     qZr.mpr hX_mem,zero_mul,add_zero]
   rfl
  simp only [WCR.smul,map_add,map_mul,mul_one]
  change qMk M (aMp F[X] (fw W) p) +
    qMk M (aMp F[X] (fw W) q)*ybar ∈ _
  rw [h6,h7]
  refine Submodule.add_mem _ ?_ ?_
  ·
   rw [← mul_one (aMp F _ _),← aSd]
   exact Submodule.smul_mem _ (p.eval x)
    (Submodule.subset_span (show (1:fw W⧸M) ∈ (({1,ybar}:Finset _):Set _) by simp))
  ·
   rw [← aSd]
   exact Submodule.smul_mem _ (q.eval x)
    (Submodule.subset_span (show ybar ∈ (({1,ybar}:Finset _):Set _) by simp))
 haveI:Algebra.IsIntegral F (fw W⧸M):=Algebra.IsIntegral.of_finite F _
 have hsurj:fSu (algebraMap F (fw W⧸M)) :=
  IsAlgClosed.algebraMap_bijective_of_isIntegral.2
 obtain ⟨y,hy⟩:=hsurj (qMk M
  (cMk W.toAffine Y))
 have hY_mem:WCR.YClass W.toAffine (C y) ∈ M:=by
  rw [WCR.YClass,map_sub];rw [← qZr,map_sub,← hy];exact sub_self _
 have hle:WCR.XYIdeal W.toAffine x (C y)≤M:=by
  rw [WCR.XYIdeal,Ideal.span_le]
  rintro z (rfl|rfl) <;> assumption
 have heq:W.toAffine.Equation x y:=by
  rw [eIf];apply (algebraMap F (fw W⧸M)).injective
  have hpoly:qMk M
    (cMk W.toAffine W.toAffine.polynomial)=0:=by
   rw [AdjoinRoot.mk_self,map_zero]
  have h8:qMk M (cXX W.toAffine x)=0 :=
   qZr.mpr hX_mem
  have h9:qMk M (WCR.YClass W.toAffine (C y))=0 :=
   qZr.mpr hY_mem
  have hd:qMk M (cMk W.toAffine (C X)) =
    algebraMap F (fw W⧸M) x:=by
   have:cXX W.toAffine x =
     cMk W.toAffine (C X) -
      aMp F (fw W) x:=by
    simp [cXX,map_sub]; rfl
   rw [this,map_sub] at h8;exact sub_eq_zero.mp h8
  have he:qMk M (cMk W.toAffine Y) =
    algebraMap F (fw W⧸M) y:=hy.symm
  change qMk M (cMk W.toAffine
   (Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
    C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)))=0 at hpoly
  simp only [map_sub,map_add,map_mul,map_pow,hd,he] at hpoly
  have hpoly':algebraMap F (fw W⧸M)
    (y^2+W.toAffine.a₁*x*y+W.toAffine.a₃*y -
     (x^3+W.toAffine.a₂*x^2+W.toAffine.a₄*x+W.toAffine.a₆))=0:=by
   have ha:∀ c:F,qMk M
     (cMk W.toAffine (C (C c))) =
     algebraMap F (fw W⧸M) c:=fun _=>rfl
   simp_rw [ha] at hpoly
   simp only [map_sub,map_add,map_mul,map_pow]
   linear_combination hpoly
  rw [map_sub] at hpoly';exact sub_eq_zero.mp hpoly'
 have hns:W.toAffine.Nonsingular x y :=
  eNs.mp heq
 have h5:(WCR.XYIdeal W.toAffine x (C y)).IsMaximal:=by
  have hval:(W.toAffine.polynomial.eval (C y)).eval x=0:=by
   change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
    C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
    (C y)).eval x=0
   simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
   linear_combination (W.toAffine.equation_iff x y).mp heq
  let e:=qXY hval
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
   (e.toRingEquiv.toMulEquiv.isField (Field.toIsField F))
 exact ⟨x,y,hns,h5.eq_of_le hM.ne_top hle |>.symm⟩
instance isDVR_localization_XYIdeal (x y:F) (h:W.toAffine.Nonsingular x y) :
  let M:=WCR.XYIdeal W.toAffine x (C y)
  haveI:M.IsMaximal:=by
   have hval:(W.toAffine.polynomial.eval (C y)).eval x=0:=by
    rw [WeierstrassCurve.Affine.polynomial];simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    linear_combination (W.toAffine.equation_iff x y).mp h.1
   let e:=qXY hval
   exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
    (e.toRingEquiv.toMulEquiv.isField (Field.toIsField F))
  DVR (lAt M):=by
 dsimp only
 set M:=WCR.XYIdeal W.toAffine x (C y)
 have hM:M.IsMaximal:=by
  have hval:(W.toAffine.polynomial.eval (C y)).eval x=0:=by
   rw [WeierstrassCurve.Affine.polynomial];simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
   linear_combination (W.toAffine.equation_iff x y).mp h.1
  let e:=qXY hval
  exact Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
   (e.toRingEquiv.toMulEquiv.isField (Field.toIsField F))
 haveI:M.IsPrime:=hM.isPrime
 have h9:M≠⊥:=by
  intro hb
  have hx_mem:cXX W.toAffine x ∈ M :=
   iSs (by simp)
  rw [hb,Ideal.mem_bot] at hx_mem;exact WCR.XClass_ne_zero x hx_mem
 have h2:¬ IsField (lAt M):=by
  intro hf
  have hd:aMp (fw W) (lAt M)
    (cXX W.toAffine x)≠0:=by
   intro h0
   exact WCR.XClass_ne_zero x
    (IsLocalization.injective (lAt M) M.primeCompl_le_nonZeroDivisors
     (by simpa using h0))
  have hX_mem:aMp (fw W) (lAt M)
    (cXX W.toAffine x) ∈
    mId (lAt M) :=
   (tMM (lAt M) M _).mpr
    (iSs (by simp))
  obtain ⟨u,hu⟩:=hf.mul_inv_cancel hd
  have h1:(1:lAt M) ∈ mId (lAt M) :=
   hu ▸ Ideal.mul_mem_right u _ hX_mem
  exact (mId.isMaximal _).ne_top (iEt _ h1 isUnit_one)
 have h7:IsNoetherianRing (lAt M) :=
  IsLocalization.isNoetherianRing M.primeCompl (lAt M) inferInstance
 have h8:(mId (lAt M)).IsPrincipal:=by
  set X0:fw W:=cXX W.toAffine x;set Y0:fw W:=WCR.YClass W.toAffine (C y)
  set uY:fw W:=Y0+aMp F (fw W) (2*y+W.a₁*x+W.a₃) +
   aMp F (fw W) W.a₁*X0
  set uX:fw W:=X0^2+aMp F (fw W) (3*x+W.a₂)*X0 +
   aMp F (fw W) (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)
  have hrel:Y0*uY=X0*uX:=by
   have heq:y^2+W.a₁*x*y+W.a₃*y -
     (x^3+W.a₂*x^2+W.a₄*x+W.a₆)=0:=by
    have:=(W.toAffine.equation_iff x y).mp h.1; linear_combination this
   have hpoly:cMk W.toAffine
     W.toAffine.polynomial=0:=AdjoinRoot.mk_self
   change cMk W.toAffine _=0 at hpoly;dsimp only [uY,uX,X0,Y0,cXX,WCR.YClass]
   have halg:∀ c:F,aMp F (fw W) c =
     cMk W.toAffine (C (C c)):=fun _=>rfl
   simp_rw [halg]
   have h3:cMk W.toAffine
     (Y^2+C (C W.a₁*X+C W.a₃)*Y -
      C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆))=0:=hpoly
   have hsub:=congrArg (cMk W.toAffine)
    (show (Y-C (C y))*((Y-C (C y))+C (C (2*y+W.a₁*x+W.a₃)) +
      C (C W.a₁)*C (X-C x)) -
     C (X-C x)*(C (X-C x)^2+C (C (3*x+W.a₂))*C (X-C x) +
      C (C (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y))) =
     (Y^2+C (C W.a₁*X+C W.a₃)*Y -
      C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)) -
     C (C (y^2+W.a₁*x*y+W.a₃*y -
      (x^3+W.a₂*x^2+W.a₄*x+W.a₆))) by
     simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]; ring)
   have h4:cMk W.toAffine
     ((Y^2+C (C W.a₁*X+C W.a₃)*Y -
      C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)) -
     C (C (y^2+W.a₁*x*y+W.a₃*y -
      (x^3+W.a₂*x^2+W.a₄*x+W.a₆))))=0:=by
    rw [map_sub,h3,heq,map_zero,map_zero,map_zero,sub_zero]
   rw [h4] at hsub
   exact sub_eq_zero.mp (by
    have hL:cMk W.toAffine
      ((Y-C (C y))*(Y-C (C y)+C (C (2*y+W.a₁*x+W.a₃)) +
       C (C W.a₁)*C (X-C x)) -
      C (X-C x)*(C (X-C x)^2+C (C (3*x+W.a₂))*C (X-C x) +
       C (C (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)))) =
      (cMk W.toAffine (Y-C (C y))) *
       (cMk W.toAffine (Y-C (C y)) +
        cMk W.toAffine (C (C (2*y+W.a₁*x+W.a₃))) +
        cMk W.toAffine (C (C W.a₁)) *
         cMk W.toAffine (C (X-C x))) -
      cMk W.toAffine (C (X-C x)) *
       (cMk W.toAffine (C (X-C x))^2 +
        cMk W.toAffine (C (C (3*x+W.a₂))) *
         cMk W.toAffine (C (X-C x)) +
        cMk W.toAffine
         (C (C (3*x^2+2*W.a₂*x+W.a₄-W.a₁*y)))):=by
     simp only [map_sub,map_add,map_mul,map_pow]
    rw [← hL]; exact hsub)
  have hX_mem:X0 ∈ M:=iSs (by simp [X0])
  have hY_mem:Y0 ∈ M:=iSs (by simp [Y0])
  have h6:mId (lAt M) =
    M.map (aMp (fw W) (lAt M)) :=
   (mEm M (lAt M)).symm
  have h5:∀ (c:F) (z:fw W),c≠0→z ∈ M →
    z+aMp F (fw W) c ∉ M:=by
   intro c z hc hz hmem
   have hc_mem:aMp F (fw W) c ∈ M:=by
    simpa using M.sub_mem hmem hz
   have h1:(1:fw W) ∈ M:=by
    have:=M.mul_mem_right (aMp F (fw W) c⁻¹) hc_mem
    rwa [← map_mul,mul_inv_cancel₀ hc,map_one] at this
   exact hM.ne_top (iEt M h1 isUnit_one)
  rcases (WeierstrassCurve.Affine.nonsingular_iff' .. |>.mp h).2 with hWX|hWY
  ·
   have hWX':3*x^2+2*W.a₂*x+W.a₄-W.a₁*y≠0:=fun h0 =>
    hWX (by linear_combination -h0)
   have huX_nm:uX ∉ M:=by
    have hz:X0^2+aMp F (fw W) (3*x+W.a₂)*X0 ∈ M :=
     M.add_mem (M.pow_mem_of_mem hX_mem 2 two_pos) (M.mul_mem_left _ hX_mem)
    exact h5 _ _ hWX' hz
   have huX_unit:IsUnit (aMp (fw W) (lAt M) uX) :=
    IsLocalization.map_units (lAt M) (⟨uX,huX_nm⟩:M.primeCompl)
   refine ⟨⟨aMp (fw W) (lAt M) Y0,?_⟩⟩
   rw [h6]
   change Ideal.map (aMp (fw W) (lAt M)) (iSp {X0,Y0})=_
   rw [Ideal.map_span];apply le_antisymm
   ·
    rw [Ideal.span_le]
    rintro _ ⟨a,ha,rfl⟩
    rcases ha with rfl|rfl
    ·
     rw [SetLike.mem_coe,iMs]
     have hmul:aMp (fw W) (lAt M) X0 *
       aMp (fw W) (lAt M) uX =
       aMp (fw W) (lAt M) Y0 *
       aMp (fw W) (lAt M) uY:=by
      rw [← map_mul,← map_mul,hrel]
     refine ⟨aMp (fw W) (lAt M) uY*↑huX_unit.unit⁻¹,?_⟩
     apply mul_right_cancel₀ huX_unit.ne_zero
     rw [hmul,show aMp (fw W) (lAt M) Y0 *
       (aMp (fw W) (lAt M) uY*↑huX_unit.unit⁻¹) *
       aMp (fw W) (lAt M) uX =
       aMp (fw W) (lAt M) Y0 *
       aMp (fw W) (lAt M) uY *
       (↑huX_unit.unit⁻¹*↑huX_unit.unit) by
       simp only [IsUnit.unit_spec]; ring,Units.inv_mul,mul_one]
    · exact iSs (sMs _)
   ·
    rw [Ideal.span_le]
    rintro _ rfl
    exact iSs ⟨Y0,by simp,rfl⟩
  ·
   have huY_nm:uY ∉ M:=by
    have hz:Y0+aMp F (fw W) W.a₁*X0 ∈ M :=
     M.add_mem hY_mem (M.mul_mem_left _ hX_mem)
    have h':uY=(Y0+aMp F (fw W) W.a₁*X0) +
      aMp F (fw W) (2*y+W.a₁*x+W.a₃):=by dsimp only [uY]; ring
    rw [h'];exact h5 _ _ hWY hz
   have huY_unit:IsUnit (aMp (fw W) (lAt M) uY) :=
    IsLocalization.map_units (lAt M) (⟨uY,huY_nm⟩:M.primeCompl)
   refine ⟨⟨aMp (fw W) (lAt M) X0,?_⟩⟩
   rw [h6]
   change Ideal.map (aMp (fw W) (lAt M)) (iSp {X0,Y0})=_
   rw [Ideal.map_span];apply le_antisymm
   ·
    rw [Ideal.span_le]
    rintro _ ⟨a,ha,rfl⟩
    rcases ha with rfl|rfl
    · exact iSs (sMs _)
    ·
     rw [SetLike.mem_coe,iMs]
     have hmul:aMp (fw W) (lAt M) Y0 *
       aMp (fw W) (lAt M) uY =
       aMp (fw W) (lAt M) X0 *
       aMp (fw W) (lAt M) uX:=by
      rw [← map_mul,← map_mul,hrel]
     refine ⟨aMp (fw W) (lAt M) uX*↑huY_unit.unit⁻¹,?_⟩
     apply mul_right_cancel₀ huY_unit.ne_zero
     rw [hmul,show aMp (fw W) (lAt M) X0 *
       (aMp (fw W) (lAt M) uX*↑huY_unit.unit⁻¹) *
       aMp (fw W) (lAt M) uY =
       aMp (fw W) (lAt M) X0 *
       aMp (fw W) (lAt M) uX *
       (↑huY_unit.unit⁻¹*↑huY_unit.unit) by
       simp only [IsUnit.unit_spec]; ring,Units.inv_mul,mul_one]
   ·
    rw [Ideal.span_le]
    rintro _ rfl
    exact iSs ⟨X0,by simp,rfl⟩
 exact ((IsDiscreteValuationRing.TFAE (lAt M) h2).out 0 4).mpr h8
instance instIsDedekindDomainCoordinateRing:IsDedekindDomain (fw W):=by
 have h0:IsDedekindDomainDvr (fw W) :=
  {
   is_dvr_at_nonzero_prime:=fun P hP hPprime=>by
    haveI:=hPprime
    haveI:P.IsMaximal:=am W P hP
    obtain ⟨x,y,hns,hPeq⟩:=af W P
    subst hPeq
    exact isDVR_localization_XYIdeal W x y hns }
 exact h0.isDedekindDomain
section Divisors
open IsDedekindDomain
open scoped WithZero nonZeroDivisors
noncomputable def e8 (W:WCr F) {x y:F}
  (h:W.toAffine.Nonsingular x y):H1s (fw W) where
 asIdeal:=WCR.XYIdeal W.toAffine x (C y)
 isPrime:=by
  have hval:(W.toAffine.polynomial.eval (C y)).eval x=0:=by
   change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
    C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
    (C y)).eval x=0
   simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
   linear_combination (W.toAffine.equation_iff x y).mp h.1
  let e:=qXY hval
  have hmax:(WCR.XYIdeal W.toAffine x (C y)).IsMaximal :=
   Ideal.Quotient.maximal_ideal_iff_isField_quotient _ |>.mpr
    (e.toRingEquiv.toMulEquiv.isField (Field.toIsField F))
  exact hmax.isPrime
 ne_bot:=by
  intro hb
  have hx_mem:cXX W.toAffine x ∈
    WCR.XYIdeal W.toAffine x (C y) :=
   iSs (by simp)
  rw [hb,Ideal.mem_bot] at hx_mem;exact WCR.XClass_ne_zero x hx_mem
noncomputable def f6 (W:WCr F) [W.IsElliptic] {x y:F}
  (h:W.toAffine.Nonsingular x y) (f:fz W):ℤ :=
 if hf:(e8 W h).valuation (fz W) f=0 then 0
 else -mTa (wUz hf)
noncomputable def e9 (W:WCr F) (a:fw W):ℤ :=
 -(Algebra.norm F[X] a).natDegree
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma du {a b:fw W} (ha:a≠0) (hb:b≠0) :
  e9 W (a*b)=e9 W a+e9 W b:=by
 have hna:Algebra.norm F[X] a≠0 :=
  mt (Algebra.norm_eq_zero_iff_of_basis (WCR.basis W.toAffine)).mp ha
 have hnb:Algebra.norm F[X] b≠0 :=
  mt (Algebra.norm_eq_zero_iff_of_basis (WCR.basis W.toAffine)).mp hb
 simp only [e9,map_mul,Polynomial.natDegree_mul hna hnb];push_cast; ring
omit [IsAlgClosed F] [W.IsElliptic] in
lemma bc (p q:F[X]) (h:p≠0∨q≠0) :
  e9 W (p•(1:fw W)+q•cMk W.toAffine Y) =
   -max (if p=0 then (0:ℤ) else 2*(p.natDegree:ℤ))
      (if q=0 then (0:ℤ) else 2*(q.natDegree:ℤ)+3):=by
 have hdeg:=WCR.degree_norm_smul_basis (W':=W.toAffine) p q
 have h1:(2:ℕ)•(⊥:WithBot ℕ)=⊥:=by
  change (⊥:WithBot ℕ)+(⊥+0)=⊥; simp
 simp only [e9]
 congr 1
 rcases eq_or_ne p 0 with rfl|hp
 ·
  rcases eq_or_ne q 0 with rfl|hq
  · exfalso; exact h.elim (fun h=>h rfl) (fun h=>h rfl)
  ·
   rw [zero_smul,zero_add] at hdeg ⊢;rw [Polynomial.degree_zero,h1,max_eq_right bot_le,pDe hq] at hdeg
   have hdeg':(Algebra.norm F[X] (q•cMk W.toAffine Y)).degree =
     ((2*q.natDegree+3:ℕ):WithBot ℕ):=by
    convert hdeg using 1
    simp only [nsmul_eq_mul,Nat.cast_ofNat]; norm_cast
   have h2:Algebra.norm F[X] (q•cMk W.toAffine Y)≠0:=by
    intro h0; rw [h0,degree_zero] at hdeg'; exact WithBot.bot_ne_coe hdeg'
   rw [pDe h2] at hdeg'
   have hnat:(Algebra.norm F[X] (q•cMk W.toAffine Y)).natDegree =
     2*q.natDegree+3:=WithBot.coe_injective hdeg'
   simp only [ite_true,if_neg hq,hnat,max_eq_right (by omega:(0:ℤ)≤2*(q.natDegree:ℤ)+3)]
   push_cast; ring
 ·
  rcases eq_or_ne q 0 with rfl|hq
  ·
   rw [zero_smul,add_zero] at hdeg ⊢;rw [Polynomial.degree_zero,h1,show (⊥:WithBot ℕ)+3=⊥ from WithBot.bot_add 3,max_eq_left bot_le,pDe hp] at hdeg
   have hdeg':(Algebra.norm F[X] (p•(1:fw W))).degree =
     ((2*p.natDegree:ℕ):WithBot ℕ):=by
    convert hdeg using 1
    simp only [nsmul_eq_mul,Nat.cast_ofNat]; norm_cast
   have h2:Algebra.norm F[X] (p•(1:fw W))≠0:=by
    intro h0; rw [h0,degree_zero] at hdeg'; exact WithBot.bot_ne_coe hdeg'
   rw [pDe h2] at hdeg'
   have hnat:(Algebra.norm F[X] (p•(1:fw W))).natDegree=2*p.natDegree :=
    WithBot.coe_injective hdeg'
   simp only [ite_true,if_neg hp,hnat,max_eq_left (by omega:(0:ℤ)≤2*(p.natDegree:ℤ))]
   push_cast; ring
  ·
   rw [pDe hp,pDe hq] at hdeg
   have hdeg':(Algebra.norm F[X]
     (p•(1:fw W)+q•cMk W.toAffine Y)).degree =
     ((max (2*p.natDegree) (2*q.natDegree+3):ℕ):WithBot ℕ):=by
    convert hdeg using 1
    simp only [nsmul_eq_mul,Nat.cast_ofNat]; norm_cast
   have h2:Algebra.norm F[X]
     (p•(1:fw W)+q•cMk W.toAffine Y)≠0:=by
    intro h0; rw [h0,degree_zero] at hdeg'; exact WithBot.bot_ne_coe hdeg'
   rw [pDe h2] at hdeg'
   have hnat:(Algebra.norm F[X]
     (p•(1:fw W)+q•cMk W.toAffine Y)).natDegree =
     max (2*p.natDegree) (2*q.natDegree+3):=WithBot.coe_injective hdeg'
   simp only [if_neg hp,if_neg hq,hnat];push_cast; omega
noncomputable def gd (W:WCr F) (f:fz W):ℤ :=
 if hf:f=0 then 0
 else
  let ab:=dSj (A:=fw W) f
  e9 W ab.choose-e9 W ab.choose_spec.choose
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma fo {a b:fw W} (ha:a≠0) (hb:b≠0) :
  gd W (aMp (fw W) (fz W) a /
   aMp (fw W) (fz W) b)=e9 W a-e9 W b:=by
 have hbi:aMp (fw W) (fz W) b≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj (fw W) (fz W))
   (mem_nonZeroDivisors_of_ne_zero hb)
 have hai:aMp (fw W) (fz W) a≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj (fw W) (fz W))
   (mem_nonZeroDivisors_of_ne_zero ha)
 have hf:aMp (fw W) (fz W) a /
   aMp (fw W) (fz W) b≠0:=div_ne_zero hai hbi
 simp only [gd,dif_neg hf]
 set ab:=dSj (A:=fw W)
  (aMp (fw W) (fz W) a/aMp (fw W) (fz W) b)
 set a':=ab.choose;set b':=ab.choose_spec.choose;have hb'_mem:=ab.choose_spec.choose_spec.1;have hdiv_eq:=ab.choose_spec.choose_spec.2;have hb'0:b'≠0:=nonZeroDivisors.ne_zero hb'_mem
 have h1:a'*b=a*b':=by
  apply fIj (fw W) (fz W)
  rw [map_mul,map_mul]
  have hb'i:aMp (fw W) (fz W) b'≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj (fw W) (fz W)) hb'_mem
  exact (div_eq_div_iff hb'i hbi).mp hdiv_eq
 have ha'0:a'≠0:=by
  intro h0; rw [h0,zero_mul] at h1
  exact mul_ne_zero ha hb'0 h1.symm
 have:=congrArg (e9 W) h1
 rw [du (W:=W) ha'0 hb,du (W:=W) ha hb'0] at this;change e9 W a' - e9 W b'=e9 W a-e9 W b;omega
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma c3 {a:fw W} (ha:a≠0) :
  gd W (aMp (fw W) (fz W) a)=e9 W a:=by
 have:=fo (W:=W) ha one_ne_zero
 simp only [map_one,div_one,e9,natDegree_one,Nat.cast_zero,neg_zero,sub_zero] at this;exact this
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma fp {f g:fz W} (hf:f≠0) (hg:g≠0) :
  gd W (f*g)=gd W f+gd W g:=by
 obtain ⟨a,b,hb,rfl⟩:=dSj (A:=fw W) f
 obtain ⟨c,d,hd,rfl⟩:=dSj (A:=fw W) g
 have hb0:=nonZeroDivisors.ne_zero hb;have hd0:=nonZeroDivisors.ne_zero hd
 have ha0:a≠0:=fun h0=>hf (by simp [h0])
 have hc0:c≠0:=fun h0=>hg (by simp [h0])
 rw [div_mul_div_comm,← map_mul,← map_mul,fo (W:=W) (mul_ne_zero ha0 hc0) (mul_ne_zero hb0 hd0),fo (W:=W) ha0 hb0,fo (W:=W) hc0 hd0,du (W:=W) ha0 hc0,du (W:=W) hb0 hd0];ring
omit [IsAlgClosed F] [W.IsElliptic] in
lemma c4 {f g:fz W} (hf:f≠0) (hg:g≠0) (hfg:f+g≠0) :
  min (gd W f) (gd W g)≤gd W (f+g):=by
 obtain ⟨a,b,hb,rfl⟩:=dSj (A:=fw W) f
 obtain ⟨c,d,hd,rfl⟩:=dSj (A:=fw W) g
 have hb0:=nonZeroDivisors.ne_zero hb;have hd0:=nonZeroDivisors.ne_zero hd
 have ha0:a≠0:=fun h0=>hf (by simp [h0])
 have hc0:c≠0:=fun h0=>hg (by simp [h0])
 have h3:∀ {u v:fw W},u≠0→v≠0→u+v≠0 →
   min (e9 W u) (e9 W v)≤e9 W (u+v):=by
  intro u v hu hv huv
  obtain ⟨pu,qu,rfl⟩:=WCR.exists_smul_basis_eq u
  obtain ⟨pv,qv,rfl⟩:=WCR.exists_smul_basis_eq v
  have h8:pu≠0∨qu≠0:=by
   by_contra h; push Not at h; exact hu (by simp [h.1,h.2])
  have h9:pv≠0∨qv≠0:=by
   by_contra h; push Not at h; exact hv (by simp [h.1,h.2])
  have hadd_eq:(pu•(1:fw W)+qu•cMk W.toAffine Y) +
    (pv•1+qv•cMk W.toAffine Y) =
    (pu+pv)•1+(qu+qv)•cMk W.toAffine Y:=by
   simp only [add_smul]; abel
  have h4:pu+pv≠0∨qu+qv≠0:=by
   by_contra h; push Not at h; exact huv (by rw [hadd_eq]; simp [h.1,h.2])
  rw [hadd_eq,bc W _ _ h4,bc W _ _ h8,bc W _ _ h9]
  have h5:(if pu+pv=0 then (0:ℤ) else 2*(pu+pv).natDegree) ≤
    max (if pu=0 then (0:ℤ) else 2*pu.natDegree)
      (if pv=0 then (0:ℤ) else 2*pv.natDegree):=by
   by_cases h1:pu=0 <;> by_cases h2:pv=0
   · simp [h1,h2]
   · simp [h1,h2]
   · simp [h1,h2]
   ·
    by_cases h0:pu+pv=0
    · simp only [if_pos h0,if_neg h1,if_neg h2]; omega
    ·
     simp only [if_neg h0,if_neg h1,if_neg h2]
     have hle:((pu+pv).natDegree:ℤ)≤max (pu.natDegree:ℤ) (pv.natDegree:ℤ):=by
      exact_mod_cast natDegree_add_le pu pv
     omega
  have h6:(if qu+qv=0 then (0:ℤ) else 2*(qu+qv).natDegree+3) ≤
    max (if qu=0 then (0:ℤ) else 2*qu.natDegree+3)
      (if qv=0 then (0:ℤ) else 2*qv.natDegree+3):=by
   by_cases h1:qu=0 <;> by_cases h2:qv=0
   · simp [h1,h2]
   · simp [h1,h2]
   · simp [h1,h2]
   ·
    by_cases h0:qu+qv=0
    · simp only [if_pos h0,if_neg h1,if_neg h2]; omega
    ·
     simp only [if_neg h0,if_neg h1,if_neg h2]
     have hle:((qu+qv).natDegree:ℤ)≤max (qu.natDegree:ℤ) (qv.natDegree:ℤ):=by
      exact_mod_cast natDegree_add_le qu qv
     omega
  omega
 have hbi:aMp (fw W) (fz W) b≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) hb
 have hdi:aMp (fw W) (fz W) d≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) hd
 have hadd_eq:aMp (fw W) (fz W) a/aMp (fw W) (fz W) b +
   aMp (fw W) (fz W) c/aMp (fw W) (fz W) d =
   aMp (fw W) (fz W) (a*d+c*b) /
   aMp (fw W) (fz W) (b*d):=by
  rw [map_add,map_mul,map_mul,map_mul]; field_simp [hbi,hdi]
 have h7:a*d+c*b≠0:=fun h0=>hfg (by rw [hadd_eq,h0,map_zero,zero_div])
 rw [hadd_eq,fo (W:=W) h7 (mul_ne_zero hb0 hd0),fo (W:=W) ha0 hb0,fo (W:=W) hc0 hd0,du (W:=W) hb0 hd0];have ha:=h3 (mul_ne_zero ha0 hd0) (mul_ne_zero hc0 hb0) h7;rw [du (W:=W) ha0 hd0,du (W:=W) hc0 hb0] at ha;omega
noncomputable def gf (W:WCr F):Valuation (fz W) ℤᵐ⁰ where
 toFun f:=if f=0 then 0 else WithZero.coe (mOa (-gd W f))
 map_zero':=by simp
 map_one':=by
  simp only [one_ne_zero,ite_false]
  have:gd W 1=0:=by
   simpa [map_one,e9,natDegree_one] using c3 (W:=W) one_ne_zero
  simp [this]
 map_mul' f g:=by
  by_cases hf:f=0
  · simp [hf]
  ·
   by_cases hg:g=0
   · simp [hg]
   ·
    simp only [mul_ne_zero hf hg,hf,hg,ite_false,fp (W:=W) hf hg,neg_add_rev];rw [← WithZero.coe_mul,← ofAdd_add]
    congr 2; ring
 map_add_le_max' f g:=by
  by_cases hf:f=0
  · simp [hf]
  ·
   by_cases hg:g=0
   · simp [hg]
   ·
    by_cases hfg:f+g=0
    · simp [hfg]
    ·
     simp only [hfg,hf,hg,ite_false];have h:=c4 (W:=W) hf hg hfg
     rcases le_total (gd W f) (gd W g) with hle|hle
     ·
      rw [min_eq_left hle] at h
      refine le_trans ?_ (le_max_left _ _)
      exact wLe.mpr (by exact_mod_cast neg_le_neg h)
     ·
      rw [min_eq_right hle] at h
      refine le_trans ?_ (le_max_right _ _)
      exact wLe.mpr (by exact_mod_cast neg_le_neg h)
omit [IsAlgClosed F] [W.IsElliptic] in
lemma cc (c:F) :
  gf W (aMp F (fz W) c)≤1:=by
 by_cases hc:c=0
 · simp [hc]
 ·
  simp only [gf,Valuation.coe_mk,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
  have hci:aMp F (fz W) c≠0:=by
   simpa using (aMp F (fz W)).injective.ne hc
  rw [if_neg hci]
  have heq:aMp F (fz W) c =
    aMp (fw W) (fz W) (aMp F (fw W) c):=rfl
  rw [heq,c3 (W:=W) (by
   intro h0; exact hci (by rw [heq,h0,map_zero]))]
  have hdeg0:e9 W (aMp F (fw W) c)=0:=by
   have hsmul:aMp F (fw W) c =
     (pCC c)•(1:fw W) +
     (0:F[X])•cMk W.toAffine Y:=by
    simp [aSd]; rfl
   rw [hsmul,bc W (pCC c) 0 (Or.inl (by simp [hc]))]
   simp [Polynomial.C_ne_zero.mpr hc]
  simp [hdeg0]
noncomputable def gj (W:WCr F) [W.IsElliptic] (P:W.toAffine.Point) (f:fz W):ℤ :=
 match P with
 | .zero=>gd W f
 | .some _ _ h=>f6 W h f
theorem aw {f:fz W}
  (hfin:∀ (x y:F) (h:W.toAffine.Nonsingular x y),0≤f6 W h f)
  (hinf:0≤gd W f) :
  ∃ c:F,aMp F (fz W) c=f:=by
 by_cases hf0:f=0
 · exact ⟨0,by simp [hf0]⟩
 have h2:∀ v:H1s (fw W),v.valuation (fz W) f≤1:=by
  intro v
  haveI:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
  obtain ⟨x,y,hns,hveq⟩:=af W v.asIdeal
  have hv_eq:v=e8 W hns:=HeightOneSpectrum.ext hveq;rw [hv_eq];have hnn:=hfin x y hns;dsimp only [f6] at hnn
  by_cases hv0:(e8 W hns).valuation (fz W) f=0
  · rw [hv0]; exact zero_le
  ·
   have hnn':0≤-mTa (wUz hv0):=by
    have h1:(if h:(e8 W hns).valuation (fz W) f=0 then 0
      else -mTa (wUz h)) =
      -mTa (wUz hv0):=dif_neg hv0
    linarith [hnn]
   have h3:(e8 W hns).valuation (fz W) f =
     WithZero.coe (wUz hv0):=(wCu hv0).symm
   rw [h3]
   exact wLe.mpr (by
    have:mTa (wUz hv0)≤0:=by omega
    exact_mod_cast this)
 obtain ⟨a,ha⟩:∃ a:fw W,aMp (fw W) (fz W) a=f :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one (fz W) f h2
 have ha0:a≠0:=fun h0=>hf0 (by rw [← ha,h0,map_zero])
 rw [← ha,c3 (W:=W) ha0] at hinf
 obtain ⟨p,q,rfl⟩:=WCR.exists_smul_basis_eq a
 have hpq:p≠0∨q≠0:=by
  by_contra h; push Not at h; exact ha0 (by simp [h.1,h.2])
 rw [bc W p q hpq] at hinf
 have hq0:q=0:=by
  by_contra hq
  simp only [if_neg hq] at hinf;omega
 subst hq0
 have hp0:p≠0:=hpq.resolve_right (by simp)
 have hpd:p.natDegree=0:=by
  simp only [if_neg hp0,ite_true] at hinf;omega
 refine ⟨p.coeff 0,?_⟩
 rw [← ha,Polynomial.eq_C_of_natDegree_eq_zero hpd,zero_smul,add_zero];simp [aSd]; rfl
end Divisors
end HeliumLT.CurveDiv
end S_Part2_CurveDivisors
section S_Part2c_DivisorTheory
namespace HeliumLT.CurveDiv
open Polynomial IsDedekindDomain
open scoped Polynomial.Bivariate WithZero nonZeroDivisors
variable {F:Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
 (W:WCr F) [W.IsElliptic]
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
private lemma cd (W:WCr F) :
  Polynomial.eval₂ (AdjoinRoot.of W.toAffine.polynomial)
   (-AdjoinRoot.root W.toAffine.polynomial -
    AdjoinRoot.of W.toAffine.polynomial (C W.toAffine.a₁*X+C W.toAffine.a₃))
   W.toAffine.polynomial=0:=by
 have hcalc:∀ (y f g:AdjoinRoot W.toAffine.polynomial),
   (-y-f)^2+f*(-y-f)-g=y^2+f*y-g:=fun _ _ _=>by ring
 have h1:Polynomial.eval₂ (AdjoinRoot.of W.toAffine.polynomial)
   (AdjoinRoot.root W.toAffine.polynomial) W.toAffine.polynomial=0:=AdjoinRoot.eval₂_root _
 change Polynomial.eval₂ (AdjoinRoot.of W.toAffine.polynomial)
   (AdjoinRoot.root W.toAffine.polynomial)
   (Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
    C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆))=0 at h1
 change Polynomial.eval₂ (AdjoinRoot.of W.toAffine.polynomial)
   (-AdjoinRoot.root W.toAffine.polynomial -
    AdjoinRoot.of W.toAffine.polynomial (C W.toAffine.a₁*X+C W.toAffine.a₃))
   (Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
    C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆))=0
 simp only [Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X] at h1 ⊢;exact (hcalc _ _ _).trans h1
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
noncomputable def et (W:WCr F) :
  fw W →ₐ[F[X]] fw W :=
 {
  toRingHom:=AdjoinRoot.lift (AdjoinRoot.of W.toAffine.polynomial)
   (-AdjoinRoot.root W.toAffine.polynomial -
    AdjoinRoot.of W.toAffine.polynomial (C W.toAffine.a₁*X+C W.toAffine.a₃))
   (cd W)
  commutes':=fun p=>AdjoinRoot.lift_of (cd W) }
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
private lemma d2 (W:WCr F) :
  et W (cMk W.toAffine Y) =
   -cMk W.toAffine Y -
    aMp F[X] (fw W) (C W.toAffine.a₁*X+C W.toAffine.a₃) :=
 AdjoinRoot.lift_root (cd W)
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
noncomputable def f0 (W:WCr F) :
  fw W ≃ₐ[F[X]] fw W :=
 AlgEquiv.ofAlgHom (et W) (et W)
  (by
   apply AdjoinRoot.algHom_ext
   simp only [aCa,AlgHom.id_apply]
   change et W (et W (cMk W.toAffine Y)) =
    cMk W.toAffine Y
   rw [d2 W,map_sub,map_neg,(et W).commutes,d2 W]; ring)
  (by
   apply AdjoinRoot.algHom_ext
   simp only [aCa,AlgHom.id_apply]
   change et W (et W (cMk W.toAffine Y)) =
    cMk W.toAffine Y
   rw [d2 W,map_sub,map_neg,(et W).commutes,d2 W]; ring)
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma bn (a:fw W) :
  a*f0 W a=aMp F[X] (fw W) (Algebra.norm F[X] a):=by
 obtain ⟨p,q,rfl⟩:=WCR.exists_smul_basis_eq a
 have hY:f0 W (cMk W.toAffine Y) =
   -cMk W.toAffine Y -
    aMp F[X] (fw W) (C W.a₁*X+C W.a₃):=by
  change et W (cMk W.toAffine Y)=_;unfold et;exact AdjoinRoot.liftAlgHom_root W.toAffine.polynomial (Algebra.ofId F[X] (fw W)) _ _
 have hY2:(cMk W.toAffine Y)^2 =
   aMp F[X] (fw W) (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆) -
   aMp F[X] (fw W) (C W.a₁*X+C W.a₃) *
    cMk W.toAffine Y:=by
  have hpoly:cMk W.toAffine
    W.toAffine.polynomial=0:=AdjoinRoot.mk_self
  change cMk W.toAffine
    (Y^2+C (C W.a₁*X+C W.a₃)*Y -
     C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆))=0 at hpoly
  simp only [map_sub,map_add,map_mul,map_pow] at hpoly
  have hC:∀ r:F[X],cMk W.toAffine (C r) =
    aMp F[X] (fw W) r:=fun _=>rfl
  simp only [hC] at hpoly;simp only [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] at hpoly ⊢
  linear_combination hpoly
 rw [WCR.norm_smul_basis];set pA:=aMp F[X] (fw W) p;set qA:=aMp F[X] (fw W) q;set yA:=cMk W.toAffine Y;set fA:=aMp F[X] (fw W) (C W.a₁*X+C W.a₃);set gA:=aMp F[X] (fw W) (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆);have hY':f0 W yA=-yA-fA:=hY;have hY2':yA^2=gA-fA*yA:=hY2
 have hlhs:(p•(1:fw W)+q•yA)*f0 W (p•(1:fw W)+q•yA) =
   pA^2-pA*qA*fA-qA^2*gA:=by
  have h1:p•(1:fw W)+q•yA=pA+qA*yA:=by
   simp [aSd,pA,qA]
  have h2:f0 W (pA+qA*yA)=pA+qA*(-yA-fA):=by
   rw [map_add,map_mul,(f0 W).commutes,(f0 W).commutes,hY']
  rw [h1,h2]
  linear_combination (-qA^2)*hY2'
 rw [hlhs];simp only [fA,gA,pA,qA,map_add,map_sub,map_mul,map_pow,WeierstrassCurve.toAffine]
private lemma bo {R M P:Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] (f:M →ₗ[R] P) (hf:fSu f)
  [Module.Finite R P] [Module.Finite R (LinearMap.ker f)]:Module.Finite R M:=by
 refine Module.finite_def.mpr ?_
 have h1:(⊤:Submodule R M).map f=⊤:=by
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr hf]
 have h2:((⊤:Submodule R M).map f).FG:=h1 ▸ Module.finite_def.mp inferInstance
 have h3:((⊤:Submodule R M) ⊓ LinearMap.ker f).FG:=by
  rw [top_inf_eq];have hker:=Module.finite_def.mp (inferInstance:Module.Finite R (LinearMap.ker f));simpa [Submodule.map_subtype_top] using hker.map (LinearMap.ker f).subtype
 exact Submodule.fg_of_fg_map_of_fg_inf_ker f h2 h3
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma bp {a b:fw W} (ha:a≠0) (hb:b≠0)
  [Module.Finite F (fw W⧸iSp {a})]
  [Module.Finite F (fw W⧸iSp {b})] :
  Module.finrank F (fw W⧸iSp {a*b}) =
   Module.finrank F (fw W⧸iSp {a}) +
   Module.finrank F (fw W⧸iSp {b}):=by
 let I:=iSp ({a}:Set (fw W))
 let J:=iSp ({b}:Set (fw W))
 let IJ:=iSp ({a*b}:Set (fw W))
 have hle:IJ≤I:=Ideal.span_singleton_le_span_singleton.mpr ⟨b,rfl⟩
 let f:(fw W⧸IJ) →ₗ[F] (fw W⧸I) :=
  (Ideal.Quotient.factorₐ F hle).toLinearMap
 have hf_surj:fSu f:=Ideal.Quotient.factor_surjective hle
 let g:(fw W⧸J) →ₗ[F] (LinearMap.ker f) :=
  {
   toFun:=fun z =>
    ⟨qMk IJ (a*(qSj z).choose),by
     change qMk I (a*_)=0;rw [qZr,iMs]
     exact ⟨_,rfl⟩⟩
   map_add':=fun z₁ z₂=>by
    ext
    have h1:=(qSj z₁).choose_spec;have h2:=(qSj z₂).choose_spec;have h12:=(qSj (z₁+z₂)).choose_spec;change qMk IJ (a*_)=qMk IJ (a*_+a*_);rw [← mul_add,← sub_eq_zero,← map_sub,← mul_sub,qZr,iMs]
    have hdiff:(qSj (z₁+z₂)).choose -
      ((qSj z₁).choose+(qSj z₂).choose) ∈ J:=by
     rw [← qZr,map_sub,map_add,h12,h1,h2,sub_self]
    obtain ⟨c,hc⟩:=iMs.mp hdiff
    exact ⟨c,by rw [hc]; ring⟩
   map_smul':=fun r z=>by
    ext
    have h1:=(qSj z).choose_spec;have hr:=(qSj (r•z)).choose_spec;change qMk IJ (a*_)=r•qMk IJ (a*_)
    rw [show r•qMk IJ (a*(qSj z).choose) =
      qMk IJ (aMp F (fw W) r*(a*(qSj z).choose)) by
       rw [aSd]; exact (map_mul (qMk IJ) _ _).symm,
     ← sub_eq_zero,← map_sub,qZr,
     iMs]
    have hdiff:(qSj (r•z)).choose -
      aMp F (fw W) r*(qSj z).choose ∈ J:=by
     rw [← qZr,map_sub,hr,map_mul,h1];change r•z-algebraMap F (fw W⧸J) r*z=0;rw [← aSd,sub_self]
    obtain ⟨c,hc⟩:=iMs.mp hdiff
    exact ⟨c,by rw [show a*(qSj (r•z)).choose -
      aMp F (fw W) r*(a*(qSj z).choose) =
      a*((qSj (r•z)).choose -
       aMp F (fw W) r*(qSj z).choose) by ring,hc]; ring⟩ }
 have hg_bij:Function.Bijective g:=by
  constructor
  ·
   intro z₁ z₂ h
   have hsub:qMk IJ (a*((qSj z₁).choose -
     (qSj z₂).choose))=0:=by
    have hv:=congrArg Subtype.val h;change qMk IJ (a*_)=qMk IJ (a*_) at hv;rw [mul_sub,map_sub,hv,sub_self]
   rw [qZr,iMs] at hsub
   obtain ⟨c,hc⟩:=hsub
   have hdvd:(qSj z₁).choose -
     (qSj z₂).choose=b*c :=
    mul_left_cancel₀ ha (by rw [hc]; ring)
   rw [← (qSj z₁).choose_spec,← (qSj z₂).choose_spec,← sub_eq_zero,← map_sub,qZr,iMs]
   exact ⟨c,hdvd⟩
  ·
   rintro ⟨y,hy⟩
   obtain ⟨x,rfl⟩:=qSj y
   have hxI:x ∈ I:=(qZr.mp hy)
   obtain ⟨u,hu⟩:=iMs.mp hxI
   refine ⟨qMk J u,?_⟩
   ext
   change qMk IJ (a*(qSj (qMk J u)).choose) =
    qMk IJ x
   rw [hu,← sub_eq_zero,← map_sub,← mul_sub,qZr,iMs]
   have hdiff:(qSj (qMk J u)).choose-u ∈ J:=by
    rw [← qZr,map_sub,(qSj (qMk J u)).choose_spec,sub_self]
   obtain ⟨c,hc⟩:=iMs.mp hdiff
   exact ⟨c,by rw [hc]; ring⟩
 let eg:(fw W⧸J) ≃ₗ[F] LinearMap.ker f:=LinearEquiv.ofBijective g hg_bij
 haveI:Module.Finite F (LinearMap.ker f):=Module.Finite.equiv eg
 haveI:Module.Finite F (fw W⧸IJ) :=
  bo f hf_surj
 have hrr:=LinearMap.finrank_range_add_finrank_ker f;rw [LinearMap.range_eq_top.mpr hf_surj,finrank_top,eg.symm.finrank_eq] at hrr;exact hrr.symm
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma bd {p:F[X]} (hp:p≠0) :
  Module.Finite F (fw W⧸iSp {algebraMap F[X] (fw W) p}) ∧
  Module.finrank F (fw W⧸iSp {algebraMap F[X] (fw W) p}) =
   2*p.natDegree:=by
 let I:=iSp ({aMp F[X] (fw W) p}:Set (fw W))
 let J:=iSp ({p}:Set F[X])
 let b:=WCR.basis W.toAffine
 have h3:∀ x:fw W,x ∈ I↔∀ i:Fin 2,b.repr x i ∈ J:=fun x=>by
  constructor
  ·
   intro hx
   obtain ⟨c,rfl⟩:=iMs.mp hx
   intro i
   rw [show aMp F[X] (fw W) p*c=p•c from (aSd p c).symm,map_smul,Finsupp.smul_apply,smul_eq_mul]
   exact iMs.mpr ⟨b.repr c i,rfl⟩
  ·
   intro h
   have hrepr:∀ i:Fin 2,∃ c:F[X],p*c=b.repr x i:=fun i=>by
    obtain ⟨c,hc⟩:=iMs.mp (h i)
    exact ⟨c,hc.symm⟩
   refine iMs.mpr ⟨∑ i:Fin 2,(hrepr i).choose•b i,?_⟩
   conv_lhs=>rw [← b.sum_repr x]
   rw [Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _=>?_
   have hi:=(hrepr i).choose_spec
   calc
    (b.repr x i)•b i
     = (p*(hrepr i).choose)•b i:=congrArg (·•b i) hi.symm
    _ = aMp F[X] (fw W) p*((hrepr i).choose•b i):=by
      rw [aSd,aSd,map_mul,mul_assoc]
 let fromFn:(Fin 2→(F[X]⧸J))→fw W⧸I:=fun v =>
  qMk I ((qSj (v 0)).choose•b 0 +
   (qSj (v 1)).choose•b 1)
 have h2:∀ r₀ r₁:F[X],
   fromFn ![qMk J r₀,qMk J r₁] =
    qMk I (r₀•b 0+r₁•b 1):=fun r₀ r₁=>by
  dsimp only [fromFn];rw [← sub_eq_zero,← map_sub,qZr,h3]
  intro i
  have h0:qMk J ((qSj (qMk J r₀)).choose-r₀)=0:=by
   rw [map_sub,(qSj (qMk J r₀)).choose_spec,sub_self]
  have h1:qMk J ((qSj (qMk J r₁)).choose-r₁)=0:=by
   rw [map_sub,(qSj (qMk J r₁)).choose_spec,sub_self]
  fin_cases i
  ·
   simpa [map_sub,map_add,map_smul,b.repr_self,sub_eq_add_neg,add_sub_add_comm] using
    qZr.mp h0
  ·
   simpa [map_sub,map_add,map_smul,b.repr_self,sub_eq_add_neg,add_sub_add_comm] using
    qZr.mp h1
 let e:(Fin 2→(F[X]⧸J)) ≃ₗ[F] (fw W⧸I) :=
  {
   toFun:=fromFn
   invFun:=Quotient.lift (fun x i=>qMk J (b.repr x i)) fun x y hxy=>by
    funext i
    rw [← sub_eq_zero,← map_sub,qZr]
    have:x-y ∈ I:=(Submodule.quotientRel_def (I.restrictScalars F)).mp hxy
    simpa [map_sub] using (h3 (x-y)).mp this i
   left_inv:=fun v=>by
    funext i
    change qMk J (b.repr ((qSj (v 0)).choose•b 0 +
     (qSj (v 1)).choose•b 1) i)=v i
    fin_cases i <;> simp [map_add,map_smul,b.repr_self,Finsupp.single_apply,(qSj (v 0)).choose_spec,(qSj (v 1)).choose_spec]
   right_inv:=fun z=>by
    obtain ⟨x,rfl⟩:=qSj z
    have hv:=h2 (b.repr x 0) (b.repr x 1)
    have hx:b.repr x 0•b 0+b.repr x 1•b 1=x:=by
     have hs:=b.sum_repr x;rw [Fin.sum_univ_two] at hs;exact hs
    rw [hx] at hv;exact hv
   map_add':=fun u v=>by
    obtain ⟨u0,hu0⟩:=qSj (u 0)
    obtain ⟨u1,hu1⟩:=qSj (u 1)
    obtain ⟨v0,hv0⟩:=qSj (v 0)
    obtain ⟨v1,hv1⟩:=qSj (v 1)
    have hu_eq:u=![qMk J u0,qMk J u1]:=by funext i; fin_cases i <;> simp [hu0,hu1]
    have hv_eq:v=![qMk J v0,qMk J v1]:=by funext i; fin_cases i <;> simp [hv0,hv1]
    rw [hu_eq,hv_eq,show ![qMk J u0,qMk J u1]+![qMk J v0,qMk J v1] =
      ![qMk J (u0+v0),qMk J (u1+v1)] by funext i; fin_cases i <;> simp [map_add],
     h2,h2,h2,← map_add]
    congr 1; simp only [add_smul]; abel
   map_smul':=fun r v=>by
    obtain ⟨v0,hv0⟩:=qSj (v 0)
    obtain ⟨v1,hv1⟩:=qSj (v 1)
    have hv_eq:v=![qMk J v0,qMk J v1]:=by funext i; fin_cases i <;> simp [hv0,hv1]
    rw [hv_eq,show r•![qMk J v0,qMk J v1] =
      ![qMk J (C r*v0),qMk J (C r*v1)] by
       funext i; fin_cases i <;> exact aSd (A:=F[X]⧸J) r _,
     h2,h2]
    change qMk I ((C r*v0)•b 0+(C r*v1)•b 1) =
     r•qMk I (v0•b 0+v1•b 1)
    rw [show r•qMk I (v0•b 0+v1•b 1) =
      qMk I (aMp F (fw W) r*(v0•b 0+v1•b 1)) by
       rw [aSd]; exact (map_mul (qMk I) _ _).symm]
    congr 1
    simp only [mul_add,aSd,map_mul,mul_assoc]; rfl }
 haveI:Module.Finite F (F[X]⧸J):=(AdjoinRoot.powerBasis hp).finite
 have h4:Module.finrank F (F[X]⧸J)=p.natDegree:=by
  change Module.finrank F (AdjoinRoot p)=p.natDegree;rw [(AdjoinRoot.powerBasis hp).finrank,AdjoinRoot.powerBasis_dim hp]
 exact ⟨Module.Finite.equiv e,by
  rw [← e.finrank_eq,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_fin,smul_eq_mul,h4]⟩
omit [IsAlgClosed F] [DecidableEq F] [W.IsElliptic] in
lemma ac {a:fw W} (ha:a≠0) :
  Module.Finite F (fw W⧸iSp {a}) ∧
  Module.finrank F (fw W⧸iSp {a})=(Algebra.norm F[X] a).natDegree:=by
 have hna:Algebra.norm F[X] a≠0 :=
  mt (Algebra.norm_eq_zero_iff_of_basis (WCR.basis W.toAffine)).mp ha
 have h1:=(bd W hna).1;have hdim_norm:=(bd W hna).2
 have hmul:a*f0 W a=aMp F[X] (fw W) (Algebra.norm F[X] a) :=
  bn W a
 have hle:iSp ({aMp F[X] (fw W) (Algebra.norm F[X] a)}:Set (fw W)) ≤
   iSp ({a}:Set (fw W)) :=
  Ideal.span_singleton_le_span_singleton.mpr ⟨f0 W a,hmul.symm⟩
 haveI:Module.Finite F (fw W⧸iSp {a}) :=
  Module.Finite.of_surjective (Ideal.Quotient.factorₐ F hle).toLinearMap
   (Ideal.Quotient.factor_surjective hle)
 let eqv:=Ideal.quotientEquiv (iSp {a}) (iSp {f0 W a})
  (f0 W).toRingEquiv (by rw [Ideal.map_span,Set.image_singleton]; rfl)
 have h0:(fw W⧸iSp {a}) ≃ₗ[F]
   (fw W⧸iSp {f0 W a}) :=
  {
   toFun:=eqv
   invFun:=eqv.symm
   left_inv:=eqv.symm_apply_apply
   right_inv:=eqv.apply_symm_apply
   map_add':=eqv.map_add
   map_smul':=fun r x=>by
    obtain ⟨y,rfl⟩:=qSj x
    simp only [RingHom.id_apply];change qMk _ (f0 W (r•y))=r•qMk _ (f0 W y)
    rw [aSd,map_mul,show f0 W (aMp F (fw W) r) =
     aMp F (fw W) r from by
      rw [sAp F F[X] (fw W)];exact (f0 W).commutes _,
     aSd]
    exact map_mul (qMk (iSp {f0 W a})) _ _ }
 haveI:Module.Finite F (fw W⧸iSp {f0 W a}) :=
  Module.Finite.equiv h0
 have h2:f0 W a≠0:=by simpa using (f0 W).injective.ne ha
 have hsum:=bp W ha h2;rw [hmul,hdim_norm,h0.symm.finrank_eq] at hsum
 exact ⟨inferInstance,by omega⟩
lemma be (v:H1s (fw W)) :
  ∀ e:ℕ,Module.Finite F (fw W⧸v.asIdeal^e) ∧
   Module.finrank F (fw W⧸v.asIdeal^e)=e:=by
 haveI:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
 obtain ⟨x,y,hns,hveq⟩:=af W v.asIdeal
 have hval:(W.toAffine.polynomial.eval (C y)).eval x=0:=by
  change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
   C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
   (C y)).eval x=0
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  linear_combination (W.toAffine.equation_iff x y).mp hns.1
 have hbase:Module.Finite F (fw W⧸v.asIdeal) ∧
   Module.finrank F (fw W⧸v.asIdeal)=1:=by
  let eQ:(fw W⧸v.asIdeal) ≃ₐ[F] F :=
   (Ideal.quotientEquivAlgOfEq F hveq).trans
    (qXY hval)
  exact ⟨Module.Finite.equiv eQ.toLinearEquiv.symm,by
   rw [eQ.toLinearEquiv.finrank_eq,Module.finrank_self]⟩
 intro e
 induction e with
 | zero =>
  rw [pow_zero]
  haveI:Subsingleton (fw W⧸(1:Ideal (fw W))) :=
   Ideal.Quotient.subsingleton_iff.mpr (by rw [Ideal.one_eq_top])
  exact ⟨inferInstance,Module.finrank_zero_of_subsingleton⟩
 | succ e ih =>
  haveI:Module.Finite F (fw W⧸v.asIdeal^e):=ih.1
  have hle:v.asIdeal^(e+1)≤v.asIdeal^e:=Ideal.pow_le_pow_right (Nat.le_succ e)
  let f:(fw W⧸v.asIdeal^(e+1)) →ₗ[F] (fw W⧸v.asIdeal^e) :=
   (Ideal.Quotient.factorₐ F hle).toLinearMap
  have hf_surj:fSu f:=Ideal.Quotient.factor_surjective hle;let A:=lAt v.asIdeal
  haveI:DVR A :=
   lDV (fw W) v.ne_bot A
  obtain ⟨π,hπ⟩:=eIr A
  have hπ_span:mId A=iSp {π} :=
   (iIu π).mp hπ
  have hb:v.asIdeal^2<v.asIdeal:=by
   refine lt_of_le_of_ne (Ideal.pow_le_self two_ne_zero) fun heq=>?_
   have hmap:=congrArg (Ideal.map (aMp (fw W) A)) heq;rw [Ideal.map_pow,mEm v.asIdeal A,hπ_span,Ideal.span_singleton_pow] at hmap
   have hmem:π ∈ iSp ({π^2}:Set A):=hmap ▸ iSs (sMs π)
   obtain ⟨c,hc⟩:=iMs.mp hmem
   have h1:1=π*c:=mul_left_cancel₀ hπ.ne_zero (by rw [← mul_assoc,← sq,mul_one,← hc])
   exact hπ.not_isUnit (IsUnit.of_mul_eq_one c h1.symm)
  obtain ⟨t,ht_in,ht_not⟩:=SetLike.exists_of_lt hb
  have h5:t^e ∈ v.asIdeal^e:=Ideal.pow_mem_pow ht_in e
  have h8:∀ r:fw W,r*t^e ∈ v.asIdeal^(e+1)↔r ∈ v.asIdeal:=by
   intro r
   constructor
   ·
    intro hmem
    by_contra hr
    have hd:IsUnit (aMp (fw W) A r) :=
     IsLocalization.map_units A (⟨r,hr⟩:v.asIdeal.primeCompl)
    have hg:aMp (fw W) A (r*t^e) ∈ (mId A)^(e+1):=by
     rw [← mEm v.asIdeal A,← Ideal.map_pow];exact Ideal.mem_map_of_mem _ hmem
    rw [map_mul,map_pow] at hg
    have h3:(aMp (fw W) A t)^e ∈ (mId A)^(e+1):=by
     have:=Ideal.mul_mem_left _ (↑hd.unit⁻¹) hg
     rwa [← mul_assoc,IsUnit.val_inv_mul,one_mul] at this
    have h6:aMp (fw W) A t ∈ mId A :=
     (tMM A v.asIdeal _).mpr ht_in
    have h4:aMp (fw W) A t ∉ (mId A)^2:=by
     intro h2
     rw [← mEm v.asIdeal A,← Ideal.map_pow] at h2
     obtain ⟨⟨⟨u,hu⟩,⟨s,hs⟩⟩,hst⟩ :=
      (IsLocalization.mem_map_algebraMap_iff v.asIdeal.primeCompl A).mp h2
     have hh:s*t=u :=
      IsLocalization.injective A v.asIdeal.primeCompl_le_nonZeroDivisors (by
       have:aMp (fw W) A (s*t)=aMp (fw W) A u:=by
        rw [map_mul,mul_comm]; exact hst
       exact this)
     have hi:v.asIdeal^2 ⊔ iSp {s}=⊤ :=
      Ideal.pow_sup_eq_top (by
       by_contra hne_top
       have hv_max:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
       have hle:iSp {s}≤v.asIdeal :=
        le_trans le_sup_right (le_of_eq (hv_max.eq_of_le hne_top le_sup_left).symm)
       exact hs (hle (iSs (sMs s))))
     have he:(1:fw W) ∈ v.asIdeal^2 ⊔ iSp {s}:=hi ▸ Submodule.mem_top
     obtain ⟨w,hw,y,hy,hwy⟩:=Submodule.mem_sup.mp he
     obtain ⟨b,rfl⟩:=iMs.mp hy
     apply ht_not
     have:t=w*t+b*u:=by
      calc
       t=1*t:=(one_mul t).symm
       _ = (w+s*b)*t:=by rw [hwy]
       _ = w*t+b*(s*t):=by ring
       _ = w*t+b*u:=by rw [hh]
     rw [this];exact (v.asIdeal^2).add_mem (Ideal.mul_mem_right t _ hw) (Ideal.mul_mem_left _ b hu)
    have h9:Associated π (aMp (fw W) A t):=by
     rw [hπ_span,iMs] at h6
     obtain ⟨u,hu⟩:=h6
     have hu_unit:IsUnit u:=by
      by_contra hnu
      have hum:u ∈ mId A:=(IsLocalRing.mem_maximalIdeal _).mpr hnu;rw [hπ_span,iMs] at hum
      obtain ⟨w,hw⟩:=hum
      apply h4
      rw [hπ_span,Ideal.span_singleton_pow,iMs]
      exact ⟨w,by rw [hu,hw]; ring⟩
     exact ⟨hu_unit.unit,hu.symm⟩
    rw [hπ_span,Ideal.span_singleton_pow,iMs] at h3
    obtain ⟨u,hu⟩:=h9
    have hπ_pow_dvd:π^(e+1)∣π^e:=by
     have htu:(aMp (fw W) A t)^e=π^e*(u:A)^e:=by
      rw [← hu,mul_pow]
     rw [htu] at h3
     obtain ⟨c,hc⟩:=h3
     refine ⟨c*(↑u⁻¹:A)^e,?_⟩
     have hcancel:(u:A)^e*(↑u⁻¹:A)^e=1:=by
      rw [← mul_pow,Units.mul_inv,one_pow]
     calc
      π^e=π^e*((u:A)^e*(↑u⁻¹:A)^e):=by rw [hcancel,mul_one]
      _ = (π^e*(u:A)^e)*(↑u⁻¹:A)^e:=by ring
      _ = (π^(e+1)*c)*(↑u⁻¹:A)^e:=by rw [hc]
      _ = π^(e+1)*(c*(↑u⁻¹:A)^e):=by ring
    obtain ⟨c,hc⟩:=hπ_pow_dvd
    have h1:1=π*c:=mul_left_cancel₀ (pow_ne_zero e hπ.ne_zero)
     (by rw [mul_one,← mul_assoc,← pow_succ]; exact hc)
    exact hπ.not_isUnit (IsUnit.of_mul_eq_one c h1.symm)
   ·
    intro hr
    rw [pow_succ'];exact Ideal.mul_mem_mul hr h5
  have h7:∀ z ∈ v.asIdeal^e,∃ r:fw W,z-r*t^e ∈ v.asIdeal^(e+1):=by
   intro z hz
   set I:Ideal (fw W):=iSp {t^e} ⊔ v.asIdeal^(e+1)
   have hj:I≤v.asIdeal^e :=
    sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h5))
     (Ideal.pow_le_pow_right (Nat.le_succ e))
   have hI_eq:I=v.asIdeal^e:=by
    have hI0:I≠0:=by
     intro h0
     have hm:t^e ∈ I:=(le_sup_left:iSp {t^e}≤I) (iSs (sMs _))
     have ht0:t^e=0:=Ideal.mem_bot.mp (by rwa [h0] at hm)
     exact ht_not (by rw [eq_zero_of_pow_eq_zero ht0]; exact Ideal.zero_mem _)
    have hn:v.asIdeal^e≠0:=pow_ne_zero e v.ne_bot;have hdiv:v.asIdeal^e∣I:=Ideal.dvd_iff_le.mpr hj
    obtain ⟨J,hJ⟩:=hdiv
    have hf:J∣v.asIdeal:=by
     have hsub:v.asIdeal^(e+1)≤v.asIdeal^e*J:=by
      rw [← hJ]; exact le_sup_right
     have ha:v.asIdeal^e*J∣v.asIdeal^e*v.asIdeal:=by
      rw [← pow_succ]; exact Ideal.dvd_iff_le.mpr hsub
     exact (mul_dvd_mul_iff_left hn).mp ha
    have hk:J=1:=by
     by_contra hne
     have hl:v.asIdeal≤J:=Ideal.dvd_iff_le.mp hf
     have ho:J=v.asIdeal:=((show v.asIdeal.IsMaximal from inferInstance).eq_of_le
      (by rwa [Ideal.one_eq_top] at hne) hl).symm
     have ht_in':t^e ∈ v.asIdeal^(e+1):=by
      have:I=v.asIdeal^(e+1):=by rw [hJ,ho,pow_succ]
      have hm:t^e ∈ I:=(le_sup_left:iSp {t^e}≤I) (iSs (sMs _))
      exact this ▸ hm
     have:=(h8 1).mp (by simpa using ht_in')
     exact v.isPrime.ne_top (iEt _ this isUnit_one)
    rw [hJ,hk,mul_one]
   have hmem:z ∈ I:=hI_eq.symm ▸ hz
   obtain ⟨u,hu,y,hy,rfl⟩:=Submodule.mem_sup.mp hmem
   obtain ⟨r,rfl⟩:=iMs.mp hu
   exact ⟨r,by simpa [sub_eq_add_neg,mul_comm] using hy⟩
  let g:(fw W⧸v.asIdeal) →ₗ[F] (LinearMap.ker f) :=
   {
    toFun:=fun z =>
     ⟨qMk (v.asIdeal^(e+1)) ((qSj z).choose*t^e),by
      change qMk (v.asIdeal^e) (_*t^e)=0
      exact qZr.mpr (Ideal.mul_mem_left _ _ h5)⟩
    map_add':=fun z₁ z₂=>by
     ext
     change qMk _ _=qMk _ (_+_);rw [← add_mul,← sub_eq_zero,← map_sub,← sub_mul,qZr,h8,← qZr,map_sub,map_add,(qSj (z₁+z₂)).choose_spec,(qSj z₁).choose_spec,(qSj z₂).choose_spec,sub_self]
    map_smul':=fun r z=>by
     ext
     change qMk _ (_*t^e)=r•qMk _ (_*t^e)
     rw [show r•qMk (v.asIdeal^(e+1)) ((qSj z).choose*t^e) =
       qMk (v.asIdeal^(e+1)) (aMp F (fw W) r *
        ((qSj z).choose*t^e)) by
         rw [aSd];exact (map_mul (qMk (v.asIdeal^(e+1))) _ _).symm,
      ← sub_eq_zero,← map_sub]
     rw [show (qSj (r•z)).choose*t^e -
        aMp F (fw W) r*((qSj z).choose*t^e) =
        ((qSj (r•z)).choose -
         aMp F (fw W) r*(qSj z).choose)*t^e by ring,
       qZr,h8,← qZr,
       map_sub,map_mul,(qSj (r•z)).choose_spec,
       (qSj z).choose_spec]
     change r•z-aMp F _ r*z=0
     rw [aSd,sub_self] }
  have hg_bij:Function.Bijective g:=by
   constructor
   ·
    intro z₁ z₂ h
    have hv:qMk (v.asIdeal^(e+1))
      (((qSj z₁).choose -
       (qSj z₂).choose)*t^e)=0:=by
     have:=congrArg Subtype.val h
     rw [sub_mul,map_sub]; exact sub_eq_zero.mpr this
    have hmem:=(h8 _).mp (qZr.mp hv);rw [← (qSj z₁).choose_spec,← (qSj z₂).choose_spec,← sub_eq_zero,← map_sub];exact qZr.mpr hmem
   ·
    rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩:=qSj y
    obtain ⟨r,hr⟩:=h7 z (qZr.mp hy)
    refine ⟨qMk v.asIdeal r,?_⟩
    ext
    change qMk _ (_*t^e)=qMk _ z;rw [← sub_eq_zero,← map_sub];apply qZr.mpr
    have hdiff:(qSj (qMk v.asIdeal r)).choose-r ∈
      v.asIdeal:=by
     rw [← qZr,map_sub,(qSj (qMk v.asIdeal r)).choose_spec,sub_self]
    have h1:((qSj (qMk v.asIdeal r)).choose-r)*t^e ∈
      v.asIdeal^(e+1):=(h8 _).mpr hdiff
    have:=(v.asIdeal^(e+1)).sub_mem h1 hr
    simpa [sub_mul] using this
  let eg:(fw W⧸v.asIdeal) ≃ₗ[F] LinearMap.ker f:=LinearEquiv.ofBijective g hg_bij
  haveI:Module.Finite F (fw W⧸v.asIdeal):=hbase.1
  haveI:Module.Finite F (LinearMap.ker f):=Module.Finite.equiv eg
  haveI:Module.Finite F (fw W⧸v.asIdeal^(e+1)) :=
   bo f hf_surj
  have hrr:=LinearMap.finrank_range_add_finrank_ker f;rw [LinearMap.range_eq_top.mpr hf_surj,finrank_top,eg.symm.finrank_eq,hbase.2,ih.2] at hrr
  exact ⟨inferInstance,by omega⟩
lemma eu {x y:F} (h:W.toAffine.Nonsingular x y) {f g:fz W}
  (hf:f≠0) (hg:g≠0) :
  f6 W h (f*g)=f6 W h f+f6 W h g:=by
 have hvf:(e8 W h).valuation (fz W) f≠0:=by rwa [ne_eq,Valuation.zero_iff]
 have hvg:(e8 W h).valuation (fz W) g≠0:=by rwa [ne_eq,Valuation.zero_iff]
 have h0:(e8 W h).valuation (fz W) (f*g)≠0:=by
  rw [map_mul]; exact mul_ne_zero hvf hvg
 simp only [f6,dif_neg h0,dif_neg hvf,dif_neg hvg]
 have hu:wUz h0=wUz hvf*wUz hvg:=by
  apply wCi
  rw [WithZero.coe_mul,wCu,wCu,wCu,map_mul]
 rw [hu,toAdd_mul]; ring
lemma f1 (P:W.toAffine.Point) {f g:fz W} (hf:f≠0) (hg:g≠0) :
  gj W P (f*g)=gj W P f+gj W P g:=by
 cases P with
 | zero=>exact fp (W:=W) hf hg
 | some x y h=>exact eu W h hf hg
lemma f2 (P:W.toAffine.Point):gj W P 1=0:=by
 cases P with
 | zero =>
  have h1:=c3 (W:=W) (a:=(1:fw W)) one_ne_zero;rw [map_one] at h1
  rw [gj,h1,show (1:fw W)=(1:F[X])•1+(0:F[X]) •
    cMk W.toAffine Y by simp,
   bc W 1 0 (Or.inl one_ne_zero)]
  simp
 | some x y h =>
  have h1:(e8 W h).valuation (fz W) 1≠0:=by simp
  simp only [gj,f6,dif_neg h1,map_one]; rfl
lemma f3 (P:W.toAffine.Point) {f:fz W} (hf:f≠0) :
  gj W P f⁻¹=-gj W P f:=by
 have h:=f1 W P hf (inv_ne_zero hf);rw [mul_inv_cancel₀ hf,f2] at h; omega
lemma f4 (P:W.toAffine.Point) {f g:fz W} (hf:f≠0) (hg:g≠0) :
  gj W P (f/g)=gj W P f-gj W P g:=by
 rw [div_eq_mul_inv,f1 W P hf (inv_ne_zero hg),f3 W P hg]; ring
lemma f5 (P:W.toAffine.Point) {f:fz W} (hf:f≠0) (n:ℕ) :
  gj W P (f^n)=(n:ℤ)*gj W P f:=by
 induction n with
 | zero=>simp [f2]
 | succ n ih=>rw [pow_succ,f1 W P (pow_ne_zero n hf) hf,ih]; push_cast; ring
lemma fq {ι:Type*} (s:Finset ι) (P:W.toAffine.Point) (f:ι→fz W)
  (hf:∀ i ∈ s,f i≠0) :
  gj W P (∏ i ∈ s,f i)=∑ i ∈ s,gj W P (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [f2]
 | @insert a s ha ih =>
  rw [Finset.prod_insert ha,Finset.sum_insert ha,f1 W P (hf a (Finset.mem_insert_self a s))
    (Finset.prod_ne_zero_iff.mpr fun i hi=>hf i (Finset.mem_insert_of_mem hi)),
   ih fun i hi=>hf i (Finset.mem_insert_of_mem hi)]
lemma fa (P:W.toAffine.Point) {c:F} (hc:c≠0) :
  gj W P (aMp F (fz W) c)=0:=by
 cases P with
 | zero =>
  have hci:aMp F (fz W) c≠0:=by
   simpa using (aMp F (fz W)).injective.ne hc
  have heq:aMp F (fz W) c =
    aMp (fw W) (fz W) (aMp F (fw W) c):=rfl
  rw [gj,heq,c3 (W:=W) (by intro h0; exact hci (by rw [heq,h0,map_zero]))]
  have hsmul:aMp F (fw W) c =
    (pCC c)•(1:fw W) +
    (0:F[X])•cMk W.toAffine Y:=by
   simp [aSd]; rfl
  rw [hsmul,bc W (pCC c) 0 (Or.inl (by simp [hc]))]
  simp [Polynomial.C_ne_zero.mpr hc]
 | some x y h =>
  have hvu:(e8 W h).valuation (fz W) (aMp F (fz W) c)=1:=by
   have heq:aMp F (fz W) c =
     aMp (fw W) (fz W) (aMp F (fw W) c):=rfl
   rw [heq,vOA,HeightOneSpectrum.intValuation_eq_one_iff]
   intro hm
   have h1:(1:fw W) ∈ (e8 W h).asIdeal:=by
    have:=(e8 W h).asIdeal.mul_mem_right (aMp F (fw W) c⁻¹) hm
    rwa [← map_mul,mul_inv_cancel₀ hc,map_one] at this
   exact (e8 W h).isPrime.ne_top (iEt _ h1 isUnit_one)
  have hne:(e8 W h).valuation (fz W) (aMp F (fz W) c)≠0:=by
   rw [hvu]; exact one_ne_zero
  rw [gj,f6,dif_neg hne]
  have hu:wUz hne=1:=wCi (by rw [wCu,hvu]; rfl)
  simp [hu]
lemma c5 {x y:F} (h:W.toAffine.Nonsingular x y) {f:fz W} (hf:f≠0) :
  f6 W h f =
   fIc (fz W) (e8 W h)
    (FractionalIdeal.spanSingleton (fw W)⁰ f):=by
 let v:=e8 W h
 have h4:∀ a:fw W,a≠0 →
   f6 W h (aMp (fw W) (fz W) a) =
    fIc (fz W) v
     (iSp {a}:Ideal (fw W)):=by
  intro a ha
  have hv_eq:v.valuation (fz W) (aMp (fw W) (fz W) a) =
    v.intValuation a:=vOA (K:=fz W) v a
  have h5:v.valuation (fz W) (aMp (fw W) (fz W) a)≠0:=by
   rw [hv_eq]; exact v.intValuation_ne_zero a ha
  have h3:=v.intValuation_if_neg ha;rw [f6,dif_neg h5]
  have hc:=FractionalIdeal.count_coe (K:=fz W) v
   (Ideal.span_singleton_eq_bot.not.mpr ha)
  rw [hc]
  have h1:wUz h5 =
    mOa (-(Associates.mk v.asIdeal).count
     (Associates.mk (iSp {a})).factors:ℤ):=by
   apply wCi
   rw [wCu,hv_eq,h3];simp [HeightOneSpectrum.intValuationDef,ha,WithZero.exp]
  rw [h1]; simp
 obtain ⟨a,b,hb,rfl⟩:=dSj (A:=fw W) f
 have hb0:=nonZeroDivisors.ne_zero hb
 have ha0:a≠0:=fun h0=>hf (by simp [h0])
 have hai:aMp (fw W) (fz W) a≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero ha0)
 have hbi:aMp (fw W) (fz W) b≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) hb
 have h2:FractionalIdeal.spanSingleton (fw W)⁰
   (aMp (fw W) (fz W) a/aMp (fw W) (fz W) b) =
   (iSp {a}:FractionalIdeal (fw W)⁰ (fz W)) *
   (iSp {b}:FractionalIdeal (fw W)⁰ (fz W))⁻¹:=by
  rw [div_eq_mul_inv,← FractionalIdeal.spanSingleton_mul_spanSingleton,← FractionalIdeal.spanSingleton_inv];rw [FractionalIdeal.coeIdeal_span_singleton a,FractionalIdeal.coeIdeal_span_singleton b]
 have hIa:(iSp {a}:FractionalIdeal (fw W)⁰ (fz W))≠0:=by
  rw [FractionalIdeal.coeIdeal_ne_zero];exact Ideal.span_singleton_eq_bot.not.mpr ha0
 have hIb:(iSp {b}:FractionalIdeal (fw W)⁰ (fz W))≠0:=by
  rw [FractionalIdeal.coeIdeal_ne_zero];exact Ideal.span_singleton_eq_bot.not.mpr hb0
 rw [h2,FractionalIdeal.count_mul (fz W) v hIa (inv_ne_zero hIb),FractionalIdeal.count_inv]
 change gj W (.some x y h) (aMp (fw W) (fz W) a /
   aMp (fw W) (fz W) b)=_
 rw [f4 W (.some x y h) hai hbi]
 change f6 W h (aMp (fw W) (fz W) a) -
   f6 W h (aMp (fw W) (fz W) b)=_
 rw [h4 a ha0,h4 b hb0]; ring
lemma ae (I:Ideal (fw W)) (hI:I≠⊥) :
  ∃ s:Finset (H1s (fw W)),
   (∀ v,v ∉ s→fIc (fz W) v (I:FractionalIdeal (fw W)⁰ (fz W))=0) ∧
   Module.finrank F (fw W⧸I) =
    ∑ v ∈ s,(fIc (fz W) v (I:FractionalIdeal (fw W)⁰ (fz W))).toNat:=by
 classical
 have hfin:{v:H1s (fw W)|v.asIdeal∣I}.Finite :=
  Ideal.finite_factors hI
 let s:=hfin.toFinset
 let e:H1s (fw W)→ℕ :=
  fun v=>(fIc (fz W) v (I:FractionalIdeal (fw W)⁰ (fz W))).toNat
 have h1:∀ v,v ∉ s →
   fIc (fz W) v (I:FractionalIdeal (fw W)⁰ (fz W))=0:=by
  intro v hv
  have hndvd:¬ v.asIdeal∣I:=by simpa [s] using hv
  have hc:=FractionalIdeal.count_coe (K:=fz W) v hI;rw [hc]
  have h6:(Associates.mk v.asIdeal).count (Associates.mk I).factors=0:=by
   by_contra hpos
   exact hndvd ((Associates.count_ne_zero_iff_dvd hI
    (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible).mp hpos)
  simp [h6]
 have h2:I=∏ v ∈ s,v.asIdeal^e v:=by
  have hfac:=Ideal.finprod_heightOneSpectrum_factorization hI
  have hsupp:Function.mulSupport (fun v:H1s (fw W) =>
    v.maxPowDividing I) ⊆ s:=by
   intro v hv
   by_contra hns
   apply hv
   have h0:=h1 v hns;rw [FractionalIdeal.count_coe (K:=fz W) v hI] at h0
   have hc0:(Associates.mk v.asIdeal).count (Associates.mk I).factors=0:=by
    exact_mod_cast h0
   change v.asIdeal^(Associates.mk v.asIdeal).count (Associates.mk I).factors=1;simp [hc0]
  rw [← hfac,finprod_eq_prod_of_mulSupport_subset _ hsupp]
  refine Finset.prod_congr rfl fun v _=>?_
  change v.asIdeal^(Associates.mk v.asIdeal).count (Associates.mk I).factors=v.asIdeal^e v
  congr 1
  dsimp only [e];rw [FractionalIdeal.count_coe (K:=fz W) v hI]
  simp
 have hcop:Pairwise (fun v w:s=>IsCoprime (v.1.asIdeal^e v.1) (w.1.asIdeal^e w.1)):=by
  intro v w hvw
  have hv_max:v.1.asIdeal.IsMaximal:=v.1.isPrime.isMaximal v.1.ne_bot;have h8:w.1.asIdeal.IsMaximal:=w.1.isPrime.isMaximal w.1.ne_bot
  have hne:v.1.asIdeal≠w.1.asIdeal:=fun h=>hvw (Subtype.ext (HeightOneSpectrum.ext h))
  have h7:v.1.asIdeal ⊔ w.1.asIdeal=⊤:=by
   by_contra hne_top
   exact hne ((hv_max.eq_of_le hne_top le_sup_left).trans
    (h8.eq_of_le hne_top le_sup_right).symm)
  exact Ideal.isCoprime_iff_sup_eq.mpr
   (Ideal.pow_sup_eq_top (by rw [sup_comm]; exact Ideal.pow_sup_eq_top (by rw [sup_comm]; exact h7)))
 have h9:I=⨅ v:s,v.1.asIdeal^e v.1:=by
  rw [h2]
  symm
  have h3:∀ (t:Finset s),
    ⨅ v ∈ t,v.1.asIdeal^e v.1=∏ v ∈ t,v.1.asIdeal^e v.1:=by
   intro t
   induction t using Finset.induction_on with
   | empty=>simp [Ideal.one_eq_top]
   | @insert a t ha ih =>
    rw [Finset.iInf_insert,Finset.prod_insert ha,ih]
    symm
    apply Ideal.mul_eq_inf_of_isCoprime
    rw [Ideal.isCoprime_iff_sup_eq,sup_comm]
    exact Ideal.prod_sup_eq_top fun b hb=>by
     rw [sup_comm]
     exact Ideal.isCoprime_iff_sup_eq.mp (hcop (fun h=>ha (h ▸ hb)))
  have h:=h3 Finset.univ
  have h4:∏ v ∈ (Finset.univ:Finset s),v.1.asIdeal^e v.1=∏ v ∈ s,v.asIdeal^e v:=by
   simpa using Finset.prod_coe_sort s (fun v=>v.asIdeal^e v)
  have h5:(⨅ v:s,v.1.asIdeal^e v.1)=⨅ i ∈ (Finset.univ:Finset s),i.1.asIdeal^e i.1:=by
   simp
  rw [h5,h,h4]
 let eCRT:(fw W⧸I) ≃+* ∀ v:s,(fw W⧸v.1.asIdeal^e v.1) :=
  (Ideal.quotEquivOfEq h9).trans
   (Ideal.quotientInfRingEquivPiQuotient (fun v:s=>v.1.asIdeal^e v.1) hcop)
 let eCRT_lin:(fw W⧸I) ≃ₗ[F] ∀ v:s,(fw W⧸v.1.asIdeal^e v.1) :=
  {
   toFun:=eCRT
   invFun:=eCRT.symm
   left_inv:=eCRT.symm_apply_apply
   right_inv:=eCRT.apply_symm_apply
   map_add':=eCRT.map_add
   map_smul':=fun r z=>by
    obtain ⟨x,rfl⟩:=qSj z
    ext v
    change qMk (v.1.asIdeal^e v.1) (r•x) =
     r•qMk (v.1.asIdeal^e v.1) x
    rw [aSd,aSd,map_mul]; rfl }
 haveI:∀ v:s,Module.Finite F (fw W⧸v.1.asIdeal^e v.1) :=
  fun v=>(be W v.1 (e v.1)).1
 refine ⟨s,h1,?_⟩
 rw [eCRT_lin.finrank_eq,Module.finrank_pi_fintype]
 have hsum_eq:∑ v:s,Module.finrank F (fw W⧸v.1.asIdeal^e v.1) =
   ∑ v:s,e v.1 :=
  Finset.sum_congr rfl fun v _=>(be W v.1 (e v.1)).2
 rw [hsum_eq,Finset.sum_coe_sort s e]
theorem dv {f:fz W} (hf:f≠0) :
  ∑ᶠ P:W.toAffine.Point,gj W P f=0:=by
 classical
 let ptOf:H1s (fw W)→W.toAffine.Point:=fun v =>
  haveI:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
  let ex:=af W v.asIdeal
  .some ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose
 have h5:∀ (v:H1s (fw W)) (x y:F)
   (hns:W.toAffine.Nonsingular x y),ptOf v=.some x y hns→e8 W hns=v:=by
  intro v x y hns hp
  haveI:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
  let ex:=af W v.asIdeal
  have hx:ex.choose=x:=by injection hp
  have hy:ex.choose_spec.choose=y:=by injection hp
  apply HeightOneSpectrum.ext
  have h3:=ex.choose_spec.choose_spec.choose_spec;change WCR.XYIdeal W.toAffine x (C y)=v.asIdeal;rw [← hx,← hy,← h3]
 have h1:∀ a:fw W,a≠0 →
   ∀ s:Finset (H1s (fw W)),
    (∀ v,v ∉ s→fIc (fz W) v
     (iSp {a}:FractionalIdeal (fw W)⁰ (fz W))=0) →
    Function.support (fun P:W.toAffine.Point =>
     gj W P (aMp (fw W) (fz W) a)) ⊆
     ((insert .zero (s.image ptOf):Finset W.toAffine.Point):Set W.toAffine.Point):=by
  intro a ha s hs_zero P hP
  cases P with
  | zero=>exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  | some x y hns =>
   have hai:aMp (fw W) (fz W) a≠0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _)
     (mem_nonZeroDivisors_of_ne_zero ha)
   have hord:f6 W hns (aMp (fw W) (fz W) a)≠0:=hP
   rw [c5 W hns hai,show FractionalIdeal.spanSingleton (fw W)⁰
     (aMp (fw W) (fz W) a) =
     (iSp {a}:FractionalIdeal (fw W)⁰ (fz W)) from
     (FractionalIdeal.coeIdeal_span_singleton a).symm] at hord
   have h6:e8 W hns ∈ s:=by
    by_contra hns'; exact hord (hs_zero _ hns')
   refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨e8 W hns,h6,?_⟩))
   haveI:(e8 W hns).asIdeal.IsMaximal :=
    (e8 W hns).isPrime.isMaximal (e8 W hns).ne_bot
   let ex:=af W (e8 W hns).asIdeal
   have hxy_eq:ex.choose=x∧ex.choose_spec.choose=y:=by
    have h9:WCR.XYIdeal W.toAffine ex.choose
      (C ex.choose_spec.choose) =
      WCR.XYIdeal W.toAffine x (C y) :=
     ex.choose_spec.choose_spec.choose_spec.symm
    let polyX:F[X] →ₐ[F] F:=pAe x
    letI:Algebra F[X] F:=polyX.toRingHom.toAlgebra
    have hY_ev:Polynomial.eval₂ (Algebra.ofId F[X] F).toRingHom y W.toAffine.polynomial=0:=by
     change Polynomial.eval₂ polyX.toRingHom y (Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
      C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆))=0
     simp only [Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
     have hpx:∀ p:F[X],polyX.toRingHom p=pAe x p:=fun _=>rfl
     simp only [hpx,map_add,map_mul,map_pow,pAC,Polynomial.aeval_X]
     linear_combination (W.toAffine.equation_iff x y).mp hns.1
    let ev:fw W →ₐ[F] F :=
     (AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId F[X] F) y hY_ev).restrictScalars F
    have hevX:∀ c:F,ev (cXX W.toAffine c)=x-c :=
     fun c=>by
      change (AdjoinRoot.liftAlgHom _ (Algebra.ofId F[X] F) y hY_ev)
       (aMp F[X] (fw W) (X-C c))=x-c
      rw [AlgHom.commutes]; change pAe x (X-C c)=x-c; simp
    have hevY:∀ c:F,ev (WCR.YClass W.toAffine (C c))=y-c :=
     fun c=>by
      change (AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId F[X] F) y hY_ev)
       (AdjoinRoot.root W.toAffine.polynomial-aMp F[X] (fw W) (C c))=y-c
      rw [map_sub,AdjoinRoot.liftAlgHom_root W.toAffine.polynomial (Algebra.ofId F[X] F) y hY_ev,AlgHom.commutes];change y-pAe x (C c)=y-c; simp
    have hker_sub:WCR.XYIdeal W.toAffine x (C y) ≤
      RingHom.ker ev.toRingHom:=by
     rw [WCR.XYIdeal,Ideal.span_le]
     rintro _ (rfl|rfl)
     · change ev _=0; rw [hevX,sub_self]
     · change ev _=0; rw [hevY,sub_self]
    constructor
    ·
     have h0:ev (cXX W.toAffine ex.choose)=0 :=
      hker_sub (h9 ▸ iSs (Set.mem_insert _ _))
     rw [hevX] at h0; exact (sub_eq_zero.mp h0).symm
    ·
     have h0:ev (WCR.YClass W.toAffine (C ex.choose_spec.choose))=0 :=
      hker_sub (h9 ▸ iSs (Set.mem_insert_of_mem _ (sMs _)))
     rw [hevY] at h0; exact (sub_eq_zero.mp h0).symm
   change pSm ex.choose ex.choose_spec.choose _=.some x y hns
   congr 1 <;> [exact hxy_eq.1; exact hxy_eq.2]
 have hcoord:∀ a:fw W,a≠0→∑ᶠ P:W.toAffine.Point,
   gj W P (aMp (fw W) (fz W) a)=0:=by
  intro a ha
  have hI:iSp ({a}:Set (fw W))≠⊥:=Ideal.span_singleton_eq_bot.not.mpr ha
  obtain ⟨s,hs_zero,hdim⟩:=ae W (iSp {a}) hI
  have hdim_norm:=(ac W ha).2
  have hsum_eq:(∑ v ∈ s,fIc (fz W) v
    (iSp {a}:FractionalIdeal (fw W)⁰ (fz W))) =
    (Algebra.norm F[X] a).natDegree:=by
   have hnn:∀ v ∈ s,0≤fIc (fz W) v
     (iSp {a}:FractionalIdeal (fw W)⁰ (fz W)):=fun v _=>by
    rw [FractionalIdeal.count_coe (K:=fz W) v (Ideal.span_singleton_eq_bot.not.mpr ha)];exact Nat.cast_nonneg _
   have:∑ v ∈ s,(fIc (fz W) v
     (iSp {a}:FractionalIdeal (fw W)⁰ (fz W))).toNat =
     (Algebra.norm F[X] a).natDegree:=hdim.symm.trans hdim_norm
   rw [← this,Nat.cast_sum]
   exact Finset.sum_congr rfl fun v hv=>(Int.toNat_of_nonneg (hnn v hv)).symm
  have hsupp:=h1 a ha s hs_zero
  rw [finsum_eq_sum_of_support_subset _ hsupp,Finset.sum_insert (by
   simp only [Finset.mem_image,not_exists,not_and]
   intro v _ h; exact WPt.some_ne_zero _ h)]
  have h4:gj W .zero (aMp (fw W) (fz W) a) =
    -(Algebra.norm F[X] a).natDegree:=by
   rw [gj,c3 (W:=W) ha,e9]
  have hinj:Set.InjOn ptOf (s:Set (H1s (fw W))):=by
   intro v _ w _ hvw
   haveI:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
   let ev:=af W v.asIdeal;have hv:=h5 v ev.choose ev.choose_spec.choose ev.choose_spec.choose_spec.choose rfl;have hw:=h5 w ev.choose ev.choose_spec.choose ev.choose_spec.choose_spec.choose hvw.symm;exact hv.symm.trans hw
  have h2:∑ P ∈ s.image ptOf,gj W P (aMp (fw W) (fz W) a) =
    ∑ v ∈ s,fIc (fz W) v
     (iSp {a}:FractionalIdeal (fw W)⁰ (fz W)):=by
   rw [Finset.sum_image hinj]
   refine Finset.sum_congr rfl fun v _=>?_
   haveI:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
   let ex:=af W v.asIdeal
   have hai:aMp (fw W) (fz W) a≠0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _)
     (mem_nonZeroDivisors_of_ne_zero ha)
   change f6 W ex.choose_spec.choose_spec.choose _=_
   rw [c5 W _ hai,show FractionalIdeal.spanSingleton (fw W)⁰
     (aMp (fw W) (fz W) a) =
     (iSp {a}:FractionalIdeal (fw W)⁰ (fz W)) from
     (FractionalIdeal.coeIdeal_span_singleton a).symm,
    show e8 W ex.choose_spec.choose_spec.choose=v from
     HeightOneSpectrum.ext ex.choose_spec.choose_spec.choose_spec.symm]
  rw [h4,h2,hsum_eq]; ring
 obtain ⟨a,b,hb,rfl⟩:=dSj (A:=fw W) f
 have hb0:=nonZeroDivisors.ne_zero hb
 have ha0:a≠0:=fun h0=>hf (by simp [h0])
 have hai:aMp (fw W) (fz W) a≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero ha0)
 have hbi:aMp (fw W) (fz W) b≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) hb
 have h7:(Function.support fun P:W.toAffine.Point =>
   gj W P (aMp (fw W) (fz W) a)).Finite:=by
  obtain ⟨s,hs_zero,_⟩:=ae W (iSp {a})
   (Ideal.span_singleton_eq_bot.not.mpr ha0)
  exact (insert .zero (s.image ptOf)).finite_toSet.subset (h1 a ha0 s hs_zero)
 have h8:(Function.support fun P:W.toAffine.Point =>
   gj W P (aMp (fw W) (fz W) b)).Finite:=by
  obtain ⟨s,hs_zero,_⟩:=ae W (iSp {b})
   (Ideal.span_singleton_eq_bot.not.mpr hb0)
  exact (insert .zero (s.image ptOf)).finite_toSet.subset (h1 b hb0 s hs_zero)
 simp_rw [f4 W _ hai hbi]
 rw [finsum_sub_distrib h7 h8,hcoord a ha0,hcoord b hb0,sub_self]
theorem aj (D:W.toAffine.Point →₀ ℤ)
  (hdeg:D.sum (fun _ n=>n)=0)
  (hsum:D.sum (fun P n=>n•P)=0) :
  ∃ f:fz W,f≠0∧∀ P:W.toAffine.Point,gj W P f=D P:=by
 classical
 let unitOf:W.toAffine.Point→(FractionalIdeal (fw W)⁰ (fz W))ˣ:=fun P =>
  match P with
  | .zero=>1
  | .some _ _ h=>WCR.XYIdeal' h
 let u:(FractionalIdeal (fw W)⁰ (fz W))ˣ:=D.prod fun P n=>(unitOf P)^n
 have h4:ClassGroup.mk (R:=fw W) (K:=fz W) u=1:=by
  have hto:∀ P:W.toAffine.Point,
    Additive.toMul (WPt.toClass P) =
     ClassGroup.mk (R:=fw W) (K:=fz W) (unitOf P):=by
   intro P; cases P <;> simp [unitOf,WPt.toClass]; rfl
  have h1:Additive.toMul (WPt.toClass (D.sum fun P n=>n•P)) =
    ClassGroup.mk (R:=fw W) (K:=fz W) u:=by
   rw [map_finsuppSum,Finsupp.sum,toMul_sum];change _=ClassGroup.mk (R:=fw W) (K:=fz W) (∏ P ∈ D.support,(unitOf P)^D P);rw [map_prod]
   refine Finset.prod_congr rfl fun P _=>?_
   rw [map_zsmul,toMul_zsmul,hto P,map_zpow]
  rw [← h1,hsum,map_zero,toMul_zero]
 rw [ClassGroup.mk_eq_one_iff] at h4
 obtain ⟨f,hf_eq⟩:=(FractionalIdeal.isPrincipal_iff _).mp h4
 have hf_ne:f≠0:=by
  intro h0; subst h0
  have:(u:FractionalIdeal (fw W)⁰ (fz W))=0:=by
   rw [hf_eq,FractionalIdeal.spanSingleton_zero]
  exact u.ne_zero this
 have hfin_eq:∀ (x y:F) (h:W.toAffine.Nonsingular x y),f6 W h f=D (.some x y h):=by
  intro x y h
  rw [c5 W h hf_ne,← hf_eq,show (u:FractionalIdeal (fw W)⁰ (fz W)) =
   ∏ P ∈ D.support,((unitOf P:FractionalIdeal (fw W)⁰ (fz W))^D P) by
   simp [u,Finsupp.prod,map_prod]]
  rw [FractionalIdeal.count_prod (K:=fz W) (e8 W h) D.support _
   (fun P _=>zpow_ne_zero _ (unitOf P).ne_zero)]
  have hterm:∀ P ∈ D.support,
    fIc (fz W) (e8 W h)
     ((unitOf P:FractionalIdeal (fw W)⁰ (fz W))^D P) =
    if P=.some x y h then D P else 0:=by
   intro P _
   rw [FractionalIdeal.count_zpow]
   cases P with
   | zero=>simp [unitOf,FractionalIdeal.count_one]
   | some x' y' h' =>
    have hval_u:fIc (fz W) (e8 W h)
      (WCR.XYIdeal' h' :
       FractionalIdeal (fw W)⁰ (fz W)) =
      if e8 W h'=e8 W h then 1 else 0:=by
     change fIc (fz W) (e8 W h)
      ((e8 W h').asIdeal:FractionalIdeal (fw W)⁰ (fz W))=_
     by_cases heq:e8 W h'=e8 W h
     · rw [if_pos heq,heq,FractionalIdeal.count_self]
     · rw [if_neg heq,FractionalIdeal.count_maximal_coprime (fz W) (e8 W h) heq]
    change fIc (fz W) (e8 W h)
      ((WCR.XYIdeal' h':FractionalIdeal (fw W)⁰ (fz W)))=_ at hval_u
    rw [show (unitOf (.some x' y' h'):FractionalIdeal (fw W)⁰ (fz W)) =
      (WCR.XYIdeal' h':FractionalIdeal (fw W)⁰ (fz W)) from rfl,
     hval_u]
    have h2:e8 W h'=e8 W h ↔
      pSm x' y' h'=.some x y h:=by
     constructor
     ·
      intro heq
      have hI:WCR.XYIdeal W.toAffine x' (C y') =
        WCR.XYIdeal W.toAffine x (C y) :=
       congrArg HeightOneSpectrum.asIdeal heq
      have hxy:x'=x∧y'=y:=by
       let polyX:F[X] →ₐ[F] F:=pAe x
       letI:Algebra F[X] F:=polyX.toRingHom.toAlgebra
       have hY_ev:Polynomial.eval₂ (Algebra.ofId F[X] F).toRingHom y W.toAffine.polynomial=0:=by
        change Polynomial.eval₂ polyX.toRingHom y (Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
         C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆))=0
        simp only [Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
        have hpx:∀ p:F[X],polyX.toRingHom p=pAe x p:=fun _=>rfl
        simp only [hpx,map_add,map_mul,map_pow,pAC,Polynomial.aeval_X]
        linear_combination (W.toAffine.equation_iff x y).mp h.1
       let ev:fw W →ₐ[F] F :=
        (AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId F[X] F) y hY_ev).restrictScalars F
       have hevX:∀ c:F,ev (cXX W.toAffine c)=x-c :=
        fun c=>by
         change (AdjoinRoot.liftAlgHom _ (Algebra.ofId F[X] F) y hY_ev)
          (aMp F[X] (fw W) (X-C c))=x-c
         rw [AlgHom.commutes]; change pAe x (X-C c)=x-c; simp
       have hevY:∀ c:F,ev (WCR.YClass W.toAffine (C c))=y-c :=
        fun c=>by
         change (AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId F[X] F) y hY_ev)
          (AdjoinRoot.root W.toAffine.polynomial-aMp F[X] (fw W) (C c))=y-c
         rw [map_sub,AdjoinRoot.liftAlgHom_root W.toAffine.polynomial (Algebra.ofId F[X] F) y hY_ev,AlgHom.commutes];change y-pAe x (C c)=y-c; simp
       have hker_sub:WCR.XYIdeal W.toAffine x (C y) ≤
         RingHom.ker ev.toRingHom:=by
        rw [WCR.XYIdeal,Ideal.span_le]
        rintro _ (rfl|rfl)
        · change ev _=0; rw [hevX,sub_self]
        · change ev _=0; rw [hevY,sub_self]
       constructor
       ·
        have h0:ev (cXX W.toAffine x')=0 :=
         hker_sub (hI ▸ iSs (Set.mem_insert _ _))
        rw [hevX] at h0; exact (sub_eq_zero.mp h0).symm
       ·
        have h0:ev (WCR.YClass W.toAffine (C y'))=0 :=
         hker_sub (hI ▸ iSs (Set.mem_insert_of_mem _ (sMs _)))
        rw [hevY] at h0; exact (sub_eq_zero.mp h0).symm
      congr 1 <;> [exact hxy.1; exact hxy.2]
     · intro hp; injection hp with hx hy; subst hx; subst hy; rfl
    simp [h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem:pSm x y h ∈ D.support
  · simp [hmem]
  · simp [hmem,Finsupp.notMem_support_iff.mp hmem]
 refine ⟨f,hf_ne,fun P=>?_⟩
 cases P with
 | some x y h=>exact hfin_eq x y h
 | zero =>
  have hpf:=dv W hf_ne
  have h3:Function.support (fun Q:W.toAffine.Point=>gj W Q f) ⊆
    (insert .zero D.support:Finset W.toAffine.Point):=by
   intro Q hQ
   cases Q with
   | zero=>exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
   | some x y h =>
    change f6 W h f≠0 at hQ;rw [hfin_eq x y h] at hQ;exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finsupp.mem_support_iff.mpr hQ))
  rw [finsum_eq_sum_of_support_subset _ h3] at hpf
  have h5:∑ Q ∈ (insert .zero D.support:Finset W.toAffine.Point),D Q=0:=by
   rw [← hdeg,Finsupp.sum]
   symm
   exact Finset.sum_subset (Finset.subset_insert _ _) fun Q _ hQ =>
    Finsupp.notMem_support_iff.mp hQ
  have h6:∑ Q ∈ (insert .zero D.support:Finset W.toAffine.Point).erase .zero,
    gj W Q f=∑ Q ∈ (insert .zero D.support:Finset W.toAffine.Point).erase .zero,D Q:=by
   refine Finset.sum_congr rfl fun Q hQ=>?_
   have hne:Q≠.zero:=(Finset.mem_erase.mp hQ).1
   cases Q with
   | zero=>exact absurd rfl hne
   | some x y h=>exact hfin_eq x y h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self _ _)] at hpf h5;rw [h6] at hpf
  exact by linarith
end HeliumLT.CurveDiv
end S_Part2c_DivisorTheory
section S_Part4_LocalReduction
namespace HeliumLT.LocalRed
open IsDedekindDomain NumberField Polynomial
open scoped WithZero
noncomputable def c6 (v:H1s (𝓞 ℚ)) :
  (𝓞 ℚ⧸v.asIdeal) ≃+* rFd (v.adicCompletionIntegers ℚ):=by
 let R:=v.adicCompletionIntegers ℚ;let K:=v.adicCompletion ℚ
 let φ:𝓞 ℚ →+* rFd R :=
  (rSd R).comp (aMp (𝓞 ℚ) R)
 have hker:RingHom.ker φ=v.asIdeal:=by
  ext r
  simp only [RingHom.mem_ker,φ,rCa,rEz];rw [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have hval_le:Valued.v (aMp (𝓞 ℚ) R r:K)≤1 :=
   (HeightOneSpectrum.mem_adicCompletionIntegers (K:=ℚ) (v:=v)).mp
    (aMp (𝓞 ℚ) R r).property
  have h4:Valued.v (aMp (𝓞 ℚ) R r:K)<1↔r ∈ v.asIdeal:=by
   rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply (R:=𝓞 ℚ) (K:=ℚ) (v:=v) r,HeightOneSpectrum.adicCompletion.valued_coe,vOA,HeightOneSpectrum.intValuation_lt_one_iff_mem]
  rw [← h4]
  exact ⟨fun hne=>lt_of_le_of_ne hval_le hne,ne_of_lt⟩
 haveI:CharZero K:=charZero_of_injective_algebraMap (aMp ℚ K).injective
 have h2:∀ q:ℚ,Valued.v (q:K)=v.valuation ℚ q:=fun q=>by
  have hO:∀ r:𝓞 ℚ,Valued.v (aMp (𝓞 ℚ) R r:K)=v.valuation ℚ (aMp (𝓞 ℚ) ℚ r):=fun r=>by
   rw [HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply (R:=𝓞 ℚ) (K:=ℚ) (v:=v) r,HeightOneSpectrum.adicCompletion.valued_coe]
  have hnat:∀ n:ℕ,Valued.v (n:K)=v.valuation ℚ (n:ℚ):=fun n=>by
   simpa [map_natCast] using hO (n:𝓞 ℚ)
  have hb:∀ z:ℤ,Valued.v (z:K)=v.valuation ℚ (z:ℚ):=fun z=>by
   simpa [map_intCast] using hO (z:𝓞 ℚ)
  rw [← Rat.num_div_den q,Rat.cast_div,map_div₀,map_div₀,show ((q.num:ℚ):K)=(q.num:K) by simp,show ((q.den:ℚ):K)=(q.den:K) by simp,hb,hnat]
 have hsurj:fSu φ:=by
  intro z
  obtain ⟨x,rfl⟩:=IsLocalRing.residue_surjective z
  have h8:DenseRange (fun q:ℚ=>(q:K)):=by
   have hd:=HeightOneSpectrum.denseRange_algebraMap (K:=ℚ) v
   convert hd using 1
   funext q; simp [eq_ratCast]
  have ha:IsOpen {y:K|Valued.v (x.1-y)<(1:ℤᵐ⁰)}:=by
   rw [isOpen_iff_mem_nhds]
   intro y hy
   refine Filter.mem_of_superset ((Valued.mem_nhds (x:=y)).mpr ⟨1,fun u hu=>hu⟩) ?_
   intro u hu
   change Valued.v (x.1-u)<1
   have:x.1-u=(x.1-y)-(u-y):=by ring
   rw [this]
   exact lt_of_le_of_lt (Valued.v.map_sub _ _) (max_lt hy (by simpa using hu))
  have hne:({y:K|Valued.v (x.1-y)<(1:ℤᵐ⁰)}).Nonempty:=⟨x.1,by simp⟩
  obtain ⟨q,hq⟩:=h8.exists_mem_open ha hne
  have h9:Valued.v (q:K)≤1:=by
   have h1:(q:K)=x.1-(x.1-(q:K)):=by ring
   rw [h1]
   exact (Valued.v.map_sub _ _).trans (max_le
    ((HeightOneSpectrum.mem_adicCompletionIntegers (K:=ℚ) (v:=v)).mp x.property) hq.le)
  have h5:(q.den:𝓞 ℚ) ∉ v.asIdeal:=by
   intro hd
   have h6:(q.num:𝓞 ℚ) ∉ v.asIdeal:=by
    intro hn
    have hcop:IsCoprime q.num (q.den:ℤ) :=
     Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_def] using q.reduced)
    obtain ⟨a,b,hab⟩:=hcop
    have h1:(1:𝓞 ℚ) ∈ v.asIdeal:=by
     have:(a:𝓞 ℚ)*(q.num:𝓞 ℚ)+(b:𝓞 ℚ)*(q.den:𝓞 ℚ)=1:=by
      exact_mod_cast hab
     rw [← this];exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hn) (v.asIdeal.mul_mem_left _ hd)
    exact v.isPrime.ne_top (iEt _ h1 isUnit_one)
   have h7:Valued.v ((q.den:ℚ):K)<1:=by
    rw [h2,show (q.den:ℚ)=aMp (𝓞 ℚ) ℚ (q.den:𝓞 ℚ) by simp,vOA,HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact hd
   have hnum_eq:Valued.v ((q.num:ℚ):K)=1:=by
    have hle:Valued.v ((q.num:ℚ):K)≤1:=by
     rw [h2,show (q.num:ℚ)=aMp (𝓞 ℚ) ℚ (q.num:𝓞 ℚ) by simp,vOA]
     exact v.intValuation_le_one (q.num:𝓞 ℚ)
    have hnl:¬ Valued.v ((q.num:ℚ):K)<1:=by
     intro hlt
     rw [h2,show (q.num:ℚ)=aMp (𝓞 ℚ) ℚ (q.num:𝓞 ℚ) by simp,vOA,HeightOneSpectrum.intValuation_lt_one_iff_mem] at hlt
     exact h6 hlt
    exact le_antisymm hle (not_lt.mp hnl)
   have hq_eq:(q:ℚ)=(q.num:ℚ)/(q.den:ℚ):=(Rat.num_div_den q).symm;rw [hq_eq,Rat.cast_div] at h9
   have h3:(0:ℤᵐ⁰)<Valued.v ((q.den:ℚ):K):=by
    rw [zero_lt_iff,Valuation.ne_zero_iff]
    exact_mod_cast (Nat.cast_ne_zero.mpr q.pos.ne')
   have hgt:1<Valued.v (((q.num:ℚ):K)/((q.den:ℚ):K)):=by
    rw [map_div₀,hnum_eq,one_lt_div₀ h3];exact h7
   exact not_lt.mpr h9 hgt
  have:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
  let:Field (𝓞 ℚ⧸v.asIdeal):=Ideal.Quotient.field v.asIdeal
  have h0:qMk v.asIdeal (q.den:𝓞 ℚ)≠0:=by
   rwa [ne_eq,qZr]
  obtain ⟨c,hc⟩:=qSj
   (qMk v.asIdeal (q.num:𝓞 ℚ)/qMk v.asIdeal (q.den:𝓞 ℚ))
  have hc_mem:c*(q.den:𝓞 ℚ)-(q.num:𝓞 ℚ) ∈ v.asIdeal:=by
   rw [← qZr,map_sub,map_mul,hc,div_mul_cancel₀ _ h0,sub_self]
  have hcq:Valued.v (aMp (𝓞 ℚ) R c-(q:K))<1:=by
   have hden_val:Valued.v ((q.den:ℚ):K)=1:=by
    have hle:Valued.v ((q.den:ℚ):K)≤1:=by
     rw [h2,show (q.den:ℚ)=aMp (𝓞 ℚ) ℚ (q.den:𝓞 ℚ) by simp,vOA]
     exact v.intValuation_le_one (q.den:𝓞 ℚ)
    have hnl:¬ Valued.v ((q.den:ℚ):K)<1:=by
     intro hlt
     rw [h2,show (q.den:ℚ)=aMp (𝓞 ℚ) ℚ (q.den:𝓞 ℚ) by simp,vOA,HeightOneSpectrum.intValuation_lt_one_iff_mem] at hlt
     exact h5 hlt
    exact le_antisymm hle (not_lt.mp hnl)
   have hden_ne:((q.den:ℚ):K)≠0:=by exact_mod_cast (Nat.cast_ne_zero.mpr q.pos.ne')
   have hdiff:(aMp (𝓞 ℚ) R c:K)-(q:K) =
     (aMp (𝓞 ℚ) K (c*(q.den:𝓞 ℚ)-(q.num:𝓞 ℚ)))/((q.den:ℚ):K):=by
    rw [show (q:K)=((q.num:ℚ):K)/((q.den:ℚ):K) by
     rw [← Rat.cast_div,Rat.num_div_den]]
    have hc_eq:(aMp (𝓞 ℚ) R c:K)=aMp (𝓞 ℚ) K c:=by
     have hc_int:c=(Rat.ringOfIntegersEquiv c:𝓞 ℚ):=by
      apply Rat.ringOfIntegersEquiv.injective; simp
     rw [hc_int,map_intCast,map_intCast];exact map_intCast R.subtype (Rat.ringOfIntegersEquiv c)
    rw [hc_eq,map_sub,map_mul];field_simp [hden_ne]
    congr 1
   rw [hdiff,map_div₀,hden_val,div_one,show aMp (𝓞 ℚ) K (c*(q.den:𝓞 ℚ)-(q.num:𝓞 ℚ)) =
     ((aMp (𝓞 ℚ) ℚ (c*(q.den:𝓞 ℚ)-(q.num:𝓞 ℚ)):ℚ):K) from rfl,
    h2,vOA,
    HeightOneSpectrum.intValuation_lt_one_iff_mem]
   exact hc_mem
  refine ⟨c,?_⟩
  change rSd R (aMp (𝓞 ℚ) R c)=rSd R x;rw [← sub_eq_zero,← map_sub,rEz,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff,HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
  have hlt:Valued.v ((aMp (𝓞 ℚ) R c:K)-x.1)<1:=by
   have:(aMp (𝓞 ℚ) R c:K)-x.1 =
     ((aMp (𝓞 ℚ) R c:K)-(q:K))-(x.1-(q:K)):=by ring
   rw [this];exact lt_of_le_of_lt (Valued.v.map_sub _ _) (max_lt hcq hq)
  exact ne_of_lt hlt
 exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
theorem residueField_props (v:H1s (𝓞 ℚ)) {m:ℕ}
  (hm_nm:(m:𝓞 ℚ) ∉ v.asIdeal) :
  let k:=rFd (v.adicCompletionIntegers ℚ);let p:=Nat.card k
  Finite k∧p.Prime∧CharP k p∧¬ (p∣m):=by
 intro k p
 let eInt:𝓞 ℚ ≃+* ℤ:=Rat.ringOfIntegersEquiv;let I:Ideal ℤ:=v.asIdeal.map eInt.toRingHom;have h3:I.IsPrime:=Ideal.map_isPrime_of_equiv eInt
 have h4:I≠⊥:=by
  intro hb
  apply v.ne_bot
  ext x
  constructor
  ·
   intro hx
   have:eInt x ∈ I:=Ideal.mem_map_of_mem _ hx
   rw [hb,Ideal.mem_bot] at this
   exact eInt.injective (by simpa using this)
  · intro hx; rw [Ideal.mem_bot.mp hx]; exact v.asIdeal.zero_mem
 obtain ⟨g,hg⟩:=IsPrincipalIdealRing.principal I
 have hg0:g≠0:=by
  intro h0; rw [h0,Submodule.span_zero_singleton] at hg; exact h4 hg
 have hg_prime:Prime g:=(Ideal.span_singleton_prime hg0).mp (by
  have hI_eq':iSp ({g}:Set ℤ)=I:=hg.symm
  rwa [hI_eq'])
 have h2:g.natAbs.Prime:=Int.prime_iff_natAbs_prime.mp hg_prime
 have hI_eq:I=iSp {(g.natAbs:ℤ)}:=by
  rw [hg];exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)
 let eZMod:(𝓞 ℚ⧸v.asIdeal) ≃+* ZMod g.natAbs :=
  (Ideal.quotientEquiv v.asIdeal I eInt rfl).trans
   ((Ideal.quotEquivOfEq hI_eq).trans (Int.quotientSpanNatEquivZMod g.natAbs))
 let ek:k ≃+* ZMod g.natAbs:=(c6 v).symm.trans eZMod
 haveI:NeZero g.natAbs:=⟨h2.ne_zero⟩
 have hfin:Finite k:=Finite.of_equiv (ZMod g.natAbs) ek.symm.toEquiv
 have hp_eq:p=g.natAbs:=by
  change Nat.card k=g.natAbs;rw [Nat.card_congr ek.toEquiv,Nat.card_zmod]
 have h5:CharP k p:=by
  rw [hp_eq]
  haveI:CharP (ZMod g.natAbs) g.natAbs:=ZMod.charP g.natAbs
  exact ⟨fun n=>by
   have h1:(n:k)=0↔ek (n:k)=0:=⟨fun h=>by simp [h],fun h=>ek.injective (by simpa using h)⟩
   rw [h1,map_natCast,CharP.cast_eq_zero_iff (ZMod g.natAbs) g.natAbs]⟩
 have hndvd:¬ (p∣m):=by
  rw [hp_eq]
  intro hd
  have hmI:(m:ℤ) ∈ I:=by
   rw [hI_eq,iMs]
   exact_mod_cast hd
  rcases (Ideal.mem_map_iff_of_surjective eInt.toRingHom eInt.surjective).mp hmI with ⟨x,hx,hxe⟩
  have hx_eq:x=(m:𝓞 ℚ):=eInt.injective (by simpa using hxe)
  exact hm_nm (hx_eq ▸ hx)
 exact ⟨hfin,hp_eq ▸ h2,h5,hndvd⟩
section ReductionHom
variable {A M:Type*} [CommRing A] [IsDomain A] [DVR A]
 [Field M] [Algebra A M] [IsFractionRing A M] [DecidableEq M]
lemma ce (A:Type*) [CommRing A] [IsDomain A] [DVR A] :
  mId A≠⊥:=by
 obtain ⟨ϖ,hϖ⟩:=eIr A
 intro hb
 have hm:ϖ ∈ mId A:=by
  rw [(iIu ϖ).mp hϖ];exact iSs (sMs ϖ)
 rw [hb,Ideal.mem_bot] at hm;exact hϖ.ne_zero hm
noncomputable def gg (A M:Type*) [CommRing A] [IsDomain A] [DVR A]
  [Field M] [Algebra A M] [IsFractionRing A M]:Valuation M ℤᵐ⁰ :=
 (⟨mId A,(mId.isMaximal A).isPrime,
  ce A⟩:H1s A).valuation M
lemma c7 (x:M) :
  gg A M x≤1↔∃ a:A,aMp A M a=x:=by
 let v:H1s A :=
  ⟨mId A,(mId.isMaximal A).isPrime,
   ce A⟩
 change v.valuation M x≤1↔∃ a:A,aMp A M a=x
 constructor
 ·
  intro h
  by_cases hx0:x=0
  · exact ⟨0,by simp [hx0]⟩
  ·
   obtain ⟨a,b,hb,hdiv⟩:=dSj (A:=A) x
   have hb0:b≠0:=nonZeroDivisors.ne_zero hb
   have hsub:v.valuation M x=v.intValuation a/v.intValuation b:=by
    rw [← hdiv,map_div₀,vOA,vOA]
   rw [hsub,div_le_one₀ (zero_lt_iff.mpr (v.intValuation_ne_zero b hb0))] at h
   obtain ⟨ϖ,hϖ⟩:=eIr A
   obtain ⟨na,ua,ha_eq⟩:=eUm
    (show a≠0 by intro h0; subst h0; simp [hdiv.symm] at hx0) hϖ
   obtain ⟨nb,ub,hb_eq⟩:=eUm hb0 hϖ
   have h1:∀ (n:ℕ) (u:Aˣ),v.intValuation ((u:A)*ϖ^n) =
     mOa (-(n:ℤ)):=by
    intro n u
    have hvu:v.intValuation (u:A)=1 :=
     v.intValuation_eq_one_iff.mpr (fun hm =>
      v.isPrime.ne_top (iEt _ hm u.isUnit))
    have hvϖ:v.intValuation ϖ=mOa (-1:ℤ):=by
     have h2:v.asIdeal=iSp {ϖ} :=
      (iIu ϖ).mp hϖ
     exact v.intValuation_singleton (ne_zero_of_dvd_ne_zero (by exact hϖ.ne_zero) dvd_rfl) h2
    rw [map_mul,hvu,one_mul,map_pow,hvϖ,← WithZero.coe_pow,← ofAdd_nsmul]
    congr 2; ring
   rw [ha_eq,hb_eq,h1,h1] at h
   have h3:nb≤na:=by
    have:(-(na:ℤ))≤-(nb:ℤ):=by
     exact_mod_cast (wLe.mp h)
    omega
   refine ⟨(ua:A)*↑ub⁻¹*ϖ^(na-nb),?_⟩
   rw [← hdiv,ha_eq,hb_eq]
   have hbi:aMp A M (b)≠0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (fIj A M) hb
   have hϖi:aMp A M ϖ≠0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (fIj A M)
     (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
   rw [eq_div_iff (by rw [← hb_eq]; exact hbi)]
   simp only [map_mul,map_pow]
   have:(aMp A M (ua:A)*aMp A M ↑ub⁻¹*aMp A M ϖ^(na-nb)) *
     (aMp A M (ub:A)*aMp A M ϖ^nb) =
     aMp A M (ua:A)*aMp A M ϖ^(na-nb+nb):=by
    rw [pow_add]
    have hu:aMp A M ↑ub⁻¹*aMp A M (ub:A)=1:=by
     rw [← map_mul,Units.inv_mul,map_one]
    calc
     _ = aMp A M (ua:A)*(aMp A M ↑ub⁻¹*aMp A M (ub:A)) *
       (aMp A M ϖ^(na-nb)*aMp A M ϖ^nb):=by ring
     _ = _:=by rw [hu,mul_one]
   rw [this,Nat.sub_add_cancel h3]
 ·
  rintro ⟨a,rfl⟩
  rw [vOA];exact v.intValuation_le_one a
lemma bq (a:A) :
  gg A M (aMp A M a)<1↔a ∈ mId A:=by
 let v:H1s A :=
  ⟨mId A,(mId.isMaximal A).isPrime,
   ce A⟩
 change v.valuation M (aMp A M a)<1↔a ∈ v.asIdeal;rw [vOA];exact v.intValuation_lt_one_iff_mem a
lemma c8 (W:WCr A) :
  HeliumLT.FormalGroup.IsIntegralVal (gg A M) (W.map (aMp A M)) :=
 {
  a₁:=(c7 _).mpr ⟨W.a₁,rfl⟩
  a₂:=(c7 _).mpr ⟨W.a₂,rfl⟩
  a₃:=(c7 _).mpr ⟨W.a₃,rfl⟩
  a₄:=(c7 _).mpr ⟨W.a₄,rfl⟩
  a₆:=(c7 _).mpr ⟨W.a₆,rfl⟩ }
lemma ak {W:WCr A} {x y:M}
  (heq:(W.map (aMp A M)).toAffine.Equation x y)
  (hx:gg A M x≤1) :
  gg A M y≤1:=by
 have hI:=c8 (A:=A) (M:=M) W
 by_contra hgt; push Not at hgt
 have:=HeliumLT.FormalGroup.formal_x_gt_one_of_y_gt_one hI heq hgt
 exact not_lt.mpr hx this
noncomputable def f7 (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)]
  (P:(W.map (aMp A M)).toAffine.Point) :
  (W.map (rSd A)).toAffine.Point :=
 open Classical in
 match P with
 | .zero=>.zero
 | .some x y h =>
  if hx:gg A M x≤1 then
   let a:=((c7 (A:=A) (M:=M) x).mp hx).choose;let ha:=((c7 (A:=A) (M:=M) x).mp hx).choose_spec;let hy:gg A M y≤1:=ak h.1 hx;let b:=((c7 (A:=A) (M:=M) y).mp hy).choose;let hb:=((c7 (A:=A) (M:=M) y).mp hy).choose_spec
   let heq_k:(W.map (rSd A)).toAffine.Equation
     (rSd A a) (rSd A b):=by
    have h1:(W.toAffine.Equation a b):=by
     rw [eIf];apply fIj A M;have h0:=(eIf x y).mp h.1;rw [← ha,← hb] at h0;simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using h0
    rw [eIf];have h0:=(eIf a b).mp h1
    have:=congrArg (rSd A) h0
    simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using this
   .some (rSd A a) (rSd A b)
    (eNs.mp heq_k)
  else .zero
lemma ea (W:WCr A)
 [(W.map (rSd A)).IsElliptic]
 [DecidableEq (rFd A)] :
 f7 (M:=M) W 0=0:=rfl
lemma cf (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)]
  {x y:M} (h:(W.map (aMp A M)).toAffine.Nonsingular x y)
  {a b:A} (ha:aMp A M a=x) (hb:aMp A M b=y)
  (hk:(W.map (rSd A)).toAffine.Nonsingular
   (rSd A a) (rSd A b)) :
  f7 (M:=M) W (.some x y h) =
   .some (rSd A a) (rSd A b) hk:=by
 have hx:gg A M x≤1:=(c7 x).mpr ⟨a,ha⟩
 simp only [f7,dif_pos hx]
 have ha':((c7 x).mp hx).choose=a :=
  fIj A M (((c7 x).mp hx).choose_spec.trans ha.symm)
 have hy:gg A M y≤1:=ak h.1 hx
 have hb':((c7 y).mp hy).choose=b :=
  fIj A M (((c7 y).mp hy).choose_spec.trans hb.symm)
 congr 1 <;> [exact congrArg _ ha'; exact congrArg _ hb']
lemma cg (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)]
  {x y:M} (h:(W.map (aMp A M)).toAffine.Nonsingular x y)
  (hx:1<gg A M x) :
  f7 (M:=M) W (.some x y h)=0:=by
 have hnl:¬ gg A M x≤1:=not_le.mpr hx;unfold f7
 dsimp only
 rw [dif_neg hnl];exact rfl
lemma b3 (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)]
  (P:(W.map (aMp A M)).toAffine.Point) :
  f7 (M:=M) W P=0 ↔
   HeliumLT.FormalGroup.InFormal (gg A M) (W.map (aMp A M)) P:=by
 cases P with
 | zero =>
  rw [← WPt.zero_def,ea]
  exact ⟨fun _=>trivial,fun _=>rfl⟩
 | some x y h =>
  change _↔1<gg A M x
  constructor
  ·
   intro hr
   by_contra hle; push Not at hle
   obtain ⟨a,ha⟩:=(c7 x).mp hle
   obtain ⟨b,hb⟩:=(c7 y).mp (ak h.1 hle)
   have heq_k:(W.map (rSd A)).toAffine.Equation
     (rSd A a) (rSd A b):=by
    have hA:W.toAffine.Equation a b:=by
     rw [eIf];apply fIj A M;have h0:=(eIf x y).mp h.1;rw [← ha,← hb] at h0;simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using h0
    rw [eIf]
    have:=congrArg (rSd A) ((eIf a b).mp hA)
    simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using this
   exact absurd (cf W h ha hb
    (eNs.mp heq_k) ▸ hr)
    (WPt.some_ne_zero _)
  · exact cg W h
lemma ew (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)]
  (P:(W.map (aMp A M)).toAffine.Point) :
  f7 (M:=M) W (-P)=-f7 (M:=M) W P:=by
 cases P with
 | zero =>
  rw [← WPt.zero_def,WPt.neg_zero,ea,WPt.neg_zero]
 | some x y h =>
  rw [WPt.neg_some]
  by_cases hx:gg A M x≤1
  ·
   obtain ⟨a,ha⟩:=(c7 x).mp hx
   obtain ⟨b,hb⟩:=(c7 y).mp (ak h.1 hx)
   have h3:aMp A M (W.toAffine.negY a b) =
     (W.map (aMp A M)).toAffine.negY x y:=by
    rw [← ha,← hb];simp [nYY,map_neg,map_sub,map_mul,map_add,WeierstrassCurve.toAffine]
   have h1:rSd A (W.toAffine.negY a b) =
     (W.map (rSd A)).toAffine.negY
      (rSd A a) (rSd A b):=by
    simp [nYY,map_neg,map_sub,map_mul,map_add,WeierstrassCurve.toAffine]
   have heq_k:(W.map (rSd A)).toAffine.Equation
     (rSd A a) (rSd A b):=by
    have hA:W.toAffine.Equation a b:=by
     rw [eIf];apply fIj A M;have h0:=(eIf x y).mp h.1;rw [← ha,← hb] at h0;simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using h0
    rw [eIf]
    have:=congrArg (rSd A) ((eIf a b).mp hA)
    simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using this
   have hns_k:(W.map (rSd A)).toAffine.Nonsingular
     (rSd A a) (rSd A b) :=
    eNs.mp heq_k
   have h2:(W.map (rSd A)).toAffine.Nonsingular
     (rSd A a) (rSd A (W.toAffine.negY a b)):=by
    rw [h1];exact (WeierstrassCurve.Affine.nonsingular_neg ..).mpr hns_k
   rw [cf W _ ha h3 h2,cf W h ha hb hns_k,WPt.neg_some]
   congr 1
  ·
   push Not at hx
   rw [cg W _ hx,cg W h hx,WPt.neg_zero]
private lemma dw {F:Type*} [Field F] [DecidableEq F]
  {W:WCr F} {x₁ y₁ x₂ y₂:F}
  (h₁:W.toAffine.Equation x₁ y₁) (h₂:W.toAffine.Equation x₂ y₂)
  (hxy:¬(x₁=x₂∧y₁=W.toAffine.negY x₂ y₂)) :
  W.toAffine.slope x₁ x₂ y₁ y₂*(y₁+y₂+W.a₁*x₂+W.a₃) =
   x₁^2+x₁*x₂+x₂^2+W.a₂*(x₁+x₂)+W.a₄-W.a₁*y₁:=by
 by_cases hx:x₁=x₂
 ·
  subst hx
  have hy:y₁≠W.toAffine.negY x₁ y₂:=fun h=>hxy ⟨rfl,h⟩
  have heqy:=WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy;subst heqy
  have hD_ne:2*y₁+W.a₁*x₁+W.a₃≠0:=by
   intro h0; apply hy; rw [nYY]; linear_combination h0
  rw [W.toAffine.slope_of_Y_ne rfl hy]
  have h1:y₁-W.toAffine.negY x₁ y₁=2*y₁+W.a₁*x₁+W.a₃:=by
   rw [nYY]; ring
  rw [h1,show y₁+y₁+W.a₁*x₁+W.a₃=2*y₁+W.a₁*x₁+W.a₃ by ring,div_mul_cancel₀ _ hD_ne]
  ring
 ·
  rw [W.toAffine.slope_of_X_ne (y₁:=y₁) (y₂:=y₂) hx]
  have hdiff:(y₁-y₂)*(y₁+y₂+W.a₁*x₂+W.a₃) =
    (x₁-x₂)*(x₁^2+x₁*x₂+x₂^2+W.a₂*(x₁+x₂)+W.a₄-W.a₁*y₁):=by
   have e1:=(eIf x₁ y₁).mp h₁;have e2:=(eIf x₂ y₂).mp h₂
   linear_combination e1-e2
  rw [div_mul_eq_mul_div,hdiff,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hx)]
lemma ey (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)]
  (P Q:(W.map (aMp A M)).toAffine.Point) :
  f7 (M:=M) W (P+Q)=f7 (M:=M) W P+f7 (M:=M) W Q:=by
 let v:=gg A M;let WM:=W.map (aMp A M);let Wk:=W.map (rSd A);have hI:HeliumLT.FormalGroup.IsIntegralVal v WM:=c8 W
 have h4:∀ R S:WM.toAffine.Point,
   R+S=0→f7 (M:=M) W R+f7 (M:=M) W S=0:=by
  intro R S hRS
  rw [eq_neg_of_add_eq_zero_left hRS,ew,neg_add_cancel]
 cases P with
 | zero =>
  rw [← WPt.zero_def,zero_add,ea,zero_add]
 | some x₁ y₁ h₁ =>
  cases Q with
  | zero =>
   rw [← WPt.zero_def,add_zero,ea,add_zero]
  | some x₂ y₂ h₂ =>
   by_cases hxy:x₁=x₂∧y₁=WM.toAffine.negY x₂ y₂
   ·
    have hneg:pSm x₁ y₁ h₁ =
      -pSm x₂ y₂ h₂:=by
     rw [WPt.neg_some]
     congr 1; exact hxy.1; exact hxy.2
    rw [hneg,neg_add_cancel,ea,ew,neg_add_cancel]
   ·
    set l:=WM.toAffine.slope x₁ x₂ y₁ y₂;set x₃:=WM.toAffine.addX x₁ x₂ l;set y₃:=WM.toAffine.addY x₁ x₂ y₁ l;have h₃:WM.toAffine.Nonsingular x₃ y₃:=WM.toAffine.nonsingular_add h₁ h₂ hxy
    have hadd_eq:pSm x₁ y₁ h₁ +
      pSm x₂ y₂ h₂=.some x₃ y₃ h₃ :=
     WPt.add_some hxy
    rw [hadd_eq]
    by_cases hx₁:v x₁≤1
    ·
     by_cases hx₂:v x₂≤1
     ·
      obtain ⟨a₁,ha₁⟩:=(c7 x₁).mp hx₁
      obtain ⟨b₁,hb₁⟩:=(c7 y₁).mp (ak h₁.1 hx₁)
      obtain ⟨a₂,ha₂⟩:=(c7 x₂).mp hx₂
      obtain ⟨b₂,hb₂⟩:=(c7 y₂).mp (ak h₂.1 hx₂)
      have mk_ns:∀ {x y:M} {a b:A},WM.toAffine.Equation x y →
        aMp A M a=x→aMp A M b=y →
        Wk.toAffine.Nonsingular (rSd A a) (rSd A b):=by
       intro x y a b heq ha hb
       apply eNs.mp
       have hA:W.toAffine.Equation a b:=by
        rw [eIf];apply fIj A M;have h0:=(eIf x y).mp heq;rw [← ha,← hb] at h0;simpa only [map_add,map_mul,map_pow,WeierstrassCurve.toAffine,WM,ma1,ma2,ma3,ma4,ma6] using h0
       rw [eIf]
       have ha9:=congrArg (rSd A)
        ((eIf a b).mp hA)
       simpa only [map_add,map_mul,map_pow,WeierstrassCurve.toAffine,Wk,ma1,ma2,ma3,ma4,ma6] using ha9
      have hns₁_k:=mk_ns h₁.1 ha₁ hb₁;have hns₂_k:=mk_ns h₂.1 ha₂ hb₂;rw [cf W h₁ ha₁ hb₁ hns₁_k,cf W h₂ ha₂ hb₂ hns₂_k];have h6:=dw h₁.1 h₂.1 hxy
      by_cases hl_le:v l≤1
      ·
       obtain ⟨lA,hlA⟩:=(c7 l).mp hl_le
       have hx₃_eq:aMp A M (lA^2+W.a₁*lA-W.a₂-a₁-a₂)=x₃:=by
        change aMp A M (lA^2+W.a₁*lA-W.a₂-a₁-a₂) =
         l^2+WM.a₁*l-WM.a₂-x₁-x₂
        rw [← hlA,← ha₁,← ha₂];simp only [map_sub,map_add,map_mul,map_pow,WM,ma1,ma2]
       have hy₃_eq:aMp A M (W.toAffine.negY
         (lA^2+W.a₁*lA-W.a₂-a₁-a₂)
         (lA*(lA^2+W.a₁*lA-W.a₂-a₁-a₂)+(b₁-lA*a₁)))=y₃:=by
        dsimp only [y₃,aYY,nAY,nYY];simp only [aXX,← hlA,← ha₁,← ha₂,← hb₁,map_neg,map_sub,map_add,map_mul,map_pow,WeierstrassCurve.toAffine,WM,ma1,ma2,ma3];ring
       have hns₃_k:=mk_ns h₃.1 hx₃_eq hy₃_eq;rw [cf W h₃ hx₃_eq hy₃_eq hns₃_k]
       have ha5:¬(rSd A a₁=rSd A a₂ ∧
         rSd A b₁=Wk.toAffine.negY
          (rSd A a₂) (rSd A b₂)):=by
        rintro ⟨hxk,hyk⟩
        have h8:a₁-a₂ ∈ mId A:=by
         rwa [← rEz,map_sub,sub_eq_zero]
        have h9:b₁+b₂+W.a₁*a₂+W.a₃ ∈ mId A:=by
         rw [← rEz];simp only [nYY,WeierstrassCurve.toAffine] at hyk;simp only [map_add,map_mul]
         change rSd A b₁+rSd A b₂ +
          Wk.a₁*rSd A a₂+Wk.a₃=0
         linear_combination hyk
        have hrhs_mem:a₁^2+a₁*a₂+a₂^2+W.a₂*(a₁+a₂)+W.a₄-W.a₁*b₁ ∈
          mId A:=by
         have hA_eq:lA*(b₁+b₂+W.a₁*a₂+W.a₃) =
           a₁^2+a₁*a₂+a₂^2+W.a₂*(a₁+a₂)+W.a₄-W.a₁*b₁:=by
          apply fIj A M
          have hs:l*(y₁+y₂+WM.a₁*x₂+WM.a₃) =
            x₁^2+x₁*x₂+x₂^2+WM.a₂*(x₁+x₂)+WM.a₄-WM.a₁*y₁:=h6
          rw [← hlA,← ha₁,← ha₂,← hb₁,← hb₂] at hs
          simpa only [map_add,map_sub,map_mul,map_pow,WM,ma1,ma2,ma3,ma4]
           using hs
         rw [← hA_eq];exact (mId A).mul_mem_left lA h9
        have hn:2*rSd A b₁ +
          Wk.a₁*rSd A a₁+Wk.a₃=0:=by
         have h0:=(rEz _).mpr h9
         have heq_y:rSd A b₂=rSd A b₁:=by
          have ho:(y₁-y₂)=l*(x₁-x₂):=by
           by_cases hx:x₁=x₂
           ·
            subst hx
            have hy:=WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl
             (fun h=>hxy ⟨rfl,h⟩)
            subst hy; simp
           ·
            rw [show l=WM.toAffine.slope x₁ x₂ y₁ y₂ from rfl,WM.toAffine.slope_of_X_ne (y₁:=y₁) (y₂:=y₂) hx];field_simp [sub_ne_zero.mpr hx]
          have ha6:b₁-b₂=lA*(a₁-a₂):=by
           apply fIj A M
           simpa [← hlA,← ha₁,← ha₂,← hb₁,← hb₂,map_sub,map_mul] using ho
          have:=congrArg (rSd A) ha6
          rw [map_sub,map_mul,(rEz _).mpr h8,mul_zero] at this;exact (sub_eq_zero.mp this).symm
         simp only [map_add,map_mul] at h0;rw [← hxk,heq_y] at h0
         change 2*rSd A b₁ +
          rSd A W.a₁*rSd A a₁ +
          rSd A W.a₃=0
         linear_combination h0
        have hq:3*rSd A a₁^2 +
          2*Wk.a₂*rSd A a₁+Wk.a₄ -
          Wk.a₁*rSd A b₁=0:=by
         have h0:=(rEz _).mpr hrhs_mem;simp only [map_add,map_sub,map_mul,map_pow] at h0;rw [← hxk] at h0
         change 3*rSd A a₁^2 +
          2*rSd A W.a₂*rSd A a₁ +
          rSd A W.a₄ -
          rSd A W.a₁*rSd A b₁=0
         linear_combination h0
        rcases (WeierstrassCurve.Affine.nonsingular_iff' .. |>.mp hns₁_k).2 with h1|h2
        · exact h1 (by linear_combination -hq)
        · exact h2 hn
       rw [WPt.add_some ha5]
       have hr:rSd A lA =
         Wk.toAffine.slope (rSd A a₁) (rSd A a₂)
          (rSd A b₁) (rSd A b₂):=by
        by_cases hxk:rSd A a₁=rSd A a₂
        ·
         have heq_y:rSd A b₁=rSd A b₂:=by
          have ho:y₁-y₂=l*(x₁-x₂):=by
           by_cases hx:x₁=x₂
           ·
            subst hx
            have hy:=WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl
             (fun h=>hxy ⟨rfl,h⟩)
            subst hy; simp
           ·
            rw [show l=WM.toAffine.slope x₁ x₂ y₁ y₂ from rfl,WM.toAffine.slope_of_X_ne (y₁:=y₁) (y₂:=y₂) hx];field_simp [sub_ne_zero.mpr hx]
          have ha6:b₁-b₂=lA*(a₁-a₂):=by
           apply fIj A M
           simpa [← hlA,← ha₁,← ha₂,← hb₁,← hb₂,map_sub,map_mul] using ho
          have:=congrArg (rSd A) ha6
          rw [map_sub,map_mul,map_sub,hxk,sub_self,mul_zero] at this;exact sub_eq_zero.mp this
         have ht:rSd A b₁≠Wk.toAffine.negY
           (rSd A a₁) (rSd A b₁):=fun h =>
          ha5 ⟨hxk,by rwa [← hxk,← heq_y]⟩
         have hD_ne:2*rSd A b₁ +
           Wk.a₁*rSd A a₁+Wk.a₃≠0:=by
          intro h0; apply ht; rw [nYY]; linear_combination h0
         have he:rSd A b₁-Wk.toAffine.negY
           (rSd A a₁) (rSd A b₁)≠0 :=
          sub_ne_zero.mpr ht
         rw [hxk,← heq_y,Wk.toAffine.slope_of_Y_ne rfl (by rwa [hxk] at ht),eq_div_iff (by rwa [← hxk])]
         have hA_eq:lA*(b₁+b₂+W.a₁*a₂+W.a₃) =
           a₁^2+a₁*a₂+a₂^2+W.a₂*(a₁+a₂)+W.a₄-W.a₁*b₁:=by
          apply fIj A M
          have hs:l*(y₁+y₂+WM.a₁*x₂+WM.a₃) =
            x₁^2+x₁*x₂+x₂^2+WM.a₂*(x₁+x₂)+WM.a₄-WM.a₁*y₁:=h6
          rw [← hlA,← ha₁,← ha₂,← hb₁,← hb₂] at hs
          simpa only [map_add,map_sub,map_mul,map_pow,WM,ma1,ma2,ma3,ma4]
           using hs
         have ha9:=congrArg (rSd A) hA_eq;simp only [map_mul,map_add,map_sub,map_pow] at ha9;rw [← heq_y,hxk] at ha9;simp only [nYY,WeierstrassCurve.toAffine,Wk,ma1,ma2,ma3,ma4,← heq_y] at ha9 ⊢
         linear_combination ha9
        ·
         rw [Wk.toAffine.slope_of_X_ne (y₁:=rSd A b₁)
          (y₂:=rSd A b₂) hxk,eq_div_iff (sub_ne_zero.mpr hxk)]
         have hx_ne:x₁≠x₂:=fun hx=>hxk (by
          have:a₁=a₂:=fIj A M (ha₁.trans (hx.trans ha₂.symm))
          rw [this])
         have ho:l*(x₁-x₂)=y₁-y₂:=by
          rw [show l=WM.toAffine.slope x₁ x₂ y₁ y₂ from rfl,WM.toAffine.slope_of_X_ne (y₁:=y₁) (y₂:=y₂) hx_ne,div_mul_cancel₀ _ (sub_ne_zero.mpr hx_ne)]
         have ha6:lA*(a₁-a₂)=b₁-b₂:=by
          apply fIj A M
          simpa [← hlA,← ha₁,← ha₂,← hb₁,← hb₂,map_sub,map_mul] using ho
         have:=congrArg (rSd A) ha6
         simpa [map_mul,map_sub] using this
       congr 1
       ·
        simp [aXX,← hr,map_sub,map_add,map_mul,map_pow,Wk]
       ·
        simp only [aYY,nAY,nYY,aXX,← hr,map_neg,map_sub,map_add,map_mul,map_pow,WeierstrassCurve.toAffine,Wk,ma1,ma2,ma3];ring
      ·
       push Not at hl_le
       have hl_ne:l≠0:=fun h0=>by simp [h0] at hl_le
       have h7:v l⁻¹<1:=by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hl_le
       have hx₃_gt:1<v x₃:=by
        dsimp only [x₃,aXX]
        have hu:v l<v l^2:=by
         rw [sq]; simpa using mul_lt_mul_of_pos_left hl_le (lt_trans zero_lt_one hl_le)
        have hlow:v (WM.a₁*l-WM.a₂-x₁-x₂)<v l^2:=by
         refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ (lt_of_le_of_lt hx₂ (lt_trans hl_le hu)))
         refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ (lt_of_le_of_lt hx₁ (lt_trans hl_le hu)))
         refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ (lt_of_le_of_lt hI.a₂ (lt_trans hl_le hu)))
         exact lt_of_le_of_lt (HeliumLT.FormalGroup.v_mul_le_of_le_one hI.a₁ le_rfl) hu
        have hval:v (l^2+(WM.a₁*l-WM.a₂-x₁-x₂))=v l^2:=by
         rw [v.map_add_of_distinct_val (by rw [map_pow]; exact hlow.ne.symm),map_pow,max_eq_left hlow.le]
        have:l^2+WM.a₁*l-WM.a₂-x₁-x₂ =
          l^2+(WM.a₁*l-WM.a₂-x₁-x₂):=by ring
        rw [this,hval];exact lt_trans hl_le hu
       rw [cg W h₃ hx₃_gt]
       have hxk:rSd A a₁=rSd A a₂:=by
        have ho:y₁-y₂=l*(x₁-x₂):=by
         by_cases hx:x₁=x₂
         ·
          subst hx
          have hy:=WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 rfl
           (fun h=>hxy ⟨rfl,h⟩)
          subst hy; simp
         ·
          rw [show l=WM.toAffine.slope x₁ x₂ y₁ y₂ from rfl,WM.toAffine.slope_of_X_ne (y₁:=y₁) (y₂:=y₂) hx];field_simp [sub_ne_zero.mpr hx]
        have hlt:v (x₁-x₂)<1:=by
         have:x₁-x₂=l⁻¹*(y₁-y₂):=by
          rw [ho]; field_simp [hl_ne]
         have hc:v (y₁-y₂)≤1 :=
          (v.map_sub _ _).trans (max_le
           (ak h₁.1 hx₁)
           (ak h₂.1 hx₂))
         rw [this,map_mul]
         calc
          v l⁻¹*v (y₁-y₂)
           ≤ v l⁻¹*1:=mul_le_mul_of_nonneg_left hc zero_le
          _ = v l⁻¹:=mul_one _
          _<1:=h7
        have hmem:a₁-a₂ ∈ mId A :=
         (bq (A:=A) (M:=M) (a₁-a₂)).mp (by
          rw [map_sub,ha₁,ha₂]; exact hlt)
        exact sub_eq_zero.mp (by rw [← map_sub]; exact (rEz _).mpr hmem)
       have hyk:rSd A b₁=Wk.toAffine.negY
         (rSd A a₂) (rSd A b₂):=by
        have hf:v (y₁+y₂+WM.a₁*x₂+WM.a₃)<1:=by
         have hg:v (x₁^2+x₁*x₂+x₂^2+WM.a₂*(x₁+x₂) +
           WM.a₄-WM.a₁*y₁)≤1:=by
          have hy1:=ak h₁.1 hx₁
          refine (v.map_sub _ _).trans (max_le ?_ (by
           rw [map_mul]; exact mul_le_one₀ hI.a₁ zero_le hy1))
          refine (v.map_add _ _).trans (max_le ?_ hI.a₄)
          refine (v.map_add _ _).trans (max_le ?_ (by
           rw [map_mul]; exact mul_le_one₀ hI.a₂ zero_le ((v.map_add _ _).trans (max_le hx₁ hx₂))))
          refine (v.map_add _ _).trans (max_le ?_ (by rw [map_pow]; exact pow_le_one₀ zero_le hx₂))
          refine (v.map_add _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx₁)
           (by rw [map_mul]; exact mul_le_one₀ hx₁ zero_le hx₂))
         have:y₁+y₂+WM.a₁*x₂+WM.a₃ =
           l⁻¹*(x₁^2+x₁*x₂+x₂^2+WM.a₂*(x₁+x₂) +
            WM.a₄-WM.a₁*y₁):=by
          field_simp [hl_ne]; linear_combination h6
         rw [this,map_mul]
         exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hg zero_le) (by simpa using h7)
        have hmem:b₁+b₂+W.a₁*a₂+W.a₃ ∈ mId A :=
         (bq (A:=A) (M:=M) _).mp (by
          simpa [map_add,map_mul,ha₂,hb₁,hb₂,WM] using hf)
        have:=(rEz _).mpr hmem
        simp only [map_add,map_mul] at this;rw [nYY]
        change rSd A b₁ =
         -(rSd A b₂)-rSd A W.a₁*rSd A a₂ -
          rSd A W.a₃
        linear_combination this
       symm
       rw [show pSm (rSd A a₁)
         (rSd A b₁) hns₁_k =
         -pSm (rSd A a₂)
          (rSd A b₂) hns₂_k by
        rw [WPt.neg_some]; congr 1]
       exact neg_add_cancel _
     ·
      push Not at hx₂
      rw [cg W h₂ hx₂,add_zero];have h:=redPoint_add_of_formal_right W h₁ h₂ hx₁ hx₂ hxy;rwa [hadd_eq] at h
    ·
     push Not at hx₁
     by_cases hx₂:v x₂≤1
     ·
      have hd:pSm x₂ y₂ h₂ +
        pSm x₁ y₁ h₁ =
        pSm x₃ y₃ h₃:=by rw [add_comm,hadd_eq]
      rw [cg W h₁ hx₁,zero_add]
      have h:=redPoint_add_of_formal_right W h₂ h₁ hx₂ hx₁ (fun ⟨hx,hy⟩ =>
       hxy ⟨hx.symm,by
        dsimp only [nYY] at hy ⊢;rw [hx];have hy':y₂=-y₁-WM.toAffine.a₁*x₁-WM.toAffine.a₃:=hy
        linear_combination hy'⟩)
      rwa [hd] at h
     ·
      push Not at hx₂
      rw [cg W h₁ hx₁,cg W h₂ hx₂,add_zero]
      have hδ1:v (HeliumLT.FormalGroup.paramT WM (.some x₁ y₁ h₁))<1 :=
       HeliumLT.FormalGroup.formal_val_t_lt_one hI h₁ hx₁
      have hδ2:v (HeliumLT.FormalGroup.paramT WM (.some x₂ y₂ h₂))<1 :=
       HeliumLT.FormalGroup.formal_val_t_lt_one hI h₂ hx₂
      let δ:=max (v (HeliumLT.FormalGroup.paramT WM (.some x₁ y₁ h₁)))
       (v (HeliumLT.FormalGroup.paramT WM (.some x₂ y₂ h₂)))
      have ha9:=HeliumLT.FormalGroup.formal_add_props hI (P:=.some x₁ y₁ h₁)
       (Q:=.some x₂ y₂ h₂) (by exact hx₁) (by exact hx₂)
       (le_max_left _ _) (le_max_right _ _) (max_lt hδ1 hδ2)
      rw [hadd_eq] at ha9;exact cg W h₃ ha9.1
where
 redPoint_add_of_formal_right (W:WCr A)
   [(W.map (rSd A)).IsElliptic]
   [DecidableEq (rFd A)]
   {x₁ y₁ x₂ y₂:M}
   (h₁:(W.map (aMp A M)).toAffine.Nonsingular x₁ y₁)
   (h₂:(W.map (aMp A M)).toAffine.Nonsingular x₂ y₂)
   (hx₁:gg A M x₁≤1) (hx₂:1<gg A M x₂)
   (hxy:¬(x₁=x₂∧y₁=(W.map (aMp A M)).toAffine.negY x₂ y₂)) :
   f7 (M:=M) W (.some x₁ y₁ h₁+.some x₂ y₂ h₂) =
    f7 (M:=M) W (.some x₁ y₁ h₁):=by
  let v:=gg A M;let WM:=W.map (aMp A M);let P:=pSm x₁ y₁ h₁;let Q:=pSm x₂ y₂ h₂;have hI:=c8 (A:=A) (M:=M) W
  have hx_ne:x₁≠x₂:=fun h=>not_lt.mpr (h ▸ hx₁) hx₂
  set l:=WM.toAffine.slope x₁ x₂ y₁ y₂;set x₃:=WM.toAffine.addX x₁ x₂ l;set y₃:=WM.toAffine.addY x₁ x₂ y₁ l;have h₃:WM.toAffine.Nonsingular x₃ y₃:=WM.toAffine.nonsingular_add h₁ h₂ hxy;have hadd_eq:P+Q=.some x₃ y₃ h₃:=WPt.add_some hxy;rw [hadd_eq];have hy₁_le:v y₁≤1:=ak h₁.1 hx₁;have hy₂_gt:v x₂<v y₂:=HeliumLT.FormalGroup.formal_val_x_lt_val_y hI h₂.1 hx₂
  have ht₂_lt:v (-x₂/y₂)<1 :=
   HeliumLT.FormalGroup.formal_val_t_lt_one hI h₂ hx₂
  have hw₂_eq:v (-1/y₂)=v (-x₂/y₂)^3 :=
   HeliumLT.FormalGroup.formal_val_w_eq_t_cube hI h₂ hx₂
  have hl_eq:l=(y₂-y₁)/(x₂-x₁):=by
   dsimp only [l]; rw [WM.toAffine.slope_of_X_ne (y₁:=y₁) (y₂:=y₂) hx_ne];have h1:x₁-x₂≠0:=sub_ne_zero.mpr hx_ne;have h2:x₂-x₁≠0:=sub_ne_zero.mpr hx_ne.symm;field_simp [h1,h2]; ring
  have ha7:v (x₂-x₁)=v x₂:=by
   rw [show x₂-x₁=x₂+(-x₁) by ring,v.map_add_of_distinct_val (by rw [v.map_neg]; exact (lt_of_le_of_lt hx₁ hx₂).ne'),v.map_neg,max_eq_left (lt_of_le_of_lt hx₁ hx₂).le]
  have ha8:v (y₂-y₁)=v y₂:=by
   rw [show y₂-y₁=y₂+(-y₁) by ring,v.map_add_of_distinct_val (by rw [v.map_neg]; exact (lt_of_le_of_lt hy₁_le (lt_trans hx₂ hy₂_gt)).ne'),v.map_neg,max_eq_left (lt_of_le_of_lt hy₁_le (lt_trans hx₂ hy₂_gt)).le]
  have hvl:v l=v y₂/v x₂:=by
   rw [hl_eq,map_div₀,ha8,ha7]
  have hh:v l⁻¹=v (-x₂/y₂):=by
   rw [map_inv₀,hvl,inv_div,map_div₀,v.map_neg]
  have hi:v (l^2)=v x₂:=by
   rw [map_pow,hvl,div_pow,HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube hI h₂.1 hx₂];change v x₂^3/v x₂^2=v x₂;have hx2_pos:0<v x₂:=lt_trans zero_lt_one hx₂;field_simp [hx2_pos.ne']
  set r_x:M:=WM.a₁*x₁*y₁-WM.a₂*x₁^2+WM.a₆-2*x₁^3 +
   x₂*(-WM.a₁*y₁+2*WM.a₂*x₁+WM.a₄+3*x₁^2)+y₁^2 +
   y₂*(-WM.a₁*x₁-WM.a₃-2*y₁)
  have hv:(x₃-x₁)*(x₂-x₁)^2=r_x:=by
   have hE2:=(eIf x₂ y₂).mp h₂.1;have hj:x₂-x₁≠0:=sub_ne_zero.mpr hx_ne.symm;dsimp only [x₃,aXX];rw [hl_eq];field_simp [hj];dsimp only [r_x]
   linear_combination hE2
  have hk:v (r_x-y₂*(-(2*y₁+WM.a₁*x₁+WM.a₃)))≤v x₂:=by
   have h1:r_x-y₂*(-(2*y₁+WM.a₁*x₁+WM.a₃)) =
     (WM.a₁*x₁*y₁-WM.a₂*x₁^2+WM.a₆-2*x₁^3+y₁^2) +
     x₂*(-WM.a₁*y₁+2*WM.a₂*x₁+WM.a₄+3*x₁^2):=by
    dsimp only [r_x]; ring
   rw [h1]
   have hC_le:v (WM.a₁*x₁*y₁-WM.a₂*x₁^2+WM.a₆-2*x₁^3+y₁^2)≤1:=by
    have h2:=HeliumLT.FormalGroup.v_nat_le_one (v:=v) 2
    refine (v.map_add _ _).trans (max_le ?_ (by rw [map_pow]; exact pow_le_one₀ zero_le hy₁_le))
    refine (v.map_sub _ _).trans (max_le ?_ (by
     rw [map_mul]; exact mul_le_one₀ h2 zero_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx₁)))
    refine (v.map_add _ _).trans (max_le ?_ hI.a₆)
    refine (v.map_sub _ _).trans (max_le ?_ (by
     rw [map_mul]; exact mul_le_one₀ hI.a₂ zero_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx₁)))
    rw [map_mul,map_mul];exact mul_le_one₀ (mul_le_one₀ hI.a₁ zero_le hx₁) zero_le hy₁_le
   have hB_le:v (-WM.a₁*y₁+2*WM.a₂*x₁+WM.a₄+3*x₁^2)≤1:=by
    have h2:=HeliumLT.FormalGroup.v_nat_le_one (v:=v) 2;have h3:=HeliumLT.FormalGroup.v_nat_le_one (v:=v) 3
    refine (v.map_add _ _).trans (max_le ?_ (by
     rw [map_mul]; exact mul_le_one₀ h3 zero_le (by rw [map_pow]; exact pow_le_one₀ zero_le hx₁)))
    refine (v.map_add _ _).trans (max_le ?_ hI.a₄)
    refine (v.map_add _ _).trans (max_le (by
     rw [map_mul,v.map_neg]; exact mul_le_one₀ hI.a₁ zero_le hy₁_le) (by
     rw [map_mul,map_mul]; exact mul_le_one₀ (mul_le_one₀ h2 zero_le hI.a₂) zero_le hx₁))
   refine (v.map_add _ _).trans (max_le (hC_le.trans hx₂.le) ?_)
   rw [map_mul]; simpa using mul_le_mul_of_nonneg_left hB_le (zero_le (a:=v x₂))
  have hrx_lt:v r_x<v x₂^2:=by
   have hw:v y₂<v x₂^2:=by
    have hsq:v y₂^2=v x₂^3:=HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube hI h₂.1 hx₂;have hxpos:0<v x₂:=lt_trans zero_lt_one hx₂
    have hz:v x₂^3<v x₂^4:=by
     rw [pow_succ (v x₂) 3]; simpa using mul_lt_mul_of_pos_left hx₂ (pow_pos hxpos 3)
    by_contra hge; push Not at hge
    have:v x₂^4≤v y₂^2:=by
     simpa [← pow_mul] using pow_le_pow_left' hge 2
    exact not_lt.mpr (this.trans hsq.le) hz
   have ha0:v (-(2*y₁+WM.a₁*x₁+WM.a₃))≤1:=by
    have h2:=HeliumLT.FormalGroup.v_nat_le_one (v:=v) 2;rw [v.map_neg]
    refine (v.map_add _ _).trans (max_le ?_ hI.a₃)
    refine (v.map_add _ _).trans (max_le (by
     rw [map_mul]; exact mul_le_one₀ h2 zero_le hy₁_le) (by
     rw [map_mul]; exact mul_le_one₀ hI.a₁ zero_le hx₁))
   have hsplit:r_x=(r_x-y₂*(-(2*y₁+WM.a₁*x₁+WM.a₃))) +
     y₂*(-(2*y₁+WM.a₁*x₁+WM.a₃)):=by ring
   rw [hsplit]
   have hx2_lt:v x₂<v x₂^2:=by
    rw [sq]; simpa using mul_lt_mul_of_pos_left hx₂ (lt_trans zero_lt_one hx₂)
   exact lt_of_le_of_lt (v.map_add _ _) (max_lt
    (lt_of_le_of_lt hk hx2_lt)
    (lt_of_le_of_lt (by rw [map_mul]; simpa using mul_le_mul_of_nonneg_left ha0 (zero_le (a:=v y₂))) hw))
  have ha1:v (x₃-x₁)<1:=by
   have hj:x₂-x₁≠0:=sub_ne_zero.mpr hx_ne.symm
   have hval:v (x₃-x₁)*v x₂^2=v r_x:=by
    rw [← ha7,← map_pow,← map_mul,hv]
   have hx2_pos:0<v x₂^2:=pow_pos (lt_trans zero_lt_one hx₂) 2
   have:v (x₃-x₁)=v r_x/v x₂^2:=eq_div_of_mul_eq hx2_pos.ne' hval
   rw [this,div_lt_one₀ hx2_pos]; exact hrx_lt
  have hx₃_le:v x₃≤1:=by
   rw [show x₃=x₁+(x₃-x₁) by ring]
   exact (v.map_add _ _).trans (max_le hx₁ ha1.le)
  have hy₃_le:v y₃≤1:=ak h₃.1 hx₃_le
  have h5:v (l*(x₃-x₁)+(2*y₁+WM.a₁*x₁+WM.a₃))<1:=by
   set D₁:M:=2*y₁+WM.a₁*x₁+WM.a₃
   have hD₁_le:v D₁≤1:=by
    have h2:=HeliumLT.FormalGroup.v_nat_le_one (v:=v) 2
    refine (v.map_add _ _).trans (max_le ?_ hI.a₃)
    refine (v.map_add _ _).trans (max_le (by
     rw [map_mul]; exact mul_le_one₀ h2 zero_le hy₁_le) (by
     rw [map_mul]; exact mul_le_one₀ hI.a₁ zero_le hx₁))
   have hkey:l*(x₃-x₁)+D₁ =
     (y₂-y₁)/(x₂-x₁)^3*(r_x-y₂*(-D₁)) +
     (1-y₂*(y₂-y₁)/(x₂-x₁)^3)*D₁:=by
    have hj:x₂-x₁≠0:=sub_ne_zero.mpr hx_ne.symm;have ha2:x₃-x₁=r_x/(x₂-x₁)^2:=eq_div_of_mul_eq (pow_ne_zero 2 hj) hv;rw [hl_eq,ha2]; field_simp [hj]; ring
   rw [hkey];have hx21_pos:0<v x₂^3:=pow_pos (lt_trans zero_lt_one hx₂) 3
   have ht1_lt:v ((y₂-y₁)/(x₂-x₁)^3*(r_x-y₂*(-D₁)))<1:=by
    rw [map_mul,map_div₀,ha8,map_pow,ha7]
    have:v y₂*v x₂<v x₂^3:=by
     have hsq:v y₂^2=v x₂^3:=HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube hI h₂.1 hx₂
     have:v y₂*v x₂<v x₂^3↔(v y₂*v x₂)^2<(v x₂^3)^2:=by
      constructor
      ·
       intro h
       cases eq_or_ne (v y₂*v x₂) 0 with
       | inl h0=>rw [h0,zero_pow two_ne_zero]; exact pow_pos (lt_of_le_of_lt zero_le h) 2
       | inr hne =>
        have hp:0<v y₂*v x₂:=lt_of_le_of_ne zero_le hne.symm;rw [sq,sq];exact lt_trans (mul_lt_mul_of_pos_left h hp) (mul_lt_mul_of_pos_right h (lt_trans hp h))
      · intro h; by_contra hge; push Not at hge; exact not_lt.mpr (pow_le_pow_left' hge 2) h
     rw [this,mul_pow,hsq]
     have:v x₂^3*v x₂^2=v x₂^5:=by rw [← pow_add]
     rw [this,← pow_mul]
     exact pow_lt_pow_right₀ hx₂ (by omega)
    calc
     v y₂/v x₂^3*v (r_x-y₂*(-D₁))
      ≤ v y₂/v x₂^3*v x₂:=mul_le_mul_of_nonneg_left hk zero_le
     _ = v y₂*v x₂/v x₂^3:=by rw [div_mul_eq_mul_div]
     _<1:=(div_lt_one₀ hx21_pos).mpr this
   have ht2_lt:v (1-y₂*(y₂-y₁)/(x₂-x₁)^3)<1:=by
    have hj:x₂-x₁≠0:=sub_ne_zero.mpr hx_ne.symm;have hE2:=(eIf x₂ y₂).mp h₂.1
    have hnum:(x₂-x₁)^3-y₂*(y₂-y₁) =
      (-3*x₁*x₂^2+3*x₁^2*x₂-x₁^3) -
      (WM.a₂*x₂^2+WM.a₄*x₂+WM.a₆) +
      (WM.a₁*x₂*y₂+WM.a₃*y₂+y₁*y₂):=by
     linear_combination -hE2
    have hl:v ((x₂-x₁)^3-y₂*(y₂-y₁))<v x₂^3:=by
     rw [hnum];have hxpos:0<v x₂:=lt_trans zero_lt_one hx₂
     have hx2_lt3:v x₂^2<v x₂^3:=by
      rw [pow_succ (v x₂) 2]; simpa using mul_lt_mul_of_pos_left hx₂ (pow_pos hxpos 2)
     have hx1_lt3:v x₂<v x₂^3:=lt_trans (by
      rw [sq]; simpa using mul_lt_mul_of_pos_left hx₂ hxpos) hx2_lt3
     have hxy_lt3:v x₂*v y₂<v x₂^3:=by
      have hsq:v y₂^2=v x₂^3:=HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube hI h₂.1 hx₂
      have:(v x₂*v y₂)^2<(v x₂^3)^2:=by
       rw [mul_pow,hsq,show v x₂^2*v x₂^3=v x₂^5 by rw [← pow_add],← pow_mul]
       exact pow_lt_pow_right₀ hx₂ (by omega)
      by_contra hge; push Not at hge; exact not_lt.mpr (pow_le_pow_left' hge 2) this
     have hy_lt3:v y₂<v x₂^3 :=
      lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hx₂ (lt_trans hxpos hy₂_gt)) hxy_lt3.le
     have h3:=HeliumLT.FormalGroup.v_nat_le_one (v:=v) 3
     refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
     ·
      refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
      ·
       refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_
        (lt_of_le_of_lt (by rw [map_pow]; exact pow_le_one₀ zero_le hx₁) (lt_trans hx₂ hx1_lt3)))
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
       ·
        rw [map_mul,map_mul,v.map_neg,map_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
         (mul_le_one₀ h3 zero_le hx₁) zero_le) (by simpa using hx2_lt3)
       ·
        rw [map_mul,map_mul,map_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
         (mul_le_one₀ h3 zero_le (pow_le_one₀ zero_le hx₁)) zero_le) (by simpa using hx1_lt3)
      ·
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_
        (lt_of_le_of_lt hI.a₆ (lt_trans hx₂ hx1_lt3)))
       refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_ ?_)
       ·
        rw [map_mul,map_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hI.a₂ zero_le) (by simpa using hx2_lt3)
       ·
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hI.a₄ zero_le) (by simpa using hx1_lt3)
     ·
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_
       (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hy₁_le zero_le) (by simpa using hy_lt3)))
      refine lt_of_le_of_lt (v.map_add _ _) (max_lt ?_
       (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hI.a₃ zero_le) (by simpa using hy_lt3)))
      rw [map_mul,map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right hI.a₁ zero_le) zero_le) (by simpa using hxy_lt3)
    rw [show 1-y₂*(y₂-y₁)/(x₂-x₁)^3 =
     ((x₂-x₁)^3-y₂*(y₂-y₁))/(x₂-x₁)^3 by field_simp [hj]]
    rw [map_div₀,map_pow,ha7,div_lt_one₀ hx21_pos];exact hl
   exact lt_of_le_of_lt (v.map_add _ _) (max_lt ht1_lt
    (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hD₁_le zero_le) (by simpa using ht2_lt)))
  have ha3:v (y₃-y₁)<1:=by
   have ha4:y₃-y₁=-(l*(x₃-x₁)+(2*y₁+WM.a₁*x₁+WM.a₃))-WM.a₁*(x₃-x₁):=by
    dsimp only [y₃,aYY,nAY,nYY]; ring
   rw [ha4]
   refine lt_of_le_of_lt (v.map_sub _ _) (max_lt (by rw [v.map_neg]; exact h5) ?_)
   rw [map_mul]
   calc
    v WM.a₁*v (x₃-x₁)
     ≤ 1*v (x₃-x₁):=mul_le_mul_of_nonneg_right hI.a₁ zero_le
    _ = v (x₃-x₁):=one_mul _
    _<1:=ha1
  obtain ⟨a₁,ha₁⟩:=(c7 x₁).mp hx₁
  obtain ⟨b₁,hb₁⟩:=(c7 y₁).mp hy₁_le
  obtain ⟨a₃,ha₃⟩:=(c7 x₃).mp hx₃_le
  obtain ⟨b₃,hb₃⟩:=(c7 y₃).mp hy₃_le
  have hxa:rSd A a₃=rSd A a₁:=by
   have hm:a₃-a₁ ∈ mId A :=
    (bq (A:=A) (M:=M) (a₃-a₁)).mp (by
     rw [map_sub,ha₃,ha₁]; exact ha1)
   exact sub_eq_zero.mp (by rw [← map_sub]; exact (rEz _).mpr hm)
  have hyb:rSd A b₃=rSd A b₁:=by
   have hm:b₃-b₁ ∈ mId A :=
    (bq (A:=A) (M:=M) (b₃-b₁)).mp (by
     rw [map_sub,hb₃,hb₁]; exact ha3)
   exact sub_eq_zero.mp (by rw [← map_sub]; exact (rEz _).mpr hm)
  have mk_ns:∀ {x y:M} {a b:A},WM.toAffine.Equation x y →
    aMp A M a=x→aMp A M b=y →
    (W.map (rSd A)).toAffine.Nonsingular
     (rSd A a) (rSd A b):=by
   intro x y a b heq ha hb
   apply eNs.mp
   have hA:W.toAffine.Equation a b:=by
    rw [eIf];apply fIj A M;have h0:=(eIf x y).mp heq;rw [← ha,← hb] at h0;simpa [WM,map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using h0
   rw [eIf]
   have:=congrArg (rSd A)
    ((eIf a b).mp hA)
   simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using this
  rw [cf W h₃ ha₃ hb₃ (mk_ns h₃.1 ha₃ hb₃),cf W h₁ ha₁ hb₁ (mk_ns h₁.1 ha₁ hb₁)]
  congr 1
noncomputable def gh (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)] :
  (W.map (aMp A M)).toAffine.Point →+
   (W.map (rSd A)).toAffine.Point where
 toFun:=f7 (M:=M) W
 map_zero':=ea W
 map_add':=ey W
theorem an (W:WCr A)
  [(W.map (rSd A)).IsElliptic]
  [DecidableEq (rFd A)]
  {m:ℕ} (hm:(m:rFd A)≠0)
  {P:(W.map (aMp A M)).toAffine.Point}
  (hPm:m•P=0) (hred:gh (M:=M) W P=0) :
  P=0:=by
 have hF:HeliumLT.FormalGroup.InFormal (gg A M) (W.map (aMp A M)) P :=
  (b3 W P).mp hred
 have h0:gg A M (m:M)=1:=by
  have hle:gg A M (aMp A M (m:A))≤1 :=
   (c7 _).mpr ⟨(m:A),rfl⟩
  have hnl:¬ gg A M (aMp A M (m:A))<1:=by
   intro hlt
   have hmem:(m:A) ∈ mId A:=(bq _).mp hlt
   exact hm (by simpa using (rEz _).mpr hmem)
  simpa [map_natCast] using le_antisymm hle (not_lt.mp hnl)
 by_cases hP0:P=0
 · exact hP0
 ·
  exact False.elim (HeliumLT.FormalGroup.formal_nsmul_eq_zero_imp
   (c8 W) hF hP0 hPm h0)
noncomputable def fr (k F:Type*) [Field k] [Finite k] [Field F] [Algebra k F]
  (p:ℕ) [hp:Fact p.Prime] (hcard:Nat.card k=p) [CharP F p] :
  F →ₐ[k] F where
 toRingHom:=frobenius F p
 commutes' c:=by
  change (aMp k F c)^p=aMp k F c;rw [← map_pow]
  congr 1
  letI:=Fintype.ofFinite k
  rw [← hcard,Nat.card_eq_fintype_card];exact FiniteField.pow_card c
noncomputable def frobPoint {k F:Type*} [Field k] [Finite k] [Field F] [Algebra k F]
  [DecidableEq F] (W:WCr k) (p:ℕ) [hp:Fact p.Prime]
  (hcard:Nat.card k=p) [CharP F p] :
  (W.baseChange F).toAffine.Point →+ (W.baseChange F).toAffine.Point :=
 pMp (W':=W.toAffine) (fr k F p hcard)
private def fb {F:Type*} [Field F] [DecidableEq F] {W₁ W₂:WCr F}
  [W₁.IsElliptic] [W₂.IsElliptic] (h:W₁=W₂):W₁.toAffine.Point ≃+ W₂.toAffine.Point:=by
 cases h; exact AddEquiv.refl _
private lemma de {F:Type*} [Field F] [DecidableEq F] {W₁ W₂:WCr F}
  [W₁.IsElliptic] [W₂.IsElliptic] (h:W₁=W₂) {x y:F} (hns:W₁.toAffine.Nonsingular x y) :
  fb h (pSm x y hns) =
   pSm x y (h ▸ hns):=by
 cases h; rfl
private lemma br {F:Type*} [Field F] [DecidableEq F] {W₁ W₂:WCr F}
  [W₁.IsElliptic] [W₂.IsElliptic] (h:W₁=W₂) {x y:F} (hns:W₂.toAffine.Nonsingular x y) :
  (fb h).symm (pSm x y hns) =
   pSm x y (h.symm ▸ hns):=by
 cases h; rfl
lemma cs {R K k:Type*}
  [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K]
  [Field k] [Finite k] [Algebra R k] [Algebra k (rFd A)]
  [Algebra R A] [Algebra R M] [Algebra K M] [IsScalarTower R A M] [IsScalarTower R K M]
  [IsScalarTower R k (rFd A)]
  [IsScalarTower R A (rFd A)]
  (W_R:WCr R)
  (W_k:WCr k) [W_k.IsElliptic]
  (hWk:W_R.map (aMp R k)=W_k)
  (p:ℕ) [hp:Fact p.Prime] (hcard:Nat.card k=p)
  [CharP (rFd A) p]
  [DecidableEq (rFd A)]
  {σ:M ≃ₐ[K] M} {σA:A ≃ₐ[R] A}
  (hσ_comm:∀ a:A,aMp A M (σA a)=σ (aMp A M a))
  (hσ_frob:∀ a:A,σA a-a^p ∈ mId A)
  (P:((W_R.map (aMp R K)).baseChange M).toAffine.Point) :
  let WA:WCr A:=W_R.map (aMp R A)
  have hWA_M:WA.map (aMp A M)=(W_R.map (aMp R K)).baseChange M:=by
   simp [WA,WeierstrassCurve.map_map,wBc,← IsScalarTower.algebraMap_eq R A M,IsScalarTower.algebraMap_eq R K M]
  have hWA_k:WA.map (rSd A)=W_k.baseChange (rFd A):=by
   rw [← hWk,WeierstrassCurve.map_map,wBc,WeierstrassCurve.map_map]
   congr 1; ext r
   change rSd A (aMp R A r) =
    aMp k (rFd A) (aMp R k r)
   have h1:aMp A (rFd A)=rSd A:=rfl;rw [← h1,← sAp R A (rFd A) r,sAp R k (rFd A) r]
  haveI:(W_k.baseChange (rFd A)).IsElliptic :=
   ⟨by rw [wBc,WeierstrassCurve.map_Δ]; exact W_k.isUnit_Δ.map _⟩
  haveI:(WA.map (rSd A)).IsElliptic:=by rw [hWA_k]; infer_instance
  have hWA_M_ell:(WA.map (aMp A M)).IsElliptic :=
   ⟨by
    rw [WeierstrassCurve.map_Δ]
    have hΔ_ne:WA.Δ≠0:=fun h0=>(WA.map (rSd A)).isUnit_Δ.ne_zero (by
     rw [WeierstrassCurve.map_Δ,h0,map_zero])
    exact isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _
     (fIj A M) (mem_nonZeroDivisors_of_ne_zero hΔ_ne))⟩
  haveI:(WA.map (aMp A M)).IsElliptic:=hWA_M_ell
  haveI:((W_R.map (aMp R K)).baseChange M).IsElliptic:=by
   rw [← hWA_M]; exact hWA_M_ell
  let toK_M:((W_R.map (aMp R K)).baseChange M).toAffine.Point ≃+
    (WA.map (aMp A M)).toAffine.Point :=
   (fb hWA_M).symm
  let toK_k:(WA.map (rSd A)).toAffine.Point ≃+
    (W_k.baseChange (rFd A)).toAffine.Point :=
   fb hWA_k
  toK_k (gh (M:=M) WA (toK_M
   (pMp (W':=(W_R.map (aMp R K)).toAffine) σ.toAlgHom P))) =
  frobPoint W_k p hcard (toK_k (gh (M:=M) WA (toK_M P))):=by
 intro WA hWA_M hWA_k hWA_M_ell toK_M toK_k
 haveI:(W_k.baseChange (rFd A)).IsElliptic :=
  ⟨by rw [wBc,WeierstrassCurve.map_Δ]; exact W_k.isUnit_Δ.map _⟩
 haveI:(WA.map (rSd A)).IsElliptic:=by rw [hWA_k]; infer_instance
 have hσ_val:∀ x:M,gg A M (σ x)=gg A M x:=by
  have hσA_val:∀ a:A,gg A M (aMp A M (σA a))=gg A M (aMp A M a):=by
   intro a
   by_cases ha0:a=0
   · simp [ha0]
   ·
    obtain ⟨ϖ,hϖ⟩:=eIr A
    obtain ⟨n,u,h_eq⟩:=eUm ha0 hϖ
    have hϖ_σ_irr:Irreducible (σA ϖ):=hϖ.map σA.toRingEquiv.toMulEquiv
    have hval_u:∀ w:Aˣ,gg A M (aMp A M (w:A))=1:=by
     intro w
     have hle:=(c7 (A:=A) (M:=M) _).mpr ⟨(w:A),rfl⟩
     have hnl:¬ gg A M (aMp A M (w:A))<1:=by
      intro hlt
      have hm:=(bq (A:=A) (M:=M) _).mp hlt
      exact (mId.isMaximal A).ne_top
       (iEt _ hm w.isUnit)
     exact le_antisymm hle (not_lt.mp hnl)
    have hval_irr:∀ π:A,Irreducible π →
      gg A M (aMp A M π)=mOa (-1:ℤ):=by
     intro π hπ
     let v:H1s A :=
      ⟨mId A,(mId.isMaximal A).isPrime,
       ce A⟩
     change v.valuation M (aMp A M π)=_;rw [vOA]
     exact v.intValuation_singleton hπ.ne_zero
      ((iIu π).mp hπ)
    rw [h_eq];simp only [map_mul,map_pow,hval_u u,hval_u (Units.map σA.toRingHom.toMonoidHom u),hval_irr ϖ hϖ,hval_irr (σA ϖ) hϖ_σ_irr,one_mul];change gg A M (aMp A M (σA (u:A)))*_=_
    have:gg A M (aMp A M (σA (u:A)))=1:=hval_u (Units.map σA.toRingHom.toMonoidHom u)
    rw [this,one_mul]
  intro x
  obtain ⟨a,b,hb,hdiv⟩:=dSj (A:=A) x
  rw [← hdiv,map_div₀,map_div₀,map_div₀,← hσ_comm,← hσ_comm,hσA_val,hσA_val]
 have h2:∀ c:A,rSd A (σA c)=(rSd A c)^p:=by
  intro c
  rw [← sub_eq_zero,← map_pow,← map_sub,rEz];exact hσ_frob c
 have h4:∀ c:k,(aMp k (rFd A) c)^p =
   aMp k (rFd A) c:=fun c=>by
  rw [← map_pow]; congr 1
  letI:=Fintype.ofFinite k
  rw [← hcard,Nat.card_eq_fintype_card];exact FiniteField.pow_card c
 cases P with
 | zero =>
  rw [show WPt.zero=(0:((W_R.map (aMp R K)).baseChange M).toAffine.Point) from rfl];simp only [map_zero]
 | some x y h =>
  haveI:(WA.map (aMp A M)).IsElliptic:=hWA_M_ell
  haveI:((W_R.map (aMp R K)).baseChange M).IsElliptic:=by rw [← hWA_M]; exact hWA_M_ell
  have h3:toK_M (pSm x y h) =
    pSm x y (hWA_M.symm ▸ h) :=
   br hWA_M h
  have hσ_ns:((W_R.map (aMp R K)).baseChange M).toAffine.Nonsingular (σ x) (σ y):=by
   apply eNs.mp
   rw [eIf];have h0:=(eIf x y).mp h.1;have h1:=congrArg σ h0;simpa only [map_add,map_mul,map_pow,wBc,WeierstrassCurve.toAffine,ma1,ma2,ma3,ma4,ma6,show ∀ c:K,σ (aMp K M c)=aMp K M c from σ.commutes] using h1
  have hM_σ:toK_M (pMp (W':=(W_R.map (aMp R K)).toAffine)
    σ.toAlgHom (.some x y h)) =
    pSm (σ x) (σ y) (hWA_M.symm ▸ hσ_ns) :=
   br hWA_M hσ_ns
  rw [hM_σ,h3]
  by_cases hx:gg A M x≤1
  ·
   have hσx:gg A M (σ x)≤1:=by rwa [hσ_val]
   obtain ⟨a,ha⟩:=(c7 x).mp hx
   obtain ⟨b,hb⟩:=(c7 y).mp (ak (hWA_M.symm ▸ h).1 hx)
   have ha':aMp A M (σA a)=σ x:=by rw [hσ_comm,ha]
   have hb':aMp A M (σA b)=σ y:=by rw [hσ_comm,hb]
   have hns_k:(WA.map (rSd A)).toAffine.Nonsingular
     (rSd A a) (rSd A b):=by
    apply eNs.mp
    have hA:WA.toAffine.Equation a b:=by
     rw [eIf];apply fIj A M;have h0:=(eIf x y).mp (hWA_M.symm ▸ h).1;rw [← ha,← hb] at h0;simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using h0
    rw [eIf]
    have:=congrArg (rSd A) ((eIf a b).mp hA)
    simpa [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] using this
   have hns_k':(WA.map (rSd A)).toAffine.Nonsingular
     (rSd A (σA a)) (rSd A (σA b)):=by
    apply eNs.mp
    rw [h2 a,h2 b];have h0:=(eIf _ _).mp hns_k.1
    have hp_eq:=congrArg (fun t=>t^p) h0
    rw [eIf];simpa [add_pow_char,mul_pow,← pow_mul,mul_comm p,hWA_k,h4,wBc,WeierstrassCurve.toAffine] using hp_eq
   dsimp only [gh,AddMonoidHom.coe_mk,ZeroHom.coe_mk];rw [cf WA (hWA_M.symm ▸ hσ_ns) ha' hb' hns_k',cf WA (hWA_M.symm ▸ h) ha hb hns_k,de hWA_k hns_k',de hWA_k hns_k];change pSm _ _ _=pSm _ _ _
   congr 1 <;> exact h2 _
  ·
   push Not at hx
   have hσx:1<gg A M (σ x):=by rwa [hσ_val]
   dsimp only [gh,AddMonoidHom.coe_mk,ZeroHom.coe_mk];rw [cg WA (hWA_M.symm ▸ hσ_ns) hσx,cg WA (hWA_M.symm ▸ h) hx,map_zero,map_zero]
end ReductionHom
section GaloisLift
private lemma ax (R K M:Type*)
  [CommRing R] [IsDomain R] [DVR R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field M] [Algebra R M] [Algebra K M] [IsScalarTower R K M]
  [FiniteDimensional K M] [IsGalois K M]
  [Finite (rFd R)] :
  let B:=integralClosure R M
  ∃ (Q:Ideal B) (_:Q.IsMaximal) (_:Q≠⊥)
   (_:Q.under R=mId R)
   (σ:M ≃ₐ[K] M),
   (mAH R B σ).IsArithFrobAt Q:=by
 intro B
 haveI:IsDedekindDomain B:=IsIntegralClosure.isDedekindDomain R K M B
 haveI:Module.Finite R B:=IsIntegralClosure.finite R K M B
 haveI:IsFractionRing B M:=IsIntegralClosure.isFractionRing_of_finite_extension R K M B
 haveI:(mId R).IsMaximal:=mId.isMaximal R
 have h1:fIn (aMp R B):=fun a b h=>by
  have hm:aMp R M a=aMp R M b:=by
   have:=congrArg (aMp B M) h
   simpa [← sAp] using this
  rw [sAp R K M,sAp R K M] at hm;exact fIj R K ((aMp K M).injective hm)
 have h2:RingHom.ker (aMp R B)≤mId R:=by
  intro r hr
  have hr0:r=0:=h1 (by simpa [RingHom.mem_ker] using hr)
  rw [hr0]; exact (mId R).zero_mem
 haveI:FaithfulSMul R B:=(faithfulSMul_iff_algebraMap_injective R B).mpr h1
 obtain ⟨Q,hQ_max,hQ_over⟩:=Ideal.exists_ideal_over_maximal_of_isIntegral
  (S:=B) (mId R) h2
 haveI:Q.IsMaximal:=hQ_max
 haveI:Q.IsPrime:=hQ_max.isPrime
 have hQ_ne:Q≠⊥:=by
  intro hb
  have hbot:mId R=⊥:=by
   rw [← hQ_over,hb]
   ext r; simp only [Ideal.under_def,iMc,Ideal.mem_bot]
   exact ⟨fun h=>h1 (by simpa using h),fun h=>by simp [h]⟩
  exact ce R hbot
 haveI:Algebra.IsInvariant R B (M ≃ₐ[K] M) :=
  {
   isInvariant:=fun b hb=>by
    have hfix:∀ σ:M ≃ₐ[K] M,σ b.1=b.1:=fun σ=>congrArg Subtype.val (hb σ)
    have h0:b.1 ∈ (⊥:IntermediateField K M):=by
     rw [← IsGalois.fixedField_top (F:=K) (E:=M)]
     intro ⟨σ,_⟩; exact hfix σ
    obtain ⟨c,hc⟩:=IntermediateField.mem_bot.mp h0
    have hc_int:IsIntegral R c:=by
     have h3:IsIntegral R b.1:=b.2;rw [← hc] at h3;exact (isIntegral_algebraMap_iff (aMp K M).injective).mp h3
    obtain ⟨r,hr⟩:=IsIntegrallyClosed.isIntegral_iff.mp hc_int
    exact ⟨r,Subtype.ext (by
     change aMp R M r=b.1
     rw [← hc,← hr,← sAp R K M])⟩ }
 haveI:Finite (B⧸Q):=by
  letI:Algebra (rFd R) (B⧸Q) :=
   Ideal.Quotient.algebraQuotientOfLEComap hQ_over.ge
  haveI:IsScalarTower R (rFd R) (B⧸Q) :=
   IsScalarTower.of_algebraMap_eq' rfl
  haveI:Module.Finite (rFd R) (B⧸Q):=by
   haveI:Module.Finite R (B⧸Q) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R Q).toLinearMap qSj
   exact Module.Finite.of_restrictScalars_finite R (rFd R) (B⧸Q)
  exact Module.finite_of_finite (rFd R)
 obtain ⟨σ,hσ_frob⟩:=IsArithFrobAt.exists_of_isInvariant R (M ≃ₐ[K] M) Q
 exact ⟨Q,hQ_max,hQ_ne,hQ_over,σ,hσ_frob⟩
private lemma ag (R K M:Type*)
  [CommRing R] [IsDomain R] [DVR R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field M] [Algebra R M] [Algebra K M] [IsScalarTower R K M]
  [FiniteDimensional K M] [IsGalois K M]
  [Finite (rFd R)]
  (Q:Ideal (integralClosure R M)) [hQ_max:Q.IsMaximal] (hQ_ne:Q≠⊥)
  (hQ_under:Q.under R=mId R)
  (σ:M ≃ₐ[K] M)
  (hσ_frob:(mAH R (integralClosure R M) σ).IsArithFrobAt Q)
  (A:Type*) [CommRing A] [IsDomain A] [Algebra R A]
  [Algebra (integralClosure R M) A] [IsScalarTower R (integralClosure R M) A]
  [IsLocalization.AtPrime A Q] [Algebra A M]
  [IsScalarTower (integralClosure R M) A M] [IsScalarTower R A M]
  [DVR A] [IsFractionRing A M] :
  ∃ (_:(mId R)≤(mId A).comap (aMp R A))
   (σA:A ≃ₐ[R] A),
   (∀ a:A,aMp A M (σA a)=σ (aMp A M a)) ∧
   (∀ a:A,σA a-a^Nat.card (rFd R) ∈ mId A):=by
 let B:=integralClosure R M
 haveI:IsDedekindDomain B:=IsIntegralClosure.isDedekindDomain R K M B
 haveI:Module.Finite R B:=IsIntegralClosure.finite R K M B
 haveI:IsFractionRing B M:=IsIntegralClosure.isFractionRing_of_finite_extension R K M B
 have hQ_le:mId R≤(mId A).comap (aMp R A):=by
  rw [← hQ_under]; intro r hr;rw [iMc,sAp R B A r];exact (tMM A Q _).mpr hr
 set p:=Nat.card (rFd R)
 have h5:0<p:=Nat.card_pos_iff.mpr ⟨⟨0⟩,inferInstance⟩
 have h2:Nat.card (R⧸Q.under R)=p:=by rw [hQ_under]; rfl
 have hσ_mem_Q:∀ b:B,b ∈ Q↔mAH R B σ b ∈ Q:=fun b=>by
  have hf:mAH R B σ b-b^p ∈ Q:=by
   have h:=hσ_frob b; simpa [h2] using h
  constructor
  ·
   intro hb
   have hbp:b^p ∈ Q:=Q.pow_mem_of_mem hb p h5
   have:=Q.add_mem hf hbp; simpa using this
  ·
   intro hσb
   have hbp:b^p ∈ Q:=by
    have:=Q.sub_mem hσb hf; simpa using this
   exact hQ_max.isPrime.mem_of_pow_mem p hbp
 have hσ_inv_mem_Q:∀ b:B,b ∈ Q↔mAH R B σ⁻¹ b ∈ Q:=fun b=>by
  rw [hσ_mem_Q (mAH R B σ⁻¹ b)]
  have hc:mAH R B σ (mAH R B σ⁻¹ b)=b :=
   Subtype.ext (σ.apply_symm_apply b.1)
  rw [hc]
 have hmk:∀ τ:M ≃ₐ[K] M,(∀ b:B,b ∈ Q↔mAH R B τ b ∈ Q) →
   ∃ φ:A →ₐ[R] A,
    (∀ b:B,φ (aMp B A b)=aMp B A (mAH R B τ b)) ∧
    (∀ a:A,aMp A M (φ a)=τ (aMp A M a)):=fun τ hτ=>by
  let fB:=mAH R B τ
  have hτ':Q.primeCompl≤Q.primeCompl.comap fB.toRingHom :=
   fun x hx=>mt (hτ x).mpr hx
  let f:A →+* A:=IsLocalization.map (M:=Q.primeCompl) (T:=Q.primeCompl) A fB.toRingHom hτ'
  refine ⟨{
       toRingHom:=f
       commutes':=fun r=>by
        rw [sAp R B A r];change f (aMp B A (aMp R B r))=aMp B A (aMp R B r)
        have hme:f (aMp B A (aMp R B r)) =
          aMp B A (fB.toRingHom (aMp R B r)) :=
         IsLocalization.map_eq hτ' (aMp R B r)
        rw [hme,show fB.toRingHom (aMp R B r)=aMp R B r from fB.commutes r] },
      fun b=>IsLocalization.map_eq hτ' b,fun a=>?_⟩
  obtain ⟨⟨x,s⟩,ha⟩:=IsLocalization.surj Q.primeCompl a
  have hs_ne:aMp B M s≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj B M) (Q.primeCompl_le_nonZeroDivisors s.2)
  have hτs_ne:τ (aMp B M s)≠0:=by simpa using τ.injective.ne hs_ne
  have h1:aMp A M (f a)*τ (aMp B M s)=τ (aMp B M x):=by
   have hh:aMp A M (f a)*aMp A M (f (aMp B A s)) =
     aMp A M (f (aMp B A x)):=by
    have:=congrArg (fun t=>aMp A M (f t)) ha
    simpa only [map_mul] using this
   have hfb:∀ b:B,aMp A M (f (aMp B A b))=τ (aMp B M b):=fun b=>by
    rw [show f (aMp B A b)=aMp B A (fB.toRingHom b) from IsLocalization.map_eq hτ' b,← sAp B A M]; rfl
   rwa [hfb s,hfb x] at hh
  have h0:τ (aMp A M a)*τ (aMp B M s)=τ (aMp B M x):=by
   have hh:aMp A M a*aMp B M s=aMp B M x:=by
    have h':aMp A M a*aMp A M (aMp B A s) =
      aMp A M (aMp B A x):=by
     simpa only [map_mul] using congrArg (aMp A M) ha
    have hBA:∀ b:B,aMp A M (aMp B A b)=aMp B M b:=fun b =>
     (sAp B A M b).symm
    rwa [hBA s,hBA x] at h'
   simpa only [map_mul] using congrArg τ hh
  exact mul_right_cancel₀ hτs_ne (h1.trans h0.symm)
 obtain ⟨σA_alg,hσA_B,hσA_comm⟩:=hmk σ hσ_mem_Q
 obtain ⟨σA_inv_alg,_,hσA_inv_comm⟩:=hmk σ⁻¹ hσ_inv_mem_Q
 let σA:A ≃ₐ[R] A :=
  {
   toFun:=σA_alg
   invFun:=σA_inv_alg
   left_inv:=fun a=>fIj A M (by rw [hσA_inv_comm,hσA_comm]; exact σ.symm_apply_apply _)
   right_inv:=fun a=>fIj A M (by rw [hσA_comm,hσA_inv_comm]; exact σ.apply_symm_apply _)
   map_mul':=σA_alg.map_mul
   map_add':=σA_alg.map_add
   commutes':=σA_alg.commutes }
 refine ⟨hQ_le,σA,hσA_comm,?_⟩
 intro a
 obtain ⟨⟨x,s⟩,ha⟩:=IsLocalization.surj Q.primeCompl a
 have hfx:mAH R B σ x-x^p ∈ Q:=by
  have h:=hσ_frob x; simpa [h2] using h
 have hfs:mAH R B σ s-s^p ∈ Q:=by
  have h:=hσ_frob s; simpa [h2] using h
 have h3:σA a*aMp B A (mAH R B σ s) =
   aMp B A (mAH R B σ x):=by
  have:=congrArg σA ha
  have hB:∀ b:B,σA (aMp B A b)=aMp B A (mAH R B σ b):=hσA_B;rw [map_mul,hB s,hB x] at this;exact this
 have hpow_eq:a^p*aMp B A (s^p)=aMp B A (x^p):=by
  rw [map_pow,← mul_pow,show a*aMp B A (s:B)=aMp B A x from ha,map_pow]
 have hrhs_mem:(σA a-a^p)*aMp B A (s^p) ∈ mId A:=by
  rw [show (σA a-a^p)*aMp B A (s^p) =
    aMp B A (mAH R B σ x-x^p) -
    σA a*aMp B A (mAH R B σ s-s^p) by
   rw [sub_mul,map_sub,map_sub,hpow_eq,← h3]; ring]
  exact (mId A).sub_mem
   ((tMM A Q _).mpr hfx)
   ((mId A).mul_mem_left _ ((tMM A Q _).mpr hfs))
 have h4:IsUnit (aMp B A (s^p)) :=
  IsLocalization.map_units A (⟨s^p,pow_mem s.2 p⟩:Q.primeCompl)
 exact ((mId.isMaximal A).isPrime.mul_mem_iff_mem_or_mem.mp hrhs_mem).resolve_right
  (fun hm=>(mId.isMaximal A).ne_top (iEt _ hm h4))
universe uLoc in
private lemma bf {R:Type*} {B:Type uLoc} {M:Type*} [CommRing R] [CommRing B] [IsDomain B]
  [IsDedekindDomain B] [Field M] [Algebra R B] [Algebra R M] [Algebra B M]
  [IsScalarTower R B M] [IsFractionRing B M]
  (Q:Ideal B) [Q.IsPrime] (hQ_ne:Q≠⊥) {P:Prop}
  (h:∀ (A:Type uLoc) [CommRing A] [IsDomain A] [Algebra R A] [Algebra B A]
   [IsScalarTower R B A] [IsLocalization.AtPrime A Q] [Algebra A M]
   [IsScalarTower B A M] [IsScalarTower R A M] [DVR A]
   [IsFractionRing A M],P):P:=by
 let h0:∀ s:Q.primeCompl,IsUnit (aMp B M s):=fun s =>
  IsUnit.mk0 _ (map_ne_zero_of_mem_nonZeroDivisors _ (fIj B M)
   (Q.primeCompl_le_nonZeroDivisors s.2))
 letI:Algebra (lAt Q) M :=
  (IsLocalization.lift (M:=Q.primeCompl) (S:=lAt Q) (g:=aMp B M) h0).toAlgebra
 haveI:IsScalarTower B (lAt Q) M :=
  sOe fun b =>
   (IsLocalization.lift_eq (M:=Q.primeCompl) (S:=lAt Q) h0 b).symm
 haveI:IsScalarTower R (lAt Q) M :=
  sOe fun r=>by
   change aMp R M r=aMp (lAt Q) M (aMp R (lAt Q) r);rw [sAp R B (lAt Q) r,← sAp B (lAt Q) M,← sAp R B M]
 haveI:DVR (lAt Q) :=
  lDV B hQ_ne (lAt Q)
 haveI:IsFractionRing (lAt Q) M :=
  iFR Q.primeCompl (lAt Q) M
 exact h (lAt Q)
private noncomputable def bg {M:Type*} [Field M] [DecidableEq M]
  (c:WeierstrassCurve.VariableChange M) (W:WCr M)
  [W.IsElliptic] [(c•W).IsElliptic] :
  W.toAffine.Point ≃+ (c•W).toAffine.Point:=by
 let fx:M→M:=fun x=>(c.u⁻¹:M)^2*(x-c.r)
 let fy:M→M→M:=fun x y=>(c.u⁻¹:M)^3*(y-c.s*(x-c.r)-c.t)
 have hu:(c.u:M)≠0:=c.u.ne_zero;have hu':((c.u:M)⁻¹)≠0:=inv_ne_zero hu
 have heq:∀ x y:M,(c•W).toAffine.Equation (fx x) (fy x y)↔W.toAffine.Equation x y:=by
  intro x y
  rw [eIf,eIf];simp only [fx,fy,WeierstrassCurve.toAffine,WeierstrassCurve.variableChange_a₁,WeierstrassCurve.variableChange_a₂,WeierstrassCurve.variableChange_a₃,WeierstrassCurve.variableChange_a₄,WeierstrassCurve.variableChange_a₆,Units.val_inv_eq_inv_val]
  have hpoly:((c.u:M)⁻¹^3*(y-c.s*(x-c.r)-c.t))^2 +
    (c.u:M)⁻¹*(W.a₁+2*c.s)*((c.u:M)⁻¹^2*(x-c.r)) *
     ((c.u:M)⁻¹^3*(y-c.s*(x-c.r)-c.t)) +
    (c.u:M)⁻¹^3*(W.a₃+c.r*W.a₁+2*c.t) *
     ((c.u:M)⁻¹^3*(y-c.s*(x-c.r)-c.t)) -
    (((c.u:M)⁻¹^2*(x-c.r))^3 +
     (c.u:M)⁻¹^2*(W.a₂-c.s*W.a₁+3*c.r-c.s^2) *
      ((c.u:M)⁻¹^2*(x-c.r))^2 +
     (c.u:M)⁻¹^4*(W.a₄-c.s*W.a₃+2*c.r*W.a₂ -
      (c.t+c.r*c.s)*W.a₁+3*c.r^2-2*c.s*c.t) *
      ((c.u:M)⁻¹^2*(x-c.r)) +
     (c.u:M)⁻¹^6*(W.a₆+c.r*W.a₄+c.r^2*W.a₂+c.r^3 -
      c.t*W.a₃-c.t^2-c.r*c.t*W.a₁)) =
    (c.u:M)⁻¹^6*(y^2+W.a₁*x*y+W.a₃*y -
     (x^3+W.a₂*x^2+W.a₄*x+W.a₆)):=by
   field_simp [hu]; ring
  rw [← sub_eq_zero,hpoly,mul_eq_zero,or_iff_right (pow_ne_zero 6 hu'),sub_eq_zero]
 have hneg:∀ x y:M,fy x (W.toAffine.negY x y)=(c•W).toAffine.negY (fx x) (fy x y):=by
  intro x y
  simp only [fx,fy,nYY,WeierstrassCurve.toAffine,WeierstrassCurve.variableChange_a₁,WeierstrassCurve.variableChange_a₃,Units.val_inv_eq_inv_val];field_simp [hu]; ring
 have h2:fIn fx:=fun x₁ x₂ h=>by
  have:x₁-c.r=x₂-c.r:=mul_left_cancel₀ (pow_ne_zero 2 (by simpa [Units.val_inv_eq_inv_val] using hu')) h
  linear_combination this
 have h3:∀ x,fIn (fy x):=fun x y₁ y₂ h=>by
  have:y₁-c.s*(x-c.r)-c.t=y₂-c.s*(x-c.r)-c.t :=
   mul_left_cancel₀ (pow_ne_zero 3 (by simpa [Units.val_inv_eq_inv_val] using hu')) h
  linear_combination this
 let toF:W.toAffine.Point→(c•W).toAffine.Point:=fun P =>
  match P with
  | .zero=>.zero
  | .some x y h=>.some (fx x) (fy x y)
    (eNs.mp ((heq x y).mpr h.1))
 have hslope:∀ x₁ y₁ x₂ y₂:M,
   W.toAffine.Nonsingular x₁ y₁→W.toAffine.Nonsingular x₂ y₂ →
   ¬ (x₁=x₂∧y₁=W.toAffine.negY x₂ y₂) →
   (c•W).toAffine.slope (fx x₁) (fx x₂) (fy x₁ y₁) (fy x₂ y₂) =
    (c.u⁻¹:M)*(W.toAffine.slope x₁ x₂ y₁ y₂-c.s):=by
  intro x₁ y₁ x₂ y₂ h₁ h₂ hxy
  by_cases hx:x₁=x₂
  ·
   subst hx
   have hy:y₁≠W.toAffine.negY x₁ y₂:=fun h=>hxy ⟨rfl,h⟩
   have hy_eq:y₁=y₂:=by
    have e1:=(W.toAffine.equation_iff x₁ y₁).mp h₁.1;have e2:=(W.toAffine.equation_iff x₁ y₂).mp h₂.1
    have hfac:(y₁-y₂)*(y₁+y₂+W.a₁*x₁+W.a₃)=0:=by
     linear_combination e1-e2
    rcases mul_eq_zero.mp hfac with h|h
    · exact sub_eq_zero.mp h
    · exact absurd (by simp only [nYY,WeierstrassCurve.toAffine]; linear_combination h) hy
   subst hy_eq
   rw [(c•W).toAffine.slope_of_Y_ne rfl (by rw [← hneg]; exact (h3 x₁).ne hy),W.toAffine.slope_of_Y_ne rfl hy]
   simp only [fx,fy,WeierstrassCurve.toAffine,WeierstrassCurve.variableChange_a₁,WeierstrassCurve.variableChange_a₂,WeierstrassCurve.variableChange_a₃,WeierstrassCurve.variableChange_a₄,nYY,Units.val_inv_eq_inv_val]
   have hd:y₁-(-y₁-W.a₁*x₁-W.a₃)≠0:=by
    simpa [nYY,WeierstrassCurve.toAffine] using sub_ne_zero.mpr hy
   have hd2:x₁*W.a₁+W.a₃+y₁*2≠0:=fun h0=>hd (by linear_combination h0)
   have hd3:2*y₁+W.a₁*x₁+W.a₃≠0:=fun h0=>hd (by linear_combination h0)
   rw [show y₁-(-y₁-W.a₁*x₁-W.a₃)=x₁*W.a₁+W.a₃+y₁*2 by ring]
   field_simp [hu,hd2]
   have hinv:=mul_inv_cancel₀ hd2
   linear_combination -c.s*hinv
  ·
   rw [(c•W).toAffine.slope_of_X_ne (h2.ne hx),W.toAffine.slope_of_X_ne hx];simp only [fx,fy,Units.val_inv_eq_inv_val];field_simp [hu,sub_ne_zero.mpr hx]; ring
 have hadd:∀ P Q:W.toAffine.Point,toF (P+Q)=toF P+toF Q:=by
  intro P Q
  cases P with
  | zero=>simp [toF,← WPt.zero_def]
  | some x₁ y₁ h₁ =>
   cases Q with
   | zero=>simp [toF,← WPt.zero_def]
   | some x₂ y₂ h₂ =>
    by_cases hxy:x₁=x₂∧y₁=W.toAffine.negY x₂ y₂
    ·
     rcases hxy with ⟨rfl,rfl⟩
     rw [WPt.add_of_Y_eq rfl rfl]
     have:toF (.some x₁ (W.toAffine.negY x₁ y₂) h₁)+toF (.some x₁ y₂ h₂)=0 :=
      WPt.add_of_Y_eq rfl (hneg x₁ y₂)
     exact this.symm
    ·
     have hxy':¬ (fx x₁=fx x₂∧fy x₁ y₁=(c•W).toAffine.negY (fx x₂) (fy x₂ y₂)):=by
      rintro ⟨hx,hy⟩
      have hx':=h2 hx; subst hx';rw [← hneg] at hy
      exact hxy ⟨rfl,h3 x₁ hy⟩
     rw [WPt.add_some hxy]
     change pSm _ _ _ =
      pSm (fx x₁) (fy x₁ y₁) _ +
      pSm (fx x₂) (fy x₂ y₂) _
     rw [WPt.add_some hxy'];have hs:=hslope x₁ y₁ x₂ y₂ h₁ h₂ hxy
     congr 1
     ·
      simp only [aXX,fx,hs,WeierstrassCurve.toAffine,WeierstrassCurve.variableChange_a₁,WeierstrassCurve.variableChange_a₂,Units.val_inv_eq_inv_val];field_simp [hu]; ring
     ·
      simp only [aYY,nAY,aXX,nYY,fx,fy,hs,WeierstrassCurve.toAffine,WeierstrassCurve.variableChange_a₁,WeierstrassCurve.variableChange_a₂,WeierstrassCurve.variableChange_a₃,Units.val_inv_eq_inv_val];field_simp [hu]; ring
 have h1:fSu toF:=fun Q=>by
  cases Q with
  | zero=>exact ⟨.zero,rfl⟩
  | some x' y' h' =>
   let x:=(c.u:M)^2*x'+c.r;let y:=(c.u:M)^3*y'+(c.u:M)^2*c.s*x'+c.t
   have hfx:fx x=x':=by simp only [fx,x,Units.val_inv_eq_inv_val]; field_simp [hu]; ring
   have hfy:fy x y=y':=by simp only [fy,x,y,Units.val_inv_eq_inv_val]; field_simp [hu]; ring
   have hns:W.toAffine.Nonsingular x y :=
    eNs.mp ((heq x y).mp (by
     rw [hfx,hfy]; exact h'.1))
   refine ⟨.some x y hns,?_⟩
   change pSm (fx x) (fy x y) _=.some x' y' h'
   congr 1
 have hinj:fIn toF:=fun P Q h=>by
  cases P with
  | zero=>cases Q with|zero=>rfl|some _ _ _=>cases h
  | some x₁ y₁ h₁ =>
   cases Q with
   | zero=>cases h
   | some x₂ y₂ h₂ =>
    change pSm (fx x₁) (fy x₁ y₁) _ =
     pSm (fx x₂) (fy x₂ y₂) _ at h
    injection h with hx hy
    have hx':=h2 hx; subst hx';have hy':=h3 x₁ hy; subst hy'; rfl
 let hom:W.toAffine.Point →+ (c•W).toAffine.Point :=
  { toFun:=toF,map_zero':=rfl,map_add':=hadd }
 exact AddEquiv.ofBijective hom ⟨hinj,h1⟩
set_option maxHeartbeats 800000 in
theorem exists_frob_galois_and_reduction
  (E:WCr ℚ) [E.IsElliptic]
  (m:ℕ) (hm:m≠0)
  (v:H1s (𝓞 ℚ))
  (hgood:((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
   (v.adicCompletionIntegers ℚ))
  (hm_nm:(m:𝓞 ℚ) ∉ v.asIdeal)
  [DecidableEq (AgC ℚ)]
  [DecidableEq (AgC (rFd (v.adicCompletionIntegers ℚ)))]
  (hfin_tors:Finite ((nsmulAddMonoidHom m :
   (E.toAffine.baseChange (AgC ℚ)).Point →+ _).ker)) :
  let R:=v.adicCompletionIntegers ℚ;let K:=v.adicCompletion ℚ;let W:=(E.baseChange K).minimal R;let k:=rFd R;let p:=Nat.card k;let kbar:=AgC k
  haveI:Finite k:=(residueField_props v hm_nm).1
  haveI:Fact p.Prime:=⟨(residueField_props v hm_nm).2.1⟩
  haveI:CharP k p:=(residueField_props v hm_nm).2.2.1
  haveI:CharP kbar p:=charP_of_injective_algebraMap (aMp k kbar).injective p
  haveI:(W.reduction R).IsElliptic :=
   (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  ∃ (g:Field.absoluteGaloisGroup ℚ)
   (ψ:(nsmulAddMonoidHom m :
     (E.toAffine.baseChange (AgC ℚ)).Point →+ _).ker →+
    (nsmulAddMonoidHom m :
     ((W.reduction R).baseChange kbar).toAffine.Point →+ _).ker),
   fIn ψ ∧
   ∀ P,(ψ ⟨pMp (W':=E.toAffine)
     (g:AgC ℚ ≃ₐ[ℚ] AgC ℚ).toAlgHom P.val,by
      rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,show m•P.val=0 from P.property,map_zero]⟩).val =
    frobPoint (W.reduction R) p rfl (ψ P).val:=by
 intro R K W k p kbar
 obtain ⟨hfin_k,hp_prime,hchar_k,hndvd⟩:=residueField_props v hm_nm
 haveI:Finite k:=hfin_k
 haveI:Fact p.Prime:=⟨hp_prime⟩
 haveI:CharP k p:=hchar_k
 haveI:CharP kbar p:=charP_of_injective_algebraMap (aMp k kbar).injective p
 haveI:(W.reduction R).IsElliptic :=
  (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
 classical
 let T:=(nsmulAddMonoidHom m :
  (E.toAffine.baseChange (AgC ℚ)).Point →+ _).ker
 let coordsOf:T→Set (AgC ℚ):=fun P =>
  match P.val with
  | .zero=>∅
  | .some x y _=>{x,y}
 let S:Set (AgC ℚ):=⋃ P:T,coordsOf P
 have hl:S.Finite:=by
  refine Set.finite_iUnion fun P=>?_
  dsimp only [coordsOf]
  cases P.val with
  | zero=>exact Set.finite_empty
  | some x y _=>exact (Set.finite_singleton y).insert x
 haveI:Finite ↑S:=hl.to_subtype
 haveI:Algebra.IsIntegral ℚ (AgC ℚ) :=
  (AlgebraicClosure.isAlgebraic ℚ).isIntegral
 let L0:IntermediateField ℚ (AgC ℚ):=iAd ℚ S
 haveI:FiniteDimensional ℚ L0 :=
  IntermediateField.finiteDimensional_adjoin fun x _=>Algebra.IsIntegral.isIntegral x
 let L:IntermediateField ℚ (AgC ℚ) :=
  IntermediateField.normalClosure ℚ L0 (AgC ℚ)
 have:FiniteDimensional ℚ L:=inferInstance
 haveI:Normal ℚ (AgC ℚ) :=
  @IsAlgClosure.normal ℚ (AgC ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) _
 haveI:Normal ℚ L:=normalClosure.normal ℚ L0 (AgC ℚ)
 haveI:IsGalois ℚ L:=IsGalois.mk
 let ιL:L →ₐ[ℚ] AgC K :=
  IsAlgClosed.lift (R:=ℚ) (S:=L) (M:=AgC K)
 let bL:=Module.finBasis ℚ L
 let M0:IntermediateField K (AgC K) :=
  iAd K (Set.range fun i=>ιL (bL i))
 haveI:FiniteDimensional K M0 :=
  IntermediateField.finiteDimensional_adjoin fun x _ =>
   ((AlgebraicClosure.isAlgebraic K).isAlgebraic x).isIntegral
 let M:IntermediateField K (AgC K) :=
  IntermediateField.normalClosure K M0 (AgC K)
 have:FiniteDimensional K M:=inferInstance
 haveI:Normal K (AgC K):=IsAlgClosure.normal K (AgC K)
 haveI:Normal K M:=inferInstance
 haveI:CharZero K:=charZero_of_injective_algebraMap (aMp ℚ K).injective
 haveI:IsGalois K M:=IsGalois.mk
 have hιL_mem_M:∀ x:L,ιL x ∈ M:=by
  intro x
  have hn:M0≤M:=IntermediateField.le_normalClosure M0;apply hn;rw [← bL.sum_repr x,map_sum]
  refine Subalgebra.sum_mem M0.toSubalgebra fun i _=>?_
  have hg:∀ q:ℚ,aMp ℚ (AgC K) q =
    aMp K (AgC K) (aMp ℚ K q):=fun q=>by
   simp [eq_ratCast]
  have hsm:ιL (bL.repr x i•bL i) =
    aMp K (AgC K) (aMp ℚ K (bL.repr x i))*ιL (bL i):=by
   rw [aSd,map_mul]
   congr 1
   have h1:ιL (aMp ℚ L (bL.repr x i))=((bL.repr x i:ℚ):AgC K):=by
    simpa [eq_ratCast] using ιL.commutes (bL.repr x i)
   have h2:aMp K (AgC K) (aMp ℚ K (bL.repr x i)) =
     ((bL.repr x i:ℚ):AgC K):=by
    rw [show aMp ℚ K (bL.repr x i)=((bL.repr x i:ℚ):K) by rw [eq_ratCast],map_ratCast]
   exact h1.trans h2.symm
  rw [hsm]
  exact M0.mul_mem (M0.algebraMap_mem _) (iSa _ _ ⟨i,rfl⟩)
 haveI:IsScalarTower ℚ K M:=sOe fun q=>by
  rw [eq_ratCast,show aMp ℚ K q=(q:K) by rw [eq_ratCast],map_ratCast]
 let ιLM:L →ₐ[ℚ] M :=
  {
   toFun:=fun x=>⟨ιL x,hιL_mem_M x⟩
   map_one':=Subtype.ext ιL.map_one
   map_mul':=fun x y=>Subtype.ext (ιL.map_mul x y)
   map_zero':=Subtype.ext ιL.map_zero
   map_add':=fun x y=>Subtype.ext (ιL.map_add x y)
   commutes':=fun q=>Subtype.ext (by
    have h1:ιL (aMp ℚ L q)=(q:AgC K):=by
     simpa [eq_ratCast] using ιL.commutes q
    have h2:(aMp ℚ M q).1=(q:AgC K):=by
     rw [eq_ratCast]; rfl
    exact h1.trans h2.symm) }
 let B:=integralClosure R M
 haveI:IsDedekindDomain B:=IsIntegralClosure.isDedekindDomain R K M B
 haveI:Module.Finite R B:=IsIntegralClosure.finite R K M B
 haveI:IsFractionRing B M:=IsIntegralClosure.isFractionRing_of_finite_extension R K M B
 obtain ⟨Q,hQ_max,hQ_ne,hQ_under,σ,hσ_frob⟩:=ax R K M
 haveI:Q.IsMaximal:=hQ_max
 haveI:Q.IsPrime:=hQ_max.isPrime
 have hσ_pres_L:∀ x:L,σ (ιLM x) ∈ Set.range ιLM:=by
  intro x
  have h7:pAe (σ (ιLM x)) (minpoly ℚ x)=0:=by
   have h1:pAe (ιLM x) (minpoly ℚ x)=0:=by
    have h0:=congrArg ιLM (minpoly.aeval ℚ x);rw [map_zero] at h0;rw [← Polynomial.aeval_algHom_apply] at h0;exact h0
   have h2:=congrArg (σ.restrictScalars ℚ) h1;rw [map_zero] at h2;rw [← Polynomial.aeval_algHom_apply] at h2;exact h2
  have hsplit:((minpoly ℚ x).map (aMp ℚ L)).Splits :=
   Normal.splits (F:=ℚ) (K:=L) inferInstance x
  have h5:(minpoly ℚ x).map (aMp ℚ M) =
    pCC (aMp ℚ M (minpoly ℚ x).leadingCoeff) *
     (((minpoly ℚ x).map (aMp ℚ L)).roots.map fun r=>pXX-pCC (ιLM r)).prod:=by
   have hfac:=hsplit.eq_prod_roots
   have hh:((minpoly ℚ x).map (aMp ℚ L)).leadingCoeff =
     aMp ℚ L (minpoly ℚ x).leadingCoeff :=
    Polynomial.leadingCoeff_map_of_injective (aMp ℚ L).injective _
   rw [hh] at hfac;have h1:=congrArg (Polynomial.map ιLM.toRingHom) hfac
   rw [Polynomial.map_map,show ιLM.toRingHom.comp (aMp ℚ L)=aMp ℚ M from
    ιLM.comp_algebraMap] at h1
   rw [h1,pmM,pmC,Polynomial.map_multiset_prod,Multiset.map_map]
   congr 1
   ·
    change pCC (ιLM (aMp ℚ L (minpoly ℚ x).leadingCoeff))=_;rw [ιLM.commutes]
   ·
    congr 1
    exact Multiset.map_congr rfl fun r _=>by
     change Polynomial.map ιLM.toRingHom (pXX-pCC r)=_;rw [Polynomial.map_sub,Polynomial.map_X,pmC]; rfl
  have hb:∃ r,σ (ιLM x)=ιLM r:=by
   have h0:pEv (σ (ιLM x)) ((minpoly ℚ x).map (aMp ℚ M))=0:=by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map] at h7;exact h7
   rw [h5,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_multiset_prod,Multiset.map_map] at h0
   have hlc:aMp ℚ M (minpoly ℚ x).leadingCoeff≠0:=by
    simpa using (aMp ℚ M).injective.ne
     (Polynomial.leadingCoeff_ne_zero.mpr (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)))
   have hp0:=(mul_eq_zero.mp h0).resolve_left hlc;rw [Multiset.prod_eq_zero_iff] at hp0
   obtain ⟨r,_,hr0⟩:=Multiset.mem_map.mp hp0
   have hr0':pEv (σ (ιLM x)) (pXX-pCC (ιLM r))=0:=hr0;rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hr0'
   exact ⟨r,sub_eq_zero.mp hr0'⟩
  obtain ⟨r,hr_eq⟩:=hb
  exact ⟨r,hr_eq.symm⟩
 let gL_fun:L→L:=fun x=>(hσ_pres_L x).choose
 have hc:∀ x:L,ιLM (gL_fun x)=σ (ιLM x):=fun x=>(hσ_pres_L x).choose_spec
 let gL_hom:L →ₐ[ℚ] L :=
  {
   toFun:=gL_fun
   map_one':=ιLM.injective (by
    change ιLM (gL_fun 1)=ιLM 1; rw [hc,map_one,map_one])
   map_mul':=fun x y=>ιLM.injective (by
    change ιLM (gL_fun (x*y))=ιLM (gL_fun x*gL_fun y);rw [hc,map_mul,map_mul,← hc x,← hc y]
    exact (map_mul ιLM _ _).symm)
   map_zero':=ιLM.injective (by
    change ιLM (gL_fun 0)=ιLM 0; rw [hc,map_zero,map_zero])
   map_add':=fun x y=>ιLM.injective (by
    change ιLM (gL_fun (x+y))=ιLM (gL_fun x+gL_fun y);rw [hc,map_add,map_add,← hc x,← hc y]
    exact (map_add ιLM _ _).symm)
   commutes':=fun q=>ιLM.injective (by
    change ιLM (gL_fun (aMp ℚ L q))=ιLM (aMp ℚ L q)
    rw [hc,ιLM.commutes,sAp ℚ K M,σ.commutes,← sAp ℚ K M,← ιLM.commutes]) }
 have hi:fIn gL_hom:=fun x y h =>
  ιLM.injective (σ.injective (by
   change σ (ιLM x)=σ (ιLM y)
   rw [← hc x,← hc y]; exact congrArg ιLM h))
 let gL:L ≃ₐ[ℚ] L:=AlgEquiv.ofBijective gL_hom
  ⟨hi,LinearMap.injective_iff_surjective.mp (show fIn gL_hom.toLinearMap from hi)⟩
 let g:AgC ℚ ≃ₐ[ℚ] AgC ℚ :=
  AlgEquiv.liftNormal gL (AgC ℚ)
 have hj:∀ x:L,ιLM (gL x)=σ (ιLM x):=hc
 refine bf (R:=R) (B:=B) (M:=M) Q hQ_ne fun A _ _ _ _ _ _ _ _ _ _ _=>?_
 obtain ⟨hQ_le,σA_algR,hσA_comm,hσA_frob⟩ :=
  ag R K M Q hQ_ne hQ_under σ hσ_frob A
 letI:Algebra k (rFd A) :=
  Ideal.Quotient.algebraQuotientOfLEComap hQ_le
 haveI:IsScalarTower R k (rFd A) :=
  sOe fun r=>rfl
 haveI:IsScalarTower R A (rFd A) :=
  sOe fun r=>rfl
 haveI:CharP (rFd A) p :=
  charP_of_injective_algebraMap (aMp k (rFd A)).injective p
 haveI:Module.Finite k (rFd A):=by
  haveI:Module.Finite R (B⧸Q) :=
   Module.Finite.of_surjective (Ideal.Quotient.mkₐ R Q).toLinearMap qSj
  haveI:Module.Finite R (rFd A):=by
   let er:=eQM Q A
   let erAlg:(B⧸Q) →ₐ[R] rFd A :=
    {
     toRingHom:=er.toRingHom
     commutes':=fun r=>by
      change qMk _ (aMp B A (aMp R B r)) =
       qMk _ (aMp R A r)
      rw [← sAp R B A r] }
   exact Module.Finite.of_surjective erAlg.toLinearMap er.surjective
  exact Module.Finite.of_restrictScalars_finite R k (rFd A)
 haveI:Algebra.IsAlgebraic k (rFd A):=Algebra.IsAlgebraic.of_finite k _
 let ιk:rFd A →ₐ[k] kbar:=IsAlgClosed.lift
 obtain ⟨c_min,hW_eq⟩:∃ c:WeierstrassCurve.VariableChange K,W=c•E.baseChange K :=
  ⟨((E.baseChange K).exists_isMinimal R).choose,by
   dsimp only [W,WeierstrassCurve.minimal]
   convert rfl <;> exact Subsingleton.elim _ _⟩
 let W_int:WCr R:=W.integralModel R;have h8:W_int.map (aMp R K)=W:=W.baseChange_integralModel_eq R;have ho:W_int.map (aMp R k)=W.reduction R:=rfl;let WA:WCr A:=W_int.map (aMp R A)
 have hWA_M:WA.map (aMp A M)=(W_int.map (aMp R K)).baseChange M:=by
  simp [WA,WeierstrassCurve.map_map,wBc,← IsScalarTower.algebraMap_eq R A M,IsScalarTower.algebraMap_eq R K M]
 have hWA_k:WA.map (rSd A)=(W.reduction R).baseChange (rFd A):=by
  rw [← ho,WeierstrassCurve.map_map,wBc,WeierstrassCurve.map_map]
  congr 1
 haveI:((W.reduction R).baseChange (rFd A)).IsElliptic :=
  ⟨by
    rw [wBc,WeierstrassCurve.map_Δ]
    exact (W.reduction R).isUnit_Δ.map _⟩
 have h9:(WA.map (rSd A)).IsElliptic:=by rw [hWA_k]; infer_instance
 haveI:(WA.map (rSd A)).IsElliptic:=h9
 have hWA_M_ell:(WA.map (aMp A M)).IsElliptic :=
  ⟨by
   rw [WeierstrassCurve.map_Δ]
   have hΔ_ne:WA.Δ≠0:=fun h0=>h9.isUnit.ne_zero (by
    rw [WeierstrassCurve.map_Δ,h0,map_zero])
   exact isUnit_iff_ne_zero.mpr (map_ne_zero_of_mem_nonZeroDivisors _
    (fIj A M) (mem_nonZeroDivisors_of_ne_zero hΔ_ne))⟩
 haveI:(WA.map (aMp A M)).IsElliptic:=hWA_M_ell
 haveI:((W_int.map (aMp R K)).baseChange M).IsElliptic:=by rw [← hWA_M]; exact hWA_M_ell
 let toK_M:((W_int.map (aMp R K)).baseChange M).toAffine.Point ≃+
   (WA.map (aMp A M)).toAffine.Point :=
  (fb hWA_M).symm
 let toK_k:(WA.map (rSd A)).toAffine.Point ≃+
   ((W.reduction R).baseChange (rFd A)).toAffine.Point :=
  fb hWA_k
 haveI:(E.toAffine.baseChange L).IsElliptic :=
  ⟨by
   rw [show E.toAffine.baseChange L=(E.baseChange L).toAffine from rfl,wBc,WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map _⟩
 have hd:∀ P:T,
   ∃ PL:(E.toAffine.baseChange L).Point,
    pMp (W':=E.toAffine) L.val PL=P.val:=by
  intro P
  cases hP:P.val with
  | zero=>exact ⟨.zero,rfl⟩
  | some x y hns =>
   have hz:x ∈ S:=Set.mem_iUnion.mpr ⟨P,by simp [coordsOf,hP]⟩
   have ha0:y ∈ S:=Set.mem_iUnion.mpr ⟨P,by simp [coordsOf,hP]⟩
   have ha1:x ∈ L:=IntermediateField.le_normalClosure L0
    (iSa ℚ S hz)
   have ha2:y ∈ L:=IntermediateField.le_normalClosure L0
    (iSa ℚ S ha0)
   have hu:(E.toAffine.baseChange L).Nonsingular ⟨x,ha1⟩ ⟨y,ha2⟩:=by
    apply eNs.mp
    rw [eIf];apply L.val.injective;have h0:=(eIf x y).mp hns.1;simpa [map_add,map_mul,map_pow,wBc,WeierstrassCurve.toAffine] using h0
   exact ⟨.some ⟨x,ha1⟩ ⟨y,ha2⟩ hu,rfl⟩
 let toL:T →+ (E.toAffine.baseChange L).Point :=
  {
   toFun:=fun P=>(hd P).choose
   map_zero':=WPt.map_injective (f:=L.val) (by
    rw [(hd 0).choose_spec,map_zero]; rfl)
   map_add':=fun P Q=>WPt.map_injective (f:=L.val) (by
    rw [(hd (P+Q)).choose_spec,map_add,(hd P).choose_spec,(hd Q).choose_spec]; rfl) }
 have he:fIn toL:=fun P Q h=>Subtype.ext (by
  have:=congrArg (pMp (W':=E.toAffine) L.val) h
  have hp:pMp (W':=E.toAffine) L.val (toL P)=P.val :=
   (hd P).choose_spec
  have hq:pMp (W':=E.toAffine) L.val (toL Q)=Q.val :=
   (hd Q).choose_spec
  rwa [hp,hq] at this)
 have hr:∀ P:T,
   toL ⟨pMp (W':=E.toAffine) g.toAlgHom P.val,by
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,show m•P.val=0 from P.property,map_zero]⟩ =
   pMp (W':=E.toAffine) gL.toAlgHom (toL P):=by
  intro P
  apply WPt.map_injective (f:=L.val)
  rw [show pMp (W':=E.toAffine) L.val (toL _)=_ from
   (hd _).choose_spec]
  have hk:L.val.comp gL.toAlgHom=g.toAlgHom.comp L.val:=by
   ext x; exact (AlgEquiv.liftNormal_commutes gL (AgC ℚ) x).symm
  change pMp (W':=E.toAffine) g.toAlgHom P.val =
   pMp (W':=E.toAffine) L.val
    (pMp (W':=E.toAffine) gL.toAlgHom (toL P))
  have hcomp:pMp (W':=E.toAffine) L.val
    (pMp (W':=E.toAffine) gL.toAlgHom (toL P)) =
   pMp (W':=E.toAffine) g.toAlgHom
    (pMp (W':=E.toAffine) L.val (toL P)):=by
   cases hq:toL P with
   | zero=>rfl
   | some x y h =>
    have hx:L.val (gL.toAlgHom x)=g.toAlgHom (L.val x) :=
     (AlgEquiv.liftNormal_commutes gL (AgC ℚ) x).symm
    have hy:L.val (gL.toAlgHom y)=g.toAlgHom (L.val y) :=
     (AlgEquiv.liftNormal_commutes gL (AgC ℚ) y).symm
    change pSm (L.val (gL.toAlgHom x)) (L.val (gL.toAlgHom y)) _ =
     pSm (g.toAlgHom (L.val x)) (g.toAlgHom (L.val y)) _
    congr 1
  rw [hcomp,show pMp (W':=E.toAffine) L.val (toL P)=P.val from
   (hd P).choose_spec]
 let toM_E:(E.toAffine.baseChange L).Point →+ (E.toAffine.baseChange M).Point :=
  pMp (W':=E.toAffine) ιLM
 let cM:WeierstrassCurve.VariableChange M:=c_min.map (aMp K M)
 have hs:(E.baseChange K).baseChange M=E.baseChange M:=by
  rw [wBc,wBc,wBc,WeierstrassCurve.map_map]
  congr 1
 have ht:cM•E.baseChange M=(W_int.map (aMp R K)).baseChange M:=by
  rw [h8,hW_eq,← hs];exact WeierstrassCurve.map_variableChange (E.baseChange K) c_min (aMp K M)
 haveI:(E.baseChange M).IsElliptic :=
  ⟨by rw [wBc,WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map _⟩
 haveI:(cM•E.baseChange M).IsElliptic:=by rw [ht]; exact hWA_M_ell |> fun _=>by rwa [← hWA_M]
 let E_to_W:(E.toAffine.baseChange M).Point ≃+
   ((W_int.map (aMp R K)).baseChange M).toAffine.Point :=
  (bg cM (E.baseChange M)).trans (fb ht)
 let toKbar:((W.reduction R).baseChange (rFd A)).toAffine.Point →+
   ((W.reduction R).baseChange kbar).toAffine.Point :=
  pMp (W':=(W.reduction R).toAffine) ιk
 let ψ_raw:T →+ ((W.reduction R).baseChange kbar).toAffine.Point :=
  toKbar.comp (toK_k.toAddMonoidHom.comp
   ((gh (M:=M) WA).comp (toK_M.toAddMonoidHom.comp
    (E_to_W.toAddMonoidHom.comp (toM_E.comp toL)))))
 let ψ:T →+ (nsmulAddMonoidHom m :
   ((W.reduction R).baseChange kbar).toAffine.Point →+ _).ker :=
  {
   toFun:=fun P=>⟨ψ_raw P,by
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply];have hmP:m•P=0:=Subtype.ext P.property
    rw [← map_nsmul,hmP,map_zero]⟩
   map_zero':=Subtype.ext ψ_raw.map_zero
   map_add':=fun P Q=>Subtype.ext (ψ_raw.map_add P Q) }
 have hψ_inj:fIn ψ:=by
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hv:ψ_raw P=0:=congrArg Subtype.val hP
  have hw:gh (M:=M) WA (toK_M (E_to_W (toM_E (toL P))))=0 :=
   toK_k.injective (by
    rw [map_zero]
    exact WPt.map_injective (f:=ιk)
     (by simpa [ψ_raw,toKbar] using hv))
  have hf:(m:rFd A)≠0:=by
   intro h0
   have hmk:(m:k)=0:=(aMp k (rFd A)).injective
    (by rw [map_natCast,map_zero]; exact h0)
   exact hndvd ((CharP.cast_eq_zero_iff k p m).mp hmk)
  have ha3:m•toK_M (E_to_W (toM_E (toL P)))=0:=by
   have hmP:m•P=0:=Subtype.ext P.property;rw [← map_nsmul,← map_nsmul,← map_nsmul,← map_nsmul,hmP,map_zero,map_zero,map_zero,map_zero]
  have hW0:toK_M (E_to_W (toM_E (toL P)))=0 :=
   an WA hf ha3 hw
  have hE0:toM_E (toL P)=0:=E_to_W.injective (toK_M.injective (by simpa using hW0))
  have hL0:toL P=0 :=
   WPt.map_injective (f:=ιLM) (by simpa [toM_E] using hE0)
  exact he (by rwa [map_zero])
 refine ⟨g,ψ,hψ_inj,fun P=>?_⟩
 have h1:=hr P
 have h2:toM_E (pMp (W':=E.toAffine) gL.toAlgHom (toL P)) =
   pMp (W':=E.toAffine) (σ.restrictScalars ℚ).toAlgHom (toM_E (toL P)):=by
  have ha:ιLM.comp gL.toAlgHom=(σ.restrictScalars ℚ).toAlgHom.comp ιLM:=by
   ext x; exact congrArg Subtype.val (hj x)
  change pMp (W':=E.toAffine) ιLM
   (pMp (W':=E.toAffine) gL.toAlgHom (toL P))=_
  rw [WPt.map_map,ha,← WPt.map_map]
 have h3:=cs (A:=A) (M:=M) (R:=R) (K:=K) (k:=k)
  W_int (W.reduction R) ho p rfl hσA_comm hσA_frob (E_to_W (toM_E (toL P)))
 have h4:toKbar (frobPoint (W.reduction R) p rfl
   (toK_k (gh (M:=M) WA (toK_M (E_to_W (toM_E (toL P))))))) =
   frobPoint (W.reduction R) p rfl (ψ P).val:=by
  have h6:ιk.comp (fr k (rFd A) p rfl) =
    (fr k kbar p rfl).comp ιk:=by
   ext x; change ιk (x^p)=(ιk x)^p; exact map_pow ιk x p
  change pMp (W':=(W.reduction R).toAffine) ιk
   (pMp (W':=(W.reduction R).toAffine)
    (fr k (rFd A) p rfl) _)=_
  rw [WPt.map_map,h6,← WPt.map_map]; rfl
 have hE_W_σ:E_to_W (pMp (W':=E.toAffine)
    (σ.restrictScalars ℚ).toAlgHom (toM_E (toL P))) =
   pMp (W':=(W_int.map (aMp R K)).toAffine)
    σ.toAlgHom (E_to_W (toM_E (toL P))):=by
  cases hQ:toM_E (toL P) with
  | zero=>simp [← WPt.zero_def]
  | some x y hns =>
   change (fb ht) ((bg cM (E.baseChange M)) (.some (σ x) (σ y) _)) =
    pMp (W':=(W_int.map (aMp R K)).toAffine) σ.toAlgHom
     ((fb ht) ((bg cM (E.baseChange M)) (.some x y hns)))
   have hvc:∀ (a b:M) (hab:(E.baseChange M).toAffine.Nonsingular a b),
     ∃ h',(bg cM (E.baseChange M)) (.some a b hab) =
      .some ((cM.u⁻¹:M)^2*(a-cM.r))
       ((cM.u⁻¹:M)^3*(b-cM.s*(a-cM.r)-cM.t)) h':=fun _ _ _=>⟨_,rfl⟩
   obtain ⟨h1',he1⟩:=hvc (σ x) (σ y) (by
    have h:=WPt.map_some (f:=(σ.restrictScalars ℚ).toAlgHom) hns
    have:=(pMp (W':=E.toAffine) (σ.restrictScalars ℚ).toAlgHom (.some x y hns))
    exact hns |> fun _=>eNs.mp (by
     rw [eIf];have h0:=congrArg σ ((eIf x y).mp hns.1)
     simpa [map_add,map_mul,map_pow,wBc,WeierstrassCurve.toAffine,σ.commutes] using h0))
   obtain ⟨h2',he2⟩:=hvc x y hns
   refine (congrArg (fb ht) he1).trans ?_
   rw [he2,de,de,WPt.map_some]
   have hfix:∀ z:K,σ (aMp K M z)=aMp K M z:=fun z=>σ.commutes z
   congr 1 <;>
    simp [cM,WeierstrassCurve.VariableChange.map,Units.val_inv_eq_inv_val,map_sub,map_mul,map_pow,map_inv₀,hfix]
 calc
  (ψ _).val
   = toKbar (toK_k (gh (M:=M) WA (toK_M (E_to_W (toM_E (toL _)))))):=rfl
  _ = toKbar (toK_k (gh (M:=M) WA (toK_M (E_to_W (toM_E
     (pMp (W':=E.toAffine) gL.toAlgHom (toL P))))))):=by
    exact congrArg (fun q=>toKbar (toK_k (gh (M:=M) WA (toK_M (E_to_W (toM_E q)))))) h1
  _ = toKbar (toK_k (gh (M:=M) WA (toK_M (E_to_W
     (pMp (W':=E.toAffine) (σ.restrictScalars ℚ).toAlgHom (toM_E (toL P))))))):=by rw [h2]
  _ = toKbar (toK_k (gh (M:=M) WA (toK_M
     (pMp (W':=(W_int.map (aMp R K)).toAffine)
      σ.toAlgHom (E_to_W (toM_E (toL P))))))):=by rw [hE_W_σ]
  _ = toKbar (frobPoint (W.reduction R) p rfl
     (toK_k (gh (M:=M) WA (toK_M (E_to_W (toM_E (toL P))))))):=by rw [h3]
  _ = frobPoint (W.reduction R) p rfl (ψ P).val:=h4
end GaloisLift
end HeliumLT.LocalRed
end S_Part4_LocalReduction
section S_Part3a_Pullback
namespace HeliumLT.Weil
open Polynomial IsDedekindDomain HeliumLT.CurveDiv
open scoped Polynomial.Bivariate WithZero nonZeroDivisors
variable {F:Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
noncomputable def gl (W:WCr F):fz W :=
 aMp F[X] (fz W) pXX
noncomputable def gm (W:WCr F):fz W :=
 aMp (fw W) (fz W)
  (cMk W.toAffine Y)
lemma dx (W:WCr F) [W.IsElliptic] :
  (W.baseChange (fz W)).toAffine.Nonsingular (gl W) (gm W):=by
 haveI:(W.baseChange (fz W)).IsElliptic :=
  ⟨by rw [wBc,WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map _⟩
 haveI:(W.baseChange (fz W)).toAffine.IsElliptic :=
  inferInstanceAs (W.baseChange (fz W)).IsElliptic
 apply eNs.mp
 rw [eIf]
 have hpoly:cMk W.toAffine
   W.toAffine.polynomial=0:=AdjoinRoot.mk_self
 have h0:aMp (fw W) (fz W)
   (cMk W.toAffine
    (Y^2+C (C W.a₁*X+C W.a₃)*Y -
     C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆)))=0:=by
  rw [show (Y^2+C (C W.a₁*X+C W.a₃)*Y -
   C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆):F[X][Y])=W.toAffine.polynomial from rfl,
   hpoly,map_zero]
 simp only [map_sub,map_add,map_mul,map_pow] at h0
 have hC:∀ p:F[X],aMp (fw W) (fz W)
   (cMk W.toAffine (C p)) =
   aMp F[X] (fz W) p:=fun _=>rfl
 simp only [hC] at h0
 have hmap:∀ c:F,aMp F[X] (fz W) (C c)=aMp F (fz W) c :=
  fun _=>rfl
 simp only [map_add,map_mul,map_pow,hmap] at h0
 change gm W^2+aMp F (fz W) W.a₁*gl W*gm W +
   aMp F (fz W) W.a₃*gm W =
  gl W^3+aMp F (fz W) W.a₂*gl W^2 +
   aMp F (fz W) W.a₄*gl W+aMp F (fz W) W.a₆
 change (gm W^2+(aMp F (fz W) W.a₁*gl W+aMp F (fz W) W.a₃)*gm W -
   (gl W^3+aMp F (fz W) W.a₂*gl W^2 +
    aMp F (fz W) W.a₄*gl W+aMp F (fz W) W.a₆))=0 at h0
 linear_combination h0
noncomputable def gk (W:WCr F) [W.IsElliptic] :
  (W.baseChange (fz W)).toAffine.Point :=
 .some (gl W) (gm W) (dx W)
lemma eb (W:WCr F) [W.IsElliptic]
  (ι:RatFunc F →ₐ[F] fz W) (hι:ι (aMp F[X] (RatFunc F) pXX)=gl W) :
  HeliumLT.Height.HasRatX W ι (gk W) pXX 1:=by
 refine ⟨isCoprime_one_right,1,one_ne_zero,fun i=>?_⟩
 fin_cases i
 · simp [gk,WPt.xRep,hι]
 · simp [gk,WPt.xRep]
omit [IsAlgClosed F] [DecidableEq F] in
private lemma evalCoord_eval₂_zero {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) {x y:K} (heq:(W.baseChange K).toAffine.Equation x y) :
  Polynomial.eval₂ (pAe x:F[X] →ₐ[F] K).toRingHom y W.toAffine.polynomial=0:=by
 change Polynomial.eval₂ (pAe x:F[X] →ₐ[F] K).toRingHom y
  (Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
   C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆))=0
 simp only [Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X];have h0:=(eIf x y).mp heq
 have hpx:∀ p:F[X],(pAe x:F[X] →ₐ[F] K).toRingHom p=pAe x p :=
  fun _=>rfl
 simp only [hpx,map_add,map_sub,map_mul,map_pow,pAC,Polynomial.aeval_X];simp only [wBc,ma1,ma2,ma3,ma4,ma6,WeierstrassCurve.toAffine] at h0 ⊢
 linear_combination h0
noncomputable def ez {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) {x y:K} (heq:(W.baseChange K).toAffine.Equation x y) :
  fw W →ₐ[F] K :=
 let φ:=AdjoinRoot.lift (pAe x:F[X] →ₐ[F] K).toRingHom y (evalCoord_eval₂_zero W heq)
 {
  toRingHom:=φ
  commutes':=fun c=>by
   change φ (AdjoinRoot.of W.toAffine.polynomial (C c))=aMp F K c;rw [AdjoinRoot.lift_of]
   exact pAC x c }
omit [IsAlgClosed F] [DecidableEq F] in
@[simp] lemma evalCoordHom_X {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) {x y:K} (heq:(W.baseChange K).toAffine.Equation x y) :
  ez W heq (aMp F[X] (fw W) pXX)=x:=by
 change AdjoinRoot.lift _ y (evalCoord_eval₂_zero W heq) (AdjoinRoot.of _ X)=x;rw [AdjoinRoot.lift_of];exact Polynomial.aeval_X x
omit [IsAlgClosed F] [DecidableEq F] in
@[simp] lemma evalCoordHom_poly {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) {x y:K} (heq:(W.baseChange K).toAffine.Equation x y) (p:F[X]) :
  ez W heq (aMp F[X] (fw W) p)=pAe x p:=by
 change AdjoinRoot.lift _ y (evalCoord_eval₂_zero W heq) (AdjoinRoot.of _ p)=pAe x p;rw [AdjoinRoot.lift_of]; rfl
omit [IsAlgClosed F] [DecidableEq F] in
@[simp] lemma evalCoordHom_Y {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) {x y:K} (heq:(W.baseChange K).toAffine.Equation x y) :
  ez W heq (cMk W.toAffine Y)=y :=
 AdjoinRoot.lift_root (evalCoord_eval₂_zero W heq)
def fs {K:Type*} [Field K] [Algebra F K] (x y:K):Prop :=
 ¬ ∃ x₀ y₀:F,x=aMp F K x₀∧y=aMp F K y₀
lemma bh {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) [W.IsElliptic] {x y:K}
  (heq:(W.baseChange K).toAffine.Equation x y) (hnc:fs (F:=F) x y) :
  fIn (ez W heq):=by
 rw [RingHom.injective_iff_ker_eq_bot]
 by_contra hne
 have h0:(RingHom.ker (ez W heq).toRingHom).IsPrime :=
  RingHom.ker_isPrime _
 haveI:(RingHom.ker (ez W heq).toRingHom).IsMaximal :=
  am W (RingHom.ker (ez W heq).toRingHom) hne
 obtain ⟨x₀,y₀,_,hkeq⟩:=af W
  (RingHom.ker (ez W heq).toRingHom)
 apply hnc
 refine ⟨x₀,y₀,?_,?_⟩
 ·
  have hx_mem:aMp F[X] (fw W) (X-C x₀) ∈
    WCR.XYIdeal W.toAffine x₀ (C y₀) :=
   iSs (Set.mem_insert _ _)
  rw [← hkeq,RingHom.mem_ker] at hx_mem;have h:=evalCoordHom_poly W heq (X-C x₀)
  rw [show (pAe x:F[X] →ₐ[F] K) (X-C x₀)=x-aMp F K x₀ by
   simp [map_sub]] at h
  change ez W heq (aMp F[X] (fw W) (X-C x₀))=0 at hx_mem;exact sub_eq_zero.mp (h.symm.trans hx_mem)
 ·
  have h1:cMk W.toAffine (Y-C (C y₀)) ∈
    WCR.XYIdeal W.toAffine x₀ (C y₀) :=
   iSs (Set.mem_insert_of_mem _ (sMs _))
  rw [← hkeq,RingHom.mem_ker] at h1
  change ez W heq (cMk W.toAffine Y -
   aMp F[X] (fw W) (C y₀))=0 at h1
  rw [map_sub,evalCoordHom_Y,evalCoordHom_poly,pAC] at h1;exact sub_eq_zero.mp h1
noncomputable def fc {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) [W.IsElliptic] {x y:K}
  (heq:(W.baseChange K).toAffine.Equation x y) (hnc:fs (F:=F) x y) :
  fz W →ₐ[F] K :=
 IsFractionRing.liftAlgHom (bh W heq hnc)
lemma df {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) [W.IsElliptic] {x y:K}
  (heq:(W.baseChange K).toAffine.Equation x y) (hnc:fs (F:=F) x y) :
  fc W heq hnc (gl W)=x:=by
 change IsFractionRing.lift (bh W heq hnc)
  (aMp (fw W) (fz W) (aMp F[X] (fw W) pXX))=x
 rw [IsFractionRing.lift_algebraMap];exact evalCoordHom_X W heq
lemma dg {K:Type*} [Field K] [Algebra F K]
  (W:WCr F) [W.IsElliptic] {x y:K}
  (heq:(W.baseChange K).toAffine.Equation x y) (hnc:fs (F:=F) x y) :
  fc W heq hnc (gm W)=y:=by
 change IsFractionRing.lift (bh W heq hnc)
  (aMp (fw W) (fz W)
   (cMk W.toAffine Y))=y
 rw [IsFractionRing.lift_algebraMap];exact evalCoordHom_Y W heq
lemma dy (W:WCr F) [W.IsElliptic] {K:Type*} [Field K] [Algebra F K]
  {f g:fz W →ₐ[F] K} (hx:f (gl W)=g (gl W)) (hy:f (gm W)=g (gm W)) :
  f=g:=by
 have hcoord:∀ c:fw W,
   f (aMp (fw W) (fz W) c) =
   g (aMp (fw W) (fz W) c):=fun c=>by
  induction c using AdjoinRoot.induction_on with
  | ih p =>
   induction p using pIo with
   | add p q hp hq=>simp only [map_add,hp,hq]
   | monomial n r =>
    rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
    congr 1
    ·
     change f (aMp F[X] (fz W) r)=g (aMp F[X] (fz W) r)
     induction r using pIo with
     | add p q hp hq=>simp only [map_add,hp,hq]
     | monomial k a =>
      rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,show f (aMp F[X] (fz W) pXX) =
        g (aMp F[X] (fz W) pXX) from hx]
      congr 1
      change f (aMp F (fz W) a)=g (aMp F (fz W) a);rw [f.commutes,g.commutes]
    · exact congrArg (·^n) hy
 apply AlgHom.ext; intro z
 obtain ⟨a,b,_,rfl⟩:=dSj (A:=fw W) z
 rw [map_div₀,map_div₀,hcoord a,hcoord b]
lemma fd (W:WCr F) [W.IsElliptic]:gd (W:=W) (gl W)=-2:=by
 have hx0:aMp F[X] (fw W) pXX≠0:=by
  intro h0
  have h1:=congrArg (fun z=>(WCR.basis W.toAffine).repr z 0) h0
  have h0b:(WCR.basis W.toAffine) 0=(1:fw W):=by
   rw [WCR.basis_apply]; simp
  have hx_eq:aMp F[X] (fw W) pXX =
    (pXX:F[X])•(WCR.basis W.toAffine) 0:=by
   rw [h0b,aSd,mul_one]
  have hzero:(WCR.basis W.toAffine).repr 0=0:=map_zero _;rw [hx_eq,map_smul,Module.Basis.repr_self,hzero,Finsupp.smul_apply,Finsupp.single_eq_same,Finsupp.zero_apply,smul_eq_mul,mul_one] at h1;exact Polynomial.X_ne_zero h1
 rw [show gl W=aMp (fw W) (fz W)
   (aMp F[X] (fw W) pXX) from rfl,
  c3 W hx0]
 have hsmul:aMp F[X] (fw W) pXX =
   (pXX:F[X])•(1:fw W) +
   (0:F[X])•cMk W.toAffine Y:=by
  simp [aSd]
 rw [hsmul,bc W pXX 0 (Or.inl Polynomial.X_ne_zero)];simp [Polynomial.natDegree_X]
lemma fe (W:WCr F) [W.IsElliptic]:gd (W:=W) (gm W)=-3:=by
 let yC:=cMk W.toAffine Y
 have hy0:yC≠0:=by
  intro h0
  let hb:=WCR.basis W.toAffine
  have h1:=congrArg (fun z=>hb.repr z 1) h0
  have hY:hb 1=yC:=by
   simp [hb,WCR.basis_apply,yC]
  rw [← hY,hb.repr_self,Finsupp.single_eq_same,map_zero,Finsupp.zero_apply] at h1;exact one_ne_zero h1
 rw [show gm W=aMp (fw W) (fz W) yC from rfl,c3 W hy0]
 have hsmul:yC=(0:F[X])•(1:fw W)+(1:F[X])•yC:=by
  simp [aSd]
 rw [hsmul,bc W 0 1 (Or.inr one_ne_zero)]
 simp
lemma d3 (W:WCr F) [W.IsElliptic] :
  gd (W:=W) (-1:fz W)=0:=by
 change gj W .zero (-1:fz W)=0
 rw [show (-1:fz W)=aMp F (fz W) (-1) by simp]
 exact fa W .zero (by norm_num)
lemma dh (W:WCr F) [W.IsElliptic] {x:fz W} {d:ℤ}
  (hd:d<0) (hx:gd (W:=W) x=d) {p:F[X]} (hp:p≠0) :
  pAe x p≠0 ∧
   gd (W:=W) (pAe x p)=d*(p.natDegree:ℤ):=by
 have hx_ne:x≠0:=fun h0=>by rw [h0,gd,dif_pos rfl] at hx; omega
 have hterm:∀ n ∈ p.support,
   aMp F (fz W) (p.coeff n)*x^n≠0 ∧
   gd (W:=W) (aMp F (fz W) (p.coeff n)*x^n)=d*(n:ℤ):=by
  intro n hn
  have hc:p.coeff n≠0:=Polynomial.mem_support_iff.mp hn
  have hca:aMp F (fz W) (p.coeff n)≠0:=by
   simpa [map_zero] using (aMp F (fz W)).injective.ne hc
  refine ⟨mul_ne_zero hca (pow_ne_zero n hx_ne),?_⟩
  rw [fp W hca (pow_ne_zero n hx_ne),show gd (W:=W) (aMp F (fz W) (p.coeff n))=0 from fa W .zero hc,zero_add,show gd (W:=W) (x^n)=(n:ℤ)*gd (W:=W) x from f5 W .zero hx_ne n,hx];ring
 have h1:p.natDegree ∈ p.support :=
  Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
 have hsplit:pAe x p =
   aMp F (fz W) (p.coeff p.natDegree)*x^p.natDegree +
   ∑ n ∈ p.support.erase p.natDegree,aMp F (fz W) (p.coeff n)*x^n:=by
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum,← Finset.add_sum_erase _ _ h1]
 have h2:∀ n ∈ p.support.erase p.natDegree,
   d*(p.natDegree:ℤ)<gd (W:=W) (aMp F (fz W) (p.coeff n)*x^n):=by
  intro n hn
  have hne:n≠p.natDegree:=(Finset.mem_erase.mp hn).1;have hle:n≤p.natDegree:=Polynomial.le_natDegree_of_mem_supp n (Finset.mem_erase.mp hn).2;have hlt:n<p.natDegree:=lt_of_le_of_ne hle hne;rw [(hterm n (Finset.mem_erase.mp hn).2).2]
  nlinarith
 have hsum_val:∀ (s:Finset ℕ),(∀ n ∈ s,
   aMp F (fz W) (p.coeff n)*x^n≠0 ∧
   d*(p.natDegree:ℤ)<gd (W:=W) (aMp F (fz W) (p.coeff n)*x^n)) →
   let S:=∑ n ∈ s,aMp F (fz W) (p.coeff n)*x^n
   S=0∨d*(p.natDegree:ℤ)<gd (W:=W) S:=by
  intro s hs
  induction s using Finset.induction_on with
  | empty=>left; simp
  | @insert a s ha ih =>
   rw [Finset.sum_insert ha];have ha':=hs a (Finset.mem_insert_self a s)
   rcases ih (fun n hn=>hs n (Finset.mem_insert_of_mem hn)) with h0|hgt
   · right; rw [h0,add_zero]; exact ha'.2
   ·
    by_cases hS0:∑ n ∈ s,aMp F (fz W) (p.coeff n)*x^n=0
    · right; rw [hS0,add_zero]; exact ha'.2
    ·
     by_cases hsum0:aMp F (fz W) (p.coeff a)*x^a +
       ∑ n ∈ s,aMp F (fz W) (p.coeff n)*x^n=0
     · left; exact hsum0
     ·
      right
      have:=c4 W ha'.1 hS0 hsum0
      exact lt_of_lt_of_le (lt_min ha'.2 hgt) this
 rw [hsplit];have hlead:=hterm p.natDegree h1
 rcases hsum_val (p.support.erase p.natDegree) (fun n hn =>
  ⟨(hterm n (Finset.mem_erase.mp hn).2).1,h2 n hn⟩) with h0|hgt
 · rw [h0,add_zero]; exact hlead
 ·
  set R:=∑ n ∈ p.support.erase p.natDegree,aMp F (fz W) (p.coeff n)*x^n
  by_cases hR0:R=0
  · rw [hR0,add_zero]; exact hlead
  ·
   have h3:aMp F (fz W) (p.coeff p.natDegree)*x^p.natDegree+R≠0:=by
    intro hz
    have hneg:R=-(aMp F (fz W) (p.coeff p.natDegree)*x^p.natDegree) :=
     eq_neg_of_add_eq_zero_right hz
    have h4:gd (W:=W) R=gd (W:=W)
      (aMp F (fz W) (p.coeff p.natDegree)*x^p.natDegree):=by
     rw [hneg,neg_eq_neg_one_mul,fp W (by norm_num) hlead.1,d3 W,zero_add]
    omega
   refine ⟨h3,?_⟩
   have hge:=c4 W hlead.1 hR0 h3
   have hle:gd (W:=W) (aMp F (fz W) (p.coeff p.natDegree)*x^p.natDegree+R) ≤
     d*(p.natDegree:ℤ):=by
    by_contra hlt'; push Not at hlt'
    have hsub:=c4 W h3 (neg_ne_zero.mpr hR0)
     (by simpa [add_neg_cancel_right] using hlead.1)
    have hneg_ord:gd (W:=W) (-R)=gd (W:=W) R:=by
     rw [neg_eq_neg_one_mul,fp W (by norm_num) hR0,d3 W,zero_add]
    rw [add_neg_cancel_right,hlead.2,hneg_ord] at hsub
    have:d*(p.natDegree:ℤ)<min (gd (W:=W) _) (gd (W:=W) R) :=
     lt_min hlt' hgt
    omega
   rw [hlead.2,min_eq_left hgt.le] at hge;omega
lemma ct (W:WCr F) [W.IsElliptic]
  {x y:fz W} (heq:(W.baseChange (fz W)).toAffine.Equation x y)
  (hnc:fs (F:=F) x y) {e:ℕ} (he:e≠0)
  (hx:gd (W:=W) x=-(2*(e:ℤ))) (hy:gd (W:=W) y=-(3*(e:ℤ)))
  {f:fz W} (hf:f≠0) :
  gd (W:=W) (fc W heq hnc f)=(e:ℤ)*gd (W:=W) f:=by
 have hcoord:∀ a:fw W,a≠0 →
   gd (W:=W) (ez W heq a)=(e:ℤ)*e9 W a:=by
  intro a ha
  obtain ⟨p,q,rfl⟩:=WCR.exists_smul_basis_eq a
  have hpq:p≠0∨q≠0:=by
   by_contra h; push Not at h; exact ha (by simp [h.1,h.2])
  rw [bc W p q hpq]
  have h9:ez W heq (p•1+q•cMk W.toAffine Y) =
    pAe x p+pAe x q*y:=by
   simp only [aSd,map_add,map_mul,map_one,evalCoordHom_poly,evalCoordHom_Y,mul_one]
  rw [h9]
  have hy_ne:y≠0:=fun h0=>by rw [h0,gd,dif_pos rfl] at hy; omega
  have hc:-(2*(e:ℤ))<0:=by omega
  by_cases hp0:p=0
  ·
   have hq0:q≠0:=hpq.resolve_left (not_not.mpr hp0);have hq:=dh W hc hx hq0;simp only [hp0,if_true,if_neg hq0,map_zero,zero_add]
   rw [max_eq_right (by omega:(0:ℤ)≤2*q.natDegree+3),fp W hq.1 hy_ne,hq.2,hy]; ring
  ·
   by_cases hq0:q=0
   ·
    have hp:=dh W hc hx hp0;simp only [if_neg hp0,hq0,if_true,map_zero,zero_mul,add_zero]
    rw [max_eq_left (by omega:(0:ℤ)≤2*p.natDegree),hp.2]; ring
   ·
    have hp:=dh W hc hx hp0;have hq:=dh W hc hx hq0;have h5:pAe x q*y≠0:=mul_ne_zero hq.1 hy_ne
    have h2:gd (W:=W) (pAe x q*y) =
      -(e:ℤ)*(2*(q.natDegree:ℤ)+3):=by
     rw [fp W hq.1 hy_ne,hq.2,hy]; ring
    have h6:gd (W:=W) (pAe x p) =
      -(e:ℤ)*(2*(p.natDegree:ℤ)):=by rw [hp.2]; ring
    have h3:gd (W:=W) (pAe x p) ≠
      gd (W:=W) (pAe x q*y):=by
     rw [h6,h2]
     intro h; have h1:(2*p.natDegree:ℤ)=2*q.natDegree+3 :=
      mul_left_cancel₀ (by omega:-(e:ℤ)≠0) h
     omega
    have h4:∀ u v:fz W,u≠0→v≠0→gd (W:=W) u<gd (W:=W) v →
      gd (W:=W) (u+v)=gd (W:=W) u:=by
     intro u v hu hv hlt
     have huv:u+v≠0:=by
      intro hz
      have hneg:v=-u:=eq_neg_of_add_eq_zero_right hz
      have:gd (W:=W) v=gd (W:=W) u:=by
       rw [hneg,neg_eq_neg_one_mul,fp W (by norm_num) hu,d3 W,zero_add]
      omega
     have hge:=c4 W hu hv huv;rw [min_eq_left hlt.le] at hge
     have hle:gd (W:=W) (u+v)≤gd (W:=W) u:=by
      by_contra hgt; push Not at hgt
      have hsub:=c4 W huv (neg_ne_zero.mpr hv) (by simpa [add_neg_cancel_right] using hu)
      have hneg_ord:gd (W:=W) (-v)=gd (W:=W) v:=by
       rw [neg_eq_neg_one_mul,fp W (by norm_num) hv,d3 W,zero_add]
      rw [add_neg_cancel_right,hneg_ord] at hsub
      have:=lt_min hgt hlt; omega
     omega
    simp only [if_neg hp0,if_neg hq0]
    rcases lt_or_gt_of_ne h3 with hlt|hgt
    ·
     rw [h4 _ _ hp.1 h5 hlt,h6]
     have hmax:2*(q.natDegree:ℤ)+3≤2*p.natDegree:=by
      rw [h6,h2] at hlt; nlinarith
     rw [max_eq_left hmax]; ring
    ·
     rw [add_comm,h4 _ _ h5 hp.1 hgt,h2]
     have hmax:2*(p.natDegree:ℤ)≤2*q.natDegree+3:=by
      rw [h6,h2] at hgt; nlinarith
     rw [max_eq_right hmax]; ring
 obtain ⟨a,b,hb,rfl⟩:=dSj (A:=fw W) f
 have hb0:=nonZeroDivisors.ne_zero hb
 have ha0:a≠0:=fun h0=>hf (by simp [h0])
 have hai:aMp (fw W) (fz W) a≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero ha0)
 have hbi:aMp (fw W) (fz W) b≠0 :=
  map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) hb
 rw [map_div₀]
 have hpa:fc W heq hnc (aMp (fw W) (fz W) a)=ez W heq a :=
  IsFractionRing.lift_algebraMap (bh W heq hnc) a
 have hpb:fc W heq hnc (aMp (fw W) (fz W) b)=ez W heq b :=
  IsFractionRing.lift_algebraMap (bh W heq hnc) b
 rw [hpa,hpb]
 have h7:ez W heq a≠0:=by
  simpa [map_zero] using (bh W heq hnc).ne ha0
 have h8:ez W heq b≠0:=by
  simpa [map_zero] using (bh W heq hnc).ne hb0
 rw [show gd (W:=W) (ez W heq a/ez W heq b) =
   gd (W:=W) (ez W heq a)-gd (W:=W) (ez W heq b) from
   f4 W .zero h7 h8,
  hcoord a ha0,hcoord b hb0,fo W ha0 hb0]
 ring
end HeliumLT.Weil
end S_Part3a_Pullback
section S_Part3b_Endomorphisms
namespace HeliumLT.Weil
open Polynomial IsDedekindDomain HeliumLT.CurveDiv HeliumLT.LocalRed
open scoped Polynomial.Bivariate WithZero nonZeroDivisors
variable {F:Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
lemma d4 (W:WCr F):gd (W:=W) 0=0:=dif_pos rfl
lemma ay (W:WCr F) [W.IsElliptic]
  {x y:fz W} (hx:gd (W:=W) x<0):fs (F:=F) x y:=by
 rintro ⟨x₀,_,rfl,_⟩
 by_cases hx0:x₀=0
 · subst hx0; rw [map_zero,d4] at hx; omega
 · have h2:=fa W .zero hx0; rw [gj] at h2; omega
lemma aq (W:WCr F) [W.IsElliptic]
  {f:fz W} (hf:f≠0) :
  gf (W:=W) f=WithZero.coe (mOa (-gd (W:=W) f)):=by
 change (if f=0 then 0 else WithZero.coe (mOa (-gd W f)))=_;rw [if_neg hf]
lemma ad (W:WCr F) [W.IsElliptic]
  {f:fz W} (hf:f≠0) :
  gd (W:=W) f<0↔1<gf (W:=W) f:=by
 rw [aq W hf];change gd (W:=W) f<0↔(WithZero.coe (1:Multiplicative ℤ))<_;rw [wLt,← ofAdd_zero,Multiplicative.ofAdd_lt]; omega
lemma al (W:WCr F) [W.IsElliptic]
  {f:fz W} (hf:f≠0) :
  0<gd (W:=W) f↔gf (W:=W) f<1:=by
 rw [aq W hf];change 0<gd (W:=W) f↔_<(WithZero.coe (1:Multiplicative ℤ));rw [wLt,← ofAdd_zero,Multiplicative.ofAdd_lt]; omega
lemma a9 (W:WCr F) [W.IsElliptic]
  {f:fz W} (hf:f≠0) (e:ℤ) :
  gd (W:=W) f=e ↔
   gf (W:=W) f=WithZero.coe (mOa (-e)):=by
 rw [aq W hf,WithZero.coe_inj,mOa.injective.eq_iff]; omega
lemma b4 (W:WCr F) [W.IsElliptic] :
  HeliumLT.FormalGroup.IsIntegralVal (gf (W:=W)) (W.baseChange (fz W)) :=
 {
  a₁:=cc W W.a₁
  a₂:=cc W W.a₂
  a₃:=cc W W.a₃
  a₄:=cc W W.a₄
  a₆:=cc W W.a₆ }
lemma bs (W:WCr F) [W.IsElliptic] :
  HeliumLT.FormalGroup.InFormal (gf (W:=W)) (W.baseChange (fz W)) (gk W):=by
 change 1<gf (W:=W) (gl W)
 have hne:gl W≠0:=fun h0=>by
  have:=fd W; rw [h0,d4] at this; omega
 exact (ad W hne).mp (by rw [fd]; omega)
lemma ar (W:WCr F) [W.IsElliptic]
  {x y:fz W} (h:(W.baseChange (fz W)).toAffine.Nonsingular x y)
  (hx:1<gf (W:=W) x) {e:ℕ}
  (ht:gd (W:=W) (-x/y)=(e:ℤ)) :
  gd (W:=W) x=-(2*(e:ℤ))∧gd (W:=W) y=-(3*(e:ℤ)):=by
 have hI:=b4 W
 have hx_ne:x≠0:=fun h0=>by rw [h0,map_zero] at hx; exact not_lt.mpr zero_le hx
 have hy_ne:y≠0:=HeliumLT.FormalGroup.formal_y_ne_zero hI h.1 hx
 have hsq:gf (W:=W) y^2=gf (W:=W) x^3 :=
  HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube hI h.1 hx
 have h2:2*gd (W:=W) y=3*gd (W:=W) x:=by
  have h1:gf (W:=W) (y^2)=gf (W:=W) (x^3):=by simpa [map_pow] using hsq
  rw [aq W (pow_ne_zero 2 hy_ne),aq W (pow_ne_zero 3 hx_ne),WithZero.coe_inj,mOa.injective.eq_iff,show gd (W:=W) (y^2)=2*gd (W:=W) y from f5 W .zero hy_ne 2,show gd (W:=W) (x^3)=3*gd (W:=W) x from f5 W .zero hx_ne 3] at h1;omega
 have ht_ord:gd (W:=W) x-gd (W:=W) y=(e:ℤ):=by
  have hneg:gd (W:=W) (-x)=gd (W:=W) x:=by
   rw [neg_eq_neg_one_mul,fp W (by norm_num) hx_ne,d3 W,zero_add]
  rw [show gd (W:=W) (-x/y)=gd (W:=W) (-x)-gd (W:=W) y from
   f4 W .zero (neg_ne_zero.mpr hx_ne) hy_ne,hneg] at ht
  exact ht
 exact ⟨by omega,by omega⟩
lemma ft (W:WCr F) [W.IsElliptic] {f:fz W} (hf:f≠0) :
  gd (W:=W) (-f)=gd (W:=W) f:=by
 rw [neg_eq_neg_one_mul,fp W (by norm_num) hf,d3 W,zero_add]
lemma cu (W:WCr F) [W.IsElliptic] {u v:fz W}
  (hu:u≠0) (hv:v≠0) (hlt:gd (W:=W) u<gd (W:=W) v) :
  u+v≠0∧gd (W:=W) (u+v)=gd (W:=W) u:=by
 have huv:u+v≠0:=fun hz=>by
  have:gd (W:=W) v=gd (W:=W) u:=by
   rw [eq_neg_of_add_eq_zero_right hz,ft W hu]
  omega
 have hge:=c4 W hu hv huv;rw [min_eq_left hlt.le] at hge
 have hle:gd (W:=W) (u+v)≤gd (W:=W) u:=by
  by_contra hgt; push Not at hgt
  have hsub:=c4 W huv (neg_ne_zero.mpr hv) (by simpa [add_neg_cancel_right] using hu)
  rw [add_neg_cancel_right,ft W hv] at hsub
  have:=lt_min hgt hlt; omega
 exact ⟨huv,by omega⟩
noncomputable def gb (W:WCr F) [W.IsElliptic] :
  W.toAffine.Point →+ (W.baseChange (fz W)).toAffine.Point :=
 pMp (W':=W.toAffine) (Algebra.ofId F (fz W))
private lemma ec (W:WCr F) [W.IsElliptic] (x₀:F) :
  gl W≠aMp F (fz W) x₀:=fun h=>by
 have h1:=fd W; rw [h] at h1
 by_cases hx0:x₀=0
 · subst hx0; rw [map_zero,d4] at h1; omega
 ·
  have h2:gd (W:=W) (aMp F (fz W) x₀)=0:=fa W .zero hx0;omega
lemma bi (W:WCr F) [W.IsElliptic]
  {x₀ y₀:F} (h₀:W.toAffine.Nonsingular x₀ y₀) :
  let WF:=W.baseChange (fz W);let xQ:=aMp F (fz W) x₀;let yQ:=aMp F (fz W) y₀;let hx_ne:gl W≠xQ:=ec W x₀;let l:=WF.toAffine.slope (gl W) xQ (gm W) yQ;let x₁:=WF.toAffine.addX (gl W) xQ l;let y₁:=WF.toAffine.addY (gl W) xQ (gm W) l
  ∃ h₁:WF.toAffine.Nonsingular x₁ y₁,
   gk W+gb W (.some x₀ y₀ h₀)=.some x₁ y₁ h₁:=by
 intro WF xQ yQ hx_ne l x₁ y₁
 haveI:WF.IsElliptic :=
  ⟨by
   rw [show WF=W.baseChange (fz W) from rfl,wBc,WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map _⟩
 haveI:WF.toAffine.IsElliptic:=inferInstanceAs WF.IsElliptic
 have hQ_ns:WF.toAffine.Nonsingular xQ yQ:=by
  apply eNs.mp
  rw [eIf];have h:=congrArg (aMp F (fz W)) ((eIf x₀ y₀).mp h₀.1);simpa [map_add,map_mul,map_pow,WF,wBc,WeierstrassCurve.toAffine] using h
 have hxy:¬ (gl W=xQ∧gm W=WF.toAffine.negY xQ yQ):=fun h=>hx_ne h.1
 exact ⟨WF.toAffine.nonsingular_add (dx W) hQ_ns hxy,
  WPt.add_some hxy⟩
set_option maxHeartbeats 800000 in
lemma dz (W:WCr F) [W.IsElliptic] (Q:W.toAffine.Point) :
  ∃ (f:fz W →ₐ[F] fz W),
   match gk W+gb W Q with
   | .zero=>False
   | .some x y _=>f (gl W)=x∧f (gm W)=y:=by
 cases Q with
 | zero =>
  refine ⟨AlgHom.id F (fz W),?_⟩
  change match gk W+gb W 0 with
   | .zero=>False
   | .some x y _=>AlgHom.id F (fz W) (gl W)=x∧AlgHom.id F (fz W) (gm W)=y
  rw [map_zero,add_zero]; exact ⟨rfl,rfl⟩
 | some x₀ y₀ h₀ =>
  obtain ⟨h₁,heq⟩:=bi W h₀
  rw [heq];let WF:=W.baseChange (fz W);let xQ:=aMp F (fz W) x₀;let yQ:=aMp F (fz W) y₀;have hx_ne:gl W≠xQ:=ec W x₀;let l:=WF.toAffine.slope (gl W) xQ (gm W) yQ;let x₁:=WF.toAffine.addX (gl W) xQ l;let y₁:=WF.toAffine.addY (gl W) xQ (gm W) l;have hI:=b4 W;have hxQ_le:gf (W:=W) xQ≤1:=cc W x₀;have hyQ_le:gf (W:=W) yQ≤1:=cc W y₀;have hxG_gt:1<gf (W:=W) (gl W):=bs W
  have hrx_id:(x₁-xQ)*(gl W-xQ)^2 =
    (WF.a₁*xQ*yQ-WF.a₂*xQ^2+WF.a₆-2*xQ^3+yQ^2) +
    gl W*(-WF.a₁*yQ+2*WF.a₂*xQ+WF.a₄+3*xQ^2) +
    gm W*(-(2*yQ+WF.a₁*xQ+WF.a₃)):=by
   have hE:=(eIf (gl W) (gm W)).mp (dx W).1
   have hl_eq:l=(gm W-yQ)/(gl W-xQ) :=
    WF.toAffine.slope_of_X_ne (y₁:=gm W) (y₂:=yQ) hx_ne
   dsimp only [x₁,aXX];rw [hl_eq]; field_simp [sub_ne_zero.mpr hx_ne]; linear_combination hE
  have hnc:fs (F:=F) x₁ y₁:=by
   have hx1_ne:x₁≠xQ:=fun h0=>by
    have h5:aMp F (fz W) (W.a₁*x₀*y₀-W.a₂*x₀^2+W.a₆-2*x₀^3+y₀^2) +
      aMp F (fz W) (-W.a₁*y₀+2*W.a₂*x₀+W.a₄+3*x₀^2)*gl W +
      aMp F (fz W) (-(2*y₀+W.a₁*x₀+W.a₃))*gm W=0:=by
     have h:=hrx_id; rw [h0,sub_self,zero_mul] at h;have h:=h.symm
     have h2:(WF.a₁*xQ*yQ-WF.a₂*xQ^2+WF.a₆-2*xQ^3+yQ^2) +
       (-WF.a₁*yQ+2*WF.a₂*xQ+WF.a₄+3*xQ^2)*gl W +
       (-(2*yQ+WF.a₁*xQ+WF.a₃))*gm W =
       aMp F (fz W) (W.a₁*x₀*y₀-W.a₂*x₀^2+W.a₆-2*x₀^3+y₀^2) +
       aMp F (fz W) (-W.a₁*y₀+2*W.a₂*x₀+W.a₄+3*x₀^2)*gl W +
       aMp F (fz W) (-(2*y₀+W.a₁*x₀+W.a₃))*gm W:=by
      simp only [WF,xQ,yQ,wBc,WeierstrassCurve.toAffine,ma1,ma2,ma3,ma4,ma6,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
     rw [← h2]; linear_combination h
    set C₀:=W.a₁*x₀*y₀-W.a₂*x₀^2+W.a₆-2*x₀^3+y₀^2;set B₀:=-W.a₁*y₀+2*W.a₂*x₀+W.a₄+3*x₀^2;set D₀:=-(2*y₀+W.a₁*x₀+W.a₃)
    have hrel:(C C₀+C B₀*X)•(WCR.basis W.toAffine 0) +
      (C D₀)•(WCR.basis W.toAffine 1)=0:=by
     rw [show (WCR.basis W.toAffine) 0=(1:fw W) by
       rw [WCR.basis_apply]; simp,
      show (WCR.basis W.toAffine) 1 =
       cMk W.toAffine Y by
       rw [WCR.basis_apply]; simp]
     apply fIj (fw W) (fz W)
     simp only [aSd,map_add,map_mul,map_zero,map_one,mul_one]
     change aMp F (fz W) C₀+aMp F (fz W) B₀*gl W +
       aMp F (fz W) D₀*gm W=0
     simpa [C₀,B₀,D₀,WF,xQ,yQ,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat] using h5
    have hrepr:=congrArg (fun z=>(WCR.basis W.toAffine).repr z) hrel
    have hD0:D₀=0:=by
     have h1:=congrArg (fun f=>(f 1).coeff 0) hrepr
     rw [map_add,map_smul,map_smul,Module.Basis.repr_self,Module.Basis.repr_self,show (WCR.basis W.toAffine).repr 0=0 from map_zero _] at h1;simpa [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply] using h1
    have hB0:B₀=0:=by
     have h0':=congrArg (fun f=>(f 0).coeff 1) hrepr
     rw [map_add,map_smul,map_smul,Module.Basis.repr_self,Module.Basis.repr_self,show (WCR.basis W.toAffine).repr 0=0 from map_zero _] at h0';simpa [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.single_apply] using h0'
    rcases (WeierstrassCurve.Affine.nonsingular_iff' .. |>.mp h₀).2 with hB|hD
    ·
     apply hB; simp only [B₀] at hB0
     dsimp only [WeierstrassCurve.toAffine] at *
     linear_combination -hB0
    · apply hD; simp only [D₀] at hD0; linear_combination -hD0
   have h3:gf (W:=W) (x₁-xQ)<1:=by
    have hdx:gf (W:=W) (gl W-xQ)=gf (W:=W) (gl W):=by
     rw [show gl W-xQ=gl W+(-xQ) by ring,(gf W).map_add_of_distinct_val (by
       rw [(gf W).map_neg]; exact (lt_of_le_of_lt hxQ_le hxG_gt).ne'),
      (gf W).map_neg,max_eq_left (lt_of_le_of_lt hxQ_le hxG_gt).le]
    have hxpos:0<gf (W:=W) (gl W):=lt_trans zero_lt_one hxG_gt
    have hx1_lt2:gf (W:=W) (gl W)<gf (W:=W) (gl W)^2:=by
     rw [sq]; simpa using mul_lt_mul_of_pos_left hxG_gt hxpos
    have hy_lt2:gf (W:=W) (gm W)<gf (W:=W) (gl W)^2:=by
     have hsq:=HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube hI (dx W).1 hxG_gt
     have hlt:gf (W:=W) (gl W)^3<gf (W:=W) (gl W)^4:=by
      rw [pow_succ (gf (W:=W) (gl W)) 3];simpa using mul_lt_mul_of_pos_left hxG_gt (pow_pos hxpos 3)
     by_contra hge; push Not at hge
     have:gf (W:=W) (gl W)^4≤gf (W:=W) (gm W)^2:=by
      simpa [← pow_mul] using pow_le_pow_left' hge 2
     exact not_lt.mpr (this.trans hsq.le) hlt
    have hrx_lt:gf (W:=W) ((x₁-xQ)*(gl W-xQ)^2) <
      gf (W:=W) (gl W)^2:=by
     rw [hrx_id]
     have hC_le:gf (W:=W) (WF.a₁*xQ*yQ-WF.a₂*xQ^2+WF.a₆-2*xQ^3+yQ^2)≤1:=by
      have h:=cc W (W.a₁*x₀*y₀-W.a₂*x₀^2+W.a₆-2*x₀^3+y₀^2)
      rw [show WF.a₁*xQ*yQ-WF.a₂*xQ^2+WF.a₆-2*xQ^3+yQ^2 =
       aMp F (fz W) (W.a₁*x₀*y₀-W.a₂*x₀^2+W.a₆-2*x₀^3+y₀^2) by
       simp [WF,xQ,yQ,map_add,map_sub,map_mul,map_pow,map_ofNat]]
      exact h
     have hB_le:gf (W:=W) (-WF.a₁*yQ+2*WF.a₂*xQ+WF.a₄+3*xQ^2)≤1:=by
      have h:=cc W (-W.a₁*y₀+2*W.a₂*x₀+W.a₄+3*x₀^2)
      rw [show -WF.a₁*yQ+2*WF.a₂*xQ+WF.a₄+3*xQ^2 =
       aMp F (fz W) (-W.a₁*y₀+2*W.a₂*x₀+W.a₄+3*x₀^2) by
       simp [WF,xQ,yQ,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]]
      exact h
     have h4:gf (W:=W) (-(2*yQ+WF.a₁*xQ+WF.a₃))≤1:=by
      have h:=cc W (-(2*y₀+W.a₁*x₀+W.a₃))
      rw [show -(2*yQ+WF.a₁*xQ+WF.a₃) =
       aMp F (fz W) (-(2*y₀+W.a₁*x₀+W.a₃)) by
       simp [WF,xQ,yQ,map_add,map_mul,map_neg,map_ofNat]]
      exact h
     refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_ ?_)
     ·
      refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt (lt_of_le_of_lt hC_le (lt_trans hxG_gt hx1_lt2)) ?_)
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hB_le zero_le) (by simpa using hx1_lt2)
     · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 zero_le) (by simpa using hy_lt2)
    rw [map_mul,map_pow,hdx] at hrx_lt;have hx2_pos:0<gf (W:=W) (gl W)^2:=pow_pos hxpos 2
    have hdiv_lt:(gf (W:=W) (x₁-xQ)*gf (W:=W) (gl W)^2) /
      gf (W:=W) (gl W)^2<1 :=
     (div_lt_one₀ hx2_pos).mpr hrx_lt
    rwa [mul_div_cancel_right₀ _ hx2_pos.ne'] at hdiv_lt
   rintro ⟨c,_,hc,_⟩
   have hdiff:x₁-xQ=aMp F (fz W) (c-x₀):=by rw [hc,map_sub]
   have hne0:c-x₀≠0:=fun h0=>hx1_ne (by rw [hc,sub_eq_zero.mp h0])
   have hv1:gf (W:=W) (x₁-xQ)=1:=by
    rw [hdiff,aq W (by simpa [map_zero] using (aMp F (fz W)).injective.ne hne0),show gd (W:=W) (aMp F (fz W) (c-x₀))=0 from fa W .zero hne0]; simp
   exact not_lt.mpr hv1.ge h3
  exact ⟨fc W h₁.1 hnc,df W h₁.1 hnc,dg W h₁.1 hnc⟩
noncomputable def f8 (W:WCr F) [W.IsElliptic] (Q:W.toAffine.Point) :
 fz W →ₐ[F] fz W:=(dz W Q).choose
lemma ed (W:WCr F) [W.IsElliptic] (Q:W.toAffine.Point) :
  match gk W+gb W Q with
  | .zero=>False
  | .some x y _=>f8 W Q (gl W)=x∧f8 W Q (gm W)=y :=
 (dz W Q).choose_spec
lemma ee (W:WCr F) [W.IsElliptic] :
  f8 W 0=AlgHom.id F (fz W):=by
 have hs:=ed W 0; rw [map_zero,add_zero] at hs;exact dy W hs.1 hs.2
lemma ef (W:WCr F) [W.IsElliptic] (Q₁ Q₂:W.toAffine.Point) :
  (f8 W Q₁).comp (f8 W Q₂)=f8 W (Q₁+Q₂):=by
 have h1:=ed W Q₁;have h2:=ed W Q₂;have h12:=ed W (Q₁+Q₂)
 have hmap:pMp (W':=W.toAffine) (f8 W Q₁)
   (gk W+gb W Q₂)=gk W+gb W (Q₁+Q₂):=by
  rw [map_add]
  have hg:pMp (W':=W.toAffine) (f8 W Q₁) (gk W) =
    gk W+gb W Q₁:=by
   cases hp:gk W+gb W Q₁ with
   | zero=>rw [hp] at h1; exact False.elim h1
   | some x y h =>
    rw [hp] at h1
    change pSm (f8 W Q₁ (gl W))
     (f8 W Q₁ (gm W)) _=.some x y h
    congr 1 <;> [exact h1.1; exact h1.2]
  have hq:pMp (W':=W.toAffine) (f8 W Q₁) (gb W Q₂) =
    gb W Q₂:=by
   cases Q₂ with
   | zero=>exact map_zero _
   | some x₂ y₂ h₂ =>
    change pSm (f8 W Q₁ (aMp F (fz W) x₂))
     (f8 W Q₁ (aMp F (fz W) y₂)) _ =
     .some (aMp F (fz W) x₂) (aMp F (fz W) y₂) _
    congr 1 <;> exact (f8 W Q₁).commutes _
  rw [hg,hq,add_assoc,map_add]
 cases hp2:gk W+gb W Q₂ with
 | zero=>rw [hp2] at h2; exact False.elim h2
 | some x₂ y₂ h₂ =>
  rw [hp2] at h2 hmap
  cases hp12:gk W+gb W (Q₁+Q₂) with
  | zero=>rw [hp12] at h12; exact False.elim h12
  | some x₁₂ y₁₂ h₁₂ =>
   rw [hp12] at h12 hmap
   have hxy:f8 W Q₁ x₂=x₁₂∧f8 W Q₁ y₂=y₁₂:=by
    change pSm (f8 W Q₁ x₂) (f8 W Q₁ y₂) _ =
     .some x₁₂ y₁₂ h₁₂ at hmap
    injection hmap with hx hy; exact ⟨hx,hy⟩
   exact dy W (by simp [h2.1,h12.1,hxy.1]) (by simp [h2.2,h12.2,hxy.2])
noncomputable def fu (W:WCr F) [W.IsElliptic] (Q:W.toAffine.Point) :
  fz W ≃ₐ[F] fz W :=
 AlgEquiv.ofAlgHom (f8 W Q) (f8 W (-Q))
  (by rw [ef,add_neg_cancel,ee])
  (by rw [ef,neg_add_cancel,ee])
lemma d5 (W:WCr F) [W.IsElliptic] (Q₁ Q₂:W.toAffine.Point)
  (f:fz W):fu W (Q₁+Q₂) f=fu W Q₁ (fu W Q₂ f):=by
 change f8 W (Q₁+Q₂) f=(f8 W Q₁).comp (f8 W Q₂) f; rw [ef]
lemma d0 (W:WCr F) [W.IsElliptic] (f:fz W) :
  fu W 0 f=f:=by
 change f8 W 0 f=f; rw [ee]; rfl
lemma bj (W:WCr F) [W.IsElliptic]
  {x y:F} (h:W.toAffine.Nonsingular x y) (z:fz W) :
  let v:=e8 W h;let A:=lAt v.asIdeal
  haveI:DVR A :=
   lDV (fw W) v.ne_bot A
  haveI:IsFractionRing A (fz W) :=
   iFR v.asIdeal.primeCompl A (fz W)
  gg A (fz W) z=v.valuation (fz W) z:=by
 intro v A
 haveI:DVR A :=
  lDV (fw W) v.ne_bot A
 haveI:IsFractionRing A (fz W) :=
  iFR v.asIdeal.primeCompl A (fz W)
 have hR:∀ r:fw W,
   gg A (fz W) (aMp (fw W) (fz W) r) =
    v.valuation (fz W) (aMp (fw W) (fz W) r):=by
  intro r
  by_cases hr0:r=0
  · simp [hr0]
  ·
   have hA_eq:aMp (fw W) (fz W) r =
     aMp A (fz W) (aMp (fw W) A r) :=
    sAp (fw W) A (fz W) r
   have h3:aMp (fw W) A r≠0:=by
    simpa [map_zero] using (IsLocalization.injective A v.asIdeal.primeCompl_le_nonZeroDivisors).ne hr0
   obtain ⟨ϖ,hϖ⟩:=eIr A
   obtain ⟨n,u,hu_eq⟩:=eUm h3 hϖ
   have hval_u:gg A (fz W) (aMp A (fz W) u)=1 :=
    le_antisymm ((c7 _).mpr ⟨u,rfl⟩) (not_lt.mp fun hlt =>
     (mId.isMaximal A).ne_top
      (iEt _ ((bq _).mp hlt) u.isUnit))
   have hval_ϖ:gg A (fz W) (aMp A (fz W) ϖ) =
     mOa (-1:ℤ):=by
    let w:H1s A :=
     ⟨mId A,(mId.isMaximal A).isPrime,
      ce A⟩
    change w.valuation (fz W) (aMp A (fz W) ϖ)=_;rw [vOA]
    exact w.intValuation_singleton hϖ.ne_zero
     ((iIu ϖ).mp hϖ)
   have hlhs:gg A (fz W) (aMp (fw W) (fz W) r) =
     WithZero.coe (mOa (-(n:ℤ))):=by
    rw [hA_eq,hu_eq,map_mul,map_pow,map_mul,map_pow,hval_u,one_mul,hval_ϖ,← WithZero.coe_pow,← ofAdd_nsmul]; simp
   have hv_ϖ:∀ {k:ℕ},aMp (fw W) A r ∈ (mId A)^k↔k≤n:=by
    intro k
    rw [(iIu ϖ).mp hϖ,Ideal.span_singleton_pow,iMs,hu_eq]
    constructor
    ·
     rintro ⟨c,hc⟩
     by_contra hlt; push Not at hlt
     have h1:(1:A)=ϖ^(k-n)*(c*↑u⁻¹):=by
      have hpow:ϖ^k=ϖ^n*ϖ^(k-n):=by rw [← pow_add,Nat.add_sub_cancel' hlt.le]
      rw [hpow] at hc
      have hc':(u:A)=ϖ^(k-n)*c :=
       mul_left_cancel₀ (pow_ne_zero n hϖ.ne_zero) (by rw [mul_comm (ϖ^n) (u:A),hc,mul_assoc])
      calc
       (1:A)=(u:A)*↑u⁻¹:=(Units.mul_inv u).symm
       _ = ϖ^(k-n)*(c*↑u⁻¹):=by rw [hc',mul_assoc]
     have hpos:0<k-n:=by omega
     have hmul1:ϖ*(ϖ^(k-n - 1)*(c*↑u⁻¹))=1:=by
      rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel hpos,← h1]
     exact hϖ.not_isUnit (IsUnit.of_mul_eq_one _ hmul1)
    ·
     intro hle
     refine ⟨(u:A)*ϖ^(n-k),?_⟩
     calc
      (u:A)*ϖ^n=ϖ^n*(u:A):=mul_comm _ _
      _ = (ϖ^k*ϖ^(n-k))*(u:A):=by rw [← pow_add,Nat.add_sub_cancel' hle]
      _ = ϖ^k*((u:A)*ϖ^(n-k)):=by ring
   have h0:∀ k:ℕ,v.asIdeal^k∣iSp {r}↔k≤n:=fun k=>by
    rw [Ideal.dvd_iff_le,← hv_ϖ]
    constructor
    ·
     intro hle
     rw [← mEm v.asIdeal A,← Ideal.map_pow];exact Ideal.mem_map_of_mem _ (hle (iSs (sMs r)))
    ·
     intro hm
     rw [← mEm v.asIdeal A,← Ideal.map_pow] at hm
     obtain ⟨⟨⟨w,hw⟩,⟨s,hs⟩⟩,hsw⟩ :=
      (IsLocalization.mem_map_algebraMap_iff v.asIdeal.primeCompl A).mp hm
     have hsr:s*r=w:=IsLocalization.injective A v.asIdeal.primeCompl_le_nonZeroDivisors
      (by rw [map_mul,mul_comm]; exact hsw)
     have h4:v.asIdeal^k ⊔ iSp {s}=⊤:=Ideal.pow_sup_eq_top (by
      by_contra hne_top
      have hv_max:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
      exact hs (((hv_max.eq_of_le hne_top le_sup_left) ▸ le_sup_right)
       (iSs (sMs s))))
     obtain ⟨a,ha,y,hy,hay⟩:=Submodule.mem_sup.mp (h4 ▸ Submodule.mem_top:(1:fw W) ∈ _)
     obtain ⟨b,rfl⟩:=iMs.mp hy
     rw [Ideal.span_le,Set.singleton_subset_iff]
     have:r=a*r+b*w:=by
      calc
       r=1*r:=(one_mul r).symm
       _ = (a+s*b)*r:=by rw [hay]
       _ = a*r+b*(s*r):=by ring
       _ = a*r+b*w:=by rw [hsr]
     rw [this];exact (v.asIdeal^k).add_mem (Ideal.mul_mem_right r _ ha) (Ideal.mul_mem_left _ b hw)
   have hle_val:v.intValuation r≤WithZero.exp (-(n:ℤ)) :=
    (v.intValuation_le_pow_iff_dvd r n).mpr ((h0 n).mpr le_rfl)
   have h2:¬ v.intValuation r≤WithZero.exp (-((n+1:ℕ):ℤ)) :=
    fun h=>by have:=(h0 (n+1)).mp ((v.intValuation_le_pow_iff_dvd r (n+1)).mp h); omega
   rw [hlhs,vOA];rw [v.intValuation_if_neg hr0] at hle_val h2 ⊢;rw [WithZero.exp_le_exp] at hle_val h2
   have h5:(Associates.mk v.asIdeal).count (Associates.mk (iSp {r})).factors=n:=by omega
   rw [h5]; rfl
 obtain ⟨a,b,hb,rfl⟩:=dSj (A:=fw W) z
 rw [map_div₀,map_div₀,hR a,hR b]
lemma az (W:WCr F) [W.IsElliptic]
  {x₀ y₀:F} (h₀:W.toAffine.Nonsingular x₀ y₀) {u:fw W} (hu:u≠0)
  (hgen:mId (lAt (e8 W h₀).asIdeal) =
   iSp {aMp (fw W) (lAt (e8 W h₀).asIdeal) u}) :
  f6 W h₀ (aMp (fw W) (fz W) u)=1:=by
 let A:=lAt (e8 W h₀).asIdeal
 haveI:DVR A :=
  lDV (fw W)
   (e8 W h₀).ne_bot A
 haveI:IsFractionRing A (fz W) :=
  iFR
   (e8 W h₀).asIdeal.primeCompl A (fz W)
 have h0:aMp (fw W) A u≠0:=by
  simpa [map_zero] using (IsLocalization.injective A (e8 W h₀).asIdeal.primeCompl_le_nonZeroDivisors).ne hu
 have h1:Irreducible (aMp (fw W) A u) :=
  (iIu _).mpr hgen
 let w:H1s A :=
  ⟨mId A,(mId.isMaximal A).isPrime,
   ce A⟩
 have hval:(e8 W h₀).valuation (fz W) (aMp (fw W) (fz W) u) =
   WithZero.coe (mOa (-1:ℤ)):=by
  rw [← bj W h₀,sAp (fw W) A (fz W) u];change w.valuation (fz W) (aMp A (fz W) (aMp (fw W) A u))=_;rw [vOA];exact w.intValuation_singleton h1.ne_zero hgen
 have hne:(e8 W h₀).valuation (fz W) (aMp (fw W) (fz W) u)≠0:=by
  rw [hval]; exact WithZero.coe_ne_zero
 rw [f6,dif_neg hne]
 have hu1:wUz hne=mOa (-1:ℤ) :=
  wCi (by rw [wCu,hval])
 rw [hu1]; simp
set_option maxHeartbeats 800000 in
lemma c9 (W:WCr F) [W.IsElliptic]
  (Q:W.toAffine.Point) {f:fz W} (hf:f≠0) :
  gd (W:=W) (fu W Q f)=gj W Q f:=by
 cases Q with
 | zero =>
  change gd (W:=W) (fu W 0 f)=gj W 0 f;rw [d0]; rfl
 | some x₀ y₀ h₀ =>
  obtain ⟨h₁,heq⟩:=bi W h₀
  have hs:=ed W (.some x₀ y₀ h₀); rw [heq] at hs;let WF:=W.baseChange (fz W);let xQ:=aMp F (fz W) x₀;let yQ:=aMp F (fz W) y₀;have hx_ne:gl W≠xQ:=ec W x₀;let l:=WF.toAffine.slope (gl W) xQ (gm W) yQ;let x₁:=WF.toAffine.addX (gl W) xQ l;let y₁:=WF.toAffine.addY (gl W) xQ (gm W) l;set C₀:=W.a₁*x₀*y₀-W.a₂*x₀^2+W.a₆-2*x₀^3+y₀^2;set B₀:=-W.a₁*y₀+2*W.a₂*x₀+W.a₄+3*x₀^2;set D₀:=2*y₀+W.a₁*x₀+W.a₃
  have hrx_id:(x₁-xQ)*(gl W-xQ)^2 =
    aMp F (fz W) C₀+aMp F (fz W) B₀*gl W +
    aMp F (fz W) (-D₀)*gm W:=by
   have hE:=(eIf (gl W) (gm W)).mp (dx W).1
   have hl_eq:l=(gm W-yQ)/(gl W-xQ) :=
    WF.toAffine.slope_of_X_ne (y₁:=gm W) (y₂:=yQ) hx_ne
   dsimp only [x₁,aXX];rw [hl_eq]; field_simp [sub_ne_zero.mpr hx_ne];simp only [C₀,B₀,D₀,WF,xQ,yQ,wBc,WeierstrassCurve.toAffine,ma1,ma2,ma3,ma4,ma6,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat] at hE ⊢
   linear_combination hE
  have hd:gd (W:=W) (gl W-xQ)=-2:=by
   by_cases hx0:x₀=0
   · subst hx0; simpa [xQ] using fd W
   ·
    have hxG_ne:gl W≠0:=fun h0=>by have:=fd W; rw [h0,d4] at this; omega
    have hp:aMp F (fz W) x₀≠0:=by simpa [map_zero] using (aMp F (fz W)).injective.ne hx0
    have h:=cu W hxG_ne (neg_ne_zero.mpr hp)
     (by rw [fd,ft W hp,show gd (W:=W) (aMp F (fz W) x₀)=0 from fa W .zero hx0]; omega)
    have h2:=h.2; rw [fd] at h2; rw [sub_eq_add_neg]; exact h2
  have he:gd (W:=W) (gm W-yQ)=-3:=by
   by_cases hy0:y₀=0
   · subst hy0; simpa [yQ] using fe W
   ·
    have hyG_ne:gm W≠0:=fun h0=>by have:=fe W; rw [h0,d4] at this; omega
    have hr:aMp F (fz W) y₀≠0:=by simpa [map_zero] using (aMp F (fz W)).injective.ne hy0
    have h:=cu W hyG_ne (neg_ne_zero.mpr hr)
     (by rw [fe,ft W hr,show gd (W:=W) (aMp F (fz W) y₀)=0 from fa W .zero hy0]; omega)
    have h2:=h.2; rw [fe] at h2; rw [sub_eq_add_neg]; exact h2
  have ht:gd (W:=W) l=-1:=by
   have hl_eq:l=(gm W-yQ)/(gl W-xQ) :=
    WF.toAffine.slope_of_X_ne (y₁:=gm W) (y₂:=yQ) hx_ne
   have hw:gm W-yQ≠0:=fun h0=>by rw [h0,d4] at he; omega
   have hx:gl W-xQ≠0:=fun h0=>by rw [h0,d4] at hd; omega
   change gj W .zero l=-1;rw [hl_eq,f4 W .zero hw hx];change gd W (gm W-yQ)-gd W (gl W-xQ)=-1;rw [he,hd]; omega
  let M:=(e8 W h₀).asIdeal
  have hal:(W.toAffine.polynomial.eval (C y₀)).eval x₀=0:=by
   change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
    C (X^3+C W.toAffine.a₂*X^2+C W.a₄*X+C W.a₆)).eval (C y₀)).eval x₀=0
   simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
   linear_combination (W.toAffine.equation_iff x₀ y₀).mp h₀.1
  let ev:fw W →ₐ[F] F :=
   (qXY hal).toAlgHom.comp
    (Ideal.Quotient.mkₐ F M)
  have h4:∀ (hx_pos:0<gd (W:=W) (x₁-xQ))
    (hy_pos:0<gd (W:=W) (y₁-yQ)) (a:fw W),
    a≠0→0≤gd (W:=W) (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) a)) ∧
    (a ∈ M→0<gd (W:=W) (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) a))):=by
   intro hx_pos hy_pos a ha
   have hτx:fu W (.some x₀ y₀ h₀) (gl W-xQ)=x₁-xQ:=by
    rw [map_sub,show fu W _ (gl W)=x₁ from hs.1,(fu W _).commutes]
   have hτy:fu W (.some x₀ y₀ h₀) (gm W-yQ)=y₁-yQ:=by
    rw [map_sub,show fu W _ (gm W)=y₁ from hs.2,(fu W _).commutes]
   have hx:x₁-xQ≠0:=fun h0=>by rw [h0,d4] at hx_pos; omega
   have hw:y₁-yQ≠0:=fun h0=>by rw [h0,d4] at hy_pos; omega
   have hau:gf (W:=W) (x₁-xQ)<1:=(al W hx).mp hx_pos;have hav:gf (W:=W) (y₁-yQ)<1:=(al W hw).mp hy_pos
   have hy:∀ r:fw W,
     gf (W:=W) (fu W (.some x₀ y₀ h₀)
      (aMp (fw W) (fz W) (r-aMp F (fw W) (ev r))))<1:=by
    intro r
    have hmem:r-aMp F (fw W) (ev r) ∈ M:=by
     rw [← qZr]
     have h0:ev (r-aMp F (fw W) (ev r))=0:=by
      rw [map_sub,ev.commutes]; exact sub_self _
     exact (qXY hal).injective (by
      change ev (r-aMp F (fw W) (ev r)) =
       (qXY hal) 0
      rw [map_zero]; exact h0)
    obtain ⟨u,v,huv⟩:=Ideal.mem_span_pair.mp hmem
    have hmul:fu W (.some x₀ y₀ h₀)
      (aMp (fw W) (fz W) (r-aMp F (fw W) (ev r))) =
      fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) u)*(x₁-xQ) +
      fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) v)*(y₁-yQ):=by
     rw [← huv,map_add,map_mul,map_mul,map_add,map_mul,map_mul,show aMp (fw W) (fz W) (cXX W.toAffine x₀)=gl W-xQ from by
       simp [cXX,map_sub]; rfl,
      show aMp (fw W) (fz W) (WCR.YClass W.toAffine (C y₀))=gm W-yQ from by
       simp [WCR.YClass,map_sub]; rfl,
      hτx,hτy]
    have hg:∀ w:fw W,
      gf (W:=W) (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) w))≤1:=by
     intro w
     obtain ⟨p,q,rfl⟩:=WCR.exists_smul_basis_eq w
     have haw:gf (W:=W) x₁≤1:=by
      rw [show x₁=xQ+(x₁-xQ) by ring]
      exact ((gf W).map_add _ _).trans (max_le (cc W x₀) hau.le)
     have hax:gf (W:=W) y₁≤1:=by
      rw [show y₁=yQ+(y₁-yQ) by ring]
      exact ((gf W).map_add _ _).trans (max_le (cc W y₀) hav.le)
     have ham:∀ r:F[X],gf (W:=W) (pAe x₁ r)≤1:=fun r=>by
      rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum]
      refine (gf W).map_sum_le fun n _=>?_
      rw [map_mul,map_pow];exact mul_le_one₀ (cc W _) zero_le (pow_le_one₀ zero_le haw)
     have hz:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W)
       (p•1+q•cMk W.toAffine Y)) =
       pAe x₁ p+pAe x₁ q*y₁:=by
      have h6:∀ r:F[X],fu W (.some x₀ y₀ h₀)
        (aMp F[X] (fz W) r)=pAe x₁ r:=fun r=>by
       induction r using pIo with
       | add r₁ r₂ h1 h2=>simp [map_add,h1,h2]
       | monomial n c =>
        rw [← pCm,map_mul,map_pow,show aMp F[X] (fz W) (C c)=aMp F (fz W) c from rfl,map_mul,map_pow,show fu W (.some x₀ y₀ h₀) (aMp F (fz W) c) =
          aMp F (fz W) c from (fu W _).commutes c,
         show aMp F[X] (fz W) pXX=gl W from rfl,
         show fu W _ (gl W)=x₁ from hs.1]
        simp [pAC,Polynomial.aeval_X]
      simp only [aSd,map_add,map_mul,map_one,mul_one,h6,show ∀ r:F[X],aMp (fw W) (fz W) (aMp F[X] (fw W) r) =
        aMp F[X] (fz W) r from fun _=>rfl]
      rw [show aMp (fw W) (fz W) (cMk W.toAffine Y) =
       gm W from rfl,show fu W _ (gm W)=y₁ from hs.2]
     rw [hz]
     exact ((gf W).map_add _ _).trans (max_le (ham p)
      (by rw [map_mul]; exact mul_le_one₀ (ham q) zero_le hax))
    rw [hmul]
    exact lt_of_le_of_lt ((gf W).map_add _ _) (max_lt
     (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hg u) zero_le) (by simpa using hau))
     (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hg v) zero_le) (by simpa using hav)))
   have hne_τ:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) a)≠0:=by
    simpa [map_zero] using (fu W (pSm x₀ y₀ h₀)).injective.ne
     (map_ne_zero_of_mem_nonZeroDivisors (aMp (fw W) (fz W))
      (fIj _ _) (mem_nonZeroDivisors_of_ne_zero ha))
   constructor
   ·
    have hne_τ_a:=hne_τ
    have hle:gf (W:=W) (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) a))≤1:=by
     have:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) a) =
       aMp F (fz W) (ev a) +
       fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W)
        (a-aMp F (fw W) (ev a))):=by
      rw [map_sub,map_sub,show fu W _ (aMp (fw W) (fz W) (aMp F (fw W) (ev a))) =
        aMp F (fz W) (ev a) from (fu W _).commutes (ev a)]
      ring
     rw [this];exact ((gf W).map_add _ _).trans (max_le (cc W _) (hy a).le)
    by_contra hlt; push_neg at hlt
    have hgt:=(ad W hne_τ_a).mp hlt;exact not_lt.mpr hle hgt
   ·
    intro haM
    have hay:ev a=0:=by
     change (qXY hal) (qMk M a)=0;rw [qZr.mpr haM]; exact map_zero _
    have hlt:=hy a;rw [hay,map_zero,sub_zero] at hlt;exact (al W hne_τ).mpr hlt
  have hh:D₀≠0∨B₀≠0:=by
   rcases (WeierstrassCurve.Affine.nonsingular_iff' .. |>.mp h₀).2 with hB|hD
   · right; exact fun h0=>hB (by simp only [B₀] at h0; linear_combination -h0)
   · left; exact hD
  have h5:0<gd (W:=W) (x₁-xQ)∧0<gd (W:=W) (y₁-yQ) ∧
    ∃ u:fw W,u≠0∧u ∈ M∧f6 W h₀ (aMp (fw W) (fz W) u)=1 ∧
     gd (W:=W) (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) u))=1:=by
   have han:0≤gd (W:=W) (aMp F (fz W) C₀):=by
    by_cases hc:C₀=0
    · simp [hc,gd]
    · exact (fa W .zero hc).ge
   have h7:0<gd (W:=W) (x₁-xQ):=by
    have hao:gf (W:=W) (gl W-xQ)=gf (W:=W) (gl W):=by
     rw [show gl W-xQ=gl W+(-xQ) by ring,(gf W).map_add_of_distinct_val (by
       rw [(gf W).map_neg]; exact (lt_of_le_of_lt (cc W x₀) (bs W)).ne'),
      (gf W).map_neg,max_eq_left (lt_of_le_of_lt (cc W x₀) (bs W)).le]
    have hxpos:0<gf (W:=W) (gl W):=lt_trans zero_lt_one (bs W)
    have hx1_lt2:gf (W:=W) (gl W)<gf (W:=W) (gl W)^2:=by
     rw [sq]; simpa using mul_lt_mul_of_pos_left (bs W) hxpos
    have hy_lt2:gf (W:=W) (gm W)<gf (W:=W) (gl W)^2:=by
     have hsq:=HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube (b4 W)
      (dx W).1 (bs W)
     have hlt:gf (W:=W) (gl W)^3<gf (W:=W) (gl W)^4:=by
      rw [pow_succ (gf (W:=W) (gl W)) 3];simpa using mul_lt_mul_of_pos_left (bs W) (pow_pos hxpos 3)
     by_contra hge; push Not at hge
     exact not_lt.mpr ((by simpa [← pow_mul] using pow_le_pow_left' hge 2 :
      gf (W:=W) (gl W)^4≤_).trans hsq.le) hlt
    have hrx_lt:gf (W:=W) ((x₁-xQ)*(gl W-xQ)^2)<gf (W:=W) (gl W)^2:=by
     rw [hrx_id]
     refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_ ?_)
     ·
      refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt
       (lt_of_le_of_lt (cc W C₀) (lt_trans (bs W) hx1_lt2)) ?_)
      have h1:=mul_le_mul_of_nonneg_right (cc W B₀) (zero_le':0≤gf (W:=W) (gl W));rw [one_mul] at h1;rw [map_mul]; exact lt_of_le_of_lt h1 hx1_lt2
     ·
      have h1:=mul_le_mul_of_nonneg_right (cc W (-D₀)) (zero_le':0≤gf (W:=W) (gm W));rw [one_mul] at h1;rw [map_mul]; exact lt_of_le_of_lt h1 hy_lt2
    have hne:x₁-xQ≠0:=by
     intro h0
     have hτx:fu W (.some x₀ y₀ h₀) (gl W)=xQ:=by
      rw [show fu W (.some x₀ y₀ h₀) (gl W)=x₁ from hs.1]; exact sub_eq_zero.mp h0
     have haz:gl W=xQ:=(fu W (.some x₀ y₀ h₀)).injective (by
      rw [hτx,(fu W (.some x₀ y₀ h₀)).commutes])
     exact hx_ne haz
    refine (al W hne).mpr ?_
    rw [map_mul,map_pow,hao] at hrx_lt;have hx2_pos:0<gf (W:=W) (gl W)^2:=pow_pos hxpos 2
    have hdiv_lt:(gf (W:=W) (x₁-xQ)*gf (W:=W) (gl W)^2) /
      gf (W:=W) (gl W)^2<1:=(div_lt_one₀ hx2_pos).mpr hrx_lt
    rwa [mul_div_cancel_right₀ _ hx2_pos.ne'] at hdiv_lt
   have h8:0<gd (W:=W) (y₁-yQ):=by
    have hkey:l*(x₁-xQ)+aMp F (fz W) D₀ =
      (gm W-yQ)/(gl W-xQ)^3 *
       (aMp F (fz W) C₀+aMp F (fz W) B₀*gl W) +
      (1-gm W*(gm W-yQ)/(gl W-xQ)^3)*aMp F (fz W) D₀:=by
     have ha0:x₁-xQ=(aMp F (fz W) C₀+aMp F (fz W) B₀*gl W +
       aMp F (fz W) (-D₀)*gm W)/(gl W-xQ)^2 :=
      eq_div_of_mul_eq (pow_ne_zero 2 (sub_ne_zero.mpr hx_ne)) hrx_id
     have hl_eq:l=(gm W-yQ)/(gl W-xQ) :=
      WF.toAffine.slope_of_X_ne (y₁:=gm W) (y₂:=yQ) hx_ne
     rw [hl_eq,ha0,map_neg]; field_simp [sub_ne_zero.mpr hx_ne]; ring
    have ha2:gf (W:=W) (y₁-yQ)<1:=by
     have hxG_gt:=bs W
     have hao:gf (W:=W) (gl W-xQ)=gf (W:=W) (gl W):=by
      rw [show gl W-xQ=gl W+(-xQ) by ring,(gf W).map_add_of_distinct_val (by
        rw [(gf W).map_neg]; exact (lt_of_le_of_lt (cc W x₀) hxG_gt).ne'),
       (gf W).map_neg,max_eq_left (lt_of_le_of_lt (cc W x₀) hxG_gt).le]
     have hap:gf (W:=W) (gm W-yQ)=gf (W:=W) (gm W):=by
      have ha3:=lt_trans hxG_gt (HeliumLT.FormalGroup.formal_val_x_lt_val_y (b4 W) (dx W).1 hxG_gt)
      rw [show gm W-yQ=gm W+(-yQ) by ring,(gf W).map_add_of_distinct_val (by
        rw [(gf W).map_neg]; exact (lt_of_le_of_lt (cc W y₀) ha3).ne'),
       (gf W).map_neg,max_eq_left (lt_of_le_of_lt (cc W y₀) ha3).le]
     have hxpos:0<gf (W:=W) (gl W):=lt_trans zero_lt_one hxG_gt;have hx21_pos:0<gf (W:=W) (gl W)^3:=pow_pos hxpos 3
     have hsq:gf (W:=W) (gm W)^2=gf (W:=W) (gl W)^3 :=
      HeliumLT.FormalGroup.val_y_sq_eq_val_x_cube (b4 W) (dx W).1 hxG_gt
     have hxy_lt3:gf (W:=W) (gl W)*gf (W:=W) (gm W)<gf (W:=W) (gl W)^3:=by
      have:(gf (W:=W) (gl W)*gf (W:=W) (gm W))^2<(gf (W:=W) (gl W)^3)^2:=by
       rw [mul_pow,hsq,show gf (W:=W) (gl W)^2*gf (W:=W) (gl W)^3 =
        gf (W:=W) (gl W)^5 by rw [← pow_add],← pow_mul]
       exact pow_lt_pow_right₀ hxG_gt (by omega)
      by_contra hge; push Not at hge; exact not_lt.mpr (pow_le_pow_left' hge 2) this
     have hy_lt3:gf (W:=W) (gm W)<gf (W:=W) (gl W)^3 :=
      lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hxG_gt (lt_trans hxpos
       (HeliumLT.FormalGroup.formal_val_x_lt_val_y (b4 W) (dx W).1 hxG_gt))) hxy_lt3.le
     have hx2_lt3:gf (W:=W) (gl W)^2<gf (W:=W) (gl W)^3:=by
      rw [pow_succ (gf (W:=W) (gl W)) 2]; simpa using mul_lt_mul_of_pos_left hxG_gt (pow_pos hxpos 2)
     have hx1_lt3:gf (W:=W) (gl W)<gf (W:=W) (gl W)^3:=lt_trans (by
      rw [sq]; simpa using mul_lt_mul_of_pos_left hxG_gt hxpos) hx2_lt3
     have ha4:gf (W:=W) (aMp F (fz W) C₀+aMp F (fz W) B₀*gl W)≤gf (W:=W) (gl W):=by
      refine ((gf W).map_add _ _).trans (max_le ((cc W C₀).trans hxG_gt.le) ?_)
      rw [map_mul]; simpa using mul_le_mul_of_nonneg_right (cc W B₀) zero_le
     have ht1_lt:gf (W:=W) ((gm W-yQ)/(gl W-xQ)^3 *
       (aMp F (fz W) C₀+aMp F (fz W) B₀*gl W))<1:=by
      rw [map_mul,map_div₀,hap,map_pow,hao]
      calc
       gf (W:=W) (gm W)/gf (W:=W) (gl W)^3*_
        ≤ gf (W:=W) (gm W)/gf (W:=W) (gl W)^3*gf (W:=W) (gl W) :=
         mul_le_mul_of_nonneg_left ha4 zero_le
       _ = gf (W:=W) (gl W)*gf (W:=W) (gm W)/gf (W:=W) (gl W)^3:=by
         rw [div_mul_eq_mul_div,mul_comm]
       _<1:=(div_lt_one₀ hx21_pos).mpr hxy_lt3
     have ht2_lt:gf (W:=W) (1-gm W*(gm W-yQ)/(gl W-xQ)^3)<1:=by
      have hE:=(eIf (gl W) (gm W)).mp (dx W).1
      have hnum:(gl W-xQ)^3-gm W*(gm W-yQ) =
        (-3*xQ*gl W^2+3*xQ^2*gl W-xQ^3) -
        (WF.a₂*gl W^2+WF.a₄*gl W+WF.a₆) +
        (WF.a₁*gl W*gm W+WF.a₃*gm W+yQ*gm W):=by
       linear_combination -hE
      rw [show 1-gm W*(gm W-yQ)/(gl W-xQ)^3 =
        ((gl W-xQ)^3-gm W*(gm W-yQ))/(gl W-xQ)^3 by
        field_simp [sub_ne_zero.mpr hx_ne],
       map_div₀,map_pow,hao,div_lt_one₀ hx21_pos,hnum]
      have hI:=b4 W;have hxQ_le:=cc W x₀;have hyQ_le:=cc W y₀;have h3:=HeliumLT.FormalGroup.v_nat_le_one (v:=gf W) 3
      refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_ ?_)
      ·
       refine lt_of_le_of_lt ((gf W).map_sub _ _) (max_lt ?_ ?_)
       ·
        refine lt_of_le_of_lt ((gf W).map_sub _ _) (max_lt ?_
         (lt_of_le_of_lt (by rw [map_pow]; exact pow_le_one₀ zero_le hxQ_le) (lt_trans hxG_gt hx1_lt3)))
        refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_ ?_)
        ·
         rw [map_mul,map_mul,(gf W).map_neg,map_pow]
         exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_one₀ h3 zero_le hxQ_le) zero_le) (by simpa using hx2_lt3)
        ·
         rw [map_mul,map_mul,map_pow]
         exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_one₀ h3 zero_le (pow_le_one₀ zero_le hxQ_le)) zero_le) (by simpa using hx1_lt3)
       ·
        refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_
         (lt_of_le_of_lt hI.a₆ (lt_trans hxG_gt hx1_lt3)))
        refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_ ?_)
        · rw [map_mul,map_pow]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hI.a₂ zero_le) (by simpa using hx2_lt3)
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hI.a₄ zero_le) (by simpa using hx1_lt3)
      ·
       refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_
        (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hyQ_le zero_le) (by simpa using hy_lt3)))
       refine lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ?_
        (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hI.a₃ zero_le) (by simpa using hy_lt3)))
       rw [map_mul,map_mul]
       exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI.a₁ zero_le) zero_le) (by simpa using hxy_lt3)
     have hi:gf (W:=W) (l*(x₁-xQ)+aMp F (fz W) D₀)<1:=by
      rw [hkey]
      exact lt_of_le_of_lt ((gf W).map_add _ _) (max_lt ht1_lt
       (by
         rw [map_mul]
         exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (cc W D₀) zero_le)
          (by rwa [mul_one])))
     have ha5:y₁-yQ=-(l*(x₁-xQ)+aMp F (fz W) D₀)-WF.a₁*(x₁-xQ):=by
      have hsl:gm W-yQ=l*(gl W-xQ):=by
       dsimp only [l]; rw [sXn hx_ne];field_simp [sub_ne_zero.mpr hx_ne]
      have haq:y₁=-(l*(x₁-gl W)+gm W)-WF.a₁*x₁-WF.a₃:=rfl;rw [haq]
      have hD:aMp F (fz W) D₀=2*yQ+WF.a₁*xQ+WF.a₃:=by
       simp [D₀,WF,xQ,yQ,wBc,map_ofNat]
      rw [hD]; linear_combination -hsl
     have ha6:=(al W (by
      intro h0; rw [h0,d4] at h7; omega)).mp h7
     rw [ha5]
     exact lt_of_le_of_lt ((gf W).map_sub _ _) (max_lt (by rwa [(gf W).map_neg])
      (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (b4 W).a₁ zero_le) (by simpa using ha6)))
    have hb0:y₁-yQ≠0:=fun h0=>by
     have hτy:fu W (.some x₀ y₀ h₀) (gm W)=yQ:=by
      rw [show fu W _ (gm W)=y₁ from hs.2]; exact sub_eq_zero.mp h0
     have hy_eq:gm W=yQ:=(fu W (.some x₀ y₀ h₀)).injective (by
      rw [hτy,(fu W (.some x₀ y₀ h₀)).commutes])
     have ho:=fe W; rw [hy_eq] at ho
     by_cases hy0:y₀=0
     · simp [yQ,hy0,d4] at ho
     · rw [show gd (W:=W) yQ=0 from fa W .zero hy0] at ho; omega
    exact (al W hb0).mpr ha2
   refine ⟨h7,h8,?_⟩
   by_cases hD0:D₀≠0
   ·
    have hj:gd (W:=W) ((x₁-xQ)*(gl W-xQ)^2)=-3:=by
     rw [hrx_id]
     have hy_ord:gd (W:=W) (aMp F (fz W) (-D₀)*gm W)=-3:=by
      have ha7:aMp F (fz W) (-D₀)≠0:=by
       simpa [map_zero] using (aMp F (fz W)).injective.ne (neg_ne_zero.mpr hD0)
      have hyG_ne:gm W≠0:=fun h0=>by have:=fe W; rw [h0,d4] at this; omega
      rw [fp W ha7 hyG_ne,show gd (W:=W) (aMp F (fz W) (-D₀))=0 from fa W .zero (neg_ne_zero.mpr hD0),zero_add,fe]
     by_cases hB0:B₀=0
     ·
      rw [hB0,map_zero,zero_mul,add_zero]
      by_cases hc0:C₀=0
      · rw [hc0,map_zero,zero_add,hy_ord]
      ·
       have ha7:aMp F (fz W) (-D₀)≠0:=by
        simpa [map_zero] using (aMp F (fz W)).injective.ne (neg_ne_zero.mpr hD0)
       have hyG_ne:gm W≠0:=fun h0=>by have:=fe W; rw [h0,d4] at this; omega
       have ha8:aMp F (fz W) C₀≠0:=by
        simpa [map_zero] using (aMp F (fz W)).injective.ne hc0
       rw [add_comm]; exact (cu W (mul_ne_zero ha7 hyG_ne) ha8
        (by rw [hy_ord,show gd (W:=W) (aMp F (fz W) C₀)=0 from fa W .zero hc0]; omega)).2.trans hy_ord
     ·
      have ha9:aMp F (fz W) B₀≠0:=by
       simpa [map_zero] using (aMp F (fz W)).injective.ne hB0
      have hxG_ne:gl W≠0:=fun h0=>by have:=fd W; rw [h0,d4] at this; omega
      have hx_ord:gd (W:=W) (aMp F (fz W) B₀*gl W)=-2:=by
       rw [fp W ha9 hxG_ne,show gd (W:=W) (aMp F (fz W) B₀)=0 from fa W .zero hB0,zero_add,fd]
      have haa:-3<gd (W:=W) (aMp F (fz W) C₀+aMp F (fz W) B₀*gl W):=by
       by_cases hc0:C₀=0
       · rw [hc0,map_zero,zero_add,hx_ord]; omega
       ·
        have ha8:aMp F (fz W) C₀≠0:=by
         simpa [map_zero] using (aMp F (fz W)).injective.ne hc0
        rw [add_comm,(cu W (mul_ne_zero ha9 hxG_ne) ha8
         (by rw [hx_ord,show gd (W:=W) (aMp F (fz W) C₀)=0 from fa W .zero hc0]; omega)).2,hx_ord]; omega
      have ha7:aMp F (fz W) (-D₀)≠0:=by
       simpa [map_zero] using (aMp F (fz W)).injective.ne (neg_ne_zero.mpr hD0)
      have hyG_ne:gm W≠0:=fun h0=>by have:=fe W; rw [h0,d4] at this; omega
      have hab:aMp F (fz W) C₀+aMp F (fz W) B₀*gl W≠0:=fun h0=>by
       have hval:gd (W:=W) (aMp F (fz W) C₀+aMp F (fz W) B₀*gl W)=-2:=by
        by_cases hc0:C₀=0
        · rw [hc0,map_zero,zero_add,hx_ord]
        ·
         have ha8:aMp F (fz W) C₀≠0:=by
          simpa [map_zero] using (aMp F (fz W)).injective.ne hc0
         rw [add_comm]; exact ((cu W (mul_ne_zero ha9 hxG_ne) ha8
          (by rw [hx_ord,show gd (W:=W) (aMp F (fz W) C₀)=0 from fa W .zero hc0]; omega)).2).trans hx_ord
       rw [h0,d4] at hval; omega
      rw [add_comm]; exact (cu W (mul_ne_zero ha7 hyG_ne) hab
       (by rw [hy_ord]; exact haa)).2.trans hy_ord
    have hk:gd (W:=W) (x₁-xQ)=1:=by
     have hac:x₁-xQ≠0:=fun h0=>by rw [h0,zero_mul,d4] at hj; omega
     rw [fp W hac (pow_ne_zero 2 (sub_ne_zero.mpr hx_ne)),show gd (W:=W) ((gl W-xQ)^2)=2*gd (W:=W) (gl W-xQ) from
       f5 W .zero (sub_ne_zero.mpr hx_ne) 2,hd] at hj; omega
    refine ⟨cXX W.toAffine x₀,
     WCR.XClass_ne_zero x₀,
     iSs (Set.mem_insert _ _),?_,?_⟩
    ·
     have hτx:aMp (fw W) (fz W)
       (cXX W.toAffine x₀)=gl W-xQ:=by
      simp [cXX,map_sub]; rfl
     apply az W h₀ (WCR.XClass_ne_zero x₀)
     let A:=lAt M
     let uY:=aMp F (fw W) (2*y₀+W.a₁*x₀+W.a₃) +
      WCR.YClass W.toAffine (C y₀) +
      aMp F (fw W) W.a₁*cXX W.toAffine x₀
     let uX:=cXX W.toAffine x₀^2 +
      aMp F (fw W) (3*x₀+W.a₂)*cXX W.toAffine x₀ +
      aMp F (fw W) (3*x₀^2+2*W.a₂*x₀+W.a₄-W.a₁*y₀)
     have hrel:WCR.YClass W.toAffine (C y₀)*uY =
       cXX W.toAffine x₀*uX:=by
      have hE0:=(eIf x₀ y₀).mp h₀.1
      have hpoly:cMk W.toAffine W.toAffine.polynomial=0 :=
       AdjoinRoot.mk_self
      change cMk W.toAffine
       (Y^2+C (C W.a₁*X+C W.a₃)*Y -
        C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆))=0 at hpoly
      simp only [map_sub,map_add,map_mul,map_pow] at hpoly;have hE0':=congrArg (aMp F (fw W)) hE0;simp only [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] at hE0'
      have hpoly':cMk W.toAffine Y^2 +
        (aMp F (fw W) W.a₁*cMk W.toAffine (C X) +
         aMp F (fw W) W.a₃)*cMk W.toAffine Y -
        (cMk W.toAffine (C X)^3 +
         aMp F (fw W) W.a₂*cMk W.toAffine (C X)^2 +
         aMp F (fw W) W.a₄*cMk W.toAffine (C X) +
         aMp F (fw W) W.a₆)=0:=by
       rw [← hpoly]
       simp only [map_sub,map_add,map_mul,map_pow,show ∀ c:F,cMk W.toAffine (C (C c)) =
         aMp F (fw W) c from fun _=>rfl]
      dsimp only [uY,uX,cXX,WCR.YClass]
      simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,show ∀ c:F,cMk W.toAffine (C (C c)) =
        aMp F (fw W) c from fun _=>rfl]
      linear_combination hpoly' - hE0'
     have huY_nm:uY ∉ M:=fun hm=>by
      have h0:ev uY=0:=by
       change (qXY hal) (qMk M uY)=0;rw [qZr.mpr hm]; exact map_zero _
      have hX0:ev (cXX W.toAffine x₀)=0:=by
       have hmX:cXX W.toAffine x₀ ∈
         WCR.XYIdeal W.toAffine x₀ (C y₀) :=
        iSs (Set.mem_insert _ _)
       change (qXY hal)
        (qMk (WCR.XYIdeal W.toAffine x₀ (C y₀))
         (cXX W.toAffine x₀))=0
       have hq:qMk (WCR.XYIdeal W.toAffine x₀ (C y₀))
         (cXX W.toAffine x₀)=0 :=
        qZr.mpr hmX
       rw [hq,map_zero]
      have hY0:ev (WCR.YClass W.toAffine (C y₀))=0:=by
       have hmY:WCR.YClass W.toAffine (C y₀) ∈
         WCR.XYIdeal W.toAffine x₀ (C y₀) :=
        iSs (Set.mem_insert_of_mem _ (sMs _))
       change (qXY hal)
        (qMk (WCR.XYIdeal W.toAffine x₀ (C y₀))
         (WCR.YClass W.toAffine (C y₀)))=0
       have hq:qMk (WCR.XYIdeal W.toAffine x₀ (C y₀))
         (WCR.YClass W.toAffine (C y₀))=0 :=
        qZr.mpr hmY
       rw [hq,map_zero]
      dsimp only [uY] at h0; rw [map_add,map_add,map_mul,ev.commutes,ev.commutes,hX0,hY0] at h0
      exact hD0 (by simpa [D₀] using h0)
     have huY_unit:IsUnit (aMp (fw W) A uY) :=
      IsLocalization.map_units A (⟨uY,huY_nm⟩:M.primeCompl)
     rw [← mEm M A]
     change Ideal.map (aMp (fw W) A) (iSp {_,_})=_
     rw [Ideal.map_span];apply le_antisymm
     ·
      rw [Ideal.span_le]; rintro _ ⟨a,rfl|rfl,rfl⟩
      · exact iSs (sMs _)
      ·
       rw [SetLike.mem_coe,iMs]
       refine ⟨aMp (fw W) A uX*↑huY_unit.unit⁻¹,?_⟩
       have hm:aMp (fw W) A (WCR.YClass W.toAffine (C y₀)) *
         aMp (fw W) A uY =
         aMp (fw W) A (cXX W.toAffine x₀) *
         aMp (fw W) A uX:=by rw [← map_mul,← map_mul,hrel]
       apply mul_right_cancel₀ huY_unit.ne_zero
       rw [hm,mul_assoc,mul_assoc,show (↑huY_unit.unit⁻¹:A)*aMp (fw W) A uY=1 from by
         simpa [huY_unit.unit_spec] using Units.inv_mul huY_unit.unit,
        mul_one]
     · rw [Ideal.span_le]; rintro _ rfl; exact iSs ⟨_,by simp,rfl⟩
    ·
     have hτx:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W)
       (cXX W.toAffine x₀))=x₁-xQ:=by
      simp only [cXX,map_sub];have hx_eq:aMp (fw W) (fz W) (cMk W.toAffine (C X))=gl W:=rfl
      have hc_eq:aMp (fw W) (fz W) (cMk W.toAffine (C (C x₀))) =
        aMp F (fz W) x₀:=rfl
      rw [hx_eq,hc_eq,show fu W _ (gl W)=x₁ from hs.1,(fu W _).commutes]
     rw [hτx,hk]
   ·
    push Not at hD0
    have hB0:B₀≠0:=hh.resolve_left (not_not.mpr hD0)
    have hj:gd (W:=W) ((x₁-xQ)*(gl W-xQ)^2)=-2:=by
     rw [hrx_id,hD0,neg_zero,map_zero,zero_mul,add_zero]
     have ha9:aMp F (fz W) B₀≠0:=by
      simpa [map_zero] using (aMp F (fz W)).injective.ne hB0
     have hxG_ne:gl W≠0:=fun h0=>by have:=fd W; rw [h0,d4] at this; omega
     have hx_ord:gd (W:=W) (aMp F (fz W) B₀*gl W)=-2:=by
      rw [fp W ha9 hxG_ne,show gd (W:=W) (aMp F (fz W) B₀)=0 from fa W .zero hB0,zero_add,fd]
     by_cases hc0:C₀=0
     · rw [hc0,map_zero,zero_add,hx_ord]
     ·
      have ha8:aMp F (fz W) C₀≠0:=by
       simpa [map_zero] using (aMp F (fz W)).injective.ne hc0
      rw [add_comm]; exact ((cu W (mul_ne_zero ha9 hxG_ne) ha8
       (by rw [hx_ord,show gd (W:=W) (aMp F (fz W) C₀)=0 from fa W .zero hc0]; omega)).2).trans hx_ord
    have hk:gd (W:=W) (x₁-xQ)=2:=by
     have hac:x₁-xQ≠0:=fun h0=>by rw [h0,zero_mul,d4] at hj; omega
     rw [fp W hac (pow_ne_zero 2 (sub_ne_zero.mpr hx_ne)),show gd (W:=W) ((gl W-xQ)^2)=2*gd (W:=W) (gl W-xQ) from
       f5 W .zero (sub_ne_zero.mpr hx_ne) 2,hd] at hj; omega
    have hl:gd (W:=W) (y₁-yQ)=1:=by
     have ha5:y₁-yQ=-(l*(x₁-xQ))-WF.a₁*(x₁-xQ):=by
      dsimp only [y₁,aYY,nAY,nYY]
      have hD0':2*yQ+WF.a₁*xQ+WF.a₃=0:=by
       have h:=congrArg (aMp F (fz W)) hD0;simp only [D₀,WF,xQ,yQ,wBc,WeierstrassCurve.toAffine,ma1,ma3,map_neg,map_add,map_mul,map_ofNat,map_zero,neg_eq_zero] at h ⊢;exact h
      have hsub:y₁-yQ=-(l*(x₁-xQ)+(2*yQ+WF.a₁*xQ+WF.a₃))-WF.a₁*(x₁-xQ):=by
       have hsl:gm W-yQ=l*(gl W-xQ):=by
        dsimp only [l]; rw [sXn hx_ne];field_simp [sub_ne_zero.mpr hx_ne]
       have haq:y₁=-(l*(x₁-gl W)+gm W)-WF.a₁*x₁-WF.a₃:=rfl;rw [haq]; linear_combination -hsl
      rw [hD0',add_zero] at hsub; exact hsub
     have had:x₁-xQ≠0:=fun h0=>by rw [h0,d4] at hk; omega
     have har:l≠0:=fun h0=>by rw [h0,d4] at ht; omega
     have h1:gd (W:=W) (-(l*(x₁-xQ)))=1:=by
      rw [ft W (mul_ne_zero har had),fp W har had,ht,hk]; omega
     rw [ha5,sub_eq_add_neg]
     by_cases ha1:W.a₁=0
     · simp [WF,wBc,ha1,h1]
     ·
      have hae:aMp F (fz W) W.a₁≠0:=by
       simpa [map_zero] using (aMp F (fz W)).injective.ne ha1
      have h2:gd (W:=W) (-(aMp F (fz W) W.a₁*(x₁-xQ)))=2:=by
       rw [ft W (mul_ne_zero hae had),fp W hae had,show gd (W:=W) (aMp F (fz W) W.a₁)=0 from fa W .zero ha1,zero_add,hk]
      exact ((cu W (neg_ne_zero.mpr (mul_ne_zero har had))
       (neg_ne_zero.mpr (mul_ne_zero hae had))
       (by rw [h1,h2]; omega)).2).trans h1
    have haf:WCR.YClass W.toAffine (C y₀)≠0:=fun h0=>by
     have:aMp (fw W) (fz W) (WCR.YClass W.toAffine (C y₀))=0:=by
      rw [h0,map_zero]
     have hsub:aMp (fw W) (fz W) (WCR.YClass W.toAffine (C y₀))=gm W-yQ:=by
      simp [WCR.YClass,map_sub]; rfl
     rw [hsub] at this; rw [this,d4] at he; omega
    refine ⟨WCR.YClass W.toAffine (C y₀),haf,
     iSs (Set.mem_insert_of_mem _ (sMs _)),?_,?_⟩
    ·
     apply az W h₀ haf
     let A:=lAt M
     let uY:=aMp F (fw W) (2*y₀+W.a₁*x₀+W.a₃) +
      WCR.YClass W.toAffine (C y₀) +
      aMp F (fw W) W.a₁*cXX W.toAffine x₀
     let uX:=cXX W.toAffine x₀^2 +
      aMp F (fw W) (3*x₀+W.a₂)*cXX W.toAffine x₀ +
      aMp F (fw W) (3*x₀^2+2*W.a₂*x₀+W.a₄-W.a₁*y₀)
     have hrel:WCR.YClass W.toAffine (C y₀)*uY =
       cXX W.toAffine x₀*uX:=by
      have hE0:=(eIf x₀ y₀).mp h₀.1
      have hpoly:cMk W.toAffine W.toAffine.polynomial=0 :=
       AdjoinRoot.mk_self
      change cMk W.toAffine
       (Y^2+C (C W.a₁*X+C W.a₃)*Y -
        C (X^3+C W.a₂*X^2+C W.a₄*X+C W.a₆))=0 at hpoly
      simp only [map_sub,map_add,map_mul,map_pow] at hpoly;have hE0':=congrArg (aMp F (fw W)) hE0;simp only [map_add,map_mul,map_pow,WeierstrassCurve.toAffine] at hE0'
      have hpoly':cMk W.toAffine Y^2 +
        (aMp F (fw W) W.a₁*cMk W.toAffine (C X) +
         aMp F (fw W) W.a₃)*cMk W.toAffine Y -
        (cMk W.toAffine (C X)^3 +
         aMp F (fw W) W.a₂*cMk W.toAffine (C X)^2 +
         aMp F (fw W) W.a₄*cMk W.toAffine (C X) +
         aMp F (fw W) W.a₆)=0:=by
       rw [← hpoly]
       simp only [map_sub,map_add,map_mul,map_pow,show ∀ c:F,cMk W.toAffine (C (C c)) =
         aMp F (fw W) c from fun _=>rfl]
      dsimp only [uY,uX,cXX,WCR.YClass]
      simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,show ∀ c:F,cMk W.toAffine (C (C c)) =
        aMp F (fw W) c from fun _=>rfl]
      linear_combination hpoly' - hE0'
     have huX_nm:uX ∉ M:=fun hm=>by
      have h0:ev uX=0:=by
       change (qXY hal) (qMk M uX)=0;rw [qZr.mpr hm]; exact map_zero _
      have hX0:ev (cXX W.toAffine x₀)=0:=by
       have hmX:cXX W.toAffine x₀ ∈
         WCR.XYIdeal W.toAffine x₀ (C y₀) :=
        iSs (Set.mem_insert _ _)
       change (qXY hal)
        (qMk (WCR.XYIdeal W.toAffine x₀ (C y₀))
         (cXX W.toAffine x₀))=0
       have hq:qMk (WCR.XYIdeal W.toAffine x₀ (C y₀))
         (cXX W.toAffine x₀)=0 :=
        qZr.mpr hmX
       rw [hq,map_zero]
      dsimp only [uX] at h0; rw [map_add,map_add,map_pow,map_mul,ev.commutes,ev.commutes,hX0] at h0;change (0:F)^2+(3*x₀+W.a₂)*0+(3*x₀^2+2*W.a₂*x₀+W.a₄-W.a₁*y₀)=0 at h0
      exact hB0 (by simp only [B₀]; linear_combination h0)
     have huX_unit:IsUnit (aMp (fw W) A uX) :=
      IsLocalization.map_units A (⟨uX,huX_nm⟩:M.primeCompl)
     rw [← mEm M A]
     change Ideal.map (aMp (fw W) A) (iSp {_,_})=_
     rw [Ideal.map_span];apply le_antisymm
     ·
      rw [Ideal.span_le]; rintro _ ⟨a,rfl|rfl,rfl⟩
      ·
       rw [SetLike.mem_coe,iMs]
       refine ⟨aMp (fw W) A uY*↑huX_unit.unit⁻¹,?_⟩
       have hm:aMp (fw W) A (WCR.YClass W.toAffine (C y₀)) *
         aMp (fw W) A uY =
         aMp (fw W) A (cXX W.toAffine x₀) *
         aMp (fw W) A uX:=by rw [← map_mul,← map_mul,hrel]
       apply mul_right_cancel₀ huX_unit.ne_zero
       rw [← hm,mul_assoc,mul_assoc,show (↑huX_unit.unit⁻¹:A)*aMp (fw W) A uX=1 from by
         simpa [huX_unit.unit_spec] using Units.inv_mul huX_unit.unit,
        mul_one]
      · exact iSs (sMs _)
     · rw [Ideal.span_le]; rintro _ rfl; exact iSs ⟨_,by simp,rfl⟩
    ·
     have hτy:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W)
       (WCR.YClass W.toAffine (C y₀)))=y₁-yQ:=by
      simp only [WCR.YClass,map_sub];have hy_eq:aMp (fw W) (fz W) (cMk W.toAffine Y)=gm W:=rfl
      have hc_eq:aMp (fw W) (fz W) (cMk W.toAffine (C (C y₀))) =
        aMp F (fz W) y₀:=rfl
      rw [hy_eq,hc_eq,show fu W _ (gm W)=y₁ from hs.2,(fu W _).commutes]
     rw [hτy,hl]
  obtain ⟨hx_pos,hy_pos,u,hu_ne,hu_M,hu_ord,hτu_ord⟩:=h5
  set n:ℤ:=f6 W h₀ f
  have hag:aMp (fw W) (fz W) u≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero hu_ne)
  set g:fz W:=f/(aMp (fw W) (fz W) u)^n;have hg_ne:g≠0:=div_ne_zero hf (zpow_ne_zero n hag)
  have hah:f6 W h₀ g=0:=by
   rw [show f6 W h₀ g=gj W (.some x₀ y₀ h₀) g from rfl,f4 W _ hf (zpow_ne_zero n hag)]
   have has:gj W (.some x₀ y₀ h₀) ((aMp (fw W) (fz W) u)^n)=n:=by
    cases hne:n with
    | ofNat k =>
     rw [Int.ofNat_eq_coe,zpow_natCast,f5 W _ hag k];change (k:ℤ)*f6 W h₀ (aMp (fw W) (fz W) u)=(k:ℤ);rw [hu_ord,mul_one]
    | negSucc k =>
     rw [zpow_negSucc,f3 W _ (pow_ne_zero _ hag),f5 W _ hag];change -(((k+1:ℕ):ℤ)*f6 W h₀ (aMp (fw W) (fz W) u))=Int.negSucc k;rw [hu_ord,mul_one]; rfl
   rw [has]; change n-n=0; omega
  let A:=lAt M
  haveI:DVR A :=
   lDV (fw W)
    (e8 W h₀).ne_bot A
  haveI:IsFractionRing A (fz W) :=
   iFR M.primeCompl A (fz W)
  have hvg:(e8 W h₀).valuation (fz W) g=1:=by
   have hne:(e8 W h₀).valuation (fz W) g≠0:=by rwa [ne_eq,Valuation.zero_iff]
   rw [f6,dif_neg hne] at hah
   cases hv:(e8 W h₀).valuation (fz W) g with
   | zero=>exact absurd hv hne
   | coe γ =>
    have hu:wUz hne=γ:=wCi (by rw [wCu,hv])
    rw [hu] at hah
    have hγ0:mTa γ=0:=by
     change -mTa γ=0 at hah; omega
    have hγ:γ=1:=mTa.injective (by simpa using hγ0)
    rw [hγ]; rfl
  have h9:gg A (fz W) g=1:=by
   rw [bj W h₀ g,hvg]
  obtain ⟨gA,hgA⟩:=(c7 g).mp h9.le
  obtain ⟨⟨a,s⟩,hgs⟩:=IsLocalization.surj M.primeCompl gA
  have hat:a ∉ M:=fun haM=>by
   have hn:gA ∈ mId A:=by
    have hb:gA*aMp (fw W) A s ∈ mId A:=by
     rw [hgs]; exact (tMM A M a).mpr haM
    exact ((mId.isMaximal A).isPrime.mul_mem_iff_mem_or_mem.mp hb).resolve_right
     (fun hsM=>(mId.isMaximal A).ne_top
      (iEt _ hsM (IsLocalization.map_units A s)))
   exact not_lt.mpr h9.ge (by rw [← hgA]; exact (bq gA).mpr hn)
  have hτ_unit:∀ c:fw W,c ∉ M →
    gd (W:=W) (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) c))=0:=by
   intro c hc
   have hc0:c≠0:=fun h0=>hc (h0 ▸ M.zero_mem)
   have hai:ev c≠0:=fun h0=>hc (by
    rw [← qZr]
    exact (qXY hal).injective (by
     change ev c=(qXY hal) 0
     rw [map_zero]; exact h0))
   have hge:=(h4 hx_pos hy_pos c hc0).1
   have hsplit:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) c) =
     aMp F (fz W) (ev c) +
     fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W)
      (c-aMp F (fw W) (ev c))):=by
    rw [map_sub,map_sub,show fu W _ (aMp (fw W) (fz W) (aMp F (fw W) (ev c))) =
      aMp F (fz W) (ev c) from (fu W _).commutes (ev c)]
    ring
   by_cases hm0:c-aMp F (fw W) (ev c)=0
   ·
    rw [hsplit,hm0,map_zero,map_zero,add_zero];exact fa W .zero hai
   ·
    have hmem:c-aMp F (fw W) (ev c) ∈ M:=by
     rw [← qZr]
     exact (qXY hal).injective (by
      change ev (c-aMp F (fw W) (ev c)) =
       (qXY hal) 0
      rw [map_zero,map_sub,ev.commutes]; exact sub_self _)
    have hpos:=(h4 hx_pos hy_pos _ hm0).2 hmem;rw [hsplit]
    have hev_ne':aMp F (fz W) (ev c)≠0:=by
     simpa [map_zero] using (aMp F (fz W)).injective.ne hai
    have hm0_ne':fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W)
      (c-aMp F (fw W) (ev c)))≠0:=by
     simpa [map_zero] using (fu W _).injective.ne (map_ne_zero_of_mem_nonZeroDivisors _
      (fIj _ _) (mem_nonZeroDivisors_of_ne_zero hm0))
    exact ((cu W hev_ne' hm0_ne'
     (by rw [show gd (W:=W) (aMp F (fz W) (ev c))=0 from fa W .zero hai]; exact hpos)).2).trans
     (fa W .zero hai)
  have haj:aMp (fw W) (fz W) s≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _)
    (mem_nonZeroDivisors_of_ne_zero fun h0=>s.2 (h0 ▸ M.zero_mem))
  have hak:aMp (fw W) (fz W) a≠0 :=
   map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _)
    (mem_nonZeroDivisors_of_ne_zero fun h0=>hat (h0 ▸ M.zero_mem))
  have hg_div:g=aMp (fw W) (fz W) a /
    aMp (fw W) (fz W) s:=by
   have h:=congrArg (aMp A (fz W)) hgs;rw [map_mul,hgA,← sAp (fw W) A (fz W),← sAp (fw W) A (fz W)] at h;exact eq_div_of_mul_eq haj h
  have hf_eq:f=(aMp (fw W) (fz W) u)^n*g:=by
   rw [mul_comm]; exact (div_mul_cancel₀ f (zpow_ne_zero n hag)).symm
  have hτu_ne:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) u)≠0:=by
   simpa [map_zero] using (fu W (pSm x₀ y₀ h₀)).injective.ne hag
  have hτa_ne:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) a)≠0:=by
   simpa [map_zero] using (fu W (pSm x₀ y₀ h₀)).injective.ne hak
  have hτs_ne:fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) s)≠0:=by
   simpa [map_zero] using (fu W (pSm x₀ y₀ h₀)).injective.ne haj
  have hord_pow_τ:gd (W:=W) ((fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) u))^n)=n:=by
   cases n with
   | ofNat k =>
    rw [Int.ofNat_eq_coe,zpow_natCast]; change gj W .zero _=_;rw [f5 W .zero hτu_ne k]; change (k:ℤ)*gd W _=_; rw [hτu_ord,mul_one]
   | negSucc k =>
    rw [zpow_negSucc]; change gj W .zero _=_;rw [f3 W .zero (pow_ne_zero _ hτu_ne),f5 W .zero hτu_ne];change -(((k+1:ℕ):ℤ)*gd W _)=Int.negSucc k; rw [hτu_ord,mul_one]; rfl
  change gd (W:=W) (fu W (.some x₀ y₀ h₀) f)=n;rw [hf_eq,hg_div,map_mul,map_div₀,map_zpow₀,fp W (zpow_ne_zero n hτu_ne) (div_ne_zero hτa_ne hτs_ne),hord_pow_τ,show gd (W:=W) (_/_)=_ from f4 W .zero hτa_ne hτs_ne,show gj W .zero (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) a))=0 from hτ_unit a hat,show gj W .zero (fu W (.some x₀ y₀ h₀) (aMp (fw W) (fz W) s))=0 from hτ_unit s s.2];ring
end HeliumLT.Weil
end S_Part3b_Endomorphisms
section S_Part3b2_FrobMulAlpha
namespace HeliumLT.Weil
open Polynomial IsDedekindDomain WeierstrassCurve.Affine HeliumLT.CurveDiv HeliumLT.LocalRed
open scoped Polynomial.Bivariate WithZero nonZeroDivisors
private lemma ff {F:Type*} [Field F] {W:WCr F} {x y:F}
  (h:(W.toAffine.polynomial.eval (C y)).eval x=0) :
  qXY h
   (qMk (WCR.XYIdeal W.toAffine x (C y))
    (cMk W.toAffine (C X)))=x:=by
 have hmem:cXX W.toAffine x ∈
   WCR.XYIdeal W.toAffine x (C y) :=
  iSs (Set.mem_insert _ _)
 have h0:(qXY h)
   (qMk _ (cXX W.toAffine x))=0:=by
  rw [qZr.mpr hmem]; exact map_zero _
 have hsub:cXX W.toAffine x =
   cMk W.toAffine (C X)-aMp F _ x:=by
  simp [cXX,map_sub]; rfl
 rw [hsub,map_sub,map_sub] at h0
 have hc:qXY h
   (qMk (WCR.XYIdeal W.toAffine x (C y))
    (aMp F _ x))=x :=
  (qXY h).commutes x
 rw [hc] at h0; exact sub_eq_zero.mp h0
private lemma fh {F:Type*} [Field F] {W:WCr F} {x y:F}
  (h:(W.toAffine.polynomial.eval (C y)).eval x=0) :
  qXY h
   (qMk (WCR.XYIdeal W.toAffine x (C y))
    (cMk W.toAffine Y))=y:=by
 have hmem:WCR.YClass W.toAffine (C y) ∈
   WCR.XYIdeal W.toAffine x (C y) :=
  iSs (Set.mem_insert_of_mem _ (sMs _))
 have h0:(qXY h)
   (qMk _ (WCR.YClass W.toAffine (C y)))=0:=by
  rw [qZr.mpr hmem]; exact map_zero _
 have hsub:WCR.YClass W.toAffine (C y) =
   cMk W.toAffine Y-aMp F _ y:=by
  simp [WCR.YClass,map_sub]; rfl
 rw [hsub,map_sub,map_sub] at h0
 have hc:qXY h
   (qMk (WCR.XYIdeal W.toAffine x (C y))
    (aMp F _ y))=y :=
  (qXY h).commutes y
 rw [hc] at h0; exact sub_eq_zero.mp h0
local instance instIsEllipticBaseChangeLocal {R S:Type*} [CommRing R] [CommRing S]
  [Algebra R S] (W:WCr R) [W.IsElliptic]:(W.baseChange S).IsElliptic :=
 ⟨by rw [wBc,WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map _⟩
local instance instIsEllipticToAffineLocal {R:Type*} [CommRing R]
  (W:WCr R) [W.IsElliptic]:W.toAffine.IsElliptic :=
 inferInstanceAs W.IsElliptic
local instance instCharPAlgClosureLocal {k:Type*} [Field k] {p:ℕ} [CharP k p] :
  CharP (AgC k) p :=
 charP_of_injective_algebraMap (aMp k (AgC k)).injective p
variable {F:Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
set_option maxHeartbeats 400000 in
theorem di (W:WCr F) [W.IsElliptic]
  (Q R:W.toAffine.Point) {f:fz W} (hf:f≠0) :
  gj W R (fu W Q f)=gj W (R+Q) f:=by
 cases R with
 | zero=>exact c9 W Q hf
 | some xR yR hR =>
  by_cases hRQ:pSm xR yR hR+Q=0
  ·
   have ha5:Q=-.some xR yR hR:=(eq_neg_of_add_eq_zero_right hRQ);subst ha5;rw [hRQ]
   have hinv:=c9 W (.some xR yR hR)
    (show fu W (-.some xR yR hR) f≠0 by
     simpa [map_zero] using (fu W (-.some xR yR hR)).injective.ne hf)
   rw [← d5,add_neg_cancel,d0] at hinv;exact hinv.symm
  ·
   cases hS:pSm xR yR hR+Q with
   | zero=>exact absurd hS hRQ
   | some xS yS hS_ns =>
    have ha6:∀ (R₀ Q₀:W.toAffine.Point) (x₀ y₀ x₁ y₁:F)
      (h₀:W.toAffine.Nonsingular x₀ y₀) (h₁:W.toAffine.Nonsingular x₁ y₁),
      R₀=.some x₀ y₀ h₀→R₀+Q₀=.some x₁ y₁ h₁ →
      ∀ b:lAt (e8 W h₁).asIdeal,
       ∃ a:lAt (e8 W h₀).asIdeal,
        aMp _ (fz W) a =
         fu W Q₀ (aMp _ (fz W) b):=by
     intro R₀ Q₀ x₀ y₀ x₁ y₁ h₀ h₁ hR₀ hS₀ b
     let A:=lAt (e8 W h₀).asIdeal;let B:=lAt (e8 W h₁).asIdeal
     haveI:DVR A :=
      lDV (fw W)
       (e8 W h₀).ne_bot A
     haveI:IsFractionRing A (fz W) :=
      iFR
       (e8 W h₀).asIdeal.primeCompl A (fz W)
     haveI:IsFractionRing B (fz W) :=
      iFR
       (e8 W h₁).asIdeal.primeCompl B (fz W)
     haveI:(e8 W h₀).asIdeal.IsMaximal :=
      (e8 W h₀).isPrime.isMaximal (e8 W h₀).ne_bot
     have hval₀:(W.toAffine.polynomial.eval (C y₀)).eval x₀=0:=by
      change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
       C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
       (C y₀)).eval x₀=0
      simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
      linear_combination (W.toAffine.equation_iff x₀ y₀).mp h₀.1
     let eResRing:rFd A ≃+* F :=
      (eQM (e8 W h₀).asIdeal A).symm.trans
       (qXY hval₀).toRingEquiv
     let eRes:rFd A ≃ₐ[F] F :=
      AlgEquiv.ofRingEquiv (f:=eResRing) fun c=>by
       change (qXY hval₀)
        ((eQM (e8 W h₀).asIdeal A).symm
         (rSd A (aMp F A c)))=c
       have h1:(rSd A (aMp F A c)) =
         (eQM (e8 W h₀).asIdeal A)
          (qMk (e8 W h₀).asIdeal (aMp F (fw W) c)):=by
        rw [eQa];exact congrArg (rSd A) (sAp F (fw W) A c)
       rw [h1,RingEquiv.symm_apply_apply];exact (qXY hval₀).commutes c
     have hval₁:(W.toAffine.polynomial.eval (C y₁)).eval x₁=0:=by
      change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
       C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
       (C y₁)).eval x₁=0
      simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
      linear_combination (W.toAffine.equation_iff x₁ y₁).mp h₁.1
     let ev₁:fw W →ₐ[F] F :=
      (qXY hval₁).toAlgHom.comp
       (Ideal.Quotient.mkₐ F (e8 W h₁).asIdeal)
     have hn:∃ xA yA:A,
       aMp A (fz W) xA=fu W Q₀ (gl W) ∧
       aMp A (fz W) yA=fu W Q₀ (gm W) ∧
       eRes (rSd A xA)=x₁ ∧
       eRes (rSd A yA)=y₁:=by
      let WA:WCr A:=W.map (aMp F A)
      have hWA_k:WA.map (rSd A)=W.map eRes.symm.toRingHom:=by
       rw [WeierstrassCurve.map_map]; congr 1
      haveI:(WA.map (rSd A)).IsElliptic:=by rw [hWA_k]; infer_instance
      have hWA_M:WA.map (aMp A (fz W))=W.baseChange (fz W):=by
       rw [WeierstrassCurve.map_map]; congr 1
       ext c; rw [rCa,sAp F (fw W) A c,← sAp (fw W) A (fz W),← sAp F (fw W) (fz W)]
      classical
      have h6:∀ {W₁ W₂:WCr (rFd A)} (heq:W₁=W₂),
        (heq ▸ (0:W₁.toAffine.Point)=(0:W₂.toAffine.Point)) ∧
        ∀ P₁ P₂:W₁.toAffine.Point,
         heq ▸ (P₁+P₂)=(heq ▸ P₁)+(heq ▸ P₂):=by
       rintro W₁ _ rfl; exact ⟨rfl,fun _ _=>rfl⟩
      have h7:∀ {W₁ W₂:WCr (rFd A)} (heq:W₁=W₂)
        (P Q:W₁.toAffine.Point),P=Q→(heq ▸ P:W₂.toAffine.Point)=(heq ▸ Q:W₂.toAffine.Point):=by
       rintro W₁ _ rfl _ _ rfl; rfl
      have hi:WA.map (rSd A)=W.baseChange (rFd A):=by
       rw [hWA_k]; ext <;> simp only [wBc,ma1,ma2,ma3,ma4,ma6] <;> exact eRes.symm.commutes _
      let eSymmPt:W.toAffine.Point →+ (WA.map (rSd A)).toAffine.Point :=
       {
        toFun:=fun P=>hi.symm ▸ pMp (W':=W.toAffine) eRes.symm.toAlgHom P
        map_zero':=(h7 hi.symm _ _ (map_zero (pMp (W':=W.toAffine) eRes.symm.toAlgHom))).trans (h6 hi.symm).1
        map_add':=fun P₁ P₂=>(h7 hi.symm _ _ (map_add (pMp (W':=W.toAffine) eRes.symm.toAlgHom) P₁ P₂)).trans ((h6 hi.symm).2 _ _) }
      have ho:(WA.map (rSd A)).toAffine.Nonsingular (eRes.symm x₀) (eRes.symm y₀):=by
       rw [hi]
       haveI:(W.baseChange (rFd A)).IsElliptic:=by
        rw [← hi]; infer_instance
       apply eNs.mp
       rw [eIf];have hab:=(eIf x₀ y₀).mp h₀.1;have hmap:=congrArg eRes.symm hab
       have hc:∀ r:F,eRes.symm r=aMp F (rFd A) r :=
        fun r=>eRes.symm.commutes r
       simp only [map_add,map_mul,map_pow] at hmap;rw [hc W.a₁,hc W.a₂,hc W.a₃,hc W.a₄,hc W.a₆] at hmap;simpa [wBc,WeierstrassCurve.toAffine] using hmap
      have h8:rSd A (aMp (fw W) A (cMk W.toAffine (C X)))=eRes.symm x₀:=by
       apply eRes.injective; rw [eRes.apply_symm_apply]
       change (qXY hval₀)
        ((eQM (e8 W h₀).asIdeal A).symm
         (rSd A (aMp (fw W) A (cMk W.toAffine (C X)))))=x₀
       rw [show rSd A (aMp (fw W) A (cMk W.toAffine (C X))) =
         (eQM (e8 W h₀).asIdeal A)
          (qMk (e8 W h₀).asIdeal (cMk W.toAffine (C X))) from
          (eQa _ _ _).symm,
        RingEquiv.symm_apply_apply]
       exact ff hval₀
      have h9:rSd A (aMp (fw W) A (cMk W.toAffine Y))=eRes.symm y₀:=by
       apply eRes.injective; rw [eRes.apply_symm_apply]
       change (qXY hval₀)
        ((eQM (e8 W h₀).asIdeal A).symm
         (rSd A (aMp (fw W) A (cMk W.toAffine Y))))=y₀
       rw [show rSd A (aMp (fw W) A (cMk W.toAffine Y)) =
         (eQM (e8 W h₀).asIdeal A)
          (qMk (e8 W h₀).asIdeal (cMk W.toAffine Y)) from
          (eQa _ _ _).symm,
        RingEquiv.symm_apply_apply]
       exact fh hval₀
      have ha:∀ {W₁ W₂:WCr (fz W)} (heq:W₁=W₂)
        (x y:fz W) (hx:W₁.toAffine.Nonsingular x y),
        heq ▸ (pSm x y hx:W₁.toAffine.Point) =
         .some x y (heq ▸ hx):=by rintro W₁ _ rfl _ _ _; rfl
      have hb:∀ {W₁ W₂:WCr (fz W)} (heq:W₁=W₂),
        heq ▸ (0:W₁.toAffine.Point)=(0:W₂.toAffine.Point):=by rintro W₁ _ rfl; rfl
      have hg:∀ {W₁ W₂:WCr (fz W)} (heq:W₁=W₂)
        (P₁ P₂:W₁.toAffine.Point),
        heq ▸ (P₁+P₂)=(heq ▸ P₁)+(heq ▸ P₂):=by rintro W₁ _ rfl _ _; rfl
      have h5:∀ {W₁ W₂:WCr (rFd A)} (heq:W₁=W₂)
        (x y:rFd A) (hx:W₁.toAffine.Nonsingular x y),
        heq ▸ (pSm x y hx:W₁.toAffine.Point) =
         .some x y (heq ▸ hx):=by rintro W₁ _ rfl _ _ _; rfl
      have hd:∀ {W₁ W₂:WCr (rFd A)} (heq:W₁=W₂)
        (x y:rFd A) (hx:W₁.toAffine.Nonsingular x y),
        (heq ▸ (pSm x y hx:W₁.toAffine.Point))≠0:=by
       rintro W₁ _ rfl _ _ _; simp
      have h4:∀ {W₁ W₂:WCr (rFd A)} (heq:W₁=W₂)
        (a b c d:rFd A) (h₁:W₂.toAffine.Nonsingular a b) (h₂:W₁.toAffine.Nonsingular c d),
        pSm a b h₁=heq ▸ pSm c d h₂ →
        a=c∧b=d:=by rintro W₁ _ rfl a b c d h₁ h₂ h; injection h with hx hy; exact ⟨hx,hy⟩
      have hw:∀ c:F,aMp A (fz W) (aMp F A c)=aMp F (fz W) c:=fun c=>by
       rw [sAp F (fw W) A c,← sAp (fw W) A (fz W),← sAp F (fw W) (fz W)]
      have hj:f7 (M:=fz W) WA (hWA_M.symm ▸ gk W) =
        eSymmPt (.some x₀ y₀ h₀):=by
       have ha7:(hWA_M.symm ▸ gk W:(WA.map (aMp A (fz W))).toAffine.Point) =
         .some (gl W) (gm W) (hWA_M.symm ▸ dx W) :=
        ha hWA_M.symm (gl W) (gm W) (dx W)
       rw [ha7]
       have hax:aMp A (fz W) (aMp (fw W) A (cMk W.toAffine (C X)))=gl W :=
        (sAp (fw W) A (fz W) _).symm
       have hay:aMp A (fz W) (aMp (fw W) A (cMk W.toAffine Y))=gm W :=
        (sAp (fw W) A (fz W) _).symm
       rw [cf WA (hWA_M.symm ▸ dx W)
        (a:=aMp (fw W) A (cMk W.toAffine (C X)))
        (b:=aMp (fw W) A (cMk W.toAffine Y))
        hax hay (by rw [h8,h9]; exact ho)]
       have hh:(W.baseChange (rFd A)).toAffine.Nonsingular (eRes.symm x₀) (eRes.symm y₀):=by
        haveI:(W.baseChange (rFd A)).IsElliptic:=by rw [← hi]; infer_instance
        apply eNs.mp
        rw [eIf];have he0:=congrArg eRes.symm ((eIf x₀ y₀).mp h₀.1)
        have hc:∀ r:F,eRes.symm r=aMp F (rFd A) r :=
         fun r=>eRes.symm.commutes r
        simp only [map_add,map_mul,map_pow] at he0;rw [hc W.a₁,hc W.a₂,hc W.a₃,hc W.a₄,hc W.a₆] at he0;simpa [wBc,WeierstrassCurve.toAffine] using he0
       have hk:pMp (W':=W.toAffine) eRes.symm.toAlgHom (.some x₀ y₀ h₀) =
         .some (eRes.symm x₀) (eRes.symm y₀) hh:=rfl
       rw [show eSymmPt (.some x₀ y₀ h₀) =
         hi.symm ▸ pMp (W':=W.toAffine) eRes.symm.toAlgHom (.some x₀ y₀ h₀) from rfl]
       have ha8:hi.symm ▸ pMp (W':=W.toAffine) eRes.symm.toAlgHom (.some x₀ y₀ h₀) =
         pSm (eRes.symm x₀) (eRes.symm y₀) (hi.symm ▸ hh):=by
        rw [hk]; exact h5 hi.symm (eRes.symm x₀) (eRes.symm y₀) hh
       rw [ha8];simp only [h8,h9]
      have he:f7 (M:=fz W) WA (hWA_M.symm ▸ gb W Q₀)=eSymmPt Q₀:=by
       cases Q₀ with
       | zero =>
        have:(hWA_M.symm ▸ gb W .zero:(WA.map (aMp A (fz W))).toAffine.Point)=0:=by
         change hWA_M.symm ▸ (0:(W.baseChange (fz W)).toAffine.Point)=0;exact hb hWA_M.symm
        rw [this,ea]; exact (map_zero eSymmPt).symm
       | some xQ yQ hQ =>
        have hQ_ns:(WA.map (rSd A)).toAffine.Nonsingular (eRes.symm xQ) (eRes.symm yQ):=by
         rw [hWA_k]
         haveI:(W.map eRes.symm.toRingHom).IsElliptic:=by rw [← hWA_k]; infer_instance
         apply eNs.mp
         rw [eIf]
         simpa [WeierstrassCurve.toAffine,map_add,map_mul,map_pow] using
          congrArg eRes.symm ((eIf xQ yQ).mp hQ.1)
        have hz:∀ c:F,rSd A (aMp F A c)=eRes.symm c:=fun c=>by
         apply eRes.injective; rw [eRes.apply_symm_apply]; exact eRes.commutes c
        have hr:(W.baseChange (fz W)).toAffine.Nonsingular
          (aMp F (fz W) xQ) (aMp F (fz W) yQ):=by
         apply eNs.mp
         rw [eIf]
         simpa [wBc,WeierstrassCurve.toAffine,map_add,map_mul,map_pow] using
          congrArg (aMp F (fz W)) ((eIf xQ yQ).mp hQ.1)
        have ha7:=ha hWA_M.symm (aMp F (fz W) xQ) (aMp F (fz W) yQ) hr;change f7 (M:=fz W) WA (hWA_M.symm ▸ pSm _ _ hr)=_
        rw [ha7,cf WA _
         (a:=aMp F A xQ) (b:=aMp F A yQ)
         (hw xQ) (hw yQ) (by rw [hz,hz]; exact hQ_ns)]
        have hs:(W.baseChange (rFd A)).toAffine.Nonsingular (eRes.symm xQ) (eRes.symm yQ):=by
         haveI:(W.baseChange (rFd A)).IsElliptic:=by rw [← hi]; infer_instance
         apply eNs.mp
         rw [eIf];have heQ:=congrArg eRes.symm ((eIf xQ yQ).mp hQ.1)
         have hc:∀ r:F,eRes.symm r=aMp F (rFd A) r :=
          fun r=>eRes.symm.commutes r
         simp only [map_add,map_mul,map_pow] at heQ;rw [hc W.a₁,hc W.a₂,hc W.a₃,hc W.a₄,hc W.a₆] at heQ;simpa [wBc,WeierstrassCurve.toAffine] using heQ
        have ha0:pMp (W':=W.toAffine) eRes.symm.toAlgHom (.some xQ yQ hQ) =
          .some (eRes.symm xQ) (eRes.symm yQ) hs:=rfl
        rw [show eSymmPt (.some xQ yQ hQ) =
          hi.symm ▸ pMp (W':=W.toAffine) eRes.symm.toAlgHom (.some xQ yQ hQ) from rfl]
        have ha1:hi.symm ▸ pMp (W':=W.toAffine) eRes.symm.toAlgHom (.some xQ yQ hQ) =
          pSm (eRes.symm xQ) (eRes.symm yQ) (hi.symm ▸ hs):=by
         rw [ha0]; exact h5 hi.symm (eRes.symm xQ) (eRes.symm yQ) hs
        rw [ha1];simp only [hz]
      have hl:f7 (M:=fz W) WA (hWA_M.symm ▸ (gk W+gb W Q₀)) =
        eSymmPt (.some x₁ y₁ h₁):=by
       rw [hg hWA_M.symm,ey,hj,he,← map_add,← hR₀,hS₀]
      have hspec:=ed W Q₀
      cases hgp:gk W+gb W Q₀ with
      | zero=>rw [hgp] at hspec; exact False.elim hspec
      | some xS_g yS_g hS_g =>
       rw [hgp] at hspec hl;rw [ha hWA_M.symm xS_g yS_g hS_g] at hl
       have hne0:f7 (M:=fz W) WA (.some xS_g yS_g (hWA_M.symm ▸ hS_g))≠0:=by
        rw [hl]; exact hd hWA_k.symm _ _ _
       have ha9:gg A (fz W) xS_g≤1 :=
        not_lt.mp fun hgt=>hne0 (cg WA _ hgt)
       have haa:gg A (fz W) yS_g≤1 :=
        ak (hWA_M.symm ▸ hS_g).1 ha9
       let xA:=((c7 xS_g).mp ha9).choose;let yA:=((c7 yS_g).mp haa).choose;have ha2:aMp A (fz W) xA=xS_g:=((c7 xS_g).mp ha9).choose_spec;have ha3:aMp A (fz W) yA=yS_g:=((c7 yS_g).mp haa).choose_spec
       have ht:rSd A xA=eRes.symm x₁∧rSd A yA=eRes.symm y₁:=by
        have:=hl
        simp only [f7,dif_pos ha9] at this;exact h4 hWA_k.symm _ _ _ _ _ _ this
       exact ⟨xA,yA,ha2.trans hspec.1.symm,ha3.trans hspec.2.symm,
        by rw [ht.1,eRes.apply_symm_apply],by rw [ht.2,eRes.apply_symm_apply]⟩
     obtain ⟨xA,yA,hxA,hyA,hx_res,hy_res⟩:=hn
     have hw:∀ c:F,aMp A (fz W) (aMp F A c)=aMp F (fz W) c:=fun c=>by
      rw [sAp F (fw W) A c,← sAp (fw W) A (fz W),← sAp F (fw W) (fz W)]
     let polyX:F[X] →ₐ[F] A:=pAe xA
     letI:Algebra F[X] A:=polyX.toRingHom.toAlgebra
     have hY:Polynomial.eval₂ (aMp F[X] A) yA W.toAffine.polynomial=0:=by
      apply fIj A (fz W)
      rw [map_zero,Polynomial.hom_eval₂]
      change Polynomial.eval₂ ((aMp A (fz W)).comp polyX.toRingHom)
       (aMp A (fz W) yA)
       (Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
        C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆))=0
      simp only [Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X,rCa,polyX,hyA]
      have hu:∀ r:F,(aMp A (fz W)) (pAe xA (C r)) =
        aMp F (fz W) r:=fun r=>by
       rw [pAC]; exact hw r
      have hv:(aMp A (fz W)) (pAe xA (pXX:F[X])) =
        fu W Q₀ (gl W):=by
       rw [Polynomial.aeval_X,hxA]
      simp only [map_add,map_mul,map_pow,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,hu,hv]
      have h1:(fu W Q₀ (gm W))^2 +
        aMp F (fz W) W.a₁*fu W Q₀ (gl W)*fu W Q₀ (gm W) +
        aMp F (fz W) W.a₃*fu W Q₀ (gm W) =
        (fu W Q₀ (gl W))^3 +
        aMp F (fz W) W.a₂*(fu W Q₀ (gl W))^2 +
        aMp F (fz W) W.a₄*fu W Q₀ (gl W) +
        aMp F (fz W) W.a₆:=by
       have h0:=(eIf (gl W) (gm W)).mp (dx W).1
       have:=congrArg (fu W Q₀) h0
       simpa [map_add,map_mul,map_pow,(fu W Q₀).commutes,wBc,WeierstrassCurve.toAffine] using this
      simp only [WeierstrassCurve.toAffine] at h1 ⊢
      linear_combination h1
     let τA:fw W →ₐ[F] A :=
      (AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId F[X] A) yA hY).restrictScalars F
     have hτA_comm:∀ c:fw W,
       aMp A (fz W) (τA c) =
        fu W Q₀ (aMp (fw W) (fz W) c):=fun c=>by
      induction c using AdjoinRoot.induction_on with
      | ih p =>
       induction p using pIo with
       | add p q hp hq =>
        rw [map_add,map_add,map_add,map_add,map_add,hp,hq]
       | monomial n r =>
        have hτY:τA (AdjoinRoot.mk W.toAffine.polynomial Y)=yA :=
         AdjoinRoot.liftAlgHom_root W.toAffine.polynomial (Algebra.ofId F[X] A) yA hY
        rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,hτY,hyA,show aMp (fw W) (fz W) (AdjoinRoot.mk W.toAffine.polynomial Y) =
          gm W from rfl]
        congr 1
        induction r using pIo with
        | add r₁ r₂ h₁ h₂ =>
         change aMp A (fz W) (τA (AdjoinRoot.mk W.toAffine.polynomial (C (r₁+r₂)))) =
          fu W Q₀ (aMp (fw W) (fz W) (AdjoinRoot.mk W.toAffine.polynomial (C (r₁+r₂))))
         rw [map_add,map_add,map_add,map_add,map_add,map_add,h₁,h₂]
        | monomial k s =>
         rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
         have hτs:τA (AdjoinRoot.mk W.toAffine.polynomial (C (C s)))=aMp F A s :=
          τA.commutes s
         have hτx:τA (AdjoinRoot.mk W.toAffine.polynomial (C X))=xA:=by
          change AdjoinRoot.lift (aMp F[X] A) yA hY
           (AdjoinRoot.of W.toAffine.polynomial pXX)=xA
          rw [AdjoinRoot.lift_of];exact Polynomial.aeval_X xA
         rw [hτs,hw s,hτx,hxA]
         have hcs:fu W Q₀ (aMp (fw W) (fz W) (AdjoinRoot.mk W.toAffine.polynomial (C (C s)))) =
           aMp F (fz W) s :=
          (fu W Q₀).commutes s
         rw [hcs];rfl
     have hτA_ev:∀ c:fw W,eRes (rSd A (τA c))=ev₁ c:=fun c=>by
      induction c using AdjoinRoot.induction_on with
      | ih p =>
       induction p using pIo with
       | add p q hp hq =>
        simp [map_add,hp,hq]
       | monomial n r =>
        have hτY:τA (AdjoinRoot.mk W.toAffine.polynomial Y)=yA :=
         AdjoinRoot.liftAlgHom_root W.toAffine.polynomial (Algebra.ofId F[X] A) yA hY
        rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,hτY,hy_res];have hevY:ev₁ (AdjoinRoot.mk W.toAffine.polynomial Y)=y₁:=fh hval₁;rw [hevY]
        congr 1
        induction r using pIo with
        | add r₁ r₂ h₁ h₂ =>
         change eRes (rSd A (τA (AdjoinRoot.mk W.toAffine.polynomial (C (r₁+r₂))))) =
          ev₁ (AdjoinRoot.mk W.toAffine.polynomial (C (r₁+r₂)))
         rw [map_add,map_add,map_add,map_add,map_add,map_add,h₁,h₂]
        | monomial k s =>
         rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
         have hτs:τA (AdjoinRoot.mk W.toAffine.polynomial (C (C s)))=aMp F A s :=
          τA.commutes s
         have hτx:τA (AdjoinRoot.mk W.toAffine.polynomial (C X))=xA:=by
          change AdjoinRoot.lift (aMp F[X] A) yA hY
           (AdjoinRoot.of W.toAffine.polynomial pXX)=xA
          rw [AdjoinRoot.lift_of];exact Polynomial.aeval_X xA
         rw [hτs,hτx,hx_res];have hac:ev₁ (AdjoinRoot.mk W.toAffine.polynomial (C (C s)))=s:=ev₁.commutes s;have had:ev₁ (AdjoinRoot.mk W.toAffine.polynomial (C X))=x₁:=ff hval₁;rw [hac,had]
         congr 1
         exact eRes.commutes s
     have hunit:∀ s:(e8 W h₁).asIdeal.primeCompl,IsUnit (τA s.1):=fun s=>by
      rw [← IsLocalRing.notMem_maximalIdeal,← rEz]
      intro h0
      have:ev₁ s.1=0:=by rw [← hτA_ev,h0,map_zero]
      exact s.2 (by
       change s.1 ∈ (e8 W h₁).asIdeal;rw [← qZr]
       exact (qXY hval₁).injective
        (this.trans (map_zero (qXY hval₁)).symm))
     refine ⟨IsLocalization.lift (M:=(e8 W h₁).asIdeal.primeCompl) (g:=τA.toRingHom) hunit b,?_⟩
     obtain ⟨⟨c,s⟩,hbs⟩:=IsLocalization.surj (e8 W h₁).asIdeal.primeCompl b
     have hs_ne:fu W Q₀ (aMp (fw W) (fz W) s.1)≠0:=by
      have hs0:s.1≠0:=fun h0=>s.2 (h0 ▸ (e8 W h₁).asIdeal.zero_mem)
      have hae:aMp (fw W) (fz W) s.1≠0 :=
       map_ne_zero_of_mem_nonZeroDivisors _ (fIj (fw W) (fz W))
        (mem_nonZeroDivisors_of_ne_zero hs0)
      intro h0
      exact hae ((fu W Q₀).injective (h0.trans (map_zero _).symm))
     apply mul_right_cancel₀ hs_ne
     have h1:aMp A (fz W) (IsLocalization.lift hunit b) *
       aMp A (fz W) (IsLocalization.lift hunit (aMp (fw W) B s.1)) =
       aMp A (fz W) (IsLocalization.lift hunit (aMp (fw W) B c)):=by
      rw [← map_mul,← map_mul,hbs]
     rw [IsLocalization.lift_eq,IsLocalization.lift_eq] at h1
     have h2:fu W Q₀ (aMp B (fz W) b) *
       fu W Q₀ (aMp (fw W) (fz W) s.1) =
       fu W Q₀ (aMp (fw W) (fz W) c):=by
      have h2':=congrArg (fun z=>fu W Q₀ (aMp B (fz W) z)) hbs
      simp only [map_mul] at h2';rw [← sAp (fw W) B (fz W),← sAp (fw W) B (fz W)] at h2';exact h2'
     exact (show aMp A (fz W) (IsLocalization.lift hunit b) *
       fu W Q₀ (aMp (fw W) (fz W) s.1) =
       fu W Q₀ (aMp (fw W) (fz W) c) from by
      rw [← hτA_comm s.1,← hτA_comm c]; exact h1).trans h2.symm
    let A:=lAt (e8 W hR).asIdeal;let B:=lAt (e8 W hS_ns).asIdeal
    haveI:DVR A :=
     lDV (fw W)
      (e8 W hR).ne_bot A
    haveI:DVR B :=
     lDV (fw W)
      (e8 W hS_ns).ne_bot B
    haveI:IsFractionRing A (fz W) :=
     iFR
      (e8 W hR).asIdeal.primeCompl A (fz W)
    haveI:IsFractionRing B (fz W) :=
     iFR
      (e8 W hS_ns).asIdeal.primeCompl B (fz W)
    have hAB:=ha6 (.some xR yR hR) Q xR yR xS yS hR hS_ns rfl hS
    have hBA:=ha6 (.some xS yS hS_ns) (-Q) xS yS xR yR hS_ns hR rfl
     (by rw [← hS,add_neg_cancel_right])
    let eAB:B ≃+* A :=
     {
      toFun:=fun b=>(hAB b).choose
      invFun:=fun a=>(hBA a).choose
      left_inv:=fun b=>fIj B (fz W) (by
       have h1:=(hBA (hAB b).choose).choose_spec;have h2:=(hAB b).choose_spec
       exact h1.trans (by rw [h2,← d5,neg_add_cancel,d0]))
      right_inv:=fun a=>fIj A (fz W) (by
       have h1:=(hAB (hBA a).choose).choose_spec;have h2:=(hBA a).choose_spec
       exact h1.trans (by rw [h2,← d5,add_neg_cancel,d0]))
      map_mul':=fun b₁ b₂=>fIj A (fz W) (by
       have h1:=(hAB (b₁*b₂)).choose_spec;have h2:=(hAB b₁).choose_spec;have h3:=(hAB b₂).choose_spec
       have h1':aMp A (fz W) (hAB (b₁*b₂)).choose =
         fu W Q (aMp B (fz W) b₁) *
          fu W Q (aMp B (fz W) b₂) :=
        h1.trans (by rw [map_mul,map_mul])
       exact h1'.trans ((congrArg₂ (·*·) h2.symm h3.symm).trans (map_mul (aMp A (fz W)) _ _).symm))
      map_add':=fun b₁ b₂=>fIj A (fz W) (by
       have h1:=(hAB (b₁+b₂)).choose_spec;have h2:=(hAB b₁).choose_spec;have h3:=(hAB b₂).choose_spec
       have h1':aMp A (fz W) (hAB (b₁+b₂)).choose =
         fu W Q (aMp B (fz W) b₁) +
          fu W Q (aMp B (fz W) b₂) :=
        h1.trans (by rw [map_add,map_add])
       exact h1'.trans ((congrArg₂ (·+·) h2.symm h3.symm).trans (map_add (aMp A (fz W)) _ _).symm)) }
    have hval_u:∀ {S:Type _} [CommRing S] [IsDomain S] [DVR S]
      [Algebra S (fz W)] [IsFractionRing S (fz W)] (w:Sˣ),
      gg S (fz W) (aMp S (fz W) w)=1:=fun {S} _ _ _ _ _ w =>
     le_antisymm ((c7 _).mpr ⟨w,rfl⟩) (not_lt.mp fun hlt =>
      (mId.isMaximal S).ne_top
       (iEt _ ((bq _).mp hlt) w.isUnit))
    have hval_irr:∀ {S:Type _} [CommRing S] [IsDomain S] [DVR S]
      [Algebra S (fz W)] [IsFractionRing S (fz W)] (π:S),
      Irreducible π→gg S (fz W) (aMp S (fz W) π) =
       mOa (-1:ℤ):=fun {S} _ _ _ _ _ π hπ=>by
     let v:H1s S :=
      ⟨mId S,(mId.isMaximal S).isPrime,
       ce S⟩
     change v.valuation (fz W) (aMp S (fz W) π)=_;rw [vOA]
     exact v.intValuation_singleton hπ.ne_zero
      ((iIu π).mp hπ)
    have hm:∀ (e:B ≃+* A) (b:B),
      gg A (fz W) (aMp A (fz W) (e b)) =
       gg B (fz W) (aMp B (fz W) b):=fun e b=>by
     by_cases hb0:b=0
     · rw [hb0,map_zero,map_zero,map_zero,map_zero,map_zero]
     ·
      obtain ⟨ϖ,hϖ⟩:=eIr B
      obtain ⟨n,u,heq⟩:=eUm hb0 hϖ
      rw [heq,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow]
      rw [show gg A (fz W) (aMp A (fz W) (e ↑u))=1 from
        @hval_u A _ _ _ _ _ (Units.map e.toRingHom.toMonoidHom u),
       show gg B (fz W) (aMp B (fz W) ↑u)=1 from
        @hval_u B _ _ _ _ _ u,
       show gg A (fz W) (aMp A (fz W) (e ϖ))=mOa (-1:ℤ) from
        @hval_irr A _ _ _ _ _ (e ϖ) (hϖ.map e.toMulEquiv),
       show gg B (fz W) (aMp B (fz W) ϖ)=mOa (-1:ℤ) from
        @hval_irr B _ _ _ _ _ ϖ hϖ]
    have hval_eq:∀ z:fz W,gg A (fz W) (fu W Q z) =
      gg B (fz W) z:=by
     have ha4:∀ b:B,gg A (fz W) (fu W Q (aMp B (fz W) b)) =
       gg B (fz W) (aMp B (fz W) b):=fun b=>by
      rw [← (hAB b).choose_spec];exact hm eAB b
     intro z
     obtain ⟨b₁,b₂,_,rfl⟩:=dSj (A:=B) z
     rw [map_div₀,map_div₀,map_div₀,ha4 b₁,ha4 b₂]
    have hveq:(e8 W hR).valuation (fz W) (fu W Q f) =
      (e8 W hS_ns).valuation (fz W) f:=by
     rw [← bj W hR,← bj W hS_ns,hval_eq f]
    simp only [gj,f6,hveq]
section FrobAndAlpha
variable {k:Type*} [Field k] [Finite k]
 (W_k:WCr k) [W_k.IsElliptic]
 (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
 [DecidableEq (AgC k)]
private lemma charP_of_natCard_eq_prime {k:Type*} [Field k] [Finite k] {p:ℕ}
  [hp:Fact p.Prime] (hcard:Nat.card k=p):CharP k p:=by
 letI:Fintype k:=Fintype.ofFinite k
 have hfc:Fintype.card k=p:=by rwa [← Nat.card_eq_fintype_card]
 have hdvd:ringChar k∣p:=by
  have h0:(p:k)=0:=by rw [← hfc]; exact FiniteField.cast_card_eq_zero k
  exact (CharP.cast_eq_zero_iff k (ringChar k) p).mp h0
 have h1:(ringChar k).Prime :=
  (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right fun h0=>by
   rw [h0,zero_dvd_iff] at hdvd; exact hp.out.ne_zero hdvd
 have heq:ringChar k=p:=((Nat.dvd_prime hp.out).mp hdvd).resolve_left h1.ne_one;rw [← heq]; exact ringChar.charP k
include hp hcard
private lemma d6 (c:k):(aMp k (AgC k) c)^p =
  aMp k (AgC k) c:=by
 rw [← map_pow]; congr 1
 letI:=Fintype.ofFinite k
 rw [← hcard,Nat.card_eq_fintype_card]; exact FiniteField.pow_card c
lemma fi :
  let W:=W_k.baseChange (AgC k)
  (W.baseChange (fz W)).toAffine.Equation (gl W^p) (gm W^p):=by
 intro W
 haveI:W.IsElliptic :=
  ⟨by
   rw [show W=W_k.baseChange (AgC k) from rfl,wBc,WeierstrassCurve.map_Δ]; exact W_k.isUnit_Δ.map _⟩
 haveI:CharP k p:=charP_of_natCard_eq_prime hcard
 haveI:CharP k p:=charP_of_natCard_eq_prime hcard
 haveI:CharP (AgC k) p :=
  charP_of_injective_algebraMap (aMp k (AgC k)).injective p
 haveI:CharP (fz W) p :=
  charP_of_injective_algebraMap (aMp (AgC k) (fz W)).injective p
 have h0:=(eIf (gl W) (gm W)).mp (dx W).1
 have hp_eq:=congrArg (fun t=>t^p) h0
 rw [eIf]
 have hfix:∀ c:k,(aMp (AgC k) (fz W)
   (aMp k (AgC k) c))^p =
   aMp (AgC k) (fz W) (aMp k (AgC k) c) :=
  fun c=>by rw [← map_pow,d6 p hcard c]
 have hfix_a:∀ a:AgC k,(∃ c:k,aMp k (AgC k) c=a) →
   (aMp (AgC k) (fz W) a)^p =
   aMp (AgC k) (fz W) a:=by rintro _ ⟨c,rfl⟩; exact hfix c
 have h1:∀ a:k,(aMp (AgC k) (fz W) (aMp k (AgC k) a))^p =
   aMp (AgC k) (fz W) (aMp k (AgC k) a):=hfix
 simp only [wBc,WeierstrassCurve.toAffine,ma1,ma2,ma3,ma4,ma6,add_pow_char,mul_pow,← pow_mul,mul_comm p] at hp_eq ⊢
 have hfix':∀ c:k,(aMp (AgC k) (fz W))
   ((aMp k (AgC k)) c)^p =
   (aMp (AgC k) (fz W)) ((aMp k (AgC k)) c):=hfix
 have ha₁:(aMp (AgC k) (fz W)) W.a₁^p =
   (aMp (AgC k) (fz W)) W.a₁:=hfix' W_k.a₁
 have ha₂:(aMp (AgC k) (fz W)) W.a₂^p =
   (aMp (AgC k) (fz W)) W.a₂:=hfix' W_k.a₂
 have ha₃:(aMp (AgC k) (fz W)) W.a₃^p =
   (aMp (AgC k) (fz W)) W.a₃:=hfix' W_k.a₃
 have ha₄:(aMp (AgC k) (fz W)) W.a₄^p =
   (aMp (AgC k) (fz W)) W.a₄:=hfix' W_k.a₄
 have ha₆:(aMp (AgC k) (fz W)) W.a₆^p =
   (aMp (AgC k) (fz W)) W.a₆:=hfix' W_k.a₆
 rw [ha₁,ha₂,ha₃,ha₄,ha₆] at hp_eq;exact hp_eq
lemma da :
  let W:=W_k.baseChange (AgC k)
  fs (F:=AgC k) (gl W^p) (gm W^p):=by
 intro W
 apply ay W
 have hx_ne:gl W≠0:=fun h0=>by
  have:=fd W; rw [h0,d4] at this; omega
 rw [show gd (W:=W) (gl W^p)=(p:ℤ)*gd (W:=W) (gl W) from
  f5 W .zero hx_ne p,fd]
 have hp2:2≤p:=hp.out.two_le; omega
noncomputable def fj :
  let W:=W_k.baseChange (AgC k)
  fz W →ₐ[AgC k] fz W :=
 fc (W_k.baseChange (AgC k))
  (fi W_k p hcard) (da W_k p hcard)
lemma dj :
  fj W_k p hcard (gl (W_k.baseChange (AgC k))) =
   gl (W_k.baseChange (AgC k))^p :=
 df _ _ _
lemma dk :
  fj W_k p hcard (gm (W_k.baseChange (AgC k))) =
   gm (W_k.baseChange (AgC k))^p :=
 dg _ _ _
lemma cv {f:fz (W_k.baseChange (AgC k))} (hf:f≠0) :
  gd (W:=W_k.baseChange (AgC k)) (fj W_k p hcard f) =
   (p:ℤ)*gd (W:=W_k.baseChange (AgC k)) f:=by
 let W:=W_k.baseChange (AgC k)
 have hx_ne:gl W≠0:=fun h0=>by
  have:=fd W; rw [h0,d4] at this; omega
 have hy_ne:gm W≠0:=fun h0=>by
  have:=fe W; rw [h0,d4] at this; omega
 have hord_x:gd (W:=W) (gl W^p)=-(2*(p:ℤ)):=by
  rw [show gd (W:=W) (gl W^p)=(p:ℤ)*gd (W:=W) (gl W) from
   f5 W .zero hx_ne p,fd]; ring
 have h1:gd (W:=W) (gm W^p)=-(3*(p:ℤ)):=by
  rw [show gd (W:=W) (gm W^p)=(p:ℤ)*gd (W:=W) (gm W) from
   f5 W .zero hy_ne p,fe]; ring
 exact ct W (fi W_k p hcard) (da W_k p hcard)
  hp.out.ne_zero hord_x h1 hf
lemma ao (R:(W_k.baseChange (AgC k)).toAffine.Point)
  (f:fz (W_k.baseChange (AgC k))) :
  fj W_k p hcard (fu (W_k.baseChange (AgC k))
   (frobPoint W_k p hcard R) f) =
  fu (W_k.baseChange (AgC k)) R (fj W_k p hcard f):=by
 let W:=W_k.baseChange (AgC k);let Fp:=fj W_k p hcard
 haveI:CharP k p:=charP_of_natCard_eq_prime hcard
 haveI:CharP (AgC k) p :=
  charP_of_injective_algebraMap (aMp k (AgC k)).injective p
 haveI:CharP (fz W) p :=
  charP_of_injective_algebraMap (aMp (AgC k) (fz W)).injective p
 have halg:Fp.comp (f8 W (frobPoint W_k p hcard R)) =
   (f8 W R).comp Fp:=by
  cases R with
  | zero =>
   rw [show frobPoint W_k p hcard WPt.zero=0 from map_zero _]
   exact dy W (by simp [ee,show (WPt.zero:W.toAffine.Point)=0 from rfl])
    (by simp [ee,show (WPt.zero:W.toAffine.Point)=0 from rfl])
  | some x₀ y₀ h₀ =>
   have hφ_eq:frobPoint W_k p hcard (.some x₀ y₀ h₀)=.some (x₀^p) (y₀^p) _:=rfl
   obtain ⟨h1,heq1⟩:=bi W h₀
   have hφ_ns:W.toAffine.Nonsingular (x₀^p) (y₀^p):=by
    cases hf:frobPoint W_k p hcard (.some x₀ y₀ h₀) with
    | zero =>
     have h0:pSm (x₀^p) (y₀^p) _=0:=hf
     cases h0
    | some x' y' h' =>
     have h1:pSm (x₀^p) (y₀^p) _=.some x' y' h':=hf
     injection h1 with hx hy; subst hx; subst hy; exact h'
   obtain ⟨h2,heq2⟩:=bi W hφ_ns
   have hs1:=ed W (.some x₀ y₀ h₀); rw [heq1] at hs1;have hs2:=ed W (frobPoint W_k p hcard (.some x₀ y₀ h₀));rw [hφ_eq,heq2] at hs2
   have hfix:∀ c:k,(aMp (AgC k) (fz W)
     (aMp k (AgC k) c))^p =
     aMp (AgC k) (fz W) (aMp k (AgC k) c) :=
    fun c=>by rw [← map_pow,d6 p hcard c]
   have hxG_ne:gl W≠0:=fun h0=>by
    have:=fd W; rw [h0,d4] at this; omega
   have h5:gl W^p≠aMp (AgC k) (fz W) (x₀^p):=fun heq=>by
    have hord:gd (W:=W) (gl W^p)=(p:ℤ)*gd (W:=W) (gl W) :=
     f5 W .zero hxG_ne p
    rw [fd] at hord
    have h1:gd (W:=W) (gl W^p)=gd (W:=W) (aMp (AgC k) (fz W) (x₀^p)):=by rw [heq]
    rw [hord] at h1
    by_cases h0:x₀^p=0
    · rw [h0,map_zero,d4] at h1; have:=hp.out.two_le; omega
    ·
     rw [show gd (W:=W) (aMp (AgC k) (fz W) (x₀^p))=0 from fa W .zero h0] at h1
     have:=hp.out.two_le; omega
   have h3:gl W≠aMp (AgC k) (fz W) x₀^p:=by
    rw [← map_pow]; exact ec W (x₀^p)
   have h4:∀ u:fz W,(-u)^p=-(u^p):=fun u=>by
    rcases hp.out.eq_two_or_odd with rfl|hodd
    ·
     have h2:(2:fz W)=0:=CharP.cast_eq_zero (fz W) 2
     calc
      (-u)^2=u^2:=by ring
      _ = -(u^2):=by linear_combination u^2*h2
    · exact Odd.neg_pow (Nat.odd_iff.mpr hodd) u
   have h6:∀ u:fz W,(u^2)^p=(u^p)^2:=fun u=>by
    rw [← pow_mul,mul_comm 2 p,pow_mul]
   have h7:Fp (gl W)=gl W^p:=dj W_k p hcard;have h8:Fp (gm W)=gm W^p:=dk W_k p hcard
   have h9:∀ c:k,Fp (aMp (AgC k) (fz W) (aMp k (AgC k) c)) =
     aMp (AgC k) (fz W) (aMp k (AgC k) c) :=
    fun c=>Fp.commutes _
   have hfix_a:∀ c:k,(aMp (AgC k) (fz W) (aMp k (AgC k) c))^p =
     aMp (AgC k) (fz W) (aMp k (AgC k) c):=hfix
   have hFp_x₀p:Fp (aMp (AgC k) (fz W) x₀^p) =
     aMp (AgC k) (fz W) x₀^p:=by
    rw [← map_pow,Fp.commutes,map_pow]
   have hFp_y₀p:Fp (aMp (AgC k) (fz W) y₀^p) =
     aMp (AgC k) (fz W) y₀^p:=by
    rw [← map_pow,Fp.commutes,map_pow]
   have hWa₁:W.a₁=aMp k (AgC k) W_k.a₁:=rfl;have hWa₂:W.a₂=aMp k (AgC k) W_k.a₂:=rfl;have hWa₃:W.a₃=aMp k (AgC k) W_k.a₃:=rfl;have hFa:∀ x y:fz W,Fp (x+y)=Fp x+Fp y:=map_add Fp;have hFs:∀ a b:fz W,Fp (a-b)=Fp a-Fp b:=map_sub Fp;have hFm:∀ x y:fz W,Fp (x*y)=Fp x*Fp y:=map_mul Fp;have ha:∀ (a:fz W) (n:ℕ),Fp (a^n)=Fp a^n:=map_pow Fp;have hFd:∀ a b:fz W,Fp (a/b)=Fp a/Fp b:=map_div₀ Fp;have hFn:∀ a:fz W,Fp (-a)=-Fp a:=map_neg Fp
   have hWa₁':(W.baseChange (fz W)).toAffine.a₁ =
     aMp (AgC k) (fz W) (aMp k (AgC k) W_k.a₁):=rfl
   have hWa₂':(W.baseChange (fz W)).toAffine.a₂ =
     aMp (AgC k) (fz W) (aMp k (AgC k) W_k.a₂):=rfl
   have hWa₃':(W.baseChange (fz W)).toAffine.a₃ =
     aMp (AgC k) (fz W) (aMp k (AgC k) W_k.a₃):=rfl
   have hFp_x₀:Fp (aMp (AgC k) (fz W) x₀) =
     aMp (AgC k) (fz W) x₀:=Fp.commutes x₀
   have hFp_y₀:Fp (aMp (AgC k) (fz W) y₀) =
     aMp (AgC k) (fz W) y₀:=Fp.commutes y₀
   apply dy W
   ·
    simp only [aCa,show f8 W (frobPoint W_k p hcard (.some x₀ y₀ h₀)) (gl W)=_ from hs2.1,h7,map_pow,show f8 W (.some x₀ y₀ h₀) (gl W)=_ from hs1.1];simp only [aXX,sXn,h5,h3,show gl W≠aMp (AgC k) (fz W) x₀ from ec W x₀,↓reduceIte,ne_eq,not_false_eq_true,add_pow_char,sub_pow_char,mul_pow,div_pow,h6];simp only [hFa,hFs,hFm,ha,hFd,h7,h8,hFp_x₀p,hFp_y₀p,hWa₁',hWa₂',h9,hfix_a,hFp_x₀,hFp_y₀]
   ·
    simp only [aCa,show f8 W (frobPoint W_k p hcard (.some x₀ y₀ h₀)) (gm W)=_ from hs2.2,h8,map_pow,show f8 W (.some x₀ y₀ h₀) (gm W)=_ from hs1.2];simp only [aYY,nAY,nYY,aXX,sXn,h5,h3,show gl W≠aMp (AgC k) (fz W) x₀ from ec W x₀,↓reduceIte,ne_eq,not_false_eq_true,add_pow_char,sub_pow_char,mul_pow,div_pow,h4,h6];simp only [hFa,hFs,hFm,ha,hFd,hFn,h7,h8,hFp_x₀p,hFp_y₀p,hWa₁',hWa₂',hWa₃',h9,hfix_a,hFp_x₀,hFp_y₀]
 exact congrArg (fun φ=>φ f) halg
lemma db (R:(W_k.baseChange (AgC k)).toAffine.Point)
  {f:fz (W_k.baseChange (AgC k))} (hf:f≠0) :
  gj (W_k.baseChange (AgC k)) R (fj W_k p hcard f) =
   (p:ℤ)*gj (W_k.baseChange (AgC k)) (frobPoint W_k p hcard R) f:=by
 let W:=W_k.baseChange (AgC k)
 rw [show gj W R (fj W_k p hcard f)=gj W (0+R) (fj W_k p hcard f) by rw [zero_add],← di W R 0 (by simpa [map_zero] using (fj W_k p hcard).injective.ne hf),← ao W_k p hcard R f]
 change gd (W:=W) (fj W_k p hcard (fu W (frobPoint W_k p hcard R) f))=_
 rw [cv W_k p hcard (by simpa [map_zero] using (fu W (frobPoint W_k p hcard R)).injective.ne hf),c9 W (frobPoint W_k p hcard R) hf]
lemma ch :
  Function.Bijective (frobPoint (F:=AgC k) W_k p hcard):=by
 let kbar:=AgC k
 haveI:CharP kbar p:=charP_of_injective_algebraMap (aMp k kbar).injective p
 have hfb:Function.Bijective (fr k kbar p hcard):=by
  constructor
  · exact (fr k kbar p hcard).injective
  ·
   intro y
   have hroot:∃ x:kbar,pEv x (pXX^p-pCC y)=0 :=
    IsAlgClosed.exists_root _ (by
     rw [Polynomial.degree_X_pow_sub_C hp.out.pos]; exact_mod_cast hp.out.ne_zero)
   obtain ⟨x,hx⟩:=hroot
   exact ⟨x,sub_eq_zero.mp (by
    have he:=hx;rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at he
    exact he)⟩
 constructor
 · dsimp only [frobPoint]; exact WPt.map_injective (f:=fr k kbar p hcard)
 ·
  intro P
  cases P with
  | zero=>exact ⟨.zero,rfl⟩
  | some x y hns =>
   obtain ⟨x₀,hx₀⟩:=hfb.2 x
   obtain ⟨y₀,hy₀⟩:=hfb.2 y
   have hns₀:(W_k.baseChange kbar).toAffine.Nonsingular x₀ y₀:=by
    apply eNs.mp
    rw [eIf];apply hfb.1;have h0:=(eIf x y).mp hns.1;rw [← hx₀,← hy₀] at h0;simpa [map_add,map_mul,map_pow,wBc,WeierstrassCurve.toAffine,(fr k kbar p hcard).commutes] using h0
   exact ⟨.some x₀ y₀ hns₀,by
    change pSm (fr k kbar p hcard x₀)
     (fr k kbar p hcard y₀) _=.some x y hns
    congr 1⟩
lemma dc :
  Nat.card (AddMonoidHom.id _-frobPoint (F:=AgC k) W_k p hcard).ker =
   Nat.card W_k.toAffine.Point:=by
 let kbar:=AgC k
 haveI:CharP kbar p:=charP_of_injective_algebraMap (aMp k kbar).injective p
 letI:=Fintype.ofFinite k
 have h3:∀ x:kbar,x^p=x↔x ∈ Set.range (aMp k kbar):=fun x=>by
  constructor
  ·
   intro hx
   have hpoly:(pXX^p-pXX:kbar[X]) =
     ∏ c:k,(pXX-pCC (aMp k kbar c)):=by
    have hdeg:(pXX^p-pXX:kbar[X]).natDegree=Fintype.card k:=by
     rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow,← Nat.card_eq_fintype_card,hcard];rw [Polynomial.natDegree_X,Polynomial.natDegree_X_pow]; exact hp.out.one_lt
    have hmon:(pXX^p-pXX:kbar[X]).Monic:=by
     apply Polynomial.monic_X_pow_sub
     rw [Polynomial.degree_X]; exact_mod_cast hp.out.one_lt
    have h4:∀ c:k,pEv (aMp k kbar c) (pXX^p-pXX)=0 :=
     fun c=>by
      rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,d6 p hcard c,sub_self]
    have h2:(∏ c:k,(pXX-pCC (aMp k kbar c))) ∣
      (pXX^p-pXX):=by
     refine Finset.prod_dvd_of_coprime ?_ fun c _=>Polynomial.dvd_iff_isRoot.mpr (h4 c)
     intro c₁ _ c₂ _ hne
     exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((aMp k kbar).injective.ne hne)))
    obtain ⟨q,hq⟩:=h2
    have h5:q.Monic:=by
     have h6:(∏ c:k,(pXX-pCC (aMp k kbar c))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun c _=>Polynomial.monic_X_sub_C _
     have:=congrArg Polynomial.leadingCoeff hq
     rw [hmon.leadingCoeff,Polynomial.leadingCoeff_mul,h6.leadingCoeff,one_mul] at this;exact this.symm
    have hq_deg:q.natDegree=0:=by
     have h1:=congrArg pNd hq
     rw [hdeg,Polynomial.natDegree_mul
      (Polynomial.monic_prod_of_monic _ _ fun c _=>Polynomial.monic_X_sub_C _).ne_zero
      h5.ne_zero,Polynomial.natDegree_prod_of_monic _ _ fun c _=>Polynomial.monic_X_sub_C _] at h1
     simp at h1; omega
    rw [hq,Polynomial.eq_one_of_monic_natDegree_zero h5 hq_deg,mul_one]
   have h0:pEv x (pXX^p-pXX)=0:=by simp [hx]
   rw [hpoly,Polynomial.eval_prod] at h0
   obtain ⟨c,_,hc⟩:=Finset.prod_eq_zero_iff.mp h0
   exact ⟨c,(sub_eq_zero.mp (by simpa using hc)).symm⟩
  · rintro ⟨c,rfl⟩; exact d6 p hcard c
 letI:DecidableEq k:=Classical.decEq k
 let emb:W_k.toAffine.Point→(AddMonoidHom.id _-frobPoint (F:=AgC k) W_k p hcard).ker:=fun P =>
  ⟨pMp (W':=W_k.toAffine) (Algebra.ofId k kbar) P,by
   rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero]
   cases P with
   | zero=>rfl
   | some x y hns =>
    change pSm (aMp k kbar x) (aMp k kbar y) _ =
     pSm ((aMp k kbar x)^p) ((aMp k kbar y)^p) _
    congr 1 <;> exact (d6 p hcard _).symm⟩
 refine Nat.card_eq_of_bijective emb ⟨fun P Q h =>
  WPt.map_injective (f:=(Algebra.ofId k kbar)) (congrArg Subtype.val h),
  fun ⟨P,hP⟩=>?_⟩ |>.symm
 rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_eq_zero] at hP
 cases P with
 | zero=>exact ⟨.zero,rfl⟩
 | some x y hns =>
  have h7:x^p=x:=by
   change pSm x y hns =
    pSm (x^p) (y^p) _ at hP
   injection hP with hx _; exact hx.symm
  have h8:y^p=y:=by
   change pSm x y hns =
    pSm (x^p) (y^p) _ at hP
   injection hP with _ hy; exact hy.symm
  obtain ⟨x₀,rfl⟩:=(h3 x).mp h7
  obtain ⟨y₀,rfl⟩:=(h3 y).mp h8
  have hns₀:W_k.toAffine.Nonsingular x₀ y₀:=by
   apply eNs.mp
   rw [eIf];apply (aMp k kbar).injective;simpa [map_add,map_mul,map_pow,wBc,WeierstrassCurve.toAffine] using (eIf _ _).mp hns.1
  exact ⟨.some x₀ y₀ hns₀,rfl⟩
lemma dl :
  Finite (AddMonoidHom.id _-frobPoint (F:=AgC k) W_k p hcard).ker:=by
 haveI:Finite W_k.toAffine.Point:=by
  letI:=Fintype.ofFinite k
  exact Finite.of_injective (fun P:W_k.toAffine.Point =>
   match P with|.zero=>none|.some x y _=>some (x,y)) (by
    intro P Q h; cases P <;> cases Q <;> simp_all)
 have hpos:0<Nat.card W_k.toAffine.Point:=Nat.card_pos_iff.mpr ⟨⟨0⟩,inferInstance⟩
 exact Nat.finite_of_card_ne_zero (by rw [dc W_k p hcard]; exact hpos.ne')
end FrobAndAlpha
section MulAndAlpha
lemma fk (W:WCr F) [W.IsElliptic] {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  ∃ x y:fz W,
   ∃ h:(W.baseChange (fz W)).toAffine.Nonsingular x y,
   m•gk W=.some x y h ∧
   gd (W:=W) x=-2∧gd (W:=W) y=-3:=by
 have hI:=b4 W
 have hG:HeliumLT.FormalGroup.InFormal (gf W) (W.baseChange (fz W)) (gk W) :=
  bs W
 have hxG_ne:gl W≠0:=fun h0=>by
  have:=fd W; rw [h0,d4] at this; omega
 have hyG_ne:gm W≠0:=fun h0=>by
  have:=fe W; rw [h0,d4] at this; omega
 have h2:gd (W:=W) (-gl W/gm W)=1:=by
  change gj W .zero (-gl W/gm W)=1;rw [f4 W .zero (neg_ne_zero.mpr hxG_ne) hyG_ne,show gj W .zero (-gl W)=gd (W:=W) (-gl W) from rfl,ft W hxG_ne,show gj W .zero (gm W)=gd (W:=W) (gm W) from rfl,fd,fe]; omega
 set δ:=gf (W:=W) (-gl W/gm W)
 have hδ_lt:δ<1:=(al W (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne)).mp (by omega)
 have hmod:=HeliumLT.FormalGroup.formal_t_nsmul_mod hI hG le_rfl hδ_lt m
 have hvm:gf (W:=W) (m:fz W)=1:=by
  have h1:=fa W .zero hmF;rw [map_natCast] at h1
  rw [aq W (by simpa [map_natCast] using (aMp F (fz W)).injective.ne hmF),show gd (W:=W) (m:fz W)=0 from h1]; simp
 have h3:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) (m•gk W))=δ:=by
  have h4:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) (m•gk W) -
    (m:fz W)*(-gl W/gm W))<gf (W:=W) ((m:fz W)*(-gl W/gm W)):=by
   rw [map_mul,hvm,one_mul]
   exact lt_of_le_of_lt hmod.2.2 (by rw [sq]; exact mul_lt_of_lt_one_right (by
    exact (gf W).ne_zero_iff.mpr (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne) |> zero_lt_iff.mpr) hδ_lt)
  have h:=(gf W).map_add_of_distinct_val (by
   exact h4.ne)
  have hadd:HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) (m•gk W) =
    (m:fz W)*(-gl W/gm W) +
    (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) (m•gk W) -
     (m:fz W)*(-gl W/gm W)):=by ring
  rw [hadd,(gf W).map_add_of_distinct_val h4.ne',max_eq_left h4.le,map_mul,hvm,one_mul]
 cases hmG:m•gk W with
 | zero =>
  have h0:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) (m•gk W))=0:=by
   rw [hmG,← WPt.zero_def,HeliumLT.FormalGroup.paramT_zero,map_zero]
  rw [h0] at h3;exact absurd h3.symm ((gf W).ne_zero_iff.mpr (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne))
 | some x y h =>
  have ht_ord:gd (W:=W) (-x/y)=1:=by
   have hne:-x/y≠0:=by
    intro h0; rw [hmG] at h3; change gf W (-x/y)=δ at h3
    rw [h0,map_zero] at h3;exact ((gf W).ne_zero_iff.mpr (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne)) h3.symm
   rw [a9 W hne 1]
   have h1:gf (W:=W) (-x/y)=δ:=by rwa [hmG] at h3
   rw [h1]; exact (a9 W (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne) 1).mp h2
  have hIn:1<gf (W:=W) x:=by rw [hmG] at hmod; exact hmod.1
  obtain ⟨hx_ord,hy_ord⟩:=ar W h hIn ht_ord
  exact ⟨x,y,h,rfl,hx_ord,hy_ord⟩
noncomputable def gi (W:WCr F) [W.IsElliptic] (m:ℕ) (hm:m≠0) (hmF:(m:F)≠0) :
  fz W →ₐ[F] fz W :=
 let d:=fk W hm hmF
 fc W d.choose_spec.choose_spec.choose.1
  (ay W (by rw [d.choose_spec.choose_spec.choose_spec.2.1]; omega))
lemma fl (W:WCr F) [W.IsElliptic] {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  gi W m hm hmF (gl W)=(fk W hm hmF).choose:=by
 exact df W (fk W hm hmF).choose_spec.choose_spec.choose.1
  (ay W (by rw [(fk W hm hmF).choose_spec.choose_spec.choose_spec.2.1]; omega))
lemma fm (W:WCr F) [W.IsElliptic] {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  gi W m hm hmF (gm W)=(fk W hm hmF).choose_spec.choose:=by
 exact dg W (fk W hm hmF).choose_spec.choose_spec.choose.1
  (ay W (by rw [(fk W hm hmF).choose_spec.choose_spec.choose_spec.2.1]; omega))
lemma eh (W:WCr F) [W.IsElliptic] {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  {f:fz W} (hf:f≠0) :
  gd (W:=W) (gi W m hm hmF f)=gd (W:=W) f:=by
 have hd:=(fk W hm hmF).choose_spec.choose_spec.choose_spec
 have h:=ct W (fk W hm hmF).choose_spec.choose_spec.choose.1
  (ay W (by rw [hd.2.1]; omega)) one_ne_zero
  (by rw [hd.2.1]; norm_num) (by rw [hd.2.2]; norm_num) hf
 rw [show gi W m hm hmF f=fc W (fk W hm hmF).choose_spec.choose_spec.choose.1
  (ay W (by rw [hd.2.1]; omega)) f from rfl,h,Nat.cast_one,one_mul]
lemma bk (W:WCr F) [W.IsElliptic] {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (R:W.toAffine.Point) (f:fz W) :
  gi W m hm hmF (fu W (m•R) f)=fu W R (gi W m hm hmF f):=by
 have halg:(gi W m hm hmF).comp (f8 W (m•R)) =
   (f8 W R).comp (gi W m hm hmF):=by
  have h1:=ed W R;have h2:=ed W (m•R)
  have hmap:pMp (W':=W.toAffine) (gi W m hm hmF)
    (gk W+gb W (m•R)) =
    pMp (W':=W.toAffine) (f8 W R) (m•gk W):=by
   rw [map_add,map_nsmul]
   have hg1:pMp (W':=W.toAffine) (gi W m hm hmF) (gk W) =
     m•gk W:=by
    have hd:=(fk W hm hmF).choose_spec.choose_spec.choose_spec.1
    rw [hd]; change pSm (gi W m hm hmF (gl W))
     (gi W m hm hmF (gm W)) _=_
    congr 1 <;> [exact fl W hm hmF; exact fm W hm hmF]
   have hg2:pMp (W':=W.toAffine) (f8 W R) (gk W) =
     gk W+gb W R:=by
    cases hp:gk W+gb W R with
    | zero=>rw [hp] at h1; exact False.elim h1
    | some x y h =>
     rw [hp] at h1;have hx:f8 W R (gl W)=x:=h1.1;have hy:f8 W R (gm W)=y:=h1.2
     change pSm (f8 W R (gl W))
      (f8 W R (gm W)) _=pSm x y h
     congr 1
   have hq:pMp (W':=W.toAffine) (gi W m hm hmF)
     (gb W R)=gb W R:=by
    cases R with
    | zero=>rfl
    | some x₀ y₀ h₀ =>
     change pSm (gi W m hm hmF (aMp F (fz W) x₀))
       (gi W m hm hmF (aMp F (fz W) y₀)) _ =
      pSm (aMp F (fz W) x₀) (aMp F (fz W) y₀) _
     congr 1 <;> exact (gi W m hm hmF).commutes _
   rw [hg1,map_nsmul,hq,map_nsmul,hg2,← nsmul_add]
  have hd:=(fk W hm hmF).choose_spec.choose_spec.choose_spec.1
  cases hp2:gk W+gb W (m•R) with
  | zero=>rw [hp2] at h2; exact False.elim h2
  | some x₂ y₂ h₂ =>
   rw [hp2,hd] at hmap; rw [hp2] at h2
   change pSm (gi W m hm hmF x₂) (gi W m hm hmF y₂) _ =
    pSm (f8 W R _) (f8 W R _) _ at hmap
   injection hmap with hx hy
   exact dy W
    (by simp only [aCa,h2.1,fl W hm hmF,hx])
    (by simp only [aCa,h2.2,fm W hm hmF,hy])
 exact congrArg (fun φ=>φ f) halg
lemma e3 (W:WCr F) [W.IsElliptic] {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (R:W.toAffine.Point) {f:fz W} (hf:f≠0) :
  gj W R (gi W m hm hmF f)=gj W (m•R) f:=by
 rw [show gj W R (gi W m hm hmF f)=gj W (0+R) (gi W m hm hmF f) by rw [zero_add],← di W R 0 (by simpa [map_zero] using (gi W m hm hmF).injective.ne hf),← bk W hm hmF R f]
 change gd (W:=W) (gi W m hm hmF (fu W (m•R) f))=_
 rw [eh W hm hmF (by simpa [map_zero] using (fu W (m•R)).injective.ne hf),c9 W (m•R) hf]
lemma ba {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  {m:ℕ} (hm:m≠0) (hmF:(m:AgC k)≠0)
  (f:fz (W_k.baseChange (AgC k))) :
  gi (W_k.baseChange (AgC k)) m hm hmF (fj W_k p hcard f) =
  fj W_k p hcard (gi (W_k.baseChange (AgC k)) m hm hmF f):=by
 let W:=W_k.baseChange (AgC k);let M_hom:=gi W m hm hmF;let Fp:=fj W_k p hcard
 haveI:CharP k p:=charP_of_natCard_eq_prime hcard
 haveI:CharP (AgC k) p :=
  charP_of_injective_algebraMap (aMp k (AgC k)).injective p
 haveI:CharP (fz W) p :=
  charP_of_injective_algebraMap (aMp (AgC k) (fz W)).injective p
 have halg:M_hom.comp Fp=Fp.comp M_hom:=by
  have hfix:∀ c:k,(aMp (AgC k) (fz W)
    (aMp k (AgC k) c))^p =
    aMp (AgC k) (fz W) (aMp k (AgC k) c) :=
   fun c=>by rw [← map_pow,d6 p hcard c]
  let φ_f:(W.baseChange (fz W)).toAffine.Point →+
       (W.baseChange (fz W)).toAffine.Point :=
   pMp (W':=W_k.toAffine)
    {
     toRingHom:=frobenius (fz W) p
     commutes':=fun c=>by exact hfix c }
  have hd:=(fk W hm hmF).choose_spec.choose_spec.choose_spec.1
  have hmap_lhs:pMp (W':=W.toAffine) M_hom
    (φ_f (gk W))=φ_f (m•gk W):=by
   have hg:φ_f (gk W)=.some (gl W^p) (gm W^p) (fi W_k p hcard |> eNs.mp):=rfl
   have h1:pMp (W':=W.toAffine) M_hom (gk W)=m•gk W:=by
    rw [hd]; change pSm (M_hom (gl W)) (M_hom (gm W)) _=_
    congr 1 <;> [exact fl W hm hmF; exact fm W hm hmF]
   rw [← h1]
   have h0:∀ Q:(W.baseChange (fz W)).toAffine.Point,
     pMp (W':=W.toAffine) M_hom (φ_f Q) =
     φ_f (pMp (W':=W.toAffine) M_hom Q):=fun Q=>by
    cases Q with
    | zero=>rfl
    | some x y h =>
     change pSm (M_hom (x^p)) (M_hom (y^p)) _ =
      pSm ((M_hom x)^p) ((M_hom y)^p) _
     congr 1 <;> exact map_pow M_hom _ p
   exact h0 (gk W)
  have hmap_rhs:pMp (W':=W.toAffine) Fp (m•gk W) =
    φ_f (m•gk W):=by
   rw [map_nsmul,map_nsmul]
   have:pMp (W':=W.toAffine) Fp (gk W)=φ_f (gk W):=by
    change pSm (Fp (gl W)) (Fp (gm W)) _=_
    congr 1 <;> [exact dj W_k p hcard; exact dk W_k p hcard]
   rw [this]
  have heq_pt:=hmap_lhs.trans hmap_rhs.symm;rw [hd] at heq_pt
  have:M_hom (gl W^p)=Fp (M_hom (gl W))∧M_hom (gm W^p)=Fp (M_hom (gm W)):=by
   have hg:φ_f (gk W)=.some (gl W^p) (gm W^p) _:=rfl;rw [hg] at heq_pt
   change pSm (M_hom (gl W^p)) (M_hom (gm W^p)) _ =
    pSm (Fp _) (Fp _) _ at heq_pt
   injection heq_pt with hx hy
   exact ⟨hx.trans (congrArg Fp (fl W hm hmF).symm),
    hy.trans (congrArg Fp (fm W hm hmF).symm)⟩
  exact dy W
   (by simp only [aCa,show Fp (gl W)=gl W^p from dj W_k p hcard]; exact this.1)
   (by simp only [aCa,show Fp (gm W)=gm W^p from dk W_k p hcard]; exact this.2)
 exact congrArg (fun φ=>φ f) halg
lemma fv {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)] :
  let W:=W_k.baseChange (AgC k)
  ∃ x y:fz W,
   ∃ h:(W.baseChange (fz W)).toAffine.Nonsingular x y,
   gk W - .some (gl W^p) (gm W^p)
    (eNs.mp (fi W_k p hcard)) =
    .some x y h ∧
   gd (W:=W) x=-2∧gd (W:=W) y=-3:=by
 intro W
 have hI:=b4 W
 have hxG_ne:gl W≠0:=fun h0=>by
  have:=fd W; rw [h0,d4] at this; omega
 have hyG_ne:gm W≠0:=fun h0=>by
  have:=fe W; rw [h0,d4] at this; omega
 have h5:=eNs.mp (fi W_k p hcard);let P₁:(W.baseChange (fz W)).toAffine.Point:=gk W
 let P₂:(W.baseChange (fz W)).toAffine.Point :=
  -.some (gl W^p) (gm W^p) h5
 have hP₁:HeliumLT.FormalGroup.InFormal (gf W) (W.baseChange (fz W)) P₁ :=
  bs W
 have hP₂:HeliumLT.FormalGroup.InFormal (gf W) (W.baseChange (fz W)) P₂:=by
  rw [show P₂=-.some (gl W^p) (gm W^p) h5 from rfl,WPt.neg_some];change 1<gf (W:=W) (gl W^p)
  exact (ad W (pow_ne_zero p hxG_ne)).mp (by
   rw [show gd (W:=W) (gl W^p)=(p:ℤ)*gd (W:=W) (gl W) from
    f5 W .zero hxG_ne p,fd]; have:=hp.out.two_le; omega)
 have ht₁_ord:gd (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₁)=1:=by
  change gj W .zero (-gl W/gm W)=1;rw [f4 W .zero (neg_ne_zero.mpr hxG_ne) hyG_ne,show gj W .zero (-gl W)=gd (W:=W) (-gl W) from rfl,ft W hxG_ne,show gj W .zero (gm W)=gd (W:=W) (gm W) from rfl,fd,fe]; omega
 have ht₂_ord:gd (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂)=(p:ℤ):=by
  have h9:gd (W:=W) (-(gl W^p)/gm W^p)=(p:ℤ):=by
   change gj W .zero (-(gl W^p)/gm W^p)=(p:ℤ);rw [f4 W .zero (neg_ne_zero.mpr (pow_ne_zero p hxG_ne)) (pow_ne_zero p hyG_ne),show gj W .zero (-(gl W^p))=gd (W:=W) (-(gl W^p)) from rfl,ft W (pow_ne_zero p hxG_ne),show gd (W:=W) (gl W^p)=(p:ℤ)*gd (W:=W) (gl W) from f5 W .zero hxG_ne p,show gj W .zero (gm W^p)=(p:ℤ)*gd (W:=W) (gm W) from f5 W .zero hyG_ne p,fd,fe]; ring
  have h6:=(HeliumLT.FormalGroup.formal_neg_props hI (P:=.some (gl W^p) (gm W^p) h5)
   (by
     change 1<gf (W:=W) (gl W^p)
     exact (ad W (pow_ne_zero p hxG_ne)).mp (by
      rw [show gd (W:=W) (gl W^p)=(p:ℤ)*gd (W:=W) (gl W) from
       f5 W .zero hxG_ne p,fd]; have:=hp.out.two_le; omega))).2
  have h7:gf (W:=W) (-(gl W^p)/gm W^p) =
    WithZero.coe (mOa (-(p:ℤ))) :=
   (a9 W (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero p hxG_ne)) (pow_ne_zero p hyG_ne)) p).mp h9
  have hδp_lt:gf (W:=W) (-(gl W^p)/gm W^p)<1:=by
   rw [h7,show (1:ℤᵐ⁰)=WithZero.coe (mOa (0:ℤ)) from rfl,wLt,Multiplicative.ofAdd_lt]; have:=hp.out.two_le; omega
  have h3:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂ +
    (-(gl W^p)/gm W^p))<gf (W:=W) (-(gl W^p)/gm W^p) :=
   lt_of_le_of_lt h6.1 (by
    change gf W (-gl W^p/gm W^p)^2<gf W (-gl W^p/gm W^p)
    rw [sq]; exact mul_lt_of_lt_one_right (by rw [h7]; exact WithZero.zero_lt_coe _) hδp_lt)
  have h4:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂) =
    WithZero.coe (mOa (-(p:ℤ))):=by
   have ha:HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂ =
     -(-(gl W^p)/gm W^p) +
     (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂+(-(gl W^p)/gm W^p)):=by ring
   have hb:gf (W:=W) (-(-(gl W^p)/gm W^p)) ≠
     gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂+(-(gl W^p)/gm W^p)):=by
    rw [(gf W).map_neg]; exact h3.ne'
   rw [ha,(gf W).map_add_of_distinct_val hb,(gf W).map_neg,max_eq_left h3.le,h7]
  have hne:HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂≠0:=by
   intro h0; rw [h0,map_zero] at h4; exact WithZero.coe_ne_zero h4.symm
  exact (a9 W hne p).mpr h4
 set δ:=gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₁)
 have hδ_lt:δ<1:=(al W (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne)).mp (by
  change 0<gd (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₁); omega)
 have hδ2_lt:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂)<δ:=by
  have h1:=(a9 W (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne) 1).mp ht₁_ord
  have h2:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) P₂) =
    WithZero.coe (mOa (-(p:ℤ))) :=
   (a9 W (by
    intro h0; rw [h0,d4] at ht₂_ord; have:=hp.out.two_le; omega) p).mp ht₂_ord
  rw [h2,show δ=_ from h1,wLt,Multiplicative.ofAdd_lt]; have:=hp.out.two_le; omega
 have hadd:=HeliumLT.FormalGroup.formal_add_props hI hP₁ hP₂ le_rfl hδ2_lt.le hδ_lt
 have hsum_t:gf (W:=W) (HeliumLT.FormalGroup.paramT (W.baseChange (fz W)) (P₁+P₂))=δ:=by
  have h8:gf (W:=W) (HeliumLT.FormalGroup.paramT _ (P₁+P₂) -
    HeliumLT.FormalGroup.paramT _ P₁)<δ:=by
   rw [show HeliumLT.FormalGroup.paramT _ (P₁+P₂)-HeliumLT.FormalGroup.paramT _ P₁ =
    (HeliumLT.FormalGroup.paramT _ (P₁+P₂) -
     (HeliumLT.FormalGroup.paramT _ P₁+HeliumLT.FormalGroup.paramT _ P₂)) +
    HeliumLT.FormalGroup.paramT _ P₂ by ring]
   exact lt_of_le_of_lt ((gf W).map_add _ _) (max_lt (lt_of_le_of_lt hadd.2.2 (by
    rw [sq]; exact mul_lt_of_lt_one_right (lt_of_le_of_lt zero_le' hδ2_lt) hδ_lt)) hδ2_lt)
  rw [show HeliumLT.FormalGroup.paramT _ (P₁+P₂) =
   HeliumLT.FormalGroup.paramT _ P₁ +
   (HeliumLT.FormalGroup.paramT _ (P₁+P₂)-HeliumLT.FormalGroup.paramT _ P₁) by ring,
   (gf W).map_add_of_distinct_val h8.ne',max_eq_left h8.le]
 rw [show P₁+P₂=gk W - .some (gl W^p) (gm W^p) h5 from (sub_eq_add_neg _ _).symm] at hadd hsum_t
 cases hsub:gk W - .some (gl W^p) (gm W^p) h5 with
 | zero =>
  rw [hsub,← WPt.zero_def,HeliumLT.FormalGroup.paramT_zero,map_zero] at hsum_t;exact absurd hsum_t.symm ((gf W).ne_zero_iff.mpr (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne))
 | some x y h =>
  have hne:-x/y≠0:=fun h0=>by
   rw [hsub] at hsum_t; change gf W (-x/y)=δ at hsum_t; rw [h0,map_zero] at hsum_t;exact ((gf W).ne_zero_iff.mpr (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne)) hsum_t.symm
  have ht_ord:gd (W:=W) (-x/y)=1 :=
   (a9 W hne 1).mpr (by
    rw [show gf W (-x/y)=δ by rwa [hsub] at hsum_t]
    exact (a9 W (div_ne_zero (neg_ne_zero.mpr hxG_ne) hyG_ne) 1).mp ht₁_ord)
  obtain ⟨hx_ord,hy_ord⟩:=ar W h (by rw [hsub] at hadd; exact hadd.1) ht_ord
  exact ⟨x,y,h,rfl,hx_ord,hy_ord⟩
noncomputable def f9 {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)] :
  fz (W_k.baseChange (AgC k)) →ₐ[AgC k]
  fz (W_k.baseChange (AgC k)) :=
 let d:=fv W_k p hcard
 fc (W_k.baseChange (AgC k)) d.choose_spec.choose_spec.choose.1
  (ay _ (by rw [d.choose_spec.choose_spec.choose_spec.2.1]; omega))
lemma ei {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)] :
  f9 W_k p hcard (gl (W_k.baseChange (AgC k))) =
   (fv W_k p hcard).choose:=by
 exact df _ (fv W_k p hcard).choose_spec.choose_spec.choose.1
  (ay _ (by rw [(fv W_k p hcard).choose_spec.choose_spec.choose_spec.2.1]; omega))
lemma ej {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)] :
  f9 W_k p hcard (gm (W_k.baseChange (AgC k))) =
   (fv W_k p hcard).choose_spec.choose:=by
 exact dg _ (fv W_k p hcard).choose_spec.choose_spec.choose.1
  (ay _ (by rw [(fv W_k p hcard).choose_spec.choose_spec.choose_spec.2.1]; omega))
lemma d1 {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  {f:fz (W_k.baseChange (AgC k))} (hf:f≠0) :
  gd (W:=W_k.baseChange (AgC k)) (f9 W_k p hcard f) =
   gd (W:=W_k.baseChange (AgC k)) f:=by
 have hd:=(fv W_k p hcard).choose_spec.choose_spec.choose_spec
 have h:=ct _ (fv W_k p hcard).choose_spec.choose_spec.choose.1
  (ay _ (by rw [hd.2.1]; omega)) one_ne_zero
  (by rw [hd.2.1]; norm_num) (by rw [hd.2.2]; norm_num) hf
 rw [show f9 W_k p hcard f=fc _ (fv W_k p hcard).choose_spec.choose_spec.choose.1
  (ay _ (by rw [hd.2.1]; omega)) f from rfl,h,Nat.cast_one,one_mul]
lemma a3 {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  (R:(W_k.baseChange (AgC k)).toAffine.Point)
  (f:fz (W_k.baseChange (AgC k))) :
  f9 W_k p hcard (fu (W_k.baseChange (AgC k))
   (R-frobPoint W_k p hcard R) f) =
  fu (W_k.baseChange (AgC k)) R (f9 W_k p hcard f):=by
 let W:=W_k.baseChange (AgC k);let A_hom:=f9 W_k p hcard
 haveI:CharP k p:=charP_of_natCard_eq_prime hcard
 haveI:CharP (AgC k) p :=
  charP_of_injective_algebraMap (aMp k (AgC k)).injective p
 haveI:CharP (fz W) p :=
  charP_of_injective_algebraMap (aMp (AgC k) (fz W)).injective p
 have halg:A_hom.comp (f8 W (R-frobPoint W_k p hcard R)) =
   (f8 W R).comp A_hom:=by
  have hfix:∀ c:k,(aMp (AgC k) (fz W)
    (aMp k (AgC k) c))^p =
    aMp (AgC k) (fz W) (aMp k (AgC k) c) :=
   fun c=>by rw [← map_pow,d6 p hcard c]
  let φ_f:(W.baseChange (fz W)).toAffine.Point →+
       (W.baseChange (fz W)).toAffine.Point :=
   pMp (W':=W_k.toAffine)
    {
     toRingHom:=frobenius (fz W) p
     commutes':=fun c=>hfix c }
  have hd:=(fv W_k p hcard).choose_spec.choose_spec.choose_spec.1;have h1:=ed W R;have h2:=ed W (R-frobPoint W_k p hcard R)
  have hmap_lhs:pMp (W':=W.toAffine) A_hom
    (gk W+gb W (R-frobPoint W_k p hcard R)) =
    (gk W - φ_f (gk W))+gb W (R-frobPoint W_k p hcard R):=by
   rw [map_add]
   have hg:pMp (W':=W.toAffine) A_hom (gk W) =
     gk W - φ_f (gk W):=by
    have hfp:φ_f (gk W)=.some (gl W^p) (gm W^p)
      (eNs.mp (fi W_k p hcard)):=rfl
    rw [hfp,hd]; change pSm (A_hom (gl W)) (A_hom (gm W)) _=_
    congr 1 <;> [exact ei W_k p hcard; exact ej W_k p hcard]
   have hq:pMp (W':=W.toAffine) A_hom
     (gb W (R-frobPoint W_k p hcard R)) =
     gb W (R-frobPoint W_k p hcard R):=by
    cases hS:R-frobPoint W_k p hcard R with
    | zero=>rfl
    | some x₀ y₀ h₀ =>
     change pSm (A_hom (aMp _ _ x₀)) (A_hom (aMp _ _ y₀)) _ =
      pSm (aMp _ _ x₀) (aMp _ _ y₀) _
     congr 1 <;> exact A_hom.commutes _
   rw [hg,hq]
  have hmap_rhs:pMp (W':=W.toAffine) (f8 W R)
    (gk W - φ_f (gk W)) =
    (gk W - φ_f (gk W))+gb W (R-frobPoint W_k p hcard R):=by
   rw [map_sub]
   have hg:pMp (W':=W.toAffine) (f8 W R) (gk W) =
     gk W+gb W R:=by
    cases hp:gk W+gb W R with
    | zero=>rw [hp] at h1; exact False.elim h1
    | some x y h =>
     rw [hp] at h1;have hx:f8 W R (gl W)=x:=h1.1;have hy:f8 W R (gm W)=y:=h1.2
     change pSm (f8 W R (gl W))
      (f8 W R (gm W)) _=pSm x y h
     congr 1
   have hφ_comm:pMp (W':=W.toAffine) (f8 W R)
     (φ_f (gk W))=φ_f (gk W+gb W R):=by
    rw [← hg]
    change pSm (f8 W R (gl W^p)) (f8 W R (gm W^p)) _ =
     pSm ((f8 W R (gl W))^p) ((f8 W R (gm W))^p) _
    congr 1 <;> exact map_pow (f8 W R) _ p
   have hφ_const:φ_f (gb W R)=gb W (frobPoint W_k p hcard R):=by
    cases R with
    | zero=>rfl
    | some x₀ y₀ h₀ =>
     change pSm ((aMp (AgC k) (fz W) x₀)^p)
       ((aMp (AgC k) (fz W) y₀)^p) _ =
      pSm (aMp (AgC k) (fz W) (x₀^p))
       (aMp (AgC k) (fz W) (y₀^p)) _
     congr 1 <;> exact (map_pow _ _ p).symm
   rw [hg,hφ_comm,map_add,hφ_const,map_sub]; abel
  have heq_pt:=hmap_lhs.trans hmap_rhs.symm
  cases hp2:gk W+gb W (R-frobPoint W_k p hcard R) with
  | zero=>rw [hp2] at h2; exact False.elim h2
  | some x₂ y₂ h₂ =>
   have hfp:φ_f (gk W)=.some (gl W^p) (gm W^p)
     (eNs.mp (fi W_k p hcard)):=rfl
   rw [hfp] at heq_pt; rw [hp2,hd] at heq_pt; rw [hp2] at h2
   change pSm (A_hom x₂) (A_hom y₂) _ =
    pSm (f8 W R _) (f8 W R _) _ at heq_pt
   injection heq_pt with hx hy
   exact dy W
    (by
     simp only [aCa,h2.1,hx]
     exact congrArg (f8 W R) (ei W_k p hcard).symm)
    (by
     simp only [aCa,h2.2,hy]
     exact congrArg (f8 W R) (ej W_k p hcard).symm)
 exact congrArg (fun φ=>φ f) halg
lemma d7 {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  (R:(W_k.baseChange (AgC k)).toAffine.Point)
  {f:fz (W_k.baseChange (AgC k))} (hf:f≠0) :
  gj (W_k.baseChange (AgC k)) R (f9 W_k p hcard f) =
   gj (W_k.baseChange (AgC k)) (R-frobPoint W_k p hcard R) f:=by
 let W:=W_k.baseChange (AgC k)
 rw [show gj W R (f9 W_k p hcard f)=gj W (0+R) (f9 W_k p hcard f) by rw [zero_add],← di W R 0 (by simpa [map_zero] using (f9 W_k p hcard).injective.ne hf),← a3 W_k p hcard R f]
 change gd (W:=W) (f9 W_k p hcard (fu W (R-frobPoint W_k p hcard R) f))=_
 rw [d1 W_k p hcard (by simpa [map_zero] using (fu W (R-frobPoint W_k p hcard R)).injective.ne hf),c9 W (R-frobPoint W_k p hcard R) hf]
lemma b5 {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  {m:ℕ} (hm:m≠0) (hmF:(m:AgC k)≠0)
  (f:fz (W_k.baseChange (AgC k))) :
  gi (W_k.baseChange (AgC k)) m hm hmF (f9 W_k p hcard f) =
  f9 W_k p hcard (gi (W_k.baseChange (AgC k)) m hm hmF f):=by
 let W:=W_k.baseChange (AgC k);let M_hom:=gi W m hm hmF;let A_hom:=f9 W_k p hcard
 haveI:CharP k p:=charP_of_natCard_eq_prime hcard
 haveI:CharP (AgC k) p :=
  charP_of_injective_algebraMap (aMp k (AgC k)).injective p
 haveI:CharP (fz W) p :=
  charP_of_injective_algebraMap (aMp (AgC k) (fz W)).injective p
 have halg:M_hom.comp A_hom=A_hom.comp M_hom:=by
  have hfix:∀ c:k,(aMp (AgC k) (fz W)
    (aMp k (AgC k) c))^p =
    aMp (AgC k) (fz W) (aMp k (AgC k) c) :=
   fun c=>by rw [← map_pow,d6 p hcard c]
  let φ_f:(W.baseChange (fz W)).toAffine.Point →+
      (W.baseChange (fz W)).toAffine.Point :=
   pMp (W':=W_k.toAffine)
    {
     toRingHom:=frobenius (fz W) p
     commutes':=fun c=>hfix c }
  have hdM:=(fk W hm hmF).choose_spec.choose_spec.choose_spec.1;have hdA:=(fv W_k p hcard).choose_spec.choose_spec.choose_spec.1
  have h0:pMp (W':=W.toAffine) M_hom (gk W)=m•gk W:=by
   rw [hdM]; change pSm (M_hom (gl W)) (M_hom (gm W)) _=_
   congr 1 <;> [exact fl W hm hmF; exact fm W hm hmF]
  have h1:pMp (W':=W.toAffine) A_hom (gk W) =
    gk W - φ_f (gk W):=by
   have hfp:φ_f (gk W)=.some (gl W^p) (gm W^p)
     (eNs.mp (fi W_k p hcard)):=rfl
   rw [hfp,hdA]; change pSm (A_hom (gl W)) (A_hom (gm W)) _=_
   congr 1 <;> [exact ei W_k p hcard; exact ej W_k p hcard]
  have hcomm_φ:∀ (ψ:fz W →ₐ[AgC k] fz W),
    pMp (W':=W.toAffine) ψ (φ_f (gk W)) =
    φ_f (pMp (W':=W.toAffine) ψ (gk W)):=fun ψ=>by
   change pSm (ψ (gl W^p)) (ψ (gm W^p)) _ =
    pSm ((ψ (gl W))^p) ((ψ (gm W))^p) _
   congr 1 <;> exact map_pow ψ _ p
  have hlhs:pMp (W':=W.toAffine) M_hom
    (gk W - φ_f (gk W))=m•(gk W - φ_f (gk W)):=by
   rw [map_sub,hcomm_φ,h0,map_nsmul φ_f,← nsmul_sub]
  have hrhs:pMp (W':=W.toAffine) A_hom
    (m•gk W)=m•(gk W - φ_f (gk W)):=by
   rw [map_nsmul,h1]
  have heq_pt:=hlhs.trans hrhs.symm
  have hfp:φ_f (gk W)=.some (gl W^p) (gm W^p)
    (eNs.mp (fi W_k p hcard)):=rfl
  rw [hfp,hdA,hdM] at heq_pt
  change pSm (M_hom _) (M_hom _) _ =
   pSm (A_hom _) (A_hom _) _ at heq_pt
  injection heq_pt with hx hy
  exact dy W
   (by
     simp only [aCa,show A_hom (gl W)=_ from ei W_k p hcard,show M_hom (gl W)=_ from fl W hm hmF]; exact hx)
   (by
     simp only [aCa,show A_hom (gm W)=_ from ej W_k p hcard,show M_hom (gm W)=_ from fm W hm hmF]; exact hy)
 exact congrArg (fun φ=>φ f) halg
private lemma ci (W:WCr F) [W.IsElliptic]
  {x y:F} (h:W.toAffine.Nonsingular x y) {f:fz W} (hf:f≠0) :
  0≤gj W (.some x y h) f↔(e8 W h).valuation (fz W) f≤1:=by
 have hv:(e8 W h).valuation (fz W) f≠0 :=
  ((e8 W h).valuation (fz W)).ne_zero_iff.mpr hf
 change 0≤f6 W h f↔_;rw [f6,dif_neg hv]
 obtain ⟨γ,hγ⟩:=wNz.mp hv
 have hu:wUz hv=γ:=wCi (by rw [wCu,hγ])
 rw [hu,← hγ,show (1:ℤᵐ⁰)=WithZero.coe (1:Multiplicative ℤ) from rfl,wLe,show γ=mOa (mTa γ) from (ofAdd_toAdd γ).symm,show (1:Multiplicative ℤ)=mOa 0 from rfl,Multiplicative.ofAdd_le];simp only [toAdd_ofAdd]; omega
private lemma dm (W:WCr F) [W.IsElliptic]
  {x y:F} (h:W.toAffine.Nonsingular x y) {f:fz W} (hf:f≠0) :
  0<gj W (.some x y h) f↔(e8 W h).valuation (fz W) f<1:=by
 have hv:(e8 W h).valuation (fz W) f≠0 :=
  ((e8 W h).valuation (fz W)).ne_zero_iff.mpr hf
 change 0<f6 W h f↔_;rw [f6,dif_neg hv]
 obtain ⟨γ,hγ⟩:=wNz.mp hv
 have hu:wUz hv=γ:=wCi (by rw [wCu,hγ])
 rw [hu,← hγ,show (1:ℤᵐ⁰)=WithZero.coe (1:Multiplicative ℤ) from rfl,wLt,show γ=mOa (mTa γ) from (ofAdd_toAdd γ).symm,show (1:Multiplicative ℤ)=mOa 0 from rfl,Multiplicative.ofAdd_lt];simp only [toAdd_ofAdd]; omega
private lemma b6 (W:WCr F) [W.IsElliptic]
  {x y:F} (h:W.toAffine.Nonsingular x y) {f:fz W} (hf:f≠0) :
  gj W (.some x y h) f=0↔(e8 W h).valuation (fz W) f=1:=by
 have hv:(e8 W h).valuation (fz W) f≠0 :=
  ((e8 W h).valuation (fz W)).ne_zero_iff.mpr hf
 change f6 W h f=0↔_;rw [f6,dif_neg hv]
 obtain ⟨γ,hγ⟩:=wNz.mp hv
 have hu:wUz hv=γ:=wCi (by rw [wCu,hγ])
 rw [hu,← hγ,show (1:ℤᵐ⁰)=WithZero.coe (1:Multiplicative ℤ) from rfl,WithZero.coe_inj,show γ=mOa (mTa γ) from (ofAdd_toAdd γ).symm,show (1:Multiplicative ℤ)=mOa 0 from rfl,Equiv.apply_eq_iff_eq];simp only [toAdd_ofAdd]; omega
private lemma cj (W:WCr F) [W.IsElliptic]
  {x₁ y₁ x₂ y₂:F} (h₁:W.toAffine.Nonsingular x₁ y₁) (h₂:W.toAffine.Nonsingular x₂ y₂)
  (heq:(e8 W h₁).asIdeal=(e8 W h₂).asIdeal) :
  x₁=x₂∧y₁=y₂:=by
 have hval₁:(W.toAffine.polynomial.eval (C y₁)).eval x₁=0:=by
  change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
   C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
   (C y₁)).eval x₁=0
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  linear_combination (W.toAffine.equation_iff x₁ y₁).mp h₁.1
 let ev:fw W →ₐ[F] F :=
  (qXY hval₁).toAlgHom.comp
   (Ideal.Quotient.mkₐ F (e8 W h₁).asIdeal)
 have hker:∀ z ∈ (e8 W h₁).asIdeal,ev z=0:=fun z hz=>by
  change (qXY hval₁)
   (qMk (WCR.XYIdeal W.toAffine x₁ (C y₁)) z)=0
  have hq:qMk (WCR.XYIdeal W.toAffine x₁ (C y₁)) z=0 :=
   qZr.mpr hz
  rw [hq,map_zero]
 have hx:x₁=x₂:=by
  have hm:cXX W.toAffine x₂ ∈ (e8 W h₁).asIdeal:=by
   rw [heq]; exact iSs (Or.inl rfl)
  have h0:=hker _ hm
  have hsub:cXX W.toAffine x₂ =
    cMk W.toAffine (C X)-aMp F _ x₂:=by
   simp [cXX,map_sub]; rfl
  rw [hsub,map_sub,ev.commutes] at h0;have hevX:ev (cMk W.toAffine (C X))=x₁:=ff hval₁;rw [hevX] at h0; exact sub_eq_zero.mp h0
 have hy:y₁=y₂:=by
  have hm:WCR.YClass W.toAffine (C y₂) ∈ (e8 W h₁).asIdeal:=by
   rw [heq]; exact iSs (Or.inr rfl)
  have h0:=hker _ hm
  have hsub:WCR.YClass W.toAffine (C y₂) =
    cMk W.toAffine Y-aMp F _ y₂:=by
   simp [WCR.YClass,map_sub]; rfl
  rw [hsub,map_sub,ev.commutes] at h0;have hevY:ev (cMk W.toAffine Y)=y₁:=fh hval₁;rw [hevY] at h0; exact sub_eq_zero.mp h0
 exact ⟨hx,hy⟩
private lemma el (W:WCr F) [W.IsElliptic] (x:F) :
  ∃ y:F,W.toAffine.Nonsingular x y:=by
 let p:F[X]:=X^2+C (W.a₁*x+W.a₃)*X-C (x^3+W.a₂*x^2+W.a₄*x+W.a₆)
 have hp_deg:p.natDegree=2:=by
  have h1:(X^2+C (W.a₁*x+W.a₃)*X:F[X]).natDegree=2:=by
   rw [natDegree_add_eq_left_of_natDegree_lt]
   · simp
   · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h1,natDegree_C]; norm_num),h1]
 have hp_ne:p.degree≠0:=by rw [degree_eq_natDegree (by intro h; simp [h] at hp_deg),hp_deg]; norm_num
 obtain ⟨y,hy⟩:=IsAlgClosed.exists_root p hp_ne
 refine ⟨y,eNs.mp ?_⟩
 rw [eIf];simp only [p,IsRoot.def,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X] at hy
 linear_combination hy
private lemma cw (W:WCr F) [W.IsElliptic]
  {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  ∃ a b:F[X],IsCoprime a b∧b≠0∧max a.natDegree b.natDegree=m^2 ∧
   pAe (gl W) b*gi W m hm hmF (gl W)=pAe (gl W) a:=by
 have hne_aeval:∀ p:F[X],p≠0→pAe (gl W) p≠0:=fun p hp =>
  (dh W (by norm_num) (fd W) hp).1
 let ιX:RatFunc F →ₐ[F] fz W :=
  RatFunc.liftAlgHom (pAe (gl W)) fun p hp =>
   mem_nonZeroDivisors_of_ne_zero (hne_aeval p (nonZeroDivisors.ne_zero hp))
 have hιX_poly:∀ p:F[X],ιX (aMp F[X] (RatFunc F) p)=pAe (gl W) p :=
  fun p=>by
   simpa [ιX,map_one,div_one] using RatFunc.liftAlgHom_apply_div (pAe (gl W)) _ p 1
 have hgen:=eb W ιX (by simpa using hιX_poly pXX)
 obtain ⟨a,b,⟨hcop,c,hc,hrep⟩,hdeg⟩ :=
  HeliumLT.Height.exists_hasRatX_nsmul_gen (W:=W) (ι:=ιX) (gk W) hgen m
 have hd:=(fk W hm hmF).choose_spec.choose_spec.choose_spec.1;have h0:=hrep 0;have h1:=hrep 1;simp only [mCz,mCo,Matrix.head_cons,hιX_poly] at h0 h1
 cases hm_pt:m•gk W with
 | zero=>exact absurd hm_pt (by rw [hd]; simp)
 | some x' y' h' =>
  have h0':(pSm x' y' h').xRep 0=c*pAe (gl W) a:=by
   rw [← hm_pt]; exact h0
  have h1':(pSm x' y' h').xRep 1=c*pAe (gl W) b:=by
   rw [← hm_pt]; exact h1
  clear h0 h1
  rename_i h_unused
  have _:=h_unused;simp only [WPt.xRep,mCz,mCo,Matrix.head_cons] at h0' h1'
  have hb_ne:pAe (gl W) b≠0:=fun hb0=>by
   rw [hb0,mul_zero] at h1'; exact one_ne_zero h1'
  have hb:b≠0:=fun hb0=>hb_ne (by simp [hb0])
  have hx_eq:gi W m hm hmF (gl W)=x':=by
   have hs:=fl W hm hmF
   have hd':pSm x' y' h' =
     .some (fk W hm hmF).choose (fk W hm hmF).choose_spec.choose
      (fk W hm hmF).choose_spec.choose_spec.choose:=by
    rw [← hm_pt]; exact hd
   injection hd' with hx _
   rw [hs,hx]
  refine ⟨a,b,hcop,hb,by simpa [HeliumLT.Height.pairHeight] using hdeg,?_⟩
  rw [hx_eq]
  calc
   pAe (gl W) b*x'
    = (c*pAe (gl W) b)*x'*c⁻¹:=by field_simp [hc]
   _ = 1*x'*c⁻¹:=by rw [← h1']
   _ = (c*pAe (gl W) a)*c⁻¹:=by rw [one_mul,h0']
   _ = pAe (gl W) a:=by field_simp [hc]
set_option maxHeartbeats 800000 in
private lemma bl (W:WCr F) [W.IsElliptic]
  {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  let K₀:IntermediateField F (fz W):=(gi W m hm hmF).fieldRange
  FiniteDimensional K₀ (fz W) ∧
   Module.finrank K₀ (fz W)=m^2 ∧
   Algebra.IsSeparable K₀ (fz W):=by
 classical
 set ψ:=gi W m hm hmF;set K₀:IntermediateField F (fz W):=ψ.fieldRange
 obtain ⟨a,b,hcop,hb,hdeg,hrel⟩:=cw W hm hmF
 set d:=m^2;have hd_pos:0<d:=pow_pos (Nat.pos_of_ne_zero hm) 2
 have hb_ne:pAe (gl W) b≠0:=by
  intro h0; exact (by
   have:=hrel; rw [h0,zero_mul] at this
   have ha0:a=0:=by
    have ⟨u,v,huv⟩:=hcop
    have h1:=congrArg (pAe (gl W)) huv;simp only [map_add,map_mul,map_one,h0,this.symm,mul_zero,add_zero] at h1;exact absurd h1 zero_ne_one
   subst ha0; exact False.elim (by
    have:IsCoprime (0:F[X]) b:=hcop
    have hb_unit:IsUnit b:=isCoprime_zero_left.mp this;have hdeg0:b.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit hb_unit
    simp [hdeg0] at hdeg; omega))
 set E₀:IntermediateField F (fz W):=iAd F {ψ (gl W)}
 set E₁:IntermediateField F (fz W):=iAd F {gl W}
 have hE₀_le_E₁:E₀≤E₁:=by
  rw [IntermediateField.adjoin_le_iff]; intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
  have:ψ (gl W)=pAe (gl W) a/pAe (gl W) b :=
   eq_div_of_mul_eq hb_ne (by rw [mul_comm]; exact hrel)
  rw [this]
  have h5:∀ r:F[X],pAe (gl W) r ∈ E₁:=fun r=>by
   induction r using pIo with
   | add p q hp hq=>rw [map_add]; exact add_mem hp hq
   | monomial n c =>
    rw [← pCm,map_mul,map_pow,pAC,Polynomial.aeval_X]
    exact mul_mem (E₁.algebraMap_mem c) (pow_mem (iSa F {gl W} rfl) n)
  exact div_mem (h5 a) (h5 b)
 have hE₀_le_K₀:E₀≤K₀:=by
  rw [IntermediateField.adjoin_le_iff]; intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
  exact ⟨gl W,rfl⟩
 letI:Algebra E₀ E₁:=IntermediateField.inclusion hE₀_le_E₁ |>.toRingHom.toAlgebra
 letI:Algebra E₀ K₀:=IntermediateField.inclusion hE₀_le_K₀ |>.toRingHom.toAlgebra
 letI:IsScalarTower E₀ E₁ (fz W):=IsScalarTower.of_algebraMap_eq' rfl
 letI:IsScalarTower E₀ K₀ (fz W):=IsScalarTower.of_algebraMap_eq' rfl
 have hfin_L_E₁:Module.finrank E₁ (fz W)=2:=by
  have ha8:iAd E₁ ({gm W}:Set (fz W))=⊤:=by
   rw [eq_top_iff]; intro z _
   obtain ⟨c₁,c₂,hc₂,rfl⟩:=dSj (A:=fw W) z
   have hmem:∀ c:fw W,aMp (fw W) (fz W) c ∈
     iAd E₁ ({gm W}:Set (fz W)):=fun c=>by
    induction c using AdjoinRoot.induction_on with
    | ih p =>
     induction p using pIo with
     | add p q hp hq=>rw [map_add,map_add]; exact add_mem hp hq
     | monomial n r =>
      rw [← pCm,map_mul,map_pow,map_mul,map_pow]
      refine mul_mem ?_ (pow_mem (iSa E₁ {gm W} rfl) n)
      have ht:aMp F[X] (fz W) r ∈ E₁:=by
       induction r using pIo with
       | add p q hp hq=>rw [map_add]; exact add_mem hp hq
       | monomial k c =>
        rw [← pCm,map_mul,map_pow]
        exact mul_mem (E₁.algebraMap_mem c) (pow_mem (iSa F {gl W} rfl) k)
      exact (iAd E₁ {gm W}).algebraMap_mem ⟨aMp F[X] (fz W) r,ht⟩
   exact div_mem (hmem c₁) (hmem c₂)
  have ha9:∃ f:E₁[X],f.Monic∧f.natDegree=2∧pAe (gm W) f=0:=by
   let x₁:E₁:=⟨gl W,iSa F {gl W} rfl⟩
   let f:E₁[X]:=X^2+C (aMp F E₁ W.a₁*x₁+aMp F E₁ W.a₃)*X -
    C (x₁^3+aMp F E₁ W.a₂*x₁^2+aMp F E₁ W.a₄*x₁+aMp F E₁ W.a₆)
   refine ⟨f,?_,?_,?_⟩
   ·
    have hlt1:(C (aMp F E₁ W.a₁*x₁+aMp F E₁ W.a₃)*X:E₁[X]).degree<(X^2:E₁[X]).degree :=
     lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
    have hlt2:(C (x₁^3+aMp F E₁ W.a₂*x₁^2+aMp F E₁ W.a₄*x₁+aMp F E₁ W.a₆):E₁[X]).degree <
      (X^2+C (aMp F E₁ W.a₁*x₁+aMp F E₁ W.a₃)*X:E₁[X]).degree:=by
     rw [Polynomial.degree_add_eq_left_of_degree_lt hlt1]
     exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    exact (Polynomial.monic_X_pow 2 |>.add_of_left hlt1).sub_of_left hlt2
   ·
    have h1:(X^2+C (aMp F E₁ W.a₁*x₁+aMp F E₁ W.a₃)*X:E₁[X]).natDegree=2:=by
     rw [natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp))]; simp
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [h1,natDegree_C]; norm_num),h1]
   ·
    have heq:=(eIf (gl W) (gm W)).mp (dx W).1;simp only [f,map_sub,map_add,map_mul,map_pow,pAC,Polynomial.aeval_X]
    change gm W^2+(aMp F (fz W) W.a₁*gl W+aMp F (fz W) W.a₃)*gm W -
     (gl W^3+aMp F (fz W) W.a₂*gl W^2 +
      aMp F (fz W) W.a₄*gl W+aMp F (fz W) W.a₆)=0
    simp only [wBc,WeierstrassCurve.toAffine,ma1,ma2,ma3,ma4,ma6] at heq
    linear_combination heq
  obtain ⟨f,hf_monic,hf_deg,hf_root⟩:=ha9
  have hv:gm W ∉ E₁:=by
   intro hmem
   have hpos:gd (W:=W) (gm W)=-3:=fe W
   have hne_aeval:∀ p:F[X],p≠0→pAe (gl W) p≠0:=fun p hp =>
    (dh W (by norm_num) (fd W) hp).1
   let ιX:RatFunc F →ₐ[F] fz W :=
    RatFunc.liftAlgHom (pAe (gl W)) fun p hp =>
     mem_nonZeroDivisors_of_ne_zero (hne_aeval p (nonZeroDivisors.ne_zero hp))
   have h6:E₁≤ιX.fieldRange:=by
    rw [IntermediateField.adjoin_le_iff]; intro z hz; rw [Set.mem_singleton_iff] at hz; subst hz
    exact ⟨aMp F[X] (RatFunc F) pXX,by
     have h:=RatFunc.liftAlgHom_apply_div (pAe (gl W))
      (fun p hp=>mem_nonZeroDivisors_of_ne_zero (hne_aeval p (nonZeroDivisors.ne_zero hp))) pXX 1
     simpa [ιX,map_one,div_one] using h⟩
   obtain ⟨r,hr⟩:=h6 hmem
   obtain ⟨p,q,hq,rfl⟩:=dSj (A:=F[X]) r
   have hq0:q≠0:=nonZeroDivisors.ne_zero hq
   have hp0:p≠0:=fun h0=>by
    rw [h0,map_zero,zero_div,map_zero] at hr;rw [← hr,d4] at hpos; omega
   have hx:=(dh W (by norm_num) (fd W) hp0).2
   have hy:=(dh W (by norm_num) (fd W) hq0).2
   have hpa:=hne_aeval p hp0;have hqa:=hne_aeval q hq0
   have hr':pAe (gl W) p/pAe (gl W) q=gm W:=by
    have h:=RatFunc.liftAlgHom_apply_div (pAe (gl W))
     (fun p hp=>mem_nonZeroDivisors_of_ne_zero (hne_aeval p (nonZeroDivisors.ne_zero hp))) p q
    exact h.symm.trans hr
   rw [← hr',show gd (W:=W) (pAe (gl W) p/pAe (gl W) q) =
     gd (W:=W) (pAe (gl W) p)-gd (W:=W) (pAe (gl W) q) from
     f4 W .zero hpa hqa,hx,hy] at hpos
   omega
  have h9:(minpoly E₁ (gm W)).natDegree=2:=by
   have hdvd:minpoly E₁ (gm W)∣f:=minpoly.dvd E₁ (gm W) hf_root
   have hle:(minpoly E₁ (gm W)).natDegree≤2 :=
    hf_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hf_monic.ne_zero
   have hge:2≤(minpoly E₁ (gm W)).natDegree:=by
    by_contra hlt; push_neg at hlt
    have hpos:0<(minpoly E₁ (gm W)).natDegree :=
     minpoly.natDegree_pos ⟨f,hf_monic,hf_root⟩
    have h1:(minpoly E₁ (gm W)).natDegree=1:=by omega
    have h7:gm W ∈ E₁:=by
     have hm1:=minpoly.monic ⟨f,hf_monic,hf_root⟩
     have heq:=Polynomial.eq_X_add_C_of_natDegree_le_one h1.le;have hroot:=minpoly.aeval E₁ (gm W);rw [heq] at hroot hm1
     have hlc:(minpoly E₁ (gm W)).coeff 1=1:=by
      have:=hm1.leadingCoeff; rw [← heq] at this; rwa [Polynomial.leadingCoeff,h1] at this
     rw [hlc,map_one,one_mul,map_add,Polynomial.aeval_X,pAC] at hroot
     have:gm W=-(aMp E₁ (fz W) ((minpoly E₁ (gm W)).coeff 0)):=eq_neg_of_add_eq_zero_left hroot
     rw [this]; exact neg_mem (Subtype.property _)
    exact hv h7
   omega
  have hfr:=iAd.finrank ⟨f,hf_monic,hf_root⟩
  rw [ha8] at hfr;simpa [h9] using hfr
 have hfin_K₀_E₀:Module.finrank E₀ K₀=2:=by
  let eψ:fz W ≃ₐ[F] K₀:=AlgEquiv.ofInjectiveField ψ;let E₀_in_K₀:IntermediateField F K₀:=E₀.comap (IsScalarTower.toAlgHom F K₀ (fz W))
  have ha1:E₁.map eψ.toAlgHom=E₀_in_K₀:=by
   rw [IntermediateField.adjoin_map]; ext ⟨z,hz⟩
   simp only [E₀_in_K₀,E₀,Set.image_singleton]
   change (⟨z,hz⟩:K₀) ∈ iAd F {eψ (gl W)}↔z ∈ iAd F {ψ (gl W)}
   have hsub:∀ S:IntermediateField F K₀,
     (⟨z,hz⟩:K₀) ∈ S↔z ∈ S.map (IsScalarTower.toAlgHom F K₀ (fz W)):=fun S=>by
    constructor
    · intro h; exact ⟨⟨z,hz⟩,h,rfl⟩
    · rintro ⟨⟨w,hw⟩,hm,hwe⟩; cases hwe; exact hm
   rw [hsub,IntermediateField.adjoin_map,Set.image_singleton];rfl
  let e₁₀:E₁ ≃ₐ[F] E₀ :=
   (IntermediateField.equivMap E₁ eψ.toAlgHom).trans
    (AlgEquiv.ofRingEquiv (f :=
     {
      toFun:=fun ⟨⟨z,hzK⟩,hz⟩=>⟨z,by
       have hz':(⟨z,hzK⟩:K₀) ∈ E₀_in_K₀:=by rwa [← ha1]
       exact hz'⟩
      invFun:=fun ⟨z,hz⟩=>⟨⟨z,hE₀_le_K₀ hz⟩,by
       rw [ha1]; exact hz⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl
      map_mul':=fun _ _=>rfl
      map_add':=fun _ _=>rfl }) (fun _=>rfl))
  have h4:(aMp E₀ K₀).comp e₁₀.toRingHom =
    eψ.toRingHom.comp (aMp E₁ (fz W)):=by
   ext r; rfl
  have:Module.finrank E₀ K₀=Module.finrank E₁ (fz W) :=
   (Algebra.finrank_eq_of_equiv_equiv e₁₀.toRingEquiv eψ.toRingEquiv h4).symm
  exact this.trans hfin_L_E₁
 have hfin_E₁_E₀:Module.finrank E₀ E₁=d:=by
  let z₀:E₀:=⟨ψ (gl W),iSa F {ψ (gl W)} rfl⟩
  let q:E₀[X]:=b.map (aMp F E₀)*C z₀-a.map (aMp F E₀)
  have hh:pAe (⟨gl W,iSa F {gl W} rfl⟩:E₁) q=0:=by
   let x₁E:E₁:=⟨gl W,iSa F {gl W} rfl⟩
   apply Subtype.ext
   have ha2:∀ r:F[X],(pAe x₁E (r.map (aMp F E₀))).1=pAe (gl W) r:=fun r=>by
    induction r using pIo with
    | add p q hp hq =>
     rw [Polynomial.map_add,map_add,map_add,sCa,hp,hq]
    | monomial n c =>
     simp only [Polynomial.map_monomial,Polynomial.aeval_monomial,sCm,Subalgebra.coe_pow];rfl
   dsimp only [q];rw [map_sub,map_mul,pAC,Subalgebra.coe_sub,sCm,ha2 b,ha2 a];exact sub_eq_zero.mpr hrel
  have hq_deg:q.natDegree=d:=by
   have ha3:aMp F E₀ (b.coeff d)*z₀-aMp F E₀ (a.coeff d)≠0:=by
    intro h0
    have h0':aMp F (fz W) (b.coeff d)*ψ (gl W) =
      aMp F (fz W) (a.coeff d) :=
     sub_eq_zero.mp (congrArg Subtype.val h0)
    by_cases hbd:b.coeff d=0
    ·
     have had:a.coeff d=0:=by
      rw [hbd,map_zero,zero_mul] at h0';exact (aMp F (fz W)).injective (h0'.symm.trans (map_zero _).symm)
     rcases le_max_iff.mp (le_of_eq hdeg.symm) with ha_d|hb_d
     ·
      have ha_eq:a.natDegree=d:=by omega
      have ha0:a=0:=Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff,ha_eq]; exact had)
      rw [ha0,Polynomial.natDegree_zero] at ha_eq; omega
     ·
      have hb_eq:b.natDegree=d:=by omega
      exact hb (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff,hb_eq]; exact hbd))
    ·
     have ha:ψ (gl W)=aMp F (fz W) (a.coeff d/b.coeff d):=by
      rw [map_div₀]
      exact eq_div_of_mul_eq (by simpa [map_zero] using (aMp F (fz W)).injective.ne hbd)
       (by rw [mul_comm]; exact h0')
     have hord:=eh W hm hmF (show gl W≠0 from fun h=>by
      have:=fd W; rw [h,d4] at this; omega)
     rw [ha] at hord
     have ha4:=fa W .zero (show a.coeff d/b.coeff d≠0 from fun hc=>by
      rw [hc,map_zero] at ha
      have:=eh W hm hmF (show gl W≠0 from fun h=>by
       have:=fd W; rw [h,d4] at this; omega)
      rw [ha,d4,fd] at this; omega)
     rw [fd] at hord;change gj W .zero (aMp F (fz W) (a.coeff d/b.coeff d))=-2 at hord;rw [ha4] at hord; omega
   have hle:q.natDegree≤d:=by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    ·
     exact le_trans Polynomial.natDegree_mul_le (by
      rw [Polynomial.natDegree_C,add_zero]
      exact le_trans Polynomial.natDegree_map_le ((le_max_right _ _).trans hdeg.le))
    · exact le_trans Polynomial.natDegree_map_le ((le_max_left _ _).trans hdeg.le)
   have hcoeff:q.coeff d≠0:=by
    simpa [q,Polynomial.coeff_sub,Polynomial.coeff_mul_C,Polynomial.coeff_map] using ha3
   exact le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff)
  have he:Irreducible q:=by
   have hz₀_trans:∀ r:F[X],r≠0→pAe z₀ r≠0:=by
    have hi:∀ r:F[X],(pAe z₀ r).1=pAe (ψ (gl W)) r:=fun r=>by
     induction r using pIo with
     | add p q hp hq =>
      rw [map_add,map_add,sCa,hp,hq]
     | monomial n c=>simp [Polynomial.aeval_monomial,z₀]
    intro r hr h0
    have hsub:pAe (ψ (gl W)) r=0 :=
     (hi r).symm.trans (congrArg Subtype.val h0)
    have hx0:gl W≠0:=fun h=>by
     have:=fd W; rw [h,d4] at this; omega
    have hord_x:gd (W:=W) (ψ (gl W))=-2:=by
     have:=eh W hm hmF hx0; rwa [fd] at this
    exact (dh W (by norm_num) hord_x hr).1 hsub
   let ι₀:RatFunc F →ₐ[F] E₀ :=
    RatFunc.liftAlgHom (pAe z₀) fun r hr =>
     mem_nonZeroDivisors_of_ne_zero (hz₀_trans r (nonZeroDivisors.ne_zero hr))
   let eS:RatFunc F ≃ₐ[F] E₀:=AlgEquiv.ofBijective ι₀ ⟨ι₀.injective,fun y=>by
    have htop:(⊤:IntermediateField F E₀)≤ι₀.fieldRange:=by
     have:(iAd F ({z₀}:Set E₀))=⊤:=by
      apply eq_top_iff.mpr; intro w _
      have hw:w.1 ∈ E₀:=w.2
      have hmem:∀ z ∈ E₀,z ∈ (iAd F ({z₀}:Set E₀)).map
        (IsScalarTower.toAlgHom F E₀ (fz W)):=fun z hz=>by
       rw [IntermediateField.adjoin_map]; simpa [E₀,z₀] using hz
      obtain ⟨u,hu,huw⟩:=hmem w.1 hw
      exact (show u=w from Subtype.ext huw) ▸ hu
     rw [← this,IntermediateField.adjoin_le_iff]
     rintro _ rfl
     exact ⟨aMp F[X] (RatFunc F) pXX,by
      have h:=RatFunc.liftAlgHom_apply_div (pAe z₀)
       (fun r hr=>mem_nonZeroDivisors_of_ne_zero (hz₀_trans r (nonZeroDivisors.ne_zero hr))) pXX 1
      simpa [ι₀,map_one,div_one] using h⟩
    exact htop trivial⟩
   let P:F[X][X]:=b.map C*C X-a.map C
   have hj:P.IsPrimitive:=by
    rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
    intro r hr
    by_contra hnu
    have haa:r≠0:=fun hr0=>by
     subst hr0; rw [map_zero,zero_dvd_iff] at hr
     have h1:b.coeff b.natDegree=0:=by
      have:=congrArg (fun p:F[X][X]=>(p.coeff b.natDegree).coeff 1) hr
      simp only [P,Polynomial.coeff_sub,Polynomial.coeff_mul_C,Polynomial.coeff_map,Polynomial.coeff_zero,Polynomial.coeff_mul_X,Polynomial.coeff_C_of_ne_zero (by norm_num:(1:ℕ)≠0),Polynomial.coeff_C_zero,sub_zero] at this
      simpa [Polynomial.coeff_mul_X,Polynomial.coeff_C_zero] using this
     exact hb (Polynomial.leadingCoeff_eq_zero.mp h1)
    have ha5:0<r.natDegree:=by
     by_contra h0; push_neg at h0
     have hc:=Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)
     have hc0:r.coeff 0≠0:=fun hz=>haa (by rw [hc,hz,map_zero])
     rw [hc] at hnu;exact hnu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
    obtain ⟨x₀,hx₀⟩:=IsAlgClosed.exists_root r (by
     rw [pDe haa]; exact_mod_cast ha5.ne')
    have hba:b*C x₀=a:=by
     obtain ⟨q₀,hq₀⟩:=hr
     have hmap:=congrArg (Polynomial.map (Polynomial.evalRingHom x₀)) hq₀
     have hlhs:P.map (Polynomial.evalRingHom x₀)=b*C x₀-a:=by
      simp only [P,Polynomial.map_sub,pmM,pmC,Polynomial.map_map]
      have h1:(Polynomial.evalRingHom x₀).comp C=RingHom.id F:=by ext c; simp
      have h2:Polynomial.evalRingHom x₀ pXX=x₀:=Polynomial.eval_X;simp [h1,h2]
     have hrhs:(C r*q₀).map (Polynomial.evalRingHom x₀)=0:=by
      rw [pmM,pmC,show Polynomial.evalRingHom x₀ r=0 from hx₀,map_zero,zero_mul]
     exact sub_eq_zero.mp (hlhs.symm.trans (hmap.trans hrhs))
    have hbu:IsUnit b:=hcop.symm.isUnit_of_dvd' (dvd_refl b) ⟨C x₀,hba.symm⟩
    have hk:b.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit hbu
    have hl:a.natDegree=0:=by rw [← hba]; exact le_antisymm (le_trans Polynomial.natDegree_mul_le (by rw [hk,Polynomial.natDegree_C])) (Nat.zero_le _)
    have hab:max a.natDegree b.natDegree=0:=by rw [hl,hk]; rfl
    rw [hdeg] at hab; omega
   have hf:Irreducible P:=by
    let Q:F[X][X]:=C b*X-C a
    have hac:Polynomial.Bivariate.swap P=Q:=by
     simp [P,Q,map_sub,map_mul,Polynomial.Bivariate.swap_map_C,Polynomial.Bivariate.swap_X]
    have ha6:Q.natDegree=1:=by
     have h1:(C b*X:F[X][X]).natDegree=1:=by
      rw [Polynomial.natDegree_C_mul_X _ hb]
     rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1,Polynomial.natDegree_C]; norm_num),h1]
    have hQ_ne:Q≠0:=fun h0=>by rw [h0,Polynomial.natDegree_zero] at ha6; omega
    have hg:Irreducible Q:=by
     refine ⟨fun hu=>by
       have:=Polynomial.natDegree_eq_zero_of_isUnit hu; omega,?_⟩
     intro u v huv
     have hu0:u≠0:=fun h=>hQ_ne (by rw [huv,h,zero_mul])
     have hv0:v≠0:=fun h=>hQ_ne (by rw [huv,h,mul_zero])
     have haf:u.natDegree+v.natDegree=1:=by
      rw [← Polynomial.natDegree_mul hu0 hv0,← huv,ha6]
     have h3:∀ w w':F[X][X],Q=w*w'→w.natDegree=0→IsUnit w:=by
      intro w w' hww' hw0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hw0] at hww' ⊢
      have h1:=congrArg (fun p:F[X][X]=>p.coeff 1) hww'
      have h0:=congrArg (fun p:F[X][X]=>p.coeff 0) hww'
      simp only [Q,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X,Polynomial.coeff_C,if_true,if_false,sub_zero,zero_sub] at h1 h0
      have hdb:w.coeff 0∣b:=⟨w'.coeff 1,by
       simpa only [one_ne_zero,if_false,sub_zero,mul_one] using h1⟩
      have hda:w.coeff 0∣a:=⟨-w'.coeff 0,by
       simp only [one_ne_zero,if_false,mul_zero,zero_sub] at h0
       linear_combination -h0⟩
      exact Polynomial.isUnit_C.mpr (hcop.isUnit_of_dvd' hda hdb)
     rcases (show u.natDegree=0∨v.natDegree=0 by omega) with hu_d|hv_d
     · exact Or.inl (h3 u v huv hu_d)
     · exact Or.inr (h3 v u (huv.trans (mul_comm u v)) hv_d)
    rw [show P=Polynomial.Bivariate.swap Q by rw [← hac,Polynomial.Bivariate.swap_swap_apply]]
    exact hg.map Polynomial.Bivariate.swap.toRingEquiv.toMulEquiv
   have ha7:q=(P.map (aMp F[X] (RatFunc F))).map eS.toRingHom:=by
    rw [Polynomial.map_map]
    have hcomp:eS.toRingHom.comp (aMp F[X] (RatFunc F)) =
      (pAe z₀).toRingHom:=by
     ext c
     ·
      change (ι₀ (aMp F[X] (RatFunc F) (C c))).1=(pAe z₀ (C c)).1
      have:=RatFunc.liftAlgHom_apply_div (pAe z₀)
       (fun r hr=>mem_nonZeroDivisors_of_ne_zero (hz₀_trans r (nonZeroDivisors.ne_zero hr))) (C c) 1
      simpa [ι₀,map_one,div_one,pAC] using congrArg Subtype.val this
     ·
      change (ι₀ (aMp F[X] (RatFunc F) pXX)).1=(pAe z₀ pXX).1
      have:=RatFunc.liftAlgHom_apply_div (pAe z₀)
       (fun r hr=>mem_nonZeroDivisors_of_ne_zero (hz₀_trans r (nonZeroDivisors.ne_zero hr))) pXX 1
      simpa [ι₀,map_one,div_one,Polynomial.aeval_X] using congrArg Subtype.val this
    rw [hcomp];simp only [q,P,Polynomial.map_sub,pmM,pmC,Polynomial.map_map]
    have h1:((pAe z₀).toRingHom).comp (C:F →+* F[X])=aMp F E₀:=by
     ext c; simp [pAC]
    rw [h1];have h2:pAe z₀ (pXX:F[X])=z₀:=Polynomial.aeval_X z₀
    change Polynomial.map (aMp F E₀) b*C z₀-Polynomial.map (aMp F E₀) a =
     Polynomial.map (aMp F E₀) b*C (pAe z₀ pXX)-Polynomial.map (aMp F E₀) a
    rw [h2]
   rw [ha7]
   exact (IsPrimitive.irreducible_iff_irreducible_map_fraction_map hj |>.mp hf).map
    (Polynomial.mapEquiv eS.toRingEquiv).toMulEquiv
  have hE₁_eq:iAd E₀ ({⟨gl W,iSa F {gl W} rfl⟩}:Set E₁)=⊤:=by
   let x₁E:E₁:=⟨gl W,iSa F {gl W} rfl⟩
   let S₁:IntermediateField E₀ E₁:=iAd E₀ {x₁E}
   let S₁F:IntermediateField F (fz W) :=
    {
     carrier:={w|∃ hw:w ∈ E₁,(⟨w,hw⟩:E₁) ∈ S₁}
     add_mem':=by
      rintro u v ⟨hu1,hu2⟩ ⟨hv1,hv2⟩
      exact ⟨add_mem hu1 hv1,add_mem hu2 hv2⟩
     zero_mem':=⟨zero_mem E₁,zero_mem S₁⟩
     mul_mem':=by
      rintro u v ⟨hu1,hu2⟩ ⟨hv1,hv2⟩
      exact ⟨mul_mem hu1 hv1,mul_mem hu2 hv2⟩
     one_mem':=⟨one_mem E₁,one_mem S₁⟩
     inv_mem':=by rintro u ⟨hu1,hu2⟩; exact ⟨inv_mem hu1,inv_mem hu2⟩
     algebraMap_mem':=fun c=>⟨E₁.algebraMap_mem c,S₁.algebraMap_mem (aMp F E₀ c)⟩ }
   have hE₁_le:E₁≤S₁F:=IntermediateField.adjoin_le_iff.mpr (by
    rintro _ rfl
    exact ⟨iSa F {gl W} rfl,
     iSa E₀ {x₁E} rfl⟩)
   apply eq_top_iff.mpr; intro ⟨z,hz⟩ _
   exact (hE₁_le hz).2
  have hq_ne:q≠0:=fun h=>hd_pos.ne' (by rw [← hq_deg,h,Polynomial.natDegree_zero])
  have h8:pAe (⟨gl W,iSa F {gl W} rfl⟩:E₁)
    (q*C q.leadingCoeff⁻¹)=0:=by
   rw [map_mul,pAC,hh,zero_mul]
  have hfr:=iAd.finrank
   (K:=E₀) (x:=(⟨gl W,iSa F {gl W} rfl⟩:E₁))
   ⟨q*C q.leadingCoeff⁻¹,Polynomial.monic_mul_leadingCoeff_inv hq_ne,h8⟩
  rw [hE₁_eq] at hfr
  have ho:minpoly E₀ (⟨gl W,iSa F {gl W} rfl⟩:E₁) =
    q*C q.leadingCoeff⁻¹:=by
   have ha3:q.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr hq_ne;have hmon:(q*C q.leadingCoeff⁻¹).Monic:=Polynomial.monic_mul_leadingCoeff_inv hq_ne
   have hroot:pAe (⟨gl W,iSa F {gl W} rfl⟩:E₁)
     (q*C q.leadingCoeff⁻¹)=0:=by simp [hh]
   have hirr':Irreducible (q*C q.leadingCoeff⁻¹) :=
    (associated_mul_unit_right q _ (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero ha3)))).irreducible he
   exact (minpoly.eq_of_irreducible_of_monic hirr' hroot hmon).symm
  rw [ho] at hfr
  have hnd:(q*C q.leadingCoeff⁻¹).natDegree=q.natDegree:=by
   rw [Polynomial.natDegree_mul_C];exact inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq_ne)
  rw [hnd,hq_deg] at hfr;rwa [IntermediateField.finrank_top'] at hfr
 haveI:FiniteDimensional E₀ E₁:=Module.finite_of_finrank_pos (by omega)
 haveI:FiniteDimensional E₁ (fz W):=Module.finite_of_finrank_pos (by omega)
 haveI:FiniteDimensional E₀ K₀:=Module.finite_of_finrank_pos (by omega)
 haveI:FiniteDimensional E₀ (fz W):=Module.Finite.trans E₁ (fz W)
 haveI:FiniteDimensional K₀ (fz W):=Module.Finite.right E₀ K₀ (fz W)
 have hmul1:Module.finrank E₀ K₀*Module.finrank K₀ (fz W) =
   Module.finrank E₀ (fz W):=Module.finrank_mul_finrank E₀ K₀ (fz W)
 have hae:Module.finrank E₀ E₁*Module.finrank E₁ (fz W) =
   Module.finrank E₀ (fz W):=Module.finrank_mul_finrank E₀ E₁ (fz W)
 have hfin_eq:Module.finrank K₀ (fz W)=m^2:=by
  rw [hfin_K₀_E₀] at hmul1; rw [hfin_E₁_E₀,hfin_L_E₁] at hae; omega
 have hsep:Algebra.IsSeparable K₀ (fz W):=by
  rw [← separableClosure.eq_top_iff,← IntermediateField.finrank_eq_one_iff_eq_top];change Field.finInsepDegree K₀ (fz W)=1
  obtain ⟨q,hq⟩:=ExpChar.exists K₀
  obtain ⟨n,hn⟩:=finInsepDegree_eq_pow (F:=K₀) (E:=fz W) q
  have hdvd:Field.finInsepDegree K₀ (fz W)∣Module.finrank K₀ (fz W) :=
   ⟨Field.finSepDegree K₀ (fz W),by rw [mul_comm]; exact (Field.finSepDegree_mul_finInsepDegree K₀ (fz W)).symm⟩
  rw [hn,hfin_eq] at hdvd;rw [hn]
  cases hq with
  | zero=>simp
  | prime hp =>
   have hs:¬ (q∣m):=fun hd=>hmF (by
    haveI:CharP (fz W) q:=charP_of_injective_algebraMap (aMp K₀ (fz W)).injective q
    exact (aMp F (fz W)).injective (by
     rw [map_natCast,map_zero,(CharP.cast_eq_zero_iff (fz W) q m).mpr hd]))
   have hn0:n=0:=by
    by_contra hne
    exact hs (hp.dvd_of_dvd_pow ((dvd_pow_self q hne).trans hdvd))
   simp [hn0]
 exact ⟨inferInstance,hfin_eq,hsep⟩
private lemma ap {A B:Type*} [CommRing A] [CommRing B]
  [Algebra A B] {p:Ideal A} [p.IsMaximal] {P:Ideal B} [P.IsPrime]
  (h:P.comap (aMp A B)=p)
  (hsurj:letI:Algebra (A⧸p) (B⧸P):=Ideal.Quotient.algebraQuotientOfLEComap h.ge
   fSu (algebraMap (A⧸p) (B⧸P))) :
  p.inertiaDeg' P=1:=by
 rw [Ideal.inertiaDeg',dif_pos h]
 letI:Algebra (A⧸p) (B⧸P):=Ideal.Quotient.algebraQuotientOfLEComap h.ge
 haveI:Nontrivial (B⧸P):=Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
 haveI:IsSimpleRing (A⧸p):=by
  letI:Field (A⧸p):=Ideal.Quotient.field p
  infer_instance
 let e:(A⧸p) ≃ₐ[A⧸p] (B⧸P) :=
  AlgEquiv.ofBijective (Algebra.ofId (A⧸p) (B⧸P))
   ⟨(algebraMap (A⧸p) (B⧸P)).injective,hsurj⟩
 exact (e.symm.toLinearEquiv.finrank_eq).trans (Module.finrank_self (A⧸p))
set_option maxHeartbeats 1200000 in
private lemma ck (W:WCr F) [W.IsElliptic]
  {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (a b:F[X]) (hcop:IsCoprime a b) (hb:b≠0) (hdeg:max a.natDegree b.natDegree=m^2)
  (hrel:pAe (gl W) b*gi W m hm hmF (gl W)=pAe (gl W) a)
  {xQ yQ:F} (hQ:W.toAffine.Nonsingular xQ yQ)
  (hlead:b.coeff (m^2)*xQ-a.coeff (m^2)≠0) :
  Nat.card {R:W.toAffine.Point // m•R=.some xQ yQ hQ}=m^2:=by
 obtain ⟨hfd,hfin,hsep⟩:=bl W hm hmF
 set ψ:=gi W m hm hmF;set K₀:IntermediateField F (fz W):=ψ.fieldRange;set L:=fz W;set d:=m^2
 haveI:FiniteDimensional K₀ L:=hfd
 haveI:Algebra.IsSeparable K₀ L:=hsep
 let v₀:=e8 W hQ;let A₀:=lAt v₀.asIdeal
 haveI:v₀.asIdeal.IsMaximal:=v₀.isPrime.isMaximal v₀.ne_bot
 haveI:DVR A₀ :=
  lDV (fw W) v₀.ne_bot A₀
 haveI:IsFractionRing A₀ L :=
  iFR v₀.asIdeal.primeCompl A₀ L
 let eψ:L ≃ₐ[F] K₀:=AlgEquiv.ofInjectiveField ψ;let origMap:A₀ →+* L:=aMp A₀ L;have h6:fIn origMap:=fIj A₀ L
 have ha4:∀ c:F,origMap (aMp F A₀ c)=aMp F L c:=fun c=>by
  rw [sAp F (fw W) A₀ c,← sAp (fw W) A₀ L,← sAp F (fw W) L]
 have ha5:∀ z:fw W,origMap (aMp (fw W) A₀ z)=aMp (fw W) L z:=fun z =>
  (sAp (fw W) A₀ L z).symm
 let ι₀:A₀ →+* K₀:=eψ.toRingHom.comp origMap
 letI:Algebra A₀ K₀:=ι₀.toAlgebra
 have hι₀_inj:fIn ι₀:=eψ.injective.comp h6
 haveI:IsFractionRing A₀ K₀ :=
  {
   map_units:=fun s=>by
    have hu:IsUnit (origMap s.1):=IsLocalization.map_units L s;exact hu.map eψ.toRingHom
   surj:=fun z=>by
    obtain ⟨x,y,hy,hdiv⟩:=dSj (A:=A₀) (eψ.symm z)
    refine ⟨⟨x,⟨y,hy⟩⟩,?_⟩
    change z*eψ (origMap y)=eψ (origMap x)
    have h1:eψ.symm z*origMap y=origMap x:=by
      rw [← hdiv,div_mul_cancel₀ _ (map_ne_zero_of_mem_nonZeroDivisors origMap h6 hy)]
    simpa [map_mul] using congrArg eψ h1
   exists_of_eq:=fun h=>⟨1,by simpa using hι₀_inj h⟩ }
 letI:Algebra A₀ L:=((aMp K₀ L).comp ι₀).toAlgebra
 haveI:IsScalarTower A₀ K₀ L:=IsScalarTower.of_algebraMap_eq' rfl
 have hψ_alg:∀ a:A₀,aMp A₀ L a=ψ (origMap a):=fun _=>rfl
 have hψ_alg_inj:fIn (aMp A₀ L):=by
  intro x y h; rw [hψ_alg,hψ_alg] at h
  exact h6 (ψ.injective h)
 let S:Subalgebra A₀ L:=integralClosure A₀ L
 haveI:IsDedekindDomain S:=IsIntegralClosure.isDedekindDomain A₀ K₀ L S
 haveI:Module.Finite A₀ S:=IsIntegralClosure.finite A₀ K₀ L S
 haveI:IsFractionRing S L:=IsIntegralClosure.isFractionRing_of_finite_extension A₀ K₀ L S
 haveI:FaithfulSMul A₀ L:=(faithfulSMul_iff_algebraMap_injective A₀ L).mpr hψ_alg_inj
 haveI:Module.IsTorsionFree A₀ S :=
  ⟨fun a ha s₁ s₂ h=>Subtype.ext <| by
   have h1:aMp A₀ L a*s₁.1=aMp A₀ L a*s₂.1:=congrArg Subtype.val h
   have ha0:aMp A₀ L a≠0:=by
    simpa [map_zero] using hψ_alg_inj.ne ha.ne_zero
   exact mul_left_cancel₀ ha0 h1⟩
 have ha6:fIn (aMp A₀ S):=fun x y h =>
  hψ_alg_inj (by
   have:=congrArg Subtype.val h
   exact this)
 let p₀:Ideal A₀:=mId A₀
 haveI:p₀.IsMaximal:=mId.isMaximal A₀
 have hp₀_ne:p₀≠⊥:=ce A₀
 have hb1:(W.toAffine.polynomial.eval (C yQ)).eval xQ=0:=by
  change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
   C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
   (C yQ)).eval xQ=0
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  linear_combination (W.toAffine.equation_iff xQ yQ).mp hQ.1
 let eRes₀:(A₀⧸p₀) ≃ₐ[F] F :=
  AlgEquiv.ofRingEquiv (f:=(eQM v₀.asIdeal A₀).symm.trans
   (qXY hb1).toRingEquiv) fun c=>by
   change (qXY hb1)
    ((eQM v₀.asIdeal A₀).symm
      (qMk p₀ (aMp F A₀ c)))=c
   have h1:qMk p₀ (aMp F A₀ c) =
      (eQM v₀.asIdeal A₀)
       (qMk v₀.asIdeal (aMp F (fw W) c)):=by
    rw [eQa];exact congrArg (qMk p₀) (sAp F (fw W) A₀ c)
   rw [h1,RingEquiv.symm_apply_apply];exact (qXY hb1).commutes c
 have hg:gl W ∈ S:=by
  let xA₀:A₀:=aMp (fw W) A₀ (cMk W.toAffine (C X));let uA₀:A₀:=aMp F A₀ (b.coeff d)*xA₀-aMp F A₀ (a.coeff d)
  have hu_unit:IsUnit uA₀:=by
   rw [← IsLocalRing.notMem_maximalIdeal]
   intro hm'
   have h0:eRes₀ (qMk p₀ uA₀)=0:=by
    rw [qZr.mpr hm',map_zero]
   have hx_res:eRes₀ (qMk p₀ xA₀)=xQ:=by
    change (qXY hb1)
      ((eQM v₀.asIdeal A₀).symm
       (qMk p₀ (aMp (fw W) A₀ (cMk W.toAffine (C X)))))=xQ
    rw [show qMk p₀ (aMp (fw W) A₀ (cMk W.toAffine (C X))) =
       (eQM v₀.asIdeal A₀)
        (qMk v₀.asIdeal (cMk W.toAffine (C X))) from
        (eQa _ _ _).symm,
      RingEquiv.symm_apply_apply]
    exact ff hb1
   simp only [uA₀,map_sub,map_mul,eRes₀.commutes,hx_res] at h0
   exact hlead (by simpa [mul_comm] using h0)
  let u:A₀ˣ:=hu_unit.unit;let qA₀:A₀[X]:=b.map (aMp F A₀)*C xA₀-a.map (aMp F A₀);let qm:A₀[X]:=qA₀*C (↑u⁻¹:A₀)
  have h7:qA₀.natDegree≤d :=
   le_trans (Polynomial.natDegree_sub_le _ _) (max_le
    (le_trans Polynomial.natDegree_mul_le (by
      rw [Polynomial.natDegree_C,add_zero]
      exact le_trans Polynomial.natDegree_map_le ((le_max_right _ _).trans hdeg.le)))
    (le_trans Polynomial.natDegree_map_le ((le_max_left _ _).trans hdeg.le)))
  have h4:qA₀.coeff d=uA₀:=by
   simp [qA₀,uA₀,Polynomial.coeff_sub,Polynomial.coeff_mul_C,Polynomial.coeff_map,mul_comm]
  have h8:qm.Monic:=by
   have hai:qA₀.natDegree=d :=
    le_antisymm h7 (Polynomial.le_natDegree_of_ne_zero (by rw [h4]; exact hu_unit.ne_zero))
   have ha7:qm.natDegree=d:=by
    rw [Polynomial.natDegree_mul_C (u⁻¹:A₀ˣ).ne_zero,hai]
   rw [Polynomial.Monic,Polynomial.leadingCoeff,ha7,Polynomial.coeff_mul_C,h4];change (u:A₀)*(u⁻¹:A₀ˣ)=1;exact Units.mul_inv u
  refine ⟨qm,h8,?_⟩
  change Polynomial.eval₂ (aMp A₀ L) (gl W) (qA₀*C (↑u⁻¹:A₀))=0;rw [Polynomial.eval₂_mul,Polynomial.eval₂_C]
  have hq0:Polynomial.eval₂ (aMp A₀ L) (gl W) qA₀=0:=by
   simp only [qA₀,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_map]
   have hcomp:(aMp A₀ L).comp (aMp F A₀)=aMp F L:=by
    ext c; rw [rCa,hψ_alg,ha4,ψ.commutes c]
   rw [hcomp]
   have hxA₀_eq:aMp A₀ L xA₀=ψ (gl W):=by
    dsimp only [xA₀]; rw [hψ_alg,ha5]; rfl
   rw [hxA₀_eq];exact sub_eq_zero.mpr hrel
  rw [hq0,zero_mul]
 have hh:gm W ∈ S:=by
  let xS:S:=⟨gl W,hg⟩
  let cF:F→S:=fun c=>aMp A₀ S (aMp F A₀ c)
  let fY:S[X]:=X^2+C (cF W.a₁*xS+cF W.a₃)*X -
   C (xS^3+cF W.a₂*xS^2+cF W.a₄*xS+cF W.a₆)
  have h9:fY.Monic:=by
   have hlt1:(C (cF W.a₁*xS+cF W.a₃)*X:S[X]).degree<(X^2:S[X]).degree :=
    lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by norm_num)
   have hlt2:(C (xS^3+cF W.a₂*xS^2+cF W.a₄*xS+cF W.a₆):S[X]).degree <
      (X^2+C (cF W.a₁*xS+cF W.a₃)*X:S[X]).degree:=by
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt1]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
   exact (Polynomial.monic_X_pow 2 |>.add_of_left hlt1).sub_of_left hlt2
  have hi:IsIntegral S (gm W):=⟨fY,h9,by
   have heq:=(eIf (gl W) (gm W)).mp (dx W).1;simp only [fY,Polynomial.eval₂_sub,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.eval₂_C,Polynomial.eval₂_X]
   have hc:∀ r:F,aMp S L (cF r)=aMp F L r:=fun r=>by
    change aMp A₀ L (aMp F A₀ r)=aMp F L r;rw [hψ_alg,ha4,ψ.commutes r]
   simp only [map_add,map_mul,map_pow,hc];simp only [wBc,WeierstrassCurve.toAffine,ma1,ma2,ma3,ma4,ma6] at heq;have hxs:aMp S L xS=gl W:=rfl;rw [hxs]
   change gm W^2+(aMp S L (cF W.a₁)*gl W+aMp S L (cF W.a₃))*gm W -
    (gl W^3+aMp S L (cF W.a₂)*gl W^2+aMp S L (cF W.a₄)*gl W +
      aMp S L (cF W.a₆))=0
   rw [hc,hc,hc,hc,hc]
   linear_combination heq⟩
  exact isIntegral_trans _ hi
 let ιCL:fw W →+* S :=
  {
   toFun:=fun c=>⟨aMp (fw W) L c,by
    induction c using AdjoinRoot.induction_on with
    | ih p =>
      induction p using pIo with
      | add p q hp hq=>rw [map_add,map_add]; exact S.add_mem hp hq
      | monomial n r =>
       rw [← pCm,map_mul,map_pow,map_mul,map_pow]
       refine S.mul_mem ?_ (S.pow_mem hh n)
       change aMp F[X] L r ∈ S
       induction r using pIo with
       | add p q hp hq=>rw [map_add]; exact S.add_mem hp hq
       | monomial k c =>
        rw [← pCm,map_mul,map_pow]
        exact S.mul_mem (by
         have h1:aMp F[X] L (C c)=aMp A₀ L (aMp F A₀ c):=by
          have hF:aMp F[X] L (C c)=aMp F L c:=rfl;rw [hF,hψ_alg,ha4,ψ.commutes c]
         rw [h1]; exact S.algebraMap_mem _) (S.pow_mem hg k)⟩
   map_one':=Subtype.ext (map_one _)
   map_mul':=fun _ _=>Subtype.ext (map_mul _ _ _)
   map_zero':=Subtype.ext (map_zero _)
   map_add':=fun _ _=>Subtype.ext (map_add _ _ _) }
 have haj:∀ {xR yR:F} (hR:W.toAffine.Nonsingular xR yR),
   m•(.some xR yR hR:W.toAffine.Point)=.some xQ yQ hQ →
   ∀ s:S,(e8 W hR).valuation L s.1≤1:=fun {xR yR} hR hmR s=>by
  let vR:=e8 W hR;let R_loc:=lAt vR.asIdeal
  haveI:DVR R_loc :=
   lDV (fw W) vR.ne_bot R_loc
  haveI:IsFractionRing R_loc L :=
   iFR vR.asIdeal.primeCompl R_loc L
  have hA₀_sub:∀ a:A₀,vR.valuation L (aMp A₀ L a)≤1:=fun a=>by
   obtain ⟨⟨c,t⟩,hct⟩:=IsLocalization.surj v₀.asIdeal.primeCompl a
   have hb2:∀ z:fw W,vR.valuation L (ψ (aMp (fw W) L z))≤1:=fun z=>by
    by_cases hz:z=0
    · simp [hz]
    ·
      have hb3:aMp (fw W) L z≠0 :=
       map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero hz)
      have hord:=e3 W hm hmF (.some xR yR hR) hb3;rw [hmR] at hord
      have hv0:0≤gj W (.some xQ yQ hQ) (aMp (fw W) L z) :=
       (ci W hQ hb3).mpr (v₀.valuation_le_one z)
      exact (ci W hR (by simpa [map_zero] using ψ.injective.ne hb3)).mp
       (by rw [hord]; exact hv0)
   have ht_ne:aMp (fw W) L t.1≠0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _)
      (mem_nonZeroDivisors_of_ne_zero fun h0=>t.2 (h0 ▸ v₀.asIdeal.zero_mem))
   have hb4:vR.valuation L (ψ (aMp (fw W) L t.1))=1:=by
    have hord:=e3 W hm hmF (.some xR yR hR) ht_ne;rw [hmR] at hord
    have hv0:gj W (.some xQ yQ hQ) (aMp (fw W) L t.1)=0:=by
      apply le_antisymm
      ·
       by_contra hgt; push_neg at hgt
       exact t.2 ((v₀.valuation_lt_one_iff_mem t.1).mp ((dm W hQ ht_ne).mp hgt))
      · exact (ci W hQ ht_ne).mpr (v₀.valuation_le_one t.1)
    have hb5:gj W (.some xR yR hR) (ψ (aMp (fw W) L t.1))=0:=by
      rw [hord,hv0]
    exact (b6 W hR (by simpa [map_zero] using ψ.injective.ne ht_ne)).mp hb5
   have hdiv_eq:aMp A₀ L a =
      ψ (aMp (fw W) L c)/ψ (aMp (fw W) L t.1):=by
    apply eq_div_of_mul_eq (by simpa [map_zero] using ψ.injective.ne ht_ne)
    have h1:=congrArg (aMp A₀ L) hct;rw [map_mul] at h1
    rw [show aMp A₀ L (aMp (fw W) A₀ t.1)=ψ (aMp (fw W) L t.1) by
       rw [hψ_alg,ha5],
      show aMp A₀ L (aMp (fw W) A₀ c)=ψ (aMp (fw W) L c) by
       rw [hψ_alg,ha5]] at h1
    exact h1
   rw [hdiv_eq,map_div₀,hb4,div_one]; exact hb2 c
  have hb6:∀ a:A₀,∃ r:R_loc,aMp R_loc L r=aMp A₀ L a:=fun a =>
   (c7 (aMp A₀ L a)).mp (by
    rw [bj W hR]; exact hA₀_sub a)
  let jAR:A₀ →+* R_loc :=
   {
    toFun:=fun a=>(hb6 a).choose
    map_one':=fIj R_loc L (by
      rw [(hb6 1).choose_spec,map_one,map_one])
    map_mul':=fun x y=>fIj R_loc L (by
      calc
       aMp R_loc L (hb6 (x*y)).choose
        = aMp A₀ L (x*y):=(hb6 (x*y)).choose_spec
       _ = aMp A₀ L x*aMp A₀ L y:=map_mul _ _ _
       _ = aMp R_loc L (hb6 x).choose*aMp R_loc L (hb6 y).choose:=by
         rw [(hb6 x).choose_spec,(hb6 y).choose_spec]
       _ = aMp R_loc L ((hb6 x).choose*(hb6 y).choose):=(map_mul _ _ _).symm)
    map_zero':=fIj R_loc L (by
      rw [(hb6 0).choose_spec,map_zero,map_zero])
    map_add':=fun x y=>fIj R_loc L (by
      calc
       aMp R_loc L (hb6 (x+y)).choose
        = aMp A₀ L (x+y):=(hb6 (x+y)).choose_spec
       _ = aMp A₀ L x+aMp A₀ L y:=map_add _ _ _
       _ = aMp R_loc L (hb6 x).choose+aMp R_loc L (hb6 y).choose:=by
         rw [(hb6 x).choose_spec,(hb6 y).choose_spec]
       _ = aMp R_loc L ((hb6 x).choose+(hb6 y).choose):=(map_add _ _ _).symm) }
  obtain ⟨f,hf_monic,hf_root⟩:=s.2
  have hak:IsIntegral R_loc s.1 :=
   ⟨f.map jAR,hf_monic.map jAR,by
    rw [Polynomial.eval₂_map]
    have hcomp:(aMp R_loc L).comp jAR=aMp A₀ L:=by
      ext a; exact (hb6 a).choose_spec
    rwa [hcomp]⟩
  obtain ⟨r,hr⟩:=IsIntegrallyClosed.isIntegral_iff.mp hak
  rw [← bj W hR]
  exact (c7 s.1).mpr ⟨r,hr⟩
 have ha8:∑ P ∈ IsDedekindDomain.primesOverFinset p₀ S,
   Ideal.ramificationIdx' p₀ P*Ideal.inertiaDeg' p₀ P=d:=by
  rw [Ideal.sum_ramification_inertia (R:=A₀) (S:=S) (K:=K₀) (L:=L) hp₀_ne,hfin]
 have hj:∀ P ∈ IsDedekindDomain.primesOverFinset p₀ S,
   ∃ (R:{R:W.toAffine.Point // m•R=.some xQ yQ hQ}),
    (∀ xR yR (hR:W.toAffine.Nonsingular xR yR),R.1=.some xR yR hR →
      P.comap ιCL=(e8 W hR).asIdeal) ∧
    Ideal.ramificationIdx' p₀ P=1 ∧
    Ideal.inertiaDeg' p₀ P=1:=by
  intro P hP
  have hk:P.IsPrime:=((IsDedekindDomain.mem_primesOverFinset_iff hp₀_ne S).mp hP).1;have ha9:P.comap (aMp A₀ S)=p₀:=(((IsDedekindDomain.mem_primesOverFinset_iff hp₀_ne S).mp hP).2).over.symm
  haveI:P.IsPrime:=hk
  have hl:(P.comap ιCL).IsPrime:=Ideal.IsPrime.comap ιCL
  haveI:(P.comap ιCL).IsPrime:=hl
  have hq_ne:P.comap ιCL≠⊥:=by
   intro hbot
   let w:fw W:=cMk W.toAffine
    (C (a-C xQ*b))
   have hb7:w≠0:=by
    intro h0
    have:a-C xQ*b=0:=by
      have:=congrArg (aMp (fw W) L) h0
      rw [map_zero] at this
      have h1:pAe (gl W) (a-C xQ*b)=0:=by
       have hC:∀ r:F[X],aMp (fw W) L (cMk W.toAffine (C r)) =
         pAe (gl W) r:=fun r=>by
        induction r using pIo with
        | add p q hp hq =>
         change aMp (fw W) L (cMk W.toAffine (C (p+q))) =
          pAe (gl W) (p+q)
         rw [map_add,map_add,map_add,map_add,hp,hq]
        | monomial n c =>
         rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow];simp [pAC,Polynomial.aeval_X]; rfl
       exact (hC (a-C xQ*b)).symm.trans this
      by_contra hne
      exact (dh W (by norm_num) (fd W) hne).1 h1
    have hba:a=C xQ*b:=sub_eq_zero.mp this
    have hbu:IsUnit b:=hcop.symm.isUnit_of_dvd ⟨C xQ,by rw [hba,mul_comm]⟩
    have hb8:b.natDegree=0:=Polynomial.natDegree_eq_zero_of_isUnit hbu
    have hb9:a.natDegree=0:=by rw [hba]; exact le_antisymm (le_trans Polynomial.natDegree_mul_le (by rw [hb8,Polynomial.natDegree_C])) (Nat.zero_le _)
    simp [hb8,hb9] at hdeg; have:=pow_pos (Nat.pos_of_ne_zero hm) 2; omega
   have hal:w ∈ P.comap ιCL:=by
    change ιCL w ∈ P
    have hmem_p₀:aMp (fw W) A₀
       (cXX W.toAffine xQ) ∈ p₀ :=
      (tMM A₀ v₀.asIdeal _).mpr
       (iSs (Or.inl rfl))
    have hfac:ιCL w=ιCL (cMk W.toAffine (C b)) *
       aMp A₀ S (aMp (fw W) A₀
        (cXX W.toAffine xQ)):=by
      apply Subtype.ext
      have hL:(ιCL w).1=pAe (gl W) (a-C xQ*b):=by
       change aMp (fw W) L (cMk W.toAffine (C (a-C xQ*b)))=_
       have hC:∀ r:F[X],aMp (fw W) L (cMk W.toAffine (C r)) =
         pAe (gl W) r:=fun r=>by
        induction r using pIo with
        | add p q hp hq =>
         change aMp (fw W) L (cMk W.toAffine (C (p+q))) =
          pAe (gl W) (p+q)
         rw [map_add,map_add,map_add,map_add,hp,hq]
        | monomial n c =>
         rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow];simp [pAC,Polynomial.aeval_X]; rfl
       exact hC (a-C xQ*b)
      have hR:(ιCL (cMk W.toAffine (C b)) *
        aMp A₀ S (aMp (fw W) A₀
         (cXX W.toAffine xQ))).1 =
        pAe (gl W) b*(ψ (gl W)-aMp F L xQ):=by
       change aMp F[X] L b*aMp A₀ L (aMp (fw W) A₀
        (cXX W.toAffine xQ))=_
       rw [hψ_alg,ha5]
       have hxC:aMp (fw W) L (cXX W.toAffine xQ) =
         gl W-aMp F L xQ:=by
        simp [cXX,map_sub]; rfl
       rw [hxC,map_sub,ψ.commutes];change aMp F[X] L b*_=_
       have hCb:aMp F[X] L b=pAe (gl W) b:=by
        have hC:∀ r:F[X],aMp (fw W) L (cMk W.toAffine (C r)) =
          pAe (gl W) r:=fun r=>by
         induction r using pIo with
         | add p q hp hq =>
          change aMp (fw W) L (cMk W.toAffine (C (p+q))) =
           pAe (gl W) (p+q)
          rw [map_add,map_add,map_add,map_add,hp,hq]
         | monomial n c =>
          rw [← pCm,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow];simp [pAC,Polynomial.aeval_X]; rfl
        exact hC b
       rw [hCb]
      rw [hL,hR,map_sub,map_mul,mul_sub,pAC];rw [← hrel]; ring
    rw [hfac]
    exact P.mul_mem_left _ (by rwa [← iMc,ha9])
   rw [hbot,Ideal.mem_bot] at hal;exact hb7 hal
  haveI:(P.comap ιCL).IsMaximal:=am W _ hq_ne
  obtain ⟨xR,yR,hR,hq_eq⟩:=af W (P.comap ιCL)
  let vR:=e8 W hR;have ham:vR.asIdeal=P.comap ιCL:=hq_eq.symm
  let P_h:H1s S:=⟨P,hk,fun hbot=>hp₀_ne (by
   rw [← ha9,hbot]; ext z;simp only [iMc,Ideal.mem_bot]
   exact ⟨fun h=>ha6 (h.trans (map_zero _).symm),fun h=>by rw [h,map_zero]⟩)⟩
  have h5:∀ z:fw W,P_h.valuation L (ψ (aMp (fw W) L z))<1↔z ∈ v₀.asIdeal:=fun z=>by
   have hbb:ψ (aMp (fw W) L z)=aMp S L (aMp A₀ S (aMp (fw W) A₀ z)):=by
    change ψ (aMp (fw W) L z)=aMp A₀ L (aMp (fw W) A₀ z);rw [hψ_alg,ha5]
   rw [hbb,P_h.valuation_lt_one_iff_mem,← iMc,ha9];exact tMM A₀ v₀.asIdeal z
  haveI:DVR (lAt vR.asIdeal) :=
   lDV (fw W) vR.ne_bot _
  haveI:IsFractionRing (lAt vR.asIdeal) L :=
   iFR vR.asIdeal.primeCompl _ L
  have hval_eq:∀ f:L,P_h.valuation L f=vR.valuation L f:=by
   have hbp:∀ z:fw W,P_h.valuation L (aMp (fw W) L z)≤1 :=
    fun z=>P_h.valuation_le_one (ιCL z)
   have hbq:∀ z:fw W,z ∈ vR.asIdeal →
      P_h.valuation L (aMp (fw W) L z)<1:=fun z hz=>by
    rw [ham] at hz;exact (P_h.valuation_lt_one_iff_mem (ιCL z)).mpr hz
   have hbc:∀ f:L,vR.valuation L f≤1→P_h.valuation L f≤1:=fun f hf=>by
    obtain ⟨fR,hfR⟩:=(c7 f).mp (by rwa [bj W hR])
    obtain ⟨⟨c,s⟩,hcs⟩:=IsLocalization.surj vR.asIdeal.primeCompl fR
    have hs_eq:P_h.valuation L (aMp (fw W) L s.1)=1 :=
      le_antisymm (hbp s.1) (not_lt.mp fun hlt=>by
       have hmem:s.1 ∈ P.comap ιCL:=(P_h.valuation_lt_one_iff_mem (ιCL s.1)).mp hlt;rw [← ham] at hmem
       exact s.2 hmem)
    have hs_ne:aMp (fw W) L s.1≠0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _)
       (mem_nonZeroDivisors_of_ne_zero fun h0=>s.2 (h0 ▸ vR.asIdeal.zero_mem))
    have han:f*aMp (fw W) L s.1=aMp (fw W) L c:=by
      rw [← hfR]
      have:=congrArg (aMp (lAt vR.asIdeal) L) hcs
      rw [map_mul,← sAp (fw W) _ L,← sAp (fw W) _ L] at this;exact this
    rw [eq_div_of_mul_eq hs_ne han,map_div₀,hs_eq,div_one];exact hbp c
   have hao:∀ f:L,vR.valuation L f<1→P_h.valuation L f<1:=fun f hf=>by
    obtain ⟨fR,hfR⟩:=(c7 f).mp (by rw [bj W hR]; exact hf.le)
    obtain ⟨⟨c,s⟩,hcs⟩:=IsLocalization.surj vR.asIdeal.primeCompl fR
    have hs_eq:P_h.valuation L (aMp (fw W) L s.1)=1 :=
      le_antisymm (hbp s.1) (not_lt.mp fun hlt=>by
       have hmem:s.1 ∈ P.comap ιCL:=(P_h.valuation_lt_one_iff_mem (ιCL s.1)).mp hlt;rw [← ham] at hmem
       exact s.2 hmem)
    have hs_ne:aMp (fw W) L s.1≠0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _)
       (mem_nonZeroDivisors_of_ne_zero fun h0=>s.2 (h0 ▸ vR.asIdeal.zero_mem))
    have han:f*aMp (fw W) L s.1=aMp (fw W) L c:=by
      rw [← hfR]
      have:=congrArg (aMp (lAt vR.asIdeal) L) hcs
      rw [map_mul,← sAp (fw W) _ L,← sAp (fw W) _ L] at this;exact this
    have hc_mem:c ∈ vR.asIdeal:=by
      have hbd:vR.valuation L (aMp (fw W) L c)<1:=by
       rw [← han,map_mul,show vR.valuation L (aMp (fw W) L s.1)=1 from
        le_antisymm (vR.valuation_le_one _) (not_lt.mp fun h=>s.2 ((vR.valuation_lt_one_iff_mem _).mp h)),mul_one]
       exact hf
      exact (vR.valuation_lt_one_iff_mem c).mp hbd
    rw [eq_div_of_mul_eq hs_ne han,map_div₀,hs_eq,div_one];exact hbq c hc_mem
   have hn:∀ f:L,P_h.valuation L f≤1↔vR.valuation L f≤1:=fun f =>
    ⟨fun hp=>not_lt.mp fun hgt=>by
       have hinv:vR.valuation L f⁻¹<1:=by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
       have haa:=hao f⁻¹ hinv; rw [map_inv₀] at haa
       have hpos:0<P_h.valuation L f :=
        zero_lt_iff.mpr ((P_h.valuation L).ne_zero_iff.mpr (by intro h; simp [h] at hgt))
       exact not_le.mpr haa (one_le_inv_iff₀.mpr ⟨hpos,hp⟩),
      hbc f⟩
   obtain ⟨ϖ,hϖ⟩:=eIr (lAt vR.asIdeal)
   have hϖ_val:vR.valuation L (aMp _ L ϖ)=mOa (-1:ℤ):=by
    rw [← bj W hR]
    let v_loc:H1s (lAt vR.asIdeal) :=
      ⟨mId _,(mId.isMaximal _).isPrime,ce _⟩
    change v_loc.valuation L _=_;rw [vOA];exact v_loc.intValuation_singleton hϖ.ne_zero ((iIu ϖ).mp hϖ)
   have hϖ_P:P_h.valuation L (aMp _ L ϖ)=mOa (-1:ℤ):=by
    have hlt1:P_h.valuation L (aMp _ L ϖ)<1:=hao _ (by rw [hϖ_val]; decide)
    obtain ⟨πL,hπ_val⟩:=P_h.valuation_exists_uniformizer L
    have hπ_val':P_h.valuation L πL=mOa (-1:ℤ):=hπ_val
    have hπ_le:vR.valuation L πL≤1:=(hn _).mp (by rw [hπ_val']; decide)
    have hπ_lt:vR.valuation L πL<1:=by
      by_contra hnl; push_neg at hnl
      have h1:vR.valuation L πL=1:=le_antisymm hπ_le hnl
      have h2:P_h.valuation L πL=1 :=
       le_antisymm ((hn _).mpr h1.le) (not_lt.mp fun h=>by
        have hinv:P_h.valuation L πL⁻¹≤1:=(hn πL⁻¹).mpr (by
         rw [map_inv₀,h1,inv_one])
        rw [map_inv₀] at hinv
        have hpos:0<P_h.valuation L πL:=by rw [hπ_val']; exact WithZero.zero_lt_coe _
        exact not_le.mpr h (inv_le_one_iff₀.mp hinv |>.resolve_left (not_le_of_gt hpos)))
      rw [hπ_val'] at h2; exact absurd h2 (by decide)
    have hπ_ne:πL≠0:=by
      intro h0; rw [h0,map_zero] at hπ_val'; exact absurd hπ_val' (by decide)
    have hϖ_ne:aMp (lAt vR.asIdeal) L ϖ≠0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
    have hab:vR.valuation L (πL/aMp _ L ϖ)≤1:=by
      rw [map_div₀,hϖ_val]
      obtain ⟨γ,hγ⟩:=wNz.mp ((vR.valuation L).ne_zero_iff.mpr hπ_ne)
      rw [← hγ] at hπ_lt ⊢
      have hn1:mTa γ≤-1:=by
       rw [show (1:ℤᵐ⁰)=WithZero.coe (1:Multiplicative ℤ) from rfl,wLt,show γ=mOa (mTa γ) from (ofAdd_toAdd γ).symm,show (1:Multiplicative ℤ)=mOa 0 from rfl,Multiplicative.ofAdd_lt] at hπ_lt;omega
      rw [show γ=mOa (mTa γ) from (ofAdd_toAdd γ).symm,← WithZero.coe_div,← ofAdd_sub,show (1:ℤᵐ⁰)=WithZero.coe (mOa (0:ℤ)) from rfl,wLe,Multiplicative.ofAdd_le];omega
    have hap:=(hn _).mpr hab;rw [map_div₀,hπ_val'] at hap
    have hbr:mOa (-1:ℤ)≤P_h.valuation L (aMp _ L ϖ):=by
      rwa [div_le_one₀ (zero_lt_iff.mpr ((P_h.valuation L).ne_zero_iff.mpr hϖ_ne))] at hap
    obtain ⟨γ,hγ⟩:=wNz.mp ((P_h.valuation L).ne_zero_iff.mpr hϖ_ne)
    rw [← hγ] at hlt1 hbr ⊢
    have h1:mTa γ<0:=by
      rw [show (1:ℤᵐ⁰)=WithZero.coe (mOa (0:ℤ)) from rfl,show γ=mOa (mTa γ) from (ofAdd_toAdd γ).symm,wLt,Multiplicative.ofAdd_lt] at hlt1;exact hlt1
    have h2:-1≤mTa γ:=by
      rw [show γ=mOa (mTa γ) from (ofAdd_toAdd γ).symm,wLe,Multiplicative.ofAdd_le] at hbr;exact hbr
    have heq_γ:γ=mOa (-1:ℤ):=by
      rw [← ofAdd_toAdd γ]; congr 1; omega
    rw [heq_γ]
   intro f
   by_cases hf0:f=0
   · simp [hf0]
   ·
    obtain ⟨a',b',hb',hdiv⟩:=dSj (A:=lAt vR.asIdeal) f
    have haq:∀ x:lAt vR.asIdeal,P_h.valuation L (aMp _ L x)=vR.valuation L (aMp _ L x):=fun x=>by
      by_cases hx0:x=0
      · simp [hx0]
      ·
       obtain ⟨n,u,hxu⟩:=eUm hx0 hϖ
       have hu1:vR.valuation L (aMp (lAt vR.asIdeal) L (u:_))=1 :=
        le_antisymm (by rw [← bj W hR]; exact (c7 _).mpr ⟨u,rfl⟩)
         (not_lt.mp fun hlt=>(mId.isMaximal _).ne_top
          (iEt _ ((bq _).mp (by rwa [bj W hR])) u.isUnit))
       have hu2:P_h.valuation L (aMp (lAt vR.asIdeal) L (u:_))=1 :=
        le_antisymm ((hn _).mpr hu1.le) (not_lt.mp fun hlt=>by
         have hu_ne:aMp (lAt vR.asIdeal) L (u:_)≠0 :=
          map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero u.ne_zero)
         have hgt:1<P_h.valuation L (aMp (lAt vR.asIdeal) L (u:_))⁻¹:=by
          rw [map_inv₀]; exact (one_lt_inv₀ (zero_lt_iff.mpr ((P_h.valuation L).ne_zero_iff.mpr hu_ne))).mpr hlt
         have hbe:1<vR.valuation L (aMp (lAt vR.asIdeal) L (u:_))⁻¹ :=
          lt_of_not_ge fun hle=>not_le.mpr hgt ((hn _).mpr hle)
         rw [map_inv₀,hu1,inv_one] at hbe
         exact lt_irrefl 1 hbe)
       rw [hxu,map_mul,map_pow,map_mul,map_pow,map_mul,map_pow,hu1,hu2,hϖ_val,hϖ_P]
    rw [← hdiv,map_div₀,map_div₀,haq a',haq b']
  have hmR:m•(.some xR yR hR:W.toAffine.Point)=.some xQ yQ hQ:=by
   let R_pt:W.toAffine.Point:=.some xR yR hR;let mR_pt:W.toAffine.Point:=m•R_pt
   have ho:∀ z:fw W,z≠0→z ∈ v₀.asIdeal →
      0<gj W mR_pt (aMp (fw W) L z):=fun z hz0 hz=>by
      have hzi:aMp (fw W) L z≠0 :=
       map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero hz0)
      have har:=(e3 W hm hmF R_pt hzi).symm;change gj W mR_pt (aMp (fw W) L z)=_ at har;rw [har];change 0<f6 W hR (ψ (aMp (fw W) L z))
      refine (dm W hR (by simpa [map_zero] using ψ.injective.ne hzi)).mpr ?_
      rw [← hval_eq];exact (h5 z).mpr hz
   cases hms:mR_pt with
   | zero =>
    have hac:cXX W.toAffine xQ ∈ v₀.asIdeal :=
      iSs (Or.inl rfl)
    have had:cXX W.toAffine xQ≠0:=fun h0=>by
      have:=congrArg (aMp (fw W) L) h0
      rw [map_zero] at this
      have hxC:aMp (fw W) L (cXX W.toAffine xQ) =
        gl W-aMp F L xQ:=by
       simp [cXX,map_sub]; rfl
      rw [hxC] at this;have hord0:=fd W;rw [sub_eq_zero.mp this] at hord0
      by_cases hx0:xQ=0
      · rw [hx0,map_zero,d4] at hord0; omega
      ·
       have:=fa W .zero (c:=xQ) hx0
       change gd (W:=W) (aMp F L xQ)=0 at this;rw [this] at hord0; omega
    have hpos:=ho _ had hac;rw [hms] at hpos
    have has:aMp (fw W) L (cXX W.toAffine xQ) =
       gl W-aMp F L xQ:=by
      simp [cXX,map_sub]; rfl
    rw [has] at hpos;change 0<gd (W:=W) (gl W-aMp F L xQ) at hpos;have h0:=fd W
    have hsub:gl W-aMp F L xQ=gl W+(-aMp F L xQ):=by ring
    by_cases hxQ0:xQ=0
    · rw [hxQ0,map_zero,sub_zero,h0] at hpos; omega
    ·
      have hs:aMp F L xQ≠0:=by simpa [map_zero] using (aMp F L).injective.ne hxQ0
      have hneg_ord:gd (W:=W) (-aMp F L xQ)=0:=by
       rw [ft W hs];exact fa W .zero hxQ0
      have hx_ne:gl W≠0:=fun h=>by rw [h,d4] at h0; omega
      have ht:=cu W hx_ne (neg_ne_zero.mpr hs)
       (by rw [h0,hneg_ord]; omega)
      rw [hsub,ht.2,h0] at hpos; omega
   | some x' y' h' =>
    have h3:∀ z:fw W,z ∈ v₀.asIdeal→z ∈ (e8 W h').asIdeal:=fun z hz=>by
      by_cases hz0:z=0
      · rw [hz0]; exact Ideal.zero_mem _
      ·
       have hzi:aMp (fw W) L z≠0 :=
        map_ne_zero_of_mem_nonZeroDivisors _ (fIj _ _) (mem_nonZeroDivisors_of_ne_zero hz0)
       have hpos:=ho z hz0 hz;rw [hms] at hpos;exact ((e8 W h').valuation_lt_one_iff_mem z).mp ((dm W h' hzi).mp hpos)
    have hle:v₀.asIdeal≤(e8 W h').asIdeal:=fun z hz=>h3 z hz
    have hat:v₀.asIdeal=(e8 W h').asIdeal :=
      v₀.isPrime.isMaximal v₀.ne_bot |>.eq_of_le ((e8 W h').isPrime.ne_top) hle
    have hxy_eq:=cj W hQ h' hat
    obtain ⟨hx_e,hy_e⟩:=hxy_eq; subst hx_e hy_e; exact hms
  have he1:Ideal.ramificationIdx' p₀ P=1:=by
   obtain ⟨ϖ,hϖ⟩:=eIr A₀
   have hϖ_span:p₀=iSp {ϖ}:=(iIu ϖ).mp hϖ
   have hϖ_ne_L:origMap ϖ≠0 :=
    map_ne_zero_of_mem_nonZeroDivisors origMap h6 (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
   have hϖ_ordQ:gj W (.some xQ yQ hQ) (origMap ϖ)=1:=by
    have hv:v₀.valuation L (origMap ϖ)=mOa (-1:ℤ):=by
      letI:Algebra A₀ L:=origMap.toAlgebra
      haveI:IsFractionRing A₀ L :=
       iFR v₀.asIdeal.primeCompl A₀ L
      rw [← bj W hQ]
      let v_loc:H1s A₀ :=
       ⟨p₀,(mId.isMaximal A₀).isPrime,hp₀_ne⟩
      change v_loc.valuation L (aMp A₀ L ϖ)=_;rw [vOA (K:=L) v_loc ϖ];exact v_loc.intValuation_singleton hϖ.ne_zero hϖ_span
    have hbf:v₀.valuation L (origMap ϖ)≠0:=by rw [hv]; decide
    change f6 W hQ (origMap ϖ)=1;rw [f6,dif_neg hbf]
    have hu:wUz hbf=mOa (-1:ℤ) :=
      wCi (by rw [wCu,hv])
    rw [hu]; simp
   have hϖ_ordR:gj W (.some xR yR hR) (ψ (origMap ϖ))=1:=by
    rw [e3 W hm hmF (.some xR yR hR) hϖ_ne_L,hmR,hϖ_ordQ]
   have hae:P_h.valuation L (aMp S L (aMp A₀ S ϖ))=mOa (-1:ℤ):=by
    have hbg:aMp S L (aMp A₀ S ϖ)=ψ (origMap ϖ):=hψ_alg ϖ;rw [hbg,hval_eq]
    have hv:vR.valuation L (ψ (origMap ϖ))≠0 :=
      (vR.valuation L).ne_zero_iff.mpr (by simpa [map_zero] using ψ.injective.ne hϖ_ne_L)
    obtain ⟨γ,hγ⟩:=wNz.mp hv
    change f6 W hR (ψ (origMap ϖ))=1 at hϖ_ordR;rw [f6,dif_neg hv] at hϖ_ordR
    have hu:wUz hv=γ:=wCi (by rw [wCu,hγ])
    rw [hu] at hϖ_ordR;rw [← hγ,← ofAdd_toAdd γ]; congr 2; omega
   refine Ideal.ramificationIdx'_spec (by rw [pow_one,Ideal.map_le_iff_le_comap,ha9]) ?_
   intro hle2
   have hbh:aMp A₀ S ϖ ∈ P^2:=hle2 (Ideal.mem_map_of_mem _ (by rw [hϖ_span]; exact Ideal.mem_span_singleton_self ϖ))
   have hle_val:P_h.valuation L (aMp S L (aMp A₀ S ϖ))≤mOa (-2:ℤ):=by
    rw [vOA];exact (P_h.intValuation_le_pow_iff_mem _ 2).mpr hbh
   rw [hae] at hle_val
   have:(-1:ℤ)≤-2:=by
    rw [wLe,Multiplicative.ofAdd_le] at hle_val; exact hle_val
   omega
  have hf1:Ideal.inertiaDeg' p₀ P=1:=by
   letI:Algebra (A₀⧸p₀) (S⧸P):=Ideal.Quotient.algebraQuotientOfLEComap ha9.ge
   let LocR:=lAt vR.asIdeal;let mR_id:Ideal LocR:=mId LocR
   have hbi:(W.toAffine.polynomial.eval (C yR)).eval xR=0:=by
    change ((Y^2+C (C W.toAffine.a₁*X+C W.toAffine.a₃)*Y -
      C (X^3+C W.toAffine.a₂*X^2+C W.toAffine.a₄*X+C W.toAffine.a₆)).eval
      (C yR)).eval xR=0
    simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
    linear_combination (W.toAffine.equation_iff xR yR).mp hR.1
   let eResR:(LocR⧸mR_id) ≃ₐ[F] F :=
    AlgEquiv.ofRingEquiv
      (f:=(eQM vR.asIdeal LocR).symm.trans
       (qXY hbi).toRingEquiv) fun c=>by
      change (qXY hbi)
       ((eQM vR.asIdeal LocR).symm
        (qMk mR_id (aMp F LocR c)))=c
      have h1:qMk mR_id (aMp F LocR c) =
        (eQM vR.asIdeal LocR)
         (qMk vR.asIdeal (aMp F (fw W) c)):=by
       rw [eQa];exact congrArg (qMk mR_id) (sAp F (fw W) LocR c)
      rw [h1,RingEquiv.symm_apply_apply];exact (qXY hbi).commutes c
   have hd:fSu (algebraMap (A₀⧸p₀) (S⧸P)):=by
    intro z
    obtain ⟨s,rfl⟩:=qSj z
    have hau:vR.valuation L s.1≤1:=haj hR hmR s
    have haf:gg LocR L s.1≤1:=by
      rw [bj W hR]; exact hau
    have hEx:=(c7 (A:=LocR) s.1).mp haf;let sR:LocR:=hEx.choose;have hw:aMp LocR L sR=s.1:=hEx.choose_spec;let c:F:=eResR (qMk mR_id sR)
    refine ⟨qMk p₀ (aMp F A₀ c),?_⟩
    change qMk P (aMp A₀ S (aMp F A₀ c))=qMk P s
    symm
    rw [← sub_eq_zero,← map_sub,qZr]
    have hlt:P_h.valuation L (s.1-aMp F L c)<1:=by
      rw [hval_eq]
      have hag:s.1-aMp F L c=aMp LocR L (sR-aMp F LocR c):=by
       rw [map_sub,hw]
       congr 1
       rw [sAp F (fw W) LocR c,← sAp (fw W) LocR L,← sAp F (fw W) L]
      rw [hag,← bj W hR,bq,← qZr];apply eResR.injective; rw [map_zero,map_sub,map_sub];have hc_eq:qMk mR_id (algebraMap F LocR c)=algebraMap F (LocR⧸mR_id) c:=rfl;rw [hc_eq,eResR.commutes]; change c-c=0; exact sub_self c
    let t_s:S:=s-aMp A₀ S (aMp F A₀ c)
    have hb4:aMp S L t_s=s.1-aMp F L c:=by
      dsimp only [t_s];rw [map_sub];change s.1-aMp A₀ L (aMp F A₀ c)=s.1-aMp F L c;rw [hψ_alg,ha4,ψ.commutes]
    have hav:P_h.intValuation t_s<1:=by
      have h1:P_h.intValuation t_s=P_h.valuation L (aMp S L t_s) :=
       (vOA (K:=L) P_h t_s).symm
      rw [h1,hb4]; exact hlt
    exact (P_h.intValuation_lt_one_iff_mem t_s).mp hav
   exact ap ha9 hd
  exact ⟨⟨.some xR yR hR,hmR⟩,fun x' y' h' heq=>by injection heq with hx hy; subst hx hy; exact ham.symm,he1,hf1⟩
 let toR:IsDedekindDomain.primesOverFinset p₀ S→{R:W.toAffine.Point // m•R=.some xQ yQ hQ} :=
  fun P=>(hj P.1 P.2).choose
 have ha1:fIn toR:=fun P₁ P₂ h=>by
  apply Subtype.ext
  have h1:=(hj P₁.1 P₁.2).choose_spec.1;have h2:=(hj P₂.1 P₂.2).choose_spec.1
  have hne0:(toR P₁).1≠0:=fun h0=>by
   have:=(toR P₁).2; rw [h0,smul_zero] at this; cases this
  cases hp:(toR P₁).1 with
  | zero=>exact absurd hp hne0
  | some xR yR hR =>
   have hc1:=h1 xR yR hR hp;have hc2:=h2 xR yR hR ((congrArg Subtype.val h).symm.trans hp);have ham:(e8 W hR).asIdeal=P₁.1.comap ιCL:=hc1.symm
   have hbj:∀ P ∈ IsDedekindDomain.primesOverFinset p₀ S,P≠⊥:=fun P hP hbot=>by
    have hbk:=(((IsDedekindDomain.mem_primesOverFinset_iff hp₀_ne S).mp hP).2).over.symm;rw [hbot] at hbk;apply hp₀_ne;rw [← hbk]; ext z;simp only [iMc,Ideal.mem_bot]
    exact ⟨fun h=>ha6 (h.trans (map_zero _).symm),fun h=>by rw [h,map_zero]⟩
   let P₁_h:H1s S:=⟨P₁.1,((IsDedekindDomain.mem_primesOverFinset_iff hp₀_ne S).mp P₁.2).1,hbj P₁.1 P₁.2⟩
   let P₂_h:H1s S:=⟨P₂.1,((IsDedekindDomain.mem_primesOverFinset_iff hp₀_ne S).mp P₂.2).1,hbj P₂.1 P₂.2⟩
   ext s
   rw [← P₁_h.valuation_lt_one_iff_mem (K:=L) s,← P₂_h.valuation_lt_one_iff_mem (K:=L) s];have hbl:(e8 W hR).valuation L s.1≤1:=haj hR (hp ▸ (toR P₁).2) s
   haveI:DVR (lAt (e8 W hR).asIdeal) :=
    lDV (fw W) (e8 W hR).ne_bot _
   haveI:IsFractionRing (lAt (e8 W hR).asIdeal) L :=
    iFR (e8 W hR).asIdeal.primeCompl _ L
   have hbm:∀ (P:H1s S),P.asIdeal.comap ιCL=(e8 W hR).asIdeal →
      (P.valuation L s.1<1↔(e8 W hR).valuation L s.1<1):=by
    intro P hPc
    have haf:gg (lAt (e8 W hR).asIdeal) L s.1≤1:=by
      rw [bj W hR]; exact hbl
    obtain ⟨sR,hs_eq⟩:=(c7 s.1).mp haf
    obtain ⟨⟨c,t⟩,hct⟩:=IsLocalization.surj (e8 W hR).asIdeal.primeCompl sR
    have hmul:s.1*aMp (fw W) L t.1=aMp (fw W) L c:=by
      rw [← hs_eq]
      have:=congrArg (aMp (lAt (e8 W hR).asIdeal) L) hct
      rw [map_mul,← sAp (fw W) _ L,← sAp (fw W) _ L] at this;exact this
    have hbs:P.valuation L (aMp (fw W) L t.1)=1 :=
      le_antisymm (P.valuation_le_one (ιCL t.1)) (not_lt.mp fun hlt=>by
       have hm:t.1 ∈ P.asIdeal.comap ιCL:=(P.valuation_lt_one_iff_mem (ιCL t.1)).mp hlt;rw [hPc] at hm
       exact t.2 hm)
    have hbn:(e8 W hR).valuation L (aMp (fw W) L t.1)=1 :=
      le_antisymm ((e8 W hR).valuation_le_one t.1) (not_lt.mp fun hlt =>
       t.2 (((e8 W hR).valuation_lt_one_iff_mem t.1).mp hlt))
    have h1:P.valuation L s.1=P.valuation L (aMp (fw W) L c):=by
      have:=congrArg (P.valuation L) hmul; rw [map_mul,hbs,mul_one] at this; exact this
    have h2:(e8 W hR).valuation L s.1=(e8 W hR).valuation L (aMp (fw W) L c):=by
      have:=congrArg ((e8 W hR).valuation L) hmul; rw [map_mul,hbn,mul_one] at this; exact this
    rw [h1,h2,show aMp (fw W) L c=aMp S L (ιCL c) from rfl,P.valuation_lt_one_iff_mem (ιCL c),← show aMp (fw W) L c=aMp S L (ιCL c) from rfl,(e8 W hR).valuation_lt_one_iff_mem c,← hPc];rfl
   exact (hbm P₁_h hc1).trans (hbm P₂_h hc2).symm
 have he:fSu toR:=fun ⟨R,hR_eq⟩=>by
  have haw:R≠0:=fun h0=>by rw [h0,smul_zero] at hR_eq; cases hR_eq
  cases R with
  | zero=>exact absurd rfl haw
  | some xR yR hR =>
   let vR:=e8 W hR
   let P_R:Ideal S :=
    {
      carrier:={s:S|vR.valuation L s.1<1}
      add_mem':=fun hx hy=>(vR.valuation L).map_add _ _ |>.trans_lt (max_lt hx hy)
      zero_mem':=by simp
      smul_mem':=fun r x hx=>by
       change vR.valuation L (r.1*x.1)<1;rw [map_mul]
       exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (haj hR hR_eq r)) hx }
   have hk:P_R.IsPrime :=
    ⟨fun htop=>by
       have h1:(1:S) ∈ P_R:=by rw [htop]; trivial
       simp [P_R] at h1,
     fun {x y} hxy=>by
       by_contra h; push_neg at h
       have hx:vR.valuation L x.1=1:=le_antisymm (haj hR hR_eq x) (not_lt.mp h.1);have hy:vR.valuation L y.1=1:=le_antisymm (haj hR hR_eq y) (not_lt.mp h.2);change vR.valuation L (x.1*y.1)<1 at hxy
       rw [map_mul,hx,hy,mul_one] at hxy; exact lt_irrefl 1 hxy⟩
   have ha9:P_R.comap (aMp A₀ S)=p₀:=by
    ext a
    change vR.valuation L (aMp A₀ L a)<1↔a ∈ p₀;rw [hψ_alg a]
    have hv_eq:vR.valuation L (ψ (origMap a))<1↔v₀.valuation L (origMap a)<1:=by
      by_cases ha0:a=0
      · simp [ha0]
      ·
       have hbt:origMap a≠0 :=
        map_ne_zero_of_mem_nonZeroDivisors origMap h6 (mem_nonZeroDivisors_of_ne_zero ha0)
       have hord:=e3 W hm hmF (.some xR yR hR) hbt;rw [hR_eq] at hord
       have hpos:=congrArg (fun n:ℤ=>(0<n)) hord
       have hpos':(0<gj W (.some xR yR hR) (gi W m hm hmF (origMap a))↔0<gj W (.some xQ yQ hQ) (origMap a)) :=
        Iff.of_eq hpos
       rw [dm W hR (by simpa [map_zero] using ψ.injective.ne hbt),dm W hQ hbt] at hpos'
       exact hpos'
    rw [hv_eq]
    obtain ⟨⟨c,t⟩,hct⟩:=IsLocalization.surj v₀.asIdeal.primeCompl a
    have hax:v₀.valuation L (origMap (aMp (fw W) A₀ t.1))=1:=by
      rw [ha5]
      exact le_antisymm (v₀.valuation_le_one t.1) (not_lt.mp fun hlt =>
       t.2 ((v₀.valuation_lt_one_iff_mem t.1).mp hlt))
    have hay:v₀.valuation L (origMap a)=v₀.valuation L (origMap (aMp (fw W) A₀ c)):=by
      have:=congrArg (fun z=>v₀.valuation L (origMap z)) hct
      rw [map_mul,map_mul,hax,mul_one] at this; exact this
    rw [hay,ha5,v₀.valuation_lt_one_iff_mem c]
    constructor
    ·
      intro hc
      have hah:IsUnit (aMp (fw W) A₀ t.1):=IsLocalization.map_units A₀ t
      have haz:aMp (fw W) A₀ c ∈ p₀ :=
       (tMM A₀ v₀.asIdeal c).mpr hc
      rw [← hct] at haz
      exact (Ideal.unit_mul_mem_iff_mem p₀ hah).mp (by rwa [mul_comm] at haz)
    ·
      intro ha_m
      have haz:aMp (fw W) A₀ c ∈ p₀:=by
       rw [← hct]; exact p₀.mul_mem_right _ ha_m
      exact (tMM A₀ v₀.asIdeal c).mp haz
   have hb0:P_R ∈ IsDedekindDomain.primesOverFinset p₀ S :=
    (IsDedekindDomain.mem_primesOverFinset_iff hp₀_ne S).mpr ⟨hk,⟨ha9.symm⟩⟩
   refine ⟨⟨P_R,hb0⟩,Subtype.ext ?_⟩
   have ha2:P_R.comap ιCL=vR.asIdeal:=by
    ext z; exact vR.valuation_lt_one_iff_mem z
   cases hp:(toR ⟨P_R,hb0⟩).1 with
   | zero =>
    have h0:=(toR ⟨P_R,hb0⟩).2
    rw [hp,show (WPt.zero:W.toAffine.Point)=0 from rfl,smul_zero] at h0
    cases h0
   | some x' y' h' =>
    have hc:=(hj P_R hb0).choose_spec.1 x' y' h' hp;have hat:(e8 W h').asIdeal=vR.asIdeal:=hc.symm.trans ha2;have hxy:=cj W h' hR hat
    congr 1 <;> [exact hxy.1; exact hxy.2]
 have ha3:(IsDedekindDomain.primesOverFinset p₀ S).card=d:=by
  rw [← ha8]
  have hbo:∑ P ∈ IsDedekindDomain.primesOverFinset p₀ S,
    Ideal.ramificationIdx' p₀ P*Ideal.inertiaDeg' p₀ P =
    ∑ _P ∈ IsDedekindDomain.primesOverFinset p₀ S,(1:ℕ) :=
   Finset.sum_congr rfl fun P hP=>by
    rw [(hj P hP).choose_spec.2.1,(hj P hP).choose_spec.2.2,mul_one]
  rw [hbo,Finset.sum_const,smul_eq_mul,mul_one]
 exact (Nat.card_congr (Equiv.ofBijective toR ⟨ha1,he⟩)).symm.trans (by
  rw [Nat.card_eq_finsetCard,ha3])
lemma card_torsion_eq_sq (W:WCr F) [W.IsElliptic]
  {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  Nat.card (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker=m^2:=by
 obtain ⟨a,b,hcop,hb,hdeg,hrel⟩:=cw W hm hmF
 have hd_pos:0<m^2:=pow_pos (Nat.pos_of_ne_zero hm) 2
 have h1:b.coeff (m^2)≠0∨a.coeff (m^2)≠0:=by
  rcases le_max_iff.mp (le_of_eq hdeg.symm) with ha|hb'
  ·
   right; have ha_eq:a.natDegree=m^2:=by omega
   intro h0
   have ha0:a=0:=Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff,ha_eq]; exact h0)
   rw [ha0,Polynomial.natDegree_zero] at ha_eq; omega
  ·
   left; have:b.natDegree=m^2:=by omega
   intro h0; exact hb (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff,this]; exact h0))
 obtain ⟨xQ,hxQ⟩:∃ x:F,b.coeff (m^2)*x-a.coeff (m^2)≠0:=by
  rcases h1 with hb0|ha0
  ·
   refine ⟨a.coeff (m^2)/b.coeff (m^2)+1,?_⟩
   rw [mul_add,mul_div_cancel₀ _ hb0,mul_one,add_sub_cancel_left]; exact hb0
  · exact ⟨0,by simp [ha0]⟩
 obtain ⟨yQ,hQ⟩:=el W xQ
 have h2:=ck W hm hmF a b hcop hb hdeg hrel hQ hxQ
 have hne:Nonempty {R:W.toAffine.Point // m•R=.some xQ yQ hQ} :=
  Nat.card_pos_iff.mp (by omega) |>.1
 obtain ⟨⟨R₀,hR₀⟩⟩:=hne
 let e:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker ≃
   {R:W.toAffine.Point // m•R=.some xQ yQ hQ} :=
  {
   toFun:=fun S=>⟨R₀+S.val,by rw [smul_add,hR₀,show m•S.val=0 from S.property,add_zero]⟩
   invFun:=fun R=>⟨R.val-R₀,by rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,smul_sub,R.property,hR₀,sub_self]⟩
   left_inv:=fun S=>Subtype.ext (add_sub_cancel_left R₀ S.val)
   right_inv:=fun R=>Subtype.ext (add_sub_cancel R₀ R.val) }
 exact (Nat.card_congr e).trans h2
lemma cl (W:WCr F) [W.IsElliptic]
  {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  Finite (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker :=
 Nat.finite_of_card_ne_zero (by rw [card_torsion_eq_sq W hm hmF]; exact pow_ne_zero 2 hm)
lemma dn (W:WCr F) [W.IsElliptic]
  {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) :
  fSu (fun P:W.toAffine.Point=>m•P):=by
 classical
 intro Q
 cases Q with
 | zero=>exact ⟨0,smul_zero m⟩
 | some xQ yQ hQ =>
  obtain ⟨a,b,hcop,hb,hdeg,hrel⟩:=cw W hm hmF
  have hd_pos:0<m^2:=pow_pos (Nat.pos_of_ne_zero hm) 2
  have h2:∀ {x y:F} (h:W.toAffine.Nonsingular x y),
    b.coeff (m^2)*x-a.coeff (m^2)≠0 →
    ∃ R:W.toAffine.Point,m•R=.some x y h:=fun h hx=>by
   have hc:=ck W hm hmF a b hcop hb hdeg hrel h hx
   obtain ⟨⟨R,hR⟩⟩:=(Nat.card_pos_iff.mp (by rw [hc]; exact hd_pos)).1
   exact ⟨R,hR⟩
  by_cases hgood:b.coeff (m^2)*xQ-a.coeff (m^2)≠0
  · exact h2 hQ hgood
  ·
   push_neg at hgood
   have hb_d:b.coeff (m^2)≠0:=by
    intro hb0; rw [hb0,zero_mul,zero_sub,neg_eq_zero] at hgood
    rcases le_max_iff.mp (le_of_eq hdeg.symm) with ha|hb'
    ·
     have:a.natDegree=m^2:=by omega
     have ha0:a=0:=Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff,this]; exact hgood)
     rw [ha0,Polynomial.natDegree_zero] at this; omega
    ·
     have:b.natDegree=m^2:=by omega
     exact hb (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff,this]; exact hb0))
   let bad:Finset F:={xQ} ∪
    (match pSm xQ yQ hQ+.some xQ yQ hQ with|.zero=>∅|.some x _ _=>{x}) ∪
    (match pSm xQ yQ hQ+(-.some xQ yQ hQ) with|.zero=>∅|.some x _ _=>{x})
   obtain ⟨x₁,hx₁_nm⟩:=Infinite.exists_notMem_finset bad
   obtain ⟨y₁,h₁⟩:=el W x₁
   have hx₁_ne:x₁≠xQ:=fun h=>hx₁_nm (by simp [bad,h])
   have hgood₁:b.coeff (m^2)*x₁-a.coeff (m^2)≠0:=by
    intro h0; apply hx₁_ne
    have:b.coeff (m^2)*(x₁-xQ)=0:=by linear_combination h0-hgood
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb_d)
   have h1:pSm xQ yQ hQ - .some x₁ y₁ h₁≠0:=by
    intro h0
    have heq:=sub_eq_zero.mp h0
    injection heq with hx _
    exact hx₁_ne hx.symm
   cases hd_pt:pSm xQ yQ hQ - .some x₁ y₁ h₁ with
   | zero=>exact absurd hd_pt h1
   | some x₂ y₂ h₂ =>
    have hx₂_ne:x₂≠xQ:=by
     intro hx2
     have heq_y:y₂=yQ∨y₂=W.toAffine.negY xQ yQ:=by
      have e1:=(W.toAffine.equation_iff xQ yQ).mp hQ.1;have e2:=(W.toAffine.equation_iff xQ y₂).mp (hx2 ▸ h₂.1)
      have hfac:(y₂-yQ)*(y₂+yQ+W.toAffine.a₁*xQ+W.toAffine.a₃)=0:=by
       linear_combination e2-e1
      rcases mul_eq_zero.mp hfac with h|h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by dsimp only [nYY]; linear_combination h)
     rcases heq_y with hy|hy
     ·
      have hQ1:pSm x₁ y₁ h₁=0:=by
       have:pSm x₂ y₂ h₂=.some xQ yQ hQ:=by congr 1
       rw [this] at hd_pt; exact sub_eq_self.mp hd_pt
      cases hQ1
     ·
      have hQ2:pSm x₂ y₂ h₂=-.some xQ yQ hQ:=by
       rw [WPt.neg_some]; congr 1
      have hQ1:pSm x₁ y₁ h₁ =
        .some xQ yQ hQ+.some xQ yQ hQ:=by
       rw [hQ2] at hd_pt
       have hsub:=congrArg (fun P=>.some xQ yQ hQ-P) hd_pt
       simp only [sub_sub_cancel,sub_neg_eq_add] at hsub;exact hsub
      apply hx₁_nm
      simp only [bad,Finset.mem_union]
      left; right
      rw [← hQ1]; simp
    have hgood₂:b.coeff (m^2)*x₂-a.coeff (m^2)≠0:=by
     intro h0; apply hx₂_ne
     have:b.coeff (m^2)*(x₂-xQ)=0:=by linear_combination h0-hgood
     exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb_d)
    obtain ⟨R₁,hR₁⟩:=h2 h₁ hgood₁
    obtain ⟨R₂,hR₂⟩:=h2 h₂ hgood₂
    exact ⟨R₁+R₂,by
     change m•(R₁+R₂)=_
     rw [smul_add,hR₁,hR₂,← hd_pt,add_sub_cancel]⟩
lemma b7 (W:WCr F) [W.IsElliptic]
  {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0) (f:fz W) :
  f ∈ (gi W m hm hmF).range ↔
   ∀ S:W.toAffine.Point,m•S=0→fu W S f=f:=by
 obtain ⟨hfd,hfin,_⟩:=bl W hm hmF
 set ψ:=gi W m hm hmF;set K₀:IntermediateField F (fz W):=ψ.fieldRange
 haveI:FiniteDimensional K₀ (fz W):=hfd
 let T:=(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker
 let toGal:T→(fz W ≃ₐ[K₀] fz W):=fun S =>
  {
   toRingEquiv:=(fu W S.val).toRingEquiv
   commutes':=fun ⟨z,hz⟩=>by
    obtain ⟨w,rfl⟩:=hz
    change fu W S.val (gi W m hm hmF w)=gi W m hm hmF w
    rw [← bk W hm hmF S.val w,show m•S.val=0 from S.property,d0] }
 have h3:fIn toGal:=fun S₁ S₂ h=>by
  apply Subtype.ext
  have hord:∀ R:W.toAffine.Point,gj W (R+S₁.val) (gl W)=gj W (R+S₂.val) (gl W):=fun R=>by
   have hx_ne:gl W≠0:=fun h0=>by
    have:=fd W; rw [h0,d4] at this; omega
   have h1:gj W (R+S₁.val) (gl W)=gj W R (fu W S₁.val (gl W)) :=
    (di W S₁.val R hx_ne).symm
   have h2:gj W (R+S₂.val) (gl W)=gj W R (fu W S₂.val (gl W)) :=
    (di W S₂.val R hx_ne).symm
   have heq:fu W S₁.val (gl W)=fu W S₂.val (gl W) :=
    congrArg (fun e=>e (gl W)) h
   rw [h1,h2,heq]
  have h0:=hord (-S₁.val);rw [neg_add_cancel,show gj W 0 (gl W)=-2 from fd W] at h0
  by_contra hne
  have hne':-S₁.val+S₂.val≠0:=fun h0'=>hne (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg,add_comm] using h0')).symm
  cases hp:-S₁.val+S₂.val with
  | zero=>exact hne' hp
  | some x y hns =>
   rw [hp] at h0
   have h6:0≤gj W (.some x y hns) (gl W):=by
    have hv:(e8 W hns).valuation (fz W)
      (aMp (fw W) (fz W) (cMk W.toAffine (C X)))≤1 :=
     (e8 W hns).valuation_le_one (cMk W.toAffine (C X))
    exact (ci W hns (fun h0=>by
     have:=fd W; rw [show gl W=0 from h0,d4] at this; omega)).mpr hv
   omega
 let G:Subgroup (fz W ≃ₐ[K₀] fz W) :=
  {
   carrier:=Set.range toGal
   one_mem':=⟨0,by ext z; exact d0 W z⟩
   mul_mem':=fun ⟨S₁,h₁⟩ ⟨S₂,h₂⟩=>⟨S₁+S₂,by
    ext z; rw [← h₁,← h₂]; change fu W (S₁.val+S₂.val) z=fu W S₁.val (fu W S₂.val z)
    exact d5 W S₁.val S₂.val z⟩
   inv_mem':=fun ⟨S,hS⟩=>⟨-S,by
    ext z; rw [← hS]; change fu W (-S.val) z=(fu W S.val).symm z
    apply (fu W S.val).injective
    rw [AlgEquiv.apply_symm_apply,← d5,add_neg_cancel,d0]⟩ }
 have h7:Nat.card G=m^2:=by
  rw [show Nat.card G=Nat.card T from (Nat.card_congr (Equiv.ofInjective toGal h3)).symm];exact card_torsion_eq_sq W hm hmF
 have h4:Module.finrank (IntermediateField.fixedField G) (fz W)=m^2:=by
  rw [IntermediateField.finrank_fixedField_eq_card,h7]
 have h5:IntermediateField.fixedField G=⊥:=by
  have h1:Module.finrank K₀ (IntermediateField.fixedField G)=1:=by
   have hmul:=Module.finrank_mul_finrank K₀ (IntermediateField.fixedField G) (fz W);rw [h4,hfin] at hmul
   exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero hm) 2) (by linarith)
  exact IntermediateField.finrank_eq_one_iff.mp h1
 constructor
 ·
  rintro ⟨w,rfl⟩ S hS
  change fu W S (gi W m hm hmF w)=gi W m hm hmF w;rw [← bk W hm hmF S w,hS,d0]
 ·
  intro hf
  have hmem:f ∈ IntermediateField.fixedField G:=by
   rintro ⟨g,S,rfl⟩
   exact hf S.val S.property
  rw [h5,IntermediateField.mem_bot] at hmem
  obtain ⟨⟨z,hz⟩,rfl⟩:=hmem
  exact ⟨hz.choose,hz.choose_spec⟩
end MulAndAlpha
end HeliumLT.Weil
end S_Part3b2_FrobMulAlpha
section S_Part3c_WeilPairing
namespace HeliumLT.Weil
open IsDedekindDomain HeliumLT.CurveDiv HeliumLT.LocalRed
open scoped WithZero nonZeroDivisors
local instance instIsEllipticBaseChangeWeilC {R S:Type*} [CommRing R] [CommRing S]
  [Algebra R S] (W:WCr R) [W.IsElliptic]:(W.baseChange S).IsElliptic :=
 ⟨by rw [wBc,WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map _⟩
local instance instIsEllipticToAffineWeilC {R:Type*} [CommRing R]
  (W:WCr R) [W.IsElliptic]:W.toAffine.IsElliptic :=
 inferInstanceAs W.IsElliptic
section WeilPairing
variable {F:Type*} [Field F] [IsAlgClosed F] [DecidableEq F]
 (W:WCr F) [W.IsElliptic]
lemma aa {h:fz W} (hh:h≠0)
  (hfin:∀ (x y:F) (hns:W.toAffine.Nonsingular x y),0≤f6 W hns h)
  (hinf:-1≤gd (W:=W) h) :
  ∃ c:F,h=aMp F (fz W) c:=by
 have hval_le:∀ v:H1s (fw W),v.valuation (fz W) h≤1:=by
  intro v
  haveI:v.asIdeal.IsMaximal:=v.isPrime.isMaximal v.ne_bot
  obtain ⟨x,y,hns,hveq⟩:=af W v.asIdeal
  have hv:v=e8 W hns:=HeightOneSpectrum.ext hveq;rw [hv];have ho:=hfin x y hns
  have hne:(e8 W hns).valuation (fz W) h≠0:=by
   rw [ne_eq,Valuation.zero_iff]; exact hh
  rw [f6,dif_neg hne] at ho
  cases hv':(e8 W hns).valuation (fz W) h with
  | zero=>exact zero_le
  | coe g =>
   have hu:wUz hne=g:=wCi (by rw [wCu,hv'])
   rw [hu] at ho
   have hg:mTa g≤0:=by omega
   change WithZero.coe g≤WithZero.coe (1:Multiplicative ℤ);rw [wLe,← ofAdd_zero];simpa [ofAdd_toAdd] using (Multiplicative.ofAdd_le.mpr hg)
 obtain ⟨a,rfl⟩:=HeightOneSpectrum.mem_integers_of_valuation_le_one (fz W) h hval_le
 have ha0:a≠0:=fun h0=>hh (by simp [h0])
 rw [c3 W ha0] at hinf
 obtain ⟨p,q,rfl⟩:=WCR.exists_smul_basis_eq a
 have hpq:p≠0∨q≠0:=by
  by_contra h0; push Not at h0; exact ha0 (by simp [h0.1,h0.2])
 rw [bc W p q hpq] at hinf
 have hq0:q=0:=by
  by_contra hq
  simp only [if_neg hq] at hinf;omega
 subst hq0;have hp0:p≠0:=hpq.resolve_right (not_not.mpr rfl);simp only [if_neg hp0,if_true] at hinf
 have hp_deg:p.natDegree=0:=by omega
 refine ⟨p.coeff 0,?_⟩
 rw [zero_smul,add_zero,Polynomial.eq_C_of_natDegree_eq_zero hp_deg];simp [aSd]; rfl
lemma a4 {f g:fz W} (hf:f≠0) (hg:g≠0)
  (heq:∀ P:W.toAffine.Point,gj W P f=gj W P g) :
  ∃ c:F,c≠0∧f=aMp F (fz W) c*g:=by
 have hd_ne:f/g≠0:=div_ne_zero hf hg
 have h1:∀ P:W.toAffine.Point,0≤gj W P (f/g):=fun P=>by
  rw [f4 W P hf hg,heq P,sub_self]
 obtain ⟨c,hc⟩:=aw W (fun x y h=>h1 (.some x y h)) (h1 .zero)
 have hc0:c≠0:=fun h0=>hd_ne (by rw [← hc,h0,map_zero])
 exact ⟨c,hc0,by rw [← div_mul_cancel₀ f hg,← hc]⟩
lemma a5 {f:fz W} {m:ℕ} (hm:m≠0) {c:F} (hc:c≠0)
  (hpow:f^m=aMp F (fz W) c) :
  ∃ ζ:F,ζ≠0∧f=aMp F (fz W) ζ:=by
 have hf_ne:f≠0:=fun h0=>by
  rw [h0,zero_pow hm] at hpow
  exact hc ((aMp F (fz W)).injective (by simpa using hpow.symm))
 have hord0:∀ P:W.toAffine.Point,gj W P f=0:=fun P=>by
  have h:=f5 W P hf_ne m;rw [hpow,fa W P hc] at h;exact mul_eq_zero.mp h.symm |>.resolve_left (Nat.cast_ne_zero.mpr hm)
 obtain ⟨ζ,hζ⟩:=aw W (fun x y h=>(hord0 (.some x y h)).ge) (hord0 .zero).ge
 exact ⟨ζ,fun h0=>hf_ne (by rw [← hζ,h0,map_zero]),hζ.symm⟩
lemma bt {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  {T:W.toAffine.Point} (hTm:m•T=0) :
  ∃ (f g:fz W),f≠0∧g≠0 ∧
   (∀ P:W.toAffine.Point,
    gj W P f=(if P=T then (m:ℤ) else 0)-(if P=0 then (m:ℤ) else 0)) ∧
   g^m=gi W m hm hmF f:=by
 classical
 let Df:W.toAffine.Point →₀ ℤ :=
  Finsupp.single T (m:ℤ)-Finsupp.single 0 (m:ℤ)
 have h3:Df.sum (fun _ n=>n)=0:=by
  rw [show Df=Finsupp.single T (m:ℤ)-Finsupp.single 0 (m:ℤ) from rfl,Finsupp.sum_sub_index (fun _ _ _=>rfl),fSs rfl,fSs rfl,sub_self]
 have h4:Df.sum (fun P n=>n•P)=0:=by
  rw [show Df=Finsupp.single T (m:ℤ)-Finsupp.single 0 (m:ℤ) from rfl,Finsupp.sum_sub_index (fun a b=>sub_zsmul a b),fSs (zero_zsmul T),fSs (zero_zsmul 0),smul_zero,sub_zero,natCast_zsmul,hTm]
 obtain ⟨f₀,hf₀_ne,hf₀_div⟩:=aj W Df h3 h4
 have hf₀_ord:∀ P:W.toAffine.Point,
   gj W P f₀=(if P=T then (m:ℤ) else 0)-(if P=0 then (m:ℤ) else 0):=fun P=>by
  rw [hf₀_div P]; simp [Df,Finsupp.single_apply,eq_comm]
 obtain ⟨T',hT'⟩:=hsurj T
 change m•T'=T at hT'
 haveI:Finite (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker :=
  cl W hm hmF
 letI:=Fintype.ofFinite (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker
 let Dg:W.toAffine.Point →₀ ℤ :=
  ∑ U:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker,
   (Finsupp.single (T'+U.val) (1:ℤ)-Finsupp.single U.val (1:ℤ))
 have h5:Dg.sum (fun _ n=>n)=0:=by
  change (∑ U:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker,
   (Finsupp.single (T'+U.val) (1:ℤ)-Finsupp.single U.val (1:ℤ))).sum (fun _ n=>n)=0
  induction (Finset.univ:Finset (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker) using Finset.cons_induction with
  | empty=>simp
  | cons a s ha ih =>
   rw [Finset.sum_cons,Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),ih,add_zero,Finsupp.sum_sub_index (fun _ _ _=>rfl),fSs rfl,fSs rfl,sub_self]
 have h6:Dg.sum (fun P n=>n•P)=0:=by
  have h1:Dg.sum (fun P n=>n•P) =
    ∑ _U:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker,T':=by
   change (∑ U:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker,
    (Finsupp.single (T'+U.val) (1:ℤ)-Finsupp.single U.val (1:ℤ))).sum (fun P n=>n•P)=_
   induction (Finset.univ:Finset (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker) using Finset.cons_induction with
   | empty=>simp
   | cons a s ha ih =>
    rw [Finset.sum_cons,Finsupp.sum_add_index' (fun P=>zero_zsmul P) (fun P x y=>add_zsmul P x y),ih,Finset.sum_cons,Finsupp.sum_sub_index (fun x y=>sub_zsmul x y),fSs (zero_zsmul _),fSs (zero_zsmul _),one_zsmul,one_zsmul,add_sub_cancel_right]
  rw [h1,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,card_torsion_eq_sq W hm hmF]
  rw [show (m^2:ℕ)•T'=m•(m•T') by rw [sq,mul_smul],hT',hTm]
 obtain ⟨g,hg_ne,hg_div⟩:=aj W Dg h5 h6
 have h2:∀ P:W.toAffine.Point,
   gj W P (g^m)=gj W P (gi W m hm hmF f₀):=by
  intro P
  rw [f5 W P hg_ne m,hg_div P,hord_mul P hf₀_ne,hf₀_ord (m•P)]
  have h0:Dg P=(if m•P=T then (1:ℤ) else 0)-(if m•P=0 then (1:ℤ) else 0):=by
   simp only [Dg,Finsupp.finset_sum_apply,Finsupp.sub_apply,Finsupp.single_apply,Finset.sum_sub_distrib]
   congr 1
   ·
    by_cases hmP:m•P=T
    ·
     rw [if_pos hmP]
     have hmem:m•(P-T')=0:=by rw [smul_sub,hmP,hT',sub_self]
     rw [Finset.sum_eq_single ⟨P-T',hmem⟩]
     · simp [add_sub_cancel]
     ·
      intro U _ hne
      have hne':T'+U.val≠P:=fun h=>hne (Subtype.ext (by
       have h1:T'+U.val-T'=P-T':=congrArg (· - T') h
       rw [add_sub_cancel_left] at h1; exact h1))
      exact if_neg hne'
     · intro h; exact absurd (Finset.mem_univ _) h
    ·
     rw [if_neg hmP]
     refine Finset.sum_eq_zero fun U _=>?_
     rw [if_neg]; intro h; apply hmP;rw [← h,smul_add,hT',show m•U.val=0 from U.property,add_zero]
   ·
    by_cases hmP:m•P=0
    ·
     rw [if_pos hmP]
     rw [Finset.sum_eq_single ⟨P,hmP⟩]
     · simp
     · intro U _ hne; simp [show U.val≠P from fun h=>hne (Subtype.ext h)]
     · intro h; exact absurd (Finset.mem_univ _) h
    ·
     rw [if_neg hmP]
     refine Finset.sum_eq_zero fun U _=>?_
     rw [if_neg]; intro h; exact hmP (h ▸ U.property)
  rw [h0]; split_ifs <;> ring
 obtain ⟨c,hc0,hc_eq⟩:=a4 W (pow_ne_zero m hg_ne)
  (show gi W m hm hmF f₀≠0 by simpa [map_zero] using (gi W m hm hmF).injective.ne hf₀_ne) h2
 refine ⟨aMp F (fz W) c*f₀,g,
  mul_ne_zero (show aMp F (fz W) c≠0 by simpa [map_zero] using (aMp F (fz W)).injective.ne hc0) hf₀_ne,hg_ne,?_,?_⟩
 ·
  intro P
  rw [f1 W P (show aMp F (fz W) c≠0 by simpa [map_zero] using (aMp F (fz W)).injective.ne hc0) hf₀_ne,fa W P hc0,zero_add,hf₀_ord P]
 · rw [map_mul,(gi W m hm hmF).commutes c,← hc_eq]
lemma cx {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  {f g:fz W} (hf:f≠0) (hg:g≠0) (hgpow:g^m=gi W m hm hmF f)
  {S:W.toAffine.Point} (hSm:m•S=0) :
  ∃ c:F,c≠0∧fu W S g=aMp F (fz W) c*g:=by
 have hfix:fu W S (gi W m hm hmF f)=gi W m hm hmF f:=by
  rw [← bk W hm hmF S f,hSm,d0]
 have hpow:(fu W S g/g)^m=aMp F (fz W) 1:=by
  rw [div_pow,← map_pow,hgpow,hfix,← hgpow,div_self (pow_ne_zero m hg),map_one]
 obtain ⟨c,hc0,hc_eq⟩:=a5 W hm one_ne_zero hpow
 exact ⟨c,hc0,by rw [← div_mul_cancel₀ (fu W S g) hg,hc_eq]⟩
noncomputable def ga {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (S T:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker):Fˣ :=
 let fg:=bt W hm hmF hsurj hord_mul T.property
 let c:=cx W hm hmF fg.choose_spec.choose_spec.1
  fg.choose_spec.choose_spec.2.1 fg.choose_spec.choose_spec.2.2.2 S.property
 Units.mk0 c.choose c.choose_spec.1
lemma em {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (S T:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker)
  {f g:fz W} (hf:f≠0) (hg:g≠0)
  (hdiv:∀ P:W.toAffine.Point,
   gj W P f=(if P=T.val then (m:ℤ) else 0)-(if P=0 then (m:ℤ) else 0))
  (hgpow:g^m=gi W m hm hmF f) :
  fu W S.val g =
   aMp F (fz W) (ga W hm hmF hsurj hord_mul S T:F)*g:=by
 let fg:=bt W hm hmF hsurj hord_mul T.property;let f₀:=fg.choose;let g₀:=fg.choose_spec.choose;have hf₀:=fg.choose_spec.choose_spec.1;have hg₀:=fg.choose_spec.choose_spec.2.1;have hdiv₀:=fg.choose_spec.choose_spec.2.2.1;have hgpow₀:=fg.choose_spec.choose_spec.2.2.2;have hspec₀:=(cx W hm hmF hf₀ hg₀ hgpow₀ S.property).choose_spec.2
 obtain ⟨c,hc0,hceq⟩:=a4 W hf hf₀ (fun P=>(hdiv P).trans (hdiv₀ P).symm)
 have hpow_eq:(g/g₀)^m=aMp F (fz W) c:=by
  rw [div_pow,hgpow,hgpow₀,hceq,map_mul,(gi W m hm hmF).commutes c]
  have h1:(gi W m hm hmF) f₀≠0:=by
   intro h0; exact hf₀ ((gi W m hm hmF).injective (h0.trans (map_zero _).symm))
  exact mul_div_cancel_right₀ _ h1
 obtain ⟨d,hd0,hdeq⟩:=a5 W hm hc0 hpow_eq
 have hg_eq:g=aMp F (fz W) d*g₀:=by rw [← div_mul_cancel₀ g hg₀,hdeq]
 rw [hg_eq,map_mul,(fu W S.val).commutes d,hspec₀]
 change aMp F (fz W) d *
  (aMp F (fz W) (ga W hm hmF hsurj hord_mul S T:F)*g₀)=_
 ring
lemma dd {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (S₁ S₂ T:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker) :
  ga W hm hmF hsurj hord_mul (S₁+S₂) T =
   ga W hm hmF hsurj hord_mul S₁ T*ga W hm hmF hsurj hord_mul S₂ T:=by
 let fg:=bt W hm hmF hsurj hord_mul T.property;have hf:=fg.choose_spec.choose_spec.1;have hg:=fg.choose_spec.choose_spec.2.1;have hdiv:=fg.choose_spec.choose_spec.2.2.1;have hgpow:=fg.choose_spec.choose_spec.2.2.2;have h1:=em W hm hmF hsurj hord_mul S₁ T hf hg hdiv hgpow;have h2:=em W hm hmF hsurj hord_mul S₂ T hf hg hdiv hgpow;have h12:=em W hm hmF hsurj hord_mul (S₁+S₂) T hf hg hdiv hgpow
 have hcalc:fu W (S₁+S₂).val fg.choose_spec.choose =
   aMp F (fz W) ((ga W hm hmF hsurj hord_mul S₁ T *
    ga W hm hmF hsurj hord_mul S₂ T:Fˣ):F)*fg.choose_spec.choose:=by
  rw [show (S₁+S₂).val=S₁.val+S₂.val from rfl,d5,h2,map_mul,(fu W S₁.val).commutes,h1,Units.val_mul,map_mul]; ring
 exact Units.ext ((aMp F (fz W)).injective (mul_right_cancel₀ hg (h12.symm.trans hcalc)))
lemma cy {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (S T₁ T₂:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker) :
  ga W hm hmF hsurj hord_mul S (T₁+T₂) =
   ga W hm hmF hsurj hord_mul S T₁*ga W hm hmF hsurj hord_mul S T₂:=by
 classical
 obtain ⟨f₁,g₁,hf₁,hg₁,hdiv₁,hgp₁⟩:=bt W hm hmF hsurj hord_mul T₁.property
 obtain ⟨f₂,g₂,hf₂,hg₂,hdiv₂,hgp₂⟩:=bt W hm hmF hsurj hord_mul T₂.property
 obtain ⟨f₃,g₃,hf₃,hg₃,hdiv₃,hgp₃⟩:=bt W hm hmF hsurj hord_mul (T₁+T₂).property
 let Dh:W.toAffine.Point →₀ ℤ :=
  Finsupp.single (T₁.val+T₂.val) 1-Finsupp.single T₁.val 1 -
  Finsupp.single T₂.val 1+Finsupp.single 0 1
 have h0:Dh.sum (fun _ n=>n)=0:=by
  simp only [Dh]
  rw [Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_sub_index (fun _ _ _=>rfl),Finsupp.sum_sub_index (fun _ _ _=>rfl),fSs rfl,fSs rfl,fSs rfl,fSs rfl]; ring
 have h4:Dh.sum (fun P n=>n•P)=0:=by
  simp only [Dh]
  rw [Finsupp.sum_add_index' (fun P=>zero_zsmul P) (fun P a b=>add_zsmul P a b),Finsupp.sum_sub_index (fun a b=>sub_zsmul a b),Finsupp.sum_sub_index (fun a b=>sub_zsmul a b),fSs (zero_zsmul _),fSs (zero_zsmul _),fSs (zero_zsmul _),fSs (zero_zsmul _),one_zsmul,one_zsmul,one_zsmul,one_zsmul]; abel
 obtain ⟨h,hh_ne,hh_div⟩:=aj W Dh h0 h4
 have h5:∀ P:W.toAffine.Point,gj W P f₃=gj W P (f₁*f₂*h^m):=by
  intro P
  rw [hdiv₃ P,f1 W P (mul_ne_zero hf₁ hf₂) (pow_ne_zero m hh_ne),f1 W P hf₁ hf₂,f5 W P hh_ne m,hdiv₁ P,hdiv₂ P,hh_div P];simp only [Dh,Finsupp.add_apply,Finsupp.sub_apply,Finsupp.single_apply,eq_comm]
  split_ifs <;> simp_all <;> ring
 obtain ⟨c,hc0,hc_eq⟩:=a4 W hf₃
  (mul_ne_zero (mul_ne_zero hf₁ hf₂) (pow_ne_zero m hh_ne)) h5
 have hden_ne:g₁*g₂*gi W m hm hmF h≠0 :=
  mul_ne_zero (mul_ne_zero hg₁ hg₂) (show gi W m hm hmF h≠0 by simpa [map_zero] using (gi W m hm hmF).injective.ne hh_ne)
 have hpow:(g₃/(g₁*g₂*gi W m hm hmF h))^m=aMp F (fz W) c:=by
  rw [div_pow,mul_pow,mul_pow,hgp₃,hgp₁,hgp₂,← map_pow,hc_eq,map_mul,(gi W m hm hmF).commutes c,← map_mul,← map_mul,mul_div_cancel_right₀ _ (show gi W m hm hmF (f₁*f₂*h^m)≠0 by
    simpa [map_zero] using (gi W m hm hmF).injective.ne
     (mul_ne_zero (mul_ne_zero hf₁ hf₂) (pow_ne_zero m hh_ne)))]
 obtain ⟨d,hd0,hdeq⟩:=a5 W hm hc0 hpow
 have hg₃_eq:g₃=aMp F (fz W) d*(g₁*g₂*gi W m hm hmF h):=by
  rw [← div_mul_cancel₀ g₃ hden_ne,hdeq]
 have h6:fu W S.val (gi W m hm hmF h)=gi W m hm hmF h:=by
  rw [← bk W hm hmF S.val h,show m•S.val=0 from S.property,d0]
 have h1:=em W hm hmF hsurj hord_mul S T₁ hf₁ hg₁ hdiv₁ hgp₁;have h2:=em W hm hmF hsurj hord_mul S T₂ hf₂ hg₂ hdiv₂ hgp₂;have h3:=em W hm hmF hsurj hord_mul S (T₁+T₂) hf₃ hg₃ hdiv₃ hgp₃
 have hcalc:fu W S.val g₃ =
   aMp F (fz W) ((ga W hm hmF hsurj hord_mul S T₁ *
    ga W hm hmF hsurj hord_mul S T₂:Fˣ):F)*g₃:=by
  rw [hg₃_eq,map_mul,(fu W S.val).commutes d,map_mul,map_mul,h1,h2,h6,Units.val_mul,map_mul]; ring
 exact Units.ext ((aMp F (fz W)).injective (mul_right_cancel₀ hg₃ (h3.symm.trans hcalc)))
lemma en {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (T:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker) :
  ga W hm hmF hsurj hord_mul T T=1:=by
 obtain ⟨f,g,hf,hg,hdiv,hgp⟩:=bt W hm hmF hsurj hord_mul T.property
 obtain ⟨T',hT'⟩:=hsurj T.val
 change m•T'=T.val at hT';have hTm:m•T.val=0:=T.property;let H:fz W:=∏ i:Fin m,fu W (-((i:ℕ)•T.val)) f
 have h9:H≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>by
  simpa [map_zero] using (fu W (-((i:ℕ)•T.val))).injective.ne hf
 have h5:∀ P:W.toAffine.Point,gj W P H=0:=by
  intro P
  rw [fq W (Finset.univ:Finset (Fin m)) P _ (fun i _=>by
   simpa [map_zero] using (fu W (-((i:ℕ)•T.val))).injective.ne hf)]
  let φ_i:ℕ→ℤ:=fun i=>if P-i•T.val=0 then (m:ℤ) else 0
  have hterm:∀ i:Fin m,gj W P (fu W (-((i:ℕ)•T.val)) f) =
    φ_i ((i:ℕ)+1) - φ_i (i:ℕ):=by
   intro i
   rw [di W (-((i:ℕ)•T.val)) P hf,hdiv];simp only [φ_i,sub_eq_add_neg]
   have h1:P+-((i:ℕ)•T.val)=T.val↔P+-(((i:ℕ)+1)•T.val)=0:=by
    rw [add_nsmul,one_nsmul,neg_add,← add_assoc]
    constructor
    · intro h; rw [h,add_neg_cancel]
    · intro h; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
   simp [h1]
  rw [Finset.sum_congr rfl (fun i _=>hterm i),Fin.sum_univ_eq_sum_range (fun i=>φ_i (i+1) - φ_i i),Finset.sum_range_sub φ_i m]
  simp only [φ_i,zero_nsmul,sub_zero,hTm,sub_self]
 obtain ⟨c,hc_eq0⟩:=aw W (fun x y h=>(h5 (.some x y h)).ge) (h5 .zero).ge
 have hc0:c≠0:=fun h0=>h9 (by rw [← hc_eq0,h0,map_zero])
 have hc_eq:H=aMp F (fz W) c:=hc_eq0.symm;let G:fz W:=∏ i:Fin m,fu W (-((i:ℕ)•T')) g
 have ha:G≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>by
  simpa [map_zero] using (fu W (-((i:ℕ)•T'))).injective.ne hg
 have h6:G^m=aMp F (fz W) c:=by
  rw [show G=∏ i:Fin m,fu W (-((i:ℕ)•T')) g from rfl,← Finset.prod_pow]
  have hprod:∏ i:Fin m,(fu W (-((i:ℕ)•T')) g)^m =
    gi W m hm hmF H:=by
   rw [show gi W m hm hmF H=∏ i:Fin m,gi W m hm hmF (fu W (-((i:ℕ)•T.val)) f)
    from map_prod _ _ _]
   refine Finset.prod_congr rfl fun i _=>?_
   rw [← map_pow,hgp,← bk W hm hmF,smul_neg,smul_comm,hT']
  rw [hprod,hc_eq,(gi W m hm hmF).commutes]
 obtain ⟨d,hd0,hdeq⟩:=a5 W hm hc0 h6
 have h7:fu W T' G=G:=by rw [hdeq,(fu W T').commutes]
 have h2:fu W T' G =
   ∏ i:Fin m,fu W (T' - (i:ℕ)•T') g:=by
  simp only [G,map_prod,← d5,sub_eq_add_neg]
 have hcancel:fu W T' G*fu W (-(m•T')+T') g=G*fu W T' g:=by
  have h8:∏ i:Fin m,fu W (T' - (i:ℕ)•T') g =
    ∏ i ∈ Finset.range m,fu W (T' - i•T') g :=
   Fin.prod_univ_eq_prod_range (fun i=>fu W (T' - i•T') g) m
  have hb:G=∏ i ∈ Finset.range m,fu W (-(i•T')) g :=
   Fin.prod_univ_eq_prod_range (fun i=>fu W (-(i•T')) g) m
  have hlhs:(∏ i ∈ Finset.range m,fu W (T' - i•T') g) *
    fu W (T' - m•T') g =
    ∏ i ∈ Finset.range (m+1),fu W (T' - i•T') g :=
   (Finset.prod_range_succ (fun i=>fu W (T' - i•T') g) m).symm
  have hrhs:(∏ i ∈ Finset.range m,fu W (-(i•T')) g)*fu W T' g =
    ∏ i ∈ Finset.range (m+1),fu W (T' - i•T') g:=by
   rw [Finset.prod_range_succ' (fun i=>fu W (T' - i•T') g) m,show T' - (0:ℕ)•T'=T' by simp]
   congr 1
   refine Finset.prod_congr rfl fun i _=>?_
   congr 1; rw [add_nsmul,one_nsmul]; abel
  rw [h2,h8,hb,show -(m•T')+T'=T' - m•T' by abel,hlhs,hrhs]
 rw [h7,hT'] at hcancel
 have heq:fu W (-T.val+T') g=fu W T' g :=
  mul_left_cancel₀ ha hcancel
 have hneg:fu W (-T.val) g=g:=by
  have:=congrArg (fu W (-T')) heq
  rw [← d5,← d5,neg_add_cancel,d0,show -T'+(-T.val+T')=-T.val by abel] at this
  exact this
 have hspec:=em W hm hmF hsurj hord_mul T T hf hg hdiv hgp
 have h3:fu W (-T.val) g =
   aMp F (fz W) ((ga W hm hmF hsurj hord_mul T T:Fˣ):F)⁻¹*g:=by
  have h1:=congrArg (fu W (-T.val)) hspec;rw [← d5,neg_add_cancel,d0,map_mul,(fu W (-T.val)).commutes] at h1
  have hc_ne:aMp F (fz W) (ga W hm hmF hsurj hord_mul T T:F)≠0:=by
   simpa [map_zero] using (aMp F (fz W)).injective.ne (ga W hm hmF hsurj hord_mul T T).ne_zero
  calc
   fu W (-T.val) g
    = aMp F (fz W) (ga W hm hmF hsurj hord_mul T T:F)⁻¹ *
     (aMp F (fz W) (ga W hm hmF hsurj hord_mul T T:F) *
      fu W (-T.val) g):=by rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (ga W hm hmF hsurj hord_mul T T).ne_zero,map_one,one_mul]
   _ = aMp F (fz W) (ga W hm hmF hsurj hord_mul T T:F)⁻¹*g:=by rw [← h1]
 have h4:((ga W hm hmF hsurj hord_mul T T:Fˣ):F)⁻¹=1 :=
  (aMp F (fz W)).injective (mul_right_cancel₀ hg (by rw [← h3,hneg,map_one,one_mul]))
 exact Units.ext (inv_eq_one.mp h4)
lemma bu {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  {T:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker}
  (h1:∀ S:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker,
   ga W hm hmF hsurj hord_mul S T=1) :
  T=0:=by
 obtain ⟨f,g,hf,hg,hdiv,hgp⟩:=bt W hm hmF hsurj hord_mul T.property
 have hfix:∀ S:W.toAffine.Point,m•S=0→fu W S g=g:=fun S hSm=>by
  have:=em W hm hmF hsurj hord_mul ⟨S,hSm⟩ T hf hg hdiv hgp
  rw [h1 ⟨S,hSm⟩,Units.val_one,map_one,one_mul] at this
  exact this
 obtain ⟨h,hh_eq⟩:=(b7 W hm hmF g).mpr hfix
 have h3:h^m=f:=by
  have h1:gi W m hm hmF (h^m)=gi W m hm hmF f:=by
   rw [map_pow];have h2:(gi W m hm hmF) h=g:=hh_eq;rw [h2,hgp]
  exact (gi W m hm hmF).injective h1
 have hh_ne:h≠0:=fun h0=>hf (by rw [← h3,h0,zero_pow hm])
 by_contra hT0
 have h5:T.val≠0:=fun h0=>hT0 (Subtype.ext h0)
 have h4:∀ P:W.toAffine.Point,
   gj W P h=(if P=T.val then 1 else 0)-(if P=0 then 1 else 0):=fun P=>by
  have:=f5 W P hh_ne m
  rw [h3,hdiv P] at this;have hmZ:(m:ℤ)≠0:=Nat.cast_ne_zero.mpr hm;apply mul_left_cancel₀ hmZ;rw [← this]; split_ifs <;> ring
 obtain ⟨c,hc⟩:=aa W hh_ne
  (fun x y hns=>by
   have ho:=h4 (.some x y hns);change f6 W hns h=_ at ho
   have hne0:pSm x y hns≠0:=by intro h; cases h
   rw [ho,if_neg hne0]; split_ifs <;> omega)
  (by
   have ho:=h4 .zero;change gd W h=_ at ho
   rw [ho,← WPt.zero_def,if_neg h5.symm,if_pos rfl]; norm_num)
 have hc0:c≠0:=fun h0=>hh_ne (by rw [hc,h0,map_zero])
 have h0:=h4 0;rw [hc,fa W 0 hc0,if_neg h5.symm,if_pos rfl] at h0;omega
lemma cm {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (n:ℤ) (S T:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker) :
  ga W hm hmF hsurj hord_mul (n•S) T =
   ga W hm hmF hsurj hord_mul S T^n:=by
 let φ:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker →+ Additive Fˣ :=
  {
   toFun:=fun S=>Additive.ofMul (ga W hm hmF hsurj hord_mul S T)
   map_zero':=by
    have h:=dd W hm hmF hsurj hord_mul 0 0 T;rw [add_zero] at h;change Additive.ofMul (ga W hm hmF hsurj hord_mul 0 T)=0
    exact congrArg Additive.ofMul (mul_left_cancel (a:=ga W hm hmF hsurj hord_mul 0 T)
     (by simpa using h.symm))
   map_add':=fun S₁ S₂=>by
    change Additive.ofMul _=Additive.ofMul _+Additive.ofMul _
    rw [dd]; rfl }
 exact congrArg Additive.toMul (AddMonoidHom.map_zsmul φ n S)
lemma b8 {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (n:ℤ) (S T:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker) :
  ga W hm hmF hsurj hord_mul S (n•T) =
   ga W hm hmF hsurj hord_mul S T^n:=by
 let φ:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker →+ Additive Fˣ :=
  {
   toFun:=fun T=>Additive.ofMul (ga W hm hmF hsurj hord_mul S T)
   map_zero':=by
    have h:=cy W hm hmF hsurj hord_mul S 0 0;rw [add_zero] at h;change Additive.ofMul (ga W hm hmF hsurj hord_mul S 0)=0
    exact congrArg Additive.ofMul (mul_left_cancel (a:=ga W hm hmF hsurj hord_mul S 0)
     (by simpa using h.symm))
   map_add':=fun T₁ T₂=>by
    change Additive.ofMul _=Additive.ofMul _+Additive.ofMul _
    rw [cy]; rfl }
 exact congrArg Additive.toMul (AddMonoidHom.map_zsmul φ n T)
lemma dp {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (coords:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker ≃+ (Fin 2→ZMod m))
  (β:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker →+
    (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker)
  (N:Matrix (Fin 2) (Fin 2) (ZMod m))
  (hN:∀ P,coords (β P)=N.mulVec (coords P)) :
  haveI:NeZero m:=⟨hm⟩
 let P₁:=coords.symm ![1,0]
  let P₂:=coords.symm ![0,1]
  ga W hm hmF hsurj hord_mul (β P₁) (β P₂) =
   ga W hm hmF hsurj hord_mul P₁ P₂^(N.det.val:ℤ):=by
 intro P₁ P₂
 let e:=ga W hm hmF hsurj hord_mul
 have h3:∀ S T,e S T^m=1:=fun S T=>by
  rw [← zpow_natCast];change ga W hm hmF hsurj hord_mul S T^(m:ℤ)=1;rw [← cm]
  have hmS:(m:ℤ)•S=0:=Subtype.ext (by rw [natCast_zsmul]; exact S.property)
  rw [hmS];have h0:=dd W hm hmF hsurj hord_mul 0 0 T;rw [add_zero] at h0
  exact mul_left_cancel (a:=e 0 T) (by simpa using h0.symm)
 have h2:e P₂ P₁=(e P₁ P₂)⁻¹:=by
  have h:=en W hm hmF hsurj hord_mul (P₁+P₂);rw [dd,cy,cy,en,en,one_mul,mul_one] at h;exact eq_inv_of_mul_eq_one_right h
 have h1:∀ a b:ℤ,(a:ZMod m)=(b:ZMod m)→(e P₁ P₂)^a=(e P₁ P₂)^b:=by
  intro a b hab
  have hdvd:(m:ℤ)∣(a-b):=(ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp hab.symm
  obtain ⟨k,hk⟩:=hdvd
  rw [show a=b+(m:ℤ)*k by omega,zpow_add,zpow_mul,zpow_natCast,h3,one_zpow,mul_one]
 haveI:NeZero m:=⟨hm⟩
 have hβ₁:β P₁=((N 0 0).val:ℤ)•P₁+((N 1 0).val:ℤ)•P₂:=by
  apply coords.injective; ext i
  fin_cases i <;> simp [hN,P₁,P₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> exact (ZMod.natCast_zmod_val _).symm
 have hβ₂:β P₂=((N 0 1).val:ℤ)•P₁+((N 1 1).val:ℤ)•P₂:=by
  apply coords.injective; ext i
  fin_cases i <;> simp [hN,P₁,P₂,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> exact (ZMod.natCast_zmod_val _).symm
 change ga W hm hmF hsurj hord_mul (β P₁) (β P₂) =
  ga W hm hmF hsurj hord_mul P₁ P₂^(N.det.val:ℤ)
 rw [hβ₁,hβ₂,dd,cy,cy,cm,cm,cm,cm,b8,b8,b8,b8,en,en,one_zpow,one_zpow,one_zpow,one_zpow,one_mul,mul_one,show ga W hm hmF hsurj hord_mul P₂ P₁=(ga W hm hmF hsurj hord_mul P₁ P₂)⁻¹ from h2,inv_zpow,← zpow_neg,← zpow_mul,← zpow_mul,← zpow_add];apply h1;rw [Matrix.det_fin_two];push_cast;simp [ZMod.natCast_zmod_val];ring
lemma ah {m:ℕ} (hm:m≠0) (hmF:(m:F)≠0)
  (hsurj:fSu (fun P:W.toAffine.Point=>m•P))
  (hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f)
  (coords:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker ≃+ (Fin 2→ZMod m))
  (a:ℤ) :
  haveI:NeZero m:=⟨hm⟩
 let P₁:=coords.symm ![1,0]
  let P₂:=coords.symm ![0,1]
  ga W hm hmF hsurj hord_mul P₁ P₂^a=1↔(a:ZMod m)=0:=by
 intro P₁ P₂
 let e:=ga W hm hmF hsurj hord_mul
 constructor
 ·
  intro ha
  have hT0:a•P₂=0:=by
   apply bu W hm hmF hsurj hord_mul
   intro S
   haveI:NeZero m:=⟨hm⟩
   have hS:S=((coords S 0).val:ℤ)•P₁+((coords S 1).val:ℤ)•P₂:=by
    apply coords.injective; ext i
    fin_cases i <;> simp [P₁,P₂] <;> exact (ZMod.natCast_zmod_val _).symm
   rw [hS,dd,cm,cm,b8,b8,en,one_zpow,one_zpow,mul_one];rw [show e P₁ P₂^a=1 from ha,one_zpow]
  have h0:=congrArg (fun x=>coords x 1) hT0
  simpa [P₂,zsmul_eq_mul] using h0
 ·
  intro ha
  have hdvd:(m:ℤ)∣a:=(ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp ha
  obtain ⟨k,rfl⟩:=hdvd
  rw [zpow_mul,zpow_natCast,← zpow_natCast,← cm]
  have hmP:(m:ℤ)•P₁=0:=Subtype.ext (by rw [natCast_zsmul]; exact P₁.property)
  rw [hmP];have h0:=dd W hm hmF hsurj hord_mul 0 0 P₂;rw [add_zero] at h0
  have he0:e 0 P₂=1:=mul_left_cancel (a:=e 0 P₂) (by simpa using h0.symm)
  change e 0 P₂^k=1;rw [he0,one_zpow]
lemma eo {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  {m:ℕ} (hm:m≠0) (hmF:(m:AgC k)≠0)
  (hsurj:fSu (fun P:(W_k.baseChange (AgC k)).toAffine.Point=>m•P))
  (hord_mul:∀ (R:(W_k.baseChange (AgC k)).toAffine.Point)
   {f:fz (W_k.baseChange (AgC k))},f≠0 →
   gj (W_k.baseChange (AgC k)) R
    (gi (W_k.baseChange (AgC k)) m hm hmF f) =
   gj (W_k.baseChange (AgC k)) (m•R) f)
  (S T:(nsmulAddMonoidHom m :
   (W_k.baseChange (AgC k)).toAffine.Point →+ _).ker) :
  let W:=W_k.baseChange (AgC k)
  let φ:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker →+
      (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker :=
   {
    toFun:=fun P=>⟨frobPoint W_k p hcard P.val,by
     rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,show m•P.val=0 from P.property,map_zero]⟩
    map_zero':=Subtype.ext (map_zero _)
    map_add':=fun P Q=>Subtype.ext (map_add _ _ _) }
  ga W hm hmF hsurj hord_mul (φ S) (φ T) =
   ga W hm hmF hsurj hord_mul S T^(p:ℤ):=by
 intro W φ
 let kbar:=AgC k
 haveI:CharP kbar p:=charP_of_injective_algebraMap (aMp k kbar).injective p
 obtain ⟨fT,gT,hfT,hgT,hdivT,hgpT⟩:=bt W hm hmF hsurj hord_mul T.property
 obtain ⟨fφT,gφT,hfφT,hgφT,hdivφT,hgpφT⟩:=bt W hm hmF hsurj hord_mul (φ T).property
 let Fp:=fj W_k p hcard;have h0:=ch W_k p hcard
 have hord_f:∀ P:W.toAffine.Point,gj W P (Fp fφT)=gj W P (fT^p):=fun P=>by
  rw [db W_k p hcard P hfφT,hdivφT,f5 W P hfT p,hdivT]
  have h1:frobPoint W_k p hcard P=frobPoint W_k p hcard T.val↔P=T.val :=
   h0.1.eq_iff
  have h2:frobPoint W_k p hcard P=0↔P=0:=by
   rw [← map_zero (frobPoint W_k p hcard)]; exact h0.1.eq_iff
  change (p:ℤ)*((if frobPoint W_k p hcard P=frobPoint W_k p hcard T.val then (m:ℤ) else 0) -
   (if frobPoint W_k p hcard P=0 then (m:ℤ) else 0))=_
  rw [if_congr h1 rfl rfl,if_congr h2 rfl rfl]
 obtain ⟨c,hc0,hc_eq⟩:=a4 W (show Fp fφT≠0 by simpa [map_zero] using Fp.injective.ne hfφT) (pow_ne_zero p hfT) hord_f
 have hpow:(Fp gφT/gT^p)^m=aMp kbar (fz W) c:=by
  rw [div_pow,← map_pow,hgpφT,← ba W_k p hcard hm hmF,hc_eq,map_mul,(gi W m hm hmF).commutes c,← pow_mul,mul_comm p m,pow_mul,hgpT,← map_pow,mul_div_cancel_right₀ _ (show gi W m hm hmF (fT^p)≠0 by
    simpa [map_zero] using (gi W m hm hmF).injective.ne (pow_ne_zero p hfT))]
 obtain ⟨d,hd0,hdeq⟩:=a5 W hm hc0 hpow
 have hg_eq:Fp gφT=aMp kbar (fz W) d*gT^p:=by
  rw [← div_mul_cancel₀ (Fp gφT) (pow_ne_zero p hgT),hdeq]
 have hS:=em W hm hmF hsurj hord_mul S T hfT hgT hdivT hgpT;have hφS:=em W hm hmF hsurj hord_mul (φ S) (φ T) hfφT hgφT hdivφT hgpφT
 have hlhs:Fp (fu W (φ S).val gφT) =
   aMp kbar (fz W) (ga W hm hmF hsurj hord_mul (φ S) (φ T):kbar) *
    (aMp kbar (fz W) d*gT^p):=by
  rw [hφS,map_mul,Fp.commutes,hg_eq]
 have hrhs:fu W S.val (Fp gφT) =
   aMp kbar (fz W) ((ga W hm hmF hsurj hord_mul S T:kbar)^p) *
    (aMp kbar (fz W) d*gT^p):=by
  rw [hg_eq,map_mul,(fu W S.val).commutes d,map_pow,hS,mul_pow,← map_pow]; ring
 rw [show (φ S).val=frobPoint W_k p hcard S.val from rfl,ao W_k p hcard S.val gφT] at hlhs
 have hval:=(aMp kbar (fz W)).injective
  (mul_right_cancel₀ (mul_ne_zero (show aMp kbar (fz W) d≠0 by simpa [map_zero] using (aMp kbar (fz W)).injective.ne hd0) (pow_ne_zero p hgT))
   (hlhs.symm.trans hrhs))
 exact Units.ext (by rw [zpow_natCast,Units.val_pow_eq_pow_val]; exact hval)
lemma d8 {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  {m:ℕ} (hm:m≠0) (hmF:(m:AgC k)≠0)
  (hsurj:fSu (fun P:(W_k.baseChange (AgC k)).toAffine.Point=>m•P))
  (hord_mul:∀ (R:(W_k.baseChange (AgC k)).toAffine.Point)
   {f:fz (W_k.baseChange (AgC k))},f≠0 →
   gj (W_k.baseChange (AgC k)) R
    (gi (W_k.baseChange (AgC k)) m hm hmF f) =
   gj (W_k.baseChange (AgC k)) (m•R) f)
  (S T:(nsmulAddMonoidHom m :
   (W_k.baseChange (AgC k)).toAffine.Point →+ _).ker) :
  let W:=W_k.baseChange (AgC k)
  let φ:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker →+
      (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker :=
   {
    toFun:=fun P=>⟨frobPoint W_k p hcard P.val,by
     rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,show m•P.val=0 from P.property,map_zero]⟩
    map_zero':=Subtype.ext (map_zero _)
    map_add':=fun P Q=>Subtype.ext (map_add _ _ _) }
  let α:=AddMonoidHom.id _ - φ
  ga W hm hmF hsurj hord_mul (α S) (α T) =
   ga W hm hmF hsurj hord_mul S T^(Nat.card W_k.toAffine.Point:ℤ):=by
 classical
 intro W φ α
 let kbar:=AgC k
 haveI:CharP kbar p:=charP_of_injective_algebraMap (aMp k kbar).injective p
 let α_pt:W.toAffine.Point →+ W.toAffine.Point:=AddMonoidHom.id _-frobPoint W_k p hcard
 haveI:Finite α_pt.ker:=dl W_k p hcard
 letI:=Fintype.ofFinite α_pt.ker
 have h2:Fintype.card α_pt.ker=Nat.card W_k.toAffine.Point:=by
  rw [← Nat.card_eq_fintype_card]; exact dc W_k p hcard
 obtain ⟨fT,gT,hfT,hgT,hdivT,hgpT⟩:=bt W hm hmF hsurj hord_mul T.property
 obtain ⟨fαT,gαT,hfαT,hgαT,hdivαT,hgpαT⟩:=bt W hm hmF hsurj hord_mul (α T).property
 let A:=f9 W_k p hcard
 have hord_f:∀ P:W.toAffine.Point,
   gj W P (A fαT)=gj W P (∏ U:α_pt.ker,fu W (-U.val) fT):=fun P=>by
  rw [d7 W_k p hcard P hfαT,hdivαT,fq W Finset.univ P _ (fun U _ =>
    show fu W (-U.val) fT≠0 by simpa [map_zero] using (fu W (-U.val)).injective.ne hfT)]
  simp only [di W _ P hfT,hdivT,Finset.sum_sub_distrib];change (if α_pt P=α_pt T.val then (m:ℤ) else 0)-(if α_pt P=0 then (m:ℤ) else 0)=_
  congr 1
  ·
   by_cases hP:α_pt P=α_pt T.val
   ·
    rw [if_pos hP]
    have hmem:P-T.val ∈ α_pt.ker:=by
     rw [AddMonoidHom.mem_ker,map_sub,hP,sub_self]
    rw [Finset.sum_eq_single ⟨P-T.val,hmem⟩]
    · simp [sub_eq_add_neg]
    ·
     intro U _ hne
     rw [if_neg]; intro h; apply hne; apply Subtype.ext
     have:P-T.val=U.val:=by rw [← sub_eq_zero,show P-T.val-U.val=(P+-U.val)-T.val by abel,h,sub_self]
     exact this.symm
    · intro h; exact absurd (Finset.mem_univ _) h
   ·
    rw [if_neg hP]
    refine (Finset.sum_eq_zero fun U _=>?_).symm
    rw [if_neg]; intro h; apply hP
    have:P-T.val=U.val:=by rw [← sub_eq_zero,show P-T.val-U.val=(P+-U.val)-T.val by abel,h,sub_self]
    have h0:α_pt (P-T.val)=0:=by rw [this]; exact U.property
    exact sub_eq_zero.mp (by rwa [← map_sub])
  ·
   by_cases hP:α_pt P=0
   ·
    rw [if_pos hP]
    rw [Finset.sum_eq_single ⟨P,hP⟩]
    · simp
    ·
     intro U _ hne
     rw [if_neg]; intro h; apply hne; apply Subtype.ext
     have:P=U.val:=by rwa [← add_neg_eq_zero]
     exact this.symm
    · intro h; exact absurd (Finset.mem_univ _) h
   ·
    rw [if_neg hP]
    refine (Finset.sum_eq_zero fun U _=>?_).symm
    rw [if_neg]; intro h; apply hP
    have:P=U.val:=by rwa [← add_neg_eq_zero]
    exact this ▸ U.property
 have h1:(∏ U:α_pt.ker,fu W (-U.val) fT)≠0 :=
  Finset.prod_ne_zero_iff.mpr fun U _ =>
   show fu W (-U.val) fT≠0 by simpa [map_zero] using (fu W (-U.val)).injective.ne hfT
 obtain ⟨c,hc0,hc_eq⟩:=a4 W (show A fαT≠0 by simpa [map_zero] using A.injective.ne hfαT) h1 hord_f
 let liftU:α_pt.ker→W.toAffine.Point:=fun U=>(hsurj U.val).choose
 have h4:∀ U:α_pt.ker,m•liftU U=U.val:=fun U=>(hsurj U.val).choose_spec
 let prodG:fz W:=∏ U:α_pt.ker,fu W (-liftU U) gT
 have h3:prodG≠0 :=
  Finset.prod_ne_zero_iff.mpr fun U _ =>
   show fu W (-liftU U) gT≠0 by simpa [map_zero] using (fu W (-liftU U)).injective.ne hgT
 have hpow:(A gαT/prodG)^m=aMp kbar (fz W) c:=by
  rw [div_pow,← map_pow,hgpαT,← b5 W_k p hcard hm hmF,hc_eq,map_mul,(gi W m hm hmF).commutes c,show prodG^m=gi W m hm hmF (∏ U:α_pt.ker,fu W (-U.val) fT) by
    rw [show prodG=∏ U:α_pt.ker,fu W (-liftU U) gT from rfl,← Finset.prod_pow,map_prod]
    refine Finset.prod_congr rfl fun U _=>?_
    rw [← map_pow,hgpT,← bk W hm hmF,smul_neg,h4 U],
   mul_div_cancel_right₀ _ (show gi W m hm hmF (∏ U:α_pt.ker,fu W (-U.val) fT)≠0 by
    simpa [map_zero] using (gi W m hm hmF).injective.ne h1)]
 obtain ⟨d,hd0,hdeq⟩:=a5 W hm hc0 hpow
 have hg_eq:A gαT=aMp kbar (fz W) d*prodG:=by
  rw [← div_mul_cancel₀ (A gαT) h3,hdeq]
 have hS:=em W hm hmF hsurj hord_mul S T hfT hgT hdivT hgpT;have hαS:=em W hm hmF hsurj hord_mul (α S) (α T) hfαT hgαT hdivαT hgpαT
 have hlhs:A (fu W (α S).val gαT) =
   aMp kbar (fz W) (ga W hm hmF hsurj hord_mul (α S) (α T):kbar) *
    (aMp kbar (fz W) d*prodG):=by
  rw [hαS,map_mul,A.commutes,hg_eq]
 have hrhs:fu W S.val (A gαT) =
   aMp kbar (fz W)
     ((ga W hm hmF hsurj hord_mul S T:kbar)^Fintype.card α_pt.ker) *
    (aMp kbar (fz W) d*prodG):=by
  rw [hg_eq,map_mul,(fu W S.val).commutes d,show fu W S.val prodG =
     ∏ U:α_pt.ker,(aMp kbar (fz W)
      (ga W hm hmF hsurj hord_mul S T:kbar)*fu W (-liftU U) gT) by
    rw [show prodG=∏ U:α_pt.ker,fu W (-liftU U) gT from rfl,map_prod]
    refine Finset.prod_congr rfl fun U _=>?_
    rw [← d5,add_comm S.val (-liftU U),d5,hS,map_mul,(fu W (-liftU U)).commutes],
   Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← map_pow]
  ring
 rw [show (α S).val=S.val-frobPoint W_k p hcard S.val from rfl,a3 W_k p hcard S.val gαT] at hlhs
 have hval:=(aMp kbar (fz W)).injective
  (mul_right_cancel₀ (mul_ne_zero (show aMp kbar (fz W) d≠0 by simpa [map_zero] using (aMp kbar (fz W)).injective.ne hd0) h3)
   (hlhs.symm.trans hrhs))
 rw [h2] at hval
 exact Units.ext (by rw [zpow_natCast,Units.val_pow_eq_pow_val]; exact hval)
theorem frob_trace_eq_mod_m {k:Type*} [Field k] [Finite k]
  (W_k:WCr k) [W_k.IsElliptic]
  (p:ℕ) [hp:Fact p.Prime] [CharP k p] (hcard:Nat.card k=p)
  [DecidableEq (AgC k)]
  {m:ℕ} (hm:m≠0) (hndvd:¬ (p∣m))
  (coords:(nsmulAddMonoidHom m :
   (W_k.baseChange (AgC k)).toAffine.Point →+ _).ker ≃+ (Fin 2→ZMod m))
  (M:Matrix (Fin 2) (Fin 2) (ZMod m))
  (hM:∀ P:(nsmulAddMonoidHom m :
   (W_k.baseChange (AgC k)).toAffine.Point →+ _).ker,
   coords ⟨frobPoint W_k p hcard P.val,by
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,show m•P.val=0 from P.property,map_zero]⟩=M.mulVec (coords P)) :
  M.trace=((p:ℤ)+1-(Nat.card W_k.toAffine.Point:ℤ):ZMod m):=by
 let kbar:=AgC k;let W:=W_k.baseChange kbar
 haveI:CharP kbar p :=
  charP_of_injective_algebraMap (aMp k kbar).injective p
 have hmF:(m:kbar)≠0:=by
  intro h0
  exact hndvd ((CharP.cast_eq_zero_iff kbar p m).mp h0)
 have hsurj:=dn W hm hmF
 have hord_mul:∀ (R:W.toAffine.Point) {f:fz W},f≠0 →
   gj W R (gi W m hm hmF f)=gj W (m•R) f :=
  fun R _ hf=>e3 W hm hmF R hf
 let φ:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker →+
     (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker :=
  {
   toFun:=fun P=>⟨frobPoint W_k p hcard P.val,by
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,show m•P.val=0 from P.property,map_zero]⟩
   map_zero':=Subtype.ext (map_zero _)
   map_add':=fun P Q=>Subtype.ext (map_add _ _ _) }
 let α:(nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker →+
     (nsmulAddMonoidHom m:W.toAffine.Point →+ _).ker :=
  AddMonoidHom.id _ - φ
 have hα_mat:∀ P,coords (α P)=(1-M).mulVec (coords P):=fun P=>by
  change coords (P - φ P)=(1-M).mulVec (coords P);rw [map_sub,show coords (φ P)=M.mulVec (coords P) from hM P,Matrix.sub_mulVec,Matrix.one_mulVec]
 haveI:NeZero m:=⟨hm⟩
 let P₁:=coords.symm ![1,0];let P₂:=coords.symm ![0,1]
 have h4:M.det=(p:ZMod m):=by
  have h1:=dp W hm hmF hsurj hord_mul coords φ M hM
  have h2:ga W hm hmF hsurj hord_mul (φ P₁) (φ P₂) =
    ga W hm hmF hsurj hord_mul P₁ P₂^(p:ℤ) :=
   eo W_k p hcard hm hmF hsurj hord_mul P₁ P₂
  have heq:=h1.symm.trans h2
  have hdiv:ga W hm hmF hsurj hord_mul P₁ P₂^((M.det.val:ℤ)-(p:ℤ))=1:=by
   rw [zpow_sub,heq,mul_inv_cancel]
  have hz:=(ah W hm hmF hsurj hord_mul coords _).mp hdiv;rw [Int.cast_sub,sub_eq_zero] at hz;rw [← ZMod.natCast_zmod_val M.det];simpa [Int.cast_natCast] using hz
 have h3:(1-M).det=(Nat.card W_k.toAffine.Point:ZMod m):=by
  have h1:=dp W hm hmF hsurj hord_mul coords α (1-M) hα_mat
  have h2:ga W hm hmF hsurj hord_mul (α P₁) (α P₂) =
    ga W hm hmF hsurj hord_mul P₁ P₂^(Nat.card W_k.toAffine.Point:ℤ) :=
   d8 W_k p hcard hm hmF hsurj hord_mul P₁ P₂
  have heq:=h1.symm.trans h2
  have hdiv:ga W hm hmF hsurj hord_mul P₁ P₂ ^
    (((1-M).det.val:ℤ)-(Nat.card W_k.toAffine.Point:ℤ))=1:=by
   rw [zpow_sub,heq,mul_inv_cancel]
  have hz:=(ah W hm hmF hsurj hord_mul coords _).mp hdiv;rw [Int.cast_sub,sub_eq_zero] at hz;rw [← ZMod.natCast_zmod_val (1-M).det];simpa [Int.cast_natCast] using hz
 have h5:(1-M).det=1-M.trace+M.det:=by
  simp [Matrix.det_fin_two,Matrix.trace_fin_two]; ring
 rw [h3,h4] at h5;push_cast
 linear_combination h5
end WeilPairing
end HeliumLT.Weil
end S_Part3c_WeilPairing
end S_A
theorem OMA.solution : OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1.H3 := by
 classical
 intro E hE r m hm coordinates v hv hm_nm
 haveI:NeZero m:=⟨hm⟩
 let R:=v.adicCompletionIntegers ℚ
 let K:=v.adicCompletion ℚ
 let W:=(E.baseChange K).minimal R
 let k:=IsLocalRing.ResidueField R
 let p:=Nat.card k
 let kbar:=AlgebraicClosure k
 obtain ⟨hgood,hr_eq⟩:=hv
 obtain ⟨hfin_k,hp_prime,hchar_k,hndvd⟩:=HeliumLT.LocalRed.residueField_props v hm_nm
 haveI:Finite k:=hfin_k
 haveI:Fact p.Prime:=⟨hp_prime⟩
 haveI:CharP k p:=hchar_k
 haveI:CharP kbar p:=charP_of_injective_algebraMap (algebraMap k kbar).injective p
 haveI:(W.reduction R).IsElliptic :=
  (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
 haveI hfin_T:Finite (OMA.S_wpc_lang_trotter_conjecture.torsion E m) :=
  Finite.of_equiv (Fin 2→ZMod m) coordinates.symm.toEquiv
 obtain ⟨g,ψ,hψ_inj,hψ_frob⟩ :=
  HeliumLT.LocalRed.exists_frob_galois_and_reduction E m hm v hgood hm_nm hfin_T
 let Wk:=(W.reduction R).baseChange kbar
 haveI:Wk.IsElliptic:=by
  refine ⟨?_⟩
  change IsUnit (((W.reduction R).map (algebraMap k kbar)).Δ)
  rw [WeierstrassCurve.map_Δ]
  exact (inferInstance:(W.reduction R).IsElliptic).isUnit.map (algebraMap k kbar)
 let T_k:=(nsmulAddMonoidHom m:Wk.toAffine.Point →+ Wk.toAffine.Point).ker
 have hm_kbar:(m:kbar)≠0:=by
  intro h0
  exact hndvd ((CharP.cast_eq_zero_iff kbar p m).mp h0)
 have hcard_Tk:Nat.card T_k=m^2:=HeliumLT.Weil.card_torsion_eq_sq Wk hm hm_kbar
 haveI:Finite T_k:=Nat.finite_of_card_ne_zero (by rw [hcard_Tk]; exact pow_ne_zero 2 hm)
 have hcard_T:Nat.card (OMA.S_wpc_lang_trotter_conjecture.torsion E m)=m^2:=by
  rw [Nat.card_congr coordinates.toEquiv]
  simp [Nat.card_pi,ZMod.card,sq]
 have hψ_bij:Function.Bijective ψ:=by
  refine ⟨hψ_inj,?_⟩
  haveI:Fintype (OMA.S_wpc_lang_trotter_conjecture.torsion E m):=Fintype.ofFinite _
  haveI:Fintype T_k:=Fintype.ofFinite _
  haveI:Fintype ↥(nsmulAddMonoidHom m:(E.toAffine.baseChange (AlgebraicClosure ℚ)).Point →+ _).ker :=
   @Fintype.ofFinite _ hfin_T
  haveI:Fintype ↥(nsmulAddMonoidHom m:((W.reduction R).baseChange kbar).toAffine.Point →+ _).ker:=Fintype.ofFinite _
  have hcard_eq:Fintype.card ↥(nsmulAddMonoidHom m:(E.toAffine.baseChange (AlgebraicClosure ℚ)).Point →+ _).ker =
    Fintype.card ↥(nsmulAddMonoidHom m:((W.reduction R).baseChange kbar).toAffine.Point →+ _).ker:=by
   rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
   exact hcard_T.trans hcard_Tk.symm
  exact ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj,hcard_eq⟩).2
 let eψ:OMA.S_wpc_lang_trotter_conjecture.torsion E m ≃+ T_k:=AddEquiv.ofBijective ψ hψ_bij
 let coords_k:T_k ≃+ (Fin 2→ZMod m):=eψ.symm.trans coordinates
 let M:Matrix (Fin 2) (Fin 2) (ZMod m) :=
  fun i j=>coordinates (OMA.S_wpc_lang_trotter_conjecture.torsionAction g (coordinates.symm (Pi.single j 1))) i
 have hlin:∀ (f:(Fin 2→ZMod m) →+ (Fin 2→ZMod m)) (x:Fin 2→ZMod m) (i:Fin 2),
   f x i=(Matrix.of fun a b=>f (Pi.single b 1) a).mulVec x i:=by
  intro f x i
  have hx:x=∑ j:Fin 2,x j•Pi.single j (1:ZMod m):=by
   ext j; simp [Pi.single_apply]
  have hns:∀ (c:ZMod m) (u:Fin 2→ZMod m),f (c•u)=c•f u:=by
   intro c u
   have hc:c•u=c.val•u:=by
    ext a; simp [smul_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val]
   rw [hc,map_nsmul]
   ext a; simp [smul_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val]
  conv_lhs=>rw [hx,map_sum]
  simp only [Finset.sum_apply,hns,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _=>mul_comm _ _
 let gHom:OMA.S_wpc_lang_trotter_conjecture.torsion E m →+ OMA.S_wpc_lang_trotter_conjecture.torsion E m :=
  {
   toFun:=OMA.S_wpc_lang_trotter_conjecture.torsionAction g
   map_zero':=Subtype.ext (map_zero _)
   map_add':=fun P Q=>Subtype.ext (map_add _ P.val Q.val) }
 have hM_gal:∀ P:OMA.S_wpc_lang_trotter_conjecture.torsion E m,
   coordinates (OMA.S_wpc_lang_trotter_conjecture.torsionAction g P)=M.mulVec (coordinates P):=by
  intro P
  ext i
  have h:=hlin (coordinates.toAddMonoidHom.comp (gHom.comp coordinates.symm.toAddMonoidHom))
   (coordinates P) i
  dsimp only [M,Matrix.mulVec,dotProduct,Matrix.of_apply,gHom,AddMonoidHom.comp_apply,
   AddEquiv.coe_toAddMonoidHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at h ⊢
  rwa [coordinates.symm_apply_apply] at h
 have hM_frob:∀ Q:T_k,
   coords_k ⟨HeliumLT.LocalRed.frobPoint (W.reduction R) p rfl Q.val,by
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,
     show m•Q.val=0 from Q.property,map_zero]⟩=M.mulVec (coords_k Q):=by
  intro Q
  let P:=eψ.symm Q
  have hQ:eψ P=Q:=eψ.apply_symm_apply Q
  have hfp:(⟨HeliumLT.LocalRed.frobPoint (W.reduction R) p rfl Q.val,by
    rw [AddMonoidHom.mem_ker,nsmulAddMonoidHom_apply,← map_nsmul,
     show m•Q.val=0 from Q.property,map_zero]⟩:T_k) =
    eψ (OMA.S_wpc_lang_trotter_conjecture.torsionAction g P):=by
   apply Subtype.ext
   have h1:=hψ_frob P
   rw [show (ψ P).val=Q.val from congrArg Subtype.val hQ] at h1
   exact h1.symm
  change coordinates (eψ.symm _)=M.mulVec (coordinates P)
  rw [hfp,eψ.symm_apply_apply]
  exact hM_gal P
 have htrace:=HeliumLT.Weil.frob_trace_eq_mod_m (W.reduction R) p rfl hm hndvd coords_k M hM_frob
 refine ⟨M,⟨g,hM_gal⟩,?_⟩
 rw [htrace]
 have h:=congrArg (fun z:ℤ=>(z:ZMod m)) hr_eq
 simpa [p,R,K,W,OMA.S_wpc_lang_trotter_conjecture.residueSize] using h
