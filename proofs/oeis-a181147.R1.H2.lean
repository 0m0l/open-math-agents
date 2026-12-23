import OMAReductions.R_oeis_a181147_R1
import Mathlib
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.LaurentSeries
open Finset renaming Ico → 𝒞,sum_congr → 𝒢,mem_Ico → 𝒥,range → 𝒯,mul_sum → 𝒲,mem_range → 𝒳,sum_range_eq_add_Ico → 𝒽,sum_sub_distrib → 𝓂,sum_eq_zero → 𝓋,mem_filter → 𝓐,sum_add_distrib → 𝓑,sum_range_succ → 𝓓,sum_neg_distrib → 𝓣,sum_mul → 𝔀,sum_nbij' → 𝔗,sum_filter → 𝔘,sum_eq_single → 𝔙,sum_bij → 𝔚,sum_Ico_reflect → 𝔛,sum_Ico_eq_sum_range → 𝔜
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk → 𝒩
open Int renaming castRingHom → 𝒜,coe_castRingHom → 𝒦,cast_natCast → 𝒶,cast_mul → 𝒸,cast_ofNat → 𝒻,cast_one → 𝒿,cast_neg → 𝓆,cast_pow → 𝓛,cast_add → 𝓥,ediv_mul_cancel → 𝓪,cast_sum → 𝓷,cast_id → 𝔈
open Nat renaming dvd_iff_mod_eq_zero → 𝒰,centralBinom → 𝒴,mod_eq_of_lt → 𝒹,mul_mod → 𝓃,mod_lt → 𝓅,cast_succ → 𝓍,add_mod → 𝓙,cast_ofNat → 𝓜,odd_iff → 𝓠,centralBinom_eq_two_mul_choose → 𝓫,sub_self → 𝓬,cast_mul → 𝓭,dvd_prime → 𝓳,cast_one → 𝓵,cast_add → 𝓶,dvd_of_mod_eq_zero → 𝓸,choose_zero_right → 𝓹,mul_le_mul_left → 𝓺,div_mul_cancel → 𝓾,add_sub_cancel → 𝓿,cast_ne_zero → 𝔁,choose_self → 𝔂,mul_le_mul → 𝔃,sub_zero → 𝔄,cast_sub → 𝔅,cast_pow → 𝔇
open Polynomial renaming X → 𝒬,coeff_coe → 𝒷,map_mul → 𝓊,mapRingHom → 𝓏,C → 𝓔,map_sub → 𝓘,map_ofNat → 𝓢,map_neg → 𝓧,map_add → 𝓨,coe_X → 𝓩,map_intCast → 𝓯,coeff_X_pow → 𝓰,map_comp → 𝓱,map_one → 𝓲,toLaurent_X → 𝔊,map_C → 𝔍,constantCoeff → 𝔏,coeff_sub → 𝔐,coeff_one → 𝔑,coeff_X_add_one_pow → 𝔒,coeff_C_mul → 𝔓,coe_C → 𝔔
open Polynomial.Chebyshev renaming S_zero → 𝒵,S_add_two → 𝒾,map_S → 𝓀,S_one → 𝓁,S_add_one → 𝓈,C_add_two → 𝓉,C_zero → 𝓌,C_one → 𝓎,S → 𝓖,S_neg_one → 𝓻,C_eq_S_sub_X_mul_S → 𝓼,C → 𝓽
open Polynomial.coeToPowerSeries renaming ringHom_apply → 𝒪,ringHom → 𝓗
open ZMod renaming natCast_eq_zero_iff → 𝒱,natCast_self → 𝓇,intCast_zmod_eq_zero_iff_dvd → 𝓒,intCast_eq_intCast_iff → 𝓚,natCast_zmod_val → 𝓦,pow_card_sub_one_eq_one → 𝓮,isUnit_iff_coprime → 𝓴,castHom → 𝔞


-- Derived from the complete proof of oeis-a181147 (pull request 172961).
-- The certificate lemmas come from the merged reduction R1; only the lifted
-- coefficient formula is added to its namespace.
namespace OMA.R_oeis_a181147_R1

open OMA.S_oeis_a181147
open MvPowerSeries

noncomputable def liftIndex (m k : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 m + Finsupp.single 1 k

noncomputable def liftMoment : MvPowerSeries (Fin 2) ℤ := fun d =>
  if d 1 ≤ d 0 then (T (d 1) : ℤ) * (𝒴                (d 0 - d 1) : ℤ) else 0

noncomputable def liftJ : MvPowerSeries (Fin 2) ℤ :=
  let u : MvPowerSeries (Fin 2) ℤ := X 0
  let v : MvPowerSeries (Fin 2) ℤ := X 1
  let r := u * v
  let ip := invOfUnit (1 + r - v) (1 : ℤˣ)
  let iq := invOfUnit (1 - 4*r + 4*r^2 + 3*v + 3*v*r) (1 : ℤˣ)
  ip*(-20*r+5*v)-iq*(-24*r^2+18*r*v-60*r+18*v)+11

set_option maxHeartbeats 1500000 in
lemma lift_coefficient (n : ℕ) :
    ((coeff (liftIndex (2*n+1) n) (liftJ * liftMoment) : ℤ) : ℚ) = 2*a (n+1) := by
  let ix (m k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 k
  let xi : MvPowerSeries (Fin 2) ℤ := fun d =>
    if d 1 ≤ d 0 then (T (d 1) : ℤ)*(𝒴                (d 0-d 1) : ℤ) else 0
  have hxi (m k : ℕ) : coeff (ix m k) xi = if k ≤ m then (T k : ℤ)*(𝒴                (m-k) : ℤ) else 0 := by
    change (if ix m k 1 ≤ ix m k 0 then (T (ix m k 1) : ℤ)*(𝒴                (ix m k 0-ix m k 1) : ℤ) else 0) = _
    simp [ix]
  let Da : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
    (X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1 - (X 0 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 0
  let Db : Derivation ℤ (MvPowerSeries (Fin 2) ℤ) (MvPowerSeries (Fin 2) ℤ) :=
    -((X 1 : MvPowerSeries (Fin 2) ℤ) • pderiv ℤ 1)
  let u : MvPowerSeries (Fin 2) ℤ := X 0
  let v : MvPowerSeries (Fin 2) ℤ := X 1
  let r := u*v
  let p := 1+r-v
  let q := 1-4*r+4*r^2+3*v+3*v*r
  let k := 1+r
  let ip := invOfUnit p (1 : ℤˣ)
  let iq := invOfUnit q (1 : ℤˣ)
  let ik := invOfUnit k (1 : ℤˣ)
  have hp : p*ip=1 := mul_invOfUnit p 1 (by simp [p,r,u,v])
  have hq : q*iq=1 := mul_invOfUnit q 1 (by simp [q,r,u,v])
  have hk : k*ik=1 := mul_invOfUnit k 1 (by simp [k,r,u,v])
  let G := ip*(5*r+10)+iq*(1-3*r)*(12-6*r)
  let H := ik*iq*(1-2*r)*(2*r-4)*(4*r+1)-6*ik+ip*(5*r+10)
  let J := ip*(-20*r+5*v)-iq*(-24*r^2+18*r*v-60*r+18*v)+11
  let E := 44*r+v*((1-2*u)*G+(1-4*u)*Da G)+(1-r)*H+(1-2*r-3*r^2)*Db H
  let S := v*(1-4*u)*G+(1-2*r-3*r^2)*H
  have da0 : Da u = -u := Da_u Da rfl
  have da1 : Da v = v := Da_v Da rfl
  have db0 : Db u = 0 := Db_u Db rfl
  have db1 : Db v = -v := Db_v Db rfl
  have hc := rational_certificate (Base := ℤ) Da Db u v r ip iq ik rfl hp hq hk da0 da1 db0 db1
  have hJ : E=2*v*J := hc.1
  have hC : (4+u*r)*E-2*S=210*r := hc.2
  have hn := coeff_matches ix (fun _ _ => rfl) Db Da rfl rfl xi hxi G H E S rfl rfl hC n

  have he : E*xi = 2*(X 1*(J*xi)) := by rw [hJ]; change 2*X 1*J*xi= _; ring
  rw [he, coeff_num2, coeff_v_mul_succ ix (fun _ _ => rfl)] at hn
  change ((coeff (ix (2*n+1) n) (J*xi) : ℤ) : ℚ) = 2*a (n+1)
  push_cast at hn
  linarith

end OMA.R_oeis_a181147_R1


namespace A181147Lift

open Polynomial
open LaurentPolynomial (T)

noncomputable section

abbrev LP (R : Type*) [CommRing R] := LaurentPolynomial R

def laurentBase (R : Type*) [CommRing R] : LP R := T 1+2+T (-1)

def binMoment (k : ℕ) (f : ℤ[X]) : ℤ :=
  ((laurentBase ℤ)^k * f.eval₂ LaurentPolynomial.C (laurentBase ℤ)).coeff 0

lemma coeff_toLaurent_nat {R : Type*} [CommRing R] (f : R[X]) (k : ℕ) :
    f.toLaurent.coeff (k : ℤ)=f.coeff k := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply (Nat.castEmbedding (R := ℤ)).injective _ k

lemma coeff_T_mul (R : Type*) [CommRing R] (x : LP R) (k n : ℤ) :
    (T k*x).coeff n = x.coeff (n-k) := by
  rw [show (T k : LP R) = AddMonoidAlgebra.single k 1 by rfl,AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  congr 1
  omega

lemma laurentBase_eq (R : Type*) [CommRing R] :
    laurentBase R = T (-1) * ((X+1 : R[X])^2).toLaurent := by
  rw [map_pow,map_add,𝔊                     ,map_one]
  unfold laurentBase
  have h : (T (-1) * T 1 : LP R)=1 := by rw [← LaurentPolynomial.T_add]; norm_num
  calc
    T 1+2+T (-1) = ((T (-1) * T 1) * T 1+2*(T (-1) * T 1)+T (-1) : LP R) := by rw [h]; ring
    _ = _ := by ring

lemma laurentBase_pow_coeff (R : Type*) [CommRing R] (k : ℕ) :
    ((laurentBase R)^k).coeff 0 = (𝒴                k : R) := by
  rw [laurentBase_eq,mul_pow,← map_pow,← pow_mul,LaurentPolynomial.T_pow,coeff_T_mul]
  simp only [mul_neg_one,zero_sub,neg_neg]
  rw [coeff_toLaurent_nat, 𝔒                             , 𝓫                                 ]

@[simp] lemma binMoment_add (k : ℕ) (f g : ℤ[X]) : binMoment k (f+g)=binMoment k f+binMoment k g := by
  simp [binMoment,mul_add]

@[simp] lemma binMoment_sub (k : ℕ) (f g : ℤ[X]) : binMoment k (f-g)=binMoment k f-binMoment k g := by
  simp [binMoment,mul_sub]

@[simp] lemma binMoment_zero (k : ℕ) : binMoment k 0=0 := by simp [binMoment]

lemma binMoment_C (k : ℕ) (z : ℤ) : binMoment k (C z) = z * (𝒴                k : ℤ) := by
  unfold binMoment
  rw [eval₂_C,mul_comm]
  rw [show LaurentPolynomial.C z=AddMonoidAlgebra.single (0 : ℤ) z by rfl,AddMonoidAlgebra.coeff_single_mul_apply]
  simp [laurentBase_pow_coeff]

lemma binMoment_C_mul (k : ℕ) (z : ℤ) (f : ℤ[X]) : binMoment k (C z*f)=z*binMoment k f := by
  unfold binMoment
  rw [eval₂_mul,eval₂_C,show LaurentPolynomial.C z=AddMonoidAlgebra.single (0 : ℤ) z by rfl,
    ← mul_left_comm,AddMonoidAlgebra.coeff_single_mul_apply]
  simp

lemma binMoment_X_mul (k : ℕ) (f : ℤ[X]) : binMoment k (X*f)=binMoment (k+1) f := by
  simp [binMoment,mul_assoc,pow_succ]

end

end A181147Lift

namespace A181147Lift

open OMA.S_oeis_a181147
open OMA.R_oeis_a181147_R1

noncomputable section

abbrev TwoVar := MvPowerSeries (Fin 2) ℤ
abbrev OneVar := PowerSeries (Polynomial ℤ)
abbrev Paired := TwoVar × OneVar

def xv : TwoVar := MvPowerSeries.X 1
def xu : TwoVar := MvPowerSeries.X 0
def rr : Paired := (xu*xv, PowerSeries.X)
def av : Paired := (xv, PowerSeries.C 𝒬            * PowerSeries.X)
def triSeries : OneVar := PowerSeries.mk fun i => 𝓔            (T i : ℤ)
def src : Paired := (liftMoment,triSeries)

def aligns (n : ℕ) (f : Paired) : Prop := ∀ k : ℕ,
  MvPowerSeries.coeff (liftIndex (k+n) n) f.1 = binMoment k (PowerSeries.coeff n f.2)

lemma aligns_src (n : ℕ) : aligns n src := by
  intro k
  have hixi : MvPowerSeries.coeff (liftIndex (k+n) n) liftMoment =
      (T n : ℤ)*(𝒴                k : ℤ) := by
    change (if liftIndex (k+n) n 1 ≤ liftIndex (k+n) n 0 then
      (T (liftIndex (k+n) n 1) : ℤ)*(𝒴                (liftIndex (k+n) n 0-liftIndex (k+n) n 1) : ℤ) else 0)=_
    simp [liftIndex]
  change MvPowerSeries.coeff (liftIndex (k+n) n) liftMoment = binMoment k (PowerSeries.coeff n triSeries)
  rw [hixi]
  rw [show PowerSeries.coeff n triSeries = 𝓔            (T n : ℤ) by exact PowerSeries.coeff_mk _ _]
  rw [binMoment_C]

lemma aligns_add {n : ℕ} {a b : Paired} (ha : aligns n a) (hb : aligns n b) : aligns n (a+b) := by
  intro k
  change MvPowerSeries.coeff (liftIndex (k+n) n) (a.1+b.1) = binMoment k (PowerSeries.coeff n (a.2+b.2))
  rw [map_add,map_add,binMoment_add,ha k,hb k]

lemma aligns_sub {n : ℕ} {a b : Paired} (ha : aligns n a) (hb : aligns n b) : aligns n (a-b) := by
  intro k
  change MvPowerSeries.coeff (liftIndex (k+n) n) (a.1-b.1) = binMoment k (PowerSeries.coeff n (a.2-b.2))
  rw [map_sub,map_sub,binMoment_sub,ha k,hb k]

lemma aligns_smul {n : ℕ} {a : Paired} (z : ℤ) (ha : aligns n a) : aligns n (z • a) := by
  intro k
  change MvPowerSeries.coeff (liftIndex (k+n) n) (z • a.1) = binMoment k (PowerSeries.coeff n (z • a.2))
  rw [map_zsmul,map_zsmul,ha k,zsmul_eq_mul,show z • (PowerSeries.coeff n a.2) =
    𝓔            z * PowerSeries.coeff n a.2 by simp [zsmul_eq_mul],binMoment_C_mul,𝔈          ]

lemma aligns_r_zero (a : Paired) : aligns 0 (rr*a) := by
  intro k
  change MvPowerSeries.coeff (liftIndex (k+0) 0) ((MvPowerSeries.X 0*MvPowerSeries.X 1)*a.1) =
    binMoment k (PowerSeries.coeff 0 (PowerSeries.X*a.2))
  rw [show (MvPowerSeries.X 0*MvPowerSeries.X 1)*a.1 = MvPowerSeries.X 1*(MvPowerSeries.X 0*a.1) by ring,
    coeff_v_mul_zero liftIndex (fun _ _ => rfl),PowerSeries.coeff_zero_X_mul,binMoment_zero]

lemma aligns_v_zero (a : Paired) : aligns 0 (av*a) := by
  intro k
  change MvPowerSeries.coeff (liftIndex (k+0) 0) (MvPowerSeries.X 1*a.1) =
    binMoment k (PowerSeries.coeff 0 ((PowerSeries.C 𝒬            * PowerSeries.X)*a.2))
  rw [coeff_v_mul_zero liftIndex (fun _ _ => rfl),mul_assoc,PowerSeries.coeff_C_mul,PowerSeries.coeff_zero_X_mul,mul_zero,binMoment_zero]

lemma aligns_r_succ {a : Paired} {n : ℕ} (h : aligns n a) : aligns (n+1) (rr*a) := by
  intro k
  change MvPowerSeries.coeff (liftIndex (k+(n+1)) (n+1)) ((MvPowerSeries.X 0*MvPowerSeries.X 1)*a.1) =
    binMoment k (PowerSeries.coeff (n+1) (PowerSeries.X*a.2))
  rw [show k+(n+1)=(k+n)+1 by omega,mul_assoc,coeff_u_mul_succ liftIndex (fun _ _ => rfl),
    coeff_v_mul_succ liftIndex (fun _ _ => rfl),PowerSeries.coeff_succ_X_mul]
  exact h k

lemma aligns_v_succ {a : Paired} {n : ℕ} (h : aligns n a) : aligns (n+1) (av*a) := by
  intro k
  change MvPowerSeries.coeff (liftIndex (k+(n+1)) (n+1)) (MvPowerSeries.X 1*a.1) =
    binMoment k (PowerSeries.coeff (n+1) ((PowerSeries.C 𝒬            * PowerSeries.X)*a.2))
  rw [coeff_v_mul_succ liftIndex (fun _ _ => rfl),mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul,binMoment_X_mul,show k+(n+1)=k+1+n by omega]
  exact h (k+1)

def pDen : Paired := 1+rr-av
def qDen : Paired := 1-4*rr+4*rr^2+3*av+3*av*rr

def pInv : Paired := (MvPowerSeries.invOfUnit pDen.1 (1 : ℤˣ),
  PowerSeries.invOfUnit pDen.2 (1 : (Polynomial ℤ)ˣ))
def qInv : Paired := (MvPowerSeries.invOfUnit qDen.1 (1 : ℤˣ),
  PowerSeries.invOfUnit qDen.2 (1 : (Polynomial ℤ)ˣ))

lemma pDen_inv : pDen*pInv=1 := by
  apply Prod.ext
  · apply MvPowerSeries.mul_invOfUnit
    change MvPowerSeries.constantCoeff (1+xu*xv-xv) = _
    simp [xu,xv]
  · apply PowerSeries.mul_invOfUnit
    change PowerSeries.constantCoeff (1+PowerSeries.X-PowerSeries.C 𝒬           *PowerSeries.X) = _
    simp

lemma qDen_inv : qDen*qInv=1 := by
  apply Prod.ext
  · apply MvPowerSeries.mul_invOfUnit
    change MvPowerSeries.constantCoeff (1-4*(xu*xv)+4*(xu*xv)^2+3*xv+3*xv*(xu*xv)) = _
    simp [xu,xv]
  · apply PowerSeries.mul_invOfUnit
    have h : PowerSeries.constantCoeff qDen.2 = (1 : Polynomial ℤ) := by
      simp [qDen, rr, av, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]
    exact h

def pUpdate (f : Paired) : Paired := av*f-rr*f
def qUpdate (f : Paired) : Paired := (4 : ℤ) • (rr*f) - (4 : ℤ) • (rr*(rr*f)) -
  (3 : ℤ) • (av*f) - (3 : ℤ) • (rr*(av*f))

lemma aligns_pUpdate (n : ℕ) {a : Paired} (h : ∀ j<n, aligns j a) : aligns n (pUpdate a) := by
  cases n with
  | zero => exact aligns_sub (aligns_v_zero a) (aligns_r_zero a)
  | succ n => exact aligns_sub (aligns_v_succ (h n (by omega))) (aligns_r_succ (h n (by omega)))

lemma aligns_qUpdate (n : ℕ) {a : Paired} (h : ∀ j<n, aligns j a) : aligns n (qUpdate a) := by
  have hR : aligns n (rr*a) := by
    cases n with
    | zero => exact aligns_r_zero _
    | succ n => exact aligns_r_succ (h n (by omega))
  have hV : aligns n (av*a) := by
    cases n with
    | zero => exact aligns_v_zero _
    | succ n => exact aligns_v_succ (h n (by omega))
  have hRR : aligns n (rr*(rr*a)) := by
    rcases n with _ | _ | n
    · exact aligns_r_zero _
    · exact aligns_r_succ (aligns_r_zero _)
    · exact aligns_r_succ (aligns_r_succ (h n (by omega)))
  have hRV : aligns n (rr*(av*a)) := by
    rcases n with _ | _ | n
    · exact aligns_r_zero _
    · exact aligns_r_succ (aligns_v_zero _)
    · exact aligns_r_succ (aligns_v_succ (h n (by omega)))
  exact aligns_sub (aligns_sub (aligns_sub (aligns_smul 4 hR) (aligns_smul 4 hRR)) (aligns_smul 3 hV)) (aligns_smul 3 hRV)

lemma aligns_fixed (update : Paired → Paired)
    (hu : ∀ n a, (∀ j<n, aligns j a) → aligns n (update a))
    (a : Paired) (ha : a = src+update a) (n : ℕ) : aligns n a := by
  induction n using Nat.strong_induction_on with
  | h n ih => exact ha.symm ▸ aligns_add (aligns_src n) (hu n a ih)

lemma aligns_pF (n : ℕ) : aligns n (pInv*src) := by
  apply aligns_fixed pUpdate (fun n _ h => aligns_pUpdate n h)
  unfold pUpdate
  have h := pDen_inv
  unfold pDen at h
  linear_combination src*h

lemma aligns_qF (n : ℕ) : aligns n (qInv*src) := by
  apply aligns_fixed qUpdate (fun n _ h => aligns_qUpdate n h)
  unfold qUpdate
  simp only [zsmul_eq_mul]
  have h := qDen_inv
  unfold qDen at h
  linear_combination src*h

lemma aligns_r_all {a : Paired} (h : ∀ n, aligns n a) (n : ℕ) : aligns n (rr*a) := by
  cases n with
  | zero => exact aligns_r_zero _
  | succ n => exact aligns_r_succ (h n)

lemma aligns_v_all {a : Paired} (h : ∀ n, aligns n a) (n : ℕ) : aligns n (av*a) := by
  cases n with
  | zero => exact aligns_v_zero _
  | succ n => exact aligns_v_succ (h n)

def jf : Paired := (11 : ℤ) • src + (5 : ℤ) • (av*(pInv*src)) - (20 : ℤ) • (rr*(pInv*src)) +
  (24 : ℤ) • (rr*(rr*(qInv*src))) - (18 : ℤ) • (rr*(av*(qInv*src))) +
  (60 : ℤ) • (rr*(qInv*src)) - (18 : ℤ) • (av*(qInv*src))

lemma aligns_jf (n : ℕ) : aligns n jf := by
  exact aligns_sub (aligns_add (aligns_sub (aligns_add (aligns_sub
    (aligns_add (aligns_smul 11 (aligns_src n)) (aligns_smul 5 (aligns_v_all aligns_pF n)))
    (aligns_smul 20 (aligns_r_all aligns_pF n))) (aligns_smul 24 (aligns_r_all (aligns_r_all aligns_qF) n)))
    (aligns_smul 18 (aligns_r_all (aligns_v_all aligns_qF) n)))
    (aligns_smul 60 (aligns_r_all aligns_qF n))) (aligns_smul 18 (aligns_v_all aligns_qF n))

lemma jf_fst : jf.1 = liftJ*liftMoment := by
  let r : TwoVar := xu*xv
  let ip := pInv.1
  let iq := qInv.1
  change (11 : ℤ) • liftMoment + (5 : ℤ) • (xv*(ip*liftMoment)) - (20 : ℤ) • (r*(ip*liftMoment)) +
    (24 : ℤ) • (r*(r*(iq*liftMoment))) - (18 : ℤ) • (r*(xv*(iq*liftMoment))) +
    (60 : ℤ) • (r*(iq*liftMoment)) - (18 : ℤ) • (xv*(iq*liftMoment)) = liftJ*liftMoment
  change _ = (ip*(-20*r+5*xv)-iq*(-24*r^2+18*r*xv-60*r+18*xv)+11)*liftMoment
  simp only [zsmul_eq_mul]
  push_cast
  ring

lemma univariate_lift (n : ℕ) : ((binMoment (n+1) (PowerSeries.coeff n jf.2) : ℤ) : ℚ) = 2*a (n+1) := by
  have h := aligns_jf n (n+1)
  rw [jf_fst,show n+1+n=2*n+1 by omega] at h
  rw [← h]
  exact lift_coefficient n

end

end A181147Lift

namespace A181147Lift

open scoped BigOperators
open PowerSeries

def linearGeom {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => a^n

@[simp] lemma coeff_linearGeom {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    coeff n (linearGeom a) = a^n := by simp [linearGeom]

lemma linearGeom_inv {R : Type*} [CommRing R] (a : R) :
    (1-C a*X) * linearGeom a = 1 := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul]; simp [pow_succ', coeff_one]

lemma quadraticGeom_inv {R : Type*} [CommRing R] (a b : R) :
    (1-C (a+b)*X+C (a*b)*X^2) * (linearGeom a * linearGeom b) = 1 := by
  have h : (1-C (a+b)*X+C (a*b)*X^2 : PowerSeries R) = (1-C a*X)*(1-C b*X) := by
    rw [map_add, map_mul]
    ring
  rw [h, mul_mul_mul_comm, linearGeom_inv, linearGeom_inv, one_mul]

lemma coeff_linearGeom_mul {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    coeff n (linearGeom a * linearGeom b) = ∑ i ∈ 𝒯            (n+1), a^i*b^(n-i) := by
  rw [coeff_mul, 𝒩                                               ]
  simp only [coeff_linearGeom]

lemma coeff_quadratic_inverse {R : Type*} [CommRing R] (a b : R) (n : ℕ)
    (f : PowerSeries R) (hf : (1-C (a+b)*X+C (a*b)*X^2) * f=1) :
    coeff n f = ∑ i ∈ 𝒯            (n+1), a^i*b^(n-i) := by
  have he : f = linearGeom a * linearGeom b := by
    linear_combination (linearGeom a * linearGeom b)*hf - f * (quadraticGeom_inv a b)
  rw [he, coeff_linearGeom_mul]

lemma quadratic_inverse_prime {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (a b : R) (hab : a ≠ b)
    (f : PowerSeries R) (hf : (1-C (a+b)*X+C (a*b)*X^2) * f=1) :
    coeff (p-1) f = (a-b)^(p-1) := by
  have hp := Fact.out (p := p.Prime)
  rw [coeff_quadratic_inverse a b _ f hf, show p-1+1=p by have := hp.pos; omega]
  apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
  rw [geom_sum₂_mul, ← pow_succ, show p-1+1=p by have := hp.pos; omega, sub_pow_char]

lemma quadratic_inverse_discriminant {R : Type*} [CommRing R] [IsDomain R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (ho : Odd p) (a b : R) (hab : a ≠ b)
    (f : PowerSeries R) (hf : (1-C (a+b)*X+C (a*b)*X^2) * f=1) :
    coeff (p-1) f = ((a+b)^2-4*a*b)^((p-1)/2) := by
  rw [quadratic_inverse_prime p a b hab f hf, show (a+b)^2-4*a*b=(a-b)^2 by ring, ← pow_mul]
  have h := 𝓠.mp           ho
  congr 1
  omega

def splitB {K : Type*} [Field K] (x : K) : K := 1-2/(1+x)+1/(1+3*x)

lemma splitB_numer {K : Type*} [Field K] (x : K)
    (h1 : 1+x ≠ 0) (h3 : 1+3*x ≠ 0) :
    splitB x = x*(3*x-1)/((1+x)*(1+3*x)) := by
  apply (eq_div_iff (mul_ne_zero h1 h3)).2
  unfold splitB
  have e1 := div_mul_cancel₀ (2 : K) h1
  have e3 := div_mul_cancel₀ (1 : K) h3
  linear_combination -(1+3*x)*e1 + (1+x)*e3

lemma splitB_mul_parameter {K : Type*} [Field K] (x : K)
    (h1 : 1+x ≠ 0) (h3 : 1+3*x ≠ 0) :
    splitB x * (-1-3*x) = -(x*(3*x-1)/(1+x)) := by
  rw [splitB_numer x h1 h3, show -1-3*x = -(1+3*x) by ring, mul_neg,
    ← div_div, div_mul_cancel₀ _ h3]

lemma reciprocal_quadratic_factor {K : Type*} [Field K] (x r : K) (hx : x ≠ 0) :
    1+(3*(x+2+x⁻¹)-4)*r+(3*(x+2+x⁻¹)+4)*r^2 =
      (1-(-1-3*x)*r)*(1-(-1-3*x⁻¹)*r) := by
  field_simp
  ring

lemma reciprocal_quadratic_numer {K : Type*} [Field K] (x r : K)
    (hx : x ≠ 0) (h1 : 1+x ≠ 0) (h3 : 1+3*x ≠ 0)
    (hi1 : 1+x⁻¹ ≠ 0) (hi3 : 1+3*x⁻¹ ≠ 0) :
    splitB x * (-1-3*x)*(1-(-1-3*x⁻¹)*r) +
      splitB x⁻¹ * (-1-3*x⁻¹)*(1-(-1-3*x)*r) =
      -((3*(x+2+x⁻¹)-10)+(3*(x+2+x⁻¹)-4)*r) := by
  have he : 1+x⁻¹ = (1+x)/x := by field_simp; ring
  rw [splitB_mul_parameter x h1 h3, splitB_mul_parameter x⁻¹ hi1 hi3, he]
  field_simp [h1,hx]
  ring

end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T a)
open scoped BigOperators

noncomputable section

abbrev Y := (PowerSeries.X : OneVar)

abbrev pNumerator : OneVar := PowerSeries.C (5*(X-4))*Y
abbrev qNumerator : OneVar := PowerSeries.C (60-18*X)*Y+PowerSeries.C (24-18*X)*Y^2

def pPart (n : ℕ) : ℤ[X] := (X-4)*∑ j ∈ 𝒯            n, C (T j : ℤ)*(X-1)^(n-1-j)

def qPart (n : ℕ) : ℤ[X] := PowerSeries.coeff n (qNumerator*(qInv.2*triSeries))

lemma pInv_geom : pInv.2 = linearGeom (X-1 : ℤ[X]) := by
  have h : pDen.2*pInv.2=1 := congrArg Prod.snd pDen_inv
  have hd : pDen.2=1-PowerSeries.C (X-1 : ℤ[X])*Y := by
    change 1+Y-PowerSeries.C (X : ℤ[X])*Y = _
    rw [map_sub,map_one]
    ring
  have hInv : pDen.2*linearGeom (X-1 : ℤ[X])=1 := by
    rw [hd]; exact linearGeom_inv (X-1 : ℤ[X])
  linear_combination linearGeom (X-1 : ℤ[X])*h-pInv.2*hInv

lemma coeff_pNumerator (n : ℕ) : PowerSeries.coeff n (pNumerator*(pInv.2*triSeries))=5*pPart n := by
  rw [pInv_geom]
  change PowerSeries.coeff n (PowerSeries.C (5*(X-4))*Y*(linearGeom (X-1)*triSeries)) = _
  rw [mul_assoc,PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [pPart]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,mul_comm (linearGeom _),PowerSeries.coeff_mul,
      𝒩                                               ]
    simp only [pPart,Nat.succ_eq_add_one,𝓿                 ,coeff_linearGeom,triSeries,PowerSeries.coeff_mk,mul_assoc]

lemma jf_snd_split : jf.2 = PowerSeries.C (11 : ℤ[X])*triSeries +
    pNumerator*(pInv.2*triSeries) + qNumerator*(qInv.2*triSeries) := by
  let V := PowerSeries.C (X : ℤ[X])
  change (11 : ℤ) • triSeries + (5 : ℤ) • ((V*Y)*(pInv.2*triSeries)) - (20 : ℤ) • (Y*(pInv.2*triSeries)) +
    (24 : ℤ) • (Y*(Y*(qInv.2*triSeries))) - (18 : ℤ) • (Y*((V*Y)*(qInv.2*triSeries))) +
    (60 : ℤ) • (Y*(qInv.2*triSeries)) - (18 : ℤ) • ((V*Y)*(qInv.2*triSeries)) = _
  change _ = _ + PowerSeries.C (5*(X-4))*Y*(pInv.2*triSeries) +
    (PowerSeries.C (60-18*X)*Y+PowerSeries.C (24-18*X)*Y^2)*(qInv.2*triSeries)
  simp only [zsmul_eq_mul,𝒻             ,map_mul,map_sub,map_ofNat]
  change _ = 11*triSeries + 5*(V-4)*Y*(pInv.2*triSeries) +
    ((60-18*V)*Y+(24-18*V)*Y^2)*(qInv.2*triSeries)
  ring

lemma univariate_lift_split (n : ℕ) :
    ((11*(𝒴                (n+1) : ℤ)*T n + 5*binMoment (n+1) (pPart n) +
      binMoment (n+1) (qPart n) : ℤ) : ℚ) = 2*a (n+1) := by
  rw [← univariate_lift n,jf_snd_split,map_add,map_add,coeff_pNumerator]
  rw [PowerSeries.coeff_C_mul,binMoment_add,binMoment_add,← map_ofNat (C : ℤ →+* ℤ[X]) (n := 5),
    ← map_ofNat (C : ℤ →+* ℤ[X]) (n := 11),binMoment_C_mul,binMoment_C_mul]
  rw [show PowerSeries.coeff n triSeries=C (T n : ℤ) by exact PowerSeries.coeff_mk _ _,binMoment_C]
  change ((11*(𝒴                (n+1) : ℤ)*T n+5*binMoment (n+1) (pPart n)+binMoment (n+1) (qPart n) : ℤ) : ℚ) =
    ((11*((T n : ℤ)*(𝒴                (n+1) : ℤ))+5*binMoment (n+1) (pPart n)+binMoment (n+1) (qPart n) : ℤ) : ℚ)
  congr 1
  ring

end
end A181147Lift

namespace A181147Lift

open scoped BigOperators

lemma choose_pred_cast (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1 : ZMod p)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : (p : ZMod p) = 0 := 𝓇                 p
    have hc : (((p-1-k : ℕ) : ZMod p)) = -(↑(k+1) : ZMod p) := by
      rw [show p-1-k = p-(k+1) by omega, 𝔅            hk.le, hp, zero_sub]
    have he := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq (p-1) k)
    simp only [𝓭           ] at he
    rw [hc, ih (by omega)] at he
    have hn : (↑(k+1) : ZMod p) ≠ 0 := by
      rw [Ne, 𝒱                       , 𝒰                      , 𝒹                hk]
      omega
    apply mul_right_cancel₀ hn
    rw [he, pow_succ]
    ring

lemma choose_div_prime_cast (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k+1 < p) :
    ((p.choose (k+1) / p : ℕ) : ZMod p) = (-1 : ZMod p)^k / (↑(k+1) : ZMod p) := by
  have hprime := Fact.out (p := p.Prime)
  have hd : p ∣ p.choose (k+1) := hprime.dvd_choose_self (by omega) hk
  have he := Nat.add_one_mul_choose_eq (p-1) k
  rw [show p-1+1=p by omega, ← 𝓾                  hd] at he
  have he' : (p-1).choose k = (p.choose (k+1) / p) * (k+1) := by
    apply Nat.eq_of_mul_eq_mul_left hprime.pos
    simpa [mul_assoc, mul_comm, mul_left_comm] using he
  have hn : (↑(k+1) : ZMod p) ≠ 0 := by
    rw [Ne, 𝒱                       , 𝒰                      , 𝒹                hk]
    omega
  apply (eq_div_iff hn).2
  rw [← 𝓭           , ← he', choose_pred_cast p k (by omega)]

def finiteLogLift {R : Type*} [CommRing R] (p : ℕ) (x : R) : R :=
  ∑ k ∈ 𝒞          1 p, -((p.choose k / p : ℕ) : R) * (-x)^k

lemma finiteLogLift_exact {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime)
    (ho : Odd p) (x : R) :
    (p : R) * finiteLogLift p x = 1 - x^p - (1 - x)^p := by
  have h := add_pow (-x) (1 : R) p
  rw [show -x+1 = 1-x by ring] at h
  simp only [one_pow, mul_one] at h
  rw [𝓓                    , 𝒽                           _ hp.pos] at h
  simp only [pow_zero, 𝓹                    ,
    𝔂              , 𝓵           , mul_one, ho.neg_pow] at h
  rw [finiteLogLift, 𝒲             ]
  have hs : (∑ k ∈ 𝒞          1 p, (p : R) * (-((p.choose k / p : ℕ) : R) * (-x)^k)) =
      -(∑ k ∈ 𝒞          1 p, (-x)^k * (p.choose k : R)) := by
    rw [← 𝓣                     ]
    apply 𝒢                rfl
    intro k hk
    have hd := hp.dvd_choose_self (by have := (𝒥.mp              hk).1; omega)
      (𝒥.mp              hk).2
    have he : (((p.choose k / p : ℕ) : R)) * (p : R) = (p.choose k : R) := by
      simpa only [𝓭           ] using congrArg (fun n : ℕ => (n : R)) (𝓾                  hd)
    linear_combination -((-x)^k)*he
  rw [hs]
  linear_combination h

lemma finiteLogLift_cast (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    finiteLogLift p x = ∑ k ∈ 𝒞          1 p, x^k / (k : ZMod p) := by
  unfold finiteLogLift
  apply 𝒢                rfl
  intro k hk
  have hm := 𝒥.mp              hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [choose_div_prime_cast p j hm.2, show -x = (-1)*x by simp, mul_pow, pow_succ (-1 : ZMod p) j]
  simp only [div_eq_mul_inv]
  have h : ((-1 : ZMod p)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  calc
    -((-1 : ZMod p)^j * (↑(j+1) : ZMod p)⁻¹) * ((-1)^j * -1 * x^(j+1)) =
        ((-1 : ZMod p)^j)^2 * (x^(j+1) * (↑(j+1) : ZMod p)⁻¹) := by ring
    _ = _ := by rw [h, one_mul]

lemma cube_pow {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) : w^3=1 := by
  linear_combination (w-1)*hw

lemma one_sub_cube_pow {R : Type*} [CommRing R] (p : ℕ) (w : R)
    (hw : w^2+w+1=0) (h1 : p % 6 = 1 ∨ p % 6 = 5) :
    (1-w)^p = (if p%3=1 then 1 else -1) * (-3 : R)^((p-1)/2) * (1-w^p) := by
  let m := (p-1)/2
  have hp : p = 2*m+1 := by dsimp [m]; omega
  have hs : (1-w)^2 = -3*w := by linear_combination hw
  have ha : (1-w)^p = (-3 : R)^m * w^m * (1-w) := by
    calc
      (1-w)^p = ((1-w)^2)^m * (1-w) := by rw [← pow_mul, ← pow_succ, ← hp]
      _ = _ := by rw [hs, mul_pow]
  change (1-w)^p = (if p%3=1 then 1 else -1) * (-3 : R)^m * (1-w^p)
  rw [ha, pow_eq_pow_mod m (cube_pow w hw), pow_eq_pow_mod p (cube_pow w hw)]
  rcases h1 with h | h
  · have hm : m%3=0 := by dsimp [m]; omega
    have hr : p%3=1 := by omega
    simp [hm, hr]
  · have hm : m%3=2 := by dsimp [m]; omega
    have hr : p%3=2 := by omega
    rw [hm,hr,if_neg (by decide : (2 : ℕ) ≠ 1)]
    linear_combination -((-3 : R)^m) * (cube_pow w hw)

lemma finiteLogLift_neg_cube {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : ℕ) (hp : p.Prime) (ho : Odd p) (w : R) (hw : w^2+w+1=0)
    (hm : p%3=1 ∨ p%3=2) : finiteLogLift p (-w)=0 := by
  have h := finiteLogLift_exact p hp ho (-w)
  rw [ho.neg_pow, show 1 - -w = -(w^2) by linear_combination hw, ho.neg_pow, pow_right_comm,
    pow_eq_pow_mod p (cube_pow w hw)] at h
  have hs : 1 + w^(p%3) + (w^(p%3))^2 = 0 := by
    rcases hm with hm | hm
    · rw [hm, pow_one]; linear_combination hw
    · rw [hm]; linear_combination hw + w * (cube_pow w hw)
  apply mul_left_cancel₀ (𝔁.mpr                hp.ne_zero : (p : R) ≠ 0)
  rw [mul_zero]
  linear_combination h + hs

lemma finiteLogLift_cube {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (w : R) (hw : w^2+w+1=0) (hm : p%6=1 ∨ p%6=5) :
    (p : R) * finiteLogLift p w =
      (1 - (if p%3=1 then 1 else -1) * (-3 : R)^((p-1)/2)) * (1-w^p) := by
  rw [finiteLogLift_exact p hp ho, one_sub_cube_pow p w hw hm]
  ring

lemma finiteLogLift_one {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (p : ℕ) (hp : p.Prime) (ho : Odd p) : finiteLogLift p (1 : R)=0 := by
  apply mul_left_cancel₀ (𝔁.mpr                hp.ne_zero : (p : R) ≠ 0)
  simp [finiteLogLift_exact p hp ho, hp.ne_zero]

lemma finiteLogLift_neg_one {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (p : R) * finiteLogLift p (-1 : R) = -2 * ((2 : R)^(p-1)-1) := by
  rw [finiteLogLift_exact p hp ho, ho.neg_pow, one_pow, show 1 - (-1 : R) = 2 by ring]
  nth_rewrite 1 [show p = (p-1)+1 by have := hp.pos; omega]
  rw [pow_succ]
  ring

lemma trinomial_log_identity {R : Type*} [CommRing R] (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (x : R) :
    ((1+x+x^2)^p - (1+x^p+(x^p)^2))*(1-x^p) =
      (p : R)*((1+x+x^2)^p * finiteLogLift p x - finiteLogLift p (x^3)) := by
  have h : (1+x+x^2)^p * (1-x)^p = (1-x^3)^p := by
    rw [← mul_pow, show (1+x+x^2)*(1-x)=1-x^3 by ring]
  have he := finiteLogLift_exact p hp ho x
  have he' := finiteLogLift_exact p hp ho (x^3)
  have hpow : (x^3)^p = (x^p)^3 := by rw [← pow_mul, mul_comm 3 p, pow_mul]
  rw [hpow] at he'
  linear_combination h - (1+x+x^2)^p * he + he'

lemma choose_middle_cast_sq (p : ℕ) (hp : p.Prime) :
    ((2*p).choose p : ZMod (p^2)) = 2 := by
  have h := congrArg (fun n : ℕ => (n : ZMod (p^2))) (Nat.sum_range_choose_sq p)
  push_cast at h
  rw [𝓓                    , 𝒽                           _ hp.pos] at h
  simp only [𝓹                    , 𝔂              , 𝓵           , one_pow] at h
  have hi : (∑ k ∈ 𝒞          1 p, (p.choose k : ZMod (p^2))^2) = 0 := by
    apply 𝓋                 
    intro k hk
    have hm := 𝒥.mp              hk
    rw [← 𝔇           , CharP.cast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd (hp.dvd_choose_self (by omega) hm.2) 2
  rw [hi, add_zero, one_add_one_eq_two] at h
  exact h.symm

lemma jacobi_three_cases (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    jacobiSym (p : ℤ) 3 = if p % 3 = 1 then 1 else -1 := by
  have hm : p % 3 ≠ 0 := by
    intro h
    rcases (𝓳             hp).1 (𝓸                      h) with h | h <;> omega
  rw [jacobiSym.mod_left, ← Int.natCast_emod]
  split_ifs with h
  · rw [h]
    norm_num
  · have ht : p % 3 = 2 := by omega
    rw [ht]
    norm_num

lemma neg_three_jacobi (p : ℕ) (ho : Odd p) :
    jacobiSym (-3) p = jacobiSym (p : ℤ) 3 := by
  have ho3 : Odd (3 : ℕ) := by decide
  have h := jacobiSym.quadratic_reciprocity ho3 ho
  norm_num at h
  rw [show (-3 : ℤ) = -(3 : ℤ) by norm_num, jacobiSym.neg _ ho,
    ZMod.χ₄_eq_neg_one_pow (𝓠.mp           ho), h]
  have hs : ((-1 : ℤ)^(p/2))^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← mul_assoc, ← pow_two, hs, one_mul]

lemma neg_three_half_pow (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    (-3 : ZMod p)^((p-1)/2) = (jacobiSym (p : ℤ) 3 : ZMod p) := by
  have ho : Odd p := (Fact.out (p := p.Prime)).odd_of_ne_two (by omega)
  have hm := 𝓠.mp           ho
  rw [show (p-1)/2=p/2 by omega, ← neg_three_jacobi p ho, ← jacobiSym.legendreSym.to_jacobiSym]
  simpa using (legendreSym.eq_pow p (-3)).symm

lemma cyclotomic_quotients (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    let c := jacobiSym (p : ℤ) 3
    let d := (-3 : ℤ)^((p-1)/2)
    let g := (1-c*d)/(p : ℤ)
    let q := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
    (p : ℤ)*g=1-c*d ∧ (p : ℤ)*q=3^(p-1)-1 ∧
      (2 : ZMod p)*(g : ZMod p)=-(q : ZMod p) := by
  dsimp only
  let c := jacobiSym (p : ℤ) 3
  let d := (-3 : ℤ)^((p-1)/2)
  let g := (1-c*d)/(p : ℤ)
  let q := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
  change (p : ℤ)*g=1-c*d ∧ (p : ℤ)*q=3^(p-1)-1 ∧ (2 : ZMod p)*(g : ZMod p)=-(q : ZMod p)
  have hh := Fact.out (p := p.Prime)
  have ho := 𝓠.mp           (hh.odd_of_ne_two (by omega))
  have hcc : c^2=1 := by
    simp only [c, jacobi_three_cases p hh h3]
    split_ifs <;> norm_num
  have hdd : d^2=(3 : ℤ)^(p-1) := by
    dsimp [d]
    rw [← pow_mul, mul_comm, pow_mul, show (-3 : ℤ)^2=3^2 by norm_num, ← pow_mul]
    congr 1
    omega
  have hd : (d : ZMod p)=(c : ZMod p) := by
    simpa [c,d] using neg_three_half_pow p h3
  have hdvd : (p : ℤ) ∣ 1-c*d := by
    apply (𝓒                                 _ _).1
    push_cast
    rw [hd, ← pow_two, ← 𝓛           , hcc]
    simp
  have hg : (p : ℤ)*g=1-c*d := by simpa [g,mul_comm] using 𝓪                   hdvd
  have he : (3 : ℤ)^(p-1)-1 = (p : ℤ)*(-(g*(1+c*d))) := by
    rw [← hdd, show (p : ℤ)*(-(g*(1+c*d))) = -((p : ℤ)*g)*(1+c*d) by ring, hg]
    linear_combination -d^2*hcc
  have hq : (p : ℤ)*q=3^(p-1)-1 := by
    simpa [q,mul_comm] using 𝓪                   (show (p : ℤ) ∣ (3 : ℤ)^(p-1)-1 from ⟨_,he⟩)
  refine ⟨hg,hq,?_⟩
  have hq' : q=-(g*(1+c*d)) := by
    apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hh.ne_zero : (p : ℤ) ≠ 0)
    exact hq.trans he
  rw [hq']
  push_cast
  rw [hd, ← pow_two, ← 𝓛           , hcc, 𝒿           ]
  ring

lemma assemble_residue (p : ℕ) (chi t P Q c twice : ZMod (p^2))
    (hc : c = 2) (ht : t = chi * (3 : ZMod (p^2)) ^ (p-1))
    (hP : P = 1 - chi - chi * ((3 : ZMod (p^2))^(p-1) - 1))
    (hQ : Q = -2 * chi * ((3 : ZMod (p^2))^(p-1) - 1))
    (hdecomp : twice = 11 * c * t + 10 * P + 12 * Q) :
    twice = 2 * (5 + 6 * chi * (2 - (3 : ZMod (p^2))^(p-1))) := by
  rw [hdecomp, hc, ht, hP, hQ]
  ring

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

def tri {R : Type*} [CommRing R] (x : R) : R := 1+x+x^2

lemma map_tri {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R) :
    f (tri x) = tri (f x) := by simp [tri]

lemma map_finiteLogLift {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : ℕ) (x : R) : f (finiteLogLift p x) = finiteLogLift p (f x) := by
  simp [finiteLogLift]

lemma tri_frobenius {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (x : R) :
    tri x ^ p = tri (x ^ p) := by
  unfold tri
  rw [add_pow_char, add_pow_char, one_pow, pow_right_comm x 2 p]

lemma tri_lift_exists (p : ℕ) [Fact p.Prime] :
    ∃ D : ℤ[X], tri (X : ℤ[X]) ^ p - tri (X^p) = C (p : ℤ) * D := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  apply (𝓒                                 _ _).mp
  change (𝒜               (ZMod p)) ((tri (X : ℤ[X]) ^ p - tri (X^p)).coeff j) = 0
  rw [← coeff_map]
  let f := 𝓏                     (𝒜               (ZMod p))
  change (f (tri (X : ℤ[X])^p-tri (X^p))).coeff j = 0
  have hX : f (X : ℤ[X]) = X := by simp [f]
  rw [map_sub,map_pow,map_tri,map_tri,map_pow,hX,tri_frobenius p,sub_self,coeff_zero]

lemma tri_lift_mod (p : ℕ) [Fact p.Prime] (ho : Odd p) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) :
    D.map (𝒜               (ZMod p))*(1-X^p) =
      tri ((X : (ZMod p)[X])^p)*finiteLogLift p (X : (ZMod p)[X]) -
        finiteLogLift p ((X : (ZMod p)[X])^3) := by
  have hp := Fact.out (p := p.Prime)
  have he := trinomial_log_identity p hp ho (X : ℤ[X])
  change (tri (X : ℤ[X])^p-tri (X^p))*(1-X^p) = _ at he
  have hC : (p : ℤ[X]) = C (p : ℤ) := by simp
  rw [hC,hD,mul_assoc] at he
  have hC0 : (C (p : ℤ) : ℤ[X]) ≠ 0 := by simp [hp.ne_zero]
  have he' := mul_left_cancel₀ hC0 he
  let f := 𝓏                     (𝒜               (ZMod p))
  have H := congrArg f he'
  change f (D*(1-X^p)) = f (tri (X : ℤ[X])^p * finiteLogLift p X - finiteLogLift p (X^3)) at H
  simp only [map_mul,map_sub,map_pow,map_one,map_finiteLogLift,map_tri] at H
  have hX : f (X : ℤ[X]) = X := by simp [f]
  rw [hX,tri_frobenius p] at H
  exact H

lemma finiteLog_scalar (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k ∈ 𝒞          1 p) :
    -((p.choose k / p : ℕ) : ZMod p) * (-1)^k = (k : ZMod p)⁻¹ := by
  have hm := 𝒥.mp              hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  rw [choose_div_prime_cast p j hm.2, pow_succ (-1 : ZMod p) j, div_eq_mul_inv]
  have h : ((-1 : ZMod p)^j)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (↑(j+1) : ZMod p)⁻¹ * h

lemma finiteLog_poly (p : ℕ) [Fact p.Prime] (x : (ZMod p)[X]) :
    finiteLogLift p x = ∑ k ∈ 𝒞          1 p, C ((k : ZMod p)⁻¹) * x^k := by
  unfold finiteLogLift
  apply 𝒢                rfl
  intro k hk
  rw [show -x = C (-1 : ZMod p)*x by simp, mul_pow, ← map_pow, ← mul_assoc]
  have hC : (-((p.choose k / p : ℕ) : (ZMod p)[X])) = C (-((p.choose k / p : ℕ) : ZMod p)) := by simp
  rw [hC, ← map_mul, finiteLog_scalar p k hk]

lemma finiteLog_coeff (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (finiteLogLift p (X : (ZMod p)[X])).coeff j =
      if j ∈ 𝒞          1 p then (j : ZMod p)⁻¹ else 0 := by
  rw [finiteLog_poly, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply,coeff_C_mul,coeff_X_pow]
  split_ifs with hj
  · rw [𝔙                    j]
    · simp
    · intro k _ h; simp [Ne.symm h]
    · simp [hj]
  · apply 𝓋                 
    intro k hk
    have h : k ≠ j := by intro e; exact hj (e ▸ hk)
    simp [Ne.symm h]

lemma log_cube_coeff (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (finiteLogLift p ((X : (ZMod p)[X])^3)).coeff j =
      if 3 ∣ j then (finiteLogLift p (X : (ZMod p)[X])).coeff (j/3) else 0 := by
  have he : expand (ZMod p) 3 (finiteLogLift p (X : (ZMod p)[X])) =
      finiteLogLift p ((X : (ZMod p)[X])^3) := by
    simpa [expand_X] using map_finiteLogLift (expand (ZMod p) 3).toRingHom p (X : (ZMod p)[X])
  rw [← he,coeff_expand (by decide : 0 < (3 : ℕ))]

def triWeight (k : ℕ) : ℤ := if 3 ∣ k then -2 else 1

lemma log_cube_coeff_as_inv (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (j : ℕ)
    (hj : 0 < j) (hj' : j < 2*p) :
    (finiteLogLift p ((X : (ZMod p)[X])^3)).coeff j =
      if 3 ∣ j then (3 : ZMod p)*(j : ZMod p)⁻¹ else 0 := by
  rw [log_cube_coeff]
  by_cases h : 3 ∣ j
  · rw [if_pos h,if_pos h]
    have hm := Nat.mod_eq_zero_of_dvd h
    have hk : j/3 ∈ 𝒞          1 p := 𝒥.mpr              (by omega)
    rw [finiteLog_coeff, if_pos hk]
    have he : (j : ZMod p) = 3 * (↑(j/3) : ZMod p) := by
      simpa only [𝓭           ,𝓜             ] using
        congrArg (fun n : ℕ => (n : ZMod p)) (show j=3*(j/3) by omega)
    have hz : (3 : ZMod p) ≠ 0 := by
      rw [← 𝓜             , Ne, 𝒱                       , 𝒰                      , 𝒹                h3]
      decide
    rw [he,mul_inv_rev, mul_left_comm, mul_inv_cancel₀ hz, mul_one]
  · rw [if_neg h,if_neg h]

lemma tri_lift_coeff_identity (p : ℕ) [Fact p.Prime] (ho : Odd p) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) (j : ℕ) (hj : j < 2*p) :
    let F := finiteLogLift p (X : (ZMod p)[X])
    let G := finiteLogLift p ((X : (ZMod p)[X])^3)
    (D.coeff j : ZMod p) - (if p ≤ j then (D.coeff (j-p) : ZMod p) else 0) =
      F.coeff j + (if p ≤ j then F.coeff (j-p) else 0) - G.coeff j := by
  have H := congrArg (fun f : (ZMod p)[X] => f.coeff j) (tri_lift_mod p ho D hD)
  dsimp only at H ⊢
  simp only [mul_sub,mul_one,tri,add_mul,one_mul,coeff_add,coeff_sub, ← pow_mul,
    coeff_X_pow_mul',coeff_mul_X_pow',coeff_map,𝒦                  ] at H
  rw [if_neg (by omega : ¬ p*2 ≤ j), add_zero] at H
  exact H

lemma tri_lift_coeff_low (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (ho : Odd p) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) (k : ℕ) (hk : 0<k) (hkp : k<p) :
    (D.coeff k : ZMod p) = (triWeight k : ZMod p) * (k : ZMod p)⁻¹ := by
  have H := tri_lift_coeff_identity p ho D hD k (by omega)
  simp only [if_neg (not_le.mpr hkp),sub_zero,add_zero] at H
  rw [H, finiteLog_coeff, if_pos (𝒥.mpr              ⟨hk,hkp⟩), log_cube_coeff_as_inv p h3 k hk (by omega)]
  unfold triWeight
  split_ifs <;> push_cast <;> ring

lemma tri_lift_coeff_high (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (ho : Odd p) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) (k : ℕ) (hk : 0<k) (hkp : k<p) :
    (D.coeff (p+k) : ZMod p) = ((triWeight k + triWeight (p+k) : ℤ) : ZMod p)*(k : ZMod p)⁻¹ := by
  have H := tri_lift_coeff_identity p ho D hD (p+k) (by omega)
  simp only [if_pos (by omega : p ≤ p+k),show p+k-p=k by omega] at H
  rw [tri_lift_coeff_low p h3 ho D hD k hk hkp, finiteLog_coeff, finiteLog_coeff,
    if_neg (by rw [𝒥             ]; omega), if_pos (𝒥.mpr              ⟨hk,hkp⟩),
    log_cube_coeff_as_inv p h3 (p+k) (by omega) (by omega), 𝓶           , 𝓇                , zero_add] at H
  unfold triWeight at H ⊢
  split_ifs at H ⊢ <;> push_cast at H ⊢ <;> linear_combination H

end A181147Lift

namespace A181147Lift

open scoped BigOperators

abbrev Eis (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)

def cubeRoot (R : Type*) [CommRing R] : Eis R := ⟨0,1⟩

lemma cubeRoot_rel (R : Type*) [CommRing R] : (cubeRoot R)^2 + cubeRoot R + 1 = 0 := by
  ext <;> simp [cubeRoot,pow_two,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

def mapEis {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Eis R →+* Eis S where
  toFun z := ⟨f z.re,f z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] lemma mapEis_root {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    mapEis f (cubeRoot R) = cubeRoot S := by ext <;> simp [mapEis,cubeRoot]

lemma intEis_cancel (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun z : Eis ℤ => (n : Eis ℤ)*z) := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp [QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,hn] at hre him
  exact QuadraticAlgebra.ext hre him

lemma finiteLog_over (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] (x : R) :
    finiteLogLift p x = ∑ k ∈ 𝒞          1 p, algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*x^k := by
  unfold finiteLogLift
  apply 𝒢                rfl
  intro k hk
  have h := congrArg (algebraMap (ZMod p) R) (finiteLog_scalar p k hk)
  simp only [map_mul,map_neg,map_natCast,map_pow,map_one] at h
  rw [← h, show -x=(-1)*x by simp,mul_pow]
  ring

lemma eisLog_neg_root_int (p : ℕ) (hp : p.Prime) (ho : Odd p) (w : Eis ℤ)
    (hw : w^2+w+1=0) (hm : p%3=1 ∨ p%3=2) : finiteLogLift p (-w)=0 := by
  have h := finiteLogLift_exact p hp ho (-w)
  rw [ho.neg_pow, show 1 - -w = -(w^2) by linear_combination hw, ho.neg_pow, pow_right_comm,
    pow_eq_pow_mod p (cube_pow w hw)] at h
  have hs : 1 + w^(p%3) + (w^(p%3))^2 = 0 := by
    rcases hm with hm | hm
    · rw [hm,pow_one]; linear_combination hw
    · rw [hm]; linear_combination hw + w * (cube_pow w hw)
  apply intEis_cancel p hp.ne_zero
  dsimp only
  rw [mul_zero]
  linear_combination h + hs

lemma prime_mod_three (p : ℕ) (hp : p.Prime) (h3 : 3<p) : p%3=1 ∨ p%3=2 := by
  have hm : p % 3 ≠ 0 := by
    intro h
    rcases (𝓳             hp).1 (𝓸                      h) with h | h <;> omega
  omega

lemma eisLog_root_int (p : ℕ) [Fact p.Prime] (h3 : 3<p) (w : Eis ℤ) (hw : w^2+w+1=0) :
    let c := jacobiSym (p : ℤ) 3
    let d := (-3 : ℤ)^((p-1)/2)
    let g := (1-c*d)/(p : ℤ)
    finiteLogLift p w = (g : Eis ℤ)*(1-w^p) := by
  dsimp only
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  have hm := 𝓠.mp           ho
  have ht := prime_mod_three p hp h3
  have hs : p%6=1 ∨ p%6=5 := by omega
  have h := finiteLogLift_cube p hp ho w hw hs
  have he := (cyclotomic_quotients p h3).1
  have he' := congrArg (𝒜               (Eis ℤ)) he
  simp only [map_mul,map_sub,map_one,map_pow,𝒦                  ,𝒶               ,𝒻             ,𝓆           ] at he'
  have hchi : (↑(jacobiSym (p : ℤ) 3) : Eis ℤ) = if p%3=1 then 1 else -1 := by
    rw [jacobi_three_cases p hp h3]; split_ifs <;> simp
  rw [hchi] at he'
  apply intEis_cancel p hp.ne_zero
  dsimp only
  linear_combination h - (1-w^p)*he'

lemma eisLog_neg_one_int (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    finiteLogLift p (-1 : Eis ℤ) = -2*(q : Eis ℤ) := by
  dsimp only
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← 𝓜             ,Ne,𝒱                       ,𝒰                      ,𝒹                (by omega : 2<p)]
    decide
  have hd : (p : ℤ) ∣ (2 : ℤ)^(p-1)-1 := by
    apply (𝓒                                 _ _).mp
    push_cast
    rw [𝓮                            h2,sub_self]
  have he := congrArg (𝒜               (Eis ℤ)) (𝓪                   hd)
  simp only [map_mul,map_sub,map_pow,map_one,𝒦                  ,𝒶               ,𝒻             ] at he
  apply intEis_cancel p hp.ne_zero
  dsimp only
  linear_combination (finiteLogLift_neg_one p hp ho (R := Eis ℤ)) + 2*he

lemma eis_log_table (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := Eis (ZMod p)
    let w := cubeRoot (ZMod p)
    let c := jacobiSym (p : ℤ) 3
    let d := (-3 : ℤ)^((p-1)/2)
    let g := (1-c*d)/(p : ℤ)
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    finiteLogLift p (1 : R)=0 ∧ finiteLogLift p (-1 : R) = -2*(q : R) ∧
      finiteLogLift p w = (g : R)*(1-w^p) ∧ finiteLogLift p (w^2) = (g : R)*(1-(w^2)^p) ∧
      finiteLogLift p (-w)=0 ∧ finiteLogLift p (-(w^2))=0 := by
  dsimp only
  let w := cubeRoot ℤ
  let f := mapEis (𝒜               (ZMod p))
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  have hm := prime_mod_three p hp h3
  have hw : w^2+w+1=0 := cubeRoot_rel ℤ
  have hw' : (w^2)^2+w^2+1=0 := by linear_combination hw + w*(cube_pow w hw)
  have h1 := finiteLogLift_one p hp ho (R := ℤ)
  have he1 := congrArg (𝒜               (Eis (ZMod p))) h1
  have hg1 := congrArg f (eisLog_root_int p h3 w hw)
  have hg2 := congrArg f (eisLog_root_int p h3 (w^2) hw')
  have hn1 := congrArg f (eisLog_neg_root_int p hp ho w hw hm)
  have hn2 := congrArg f (eisLog_neg_root_int p hp ho (w^2) hw' hm)
  have hn3 := congrArg f (eisLog_neg_one_int p h3)
  simp only [map_finiteLogLift,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_intCast,map_ofNat,
    w] at he1 hg1 hg2 hn1 hn2 hn3
  have hr : f (cubeRoot ℤ) = cubeRoot (ZMod p) := mapEis_root _
  rw [hr] at hg1 hg2 hn1 hn2
  exact ⟨he1,hn3,hg1,hg2,hn1,hn2⟩

end A181147Lift

namespace A181147Lift

open scoped BigOperators

def kappa (k : ℕ) : ℤ := if k%3=1 then 1 else if k%3=2 then -1 else 0

def rho (k : ℕ) : ℤ := if k%3=0 then 1 else if k%3=2 then -1 else 0

def triHarmonicWeight (p k : ℕ) : ℤ := (triWeight k+triWeight (p+k))*kappa k

lemma kappa_jacobi (p : ℕ) (hp : p.Prime) (h3 : 3<p) : kappa p = jacobiSym (p : ℤ) 3 := by
  rw [jacobi_three_cases p hp h3]
  rcases prime_mod_three p hp h3 with h | h <;> simp [kappa,h]

lemma triWeight_mod (k : ℕ) : triWeight k = if k%3=0 then -2 else 1 := by
  simp [triWeight,𝒰                      ]

lemma tri_harmonic_weight_twice (p k : ℕ) (hp : p%3=1 ∨ p%3=2) :
    2*triHarmonicWeight p k = kappa p*(2-rho k-rho (2*k))+kappa k := by
  rcases hp with hp | hp <;> have hk := 𝓅          k (by decide : 0 < (3 : ℕ)) <;>
    interval_cases h : k%3 <;>
    norm_num [triHarmonicWeight,kappa,rho,triWeight_mod,𝓙          ,𝓃          ,hp,h]

lemma tri_harmonic_weight_sub (p k : ℕ) (hk : k≤p) (hp : p%3=1 ∨ p%3=2) :
    triWeight k * kappa (p-k) = triHarmonicWeight p k-2*kappa p := by
  have hm : (p-k)%3 = (p%3+3-k%3)%3 := by omega
  rcases hp with hp | hp <;> have hk' := 𝓅          k (by decide : 0 < (3 : ℕ)) <;>
    interval_cases h : k%3 <;>
    norm_num [triHarmonicWeight,kappa,triWeight_mod,𝓙          ,hp,h,hm]

lemma cube_pow_re (R : Type*) [CommRing R] (k : ℕ) :
    ((cubeRoot R)^k).re = (rho k : R) := by
  rw [pow_eq_pow_mod k (cube_pow _ (cubeRoot_rel R))]
  have hk := 𝓅          k (by decide : 0 < (3 : ℕ))
  interval_cases h : k%3 <;>
    norm_num [rho,h,pow_two,cubeRoot,QuadraticAlgebra.re_one]

lemma cube_pow_im (R : Type*) [CommRing R] (k : ℕ) :
    ((cubeRoot R)^k).im = (kappa k : R) := by
  rw [pow_eq_pow_mod k (cube_pow _ (cubeRoot_rel R))]
  have hk := 𝓅          k (by decide : 0 < (3 : ℕ))
  interval_cases h : k%3 <;>
    norm_num [kappa,h,pow_two,cubeRoot,QuadraticAlgebra.im_one]

lemma finiteLog_eis_re (p : ℕ) [Fact p.Prime] (s : ZMod p) (x : Eis (ZMod p)) :
    (finiteLogLift p (x*algebraMap (ZMod p) (Eis (ZMod p)) s)).re =
      ∑ k ∈ 𝒞          1 p, (x^k).re*((k : ZMod p)⁻¹*s^k) := by
  rw [finiteLog_over]
  change (QuadraticAlgebra.reₗ (-1) (-1) (∑ k ∈ 𝒞          1 p,
    algebraMap (ZMod p) (Eis (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (Eis (ZMod p)) s)^k)) = _
  rw [map_sum]
  apply 𝒢                rfl
  intro k hk
  change (algebraMap (ZMod p) (Eis (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (Eis (ZMod p)) s)^k).re = _
  simp [mul_pow,← map_pow]
  ring

lemma finiteLog_eis_im (p : ℕ) [Fact p.Prime] (s : ZMod p) (x : Eis (ZMod p)) :
    (finiteLogLift p (x*algebraMap (ZMod p) (Eis (ZMod p)) s)).im =
      ∑ k ∈ 𝒞          1 p, (x^k).im*((k : ZMod p)⁻¹*s^k) := by
  rw [finiteLog_over]
  change (QuadraticAlgebra.imₗ (-1) (-1) (∑ k ∈ 𝒞          1 p,
    algebraMap (ZMod p) (Eis (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (Eis (ZMod p)) s)^k)) = _
  rw [map_sum]
  apply 𝒢                rfl
  intro k hk
  change (algebraMap (ZMod p) (Eis (ZMod p)) ((k : ZMod p)⁻¹)*
      (x*algebraMap (ZMod p) (Eis (ZMod p)) s)^k).im = _
  simp [mul_pow,← map_pow]
  ring

def harmonicTri (p : ℕ) (s : ZMod p) : ZMod p :=
  ∑ k ∈ 𝒞          1 p, (triHarmonicWeight p k : ZMod p)*((k : ZMod p)⁻¹*s^k)

lemma harmonicTri_transform (p : ℕ) [Fact p.Prime] (h3 : 3<p) (s : ZMod p) :
    let x := algebraMap (ZMod p) (Eis (ZMod p)) s
    let w := cubeRoot (ZMod p)
    let f := fun z : Eis (ZMod p) => finiteLogLift p z
    2*harmonicTri p s = (kappa p : ZMod p)*(2*(f x).re-(f (w*x)).re-(f (w^2*x)).re)+(f (w*x)).im := by
  dsimp only
  have h1 := finiteLog_eis_re p s 1
  rw [one_mul] at h1
  rw [h1]
  rw [finiteLog_eis_re,finiteLog_eis_re,finiteLog_eis_im]
  simp only [one_pow,QuadraticAlgebra.re_one,one_mul,← pow_mul,cube_pow_re,cube_pow_im]
  unfold harmonicTri
  simp only [𝒲             ,← 𝓂                     ,← 𝓑                     ]
  apply 𝒢                rfl
  intro k hk
  have hp := prime_mod_three p (Fact.out (p := p.Prime)) h3
  have h := congrArg (𝒜               (ZMod p)) (tri_harmonic_weight_twice p k hp)
  simp only [map_mul,map_add,map_sub,𝒦                  ,𝒻             ] at h
  linear_combination ((k : ZMod p)⁻¹*s^k)*h

lemma two_ne_zmod (p : ℕ) (h3 : 3<p) : (2 : ZMod p) ≠ 0 := by
  rw [← 𝓜             ,Ne,𝒱                       ,𝒰                      ,𝒹                (by omega : 2<p)]
  decide

lemma harmonicTri_one (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    harmonicTri p 1 = (kappa p : ZMod p)*((((3 : ℤ)^(p-1)-1)/(p : ℤ) : ℤ) : ZMod p) := by
  have h := harmonicTri_transform p h3 1
  have hl := eis_log_table p h3
  rcases hl with ⟨hl1,_,hlw,hlw2,_,_⟩
  dsimp only at h hlw hlw2
  simp only [map_one,mul_one,hl1,hlw,hlw2,QuadraticAlgebra.re_zero] at h
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,zero_mul,mul_zero,add_zero,
    zero_sub,← pow_mul,cube_pow_re,cube_pow_im] at h
  have hg := (cyclotomic_quotients p h3).2.2
  apply mul_left_cancel₀ (two_ne_zmod p h3)
  have hp := prime_mod_three p (Fact.out (p := p.Prime)) h3
  rcases hp with hp | hp
  · norm_num [rho,kappa,hp,𝓃          ] at h
    simp only [kappa,hp,if_true,𝒿           ,one_mul]
    linear_combination h - 2*hg
  · norm_num [rho,kappa,hp,𝓃          ] at h
    simp only [kappa,hp,show (2 : ℕ) ≠ 1 by decide,if_false,if_true,𝓆           ,𝒿           ]
    linear_combination h + 2*hg

lemma harmonicTri_neg_one (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    harmonicTri p (-1) = -2*(kappa p : ZMod p)*((((2 : ℤ)^(p-1)-1)/(p : ℤ) : ℤ) : ZMod p) := by
  have h := harmonicTri_transform p h3 (-1)
  have hl := eis_log_table p h3
  rcases hl with ⟨_,hl1,_,_,hlw,hlw2⟩
  dsimp only at h hl1
  simp only [map_neg,map_one,mul_neg_one,hl1,hlw,hlw2,QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] at h
  have hcast : ((-2 * (↑(((2 : ℤ)^(p-1)-1)/(p : ℤ)) : Eis (ZMod p))).re) =
      -2 * (↑(((2 : ℤ)^(p-1)-1)/(p : ℤ)) : ZMod p) := by
    rw [show (-2 : Eis (ZMod p)) = ((-2 : ℤ) : Eis (ZMod p)) by norm_num,
      ← 𝒸           ,QuadraticAlgebra.re_intCast,𝒸           ]
    norm_num
  rw [hcast] at h
  apply mul_left_cancel₀ (two_ne_zmod p h3)
  linear_combination h

end A181147Lift

namespace A181147Lift

open scoped BigOperators
open Polynomial

def triInv : PowerSeries ℤ := PowerSeries.mk fun n => kappa (n+1)

@[simp] lemma coeff_triInv (n : ℕ) : PowerSeries.coeff n triInv = kappa (n+1) := by
  simp [triInv]

lemma kappa_three_sum (n : ℕ) : kappa (n+3)+kappa (n+2)+kappa (n+1)=0 := by
  have hn := 𝓅          n (by decide : 0 < (3 : ℕ))
  interval_cases h : n%3 <;> norm_num [kappa,𝓙          ,h]

lemma triInv_mul : tri (PowerSeries.X : PowerSeries ℤ)*triInv=1 := by
  open PowerSeries in
  ext n
  simp only [tri,add_mul,one_mul,map_add,pow_two,mul_assoc,coeff_triInv]
  rcases n with _ | _ | n
  · simp [kappa]
  · simp [kappa,coeff_succ_X_mul,PowerSeries.coeff_one]
  · rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_X_mul,PowerSeries.coeff_one,if_neg (by omega)]
    simp only [coeff_triInv]
    exact kappa_three_sum n

lemma tri_pow_pred_coeff (p k : ℕ) (hp : 0<p) :
    (tri (𝒬            : ℤ[X])^(p-1)).coeff k =
      ∑ j ∈ 𝒯            (k+1), (tri (𝒬            : ℤ[X])^p).coeff j * kappa (k+1-j) := by
  let x : PowerSeries ℤ := PowerSeries.X
  have H : tri x^(p-1) = tri x^p*triInv := by
    have H' : tri x^p = tri x^(p-1)*tri x := by
      rw [← pow_succ, show p-1+1=p by omega]
    rw [H',mul_assoc,triInv_mul,mul_one]
  have he (n : ℕ) : ((tri (𝒬            : ℤ[X])^n : ℤ[X]) : PowerSeries ℤ) = tri x^n := by
    simp [tri,x]
  have he' := congrArg (PowerSeries.coeff k (R := ℤ)) H
  rw [← he,← he,𝒷                   , PowerSeries.coeff_mul,
    𝒩                                               ] at he'
  simp only [𝒷                   ,coeff_triInv] at he'
  rw [he']
  apply 𝒢                rfl
  intro j hj
  have hm := 𝒳.mp                hj
  rw [show k-j+1=k+1-j by omega]

lemma tri_lift_coeff_exact (p n : ℕ) (hn0 : n ≠ 0) (hn1 : n ≠ p) (hn2 : n ≠ p*2)
    (D : ℤ[X]) (hD : tri (𝒬            : ℤ[X])^p-tri (𝒬           ^p)=𝓔            (p : ℤ)*D) :
    (tri (𝒬            : ℤ[X])^p).coeff n = (p : ℤ)*D.coeff n := by
  have h := congrArg (fun x : ℤ[X] => x.coeff n) hD
  simp only [𝔐                   ,𝔓                     ] at h
  have h0 : (tri ((𝒬            : ℤ[X])^p)).coeff n = 0 := by
    simp [tri,← pow_mul, 𝓰                     ,𝔑                   ,hn0,hn1,hn2]
  simpa [h0] using h

lemma tri_const (p : ℕ) : (tri (𝒬            : ℤ[X])^p).coeff 0=1 := by
  change 𝔏                        (tri (𝒬            : ℤ[X])^p)=1
  rw [map_pow]
  simp [tri,𝓰                     ]

lemma tri_pred_exact (p : ℕ) (hp : 0<p) (D : ℤ[X])
    (hD : tri (𝒬            : ℤ[X])^p-tri (𝒬           ^p)=𝓔            (p : ℤ)*D) :
    (tri (𝒬            : ℤ[X])^(p-1)).coeff (p-1) =
      kappa p + (p : ℤ)*∑ k ∈ 𝒞          1 p, D.coeff k*kappa (p-k) := by
  rw [tri_pow_pred_coeff _ _ hp,show p-1+1=p by omega,𝒽                           _ hp]
  simp only [𝔄           ,tri_const,one_mul]
  rw [𝒲             ]
  congr 1
  apply 𝒢                rfl
  intro k hk
  have hm := 𝒥.mp              hk
  rw [tri_lift_coeff_exact p k (by omega) (by omega) (by omega) D hD,mul_assoc]

lemma harmonic_plain_one (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (∑ k ∈ 𝒞          1 p, (k : ZMod p)⁻¹)=0 := by
  have hp := Fact.out (p := p.Prime)
  have h := congrArg (𝒜               (ZMod p)) (finiteLogLift_one p hp (hp.odd_of_ne_two (by omega)) (R := ℤ))
  simp only [map_finiteLogLift,map_one,map_zero,finiteLogLift_cast,one_pow,one_div] at h
  exact h

lemma tri_pred_sum_mod (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X])
    (hD : tri (𝒬            : ℤ[X])^p-tri (𝒬           ^p)=𝓔            (p : ℤ)*D) :
    ((∑ k ∈ 𝒞          1 p, D.coeff k*kappa (p-k) : ℤ) : ZMod p) = harmonicTri p 1 := by
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  push_cast
  have he : (∑ k ∈ 𝒞          1 p, (D.coeff k : ZMod p)*(kappa (p-k) : ZMod p)) =
      ∑ k ∈ 𝒞          1 p, ((triHarmonicWeight p k : ZMod p)-2*(kappa p : ZMod p))*(k : ZMod p)⁻¹ := by
    apply 𝒢                rfl
    intro k hk
    have hm := 𝒥.mp              hk
    rw [tri_lift_coeff_low p h3 ho D hD k (by omega) hm.2]
    have h := congrArg (𝒜               (ZMod p)) (tri_harmonic_weight_sub p k hm.2.le (prime_mod_three p hp h3))
    simp only [map_mul,map_sub,𝒦                  ,𝒻             ] at h
    linear_combination ((k : ZMod p)⁻¹)*h
  rw [he]
  simp only [sub_mul,𝓂                     ,mul_assoc,← 𝒲             ,harmonic_plain_one p h3,
    mul_zero,sub_zero,harmonicTri,one_pow,mul_one]

lemma lift_p_mul (p : ℕ) (a b : ℤ) (h : (a : ZMod p)=(b : ZMod p)) :
    (((p : ℤ)*a : ℤ) : ZMod (p^2))=(((p : ℤ)*b : ℤ) : ZMod (p^2)) := by
  have he := ((𝓚                           a b p).mp h).mul_left' (c := (p : ℤ))
  exact (𝓚                           _ _ _).mpr (by simpa [pow_two] using he)

lemma tri_pred_mod_square (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    ((tri (𝒬            : ℤ[X])^(p-1)).coeff (p-1) : ZMod (p^2)) =
      (jacobiSym (p : ℤ) 3 : ZMod (p^2))*(3 : ZMod (p^2))^(p-1) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨D,hD⟩ := tri_lift_exists p
  rw [tri_pred_exact p hp.pos D hD,𝓥           ]
  let q := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
  have H := tri_pred_sum_mod p h3 D hD
  rw [harmonicTri_one p h3,← 𝒸           ] at H
  have HM := lift_p_mul p _ _ H
  rw [HM,show (p : ℤ)*(kappa p*q)=kappa p*((p : ℤ)*q) by ring,
    (cyclotomic_quotients p h3).2.1, kappa_jacobi p hp h3]
  push_cast
  ring

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

lemma coeff_tri_middle (n : ℕ) :
    (tri (X : ℤ[X])^n).coeff n =
      ((∑ j ∈ 𝒯            (n/2+1), n.choose (2*j)*(2*j).choose j : ℕ) : ℤ) := by
  have ht : tri (X : ℤ[X]) = (X+1).comp (X^2) + X := by simp [tri]; ring
  rw [ht, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_mul_natCast]
  have he (k : ℕ) (hk : k ∈ 𝒯            (n+1)) :
      ((((X+1 : ℤ[X]).comp (X^2))^k * X^(n-k)).coeff n) =
        if 2 ∣ k then (((X+1 : ℤ[X])^k).coeff (k/2)) else 0 := by
    have hl := 𝒳.mp                hk
    rw [coeff_mul_X_pow',if_pos (Nat.sub_le _ _),show n-(n-k)=k by omega]
    rw [← pow_comp, ← expand_eq_comp_X_pow, coeff_expand (by decide : 0 < 2)]
  have hrw :
      (∑ k ∈ 𝒯            (n+1), ((((X+1 : ℤ[X]).comp (X^2))^k * X^(n-k)).coeff n) * (n.choose k : ℤ)) =
        ∑ k ∈ 𝒯            (n+1), (if 2 ∣ k then (k.choose (k/2) : ℤ) else 0) * (n.choose k : ℤ) := by
    apply 𝒢                rfl
    intro k hk
    rw [he k hk,coeff_X_add_one_pow]
  rw [hrw]
  push_cast
  have hfilter :
      (∑ k ∈ 𝒯            (n+1), (if 2 ∣ k then (k.choose (k/2) : ℤ) else 0) * (n.choose k : ℤ)) =
        ∑ k ∈ (𝒯            (n+1)).filter (fun k => 2 ∣ k), (k.choose (k/2) : ℤ)*(n.choose k : ℤ) := by
    rw [𝔘                ]
    apply 𝒢                rfl
    intro k hk
    split_ifs <;> simp
  rw [hfilter]
  apply 𝔚              (fun k _ => k/2)
  · intro k hk
    have hl := 𝒳.mp                (𝓐.mp                 hk).1
    exact 𝒳.mpr                (by omega)
  · intro k hk l hl h
    have h1 := (𝓐.mp                 hk).2
    have h2 := (𝓐.mp                 hl).2
    omega
  · intro j hj
    have h := 𝒳.mp                hj
    exact ⟨2*j,𝓐.mpr                 ⟨𝒳.mpr                (by omega),dvd_mul_right _ _⟩,by omega⟩
  · intro k hk
    have h := (𝓐.mp                 hk).2
    rw [show 2*(k/2)=k by omega,mul_comm]

def triDeviation (p : ℕ) (D : ℤ[X]) (s : ℤ) : ℤ :=
  ∑ k ∈ 𝒞          1 p, s^k*D.coeff (p+k)*kappa k

lemma triDeviation_mod (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X]) (s : ℤ)
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) :
    (triDeviation p D s : ZMod p) = harmonicTri p (s : ZMod p) := by
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  unfold triDeviation harmonicTri
  push_cast
  apply 𝒢                rfl
  intro k hk
  have hm := 𝒥.mp              hk
  rw [tri_lift_coeff_high p h3 ho D hD k (by omega) hm.2]
  simp only [triHarmonicWeight,𝒸           ,𝓥           ]
  ring

lemma triDeviation_square (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) :
    let q (v : ℤ) := (v^(p-1)-1)/(p : ℤ)
    ((↑((p : ℤ)*triDeviation p D 1) : ZMod (p^2)) = ↑((p : ℤ)*(kappa p*q 3))) ∧
    ((↑((p : ℤ)*triDeviation p D (-1)) : ZMod (p^2)) = ↑((p : ℤ)*(-2*kappa p*q 2))) := by
  dsimp only
  refine ⟨lift_p_mul p _ _ ?_,lift_p_mul p _ _ ?_⟩
  · simpa only [triDeviation_mod p h3 D 1 hD,𝒿           ,𝒸           ] using harmonicTri_one p h3
  · simpa only [triDeviation_mod p h3 D (-1) hD,𝓆           ,𝒿           ,𝒸           ,𝒻             ]
      using harmonicTri_neg_one p h3

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

abbrev chebC (R : Type*) [CommRing R] (n : ℕ) := 𝓽                      R (n : ℤ)
abbrev chebS (R : Type*) [CommRing R] (n : ℤ) := 𝓖                      R n

lemma chebC_eval_pair {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    (chebC R n).eval (a+b)=a^n+b^n := by
  have h (n : ℕ) : (chebC R n).eval (a+b)=a^n+b^n ∧
      (chebC R (n+1)).eval (a+b)=a^(n+1)+b^(n+1) := by
    induction n with
    | zero => simp [chebC,𝓌                          ,𝓎                         ]; ring
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : chebC R (n+1+1) = X*chebC R (n+1)-chebC R n := by
        simp only [chebC,𝓍            ]
        rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact 𝓉                              R (n : ℤ)
      rw [hn,eval_sub,eval_mul,eval_X,ih.2,ih.1,pow_succ a (n+1),pow_succ b (n+1)]
      rw [pow_succ a n,pow_succ b n]
      linear_combination (a^n+b^n)*hab
  exact (h n).1

lemma chebC_deriv {R : Type*} [CommRing R] (n : ℕ) :
    derivative (chebC R n)= C (n : R)*chebS R ((n : ℤ)-1) := by
  have h (n : ℕ) : derivative (chebC R n)= C (n : R)*chebS R ((n : ℤ)-1) ∧
      derivative (chebC R (n+1))= C (↑(n+1) : R)*chebS R ((↑(n+1) : ℤ)-1) := by
    induction n with
    | zero => simp [chebC,𝓌                          ,𝓎                         ,
        𝒵                          , derivative_ofNat]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : chebC R (n+1+1) = X*chebC R (n+1)-chebC R n := by
        simp only [chebC,𝓍            ]
        rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact 𝓉                              R (n : ℤ)
      rw [hn,derivative_sub,derivative_mul,derivative_X,one_mul,ih.1,ih.2]
      have hC : chebC R (n+1)=chebS R ((n:ℤ)+1)-chebS R ((n:ℤ)-1) := by
        have hs := 𝓈                              R (n:ℤ)
        have ht := 𝓼                                       R ((n:ℤ)+1)
        simp only [add_sub_cancel_right] at ht
        change chebC R (n+1)=_
        simp only [chebC,𝓶           ,𝓵           ]
        linear_combination ht + hs
      rw [hC]
      push_cast
      simp only [add_sub_cancel_right,show (n:ℤ)+1+1-1=(n:ℤ)+1 by ring,map_add,map_one]
      linear_combination (C (n : R)+1)*(𝓈                              R (n:ℤ)).symm
  exact (h n).1

def chebKernel {R : Type*} [CommRing R] (n : ℕ) (a : R) : R[X] :=
  ∑ j ∈ 𝒯            n, C (a^(n-j))*chebS R (j : ℤ)

lemma chebKernel_succ {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    chebKernel (n+1) a = C a*(chebKernel n a+chebS R (n:ℤ)) := by
  unfold chebKernel
  rw [𝓓                    ,mul_add,𝒲             ,show n+1-n=1 by omega,pow_one]
  congr 1
  apply 𝒢                rfl
  intro j hj
  have hm := 𝒳.mp                hj
  rw [show n+1-j=(n-j)+1 by omega,pow_succ',map_mul,mul_assoc]

lemma chebKernel_telescopes {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    (X-C (a+b))*chebKernel n a = C a*chebS R (n:ℤ)-chebS R ((n:ℤ)-1)-C (a^(n+1)) := by
  induction n with
  | zero => simp [chebKernel,𝒵                          ,𝓻                             ]
  | succ n ih =>
    rw [chebKernel_succ,show (X-C (a+b))*(C a*(chebKernel n a+chebS R (n:ℤ))) =
      C a*((X-C (a+b))*chebKernel n a + (X-C (a+b))*chebS R (n:ℤ)) by ring,
      ih,𝓍            ,add_sub_cancel_right]
    simp only [pow_succ,map_mul,map_add]
    have he : C a*C b=(1 : R[X]) := by rw [← map_mul,hab,map_one]
    have hs := 𝓈                              R (n:ℤ)
    linear_combination -C a*hs-chebS R (n:ℤ)*he

noncomputable def chebLog {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (a : R) : R[X] :=
  ∑ j ∈ 𝒯            (p-1), C (a^(p-1-j)*algebraMap (ZMod p) R ((↑(j+1) : ZMod p)⁻¹))*chebC R (j+1)

lemma derivative_chebLog {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] (a : R) :
    derivative (chebLog (p := p) a)=chebKernel (p-1) a := by
  unfold chebLog chebKernel
  rw [map_sum]
  apply 𝒢                rfl
  intro j hj
  have hm := 𝒳.mp                hj
  have h0 : (↑(j+1) : ZMod p)≠0 := by
    rw [Ne,𝒱                       ,𝒰                      ,𝒹                (by omega : j+1<p)]
    omega
  have hInv : algebraMap (ZMod p) R ((↑(j+1) : ZMod p)⁻¹)*(↑(j+1) : R)=1 := by
    rw [← map_natCast (algebraMap (ZMod p) R) (j+1),← map_mul,inv_mul_cancel₀ h0,map_one]
  rw [derivative_C_mul,chebC_deriv,show (↑(j+1) : ℤ)-1=(j:ℤ) by omega,
    ← mul_assoc,← map_mul,mul_assoc,hInv,mul_one]

lemma chebKernel_pair {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) (chi : R)
    (hchi : a^(n+1)-b^(n+1)=chi*(a-b)) :
    (X-C (a+b))*(chebKernel n a-chebKernel n b) = C (a-b)*(chebS R (n:ℤ)-C chi) := by
  have ha := chebKernel_telescopes a b hab n
  have hb := chebKernel_telescopes b a (by rwa [mul_comm]) n
  rw [add_comm b a] at hb
  have hh := congrArg (C : R →+* R[X]) hchi
  simp only [map_sub,map_mul] at hh ⊢
  linear_combination ha-hb-hh

lemma chebLog_eval_pair {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (a b u v : R) (hab : a*b=1) (huv : u*v=1) :
    (chebLog (p := p) a).eval (u+v)=a^p*(finiteLogLift p (b*u)+finiteLogLift p (b*v)) := by
  unfold chebLog
  rw [eval_finsetSum,mul_add,finiteLog_over,finiteLog_over]
  simp only [𝔜                          ,𝒲             ,← 𝓑                     ,eval_mul,eval_C,
    chebC_eval_pair u v huv,Nat.add_comm 1]
  apply 𝒢                rfl
  intro j hj
  have hm := 𝒳.mp                hj
  have ha : a^p*b^(j+1) = a^(p-1-j) := by
    calc
      a^p*b^(j+1) = (a^(p-1-j)*a^(j+1))*b^(j+1) := by
        rw [← pow_add,show p-1-j+(j+1)=p by omega]
      _ = _ := by rw [mul_assoc,← mul_pow,hab,one_pow,mul_one]
  simp only [mul_pow]
  linear_combination -(algebraMap (ZMod p) R ((↑(j+1) : ZMod p)⁻¹)*(u^(j+1)+v^(j+1)))*ha

def qPrimitive (p : ℕ) [Fact p.Prime] : (Eis (ZMod p))[X] :=
  let w := cubeRoot (ZMod p)
  2*(chebLog (p := p) w-chebLog (p := p) (w^2)) +
    (chebLog (p := p) (-w)-chebLog (p := p) (-(w^2)))

lemma cube_pair_pow_diff {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0)
    (p : ℕ) (hm : p%3=1 ∨ p%3=2) :
    w^p-(w^2)^p=(kappa p : R)*(w-w^2) := by
  have h3 := cube_pow w hw
  rw [← pow_mul,pow_eq_pow_mod p h3,pow_eq_pow_mod (2*p) h3]
  rcases hm with hm | hm <;> norm_num [kappa,𝓃          ,hm]

lemma qPrimitive_derivative (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := Eis (ZMod p)
    let w := cubeRoot (ZMod p)
    (X^2-1)*derivative (qPrimitive p)=C (w-w^2)*(X-3)*(chebS R (↑(p-1) : ℤ)-C (kappa p : R)) := by
  dsimp only
  let R := Eis (ZMod p)
  let w := cubeRoot (ZMod p)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hw : w^2+w+1=0 := cubeRoot_rel _
  have hb : w*w^2=1 := by linear_combination (cube_pow w hw)
  have hm := prime_mod_three p hp h3
  have hf := cube_pair_pow_diff w hw p hm
  have hn : (-w)^p-(-(w^2))^p=(kappa p : R)*(-w-(-(w^2))) := by
    rw [ho.neg_pow,ho.neg_pow]
    linear_combination -hf
  have hpos := chebKernel_pair w (w^2) hb (p-1) (kappa p : R)
    (by rw [show p-1+1=p by omega]; exact hf)
  have hneg := chebKernel_pair (-w) (-(w^2)) (by rw [neg_mul_neg,hb]) (p-1) (kappa p : R)
    (by rw [show p-1+1=p by omega]; exact hn)
  have hs : w+w^2=(-1 : R) := by linear_combination hw
  have hs' : -w+(-(w^2))=(1 : R) := by linear_combination -hw
  rw [hs,map_neg,map_one,sub_neg_eq_add] at hpos
  rw [hs',map_one,show -w-(-(w^2)) = -(w-w^2) by ring,map_neg] at hneg
  change (X^2-1)*derivative (2*(chebLog (p := p) w-chebLog (p := p) (w^2)) +
    (chebLog (p := p) (-w)-chebLog (p := p) (-(w^2))))=_
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_ofNat,zero_mul,zero_add,derivative_chebLog]
  linear_combination 2*(X-1)*hpos + (X+1)*hneg

lemma qPrimitive_endpoints (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := Eis (ZMod p)
    let w := cubeRoot (ZMod p)
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    (qPrimitive p).eval 2 - (qPrimitive p).eval (-1) = -2*(q : R)*(kappa p : R)*(w-w^2) := by
  dsimp only
  let R := Eis (ZMod p)
  let w := cubeRoot (ZMod p)
  let f := fun z : R => finiteLogLift p z
  let g : R := ↑((1-jacobiSym (p : ℤ) 3*(-3 : ℤ)^((p-1)/2))/(p : ℤ))
  let q : R := ↑(((2 : ℤ)^(p-1)-1)/(p : ℤ))
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hw : w^2+w+1=0 := cubeRoot_rel _
  have hb : w*w^2=1 := by linear_combination (cube_pow w hw)
  have hb' : w^2*w=1 := by rwa [mul_comm]
  have hc : w^2*w^2=w := by linear_combination w*(cube_pow w hw)
  have hs : w+w^2=(-1 : R) := by linear_combination hw
  have h2 (a b : R) (hab : a*b=1) :
      (chebLog (p := p) a).eval 2=a^p*(f b+f b) := by
    simpa [one_add_one_eq_two,f] using chebLog_eval_pair (p := p) a b 1 1 hab (one_mul 1)
  have h1 (a b : R) (hab : a*b=1) :
      (chebLog (p := p) a).eval (-1)=a^p*(f (b*w)+f (b*w^2)) := by
    simpa only [hs,f] using chebLog_eval_pair (p := p) a b w (w^2) hab hb
  have hn : (-w)*(-(w^2))=1 := by rw [neg_mul_neg,hb]
  have hn' : (-(w^2))*(-w)=1 := by rwa [mul_comm]
  have hn1 : (-(w^2))*w = -1 := by linear_combination -hb'
  have hn2 : (-(w^2))*(w^2) = -w := by linear_combination -hc
  have hn3 : (-w)*w = -(w^2) := by ring
  have hn4 : (-w)*(w^2) = -1 := by linear_combination -hb
  have hw2 : w*w=w^2 := by ring
  obtain ⟨hl1,hln1,hlw,hlw2,hlnw,hlnw2⟩ := eis_log_table p h3
  change f 1=0 at hl1
  change f (-1)=-2*q at hln1
  change f w=g*(1-w^p) at hlw
  change f (w^2)=g*(1-(w^2)^p) at hlw2
  change f (-w)=0 at hlnw
  change f (-(w^2))=0 at hlnw2
  change (qPrimitive p).eval 2 - (qPrimitive p).eval (-1) = -2*q*(kappa p : R)*(w-w^2)
  unfold qPrimitive
  change (2*(chebLog (p := p) w-chebLog (p := p) (w^2)) + (chebLog (p := p) (-w)-chebLog (p := p) (-(w^2)))).eval 2 -
    (2*(chebLog (p := p) w-chebLog (p := p) (w^2)) + (chebLog (p := p) (-w)-chebLog (p := p) (-(w^2)))).eval (-1) = _
  simp only [eval_add,eval_sub,eval_mul,eval_ofNat,h2 _ _ hb,h2 _ _ hb',h2 _ _ hn,h2 _ _ hn',
    h1 _ _ hb,h1 _ _ hb',h1 _ _ hn,h1 _ _ hn',hb,hb',hc,hn1,hn2,hn3,hn4,hw2,
    hl1,hln1,hlw,hlw2,hlnw,hlnw2,ho.neg_pow]
  have ha : (w^p)^2=(w^2)^p := by rw [← pow_mul, mul_comm p 2, pow_mul]
  have ha' : ((w^2)^p)^2=w^p := by rw [← pow_mul,mul_comm p 2,pow_mul,show (w^2)^2=w by linear_combination w*(cube_pow w hw)]
  have hf := cube_pair_pow_diff w hw p (prime_mod_three p hp h3)
  linear_combination 2*g*ha - 2*g*ha' - 2*q*hf

end

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

abbrev PS (R : Type*) [CommRing R] := PowerSeries R

def chebSeries {R : Type*} [CommRing R] (z : R) : PS R :=
  PowerSeries.mk fun n => (chebS R (n : ℤ)).eval (z-1)

@[simp] lemma coeff_chebSeries {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    PowerSeries.coeff n (chebSeries z) = (chebS R (n : ℤ)).eval (z-1) := by
  simp [chebSeries]

lemma chebSeries_inverse {R : Type*} [CommRing R] (z : R) :
    (tri (PowerSeries.X : PS R)-PowerSeries.C z*PowerSeries.X)*chebSeries z = 1 := by
  have he : tri (PowerSeries.X : PS R)-PowerSeries.C z*PowerSeries.X =
      1-PowerSeries.C (z-1)*PowerSeries.X+PowerSeries.X^2 := by
    simp only [tri,map_sub,map_one]
    ring
  rw [he]
  ext n
  simp only [add_mul,sub_mul,one_mul,pow_two,mul_assoc,map_add,map_sub,PowerSeries.coeff_C_mul]
  rcases n with _ | _ | n
  · simp [𝒵                          ]
  · simp [𝓁                         ,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,
      𝒵                          ]
  · simp only [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,if_neg (by omega : n+1+1 ≠ 0),coeff_chebSeries]
    have h := congrArg (fun f : R[X] => f.eval (z-1)) (𝒾                              R (n : ℤ))
    push_cast
    simp only [eval_sub,eval_mul,eval_X] at h
    rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring,h]
    ring

lemma coeff_series_mul_X_pow {R : Type*} [CommRing R] (f : PS R) (n k : ℕ) (hk : k≤n) :
    PowerSeries.coeff n (f*(PowerSeries.X : PS R)^k)=PowerSeries.coeff (n-k) f := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨n,rfl⟩ : ∃ t, n=t+1 := ⟨n-1, by omega⟩
    rw [pow_succ,← mul_assoc,mul_comm _ (PowerSeries.X : PS R),PowerSeries.coeff_succ_X_mul,
      ih _ (by omega),show n+1-(k+1)=n-k by omega]

lemma coeff_series_mul_X_pow_low {R : Type*} [CommRing R] (f : PS R) (n k : ℕ) (hk : n<k) :
    PowerSeries.coeff n (f*(PowerSeries.X : PS R)^k)=0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
    rw [pow_succ,← mul_assoc,mul_comm _ (PowerSeries.X : PS R),PowerSeries.coeff_zero_X_mul]
  | succ n ih =>
    obtain ⟨k,rfl⟩ : ∃ t, k=t+1 := ⟨k-1, by omega⟩
    rw [pow_succ,← mul_assoc,mul_comm _ (PowerSeries.X : PS R),PowerSeries.coeff_succ_X_mul]
    exact ih _ (by omega)

lemma trinomial_kernel {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (z : R) :
    (∑ j ∈ 𝒯            p, (tri (X : R[X])^j).coeff j * z^(p-1-j)) =
      ∑ j ∈ 𝒯            p, (tri (X : R[X])^p).coeff j * (chebS R ((p-1-j : ℕ) : ℤ)).eval (z-1) := by
  let x : PS R := PowerSeries.X
  let f := tri x
  let y := PowerSeries.C z*x
  let g := chebSeries z
  have hInv : (f-y)*g=1 := chebSeries_inverse z
  have h := geom_sum₂_mul f y p
  have he : (∑ j ∈ 𝒯            p, f^j*y^(p-1-j)) = f^p*g-y^p*g := by
    linear_combination -(∑ j ∈ 𝒯            p, f^j*y^(p-1-j))*hInv + g*h
  have hf (n : ℕ) : (((tri (X : R[X]))^n : R[X]) : PS R) = f^n := by
    simp [f,x,tri]
  have he' := congrArg (PowerSeries.coeff (p-1) (R := R)) he
  simp only [map_sum,map_sub] at he'
  have hm (j : ℕ) (hj : j ∈ 𝒯            p) :
      PowerSeries.coeff (p-1) (f^j*y^(p-1-j)) = (tri (X : R[X])^j).coeff j * z^(p-1-j) := by
    have hl := 𝒳.mp                hj
    dsimp only [y]
    rw [mul_pow,← map_pow,show f^j*(PowerSeries.C (z^(p-1-j))*x^(p-1-j))=
      PowerSeries.C (z^(p-1-j))*(f^j*x^(p-1-j)) by ring,PowerSeries.coeff_C_mul]
    change z^(p-1-j)*PowerSeries.coeff (p-1) (f^j*(PowerSeries.X : PS R)^(p-1-j))=_
    rw [coeff_series_mul_X_pow _ _ _ (by omega),show p-1-(p-1-j)=j by omega,← hf,coeff_coe,mul_comm]
  have hz : PowerSeries.coeff (p-1) (y^p*g)=0 := by
    dsimp only [y]
    rw [mul_pow,← map_pow,show PowerSeries.C (z^p)*x^p*g=PowerSeries.C (z^p)*(g*x^p) by ring,
      PowerSeries.coeff_C_mul]
    change z^p * PowerSeries.coeff (p-1) (g*(PowerSeries.X : PS R)^p) = _
    rw [coeff_series_mul_X_pow_low _ _ _ (by omega),mul_zero]
  have hr : PowerSeries.coeff (p-1) (f^p*g) =
      ∑ j ∈ 𝒯            p, (tri (X : R[X])^p).coeff j * (chebS R ((p-1-j : ℕ) : ℤ)).eval (z-1) := by
    rw [PowerSeries.coeff_mul,𝒩                                               ,show (p-1).succ=p by omega]
    simp only [← hf,coeff_coe,g,coeff_chebSeries]
  rw [𝒢                rfl hm,hz,sub_zero,hr] at he'
  exact he'

lemma natDegree_tri {R : Type*} [CommRing R] : (tri (X : R[X])).natDegree ≤ 2 := by
  have hx := natDegree_X_le (R := R)
  have hxs : ((X : R[X])^2).natDegree ≤ 2 := (natDegree_pow_le).trans (by omega)
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (by simp) (hx.trans (by omega)))) hxs)

@[simp] lemma reflect_tri {R : Type*} [CommRing R] : (tri (X : R[X])).reflect 2 = tri X := by
  have h1 : (X : R[X]).reflect 2 = X := by
    simpa only [pow_one,revAt_le (by decide : 1 ≤ 2),show 2-1=1 by decide] using
      (reflect_monomial (R := R) 2 1)
  have h2 : ((X : R[X])^2).reflect 2 = 1 := by
    rw [reflect_monomial,revAt_le (le_refl 2),𝓬           ,pow_zero]
  simp only [tri,reflect_add,reflect_one,h1,h2]
  ring

lemma reflect_tri_pow {R : Type*} [CommRing R] (n : ℕ) : (tri (X : R[X])^n).reflect (2*n) = tri X^n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    have hn : (tri (X : R[X])^n).natDegree ≤ 2*n := natDegree_pow_le.trans (Nat.mul_comm n 2 ▸ 𝓺                   n natDegree_tri)
    rw [pow_succ, Nat.mul_succ,reflect_mul _ _ hn natDegree_tri,ih,reflect_tri]

lemma tri_pow_mirror {R : Type*} [CommRing R] (n j : ℕ) (hj : j≤2*n) :
    (tri (X : R[X])^n).coeff j = (tri (X : R[X])^n).coeff (2*n-j) := by
  conv_lhs => rw [← reflect_tri_pow (R := R) n]
  rw [coeff_reflect,revAt_le hj]

def triSum {R : Type*} [CommRing R] (p : ℕ) (z : R) : R :=
  ∑ j ∈ 𝒯            p, ((tri (X : ℤ[X])^j).coeff j : R)*z^(p-1-j)

lemma triSum_expansion {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (z : R) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) :
    triSum p z = (chebS R (↑(p-1) : ℤ)).eval (z-1) +
      (p : R)*∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : R)*(chebS R (↑(k-1) : ℤ)).eval (z-1) := by
  have hmap (n j : ℕ) : ((tri (X : ℤ[X])^n).coeff j : R)=(tri (X : R[X])^n).coeff j := by
    change (𝒜               R) ((tri (X : ℤ[X])^n).coeff j) = _
    rw [← coeff_map]
    simp [tri]
  unfold triSum
  simp_rw [hmap]
  rw [trinomial_kernel p hp z,𝒽                           _ hp,← hmap,tri_const,𝒿           ,one_mul,𝔄           ,
    𝒲             ]
  congr 1
  apply 𝔗                (fun j => p-j) (fun k => p-k)
  · intro j hj
    simp only [𝒥             ] at hj ⊢
    omega
  · intro k hk
    simp only [𝒥             ] at hk ⊢
    omega
  · intro j hj
    simp only [𝒥             ] at hj
    omega
  · intro k hk
    simp only [𝒥             ] at hk
    omega
  · intro j hj
    have hj' := 𝒥.mp              hj
    rw [show p-1-j=p-j-1 by omega,tri_pow_mirror p j (by omega),← hmap,
      tri_lift_coeff_exact p (2*p-j) (by omega) (by omega) (by omega) D hD,
      show 2*p-j=p+(p-j) by omega,𝒸           ,𝒶               ]
    ring

end
end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T)
open scoped BigOperators

noncomputable section

def shortTri {R : Type*} [CommRing R] (n : ℕ) (a : R) : R :=
  ∑ j ∈ 𝒯            n, (T j : R)*a^(n-1-j)

lemma coeff_linearGeom_mul_tri {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    PowerSeries.coeff n ((PowerSeries.X : PS R)*(linearGeom a*PowerSeries.mk (fun k => (T k:R)))) = shortTri n a := by
  cases n with
  | zero => simp [shortTri]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,mul_comm (linearGeom a),PowerSeries.coeff_mul,
      𝒩                                               ]
    simp [shortTri]

lemma qPart_eval_clear {R : Type*} [CommRing R] (x y : R) (hxy : x*y=1) (n : ℕ) :
    (1+x)*(qPart n).eval₂ (𝒜               R) (x+y+2) =
      6*(x*(1-3*x)*shortTri n (-1-3*x)+(1-3*y)*shortTri n (-1-3*y)) := by
  let A := x+y+2
  let a := -1-3*x
  let b := -1-3*y
  let f := Polynomial.eval₂RingHom (𝒜               R) A
  let c := (PowerSeries.C : R →+* PS R)
  let t := (PowerSeries.X : PS R)
  let I := PowerSeries.map f qInv.2
  let G := PowerSeries.mk (fun k => (T k : R))
  let U := 1-c a*t
  let V := 1-c b*t
  have hX : f (X : ℤ[X])=A := eval₂_X _ _
  have hG : PowerSeries.map f triSeries=G := by
    ext k
    simp only [PowerSeries.coeff_map,triSeries,PowerSeries.coeff_mk,G]
    change (C (T k : ℤ)).eval₂ (𝒜               R) A = _
    rw [eval₂_C]
    exact map_natCast (𝒜               R) (T k)
  have hD : PowerSeries.map f qDen.2 = U*V := by
    change PowerSeries.map f (1-4*Y+4*Y^2+3*(PowerSeries.C 𝒬           *Y)+3*(PowerSeries.C 𝒬           *Y)*Y)=_
    simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,PowerSeries.map_X,PowerSeries.map_C,hX]
    change 1-4*t+4*t^2+3*(c A*t)+3*(c A*t)*t=U*V
    have H := congrArg c hxy
    simp only [map_mul,map_one] at H
    simp only [U,V,A,a,b,map_add,map_sub,map_mul,map_neg,map_one,map_ofNat]
    linear_combination -9*t^2*H
  have hI : U*V*I=1 := by
    have H := congrArg (PowerSeries.map f) (congrArg Prod.snd qDen_inv)
    change (PowerSeries.map f) (qDen.2*qInv.2) = (PowerSeries.map f) 1 at H
    simpa only [map_mul,map_one,hD,I] using H
  have ha : U*linearGeom a=1 := linearGeom_inv a
  have hb : V*linearGeom b=1 := linearGeom_inv b
  have haI : V*I=linearGeom a := by linear_combination linearGeom a*hI - V*I*ha
  have hbI : U*I=linearGeom b := by linear_combination linearGeom b*hI - U*I*hb
  have hN : PowerSeries.map f qNumerator = c (60-18*A)*t+c (24-18*A)*t^2 := by
    change PowerSeries.map f (PowerSeries.C (60-18*X)*Y+PowerSeries.C (24-18*X)*Y^2) = _
    simp only [map_add,map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C,map_sub,map_ofNat,hX]
    rfl
  have hNum : c (1+x)*(c (60-18*A)*t+c (24-18*A)*t^2)=
      c 6*t*(c (x*(1-3*x))*V+c (1-3*y)*U) := by
    have H := congrArg c hxy
    simp only [map_mul,map_one] at H
    simp only [U,V,A,a,b,map_add,map_sub,map_mul,map_neg,map_one,map_ofNat]
    linear_combination t*(-18+(18+54*c x)*t)*H
  have hEq : c (1+x)*PowerSeries.map f (qNumerator*(qInv.2*triSeries)) =
      c 6*(c (x*(1-3*x))*(t*(linearGeom a*G)) + c (1-3*y)*(t*(linearGeom b*G))) := by
    simp only [map_mul,hN,hG]
    change c (1+x)*((c (60-18*A)*t+c (24-18*A)*t^2)*(I*G)) = _
    rw [← mul_assoc,hNum]
    simp only [map_mul]
    linear_combination c 6*t*G*(c x*c (1-3*x)*haI+c (1-3*y)*hbI)
  have H := congrArg (PowerSeries.coeff n (R := R)) hEq
  dsimp only [c] at H
  change PowerSeries.coeff n (PowerSeries.C (1+x)*PowerSeries.map f (qNumerator*(qInv.2*triSeries))) = _ at H
  simp only [PowerSeries.coeff_C_mul,map_add] at H
  rw [← map_add (PowerSeries.C : R →+* PS R),PowerSeries.coeff_C_mul,PowerSeries.coeff_map] at H
  change (1+x)*f (qPart n) = 6*(x*(1-3*x)*PowerSeries.coeff n (PowerSeries.X*(linearGeom a*G)) +
    (1-3*y)*PowerSeries.coeff n (PowerSeries.X*(linearGeom b*G))) at H
  rw [coeff_linearGeom_mul_tri,coeff_linearGeom_mul_tri] at H
  exact H

end
end A181147Lift

namespace A181147Lift

open Polynomial
open LaurentPolynomial (T)

noncomputable section

abbrev HS (R : Type*) [CommRing R] := HahnSeries ℤ R

abbrev hMono {R : Type*} [CommRing R] (n : ℤ) : HS R := HahnSeries.single n 1

def hMonomials (R : Type*) [CommRing R] : Multiplicative ℤ →* HS R where
  toFun n := hMono n.toAdd
  map_one' := HahnSeries.single_zero_one
  map_mul' n m := by
    change (hMono (n.toAdd+m.toAdd) : HS R) = hMono n.toAdd * hMono m.toAdd
    rw [HahnSeries.single_mul_single,mul_one]

def laurentToHahn (R : Type*) [CommRing R] : LP R →+* HS R :=
  AddMonoidAlgebra.liftNCRingHom HahnSeries.C (hMonomials R) (fun _ _ => Commute.all _ _)

lemma laurentToHahn_single {R : Type*} [CommRing R] (n : ℤ) (r : R) :
    laurentToHahn R (AddMonoidAlgebra.single n r) = HahnSeries.single n r := by
  unfold laurentToHahn
  rw [AddMonoidAlgebra.liftNCRingHom_single]
  change HahnSeries.single (0 : ℤ) r * HahnSeries.single n 1 = _
  rw [HahnSeries.single_mul_single,zero_add,mul_one]

lemma coeff_laurentToHahn {R : Type*} [CommRing R] (f : LP R) (n : ℤ) :
    (laurentToHahn R f).coeff n = f.coeff n := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add g h hg hh => simp [map_add,AddMonoidAlgebra.coeff_add,HahnSeries.coeff_add,hg,hh]
  | single k r =>
    rw [laurentToHahn_single,HahnSeries.coeff_single,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases h : k=n
    · subst k; simp
    · simp only [h,Ne.symm h,if_false]

@[simp] lemma laurentToHahn_T {R : Type*} [CommRing R] (n : ℤ) :
    laurentToHahn R (T n : LP R)=hMono n := laurentToHahn_single n 1

@[simp] lemma laurentToHahn_C {R : Type*} [CommRing R] (r : R) :
    laurentToHahn R (LaurentPolynomial.C r)=HahnSeries.C r := laurentToHahn_single 0 r

abbrev powerToHahn (R : Type*) [CommRing R] : PowerSeries R →+* HS R := HahnSeries.ofPowerSeries ℤ R

def hA (R : Type*) [CommRing R] : HS R := hMono 1+2+hMono (-1)

lemma hMono_add {R : Type*} [CommRing R] (n m : ℤ) : (hMono (n+m) : HS R)=hMono n*hMono m := by
  rw [HahnSeries.single_mul_single,mul_one]

lemma hMono_pow {R : Type*} [CommRing R] (n : ℤ) (k : ℕ) : (hMono n : HS R)^k=hMono (k*n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,𝓍            ,add_mul,one_mul,hMono_add]

lemma hA_eq {R : Type*} [CommRing R] : hA R=hMono (-1)*(1+hMono 1)^2 := by
  unfold hA
  have h : (hMono (-1) : HS R)*hMono 1=1 := by rw [← hMono_add]; norm_num
  linear_combination -(2+hMono 1)*h

lemma binMoment_hahn (n : ℕ) (g : ℤ[X]) : binMoment n g =
    ((hA ℤ)^n * g.eval₂ HahnSeries.C (hA ℤ)).coeff 0 := by
  unfold binMoment
  rw [← coeff_laurentToHahn,map_mul,map_pow,Polynomial.hom_eval₂]
  have he : (laurentToHahn ℤ).comp LaurentPolynomial.C = HahnSeries.C := by ext r; simp
  rw [he]
  simp [laurentBase,hA,map_ofNat]

lemma hA_shift {R : Type*} [CommRing R] (p : ℕ) (F : HS R) : ((hA R)^p*F).coeff 0 =
    (((1+hMono 1)^(2*p))*F).coeff (p : ℤ) := by
  rw [hA_eq,mul_pow,← pow_mul,hMono_pow,mul_neg_one, mul_assoc,HahnSeries.coeff_single_mul,one_mul,zero_sub,neg_neg]

lemma coeff_hMono_mul_power {R : Type*} [CommRing R] (F : PowerSeries R) (m : ℤ) (n : ℕ) (h : m≤n) :
    (hMono m * powerToHahn R F).coeff (n : ℤ) = PowerSeries.coeff ((n-m : ℤ).toNat) F := by
  rw [HahnSeries.coeff_single_mul,one_mul]
  have hn : 0 ≤ (n:ℤ)-m := by omega
  conv_lhs => rw [← Int.toNat_of_nonneg hn]
  exact LaurentSeries.coeff_coe_powerSeries _ _

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

lemma chebC_natDegree_le (R : Type*) [CommRing R] (n : ℕ) : (chebC R n).natDegree ≤ n := by
  have hh (n : ℕ) : (chebC R n).natDegree ≤ n ∧ (chebC R (n+1)).natDegree ≤ n+1 := by
    induction n with
    | zero => simp [chebC,𝓌                          ,𝓎                         ,natDegree_X_le]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : chebC R (n+1+1) = X*chebC R (n+1)-chebC R n := by
        simp only [chebC,𝓍            ]
        rw [show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact 𝓉                              R (n : ℤ)
      rw [hn]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · have hb := natDegree_mul_le (p := (X : R[X])) (q := chebC R (n+1))
        have hx := natDegree_X_le (R := R)
        omega
      · omega
  exact (hh n).1

lemma chebLog_natDegree_le {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (a : R) : (chebLog (p := p) a).natDegree ≤ p-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [chebLog,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,coeff_C_mul]
  apply 𝓋                 
  intro j hj
  have h := 𝒳.mp                hj
  rw [coeff_eq_zero_of_natDegree_lt (by have := chebC_natDegree_le R (j+1); omega), mul_zero]

lemma qPrimitive_natDegree_le (p : ℕ) [Fact p.Prime] : (qPrimitive p).natDegree ≤ p-1 := by
  let w := cubeRoot (ZMod p)
  change (2*(chebLog (p := p) w-chebLog (p := p) (w^2)) +
    (chebLog (p := p) (-w)-chebLog (p := p) (-(w^2)))).natDegree ≤ p-1
  have h (a b : Eis (ZMod p)) : (chebLog (p := p) a-chebLog (p := p) b).natDegree ≤ p-1 :=
    (natDegree_sub_le _ _).trans (max_le (chebLog_natDegree_le a) (chebLog_natDegree_le b))
  apply (natDegree_add_le _ _).trans
  apply max_le _ (h _ _)
  have he : (2 : (Eis (ZMod p))[X]).natDegree=0 := by simp
  exact (natDegree_mul_le.trans (by rw [he,zero_add]; exact h _ _))

lemma coeff_X_deriv (R : Type*) [CommRing R] (G : R[X]) (k : ℕ) (hk : k>0) :
    (X*derivative G).coeff k = G.coeff k*(k : R) := by
  rw [show k=(k-1)+1 by omega,coeff_X_mul,coeff_derivative]
  simp

lemma finiteLog_neg_poly {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R] :
    finiteLogLift p (-(X : R[X])) =
      ∑ k ∈ 𝒞          1 p, C (algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*(-1)^k)*X^k := by
  rw [finiteLog_over]
  apply 𝒢                rfl
  intro k hk
  have h (r : ZMod p) : algebraMap (ZMod p) R[X] r = C (algebraMap (ZMod p) R r) := rfl
  rw [h,show -(X : R[X])=C (-1 : R)*X by simp,mul_pow,← map_pow,← mul_assoc,← map_mul]

lemma log_derivative_coeff {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (h3 : 3<p) (G : R[X]) (hG : G.natDegree<p) :
    (finiteLogLift p (-(X : R[X]))*(X*derivative G)).coeff p = G.eval (-1)-G.eval 0 := by
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  rw [finiteLog_neg_poly,𝔀             ,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  have hS : (∑ k ∈ 𝒞          1 p,
      algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*((-1)^k*
        (if k≤p then (X*derivative G).coeff (p-k) else 0))) =
      ∑ k ∈ 𝒞          1 p, G.coeff (p-k)*(-1 : R)^(p-k) := by
    apply 𝒢                rfl
    intro k hk
    have hm := 𝒥.mp              hk
    rw [if_pos hm.2.le,coeff_X_deriv R G (p-k) (by omega)]
    have h0 : (k : ZMod p)≠0 := by
      rw [Ne,𝒱                       ,𝒰                      ,𝒹                hm.2]
      omega
    have hc : (↑(p-k) : ZMod p)=-(k : ZMod p) := by
      rw [𝔅            hm.2.le,𝓇                ,zero_sub]
    have hI : algebraMap (ZMod p) R ((k : ZMod p)⁻¹)*(↑(p-k) : R)=-1 := by
      rw [← map_natCast (algebraMap (ZMod p) R) (p-k),← map_mul,hc,mul_neg,inv_mul_cancel₀ h0,map_neg,map_one]
    have hpow : (-1 : R)^(p-k) = -((-1 : R)^k) := by
      have hl := 𝓠.mp           ho
      rw [neg_one_pow_eq_pow_mod_two (p-k),neg_one_pow_eq_pow_mod_two k]
      have hk2 := 𝓅          k (by decide : 0<(2 : ℕ))
      interval_cases h : k%2 <;> norm_num [show (p-k)%2=1-k%2 by omega,h]
    rw [hpow]
    linear_combination G.coeff (p-k)*(-1 : R)^k*hI
  rw [hS,𝔛                      (fun j => G.coeff j*(-1 : R)^j) 1 (m := p) (n := p) (by omega)]
  simp only [show p+1-p=1 by omega,show p+1-1=p by omega]
  rw [eval_eq_sum_range' (n := p) hG,𝒽                           _ hp.pos,← coeff_zero_eq_eval_zero]
  simp only [pow_zero,mul_one,add_sub_cancel_left]

lemma three_ne_zmod (p : ℕ) (h3 : 3<p) : (3 : ZMod p) ≠ 0 := by
  rw [← 𝓜             ,Ne,𝒱                       ,𝒰                      ,𝒹                h3]
  decide

lemma q_log_coefficient (p : ℕ) [Fact p.Prime] (h3 : 3<p)
    (U : (Eis (ZMod p))[X])
    (hU : (1+X)*(1+3*X)*U = X*(3*X-1)*((chebS (Eis (ZMod p)) (↑(p-1) : ℤ)).comp (3*X+2)-C (kappa p : Eis (ZMod p)))) :
    let R := Eis (ZMod p)
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    (-(finiteLogLift p (-(X : R[X]))*U).coeff p = -2*(q : R)*(kappa p : R)) := by
  dsimp only
  let R := Eis (ZMod p)
  let w := cubeRoot (ZMod p)
  let d := w-w^2
  let phi : R[X] := 3*X+2
  let G := (qPrimitive p).comp phi
  let V := (chebS R (↑(p-1) : ℤ)).comp phi-C (kappa p : R)
  have hD := congrArg (compRingHom phi) (qPrimitive_derivative p h3)
  change ((X^2-1)*derivative (qPrimitive p)).comp phi = (C d*(X-3)*(chebS R (↑(p-1) : ℤ)-C (kappa p : R))).comp phi at hD
  simp only [mul_comp,pow_comp,sub_comp,X_comp,one_comp,ofNat_comp,C_comp] at hD
  change (1+X)*(1+3*X)*U = X*(3*X-1)*V at hU
  have hGd : derivative G = 3*(derivative (qPrimitive p)).comp phi := by
    dsimp only [G]
    rw [derivative_comp,show derivative phi=3 by simp [phi,derivative_mul]]
  have hA : (1+X)*(1+3*X)*(X*derivative G)=(1+X)*(1+3*X)*(C d*U) := by
    change (phi^2-1)*(derivative (qPrimitive p)).comp phi=C d*(phi-3)*V at hD
    rw [hGd]
    dsimp [phi] at hD
    linear_combination X*hD - C d*hU
  have h3u : IsUnit (3 : R) := by
    rw [← map_ofNat (algebraMap (ZMod p) R) (n := 3)]
    exact (isUnit_iff_ne_zero.mpr (three_ne_zmod p h3)).map (algebraMap (ZMod p) R)
  have h3C : IsUnit (3 : R[X]) := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3)]
    exact h3u.map (C : R →+* R[X])
  let e : R := algebraMap (ZMod p) R ((3 : ZMod p)⁻¹)
  have he : (3 : R)*e=1 := by
    dsimp [e]
    rw [← map_ofNat (algebraMap (ZMod p) R) (n := 3),← map_mul,mul_inv_cancel₀ (three_ne_zmod p h3),map_one]
  have heC : (3 : R[X])*C e=1 := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3),← map_mul,he,map_one]
  have hd : (1+X)*(1+3*X) = (3 : R[X])*((X+C 1)*(X+C e)) := by
    simp only [map_one]
    linear_combination -(1+X)*heC
  have hc : X*derivative G=C d*U := by
    apply sub_eq_zero.mp
    apply ((monic_X_add_C (1 : R)).mul (monic_X_add_C e)).mul_right_eq_zero_iff.mp
    apply h3C.mul_left_cancel
    rw [mul_zero,← mul_assoc,← hd,mul_sub,hA,sub_self]
  have hdU : IsUnit d := by
    apply (isUnit_pow_iff (n := 2) (by decide)).mp
    rw [show d^2=(-3 : R) by
      dsimp [d]
      linear_combination (cubeRoot_rel (ZMod p))+(w-2)*(cube_pow w (cubeRoot_rel (ZMod p)))]
    exact h3u.neg
  have hdg : G.natDegree<p := by
    have hphi : phi.natDegree≤1 := (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by simp [natDegree_X_le])) (by simp))
    have hn : 0<p := (Fact.out (p := p.Prime)).pos
    exact (natDegree_comp_le.trans (𝔃              (qPrimitive_natDegree_le p) hphi)).trans_lt (by omega)
  have he' := log_derivative_coeff (p := p) h3 G hdg
  rw [hc,show finiteLogLift p (-(X : R[X]))*(C d*U)=C d*(finiteLogLift p (-(X : R[X]))*U) by ring,coeff_C_mul] at he'
  have he0 : phi.eval 0=(2 : R) := by simp [phi]
  have he1 : phi.eval (-1)=(-1 : R) := by simp [phi]; ring
  dsimp only [G] at he'
  rw [eval_comp,eval_comp,he0,he1] at he'
  have heP := qPrimitive_endpoints p h3
  dsimp only at heP
  change (qPrimitive p).eval 2 - (qPrimitive p).eval (-1) = -2*(↑(((2 : ℤ)^(p-1)-1)/(p : ℤ)) : R)*(kappa p : R)*d at heP
  apply hdU.mul_left_cancel
  linear_combination -he'+heP

end

end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

lemma chebS_eval_minus_one {R : Type*} [CommRing R] (n : ℕ) :
    (chebS R (n : ℤ)).eval (-1) = (kappa (n+1) : R) := by
  have h := chebSeries_inverse (R := R) 0
  simp only [sub_zero, map_zero,zero_mul] at h
  let r := PowerSeries.map (𝒜               R) triInv
  have hr : tri (PowerSeries.X : PS R)*r=1 := by
    have H := congrArg (PowerSeries.map (𝒜               R)) triInv_mul
    simpa [r,tri] using H
  have he : chebSeries (0 : R)=r := by
    linear_combination r*h-chebSeries (0 : R)*hr
  have hn := congrArg (PowerSeries.coeff n (R := R)) he
  simpa [r,PowerSeries.coeff_map] using hn

lemma chebS_parity_eval {R : Type*} [CommRing R] (t : R) (n : ℕ) :
    (chebS R (n : ℤ)).eval (-t) = (-1)^n*(chebS R (n : ℤ)).eval t := by
  have hEval (n : ℕ) (u : R) : (chebS R (↑(n+1+1) : ℤ)).eval u =
      u*(chebS R (↑(n+1) : ℤ)).eval u - (chebS R (n:ℤ)).eval u := by
    have H := congrArg (fun f : R[X] => f.eval u) (𝒾                              R (n:ℤ))
    simp [𝓶           ,show (n:ℤ)+1+1=(n:ℤ)+2 by ring] at H ⊢
  have h (n : ℕ) : (chebS R (n:ℤ)).eval (-t) = (-1)^n*(chebS R (n:ℤ)).eval t ∧
      (chebS R (↑(n+1):ℤ)).eval (-t) = (-1)^(n+1)*(chebS R (↑(n+1):ℤ)).eval t := by
    induction n with
    | zero => simp [𝒵                          ,𝓁                         ]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [hEval n (-t),hEval n t,ih.1,ih.2,pow_succ ((-1 : R)) (n+1),pow_succ ((-1 : R)) n]
      ring
  exact (h n).1

lemma chebS_eval_one {R : Type*} [CommRing R] (n : ℕ) :
    (chebS R (n : ℤ)).eval 1 = (-1)^n*(kappa (n+1) : R) := by
  simpa only [neg_neg,chebS_eval_minus_one] using chebS_parity_eval (-1 : R) n

lemma coeff_geom_poly {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (F : R[X]) (n : ℕ)
    (hF : F.natDegree≤n) :
    PowerSeries.coeff n (linearGeom a*(F : PS R)) = a^n * F.eval b := by
  rw [mul_comm,PowerSeries.coeff_mul,𝒩                                               ,
    eval_eq_sum_range' (n := n+1) (by omega),𝒲             ]
  simp only [𝒷                   ,coeff_linearGeom]
  apply 𝒢                rfl
  intro j hj
  have hl := 𝒳.mp                hj
  have he : a^n*b^j = a^(n-j) := by
    conv_lhs => rw [show n=n-j+j by omega, pow_add]
    rw [mul_assoc,← mul_pow,hab,one_pow,mul_one]
  linear_combination -(F.coeff j)*he

def bSeries {R : Type*} [CommRing R] : PS R := 1-2*linearGeom (-1)+linearGeom (-3)

lemma coeff_bSeries_zero {R : Type*} [CommRing R] : PowerSeries.coeff 0 (bSeries : PS R) = 0 := by
  have hg (a : R) : PowerSeries.constantCoeff (linearGeom a) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_linearGeom,pow_zero]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [bSeries,map_add,map_sub,map_mul,map_one,map_ofNat,hg,mul_one]
  ring

lemma coeff_bSeries_poly {R : Type*} [CommRing R] (u : R) (hu : (-3)*u=1) (F : R[X]) (n : ℕ)
    (hF : F.natDegree<n) :
    PowerSeries.coeff n (bSeries*(F : PS R)) =
      -2*(-1 : R)^n*F.eval (-1)+(-3 : R)^n*F.eval u := by
  simp only [bSeries,add_mul,sub_mul,one_mul,map_add,map_sub, mul_assoc,
    show (2 : PS R)=PowerSeries.C (2 : R) by exact (map_ofNat _ _).symm, PowerSeries.coeff_C_mul,
    coeff_geom_poly _ _ (by ring : (-1 : R)*(-1)=1) _ _ hF.le,
    coeff_geom_poly _ _ hu _ _ hF.le, 𝒷                   , coeff_eq_zero_of_natDegree_lt hF]
  ring


lemma log_series_const {R : Type*} [CommRing R] (p : ℕ) :
    PowerSeries.coeff 0 (finiteLogLift p (-(PowerSeries.X : PS R)))=0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold finiteLogLift
  rw [map_sum]
  apply 𝓋                 
  intro k hk
  simp [map_mul,map_pow,(show k ≠ 0 by have := (𝒥.mp              hk).1; omega)]

lemma coeff_series_mul_binom_square' (p : ℕ) [Fact p.Prime] (h3 : 3<p)
    (G : PS (ZMod (p^2))) :
    let X : PS (ZMod (p^2)) := PowerSeries.X
    PowerSeries.coeff p ((1+X)^(2*p)*G) = PowerSeries.coeff p G + 2*PowerSeries.coeff 0 G -
      2*(p : ZMod (p^2))*PowerSeries.coeff p (finiteLogLift p (-X)*G) := by
  dsimp only
  let x : PS (ZMod (p^2)) := PowerSeries.X
  let L := finiteLogLift p (-x)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have h := finiteLogLift_exact p hp ho (-x)
  simp only [ho.neg_pow,sub_neg_eq_add] at h
  have h1 : (1+x)^p=1+x^p-(p : PS (ZMod (p^2)))*L := by linear_combination h
  have hpp : ((p : PS (ZMod (p^2))))^2=0 := by
    have hpp' : (p : ZMod (p^2))^2=0 := by
      rw [← 𝔇           ,𝓇                ]
    rw [← map_natCast (PowerSeries.C : ZMod (p^2) →+* PS (ZMod (p^2))) p,← map_pow,hpp',map_zero]
  have he : (1+x)^(2*p)*G = G + 2*(G*x^p) + G*x^(2*p) -
      (2*(p : PS (ZMod (p^2))))*(L*G) - (2*(p : PS (ZMod (p^2))))*((L*G)*x^p) := by
    rw [mul_comm 2 p,pow_mul,h1,pow_mul]
    linear_combination L^2*G*hpp
  change PowerSeries.coeff p ((1+x)^(2*p)*G) = PowerSeries.coeff p G + 2*PowerSeries.coeff 0 G -
      2*(p : ZMod (p^2))*PowerSeries.coeff p (L*G)
  rw [he]
  simp only [map_add,map_sub,show (2 : PS (ZMod (p^2))) = PowerSeries.C (2 : ZMod (p^2)) by
    exact (map_ofNat _ _).symm,← map_natCast (PowerSeries.C : ZMod (p^2) →+* PS (ZMod (p^2))) p,
    ← map_mul,PowerSeries.coeff_C_mul]
  change PowerSeries.coeff p G + 2*PowerSeries.coeff p (G*(PowerSeries.X : PS (ZMod (p^2)))^p) +
    PowerSeries.coeff p (G*PowerSeries.X^(2*p)) - 2*↑p*PowerSeries.coeff p (L*G) -
    2*↑p*PowerSeries.coeff p ((L*G)*PowerSeries.X^p) = _
  rw [coeff_series_mul_X_pow _ _ _ (le_refl p),coeff_series_mul_X_pow _ _ _ (le_refl p),
    coeff_series_mul_X_pow_low _ _ _ (by omega),𝓬           ]
  have hz : PowerSeries.coeff 0 (L*G)=0 := by
    have hL : PowerSeries.coeff 0 L = 0 := log_series_const p
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hL
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,hL,zero_mul]
  rw [hz]
  ring

lemma coeff_series_mul_binom_square (p : ℕ) [Fact p.Prime] (h3 : 3<p)
    (G : PS (ZMod (p^2))) (hG : PowerSeries.coeff 0 G=0) :
    let X : PS (ZMod (p^2)) := PowerSeries.X
    PowerSeries.coeff p ((1+X)^(2*p)*G) = PowerSeries.coeff p G -
      2*(p : ZMod (p^2))*PowerSeries.coeff p (finiteLogLift p (-X)*G) := by
  simpa only [hG,mul_zero,add_zero] using coeff_series_mul_binom_square' p h3 G

end
end A181147Lift

namespace A181147Lift

open Polynomial

noncomputable section

lemma bSeries_clear {R : Type*} [CommRing R] :
    let x := (PowerSeries.X : PS R)
    (1+x)*(1+3*x)*bSeries=x*(3*x-1) := by
  dsimp only
  let x := (PowerSeries.X : PS R)
  have h1 := linearGeom_inv (-1 : R)
  have h3 := linearGeom_inv (-3 : R)
  simp only [map_neg,map_one,map_ofNat] at h1 h3
  change (1+x)*(1+3*x)*(1-2*linearGeom (-1)+linearGeom (-3))=x*(3*x-1)
  linear_combination -2*(1+3*x)*h1+(1+x)*h3

lemma bSeries_cancel {R : Type*} [CommRing R] (V U : R[X])
    (hU : (1+X)*(1+3*X)*U = X*(3*X-1)*V) :
    bSeries*(V : PS R)=(U : PS R) := by
  let x := (PowerSeries.X : PS R)
  have h := congrArg (𝓗                                   (R := R)) hU
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,𝒪                                        ,
    𝓩               ] at h
  have h' : (1+x)*(1+3*x)*(bSeries*(V : PS R)-(U : PS R))=0 := by
    linear_combination (V : PS R)*(bSeries_clear (R := R))-h
  have h1 := linearGeom_inv (-1 : R)
  have h3 := linearGeom_inv (-3 : R)
  simp only [map_neg,map_one,map_ofNat] at h1 h3
  have hInv : (1+x)*(1+3*x)*(linearGeom (-1)*linearGeom (-3))=1 := by
    rw [mul_mul_mul_comm]
    change (1-(-1 : PS R)*x)*linearGeom (-1)=1 at h1
    change (1-(-3 : PS R)*x)*linearGeom (-3)=1 at h3
    simp only [neg_mul,one_mul,sub_neg_eq_add] at h1 h3
    rw [h1,h3,one_mul]
  apply sub_eq_zero.mp
  linear_combination (linearGeom (-1)*linearGeom (-3))*h' -
    (bSeries*(V : PS R)-(U : PS R))*hInv

def chebQ {R : Type*} [CommRing R] (n : ℕ) : R[X] := (chebS R (n : ℤ)).comp (-(3*X+2))

lemma chebQ_natDegree_le {R : Type*} [CommRing R] (n : ℕ) : (chebQ (R := R) n).natDegree ≤ n := by
  have hs (n : ℕ) : (chebS R (n:ℤ)).natDegree ≤ n ∧ (chebS R (↑(n+1):ℤ)).natDegree ≤ n+1 := by
    induction n with
    | zero => simp [𝒵                          ,𝓁                         ,natDegree_X_le]
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : chebS R (↑(n+1+1):ℤ) = X*chebS R (↑(n+1):ℤ)-chebS R (n:ℤ) := by
        simp only [𝓍            ,show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact 𝒾                              R (n : ℤ)
      rw [hn]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · have hb := natDegree_mul_le (p := (X : R[X])) (q := chebS R (↑(n+1):ℤ))
        have hx := natDegree_X_le (R := R)
        omega
      · omega
  unfold chebQ
  have hphi : (-(3*(X : R[X])+2)).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp [natDegree_X_le])) (by simp))
  exact natDegree_comp_le.trans (by simpa using 𝔃              (hs n).1 hphi)

lemma chebQ_eval_left {R : Type*} [CommRing R] (n : ℕ) :
    (chebQ (R := R) n).eval (-1) = (-1 : R)^n*(kappa (n+1) : R) := by
  unfold chebQ
  rw [eval_comp,show (-(3*(X : R[X])+2)).eval (-1)=(1 : R) by simp; ring,chebS_eval_one]

lemma chebQ_eval_right {R : Type*} [CommRing R] (n : ℕ) (u : R) (hu : (-3)*u=1) :
    (chebQ (R := R) n).eval u = (kappa (n+1) : R) := by
  unfold chebQ
  rw [eval_comp,show (-(3*(X : R[X])+2)).eval u=(-1 : R) by simp; linear_combination hu,chebS_eval_minus_one]

lemma chebQ_even {R : Type*} [CommRing R] (n : ℕ) (hn : Even n) :
    chebQ (R := R) n=(chebS R (n:ℤ)).comp (3*X+2) := by
  have H := chebS_parity_eval ((3*X+2) : R[X]) n
  have h (t : R[X]) : (chebS R[X] (n:ℤ)).eval t=(chebS R (n:ℤ)).comp t := by
    change (𝓖                      R[X] (n:ℤ)).eval t = _
    rw [← 𝓀                          (C : R →+* R[X]),← eval₂_eq_eval_map]
    rfl
  rw [h,h,hn.neg_one_pow,one_mul] at H
  exact H

lemma qPolynomial_exists (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    ∃ U : (ZMod p)[X], (1+X)*(1+3*X)*U = X*(3*X-1)*(chebQ (p-1)-C (kappa p : ZMod p)) := by
  let R := ZMod p
  let u : R := (-3)⁻¹
  let V : R[X] := chebQ (p-1)-C (kappa p : R)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hv : Even (p-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  have h3' : (3 : R)≠0 := three_ne_zmod p h3
  have hu : (-3 : R)*u=1 := mul_inv_cancel₀ (neg_ne_zero.mpr h3')
  have hLeft : V.eval (-1)=0 := by
    simp only [V,eval_sub,eval_C,chebQ_eval_left,hv.neg_one_pow,one_mul,show p-1+1=p by omega,sub_self]
  have hRight : V.eval u=0 := by
    simp only [V,eval_sub,eval_C,chebQ_eval_right _ u hu,show p-1+1=p by omega,sub_self]
  obtain ⟨L,hL⟩ := (dvd_iff_isRoot.mpr hLeft : X-C (-1 : R) ∣ V)
  have hu' : u-(-1 : R)≠0 := by
    intro h
    have he : u=(-1 : R) := sub_eq_zero.mp h
    rw [he] at hu
    have h2 : (2 : R) ≠ 0 := by
      change ((2:ℕ) : ZMod p) ≠ 0
      rw [Ne,𝒱                       ,𝒰                      ,𝒹                (by omega : 2<p)]
      decide
    apply h2
    linear_combination hu
  have hl : L.eval u=0 := by
    rw [hL,eval_mul,eval_sub,eval_X,eval_C] at hRight
    exact (mul_eq_zero.mp hRight).resolve_left hu'
  obtain ⟨M,hM⟩ := (dvd_iff_isRoot.mpr hl : X-C u ∣ L)
  let e : R := (3 : R)⁻¹
  have he : (3 : R)*e=1 := mul_inv_cancel₀ h3'
  have heC : (3 : R[X])*C e=1 := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3),← map_mul,he,map_one]
  have hC : (3 : R[X])*C u = -1 := by
    rw [← map_ofNat (C : R →+* R[X]) (n := 3),← map_mul,
      show (3 : R)*u=-1 by linear_combination -hu,map_neg,map_one]
  refine ⟨C e*X*(3*X-1)*M,?_⟩
  change (1+X)*(1+3*X)*(C e*X*(3*X-1)*M)=X*(3*X-1)*V
  rw [hL,hM,map_neg,map_one]
  linear_combination (1+X)*X*(3*X-1)*M*(X*heC+C e*hC-C u*heC)

set_option maxHeartbeats 600000 in
lemma qLog_series_coefficient (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod p
    let q := ((2 : ℤ)^(p-1)-1)/(p : ℤ)
    PowerSeries.coeff p (finiteLogLift p (-(PowerSeries.X : PS R)) *
      (bSeries * ((chebQ (p-1) - C (kappa p : R) : R[X]) : PS R))) =
      2*(q : R)*(kappa p : R) := by
  dsimp only
  let R := ZMod p
  let E := Eis R
  let f := algebraMap R E
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hv : Even (p-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  obtain ⟨U,hU⟩ := qPolynomial_exists p h3
  rw [bSeries_cancel _ _ hU]
  have hU' := hU
  rw [chebQ_even _ hv] at hU'
  have hM : (1+X)*(1+3*X)*(U.map f) = X*(3*X-1)*((chebS E (↑(p-1):ℤ)).comp (3*X+2)-C (kappa p : E)) := by
    have H := congrArg (fun G : R[X] => G.map f) hU'
    have hs : (chebS (ZMod p) (↑(p-1):ℤ)).map f = chebS E (↑(p-1):ℤ) := 𝓀                          f _
    simpa only [𝓨                 ,𝓊                 ,𝓘                 ,𝓲                 ,𝓢                   ,map_X,
      𝓱                  ,hs,map_C,map_intCast,C_eq_intCast,𝓯                     ] using H
  have hLog := q_log_coefficient p h3 (U.map f) hM
  dsimp only at hLog
  apply (QuadraticAlgebra.algebraMap_injective (R := R) (a := (-1 : R)) (b := (-1 : R)))
  have hMap : (finiteLogLift p (-(X : R[X]))).map f = finiteLogLift p (-(X : E[X])) := by
    have H : (finiteLogLift p (-(X : R[X]))).map f = finiteLogLift p ((-(X : R[X])).map f) :=
      map_finiteLogLift (𝓏                     f) p (-(X : R[X]))
    simpa only [𝓧                 ,map_X] using H
  have hC : (↑(finiteLogLift p (-(X : R[X])) * U) : PS R) = finiteLogLift p (-(PowerSeries.X : PS R))*(U : PS R) := by
    rw [← 𝒪                                        ,map_mul,map_finiteLogLift,map_neg,
      𝒪                                        ,𝒪                                        ,𝓩               ]
  rw [← hC,𝒷                   ,← coeff_map,𝓊                 ,hMap]
  simp only [map_mul,map_ofNat]
  linear_combination -hLog

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def modSquareReduction (p : ℕ) : ZMod (p^2) →+* ZMod p := 𝔞            (dvd_pow_self p (by decide)) _

lemma mul_prime_reduction (p : ℕ) [Fact p.Prime] (a b : ZMod (p^2))
    (h : modSquareReduction p a = modSquareReduction p b) : (p : ZMod (p^2))*a = (p : ZMod (p^2))*b := by
  have : NeZero p := ⟨(Fact.out (p := p.Prime)).ne_zero⟩
  have : NeZero (p^2) := ⟨pow_ne_zero _ (NeZero.ne p)⟩
  have hh : (a.val : ZMod p) = (b.val : ZMod p) := by
    simpa only [map_natCast] using (show modSquareReduction p (a.val : ZMod (p^2)) =
      modSquareReduction p (b.val : ZMod (p^2)) by rwa [𝓦                    ,𝓦                    ])
  have H := lift_p_mul p (a.val : ℤ) (b.val : ℤ) (by exact_mod_cast hh)
  simpa only [𝒸           ,𝒶               ,𝓦                    ] using H

def qWeight {R : Type*} [CommRing R] (p : ℕ) (D : ℤ[X]) (T : ℤ) : R[X] :=
  chebQ (p-1) - C (T : R) + C (p : R)*∑ k ∈ 𝒞          1 p, C (D.coeff (p+k) : R)*chebQ (k-1)

lemma qWeight_eq_triSum {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (D : ℤ[X]) (T : ℤ)
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) :
    qWeight (R := R) p D T = triSum p (-1-3*(X : R[X]))-C (T : R) := by
  have he (n : ℕ) : (chebS R[X] (n:ℤ)).eval (-(3*X+2))=chebQ (R := R) n := by
    change (𝓖                      R[X] (n:ℤ)).eval (-(3*X+2)) = _
    rw [← 𝓀                          (C : R →+* R[X]),← eval₂_eq_eval_map]
    rfl
  rw [triSum_expansion p hp _ D hD,show (-1-3*(X : R[X]))-1 = -(3*X+2) by ring]
  simp only [qWeight,he,← map_natCast (C : R →+* R[X]),← map_intCast (C : R →+* R[X])]
  ring

lemma qWeight_degree {R : Type*} [CommRing R] (p : ℕ) (D : ℤ[X]) (T : ℤ) (hp : 0<p) :
    (qWeight (R := R) p D T).natDegree < p := by
  have h1 : (chebQ (R := R) (p-1)-C (T:R)).natDegree ≤ p-1 :=
    (natDegree_sub_le _ _).trans (max_le (chebQ_natDegree_le _) (by simp))
  have h2 : (∑ k ∈ 𝒞          1 p, C (D.coeff (p+k) : R)*chebQ (k-1)).natDegree ≤ p-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [← lcoeff_apply,map_sum]
    apply 𝓋                 
    intro k hk
    simp only [lcoeff_apply,coeff_C_mul]
    have hb := chebQ_natDegree_le (R := R) (k-1)
    have he := (𝒥.mp              hk).2
    rw [coeff_eq_zero_of_natDegree_lt (show (chebQ (R := R) (k-1)).natDegree < j by omega),mul_zero]
  have h3 : (C (p : R)*∑ k ∈ 𝒞          1 p, C (D.coeff (p+k) : R)*chebQ (k-1)).natDegree ≤ p-1 :=
    natDegree_mul_le.trans (by simpa only [natDegree_C,zero_add] using h2)
  exact ((natDegree_add_le _ _).trans (max_le h1 h3)).trans_lt (by omega)

lemma map_chebQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (chebQ (R := R) n).map f = chebQ (R := S) n := by
  unfold chebQ
  have hs : (chebS R (n:ℤ)).map f = chebS S (n:ℤ) := 𝓀                          f _
  simp only [𝓱                  ,hs,𝓧                 ,𝓨                 ,𝓊                 ,𝓢                   ,map_X]

lemma map_linearGeom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : R) :
    PowerSeries.map f (linearGeom s)=linearGeom (f s) := by
  ext n
  simp [PowerSeries.coeff_map]

lemma map_bSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (bSeries : PS R) = (bSeries : PS S) := by
  simp only [bSeries,map_add,map_sub,map_mul,map_one,map_ofNat,map_linearGeom,map_neg]

lemma qWeight_at_p (p : ℕ) [Fact p.Prime] (D : ℤ[X]) (T : ℤ)
    (hT : (T : ZMod p)=(kappa p : ZMod p)) :
    (qWeight (R := ZMod (p^2)) p D T).map (modSquareReduction p)=chebQ (p-1)-C (kappa p : ZMod p) := by
  let r := modSquareReduction p
  have hp : r (p : ZMod (p^2)) = 0 := by rw [map_natCast,𝓇                ]
  change (qWeight (R := ZMod (p^2)) p D T).map r = _
  simp only [qWeight,𝓨                 ,𝓘                 ,𝓊                 ,map_C,map_chebQ,hp,
    C_0,zero_mul,add_zero,C_eq_intCast,𝓯                     ]
  rw [← C_eq_intCast, ← C_eq_intCast, hT]

lemma qWeight_residue (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X]) (T : ℤ)
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D)
    (hT : (T : ZMod (p^2)) = (kappa p : ZMod (p^2))*3^(p-1)) :
    let R := ZMod (p^2)
    let x := (PowerSeries.X : PS R)
    PowerSeries.coeff p ((1+x)^(2*p)*(bSeries*((qWeight p D T : R[X]) : PS R))) =
      -2*(kappa p : R)*(3^(p-1)-1) := by
  dsimp only
  let R := ZMod (p^2)
  let r := modSquareReduction p
  let F : R[X] := qWeight p D T
  let G : PS R := bSeries*(F : PS R)
  let q (v : ℤ) : ℤ := (v^(p-1)-1)/(p : ℤ)
  let a := triDeviation p D 1
  let b := triDeviation p D (-1)
  let c : R := (kappa p : R)
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hv : Even (p-1) := by obtain ⟨k,hk⟩ := ho; exact ⟨k,by omega⟩
  have h3' := three_ne_zmod p h3
  have hBase : (3 : ZMod p)^(p-1)=1 := 𝓮                            h3'
  have hT' : (T : ZMod p) = (kappa p : ZMod p) := by
    have H := congrArg r hT
    simpa only [map_mul,map_pow,map_intCast,map_ofNat,hBase,mul_one] using H
  have hG : PowerSeries.coeff 0 G=0 := by
    have hb := coeff_bSeries_zero (R := R)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hb
    simp only [G,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,hb,zero_mul]
  have hg := coeff_series_mul_binom_square p h3 G hG
  dsimp only at hg
  change PowerSeries.coeff p ((1+(PowerSeries.X : PS R))^(2*p)*G)=_
  rw [hg]
  have h3u : IsUnit (3 : R) := by
    apply (𝓴                       3 (p^2)).mpr
    apply Nat.Coprime.pow_right
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    rcases (𝓳             hp).mp hd with hh | hh <;> omega
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h3u.neg
  have hFd : F.natDegree<p := qWeight_degree p D T hp.pos
  have hFc := coeff_bSeries_poly u hu F p hFd
  have hFa : F.eval u = c-(T : R)+(p : R)*(a : R) := by
    simp only [F,qWeight,eval_add,eval_sub,eval_C,eval_mul,eval_finsetSum,chebQ_eval_right _ u hu,show p-1+1=p by omega]
    change _ = _ + _ * (↑(triDeviation p D 1) : R)
    simp only [triDeviation,one_pow,one_mul]
    congr 2
    rw [𝓷           ]
    simp only [𝒸           ]
    apply 𝒢                rfl
    intro k hk
    rw [show k-1+1=k by have := (𝒥.mp              hk).1; omega]
  have hFb : F.eval (-1) = c-(T : R)-(p : R)*(b : R) := by
    simp only [F,qWeight,eval_add,eval_sub,eval_C,eval_mul,eval_finsetSum,chebQ_eval_left,hv.neg_one_pow,one_mul,
      show p-1+1=p by omega]
    have hS : (∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : R)*((-1 : R)^(k-1)*(kappa (k-1+1) : R))) = -(b : R) := by
      dsimp only [b,triDeviation]
      rw [𝓷           ]
      simp only [𝒸           ,𝓛           ,𝓆           ,𝒿           ]
      rw [← 𝓣                     ]
      apply 𝒢                rfl
      intro k hk
      have h := 𝒥.mp              hk
      have hk' : (-1 : R)^k = (-1)^(k-1)*(-1) := by
        conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
      rw [show k-1+1=k by omega,hk']
      ring
    rw [hS]
    change c - (T : R) + (p : R)*(-(b : R)) = c - (T : R) - (p : R)*(b : R)
    ring
  have htExact : c-(T : R) = -(p : R)*c*(q 3 : R) := by
    have H := congrArg (𝒜               R) (cyclotomic_quotients p h3).2.1
    simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,𝒦                  ,𝒶               ] at H
    change (p : R)*(q 3 : R) = 3^(p-1)-1 at H
    change (kappa p : R) - (T : R) = _
    rw [hT]
    change c - c*3^(p-1) = -(p : R)*c*(q 3:R)
    linear_combination c*H
  have hA := (triDeviation_square p h3 D hD).1
  have hB := (triDeviation_square p h3 D hD).2
  simp only [𝒸           ,𝒶               ,𝓆           ,𝒻             ] at hA hB
  change (p:R)*(a:R) = (p:R)*(c*(q 3:R)) at hA
  change (p:R)*(b:R) = (p:R)*(-2*c*(q 2:R)) at hB
  have hFa0 : F.eval u=0 := by rw [hFa,htExact,hA]; ring
  rw [hFa0,mul_zero,add_zero,ho.neg_one_pow,hFb,htExact,hB] at hFc
  have hMap : PowerSeries.map r G = bSeries * ((chebQ (p-1)-C (kappa p : ZMod p) : (ZMod p)[X]) : PS (ZMod p)) := by
    rw [show G=bSeries*(F : PS R) by rfl,map_mul,map_bSeries]
    congr 1
    ext n
    rw [PowerSeries.coeff_map,𝒷                   ,𝒷                   ,← coeff_map]
    exact congrArg (fun K : (ZMod p)[X] => K.coeff n) (qWeight_at_p p D T hT')
  let L : PS R := finiteLogLift p (-PowerSeries.X)
  have hLog : r (PowerSeries.coeff p (L*G)) = r (2*(q 2:R)*c) := by
    rw [← PowerSeries.coeff_map,map_mul,hMap]
    have he : PowerSeries.map r L = finiteLogLift p (-(PowerSeries.X : PS (ZMod p))) := by
      simpa only [map_neg,PowerSeries.map_X] using map_finiteLogLift (PowerSeries.map r) p (-(PowerSeries.X : PS R))
    rw [he]
    simpa only [c,q,map_mul,map_intCast,map_ofNat] using qLog_series_coefficient p h3
  have hLift := mul_prime_reduction p _ _ hLog
  have H := congrArg (𝒜               R) (cyclotomic_quotients p h3).2.1
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,𝒦                  ,𝒶               ] at H
  change (p : R)*(q 3 : R) = 3^(p-1)-1 at H
  change PowerSeries.coeff p G - 2*(p : R)*PowerSeries.coeff p (L*G) = -2*c*(3^(p-1)-1)
  change PowerSeries.coeff p G = _ at hFc
  linear_combination hFc - 2*hLift - 2*c*H

lemma q_series_residue (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod (p^2)
    let F : R[X] := triSum p (-1-3*X)-C ((tri (X : ℤ[X])^(p-1)).coeff (p-1) : R)
    let x := (PowerSeries.X : PS R)
    PowerSeries.coeff p ((1+x)^(2*p)*(bSeries*(F : PS R))) = -2*(kappa p : R)*(3^(p-1)-1) := by
  dsimp only
  have hp := Fact.out (p := p.Prime)
  obtain ⟨D,hD⟩ := tri_lift_exists p
  rw [← qWeight_eq_triSum p hp.pos D _ hD]
  apply qWeight_residue p h3 D _ hD
  rw [kappa_jacobi p hp h3]
  exact tri_pred_mod_square p h3

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def pH {R : Type*} [CommRing R] : PS R := (1-PowerSeries.X)^2 * PowerSeries.map (𝒜               R) triInv

def pW {R : Type*} [CommRing R] : PS R := 2*linearGeom (-1) - (2+PowerSeries.X)*PowerSeries.map (𝒜               R) triInv

lemma mapped_triInv {R : Type*} [CommRing R] :
    tri (PowerSeries.X : PS R)*PowerSeries.map (𝒜               R) triInv=1 := by
  have h := congrArg (PowerSeries.map (𝒜               R)) triInv_mul
  simpa [tri] using h

lemma pH_form {R : Type*} [CommRing R] :
    (pH : PS R) = 1 - 3*PowerSeries.X*PowerSeries.map (𝒜               R) triInv := by
  unfold pH
  have h := mapped_triInv (R := R)
  unfold tri at h
  linear_combination h

lemma coeff_pH_zero {R : Type*} [CommRing R] : PowerSeries.coeff 0 (pH : PS R)=1 := by
  rw [pH_form,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp

lemma coeff_pH_pos {R : Type*} [CommRing R] (n : ℕ) (hn : 0<n) :
    PowerSeries.coeff n (pH : PS R) = -3*(kappa n : R) := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+1 := ⟨n-1,by omega⟩
  rw [pH_form,mul_assoc,map_sub,show (3 : PS R)=PowerSeries.C (3 : R) by exact (map_ofNat _ _).symm,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_map,coeff_triInv,
    PowerSeries.coeff_one,if_neg (by omega)]
  rw [𝒦                  ]
  ring

lemma pW_mul_clear {R : Type*} [CommRing R] :
    let x := (PowerSeries.X : PS R)
    (x^2-1)*pW=x*pH := by
  dsimp only
  let x := (PowerSeries.X : PS R)
  let U := PowerSeries.map (𝒜               R) triInv
  let G := linearGeom (-1 : R)
  have h := mapped_triInv (R := R)
  change (1+x+x^2)*U=1 at h
  have hG := linearGeom_inv (-1 : R)
  have hg : (1+x)*G=1 := by
    simpa only [G,map_neg,map_one,neg_mul,one_mul,sub_neg_eq_add] using hG
  change (x^2-1)*(2*G-(2+x)*U)=x*((1-x)^2*U)
  linear_combination 2*(x-1)*hg-2*(x-1)*h

lemma pW_geom {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) :
    (pW : PS R)=2*linearGeom (-1)-linearGeom w-linearGeom (w^2) := by
  let x := (PowerSeries.X : PS R)
  let U := PowerSeries.map (𝒜               R) triInv
  have hU := mapped_triInv (R := R)
  change (1+x+x^2)*U=1 at hU
  have hp := cube_pow w hw
  have hb : w*w^2=1 := by linear_combination hp
  have hs : w+w^2=(-1 : R) := by linear_combination hw
  have ha := linearGeom_inv w
  have hb' := linearGeom_inv (w^2)
  have hs' : PowerSeries.C w + PowerSeries.C (w^2)=(-1 : PS R) := by rw [← map_add,hs,map_neg,map_one]
  have hP : (PowerSeries.C w)*(PowerSeries.C (w^2))=1 := by rw [← map_mul,hb,map_one]
  have hF : (1+x+x^2)=(1-PowerSeries.C w*x)*(1-PowerSeries.C (w^2)*x) := by
    linear_combination x*hs' - x^2*hP
  have hZ : (1+x+x^2)*(linearGeom w+linearGeom (w^2))=2+x := by
    rw [hF]
    linear_combination (1-PowerSeries.C (w^2)*x)*ha+(1-PowerSeries.C w*x)*hb' - x*hs'
  change 2*linearGeom (-1)-(2+x)*U = _
  linear_combination U*hZ-(linearGeom w+linearGeom (w^2))*hU

lemma coeff_pW_geom {R : Type*} [CommRing R] (w : R) (hw : w^2+w+1=0) (n : ℕ) :
    PowerSeries.coeff n (pW : PS R)=2*(-1 : R)^n-w^n-(w^2)^n := by
  rw [pW_geom w hw]
  simp only [map_sub,show (2 : PS R)=PowerSeries.C (2 : R) by exact (map_ofNat _ _).symm,
    PowerSeries.coeff_C_mul,coeff_linearGeom]

lemma coeff_pW_zero {R : Type*} [CommRing R] : PowerSeries.coeff 0 (pW : PS R)=0 := by
  have hg : PowerSeries.constantCoeff (linearGeom (-1 : R))=1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_linearGeom,pow_zero]
  have hU : PowerSeries.constantCoeff (PowerSeries.map (𝒜               R) triInv)=1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_triInv]
    norm_num [kappa]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [pW,map_add,map_mul,map_sub,map_ofNat,PowerSeries.constantCoeff_X,add_zero,hg,hU,mul_one,sub_self]

lemma map_mapped_triInv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (PowerSeries.map (𝒜               R) triInv) = PowerSeries.map (𝒜               S) triInv := by
  ext n
  simp [PowerSeries.coeff_map]

lemma map_pW {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (pW : PS R)=(pW : PS S) := by
  simp only [pW,map_add,map_mul,map_sub,map_ofNat,map_linearGeom,map_neg,map_one,PowerSeries.map_X,map_mapped_triInv]

lemma map_pH {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (pH : PS R)=(pH : PS S) := by
  simp only [pH,map_mul,map_pow,map_sub,map_one,PowerSeries.map_X,map_mapped_triInv]

lemma coeff_binom_linearGeom {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    PowerSeries.coeff n ((1+(PowerSeries.X : PS R))^n * linearGeom a)=(1+a)^n := by
  have hD : ((1+(X : R[X]))^n).natDegree ≤ n := by
    have h := (natDegree_add_le (1 : R[X]) X).trans (max_le (by simp) (natDegree_X_le (R := R)))
    exact natDegree_pow_le.trans (by simpa only [Nat.mul_one] using 𝓺                   n h)
  have h := coeff_geom_poly a b hab ((1+(X : R[X]))^n) n hD
  simp only [eval_pow,eval_add,eval_one,eval_X] at h
  have hx : (((1+(X : R[X]))^n : R[X]) : PS R)=(1+PowerSeries.X)^n := by simp
  rw [hx,mul_comm (linearGeom a) _] at h
  rw [h,← mul_pow,show a*(1+b)=1+a by linear_combination hab]

lemma coeff_pW_binom_terminal {R : Type*} [CommRing R] (p : ℕ) (hp : 0<p) (hm : p%3=1 ∨ p%3=2) :
    PowerSeries.coeff (2*p) ((1+(PowerSeries.X : PS R))^(2*p)*pW)=1 := by
  let E := Eis R
  let f := algebraMap R E
  let w := cubeRoot R
  have hw : w^2+w+1=0 := cubeRoot_rel R
  have h3 := cube_pow w hw
  have h12 : w*w^2=1 := by linear_combination h3
  have h21 : w^2*w=1 := by rwa [mul_comm]
  apply (QuadraticAlgebra.algebraMap_injective (R := R) (a := (-1 : R)) (b := (-1 : R)))
  change f _ = f _
  rw [← PowerSeries.coeff_map,map_mul,map_pow,map_add,map_one,PowerSeries.map_X,map_pW,map_one,pW_geom w hw]
  have h : (1+(PowerSeries.X : PS E))^(2*p)*(2*linearGeom (-1)-linearGeom w-linearGeom (w^2)) =
      PowerSeries.C 2*((1+PowerSeries.X)^(2*p)*linearGeom (-1))-
      (1+PowerSeries.X)^(2*p)*linearGeom w-(1+PowerSeries.X)^(2*p)*linearGeom (w^2) := by
    rw [map_ofNat]
    ring
  rw [h]
  simp only [map_sub,PowerSeries.coeff_C_mul,coeff_binom_linearGeom _ _ h12,coeff_binom_linearGeom _ _ h21,
    coeff_binom_linearGeom _ _ (by ring : (-1:E)*(-1)=1)]
  rw [show (1+(-1:E))=0 by ring,zero_pow (by omega : 2*p≠0),mul_zero,zero_sub]
  have ha : (1+w)=-(w^2) := by linear_combination hw
  have hb : (1+w^2)=-w := by linear_combination hw
  have hEven : Even (2*p) := ⟨p,by omega⟩
  rw [ha,hb,hEven.neg_pow,hEven.neg_pow,← pow_mul,pow_eq_pow_mod (2*(2*p)) h3,pow_eq_pow_mod (2*p) h3]
  rcases hm with hm | hm <;> norm_num [𝓃          ,hm] <;> linear_combination -hw

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

lemma coeff_log_mul_series (p : ℕ) [Fact p.Prime] (G : PS (ZMod p)) :
    let x := (PowerSeries.X : PS (ZMod p))
    PowerSeries.coeff p (finiteLogLift p (-x)*G) =
      ∑ k ∈ 𝒞          1 p, (k : ZMod p)⁻¹*(-1)^k * PowerSeries.coeff (p-k) G := by
  dsimp only
  let R := ZMod p
  have he : finiteLogLift p (-(PowerSeries.X : PS R)) =
      ∑ k ∈ 𝒞          1 p, PowerSeries.C ((k : R)⁻¹*(-1)^k)*PowerSeries.X^k := by
    rw [finiteLog_over]
    apply 𝒢                rfl
    intro k hk
    have h (r : R) : algebraMap R (PS R) r = PowerSeries.C r := rfl
    rw [h,show -(PowerSeries.X : PS R)=PowerSeries.C (-1 : R)*PowerSeries.X by rw [map_neg,map_one]; ring,
      mul_pow,← map_pow,← mul_assoc,← map_mul]
  rw [he,𝔀             ,map_sum]
  apply 𝒢                rfl
  intro k hk
  rw [mul_assoc,PowerSeries.coeff_C_mul,mul_comm (PowerSeries.X^k) G,coeff_series_mul_X_pow _ _ _ (𝒥.mp              hk).2.le]

lemma negRoot_re_logs (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (∑ k ∈ 𝒞          1 p, (rho k : ZMod p)*(k : ZMod p)⁻¹*(-1)^k)=0 ∧
    (∑ k ∈ 𝒞          1 p, (rho (2*k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k)=0 := by
  let R := ZMod p
  let w := cubeRoot R
  have hw := (eis_log_table p h3).2.2.2.2.1
  have hw2 := (eis_log_table p h3).2.2.2.2.2
  have h1 := finiteLog_eis_re p (-1) w
  have h2 := finiteLog_eis_re p (-1) (w^2)
  have hneg : algebraMap R (Eis R) (-1) = -1 := map_neg _ _ |>.trans (congrArg Neg.neg (map_one _))
  change (finiteLogLift p (w*algebraMap R (Eis R) (-1))).re = _ at h1
  change (finiteLogLift p (w^2*algebraMap R (Eis R) (-1))).re = _ at h2
  change finiteLogLift p (-w)=0 at hw
  change finiteLogLift p (-(w^2))=0 at hw2
  rw [hneg,mul_neg_one,hw,QuadraticAlgebra.re_zero] at h1
  rw [hneg,mul_neg_one,hw2,QuadraticAlgebra.re_zero] at h2
  constructor
  · simpa only [w,cube_pow_re,mul_assoc] using h1.symm
  · simpa only [w,← pow_mul,cube_pow_re,mul_assoc] using h2.symm

lemma pH_log_zero (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    PowerSeries.coeff p (finiteLogLift p (-(PowerSeries.X : PS (ZMod p)))*pH)=0 := by
  rw [coeff_log_mul_series]
  have hp := Fact.out (p := p.Prime)
  obtain ⟨h1,h2⟩ := negRoot_re_logs p h3
  have he :
      (∑ k ∈ 𝒞          1 p, (k : ZMod p)⁻¹*(-1)^k * PowerSeries.coeff (p-k) pH) =
      -3 * ∑ k ∈ 𝒞          1 p, (kappa (p-k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k := by
    rw [𝒲             ]
    apply 𝒢                rfl
    intro k hk
    rw [coeff_pH_pos (p-k) (by have := (𝒥.mp              hk).2; omega)]
    ring
  rw [he]
  have h (k : ℕ) (hk : k ∈ 𝒞          1 p) :
      kappa (p-k) = if p%3=1 then rho k else -rho (2*k) := by
    have hb := (𝒥.mp              hk).2
    have hm : (p-k)%3 = (p%3+3-k%3)%3 := by omega
    have hK := 𝓅          k (by decide : 0 < (3 : ℕ))
    rcases prime_mod_three p hp h3 with H | H <;>
      interval_cases hR : k%3 <;> norm_num [kappa,rho,𝓃          ,hm,H,hR]
  rcases prime_mod_three p hp h3 with H | H
  · have hs : (∑ k ∈ 𝒞          1 p, (kappa (p-k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k) = 0 := by
      rw [← h1]
      apply 𝒢                rfl
      intro k hk
      rw [h k hk,if_pos H]
    rw [hs,mul_zero]
  · have hs : (∑ k ∈ 𝒞          1 p, (kappa (p-k) : ZMod p)*(k : ZMod p)⁻¹*(-1)^k) = 0 := by
      conv_rhs => rw [← neg_zero,← h2,← 𝓣                     ]
      apply 𝒢                rfl
      intro k hk
      rw [h k hk,if_neg (by omega),𝓆           ,neg_mul,neg_mul]
    rw [hs,mul_zero]

lemma pH_residue (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod (p^2)
    PowerSeries.coeff p ((1+(PowerSeries.X : PS R))^(2*p)*pH) = 2-3*(kappa p : R) := by
  dsimp only
  let R := ZMod (p^2)
  let r := modSquareReduction p
  let L : PS R := finiteLogLift p (-(PowerSeries.X : PS R))
  have hc : r (PowerSeries.coeff p (L*pH))=r 0 := by
    rw [← PowerSeries.coeff_map,map_mul,map_pH,map_zero]
    have he : PowerSeries.map r L = finiteLogLift p (-(PowerSeries.X : PS (ZMod p))) := by
      simpa only [map_neg,PowerSeries.map_X] using map_finiteLogLift (PowerSeries.map r) p (-(PowerSeries.X : PS R))
    rw [he]
    exact pH_log_zero p h3
  have hzero := mul_prime_reduction p _ _ hc
  rw [mul_zero] at hzero
  have h := coeff_series_mul_binom_square' p h3 (pH : PS R)
  dsimp only at h
  rw [h,show (2 : R)*(p : R)*PowerSeries.coeff p (L*pH)=2*((p : R)*PowerSeries.coeff p (L*pH)) by ring,
    hzero,coeff_pH_pos _ (by omega),coeff_pH_zero]
  ring

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def pWval (k : ℕ) : ℤ := 2*(-1)^k + triWeight k

lemma coeff_pW_int {R : Type*} [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (pW : PS R) = (pWval n : R) := by
  cases n with
  | zero => rw [coeff_pW_zero]; norm_num [pWval,triWeight]
  | succ k =>
    unfold pW pWval
    rw [add_mul,map_sub,map_add,show (2 : PS R)=PowerSeries.C (2 : R) by exact (map_ofNat _ _).symm]
    simp only [PowerSeries.coeff_C_mul,coeff_linearGeom,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_map,coeff_triInv,
      𝒦                  ,𝓥           ,𝒸           ,𝓛           ,𝒻             ,𝓆           ,𝒿           ]
    have he : -2*kappa (k+1+1)-kappa (k+1)=triWeight (k+1) := by
      have hk := 𝓅          k (by decide : 0 < (3 : ℕ))
      interval_cases h : k%3 <;> norm_num [kappa,triWeight_mod,𝓙          ,h]
    have H := congrArg (𝒜               R) he
    simp only [map_sub,map_mul,map_neg,map_ofNat,𝒦                  ] at H
    linear_combination H

lemma pWval_difference (p k : ℕ) (hk : k≤p) (hp : p%3=1 ∨ p%3=2) :
    pWval (p-k)-pWval (p+k)=-3*kappa p*kappa k := by
  have hParity : (p-k)%2=(p+k)%2 := by omega
  have hMod : (p-k)%3=(p%3+3-k%3)%3 := by omega
  unfold pWval
  rw [neg_one_pow_eq_pow_mod_two (p-k),neg_one_pow_eq_pow_mod_two (p+k),hParity]
  have h := 𝓅          k (by decide : 0 < (3 : ℕ))
  rcases hp with hp | hp <;> interval_cases H : k%3 <;>
    norm_num [triWeight_mod,kappa,hMod,hp,H,𝓙          ]

lemma pW_binom_diff_field (p k : ℕ) [Fact p.Prime] (h3 : 3<p) (hk : 0<k) (hkp : k<p) :
    let x := (PowerSeries.X : PS (ZMod p))
    PowerSeries.coeff (p-k) ((1+x)^(2*p)*pW) - PowerSeries.coeff (p+k) ((1+x)^(2*p)*pW) =
      (-3 : ZMod p)*(kappa p : ZMod p)*(kappa k : ZMod p)-2*(pWval k : ZMod p) := by
  dsimp only
  let x := (PowerSeries.X : PS (ZMod p))
  let W : PS (ZMod p) := pW
  have hp := Fact.out (p := p.Prime)
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have h := finiteLogLift_exact p hp ho (-x)
  have h0 : (p : PS (ZMod p))=0 := by
    rw [← map_natCast (PowerSeries.C : ZMod p →+* PS (ZMod p)),𝓇                ,map_zero]
  simp only [h0,zero_mul,ho.neg_pow,sub_neg_eq_add] at h
  have h' : (1+x)^p=1+x^p := by linear_combination h
  have he : (1+x)^(2*p)*W = W+PowerSeries.C 2*(W*x^p)+W*x^(2*p) := by
    rw [mul_comm 2 p,pow_mul,h',pow_mul,map_ofNat]
    ring
  change PowerSeries.coeff (p-k) ((1+x)^(2*p)*W)-PowerSeries.coeff (p+k) ((1+x)^(2*p)*W)=_
  rw [he]
  simp only [map_add,PowerSeries.coeff_C_mul]
  change (PowerSeries.coeff (p-k) W+2*PowerSeries.coeff (p-k) (W*PowerSeries.X^p)+
    PowerSeries.coeff (p-k) (W*PowerSeries.X^(2*p)))-
    (PowerSeries.coeff (p+k) W+2*PowerSeries.coeff (p+k) (W*PowerSeries.X^p)+
    PowerSeries.coeff (p+k) (W*PowerSeries.X^(2*p)))=_
  rw [coeff_series_mul_X_pow_low _ (p-k) p (by omega), coeff_series_mul_X_pow_low _ (p-k) (2*p) (by omega),
    coeff_series_mul_X_pow_low _ (p+k) (2*p) (by omega), coeff_series_mul_X_pow _ (p+k) p (by omega),
    show p+k-p=k by omega]
  simp only [W,coeff_pW_int,mul_zero,add_zero]
  have H := congrArg (𝒜               (ZMod p)) (pWval_difference p k hkp.le (prime_mod_three p hp h3))
  simp only [map_sub,map_mul,map_neg,map_ofNat,𝒦                  ] at H
  linear_combination H

lemma posRoot_re_logs (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    let R := ZMod p
    let g : R := ↑((1-jacobiSym (p : ℤ) 3*(-3 : ℤ)^((p-1)/2))/(p : ℤ))
    ((∑ k ∈ 𝒞          1 p, (rho k : R)*(k : R)⁻¹) = g*(1-(rho p : R))) ∧
    ((∑ k ∈ 𝒞          1 p, (rho (2*k) : R)*(k : R)⁻¹) = g*(1-(rho (2*p) : R))) := by
  dsimp only
  rcases eis_log_table p h3 with ⟨_,_,hlw,hlw2,_,_⟩
  have h1 := finiteLog_eis_re p 1 (cubeRoot (ZMod p))
  have h2 := finiteLog_eis_re p 1 ((cubeRoot (ZMod p))^2)
  simp only [map_one,mul_one,one_pow,hlw,hlw2] at h1 h2
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_intCast,QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.re_sub,QuadraticAlgebra.re_one,mul_zero,zero_mul,add_zero,← pow_mul,cube_pow_re] at h1 h2
  exact ⟨h1.symm,h2.symm⟩

lemma pW_harmonic_zero (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) :
    (∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : ZMod p)*(pWval k : ZMod p))=0 := by
  let R := ZMod p
  have hp := Fact.out (p := p.Prime)
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨hm1,hm2⟩ := negRoot_re_logs p h3
  obtain ⟨hP1,hP2⟩ := posRoot_re_logs p h3
  have hone := harmonic_plain_one p h3
  let E (k : ℕ) : ℤ := triWeight k+triWeight (p+k)
  have hS : (∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : R)*(pWval k : R)) =
      ∑ k ∈ 𝒞          1 p, ((E k : R)*(pWval k : R))*(k : R)⁻¹ := by
    apply 𝒢                rfl
    intro k hk
    have hl := 𝒥.mp              hk
    rw [tri_lift_coeff_high p h3 ho D hD k (by omega) hl.2]
    change (↑(E k) : R)*(k : R)⁻¹*↑(pWval k)=_
    ring
  rw [hS]
  have he (k : ℕ) : E k = if p%3=1 then rho k-2*rho (2*k) else -2*rho k+rho (2*k) := by
    have h := 𝓅          k (by decide : 0 < (3 : ℕ))
    rcases prime_mod_three p hp h3 with hp | hp <;> interval_cases H : k%3 <;>
      norm_num [E,triWeight_mod,rho,hp,H,𝓙          ,𝓃          ]
  have hw (k : ℕ) : E k*triWeight k = if p%3=1 then 1+2*rho k-rho (2*k) else 1-rho k+2*rho (2*k) := by
    have h := 𝓅          k (by decide : 0 < (3 : ℕ))
    rcases prime_mod_three p hp h3 with hp | hp <;> interval_cases H : k%3 <;>
      norm_num [E,triWeight_mod,rho,hp,H,𝓙          ,𝓃          ]
  rcases prime_mod_three p hp h3 with H | H
  · have hs : (∑ k ∈ 𝒞          1 p, ((E k : R)*(pWval k : R))*(k : R)⁻¹) =
        2*(∑ k ∈ 𝒞          1 p, (rho k : R)*(k : R)⁻¹*(-1)^k) -
        4*(∑ k ∈ 𝒞          1 p, (rho (2*k) : R)*(k : R)⁻¹*(-1)^k) +
        (∑ k ∈ 𝒞          1 p, (k : R)⁻¹) +
        2*(∑ k ∈ 𝒞          1 p, (rho k : R)*(k : R)⁻¹) -
        (∑ k ∈ 𝒞          1 p, (rho (2*k) : R)*(k : R)⁻¹) := by
      dsimp only [R]
      simp only [𝒲             ,← 𝓑                     ,← 𝓂                     ]
      apply 𝒢                rfl
      intro k hk
      have h := congrArg (𝒜               R) (hw k)
      simp only [if_pos H,map_mul,map_add,map_sub,map_ofNat,map_one,𝒦                  ] at h
      have hE := congrArg (𝒜               (ZMod p)) ((he k).trans (if_pos H))
      simp only [map_mul,map_sub,map_ofNat,𝒦                  ] at hE
      simp only [pWval,𝓥           ,𝒸           ,𝒻             ,𝓛           ,𝓆           ,𝒿           ]
      linear_combination (k : R)⁻¹*h + 2*(k : R)⁻¹*(-1)^k*hE
    rw [hs,hm1,hm2,hone,hP1,hP2]
    norm_num [rho,H,𝓃          ]
    ring
  · have hn : p%3≠1 := by omega
    have hs : (∑ k ∈ 𝒞          1 p, ((E k : R)*(pWval k : R))*(k : R)⁻¹) =
        -4*(∑ k ∈ 𝒞          1 p, (rho k : R)*(k : R)⁻¹*(-1)^k) +
        2*(∑ k ∈ 𝒞          1 p, (rho (2*k) : R)*(k : R)⁻¹*(-1)^k) +
        (∑ k ∈ 𝒞          1 p, (k : R)⁻¹) -
        (∑ k ∈ 𝒞          1 p, (rho k : R)*(k : R)⁻¹) +
        2*(∑ k ∈ 𝒞          1 p, (rho (2*k) : R)*(k : R)⁻¹) := by
      dsimp only [R]
      simp only [𝒲             ,← 𝓑                     ,← 𝓂                     ]
      apply 𝒢                rfl
      intro k hk
      have h := congrArg (𝒜               R) (hw k)
      simp only [if_neg hn,map_mul,map_add,map_sub,map_ofNat,map_one,𝒦                  ] at h
      have hE := congrArg (𝒜               (ZMod p)) ((he k).trans (if_neg hn))
      simp only [map_mul,map_add,map_neg,map_ofNat,𝒦                  ] at hE
      simp only [pWval,𝓥           ,𝒸           ,𝒻             ,𝓛           ,𝓆           ,𝒿           ]
      linear_combination (k : R)⁻¹*h + 2*(k : R)⁻¹*(-1)^k*hE
    rw [hs,hm1,hm2,hone,hP1,hP2]
    norm_num [rho,H,𝓃          ]
    ring

end
end A181147Lift

namespace A181147Lift

open Polynomial
open scoped BigOperators

noncomputable section

def pDiff {R : Type*} [CommRing R] (p k : ℕ) : R :=
  let W : PS R := (1+PowerSeries.X)^(2*p)*pW
  PowerSeries.coeff (p-k) W - PowerSeries.coeff (p+k) W

lemma map_pDiff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p k : ℕ) : f (pDiff p k) = pDiff p k := by
  simp only [pDiff,map_sub,← PowerSeries.coeff_map,map_mul,map_add,map_pow,map_one,PowerSeries.map_X,map_pW]

def pSeriesValue {R : Type*} [CommRing R] (p : ℕ) (D : ℤ[X]) (T : ℤ) : R :=
  pDiff p p + (p : R)*∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : R)*pDiff p k -
    (T : R)*PowerSeries.coeff p ((1+(PowerSeries.X : PS R))^(2*p)*pH)

lemma pSeriesValue_residue (p : ℕ) [Fact p.Prime] (h3 : 3<p) (D : ℤ[X]) (T : ℤ)
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D)
    (hT : (T : ZMod (p^2)) = (kappa p : ZMod (p^2))*3^(p-1)) :
    pSeriesValue (R := ZMod (p^2)) p D T = 2-2*(kappa p : ZMod (p^2))*3^(p-1) := by
  let R := ZMod (p^2)
  let r := modSquareReduction p
  let c : R := (kappa p : R)
  let a := triDeviation p D 1
  let q : ℤ := ((3 : ℤ)^(p-1)-1)/(p : ℤ)
  have hp := Fact.out (p := p.Prime)
  have hm := prime_mod_three p hp h3
  have hpW : pDiff (R := R) p p = -1 := by
    dsimp only [pDiff]
    rw [show p+p=2*p by omega,coeff_pW_binom_terminal p hp.pos hm,𝓬           ,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := (pW : PS R)),
      coeff_pW_zero,mul_zero,zero_sub]
  have hA := (triDeviation_square p h3 D hD).1
  simp only [𝒸           ,𝒶               ] at hA
  change (p : R)*(a : R)=(p : R)*(c*(q:R)) at hA
  have hs : r (∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : R)*pDiff p k) = r (-3*c*(a : R)) := by
    simp only [map_sum,map_mul,map_pDiff,map_intCast,map_ofNat,map_neg,c]
    have he : (∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : ZMod p)*pDiff p k) =
        (-3 : ZMod p)*(kappa p : ZMod p)*(a : ZMod p) -
          2*∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : ZMod p)*(pWval k : ZMod p) := by
      dsimp only [a,triDeviation]
      simp only [one_pow,one_mul,𝓷           ,𝒸           ,𝒲             ,← 𝓂                     ]
      apply 𝒢                rfl
      intro k hk
      have hk' := 𝒥.mp              hk
      have h := pW_binom_diff_field p k h3 (by omega) hk'.2
      change pDiff (R := ZMod p) p k = _ at h
      rw [h]
      ring
    rw [he,pW_harmonic_zero p h3 D hD,mul_zero,sub_zero]
  have hLift := mul_prime_reduction p _ _ hs
  simp only [pSeriesValue,hpW,hLift,pH_residue p h3,hT]
  change -1 + (p : R)*(-3*c*(a : R)) - c*(3 : R)^(p-1)*(2-3*c) = 2-2*c*3^(p-1)
  have hq := congrArg (𝒜               R) (cyclotomic_quotients p h3).2.1
  simp only [map_mul,map_sub,map_pow,map_one,map_ofNat,𝒦                  ,𝒶               ] at hq
  change (p : R)*(q : R) = 3^(p-1)-1 at hq
  have hc : c^2=1 := by
    dsimp only [c]
    rcases hm with hm | hm <;> norm_num [kappa,hm]
  linear_combination -3*c*hA - 3*c^2*hq + 3*hc

end
end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T)
open scoped BigOperators

noncomputable section

lemma triSum_sub_last {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    triSum (n+1) z-(T n : R)=z*∑ j ∈ 𝒯            n, (T j : R)*z^(n-1-j) := by
  unfold triSum
  simp only [coeff_tri_middle, T, 𝒶               , 𝓿                 ]
  rw [𝓓                    ,𝓬           ,pow_zero,mul_one,add_sub_cancel_right,𝒲             ]
  apply 𝒢                rfl
  intro j hj
  have h := 𝒳.mp                hj
  rw [show n-j=(n-1-j)+1 by omega,pow_succ]
  ring

lemma chebS_pair {R : Type*} [CommRing R] (a b : R) (hab : a*b=1) (n : ℕ) :
    (a-b)*(chebS R (n:ℤ)).eval (a+b)=a^(n+1)-b^(n+1) := by
  have h (n : ℕ) : (a-b)*(chebS R (n:ℤ)).eval (a+b)=a^(n+1)-b^(n+1) ∧
      (a-b)*(chebS R (↑(n+1):ℤ)).eval (a+b)=a^(n+1+1)-b^(n+1+1) := by
    induction n with
    | zero => simp [𝒵                          ,𝓁                         ]; ring
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : chebS R (↑(n+1+1):ℤ)=X*chebS R (↑(n+1):ℤ)-chebS R (n:ℤ) := by
        simp only [𝓍            ,show (n:ℤ)+1+1=(n:ℤ)+2 by ring]
        exact 𝒾                              R (n:ℤ)
      rw [hn,eval_sub,eval_mul,eval_X,mul_sub,mul_left_comm (a-b),ih.2,ih.1]
      simp only [pow_succ a (n+1+1),pow_succ b (n+1+1),pow_succ a (n+1),pow_succ b (n+1)]
      linear_combination (a^(n+1)-b^(n+1))*hab
  exact (h n).1

lemma pPart_exact (p : ℕ) (hp : 0<p) (D : ℤ[X])
    (hD : tri (X : ℤ[X])^p-tri (X^p)=C (p : ℤ)*D) :
    binMoment p (pPart (p-1))=pSeriesValue (R := ℤ) p D (T (p-1)) := by
  let x := (hMono 1 : HS ℤ)
  let y := (hMono (-1) : HS ℤ)
  let z := hA ℤ - 1
  let f := powerToHahn ℤ
  let W := f (pW : PS ℤ)
  let H := f (pH : PS ℤ)
  let B : PS ℤ := (1+PowerSeries.X)^(2*p)
  have hxy : x*y=1 := by
    change (hMono 1*hMono (-1):HS ℤ)=1
    rw [← hMono_add]; norm_num
  have hx : f PowerSeries.X = x := HahnSeries.ofPowerSeries_X
  have hz : z-1=x+y := by dsimp [z,hA,x,y]; ring
  have hW : (x-y)*W=H := by
    have he := congrArg f (pW_mul_clear (R := ℤ))
    simp only [map_mul,map_sub,map_pow,map_one,hx] at he
    change (x^2-1)*W=x*H at he
    linear_combination y*he - (x*W-H)*hxy
  have hH : H*z = hA ℤ-4 := by
    let U := f (PowerSeries.map (𝒜               ℤ) triInv)
    have he := congrArg f (mapped_triInv (R := ℤ))
    simp only [tri,map_add,map_pow,map_mul,map_one,hx] at he
    change (1+x+x^2)*U=1 at he
    have hh : H=(1-x)^2*U := by dsimp [H,pH,U]; rw [map_mul,map_pow,map_sub,map_one,hx]
    rw [hh]
    have hz' : z=(1+x+x^2)*y := by dsimp [z,hA]; change x+2+y-1=_; linear_combination -(1+x)*hxy
    rw [hz']
    change (1-x)^2*U*((1+x+x^2)*y)=x+2+y-4
    linear_combination (1-x)^2*y*he+(x-2)*hxy
  have hP : (pPart (p-1)).eval₂ HahnSeries.C (hA ℤ) = H*(triSum p z-(T (p-1) : HS ℤ)) := by
    have he := triSum_sub_last (p-1) z
    rw [show p-1+1=p by omega] at he
    rw [he]
    have hT (j : ℕ) : (C (T j : ℤ)).eval₂ HahnSeries.C (hA ℤ)=(T j : HS ℤ) := by
      rw [eval₂_C]
      exact map_natCast (HahnSeries.C : ℤ →+* HS ℤ) (T j)
    simp only [pPart,eval₂_mul,eval₂_sub,eval₂_X,eval₂_ofNat,eval₂_finsetSum,eval₂_one,eval₂_pow,hT]
    change (hA ℤ-4)*_ = H*(z*_)
    rw [← mul_assoc,hH]
  have hS := triSum_expansion p hp z D hD
  rw [hz] at hS
  have hWS : H*(triSum p z) = W*(x^p-y^p) + (p : HS ℤ)*
      ∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : HS ℤ)*(W*(x^k-y^k)) := by
    have hB (k : ℕ) (hk : k>0) : H*(chebS (HS ℤ) (↑(k-1):ℤ)).eval (x+y)=W*(x^k-y^k) := by
      rw [← hW,show (x-y)*W*(chebS (HS ℤ) (↑(k-1):ℤ)).eval (x+y)=
        W*((x-y)*(chebS (HS ℤ) (↑(k-1):ℤ)).eval (x+y)) by ring,
        chebS_pair x y hxy,show k-1+1=k by omega]
    rw [hS,mul_add,hB p hp]
    congr 1
    rw [mul_left_comm,𝒲             ]
    congr 1
    apply 𝒢                rfl
    intro k hk
    rw [mul_left_comm,hB k (by have := (𝒥.mp              hk).1; omega)]
  rw [binMoment_hahn,hP,hA_shift,mul_sub,hWS,mul_sub,mul_add,HahnSeries.coeff_sub,HahnSeries.coeff_add]
  have hB : f B=(1+hMono 1)^(2*p) := by dsimp [B]; rw [map_pow,map_add,map_one,hx]
  have hd (k : ℕ) (hk : k≤p) :
      ((1+hMono 1)^(2*p)*(W*(x^k-y^k))).coeff (p:ℤ) = pDiff (R := ℤ) p k := by
    rw [← hB,show x^k=hMono (k:ℤ) by change (hMono 1 : HS ℤ)^k=_; rw [hMono_pow,mul_one],
      show y^k=hMono (-(k:ℤ)) by change (hMono (-1) : HS ℤ)^k=_; rw [hMono_pow,mul_neg_one],
      show f B*(W*(hMono (k:ℤ)-hMono (-(k:ℤ)))) =
        hMono (k:ℤ)*f (B*pW)-hMono (-(k:ℤ))*f (B*pW) by rw [map_mul]; change _ = _; dsimp only [W]; ring,
      HahnSeries.coeff_sub,coeff_hMono_mul_power _ _ _ (by omega),coeff_hMono_mul_power _ _ _ (by omega)]
    simp [pDiff,B,show ((p:ℤ)-(k:ℤ)).toNat=p-k by omega,
      show ((p:ℤ)+(k:ℤ)).toNat=p+k by omega]
  rw [hd p (le_refl p)]
  have h2 : (1+hMono 1)^(2*p)*((p:HS ℤ)*∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : HS ℤ)*(W*(x^k-y^k))) =
      (p:HS ℤ)*∑ k ∈ 𝒞          1 p, (D.coeff (p+k) : HS ℤ)*((1+hMono 1)^(2*p)*(W*(x^k-y^k))) := by
    rw [mul_left_comm,𝒲             ]
    congr 1
    apply 𝒢                rfl
    intro k hk
    ring
  rw [h2,← map_natCast (HahnSeries.C : ℤ →+* HS ℤ)]
  simp only [HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,HahnSeries.coeff_sum]
  have h3' : (∑ k ∈ 𝒞          1 p, ((D.coeff (p+k) : HS ℤ)*((1+hMono 1)^(2*p)*(W*(x^k-y^k)))).coeff (p:ℤ)) =
      ∑ k ∈ 𝒞          1 p, D.coeff (p+k)*pDiff p k := by
    apply 𝒢                rfl
    intro k hk
    rw [← map_intCast (HahnSeries.C : ℤ →+* HS ℤ),HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul,
      hd k (𝒥.mp              hk).2.le,𝔈          ]
  have h4 : f B*(H*(T (p-1) : HS ℤ)) = HahnSeries.C (T (p-1) : ℤ)*f (B*pH) := by
    rw [map_mul,map_natCast]
    dsimp only [H]
    ring
  rw [h3',← hB,h4,HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul]
  rw [LaurentSeries.coeff_coe_powerSeries]
  rfl

end
end A181147Lift

namespace A181147Lift

open Polynomial
open LaurentPolynomial (T)
open scoped BigOperators

noncomputable section

def negExponent : ℤ ≃+ ℤ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add

def reverseLP (R : Type*) [CommRing R] : LP R ≃+* LP R := AddMonoidAlgebra.mapDomainRingEquiv R negExponent

@[simp] lemma reverseLP_T {R : Type*} [CommRing R] (n : ℤ) : reverseLP R (T n : LP R) = T (-n) := by
  exact AddMonoidAlgebra.mapDomainRingEquiv_single negExponent _ _

lemma coeff_reverseLP_zero {R : Type*} [CommRing R] (F : LP R) : (reverseLP R F).coeff 0=F.coeff 0 := by
  rw [reverseLP,AddMonoidAlgebra.coeff_mapDomainRingEquiv,Finsupp.equivMapDomain_apply]
  rfl

def qCleared {R : Type*} [CommRing R] (p : ℕ) (x y : R) : R :=
  y^p*(1+x)^(2*p-1)*(x*(1-3*x)*shortTri (p-1) (-1-3*x))

lemma map_shortTri {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (a : R) :
    f (shortTri n a) = shortTri n (f a) := by
  simp only [shortTri,map_sum,map_mul,map_natCast,map_pow]

lemma map_qCleared {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (x y : R) :
    f (qCleared p x y) = qCleared p (f x) (f y) := by
  simp only [qCleared,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,map_neg,map_shortTri]

lemma qCleared_pair {R : Type*} [CommRing R] [IsDomain R] (p : ℕ) (hp : 0<p) (x y : R) (hxy : x*y=1)
    (hx : 1+x≠0) :
    (x+y+2)^p * (qPart (p-1)).eval₂ (𝒜               R) (x+y+2) = 6*(qCleared p x y+qCleared p y x) := by
  let A := x+y+2
  have ha : A=y*(1+x)^2 := by dsimp [A]; linear_combination -(2+x)*hxy
  have hb : A=x*(1+y)^2 := by dsimp [A]; linear_combination -(2+y)*hxy
  have hxy' : 1+x=x*(1+y) := by linear_combination -hxy
  have hpow (z : R) : (1+z)^(2*p) = (1+z)^(2*p-1)*(1+z) := by
    rw [← pow_succ,show 2*p-1+1=2*p by omega]
  have h1 : (1+x)*qCleared p x y=A^p*(x*(1-3*x)*shortTri (p-1) (-1-3*x)) := by
    rw [qCleared,ha,mul_pow,← pow_mul,hpow]
    ring
  have h2 : (1+x)*qCleared p y x=A^p*((1-3*y)*shortTri (p-1) (-1-3*y)) := by
    rw [qCleared,hb,mul_pow,← pow_mul,hpow,hxy']
    linear_combination x^p*(1+y)^(2*p-1)*(1+y)*(1-3*y)*shortTri (p-1) (-1-3*y)*hxy
  apply mul_left_cancel₀ hx
  change (1+x)*(A^p*(qPart (p-1)).eval₂ (𝒜               R) A) = _
  rw [mul_left_comm (1+x),qPart_eval_clear x y hxy,show (1+x)*(6*(qCleared p x y+qCleared p y x))=
      6*((1+x)*qCleared p x y+(1+x)*qCleared p y x) by ring,h1,h2]
  ring

def qIntegral (p : ℕ) : ℤ :=
  let F : ℤ[X] := triSum p (-1-3*X)-C (OMA.S_oeis_a181147.T (p-1) : ℤ)
  PowerSeries.coeff p ((1+(PowerSeries.X : PS ℤ))^(2*p)*(bSeries*(F : PS ℤ)))

lemma qIntegral_as_cleared (p : ℕ) (hp : 0<p) :
    qIntegral p = (qCleared p (T 1 : LP ℤ) (T (-1))).coeff 0 := by
  let x := (PowerSeries.X : PS ℤ)
  let S : PS ℤ := shortTri (p-1) (-1-3*x)
  let f := powerToHahn ℤ
  let z := (hMono 1 : HS ℤ)
  have hf : 𝓗                                   (R := ℤ)
      (triSum p (-1-3*(X : ℤ[X]))-C (OMA.S_oeis_a181147.T (p-1) : ℤ)) = (-1-3*x)*S := by
    have H := triSum_sub_last (p-1) (-1-3*x)
    rw [show p-1+1=p by omega] at H
    change triSum p (-1-3*x)-(OMA.S_oeis_a181147.T (p-1) : PS ℤ) = _ at H
    simp only [triSum,map_sum,map_mul,map_pow,map_sub,map_neg,map_intCast,map_ofNat,map_one,
      𝒪                                        ,𝓩               ] at H ⊢
    have hC : (↑(C (OMA.S_oeis_a181147.T (p-1) : ℤ)) : PS ℤ) = (OMA.S_oeis_a181147.T (p-1) : PS ℤ) := by
      rw [𝔔               ]
      exact map_natCast (PowerSeries.C : ℤ →+* PS ℤ) _
    rw [hC]
    exact H
  have hB := bSeries_clear (R := ℤ)
  dsimp only at hB
  change (1+x)*(1+3*x)*bSeries=x*(3*x-1) at hB
  have he : (1+x)^(2*p)*(bSeries*((-1-3*x)*S)) =
      (1+x)^(2*p-1)*(x*(1-3*x)*S) := by
    conv_lhs => rw [show 2*p=(2*p-1)+1 by omega,pow_succ]
    linear_combination -(1+x)^(2*p-1)*S*hB
  unfold qIntegral
  dsimp only
  rw [← 𝒪                                        ,hf]
  change PowerSeries.coeff p ((1+x)^(2*p)*(bSeries*((-1-3*x)*S))) = _
  rw [he,← coeff_laurentToHahn,map_qCleared,laurentToHahn_T,laurentToHahn_T]
  have h : qCleared p z (hMono (-1)) = hMono (-(p:ℤ))*f ((1+x)^(2*p-1)*(x*(1-3*x)*S)) := by
    have hx : f x=z := HahnSeries.ofPowerSeries_X
    have hS : f S=shortTri (p-1) (-1-3*z) := by
      simp only [S,map_shortTri,map_sub,map_mul,map_neg,map_one,map_ofNat,hx]
    simp only [qCleared,hMono_pow,mul_neg_one,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,hx,hS,mul_assoc]
  change _ = (qCleared p z (hMono (-1))).coeff 0
  rw [h,show (0:ℤ)=(0:ℕ) by rfl,coeff_hMono_mul_power _ _ _ (by omega)]
  simp

lemma qPart_exact (p : ℕ) (hp : 0<p) : binMoment p (qPart (p-1))=12*qIntegral p := by
  let x := (T 1 : LP ℤ)
  let y := (T (-1) : LP ℤ)
  have hxy : x*y=1 := by
    change (T 1*T (-1) : LP ℤ)=1
    rw [← LaurentPolynomial.T_add]; norm_num
  have hx : 1+x≠0 := by
    intro h
    have H := congrArg (fun F : LP ℤ => F.coeff 0) h
    change ((1+AddMonoidAlgebra.single (1:ℤ) 1 : LP ℤ)).coeff 0=0 at H
    simp [AddMonoidAlgebra.coeff_add] at H
  have he := qCleared_pair p hp x y hxy hx
  have hA' : x+y+2=laurentBase ℤ := by simp [laurentBase,x,y]; ring
  have hh : 𝒜               (LP ℤ)=LaurentPolynomial.C := Subsingleton.elim _ _
  rw [hA',hh] at he
  have hr : reverseLP ℤ (qCleared p x y)=qCleared p y x := by
    have H := map_qCleared (reverseLP ℤ).toRingHom p x y
    simpa [x,y,reverseLP_T] using H
  have hc : (qCleared p y x).coeff 0=(qCleared p x y).coeff 0 := by rw [← hr,coeff_reverseLP_zero]
  unfold binMoment
  rw [he,← map_ofNat (LaurentPolynomial.C : ℤ →+* LP ℤ),show LaurentPolynomial.C (6:ℤ)=AddMonoidAlgebra.single 0 6 by rfl,
    AddMonoidAlgebra.coeff_single_mul_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  have hOne := qIntegral_as_cleared p hp
  change qIntegral p = (qCleared p x y).coeff 0 at hOne
  simp only [neg_zero,zero_add,hc,← hOne]
  ring

end
end A181147Lift

namespace A181147Lift

lemma component_assembly (p : ℕ) [Fact p.Prime] (h3 : 3 < p)
    (z P Q : ℤ) (T : ℕ)
    (hExact : 2*z = 11*(𝒴                p : ℤ)*T + 5*P + 12*Q)
    (hT : (T : ZMod (p^2)) = (kappa p : ZMod (p^2))*3^(p-1))
    (hP : (P : ZMod (p^2)) = 2 - 2*(kappa p : ZMod (p^2))*3^(p-1))
    (hQ : (Q : ZMod (p^2)) = -2*(kappa p : ZMod (p^2))*(3^(p-1)-1)) :
    (p : ℤ)^2 ∣ z - (5+6*jacobiSym (p : ℤ) 3*(2-3^(p-1))) := by
  have hp := Fact.out (p := p.Prime)
  have h2u : IsUnit (2 : ZMod (p^2)) := by
    change IsUnit ((2 : ℕ) : ZMod (p^2))
    apply (𝓴                       2 (p^2)).mpr
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h
      rcases (hp.eq_two_or_odd) with h' | h'
      · omega
      · omega)).pow_right _
  have h := congrArg (𝒜               (ZMod (p^2))) hExact
  simp only [map_add, map_mul, map_ofNat, 𝒦                  , 𝒶               ] at h
  have hC : (𝒴                p : ZMod (p^2))=2 := by
    rw [𝓫                                 ]
    exact choose_middle_cast_sq p hp
  rw [hC,hT,hP,hQ] at h
  have hEq : (z : ZMod (p^2)) = 5+6*(kappa p : ZMod (p^2))*(2-3^(p-1)) := by
    apply h2u.mul_left_cancel
    linear_combination h
  rw [← kappa_jacobi p hp h3] 
  have hz : (z : ZMod (p^2)) = ((5+6*kappa p*(2-3^(p-1)) : ℤ) : ZMod (p^2)) := by
    push_cast
    exact hEq
  have hm := (𝓚                           _ _ _).mp hz
  exact Int.modEq_iff_dvd.mp hm.symm

end A181147Lift

namespace A181147Lift

open Polynomial
open OMA.S_oeis_a181147 (T a)
open scoped BigOperators

noncomputable section

lemma map_triSum {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (z : R) :
    f (triSum p z) = triSum p (f z) := by
  simp only [triSum,map_sum,map_mul,map_intCast,map_pow]

lemma map_pSeriesValue {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : ℕ) (D : ℤ[X]) (t : ℤ) :
    f (pSeriesValue (R := R) p D t)=pSeriesValue (R := S) p D t := by
  simp only [pSeriesValue,map_add,map_sub,map_mul,map_sum,map_natCast,map_intCast,map_pDiff,
    ← PowerSeries.coeff_map,map_pow,map_one,PowerSeries.map_X,map_pH]

lemma component_P (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (binMoment p (pPart (p-1)) : ZMod (p^2)) = 2-2*(kappa p : ZMod (p^2))*3^(p-1) := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨D,hD⟩ := tri_lift_exists p
  rw [pPart_exact p hp.pos D hD]
  change (𝒜               (ZMod (p^2))) (pSeriesValue p D (T (p-1) : ℤ)) = _
  rw [map_pSeriesValue]
  apply pSeriesValue_residue p h3 D _ hD
  rw [← show (tri (X : ℤ[X])^(p-1)).coeff (p-1) = (T (p-1) : ℤ) from coeff_tri_middle (p-1),kappa_jacobi p hp h3]
  exact tri_pred_mod_square p h3

lemma component_Q (p : ℕ) [Fact p.Prime] (h3 : 3<p) :
    (qIntegral p : ZMod (p^2)) = -2*(kappa p : ZMod (p^2))*(3^(p-1)-1) := by
  let R := ZMod (p^2)
  let r := 𝒜               R
  let F : ℤ[X] := triSum p (-1-3*X)-C (T (p-1) : ℤ)
  change r (PowerSeries.coeff p ((1+(PowerSeries.X : PS ℤ))^(2*p)*(bSeries*(F : PS ℤ)))) = _
  rw [← PowerSeries.coeff_map]
  simp only [map_mul,map_pow,map_add,map_one,PowerSeries.map_X,map_bSeries]
  have hf : PowerSeries.map r (F : PS ℤ) = ((F.map r : R[X]) : PS R) := by
    ext n
    rw [PowerSeries.coeff_map,𝒷                   ,𝒷                   ,coeff_map]
  rw [hf]
  have hF : F.map r = triSum p (-1-3*X)-C ((tri (X : ℤ[X])^(p-1)).coeff (p-1) : R) := by
    have hQ := map_triSum (𝓏                     r) p (-1-3*(X : ℤ[X]))
    change (triSum p (-1-3*(X : ℤ[X]))).map r = triSum p ((-1-3*(X : ℤ[X])).map r) at hQ
    simp only [𝓘                 ,𝓧                 ,𝓊                 ,𝓢                   ,𝓲                 ,map_X] at hQ
    have hTri : (tri (X : ℤ[X])^(p-1)).coeff (p-1) = (T (p-1) : ℤ) := coeff_tri_middle _
    dsimp only [F]
    rw [𝓘                 ,hQ,hTri,𝔍               ]
    rfl
  rw [hF]
  exact q_series_residue p h3

lemma a181147_supercongruence (p : ℕ) (hp : p.Prime) (h3 : 3<p) :
    ∃ z : ℤ, a p = z ∧ ((p : ℤ)^2 ∣ z-(5+6*jacobiSym (p : ℤ) 3*(2-3^(p-1)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : p-1+1=p := by omega
  obtain ⟨m,hm,ha⟩ := OMA.R_oeis_a181147_R1.positive_integer (p-1)
  rw [hN] at ha
  refine ⟨m, by exact_mod_cast ha, ?_⟩
  apply component_assembly p h3 (m:ℤ) (binMoment p (pPart (p-1))) (qIntegral p) (T (p-1))
  · have H := univariate_lift_split (p-1)
    rw [hN,ha,qPart_exact p hp.pos] at H
    exact_mod_cast H.symm
  · have H := tri_pred_mod_square p h3
    rw [coeff_tri_middle,𝒶               ,← kappa_jacobi p hp h3] at H
    exact H
  · exact component_P p h3
  · exact component_Q p h3

theorem a181147_full :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ a n = m) ∧
      ∀ p : ℕ, p.Prime → 3 < p → ∃ z : ℤ, a p = z ∧
        ((p : ℤ) ^ 2 ∣ z - (5 + 6 * jacobiSym p 3 * (2 - 3 ^ (p - 1)))) := by
  constructor
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
    exact OMA.R_oeis_a181147_R1.positive_integer k
  · exact a181147_supercongruence

end
end A181147Lift

theorem OMA.solution : OMA.R_oeis_a181147_R1.H2 :=
  fun p hp h3 _ => A181147Lift.a181147_supercongruence p hp h3
