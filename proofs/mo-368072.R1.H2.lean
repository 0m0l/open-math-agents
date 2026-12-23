import OMAReductions.R_mo_368072_R1
import Mathlib
-- Source: accepted upstream proofs/mo-368072.lean and proofs/mo-368072.R1.H1.lean, vendored with internal-name compression.
-- Credit: mjkang-estrella (parent proof), Cameron-Lyons (H1 proof); H2 composition by markbentzjr/devin-cli.
abbrev Zm := ZMod
abbrev Ps := PowerSeries
abbrev Mv := MvPolynomial
section
namespace aQ
def domb (k:ℕ):ℤ :=
 ∑ j ∈ Finset.range (k+1),
   ((k.choose j:ℤ)^2*((2*k - 2*j).choose (k - j))*((2*j).choose j))
def clf (m:ℕ):ℤ :=
 2^m * ∑ k ∈ Finset.range (m+1),
   ((m.choose k:ℤ)*((2*k).choose k)*((2*(m - k)).choose (m - k)))
def hankelDet (f:ℕ → ℤ) (p:ℕ):ℤ :=
 (Matrix.of fun i j:Fin p=>f (i.val+j.val)).det
def a (p:ℕ):ℤ:=hankelDet domb p
abbrev MainStmt:Prop :=
   (∀ p:ℕ,p.Prime → p % 3=1 → ∀ x y:ℤ,(p:ℤ)=x^2+3*y^2 →
       a p ≡ (-1)^((p - 1) / 2)*(4*x^2 - 2*p) [ZMOD (p:ℤ)^2]) ∧
     (∀ p:ℕ,p.Prime → p % 3=2 → a p ≡ 0 [ZMOD (p:ℤ)^2])
end aQ
section
noncomputable section
namespace aa
open MvPolynomial
abbrev P:=Mv (Fin 3) ℤ
abbrev a:P:=X 0
abbrev b:P:=X 1
abbrev h:P:=X 2
abbrev z:P:=a^3-b^3
def D:Derivation ℤ P P :=
 mkDerivation ℤ ![a*h,b*h+z,h^2+b*z]
def R:Derivation ℤ P P :=
 mkDerivation ℤ ![a^2-b,4*(a*b-h),6*(a*h-b^2)]
@[simp] private theorem v0 {T:Type*} (x y z:T) : ![x,y,z] (0:Fin 3)=x:=rfl
@[simp] private theorem v1 {T:Type*} (x y z:T) : ![x,y,z] (1:Fin 3)=y:=rfl
@[simp] private theorem v2 {T:Type*} (x y z:T) : ![x,y,z] (2:Fin 3)=z:=rfl
end aa
end
end
section
noncomputable section
namespace ay
open MvPolynomial aa
def bg:Fin 3 → ℤ:= ![2,4,6]
theorem ram_coordinates (i:Fin 3) :
   IsWeightedHomogeneous bg (R (X i)) (bg i+2):=by
 have x:IsWeightedHomogeneous bg a 2:=isWeightedHomogeneous_X ℤ bg 0
 have y:IsWeightedHomogeneous bg b 4:=isWeightedHomogeneous_X ℤ bg 1
 have h' : IsWeightedHomogeneous bg h 6:=isWeightedHomogeneous_X ℤ bg 2
 have c (n:ℤ):IsWeightedHomogeneous bg (C n:P) 0:=isWeightedHomogeneous_C _ _
 fin_cases i
 · change IsWeightedHomogeneous bg (R (X 0)) 4
   rw [aa.R,mkDerivation_X]
   exact (x.pow 2).sub y
 · change IsWeightedHomogeneous bg (R (X 1)) 6
   rw [aa.R,mkDerivation_X]
   exact (c 4).mul ((x.mul y).sub h')
 · change IsWeightedHomogeneous bg (R (X 2)) 8
   rw [aa.R,mkDerivation_X]
   exact (c 6).mul ((x.mul h').sub (y.pow 2))
theorem ram_partial (P:aa.P) :
   R P = ∑ i:Fin 3,R (X i)*pderiv i P:=by
 let D:Derivation ℤ aa.P aa.P :=
   ∑ i:Fin 3,R (X i) • pderiv i
 have eq:aa.R=D:=by
   apply derivation_ext
   intro i
   fin_cases i <;> simp [D,Fin.sum_univ_three,Derivation.add_apply,Derivation.smul_apply,
     smul_eq_mul]
 calc
   _=D P:=congrArg (fun U:Derivation ℤ aa.P aa.P=>U P) eq
   _=_:=by
     change (∑ i:Fin 3,R (X i) • pderiv i) P=_
     simp [Fin.sum_univ_three,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul]
theorem ram_raises_weight {P:aa.P} {w:ℤ}
   (hp:IsWeightedHomogeneous bg P w) :
   IsWeightedHomogeneous bg (R P) (w+2):=by
 rw [ram_partial]
 apply IsWeightedHomogeneous.sum
 intro i _
 have e:=(ram_coordinates i).mul (hp.pderiv (i:=i) (n':=w-bg i) (by omega))
 convert e using 1
 omega
theorem ram_iterated_weight (n:ℕ) :
   IsWeightedHomogeneous bg (R^[n] a) (2*((n:ℤ)+1)):=by
 induction n with
 | zero=>exact isWeightedHomogeneous_X ℤ bg 0
 | succ n ih =>
   rw [Function.iterate_succ_apply']
   convert ram_raises_weight ih using 1
   push_cast
   ring
end ay
end
end
section
noncomputable section
namespace ay
open Finset MvPolynomial
variable {K T:Type*} [CommRing K] [CommRing T]
abbrev dS (K:Type*) [CommRing K]:=Mv (Fin 2) K
def ck:Fin 2 → ℤ:= ![4,6]
def fU (k:ℕ) (P:aa.P) (A D:dS K):dS K :=
 ∑ e ∈ P.support,C ((coeff e P:ℤ):K) *
   A^(k-e 0)*D^(e 0)*(X 0)^(e 1)*(X 1)^(e 2)
theorem ram_exponents {k:ℕ} {P:aa.P} (h:IsWeightedHomogeneous bg P (2*(k:ℤ)))
   {e} (he:e ∈ P.support):2*e 0+4*e 1+6*e 2=2*k:=by
 have eq:=h (mem_support_iff.mp he)
 rw [Finsupp.weight_eq_sum,Fin.sum_univ_three] at eq
 simp only [bg,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,nsmul_eq_mul] at eq
 change (e 0:ℤ)*2+(e 1:ℤ)*4+(e 2:ℤ)*6=2*(k:ℤ) at eq
 omega
theorem expand_product (x y z:T) (e:Fin 3 →₀ ℕ) :
   ∏ i ∈ e.support,(![x,y,z] i)^(e i)=x^(e 0)*y^(e 1)*z^(e 2):=by
 have h : ∏ i ∈ e.support,(![x,y,z] i)^(e i) = ∏ i:Fin 3,(![x,y,z] i)^(e i):=by
   apply prod_subset (subset_univ _)
   intro i _ hi
   simp [Finsupp.notMem_support_iff.mp hi]
 simpa [Fin.prod_univ_three,mul_assoc] using h
theorem cleared_eval (k:ℕ) (P:aa.P) (hP:IsWeightedHomogeneous bg P (2*(k:ℤ)))
   (A D:dS K) (f:K →+* T) (x y z:T)
   (hz:eval₂ f ![x,y] D=eval₂ f ![x,y] A*z) :
   eval₂ f ![x,y] (fU k P A D) =
     (eval₂ f ![x,y] A)^k*eval₂ (Int.castRingHom T) ![z,x,y] P:=by
 let E:=eval₂Hom f ![x,y]
 change E (fU k P A D)=(E A)^k*_
 rw [fU,map_sum,eval₂_eq,mul_sum]
 apply sum_congr rfl
 intro e he
 have ex:=ram_exponents hP he
 change E D=E A*z at hz
 have ex0:E (X 0)=x:=by simp [E]
 have ex1:E (X 1)=y:=by simp [E]
 have ec (c:ℤ):E (C (c:K))=(c:T):=by simp [E]
 simp only [map_mul,map_pow,ex0,ex1,ec,expand_product,Int.coe_castRingHom]
 change _*(E A)^(k-e 0)*(E D)^(e 0)*_*_=_
 rw [hz,mul_pow]
 have power:(E A)^(k-e 0)*(E A)^(e 0)=(E A)^k:=by rw [←pow_add,Nat.sub_add_cancel (by omega)]
 linear_combination ((coeff e P:ℤ):T)*z^(e 0)*x^(e 1)*y^(e 2)*power
theorem cleared_weight (k:ℕ) (P:aa.P) (hP:IsWeightedHomogeneous bg P (2*(k:ℤ)))
   (A D:dS K) (ha:IsWeightedHomogeneous ck A (k:ℤ))
   (hd:IsWeightedHomogeneous ck D ((k:ℤ)+2)) :
   IsWeightedHomogeneous ck (fU k P A D) ((k:ℤ)*((k:ℤ)+2)):=by
 apply IsWeightedHomogeneous.sum
 intro e he
 have ex:=ram_exponents hP he
 have h0:=isWeightedHomogeneous_C ck ((coeff e P:ℤ):K)
 have h1:=isWeightedHomogeneous_X K ck (0:Fin 2)
 have h2:=isWeightedHomogeneous_X K ck (1:Fin 2)
 have H:=(((h0.mul (ha.pow (k-e 0))).mul (hd.pow (e 0))).mul (h1.pow (e 1))).mul (h2.pow (e 2))
 convert H using 1
 simp only [ck,Matrix.cons_val_zero,Matrix.cons_val_one,nsmul_eq_mul,Nat.cast_sub (show e 0 ≤ k by omega)]
 have t:2*(e 0:ℤ)+4*(e 1:ℤ)+6*(e 2:ℤ)=2*(k:ℤ):=by exact_mod_cast ex
 linarith
end ay
end
end
section
namespace aW
open Finset
def bc (p k n:ℕ):Zm p:= ∑ d ∈ n.divisors,(d:Zm p)^k
theorem inverse_divisor_sum {p n:ℕ} [Fact p.Prime] (hp:2<p) (hn : ¬p∣n) :
   bc p (p-2) n=(n:Zm p)^(p-2)*bc p 1 n:=by
 rw [bc,bc,Finset.mul_sum]
 rw [←Nat.sum_div_divisors n (fun d=>(d:Zm p)^(p-2))]
 apply Finset.sum_congr rfl
 intro d hd
 have dvd:=(Nat.mem_divisors.mp hd).1
 have dn:(d:Zm p)≠0:=fun h=>hn (dvd_trans ((ZMod.natCast_eq_zero_iff _ _).mp h) dvd)
 have de:(d:Zm p)^(p-2)*(d:Zm p)=1:=by
   rw [←pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one dn]
 have mul:((n/d:ℕ):Zm p)*d=n:=by rw [←Nat.cast_mul,Nat.div_mul_cancel dvd]
 rw [←mul,mul_pow,pow_one,mul_assoc,de,mul_one]
theorem depleted_multiple {p n:ℕ} [Fact p.Prime] (hp:2<p) (hn:p∣n) :
   bc p (p-2) n=bc p (p-2) (n/p):=by
 by_cases hn0:n=0
 · simp [hn0]
 have hp' : p.Prime:=Fact.out
 unfold bc
 apply Eq.symm
 apply sum_subset (Nat.divisors_subset_of_dvd hn0 (Nat.div_dvd_of_dvd hn))
 intro i hi hi'
 have ni:=(Nat.mem_divisors.mp hi).1
 have ni' : ¬i∣n/p:=fun h=>hi' (Nat.mem_divisors.mpr ⟨h,(Nat.div_ne_zero_iff_of_dvd hn).mpr ⟨hn0,hp'.ne_zero⟩⟩)
 have px:p∣i:=by
   by_contra no
   have cop:i.Coprime p:=(hp'.coprime_iff_not_dvd.mpr no).symm
   have h:i ∣ (n/p)*p:=(Nat.div_mul_cancel hn).symm ▸ ni
   exact ni' (cop.dvd_of_dvd_mul_right h)
 rw [(ZMod.natCast_eq_zero_iff _ _).mpr px,zero_pow (by omega:p-2≠0)]
theorem eisenstein_fourier {p:ℕ} [Fact p.Prime] (hp:2<p) (n:ℕ) :
   (n:Zm p)^(p-2)*bc p 1 n =
     bc p (p-2) n - (if p∣n then bc p (p-2) (n/p) else 0):=by
 by_cases hn:p∣n
 · rw [if_pos hn,(ZMod.natCast_eq_zero_iff _ _).mpr hn,zero_pow (by omega:p-2≠0),
     zero_mul,depleted_multiple hp hn,sub_self]
 · rw [if_neg hn,sub_zero,inverse_divisor_sum hp hn]
end aW
end
section
namespace aW
theorem normalized_fourier {p:ℕ} [Fact p.Prime] (hp:3 < p) (n:ℕ) :
   (-24:Zm p)*12^(p-2)*(n:Zm p)^(p-2)*bc p 1 n =
     -2*(bc p (p-2) n -
       (if p ∣ n then bc p (p-2) (n/p) else 0)):=by
 have prime:p.Prime:=Fact.out
 have unit12:(12:Zm p) ≠ 0:=by
   have unit2:(2:Zm p) ≠ 0 :=
     fun h=>Nat.not_dvd_of_pos_of_lt (by decide) (by omega:2 < p)
       ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
   have unit3:(3:Zm p) ≠ 0 :=
     fun h=>Nat.not_dvd_of_pos_of_lt (by decide) hp
       ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h))
   rw [show (12:Zm p)=2^2*3 by norm_num]
   exact mul_ne_zero (pow_ne_zero _ unit2) unit3
 have scale:(-24:Zm p)*12^(p-2) = -2:=by
   calc
     _ = -2*((12:Zm p)^(p-2)*12):=by ring
     _ = -2:=by
       rw [← pow_succ,show p-2+1=p-1 by omega,ZMod.pow_card_sub_one_eq_one unit12,mul_one]
 rw [scale,mul_assoc,eisenstein_fourier (by omega:2 < p) n]
end aW
end
section
noncomputable section
namespace ac
open PowerSeries
variable {K:Type*} [CommRing K]
def br (k n:ℕ):K:= ∑ d ∈ n.divisors,(d:K)^k
def aT (c:ℤ) (k:ℕ):Ps K :=
 mk fun n=>if n=0 then 1 else (c:K)*br k n
abbrev E2:Ps K:=aT (-24) 1
abbrev E4:Ps K:=aT 240 3
abbrev E6:Ps K:=aT (-504) 5
def theta (F:Ps K):Ps K:=12*X*derivative K F
theorem coeff_theta (n:ℕ) (F:Ps K) :
   coeff n (theta F)=(12:K)*n*coeff n F:=by
 rw [theta,mul_assoc,← map_ofNat (C:K →+* Ps K) 12,coeff_C_mul]
 cases n with
 | zero=>simp
 | succ n=>rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
theorem coeff_theta_iterate (r n:ℕ) (F:Ps K) :
   coeff n ((theta:Ps K → Ps K)^[r] F) =
     (12:K)^r*(n:K)^r*coeff n F:=by
 induction r with
 | zero=>simp
 | succ r ih=>rw [Function.iterate_succ_apply',coeff_theta,ih,pow_succ,pow_succ]; ring
def dr (K:Type*) [CommRing K]:Prop :=
 theta (E2:Ps K)=E2^2 - E4 ∧
 theta (E4:Ps K)=4*(E2*E4 - E6) ∧
 theta (E6:Ps K)=6*(E2*E6 - E4^2)
def cj:aa.P →ₐ[ℤ] Ps K :=
 MvPolynomial.aeval ![E2,E4,E6]
theorem evaluate_derivative (h:dr K) (P:aa.P) :
   cj (aa.R P)=theta (cj P:Ps K):=by
 obtain ⟨h2,h4,h6⟩:=h
 have hx (i:Fin 3):cj (aa.R (MvPolynomial.X i)) =
     theta (cj (MvPolynomial.X i):Ps K):=by
   fin_cases i <;> simpa [cj,aa.R,aa.a,
     aa.b,aa.h] using! (by first | exact h2.symm | exact h4.symm | exact h6.symm)
 induction P using MvPolynomial.induction_on with
 | C c=>simp [cj,theta]
 | add P Q hp hq=>simp only [map_add,hp,hq,theta,mul_add]
 | mul_X P i hp =>
   simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,hp,hx,theta]
   ring
theorem eval_iterate (h:dr K) (r:ℕ) :
   cj (aa.R^[r] aa.a) =
     (theta:Ps K → Ps K)^[r] E2:=by
 induction r with
 | zero=>simp [cj,aa.a]
 | succ r ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',evaluate_derivative h,ih]
def ji (p:ℕ):Ps (Zm p):=mk fun n =>
 -2*(aW.bc p (p - 2) n -
   (if p ∣ n then aW.bc p (p - 2) (n / p) else 0))
theorem fk {p:ℕ} [Fact p.Prime] (hp:3 < p) :
   (theta:Ps (Zm p) → Ps (Zm p))^[p - 2] E2=ji p:=by
 ext n
 rw [coeff_theta_iterate,E2,aT,ji,coeff_mk,coeff_mk]
 by_cases hn:n=0
 · subst n
   simp [aW.bc,zero_pow (by omega:p - 2 ≠ 0)]
 · rw [if_neg hn]
   push_cast
   change _*_*((-24:Zm p)*aW.bc p 1 n)=_
   rw [← aW.normalized_fourier hp n]
   ring
theorem eval_eq_depleted {p:ℕ} [Fact p.Prime] (hp:3 < p) (h:dr (Zm p)) :
   cj (aa.R^[p - 2] aa.a)=ji p:=by
 rw [eval_iterate h,fk hp]
end ac
end
end
section
namespace ay
open PowerSeries Finset
variable {K:Type*} [CommRing K]
noncomputable def dF (U V:Ps K) (N:ℕ) (c:ℕ → K) :
   Ps K:= ∑ j ∈ range (N+1),C (c j)*(U^j*V^(N-j))
theorem homogeneous_injective (U V:Ps K) (N:ℕ) (c:ℕ → K)
   (U0:constantCoeff U=0) (U1:IsUnit (coeff 1 U)) (V0:constantCoeff V=1)
   (zero : ∀ n ≤ N,coeff n (dF U V N c)=0) :
   ∀ i ≤ N,c i=0:=by
 obtain ⟨T,hT⟩:=X_dvd_iff.mpr U0
 have unit:IsUnit (constantCoeff T):=by
   simpa [hT] using U1
 intro i
 induction i using Nat.strong_induction_on with
 | h i ih =>
   intro hi
   have e:=zero i hi
   rw [dF,map_sum] at e
   simp only [coeff_C_mul,hT,mul_pow,mul_assoc,coeff_X_pow_mul'] at e
   rw [sum_eq_single i] at e
   · simpa [V0] using (unit.pow i).mul_left_inj.mp
       (show c i*constantCoeff T^i=0*constantCoeff T^i by simpa [V0] using e)
   · intro j hj neq
     by_cases hji:j ≤ i
     · simp [ih j (by omega) (by omega)]
     · simp [hji]
   · intro z
     exact (z (mem_range.mpr (by omega))).elim
end ay
end
section
noncomputable section
namespace ay
open PowerSeries Finset ac
variable {K:Type*} [CommRing K]
def cusp:Ps K:=E4^3 - E6^2
@[simp] theorem E4_zero:constantCoeff (E4:Ps K)=1:=by
 simp [E4,aT]
@[simp] theorem E6_zero:constantCoeff (E6:Ps K)=1:=by
 simp [E6,aT]
@[simp] theorem E4_one:coeff 1 (E4:Ps K)=240:=by
 simp [E4,aT,br]
@[simp] theorem E6_one:coeff 1 (E6:Ps K) = -504:=by
 simp [E6,aT,br]
@[simp] theorem cusp_zero:constantCoeff (cusp:Ps K)=0:=by simp [cusp]
@[simp] theorem cusp_one:coeff 1 (cusp:Ps K)=1728:=by
 simp [cusp,pow_succ,coeff_one_mul]
 ring
theorem unit1728 {p r:ℕ} (hp:p.Prime) (hp3:3 < p) (hr:0 < r) :
   IsUnit (1728:Zm (p^r)):=by
 apply (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=1728) hp hr).mpr
 have pos2:=Nat.not_dvd_of_pos_of_lt (by decide:0<2) (by omega:2 < p)
 have pos3:=Nat.not_dvd_of_pos_of_lt (by decide:0<3) hp3
 rw [show (1728:ℕ)=2^6*3^3 by decide,hp.dvd_mul]
 exact fun h=>h.elim (fun j=>pos2 (hp.dvd_of_dvd_pow j)) (fun j=>pos3 (hp.dvd_of_dvd_pow j))
end ay
end
end
section
noncomputable section
namespace ay
open PowerSeries
variable {p:ℕ} [Fact p.Prime]
def red:(Zm (p^2)) →+* Zm p:=ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) _
theorem cancel_reduction {a b:(Zm (p^2))} (ha:red a=red b):(p:(Zm (p^2)))*a=p*b:=by
 obtain ⟨n,hn⟩:=ZMod.natCast_zmod_surjective (a-b)
 have h:red (n:(Zm (p^2)))=0:=by rw [hn,map_sub,ha,sub_self]
 rw [map_natCast,ZMod.natCast_eq_zero_iff] at h
 obtain ⟨k,rfl⟩:=h
 have nil:(p:(Zm (p^2)))^2=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
 rw [←sub_eq_zero,←mul_sub,←hn,Nat.cast_mul,←mul_assoc,←sq,nil,zero_mul]
theorem frobenius_correction (F:(Ps (Zm (p^2)))) :
   (p:(Ps (Zm (p^2))))*expand p (Fact.out:p.Prime).ne_zero F=(p:(Ps (Zm (p^2))))*F^p:=by
 let ρ:=PowerSeries.map (red (p:=p))
 have frob (φ:Ps (Zm p)):expand p (Fact.out:p.Prime).ne_zero φ=φ^p:=by
   have h:=MvPowerSeries.map_frobenius_expand (σ:=Unit) p (Fact.out:p.Prime).ne_zero (f:=φ)
   simpa only [Subsingleton.elim (frobenius (Zm p) p) (RingHom.id _),MvPowerSeries.map_id,
     RingHom.id_apply,expand] using h
 have e:ρ (expand p (Fact.out:p.Prime).ne_zero F)=ρ (F^p):=by
   rw [map_pow]; exact (map_expand _ _ red F).trans (frob _)
 ext k
 rw [←map_natCast (C:(Zm (p^2)) →+* (Ps (Zm (p^2)))) p,coeff_C_mul,coeff_C_mul]
 apply cancel_reduction
 rw [← coeff_map,← coeff_map]
 exact congrArg (coeff k) e
omit [Fact p.Prime] in
theorem square_zero:(p:(Ps (Zm (p^2))))^2=0:=by
 rw [← map_natCast (C:(Zm (p^2)) →+* (Ps (Zm (p^2)))) p,←map_pow,←Nat.cast_pow,ZMod.natCast_self,map_zero]
omit [Fact p.Prime] in
theorem power_linear (u:(Ps (Zm (p^2)))) (n:ℕ):(1+(p:(Ps (Zm (p^2))))*u)^n=1+(n:(Ps (Zm (p^2))))*(p:(Ps (Zm (p^2))))*u:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [pow_succ (1+(p:(Ps (Zm (p^2))))*u) n,ih,Nat.cast_succ]
   linear_combination (n:(Ps (Zm (p^2))))*u^2*square_zero (p:=p)
theorem frobenius_numerator (A L L₂ C J:(Ps (Zm (p^2)))) (hA:A=L+(p:(Ps (Zm (p^2))))*C) (hL:L=1+(p:(Ps (Zm (p^2))))*J)
   (hg:L₂=expand p (Fact.out:p.Prime).ne_zero L) :
   A^p*expand p (Fact.out:p.Prime).ne_zero A=L₂+(p:(Ps (Zm (p^2))))*L*C^p:=by
 have a:A=1+(p:(Ps (Zm (p^2))))*(J+C):=by rw [hA,hL]; ring
 have au:A^p=1:=by rw [a,power_linear,←sq,square_zero,zero_mul,add_zero]
 rw [au,one_mul,hA,map_add,map_mul,map_natCast,←hg,frobenius_correction,hL]
 linear_combination -(J*C^p)*square_zero (p:=p)
theorem clear_ordinary (A L L₂ C J G:(Ps (Zm (p^2)))) (hA:A=L+(p:(Ps (Zm (p^2))))*C) (hL:L=1+(p:(Ps (Zm (p^2))))*J)
   (hg:L₂=expand p (Fact.out:p.Prime).ne_zero L)
   (hF:(p:(Ps (Zm (p^2))))*G=A*(A-expand p (Fact.out:p.Prime).ne_zero A)) :
   (p:(Ps (Zm (p^2))))*((A^(p-1))*G)=A^(p+1)-L₂-(p:(Ps (Zm (p^2))))*L*C^p:=by
 have ppos:=(Fact.out:p.Prime).one_le
 have e:=frobenius_numerator A L L₂ C J hA hL hg
 calc
   _=(A^(p-1))*((p:(Ps (Zm (p^2))))*G):=by ring
   _=(A^p)*(A-expand p (Fact.out:p.Prime).ne_zero A):=by
     rw [hF,←mul_assoc,←pow_succ,Nat.sub_add_cancel ppos]
   _=_:=by rw [mul_sub,←pow_succ,e]; ring
end ay
end
end
section
namespace ay
open Finset PowerSeries
variable {K S:Type*} [CommRing K] [CommRing S]
def aP (f:K →+* S) (c:ℕ → K) (n:ℕ) (x y:S):S :=
 ∑ j ∈ range (n+1),f (c j)*(x^j*y^(n-j))
def dd (c:ℕ → K) (n i:ℕ):K :=
 ∑ j ∈ range (n+1),c j*(j.choose i:K)
theorem dU (f:K →+* S) (c:ℕ → K) (n:ℕ) (x y:S) :
   aP f c n (x+y) y=aP f (dd c n) n x y:=by
 unfold aP dd
 calc
   _ = ∑ j ∈ range (n+1),∑ i ∈ range (n+1),(f (c j)*(j.choose i:S)) *
       (x^i*y^(n-i)):=by
     apply sum_congr rfl
     intro j hj
     have jn:j ≤ n:=by simpa using hj
     rw [add_pow,sum_mul,mul_sum]
     apply Eq.trans (sum_subset (s₁:=range (j+1)) (s₂:=range (n+1)) (by gcongr) _)
     · apply sum_congr rfl
       intro i hi
       by_cases ij:i ≤ j
       · have ex:j-i+(n-j)=n-i:=by omega
         rw [show f (c j)*(x^i*y^(j-i)*(j.choose i:S)*y^(n-j)) =
             (f (c j)*(j.choose i:S))*(x^i*(y^(j-i)*y^(n-j))) by ring,←pow_add,ex]
       · simp [Nat.choose_eq_zero_of_lt (by omega:j < i)]
     · intro i hi hn
       simp only [mem_range] at hn
       simp [Nat.choose_eq_zero_of_lt (by omega:j < i)]
   _=_:=by
     rw [sum_comm]
     apply sum_congr rfl
     intro i hi
     simp [map_sum,Finset.sum_mul]
theorem binary_transfer (f:K →+* S) (c d:ℕ → K) (n:ℕ)
   (U V:Ps K) (U0:constantCoeff U=0) (U1:IsUnit (coeff 1 U))
   (V0:constantCoeff V=1) (x y:S)
   (h : ∀ k ≤ n,coeff k (aP C c n (U+V) V) =
     coeff k (aP C d n (U+V) V)) :
   aP f c n x y=aP f d n x y:=by
 simp only [dU] at h
 have diff:dF U V n (fun i=>dd c n i-dd d n i) =
     aP C (dd c n) n U V - aP C (dd d n) n U V:=by
   simp [dF,aP,sub_mul,sum_sub_distrib]
 have z:=homogeneous_injective U V n _ U0 U1 V0
     (fun k hk=>by rw [diff,map_sub,h k hk,sub_self])
 calc
   _=aP f (dd c n) n (x-y) y:=by
     simpa only [sub_add_cancel] using dU f c n (x-y) y
   _=aP f (dd d n) n (x-y) y:=by
     unfold aP
     apply sum_congr rfl
     intro j hj
     rw [sub_eq_zero.mp (z j (by simpa using hj))]
   _=_:=by simpa only [sub_add_cancel] using (dU f d n (x-y) y).symm
end ay
end
section
namespace ay
open Finset PowerSeries
variable {K S:Type*} [CommRing K] [CommRing S]
noncomputable def blocks (P:(Mv (Fin 2) K)) (j:ℕ):K :=
 ∑ d ∈ P.support,if d 0 / 3=j then MvPolynomial.coeff d P else 0
theorem cd (P:(Mv (Fin 2) K)) (n:ℕ)
   (hP : ∀ d ∈ P.support,4*d 0+6*d 1=12*n)
   (f:K →+* S) (x y:S) :
   MvPolynomial.eval₂ f ![x,y] P=aP f (blocks P) n (x^3) (y^2):=by
 rw [MvPolynomial.eval₂_eq,aP]
 simp only [blocks,map_sum,sum_mul]
 rw [sum_comm]
 apply sum_congr rfl
 intro d hd
 obtain ⟨ha,hb,hj⟩:d 0=3*(d 0/3) ∧ d 1=2*(n-(d 0/3)) ∧ d 0/3≤n:=by
   have m:=hP d hd
   omega
 rw [sum_eq_single (d 0/3)]
 · have all : ∏ i ∈ d.support,(![x,y] i)^(d i) = ∏ i:Fin 2,(![x,y] i)^(d i):=by
     apply prod_subset (subset_univ _)
     intro i _ hi
     simp [Finsupp.notMem_support_iff.mp hi]
   rw [all,Fin.prod_univ_two]
   simp only [Matrix.cons_val_zero,Matrix.cons_val_one,if_true,←pow_mul,←ha,←hb]
 · intro j hj hne
   simp [Ne.symm hne]
 · exact fun z=>(z (mem_range.mpr (by omega))).elim
theorem jh {p r:ℕ} (hp:p.Prime) (hp3:3 < p) (hr:0 < r)
   (n:ℕ) (P Q:Mv (Fin 2) (Zm (p^r)))
   (hP : ∀ d ∈ P.support,4*d 0+6*d 1=12*n)
   (hQ : ∀ d ∈ Q.support,4*d 0+6*d 1=12*n)
   (hq : ∀ k ≤ n,
     coeff k (MvPolynomial.eval₂ C ![ac.E4,ac.E6] P) =
     coeff k (MvPolynomial.eval₂ C ![ac.E4,ac.E6] Q))
   (x y:Zm (p^r)) :
   MvPolynomial.eval₂ (RingHom.id _) ![x,y] P=MvPolynomial.eval₂ (RingHom.id _) ![x,y] Q:=by
 rw [cd P n hP,cd Q n hQ]
 apply binary_transfer _ _ _ _ cusp (ac.E6^2) cusp_zero
   (by simpa using unit1728 hp hp3 hr) (by simp)
 intro k hk
 simpa only [cusp,sub_add_cancel,cd P n hP,cd Q n hQ] using hq k hk
end ay
end
section
noncomputable section
namespace ay
open MvPolynomial ac
theorem bS {K:Type*} [CommRing K] (P:dS K) (k:ℕ) :
   IsWeightedHomogeneous ck P (k:ℤ) ↔
     ∀ d ∈ P.support,4*d 0+6*d 1=k:=by
 have eq (d:Fin 2 →₀ ℕ):Finsupp.weight ck d=(d 0:ℤ)*4+(d 1:ℤ)*6:=by
   rw [Finsupp.weight_eq_sum,Fin.sum_univ_two]
   rfl
 constructor
 · intro h d hd
   have t:=h (mem_support_iff.mp hd)
   rw [eq] at t
   omega
 · intro h d hd
   rw [eq]
   have t:=h d (mem_support_iff.mpr hd)
   omega
theorem gu {K:Type*} [CommRing K] (l:ℕ) (D:dS K)
   (h : ∀ d ∈ D.support,4*d 0+6*d 1=6*l+2) (y:K) :
   eval₂ (RingHom.id K) ![0,y] D=0:=by
 rw [eval₂_eq]
 apply Finset.sum_eq_zero
 intro d hd
 have law:=h d hd
 have nonzero:d 0 ≠ 0:=by omega
 have hp : ∏ i ∈ d.support,(![0,y] i)^(d i)=0:=by
   apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr nonzero)
   simp [nonzero]
 simp [hp]
variable {p:ℕ} [Fact p.Prime]
def bW:dS (Zm (p^2)) →+* (Ps (Zm (p^2))):=eval₂Hom PowerSeries.C ![E4,E6]
theorem weighted_frobenius_CM {l:ℕ} (split:p=6*l+1) (A D L M B:dS (Zm (p^2)))
   (hA : ∀ d ∈ A.support,4*d 0+6*d 1=p-1) (hD : ∀ d ∈ D.support,4*d 0+6*d 1=p+1)
   (hL : ∀ d ∈ L.support,4*d 0+6*d 1=p-1) (hM : ∀ d ∈ M.support,4*d 0+6*d 1=p^2-1)
   (hB : ∀ d ∈ B.support,4*d 0+6*d 1=p-1)
   (decomp:A=L+(p:dS (Zm (p^2)))*B) (z J:(Ps (Zm (p^2)))) (hz:bW D=bW A*z)
   (h1:bW L=1+(p:(Ps (Zm (p^2))))*J)
   (h2:bW M=PowerSeries.expand p (Fact.out:p.Prime).ne_zero (bW L))
   (hf:(p:(Ps (Zm (p^2))))*eval₂ (Int.castRingHom (Ps (Zm (p^2)))) ![z,E4,E6] (aa.R^[p-2] aa.a) =
     bW A*(bW A-PowerSeries.expand p (Fact.out:p.Prime).ne_zero (bW A)))
   (y:(Zm (p^2))) :
   let e:=eval₂Hom (RingHom.id (Zm (p^2))) ![0,y]
   let g:=eval₂ (Int.castRingHom (Zm (p^2))) ![0,0,y] (aa.R^[p-2] aa.a)
   (p:(Zm (p^2)))*g*(e A)^(p-1)=(e A)^(p+1)-e M-(p:(Zm (p^2)))*e L*(e B)^p:=by
 let P:=aa.R^[p-2] aa.a
 let F:=fU (p-1) P A D
 let U:=A^(p+1)-M-(p:dS (Zm (p^2)))*L*B^p
 have hp:=(Fact.out:p.Prime).one_lt
 have small:3<p:=by omega
 have weight:IsWeightedHomogeneous bg P (2*((p-1:ℕ):ℤ)):=by
   convert ram_iterated_weight (p-2) using 1
   omega
 have ka:=(bS _ _).2 hA
 have kd:=(bS _ _).2 hD
 have kl:=(bS _ _).2 hL
 have km:=(bS _ _).2 hM
 have kb:=(bS _ _).2 hB
 have dwt:((p+1:ℕ):ℤ)=((p-1:ℕ):ℤ)+2:=by omega
 rw [dwt] at kd
 let n:=l*(3*l+1)
 have pn:p^2-1=12*n:=by
   have ar:p^2=12*n+1:=by dsimp [n]; rw [split]; ring
   omega
 have kw:((p-1:ℕ):ℤ)*(((p-1:ℕ):ℤ)+2)=(12*n:ℕ):=by
   rw [←pn,Nat.cast_sub (by exact pow_pos (by omega:0 < p) 2:1 ≤ p^2),Nat.cast_sub (by omega:1 ≤ p)]
   push_cast
   ring
 have wF:=cleared_weight (p-1) P weight A D ka kd
 rw [kw] at wF
 have pc:IsWeightedHomogeneous ck (p:dS (Zm (p^2))) (0:ℤ):=by
   simpa using (isWeightedHomogeneous_C ck (p:(Zm (p^2))))
 have lhs:=pc.mul wF
 have wl : ∀ d ∈ ((p:dS (Zm (p^2)))*F).support,4*d 0+6*d 1=12*n :=
   (bS _ _).1 (by simpa [F] using lhs)
 have ws:(p+1) • ((p-1:ℕ):ℤ)=(12*n:ℕ):=by
   rw [←kw,nsmul_eq_mul]; push_cast; rw [Nat.cast_sub (by omega:1≤p)]; ring
 have wt:0+((p-1:ℕ):ℤ)+p • ((p-1:ℕ):ℤ)=(12*n:ℕ):=by
   rw [←ws]; simp; ring
 have w1:=ka.pow (p+1)
 rw [ws] at w1
 rw [pn] at km
 have w2:=(pc.mul kl).mul (kb.pow p)
 rw [wt] at w2
 have wu:=(bS U (12*n)).1 ((w1.sub km).sub w2)
 have cq:bW A=bW L+(p:(Ps (Zm (p^2))))*bW B:=by rw [decomp,map_add,map_mul,map_natCast]
 have qF:bW F=(bW A)^(p-1)*eval₂ (Int.castRingHom (Ps (Zm (p^2)))) ![z,E4,E6] P :=
   cleared_eval _ P weight A D _ _ _ _ hz
 have qr:bW ((p:dS (Zm (p^2)))*F)=bW U:=by
   simp only [U,map_mul,map_natCast,qF,map_sub,map_pow]
   exact clear_ordinary (bW A) (bW L) (bW M) (bW B) J _ cq h1 h2 hf
 have tr:=jh (Fact.out:p.Prime) small (by decide:0<2) n _ _ wl wu
   (fun j _=>congrArg (PowerSeries.coeff j) qr) 0 y
 have dz:=gu l D (by simpa [split,Nat.add_assoc] using hD) y
 have cf:=cleared_eval (p-1) P weight A D (RingHom.id (Zm (p^2))) 0 y 0 (by rw [dz,mul_zero])
 dsimp only
 change (p:(Zm (p^2)))*_*(eval₂ (RingHom.id (Zm (p^2))) ![0,y] A)^(p-1)=_
 simpa only [U,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_natCast,F,cf,mul_left_comm,mul_comm,mul_assoc,
   coe_eval₂Hom] using tr
end ay
end
end
section
namespace ad
def c (j:ℕ):ℕ:=(2*j).choose j*(3*j).choose j
def fL (p:ℕ):ℕ → Zm p
 | 0=>1
 | j+1=>fL p j*((3*(j:Zm p)+1)^2) *
     ((3*(j:Zm p)+3)*(3*(j:Zm p)+2))⁻¹
def gR (p:ℕ):ℕ → Zm p
 | 0=>1
 | j+1=>gR p j*((3*(j:Zm p)+2)^2) *
     ((3*(j:Zm p)+3)*(3*(j:Zm p)+4))⁻¹
end ad
end
section
namespace ad
open PowerSeries Finset
def eF (p:ℕ):Ps (Zm p):=PowerSeries.mk (fL p)
def Fseries (p:ℕ):Ps (Zm p):=PowerSeries.mk (gR p)
@[simp] theorem jb (p d:ℕ):coeff d (eF p)=fL p d:=coeff_mk _ _
@[simp] theorem coeff_Fseries (p d:ℕ):coeff d (Fseries p)=gR p d:=coeff_mk _ _
theorem iB {R:Type*} [CommRing R] (u:Ps R) (d:ℕ) :
   coeff d (X*derivative R u)=(d:R)*coeff d u:=by
 cases d with
 | zero=>simp
 | succ d=>rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
theorem dC (p:ℕ) [Fact p.Prime] (m:ℕ) :
   coeff m ((X*derivative (Zm p) (eF p)⁻¹)*Fseries p) =
     ∑ d ∈ range (m+1),(d:Zm p)*coeff d (eF p)⁻¹*gR p (m-d):=by
 rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp only [iB,coeff_Fseries]
end ad
end
section
namespace ad
theorem c_factorial (j:ℕ):c j*j.factorial^3=(3*j).factorial:=by
 have h2:=Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
 have h3:=Nat.choose_mul_factorial_mul_factorial (show j ≤ 3*j by omega)
 rw [show 2*j-j=j by omega] at h2
 rw [show 3*j-j=2*j by omega] at h3
 calc
   _=((3*j).choose j*j.factorial)*((2*j).choose j*j.factorial*j.factorial):=by
     unfold c
     ring
   _=_:=by rw [h2,h3]
theorem c_step (j:ℕ):(j+1)^2*c (j+1)=3*(3*j+1)*(3*j+2)*c j:=by
 have f:=c_factorial (j+1)
 rw [Nat.factorial_succ,show 3*(j+1)=3*j+2+1 by omega,
     Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ,←c_factorial j] at f
 apply Nat.mul_right_cancel (m:=(j+1)*j.factorial^3) (by positivity)
 calc
   _=c (j+1)*((j+1)*j.factorial)^3:=by ring
   _=_:=by rw [f]; ring
end ad
end
section
namespace ad
theorem cw {p s:ℕ} (pos:0<s) (lt:s<p):(s:Zm p) ≠ 0 :=
 fun h=>Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff _ _).mp h)
theorem eB {p m:ℕ} (hp:p.Prime) (split:p=3*m+1):(27:Zm p) ≠ 0:=by
 have big:3 < p:=by have:=hp.one_lt; omega
 rw [show (27:Zm p)=3^3 by norm_num]
 let:Fact p.Prime:=⟨hp⟩
 exact pow_ne_zero _ (cw (s:=3) (by decide) big)
theorem head_ratio {p m:ℕ} (hp:p.Prime) (split:p=3*m+1) (j:ℕ) (hj:j ≤ m) :
   (c (m-j):Zm p)=(c m:Zm p)*((27:Zm p)⁻¹)^j*fL p j:=by
 let:Fact p.Prime:=⟨hp⟩
 induction j with
 | zero=>simp [fL]
 | succ j ih =>
   let k:=m-(j+1)
   have kj:k+1=m-j:=by dsimp [k]; omega
   have rel:3*(k:Zm p)+3*(j:Zm p)+4=0:=by
     calc
       _=((3*k+3*j+4:ℕ):Zm p):=by push_cast; rfl
       _=(p:Zm p):=congrArg _ (by dsimp [k]; omega)
       _=0:=ZMod.natCast_self p
   have u:3*(k:Zm p)+1= -(3*(j:Zm p)+3):=by linear_combination rel
   have v:3*(k:Zm p)+2= -(3*(j:Zm p)+2):=by linear_combination rel
   have w:3*((k:Zm p)+1)= -(3*(j:Zm p)+1):=by linear_combination rel
   have step:=congrArg (fun a:ℕ=>(a:Zm p)) (c_step k)
   push_cast at step
   rw [u,v,kj] at step
   have clean:27*((3*(j:Zm p)+3)*(3*(j:Zm p)+2))*(c k:Zm p) =
       (3*(j:Zm p)+1)^2*(c (m-j):Zm p):=by
     calc
       _=9*(((k:Zm p)+1)^2*(c (m-j):Zm p)):=by linear_combination -9*step
       _=(3*((k:Zm p)+1))^2*(c (m-j):Zm p):=by ring
       _=_:=by rw [w]; ring
   have h2:3*(j:Zm p)+2≠0:=by
     have h:=cw (p:=p) (s:=3*j+2) (by omega) (by omega)
     simpa using h
   have h3:3*(j:Zm p)+3≠0:=by
     have h:=cw (p:=p) (s:=3*j+3) (by omega) (by omega)
     simpa using h
   have den:=mul_ne_zero h3 h2
   have nz:=eB hp split
   change (c k:Zm p)=_
   calc
     _=(27:Zm p)⁻¹*((3*(j:Zm p)+3)*(3*(j:Zm p)+2))⁻¹ *
         ((3*(j:Zm p)+1)^2*(c (m-j):Zm p)):=by
       rw [←clean]
       calc
         _=((27:Zm p)⁻¹*27)*(((3*(j:Zm p)+3)*(3*(j:Zm p)+2))⁻¹*
             ((3*(j:Zm p)+3)*(3*(j:Zm p)+2)))*(c k:Zm p):=by
           rw [inv_mul_cancel₀ nz,inv_mul_cancel₀ den,one_mul,one_mul]
         _=_:=by ring
     _=_:=by rw [ih (by omega),fL,pow_succ]; ring
end ad
end
section
namespace ad
theorem tail_dvd {p m j:ℕ} (hp:p.Prime) (hs:p=3*m+1)
   (hlo:m < j) (hhi:j ≤ 2*m):p ∣ c j:=by
 have small:j < p:=by omega
 unfold c
 by_cases mid:p ≤ 2*j
 · exact dvd_mul_of_dvd_left (hp.dvd_choose (a:=j) (b:=2*j) small (by omega) mid) _
 · exact dvd_mul_of_dvd_right (hp.dvd_choose (a:=j) (b:=3*j) small (by omega) (by omega)) _
theorem divided_step
   {p m j:ℕ} (hp:p.Prime) (hs:p=3*m+1) (hlo:m < j) (hhi:j+1 ≤ 2*m) :
   (j+1)^2*(c (j+1)/p)=3*(3*j+1)*(3*j+2)*(c j/p):=by
 apply Nat.eq_of_mul_eq_mul_right hp.pos
 rw [Nat.mul_assoc,Nat.mul_assoc,Nat.div_mul_cancel (tail_dvd hp hs (by omega) hhi),
   Nat.div_mul_cancel (tail_dvd hp hs hlo (by omega))]
 exact c_step j
theorem reverse_step
   {p m i:ℕ} (hp:p.Prime) (hs:p=3*m+1) (hi:i+1 < m) :
   (3*(i:Zm p)+2)^2*((c (2*m-i)/p:ℕ):Zm p) =
     27*(3*(i:Zm p)+3)*(3*(i:Zm p)+4)*((c (2*m-(i+1))/p:ℕ):Zm p):=by
 let j:=2*m-(i+1)
 have hw:2*m-i=j+1:=by dsimp [j]; omega
 have hj:j+1+i=2*m:=by dsimp [j]; omega
 have ht:j+1 ≤ 2*m:=by omega
 have hc:=divided_step hp hs (j:=j) (by omega) ht
 have dc:((j:Zm p)+1)^2*((c (j+1)/p:ℕ):Zm p) =
     3*(3*(j:Zm p)+1)*(3*(j:Zm p)+2)*((c j/p:ℕ):Zm p):=by
   exact_mod_cast congrArg (Nat.cast:ℕ → Zm p) hc
 have ij:(j:Zm p)+1+i=2*m:=by exact_mod_cast congrArg (Nat.cast:ℕ → Zm p) hj
 have pm:(3:Zm p)*m+1=0:=by
   have hz:((3*m+1:ℕ):Zm p)=0:=by rw [← hs]; exact ZMod.natCast_self p
   exact_mod_cast hz
 have e:3*((j:Zm p)+1) = -(3*i+2):=by linear_combination 3*ij+2*pm
 have e1:3*(j:Zm p)+1 = -(3*i+4):=by linear_combination e
 have e2:3*(j:Zm p)+2 = -(3*i+3):=by linear_combination e
 rw [hw]
 change _=27*(3*(i:Zm p)+3)*(3*(i:Zm p)+4)*((c j/p:ℕ):Zm p)
 calc
   _=(3*((j:Zm p)+1))^2*((c (j+1)/p:ℕ):Zm p):=by rw [e,neg_sq]
   _=9*(((j:Zm p)+1)^2*((c (j+1)/p:ℕ):Zm p)):=by ring
   _=_:=by rw [dc,e1,e2]; ring
theorem nonzero_nat {p r:ℕ} (h₁:0 < r) (h₂:r < p):(r:Zm p) ≠ 0:=by
 exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt h₁ h₂)
theorem tail_ratio
   {p m:ℕ} (hp:p.Prime) (hs:p=3*m+1) (i:ℕ) (hi:i < m) :
   ((c (2*m-i)/p:ℕ):Zm p) =
   ((c (2*m)/p:ℕ):Zm p)*((27:Zm p)⁻¹)^i*gR p i:=by
 let:Fact p.Prime:=⟨hp⟩
 induction i with
 | zero=>simp [gR]
 | succ i ih =>
   have ht:=reverse_step hp hs hi
   have d1:3*(i:Zm p)+3 ≠ 0:=by
     exact_mod_cast nonzero_nat (p:=p) (r:=3*i+3) (by omega) (by omega)
   have d2:3*(i:Zm p)+4 ≠ 0:=by
     exact_mod_cast nonzero_nat (p:=p) (r:=3*i+4) (by omega) (by omega)
   have h3:(3:Zm p) ≠ 0:=by
     exact_mod_cast nonzero_nat (p:=p) (r:=3) (by omega) (by omega)
   have h27:(27:Zm p) ≠ 0:=by
     have h:=pow_ne_zero 3 h3
     norm_num1 at h
     exact h
   have hprod:=mul_ne_zero (mul_ne_zero h27 d1) d2
   calc
     _=(27*(3*(i:Zm p)+3)*(3*(i:Zm p)+4))⁻¹*
         ((3*(i:Zm p)+2)^2*((c (2*m-i)/p:ℕ):Zm p)):=by
       rw [ht,← mul_assoc,inv_mul_cancel₀ hprod,one_mul]
     _=_:=by rw [ih (by omega),gR,pow_succ,mul_inv_rev,mul_inv_rev,mul_inv_rev]; ring
end ad
end
section
namespace CLFArithmetic
open Finset
variable {p:ℕ} [Fact p.Prime]
theorem dN {k:ℕ} (hk:k < p) :
   (((p-1).choose k:ℕ):Zm p)=(-1)^k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
   have h:=(ZMod.natCast_eq_zero_iff _ _).2 ((Fact.out:p.Prime).dvd_choose_self (by omega) hk)
   have pp:p-1+1=p:=Nat.sub_add_cancel (Fact.out:p.Prime).pos
   have iK:=  Nat.choose_succ_succ (p-1) k
   simp only [Nat.succ_eq_add_one,pp] at iK
   rw [iK,Nat.cast_add,ih (by omega)] at h
   rw [pow_succ]
   linear_combination h
theorem central_vanish {h:ℕ} (large:p ≤ 2*h) (small:h < p) :
   (p:ℤ)^2 ∣ (4:ℤ)^h*(((2*h).choose h:ℕ):ℤ)^2:=by
 have congr:=(ZMod.natCast_eq_natCast_iff _ _ p).2
   (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*h) (k:=h))
 have lo:(2*h) % p < h:=by
   rw [Nat.mod_eq_sub_mod large,Nat.mod_eq_of_lt (by omega)]; omega
 rw [Nat.mod_eq_of_lt small,Nat.choose_eq_zero_of_lt lo,zero_mul,Nat.cast_zero] at congr
 have hnat:=(ZMod.natCast_eq_zero_iff _ _).1 congr
 have hz:(p:ℤ) ∣ (((2*h).choose h:ℕ):ℤ):=by exact_mod_cast hnat
 exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz 2) _
theorem pow_lift {m:ℕ} {w:ℤ} (h:(m:ℤ) ∣ w-1):w^m ≡ 1 [ZMOD (m:ℤ)^2]:=by
 apply Int.ModEq.symm
 apply Int.modEq_iff_dvd.2
 have t:=mul_dvd_mul (dvd_geom_sum₂_self (n:=m) (x:=w) (y:=1) h) h
 rw [geom_sum₂_mul] at t
 simpa only [←sq,one_pow] using t
theorem top_power {h:ℕ} (ho:2 < p) (half:2*h=p-1) :
   ((4:ℤ)^h*(((2*h).choose h:ℕ):ℤ)^2)^p ≡ 1 [ZMOD (p:ℤ)^2]:=by
 have two_nz:(2:Zm p) ≠ 0:=by
   exact fun h=>Nat.not_dvd_of_pos_of_lt (by decide:0<2) ho ((ZMod.natCast_eq_zero_iff 2 p).1 h)
 have four:(4:Zm p)^h=1:=by
   rw [show (4:Zm p)=(2:Zm p)^2 by norm_num,←pow_mul,half,
     ZMod.pow_card_sub_one_eq_one two_nz]
 apply pow_lift
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
 push_cast
 rw [four,one_mul,half,dN (by omega)]
 rw [← pow_mul,mul_comm h 2,pow_mul]
 norm_num
end CLFArithmetic
end
section
namespace ad
theorem last_choose_one {p m:ℕ} (hp:p.Prime) (split:p=3*m+1) :
   ((3*m).choose m:Zm p)=1:=by
 let:Fact p.Prime:=⟨hp⟩
 have even:Even m:=by
   obtain ⟨k,hk⟩:=hp.odd_of_ne_two (by omega)
   rw [Nat.even_iff]
   omega
 have h:=CLFArithmetic.dN (p:=p) (k:=m) (by omega)
 rwa [show p-1=3*m by omega,even.neg_one_pow] at h
theorem jo {p m:ℕ} (hp:p.Prime) (split:p=3*m+1) :
   (c m:Zm p)=((2*m).choose m:Zm p):=by
 simp only [c,Nat.cast_mul,last_choose_one hp split,mul_one]
theorem dT {p m:ℕ} (hp:p.Prime) (split:p=3*m+1) :
   ((2*m).choose m:Zm p) ≠ 0:=by
 intro h
 have div:=(ZMod.natCast_eq_zero_iff _ _).mp h
 have hfac:p ∣ (2*m).factorial:=by
   rw [← Nat.choose_mul_factorial_mul_factorial (show m≤2*m by omega)]
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _
 have:=hp.dvd_factorial.mp hfac
 omega
theorem strip_factorial {p:ℕ} (hp:p.Prime) :
   (((2*p-2).factorial / p:ℕ):Zm p) = -1:=by
 let:Fact p.Prime:=⟨hp⟩
 have two:=hp.two_le
 have hsplit:(2*p-2).factorial =
     p*((p-1).factorial*(p+1).ascFactorial (p-2)):=by
   calc
     _=p.factorial*(p+1).ascFactorial (p-2):=by
       rw [Nat.factorial_mul_ascFactorial,show p+(p-2)=2*p-2 by omega]
     _=_:=by
       have e:=Nat.factorial_succ (p-1)
       rw [show p-1+1=p by omega] at e
       rw [e,mul_assoc]
 have fP (k:ℕ):((p+1).ascFactorial k:Zm p)=(k.factorial:Zm p):=by
   induction k with
   | zero=>simp
   | succ k ih =>
     rw [Nat.ascFactorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,ih]
     simp [Nat.cast_add,Nat.add_comm]
 have w:=ZMod.wilsons_lemma p
 have pred:((p-1:ℕ):Zm p) = -1:=by
   rw [Nat.cast_sub (by omega),ZMod.natCast_self]; simp
 have e:=Nat.factorial_succ (p-2)
 rw [show p-2+1=p-1 by omega] at e
 have e':=congrArg (fun k:ℕ=>(k:Zm p)) e
 simp only [Nat.cast_mul] at e'
 rw [pred,w,neg_one_mul] at e'
 have two_back:((p-2).factorial:Zm p)=1:=by linear_combination e'
 rw [hsplit,Nat.mul_div_cancel_left _ hp.pos,Nat.cast_mul,fP,w,two_back,mul_one]
theorem binomial_mul_tail {p m:ℕ} (hp:p.Prime) (split:p=3*m+1) :
   ((2*m).choose m:Zm p)*((c (2*m) / p:ℕ):Zm p) = -1:=by
 let:Fact p.Prime:=⟨hp⟩
 have p2:=hp.two_le
 have f:=c_factorial (2*m)
 have d:p ∣ c (2*m):=by
   have dtop:p ∣ (3*(2*m)).factorial:=hp.dvd_factorial.mpr (by omega)
   rw [← f] at dtop
   rcases hp.dvd_mul.mp dtop with hc | hf
   · exact hc
   · have:=hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hf)
     omega
 have ftail:(c (2*m) / p)*(2*m).factorial^3=(2*p-2).factorial / p:=by
   rw [show 2*p-2=3*(2*m) by omega,← f,mul_comm (c (2*m)),Nat.mul_div_assoc _ d,mul_comm]
 have ht:=congrArg (fun k:ℕ=>(k:Zm p)) ftail
 simp only [Nat.cast_mul,Nat.cast_pow] at ht
 rw [strip_factorial hp] at ht
 have b:=Nat.choose_mul_factorial_mul_factorial (show m≤2*m by omega)
 rw [show 2*m-m=m by omega] at b
 have hb:=congrArg (fun k:ℕ=>(k:Zm p)) b
 simp only [Nat.cast_mul] at hb
 have l:=Nat.choose_mul_factorial_mul_factorial (show m≤3*m by omega)
 rw [show 3*m-m=2*m by omega] at l
 have hl:=congrArg (fun k:ℕ=>(k:Zm p)) l
 simp only [Nat.cast_mul] at hl
 rw [last_choose_one hp split,one_mul,←show p-1=3*m by omega,ZMod.wilsons_lemma] at hl
 calc
   _=(((2*m).choose m:Zm p)*((c (2*m) / p:ℕ):Zm p)) *
       ((m.factorial:Zm p)*((2*m).factorial:Zm p))^2:=by rw [hl]; ring
   _=(((2*m).choose m:Zm p)*m.factorial*m.factorial) *
       ((c (2*m) / p:ℕ):Zm p)*((2*m).factorial:Zm p)^2:=by ring
   _=_:=by rw [hb]; linear_combination ht
end ad
end
section
namespace ad
open Finset PowerSeries
theorem inverse_through {K:Type*} [Field K] (f:Ps K) (m:ℕ)
   (f0:coeff 0 f=1) (g:ℕ → K)
   (recip : ∀ k ≤ m,∑ r ∈ range (k+1),coeff r f*g (k-r)=if k=0 then 1 else 0)
   (k:ℕ) (hk:k ≤ m):g k=coeff k f⁻¹:=by
 have unit:constantCoeff f ≠ 0:=by
   rw [←coeff_zero_eq_constantCoeff_apply,f0]; exact one_ne_zero
 have eqn (i:ℕ) :
     ∑ r ∈ range (i+1),coeff r f*coeff (i-r) f⁻¹=if i=0 then 1 else 0:=by
   have h:=congrArg (coeff (R:=K) i) (PowerSeries.mul_inv_cancel f unit)
   simpa only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_one] using h
 induction k using Nat.strong_induction_on with
 | h k ih =>
   have h:=(recip k hk).trans (eqn k).symm
   rw [sum_range_succ',sum_range_succ',Nat.sub_zero,f0,one_mul,one_mul] at h
   have tail : ∑ r ∈ range k,coeff (r+1) f*g (k-(r+1)) =
       ∑ r ∈ range k,coeff (r+1) f*coeff (k-(r+1)) f⁻¹:=by
     apply sum_congr rfl
     intro r hr
     have:=mem_range.mp hr
     rw [ih _ (by omega) (by omega)]
   rw [tail] at h
   exact add_left_cancel h
end ad
end
section
namespace ad
open PowerSeries Finset
variable {p m:ℕ} [Fact p.Prime]
theorem scale_pow_one (split:p=3*m+1):(27:Zm p)^m=1:=by
 have hp:Nat.Prime p:=Fact.out
 have h3:(3:Zm p) ≠ 0:=cw (s:=3) (by decide) (by have:=hp.one_lt; omega)
 rw [show (27:Zm p)=3^3 by norm_num,← pow_mul,show 3*m=p-1 by omega]
 exact ZMod.pow_card_sub_one_eq_one h3
theorem scaled_inverse (split:p=3*m+1) (b:ℕ → Zm p)
   (recip : ∀ k ≤ m,∑ r ∈ range (k+1),(c (m-r):Zm p)*b (k-r)=if k=0 then 1 else 0)
   (j:ℕ) (hj:j ≤ m) :
   (c m:Zm p)*(27:Zm p)^j*b j=coeff j (eF p)⁻¹:=by
 have hp:p.Prime:=Fact.out
 have h27:=eB hp split
 apply inverse_through (eF p) m (by simp [fL])
     (fun k=>(c m:Zm p)*(27:Zm p)^k*b k) _ j hj
 intro k hk
 calc
   _=(27:Zm p)^k * ∑ r ∈ range (k+1),(c (m-r):Zm p)*b (k-r):=by
     rw [mul_sum]
     apply sum_congr rfl
     intro r hr
     have lt:=mem_range.mp hr
     have he:(c (m-r):Zm p)*(27:Zm p)^r=(c m:Zm p)*fL p r:=by
       rw [head_ratio hp split r (by omega),inv_pow]
       field_simp
     rw [jb,←show r+(k-r)=k by omega,pow_add]
     rw [show r+(k-r)-r=k-r by omega]
     linear_combination -((27:Zm p)^(k-r)*b (k-r))*he
   _=_:=by rw [recip k hk]; split_ifs with h <;> simp [*]
theorem dZ (split:p=3*m+1) (b:ℕ → Zm p)
   (recip : ∀ k ≤ m,∑ r ∈ range (k+1),(c (m-r):Zm p)*b (k-r)=if k=0 then 1 else 0) :
   (((2*m).choose m:Zm p)^2) *
     (∑ d ∈ range (m+1),(3:Zm p)*d*b d*((c (m+d)/p:ℕ):Zm p)) =
     -3*coeff m ((X*derivative (Zm p) (eF p)⁻¹)*Fseries p):=by
 have hp:p.Prime:=Fact.out
 let B:Zm p:=(2*m).choose m
 let tail:Zm p:=(c (2*m)/p:ℕ)
 have ed:B*tail = -1:=binomial_mul_tail hp split
 have scale:=scale_pow_one split
 rw [dC,mul_sum,mul_sum]
 apply sum_congr rfl
 intro d hd
 have le:d ≤ m:=by exact Nat.le_of_lt_succ (mem_range.mp hd)
 by_cases z:d=0
 · simp [z]
 have invRel:B*(27:Zm p)^d*b d=coeff d (eF p)⁻¹:=by
   simpa [B,jo hp split] using scaled_inverse split b recip d le
 have rt:=tail_ratio hp split (m-d) (by omega)
 rw [show 2*m-(m-d)=m+d by omega] at rt
 have tailRel:(((c (m+d)/p:ℕ):Zm p)*(27:Zm p)^(m-d))=tail*gR p (m-d):=by
   rw [rt,inv_pow]
   dsimp only [tail]
   field_simp [eB hp split]
 have pw:(27:Zm p)^d*(27:Zm p)^(m-d)=1:=by rw [← pow_add,Nat.add_sub_of_le le,scale]
 change B^2*(3*(d:Zm p)*b d*_) = -3*_
 rw [←invRel]
 calc
   _=3*(d:Zm p)*(B*(27:Zm p)^d*b d)*(B*(((c (m+d)/p:ℕ):Zm p)*(27:Zm p)^(m-d))):=by
     linear_combination -(3*(d:Zm p)*B^2*b d*(((c (m+d)/p:ℕ):Zm p)))*pw
   _=_:=by rw [tailRel,←mul_assoc B,ed]; ring
end ad
end
section
namespace ad
variable {p:ℕ} [Fact p.Prime]
theorem dO {a d:ℕ}
   (h:a ∣ d) (hd:(d:Zm p) ≠ 0):(a:Zm p) ≠ 0:=by
 rw [ne_eq,ZMod.natCast_eq_zero_iff] at *
 exact fun ha=>hd (ha.trans h)
theorem reduce_fraction (n d:ℕ) (hd:(d:Zm p) ≠ 0) :
   ((((n:ℚ) / d).den:Zm p) ≠ 0) ∧
     (((n:ℚ) / d:ℚ):Zm p)=(n:Zm p) / d:=by
 rw [Rat.natCast_div_eq_divInt]
 constructor
 · apply dO _ hd
   exact_mod_cast Rat.den_dvd (n:ℤ) (d:ℤ)
 · rw [Rat.cast_divInt_of_ne_zero,Int.cast_natCast,Int.cast_natCast]
   exact_mod_cast hd
theorem compare_ratios (r:ℕ) (u:ℕ → ℚ) (v:ℕ → Zm p)
   (u0:u 0=1) (v0:v 0=1)
   (uq : ∀ k,u (k+1)=u k*((3*(k:ℚ)+r+1)^2 /
     ((3*(k:ℚ)+r+2)*(3*(k:ℚ)+r+3))))
   (vq : ∀ k,v (k+1)=v k*((3*(k:Zm p)+r+1)^2 /
     ((3*(k:Zm p)+r+2)*(3*(k:Zm p)+r+3))))
   (j:ℕ) (hj:3*j+r < p) :
   ((u j).den:Zm p) ≠ 0 ∧ (u j:Zm p)=v j:=by
 induction j with
 | zero=>simp [u0,v0]
 | succ j ih =>
   specialize ih (by omega)
   let n:=(3*j+r+1)^2
   let d:=(3*j+r+2)*(3*j+r+3)
   have nz:(d:Zm p) ≠ 0:=by
     dsimp only [d]; rw [Nat.cast_mul]
     exact mul_ne_zero (cw (s:=3*j+r+2) (by omega) (by omega))
       (cw (s:=3*j+r+3) (by omega) (by omega))
   have pair:=reduce_fraction n d nz
   have uq' : u (j+1)=u j*((n:ℚ) / d):=by
     simpa [n,d] using uq j
   have vq' : v (j+1)=v j*((n:Zm p) / d):=by
     simpa [n,d] using vq j
   rw [uq',vq']
   refine ⟨dO (Rat.mul_den_dvd _ _) ?_, ?_⟩
   · rw [Nat.cast_mul]
     exact mul_ne_zero ih.1 pair.1
   · rw [Rat.cast_mul_of_ne_zero ih.1 pair.1,ih.2,pair.2]
theorem rational_head {m:ℕ} (split:p=3*m+1) (u:ℕ → ℚ) (u0:u 0=1)
   (step : ∀ k,u (k+1)=u k*(3*(k:ℚ)+1)^2 /
     ((3*(k:ℚ)+2)*(3*(k:ℚ)+3))) (j:ℕ) (hj:j ≤ m) :
   ((u j).den:Zm p) ≠ 0 ∧ (u j:Zm p)=fL p j:=by
 apply compare_ratios 0 u (fL p) u0 rfl _ _ j (by omega)
 · intro k
   simpa [mul_div_assoc] using step k
 · intro k
   simp [fL,div_eq_mul_inv]
   ring
theorem rational_tail {m:ℕ} (split:p=3*m+1) (u:ℕ → ℚ) (u0:u 0=1)
   (step : ∀ k,u (k+1)=u k*(3*(k:ℚ)+2)^2 /
     ((3*(k:ℚ)+3)*(3*(k:ℚ)+4))) (j:ℕ) (hj:j < m) :
   ((u j).den:Zm p) ≠ 0 ∧ (u j:Zm p)=gR p j:=by
 apply compare_ratios 1 u (gR p) u0 rfl _ _ j (by omega)
 · intro k
   rw [step,mul_div_assoc]
   norm_num [add_assoc]
 · intro k
   simp [gR,div_eq_mul_inv,add_assoc]
   ring
end ad
end
section
namespace ad
def ab (p:ℕ) [Fact p.Prime] (q:ℚ) (a:Zm p):Prop :=
 (q.den:Zm p) ≠ 0 ∧ (q:Zm p)=a
namespace ab
variable {p:ℕ} [Fact p.Prime] {q r:ℚ} {a b:Zm p}
theorem nz_of_dvd {x y:ℕ} (h:x ∣ y) (hy:(y:Zm p) ≠ 0) :
   (x:Zm p) ≠ 0:=by
 rw [ne_eq,ZMod.natCast_eq_zero_iff] at *
 exact fun hx=>hy (hx.trans h)
theorem zero (p:ℕ) [Fact p.Prime]:ab p 0 0:=by simp [ab]
theorem one (p:ℕ) [Fact p.Prime]:ab p 1 1:=by simp [ab]
theorem cn (p k:ℕ) [Fact p.Prime]:ab p k k:=by simp [ab]
theorem add (h:ab p q a) (k:ab p r b):ab p (q+r) (a+b):=by
 refine ⟨nz_of_dvd (Rat.add_den_dvd q r) ?_, ?_⟩
 · rw [Nat.cast_mul]; exact mul_ne_zero h.1 k.1
 · rw [Rat.cast_add_of_ne_zero h.1 k.1,h.2,k.2]
theorem neg (h:ab p q a):ab p (-q) (-a):=by
 refine ⟨?_, ?_⟩
 · simpa using h.1
 · rw [Rat.cast_neg,h.2]
theorem mul (h:ab p q a) (k:ab p r b):ab p (q*r) (a*b):=by
 refine ⟨nz_of_dvd (Rat.mul_den_dvd q r) ?_, ?_⟩
 · rw [Nat.cast_mul]; exact mul_ne_zero h.1 k.1
 · rw [Rat.cast_mul_of_ne_zero h.1 k.1,h.2,k.2]
theorem sum {ι:Type*} (s:Finset ι) {q:ι → ℚ} {a:ι → Zm p}
   (h : ∀ i ∈ s,ab p (q i) (a i)) :
   ab p (∑ i ∈ s,q i) (∑ i ∈ s,a i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using zero p
 | insert i s hi ih =>
   simp only [Finset.sum_insert hi]
   exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj=>h j (Finset.mem_insert_of_mem hj))
end ab
end ad
end
section
namespace ad
open Finset PowerSeries
theorem gp {K:Type*} [Field K] (f:Ps K)
   (f0:coeff 0 f=1) (k:ℕ) :
   ∑ r ∈ range (k+1),coeff r f*coeff (k-r) f⁻¹=if k=0 then 1 else 0:=by
 have unit:constantCoeff f ≠ 0:=by
   rw [←coeff_zero_eq_constantCoeff_apply,f0]
   exact one_ne_zero
 have h:=congrArg (coeff (R:=K) k) (PowerSeries.mul_inv_cancel f unit)
 simpa only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_one] using h
theorem iF {K:Type*} [Field K] (f:Ps K)
   (f0:coeff 0 f=1) (k:ℕ) (hk:k ≠ 0) :
   coeff k f⁻¹ = -∑ r ∈ range k,coeff (r+1) f*coeff (k-(r+1)) f⁻¹:=by
 have h:=gp f f0 k
 rw [sum_range_succ',Nat.sub_zero,f0,one_mul,if_neg hk] at h
 linear_combination h
theorem gU {K:Type*} [Field K] (f:Ps K)
   (f0:coeff 0 f=1):coeff 0 f⁻¹=1:=by
 simpa [f0] using gp f f0 0
theorem cV {p m:ℕ} [Fact p.Prime] (Q:Ps ℚ)
   (f:Ps (Zm p)) (Q0:coeff 0 Q=1) (f0:coeff 0 f=1)
   (match_Q : ∀ k ≤ m,ab p (coeff k Q) (coeff k f)) (k:ℕ) (hk:k ≤ m) :
   ab p (coeff k Q⁻¹) (coeff k f⁻¹):=by
 induction k using Nat.strong_induction_on with
 | h k ih =>
   by_cases hz:k=0
   · subst k
     rw [gU Q Q0,gU f f0]
     exact ab.one p
   · rw [iF Q Q0 k hz,iF f f0 k hz]
     apply ab.neg
     apply ab.sum
     intro r hr
     have:=mem_range.mp hr
     exact (match_Q _ (by omega)).mul (ih _ (by omega) (by omega))
end ad
end
section
namespace bE
def H3:Prop :=
 let c (j:ℕ):ℤ:=((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
 ∀ p u:ℕ,p.Prime → p=3*u+1 → ∀ b:ℕ → Zm p,
   (∀ k ≤ u,∑ r ∈ Finset.range (k+1),(c (u-r):Zm p)*b (k-r) =
     if k=0 then 1 else 0) →
   (∑ d ∈ Finset.range (u+1),(3:Zm p)*d*b d*((c (u+d)/(p:ℤ):ℤ):Zm p)) =
     (((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p)
end bE
end
section
namespace ad
open PowerSeries Finset
def iR:Prop :=
 ∀ (p m:ℕ) [Fact p.Prime],p=3*m+1 →
   (((2*m).choose m:Zm p)^2) *
     (((((2*m).choose m:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p) =
     -3*coeff m ((X*derivative (Zm p) (eF p)⁻¹)*Fseries p)
theorem exists_reciprocal {p m:ℕ} [Fact p.Prime] (split:p=3*m+1) :
   ∃ b:ℕ → Zm p,∀ k ≤ m,∑ r ∈ range (k+1),(c (m-r):Zm p)*b (k-r) =
     if k=0 then 1 else 0:=by
 let f:Ps (Zm p):=PowerSeries.mk (fun r=>(c (m-r):Zm p))
 have hp:p.Prime:=Fact.out
 have unit:constantCoeff f ≠ 0:=by
   rw [←coeff_zero_eq_constantCoeff_apply]
   simpa [f,jo hp split] using dT hp split
 refine ⟨fun d=>coeff d f⁻¹,fun k _=> ?_⟩
 have h:=congrArg (coeff (R:=Zm p) k) (PowerSeries.mul_inv_cancel f unit)
 simpa only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,coeff_one,
   f,coeff_mk] using h
def jd (j:ℕ):ℤ:=((2*j).choose j:ℤ)*((3*j).choose j:ℤ)
theorem ix (j:ℕ):jd j=(c j:ℤ):=by
 simp [jd,c]
theorem jM:bE.H3 ↔ iR:=by
 constructor
 · intro H p m hp split
   obtain ⟨b,recip⟩:=exists_reciprocal split
   have val:=H p m hp.out split b (by simpa only [←jd.eq_def,ix,Int.cast_natCast] using recip)
   simp only [←jd.eq_def,ix,←Int.natCast_ediv,Int.cast_natCast] at val
   rw [←val]
   exact dZ split b recip
 · intro G p m hp split b recip
   let _:Fact p.Prime:=⟨hp⟩
   simp only [←jd.eq_def,ix,Int.cast_natCast] at recip
   simp only [←jd.eq_def,ix,←Int.natCast_ediv,Int.cast_natCast]
   exact mul_left_cancel₀ (pow_ne_zero 2 (dT hp split))
     ((dZ split b recip).trans (G p m split).symm)
end ad
end
section
namespace ad
open PowerSeries Finset
theorem em {p m:ℕ} [Fact p.Prime] (split:p=3*m+1)
   (u v:ℕ → ℚ) (u0:u 0=1) (v0:v 0=1)
   (us : ∀ k,u (k+1)=u k*(3*(k:ℚ)+1)^2/((3*(k:ℚ)+2)*(3*(k:ℚ)+3)))
   (vs : ∀ k,v (k+1)=v k*(3*(k:ℚ)+2)^2/((3*(k:ℚ)+3)*(3*(k:ℚ)+4))) :
   ab p (-3*coeff m ((X*derivative ℚ (PowerSeries.mk u)⁻¹)*PowerSeries.mk v))
     (-3*coeff m ((X*derivative (Zm p) (eF p)⁻¹)*Fseries p)):=by
 apply (ab.cn p 3).neg.mul
 rw [dC,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 apply ab.sum
 intro d hd
 rw [coeff_mk]
 have gL:coeff d (X*derivative ℚ (PowerSeries.mk u)⁻¹)=(d:ℚ)*coeff d (PowerSeries.mk u)⁻¹:=by
   cases d with
   | zero=>simp
   | succ d=>rw [coeff_succ_X_mul,coeff_derivative]; push_cast; ring
 rw [gL]
 by_cases hz:d=0
 · simpa [hz] using ab.zero p
 have hd':=mem_range.mp hd
 have ai:ab p (coeff d (PowerSeries.mk u)⁻¹) (coeff d (eF p)⁻¹):=by
   apply cV (m:=m) _ _ (by simp [u0]) (by simp [fL]) _ d (by omega)
   intro k hk
   simpa only [ab,coeff_mk,jb] using rational_head split u u0 us k hk
 apply ((ab.cn p d).mul ai).mul
 exact rational_tail split v v0 vs (m-d) (by omega)
theorem eZ
   (u v:ℕ → ℚ) (u0:u 0=1) (v0:v 0=1)
   (us : ∀ k,u (k+1)=u k*(3*(k:ℚ)+1)^2/((3*(k:ℚ)+2)*(3*(k:ℚ)+3)))
   (vs : ∀ k,v (k+1)=v k*(3*(k:ℚ)+2)^2/((3*(k:ℚ)+3)*(3*(k:ℚ)+4))) :
   bE.H3 ↔
     ∀ (p m:ℕ) [Fact p.Prime],p=3*m+1 →
       (((2*m).choose m:Zm p)^2) *
         (((((2*m).choose m:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p) =
         ((-3*coeff m ((X*derivative ℚ (PowerSeries.mk u)⁻¹)*PowerSeries.mk v):ℚ):Zm p):=by
 rw [jM]
 constructor
 · intro h p m hp split
   exact (h p m split).trans (em split u v u0 v0 us vs).2.symm
 · intro h p m hp split
   exact (h p m split).trans (em split u v u0 v0 us vs).2
end ad
end
section
noncomputable section
namespace aF
open PowerSeries
def aw (r:ℕ):ℕ → ℚ
 | 0=>1
 | k+1=>aw r k*(3*(k:ℚ)+r+1)^2 /
     ((3*(k:ℚ)+r+2)*(3*(k:ℚ)+r+3))
def A:(Ps ℚ):=mk (aw 0)
def F:(Ps ℚ):=mk (aw 1)
def a:(Ps ℚ):=expand 3 (by decide) A
def y:(Ps ℚ):=X*expand 3 (by decide) F
def s:(Ps ℚ):=y*a⁻¹
def solution (r:ℕ):(Ps ℚ):=X^r*expand 3 (by decide) (mk (aw r))
theorem fh (r n:ℕ) :
   coeff n (solution r) =
     if r ≤ n ∧ 3 ∣ n-r then aw r ((n-r)/3) else 0:=by
 simp only [solution,coeff_X_pow_mul',coeff_expand,coeff_mk]
 split_ifs <;> tauto
theorem step {r:ℕ} (hr:r ≤ 1) (n:ℕ) :
   ((n:ℚ)+2)*((n:ℚ)+3)*coeff (n+3) (solution r) =
     ((n:ℚ)+1)^2*coeff n (solution r):=by
 by_cases h:r ≤ n ∧ 3 ∣ n-r
 · obtain ⟨k,hk⟩:=h.2
   have hn:n=3*k+r:=by omega
   subst n
   rw [fh,fh]
   simp only [show 3*k+r+3-r=3*(k+1) by omega,Nat.add_sub_cancel,
     Nat.dvd_mul_right,and_true,show r ≤ 3*k+r+3 by omega,show r ≤ 3*k+r by omega,
     if_true,Nat.mul_div_cancel_left _ (by decide:0<3),aw]
   push_cast
   field_simp
 · have h' : ¬ (r ≤ n+3 ∧ 3 ∣ n+3-r):=by omega
   simp [fh,h,h']
theorem solution_ode {r:ℕ} (hr:r ≤ 1) :
   (derivative ℚ) ((1-X^3)*(derivative ℚ) (solution r))=X*solution r:=by
 ext n
 rw [sub_mul,one_mul,map_sub,map_sub,coeff_derivative,coeff_derivative,coeff_derivative]
 rw [show X*solution r=X^1*solution r by simp,coeff_X_pow_mul',coeff_X_pow_mul']
 cases n with
 | zero =>
   have hz:coeff 2 (solution r)=0:=by
     rw [fh,if_neg (by omega)]
   norm_num [hz]
 | succ n =>
   cases n with
   | zero =>
     have e:=step hr 0
     norm_num at e ⊢
     linarith
   | succ n =>
     simp only [show 3 ≤ n+2+1 by omega,show 1 ≤ n+2 by omega,if_true,
       show n+2+1-3=n by omega,show n+2-1=n+1 by omega,coeff_derivative]
     have e:=step hr (n+1)
     push_cast at e ⊢
     linear_combination e
theorem ode_a:(derivative ℚ) ((1-X^3)*(derivative ℚ) a)=X*a:=by
 simpa [solution,a,A] using solution_ode (r:=0) (by decide)
theorem ode_y:(derivative ℚ) ((1-X^3)*(derivative ℚ) y)=X*y:=by
 simpa [solution,y,F] using solution_ode (r:=1) (by decide)
@[simp] theorem a_zero:constantCoeff a=1:=by
 simp [a,A,aw]
@[simp] theorem y_zero:constantCoeff y=0:=by simp [y]
@[simp] theorem da_zero:constantCoeff ((derivative ℚ) a)=0:=by
 simp [←coeff_zero_eq_constantCoeff,coeff_derivative,a,coeff_expand]
@[simp] theorem dy_zero:constantCoeff ((derivative ℚ) y)=1:=by
 simp [y,Derivation.leibniz,smul_eq_mul,F,aw]
theorem wronskian:(1-X^3)*(a*(derivative ℚ) y-y*(derivative ℚ) a)=1:=by
 rw [show (1-X^3)*(a*(derivative ℚ) y-y*(derivative ℚ) a)=a*((1-X^3)*(derivative ℚ) y) - y*((1-X^3)*(derivative ℚ) a) by ring]
 apply derivative.ext
 · rw [map_sub,Derivation.leibniz _ a _,Derivation.leibniz _ y _,ode_y,ode_a,derivative_one]
   simp only [smul_eq_mul]
   ring
 · simp
theorem dQ:(derivative ℚ) s*((1-X^3)*a^2)=1:=by
 have ai:a*a⁻¹=1:=PowerSeries.mul_inv_cancel a (by simp)
 have sq:(a*a⁻¹)^2=1:=by rw [ai,one_pow]
 rw [s,Derivation.leibniz,smul_eq_mul,derivative_inv']
 linear_combination wronskian+((1-X^3)*a*(derivative ℚ) y)*(ai) - ((1-X^3)*y*(derivative ℚ) a)*sq
end aF
end
end
section
namespace ad
open PowerSeries aF
theorem head_step (k:ℕ) :
   aw 0 (k+1)=aw 0 k*(3*(k:ℚ)+1)^2 /
     ((3*(k:ℚ)+2)*(3*(k:ℚ)+3)):=by
 simp [aw]
theorem tail_step (k:ℕ) :
   aw 1 (k+1)=aw 1 k*(3*(k:ℚ)+2)^2 /
     ((3*(k:ℚ)+3)*(3*(k:ℚ)+4)):=by
 simp only [aw,Nat.cast_one]
 ring_nf
theorem fK:bE.H3 ↔
   ∀ (p m:ℕ) [Fact p.Prime],p=3*m+1 →
     (((2*m).choose m:Zm p)^2) *
       (((((2*m).choose m:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p) =
       ((-3*coeff m ((X*derivative ℚ A⁻¹)*F):ℚ):Zm p) :=
 eZ _ _ rfl rfl head_step tail_step
theorem actual_gauss_integral {p m:ℕ} [Fact p.Prime] (split:p=3*m+1) :
   (((-3*coeff m ((X*derivative ℚ A⁻¹)*F):ℚ).den:Zm p) ≠ 0) :=
 (em split _ _ rfl rfl head_step tail_step).1
end ad
end
section
namespace aF
open PowerSeries
theorem euler_coeff (f:(Ps ℚ)) (n:ℕ) :
   coeff n (X*(derivative ℚ) f)=(n:ℚ)*coeff n f:=by
 cases n with
 | zero=>simp
 | succ n =>
   rw [coeff_succ_X_mul,coeff_derivative]
   push_cast
   ring
theorem euler_cubic (f:(Ps ℚ)):X*(derivative ℚ) ((expand 3 (by decide)) f)=C (3:ℚ)*(expand 3 (by decide)) (X*(derivative ℚ) f):=by
 ext n
 rw [euler_coeff,coeff_C_mul]
 by_cases h:3 ∣ n
 · obtain ⟨k,rfl⟩:=h
   rw [coeff_expand_mul,coeff_expand_mul,euler_coeff]
   push_cast
   ring
 · rw [coeff_expand_of_not_dvd _ _ _ h,coeff_expand_of_not_dvd _ _ _ h]
   simp
theorem expand_reciprocal:(expand 3 (by decide)) A⁻¹=a⁻¹:=by
 have up:A*A⁻¹=1:=PowerSeries.mul_inv_cancel A (by simp [A,aw])
 have down:a*a⁻¹=1:=PowerSeries.mul_inv_cancel a (by simp)
 have other:a*(expand 3 (by decide)) A⁻¹=1:=by rw [a,←map_mul,up,map_one]
 calc
   _=(a⁻¹*a)*(expand 3 (by decide)) A⁻¹:=by rw [mul_comm a⁻¹,down,one_mul]
   _=a⁻¹:=by rw [mul_assoc,other,mul_one]
theorem fJ (m:ℕ) :
   -3*coeff m ((X*(derivative ℚ) A⁻¹)*F)=coeff (3*m) (s*(derivative ℚ) a*a⁻¹):=by
 calc
   _=coeff (3*m) (-(C (3:ℚ)*(expand 3 (by decide)) ((X*(derivative ℚ) A⁻¹)*F))):=by
     rw [map_neg,coeff_C_mul,coeff_expand_mul]
     ring
   _=_:=by
     congr 1
     rw [map_mul,←mul_assoc,←euler_cubic,expand_reciprocal,derivative_inv',s,y]
     ring
end aF
end
section
noncomputable section
namespace aF
open PowerSeries
def bU:Derivation ℚ (Ps ℚ) (Ps ℚ):=((1-X^3)*a^2:(Ps ℚ)) • (derivative ℚ)
def b:(Ps ℚ):=X*a
def h:(Ps ℚ):=a*((1-X^3)*(derivative ℚ) a)
theorem parameterD_a:bU a=a*h:=by
 simp only [bU,Derivation.smul_apply,smul_eq_mul,h]
 ring
theorem parameterD_b:bU b=b*h+a^3-b^3:=by
 simp only [bU,b,h,Derivation.smul_apply,Derivation.leibniz,derivative_X,
   smul_eq_mul,mul_one]
 ring
theorem parameterD_h:bU h=h^2+b*(a^3-b^3):=by
 change ((1-X^3)*a^2)*(derivative ℚ) (a*((1-X^3)*(derivative ℚ) a))=_
 rw [Derivation.leibniz,ode_a]
 simp only [h,b,smul_eq_mul]
 ring
end aF
end
end
section
namespace ad
open PowerSeries aF
theorem db :
   s*derivative ℚ a*a⁻¹=s*h*derivative ℚ s:=by
 have ai:a*a⁻¹=1:=PowerSeries.mul_inv_cancel a (by simp)
 calc
   _=(s*derivative ℚ a*a⁻¹)*(derivative ℚ s*((1-X^3)*a^2)):=by
     rw [dQ,mul_one]
   _=s*(a*((1-X^3)*derivative ℚ a))*derivative ℚ s*(a*a⁻¹):=by ring
   _=_:=by rw [ai,mul_one]; rfl
theorem cubic_differential_integral {p m:ℕ} [Fact p.Prime] (split:p=3*m+1) :
   ((coeff (p-1) (s*h*derivative ℚ s)).den:Zm p) ≠ 0:=by
 rw [show p-1=3*m by omega,←db,←fJ]
 exact actual_gauss_integral split
theorem eo:bE.H3 ↔
   ∀ (p m:ℕ) [Fact p.Prime],p=3*m+1 →
     (((2*m).choose m:Zm p)^2) *
       (((((2*m).choose m:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p) =
       ((coeff (p-1) (s*h*derivative ℚ s):ℚ):Zm p):=by
 rw [fK]
 constructor
 · intro g p m hp split
   rw [show p-1=3*m by omega,←db,←fJ]
   simpa only [show p-1=3*m by omega] using g p m split
 · intro g p m hp split
   rw [fJ,db,show 3*m=p-1 by omega]
   exact g p m split
end ad
end
section
noncomputable section
namespace ag
open MvPolynomial
abbrev P:=Mv (Fin 3) ℚ
abbrev a:P:=X 0
abbrev b:P:=X 1
abbrev h:P:=X 2
abbrev z:P:=a^3-b^3
def D:Derivation ℚ P P :=
 mkDerivation ℚ ![a*h,b*h+z,h^2+b*z]
def R:Derivation ℚ P P :=
 mkDerivation ℚ ![a^2-b,4*(a*b-h),6*(a*h-b^2)]
theorem chain (F G:Derivation ℚ P P) (f:Fin 3 → P)
   (hx : ∀ i,F (f i)=aeval f (G (X i))) (u:P) :
   F (aeval f u)=aeval f (G u):=by
 induction u using MvPolynomial.induction_on with
 | C c=>simp
 | add u v hu hv=>simp only [map_add,hu,hv]
 | mul_X u i hu =>
   simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,hu,hx,map_add]
def x4 (s:ℤ):P:=4*h+(s:P)*b^2
def y16 (s:ℤ):P:=(s:P)^2*b^4 - (16+8*(s:P))*b*z
def z64 (s:ℤ):P:=(s:P)*b^2*y16 s -
 z*(4*(s:P)^2*b^3-(16+8*(s:P))*(a^3-4*b^3))
def fn (s:ℤ):Fin 3 → P:= ![x4 s,y16 s,z64 s]
@[simp] private theorem v0 {T:Type*} (x y z:T) : ![x,y,z] (0:Fin 3)=x:=rfl
@[simp] private theorem v1 {T:Type*} (x y z:T) : ![x,y,z] (1:Fin 3)=y:=rfl
@[simp] private theorem v2 {T:Type*} (x y z:T) : ![x,y,z] (2:Fin 3)=z:=rfl
theorem DX0:D a=a*h:=by simp [a,D]
theorem DX1:D b=b*h+z:=by simp [b,D]
theorem DX2:D h=h^2+b*z:=by simp [h,D]
set_option maxHeartbeats 1600000 in
theorem scaled_diff {s:ℤ} (hs:s = -1 ∨ s = -3) (i:Fin 3) :
   4*D (fn s i)=aeval (fn s) (R (X i)):=by
 have dn2:D (2:P)=0:=D.map_natCast 2
 have dn3:D (3:P)=0:=D.map_natCast 3
 have dn4:D (4:P)=0:=D.map_natCast 4
 have dn8:D (8:P)=0:=D.map_natCast 8
 have dn9:D (9:P)=0:=D.map_natCast 9
 have dn36:D (36:P)=0:=D.map_natCast 36
 have dn16:D (16:P)=0:=D.map_natCast 16
 rcases hs with rfl | rfl <;> fin_cases i <;>
   simp only [R,mkDerivation_X,fn,Matrix.cons_val_zero,Matrix.cons_val_one,
     Matrix.cons_val_two,x4,y16,z64,z,map_sub,map_add,map_mul,map_pow,
     a,b,h,aeval_X,map_ofNat]
 all_goals
   norm_num [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
     dn2,dn3,dn4,dn8,dn9,dn16,dn36,map_ofNat,
     DX0,DX1,DX2,z,a,b,h]
 all_goals ring
theorem scaled_intertwines {s:ℤ} (hs:s = -1 ∨ s = -3) (u:P) :
   4*D (aeval (fn s) u)=aeval (fn s) (R u):=by
 exact chain ((4:P) • D) R (fn s) (scaled_diff hs) u
def gh (c:ℚ):Fin 3 → P :=
 ![C c*a,(C c)^2*b,(C c)^3*h]
theorem dilation (c:ℚ) (u:P) :
   C c*R (aeval (gh c) u)=aeval (gh c) (R u):=by
 apply chain ((C c:P) • R) R (gh c) _ u
 have hc:R (C c)=0:=R.map_algebraMap c
 have rx:R a=a^2-b:=by simp [R,a]
 have ry:R b=4*(a*b-h):=by simp [R,b]
 have rz:R h=6*(a*h-b^2):=by simp [R,h]
 have rX (i:Fin 3):R (X i) = ![a^2-b,4*(a*b-h),6*(a*h-b^2)] i:=mkDerivation_X ℚ _ i
 intro i
 fin_cases i <;>
   norm_num [gh,Derivation.smul_apply,smul_eq_mul,nsmul_eq_mul,
     Derivation.leibniz,Derivation.leibniz_pow,hc,rx,ry,rz,rX,
     a,b,h,map_ofNat]
 all_goals ring
def dx (s:ℤ):P →ₐ[ℚ] P :=
 (aeval (fn s)).comp (aeval (gh (1/4)))
theorem intertwines {s:ℤ} (hs:s = -1 ∨ s = -3) (u:P) :
   D (dx s u)=dx s (R u):=by
 change D ((aeval (fn s)) ((aeval (gh (1/4))) u))=_
 have co:(C (1/4:ℚ):P)*4=1:=by
   have hq:=congrArg (C:ℚ →+* P) (show (1/4:ℚ)*4=1 by norm_num)
   simpa only [map_mul,map_one,map_ofNat] using hq
 calc
   _=C (1/4:ℚ)*(4*D (aeval (fn s) (aeval (gh (1/4)) u))):=by
     rw [← mul_assoc,co,one_mul]
   _=C (1/4:ℚ)*aeval (fn s) (R (aeval (gh (1/4)) u)):=by
     rw [scaled_intertwines hs]
   _=aeval (fn s) (C (1/4:ℚ)*R (aeval (gh (1/4)) u)):=by
     rw [map_mul,aeval_C]
     rfl
   _=_:=by rw [dilation]; rfl
theorem gs {s:ℤ} (hs:s = -1 ∨ s = -3) (k:ℕ) (u:P) :
   (D:P → P)^[k] (dx s u)=dx s ((R:P → P)^[k] u):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Function.iterate_succ_apply',ih,intertwines hs,Function.iterate_succ_apply']
def signs:Fin 3 → P:= ![-a,b,-h]
def flip:P →ₐ[ℚ] P:=aeval signs
theorem flip_R (u:P):flip (R u) = -R (flip u):=by
 symm
 apply chain (-R) R signs _ u
 intro i
 fin_cases i <;> norm_num [signs,R,a,b,h,mkDerivation_X,map_ofNat]
 all_goals ring
theorem flip_RR (u:P):flip (R (R u))=R (R (flip u)):=by
 rw [flip_R,flip_R,map_neg,neg_neg]
theorem flip_odd (k:ℕ) :
   flip ((R:P → P)^[2*k+1] a)=(R:P → P)^[2*k+1] a:=by
 induction k with
 | zero =>
   simp only [mul_zero,zero_add,Function.iterate_one]
   rw [flip_R]
   have hflip:flip a = -a:=by simp [flip,signs,a]
   rw [hflip,map_neg,neg_neg]
 | succ k ih =>
   rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega]
   rw [Function.iterate_succ_apply',Function.iterate_succ_apply',flip_RR,ih]
theorem eval_flip (w:ℚ) (u:P) :
   aeval ![0,0,w] (flip u)=aeval ![0,0,-w] u:=by
 induction u using MvPolynomial.induction_on with
 | C c=>simp [flip]
 | add u v hu hv=>simp only [map_add,hu,hv]
 | mul_X u i hu =>
   simp only [map_mul,aeval_X,hu]
   congr 1
   fin_cases i <;> simp [flip,signs,a,b,h]
theorem opposite_z (k:ℕ) (w:ℚ) :
   aeval ![0,0,-w] ((R:P → P)^[2*k+1] a) =
   aeval ![0,0,w] ((R:P → P)^[2*k+1] a):=by
 rw [← eval_flip,flip_odd]
theorem eval_embedding {s:ℤ} (hs:s = -1 ∨ s = -3) (u:P) :
   aeval ![(1:ℚ),0,0] (dx s u)=aeval ![0,0,(2+(s:ℚ))/8] u:=by
 induction u using MvPolynomial.induction_on with
 | C c=>simp [dx]
 | add u v hu hv=>simp only [map_add,hu,hv]
 | mul_X u i hu =>
   simp only [map_mul,hu,aeval_X]
   congr 1
   rcases hs with rfl | rfl <;> fin_cases i <;>
     norm_num [dx,fn,gh,x4,y16,z64,z,a,b,h,AlgHom.comp_apply]
lemma x4_normalize (s:ℤ):4*dx s a=x4 s:=by
 have co:(4:P)*C (1/4:ℚ)=1:=by
   have hc:=congrArg (C:ℚ →+* P) (show (4:ℚ)*(1/4)=1 by norm_num)
   simpa only [map_mul,map_one,map_ofNat] using hc
 change 4*(aeval (fn s) (aeval (gh (1/4)) (X 0)))=_
 simp only [aeval_X,gh,v0,map_mul,aeval_C,fn]
 change 4*(C (1/4:ℚ)*x4 s)=_
 rw [←mul_assoc,co,one_mul]
theorem local_linear (k:ℕ) :
   2*((D:P → P)^[k] h) =
     3*((D:P → P)^[k] (dx (-1) a)) - ((D:P → P)^[k] (dx (-3) a)):=by
 induction k with
 | zero =>
   simp only [Function.iterate_zero,id_eq]
   have h₁:=x4_normalize (-1)
   have h₃:=x4_normalize (-3)
   norm_num [x4] at h₁ h₃
   apply mul_left_cancel₀ (by norm_num:(4:P) ≠ 0)
   linear_combination h₃ - 3*h₁
 | succ k ih =>
   have h2:D (2:P)=0:=D.map_natCast 2
   have h3:D (3:P)=0:=D.map_natCast 3
   have hh:=congrArg D ih
   simpa only [Function.iterate_succ_apply',map_sub,Derivation.leibniz,
     smul_eq_mul,h2,h3,mul_zero,add_zero] using hh
theorem local_eq_level_one (k:ℕ) :
   aeval ![(1:ℚ),0,0] ((D:P → P)^[2*k+1] h) =
     aeval ![0,0,(1/8:ℚ)] ((R:P → P)^[2*k+1] a):=by
 have hh:=congrArg (aeval ![(1:ℚ),0,0]:P →ₐ[ℚ] ℚ) (local_linear (2*k+1))
 simp only [map_sub,map_mul,map_ofNat,
   gs (s:=-1) (Or.inl rfl),gs (s:=-3) (Or.inr rfl),
   eval_embedding (s:=-1) (Or.inl rfl),eval_embedding (s:=-3) (Or.inr rfl)] at hh
 norm_num1 at hh
 have sign:=opposite_z k (1/8)
 norm_num1 at sign
 rw [sign] at hh
 linarith
end ag
end
end
section
noncomputable section
namespace aF
open MvPolynomial
open scoped Matrix
def aE:Fin 3 → (Ps ℚ):= ![a,b,h]
theorem differentiate_aeval (u:(ag.P)) :
   bU (aeval aE u)=aeval aE (ag.D u):=by
 have hx (i:Fin 3):bU (aE i) =
     aeval aE (ag.D (X i)):=by
   fin_cases i
   · simpa [aE,ag.D,ag.a,ag.h]
       using parameterD_a
   · simpa [aE,ag.D,ag.a,ag.b,
       ag.h,ag.z,sub_eq_add_neg,add_assoc] using parameterD_b
   · simpa [aE,ag.D,ag.a,ag.b,
       ag.h,ag.z] using parameterD_h
 induction u using MvPolynomial.induction_on with
 | C c=>simp [bU,Derivation.smul_apply,smul_eq_mul]
 | add u v hu hv=>simp only [map_add,hu,hv]
 | mul_X u i hu=>simp only [map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,hu,hx,map_add]
theorem iterated_aeval (n:ℕ) (u:(ag.P)) :
   (bU:(Ps ℚ) → (Ps ℚ))^[n] (aeval aE u) =
     aeval aE ((ag.D:(ag.P) → (ag.P))^[n] u):=by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [Function.iterate_succ_apply',ih,differentiate_aeval]
theorem constant_coordinate (u:(ag.P)) :
   PowerSeries.constantCoeff (aeval aE u)=aeval ![(1:ℚ),0,0] u:=by
 induction u using MvPolynomial.induction_on with
 | C c=>simp
 | add u v hu hv=>simp only [map_add,hu,hv]
 | mul_X u i hu =>
   simp only [map_mul,aeval_X,hu]
   congr 1
   fin_cases i <;> simp [aE,b,h]
theorem iU (k:ℕ) :
   PowerSeries.constantCoeff ((bU:(Ps ℚ) → (Ps ℚ))^[2*k+1] h) =
   aeval ![0,0,(1/8:ℚ)] ((ag.R:(ag.P) → (ag.P))^[2*k+1] ag.a):=by
 have hcoord:aeval aE ag.h=h:=by simp [aE,ag.h]
 rw [←hcoord,iterated_aeval,constant_coordinate,ag.local_eq_level_one]
end aF
end
end
section
noncomputable section
namespace aF
open PowerSeries
theorem s_zero:constantCoeff s=0:=by simp [s]
theorem s_one:coeff 1 s=1:=by
 have e:=congrArg constantCoeff dQ
 simp only [map_mul,map_sub,map_pow,constantCoeff_one,constantCoeff_X,zero_pow (by decide:3 ≠ 0),sub_zero,a_zero,one_pow,mul_one] at e
 rw [←coeff_zero_eq_constantCoeff_apply,coeff_derivative] at e
 simpa using e
theorem has_s:HasSubst s:= .of_constantCoeff_zero' s_zero
def inverseParam:(Ps ℚ):=s.substInvOfIsUnit (s_one ▸ isUnit_one)
theorem inverse_left:inverseParam.subst s=X :=
 subst_substInvOfIsUnit_left s s_zero _
def fu:(Ps ℚ):=h.subst inverseParam
theorem gO:fu.subst s=h:=by
 have hi:HasSubst inverseParam:= .of_constantCoeff_zero' (constantCoeff_substInvOfIsUnit _ _)
 rw [fu,subst_comp_subst_apply hi has_s,inverse_left]
 exact PowerSeries.X_subst h
theorem jI (f:(Ps ℚ)) :
   bU (f.subst s)=((derivative ℚ) f).subst s:=by
 change ((1-X^3)*a^2)*(derivative ℚ) (f.subst s)=_
 rw [derivative_subst has_s]
 calc
   _=((derivative ℚ) f).subst s*((derivative ℚ) s*((1-X^3)*a^2)):=by ring
   _=_:=by rw [dQ,mul_one]
theorem parameter_iterate (f:(Ps ℚ)) (k:ℕ) :
   (bU:(Ps ℚ) → (Ps ℚ))^[k] (f.subst s)=(((derivative ℚ):(Ps ℚ) → (Ps ℚ))^[k] f).subst s:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,jI]
theorem constant_subst_s (f:(Ps ℚ)):constantCoeff (f.subst s)=constantCoeff f:=by
 have hz:constantCoeff (f-C (constantCoeff f))=0:=by simp
 obtain ⟨q,hq⟩:=X_dvd_iff.mpr hz
 have he:f=C (constantCoeff f)+X*q:=by rw [←hq]; ring
 calc
   _=constantCoeff ((C (constantCoeff f)+X*q).subst s):=congrArg (fun v=>constantCoeff (v.subst s)) he
   _=_:=by rw [subst_add has_s,subst_mul has_s,subst_X has_s,subst_C,map_add,map_mul,s_zero]; change constantCoeff (C (constantCoeff f))+0*_=_; simp
theorem factorial_logSlope (k:ℕ) :
   (k.factorial:ℚ)*coeff k fu=constantCoeff ((bU:(Ps ℚ) → (Ps ℚ))^[k] h):=by
 rw [←gO,parameter_iterate,constant_subst_s,←coeff_zero_eq_constantCoeff_apply,
   coeff_iterate_derivative]
 simp
theorem factorial_logSlope_odd (k:ℕ) :
   ((2*k+1).factorial:ℚ)*coeff (2*k+1) fu =
     MvPolynomial.aeval ![0,0,(1/8:ℚ)] ((ag.R:ag.P → _)^[2*k+1] ag.a):=by
 rw [factorial_logSlope,iU]
end aF
end
end
section
namespace bx
open PowerSeries
variable {p:ℕ} [Fact p.Prime]
theorem gJ (f:Ps (Zm p)) :
   coeff (p-1) (derivative (Zm p) f)=0:=by
 have hp:=(Fact.out:p.Prime).pos
 rw [coeff_derivative,← Nat.cast_one (R:=Zm p),← Nat.cast_add,
   show p-1+1=p by omega,ZMod.natCast_self,mul_zero]
theorem pullback_coeff (G S:Ps (Zm p))
   (s0:constantCoeff S=0) (s1:coeff 1 S=1) :
   coeff (p-1) (G.subst S*derivative (Zm p) S)=coeff (p-1) G:=by
 have hp:=(Fact.out:p.Prime).pos
 have hs:HasSubst S:=by simp [HasSubst,← PowerSeries.constantCoeff.eq_def,s0]
 obtain ⟨U,hU⟩:=X_dvd_iff.mpr s0
 have u0:constantCoeff U=1:=by
   rw [hU] at s1
   have hh:=coeff_X_pow_mul U 1 0
   simp only [pow_one,zero_add,coeff_zero_eq_constantCoeff_apply] at hh
   exact hh.symm.trans s1
 let Q:Ps (Zm p):=mk fun n=>coeff (n-1) G / (n:Zm p)
 let d:=derivative (Zm p)
 let g:=coeff (p-1) G
 have jet:X^p ∣ G - d Q - C g*X^(p-1):=by
   apply X_pow_dvd_iff.mpr
   intro n hn
   rw [map_sub,map_sub,coeff_C_mul_X_pow]
   by_cases he:n=p-1
   · subst n
     simp [d,g,gJ]
   · have nz:((n+1:ℕ):Zm p) ≠ 0:=by
       rw [ne_eq,ZMod.natCast_eq_zero_iff]
       exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
     simp only [d,coeff_derivative,Q,coeff_mk,Nat.add_sub_cancel,if_neg he,sub_zero,Nat.cast_add_one] at *
     field_simp
     ring
 obtain ⟨V,hV⟩:=jet
 have resV:coeff (p-1) ((X^p*V:Ps (Zm p)).subst S*d S)=0:=by
   rw [subst_mul hs,subst_pow hs,subst_X hs,hU,mul_pow]
   rw [mul_assoc,mul_assoc,coeff_X_pow_mul',if_neg (by omega)]
 have resQ:coeff (p-1) ((d Q).subst S*d S)=0:=by
   rw [← derivative_subst hs]
   exact gJ _
 have resX:coeff (p-1) ((C g*X^(p-1):Ps (Zm p)).subst S*d S)=g:=by
   rw [subst_mul hs,subst_C,subst_pow hs,subst_X hs]
   change coeff (p-1) (C g*S^(p-1)*d S)=g
   rw [mul_assoc,coeff_C_mul,hU,mul_pow,mul_assoc,coeff_X_pow_mul']
   simp only [le_refl,if_true,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_mul,map_pow,u0,one_pow,one_mul]
   have cc:constantCoeff (d (X*U))=1:=by
     rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
     simpa [hU] using s1
   rw [cc,mul_one]
 have he:G=d Q+C g*X^(p-1)+X^p*V:=by rw [← hV]; ring
 rw [he,subst_add hs,subst_add hs,add_mul,add_mul,map_add,map_add,resQ,resX,resV]
 change 0+g+0=_
 rw [zero_add,add_zero]
 exact congrArg (coeff (p-1)) he
theorem parameter_coeff (H S:Ps (Zm p))
   (s0:constantCoeff S=0) (s1:coeff 1 S=1) :
   coeff (p-1) (S*H.subst S*derivative (Zm p) S)=coeff (p-2) H:=by
 have hp:=(Fact.out:p.Prime).two_le
 have hs:HasSubst S:=by simp [HasSubst,← PowerSeries.constantCoeff.eq_def,s0]
 have he:=pullback_coeff (X*H) S s0 s1
 rw [subst_mul hs,subst_X hs] at he
 rw [he]
 calc coeff (p-1) (X*H)=coeff ((p-2)+1) (X^1*H):=by rw [pow_one,show p-2+1=p-1 by omega]
      _=_:=coeff_X_pow_mul H 1 (p-2)
end bx
end
section
namespace bx
open PowerSeries ad
variable {p:ℕ} [Fact p.Prime]
theorem iv {A B:Ps ℚ} {a b:Ps (Zm p)} {n:ℕ}
   (ha : ∀ i ≤ n,ab p (coeff i A) (coeff i a))
   (hb : ∀ i ≤ n,ab p (coeff i B) (coeff i b)) :
   ab p (coeff n (A*B)) (coeff n (a*b)):=by
 rw [coeff_mul,coeff_mul]
 apply ab.sum
 intro ij hij
 have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
 exact (ha ij.1 (by omega)).mul (hb ij.2 (by omega))
theorem jet_pow {S:Ps ℚ} {s:Ps (Zm p)} {n:ℕ}
   (hs : ∀ i ≤ n,ab p (coeff i S) (coeff i s)) (k:ℕ) :
   ab p (coeff n (S^k)) (coeff n (s^k)):=by
 induction k generalizing n with
 | zero =>
   by_cases hn:n=0
   · simpa [hn] using ab.one p
   · simpa [coeff_one,hn] using ab.zero p
 | succ k ih =>
   rw [pow_succ,pow_succ]
   exact iv (fun i hi=>ih (fun j hj=>hs j (hj.trans hi))) hs
theorem subst_sum {K:Type*} [Field K] (S G:Ps K)
   (s0:constantCoeff S=0) (n:ℕ) :
   coeff n (G.subst S) = ∑ k ∈ Finset.range (n+1),coeff k G*coeff n (S^k):=by
 have hS:HasSubst S:=by simp [HasSubst,← PowerSeries.constantCoeff.eq_def,s0]
 rw [coeff_subst' hS]
 simp only [smul_eq_mul]
 apply finsum_eq_sum_of_support_subset
 intro k hk
 simp only [Finset.coe_range,Set.mem_Iio]
 by_contra! ho
 obtain ⟨U,hU⟩:=X_dvd_iff.mpr s0
 rw [Function.mem_support,hU,mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero] at hk
 exact hk rfl
theorem jet_subst {S G:Ps ℚ} {s g:Ps (Zm p)} {n:ℕ}
   (s0:constantCoeff S=0) (t0:constantCoeff s=0)
   (hs : ∀ i ≤ n,ab p (coeff i S) (coeff i s))
   (hg : ∀ i ≤ n,ab p (coeff i G) (coeff i g)) :
   ab p (coeff n (G.subst S)) (coeff n (g.subst s)):=by
 rw [subst_sum S G s0,subst_sum s g t0]
 apply ab.sum
 intro k hk
 exact (hg k (by simpa using hk)).mul (jet_pow hs k)
theorem gV (S G:Ps ℚ) (s g:Ps (Zm p))
   (s0:constantCoeff S=0) (t0:constantCoeff s=0) (t1:coeff 1 s=1)
   (hs : ∀ i ≤ p - 1,ab p (coeff i S) (coeff i s))
   (hg : ∀ i ≤ p - 2,ab p (coeff i G) (coeff i g)) :
   ab p (coeff (p - 1) (S*G.subst S*derivative ℚ S)) (coeff (p - 2) g):=by
 rw [← parameter_coeff g s t0 t1,mul_assoc,mul_assoc,coeff_mul,coeff_mul]
 apply ab.sum
 intro ij hij
 have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij
 by_cases hz:ij.1=0
 · simpa [hz,coeff_zero_eq_constantCoeff_apply,s0,t0] using ab.zero p
 apply (hs ij.1 (by omega)).mul
 apply iv
 · intro k hk
   exact jet_subst s0 t0 (fun i hi=>hs i (by omega)) (fun i hi=>hg i (by omega))
 · intro k hk
   rw [coeff_derivative,coeff_derivative]
   simpa using (hs (k+1) (by omega)).mul (ab.cn p (k+1))
theorem iP (S G:Ps ℚ)
   (s0:constantCoeff S=0) (s1:coeff 1 S=1)
   (hs : ∀ i ≤ p - 1,((coeff i S).den:Zm p) ≠ 0)
   (hg : ∀ i ≤ p - 2,((coeff i G).den:Zm p) ≠ 0) :
   ab p (coeff (p - 1) (S*G.subst S*derivative ℚ S)) ((coeff (p - 2) G:ℚ):Zm p):=by
 let s:Ps (Zm p):=mk fun i=>((coeff i S:ℚ):Zm p)
 let g:Ps (Zm p):=mk fun i=>((coeff i G:ℚ):Zm p)
 have t0:constantCoeff s=0:=by simp [s,s0]
 have t1:coeff 1 s=1:=by simp [s,s1]
 simpa only [g,coeff_mk] using gV S G s g s0 t0 t1
   (fun i hi=>⟨hs i hi,by simp [s]⟩) (fun i hi=>⟨hg i hi,by simp [g]⟩)
end bx
end
section
namespace bx
open PowerSeries ad
variable {p:ℕ} [Fact p.Prime]
theorem leading_power (S:Ps ℚ) (s0:constantCoeff S=0)
   (s1:coeff 1 S=1) (k:ℕ):coeff k (S^k)=1:=by
 obtain ⟨U,hU⟩:=X_dvd_iff.mpr s0
 have hu:constantCoeff U=1:=by
   rw [hU,← zero_add 1,coeff_succ_X_mul] at s1
   simpa using s1
 rw [hU,mul_pow,coeff_X_pow_mul']
 simp [hu]
theorem integral_subst_iff (S G:Ps ℚ) (s0:constantCoeff S=0)
   (s1:coeff 1 S=1) (n:ℕ)
   (hs : ∀ i ≤ n,((coeff i S).den:Zm p) ≠ 0) :
   (∀ i ≤ n,((coeff i (G.subst S)).den:Zm p) ≠ 0) ↔
     ∀ i ≤ n,((coeff i G).den:Zm p) ≠ 0:=by
 let s:Ps (Zm p):=mk fun i=>((coeff i S:ℚ):Zm p)
 have hs' (k:ℕ) (hk:k ≤ n):ab p (coeff k S) (coeff k s) :=
   ⟨hs k hk,by simp [s]⟩
 constructor
 · intro h i
   induction i using Nat.strong_induction_on with
   | h i ih =>
     intro hi
     have ht:=subst_sum S G s0 i
     rw [Finset.sum_range_succ,leading_power S s0 s1,mul_one] at ht
     have eq:coeff i G=coeff i (G.subst S) +
         -(∑ k ∈ Finset.range i,coeff k G*coeff i (S^k)):=by rw [ht]; ring
     have bh:ab p (∑ k ∈ Finset.range i,coeff k G*coeff i (S^k))
         (∑ k ∈ Finset.range i,((coeff k G:ℚ):Zm p)*coeff i (s^k)):=by
       apply ab.sum
       intro k hk
       have hl:=Finset.mem_range.mp hk
       have hG:ab p (coeff k G) ((coeff k G:ℚ):Zm p) :=
         ⟨ih k hl (hl.le.trans hi),rfl⟩
       exact hG.mul (jet_pow (fun j hj=>hs' j (hj.trans hi)) k)
     have pullback:ab p (coeff i (G.subst S)) ((coeff i (G.subst S):ℚ):Zm p) :=
       ⟨h i hi,rfl⟩
     rw [eq]
     exact (pullback.add bh.neg).1
 · intro h i hi
   let g:Ps (Zm p):=mk fun k=>((coeff k G:ℚ):Zm p)
   have h0:constantCoeff s=0:=by simp [s,s0]
   exact (jet_subst s0 h0 (fun k hk=>hs' k (hk.trans hi))
     (g:=g) (fun k hk=>⟨h k (hk.trans hi),by simp [g]⟩)).1
end bx
end
section
namespace aF
open PowerSeries ad bx
noncomputable def bZ (n:ℕ):ℚ :=
 MvPolynomial.aeval ![0,0,(1/8:ℚ)] ((ag.R:ag.P → _)^[n] ag.a)
theorem wilson_two_back (p:ℕ) [Fact p.Prime]:((p-2).factorial:Zm p)=1:=by
 have two:=(Fact.out:p.Prime).two_le
 have w:=ZMod.wilsons_lemma p
 have pred:((p-1:ℕ):Zm p) = -1:=by
   rw [Nat.cast_sub (by omega),ZMod.natCast_self]; simp
 have e:=Nat.factorial_succ (p-2)
 rw [show p-2+1=p-1 by omega] at e
 have eq:=congrArg (fun k:ℕ=>(k:Zm p)) e
 simp only [Nat.cast_mul] at eq
 rw [pred,w,neg_one_mul] at eq
 linear_combination eq
theorem cubic_residue_eq_cm {p m:ℕ} [Fact p.Prime] (split:p=3*m+1)
   (hs : ∀ i ≤ p-1,((coeff i s).den:Zm p) ≠ 0)
   (hh : ∀ i ≤ p-2,((coeff i h).den:Zm p) ≠ 0) :
   ((coeff (p-1) (s*h*derivative ℚ s):ℚ):Zm p)=(bZ (p-2):Zm p):=by
 have hp:p.Prime:=Fact.out
 obtain ⟨k,hk⟩:Odd (p-2):=by
   obtain ⟨l,hl⟩:=hp.odd_of_ne_two (by omega)
   exact ⟨l-1,by have:=hp.two_le; omega⟩
 have slope:=(integral_subst_iff s fu s_zero s_one (p-2) (fun i hi=>hs i (by omega))).mp
     (by simpa only [gO] using hh)
 have jet:=(iP s fu s_zero s_one hs slope).2
 rw [gO] at jet
 rw [jet]
 have fac:=factorial_logSlope_odd k
 change ((2*k+1).factorial:ℚ)*coeff (2*k+1) fu=bZ (2*k+1) at fac
 rw [←hk] at fac
 have red:=congrArg (fun x:ℚ=>(x:Zm p)) fac
 have matchFac:=(ab.cn p (p-2).factorial).mul
     (show ab p (coeff (p-2) fu) ((coeff (p-2) fu:ℚ):Zm p) from ⟨slope _ le_rfl,rfl⟩)
 rw [matchFac.2,wilson_two_back,one_mul] at red
 exact red
end aF
end
section
namespace aX
def red (p:ℕ):Zm (p^2) →+* Zm p:=ZMod.castHom (dvd_pow_self p (by decide:2≠0)) _
def teich {p:ℕ} (x:Zm p):Zm (p^2):=(x.val:Zm (p^2))^p
theorem add_square_zero_pow {R:Type*} [CommRing R] (a t:R) (nil:t^2=0) (n:ℕ) :
   (a+t)^(n+1)=a^(n+1)+((n: R)+1)*a^n*t:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [pow_succ (a+t) (n+1),ih,Nat.cast_succ,pow_succ a (n+1),pow_succ a n]
   linear_combination ((n:R)+1)*a^n*nil
variable {p:ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem p_sq_zero:(p:Zm (p^2))^2=0:=by
 rw [← Nat.cast_pow,ZMod.natCast_self]
@[simp] theorem red_teich (x:Zm p):red p (teich x)=x:=by
 simp [teich,ZMod.pow_card]
theorem cP (n:ℕ):teich (n:Zm p)=(n:Zm (p^2))^p:=by
 let a:Zm (p^2):=(n%p:ℕ)
 let t:Zm (p^2):=(p:Zm (p^2))*(n/p:ℕ)
 have lift:(n:Zm (p^2))=a+t:=by
   dsimp [a,t]
   simpa only [Nat.cast_add,Nat.cast_mul] using
     congrArg (fun k:ℕ=>(k:Zm (p^2))) (Nat.mod_add_div n p).symm
 have nil:t^2=0:=by simp [t,mul_pow,p_sq_zero]
 have pt:(p:Zm (p^2))*t=0:=by
   simp [t,← mul_assoc,← sq,p_sq_zero]
 have hp:p-1+1=p:=Nat.sub_add_cancel (Fact.out:p.Prime).one_le
 have h:=add_square_zero_pow a t nil (p-1)
 rw [← Nat.cast_one (R:=Zm (p^2)),← Nat.cast_add,hp] at h
 change ((n:Zm p).val:Zm (p^2))^p=_
 rw [ZMod.val_natCast,lift,h]
 change a^p=a^p+(p:Zm (p^2))*a^(p-1)*t
 rw [mul_right_comm,pt,zero_mul,add_zero]
theorem fi (y:Zm (p^2)):y^p=teich (red p y):=by
 obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective y
 rw [map_natCast,cP]
@[simp] theorem teich_zero:teich (0:Zm p)=0:=by
 simpa [(Fact.out:p.Prime).ne_zero] using cP (p:=p) 0
@[simp] theorem teich_one:teich (1:Zm p)=1:=by
 simpa using cP (p:=p) 1
@[simp] theorem teich_mul (x y:Zm p):teich (x*y)=teich x*teich y:=by
 obtain ⟨m,rfl⟩:=ZMod.natCast_zmod_surjective x
 obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective y
 rw [← Nat.cast_mul,cP,cP,cP,Nat.cast_mul,mul_pow]
@[simp] theorem gG (x:Zm p) (n:ℕ):teich (x^n)=teich x^n:=by
 induction n with
 | zero=>simp
 | succ n ih=>simp [pow_succ,ih]
theorem teich_pow_pred {x:Zm p} (hx:x≠0):teich x^(p-1)=1:=by
 rw [← gG,ZMod.pow_card_sub_one_eq_one hx,teich_one]
theorem teich_isUnit {x:Zm p} (hx:x≠0):IsUnit (teich x):=by
 have h:=teich_pow_pred hx
 apply (isUnit_pow_iff (by have hp:=(Fact.out:p.Prime).two_le; omega:p-1≠0)).mp
 rw [h]
 exact isUnit_one
theorem bR {y:Zm (p^2)} (hy:red p y ≠ 0):IsUnit y:=by
 apply (isUnit_pow_iff (Fact.out:p.Prime).ne_zero).mp
 rw [fi]
 exact teich_isUnit hy
end aX
end
section
noncomputable section
namespace ay
open MvPolynomial ad
theorem rationalize (P:aa.P) :
   map (Int.castRingHom ℚ) (aa.R P)=ag.R (map (Int.castRingHom ℚ) P):=by
 induction P using induction_on with
 | C z=>simp
 | add x y hx hy=>simp [hx,hy]
 | mul_X x i hx =>
   simp only [map_mul,map_X,Derivation.leibniz,smul_eq_mul,map_add,hx]
   congr 2
   fin_cases i <;>
     simp [aa.R,ag.R,aa.a,aa.b,
       aa.h,ag.a,ag.b,ag.h]
theorem rationalize_iterate (n:ℕ) :
   map (Int.castRingHom ℚ) (aa.R^[n] aa.a) =
     ag.R^[n] ag.a:=by
 induction n with
 | zero=>simp [aa.a,ag.a]
 | succ n ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',rationalize,ih]
variable {p:ℕ} [Fact p.Prime]
theorem cm_base (hp:3 < p) :
   ab p (1/8:ℚ) (aX.red p ((8:(Zm (p^2)))⁻¹)):=by
 have two:(2:Zm p) ≠ 0:=fun h=>Nat.not_dvd_of_pos_of_lt (by decide:0<2)
   (by omega:2<p) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
 have eight:(8:Zm p) ≠ 0:=by rw [show (8:Zm p)=2^3 by norm_num]; exact pow_ne_zero 3 two
 have hu:IsUnit (8:(Zm (p^2))):=aX.bR (by rw [map_ofNat]; exact eight)
 have he:=congrArg (aX.red p) (ZMod.mul_inv_of_unit (8:(Zm (p^2))) hu)
 rw [map_mul,map_ofNat,map_one] at he
 have hi:aX.red p ((8:(Zm (p^2)))⁻¹)=(8:Zm p)⁻¹ :=
   eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
 rw [hi]
 norm_num [ab,Rat.cast_def,eight]
theorem cm_polynomial (hp:3 < p) (P:aa.P) :
   ab p (eval₂ (Int.castRingHom ℚ) ![0,0,1/8] P)
     (aX.red p (eval₂ (Int.castRingHom (Zm (p^2))) ![0,0,(8:(Zm (p^2)))⁻¹] P)):=by
 induction P using induction_on with
 | C c =>
   rw [eval₂_C,eval₂_C]
   simp [ab]
 | add P Q h k=>simpa [eval₂_add] using h.add k
 | mul_X P i h =>
   simp only [eval₂_mul,eval₂_X,map_mul]
   apply h.mul
   fin_cases i
   · simpa using ab.zero p
   · simpa using ab.zero p
   · exact cm_base hp
theorem cm_integral_evaluation (hp:3 < p) (n:ℕ) :
   aX.red p (eval₂ (Int.castRingHom (Zm (p^2))) ![0,0,(8:(Zm (p^2)))⁻¹]
     (aa.R^[n] aa.a))=(aF.bZ n:Zm p):=by
 unfold aF.bZ
 rw [←rationalize_iterate]
 change _=(((eval₂ (RingHom.id ℚ) ![0,0,1/8] ((map (Int.castRingHom ℚ)) _)):ℚ):Zm p)
 rw [eval₂_map]
 exact (cm_polynomial hp _).2.symm
end ay
end
end
section
noncomputable section
namespace ac
open PowerSeries Complex UpperHalfPlane EisensteinSeries Function
theorem sigma_cast (k n:ℕ):(ArithmeticFunction.sigma k n:ℂ)=br k n:=by
 simp [ArithmeticFunction.sigma_apply,br]
theorem aU:UpperHalfPlane.qExpansion 1 ModularForm.E₄=E4:=by
 ext n
 rw [E_qExpansion_coeff _ ⟨2,rfl⟩,E4,aT,coeff_mk]
 norm_num [show bernoulli 4 = -1 / 30 by decide +kernel,sigma_cast]
theorem bi:UpperHalfPlane.qExpansion 1 ModularForm.E₆=E6:=by
 ext n
 rw [E_qExpansion_coeff _ ⟨3,rfl⟩,E6,aT,coeff_mk]
 norm_num [show bernoulli 6=1 / 42 by decide +kernel,sigma_cast]
theorem dl:Periodic (EisensteinSeries.E2 ∘ ofComplex) 1:=by
 intro w
 by_cases! hw:0 < im w
 · have hw1:0 < im (w+1):=by simpa using hw
   simp only [comp_apply,ofComplex_apply_of_im_pos hw1,ofComplex_apply_of_im_pos hw,
     E2_eq_tsum_cexp]
   simp [mul_add,Complex.exp_add,Complex.exp_two_pi_mul_I]
 · have hw1:im (w+1) ≤ 0:=by simpa using hw
   simp [ofComplex_apply_of_im_nonpos hw1,ofComplex_apply_of_im_nonpos hw]
theorem bX:UpperHalfPlane.qExpansion 1 EisensteinSeries.E2=E2:=by
 ext n
 symm
 let f:ContinuousMap ℍ ℂ:=⟨EisensteinSeries.E2,E2_mdifferentiable.continuous⟩
 apply UpperHalfPlane.qExpansion_coeff_unique f (h:=1)
     (c:=fun m=>coeff m (E2:Ps ℂ)) one_pos _ _ n
 · apply UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
     (by simpa using dl) E2_mdifferentiable isBoundedAtImInfty_E2
 intro τ
 simpa [f,E2,aT,sigma_cast,Function.Periodic.qParam] using hasSum_qExpansion_E2 (z:=τ)
end ac
end
end
section
noncomputable section
open scoped ModularForm
open UpperHalfPlane MvPolynomial ModularForm EisensteinSeries MatrixGroups
namespace aL
abbrev wt:Fin 2 → ℕ:= ![4,6]
abbrev bW:Mv (Fin 2) ℂ →+* Ps ℂ :=
 MvPolynomial.eval₂Hom PowerSeries.C ![ac.E4,ac.E6]
lemma delta_qexp :
   bW (MvPolynomial.C (1/1728)*(X 0^3-X 1^2)) =
     qExpansion 1 discriminant:=by
 let F:ModularForm 𝒮ℒ 12:=(E₄.pow 3).mcast (by decide) - (E₆.pow 2).mcast (by decide)
 have hf:(1/1728:ℂ) • ⇑F=discriminant:=by
   ext z
   simp [F,discriminant_eq_E₄_cube_sub_E₆_sq,div_eq_mul_inv,mul_comm]
   rfl
 rw [←hf,ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL _ F]
 have qF:qExpansion 1 F=ac.E4^3 - ac.E6^2:=by
   have eq : ⇑F = ⇑(E₄.pow 3) - ⇑(E₆.pow 2):=by
     simp [F]
   rw [eq,ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (E₄.pow 3) (E₆.pow 2),
       ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
       ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
       ac.aU,ac.bi]
 rw [qF]
 simp [bW,Algebra.smul_def]
lemma monomial_form (a b:ℕ) {k:ℤ} (hk:(a:ℤ)*4+b*6=k) :
   ∃ f:ModularForm 𝒮ℒ k,qExpansion 1 f=bW (X 0^a*X 1^b) ∧
     (qExpansion 1 f).coeff 0=1:=by
 let f:=((E₄.pow a).mul (E₆.pow b)).mcast hk
 have h:qExpansion 1 f=ac.E4^a*ac.E6^b:=by
   rw [show qExpansion 1 f=qExpansion 1 ((E₄.pow a).mul (E₆.pow b)) from
       ModularForm.qExpansion_mcast hk rfl _,ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
     ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
     ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
     ac.aU,ac.bi]
 exact ⟨f,by simpa [bW] using h,by simp [h]⟩
theorem complex_weighted_rep (k:ℕ) (f:ModularForm 𝒮ℒ k) :
   ∃ P:Mv (Fin 2) ℂ,IsWeightedHomogeneous wt P k ∧ bW P=qExpansion 1 f:=by
 induction k using Nat.strong_induction_on with
 | h k ih =>
   by_cases parity:Odd k
   · exact ⟨0,isWeightedHomogeneous_zero _ _ _,by simp [UpperHalfPlane.qExpansion_zero,levelOne_odd_weight_eq_zero parity.natCast f]⟩
   by_cases two:k=2
   · subst k
     exact ⟨0,isWeightedHomogeneous_zero _ _ _,by simp [UpperHalfPlane.qExpansion_zero,rank_zero_iff_forall_zero.mp levelOne_weight_two_rank_zero f]⟩
   have ev:=Nat.even_iff.mp (Nat.not_odd_iff_even.mp parity)
   obtain ⟨a,b,hab⟩ : ∃ a b:ℕ,a*4+b*6=k:=⟨k/4-k%4/2,k%4/2,by omega⟩
   obtain ⟨m,hm,hm1⟩:=monomial_form a b (k:=k) (by exact_mod_cast hab)
   let c:=(qExpansion 1 f).coeff 0
   let M:Mv (Fin 2) ℂ:=MvPolynomial.C c*(X 0^a*X 1^b)
   have hmwt:IsWeightedHomogeneous wt M k:=by
     apply IsWeightedHomogeneous.C_mul
     simpa [wt,←hab] using
       (((isWeightedHomogeneous_X (R:=ℂ) wt 0).pow a).mul ((isWeightedHomogeneous_X (R:=ℂ) wt 1).pow b))
   let g:=f - c • m
   have hg:qExpansion 1 g=qExpansion 1 f - bW M:=by
     change qExpansion 1 (⇑f - ⇑(c • m))=_
     rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • m)]
     change qExpansion 1 f - qExpansion 1 (c • ⇑m)=_
     rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,hm]
     simp [M,bW,Algebra.smul_def]
   have hzero:(qExpansion 1 g).coeff 0=0:=by
     rw [hg]
     simp [M,c,bW]
   have hfac:=qExpansion_eq_qExpansion_discriminant_mul g hzero
   let g':=CuspForm.discriminantEquiv (toCuspForm g hzero)
   change qExpansion 1 g=qExpansion 1 discriminant*qExpansion 1 g' at hfac
   by_cases hsmall:k < 12
   · have hg' : g' = 0:=rank_zero_iff_forall_zero.mp (levelOne_neg_weight_rank_zero (by omega)) g'
     rw [hg'] at hfac
     simp [UpperHalfPlane.qExpansion_zero] at hfac
     exact ⟨M,hmwt,(sub_eq_zero.mp (hg.symm.trans hfac)).symm⟩
   · have hw:((k-12:ℕ):ℤ)=(k:ℤ)-12:=by omega
     obtain ⟨Q,hQ,heval⟩:=ih (k-12) (by omega) (g'.mcast hw.symm)
     simp only [ModularForm.coe_mcast] at heval
     let D:Mv (Fin 2) ℂ:=MvPolynomial.C (1/1728)*(X 0^3-X 1^2)
     have hD:IsWeightedHomogeneous wt D 12:=by
       apply IsWeightedHomogeneous.C_mul
       exact ((isWeightedHomogeneous_X (R:=ℂ) wt 0).pow 3).sub ((isWeightedHomogeneous_X (R:=ℂ) wt 1).pow 2)
     refine ⟨D*Q+M, ?_, ?_⟩
     · exact ((show 12+(k-12)=k by omega) ▸ hD.mul hQ).add hmwt
     · rw [map_add,map_mul,show bW D=_ from delta_qexp,heval,←hfac,hg,sub_add_cancel]
theorem jc (k:ℕ) (f:ModularForm 𝒮ℒ k) :
   ∃ P:Mv (Fin 2) ℂ,(∀ d ∈ P.support,4*d 0+6*d 1=k) ∧
     MvPolynomial.eval₂ PowerSeries.C ![ac.E4,ac.E6] P =
     qExpansion 1 f:=by
 obtain ⟨P,hom,h⟩:=complex_weighted_rep k f
 refine ⟨P,?_,h⟩
 intro d hd
 have key:=hom (MvPolynomial.mem_support_iff.mp hd)
 simpa [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_two,wt,Nat.mul_comm] using key
end aL
end
end
section
namespace az
open ad Finset
variable {p:ℕ} [Fact p.Prime]
theorem el {d:ℕ} (hd:(d:Zm p) ≠ 0) :
   ab p ((d:ℚ)⁻¹) ((d:Zm p)⁻¹):=by
 have hdpos:0 < d:=Nat.pos_of_ne_zero fun e=>hd (by simp [e])
 refine ⟨?_, ?_⟩
 · rwa [Rat.inv_natCast_den_of_pos hdpos]
 · rw [Rat.cast_inv_of_ne_zero,Rat.cast_natCast]
   simpa using hd
theorem initial_weights (hp:7 ≤ p) :
   ab p (∑ j ∈ range 3,((p+2).choose j:ℚ)*bernoulli j) (1/6):=by
 have nz₂:(2:Zm p) ≠ 0:=cw (s:=2) (by decide) (by omega)
 have nz₆:(6:Zm p) ≠ 0:=cw (s:=6) (by decide) (by omega)
 let _:NeZero (2:Zm p):=⟨nz₂⟩
 have b₁:ab p (bernoulli 1) (-(2:Zm p)⁻¹):=by
   simpa only [bernoulli_one,neg_div,one_div,Nat.cast_ofNat] using
     (el (d:=2) (by simpa using nz₂)).neg
 have b₂:ab p (bernoulli 2) ((6:Zm p)⁻¹):=by
   simpa only [bernoulli_two,Nat.cast_ofNat] using
     (el (d:=6) (by simpa using nz₆))
 have weight₁:ab p (((p+2).choose 1:ℕ):ℚ) (2:Zm p):=by
   simpa using ab.cn p (p+2)
 have weight₂:ab p (((p+2).choose 2:ℕ):ℚ) (1:Zm p):=by
   have red:(((p+2).choose 2:ℕ):Zm p)=1:=by
     rw [Nat.cast_choose_two]
     push_cast
     simp only [ZMod.natCast_self,zero_add]
     field_simp
     ring
   exact red ▸ ab.cn p ((p+2).choose 2)
 have h:=((ab.one p).add (weight₁.mul b₁)).add (weight₂.mul b₂)
 simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_zero_right,Nat.cast_one,
   bernoulli_zero,mul_one]
 convert h using 1
 field_simp
 ring
end az
end
section
namespace az
open ad Finset
theorem inv_nat_den {p d:ℕ} [Fact p.Prime] (hd:0 < d) (hlt:d < p) :
   ((((d:ℚ)⁻¹).den:ℕ):Zm p) ≠ 0:=by
 have h:(d:Zm p) ≠ 0:=cw hd hlt
 simpa [Rat.den_inv,Nat.ne_of_gt hd] using h
theorem bernoulli_den_below {p j:ℕ} [Fact p.Prime] (hlt:j < p-1) :
   ((bernoulli j).den:Zm p) ≠ 0:=by
 induction j using Nat.strong_induction_on with
 | h j ih =>
   by_cases hj:j=0
   · simp [hj]
   let t (i:ℕ):=((j+1).choose i:ℚ)*bernoulli i
   let r (i:ℕ):=((j+1).choose i:Zm p)*(bernoulli i:Zm p)
   have hs:ab p (∑ i ∈ range j,t i) (∑ i ∈ range j,r i):=by
     apply ab.sum
     intro i hi
     have hi':=mem_range.mp hi
     exact (ab.cn p _).mul ⟨ih i hi' (by omega),rfl⟩
   have step:=sum_bernoulli (j+1)
   rw [sum_range_succ,if_neg (by omega),Nat.choose_succ_self_right] at step
   have eqn:bernoulli j = -(∑ i ∈ range j,t i)*((j+1:ℕ):ℚ)⁻¹:=by
     apply (eq_mul_inv_iff_mul_eq₀ (by positivity)).2
     dsimp [t]
     linarith
   rw [eqn]
   exact (hs.neg.mul (show ab p ((j+1:ℕ):ℚ)⁻¹ _ from
     ⟨inv_nat_den (by omega) (by omega),rfl⟩)).1
theorem regular_term {p j:ℕ} [Fact p.Prime] (hp:7 ≤ p) (hj:3 ≤ j) (hlt:j < p-1) :
   ab p (((p+2).choose j:ℚ)*bernoulli j) 0:=by
 have h:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p+2) (k:=j)
 rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega:2<p),Nat.mod_eq_of_lt (by omega:j<p),
   Nat.choose_eq_zero_of_lt (by omega:2<j),zero_mul] at h
 have hz:((p+2).choose j:Zm p)=0:=by
   exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.modEq_zero_iff_dvd.mp h)
 have hm:ab p (bernoulli j) (bernoulli j:Zm p):=⟨bernoulli_den_below hlt,rfl⟩
 simpa only [hz,zero_mul] using (ab.cn p ((p+2).choose j)).mul hm
end az
end
section
namespace az
open Finset ad
variable {p:ℕ} [Fact p.Prime]
theorem one_div_nat (q:ℕ) (nz:(q:Zm p) ≠ 0) :
   ab p (1/(q:ℚ)) (1/(q:Zm p)):=by
 have nq:q ≠ 0:=by rintro rfl; simp at nz
 constructor
 · simpa [one_div,Rat.den_inv,nq] using nz
 · rw [one_div,Rat.cast_inv_of_ne_zero]
   · simp [one_div]
   · simpa using nz
theorem eA (h7:7 ≤ p) :
   ab p ((p:ℚ)*bernoulli (p-1)) (-1):=by
 have prime:p.Prime:=Fact.out
 obtain ⟨k,hk⟩:=prime.odd_of_ne_two (by omega)
 have ei:2*k=p-1:=by omega
 let T:=(range (p-1+2)).filter fun q=>q.Prime ∧ q-1 ∣ p-1
 have isin:p ∈ T:=by simp [T,prime,show p < p-1+2 by omega]
 have von:=Bernoulli.vonStaudt_clausen k
 rw [ei] at von
 obtain ⟨z,ez⟩:=von
 change (z:ℚ)=bernoulli (p-1) + ∑ q ∈ T,(1:ℚ)/q at ez
 have multp:ab p (p:ℚ) 0:=by simpa using ab.cn p p
 have corr:ab p (∑ q ∈ T,(p:ℚ)*(1/q)) (1:Zm p):=by
   have delta : ∑ q ∈ T,(if q=p then (1:Zm p) else 0)=1:=by simp [isin]
   rw [←delta]
   apply ab.sum
   intro q hq
   by_cases e:q=p
   · subst q
     have pn:(p:ℚ) ≠ 0:=Nat.cast_ne_zero.mpr prime.ne_zero
     simpa [pn] using ab.one p
   · have props:=mem_filter.mp hq
     have qty:=mem_range.mp props.1
     have qlt:q < p:=by omega
     have nz:(q:Zm p) ≠ 0:=by
       rw [ne_eq,ZMod.natCast_eq_zero_iff]
       exact Nat.not_dvd_of_pos_of_lt props.2.1.pos qlt
     simpa [e] using multp.mul (one_div_nat q nz)
 have zmatch:ab p (z:ℚ) (z:Zm p):=by simp [ab]
 have id:(p:ℚ)*bernoulli (p-1)=(p:ℚ)*z + -(∑ q ∈ T,(p:ℚ)*(1/q)):=by
   rw [← mul_sum,ez]
   ring
 rw [id]
 simpa using (multp.mul zmatch).add corr.neg
omit [Fact p.Prime] in
theorem choose_pred_q (h7:7 ≤ p) :
   ((p+2).choose (p-1):ℚ)=((p:ℚ)+2)*((p:ℚ)+1)*p/6:=by
 rw [show p-1=(p+2)-3 by omega,Nat.choose_symm (show 3 ≤ p+2 by omega)]
 have a:(p+2).choose 3*3=(p+2).choose 2*p:=by
   simpa using Nat.choose_succ_right_eq (p+2) 2
 have b:(p+2).choose 2*2=(p+2)*(p+1):=by
   simpa using Nat.choose_succ_right_eq (p+2) 1
 have aq:((p+2).choose 3:ℚ)*3=((p+2).choose 2:ℚ)*p:=by exact_mod_cast a
 have bq:((p+2).choose 2:ℚ)*2=((p:ℚ)+2)*((p:ℚ)+1):=by exact_mod_cast b
 linear_combination aq / 3+((p:ℚ)/6)*bq
theorem singular_weight (h7:7 ≤ p) :
   ab p (((p+2).choose (p-1):ℚ)*bernoulli (p-1)) (-(1/3)):=by
 have pn:ab p (p:ℚ) 0:=by simpa using ab.cn p p
 have one:=pn.add (ab.one p)
 have two:=pn.add (ab.cn p 2)
 have six:(6:Zm p) ≠ 0:=by
   exact_mod_cast (cw (p:=p) (s:=6) (by decide) (by omega))
 have three:(3:Zm p) ≠ 0:=by
   exact_mod_cast (cw (p:=p) (s:=3) (by decide) (by omega))
 have invsix:=one_div_nat (p:=p) 6 (by simpa using six)
 have term:=(((eA h7).mul two).mul one).mul invsix
 have identity:(((p+2).choose (p-1):ℚ)*bernoulli (p-1)) =
      (((p:ℚ)*bernoulli (p-1))*((p:ℚ)+2)*((p:ℚ)+1))*(1/6):=by
   rw [choose_pred_q h7]
   ring
 rw [identity]
 convert term using 1
 · norm_num
 · norm_num
   field_simp
   ring
end az
end
section
namespace az
open ad Finset
theorem ii {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) :
   ab p (bernoulli (p+1)) (1/12):=by
 let t (j:ℕ):ℚ:=((p+2).choose j:ℚ)*bernoulli j
 have mid:ab p (∑ j ∈ Ico 3 (p-1),t j) 0:=by
   have z:=ab.sum (p:=p) (Ico 3 (p-1)) (q:=t) (a:=fun _=>0)
     (fun j hj=>regular_term hp (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
   simpa using z
 have prime_odd:=(Fact.out:p.Prime).odd_of_ne_two (by omega)
 have tp:t p=0:=by simp [t,bernoulli_eq_zero_of_odd prime_odd (by omega)]
 have sp:(∑ j ∈ range 3,t j)+(∑ j ∈ Ico 3 (p-1),t j)+t (p-1)+t p =
     ∑ j ∈ range (p+1),t j:=by
   rw [sum_range_add_sum_Ico t (show 3 ≤ p-1 by omega),←sum_range_succ,
     show p-1+1=p by omega,←sum_range_succ]
 have z:=(((initial_weights hp).add mid).add (singular_weight hp)).add (show ab p (t p) 0 by
   rw [tp]; exact ab.zero p)
 change ab p (_+_+t (p-1)+t p) _ at z
 rw [sp] at z
 have eqn:bernoulli (p+1) = -(∑ j ∈ range (p+1),t j)*((p+2:ℕ):ℚ)⁻¹:=by
   have hrec:=sum_bernoulli (p+1+1)
   rw [sum_range_succ,if_neg (by omega),Nat.choose_succ_self_right] at hrec
   apply (eq_mul_inv_iff_mul_eq₀ (by positivity)).2
   linarith only [hrec]
 have nz₂:(2:Zm p) ≠ 0:=cw (s:=2) (by decide) (by omega)
 have nz₃:(3:Zm p) ≠ 0:=cw (s:=3) (by decide) (by omega)
 have sc:((p+2:ℕ):Zm p)=2:=by simp
 have u:=el (d:=p+2) (sc ▸ nz₂)
 rw [sc] at u
 rw [eqn]
 convert z.neg.mul u using 1
 have n6:(6:Zm p) ≠ 0:=cw (s:=6) (by decide) (by omega)
 have n12:(12:Zm p) ≠ 0:=by
   rw [show (12:Zm p)=2*6 by norm_num]
   exact mul_ne_zero nz₂ n6
 field_simp
 ring
end az
end
section
namespace ad.ab
theorem inv {p:ℕ} [Fact p.Prime] {q:ℚ} {a:Zm p} (h:ab p q a)
   (ha:a ≠ 0):ab p q⁻¹ a⁻¹:=by
 have num:(q.num:Zm p) ≠ 0:=by
   intro e
   apply ha
   rw [←h.2,Rat.cast_def,e,zero_div]
 have n:q.num ≠ 0:=fun e=>num (by simp [e])
 have abs_nz (x:ℤ) (nz:(x:Zm p) ≠ 0):(x.natAbs:Zm p) ≠ 0:=by
   cases x with
   | ofNat n=>simpa using nz
   | negSucc n =>
     intro e
     apply nz
     simp at e ⊢
     linear_combination -e
 constructor
 · simpa [Rat.den_inv,n] using abs_nz q.num num
 · rw [Rat.cast_inv_of_ne_zero num,h.2]
end ad.ab
namespace az
open ad
variable {p:ℕ} [Fact p.Prime]
theorem eisenstein_succ_scalar (hp:7 ≤ p) :
   ab p (-2*((p+1:ℕ):ℚ)/bernoulli (p+1)) (-24):=by
 have m2:ab p (-2) (-2):=by simpa using (ab.cn p 2).neg
 have w:ab p ((p+1:ℕ):ℚ) 1:=by simpa using ab.cn p (p+1)
 have p2:(2:Zm p) ≠ 0:=cw (s:=2) (by decide) (by omega)
 have p6:(6:Zm p) ≠ 0:=cw (s:=6) (by decide) (by omega)
 have p12:(12:Zm p) ≠ 0:=by
   rw [show (12:Zm p)=2*6 by norm_num]
   exact mul_ne_zero p2 p6
 have b:=(ii hp).inv (one_div_ne_zero p12)
 rw [div_eq_mul_inv]
 convert (m2.mul w).mul b using 1
 norm_num
theorem bV (hp:7 ≤ p) :
   ab p (-2*((p-1:ℕ):ℚ)/((p:ℚ)*bernoulli (p-1))) (-2):=by
 have m2:ab p (-2) (-2):=by simpa using (ab.cn p 2).neg
 have w:ab p ((p-1:ℕ):ℚ) (-1):=by
   have h:=ab.cn p (p-1)
   rwa [Nat.cast_sub (R:=Zm p) (by omega:1 ≤ p),ZMod.natCast_self,
     Nat.cast_one,zero_sub] at h
 have b:=(eA hp).inv (neg_ne_zero.mpr one_ne_zero)
 rw [div_eq_mul_inv]
 simpa using (m2.mul w).mul b
end az
end
section
noncomputable section
namespace az
open ad ac PowerSeries
def aj (k:ℕ):Ps ℚ:=PowerSeries.mk fun n =>
 if n=0 then 1 else (-2*(k:ℚ)/bernoulli k)*(br (k-1) n:ℚ)
theorem cJ (p k n:ℕ) [Fact p.Prime] :
   ab p (br k n:ℚ) (aW.bc p k n):=by
 apply ab.sum
 intro d _
 simpa only [Nat.cast_pow] using ab.cn p (d^k)
end az
end
end
section
namespace az
open ad ac bx PowerSeries
variable {p:ℕ} [Fact p.Prime]
theorem bF (hp:7 ≤ p) (n:ℕ) :
   ab p (coeff n (aj (p-1))) (coeff n (1:Ps (Zm p))):=by
 rw [aj,coeff_mk,coeff_one]
 by_cases hn:n=0
 · simpa [hn] using ab.one p
 rw [if_neg hn,if_neg hn]
 have den:=(ab.cn p p).mul (bV hp)
 have base:(p:ℚ)*(-2*((p-1:ℕ):ℚ)/((p:ℚ)*bernoulli (p-1))) =
     -2*((p-1:ℕ):ℚ)/bernoulli (p-1):=by
   have pp:(p:ℚ) ≠ 0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
   by_cases hb:bernoulli (p-1)=0
   · simp [hb]
   · field_simp
 rw [base,ZMod.natCast_self,zero_mul] at den
 simpa only [zero_mul] using den.mul (cJ p (p-1-1) n)
theorem cT (hp:7 ≤ p) (n:ℕ) :
   ab p (coeff n (aj (p+1))) (coeff n (E2:Ps (Zm p))):=by
 rw [aj,E2,aT,coeff_mk,coeff_mk]
 by_cases hn:n=0
 · simpa [hn] using ab.one p
 rw [if_neg hn,if_neg hn,Nat.add_sub_cancel]
 have sigma:aW.bc p p n=(br 1 n:Zm p):=by
   simp [aW.bc,br,ZMod.pow_card]
 simpa only [sigma,Int.cast_neg,Int.cast_ofNat] using
   (eisenstein_succ_scalar hp).mul (cJ p p n)
theorem dB (hp:7 ≤ p) (n:ℕ) :
   ab p (coeff n (aj (p+1)*(aj (p-1))⁻¹))
     (coeff n (E2:Ps (Zm p))):=by
 have invs (i:ℕ) (_:i ≤ n):ab p (coeff i (aj (p-1))⁻¹)
     (coeff i (1:Ps (Zm p))⁻¹):=by
   apply cV (m:=i) _ _ (by simp [aj]) (by simp)
     (fun k _=>bF hp k) i le_rfl
 have out:=iv (n:=n) (fun i _=>cT hp i) invs
 simpa using out
end az
end
section
noncomputable section
open UpperHalfPlane PowerSeries EisensteinSeries ModularForm
namespace aL
open ad az ac
def aH (p:ℕ) [Fact p.Prime]:Subring ℂ where
 carrier:={z | ∃ (q:ℚ) (a:Zm p),ab p q a ∧ (q:ℂ)=z}
 zero_mem':=⟨0,0,ab.zero p,by norm_num⟩
 one_mem':=⟨1,1,ab.one p,by norm_num⟩
 add_mem':=by
   rintro _ _ ⟨q,a,hq,rfl⟩ ⟨r,b,hr,rfl⟩
   exact ⟨q+r,a+b,hq.add hr,by norm_num⟩
 neg_mem':=by
   rintro _ ⟨q,a,hq,rfl⟩
   exact ⟨-q,-a,hq.neg,by norm_num⟩
 mul_mem':=by
   rintro _ _ ⟨q,a,hq,rfl⟩ ⟨r,b,hr,rfl⟩
   exact ⟨q*r,a*b,hq.mul hr,by norm_num⟩
theorem inverse_1728_local {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) :
   (1728:ℂ)⁻¹ ∈ aH p:=by
 have nz2:(2:Zm p) ≠ 0:=by
   change ((2:ℕ):Zm p) ≠ 0
   rw [ne_eq,ZMod.natCast_eq_zero_iff]
   exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
 have nz3:(3:Zm p) ≠ 0:=by
   change ((3:ℕ):Zm p) ≠ 0
   rw [ne_eq,ZMod.natCast_eq_zero_iff]
   exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
 have h:(1728:Zm p) ≠ 0:=by
   rw [show (1728:Zm p)=2^6*3^3 by norm_num]
   exact mul_ne_zero (pow_ne_zero _ nz2) (pow_ne_zero _ nz3)
 exact ⟨(1728:ℚ)⁻¹,(1728:Zm p)⁻¹,(ab.cn p 1728).inv (by simpa using h),by norm_num⟩
theorem cD {k:ℕ} (hk:3 ≤ k) (he:Even k) (n:ℕ) :
   (qExpansion 1 (E hk)).coeff n=(coeff n (aj k):ℚ):=by
 rw [E_qExpansion_coeff hk he,aj,coeff_mk]
 split_ifs with hn
 · norm_num
 · push_cast
   simp [ArithmeticFunction.sigma_apply,br]
   ring
theorem pred_eisenstein_local {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) (n:ℕ) :
   (qExpansion 1 (E (show 3 ≤ p-1 by omega))).coeff n ∈ aH p:=by
 obtain ⟨j,hj⟩:=(Fact.out:p.Prime).odd_of_ne_two (by omega)
 have he:Even (p-1):=⟨j,by omega⟩
 exact ⟨_,_,bF hp n,(cD (by omega) he n).symm⟩
theorem succ_eisenstein_local {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) (n:ℕ) :
   (qExpansion 1 (E (show 3 ≤ p+1 by omega))).coeff n ∈ aH p:=by
 obtain ⟨j,hj⟩:=(Fact.out:p.Prime).odd_of_ne_two (by omega)
 have he:Even (p+1):=⟨j+1,by omega⟩
 exact ⟨_,_,cT hp n,(cD (by omega) he n).symm⟩
end aL
end
end
section
noncomputable section
namespace ac
open PowerSeries
variable {K L:Type*} [CommRing K] [CommRing L]
@[simp] theorem hZ (φ:K →+* L) (c:ℤ) (k:ℕ) :
   PowerSeries.map φ (aT c k)=aT c k:=by
 ext n
 simp [aT,br,apply_ite φ]
@[simp] theorem map_theta (φ:K →+* L) (f:Ps K) :
   PowerSeries.map φ (theta f)=theta (PowerSeries.map φ f):=by
 ext n
 simp [coeff_theta,map_ofNat]
theorem equations_map (φ:K →+* L) (h:dr K):dr L:=by
 obtain ⟨h2,h4,h6⟩:=h
 exact ⟨by simpa [E2,E4] using congrArg (PowerSeries.map φ) h2,
   by simpa [E2,E4,E6,map_ofNat] using congrArg (PowerSeries.map φ) h4,
   by simpa [E2,E4,E6,map_ofNat] using congrArg (PowerSeries.map φ) h6⟩
theorem hH (φ:K →+* L) (hi:Function.Injective φ) :
   dr K ↔ dr L:=by
 refine ⟨equations_map φ,fun ⟨h2,h4,h6⟩=> ?_⟩
 have inj:=PowerSeries.map_injective φ hi
 exact ⟨inj (by simpa [E2,E4] using h2),inj (by simpa [E2,E4,E6,map_ofNat] using h4),
   inj (by simpa [E2,E4,E6,map_ofNat] using h6)⟩
end ac
end
end
section
noncomputable section
namespace aL
open Finset PowerSeries ay ac
variable {K:Type*} [Field K]
theorem recover_summand (A:Subring K) (s:Finset ℕ) (f:ℕ → K) (i:ℕ) (hi:i ∈ s)
   (sum_mem : ∑ j ∈ s,f j ∈ A) (rest : ∀ j ∈ s,j ≠ i → f j ∈ A):f i ∈ A:=by
 have other:(∑ j ∈ s.erase i,f j) ∈ A :=
   A.sum_mem fun j hj=>rest j (mem_erase.mp hj).2 (mem_erase.mp hj).1
 rw [← sum_erase_add _ _ hi] at sum_mem
 simpa using A.sub_mem sum_mem other
theorem basis_coeff_mem (A:Subring K) (r s n j k:ℕ) :
   coeff k ((cusp^j*(E6^2)^(n-j))*(E4^r*E6^s):Ps K) ∈ A:=by
 let f:Ps A:=(cusp^j*(E6^2)^(n-j))*(E4^r*E6^s)
 have h:PowerSeries.map A.subtype f=((cusp^j*(E6^2)^(n-j))*(E4^r*E6^s):Ps K):=by
   simp only [f,cusp,map_mul,map_pow,map_sub,E4,E6,hZ]
 rw [←h,coeff_map]
 exact (coeff k f).property
theorem translated_descent (A:Subring K) (h1728:(1728:K)⁻¹ ∈ A) (nz1728:(1728:K) ≠ 0)
   (r s n:ℕ) (c:ℕ → K)
   (hq : ∀ k ≤ n,coeff k (((E4:Ps K)^r*E6^s)*aP C c n (E4^3) (E6^2)) ∈ A)
   (i:ℕ) (hi:i ≤ n):ay.dd c n i ∈ A:=by
 let form (j:ℕ):Ps K:=(cusp^j*(E6^2)^(n-j))*(E4^r*E6^s)
 have block:((E4:Ps K)^r*E6^s)*aP C c n (E4^3) (E6^2) =
     ∑ j ∈ range (n+1),C (ay.dd c n j)*form j:=by
   rw [show (E4:Ps K)^3=cusp+E6^2 by simp [cusp],dU,aP,mul_sum]
   apply sum_congr rfl
   intro j _
   dsimp only [form]
   ring
 obtain ⟨T,hT⟩:=X_dvd_iff.mpr (cusp_zero (K:=K))
 have T0:constantCoeff T=1728:=by simpa [hT] using (cusp_one (K:=K))
 have shape (j k:ℕ):coeff k (form j) =
     if j ≤ k then coeff (k-j) (T^j*((E6:Ps K)^2)^(n-j)*(E4^r*E6^s)) else 0:=by
   simp only [form,hT,mul_pow,mul_assoc,coeff_X_pow_mul']
 induction i using Nat.strong_induction_on with
 | h i ih =>
   have e:=hq i hi
   rw [block,map_sum] at e
   simp only [coeff_C_mul] at e
   have lead:=recover_summand A (range (n+1))
     (fun j=>ay.dd c n j*coeff i (form j)) i (mem_range.mpr (by omega)) e (by
       intro j _ hji
       by_cases less:j < i
       · exact A.mul_mem (ih _ less (by omega)) (basis_coeff_mem A r s n j i)
       · rw [shape,if_neg (by omega),mul_zero]
         exact A.zero_mem)
   have diag:coeff i (form i)=(1728:K)^i:=by
     simp [shape,T0]
   rw [diag] at lead
   have inv:=A.pow_mem h1728 i
   simpa [mul_assoc,nz1728] using A.mul_mem lead inv
theorem block_descent (A:Subring K) (h1728:(1728:K)⁻¹ ∈ A) (nz1728:(1728:K) ≠ 0)
   (r s n:ℕ) (c:ℕ → K)
   (hq : ∀ k ≤ n,coeff k (((E4:Ps K)^r*E6^s)*aP C c n (E4^3) (E6^2)) ∈ A)
   (i:ℕ) (hi:i ≤ n):c i ∈ A:=by
 have rev (d:ℕ) (hd:d ≤ n):c (n-d) ∈ A:=by
   induction d using Nat.strong_induction_on with
   | h d ih =>
     have e:=translated_descent A h1728 nz1728 r s n c hq (n-d) (by omega)
     have term:=recover_summand A (range (n+1)) (fun j=>c j*(j.choose (n-d):K))
       (n-d) (mem_range.mpr (by omega)) e (by
         intro j hj hn
         have jn:=mem_range.mp hj
         by_cases less:j < n-d
         · simp [Nat.choose_eq_zero_of_lt less]
         · have q:=ih (n-j) (by omega) (by omega)
           rw [Nat.sub_sub_self (by omega:j ≤ n)] at q
           exact A.mul_mem q (natCast_mem A _))
     simpa using term
 simpa [Nat.sub_sub_self hi] using rev (n-i) (by omega)
end aL
end
end
section
noncomputable section
namespace aL
open Finset ay ac
variable {K:Type*} [Field K]
theorem expand_monomial {S:Type*} [CommRing S] (x y:S) (d:Fin 2 →₀ ℕ) :
   ∏ i ∈ d.support,(![x,y] i)^(d i)=x^(d 0)*y^(d 1):=by
 have h : ∏ i ∈ d.support,(![x,y] i)^(d i) = ∏ i:Fin 2,(![x,y] i)^(d i):=by
   apply prod_subset (subset_univ _)
   intro i _ hi
   simp [Finsupp.notMem_support_iff.mp hi]
 simpa [Fin.prod_univ_two] using h
theorem collect_residual {S:Type*} [CommRing S] (P:Mv (Fin 2) K)
   (w:ℕ) (hom : ∀ d ∈ P.support,4*d 0+6*d 1=w)
   (d:Fin 2 →₀ ℕ) (hd:d ∈ P.support) (f:K →+* S) (x y:S) :
   MvPolynomial.eval₂ f ![x,y] P =
     (x^(d 0%3)*y^(d 1%2)) *
       aP f (blocks P) (d 0/3+d 1/2) (x^3) (y^2):=by
 classical
 have dw:=hom d hd
 rw [MvPolynomial.eval₂_eq,aP]
 simp only [blocks,map_sum,sum_mul,mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro e he
 have ew:=hom e he
 have ea:e 0=(d 0%3)+3*(e 0/3):=by omega
 have eb:e 1=(d 1%2)+2*((d 0/3+d 1/2)-(e 0/3)):=by omega
 rw [sum_eq_single (e 0/3)]
 · simp only [if_true,expand_monomial,←pow_mul]
   nth_rw 1 [ea,eb]
   rw [pow_add,pow_add]
   ring
 · intro j hj hne
   simp [Ne.symm hne]
 · intro absent
   exact (absent (mem_range.mpr (by omega))).elim
theorem block_recovers (P:Mv (Fin 2) K) (w:ℕ)
   (hom : ∀ d ∈ P.support,4*d 0+6*d 1=w) (d:Fin 2 →₀ ℕ) (hd:d ∈ P.support) :
   blocks P (d 0 / 3)=MvPolynomial.coeff d P:=by
 classical
 have dw:=hom d hd
 unfold blocks
 rw [sum_eq_single d]
 · simp
 · intro e he hne
   have ew:=hom e he
   apply if_neg
   intro h
   apply hne
   ext i
   fin_cases i
   · change e 0=d 0
     omega
   · change e 1=d 1
     omega
 · exact fun h=>(h hd).elim
theorem lift_coefficients (A:Subring K) (P:Mv (Fin 2) K)
   (h : ∀ d,MvPolynomial.coeff d P ∈ A) :
   ∃ Q:Mv (Fin 2) A,Q.map A.subtype=P:=by
 classical
 let Q:Mv (Fin 2) A :=
   ∑ d ∈ P.support,MvPolynomial.monomial d ⟨MvPolynomial.coeff d P,h d⟩
 refine ⟨Q, ?_⟩
 simp [Q,MvPolynomial.map_monomial]
section
open PowerSeries
theorem weighted_coeff_mem (A:Subring K) (h1728:(1728:K)⁻¹ ∈ A)
   (hnz:(1728:K) ≠ 0) (P:Mv (Fin 2) K) (w:ℕ)
   (hom : ∀ d ∈ P.support,4*d 0+6*d 1=w)
   (hq : ∀ k ≤ w/12,coeff k (MvPolynomial.eval₂ C ![E4,E6] P) ∈ A)
   (d:Fin 2 →₀ ℕ):MvPolynomial.coeff d P ∈ A:=by
 classical
 by_cases hd:d ∈ P.support
 · rw [←block_recovers P w hom d hd]
   have dw:=hom d hd
   apply block_descent A h1728 hnz (d 0%3) (d 1%2) (d 0/3+d 1/2) (blocks P) _ _ (by omega)
   intro k hk
   rw [←collect_residual P w hom d hd]
   exact hq k (by omega)
 · rw [MvPolynomial.notMem_support_iff.mp hd]
   exact A.zero_mem
theorem polynomial_descent (A:Subring K) (h1728:(1728:K)⁻¹ ∈ A)
   (hnz:(1728:K) ≠ 0) (P:Mv (Fin 2) K) (w:ℕ)
   (hom : ∀ d ∈ P.support,4*d 0+6*d 1=w)
   (hq : ∀ k ≤ w/12,coeff k (MvPolynomial.eval₂ C ![E4,E6] P) ∈ A) :
   ∃ Q:Mv (Fin 2) A,Q.map A.subtype=P ∧
     ∀ d ∈ Q.support,4*d 0+6*d 1=w:=by
 obtain ⟨Q,he⟩:=lift_coefficients A P (weighted_coeff_mem A h1728 hnz P w hom hq)
 refine ⟨Q,he,?_⟩
 intro d hd
 apply hom d
 rw [←he,MvPolynomial.support_map_of_injective Q Subtype.val_injective]
 exact hd
end
end aL
end
end
section
noncomputable section
open UpperHalfPlane MvPolynomial PowerSeries ModularForm MatrixGroups
namespace aL
open ac az
theorem iT {p:ℕ} [Fact p.Prime] (hp:7 ≤ p)
   (k:ℕ) (f:ModularForm 𝒮ℒ k)
   (hintegral : ∀ n ≤ k/12,(qExpansion 1 f).coeff n ∈ aH p) :
   ∃ P:Mv (Fin 2) (aH p),
     (∀ d ∈ P.support,4*d 0+6*d 1=k) ∧
     MvPolynomial.eval₂ (PowerSeries.C.comp (aH p).subtype) ![E4,E6] P =
     qExpansion 1 f:=by
 obtain ⟨P,hom,h⟩:=jc k f
 obtain ⟨Q,hm,hQ⟩:=polynomial_descent (aH p) (inverse_1728_local hp)
   (by norm_num) P k hom (by intro n hn; rw [h]; exact hintegral n hn)
 exact ⟨Q,hQ,by rw [←MvPolynomial.eval₂_map,hm,h]⟩
theorem gl {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) :
   ∀ k ∈ [p-1,p+1],∃ P:Mv (Fin 2) (aH p),
     (∀ d ∈ P.support,4*d 0+6*d 1=k) ∧
     MvPolynomial.eval₂ (PowerSeries.C.comp (aH p).subtype) ![E4,E6] P =
     PowerSeries.map (Rat.castHom ℂ) (aj k):=by
 intro k hk
 have hk' : k=p-1 ∨ k=p+1:=by simpa using hk
 have lower:3 ≤ k:=by omega
 obtain ⟨m,hm⟩:=(Fact.out:p.Prime).odd_of_ne_two (by omega)
 have ev:Even k:=by rcases hk' with rfl|rfl <;> simp [hm,Nat.even_iff]
 obtain ⟨P,hP,heval⟩:=iT hp k (E lower)
   (by intro n _; rcases hk' with rfl|rfl
       · exact pred_eisenstein_local hp n
       · exact succ_eisenstein_local hp n)
 refine ⟨P,hP,heval.trans ?_⟩
 ext n
 simpa using cD lower ev n
end aL
end
end
section
noncomputable section
namespace aL
open ad ac az PowerSeries
open MvPolynomial
def al (p:ℕ) [Fact p.Prime]:Subring ℚ :=
 (aH p).comap (Rat.castHom ℂ)
theorem bK {p:ℕ} [Fact p.Prime] (q:ℚ) :
   q ∈ al p ↔ (q.den:Zm p) ≠ 0:=by
 change (∃ (r:ℚ) (a:Zm p),ab p r a ∧ (r:ℂ)=(q:ℂ)) ↔ _
 constructor
 · rintro ⟨r,a,hr,eq⟩
   have:r=q:=by exact_mod_cast eq
   exact this ▸ hr.1
 · exact fun h=>⟨q,_,⟨h,rfl⟩,rfl⟩
def complexEmbed (p:ℕ) [Fact p.Prime]:al p →+* aH p :=
 ((Rat.castHom ℂ).comp (al p).subtype).codRestrict (aH p) fun x=>x.property
def localEquiv (p:ℕ) [Fact p.Prime]:al p ≃+* aH p:=by
 apply RingEquiv.ofBijective (complexEmbed p)
 constructor
 · intro a b h
   apply Subtype.ext
   have eq:((a:ℚ):ℂ)=((b:ℚ):ℂ):=congrArg Subtype.val h
   exact_mod_cast eq
 · intro z
   obtain ⟨r,a,hr,he⟩:=z.property
   refine ⟨⟨r,(bK _).mpr hr.1⟩,Subtype.ext he⟩
theorem cv {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) :
   ∀ k ∈ [p-1,p+1],∃ P:Mv (Fin 2) (al p),
     (∀ d ∈ P.support,4*d 0+6*d 1=k) ∧
     MvPolynomial.eval₂ (PowerSeries.C.comp (al p).subtype) ![E4,E6] P=aj k:=by
 intro k hk
 obtain ⟨Q,hQ,heval⟩:=gl hp k hk
 let e:=localEquiv p
 refine ⟨Q.map e.symm.toRingHom, ?_, ?_⟩
 · rw [MvPolynomial.support_map_of_injective _ e.symm.injective]
   exact hQ
 · apply PowerSeries.map_injective (Rat.castHom ℂ) (Rat.cast_injective)
   rw [←heval,MvPolynomial.eval₂_map,MvPolynomial.eval₂_comp_right]
   have hc:(PowerSeries.map (Rat.castHom ℂ)).comp
       ((PowerSeries.C.comp (al p).subtype).comp e.symm.toRingHom) =
       PowerSeries.C.comp (aH p).subtype:=by
     ext z:1
     change PowerSeries.map (Rat.castHom ℂ) (PowerSeries.C ((e.symm z:al p):ℚ)) =
       PowerSeries.C (z:ℂ)
     rw [PowerSeries.map_C]
     exact congrArg PowerSeries.C (congrArg Subtype.val (e.apply_symm_apply z))
   rw [MvPolynomial.eval₂_map,hc]
   congr 1
   funext i
   fin_cases i <;> simp [E4,E6]
end aL
end
end
section
noncomputable section
namespace aL
def intoPadicIntegers (p:ℕ) [Fact p.Prime]:al p →+* ℤ_[p]:=by
 apply ((Rat.castHom ℚ_[p]).comp (al p).subtype).codRestrict (PadicInt.subring p)
 intro q
 change ‖((q:ℚ):ℚ_[p])‖ ≤ 1
 have hd:=(bK (p:=p) (q:ℚ)).mp q.property
 rw [ne_eq,ZMod.natCast_eq_zero_iff] at hd
 rw [Rat.cast_def,norm_div,Padic.norm_natCast_eq_one_iff.mpr
   ((Fact.out:p.Prime).coprime_iff_not_dvd.mpr hd),div_one]
 exact Padic.norm_int_le_one _
def bO (p r:ℕ) [Fact p.Prime]:al p →+* Zm (p^r) :=
 (PadicInt.toZModPow r).comp (intoPadicIntegers p)
theorem reduceLocal_mul_den {p:ℕ} [Fact p.Prime] (r:ℕ) (q:al p) :
   bO p r q*((q:ℚ).den:Zm (p^r))=((q:ℚ).num:Zm (p^r)):=by
 have h:q*((q:ℚ).den:al p)=((q:ℚ).num:al p):=by
   apply Subtype.ext
   change (q:ℚ)*(q:ℚ).den=(q:ℚ).num
   exact Rat.mul_den_eq_num _
 simpa using congrArg (bO p r) h
end aL
end
end
section
open UpperHalfPlane hiding I
open Real Complex
open scoped Manifold MatrixGroups ModularForm Topology
namespace Derivative
noncomputable section
lemma fq {F:ℍ → ℂ} (hF:MDiff F) {z:ℍ} {M:ℝ}
   (hM : ∀ w:ℍ,z.im / 2 ≤ w.im → ‖F w‖ ≤ M) : ‖D F z‖ ≤ M / (π*z.im):=by
 have h2:0 < z.im / 2:=half_pos z.im_pos
 have him : ∀ w ∈ Metric.closedBall (z:ℂ) (z.im / 2),z.im / 2 ≤ w.im:=fun w hw ↦ by
   have h:=(abs_im_le_norm (w - (z:ℂ))).trans (mem_closedBall_iff_norm.mp hw)
   rw [Complex.sub_im,UpperHalfPlane.coe_im,abs_le] at h
   linarith [h.1]
 have hbd (w) (hw:w ∈ Metric.sphere (↑z) (z.im / 2)) : ‖(F ∘ ofComplex) w‖ ≤ M:=by
   have hwim:=him w (Metric.sphere_subset_closedBall hw)
   rw [Function.comp_apply,ofComplex_apply_of_im_pos (h2.trans_le hwim)]
   exact hM _ hwim
 have hd : ‖deriv (F ∘ ofComplex) (z:ℂ)‖ ≤ M / (z.im / 2) :=
   norm_deriv_le_of_forall_mem_sphere_norm_le h2
     ((UpperHalfPlane.mdifferentiable_iff.mp hF).diffContOnCl_ball
       fun w hw ↦ h2.trans_le (him w hw)) hbd
 calc ‖D F z‖ = (2*π)⁻¹ * ‖deriv (F ∘ ofComplex) (z:ℂ)‖:=by
       simp [normalizedDerivOfComplex,Real.pi_nonneg]
   _ ≤ (2*π)⁻¹*(M / (z.im / 2)):=by gcongr
   _=M / (π*z.im):=by ring
theorem bQ {F:ℍ → ℂ} (hF:MDiff F)
   (hb:IsBoundedAtImInfty F):IsZeroAtImInfty (D F):=by
 rw [isBoundedAtImInfty_iff] at hb
 obtain ⟨M,A,hMA⟩:=hb
 rw [isZeroAtImInfty_iff]
 intro ε hε
 refine ⟨max (2*A) (M / (π*ε)),fun z hz ↦ ?_⟩
 obtain ⟨hzA,hzε⟩:=max_le_iff.mp hz
 have hM:0 ≤ M:=(norm_nonneg _).trans (hMA z (by linarith [z.im_pos]))
 refine (fq hF fun w hw ↦ hMA w (by linarith)).trans ?_
 rw [div_le_iff₀ (by positivity)]
 nlinarith [(div_le_iff₀ (show (0:ℝ) < π*ε by positivity)).mp hzε]
theorem dj {F:ℍ → ℂ} (hF:MDiff F)
   (hb:IsBoundedAtImInfty F):IsBoundedAtImInfty (D F) :=
 (bQ hF hb).isBoundedAtImInfty
theorem cF {F:ℍ → ℂ} (k:ℂ) (hF:MDiff F)
   (hb:IsBoundedAtImInfty F):IsBoundedAtImInfty (serreDerivative k F) :=
 Asymptotics.IsBigO.sub (dj hF hb) <|
   ((Filter.const_boundedAtFilter atImInfty (k*12⁻¹)).mul
     EisensteinSeries.isBoundedAtImInfty_E2).mul hb
noncomputable def fd {Γ:Subgroup (GL (Fin 2) ℝ)} (k:ℤ)
   (f:ModularForm Γ k) (hΓ:Γ ≤ 𝒮ℒ:=by rfl):ModularForm Γ (k+2) where
 toFun:=serreDerivative k f
 slash_action_eq' g hg:=by
   obtain ⟨γ,rfl⟩:=hΓ hg
   exact serreDerivative_slash_invariant f.holo' (f.slash_action_eq' _ hg)
 holo':=serreDerivative_mdifferentiable k f.holo'
 bdd_at_cusps' {c} hc:=by
   rw [OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)]
   intro γ hγ
   rw [serreDerivative_slash_equivariant (F:=(f:ℍ → ℂ)) f.holo']
   exact cF k (f.holo'.slash k γ)
     ((OnePoint.isBoundedAt_iff_forall_SL2Z (hc.mono hΓ)).mp (f.bdd_at_cusps' hc) γ hγ)
@[simp]
lemma coe_serreDerivativeMF {Γ:Subgroup (GL (Fin 2) ℝ)} (k:ℤ) (f:ModularForm Γ k)
   (hΓ:Γ ≤ 𝒮ℒ):fd k f hΓ=serreDerivative k f:=rfl
end
end Derivative
end
section
noncomputable section
open ModularForm Complex Filter Function Matrix.SpecialLinearGroup Metric Set
open UpperHalfPlane hiding I
open scoped Real MatrixGroups CongruenceSubgroup Topology Manifold
variable {k:ℤ} {F:Type*} [FunLike F ℍ ℂ] {Γ:Subgroup (GL (Fin 2) ℝ)} {h:ℝ} (f:F)
namespace UpperHalfPlane
lemma bl {f:ℍ → ℂ} (hh:0 < h) {c:ℕ → ℂ}
   (hf : ∀ (τ:ℍ),HasSum (fun m ↦ c m • (Periodic.qParam) h τ^m) (f τ)) {q:ℂ} (hq : ‖q‖ < 1)
   (hq1:q ≠ 0):HasSum (fun m ↦ c m • q^m) (cuspFunction h f q):=by
 have h1:=Periodic.im_invQParam_pos_of_norm_lt_one hh hq hq1
 let τ:ℍ:=⟨Periodic.invQParam h q,h1⟩
 have h2:=(Periodic.cuspFunction_eq_of_nonzero h (f ∘ ofComplex) hq1)
 have:cuspFunction h f q=f τ:=by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos h1]
   using! h2
 grind [hf τ,Periodic.qParam_right_inv]
lemma gd {f:ℍ → ℂ} (hh:0 < h) {c:ℕ → ℂ}
   (hf : ∀ τ:ℍ,HasSum (fun m:ℕ ↦ (c m) • (Periodic.qParam) h τ^m) (f τ)) :
   HasFPowerSeriesOnBall (update (cuspFunction h f) 0 (c 0)) (.ofScalars ℂ c) 0 1:=by
 constructor
 · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
   rcases eq_or_ne r 0 with rfl | hr'
   · simp
   · lift r to NNReal using hr.ne_top
     let:FiniteDimensional ℝ ℂ:=basisOneI.finiteDimensional_of_finite
     apply FormalMultilinearSeries.le_radius_of_summable
     simpa [smul_eq_mul,norm_mul,mul_comm,mul_left_comm,mul_assoc] using
       (bl hh hf (q:=r) (by simpa using hr)
         (mod_cast hr')).summable.norm
 · simp
 · intro y hy
   rw [← ENNReal.coe_one,Metric.eball_coe,NNReal.coe_one,mem_ball_zero_iff] at hy
   rcases eq_or_ne y 0 with rfl | hy'
   · simpa +contextual [zero_pow_eq] using hasSum_ite_eq 0 (c 0)
   · simpa [update_of_ne hy',mul_comm]
       using bl hh hf hy hy'
theorem cg {f:ℍ → ℂ} {c:ℕ → ℂ} (hh:0 < h)
   (hf : ∀ τ:ℍ,HasSum (fun m ↦ c m • (Periodic.qParam) h τ^m) (f τ)) :
   Tendsto f atImInfty (𝓝 (c 0)):=by
 have hfeq:f=fun τ:ℍ ↦ update (cuspFunction h f) 0 (c 0) ((Periodic.qParam) h τ):=by
   funext τ
   rw [update_of_ne (Periodic.qParam_ne_zero _)]
   exact (hf τ).unique (bl hh hf
     (Periodic.norm_qParam_lt_one hh τ.im_pos) (exp_ne_zero _))
 rw [hfeq]
 simpa [update_self,Function.comp_def] using
   (gd hh hf).hasFPowerSeriesAt.continuousAt.tendsto.comp
     (qParam_tendsto_atImInfty hh)
end UpperHalfPlane
namespace ModularFormClass
open SlashInvariantFormClass
protected theorem tendsto_atImInfty [ModularFormClass F Γ k] (hh:0 < h)
   (hΓ:h ∈ Γ.strictPeriods):Tendsto f atImInfty (𝓝 ((qExpansion h f).coeff 0)) :=
 have:Fact (IsCusp OnePoint.infty Γ):=⟨Γ.isCusp_of_mem_strictPeriods hh hΓ⟩
 cg hh
   (hasSum_qExpansion hh (periodic_comp_ofComplex f hΓ) (holo f) (bdd_at_infty f))
end ModularFormClass
theorem EisensteinSeries.tendsto_E_atImInfty {k:ℕ} (hk:3 ≤ k:=by norm_num)
   (hk2:Even k:=by norm_num):Tendsto (E hk:ℍ → ℂ) atImInfty (𝓝 1):=by
 simpa [E_qExpansion_coeff_zero hk hk2] using
   ModularFormClass.tendsto_atImInfty (E hk) one_pos one_mem_strictPeriods_SL
namespace EisensteinSeries
theorem fS:Tendsto E2 atImInfty (𝓝 1) :=
 cg one_pos fun z ↦ by
   simpa only [Function.Periodic.qParam,ofReal_one,div_one] using hasSum_qExpansion_E2 (z:=z)
end EisensteinSeries
end
end
section
open UpperHalfPlane hiding I
open Real Complex Filter EisensteinSeries ModularForm
open scoped Manifold MatrixGroups Topology
namespace Derivative
noncomputable section
lemma cU {k' : ℤ} {k l L:ℂ} {g F:ModularForm 𝒮ℒ k'}
   {f:ℍ → ℂ} (hF:F=serreDerivative k f)
   (hrank:Module.rank ℂ (ModularForm 𝒮ℒ k')=1) (hf:MDiff f)
   (hl:Tendsto f atImInfty (𝓝 l)) (hg1:Tendsto g atImInfty (𝓝 1))
   (hL:L = -(k*12⁻¹*l)) :
   serreDerivative k f=L • g:=by
 have hg:g ≠ 0:=fun h ↦ one_ne_zero (tendsto_nhds_unique (h ▸ hg1) tendsto_const_nhds)
 obtain ⟨c,hc⟩ :=
   (finrank_eq_one_iff_of_nonzero' g hg).mp (Module.rank_eq_one_iff_finrank_eq_one.mp hrank) F
 have hfg:serreDerivative k f=c • g:=hF ▸ congrArg DFunLike.coe hc.symm
 have hlim:Tendsto (c • ⇑g) atImInfty (𝓝 (-(k*12⁻¹*l))):=hfg ▸ by
   simpa using (bQ hf (hl.isBigO_one ℝ)).sub
     ((fS.const_mul (k*12⁻¹)).mul hl)
 rw [hfg,hL,← tendsto_nhds_unique (hg1.const_mul c) hlim,mul_one]
theorem serreDerivative_E₄:serreDerivative 4 E₄=(-3⁻¹:ℂ) • E₆ :=
 cU (F:=fd 4 E₄) rfl levelOne_weight_six_rank_one
   E₄.holo' tendsto_E_atImInfty tendsto_E_atImInfty (by norm_num)
theorem serreDerivative_E₆:serreDerivative 6 E₆=(-2⁻¹:ℂ) • E₄^2 :=
 have hlim:Tendsto (fun z ↦ E₄ z^2) atImInfty (𝓝 1):=by
   simpa using (tendsto_E_atImInfty).pow 2
 coe_pow E₄ 2 ▸ cU (F:=fd 6 E₆) (g:=E₄.pow 2) rfl
   (by simpa [Nat.ModEq] using dimension_level_one 8 ⟨4,rfl⟩) E₆.holo'
   tendsto_E_atImInfty hlim (by norm_num)
lemma gx (γ:SL(2,ℤ)) :
   D (D2 γ)=fun z:ℍ ↦ -(γ 1 0:ℂ)^2 / denom γ z^2:=by
 ext z
 have hcomp:(D2 γ ∘ ofComplex) =ᶠ[𝓝 (z:ℂ)]
     fun w ↦ 2*π*I*(γ 1 0:ℂ)*denom γ w^(-1:ℤ):=by
   filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
   simp [EisensteinSeries.D2,ofComplex_apply_of_im_pos hw,div_eq_mul_inv]
 simp only [normalizedDerivOfComplex,(((hasDerivAt_denom_zpow γ (-1) z).const_mul
   (2*π*I*(γ 1 0:ℂ))).congr_of_eventuallyEq hcomp).deriv]
 push_cast [show ((γ:GL (Fin 2) ℝ) 1 0:ℝ)=(γ 1 0:ℝ) by norm_cast]
 field_simp
lemma dH (γ:SL(2,ℤ)) :
   serreDerivative 1 E2 ∣[(4:ℤ)] γ=serreDerivative 1 E2:=by
 have hD2:MDiff (D2 γ):=mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)
 have h₁₂:serreDerivative 1 E2=serreDerivative 2 E2+(12⁻¹:ℂ) • (E2*E2):=by
   ext z
   simp; ring
 have hslash:serreDerivative 1 E2 ∣[(4:ℤ)] γ =
     serreDerivative 2 (E2 ∣[(2:ℤ)] γ) +
       (12⁻¹:ℂ) • ((E2 ∣[(2:ℤ)] γ)*(E2 ∣[(2:ℤ)] γ)):=by
   have heq:serreDerivative 2 E2 ∣[(4:ℤ)] γ=serreDerivative 2 (E2 ∣[(2:ℤ)] γ):=by
     grind [serreDerivative_slash_equivariant (k:=2) E2_mdifferentiable (γ:=γ)]
   rw [h₁₂,SlashAction.add_slash,SL_smul_slash,heq,show (4:ℤ)=2+2 from rfl,
     mul_slash_SL2]
 have hDD2:D (D2 γ)=(1 / (24*riemannZeta 2)) • (D2 γ*D2 γ):=by
   rw [gx,riemannZeta_two]
   ext z
   simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,EisensteinSeries.D2]
   field_simp [denom_ne_zero,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
   linear_combination -24*(γ 1 0:ℂ)^2*I_sq
 rw [hslash,E2_slash_action,serreDerivative_sub 2 _ _ E2_mdifferentiable (hD2.const_smul _),
   serreDerivative_smul 2 _ _ hD2]
 ext z
 simp [hDD2]
 ring
def serreDerivativeOneE2:ModularForm 𝒮ℒ 4 where
 toFun:=serreDerivative 1 E2
 slash_action_eq':=fun _ ⟨γ,hγ⟩ ↦ hγ ▸ dH γ
 holo':=serreDerivative_mdifferentiable 1 E2_mdifferentiable
 bdd_at_cusps' hc:=(OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦
   (dH γ).symm ▸
     cF 1 E2_mdifferentiable isBoundedAtImInfty_E2
theorem serreDerivative_E₂:serreDerivative 1 E2=(-12⁻¹:ℂ) • E₄ :=
 cU (F:=serreDerivativeOneE2) rfl levelOne_weight_four_rank_one
   E2_mdifferentiable fS tendsto_E_atImInfty (by norm_num)
theorem normalizedDerivOfComplex_E₂:D E2=(12⁻¹:ℂ) • (E2^2 - E₄):=by
 linear_combination (norm:=(funext z; simp; ring1)) serreDerivative_E₂
theorem normalizedDerivOfComplex_E₄:D E₄=(3⁻¹:ℂ) • (E2*E₄ - E₆):=by
 linear_combination (norm:=(funext z; simp; ring1)) serreDerivative_E₄
theorem normalizedDerivOfComplex_E₆:D E₆=(2⁻¹:ℂ) • (E2*E₆ - E₄^2):=by
 linear_combination (norm:=(funext z; simp; ring1)) serreDerivative_E₆
end
end Derivative
end
section
noncomputable section
namespace ac
open PowerSeries UpperHalfPlane
open scoped Manifold
abbrev cS (f:ℍ → ℂ):=AnalyticAt ℂ (cuspFunction 1 f) 0
theorem iD {f g:ℍ → ℂ} (hf:cS f) (hg:cS g):cS (f*g):=by
 unfold cS
 rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
 exact hf.mul hg
theorem hol_sub {f g:ℍ → ℂ} (hf:cS f) (hg:cS g):cS (f - g):=by
 unfold cS
 rw [cuspFunction_sub hf.continuousAt hg.continuousAt]
 exact hf.sub hg
theorem hol2:cS EisensteinSeries.E2 :=
 UpperHalfPlane.analyticAt_cuspFunction_zero one_pos (by simpa using dl)
   E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2
theorem hol4:cS ModularForm.E₄ :=
 ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos one_mem_strictPeriods_SL
theorem hol6:cS ModularForm.E₆ :=
 ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₆ one_pos one_mem_strictPeriods_SL
theorem iZ (f:Ps ℂ) :
   theta f=(12:ℂ) • (X*derivative ℂ f):=by simp [theta,Algebra.smul_def,mul_assoc,map_ofNat]
theorem eP
   (d2:qExpansion 1 (Derivative.normalizedDerivOfComplex EisensteinSeries.E2)=X*derivative ℂ E2)
   (d4:qExpansion 1 (Derivative.normalizedDerivOfComplex ModularForm.E₄)=X*derivative ℂ E4)
   (d6:qExpansion 1 (Derivative.normalizedDerivOfComplex ModularForm.E₆)=X*derivative ℂ E6) :
   dr ℂ:=by
 refine ⟨?_, ?_, ?_⟩
 · rw [iZ,← d2,Derivative.normalizedDerivOfComplex_E₂,pow_two,
       qExpansion_smul (hol_sub (iD hol2 hol2) hol4),qExpansion_sub (iD hol2 hol2) hol4,
       qExpansion_mul hol2 hol2,bX,aU,smul_smul]
   norm_num [pow_two]
 · rw [iZ,← d4,Derivative.normalizedDerivOfComplex_E₄,
       qExpansion_smul (hol_sub (iD hol2 hol4) hol6),qExpansion_sub (iD hol2 hol4) hol6,
       qExpansion_mul hol2 hol4,bX,aU,
       bi,smul_smul]
   norm_num [Algebra.smul_def,map_ofNat]
 · rw [iZ,← d6,Derivative.normalizedDerivOfComplex_E₆,pow_two,
       qExpansion_smul (hol_sub (iD hol2 hol6) (iD hol4 hol4)),
       qExpansion_sub (iD hol2 hol6) (iD hol4 hol4),qExpansion_mul hol2 hol6,
       qExpansion_mul hol4 hol4,bX,aU,
       bi,smul_smul]
   norm_num [Algebra.smul_def,map_ofNat,pow_two]
end ac
end
end
section
noncomputable section
namespace ac
open Complex UpperHalfPlane Function Filter PowerSeries Metric
open scoped Topology Manifold Real
theorem gc {f:ℍ → ℂ}
   (hper:Function.Periodic (f ∘ ofComplex) (1:ℝ)) (hhol:MDiff f)
   (hb:IsBoundedAtImInfty f) (z:ℍ) :
   Derivative.normalizedDerivOfComplex f z =
     Periodic.qParam 1 z*deriv (UpperHalfPlane.cuspFunction 1 f) (Periodic.qParam 1 z):=by
 have he:UpperHalfPlane.cuspFunction 1 f ∘ Periodic.qParam 1=f ∘ ofComplex :=
   funext (Function.Periodic.eq_cuspFunction one_ne_zero hper)
 have hF:=UpperHalfPlane.differentiableAt_cuspFunction one_pos hper hhol hb
   (Periodic.norm_qParam_lt_one (h:=1) one_pos z.im_pos)
 have hq:HasDerivAt (Periodic.qParam 1) (Periodic.qParam 1 z*(2*Real.pi*Complex.I)) (z:ℂ):=by
   change HasDerivAt (fun w:ℂ=>exp (2*Real.pi*Complex.I*w / ((1:ℝ):ℂ))) _ _
   simpa [Periodic.qParam] using
     ((hasDerivAt_id (z:ℂ)).const_mul (2*Real.pi*Complex.I:ℂ)).cexp
 rw [Derivative.normalizedDerivOfComplex,← he,(hF.hasDerivAt.comp _ hq).deriv]
 field_simp [two_pi_I_ne_zero]
theorem cE {f:ℍ → ℂ}
   (hper:Function.Periodic (f ∘ ofComplex) (1:ℝ)) (hhol:MDiff f)
   (hb:IsBoundedAtImInfty f) :
   UpperHalfPlane.qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
     PowerSeries.X*PowerSeries.derivative ℂ (UpperHalfPlane.qExpansion 1 f):=by
 let F:=UpperHalfPlane.cuspFunction 1 f
 let H:=UpperHalfPlane.cuspFunction 1 (Derivative.normalizedDerivOfComplex f)
 have ha:AnalyticAt ℂ F 0:=UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hhol hb
 have off (q:ℂ) (hq : ‖q‖ < 1) (hne:q ≠ 0):H q=q*deriv F q:=by
   have hi:=Periodic.im_invQParam_pos_of_norm_lt_one (h:=1) one_pos hq hne
   have h:=gc hper hhol hb ⟨Periodic.invQParam 1 q,hi⟩
   change (Periodic.cuspFunction 1 ((Derivative.normalizedDerivOfComplex f) ∘ ofComplex)) q=_
   rw [Periodic.cuspFunction_eq_of_nonzero _ _ hne]
   simpa [ofComplex_apply_of_im_pos hi,Periodic.qParam_right_inv one_ne_zero hne,F] using h
 have hnear:H =ᶠ[𝓝[≠] 0] fun q=>q*deriv F q:=by
   filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) one_pos)] with q hn hq using off q (mem_ball_zero_iff.mp hq) hn
 have hzero:H 0=0:=by
   have hcont:ContinuousAt (fun q=>q*deriv F q) 0:=continuousAt_id.mul ha.deriv.continuousAt
   have ht:Tendsto H (𝓝[≠] 0) (𝓝 0) :=
     ((by simpa using hcont.continuousWithinAt.tendsto:Tendsto
       (fun q=>q*deriv F q) (𝓝[≠] 0) (𝓝 0))).congr' hnear.symm
   exact (Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _).trans ht.limUnder_eq
 have he:H =ᶠ[𝓝 0] fun q=>q*deriv F q:=by
   filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with q hq
   rcases eq_or_ne q 0 with rfl | hn
   · simpa using hzero
   · exact off q (mem_ball_zero_iff.mp hq) hn
 ext n
 cases n with
 | zero=>simpa [UpperHalfPlane.qExpansion_coeff,H] using hzero
 | succ n =>
   rw [coeff_succ_X_mul,coeff_derivative,UpperHalfPlane.qExpansion_coeff,
     UpperHalfPlane.qExpansion_coeff]
   change _*iteratedDeriv (n+1) H 0=_*iteratedDeriv (n+1) F 0*_
   rw [he.iteratedDeriv_eq (n+1),iteratedDeriv_fun_mul (f:=fun q:ℂ=>q)
       (g:=deriv F) (by fun_prop) ha.deriv.contDiffAt]
   simp only [iteratedDeriv_fun_id_zero,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
   rw [Finset.sum_eq_single 1]
   · simp [← iteratedDeriv_succ']
     ring
   · intro b _ h
     simp [h]
   · simp
end ac
end
end
section
noncomputable section
namespace ac
open PowerSeries UpperHalfPlane
theorem complex_equations:dr ℂ:=by
 apply eP
 · rw [cE (by simpa using dl)
       E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2,bX]
 · rw [cE (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
       one_mem_strictPeriods_SL) (ModularFormClass.holo ModularForm.E₄)
       (ModularFormClass.bdd_at_infty ModularForm.E₄),aU]
 · rw [cE (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
       one_mem_strictPeriods_SL) (ModularFormClass.holo ModularForm.E₆)
       (ModularFormClass.bdd_at_infty ModularForm.E₆),bi]
theorem ramanujan_equations (K:Type*) [CommRing K]:dr K:=by
 apply equations_map (Int.castRingHom K)
 exact (hH (Int.castRingHom ℂ) Int.cast_injective).mpr complex_equations
theorem ramanujan_eq_depleted {p:ℕ} [Fact p.Prime] (hp:3 < p) :
   cj (aa.R^[p - 2] aa.a)=ji p :=
 eval_eq_depleted hp (ramanujan_equations (Zm p))
end ac
end
end
section
namespace az
open PowerSeries ad ac
theorem gB {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) (n:ℕ) :
   ab p (coeff n (C ((p:ℚ)⁻¹)*(aj (p-1) -
     expand p (Fact.out:p.Prime).ne_zero (aj (p-1)))))
     (coeff n (ji p)):=by
 rw [coeff_C_mul,map_sub,coeff_expand,ji,coeff_mk]
 by_cases hn:n=0
 · subst n
   simpa using ab.zero p
 have step:p-1-1=p-2:=by omega
 have hE (i:ℕ) (hi:i ≠ 0) :
     coeff i (aj (p-1)) =
       (-2*((p-1:ℕ):ℚ)/bernoulli (p-1))*(br (p-2) i:ℚ):=by
   simp [aj,hi,step]
 rw [hE n hn]
 by_cases hpn:p ∣ n
 · have hq:n/p ≠ 0 :=
     (Nat.div_ne_zero_iff_of_dvd hpn).2 ⟨hn,(Fact.out:p.Prime).ne_zero⟩
   rw [if_pos hpn,if_pos hpn,hE (n/p) hq]
   have hdiff:=(cJ p (p-2) n).add (cJ p (p-2) (n/p)).neg
   have hm:=(bV hp).mul hdiff
   convert hm using 1
   · simp only [div_eq_mul_inv,mul_inv_rev]
     ring
   · ring
 · rw [if_neg hpn,if_neg hpn,sub_zero,sub_zero]
   have hm:=(bV hp).mul (cJ p (p-2) n)
   convert hm using 1
   simp only [div_eq_mul_inv,mul_inv_rev]
   ring
end az
end
section
namespace az
open ad ac bx PowerSeries
theorem fQ {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) (n:ℕ) :
   ab p (coeff n (aj (p-1)*(C ((p:ℚ)⁻¹) *
     (aj (p-1) - expand p (Fact.out:p.Prime).ne_zero (aj (p-1))))))
     (coeff n ((theta:Ps (Zm p) → Ps (Zm p))^[p-2] E2)):=by
 rw [fk (by omega)]
 have full:=iv (n:=n) (fun i _=>bF hp i)
   (fun i _=>gB hp i)
 simpa using full
end az
end
section
namespace ac
open ad
variable {p:ℕ} [Fact p.Prime] {q x y:ℚ}
theorem div_prime_integral (h:ab p q 0) :
   ((q / (p:ℚ)).den:Zm p) ≠ 0:=by
 have hr:=h.2
 rw [Rat.cast_def,div_eq_zero_iff] at hr
 obtain ⟨b,hb⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp (hr.resolve_right h.1)
 have hp:(p:ℚ) ≠ 0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
 have he:q / p=Rat.divInt b q.den:=by
   rw [Rat.divInt_eq_div,Int.cast_natCast,div_eq_iff hp]
   have hd:=q.num_div_den
   rw [hb,Int.cast_mul,Int.cast_natCast] at hd
   calc
     q=(p:ℚ)*b / q.den:=hd.symm
     _=_:=by ring
 have dvd:(q / p).den ∣ q.den:=by
   rw [he]
   exact Int.natCast_dvd_natCast.mp (Rat.den_dvd b q.den)
 intro hz
 exact h.1 ((ZMod.natCast_eq_zero_iff _ _).mpr (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans dvd))
end ac
end
section
noncomputable section
namespace ac
open PowerSeries az bx ad
variable {p:ℕ} [Fact p.Prime]
theorem matches_int (c:ℤ):ab p (c:ℚ) (c:Zm p):=by
 simp [ab]
theorem polynomial_jet_matches {ι:Type*} (P:Mv ι ℤ)
   (u:ι → Ps ℚ) (v:ι → Ps (Zm p)) (n:ℕ)
   (hm : ∀ t i,i ≤ n → ab p (coeff i (u t)) (coeff i (v t))) :
   ab p (coeff n (MvPolynomial.aeval u P)) (coeff n (MvPolynomial.aeval v P)):=by
 induction P using MvPolynomial.induction_on generalizing n with
 | C c =>
   simp only [eq_intCast,map_intCast]
   rw [← map_intCast (C:ℚ →+* Ps ℚ) c,← map_intCast (C:Zm p →+* Ps (Zm p)) c,
     coeff_C,coeff_C]
   by_cases hn:n=0
   · simpa [hn] using matches_int (p:=p) c
   · simpa [hn] using ab.zero p
 | add P Q hP hQ =>
   simp only [map_add]
   exact (hP n hm).add (hQ n hm)
 | mul_X P i hP =>
   simp only [map_mul,MvPolynomial.aeval_X]
   exact iv (fun j hj=>hP j (fun t k hk=>hm t k (hk.trans hj))) (hm i)
def bN (p:ℕ):Fin 3 → Ps ℚ :=
 ![aj (p+1)*(aj (p - 1))⁻¹,aj 4,aj 6]
theorem dA (c:ℤ) (k n:ℕ) :
   ab p (coeff n (aT c k:Ps ℚ))
     (coeff n (aT c k:Ps (Zm p))):=by
 simp only [aT,coeff_mk]
 by_cases hn:n=0
 · simpa [hn] using ab.one p
 · simpa [hn,br,aW.bc] using (matches_int (p:=p) c).mul (cJ p k n)
theorem ordinary_four:aj 4=(E4:Ps ℚ):=by
 ext n
 norm_num [E4,aT,aj,show bernoulli 4 = -1/30 by decide +kernel]
theorem ordinary_six:aj 6=(E6:Ps ℚ):=by
 ext n
 norm_num [E6,aT,aj,show bernoulli 6=1/42 by decide +kernel]
theorem gw (hp:7 ≤ p) (P:aa.P) (n:ℕ) :
   ab p (coeff n (MvPolynomial.aeval (bN p) P))
     (coeff n (cj P:Ps (Zm p))):=by
 apply polynomial_jet_matches P
 intro t j _
 fin_cases t
 · exact dB hp j
 · change ab p (coeff j (aj 4)) (coeff j E4)
   rw [ordinary_four]
   exact dA 240 3 j
 · change ab p (coeff j (aj 6)) (coeff j E6)
   rw [ordinary_six]
   exact dA (-504) 5 j
theorem fH {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) (n:ℕ) :
   let A:=aj (p - 1)
   let VA:=expand p (Fact.out:p.Prime).ne_zero A
   let G:=MvPolynomial.aeval (bN p) (aa.R^[p - 2] aa.a)
   ab p (coeff n (G - A*(C ((p:ℚ)⁻¹)*(A - VA)))) 0:=by
 dsimp only
 rw [map_sub,sub_eq_add_neg]
 have hg:=gw hp (aa.R^[p - 2] aa.a) n
 have ha:=fQ hp n
 rw [ramanujan_eq_depleted (by omega)] at hg
 rw [fk (by omega)] at ha
 simpa using hg.add ha.neg
theorem eQ (hp:7 ≤ p) (n:ℕ) :
   let A:=aj (p - 1)
   let VA:=expand p (Fact.out:p.Prime).ne_zero A
   let G:=MvPolynomial.aeval (bN p) (aa.R^[p - 2] aa.a)
   (((coeff n (C (p:ℚ)*G - A*(A - VA)) / (p:ℚ)^2).den:ℕ):Zm p) ≠ 0:=by
 let A:=aj (p - 1)
 let VA:=expand p (Fact.out:p.Prime).ne_zero A
 let G:=MvPolynomial.aeval (bN p) (aa.R^[p - 2] aa.a)
 let delta:=C (p:ℚ)*G - A*(A - VA)
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
 have scale:C (p:ℚ)⁻¹*delta=G - A*(C (p:ℚ)⁻¹*(A - VA)):=by
   dsimp only [delta]
   rw [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ hp0,map_one,one_mul]
   ring
 have h:=fH hp n
 change ab p (coeff n (G - A*(C (p:ℚ)⁻¹*(A - VA)))) 0 at h
 rw [← scale,coeff_C_mul] at h
 change (((coeff n delta / (p:ℚ)^2).den:ℕ):Zm p) ≠ 0
 rw [show coeff n delta / (p:ℚ)^2=((p:ℚ)⁻¹*coeff n delta) / (p:ℚ) by
   simp only [div_eq_mul_inv]; ring]
 exact div_prime_integral h
end ac
end
end
section
noncomputable section
namespace aL
open PowerSeries az ac
variable {p:ℕ} [Fact p.Prime]
def eY (x:Ps ℚ) (hx : ∀ n,((x.coeff n).den:Zm p) ≠ 0) :
   Ps (al p):=mk fun n=>⟨x.coeff n,(bK _).mpr (hx n)⟩
theorem cast_lift (x:Ps ℚ) (hx : ∀ n,((x.coeff n).den:Zm p) ≠ 0) :
   map (al p).subtype (eY x hx)=x:=by
 ext n
 simp [eY]
def hY (hp:7 ≤ p):=eY (aj (p-1)) (fun n=>(bF hp n).1)
def localD (hp:7 ≤ p):=eY (aj (p+1)) (fun n=>(cT hp n).1)
def ds (hp:7 ≤ p):=eY (aj (p+1)*(aj (p-1))⁻¹)
 (fun n=>(dB hp n).1)
@[simp] theorem cast_localA (hp:7 ≤ p) :
   map (al p).subtype (hY hp)=aj (p-1):=cast_lift _ _
@[simp] theorem cast_localD (hp:7 ≤ p) :
   map (al p).subtype (localD hp)=aj (p+1):=cast_lift _ _
@[simp] theorem gZ (hp:7 ≤ p) :
   map (al p).subtype (ds hp)=aj (p+1)*(aj (p-1))⁻¹ :=
 cast_lift _ _
theorem localA_mul_quotient (hp:7 ≤ p):hY hp*ds hp=localD hp:=by
 apply map_injective (al p).subtype Subtype.val_injective
 rw [map_mul,cast_localA,gZ,cast_localD,mul_left_comm,PowerSeries.mul_inv_cancel,mul_one]
 simp [aj]
@[simp] theorem constant_localA (hp:7 ≤ p):constantCoeff (hY hp)=1:=by
 apply Subtype.ext
 change (aj (p-1)).coeff 0=1
 simp [aj]
def eT {K:Type*} [CommRing K] (p:ℕ) (e:Ps K):Ps K :=
 MvPolynomial.aeval ![e,E4,E6] (aa.R^[p-2] aa.a)
theorem map_eval {K L:Type*} [CommRing K] [CommRing L] (φ:K →+* L)
   (u:Fin 3 → Ps K) (P:Mv (Fin 3) ℤ) :
   map φ (MvPolynomial.aeval u P)=MvPolynomial.aeval (fun i=>map φ (u i)) P:=by
 induction P using MvPolynomial.induction_on with
 | C c=>simp only [eq_intCast,map_intCast]
 | add P Q hP hQ=>simp [hP,hQ]
 | mul_X P i hP=>simp [hP]
omit [Fact p.Prime] in
@[simp] theorem map_ordinaryG {K L:Type*} [CommRing K] [CommRing L] (φ:K →+* L)
   (e:Ps K):map φ (eT p e)=eT p (map φ e):=by
 unfold eT
 rw [map_eval]
 congr 1
 ext i
 fin_cases i <;> simp [E4,E6]
theorem cast_localG (hp:7 ≤ p) :
   map (al p).subtype (eT p (ds hp)) =
   MvPolynomial.aeval (bN p) (aa.R^[p-2] aa.a):=by
 rw [map_ordinaryG,gZ]
 unfold eT
 congr 2
 funext i
 fin_cases i
 · rfl
 · change (E4:Ps ℚ)=aj 4
   ext n
   norm_num [E4,aT,aj,show bernoulli 4 = -1/30 by decide +kernel]
 · change (E6:Ps ℚ)=aj 6
   ext n
   norm_num [E6,aT,aj,show bernoulli 6=1/42 by decide +kernel]
theorem reduceLocal_sq_zero (q:al p)
   (h:(((q:ℚ)/(p:ℚ)^2).den:Zm p) ≠ 0):bO p 2 q=0:=by
 let b:al p:=⟨(q:ℚ)/(p:ℚ)^2,(bK _).mpr h⟩
 have hp0:(p:ℚ) ≠ 0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
 have eq:q=(p:al p)^2*b:=by
   apply Subtype.ext
   change (q:ℚ)=(p:ℚ)^2*((q:ℚ)/(p:ℚ)^2)
   field_simp
 rw [eq,map_mul,map_pow,map_natCast,show (p:Zm (p^2))^2=0 by
   rw [←Nat.cast_pow,ZMod.natCast_self],zero_mul]
theorem primeSquareFourier (hp:7 ≤ p) :
   let A:=map (bO p 2) (hY hp)
   let e:=map (bO p 2) (ds hp)
   C (p:Zm (p^2))*eT p e =
     A*(A - expand p (Fact.out:p.Prime).ne_zero A):=by
 dsimp only
 let δ:=C (p:al p)*eT p (ds hp) -
   hY hp*(hY hp - expand p (Fact.out:p.Prime).ne_zero (hY hp))
 have hδ:map (bO p 2) δ=0:=by
   ext n
   rw [coeff_map,map_zero]
   apply reduceLocal_sq_zero
   have hc:=congrArg (coeff n) (show map (al p).subtype δ =
       C (p:ℚ)*MvPolynomial.aeval (bN p) (aa.R^[p-2] aa.a) -
       aj (p-1)*(aj (p-1) - expand p (Fact.out:p.Prime).ne_zero (aj (p-1)))
       by simp only [δ,map_sub,map_mul,map_natCast,cast_localA,cast_localG,map_expand])
   rw [coeff_map] at hc
   change (((((al p).subtype ((coeff n) δ))/(p:ℚ)^2).den:ℕ):Zm p) ≠ 0
   rw [hc]
   exact eQ hp n
 apply sub_eq_zero.mp
 simpa [δ] using hδ
end aL
end
end
section
noncomputable section
namespace aL
open PowerSeries az ac
open MvPolynomial
def aZ {K:Type*} [CommRing K] (P:Mv (Fin 2) K):Ps K :=
 MvPolynomial.eval₂ PowerSeries.C ![E4,E6] P
theorem gY {K L:Type*} [CommRing K] [CommRing L]
   (φ:K →+* L) (P:Mv (Fin 2) K) :
   PowerSeries.map φ (aZ P)=aZ (P.map φ):=by
 unfold aZ
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add P Q hP hQ=>simp [hP,hQ]
 | mul_X P i hP =>
   rw [MvPolynomial.eval₂_mul,map_mul,hP,map_mul,MvPolynomial.eval₂_mul]
   congr 1
   fin_cases i <;> simp [E4,E6]
variable {p:ℕ} [Fact p.Prime]
theorem fw (hp:7 ≤ p) :
   ∃ A D:Mv (Fin 2) (Zm (p^2)),
     (∀ d ∈ A.support,4*d 0+6*d 1=p-1) ∧
     (∀ d ∈ D.support,4*d 0+6*d 1=p+1) ∧
     aZ A=PowerSeries.map (bO p 2) (hY hp) ∧
     aZ D=PowerSeries.map (bO p 2) (localD hp):=by
 let red:=bO p 2
 have convertPoly (P:Mv (Fin 2) (al p))
     (S:Ps (al p)) (h :
     MvPolynomial.eval₂ (PowerSeries.C.comp (al p).subtype) ![E4,E6] P =
     PowerSeries.map (al p).subtype S) :
     aZ (P.map red)=PowerSeries.map red S:=by
   rw [←gY]
   apply congrArg (PowerSeries.map red)
   apply PowerSeries.map_injective (al p).subtype Subtype.val_injective
   rw [gY,aZ,MvPolynomial.eval₂_map,h]
 obtain ⟨A,hA,ea⟩:=cv hp (p-1) (by simp)
 obtain ⟨D,hD,ed⟩:=cv hp (p+1) (by simp)
 exact ⟨A.map red,D.map red,fun d h=>hA d (MvPolynomial.support_map_subset red A h),
   fun d h=>hD d (MvPolynomial.support_map_subset red D h),
   convertPoly A (hY hp) (by simpa using ea),convertPoly D (localD hp) (by simpa using ed)⟩
end aL
end
end
section
namespace ay
open Finset PowerSeries MvPolynomial ac
theorem weight_six_injective {p r:ℕ} (hp:p.Prime) (hp3:3 < p) (hr:0 < r)
   (m:ℕ) (P Q:Mv (Fin 2) (Zm (p^r)))
   (hP : ∀ d ∈ P.support,4*d 0+6*d 1=6*m)
   (hQ : ∀ d ∈ Q.support,4*d 0+6*d 1=6*m)
   (eq:eval₂ PowerSeries.C ![E4,E6] P=eval₂ PowerSeries.C ![E4,E6] Q):P=Q:=by
 classical
 let n:=(m+1)/2
 let t:=(m%2)
 let Y:Mv (Fin 2) (Zm (p^r)):=MvPolynomial.X 1
 have primed (F:Mv (Fin 2) (Zm (p^r)))
     (hm : ∀ d ∈ F.support,4*d 0+6*d 1=6*m) :
     ∀ d ∈ (F*Y^t).support,4*d 0+6*d 1=12*n:=by
   intro d hd
   have hmono:Y^t=monomial (Finsupp.single 1 t) (1:Zm (p^r)):=by simp [Y,X_pow_eq_monomial]
   have inc:=support_mul F (Y^t) hd
   rw [hmono] at inc
   obtain ⟨c,hc,e,he,de⟩:=Finset.mem_add.mp inc
   have hev:=support_monomial_subset he
   rw [Finset.mem_singleton] at hev
   subst e
   have w:=hm c hc
   subst d
   simp only [Finsupp.add_apply,Finsupp.single_apply]
   dsimp [t,n]
   omega
 let A:=P*Y^t
 let B:=Q*Y^t
 have q:eval₂ PowerSeries.C ![E4,E6] A=eval₂ PowerSeries.C ![E4,E6] B:=by
   simp [A,B,eval₂_mul,eq]
 have raw (F:Mv (Fin 2) (Zm (p^r))):eval₂ MvPolynomial.C
     ![(MvPolynomial.X (0:Fin 2)),MvPolynomial.X 1] F=F:=by
   have v : ![(MvPolynomial.X (0:Fin 2):Mv (Fin 2) (Zm (p^r))),MvPolynomial.X 1]=MvPolynomial.X:=by
     funext j
     fin_cases j <;> rfl
   rw [v,eval₂_eta]
 have e:A=B:=by
   rw [←raw A,←raw B,cd A n (primed P hP),cd B n (primed Q hQ)]
   apply binary_transfer _ _ _ _ cusp (E6^2) cusp_zero (by simpa using unit1728 hp hp3 hr) (by simp)
   intro k _
   simpa only [cd A n (primed P hP),cd B n (primed Q hQ),cusp,sub_add_cancel] using
     congrArg (PowerSeries.coeff k) q
 exact (isRegular_X_pow (R:=Zm (p^r)) (n:=(1:Fin 2)) t).right e
end ay
end
section
noncomputable section
namespace ao
open ay ac
def aM (p:ℕ):Zm (p^2) →+* Zm p :=
 ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p)
theorem coefficient_division (p:ℕ) [Fact p.Prime] (a:(Zm (p^2))) (h:aM p a=0) :
   a=(p:(Zm (p^2)))*((a.val/p:ℕ):(Zm (p^2))):=by
 have same:aM p a=(a.val:Zm p):=by
   rw [←map_natCast (aM p),ZMod.natCast_zmod_val]
 have hp:p ∣ a.val:=(ZMod.natCast_eq_zero_iff _ _).mp (same ▸ h)
 rw [← Nat.cast_mul,Nat.mul_div_cancel' hp,ZMod.natCast_zmod_val]
theorem ir {p k:ℕ} [Fact p.Prime] (P Q:(Mv (Fin 2) ((Zm (p^2)))))
   (hP : ∀ d ∈ P.support,4*d 0+6*d 1=k) (hQ : ∀ d ∈ Q.support,4*d 0+6*d 1=k)
   (e:MvPolynomial.map (aM p) P=MvPolynomial.map (aM p) Q) :
   ∃ B:(Mv (Fin 2) ((Zm (p^2)))),(∀ d ∈ B.support,4*d 0+6*d 1=k) ∧ P=Q+(p:(Mv (Fin 2) ((Zm (p^2)))))*B:=by
 classical
 let T:=P-Q
 let B:(Mv (Fin 2) ((Zm (p^2)))):= ∑ i ∈ T.support,
   MvPolynomial.monomial i (((MvPolynomial.coeff i T).val/p:ℕ):(Zm (p^2)))
 have mapped:MvPolynomial.map (aM p) T=0:=by
   simp [T,e]
 have cB (d:Fin 2 →₀ ℕ):MvPolynomial.coeff d B =
     if d ∈ T.support then (((MvPolynomial.coeff d T).val/p:ℕ):(Zm (p^2))) else 0:=by
   simp [B,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 have hw : ∀ d ∈ B.support,4*d 0+6*d 1=k:=by
   intro d hd
   have td:d ∈ T.support:=by
     by_contra no
     exact (MvPolynomial.mem_support_iff.mp hd) (by simp [cB,no])
   by_cases pd:d ∈ P.support
   · exact hP d pd
   by_cases qd:d ∈ Q.support
   · exact hQ d qd
   exact ((MvPolynomial.mem_support_iff.mp td) (by
     simp only [T,MvPolynomial.coeff_sub,
       not_ne_iff.mp (fun h=>pd (MvPolynomial.mem_support_iff.mpr h)),
       not_ne_iff.mp (fun h=>qd (MvPolynomial.mem_support_iff.mpr h)),sub_zero])).elim
 have lift:T=(p:(Mv (Fin 2) ((Zm (p^2)))))*B:=by
   ext d
   rw [←map_natCast (MvPolynomial.C (σ:=Fin 2):Zm (p^2) →+* ((Mv (Fin 2) ((Zm (p^2)))))) p,MvPolynomial.coeff_C_mul,cB]
   by_cases td:d ∈ T.support
   · rw [if_pos td]
     apply coefficient_division
     simpa only [MvPolynomial.coeff_map,MvPolynomial.coeff_zero] using
       congrArg (MvPolynomial.coeff d) mapped
   · rw [if_neg td,mul_zero]
     exact not_ne_iff.mp fun nz=>td (MvPolynomial.mem_support_iff.mpr nz)
 exact ⟨B,hw,by rw [←lift]; dsimp only [T]; ring⟩
theorem qeval_reduce (p:ℕ) (P:(Mv (Fin 2) ((Zm (p^2))))) :
   PowerSeries.map (aM p) (MvPolynomial.eval₂ PowerSeries.C ![E4,E6] P) =
     MvPolynomial.eval₂ PowerSeries.C ![E4,E6] (MvPolynomial.map (aM p) P):=by
 rw [MvPolynomial.hom_eval₂,MvPolynomial.eval₂_map]
 congr 1
 · ext a; simp
 · funext j
   fin_cases j <;> simp [E4,E6]
theorem weighted_q_difference {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) (A L:(Mv (Fin 2) ((Zm (p^2)))))
   (hA : ∀ d ∈ A.support,4*d 0+6*d 1=p-1) (hL : ∀ d ∈ L.support,4*d 0+6*d 1=p-1)
   (qA:PowerSeries.map (aM p) (MvPolynomial.eval₂ PowerSeries.C ![E4,E6] A)=1)
   (qL:PowerSeries.map (aM p) (MvPolynomial.eval₂ PowerSeries.C ![E4,E6] L)=1) :
   ∃ B:(Mv (Fin 2) ((Zm (p^2)))),(∀ d ∈ B.support,4*d 0+6*d 1=p-1) ∧ A=L+(p:(Mv (Fin 2) ((Zm (p^2)))))*B:=by
 apply ir A L hA hL
 have prime:p.Prime:=Fact.out
 have one:=prime.one_lt
 let DN (q:ℕ):= ∀ (P Q:Mv (Fin 2) (Zm q)),
     (∀ d ∈ P.support,4*d 0+6*d 1=6*l) →
     (∀ d ∈ Q.support,4*d 0+6*d 1=6*l) →
     MvPolynomial.eval₂ PowerSeries.C ![E4,E6] P=MvPolynomial.eval₂ PowerSeries.C ![E4,E6] Q → P=Q
 have detect:DN p:=Eq.mp (congrArg DN (pow_one p))
   (weight_six_injective (p:=p) (r:=1) prime (by omega) (by decide) l)
 apply detect
 · intro d hd
   simpa only [sp,Nat.add_sub_cancel] using hA d (MvPolynomial.support_map_subset _ _ hd)
 · intro d hd
   simpa only [sp,Nat.add_sub_cancel] using hL d (MvPolynomial.support_map_subset _ _ hd)
 · rw [←qeval_reduce,←qeval_reduce,qA,qL]
end ao
end
end
section
noncomputable section
namespace aL
open PowerSeries ao az
variable {p:ℕ} [Fact p.Prime]
theorem gv (q:al p) :
   aM p (bO p 2 q)=((q:ℚ):Zm p):=by
 rw [Rat.cast_def,eq_div_iff ((bK _).mp q.property)]
 simpa only [map_mul,map_natCast,map_intCast] using
   congrArg (aM p) (reduceLocal_mul_den 2 q)
theorem squareA_reduces_to_one (hp:7 ≤ p) :
   map (aM p) (map (bO p 2) (hY hp))=1:=by
 ext n
 rw [coeff_map,coeff_map,gv]
 have h:=congrArg (coeff n) (cast_localA hp)
 rw [coeff_map] at h
 change (↑((al p).subtype ((hY hp).coeff n)):Zm p)=_
 rw [h]
 exact (bF hp n).2
theorem dm (hp:7 ≤ p) :
   ∃ (A D:Mv (Fin 2) (Zm (p^2))) (e:Ps (Zm (p^2))),
     (∀ d ∈ A.support,4*d 0+6*d 1=p-1) ∧
     (∀ d ∈ D.support,4*d 0+6*d 1=p+1) ∧
     map (aM p) (aZ A)=1 ∧
     constantCoeff (aZ A)=1 ∧
     aZ A*e=aZ D ∧
     C (p:Zm (p^2))*eT p e =
       aZ A*(aZ A - expand p (Fact.out:p.Prime).ne_zero (aZ A)):=by
 obtain ⟨A,D,hA,hD,ea,ed⟩:=fw hp
 refine ⟨A,D,map (bO p 2) (ds hp),hA,hD,ea ▸ squareA_reduces_to_one hp,?_,?_,?_⟩
 · rw [ea,←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,constant_localA,map_one]
 · rw [ea,ed,←map_mul,localA_mul_quotient]
 · rw [ea]
   exact primeSquareFourier hp
end aL
end
end
section
noncomputable section
namespace ah
open PowerSeries Finset
def bh {R:Type*} [CommRing R] (u:Rˣ) (N:ℕ):R :=
 ∑ d ∈ N.divisors,(d:R)*((u:R)^d+((u⁻¹:Rˣ):R)^d-2)
def aY (R:Type*) [CommRing R]:R⟦X⟧ˣ :=
 (isUnit_iff_constantCoeff.mpr (by simp:IsUnit (constantCoeff (1+(X:R⟦X⟧))))).unit
@[simp] theorem gi (R:Type*) [CommRing R] :
   ((aY R:R⟦X⟧ˣ):R⟦X⟧)=1+X:=IsUnit.unit_spec _
theorem map_onePlus {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) :
   Units.map (map f).toMonoidHom (aY R)=aY S:=by
 apply Units.ext
 simp
theorem map_correction {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (a:Rˣ) (N:ℕ) :
   f (bh a N)=bh (Units.map f.toMonoidHom a) N:=by simp [bh,map_ofNat]
theorem correction_integral {R:Type*} [CommRing R] (N:ℕ) :
   map (Int.castRingHom R) (bh (aY ℤ) N)=bh (aY R) N:=by
 rw [map_correction,map_onePlus]
def bL {R:Type*} [CommRing R] (s:R) (N:ℕ):R⟦X⟧ :=
 if N=0 then 1+X+C s*X^2 else X^2*bh (aY R) N
theorem iG {R:Type*} [CommRing R] (s:R) (N:ℕ) :
   bL s N=map (Int.castRingHom R) (bL (0:ℤ) N)+(if N=0 then C s*X^2 else 0):=by
 by_cases h:N=0 <;> simp [bL,h,correction_integral]
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R:Type*} [CommRing R]
def tail (v:R) (K:Ps R):ℕ → R
 | 0=>v*coeff 1 K
 | n+1=>v*(coeff (n+2) K - ∑ i:Fin (n+1),
     tail v K i*tail v K (n - i))
termination_by n=>n
decreasing_by all_goals omega
theorem tail_identity (v:R) (hv:2*v=1) (K:Ps R) (n:ℕ) :
   coeff n (C (2:R)*mk (tail v K)+X*(mk (tail v K)*mk (tail v K))) =
   coeff (n+1) K:=by
 cases n with
 | zero =>
   rw [map_add,coeff_C_mul,coeff_mk,coeff_zero_X_mul,add_zero,tail,← mul_assoc,hv,one_mul]
 | succ n =>
   rw [map_add,coeff_C_mul,coeff_mk,tail,← mul_assoc,hv,one_mul,coeff_succ_X_mul,
     coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
     Fin.sum_univ_eq_sum_range (fun i=>tail v K i*tail v K (n - i)) (n+1)]
   simp [coeff_mk]
theorem cY (h2:IsUnit (2:R)) (K:Ps R)
   (hK:constantCoeff K=1) :
   ∃! S:Ps R,constantCoeff S=1 ∧ S^2=K:=by
 obtain ⟨u,hu⟩:=h2
 let T:=mk (tail (↑u⁻¹:R) K)
 let S:=1+X*T
 have hS0:constantCoeff S=1:=by simp [S]
 have huv:(2:R)*(↑u⁻¹:R)=1:=hu ▸ u.mul_inv
 have hS:S^2=K:=by
   have alg:S^2=1+X*(C (2:R)*T+X*(T*T)):=by
     simp only [S,map_ofNat]
     ring
   rw [alg]
   ext n
   cases n with
   | zero=>simpa using hK.symm
   | succ n =>
     simpa [coeff_succ_X_mul,coeff_one,T] using tail_identity (↑u⁻¹:R) huv K n
 refine ⟨S,⟨hS0,hS⟩, ?_⟩
 rintro S' ⟨hS'0,hS'⟩
 have hu' : IsUnit (S' + S):=isUnit_iff_constantCoeff.mpr (by
   simpa only [map_add,hS'0,hS0,one_add_one_eq_two] using (show IsUnit (2:R) from ⟨u,hu⟩))
 apply sub_eq_zero.mp
 apply hu'.mul_right_cancel
 rw [zero_mul,show (S' - S)*(S' + S)=S' ^ 2 - S^2 by ring,hS',hS,sub_self]
theorem fG {p:ℕ} [Fact p.Prime] (hp:3 ≤ p):IsUnit (2:ℤ_[p]):=by
 by_contra h
 obtain ⟨b,hb⟩:=(PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
 have hz:=congrArg (PadicInt.toZMod:ℤ_[p] →+* Zm p) hb
 have z:((2:ℕ):Zm p)=0:=by simpa [map_ofNat] using hz
 exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega:2 < p) ((ZMod.natCast_eq_zero_iff _ _).mp z)
end ah
end
end
section
noncomputable section
namespace bC
open PowerSeries
variable {R:Type*} [CommRing R]
def dy (U:Ps R):ℕ → Ps R
 | 0=>U
 | n+1=>let V:=dy U n
        V*(1 - C (coeff (n+1) V)*X^(n+1))
def aE (U:Ps R) (d:ℕ):R:=coeff d (dy U (d - 1))
@[simp] theorem coordinate_one (U:Ps R):aE U 1=coeff 1 U:=rfl
theorem remainder_succ (U:Ps R) (n:ℕ) :
   dy U (n+1)=dy U n*(1 - C (aE U (n+1))*X^(n+1)):=rfl
theorem remainder_jet (U:Ps R) (h0:constantCoeff U=1) (N j:ℕ) (hj:j ≤ N) :
   coeff j (dy U N)=coeff j (1:Ps R):=by
 induction N generalizing j with
 | zero =>
   have hz:j=0:=by omega
   subst j
   simpa [dy] using h0
 | succ N ih =>
   rw [remainder_succ,mul_sub,mul_one,← mul_assoc,map_sub,coeff_mul_X_pow']
   by_cases he:j=N+1
   · subst j
     simp only [le_refl,if_true,Nat.sub_self,coeff_mul_C,ih 0 (Nat.zero_le _),
       coeff_one,one_mul,aE,Nat.add_sub_cancel,Nat.add_one_ne_zero,if_false,sub_self]
   · rw [if_neg (by omega),sub_zero,ih j (by omega)]
def geom (d:ℕ) (b:R):Ps R :=
 if h:d=0 then 1 else expand d h (mk (fun n=>b^n))
def dI (d:ℕ) (b:R):Ps R:=C (d:R)*(geom d b - 1)
@[simp] theorem factorGhost_zero (b:R):dI 0 b=0:=by simp [dI]
theorem geom_identity (b:R) :
   ((1 - C b*X):Ps R)*mk (fun n=>b^n)=1:=by
 ext n
 rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul]
 cases n with
 | zero=>simp
 | succ n=>simp [coeff_succ_X_mul,pow_succ,mul_comm]
theorem geom_factor (d:ℕ) (hd:d ≠ 0) (b:R) :
   (1 - C b*X^d)*geom d b=1:=by
 simpa [geom,hd,expand_C,expand_X] using congrArg (expand d hd) (geom_identity b)
theorem factorGhost_times (d:ℕ) (hd:d ≠ 0) (b:R) :
   (1 - C b*X^d)*dI d b=C (d:R)*(C b*X^d):=by
 have h:=geom_factor d hd b
 unfold dI
 linear_combination (C (d:R))*h
theorem coeff_factorGhost (d m:ℕ) (b:R) (hm:0 < m) :
   coeff m (dI d b)=if d ∣ m then (d:R)*b^(m / d) else 0:=by
 by_cases hd:d=0
 · subst d
   simp [hm.ne']
 · rw [dI,coeff_C_mul,map_sub,coeff_one,if_neg hm.ne',sub_zero,geom,
     dif_neg hd,coeff_expand,coeff_mk]
   split_ifs <;> simp_all
def gL (F:Ps R):=X*derivative R F
theorem iB (n:ℕ) (F:Ps R):coeff n (gL F)=(n:R)*coeff n F:=by
 cases n with
 | zero=>simp [gL]
 | succ n=>rw [gL,coeff_succ_X_mul,coeff_derivative]; push_cast; ring
theorem euler_mul (F G:Ps R):gL (F*G)=gL F*G+F*gL G:=by
 simp only [gL,Derivation.leibniz,smul_eq_mul]
 ring
theorem euler_factor (d:ℕ) (b:R) :
   gL (1 - C b*X^d) = -(C (d:R)*(C b*X^d)):=by
 ext m
 rw [iB,map_neg,coeff_C_mul,map_sub,coeff_one,coeff_C_mul_X_pow]
 by_cases h:m=d
 · subst m
   by_cases h0:d=0 <;> simp [h0]
 · by_cases hm:m=0
   · subst m
     simp [h]
   · simp [h,hm]
theorem remainder_derivative (U L:Ps R) (hlog:gL U=U*L) (N:ℕ) :
   gL (dy U N)=dy U N *
     (L - ∑ d ∈ Finset.range (N+1),dI d (aE U d)):=by
 induction N with
 | zero=>simpa [dy] using hlog
 | succ N ih =>
   rw [remainder_succ,euler_mul,ih,euler_factor,Finset.sum_range_succ _ (N+1)]
   have h:=factorGhost_times (N+1) (Nat.succ_ne_zero N) (aE U (N+1))
   linear_combination dy U N*h
theorem jet_mul_eq (V B:Ps R) (m:ℕ)
   (hv : ∀ j ≤ m,coeff j V=coeff j (1:Ps R)) :
   coeff m (V*B)=coeff m B:=by
 calc
   _=coeff m ((1:Ps R)*B):=by
     rw [coeff_mul,coeff_mul]
     apply Finset.sum_congr rfl
     intro ij hij
     rw [hv ij.1 (by have:=Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]
   _=_:=by rw [one_mul]
theorem ghost_formula (U L:Ps R) (h0:constantCoeff U=1)
   (hlog:gL U=U*L) {m:ℕ} (hm:0 < m) :
   coeff m L = ∑ d ∈ m.divisors,(d:R)*aE U d^(m / d):=by
 have h:=congrArg (coeff m) (remainder_derivative U L hlog m)
 rw [iB,remainder_jet U h0 m m le_rfl,coeff_one,if_neg hm.ne',mul_zero,
   jet_mul_eq _ _ _ (remainder_jet U h0 m),map_sub,eq_comm,sub_eq_zero,map_sum] at h
 rw [h]
 simp_rw [coeff_factorGhost _ _ _ hm]
 rw [← Finset.sum_filter]
 apply Finset.sum_congr _ (fun _ _=>rfl)
 ext d
 simp only [Finset.mem_filter,Finset.mem_range,Nat.mem_divisors]
 constructor
 · exact fun h=>⟨h.2,hm.ne'⟩
 · exact fun h=>⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm h.1),h.1⟩
end bC
end
end
section
noncomputable section
namespace bC
open PowerSeries
variable {R:Type*} [CommRing R]
theorem dlog_ghost (U L:Ps R) (h0:constantCoeff U=1)
   (hlog:U*L=derivative R U) {m:ℕ} (hm:0 < m) :
   coeff (m - 1) L = ∑ d ∈ m.divisors,(d:R)*aE U d^(m / d):=by
 have h:gL U=U*(X*L):=by rw [gL,← hlog]; ring
 have hx:=coeff_succ_X_mul (m - 1) L
 rw [Nat.sub_add_cancel (by omega:1 ≤ m)] at hx
 exact hx.symm.trans (ghost_formula U (X*L) h0 h hm)
theorem dlog_prime_pair {p:ℕ} (hp:p.Prime) (U L:Ps R)
   (h0:constantCoeff U=1) (hlog:U*L=derivative R U) :
   coeff (p - 1) L=(coeff 1 U)^p+(p:R)*aE U p ∧
   coeff (p^2 - 1) L=(coeff 1 U)^(p^2)+(p:R)*(aE U p)^p +
     (p:R)^2*aE U (p^2):=by
 constructor
 · rw [dlog_ghost U L h0 hlog hp.pos,hp.divisors]
   simp [Ne.symm hp.ne_one,Nat.div_self hp.pos]
 · rw [dlog_ghost U L h0 hlog (pow_pos hp.pos 2),Nat.sum_divisors_prime_pow hp]
   have hdiv:p^2 / p=p:=by simp [sq,hp.ne_zero]
   simp [Finset.sum_range_succ,hdiv,Nat.div_self (pow_pos hp.pos 2)]
theorem dlog_prime_pair_one {p:ℕ} (hp:p.Prime) (U L:Ps R)
   (h0:constantCoeff U=1) (h1:coeff 1 U=1) (hlog:U*L=derivative R U) :
   coeff (p - 1) L=1+(p:R)*aE U p ∧
   coeff (p^2 - 1) L=1+(p:R)*(aE U p)^p +
     (p:R)^2*aE U (p^2):=by
 simpa [h1] using dlog_prime_pair hp U L h0 hlog
theorem pow_lifts {p:ℕ} {x y:R} (h:(p:R) ∣ x - y) :
   (p:R)^2 ∣ x^p - y^p:=by
 rw [sq,← (Commute.all x y).mul_geom_sum₂ p]
 exact mul_dvd_mul h (dvd_geom_sum₂_self h)
theorem dlog_frobenius {p:ℕ} (hp:p.Prime) (σ:R →+* R)
   (hσ : ∀ x:R,(p:R) ∣ σ x - x^p) (U L:Ps R)
   (h0:constantCoeff U=1) (hlog:U*L=derivative R U) :
   (p:R)^2 ∣ coeff (p^2 - 1) L - σ (coeff (p - 1) L):=by
 obtain ⟨h₁,h₂⟩:=dlog_prime_pair hp U L h0 hlog
 rw [h₁,h₂,map_add,map_mul,map_pow,map_natCast]
 obtain ⟨x,hx⟩:=pow_lifts (hσ (coeff 1 U))
 obtain ⟨y,hy⟩:=hσ (aE U p)
 refine ⟨aE U (p^2) - x - y, ?_⟩
 rw [show coeff 1 U^(p^2)=(coeff 1 U^p)^p by rw [sq,pow_mul]]
 linear_combination -hx - (p:R)*hy
def ey (U:Ps R):Ps R:=invOfUnit U 1*derivative R U
theorem iE (U:Ps R) (h0:constantCoeff U=1) :
   U*ey U=derivative R U:=by
 rw [ey,← mul_assoc,mul_invOfUnit U 1 (by simpa using h0),one_mul]
end bC
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R:Type*} [CommRing R]
def bu (a b:R) (K:Ps R):Prop :=
 ((1+X)*(2*K - X*derivative R K))^2 =
   4*(K^3+C a*X^4*K+C b*X^6)
def bB (a b:R):Ps R:=1+C a*X^4+C b*X^6
@[simp] theorem radicand_zero (a b:R):constantCoeff (bB a b)=1:=by simp [bB]
def ct (S:Ps R):Ps R:=X*invOfUnit S 1
@[simp] theorem toShort_zero (S:Ps R):constantCoeff (ct S)=0:=by simp [ct]
@[simp] theorem toShort_one (S:Ps R):coeff 1 (ct S)=1:=by
 change coeff (0+1) (X*invOfUnit S 1)=1
 rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,constantCoeff_invOfUnit]
 rfl
theorem toShort_mul (S:Ps R) (s0:constantCoeff S=1):ct S*S=X:=by
 rw [ct,mul_assoc,invOfUnit_mul _ 1 (by simpa using s0),mul_one]
def eU (S:Ps R):Ps R :=
 (ct S).substInvOfIsUnit ((toShort_one S).symm ▸ isUnit_one)
@[simp] theorem fromShort_zero (S:Ps R):constantCoeff (eU S)=0:=by
 simp [eU]
@[simp] theorem fromShort_one (S:Ps R):coeff 1 (eU S)=1:=by
 have hu:((toShort_one S).symm ▸ isUnit_one:IsUnit (coeff 1 (ct S))).unit=1:=by
   apply Units.ext
   simp
 rw [eU,coeff_one_substInvOfIsUnit,hu]
 rfl
@[simp] theorem iC (S:Ps R):(ct S).subst (eU S)=X :=
 subst_substInvOfIsUnit_right (ct S) (toShort_zero S) _
@[simp] theorem fromShort_toShort (S:Ps R):(eU S).subst (ct S)=X :=
 subst_substInvOfIsUnit_left (ct S) (toShort_zero S) _
def aS (S:Ps R):Ps R:=1+eU S
@[simp] theorem gT (S:Ps R):constantCoeff (aS S)=1:=by
 simp [aS]
@[simp] theorem parameter_one (S:Ps R):coeff 1 (aS S)=1:=by
 simp [aS]
theorem tangent_identity {K S:Ps R} (s0:constantCoeff S=1) (s2:S^2=K) :
   2*K - X*derivative R K=2*S^3*derivative R (ct S):=by
 let T:=ct S
 have ht:T*S=X:=toShort_mul S s0
 have hd:=congrArg (derivative R) ht
 simp only [Derivation.leibniz,smul_eq_mul,derivative_X] at hd
 rw [← s2,← ht,pow_two,Derivation.leibniz,smul_eq_mul]
 change 2*(S*S) - (T*S)*(S*derivative R S+S*derivative R S) =
   2*S^3*derivative R T
 linear_combination -2*S^2*hd
theorem toShort_differential {a b:R} {K S:Ps R} (h2:IsUnit (2:R))
   (s0:constantCoeff S=1) (s2:S^2=K) (ode:bu a b K) :
   ((1+X)*derivative R (ct S))^2 =
     1+C a*ct S^4+C b*ct S^6:=by
 have uS:IsUnit S:=PowerSeries.isUnit_iff_constantCoeff.mpr (s0.symm ▸ isUnit_one)
 have u2:IsUnit (2:Ps R):=by simpa only [map_ofNat] using h2.map (C:R →+* Ps R)
 apply ((u2.mul (uS.pow 3)).pow 2).mul_left_cancel
 unfold bu at ode
 rw [tangent_identity s0 s2] at ode
 have remap:K^3+C a*X^4*K+C b*X^6 =
     S^6*(1+C a*ct S^4+C b*ct S^6):=by
   rw [← s2,← toShort_mul S s0]; ring
 rw [remap] at ode
 linear_combination ode
theorem fR {a b:R} {K S:Ps R} (h2:IsUnit (2:R))
   (s0:constantCoeff S=1) (s2:S^2=K) (ode:bu a b K) :
   let L:=bC.ey (aS S)
   constantCoeff L=1 ∧ L^2*bB a b=1:=by
 let W:=eU S
 let T:=ct S
 let U:=aS S
 let L:=bC.ey U
 have hW:HasSubst W:= .of_constantCoeff_zero' (fromShort_zero S)
 have hLW:U*L=derivative R W:=by
   have h:=bC.iE U (gT S)
   simpa [U,aS,W,L] using h
 have der1:constantCoeff (derivative R W)=1:=by
   rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
   simp [W]
 have h0:=congrArg constantCoeff hLW
 rw [map_mul,gT,one_mul,der1] at h0
 refine ⟨h0, ?_⟩
 let D:=(derivative R T).subst W
 have chain:D*derivative R W=1:=by
   have h:=congrArg (derivative R) (iC S)
   rw [derivative_subst hW,derivative_X] at h
   exact h
 have eq:=congrArg (fun v:Ps R=>v.subst W) (toShort_differential h2 s0 s2 ode)
 have sw:(1:Ps R).subst W=1:=by
   rw [← coe_substAlgHom hW,map_one]
 have tw:(ct S).subst W=X:=iC S
 simp only [subst_pow hW,subst_add hW,subst_mul hW,sw,subst_X hW,subst_C,tw] at eq
 change (U*D)^2=bB a b at eq
 have product:L*(U*D)=1:=by rw [← chain,← hLW]; ring
 change L^2*bB a b=1
 rw [← eq,← mul_pow,product,one_pow]
end ah
end
end
section
noncomputable section
namespace bC
open PowerSeries
variable {p:ℕ} [Fact p.Prime]
theorem expand_eq_pow_zmod (s:Ps (Zm p)) :
   expand p (Fact.out:p.Prime).ne_zero s=s^p:=by
 unfold expand
 simpa only [ZMod.frobenius_zmod,MvPowerSeries.map_id,RingHom.id_apply] using
   (MvPowerSeries.map_frobenius_expand (f:=s) p (Fact.out:p.Prime).ne_zero)
theorem padic_dvd_iff_map_zero (s:Ps ℤ_[p]) :
   (p:Ps ℤ_[p]) ∣ s ↔ map PadicInt.toZMod s=0:=by
 constructor
 · rintro ⟨u,rfl⟩
   rw [map_mul,map_natCast,← map_natCast (C:Zm p →+* Ps (Zm p)) p,
     ZMod.natCast_self,map_zero,zero_mul]
 · intro h
   have hd (n:ℕ):(p:ℤ_[p]) ∣ coeff n s:=by
     rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,
       ← PadicInt.ker_toZMod,RingHom.mem_ker,← coeff_map,h,map_zero]
   choose u hu using hd
   refine ⟨mk u, ?_⟩
   ext n
   rw [← map_natCast (C:ℤ_[p] →+* Ps ℤ_[p]) p,coeff_C_mul,coeff_mk,hu]
theorem iJ (s:Ps ℤ_[p]) :
   (p:Ps ℤ_[p]) ∣ expand p (Fact.out:p.Prime).ne_zero s - s^p:=by
 rw [padic_dvd_iff_map_zero,map_sub,map_expand,map_pow,expand_eq_pow_zmod,sub_self]
end bC
end
end
section
noncomputable section
namespace bC
open PowerSeries
variable {p:ℕ} [Fact p.Prime]
theorem padic_dlog_congruence (U L:Ps (Ps ℤ_[p]))
   (h0:constantCoeff U=1) (hlog:U*L=derivative (Ps ℤ_[p]) U) :
   (p:Ps ℤ_[p])^2 ∣ coeff (p^2 - 1) L -
     expand p (Fact.out:p.Prime).ne_zero (coeff (p - 1) L) :=
 dlog_frobenius Fact.out (expand p (Fact.out:p.Prime).ne_zero).toRingHom
   iJ U L h0 hlog
end bC
end
end
section
noncomputable section
namespace ah
open PowerSeries bC
variable {R:Type*} [CommRing R]
def iA (h2:IsUnit (2:R)) (K:Ps R) (h0:constantCoeff K=1):Ps R :=
 (cY h2 K h0).exists.choose
theorem dV (h2:IsUnit (2:R)) (K:Ps R) (h0:constantCoeff K=1) :
   constantCoeff (iA h2 K h0)=1 ∧ (iA h2 K h0)^2=K :=
 (cY h2 K h0).exists.choose_spec
def aD (h2:IsUnit (2:R)) (a b:R):Ps R :=
 iA h2 (invOfUnit (bB a b) 1) (by rw [constantCoeff_invOfUnit]; rfl)
theorem bj (h2:IsUnit (2:R)) (a b:R) (L:Ps R) :
   L=aD h2 a b ↔ constantCoeff L=1 ∧ L^2*bB a b=1:=by
 have hI:invOfUnit (bB a b) 1*bB a b=1 :=
   invOfUnit_mul _ _ (by simp)
 have hU:IsUnit (bB a b):=PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
 have h0:constantCoeff (invOfUnit (bB a b) 1)=1:=by rw [constantCoeff_invOfUnit]; rfl
 have hL:=dV h2 (invOfUnit (bB a b) 1) h0
 constructor
 · rintro rfl
   exact ⟨hL.1,hL.2 ▸ hI⟩
 · rintro ⟨hc,hs⟩
   apply (cY h2 (invOfUnit (bB a b) 1) h0).unique _ hL
   exact ⟨hc,hU.mul_right_cancel (hs.trans hI.symm)⟩
def cK (h2:IsUnit (2:R)) (K:Ps R) (h0:constantCoeff K=1):Ps R :=
 aS (iA h2 K h0)
@[simp] theorem dL (h2:IsUnit (2:R)) (K:Ps R) (h0:constantCoeff K=1) :
   constantCoeff (cK h2 K h0)=1:=gT _
@[simp] theorem strictParameter_one (h2:IsUnit (2:R)) (K:Ps R) (h0:constantCoeff K=1) :
   coeff 1 (cK h2 K h0)=1:=parameter_one _
theorem strictParameter_dlog (h2:IsUnit (2:R)) {a b:R} {K:Ps R}
   (h0:constantCoeff K=1) (ode:bu a b K) :
   ey (cK h2 K h0)=aD h2 a b :=
 (bj h2 a b _).mpr (fR h2
   (dV h2 K h0).1 (dV h2 K h0).2 ode)
theorem gI (h2:IsUnit (2:R)) {a b:R} {K:Ps R}
   (h0:constantCoeff K=1) (ode:bu a b K) :
   cK h2 K h0*aD h2 a b=derivative R (cK h2 K h0):=by
 rw [← strictParameter_dlog h2 h0 ode]
 exact iE _ (dL _ _ _)
variable {p:ℕ} [Fact p.Prime]
theorem bG (hp:3 ≤ p):IsUnit (2:Ps ℤ_[p]) :=
 PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa [map_ofNat] using fG hp)
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R S:Type*} [CommRing R] [CommRing S]
theorem fx (φ:R →+* S) (K:Ps R) :
   PowerSeries.map φ (derivative R K)=derivative S (PowerSeries.map φ K):=by
 ext n
 simp [coeff_derivative]
@[simp] theorem map_radicand (φ:R →+* S) (a b:R) :
   PowerSeries.map φ (bB a b)=bB (φ a) (φ b):=by simp [bB]
theorem clearedODE_map_iff (φ:R →+* S) (hφ:Function.Injective φ) (a b:R) (K:Ps R) :
   bu (φ a) (φ b) (PowerSeries.map φ K) ↔ bu a b K:=by
 unfold bu
 rw [← (PowerSeries.map_injective φ hφ).eq_iff]
 simp [fx,map_ofNat]
theorem map_shortDifferential (φ:R →+* S) (hr:IsUnit (2:R)) (hs:IsUnit (2:S)) (a b:R) :
   PowerSeries.map φ (aD hr a b)=aD hs (φ a) (φ b):=by
 have spec:=(bj hr a b _).mp rfl
 apply (bj hs (φ a) (φ b) _).mpr
 refine ⟨?_, ?_⟩
 · rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,spec.1,map_one]
 · simpa using congrArg (PowerSeries.map φ) spec.2
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R S:Type*} [CommRing R] [CommRing S]
def bw (s:R):Ps (Ps R) :=
 mk fun j=>mk fun n=>coeff j (bL s n)
@[simp] theorem cl (s:R) (j n:ℕ) :
   coeff n (coeff j (bw s))=coeff j (bL s n):=by simp [bw]
@[simp] theorem regularGerm_zero (s:R):constantCoeff (bw s)=1:=by
 ext n
 rw [← coeff_zero_eq_constantCoeff_apply,cl,bL,coeff_one]
 by_cases hn:n=0 <;> simp [hn]
@[simp] theorem regularGerm_one (s:R):coeff 1 (bw s)=1:=by
 ext n
 rw [cl,bL,coeff_one]
 by_cases hn:n=0 <;> simp [hn,coeff_X_pow_mul']
theorem map_regularX (f:R →+* S) (s:R) (n:ℕ) :
   PowerSeries.map f (bL s n)=bL (f s) n:=by
 have ih:PowerSeries.map f (PowerSeries.map (Int.castRingHom R) (bL (0:ℤ) n)) =
     PowerSeries.map (Int.castRingHom S) (bL (0:ℤ) n):=by
   ext j
   simp
 rw [iG s,iG (f s),map_add,ih]
 by_cases hn:n=0 <;> simp [hn]
theorem map_regularGerm (f:R →+* S) (s:R) :
   PowerSeries.map (PowerSeries.map f) (bw s)=bw (f s):=by
 ext j n
 simp only [coeff_map,cl,← map_regularX f,coeff_map]
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries ac bC
variable {R S:Type*} [CommRing R] [CommRing S]
def bD (h:IsUnit (12:R)):R:= ↑h.unit⁻¹
theorem twelve_inv (h:IsUnit (12:R)):(12:R)*bD h=1:=by
 simpa only [bD,IsUnit.unit_spec] using h.unit.mul_inv
theorem iS (f:R →+* S) (hr:IsUnit (12:R)) (hs:IsUnit (12:S)) :
   f (bD hr)=bD hs:=by
 apply hs.mul_left_cancel
 rw [twelve_inv,← map_ofNat f 12,← map_mul,twelve_inv,map_one]
def fB (s:R):Ps R:=C (-3*s^2)*E4
def fI (s:R):Ps R:=C (2*s^3)*E6
def ca (h:IsUnit (12:R)):Prop :=
 bu (fB (bD h)) (fI (bD h)) (bw (bD h))
theorem ode_map {a b:R} {K:Ps R} (f:R →+* S) (h:bu a b K) :
   bu (f a) (f b) (PowerSeries.map f K):=by
 unfold bu at h ⊢
 simpa only [map_pow,map_mul,map_add,map_sub,map_ofNat,map_one,map_X,map_C,fx] using
   congrArg (PowerSeries.map f) h
theorem map_modelA (f:R →+* S) (s:R):PowerSeries.map f (fB s)=fB (f s):=by
 simp only [fB,map_mul,map_C,map_pow,map_neg,map_ofNat,E4,hZ]
theorem map_modelB (f:R →+* S) (s:R):PowerSeries.map f (fI s)=fI (f s):=by
 simp only [fI,map_mul,map_C,map_pow,map_ofNat,E6,hZ]
theorem model_map (f:R →+* S) (hr:IsUnit (12:R)) (hs:IsUnit (12:S))
   (h:ca hr):ca hs:=by
 unfold ca at h ⊢
 have e:=ode_map (PowerSeries.map f) h
 rw [map_modelA,map_modelB,map_regularGerm,iS f hr hs] at e
 exact e
theorem model_reflect (f:R →+* S) (hf:Function.Injective f) (hr:IsUnit (12:R))
   (hs:IsUnit (12:S)) (h:ca hs):ca hr:=by
 unfold ca at h ⊢
 apply (clearedODE_map_iff (PowerSeries.map f) (PowerSeries.map_injective f hf) _ _ _).mp
 rw [map_modelA,map_modelB,map_regularGerm,iS f hr hs]
 exact h
abbrev TwelveRing:=Localization.Away (12:ℤ)
theorem twelve_unit:IsUnit (12:TwelveRing):=by
 have h:=IsLocalization.map_units (S:=TwelveRing)
   (⟨12,Submonoid.mem_powers _⟩:Submonoid.powers (12:ℤ))
 simpa [map_ofNat] using h
def realize (h:IsUnit (12:R)):TwelveRing →+* R :=
 IsLocalization.Away.lift (12:ℤ) (g:=Int.castRingHom R) (by simpa using h)
theorem il (h:IsUnit (12:ℂ)):Function.Injective (realize h):=by
 apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (12:ℤ)) (realize h)).mpr
 intro x y
 constructor
 · exact congrArg _
 · intro e
   have he:(x:ℂ)=(y:ℂ):=by simpa [realize] using e
   exact congrArg _ (Int.cast_injective he)
def cx:Prop :=
 bu (C (-(1 / 48:ℂ))*E4) (C (1 / 864:ℂ)*E6) (bw (1 / 12:ℂ))
theorem integralTateEquation (h:cx) (hr:IsUnit (12:R)):ca hr:=by
 have hc:IsUnit (12:ℂ):=isUnit_iff_ne_zero.mpr (by norm_num)
 have hinv:bD hc=(1 / 12:ℂ):=by linear_combination (1 / 12:ℂ)*twelve_inv hc
 have hC:ca hc:=by
   unfold ca fB fI
   rw [hinv,show (-3:ℂ)*(1/12)^2 = -(1/48) by norm_num,
     show (2:ℂ)*(1/12)^3=1/864 by norm_num]
   exact h
 exact model_map (realize hr) twelve_unit hr
   (model_reflect (realize hc) (il hc) twelve_unit hc hC)
variable {p:ℕ} [Fact p.Prime]
theorem bv (hp:5 ≤ p):IsUnit (12:ℤ_[p]):=by
 have h3:IsUnit (3:ℤ_[p]):=by
   by_contra h
   obtain ⟨y,hy⟩:=(PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
   have hz:=congrArg (PadicInt.toZMod:ℤ_[p] →+* Zm p) hy
   have hcast:((3:ℕ):Zm p)=0:=by simpa [map_ofNat] using hz
   exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega:3 < p) ((ZMod.natCast_eq_zero_iff _ _).mp hcast)
 convert ((fG (p:=p) (by omega:3 ≤ p)).pow 2).mul h3 using 1; norm_num
theorem ff (hc:cx) (hp:5 ≤ p) :
   let s:=bD (bv hp)
   let L:=aD (bG (by omega:3 ≤ p)) (fB s) (fI s)
   (p:Ps ℤ_[p]) ∣ coeff (p - 1) L - 1 ∧
   (p:Ps ℤ_[p])^2 ∣ coeff (p^2 - 1) L - expand p (Fact.out:p.Prime).ne_zero (coeff (p - 1) L):=by
 let s:=bD (bv hp)
 let K:=bw s
 have h0:constantCoeff K=1:=regularGerm_zero s
 have ho:bu (fB s) (fI s) K:=integralTateEquation hc (bv hp)
 have h2:=bG (by omega:3 ≤ p)
 let U:=cK h2 K h0
 let L:=aD h2 (fB s) (fI s)
 have hd:U*L=derivative (Ps ℤ_[p]) U:=gI h2 h0 ho
 constructor
 · obtain ⟨h₁,_⟩:=dlog_prime_pair_one (Fact.out:p.Prime) U L (dL _ _ _)
     (strictParameter_one _ _ _) hd
   exact ⟨aE U p,by change coeff (p - 1) L - 1=_; rw [h₁]; ring⟩
 · exact padic_dlog_congruence U L (dL _ _ _) hd
end ah
end
end
section
noncomputable section
namespace ah
open Finset PowerSeries
variable {R S:Type*} [CommRing R] [CommRing S]
def bs:Fin 2 → ℕ:= ![4,6]
abbrev dP (V:Ps (Mv (Fin 2) R)) :=
 ∀ n,(coeff n V).IsWeightedHomogeneous bs n
theorem homogeneous_one:dP (1:Ps (Mv (Fin 2) R)):=by
 intro n
 by_cases h:n=0
 · subst n; simpa using MvPolynomial.isWeightedHomogeneous_one R bs
 · simpa [coeff_one,h] using MvPolynomial.isWeightedHomogeneous_zero R bs n
theorem jG (i:Fin 2) (d:R) :
   dP (C (MvPolynomial.C d*MvPolynomial.X i)*X^(bs i):Ps (Mv (Fin 2) R)):=by
 intro n
 rw [coeff_C_mul_X_pow]
 split_ifs with e
 · subst n
   exact (MvPolynomial.isWeightedHomogeneous_X (R:=R) bs i).C_mul d
 · exact MvPolynomial.isWeightedHomogeneous_zero R bs n
theorem homogeneous_rad (a b:R) :
   dP (bB (MvPolynomial.C a*MvPolynomial.X 0) (MvPolynomial.C b*MvPolynomial.X 1) :
     Ps (Mv (Fin 2) R)):=by
 intro n
 rw [bB,map_add,map_add]
 exact ((homogeneous_one (R:=R) n).add (jG 0 a n)).add (jG 1 b n)
theorem homogeneous_inverse {V:Ps (Mv (Fin 2) R)} (hv:dP V)
   (v0:constantCoeff V=1):dP (invOfUnit V 1):=by
 let W:=invOfUnit V 1
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   have e:=congrArg (coeff (R:=(Mv (Fin 2) R)) n) (mul_invOfUnit V 1 v0)
   rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
     Nat.sub_zero,coeff_zero_eq_constantCoeff_apply,v0,one_mul] at e
   have small:(∑ j ∈ range n,coeff (j+1) V*coeff (n-(j+1)) W).IsWeightedHomogeneous bs n:=by
     apply MvPolynomial.IsWeightedHomogeneous.sum
     intro j hj
     have le:=mem_range.mp hj
     simpa only [show j+1+(n-(j+1))=n by omega] using ((hv (j+1)).mul (ih (n-(j+1)) (by omega)))
   have solve:coeff n W=coeff n 1 - ∑ j ∈ range n,coeff (j+1) V*coeff (n-(j+1)) W:=by
     change _+coeff n W=_ at e
     linear_combination e
   change (coeff n W).IsWeightedHomogeneous bs n
   rw [solve]
   exact (homogeneous_one n).sub small
theorem homogeneous_root {V F:Ps (Mv (Fin 2) R)} (h2:IsUnit (2:R)) (hV:dP V)
   (f0:constantCoeff F=1) (relation:F^2=V):dP F:=by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
   cases n with
   | zero =>
     rw [coeff_zero_eq_constantCoeff_apply,f0]
     exact MvPolynomial.isWeightedHomogeneous_one R bs
   | succ n =>
     have e:=congrArg (coeff (R:=(Mv (Fin 2) R)) (n+1)) relation
     rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',sum_range_succ,
       Nat.sub_zero,Nat.sub_self,coeff_zero_eq_constantCoeff_apply,f0,mul_one,one_mul] at e
     have small:(∑ j ∈ range n,coeff (j+1) F*coeff (n+1-(j+1)) F).IsWeightedHomogeneous bs (n+1):=by
       apply MvPolynomial.IsWeightedHomogeneous.sum
       intro j hj
       have lt:=mem_range.mp hj
       simpa only [show j+1+(n+1-(j+1))=n+1 by omega] using
         (ih (j+1) (by omega)).mul (ih (n+1-(j+1)) (by omega))
     obtain ⟨u,hu⟩:=h2
     have u2:(↑u⁻¹:R)*2=1:=hu ▸ u.inv_mul
     have u2' : MvPolynomial.C (↑u⁻¹:R)*(2:(Mv (Fin 2) R))=1:=by
       simpa only [map_mul,map_ofNat,map_one] using congrArg (MvPolynomial.C (σ:=Fin 2)) u2
     have solve:coeff (n+1) F=MvPolynomial.C (↑u⁻¹:R) *
         (coeff (n+1) V - ∑ j ∈ range n,coeff (j+1) F*coeff (n+1-(j+1)) F):=by
       linear_combination (MvPolynomial.C (↑u⁻¹:R))*e - (coeff (n+1) F)*u2'
     rw [solve]
     exact ((hV _).sub small).C_mul _
theorem poly_two (h2:IsUnit (2:R)):IsUnit (2:(Mv (Fin 2) R)):=by
 simpa only [map_ofNat] using h2.map (MvPolynomial.C (σ:=Fin 2))
def shortPoly (h2:IsUnit (2:R)) (a b:R) (n:ℕ):(Mv (Fin 2) R) :=
 coeff n (aD (poly_two h2) (MvPolynomial.C a*MvPolynomial.X 0)
   (MvPolynomial.C b*MvPolynomial.X 1))
theorem shortPoly_weight (h2:IsUnit (2:R)) (a b:R) (n:ℕ) :
   (shortPoly h2 a b n).IsWeightedHomogeneous bs n:=by
 let V:Ps (Mv (Fin 2) R):=bB (MvPolynomial.C a*MvPolynomial.X 0) (MvPolynomial.C b*MvPolynomial.X 1)
 have v0:constantCoeff V=1:=by simp [V]
 have i0:constantCoeff (invOfUnit V 1)=1:=by rw [constantCoeff_invOfUnit]; rfl
 have h:=dV (poly_two h2) _ i0
 exact homogeneous_root h2 (homogeneous_inverse (homogeneous_rad a b) v0) h.1 h.2 n
theorem shortPoly_eval (h2:IsUnit (2:R)) (g:R →+* S) (x y:S) (a b:R) (n:ℕ) :
   MvPolynomial.eval₂ g ![x,y] (shortPoly h2 a b n) =
     coeff n (aD (by simpa only [map_ofNat] using h2.map g) (g a*x) (g b*y)):=by
 let ev:(Mv (Fin 2) R) →+* S:=MvPolynomial.eval₂Hom g ![x,y]
 let A:(Mv (Fin 2) R):=MvPolynomial.C a*MvPolynomial.X 0
 let B:(Mv (Fin 2) R):=MvPolynomial.C b*MvPolynomial.X 1
 let G:=aD (poly_two h2) A B
 have pair:=(bj (poly_two h2) A B G).mp rfl
 have ea:ev A=g a*x:=by simp [ev,A]
 have eb:ev B=g b*y:=by simp [ev,B]
 change ev (coeff n G)=_
 rw [←coeff_map]
 congr 1
 apply (bj _ _ _ _).mpr
 refine ⟨?_, ?_⟩
 · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,pair.1,map_one]
 have mapped:=congrArg (PowerSeries.map ev) pair.2
 simpa only [bB,map_mul,map_add,map_pow,map_one,map_C,map_X,ea,eb] using mapped
def eL [Inv R] (h2:IsUnit (2:R)) (p s:ℕ):(Mv (Fin 2) R) :=
 shortPoly h2 (-(48:R)⁻¹) (864:R)⁻¹ (p^s-1)
theorem universalL_weight [Inv R] (h2:IsUnit (2:R)) (p s:ℕ) :
   (eL h2 p s).IsWeightedHomogeneous bs (p^s-1) :=
 shortPoly_weight ..
theorem gK [Inv R] (h2:IsUnit (2:R)) (p s:ℕ)
   (d:Fin 2 →₀ ℕ) (hd:d ∈ (eL h2 p s).support) :
   4*d 0+6*d 1=p^s-1:=by
 have hw:=universalL_weight h2 p s (MvPolynomial.mem_support_iff.mp hd)
 simpa [Finsupp.weight_eq_sum,Fin.sum_univ_two,bs,smul_eq_mul,mul_comm] using hw
theorem universalL_eval [Inv R] (h2:IsUnit (2:R)) (g:R →+* S) (x y:S) (p s:ℕ) :
   MvPolynomial.eval₂ g ![x,y] (eL h2 p s) =
     coeff (p^s-1) (aD (by simpa only [map_ofNat] using h2.map g)
       (g (-(48:R)⁻¹)*x) (g ((864:R)⁻¹)*y)) :=
 shortPoly_eval ..
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries ac
variable {p:ℕ} [Fact p.Prime]
theorem eM (hp:5 ≤ p):IsUnit (2:(Zm (p^2))):=by
 simpa only [map_ofNat] using (fG (p:=p) (by omega:3 ≤ p)).map (PadicInt.toZModPow 2)
def bY (hp:5 ≤ p) (i:ℕ):Ps (Zm (p^2)) :=
 MvPolynomial.eval₂ C ![E4,E6] (eL (eM hp) p i)
omit [Fact p.Prime] in
theorem reduced_scalars (h:IsUnit (12:(Zm (p^2)))) :
   -3*(bD h)^2 = -(48:(Zm (p^2)))⁻¹ ∧ 2*(bD h)^3=(864:(Zm (p^2)))⁻¹:=by
 let s:=bD h
 have hs:12*s=1:=twelve_inv h
 have s48:48*(3*s^2)=1:=by
   calc _=(12*s)^2:=by ring
        _=1:=by rw [hs,one_pow]
 have s864:864*(2*s^3)=1:=by
   calc _=(12*s)^3:=by ring
        _=1:=by rw [hs,one_pow]
 have h48:IsUnit (48:(Zm (p^2))):=isUnit_iff_dvd_one.mpr ⟨3*s^2,s48.symm⟩
 have h864:IsUnit (864:(Zm (p^2))):=isUnit_iff_dvd_one.mpr ⟨2*s^3,s864.symm⟩
 obtain e:=h48.mul_left_cancel (s48.trans (ZMod.mul_inv_of_unit _ h48).symm)
 exact ⟨by change -3*s^2=_; rw [neg_mul,e],
   h864.mul_left_cancel (s864.trans (ZMod.mul_inv_of_unit _ h864).symm)⟩
theorem reduce_ghost (hp:5 ≤ p) (j:ℕ) :
   let s:=bD (bv hp)
   let L:=aD (bG (by omega:3 ≤ p)) (fB s) (fI s)
   PowerSeries.map (PadicInt.toZModPow 2) (coeff (p^j - 1) L)=bY hp j:=by
 let f:ℤ_[p] →+* (Zm (p^2)):=PadicInt.toZModPow 2
 let s:=bD (bv hp)
 have hw12:IsUnit (12:(Zm (p^2))):=by simpa only [map_ofNat] using (bv hp).map f
 have h2:IsUnit (2:Ps (Zm (p^2))):=by simpa only [map_ofNat] using (eM hp).map (C:(Zm (p^2)) →+* _)
 have e:=map_shortDifferential (PowerSeries.map f) (bG (by omega:3 ≤ p)) h2
   (fB s) (fI s)
 rw [map_modelA,map_modelB,show f s=bD hw12 from iS f _ _] at e
 have ⟨hA,hB⟩:=reduced_scalars hw12
 simp only [fB,fI,hA,hB] at e
 have he:=congrArg (coeff (p^j - 1)) e
 rw [coeff_map] at he
 simpa only [f,s,fB,fI,bY,universalL_eval] using he
theorem eI (hc:cx) (hp:5 ≤ p) :
   ∃ J:Ps (Zm (p^2)),bY hp 1=1+(p:Ps (Zm (p^2)))*J ∧
     bY hp 2=expand p (Fact.out:p.Prime).ne_zero (bY hp 1):=by
 let s:=bD (bv hp)
 let L:=aD (bG (by omega:3 ≤ p)) (fB s) (fI s)
 let f:ℤ_[p] →+* (Zm (p^2)):=PadicInt.toZModPow 2
 have h1:PowerSeries.map f (coeff (p - 1) L)=bY hp 1:=by
   simpa only [pow_one] using reduce_ghost hp 1
 have h2:PowerSeries.map f (coeff (p^2 - 1) L)=bY hp 2:=reduce_ghost hp 2
 obtain ⟨⟨J,hJ⟩,⟨Q,hQ⟩⟩:=ff hc hp
 change coeff (p - 1) L - 1=(p:Ps ℤ_[p])*J at hJ
 change coeff (p^2 - 1) L - expand p (Fact.out:p.Prime).ne_zero (coeff (p - 1) L) =
   (p:Ps ℤ_[p])^2*Q at hQ
 have sq0:(p:Ps (Zm (p^2)))^2=0:=by
   have e:(p:(Zm (p^2)))^2=0:=by rw [← Nat.cast_pow,ZMod.natCast_self]
   simpa only [map_pow,map_natCast,map_zero] using congrArg (C:(Zm (p^2)) →+* Ps (Zm (p^2))) e
 refine ⟨PowerSeries.map f J, ?_, ?_⟩
 · have e:=congrArg (PowerSeries.map f) hJ
   rw [map_sub,map_one,map_mul,map_natCast,h1,sub_eq_iff_eq_add] at e
   simpa [add_comm] using e
 · have e:=congrArg (PowerSeries.map f) hQ
   rwa [map_sub,map_expand,h1,h2,map_mul,map_pow,map_natCast,sq0,zero_mul,sub_eq_zero] at e
end ah
end
end
section
noncomputable section
namespace ah
open Complex UpperHalfPlane Real
def bI (τ:ℍ):PeriodPair where
 ω₁:=τ
 ω₂:=1
 indep:=by
   rw [LinearIndependent.pair_iff]
   intro a b h
   have ha:a=0:=by
     have hi:=congrArg Complex.im h
     simpa [Complex.real_smul,Complex.mul_im,τ.im_ne_zero] using hi
   subst a
   simpa [Complex.real_smul] using h
def latticeEquiv (τ:ℍ):(Fin 2 → ℤ) ≃ (bI τ).lattice :=
 Equiv.ofBijective (fun v=>⟨(v 0:ℂ)*τ+(v 1:ℂ),PeriodPair.mem_lattice.mpr
   ⟨v 0,v 1,by simp [bI]⟩⟩) <| by
   constructor
   · intro v w h
     have h':=congrArg Subtype.val h
     change (v 0:ℂ)*τ+v 1=(w 0:ℂ)*τ+w 1 at h'
     have hi:=congrArg Complex.im h'
     simp [Complex.mul_im,τ.im_ne_zero] at hi
     have h0:v 0=w 0:=by exact hi
     rw [h0] at h'
     have h1:v 1=w 1:=by exact_mod_cast (add_left_cancel h')
     funext i
     fin_cases i <;> assumption
   · intro ⟨t,ht⟩
     obtain ⟨a,b,h⟩:=PeriodPair.mem_lattice.mp ht
     exact ⟨![a,b],Subtype.ext (by simpa [bI] using h)⟩
theorem lattice_moment (τ:ℍ) {k:ℕ} (hk:3 ≤ k) :
   (bI τ).G k=2*riemannZeta k*ModularForm.E hk τ:=by
 rw [PeriodPair.G,← (latticeEquiv τ).tsum_eq]
 have hz:=tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ
 rw [show ModularForm.E hk τ=(1/2:ℂ)*eisensteinSeries (N:=1) 0 k τ by rfl]
 convert hz using 1
 · apply tsum_congr; intro v
   change (((v 0:ℂ)*τ+v 1)^k)⁻¹=_
   simp [EisensteinSeries.eisSummand]
 · ring
def scale:ℂ:=2*Real.pi*Complex.I
theorem eB:scale ≠ 0:=by simp [scale,Real.pi_ne_zero]
theorem g2_scaled (τ:ℍ):(bI τ).g₂=scale^4*(ModularForm.E₄ τ)/12:=by
 rw [PeriodPair.g₂,lattice_moment τ (by decide),Nat.cast_ofNat,riemannZeta_four,scale]
 rw [mul_pow,show Complex.I^4=1 by norm_num [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]]
 ring
theorem g3_scaled (τ:ℍ):(bI τ).g₃ = -(scale^6)*(ModularForm.E₆ τ)/216:=by
 have h6:riemannZeta 6=(Real.pi:ℂ)^6 / 945:=by
   have h:=riemannZeta_two_mul_nat (k:=3) (by decide)
   norm_num [show bernoulli 6=1/42 by decide +kernel,Nat.factorial] at h
   convert h using 1; ring
 rw [PeriodPair.g₃,lattice_moment τ (by decide),Nat.cast_ofNat,h6,scale,mul_pow,
   show Complex.I^6 = -1 by calc Complex.I^6=(Complex.I^2)^3:=by ring
                _ = -1:=by rw [Complex.I_sq]; norm_num]
 ring
theorem lattice_equation (τ:ℍ) (z:ℂ) (hz:z ∉ (bI τ).lattice) :
   let x:=(bI τ).weierstrassP z / scale^2
   ((bI τ).derivWeierstrassP z / scale^3)^2 =
     4*x^3 - ModularForm.E₄ τ*x/12+ModularForm.E₆ τ/216:=by
 dsimp only
 rw [div_pow,(bI τ).derivWeierstrassP_sq z hz,g2_scaled,g3_scaled]
 field_simp [eB]
 ring
end ah
end
end
section
noncomputable section
namespace ah
open Complex UpperHalfPlane Real
def Q (z:ℂ):ℂ:=exp (scale*z)
def H (u:ℂ):ℂ:=u/(1-u)^2
def row (z:ℂ):ℂ:= ∑' n:ℤ,1/(z+(n:ℂ))^2
theorem row_summable (z:ℂ):Summable (fun n:ℤ=>1/(z+(n:ℂ))^2):=by
 simpa [one_div] using EisensteinSeries.linear_right_summable z 1 (k:=2) (by decide)
theorem row_upper (z:ℍ):row z=scale^2*H (Q z):=by
 have h:=EisensteinSeries.qExpansion_identity (k:=1) (by decide) z
 have qnorm : ‖Q z‖ < 1:=by simpa [Q,scale,Function.Periodic.qParam] using z.norm_qParam_lt_one 1
 rw [row]
 simpa [Q,H,scale,tsum_coe_mul_geometric_of_norm_lt_one (by simpa [Q,scale] using qnorm : ‖exp (2*π*Complex.I*z)‖ < 1)] using h
theorem row_even (z:ℂ):row (-z)=row z:=by
 unfold row
 nth_rw 1 [← tsum_comp_neg]
 apply tsum_congr; intro n
 simp only [Int.cast_neg,← neg_add,neg_sq]
theorem row_zero:row 0 = -(scale^2)/12:=by
 have h:=two_mul_riemannZeta_eq_tsum_int_inv_pow_of_even (k:=2) (by decide) (by decide)
 rw [row]
 simp only [zero_add,one_div]
 rw [←h,Nat.cast_ofNat,riemannZeta_two,scale,mul_pow,Complex.I_sq]
 ring
def coord (τ:ℍ):(ℤ×ℤ) ≃ (bI τ).lattice:=(finTwoArrowEquiv ℤ).symm.trans (latticeEquiv τ)
def cell (τ:ℍ) (z:ℂ) (i:ℤ×ℤ):ℂ :=
 1/(z-((i.1:ℂ)*τ+i.2))^2 - 1/((i.1:ℂ)*τ+i.2)^2
theorem cell_sum (τ:ℍ) (z:ℂ):HasSum (cell τ z) ((bI τ).weierstrassP z) :=
 (coord τ).hasSum_iff.mpr ((bI τ).hasSum_weierstrassP z)
theorem cell_row (τ:ℍ) (z:ℂ) (m:ℤ) :
   (∑' n:ℤ,cell τ z (m,n))=row (z-m*τ) - row (m*τ):=by
 have hs:=(row_summable (z-m*τ)).comp_injective (Equiv.neg ℤ).injective
 have negsum:Summable (fun n:ℤ=>1/(z-((m:ℂ)*τ+n))^2):=by
   simpa [Function.comp_def,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hs
 change (∑' n:ℤ,(1/(z-((m:ℂ)*τ+n))^2 - 1/((m:ℂ)*τ+n)^2))=_
 rw [negsum.tsum_sub (row_summable (m*τ))]
 congr 1
 rw [row,← tsum_comp_neg (fun n:ℤ=>1 / (z-m*τ+n)^2)]
 apply tsum_congr; intro n
 simp [sub_eq_add_neg,add_assoc,add_comm]
theorem lattice_rows (τ:ℍ) (z:ℂ) :
   (bI τ).weierstrassP z = ∑' m:ℤ,(row (z-m*τ) - row (m*τ)):=by
 rw [← (cell_sum τ z).tsum_eq,(cell_sum τ z).summable.tsum_prod]
 exact tsum_congr (cell_row τ z)
theorem lattice_rows_summable (τ:ℍ) (z:ℂ) :
   Summable (fun m:ℤ=>row (z-m*τ) - row (m*τ)) :=
 (cell_sum τ z).summable.prod.congr (cell_row τ z)
end ah
end
end
section
noncomputable section
namespace ah
open Complex UpperHalfPlane Real
def ej (q u:ℂ):ℂ:=1/12+H u + ∑' n:ℕ+,
 (H (q^(n:ℕ)*u)+H (q^(n:ℕ)/u) - 2*H (q^(n:ℕ)))
theorem Q_add (a b:ℂ):Q (a+b)=Q a*Q b:=by simp [Q,mul_add,Complex.exp_add]
theorem Q_sub (a b:ℂ):Q (a-b)=Q a/Q b:=by simp [Q,mul_sub,Complex.exp_sub]
theorem Q_nmul (a:ℂ) (n:ℕ):Q ((n:ℂ)*a)=Q a^n:=by
 simp [Q,mul_left_comm scale,Complex.exp_nat_mul]
theorem row_pos {z:ℂ} (h:0<z.im):row z=scale^2*H (Q z):=row_upper ⟨z,h⟩
theorem paired {s z:ℂ} (h₀:0 < z.im) (hs:z.im < s.im) :
   (row (z-s)-row s)+(row (z- -s)-row (-s)) =
     scale^2*(H (Q s*Q z)+H (Q s/Q z)-2*H (Q s)):=by
 have hpos:=lt_trans h₀ hs
 rw [← row_even (z-s),neg_sub,sub_neg_eq_add,row_even s,
   row_pos (show 0<(s-z).im by simpa using hs),
   row_pos (show 0<(z+s).im by simpa using add_pos h₀ hpos),row_pos hpos,Q_sub,Q_add]
 rw [mul_comm (Q z) (Q s)]
 ring
theorem jF (τ:ℍ) {z:ℂ} (h₀:0<z.im) (h₁:z.im<τ.im) :
   ej (Q τ) (Q z)=(bI τ).weierstrassP z / scale^2:=by
 let w:ℤ → ℂ:=fun m=>row (z-m*τ)-row (m*τ)
 have hw:Summable w:=lattice_rows_summable τ z
 have pos:Summable (fun n:ℕ+=>w (n:ℤ)):=hw.comp_injective (fun a b h=>by exact_mod_cast h)
 have neg:Summable (fun n:ℕ+=>w (-(n:ℤ))):=hw.comp_injective (fun a b h=>by exact_mod_cast neg_inj.mp h)
 have hs:(∑' m,w m)=w 0 + ∑' n:ℕ+,(w (n:ℤ)+w (-(n:ℤ))):=by
   rw [tsum_int_eq_zero_add_tsum_pnat hw,pos.tsum_add neg,add_assoc]
 have eval0:w 0=scale^2*(1/12+H (Q z)):=by simp [w,row_zero,row_pos h₀]; ring
 have evalpair (n:ℕ+):w (n:ℤ)+w (-(n:ℤ)) =
     scale^2*(H (Q τ^(n:ℕ)*Q z)+H (Q τ^(n:ℕ)/Q z)-2*H (Q τ^(n:ℕ))):=by
   have hn:(1:ℝ) ≤ (n:ℝ):=by exact_mod_cast n.property
   have hsn:z.im < ((n:ℂ)*(τ:ℂ)).im:=by
     simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero]
     exact h₁.trans_le ((le_mul_of_one_le_left τ.im_pos.le hn))
   simpa [w,Q_nmul] using paired (s:=(n:ℂ)*τ) h₀ hsn
 apply (eq_div_iff (pow_ne_zero _ eB)).mpr
 rw [lattice_rows,← show (∑' m,w m)=_ from rfl,hs,eval0]
 simp_rw [evalpair]
 rw [tsum_mul_left,ej]
 ring
end ah
end
end
section
noncomputable section
namespace ah
open Complex UpperHalfPlane Real Filter
open scoped Topology
theorem not_lattice (τ:ℍ) {z:ℂ} (h₀:0<z.im) (h₁:z.im<τ.im) :
   z ∉ (bI τ).lattice:=by
 intro h
 obtain ⟨a,b,e⟩:=PeriodPair.mem_lattice.mp h
 have E:=congrArg Complex.im e
 simp [bI,Complex.mul_im] at E
 have hapos:(0:ℝ) < a:=pos_of_mul_pos_left (E ▸ h₀) τ.im_pos.le
 have ha:(1:ℝ) ≤ a:=by exact_mod_cast (show (1:ℤ)≤a by exact_mod_cast hapos:_)
 nlinarith [(le_mul_of_one_le_left τ.im_pos.le ha)]
theorem logarithmic_derivative (τ:ℍ) {z:ℂ} (h₀:0<z.im) (h₁:z.im<τ.im) :
   Q z*deriv (ej (Q τ)) (Q z)=(bI τ).derivWeierstrassP z / scale^3:=by
 let u:=Q z
 have hu:u ≠ 0:=exp_ne_zero _
 let v (w:ℂ):=z+(Complex.log (w/u))/scale
 have vu:v u=z:=by simp [v,hu]
 have hd:HasDerivAt v (u⁻¹/scale) u:=by
   have hu1:u/u ∈ slitPlane:=by simp [hu]
   have hdiv:HasDerivAt (fun w:ℂ=>w/u) (1/u) u:=(hasDerivAt_id u).div_const u
   have hlog:=(Complex.hasDerivAt_log hu1).comp (h:=fun w:ℂ=>w/u) u hdiv
   simpa [v,Function.comp_def,hu] using (hlog.div_const scale).const_add z
 have hv:ContinuousAt (fun w=>(v w).im) u:=continuous_im.continuousAt.comp hd.continuousAt
 have hstrip : ∀ᶠ w in 𝓝 u,0 < (v w).im ∧ (v w).im < τ.im :=
   (hv.eventually_mem (Ioo_mem_nhds (by simpa [vu] using h₀) (by simpa [vu] using h₁)))
 have eq:ej (Q τ) =ᶠ[𝓝 u] fun w=>(bI τ).weierstrassP (v w) / scale^2:=by
   filter_upwards [hstrip,eventually_ne_nhds hu] with w hw hw'
   have qv:Q (v w)=w:=by
     change Q (z+Complex.log (w/u) / scale)=w
     rw [Q_add,show Q (Complex.log (w/u)/scale)=w/u by
       rw [Q,← mul_div_assoc,mul_div_cancel_left₀ _ eB,Complex.exp_log (div_ne_zero hw' hu)]]
     change u*(w/u)=w
     field_simp
   simpa only [qv] using jF τ hw.1 hw.2
 have hdiff:=(bI τ).analyticOnNhd_weierstrassP z (not_lattice τ h₀ h₁) |>.differentiableAt.hasDerivAt
 rw [(bI τ).deriv_weierstrassP] at hdiff
 have D:HasDerivAt (ej (Q τ)) (((bI τ).derivWeierstrassP z*(u⁻¹/scale)) / scale^2) u :=
   (((vu ▸ hdiff:HasDerivAt (bI τ).weierstrassP ((bI τ).derivWeierstrassP z) (v u)).comp u hd).div_const _).congr_of_eventuallyEq eq
 change u*deriv (ej (Q τ)) u=_
 rw [D.deriv]
 field_simp [eB]
theorem explicit_equation (τ:ℍ) {z:ℂ} (h₀:0<z.im) (h₁:z.im<τ.im) :
   let u:=Q z
   let x:=ej (Q τ) u
   (u*deriv (ej (Q τ)) u)^2=4*x^3 - ModularForm.E₄ τ*x/12+ModularForm.E₆ τ/216:=by
 dsimp only
 rw [logarithmic_derivative τ h₀ h₁,jF τ h₀ h₁]
 exact lattice_equation τ z (not_lattice τ h₀ h₁)
end ah
end
end
section
noncomputable section
namespace ah
open Complex UpperHalfPlane Real
theorem norm_Q (z:ℂ) : ‖Q z‖ = Real.exp (-(2*π)*z.im):=by
 simp [Q,scale,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
theorem explicit_annulus (τ:ℍ) (u:ℂ) (lower : ‖Q τ‖ < ‖u‖) (upper : ‖u‖ < 1) :
   let x:=ej (Q τ) u
   (u*deriv (ej (Q τ)) u)^2=4*x^3 - ModularForm.E₄ τ*x/12+ModularForm.E₆ τ/216:=by
 have hu:u ≠ 0:=norm_pos_iff.mp ((norm_nonneg _).trans_lt lower)
 let z:=Complex.log u / scale
 have hz:Q z=u:=by
   change Complex.exp (scale*(Complex.log u/scale))=_
   rw [← mul_div_assoc,mul_div_cancel_left₀ _ eB,Complex.exp_log hu]
 have z0:0 < z.im:=by
   have h:Real.exp (-(2*π)*z.im) < Real.exp 0:=by rw [← norm_Q z,hz,Real.exp_zero]; exact upper
   have v:0 < (2*π)*z.im:=by simpa only [neg_mul,neg_lt_zero] using Real.exp_lt_exp.mp h
   exact pos_of_mul_pos_right v (by positivity)
 have z1:z.im < τ.im:=by
   rw [←hz,norm_Q,norm_Q] at lower
   have h:=Real.exp_lt_exp.mp lower
   apply (mul_lt_mul_iff_right₀ (show 0 < 2*π by positivity)).mp
   change -(2*π)*τ.im < -(2*π)*z.im at h
   simpa only [neg_mul,neg_lt_neg_iff] using h
 simpa [hz] using explicit_equation τ z0 z1
end ah
end
end
section
noncomputable section
namespace ah
open Filter Set PowerSeries
open scoped Topology NNReal ENNReal
def aR (F:Ps ℂ) (f:ℂ → ℂ):Prop :=
 ∃ r:ℝ,0 < r ∧ ∀ q:ℂ,q ≠ 0 → ‖q‖ < r →
   HasSum (fun n:ℕ=>F.coeff n*q^n) (f q)
namespace aR
variable {F G:Ps ℂ} {f g:ℂ → ℂ}
theorem constant (c:ℂ):aR (C c) (fun _=>c):=by
 refine ⟨1,one_pos,fun q _ _=> ?_⟩
 convert hasSum_ite_eq (0:ℕ) c using 1
 ext n
 rcases eq_or_ne n 0 with rfl|hn <;> simp [coeff_C, *]
theorem add (hf:aR F f) (hg:aR G g) :
   aR (F+G) (f+g):=by
 obtain ⟨r,hr,h⟩:=hf
 obtain ⟨s,hs,k⟩:=hg
 refine ⟨min r s,lt_min hr hs,fun q hq hqs=> ?_⟩
 simpa [add_mul] using (h q hq (lt_min_iff.mp hqs).1).add (k q hq (lt_min_iff.mp hqs).2)
theorem mul (hf:aR F f) (hg:aR G g) :
   aR (F*G) (f*g):=by
 obtain ⟨r,hr,h⟩:=hf
 obtain ⟨s,hs,k⟩:=hg
 refine ⟨min r s,lt_min hr hs,fun q hq hqs=> ?_⟩
 let a:=fun i:ℕ=>F.coeff i*q^i
 let b:=fun i:ℕ=>G.coeff i*q^i
 have ha:HasSum a (f q):=h q hq (lt_min_iff.mp hqs).1
 have hb:HasSum b (g q):=k q hq (lt_min_iff.mp hqs).2
 have hab:Summable (fun k:ℕ × ℕ=>a k.1*b k.2) :=
   summable_mul_of_summable_norm ha.summable.norm hb.summable.norm
 let c:=fun n:ℕ=> ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,a ij.1*b ij.2
 have hc:HasSum c (f q*g q):=by
   rw [←ha.tsum_eq,←hb.tsum_eq,ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hab]
   exact (summable_sum_mul_antidiagonal_of_summable_mul hab).hasSum
 apply hc.congr_fun
 intro n
 change _=(∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,a ij.1*b ij.2)
 rw [coeff_mul,Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro ij hij
 dsimp [a,b]
 rw [←Finset.HasAntidiagonal.mem_antidiagonal.mp hij,pow_add]
 ring
theorem pow (hf:aR F f) (n:ℕ):aR (F^n) (f^n):=by
 induction n with
 | zero =>
   simp only [pow_zero]
   change aR 1 (fun _:ℂ=>(1:ℂ))
   simpa only [map_one] using constant 1
 | succ n ih=>simpa [pow_succ] using aR.mul ih hf
def dJ (F:Ps ℂ):FormalMultilinearSeries ℂ ℂ ℂ :=
 FormalMultilinearSeries.ofScalars ℂ (fun n=>F.coeff n)
theorem realized (hf:aR F f) :
   HasFPowerSeriesAt (dJ F).sum (dJ F) 0 ∧
     (dJ F).sum =ᶠ[𝓝[≠] 0] f:=by
 obtain ⟨r,hr,h⟩:=hf
 let t:ℝ≥0:=⟨r/2,by positivity⟩
 have ht:0 < t:=by change 0 < r/2; positivity
 have htr:(t:ℝ) < r:=by change r/2<r; linarith
 have hb:(↑t:ℝ≥0∞) ≤ (dJ F).radius:=by
   apply FormalMultilinearSeries.le_radius_of_summable_norm
   have ht' : ((t:ℝ):ℂ) ≠ 0:=by exact_mod_cast ht.ne'
   have ht'' : ‖((t:ℝ):ℂ)‖ < r:=by simpa using htr
   simpa [dJ,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow] using
     (h t ht' ht'').summable.norm
 refine ⟨((dJ F).hasFPowerSeriesOnBall (lt_of_lt_of_le (by exact_mod_cast ht) hb)).hasFPowerSeriesAt,?_⟩
 have hh : ∀ᶠ q in 𝓝[≠] (0:ℂ),‖q‖<r :=
   (continuous_norm.continuousAt (x:=(0:ℂ))).eventually (gt_mem_nhds (by simpa using hr)) |>.filter_mono nhdsWithin_le_nhds
 filter_upwards [hh,self_mem_nhdsWithin] with q hqr hq
 change (∑' n,dJ F n (fun _=>q))=f q
 simpa only [dJ,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using (h q hq hqr).tsum_eq
theorem unique (hf:aR F f) (hg:aR G g) (h:f =ᶠ[𝓝[≠] 0] g):F=G:=by
 obtain ⟨hf',ef⟩:=realized hf
 obtain ⟨hg',eg⟩:=realized hg
 have eh:=(hf'.analyticAt.frequently_eq_iff_eventually_eq hg'.analyticAt).mp
   ((ef.trans (h.trans eg.symm)).frequently)
 have he:=hf'.eq_formalMultilinearSeries_of_eventually hg' eh
 have hc:=FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ he
 exact PowerSeries.ext fun n=>congrFun hc n
open Function UpperHalfPlane
open scoped Manifold
end aR
end ah
end
end
section
noncomputable section
namespace ah
open UpperHalfPlane Complex Real PowerSeries
def tauQ (q:ℂ):ℍ:=ofComplex (log q / scale)
theorem Q_tauQ {q:ℂ} (hn:q ≠ 0) (hs : ‖q‖ < 1):Q (tauQ q)=q:=by
 let z:=Complex.log q / scale
 have ht:Q z=q:=by
   rw [Q,show scale*z=Complex.log q by dsimp [z]; field_simp [eB],Complex.exp_log hn]
 have hz:0 < z.im:=by
   have h:Real.exp (-(2*π)*z.im) < Real.exp 0:=by rw [← norm_Q z,ht,Real.exp_zero]; exact hs
   have v:0 < (2*π)*z.im:=by simpa only [neg_mul,neg_lt_zero] using Real.exp_lt_exp.mp h
   exact pos_of_mul_pos_right v (by positivity)
 change Q (ofComplex z:ℂ)=q
 rw [ofComplex_apply_of_im_pos hz]
 exact ht
theorem qParam_tauQ {q:ℂ} (hn:q ≠ 0) (hs : ‖q‖ < 1) :
   Function.Periodic.qParam 1 (tauQ q)=q:=by
 simpa only [Function.Periodic.qParam,Complex.ofReal_one,div_one,Q,scale] using Q_tauQ hn hs
theorem E4_represents:aR (ac.E4:Ps ℂ) (fun q=>ModularForm.E₄ (tauQ q)):=by
 refine ⟨1,one_pos,fun q hq hs=> ?_⟩
 have h:=ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos one_mem_strictPeriods_SL (tauQ q)
 rw [ac.aU] at h
 simpa only [qParam_tauQ hq hs] using h
theorem E6_represents:aR (ac.E6:Ps ℂ) (fun q=>ModularForm.E₆ (tauQ q)):=by
 refine ⟨1,one_pos,fun q hq hs=> ?_⟩
 have h:=ModularForm.hasSum_qExpansion ModularForm.E₆ one_pos one_mem_strictPeriods_SL (tauQ q)
 rw [ac.bi] at h
 simpa only [qParam_tauQ hq hs] using h
end ah
end
end
section
noncomputable section
namespace ah
open Complex Finset Nat ArithmeticFunction
def cb (a:ℂ) (N:ℕ):ℂ:= ∑ d ∈ N.divisors,(d:ℂ)*a^d
def lamTerm (q a:ℂ) (v:ℕ+ × ℕ+):ℂ :=
 (v.2:ℂ)*a^(v.2:ℕ)*q^((v.1:ℕ)*(v.2:ℕ))
theorem lam_summable {q a:ℂ} (h : ‖q‖*max 1 ‖a‖<1):Summable (lamTerm q a):=by
 let A:=max 1 ‖a‖
 have hA:1≤A:=le_max_left ..
 have hρ : ‖‖q‖*A‖<1:=by rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity:0≤A))]
 have maj:=summable_prod_mul_pow 1 hρ
 apply Summable.of_norm_bounded (g:=fun v:ℕ+ × ℕ+=>(v.2:ℝ)*(‖q‖*A)^((v.1:ℕ)*(v.2:ℕ))) (by simpa using maj)
 intro v
 simp only [lamTerm,norm_mul,Complex.norm_natCast,mul_pow]
 simp only [norm_pow]
 have hpow : ‖a‖^(v.2:ℕ) ≤ A^((v.1:ℕ)*(v.2:ℕ)) :=
   (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans <|
     pow_le_pow_right₀ hA (Nat.le_mul_of_pos_left _ v.1.2)
 calc
   _ ≤ (v.2:ℝ)*A^((v.1:ℕ)*(v.2:ℕ))*‖q‖^((v.1:ℕ)*(v.2:ℕ)):=by gcongr
   _=_:=by ring
theorem geom_pnat {s:ℂ} (hs : ‖s‖<1):H s = ∑' d:ℕ+,(d:ℂ)*s^(d:ℕ):=by
 have h:=hasSum_coe_mul_geometric_of_norm_lt_one hs
 have ht:=tsum_zero_pnat_eq_tsum_nat h.summable
 simpa [H,←h.tsum_eq] using ht.symm
theorem lambert_sums {q a:ℂ} (h : ‖q‖*max 1 ‖a‖<1) :
   Summable (fun m:ℕ+=>H (q^(m:ℕ)*a)) ∧
   Summable (fun N:ℕ+=>cb a N*q^(N:ℕ)) ∧
   (∑' m:ℕ+,H (q^(m:ℕ)*a)) = ∑' N:ℕ+,cb a N*q^(N:ℕ):=by
 have hs:=lam_summable h
 have hq : ‖q‖<1:=lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg q) (le_max_left ..)) h
 have inner (m:ℕ+):H (q^(m:ℕ)*a) = ∑' d:ℕ+,lamTerm q a (m,d):=by
   rw [geom_pnat]
   · apply tsum_congr; intro d; simp [lamTerm,mul_pow,←pow_mul];ring
   · rw [norm_mul,norm_pow]
     apply lt_of_le_of_lt _ h
     gcongr
     exact pow_le_of_le_one (norm_nonneg _) hq.le m.2.ne'
     exact le_max_right _ _
 have sg:Summable (fun i:Σ N:ℕ+,N.val.divisorsAntidiagonal=>lamTerm q a (sigmaAntidiagonalEquivProd i)) :=
   sigmaAntidiagonalEquivProd.summable_iff.mpr hs
 have fiber (N:ℕ+):(∑' v:N.val.divisorsAntidiagonal,lamTerm q a (sigmaAntidiagonalEquivProd ⟨N,v⟩)) =
     cb a N*q^(N:ℕ):=by
   let f (x y:ℕ):=(y:ℂ)*a^y*q^(x*y)
   change (∑' v:N.val.divisorsAntidiagonal,f v.val.1 v.val.2)=_
   rw [tsum_fintype]
   change (∑ v ∈ (N:ℕ).divisorsAntidiagonal.attach,f v.val.1 v.val.2)=_
   rw [(N:ℕ).divisorsAntidiagonal.sum_attach (fun x=>f x.1 x.2),Nat.sum_divisorsAntidiagonal f]
   rw [cb,sum_mul,← Nat.sum_div_divisors N (fun d=>(d:ℂ)*a^d*q^(N:ℕ))]
   apply sum_congr rfl
   intro d hd
   simp only [f,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
 refine ⟨hs.prod.congr (fun m=>(inner m).symm),sg.sigma.congr fiber, ?_⟩
 simp_rw [inner]
 rw [←hs.tsum_prod,← sigmaAntidiagonalEquivProd.tsum_eq,sg.tsum_sigma]
 exact tsum_congr fiber
end ah
end
end
section
noncomputable section
namespace ah
open Complex Finset
theorem correction_complex (u:ℂ) (hu:u ≠ 0) (n:ℕ) :
   bh (Units.mk0 u hu) n=cb u n+cb u⁻¹ n - 2*cb 1 n:=by
 simp [bh,cb,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
 apply sum_congr rfl; intro d hd; ring
theorem tateX_fourier {q u:ℂ} (hu:u ≠ 0) (pu : ‖q‖*max 1 ‖u‖<1)
   (nu : ‖q‖*max 1 ‖u⁻¹‖<1) :
   ej q u=1/12+H u + ∑' n:ℕ+,bh (Units.mk0 u hu) n*q^(n:ℕ):=by
 have hq : ‖q‖<1:=(le_mul_of_one_le_right (norm_nonneg q) (le_max_left ..)).trans_lt pu
 obtain ⟨la,ra,eqA⟩:=lambert_sums pu
 obtain ⟨lb,rb,eqB⟩:=lambert_sums nu
 obtain ⟨lc,rc,eqC⟩:=lambert_sums (a:=1) (q:=q) (by simpa using hq)
 simp only [mul_one] at lc eqC
 rw [ej]
 congr 1
 simp_rw [div_eq_mul_inv (q^_)]
 rw [(la.add lb).tsum_sub (lc.mul_left 2),la.tsum_add lb,tsum_mul_left,eqA,eqB,eqC,
   ←tsum_mul_left,←ra.tsum_add rb,←(ra.add rb).tsum_sub (rc.mul_left 2)]
 apply tsum_congr; intro n
 rw [correction_complex]
 ring
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries Finset
def xCoef (u:ℂ) (n:ℕ):ℂ:= ∑ d ∈ n.divisors,(d:ℂ)*(u^d+u⁻¹^d-2)
def yCoef (u:ℂ) (n:ℕ):ℂ:= ∑ d ∈ n.divisors,(d:ℂ)^2*(u^d-u⁻¹^d)
def xQ (u:ℂ):Ps ℂ:=mk fun n=>if n=0 then 1/12+H u else xCoef u n
def yQ (u:ℂ):Ps ℂ:=mk fun n=>if n=0 then u*(1+u)/(1-u)^3 else yCoef u n
end ah
end
end
section
noncomputable section
namespace ah
open Complex Finset Nat
def bp (k:ℕ) (a:ℂ) (n:ℕ):ℂ:= ∑ d ∈ n.divisors,(d:ℂ)^k*a^d
def term (k:ℕ) (q a:ℂ) (v:ℕ+×ℕ+):ℂ:=(v.2:ℂ)^k*a^(v.2:ℕ)*q^((v.1:ℕ)*(v.2:ℕ))
def weighted (k:ℕ) (q a:ℂ):ℂ:= ∑' v:ℕ+×ℕ+,term k q a v
theorem major (k:ℕ) {q:ℂ} (hq:2*‖q‖<1) :
   Summable (fun v:ℕ+×ℕ+=>(v.2:ℝ)^k*(2*‖q‖)^((v.1:ℕ)*(v.2:ℕ))) :=
 summable_prod_mul_pow k (by rwa [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤2*‖q‖)])
theorem term_bound (k:ℕ) {q a:ℂ} (ha : ‖a‖ ≤ 2) (v:ℕ+×ℕ+) (j:ℕ) (hj:j≤(v.2:ℕ)) :
   ‖(v.2:ℂ)^k*a^j*q^((v.1:ℕ)*(v.2:ℕ))‖ ≤ (v.2:ℝ)^k*(2*‖q‖)^((v.1:ℕ)*(v.2:ℕ)):=by
 simp only [norm_mul,norm_pow,Complex.norm_natCast,mul_pow]
 rw [← mul_assoc]
 gcongr
 exact (pow_le_pow_left₀ (norm_nonneg _) ha _).trans <|
   pow_le_pow_right₀ (by norm_num) (hj.trans (Nat.le_mul_of_pos_left _ v.1.2))
theorem summable_term (k:ℕ) {q a:ℂ} (hq:2*‖q‖<1) (ha : ‖a‖≤2):Summable (term k q a) :=
 Summable.of_norm_bounded (major k hq) (fun v=>term_bound k ha v _ le_rfl)
theorem dp (k:ℕ) {q a:ℂ} (hq:2*‖q‖<1) (ha : ‖a‖≤2) :
   HasSum (fun n:ℕ+=>bp k a n*q^(n:ℕ)) (weighted k q a):=by
 have hs:=summable_term k hq ha
 have sg:Summable (fun i:Σ N:ℕ+,N.val.divisorsAntidiagonal=>term k q a (sigmaAntidiagonalEquivProd i)) :=
   sigmaAntidiagonalEquivProd.summable_iff.mpr hs
 have fiber (N:ℕ+):(∑' v:N.val.divisorsAntidiagonal,term k q a (sigmaAntidiagonalEquivProd ⟨N,v⟩)) =
     bp k a N*q^(N:ℕ):=by
   let f (x y:ℕ):=(y:ℂ)^k*a^y*q^(x*y)
   change (∑' v:N.val.divisorsAntidiagonal,f v.val.1 v.val.2)=_
   rw [tsum_fintype]
   change (∑ v ∈ (N:ℕ).divisorsAntidiagonal.attach,f v.val.1 v.val.2)=_
   rw [(N:ℕ).divisorsAntidiagonal.sum_attach (fun x=>f x.1 x.2),Nat.sum_divisorsAntidiagonal f]
   rw [bp,sum_mul,← Nat.sum_div_divisors N (fun d=>(d:ℂ)^k*a^d*q^(N:ℕ))]
   apply sum_congr rfl; intro d hd
   simp only [f,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
 rw [weighted,← sigmaAntidiagonalEquivProd.tsum_eq,sg.tsum_sigma]
 simp_rw [fiber]
 exact (sg.sigma.congr fiber).hasSum
theorem weighted_deriv {q a:ℂ} (hq:2*‖q‖<1) (ha : ‖a‖<2) (an:a≠0) :
   HasDerivAt (weighted 1 q) (weighted 2 q a / a) a:=by
 let g (v:ℕ+×ℕ+) (z:ℂ):=term 1 q z v
 let dg (v:ℕ+×ℕ+) (z:ℂ):=(v.2:ℂ)^2*z^((v.2:ℕ)-1)*q^((v.1:ℕ)*(v.2:ℕ))
 have hd (v:ℕ+×ℕ+) (z:ℂ):HasDerivAt (g v) (dg v z) z:=by
   have eqd:dg v z=(v.2:ℂ)^1*((v.2:ℂ)*z^((v.2:ℕ)-1))*q^((v.1:ℕ)*(v.2:ℕ)):=by dsimp [dg]; ring
   rw [eqd]
   exact ((hasDerivAt_pow (v.2:ℕ) z).const_mul ((v.2:ℂ)^1)).mul_const _
 have hsum:=hasDerivAt_tsum_of_isPreconnected (t:=Metric.ball (0:ℂ) 2) (g:=g) (g':=dg)
   (major 2 hq) Metric.isOpen_ball (convex_ball _ _).isPreconnected
   (fun v z _=>hd v z) (fun v z h=>term_bound 2 ((show ‖z‖<2 by simpa using h).le) v _ (Nat.sub_le _ _))
   (y₀:=a) (by simpa using ha) (summable_term 1 hq ha.le) (y:=a) (by simpa using ha)
 have ht:(∑' v,dg v a)=weighted 2 q a / a:=by
   rw [weighted,←tsum_div_const]
   apply tsum_congr; intro v
   dsimp [dg,term]
   apply (eq_div_iff an).mpr
   rw [show a^(v.2:ℕ)=a^((v.2:ℕ)-1)*a by rw [←pow_succ]; exact congrArg (fun n:ℕ=>a^n) (Nat.sub_add_cancel (Nat.succ_le_of_lt v.2.2)).symm]
   ring
 rwa [←ht]
end ah
end
end
section
noncomputable section
namespace ah
open Complex Filter Finset
open scoped Topology
theorem near_one {u:ℂ} (h : ‖u-1‖ < 1/4):u ≠ 0 ∧ ‖u‖<2 ∧ ‖u⁻¹‖<2:=by
 have lb:(3:ℝ)/4 < ‖u‖:=by
   have:=norm_sub_norm_le (1:ℂ) u
   rw [norm_one,norm_sub_rev] at this
   linarith
 refine ⟨norm_pos_iff.mp (by linarith), ?_, ?_⟩
 · have:=norm_sub_norm_le u (1:ℂ)
   simp only [norm_one] at this
   linarith
 · rw [norm_inv,←one_div,div_lt_iff₀ (by linarith:0<‖u‖)]
   linarith
theorem coef1 (u:ℂ) (n:ℕ):xCoef u n=bp 1 u n+bp 1 u⁻¹ n - 2*bp 1 1 n:=by
 simp [xCoef,bp,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
 apply sum_congr rfl; intro d hd; ring
theorem coef2 (u:ℂ) (n:ℕ):yCoef u n=bp 2 u n - bp 2 u⁻¹ n:=by
 simp [yCoef,bp,mul_sub,Finset.sum_sub_distrib]
theorem x_nonconstant {q u:ℂ} (hq:2*‖q‖<1) (hu : ‖u-1‖<1/4) :
   HasSum (fun n:ℕ+=>xCoef u n*q^(n:ℕ)) (weighted 1 q u+weighted 1 q u⁻¹-2*weighted 1 q 1):=by
 obtain ⟨_,h,hi⟩:=near_one hu
 simp_rw [coef1,sub_mul,add_mul,mul_assoc]
 exact ((dp 1 hq h.le).add (dp 1 hq hi.le)).sub ((dp 1 (a:=1) hq (by norm_num)).mul_left 2)
theorem x_components {q u:ℂ} (hq:2*‖q‖<1) (hu : ‖u-1‖<1/4) :
   ej q u=1/12+H u+(weighted 1 q u+weighted 1 q u⁻¹ - 2*weighted 1 q 1):=by
 obtain ⟨un,h,hi⟩:=near_one hu
 have bound {z:ℂ} (e : ‖z‖<2) : ‖q‖*max 1 ‖z‖ < 1:=by
   rw [mul_comm]; exact (mul_le_mul_of_nonneg_right (max_le (by norm_num) e.le) (norm_nonneg _)).trans_lt hq
 rw [tateX_fourier un (bound h) (bound hi),←(x_nonconstant hq hu).tsum_eq]
 rfl
theorem y_components {q u:ℂ} (hq:2*‖q‖<1) (hu : ‖u-1‖<1/4) (hne:u ≠ 1) :
   u*deriv (ej q) u=u*(1+u)/(1-u)^3+(weighted 2 q u - weighted 2 q u⁻¹):=by
 obtain ⟨un,ub,uib⟩:=near_one hu
 have hs:(1-u) ≠ 0:=sub_ne_zero.mpr hne.symm
 have hden:HasDerivAt (fun z:ℂ=>(1-z)^2) (-2*(1-u)) u:=by
   have h:=((hasDerivAt_id u).const_sub 1).pow 2
   convert h using 1 <;> first | rfl | (dsimp; ring)
 have hr:HasDerivAt H ((1+u)/(1-u)^3) u:=by
   have h:=(hasDerivAt_id u).div hden (pow_ne_zero _ hs)
   change HasDerivAt (fun t:ℂ=>t/(1-t)^2) _ _
   convert h using 1 <;> first | rfl | (dsimp; field_simp [hs]; ring)
 have hR:=((hasDerivAt_const u (1/12:ℂ)).add hr).add
   (((weighted_deriv hq ub un).add ((weighted_deriv hq uib (inv_ne_zero un)).comp u (hasDerivAt_inv un))).sub_const (2*weighted 1 q 1))
 have heq:ej q =ᶠ[𝓝 u] fun z=>1/12+H z+(weighted 1 q z+weighted 1 q z⁻¹-2*weighted 1 q 1):=by
   have hball:u ∈ Metric.ball (1:ℂ) (1/4):=by simpa [Metric.mem_ball,dist_eq_norm] using hu
   filter_upwards [Metric.isOpen_ball.mem_nhds hball] with z hz
   exact x_components hq (by simpa [Metric.mem_ball,dist_eq_norm] using hz)
 rw [(hR.congr_of_eventuallyEq heq).deriv]
 field_simp
 ring
theorem zero_pnat {f:ℕ → ℂ} {c a:ℂ} (h:HasSum (fun n:ℕ+=>f n) a) (h0:f 0=c):HasSum f (c+a):=by
 have hs:Summable f:=summable_pnat_iff_summable_nat.mp h.summable
 have total:=tsum_zero_pnat_eq_tsum_nat hs
 rw [h0,h.tsum_eq] at total
 rw [total]
 exact hs.hasSum
theorem q_analytic {q u:ℂ} (hq:2*‖q‖<1) (hu : ‖u-1‖<1/4) (hne:u≠1) :
   HasSum (fun n:ℕ=>(xQ u).coeff n*q^n) (ej q u) ∧
   HasSum (fun n:ℕ=>(yQ u).coeff n*q^n) (u*deriv (ej q) u):=by
 constructor
 · rw [x_components hq hu]
   apply zero_pnat _ (by simp [xQ])
   simpa [xQ] using x_nonconstant hq hu
 · rw [y_components hq hu hne]
   obtain ⟨_,h,hi⟩:=near_one hu
   apply zero_pnat _ (by simp [yQ])
   simp only [yQ,PowerSeries.coeff_mk,PNat.ne_zero,if_false,coef2,sub_mul]
   exact (dp 2 hq h.le).sub (dp 2 hq hi.le)
end ah
end
end
section
noncomputable section
namespace ah
open Filter PowerSeries
open scoped Topology
theorem fE (u:ℂ) (hu0:u ≠ 0) (hu1 : ‖u‖ < 1)
   (hx:aR (xQ u) (fun q=>ej q u))
   (hy:aR (yQ u) (fun q=>u*deriv (ej q) u)) :
   (yQ u)^2=4*((xQ u)^3+(C (-1/48:ℂ)*(ac.E4:Ps ℂ))*xQ u +
     C (1/864:ℂ)*(ac.E6:Ps ℂ)):=by
 have hr:=(aR.constant 4).mul (((hx.pow 3).add
     (((aR.constant (-1/48)).mul E4_represents).mul hx)).add
     ((aR.constant (1/864)).mul E6_represents))
 simp only [map_ofNat] at hr
 apply (hy.pow 2).unique hr
 have hu:0 < ‖u‖:=norm_pos_iff.mpr hu0
 filter_upwards [self_mem_nhdsWithin,
   mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) hu)] with q hn hq
 have hqu : ‖q‖ < ‖u‖:=by simpa [Metric.mem_ball] using hq
 have hqt:Q (tauQ q)=q:=Q_tauQ hn (hqu.trans hu1)
 have he:=explicit_annulus (tauQ q) u (by rwa [hqt]) hu1
 dsimp only at he
 rw [hqt] at he
 change (u*deriv (ej q) u)^2=4*((ej q u)^3 +
   ((-1/48)*ModularForm.E₄ (tauQ q))*ej q u+(1/864)*ModularForm.E₆ (tauQ q))
 rw [he]
 ring
theorem fixed_cubic (u:ℂ) (hu : ‖u-1‖ < 1/4) (hu' : ‖u‖ < 1) :
   (yQ u)^2=4*((xQ u)^3+(C (-1/48:ℂ)*(ac.E4:Ps ℂ))*xQ u +
     C (1/864:ℂ)*(ac.E6:Ps ℂ)):=by
 have hn:u ≠ 1:=by intro e; simp [e] at hu'
 apply fE u (near_one hu).1 hu'
 · exact ⟨1/2,by norm_num,fun _ _ hq=>(q_analytic (by linarith) hu hn).1⟩
 · exact ⟨1/2,by norm_num,fun _ _ hq=>(q_analytic (by linarith) hu hn).2⟩
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries Finset
def eG {R:Type*} [CommRing R] (U:Rˣ) (n:ℕ):R :=
 ∑ d ∈ n.divisors,(d:R)^2*((U:R)^d-((U⁻¹:Rˣ):R)^d)
def cO {R:Type*} [CommRing R] (s:R) (U:Rˣ):Ps R :=
 mk fun n=>if n=0 then (U:R)+s*((U:R)-1)^2 else ((U:R)-1)^2*bh U n
def cW {R:Type*} [CommRing R] (U:Rˣ):Ps R :=
 mk fun n=>if n=0 then (U:R)*(1+U) else -((U:R)-1)^3*eG U n
theorem map_clearedX {R S:Type*} [CommRing R] [CommRing S]
   (f:R →+* S) (s:R) (U:Rˣ) :
   map f (cO s U)=cO (f s) (Units.map f.toMonoidHom U):=by
 ext n
 by_cases h:n=0 <;> simp [cO,h,bh,map_ofNat]
theorem map_clearedY {R S:Type*} [CommRing R] [CommRing S]
   (f:R →+* S) (U:Rˣ) :
   map f (cW U)=cW (Units.map f.toMonoidHom U):=by
 ext n
 by_cases h:n=0 <;> simp [cW,h,eG]
theorem clearedX_complex (U:ℂˣ) (h:(U:ℂ) ≠ 1) :
   cO (1/12:ℂ) U=C (((U:ℂ)-1)^2)*xQ U:=by
 ext n
 rw [cO,coeff_mk,coeff_C_mul,xQ,coeff_mk]
 by_cases hn:n=0
 · simp only [hn,if_true,H]
   field_simp [sub_ne_zero.mpr h.symm]
   ring
 · simp [hn,bh,xCoef]
theorem clearedY_complex (U:ℂˣ) (h:(U:ℂ) ≠ 1) :
   cW U = -C (((U:ℂ)-1)^3)*yQ U:=by
 ext n
 simp only [cW,coeff_mk,neg_mul,map_neg,coeff_C_mul,yQ]
 by_cases hn:n=0
 · simp only [hn,if_true]
   field_simp [sub_ne_zero.mpr h.symm]
   ring
 · simp [hn,eG,yCoef]
def fl:(LaurentPolynomial ℂ)ˣ :=
 ⟨LaurentPolynomial.T 1,LaurentPolynomial.T (-1),
  by rw [← LaurentPolynomial.T_add]; norm_num,by rw [← LaurentPolynomial.T_add]; norm_num⟩
theorem eval_variable {R:Type*} [CommRing R] (f:ℂ →+* R) (U:Rˣ) :
   Units.map (LaurentPolynomial.eval₂ f U).toMonoidHom fl=U:=by
 apply Units.ext
 change LaurentPolynomial.eval₂ f U (LaurentPolynomial.T 1)=_
 simp [LaurentPolynomial.eval₂_T]
theorem laurent_unique (P:LaurentPolynomial ℂ)
   (h : ∀ U:ℂˣ,‖(U:ℂ)-1‖ < 1/4 → ‖(U:ℂ)‖ < 1 →
     LaurentPolynomial.eval₂ (RingHom.id ℂ) U P=0):P=0:=by
 obtain ⟨n,F,hF⟩:=LaurentPolynomial.exists_T_pow P
 have hzero:F=0:=by
   apply Polynomial.eq_zero_of_infinite_isRoot
   apply ((Set.Ioo_infinite (by norm_num:(3/4:ℝ) < 1)).image Complex.ofReal_injective.injOn).mono
   rintro z ⟨r,⟨hr0,hr1⟩,rfl⟩
   let U:=Units.mk0 (r:ℂ) (by exact_mod_cast (show r ≠ 0 by linarith))
   have a : ‖(U:ℂ)-1‖ < 1/4:=by
     change ‖(r:ℂ)-1‖ < 1/4
     rw [←Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
     linarith
   have b : ‖(U:ℂ)‖ < 1:=by
     change ‖(r:ℂ)‖ < 1
     simpa [Real.norm_eq_abs,abs_of_pos (by linarith:0<r)] using hr1
   have e:=congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) U) hF
   simpa [Polynomial.IsRoot,LaurentPolynomial.eval₂_toLaurent,Polynomial.eval₂_id,
     map_mul,h U a b,U] using e
 rw [hzero,map_zero] at hF
 have back:=congrArg (· * (LaurentPolynomial.T (-(n:ℤ)):LaurentPolynomial ℂ)) hF
 simpa [LaurentPolynomial.mul_T_assoc] using back.symm
def dG (A B:Ps ℂ):Ps (LaurentPolynomial ℂ) :=
 let lf:=LaurentPolynomial.C (R:=ℂ)
 let K:=cO (lf (1/12)) fl
 let T:=((fl:LaurentPolynomial ℂ)-1)
 cW fl^2 - 4*(K^3+map lf A*C (T^4)*K+map lf B*C (T^6))
theorem eval_residual (A B:Ps ℂ) {S:Type*} [CommRing S] (g:ℂ →+* S) (V:Sˣ) :
     map (LaurentPolynomial.eval₂ g V) (dG A B)=cW V^2 - 4*(cO (g (1/12)) V^3 +
         map g A*C (((V:S)-1)^4)*cO (g (1/12)) V+map g B*C (((V:S)-1)^6)):=by
 have comp (G:Ps ℂ):map (LaurentPolynomial.eval₂ g V) (map LaurentPolynomial.C G)=map g G:=by
   apply PowerSeries.ext
   intro n
   simp only [coeff_map,LaurentPolynomial.eval₂_C]
 have v:LaurentPolynomial.eval₂ g V (fl:LaurentPolynomial ℂ)=(V:S) :=
   congrArg Units.val (eval_variable g V)
 simp only [dG,map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_C,
   map_clearedX,map_clearedY,eval_variable,v,LaurentPolynomial.eval₂_C,comp]
theorem fixed_to_units (A B:Ps ℂ)
   (fixed : ∀ u:ℂ,‖u-1‖ < 1/4 → ‖u‖ < 1 →
     yQ u^2=4*(xQ u^3+A*xQ u+B))
   {R:Type*} [CommRing R] (f:ℂ →+* R) (U:Rˣ) :
   cW U^2=4*(cO (f (1/12)) U^3 +
     map f A*C (((U:R)-1)^4)*cO (f (1/12)) U+map f B*C (((U:R)-1)^6)):=by
 have whole:dG A B=0:=by
   apply PowerSeries.ext
   intro n
   rw [map_zero]
   apply laurent_unique
   intro V hv0 hv1
   have hv:(V:ℂ) ≠ 1:=by intro h; simp [h] at hv1
   have e:=eval_residual A B (RingHom.id ℂ) V
   simp only [RingHom.id_apply,PowerSeries.map_id,
     id_eq,clearedX_complex _ hv,clearedY_complex _ hv,map_pow] at e
   have ee:map (LaurentPolynomial.eval₂ (RingHom.id ℂ) V) (dG A B)=0:=by
     rw [e]
     linear_combination (C ((V:ℂ)-1))^6*fixed V hv0 hv1
   simpa using congrArg (coeff n) ee
 exact sub_eq_zero.mp (by simpa [whole] using (eval_residual A B f U).symm)
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries Finset
variable {R:Type*} [CommRing R]
theorem correction_euler_row (n:ℕ) :
   (aY R:R⟦X⟧)*derivative R (bh (aY R) n) =
     ∑ d ∈ n.divisors,(d:R⟦X⟧)^2 *
       (((aY R:R⟦X⟧)^d)-(((aY R)⁻¹:(R⟦X⟧)ˣ):R⟦X⟧)^d):=by
 let U:=aY R
 have du:derivative R (U:R⟦X⟧)=1:=by simp [U]
 change (U:R⟦X⟧)*derivative R (bh U n)=_
 rw [bh,map_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro d _
 change (U:R⟦X⟧)*derivative R ((d:R⟦X⟧)*((U:R⟦X⟧)^d+(↑U⁻¹:R⟦X⟧)^d-2)) =
   (d:R⟦X⟧)^2*((U:R⟦X⟧)^d-(↑U⁻¹:R⟦X⟧)^d)
 cases d with
 | zero=>simp
 | succ k =>
   have d2:derivative R (2:R⟦X⟧)=0:=(derivative R).map_natCast 2
   simp only [Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,mul_zero,add_zero,
     map_sub,map_add,derivative_pow,derivative_inv,du,mul_one,Nat.succ_sub_one,
     d2,sub_zero]
   simp only [pow_succ _ k]
   linear_combination -(k.succ:R⟦X⟧)^2*(↑U⁻¹:R⟦X⟧)^(k+1)*U.mul_inv
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R:Type*} [CommRing R]
def swapFun (F:Ps (Ps R)):Ps (Ps R) :=
 mk fun n=>mk fun j=>coeff n (coeff j F)
theorem hO (F:Ps (Ps R)) (j n:ℕ) :
   coeff n (coeff j (swapFun F))=coeff j (coeff n F):=by simp [swapFun]
def cG:Ps (Ps R) ≃+* Ps (Ps R) where
 toFun:=swapFun
 invFun:=swapFun
 left_inv F:=by ext j n; simp only [hO]
 right_inv F:=by ext j n; simp only [hO]
 map_add' F G:=by ext j n; simp only [hO,map_add]
 map_mul' F G:=by
   ext j n
   simp only [hO,coeff_mul,map_sum]
   rw [Finset.sum_comm]
@[simp] theorem bt (F:Ps (Ps R)) (j n:ℕ) :
   coeff n (coeff j (cG F))=coeff j (coeff n F):=hO F j n
def eE (F:Ps (Ps R)):Ps (Ps R) :=
 mk fun j=>derivative R (coeff j F)
theorem swap_innerDerivative (F:Ps (Ps R)) :
   cG (eE F)=derivative (Ps R) (cG F):=by
 ext j n
 have hc:(j:Ps R)+1=C ((j:R)+1):=by simp
 rw [bt,eE,coeff_mk,coeff_derivative,coeff_derivative,hc,
   coeff_mul_C,bt]
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R:Type*} [CommRing R]
@[simp] theorem swap_regularRows (s:R) :
   cG (mk (bL s))=bw s:=by ext j n; simp
@[simp] theorem swap_X:cG (X:Ps (Ps R))=C (X:Ps R):=by
 ext j n
 rw [bt,coeff_X,coeff_C]
 by_cases hn:n=1 <;> by_cases hj:j=0 <;> simp [hn,hj,coeff_one,coeff_X]
@[simp] theorem swap_C (F:Ps R) :
   cG (C F)=PowerSeries.map (C:R →+* Ps R) F:=by
 ext j n
 rw [bt,coeff_C,coeff_map,coeff_C]
 by_cases hn:n=0 <;> simp [hn]
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R:Type*} [CommRing R]
theorem clearedX_row (s:R) (n:ℕ) :
   coeff n (cO (C s) (aY R))=bL s n:=by
 by_cases h:n=0 <;> simp [cO,bL,h]
theorem swap_clearedX (s:R) :
   cG (cO (C s) (aY R))=bw s:=by
 ext j n
 rw [bt,clearedX_row,cl]
theorem clearedY_row (s:R) (n:ℕ) :
   coeff n (cW (aY R)) =
     (1+X)*(2*bL s n - X*derivative R (bL s n)):=by
 by_cases h:n=0
 · simp [h,cW,bL,Derivation.leibniz,smul_eq_mul]
   ring
 · have he:=correction_euler_row (R:=R) n
   change (aY R:R⟦X⟧)*_=eG _ _ at he
   rw [gi] at he
   simp only [cW,coeff_mk,if_neg h,gi,add_sub_cancel_left,
     bL,Derivation.leibniz,smul_eq_mul,derivative_pow,derivative_X]
   linear_combination -X^3*he.symm
theorem swap_C_variable :
   cG (C (X:R⟦X⟧))=X:=by
 rw [swap_C,PowerSeries.map_X]
theorem swap_map_C (F:Ps R) :
   cG (map C F)=C F:=by
 ext j n
 simp only [bt,coeff_map,coeff_C]
 split_ifs <;> simp_all
theorem swap_clearedY (s:R) :
   cG (cW (aY R)) =
     (1+X)*(2*bw s-X*derivative (R⟦X⟧) (bw s)):=by
 let F:=cO (C s) (aY R)
 have y:cW (aY R) =
     (1+C X)*(2*F - C X*eE F):=by
   apply PowerSeries.ext
   intro n
   rw [clearedY_row s]
   rw [←map_one (C:R⟦X⟧ →+* (R⟦X⟧)⟦X⟧),←map_add,
     ←map_ofNat (C:R⟦X⟧ →+* (R⟦X⟧)⟦X⟧) 2,coeff_C_mul,map_sub,
     coeff_C_mul,coeff_C_mul,eE,coeff_mk]
   rw [show coeff n F=bL s n from clearedX_row s n]
 rw [y]
 simp only [map_mul,map_add,map_one,map_sub,map_ofNat,swap_C_variable,swap_innerDerivative,
   F,swap_clearedX]
theorem fixed_to_regular (A B:Ps ℂ)
   (fixed : ∀ u:ℂ,‖u-1‖ < 1/4 → ‖u‖ < 1 →
     yQ u^2=4*(xQ u^3+A*xQ u+B)) :
   bu A B (bw (1/12:ℂ)):=by
 have h:=congrArg (cG (R:=ℂ)) (fixed_to_units A B fixed C (aY ℂ))
 simpa only [gi,add_sub_cancel_left,map_mul,map_add,map_pow,map_ofNat,
   swap_clearedY (1/12:ℂ),swap_clearedX,swap_map_C,swap_C_variable,bu] using h
end ah
end
end
section
noncomputable section
namespace ah
theorem actual_tate_equation:cx:=by
 unfold cx
 apply fixed_to_regular
 intro u hu hn
 simpa only [neg_div] using fixed_cubic u hu hn
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
theorem actual_reduced_ghosts {p:ℕ} [Fact p.Prime] (hp:5 ≤ p) :
   ∃ J:Ps (Zm (p^2)),bY hp 1=1+(p:Ps (Zm (p^2)))*J ∧
     bY hp 2=expand p (Fact.out:p.Prime).ne_zero (bY hp 1) :=
 eI actual_tate_equation hp
end ah
end
end
section
noncomputable section
namespace ah
open PowerSeries
variable {R:Type*} [CommRing R]
def cC:Ps R :=
 X*PowerSeries.map (Nat.castRingHom R) catalanSeries
theorem catalanParameter_eq :
   (cC (R:=R))=cC^2+X:=by
 have h:=congrArg (PowerSeries.map (Nat.castRingHom R)) catalanSeries_sq_mul_X_add_one
 simp only [map_add,map_pow,map_mul,map_X,map_one] at h
 unfold cC
 linear_combination -X*h
def eD:Ps R:=derivative R cC
theorem central_coeff (j:ℕ):coeff j (eD (R:=R))=(j.centralBinom:R):=by
 rw [eD,coeff_derivative,cC,coeff_succ_X_mul,coeff_map,catalanSeries_coeff]
 have e:catalan j*(j+1)=j.centralBinom:=by
   rw [catalan_eq_centralBinom_div,Nat.div_mul_cancel (Nat.succ_dvd_centralBinom j)]
 simpa using congrArg (Nat.castRingHom R) e
theorem central_series_square :
   (eD (R:=R))^2*(1-4*X)=1:=by
 let T:Ps R:=cC
 have h:T=T^2+X:=catalanParameter_eq
 have d:=congrArg (derivative R) h
 rw [map_add,derivative_pow,derivative_X] at d
 norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one] at d
 have f:eD*(1-2*T)=1:=by
   change derivative R T*_=1
   linear_combination d
 have sq:(1-2*T)^2=1-4*X:=by linear_combination -4*h
 rw [←sq,←mul_pow,f,one_pow]
theorem cm_series (h2:IsUnit (2:R)) (c t:R) (ht:4*t = -c) :
   expand 6 (by decide) (rescale t eD)=aD h2 0 c:=by
 apply (bj _ _ _ _).2
 constructor
 · rw [constantCoeff_expand,←coeff_zero_eq_constantCoeff_apply,coeff_rescale,central_coeff]
   simp
 · have z:=congrArg (fun F:Ps R=>expand 6 (by decide) (rescale t F)) central_series_square
   simp only [map_pow,map_mul,map_sub,map_one,map_ofNat,rescale_X,expand_X,expand_C] at z
   have ch:(4:Ps R)*C t = -C c:=by
     rw [←map_ofNat (C:R →+* Ps R) 4,←map_mul,ht,map_neg]
   simpa only [bB,map_zero,zero_mul,add_zero,←mul_assoc (4:Ps R),ch,
     neg_mul,sub_neg_eq_add] using z
theorem cm_short_coefficient (h2:IsUnit (2:R)) (c t:R) (ht:4*t = -c) (j:ℕ) :
   coeff (6*j) (aD h2 0 c)=t^j*(j.centralBinom:R):=by
 rw [←cm_series h2 c t ht,coeff_expand_mul,coeff_rescale,central_coeff]
theorem eW {p:ℕ} [Fact p.Prime] (hp:7 ≤ p)
   (h2:IsUnit (2:Zm (p^2))) (c:Zm (p^2)) (j:ℕ) :
   coeff (6*j) (aD h2 0 c) =
     (-c*(4:Zm (p^2))⁻¹)^j*(j.centralBinom:Zm (p^2)):=by
 have h4:IsUnit (4:Zm (p^2)):=by
   exact (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=4) (Fact.out:p.Prime)
     (by decide:0<2)).2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
 apply cm_short_coefficient
 rw [mul_left_comm,ZMod.mul_inv_of_unit _ h4,mul_one]
end ah
end
end
section
namespace ao
open Finset
def harmonic (R:Type*) [CommRing R] [Inv R] (n:ℕ):R :=
 ∑ i ∈ range n,((i+1:ℕ):R)⁻¹
@[simp] theorem harmonic_zero (R:Type*) [CommRing R] [Inv R]:harmonic R 0=0:=by
 simp [harmonic]
theorem harmonic_succ (R:Type*) [CommRing R] [Inv R] (n:ℕ) :
   harmonic R (n+1)=harmonic R n+((n+1:ℕ):R)⁻¹:=by
 rw [harmonic,harmonic,sum_range_succ]
end ao
end
section
namespace ao
open Finset aX
def ba (p:ℕ) (x:(Zm (p^2))):(Zm (p^2)):=1+p*x
theorem linear_mul (p:ℕ) (x y:(Zm (p^2))) :
   ba p x*ba p y=ba p (x+y):=by
 have nil:(p:(Zm (p^2)))^2=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
 unfold ba
 linear_combination x*y*nil
theorem linear_power (p:ℕ) (x:(Zm (p^2))) (n:ℕ) :
   (ba p x)^n=ba p ((n:(Zm (p^2)))*x):=by
 induction n with
 | zero=>simp [ba]
 | succ n ih =>
   rw [pow_succ (ba p x) n,ih,linear_mul,Nat.cast_succ,add_mul,one_mul]
theorem linear_one_of_red {p:ℕ} [Fact p.Prime] {x:(Zm (p^2))} (hx:red p x=0) :
   ba p x=1:=by
 obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective x
 rw [map_natCast,ZMod.natCast_eq_zero_iff] at hx
 obtain ⟨a,rfl⟩:=hx
 have nil:(p:(Zm (p^2)))^2=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
 simp [ba,Nat.cast_mul,←mul_assoc,←sq,nil]
theorem iV {p:ℕ} [Fact p.Prime] (n:ℕ) (hpos:0<n) (hlt:n<p) :
   red p ((n:(Zm (p^2)))⁻¹)=(n:Zm p)⁻¹:=by
 have hd:=Nat.not_dvd_of_pos_of_lt hpos hlt
 have hu:=(ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out:p.Prime) (by decide:0<2)).mpr hd
 have he:=congrArg (red p) (ZMod.mul_inv_of_unit (n:(Zm (p^2))) hu)
 rw [map_mul,map_natCast,map_one] at he
 apply eq_inv_of_mul_eq_one_left
 rwa [mul_comm]
theorem fo {p:ℕ} [Fact p.Prime] (n:ℕ) (hn:n<p) :
   red p (harmonic ((Zm (p^2))) n)=harmonic (Zm p) n:=by
 rw [harmonic,harmonic,map_sum]
 apply sum_congr rfl
 intro i hi
 exact iV (i+1) (by omega) (by have:=mem_range.mp hi; omega)
theorem fermat_two_lift {p:ℕ} [Fact p.Prime] (hp:2<p) :
   (2:(Zm (p^2)))^(p-1)=ba p (((2^(p-1)-1)/p:ℕ):(Zm (p^2))):=by
 have nz:(2:Zm p) ≠ 0 :=
   fun h=>Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff 2 p).mp h)
 have one:1 ≤ 2^(p-1):=Nat.one_le_pow _ _ (by decide)
 have hd:p ∣ 2^(p-1)-1:=by
   apply (ZMod.natCast_eq_zero_iff _ p).mp
   rw [Nat.cast_sub one,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,ZMod.pow_card_sub_one_eq_one nz,sub_self]
 have eq:=Nat.mul_div_cancel' hd
 have hs:2^(p-1)=1+p*((2^(p-1)-1)/p):=by omega
 simpa only [ba,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
   congrArg (Nat.cast:ℕ → (Zm (p^2))) hs
theorem combined_trace_zero {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1)
   (harm:harmonic (Zm p) (2*l)-harmonic (Zm p) l =
       2*(((2^(p-1)-1)/p:ℕ):Zm p)) :
   red p (((3*l:ℕ):(Zm (p^2)))*harmonic ((Zm (p^2))) (3*l)-(l:(Zm (p^2)))*harmonic ((Zm (p^2))) l -
       ((2*l:ℕ):(Zm (p^2)))*harmonic ((Zm (p^2))) (2*l) +
       ((4*l:ℕ):(Zm (p^2)))*(((2^(p-1)-1)/p:ℕ):(Zm (p^2))) +
       ((p-1:ℕ):(Zm (p^2)))*(-((2:(Zm (p^2)))⁻¹)*(harmonic ((Zm (p^2))) (3*l)-harmonic ((Zm (p^2))) l)))=0:=by
 have hp:=(Fact.out:p.Prime).one_lt
 have hl:6*(l:Zm p) = -1:=by
   have e:=congrArg (Nat.cast:ℕ → Zm p) sp
   push_cast at e
   rw [ZMod.natCast_self] at e
   linear_combination -e
 have nz₂:(2:Zm p) ≠ 0:=fun h=>Nat.not_dvd_of_pos_of_lt
   (by decide) (show 2<p by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
 have r2:red p ((2:(Zm (p^2)))⁻¹)=(2:Zm p)⁻¹:=by
   simpa using iV (p:=p) 2 (by decide) (by omega)
 simp only [map_add,map_sub,map_neg,map_mul,map_natCast,fo _ (show 3*l<p by omega),
   fo _ (show 2*l<p by omega),fo _ (show l<p by omega),
   r2,Nat.cast_mul,Nat.cast_ofNat,map_ofNat,map_one,
   Nat.cast_sub (show 1≤p by omega),Nat.cast_one,ZMod.natCast_self,zero_sub]
 field_simp
 linear_combination (-4*(l:Zm p))*harm+(harmonic (Zm p) (3*l)-harmonic (Zm p) l)*hl
theorem first_order_normalize {p:ℕ} [Fact p.Prime] (H B h t u v w:(Zm (p^2)))
   (hg:H=h^2*ba p u) (hb:B=t*h*ba p w)
   (ht:t^(p-1)=ba p v) (hr:red p (u+v+((p-1:ℕ):(Zm (p^2)))*w)=0) :
   H*B^(p-1)=h^(p+1):=by
 have hp:=(Fact.out:p.Prime).one_lt
 rw [hg,hb,mul_pow,mul_pow,ht,linear_power]
 calc
   _=(h^2*h^(p-1))*((ba p u*ba p v)*ba p (((p-1:ℕ):(Zm (p^2)))*w)):=by ring
   _=_:=by rw [linear_mul,linear_mul,linear_one_of_red hr,mul_one,←pow_add,show 2+(p-1)=p+1 by omega]
theorem jq {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1)
   (H B h:(Zm (p^2)))
   (hg:H=h^2*ba p (((2*l:ℕ):(Zm (p^2)))*(harmonic ((Zm (p^2))) (2*l)-harmonic ((Zm (p^2))) l)))
   (hb:B=(-4:(Zm (p^2)))^l*h*ba p (-((2:(Zm (p^2)))⁻¹)*(harmonic ((Zm (p^2))) (2*l)-harmonic ((Zm (p^2))) l)))
   (harm:harmonic (Zm p) (2*l)-harmonic (Zm p) l =
       2*(((2^(p-1)-1)/p:ℕ):Zm p)) :
   H*B^(p-1)=h^(p+1):=by
 have hp:=(Fact.out:p.Prime).one_lt
 have even:Even (p-1):=⟨3*l,by omega⟩
 have ex:((-4:(Zm (p^2)))^l)^(p-1)=ba p (((2*l:ℕ):(Zm (p^2)))*(((2^(p-1)-1)/p:ℕ):(Zm (p^2)))):=by
   rw [←pow_mul,Nat.mul_comm l (p-1),pow_mul,even.neg_pow,show (4:(Zm (p^2)))=2^2 by norm_num,←pow_mul,←pow_mul,
     show 2*((p-1)*l)=(p-1)*(2*l) by ring,pow_mul,fermat_two_lift (by omega),linear_power]
 apply first_order_normalize _ _ _ _ _ _ _ hg hb ex
 have hl:6*(l:Zm p) = -1:=by
   have e:=congrArg (Nat.cast:ℕ → Zm p) sp
   push_cast at e
   rw [ZMod.natCast_self] at e
   linear_combination -e
 have nz₂:(2:Zm p) ≠ 0:=fun h=>Nat.not_dvd_of_pos_of_lt
   (by decide) (show 2<p by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
 have r2:red p ((2:(Zm (p^2)))⁻¹)=(2:Zm p)⁻¹:=by
   simpa using iV (p:=p) 2 (by decide) (by omega)
 simp only [map_add,map_sub,map_neg,map_mul,map_natCast,fo _ (show 2*l<p by omega),
   fo _ (show l<p by omega),r2,Nat.cast_mul,Nat.cast_ofNat,map_ofNat,map_one,
   Nat.cast_sub (show 1≤p by omega),Nat.cast_one,ZMod.natCast_self,zero_sub,harm]
 field_simp
 linear_combination (((2^(p-1)-1)/p:ℕ):Zm p)*hl
end ao
end
section
namespace Babbage
open Finset
theorem carry {p:ℕ} (hp:p.Prime) (n j:ℕ) (hj : ¬p ∣ j) :
   p ∣ (n*p).choose j:=by
 let:Fact p.Prime:=⟨hp⟩
 have h:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n*p) (k:=j)
 have hn:0 < j%p:=Nat.pos_of_ne_zero (fun h=>hj (Nat.dvd_of_mod_eq_zero h))
 apply Nat.modEq_zero_iff_dvd.mp
 simpa only [Nat.mul_mod_left,Nat.choose_eq_zero_of_lt hn,zero_mul] using h
theorem choose_mul {p:ℕ} (hp:p.Prime) (n k:ℕ) :
   (n*p).choose (k*p) ≡ n.choose k [MOD p^2]:=by
 induction n generalizing k with
 | zero =>
   rcases k with _|k
   · simp [Nat.ModEq]
   · simp [Nat.ModEq,Nat.choose_eq_zero_of_lt (Nat.mul_pos (Nat.succ_pos k) hp.pos)]
 | succ n ih =>
   rcases k with _|k
   · simp [Nat.ModEq]
   let m:=(k+1)*p
   have pm:p ≤ m:=by dsimp [m]; rw [Nat.succ_mul]; omega
   have mp:p ∣ m:=dvd_mul_left p (k+1)
   have subp:m-p=k*p:=by dsimp [m]; rw [Nat.succ_mul,Nat.add_sub_cancel]
   have terms (j:ℕ) (hj:j ∈ range (m+1)) :
       p.choose j*(n*p).choose (m-j) ≡
         (if j=0 then (n*p).choose m else 0) +
         (if j=p then (n*p).choose (k*p) else 0) [MOD p^2]:=by
     by_cases zero:j=0
     · subst j
       simp [Nat.ModEq,hp.ne_zero.symm]
     by_cases equal:j=p
     · subst j
       simp [Nat.ModEq,hp.ne_zero,subp]
     simp only [if_neg zero,if_neg equal,add_zero]
     by_cases small:j<p
     · have nondiv : ¬p ∣ m-j:=by
         intro h
         have jle:j ≤ m:=by simpa only [mem_range,Nat.lt_succ_iff] using hj
         have hjp:p ∣ m - (m-j):=Nat.dvd_sub mp h
         rw [Nat.sub_sub_self jle] at hjp
         exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero zero) small hjp
       apply Nat.modEq_zero_iff_dvd.mpr
       rw [pow_two]
       exact Nat.mul_dvd_mul (hp.dvd_choose_self zero small) (carry hp n (m-j) nondiv)
     · simp [Nat.ModEq,Nat.choose_eq_zero_of_lt (by omega:p<j)]
   change ((n+1)*p).choose m ≡ (n+1).choose (k+1) [MOD p^2]
   rw [Nat.succ_mul,Nat.add_comm (n*p) p,Nat.add_choose_eq,
     Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
   apply (Nat.ModEq.sum terms).trans
   rw [sum_add_distrib]
   simp only [sum_ite_eq',mem_range,Nat.lt_succ_iff,Nat.zero_le,pm,if_true]
   rw [Nat.choose_succ_succ]
   exact (ih (k+1)).add (ih k) |>.trans (by rw [Nat.add_comm])
theorem middle {p:ℕ} (hp:p.Prime) (u:ℕ) :
   (2*u*p).choose (u*p) ≡ (2*u).choose u [MOD p^2] :=
 choose_mul hp (2*u) u
theorem middle_zmod {p:ℕ} (hp:p.Prime) (u:ℕ) :
   ((2*u*p).choose (u*p):Zm (p^2))=((2*u).choose u:Zm (p^2)) :=
 (ZMod.natCast_eq_natCast_iff _ _ _).2 (middle hp u)
end Babbage
end
section
namespace ao
theorem jp {A B a b:ℕ} (hBA:B ≤ A) (hba:b ≤ a) :
   (A+a).choose (B+b)*(B+1).ascFactorial b*((A-B)+1).ascFactorial (a-b) =
     A.choose B*(A+1).ascFactorial a:=by
 apply Nat.eq_of_mul_eq_mul_right
   (Nat.mul_pos (Nat.factorial_pos B) (Nat.factorial_pos (A-B)))
 calc
   _=(A+a).choose (B+b)*(B.factorial*(B+1).ascFactorial b) *
       ((A-B).factorial*((A-B)+1).ascFactorial (a-b)):=by ac_rfl
   _=(A+a).factorial:=by
     rw [Nat.factorial_mul_ascFactorial,Nat.factorial_mul_ascFactorial,
       show A-B+(a-b)=(A+a)-(B+b) by omega,
       Nat.choose_mul_factorial_mul_factorial (show B+b ≤ A+a by omega)]
   _=(A.choose B*B.factorial*(A-B).factorial)*(A+1).ascFactorial a:=by
     rw [Nat.choose_mul_factorial_mul_factorial hBA,Nat.factorial_mul_ascFactorial]
   _=_:=by ac_rfl
end ao
end
section
namespace ao
theorem p2_zero (p:ℕ):(p:Zm (p^2))^2=0:=by
 rw [←Nat.cast_pow,ZMod.natCast_self]
theorem fs (p:ℕ) (s t:Zm (p^2)) :
   (1+(p:Zm (p^2))*s)*(1+(p:Zm (p^2))*t)=1+(p:Zm (p^2))*(s+t):=by
 linear_combination (s*t)*p2_zero p
theorem gf {p k:ℕ} (hp:p.Prime) (d:ℕ) (hk:k<p) :
   (((d*p+1).ascFactorial k:ℕ):Zm (p^2)) =
   (k.factorial:Zm (p^2))*(1+(p:Zm (p^2))*((d:Zm (p^2))*harmonic (Zm (p^2)) k)):=by
 induction k with
 | zero=>simp
 | succ k ih =>
   have unit:IsUnit ((k+1:ℕ):Zm (p^2)) :=
     (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide:0<2)).2 <|
       Nat.not_dvd_of_pos_of_lt (by omega) hk
   have inv:=ZMod.mul_inv_of_unit _ unit
   have factor:((d*p+1+k:ℕ):Zm (p^2)) =
       ((k+1:ℕ):Zm (p^2))*(1+(p:Zm (p^2))*((d:Zm (p^2))*((k+1:ℕ):Zm (p^2))⁻¹)):=by
     calc
       _=((k+1:ℕ):Zm (p^2))+(p:Zm (p^2))*d*(((k+1:ℕ):Zm (p^2))*((k+1:ℕ):Zm (p^2))⁻¹):=by
         rw [inv,mul_one]
         push_cast
         ring
       _=_:=by ring
   rw [Nat.ascFactorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,
     factor,ih (by omega),harmonic_succ]
   rw [mul_mul_mul_comm,fs]
   ring
theorem factorial_unit {p n:ℕ} (hp:p.Prime) (hn:n < p) :
   IsUnit (n.factorial:Zm (p^2)) :=
 (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide:0<2)).2
   (fun d=>(Nat.not_le.mpr hn) (hp.dvd_factorial.mp d))
theorem granville_one_digit {p a b:ℕ} (hp:p.Prime) (hba:b ≤ a) (ha:a < p) :
   (((a*p+a).choose (b*p+b):ℕ):Zm (p^2))=(a.choose b:Zm (p^2))^2 *
     (1+(p:Zm (p^2))*((a:Zm (p^2))*harmonic (Zm (p^2)) a-
       (b:Zm (p^2))*harmonic (Zm (p^2)) b-
       ((a-b:ℕ):Zm (p^2))*harmonic (Zm (p^2)) (a-b))):=by
 let X:Zm (p^2):=(a*p+a).choose (b*p+b)
 let B:Zm (p^2):=a.choose b
 let u:Zm (p^2):=(a:Zm (p^2))*harmonic (Zm (p^2)) a
 let v:Zm (p^2):=(b:Zm (p^2))*harmonic (Zm (p^2)) b
 let w:Zm (p^2):=((a-b:ℕ):Zm (p^2))*harmonic (Zm (p^2)) (a-b)
 let P:Zm (p^2):=p
 let f:Zm (p^2):=b.factorial
 let g:Zm (p^2):=(a-b).factorial
 have split:=jp (Nat.mul_le_mul_right p hba) hba
 rw [←Nat.sub_mul] at split
 have strip:=congrArg (fun n:ℕ=>(n:Zm (p^2))) split
 simp only [Nat.cast_mul] at strip
 rw [gf hp b (by omega),gf hp (a-b) (by omega),
   gf hp a ha] at strip
 have bb:=(ZMod.natCast_eq_natCast_iff _ _ _).2 (Babbage.choose_mul hp a b)
 change ((a*p).choose (b*p):Zm (p^2))=B at bb
 have af:(a.factorial:Zm (p^2))=B*f*g:=by
   simpa only [Nat.cast_mul,B,f,g] using congrArg (fun n:ℕ=>(n:Zm (p^2)))
     (Nat.choose_mul_factorial_mul_factorial hba).symm
 rw [bb,af] at strip
 change X*(f*(1+P*v))*(g*(1+P*w))=B*((B*f*g)*(1+P*u)) at strip
 have reduced:X*(1+P*(v+w))=B^2*(1+P*u):=by
   apply ((factorial_unit hp (by omega:b<p)).mul (factorial_unit hp (by omega:a-b<p))).mul_right_cancel
   change X*(1+P*(v+w))*(f*g)=B^2*(1+P*u)*(f*g)
   rw [←fs p v w]
   linear_combination strip
 change X=B^2*(1+P*(u-v-w))
 calc
   _=X*((1+P*(v+w))*(1+P*(-(v+w)))):=by rw [fs]; ring
   _=_:=by rw [←mul_assoc,reduced,mul_assoc,fs]; ring
end ao
end
section
namespace ao
open Finset
theorem paired {R:Type*} [AddCommMonoid R] (n:ℕ) (f:ℕ → R) :
   ∑ i ∈ range (2*n),f i = ∑ i ∈ range n,(f (2*i)+f (2*i+1)):=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
   abel
variable {p l:ℕ} [Fact p.Prime]
theorem eS (hp:2 < p):(2:(Zm p)) ≠ 0:=by
 change ((2:ℕ):(Zm p)) ≠ 0
 exact fun h=>Nat.not_dvd_of_pos_of_lt (by decide) hp ((ZMod.natCast_eq_zero_iff _ _).1 h)
theorem eq_sum (n k:ℕ):harmonic (Zm p) (n+k)=harmonic (Zm p) n +
   ∑ i ∈ range k,((n+i+1:ℕ):(Zm p))⁻¹:=by
 simp only [harmonic,sum_range_add]
theorem even_sum (hp:2 < p) (r:ℕ) :
   2*(∑ i ∈ range r,((2*i+2:ℕ):(Zm p))⁻¹)=harmonic (Zm p) r:=by
 rw [mul_sum,harmonic]
 apply sum_congr rfl
 intro i _
 rw [show 2*i+2=2*(i+1) by omega,Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev]
 field_simp [eS hp]
theorem odd_sum (sp:p=6*l+1) (r:ℕ) (hr:r ≤ 3*l) :
   2*(∑ i ∈ range r,((2*i+1:ℕ):(Zm p))⁻¹)=harmonic (Zm p) (3*l-r) - harmonic (Zm p) (3*l):=by
 have hp:=(Fact.out:p.Prime).one_lt
 have H:=eq_sum (p:=p) (3*l-r) r
 rw [Nat.sub_add_cancel hr] at H
 rw [H,show ∀ a b:(Zm p),a - (a+b) = -b by intros; abel,←sum_neg_distrib,mul_sum]
 rw [←sum_range_reflect (fun i=> -(((3*l-r+i+1:ℕ):(Zm p))⁻¹)) r]
 apply sum_congr rfl
 intro i hi
 have hi':=mem_range.mp hi
 have he:(2*i+1:ℕ)+ 2*(3*l-r+(r-1-i)+1)=p:=by omega
 have c:=congrArg (fun z:ℕ=>(z:(Zm p))) he
 simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] at c
 have inv:((2*i+1:ℕ):(Zm p)) = -((2:(Zm p))*((3*l-r+(r-1-i)+1:ℕ):(Zm p))):=by
   push_cast
   linear_combination c
 rw [inv,inv_neg,mul_inv_rev]
 field_simp [eS (by omega:2 < p)]
theorem io (sp:p=6*l+1) :
   harmonic (Zm p) l - harmonic (Zm p) (2*l)=harmonic (Zm p) (3*l):=by
 have hp:=(Fact.out:p.Prime).one_lt
 have o:=odd_sum sp l (by omega)
 rw [show 3*l-l=2*l by omega] at o
 have e:=even_sum (p:=p) (by omega) l
 have z:harmonic (Zm p) (2*l) =
     (∑ i ∈ range l,((2*i+1:ℕ):(Zm p))⁻¹) + ∑ i ∈ range l,((2*i+2:ℕ):(Zm p))⁻¹:=by
   rw [harmonic,paired,sum_add_distrib]
 linear_combination -o - e - 2*z
theorem dN (j:ℕ) (hj:j < p) :
   ((p-1).choose j:(Zm p))=(-1:(Zm p))^j:=by
 have prime:=(Fact.out:p.Prime)
 induction j with
 | zero=>simp
 | succ j ih =>
   have h:=Nat.choose_succ_succ' (p-1) j
   rw [Nat.sub_add_cancel prime.pos] at h
   have c:=congrArg (fun z:ℕ=>(z:(Zm p))) h
   rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).2 (prime.dvd_choose_self (by omega) hj),
     ih (by omega)] at c
   rw [pow_succ]
   linear_combination -c
theorem divided_choose (i:ℕ) (hi:i < p-1) :
   ((p.choose (i+1)/p:ℕ):(Zm p))=(-1:(Zm p))^i*((i+1:ℕ):(Zm p))⁻¹:=by
 have prime:=(Fact.out:p.Prime)
 have div:=Nat.div_mul_cancel (prime.dvd_choose_self (by omega) (by omega:i+1 < p))
 have e:=Nat.add_one_mul_choose_eq (p-1) i
 rw [Nat.sub_add_cancel prime.pos] at e
 have h:(p.choose (i+1)/p)*(i+1)=(p-1).choose i:=by
   apply Nat.eq_of_mul_eq_mul_left prime.pos
   calc
     _=(p.choose (i+1)/p*p)*(i+1):=by ring
     _=_:=by rw [div,←e]
 have nz:((i+1:ℕ):(Zm p)) ≠ 0 :=
   fun h=>Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
 apply (eq_mul_inv_iff_mul_eq₀ nz).2
 rw [←Nat.cast_mul,h,dN i (by omega)]
theorem fermat_quotient_sum (hp:2 < p) :
   2*((2^(p-1)-1)/p) = ∑ i ∈ range (p-1),p.choose (i+1)/p:=by
 have prime:=(Fact.out:p.Prime)
 have pos:1 ≤ (2:ℕ)^(p-1):=Nat.pow_pos (by decide:0 < 2)
 have flt:p ∣ 2^(p-1)-1:=by
   have z:=ZMod.pow_card_sub_one_eq_one (eS hp)
   apply (ZMod.natCast_eq_zero_iff _ _).1
   rw [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,z,sub_self]
 have h:=Nat.sum_range_choose p
 rw [sum_range_succ,Nat.choose_self,show p=(p-1)+1 by omega] at h
 rw [sum_range_succ',Nat.choose_zero_right,Nat.sub_add_cancel prime.pos] at h
 have poweq:(2:ℕ)^p=2^(p-1)*2:=by conv_lhs=>rw [show p=(p-1)+1 by omega,pow_succ]
 apply Nat.eq_of_mul_eq_mul_left prime.pos
 rw [Finset.mul_sum]
 calc
   p*(2*((2^(p-1)-1)/p))=2*((2^(p-1)-1)/p*p):=by ring
   _ = ∑ i ∈ range (p-1),p.choose (i+1):=by
     rw [Nat.div_mul_cancel flt]
     omega
   _=_:=by
     apply sum_congr rfl
     intro i hi
     rw [Nat.mul_comm p,Nat.div_mul_cancel]
     exact prime.dvd_choose_self (by omega) (by have:=mem_range.mp hi; omega)
theorem alternating_half (sp:p=6*l+1) :
   ∑ i ∈ range (p-1),(-1:(Zm p))^i*((i+1:ℕ):(Zm p))⁻¹ = -harmonic (Zm p) (3*l):=by
 have hp:=(Fact.out:p.Prime).one_lt
 have e:=even_sum (p:=p) (by omega) (3*l)
 have o:=odd_sum sp (3*l) (by omega)
 rw [Nat.sub_self,harmonic_zero,zero_sub] at o
 rw [show p-1=2*(3*l) by omega,paired]
 have ev (i:ℕ):(-1:(Zm p))^(2*i)=1:=Even.neg_one_pow ⟨i,by omega⟩
 simp only [pow_succ,ev,one_mul,neg_mul,←sub_eq_add_neg,sum_sub_distrib]
 apply mul_left_cancel₀ (eS (by omega:2<p))
 linear_combination o - e
theorem harmonic_sixths (sp:p=6*l+1) :
   harmonic (Zm p) (2*l) - harmonic (Zm p) l=2*(((2^(p-1)-1)/p:ℕ):(Zm p)):=by
 have prime:=(Fact.out:p.Prime)
 have eqn:=congrArg (fun z:ℕ=>(z:(Zm p))) (fermat_quotient_sum (by have:=prime.one_lt; omega:2 < p))
 rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum] at eqn
 have cs : ∑ i ∈ range (p-1),((p.choose (i+1)/p:ℕ):(Zm p)) =
     ∑ i ∈ range (p-1),(-1:(Zm p))^i*((i+1:ℕ):(Zm p))⁻¹ :=
   sum_congr rfl fun i hi=>divided_choose i (mem_range.mp hi)
 rw [eqn,cs,alternating_half sp]
 linear_combination -io sp
end ao
end
section
namespace ao
theorem smallUnit {p:ℕ} [Fact p.Prime] {n:ℕ} (hn:0<n) (hlt:n<p) :
   IsUnit (n:Zm (p^2)):=by
 apply aX.bR
 rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
 exact Nat.not_dvd_of_pos_of_lt hn hlt
theorem correct_step {R:Type*} [CommRing R] (P t ti w u:R)
   (nil:P^2=0) (inv:t*ti=1) (half:2*w=1) :
   (2*P-4*t)*(1-P*w*u) = -4*t*(1-P*w*(u+ti)):=by
 linear_combination (-2*w*u)*nil+(-4*P*w)*inv+(-2*P)*half
theorem half_row_lift {p n:ℕ} [Fact p.Prime] (half:p=2*n+1) (hp:3≤p)
   (k:ℕ) (hk:k ≤ n) :
   (k.centralBinom:Zm (p^2))=(-4:Zm (p^2))^k*(n.choose k:Zm (p^2)) *
     (1-(p:Zm (p^2))*(2:Zm (p^2))⁻¹*(harmonic (Zm (p^2)) n-harmonic (Zm (p^2)) (n-k))):=by
 have nil:(p:(Zm (p^2)))^2=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
 have two:IsUnit (2:(Zm (p^2))):=smallUnit (n:=2) (by decide) (by omega)
 have inv₂:(2:(Zm (p^2)))*(2:(Zm (p^2)))⁻¹=1:=ZMod.mul_inv_of_unit _ two
 induction k with
 | zero=>simp [Nat.centralBinom]
 | succ k ih =>
   have hkn:k≤n:=by omega
   have kt:0<n-k:=by omega
   let t:=n-k
   let u:=harmonic (Zm (p^2)) n-harmonic (Zm (p^2)) t
   have tinv:(t:(Zm (p^2)))*(t:(Zm (p^2)))⁻¹=1:=ZMod.mul_inv_of_unit _
     (smallUnit (n:=t) kt (by dsimp [t]; omega))
   have kr:(2*(2*(k:(Zm (p^2)))+1))=2*(p:(Zm (p^2)))-4*(t:(Zm (p^2))):=by
     dsimp [t]; rw [Nat.cast_sub hkn]
     have h:(p:(Zm (p^2)))=2*(n:(Zm (p^2)))+1:=by
       simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using congrArg (fun j:ℕ=>(j:(Zm (p^2)))) half
     rw [h]; ring
   have harm:harmonic (Zm (p^2)) n-harmonic (Zm (p^2)) (n-(k+1))=u+(t:(Zm (p^2)))⁻¹:=by
     dsimp [u,t]
     have t' : n-k=n-(k+1)+1:=by omega
     rw [t',harmonic_succ]
     ring
   have left:=congrArg (fun j:ℕ=>(j:(Zm (p^2)))) (Nat.succ_mul_centralBinom_succ k)
   have right:=congrArg (fun j:ℕ=>(j:(Zm (p^2)))) (Nat.choose_succ_right_eq n k)
   simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at left right
   have bh:=correct_step (p:(Zm (p^2))) (t:(Zm (p^2))) (t:(Zm (p^2)))⁻¹ (2:(Zm (p^2)))⁻¹ u nil tinv inv₂
   have k_unit:IsUnit ((k+1:ℕ):(Zm (p^2))):=smallUnit (by omega) (by omega)
   apply k_unit.mul_left_cancel
   rw [Nat.cast_add_one,left,ih hkn,harm,pow_succ (-4:Zm (p^2)) k]
   change (2*(2*(k:(Zm (p^2)))+1))*_=_
   rw [kr]
   calc
     _=(-4:(Zm (p^2)))^k*(n.choose k:(Zm (p^2)))*((2*(p:(Zm (p^2)))-4*(t:(Zm (p^2))))*(1-(p:(Zm (p^2)))*(2:(Zm (p^2)))⁻¹*u)):=by ring
     _=_:=by
       rw [bh]
       dsimp only [t]
       linear_combination ((-4:(Zm (p^2)))^k*4 *(1-(p:(Zm (p^2)))*(2:(Zm (p^2)))⁻¹*(u+((n-k:ℕ):(Zm (p^2)))⁻¹)))*right
theorem central_binomial_lift {p l:ℕ} [Fact p.Prime] (split:p=6*l+1) :
   (((4*l).choose (2*l):ℕ):Zm (p^2)) =
     (4:Zm (p^2))^(2*l)*((3*l).choose l:Zm (p^2)) *
       (1-(p:Zm (p^2))*(2:Zm (p^2))⁻¹*
         (harmonic (Zm (p^2)) (3*l)-harmonic (Zm (p^2)) l)):=by
 have hp:=(Fact.out:p.Prime).two_le
 have e:=half_row_lift (p:=p) (n:=3*l) (by omega) (by omega) (2*l) (by omega)
 rw [Nat.centralBinom,show 2*(2*l)=4*l by omega,Nat.choose_symm_of_eq_add (show 3*l=2*l+l by omega),
   show 3*l-2*l=l by omega,show (-4:Zm (p^2))^(2*l)=4^(2*l) by rw [pow_mul,pow_mul]; norm_num] at e
 exact e
theorem central_ratio_lift {p l:ℕ} [Fact p.Prime] (split:p=6*l+1) :
   (((4*l).choose (2*l):ℕ):Zm (p^2)) =
     (-4:Zm (p^2))^l*((2*l).choose l:Zm (p^2)) *
       (1-(p:Zm (p^2))*(2:Zm (p^2))⁻¹*
         (harmonic (Zm (p^2)) (2*l)-harmonic (Zm (p^2)) l)):=by
 have hp:=(Fact.out:p.Prime).two_le
 have low:=half_row_lift (p:=p) (n:=3*l) (by omega) (by omega) l (by omega)
 rw [Nat.centralBinom,show 3*l-l=2*l by omega] at low
 rw [central_binomial_lift split,low]
 let W:=(2:Zm (p^2))⁻¹
 let H:=harmonic (Zm (p^2))
 have pairs:(1-(p:Zm (p^2))*W*(H (3*l)-H (2*l)))*(1-(p:Zm (p^2))*W*(H (2*l)-H l)) =
     1-(p:Zm (p^2))*W*(H (3*l)-H l):=by
   have nil:(p:Zm (p^2))^2=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
   linear_combination W^2*(H (3*l)-H (2*l))*(H (2*l)-H l)*nil
 have power:(-4:Zm (p^2))^l*(-4:Zm (p^2))^l=4^(2*l):=by
   rw [←pow_add,←two_mul,pow_mul,pow_mul]
   norm_num
 change 4^(2*l)*_* (1-(p:Zm (p^2))*W*(H (3*l)-H l))=_
 rw [←pairs,←power]
 dsimp only [H,W]
 ring
end ao
end
section
namespace ao
theorem iN {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) :
   (((l*(p+1)).centralBinom:ℕ):(Zm (p^2)))*(((2*l).centralBinom:ℕ):(Zm (p^2)))^(p-1) =
     (l.centralBinom:(Zm (p^2)))^(p+1):=by
 have hp:=(Fact.out:p.Prime).one_lt
 apply jq sp
 · change _=_^2*(1+_*_)
   have g:=granville_one_digit (p:=p) (a:=2*l) (b:=l) Fact.out (by omega) (by omega)
   rw [Nat.centralBinom,Nat.centralBinom,show 2*(l*(p+1))=(2*l)*p+2*l by ring,
     show l*(p+1)=l*p+l by ring]
   rw [show 2*l-l=l by omega] at g
   rw [g]
   push_cast
   ring
 · change _=_*_* (1+_*_)
   rw [Nat.centralBinom,Nat.centralBinom,show 2*(2*l)=4*l by omega,central_ratio_lift sp]
   ring
 · exact harmonic_sixths sp
end ao
end
section
namespace ao
def aA {p:ℕ} (c:(Zm (p^2))) (j:ℕ):(Zm (p^2)) :=
 (-c*(4:(Zm (p^2)))⁻¹)^j*(j.centralBinom:(Zm (p^2)))
theorem ik {p l:ℕ} (c:(Zm (p^2)))
   (central:(((l*(p+1)).centralBinom:ℕ):(Zm (p^2)))*((2*l).centralBinom:(Zm (p^2)))^(p-1) =
      (l.centralBinom:(Zm (p^2)))^(p+1)) :
   aA c (l*(p+1))*((2*l).centralBinom:(Zm (p^2)))^(p-1) =
     (aA c l)^(p+1):=by
 unfold aA
 rw [mul_assoc,central,pow_mul,←mul_pow]
theorem iY {p b:ℕ} (hp:p.Prime) (hb : ¬p∣b) :
   (b:(Zm (p^2)))^(p-1) *
       (1-(p:(Zm (p^2)))*(((((b:ℤ)^(p-1)-1)/(p:ℤ)):ℤ):(Zm (p^2))))=1:=by
 let:Fact p.Prime:=⟨hp⟩
 let q:ℤ:=((b:ℤ)^(p-1)-1)/(p:ℤ)
 have hq:(b:ℤ)^(p-1)-1=(p:ℤ)*q:=by
   apply (Int.mul_ediv_cancel' _).symm
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
   have nz:(b:Zm p) ≠ 0:=fun h=>hb ((ZMod.natCast_eq_zero_iff b p).1 h)
   simpa using sub_eq_zero.mpr (ZMod.pow_card_sub_one_eq_one nz)
 have lift:(b:(Zm (p^2)))^(p-1)=1+(p:(Zm (p^2)))*(q:(Zm (p^2))):=by
   have eq:=congrArg (Int.castRingHom ((Zm (p^2)))) (show (b:ℤ)^(p-1)=1+(p:ℤ)*q by linarith)
   simpa using eq
 have nil:(p:(Zm (p^2)))^2=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
 change (b:(Zm (p^2)))^(p-1)*(1-(p:(Zm (p^2)))*(q:(Zm (p^2))))=1
 rw [lift]
 linear_combination -((q:(Zm (p^2)))^2)*nil
def bJ (p l:ℕ):ℤ :=
 (((2*l).centralBinom:ℤ)^(p-1)-1)/(p:ℤ)
theorem fY {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) (c:(Zm (p^2)))
   (central:(((l*(p+1)).centralBinom:ℕ):(Zm (p^2)))*((2*l).centralBinom:(Zm (p^2)))^(p-1) =
      (l.centralBinom:(Zm (p^2)))^(p+1)) :
   aA c (l*(p+1))=(aA c l)^(p+1) *
       (1-(p:(Zm (p^2)))*(bJ p l:(Zm (p^2)))):=by
 have hp:p.Prime:=Fact.out
 have bz : ¬p∣(2*l).centralBinom:=by
   unfold Nat.centralBinom
   exact hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt (by omega) (by omega))
 have recip:=iY hp bz
 calc
   _=aA c (l*(p+1))*(_*_):=by rw [recip,mul_one]
   _=_:=by rw [←mul_assoc,ik c central,bJ]
theorem ig {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) (c:(Zm (p^2))) :
   aA c (l*(p+1))=(aA c l)^(p+1) *
       (1-(p:(Zm (p^2)))*(bJ p l:(Zm (p^2)))) :=
 fY sp c (iN sp)
end ao
end
section
noncomputable section
namespace ao
open ah
theorem split_power {p l:ℕ} (sp:p=6*l+1) (s:ℕ) :
   p^s-1=6*((p^s-1)/6):=by
 obtain ⟨k,hk⟩ : ∃ k:ℕ,p^s=6*k+1:=by
   induction s with
   | zero=>exact ⟨0,by simp⟩
   | succ s ih =>
     obtain ⟨t,ht⟩:=ih
     refine ⟨t*p+l,?_⟩
     rw [pow_succ,ht]
     linear_combination sp
 omega
theorem inv_scale_product {p:ℕ} [Fact p.Prime] (hp:7 ≤ p) :
   (864:(Zm (p^2)))⁻¹*(8:(Zm (p^2)))⁻¹=(6912:(Zm (p^2)))⁻¹:=by
 have prime:p.Prime:=Fact.out
 have u2:IsUnit (2:(Zm (p^2))):=(ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) prime (by decide:0<2)).mpr
   (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
 have u3:IsUnit (3:(Zm (p^2))):=(ZMod.isUnit_natCast_iff_not_dvd_pow (a:=3) prime (by decide:0<2)).mpr
   (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
 have u8:IsUnit (8:(Zm (p^2))):=by simpa only [show (2:(Zm (p^2)))^3=8 by norm_num] using u2.pow 3
 have u864:IsUnit (864:(Zm (p^2))):=by
   simpa only [show (2:(Zm (p^2)))^5*3^3=864 by norm_num] using (u2.pow 5).mul (u3.pow 3)
 have prod:(864:(Zm (p^2)))*8=6912:=by norm_num
 apply (u864.mul u8).mul_left_cancel
 calc
   _=((864:(Zm (p^2)))*864⁻¹)*(8*8⁻¹):=by ring
   _=1:=by rw [ZMod.mul_inv_of_unit _ u864,ZMod.mul_inv_of_unit _ u8,one_mul]
   _=_:=by rw [prod,ZMod.mul_inv_of_unit _ (prod ▸ u864.mul u8)]
theorem universalL_CM {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) (h2:IsUnit (2:(Zm (p^2)))) (s:ℕ) :
   MvPolynomial.eval ![(0:(Zm (p^2))),(8:(Zm (p^2)))⁻¹] (eL h2 p s) =
     aA ((6912:(Zm (p^2)))⁻¹) ((p^s-1)/6):=by
 have one:=(Fact.out:p.Prime).one_lt
 have hp:7 ≤ p:=by omega
 change MvPolynomial.eval₂ (RingHom.id _) _ (shortPoly _ _ _ _)=_
 rw [shortPoly_eval]
 simp only [RingHom.id_apply,mul_zero,inv_scale_product hp]
 conv_lhs=>arg 1; rw [split_power sp s]
 exact eW hp h2 _ _
end ao
end
end
section
namespace ao
open aX
theorem cancel_p_to_residue {p:ℕ} [Fact p.Prime] {x y:(Zm (p^2))}
   (e:(p:(Zm (p^2)))*x=(p:(Zm (p^2)))*y):red p x=red p y:=by
 obtain ⟨a,rfl⟩:=ZMod.natCast_zmod_surjective x
 obtain ⟨b,rfl⟩:=ZMod.natCast_zmod_surjective y
 rw [map_natCast,map_natCast]
 have d:(p:ℤ)^2 ∣ (p:ℤ)*((a:ℤ)-b):=by
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mp
   simp [Int.cast_mul,Int.cast_sub,mul_sub,e]
 rw [sq,mul_dvd_mul_iff_left (show (p:ℤ)≠0 by exact_mod_cast (Fact.out:p.Prime).ne_zero)] at d
 have eq:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
 simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero] using eq
theorem weighted_ghost_residue {p:ℕ} [Fact p.Prime] (A C G L L₂ q:(Zm (p^2)))
   (Lunit:red p L ≠ 0) (lift:A=L+(p:(Zm (p^2)))*C)
   (scalar:L₂=L^(p+1)*(1-(p:(Zm (p^2)))*q))
   (raw:(p:(Zm (p^2)))*G*A^(p-1)=A^(p+1)-L₂-(p:(Zm (p^2)))*L*C^p) :
   red p G=(red p L)^2*red p q:=by
 have hrA:red p A=red p L:=by rw [lift,map_add,map_mul,map_natCast,ZMod.natCast_self,zero_mul,add_zero]
 have frob:A^p=L^p:=by rw [fi,fi,hrA]
 have eq:(p:(Zm (p^2)))*(G*A^(p-1))=(p:(Zm (p^2)))*(L^p*C+L^(p+1)*q-L*C^p):=by
   rw [←mul_assoc,raw,scalar,pow_succ A p,frob,lift,pow_succ L p]
   ring
 have redEq:=cancel_p_to_residue eq
 simp only [map_mul,map_pow,map_sub,map_add,hrA,ZMod.pow_card_sub_one_eq_one Lunit,
   mul_one,pow_succ (red p L) p,ZMod.pow_card] at redEq
 linear_combination redEq
end ao
end
section
namespace aW
theorem jt {p n:ℕ} [Fact p.Prime] (half:p=2*n+1)
   (k:ℕ) (hk:k≤n) :
   (k.centralBinom:Zm p)=(-4:Zm p)^k*(n.choose k:Zm p):=by
 induction k with
 | zero=>simp [Nat.centralBinom]
 | succ k ih =>
   have hp:=(Fact.out:p.Prime).two_le
   have hkn:k≤n:=by omega
   have kz:((k+1:ℕ):Zm p) ≠ 0:=by
     rw [Ne,ZMod.natCast_eq_zero_iff]
     exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
   have nrel:(2:Zm p)*(n:Zm p)+1=0:=by
     rw [← Nat.cast_one (R:=Zm p),←Nat.cast_ofNat (R:=Zm p) (n:=2),←Nat.cast_mul,
       ←Nat.cast_add,←half,ZMod.natCast_self]
   have left:=congrArg (fun t:ℕ=>(t:Zm p)) (Nat.succ_mul_centralBinom_succ k)
   have right:=congrArg (fun t:ℕ=>(t:Zm p)) (Nat.choose_succ_right_eq n k)
   push_cast [hkn] at left right
   apply mul_left_cancel₀ kz
   rw [Nat.cast_add_one,left,ih hkn,pow_succ]
   calc
     _=(-4:Zm p)^k*((-4)*((n.choose k:Zm p)*((n:Zm p)-k))):=by
       linear_combination 2*((-4:Zm p)^k)*(n.choose k:Zm p)*nrel
     _=_:=by rw [←right]; ring
theorem hasse_square {p l:ℕ} [Fact p.Prime] (split:p=6*l+1) :
   (((3*l).choose l:Zm p)*((6912:Zm p)⁻¹)^l)^2 =
     (((4*l).choose (2*l):ℕ):Zm p)^2:=by
 have hp:=(Fact.out:p.Prime).two_le
 have big:6<p:=by omega
 have z2:(2:Zm p)≠0:=by
   change ((2:ℕ):Zm p)≠0
   exact fun he=>Nat.not_dvd_of_pos_of_lt (by decide) (by omega:2<p) ((ZMod.natCast_eq_zero_iff _ _).mp he)
 have z3:(3:Zm p)≠0:=by
   change ((3:ℕ):Zm p)≠0
   exact fun he=>Nat.not_dvd_of_pos_of_lt (by decide) (by omega:3<p) ((ZMod.natCast_eq_zero_iff _ _).mp he)
 have z48:(48:Zm p)≠0:=by
   rw [show (48:Zm p)=2^4*3 by norm_num]
   exact mul_ne_zero (pow_ne_zero _ z2) z3
 have zc:(6912:Zm p)≠0:=by
   rw [show (6912:Zm p)=2^8*3^3 by norm_num]
   exact mul_ne_zero (pow_ne_zero _ z2) (pow_ne_zero _ z3)
 have hh:=jt (p:=p) (n:=3*l) (by omega) (2*l) (by omega)
 rw [Nat.centralBinom,show 2*(2*l)=4*l by omega,pow_mul,
   show (-4:Zm p)^2=16 by norm_num,
   Nat.choose_symm_of_eq_add (show 3*l=2*l+l by omega)] at hh
 rw [hh]
 have scale:((6912:Zm p)^l*16^l)^2=1:=by
   rw [←mul_pow,show (6912:Zm p)*16=48^3 by norm_num,←pow_mul,←pow_mul,
     show 3*(l*2)=p-1 by omega,ZMod.pow_card_sub_one_eq_one z48]
 apply mul_left_cancel₀ (pow_ne_zero 2 (pow_ne_zero l zc))
 calc
   _=((3*l).choose l:Zm p)^2*((6912:Zm p)^l*((6912:Zm p)⁻¹)^l)^2:=by ring
   _=((3*l).choose l:Zm p)^2:=by rw [←mul_pow (6912:Zm p) 6912⁻¹ l,mul_inv_cancel₀ zc]; simp
   _=_:=by
     calc
       _=((3*l).choose l:Zm p)^2*((6912:Zm p)^l*16^l)^2:=by rw [scale,mul_one]
       _=_:=by ring
end aW
end
section
namespace ao
open aX aW
theorem red_inverse_nat {p:ℕ} [Fact p.Prime] (n:ℕ) (hn:(n:Zm p) ≠ 0) :
   red p ((n:(Zm (p^2)))⁻¹)=(n:Zm p)⁻¹:=by
 have hu:IsUnit (n:(Zm (p^2))):=aX.bR (by simpa using hn)
 have he:=congrArg (red p) (ZMod.mul_inv_of_unit (n:(Zm (p^2))) hu)
 rw [map_mul,map_natCast,map_one] at he
 apply eq_inv_of_mul_eq_one_left
 rwa [mul_comm]
theorem ghost_hasse_value {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) :
   red p (aA ((6912:(Zm (p^2)))⁻¹) l) =
     ((3*l).choose l:Zm p)*((6912:Zm p)⁻¹)^l:=by
 have hp:=(Fact.out:p.Prime).one_lt
 have nz (n:ℕ) (hn:0<n) (h:n<p):(n:Zm p) ≠ 0 :=
   fun e=>Nat.not_dvd_of_pos_of_lt hn h ((ZMod.natCast_eq_zero_iff _ _).mp e)
 have n4:(4:Zm p) ≠ 0:=nz 4 (by decide) (by omega)
 have nc:(6912:Zm p) ≠ 0:=by
   rw [show (6912:Zm p)=2^8*3^3 by norm_num]
   exact mul_ne_zero (pow_ne_zero 8 (nz 2 (by decide) (by omega)))
     (pow_ne_zero 3 (nz 3 (by decide) (by omega)))
 have r4:red p ((4:(Zm (p^2)))⁻¹)=(4:Zm p)⁻¹:=red_inverse_nat 4 n4
 have rc:red p ((6912:(Zm (p^2)))⁻¹)=(6912:Zm p)⁻¹:=red_inverse_nat 6912 nc
 rw [aA,map_mul,map_pow,map_mul,map_neg,r4,rc,map_natCast,
   jt (p:=p) (n:=3*l) (by omega) l (by omega),←mul_assoc,←mul_pow]
 have weight : -(6912:Zm p)⁻¹*4⁻¹*(-4)=(6912:Zm p)⁻¹:=by field_simp
 rw [weight,mul_comm]
theorem gX {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) :
   (red p (aA ((6912:(Zm (p^2)))⁻¹) l))^2=((2*l).centralBinom:Zm p)^2:=by
 rw [ghost_hasse_value sp,Nat.centralBinom,show 2*(2*l)=4*l by omega]
 exact hasse_square sp
theorem ghost_hasse_nonzero {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) :
   red p (aA ((6912:(Zm (p^2)))⁻¹) l) ≠ 0:=by
 have hp:=(Fact.out:p.Prime)
 have h : ¬p∣(2*l).centralBinom :=
   hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt (by omega) (by omega))
 have b:((2*l).centralBinom:Zm p) ≠ 0:=fun e=>h ((ZMod.natCast_eq_zero_iff _ _).mp e)
 intro z
 have g:=gX sp
 rw [z,zero_pow (by decide:2≠0)] at g
 exact pow_ne_zero 2 b g.symm
end ao
end
section
noncomputable section
namespace ad
open PowerSeries aF bx
variable {p m:ℕ} [Fact p.Prime]
def fieldA (p:ℕ):Ps (Zm p):=expand 3 (by decide) (eF p)
def fieldY (p:ℕ):Ps (Zm p):=X*expand 3 (by decide) (Fseries p)
theorem a_matches (split:p=3*m+1) (k:ℕ) (hk:k ≤ p-1) :
   ab p (coeff k a) (coeff k (fieldA p)):=by
 by_cases hk3:3 ∣ k
 · obtain ⟨j,rfl⟩:=hk3
   rw [a,fieldA,coeff_expand_mul,coeff_expand_mul,A,coeff_mk,jb]
   apply rational_head split (aw 0) rfl _ j (by omega)
   intro k
   simp [aw]
 · rw [a,fieldA,coeff_expand_of_not_dvd _ _ _ hk3,coeff_expand_of_not_dvd _ _ _ hk3]
   exact ab.zero p
theorem y_matches (split:p=3*m+1) (k:ℕ) (hk:k ≤ p-1) :
   ab p (coeff k y) (coeff k (fieldY p)):=by
 cases k with
 | zero=>simpa [y,fieldY] using ab.zero p
 | succ k =>
   rw [y,fieldY,coeff_succ_X_mul,coeff_succ_X_mul]
   by_cases hk3:3 ∣ k
   · obtain ⟨j,rfl⟩:=hk3
     rw [coeff_expand_mul,coeff_expand_mul,F,coeff_mk,coeff_Fseries]
     apply rational_tail split (aw 1) rfl _ j (by omega)
     intro k
     simp only [aw,Nat.cast_one]
     ring_nf
   · rw [coeff_expand_of_not_dvd _ _ _ hk3,coeff_expand_of_not_dvd _ _ _ hk3]
     exact ab.zero p
theorem cube_factor_matches (p k:ℕ) [Fact p.Prime] :
   ab p (coeff k (1 - X^3:Ps ℚ)) (coeff k (1 - X^3:Ps (Zm p))):=by
 simp only [map_sub,coeff_one,coeff_X_pow]
 split_ifs <;> norm_num [ab]
theorem iM (split:p=3*m+1) (k:ℕ) (hk:k ≤ p-1) :
   ((coeff k s).den:Zm p) ≠ 0:=by
 have am:=a_matches split
 have ia (i:ℕ) (hi:i ≤ k):ab p (coeff i a⁻¹) (coeff i (fieldA p)⁻¹):=by
   apply cV (m:=p-1) _ _ _ _ am i (hi.trans hk)
   · simp [a,A,aw]
   · simp [fieldA,eF,fL]
 exact (iv (n:=k) (fun i hi=>y_matches split i (hi.trans hk)) ia).1
theorem fO (split:p=3*m+1) (k:ℕ) (hk:k ≤ p-2) :
   ((coeff k h).den:Zm p) ≠ 0:=by
 have hp:=(Fact.out:p.Prime).two_le
 have da (j:ℕ) (hj:j ≤ k) :
     ab p (coeff j (derivative ℚ a)) (coeff j (derivative (Zm p) (fieldA p))):=by
   rw [coeff_derivative,coeff_derivative]
   have hm:=(a_matches split (j+1) (by omega)).mul (ab.cn p (j+1))
   simpa using hm
 have fac (i:ℕ) (hi:i ≤ k):=iv (n:=i) (fun j _=>cube_factor_matches p j)
   (fun j hj=>da j (hj.trans hi))
 exact (iv (fun i hi=>a_matches split i (by omega)) fac).1
end ad
end
end
section
namespace aF
open PowerSeries ad
theorem registered_H3_iff_cm:bE.H3 ↔
   ∀ (p m:ℕ) [Fact p.Prime],p=3*m+1 →
     (((2*m).choose m:Zm p)^2) *
       (((((2*m).choose m:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p) =
       (bZ (p-2):Zm p):=by
 rw [eo]
 have evaluate {p m:ℕ} [Fact p.Prime] (split:p=3*m+1) :
     ((coeff (p-1) (s*h*derivative ℚ s):ℚ):Zm p)=(bZ (p-2):Zm p) :=
   cubic_residue_eq_cm split (iM split) (fO split)
 constructor
 · intro g p m hp split
   exact (g p m split).trans (evaluate split)
 · intro g p m hp split
   exact (g p m split).trans (evaluate split).symm
end aF
end
section
namespace aF
theorem go {p:ℕ} [Fact p.Prime] (A B G:ℤ)
   (unit:(B:Zm p) ≠ 0) (hasse:(A:Zm p)^2=(B:Zm p)^2) :
   ((p:ℤ)*G*B^(p-1) ≡ A^2*(B^(p-1)-1) [ZMOD (p:ℤ)^2]) ↔
     (G:Zm p)=(B:Zm p)^2*(((B^(p-1)-1)/(p:ℤ):ℤ):Zm p):=by
 let q:ℤ:=(B^(p-1)-1)/(p:ℤ)
 have flt:=ZMod.pow_card_sub_one_eq_one unit
 have hd:(p:ℤ) ∣ B^(p-1)-1:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [flt])
 have hq:(p:ℤ)*q=B^(p-1)-1:=Int.mul_ediv_cancel' hd
 have factor:A^2*(B^(p-1)-1)-(p:ℤ)*G*B^(p-1) =
     (p:ℤ)*(A^2*q-G*B^(p-1)):=by rw [←hq]; ring
 rw [Int.modEq_iff_dvd,factor,sq,mul_dvd_mul_iff_left (show (p:ℤ) ≠ 0 by exact_mod_cast (Fact.out:p.Prime).ne_zero),
   ←ZMod.intCast_zmod_eq_zero_iff_dvd]
 change _ ↔ _=_*(q:Zm p)
 simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,hasse,flt,mul_one,sub_eq_zero,eq_comm]
def gq:Prop :=
 ∀ (p l:ℕ) [Fact p.Prime],p=6*l+1 → ∀ A G:ℤ,
   (A:Zm p)=((3*l).choose l:Zm p)*((6912:Zm p)⁻¹)^l →
   (G:Zm p)=(bZ (p-2):Zm p) →
   let B:ℤ:=(4*l).choose (2*l)
   (p:ℤ)*G*B^(p-1) ≡ A^2*(B^(p-1)-1) [ZMOD (p:ℤ)^2]
theorem fW:bE.H3 ↔ gq:=by
 rw [registered_H3_iff_cm]
 have e {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) (A G:ℤ)
     (ha:(A:Zm p)=((3*l).choose l:Zm p)*((6912:Zm p)⁻¹)^l) :
     let B:ℤ:=(4*l).choose (2*l)
     ((p:ℤ)*G*B^(p-1) ≡ A^2*(B^(p-1)-1) [ZMOD (p:ℤ)^2]) ↔
       (G:Zm p)=((4*l).choose (2*l):Zm p)^2*(((B^(p-1)-1)/(p:ℤ):ℤ):Zm p):=by
   have hs:=aW.hasse_square sp
   have nz:=ad.dT (Fact.out:p.Prime) (m:=2*l) (by omega)
   have bits:2*(2*l)=4*l:=by omega
   rw [bits] at nz
   simpa using go (p:=p) A ((4*l).choose (2*l)) G (by simpa using nz) (by simpa [ha] using hs)
 constructor
 · intro target p l inst hp A G hA hG
   apply (e hp A G hA).mpr
   rw [hG]
   have v:=target p (2*l) (by omega)
   rw [show 2*(2*l)=4*l by omega] at v
   exact v.symm
 · intro condition p m inst split
   obtain ⟨r,hr⟩:=(Fact.out:p.Prime).odd_of_ne_two (by omega)
   obtain ⟨l,rfl⟩ : ∃ l,m=2*l:=⟨m/2,by omega⟩
   have sp:p=6*l+1:=by omega
   let a:Zm p:=((3*l).choose l:Zm p)*((6912:Zm p)⁻¹)^l
   let g:Zm p:=bZ (p-2)
   have ha:((a.val:ℤ):Zm p)=a:=by simp
   have hg:((g.val:ℤ):Zm p)=g:=by simp
   have out:=(e sp a.val g.val ha).mp (condition p l sp a.val g.val ha hg)
   rw [hg] at out
   rw [show 2*(2*l)=4*l by omega]
   exact out.symm
end aF
end
section
namespace ao
open aX aF
def fg:Prop :=
 ∀ (p l:ℕ) [Fact p.Prime],p=6*l+1 →
   let L:=aA ((6912:(Zm (p^2)))⁻¹) l
   let L₂:=aA ((6912:(Zm (p^2)))⁻¹) (l*(p+1))
   ∃ A C G:(Zm (p^2)),red p G=(bZ (p-2):Zm p) ∧ A=L+(p:(Zm (p^2)))*C ∧
     (p:(Zm (p^2)))*G*A^(p-1)=A^(p+1)-L₂-(p:(Zm (p^2)))*L*C^p
theorem cm_ghost_residue {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1)
   (A C G:(Zm (p^2))) (lift:A=aA ((6912:(Zm (p^2)))⁻¹) l+(p:(Zm (p^2)))*C)
   (raw:(p:(Zm (p^2)))*G*A^(p-1)=A^(p+1)-aA ((6912:(Zm (p^2)))⁻¹) (l*(p+1))-
     (p:(Zm (p^2)))*aA ((6912:(Zm (p^2)))⁻¹) l*C^p) :
   red p G=((2*l).centralBinom:Zm p)^2*(bJ p l:Zm p):=by
 have e:=weighted_ghost_residue A C G _ _ _ (ghost_hasse_nonzero sp) lift
   (ig sp _) raw
 rwa [gX sp,map_intCast] at e
theorem gN (input:fg):gq:=by
 intro p l inst sp A G ha hg
 obtain ⟨a,c,g,gr,lift,raw⟩:=input p l sp
 have out:=cm_ghost_residue sp a c g lift raw
 have hp:=(Fact.out:p.Prime)
 let B:ℤ:=(4*l).choose (2*l)
 have same:(2*l).centralBinom=(4*l).choose (2*l):=by
   rw [Nat.centralBinom,show 2*(2*l)=4*l by omega]
 have hA:(A:Zm p)^2=(B:Zm p)^2:=by simpa [B,ha] using aW.hasse_square sp
 have hB:(B:Zm p) ≠ 0:=by
   have n:=ad.dT hp (m:=2*l) (by omega)
   simpa [B,show 2*(2*l)=4*l by omega] using n
 apply (go (p:=p) A B G hB hA).mpr
 rw [hg,←gr]
 simpa only [bJ,same,Int.cast_natCast,B] using out
end ao
end
section
noncomputable section
namespace ao
open ah aL ay ac
theorem jv {p l:ℕ} [Fact p.Prime] (sp:p=6*l+1) :
   let L:=aA ((6912:(Zm (p^2)))⁻¹) l
   let M:=aA ((6912:(Zm (p^2)))⁻¹) (l*(p+1))
   ∃ A C G:(Zm (p^2)),aX.red p G=(aF.bZ (p-2):Zm p) ∧
     A=L+(p:(Zm (p^2)))*C ∧ (p:(Zm (p^2)))*G*A^(p-1)=A^(p+1)-M-(p:(Zm (p^2)))*L*C^p:=by
 have prime:p.Prime:=Fact.out
 have one:=prime.one_lt
 have hp:7 ≤ p:=by omega
 have good:5 ≤ p:=by omega
 let htwo:=eM (p:=p) good
 let L:=eL htwo p 1
 let M:=eL htwo p 2
 obtain ⟨A,D,z,hA,hD,redA,_,qD,fourier⟩:=dm hp
 obtain ⟨J,h1,h2⟩:=actual_reduced_ghosts (p:=p) good
 change bW L=1+(p:Ps ((Zm (p^2))))*J at h1
 change bW M=PowerSeries.expand p prime.ne_zero (bW L) at h2
 have hL : ∀ d ∈ L.support,4*d 0+6*d 1=p-1:=by
   simpa only [L,pow_one] using gK htwo p 1
 have hM : ∀ d ∈ M.support,4*d 0+6*d 1=p^2-1:=gK htwo p 2
 have redL:PowerSeries.map (aM p) (bW L)=1:=by
   rw [h1,map_add,map_one,map_mul,map_natCast]
   rw [←map_natCast (PowerSeries.C (R:=Zm p)) p,ZMod.natCast_self,map_zero,zero_mul,add_zero]
 obtain ⟨B,hB,rep⟩:=weighted_q_difference sp A L hA hL redA redL
 have f:(p:Ps ((Zm (p^2))))*MvPolynomial.eval₂ (Int.castRingHom _) ![z,E4,E6]
     (aa.R^[p-2] aa.a) =
       bW A*(bW A - PowerSeries.expand p prime.ne_zero (bW A)):=by
   rw [map_natCast] at fourier
   change (p:Ps ((Zm (p^2))))*MvPolynomial.eval₂ (algebraMap ℤ (Ps ((Zm (p^2))))) ![z,E4,E6] _=_ at fourier
   rw [Subsingleton.elim (algebraMap ℤ (Ps ((Zm (p^2))))) (Int.castRingHom _)] at fourier
   exact fourier
 let e:=MvPolynomial.eval₂Hom (RingHom.id ((Zm (p^2)))) ![0,(8:(Zm (p^2)))⁻¹]
 let g:=MvPolynomial.eval₂ (Int.castRingHom ((Zm (p^2)))) ![0,0,(8:(Zm (p^2)))⁻¹]
   (aa.R^[p-2] aa.a)
 have raw:=weighted_frobenius_CM sp A D L M B hA hD hL hM hB rep z J qD.symm h1 h2 f ((8:(Zm (p^2)))⁻¹)
 change (p:(Zm (p^2)))*g*(e A)^(p-1)=(e A)^(p+1)-e M-(p:(Zm (p^2)))*e L*(e B)^p at raw
 have ev1:e L=aA ((6912:(Zm (p^2)))⁻¹) l:=by
   have j:(p^1-1)/6=l:=by rw [pow_one,sp]; omega
   exact j ▸ universalL_CM sp htwo 1
 have ev2:e M=aA ((6912:(Zm (p^2)))⁻¹) (l*(p+1)):=by
   have sq:p^2=6*(l*(p+1))+1:=by rw [sp]; ring
   have j:(p^2-1)/6=l*(p+1):=by rw [sq]; omega
   exact j ▸ universalL_CM sp htwo 2
 have ea:=congrArg e rep
 rw [map_add,map_mul,map_natCast,ev1] at ea
 rw [ev1,ev2] at raw
 exact ⟨e A,e B,g,cm_integral_evaluation (by omega) _,ea,raw⟩
theorem ic:fg:=by
 intro p l inst sp
 exact jv sp
theorem registered_H3_tate:bE.H3 :=
 aF.fW.mpr (gN ic)
end ao
end
end
section
namespace aX
variable {p:ℕ} [Fact p.Prime]
theorem primitive_cubic_lift {r:Zm p} (hr:r^3=1) (hne:r≠1) :
   teich r^3=1 ∧ teich r^2+teich r+1=0:=by
 have cube:teich r^3=1:=by rw [← gG,hr,teich_one]
 have unit:IsUnit (teich r-1):=bR (by simpa [sub_ne_zero] using hne)
 have eq:(teich r-1)*(teich r^2+teich r+1)=(teich r-1)*0:=by
   linear_combination cube
 exact ⟨cube,unit.mul_left_cancel eq⟩
end aX
end
section
open Finset
namespace bd
theorem convolution {p:ℕ} [Fact p.Prime] (e:ℕ) :
   (∑ x:Zm p,x^e*(1-x)^e) =
   ∑ j ∈ range (e+1),((-1:Zm p)^j*e.choose j) * ∑ x:Zm p,x^(e+j):=by
 have point (x:Zm p):x^e*(1-x)^e = ∑ j ∈ range (e+1),
     ((-1:Zm p)^j*e.choose j)*x^(e+j):=by
   rw [show 1-x=(-x)+1 by ring,add_pow,mul_sum]
   apply sum_congr rfl
   intro j _
   rw [show -x=(-1:Zm p)*x by ring,mul_pow,pow_add]
   simp only [one_pow,mul_one]
   ring
 simp_rw [point]
 rw [sum_comm]
 simp only [mul_sum]
theorem primary_sum {p u:ℕ} [Fact p.Prime] (hp:p.Prime) (hs:p=3*u+1) :
   (∑ x:Zm p,x^u*(1-x)^u)=0:=by
 have pos:=hp.two_le
 rw [convolution]
 apply sum_eq_zero
 intro j hj
 have le:=mem_range.mp hj
 have h:u+j < Fintype.card (Zm p)-1:=by rw [ZMod.card]; omega
 rw [FiniteField.sum_pow_lt_card_sub_one _ _ h,mul_zero]
end bd
end
section
open Finset
namespace bd
variable {p:ℕ} [Fact p.Prime]
def weight (u:ℕ) (x:Zm p):Zm p:=(x*(1-x))^u
def count (p u:ℕ) [Fact p.Prime] (a:Zm p):ℕ :=
 (univ.filter (fun x:Zm p=>weight u x=a)).card
theorem weight_cube (u:ℕ) (hs:p=3*u+1) (x:Zm p) :
   weight u x=0 ∨ (weight u x)^3=1:=by
 have hp:p.Prime:=Fact.out
 by_cases hz:x*(1-x)=0
 · left; simp [weight,hz,show u≠0 by have:=hp.two_le; omega]
 · right
   rw [weight,← pow_mul,show u*3=p-1 by omega]
   exact ZMod.pow_card_sub_one_eq_one hz
theorem exists_root (u:ℕ) (hs:p=3*u+1) : ∃ r:Zm p,r^3=1 ∧ r≠1:=by
 have h3:3 ∣ Fintype.card (Zm p)ˣ:=by
   rw [Fintype.card_units,ZMod.card]
   exact ⟨u,by omega⟩
 let:Fact (Nat.Prime 3):=⟨by decide⟩
 obtain ⟨r,hr⟩:=exists_prime_orderOf_dvd_card 3 h3
 refine ⟨r, ?_, ?_⟩
 · simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun z:(Zm p)ˣ=>(z:Zm p)) (hr ▸ pow_orderOf_eq_one r:r^3=1)
 · intro he
   have hu:r=1:=Units.ext (by simpa using he)
   simp [hu] at hr
theorem root_quadratic {r:Zm p} (hc:r^3=1) (hne:r≠1):r^2+r+1=0:=by
 have h:(r-1)*(r^2+r+1)=0:=by linear_combination hc
 exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
theorem weight_cases (u:ℕ) (hs:p=3*u+1) (x r:Zm p) (hc:r^3=1) (hne:r≠1) :
   weight u x=0 ∨ weight u x=1 ∨ weight u x=r ∨ weight u x=r^2:=by
 obtain hz | hz:=weight_cube u hs x
 · exact Or.inl hz
 right
 by_cases h:weight u x=1
 · exact Or.inl h
 right
 have hr:=root_quadratic hc hne
 have hx:=root_quadratic hz h
 have prod:(weight u x-r)*(weight u x-r^2)=0:=by
   linear_combination hx - weight u x*hr+hc
 simpa only [mul_eq_zero,sub_eq_zero] using prod
theorem dt {r:Zm p} (hc:r^3=1) (hne:r≠1) :
   r≠0 ∧ r^2≠0 ∧ r^2≠1 ∧ r≠r^2:=by
 have z:r≠0:=by intro h; simp [h] at hc
 have h2:r^2≠1:=by intro h; rw [pow_succ,h,one_mul] at hc; exact hne hc
 have h3:r≠r^2:=by
   intro h
   have eq:r*1=r*r:=by simpa [pow_two] using h
   exact hne (mul_left_cancel₀ z eq).symm
 exact ⟨z,pow_ne_zero _ z,h2,h3⟩
theorem weight_zero_iff (u:ℕ) (hs:p=3*u+1) (x:Zm p) :
   weight u x=0 ↔ x=0 ∨ x=1:=by
 have hu:u≠0:=by have:=(Fact.out:p.Prime).two_le; omega
 simp [weight,hu,sub_eq_zero,eq_comm (a:=(1:Zm p))]
theorem nonzero_count (u:ℕ) (hs:p=3*u+1) :
   (univ.filter fun x:Zm p=>weight u x≠0).card=p-2:=by
 have he:(univ.filter fun x:Zm p=>weight u x≠0)=(univ.erase (0:Zm p)).erase 1:=by
   ext x
   simp [weight_zero_iff u hs,and_comm]
 rw [he,card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
 omega
end bd
end
section
open Finset
namespace bd
theorem count_partition {p:ℕ} [Fact p.Prime] (u:ℕ) (hs:p=3*u+1)
   (r:Zm p) (hr:r^3=1) (hne:r≠1) :
   count p u 1+count p u r+count p u (r^2)=p-2:=by
 obtain ⟨zr,zs,s1,rs⟩:=dt hr hne
 have pt (x:Zm p) :
     (if weight u x=1 then 1 else 0:ℕ) +
     (if weight u x=r then 1 else 0)+(if weight u x=r^2 then 1 else 0) =
     (if weight u x≠0 then 1 else 0):=by
   rcases weight_cases u hs x r hr hne with h | h | h | h <;>
     simp [h,zr,zr.symm,zs,zs.symm,hne,hne.symm,s1,s1.symm,rs,rs.symm]
 have total:=congrArg (fun f:Zm p → ℕ=> ∑ x,f x) (funext pt)
 simpa only [count,sum_add_distrib,sum_boole,Nat.cast_id,nonzero_count u hs] using total
end bd
end
section
namespace CubicPairs
open Finset
theorem color_squares {p u:ℕ} [Fact p.Prime] (hpu:p=3*u+1)
   {r:Zm p} (hr:IsPrimitiveRoot r 3) {V:Type*} [Fintype V] [DecidableEq V]
   (f:V → Zm p) :
   (∑ a ∈ ({1,r,r^2} : Finset (Zm p)),
       ((univ:Finset V).filter (fun x=>(f x)^u=a)).card^2) =
   ∑ z ∈ ((univ:Finset (Zm p)).filter (fun z=>z^u=1)),
       ((univ:Finset (V×V)).filter (fun v=>f v.1≠0 ∧ f v.2=z*f v.1)).card:=by
 classical
 let colors:Finset (Zm p):={1,r,r^2}
 let H:=(univ:Finset (Zm p)).filter (fun z=>z^u=1)
 let E:=(univ:Finset (V×V)).filter (fun v=>f v.1≠0 ∧ (f v.2)^u=(f v.1)^u)
 have hu:u≠0:=by have:=(Fact.out:p.Prime).two_le; omega
 have is_color (x:Zm p) (hx:x≠0):x^u∈colors:=by
   have h:(x^u)^3=1:=by
     rw [← pow_mul,show u*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one hx]
   obtain ⟨j,hj,hjr⟩:=hr.eq_pow_of_pow_eq_one h
   rw [← hjr]
   interval_cases j <;> simp [colors]
 have nz (a:Zm p) (ha:a∈colors):a≠0:=by
   have rz:=hr.ne_zero (by decide)
   simp only [colors,mem_insert,mem_singleton] at ha
   rcases ha with rfl|rfl|rfl <;> simp [rz]
 have maps:(E:Set (V×V)).MapsTo (fun v=>(f v.1)^u) colors:=by
   intro v hv
   exact is_color _ (mem_filter.mp hv).2.1
 have ratios:(E:Set (V×V)).MapsTo (fun v=>f v.2 / f v.1) H:=by
   intro v hv
   obtain ⟨h₀,h₁⟩:=(mem_filter.mp hv).2
   exact mem_filter.mpr ⟨mem_univ _,by rw [div_pow,h₁,div_self (pow_ne_zero u h₀)]⟩
 trans E.card
 · rw [card_eq_sum_card_fiberwise maps]
   apply sum_congr rfl
   intro a ha
   let A:=(univ:Finset V).filter (fun x=>(f x)^u=a)
   have equal:E.filter (fun v=>(f v.1)^u=a)=A×ˢA:=by
     ext v
     simp only [E,A,mem_filter,mem_univ,true_and,mem_product]
     constructor
     · rintro ⟨⟨_,h⟩,hx⟩
       exact ⟨hx,h.trans hx⟩
     · rintro ⟨hx,hy⟩
       refine ⟨⟨?_,hy.trans hx.symm⟩,hx⟩
       intro hz
       rw [hz,zero_pow hu] at hx
       exact nz a ha hx.symm
   rw [equal,card_product,sq]
 · rw [card_eq_sum_card_fiberwise ratios]
   apply sum_congr rfl
   intro z hz
   have z1:=(mem_filter.mp hz).2
   congr 1
   ext v
   simp only [E,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨⟨hx,_⟩,h⟩
     exact ⟨hx,(div_eq_iff hx).mp h⟩
   · rintro ⟨hx,eq⟩
     refine ⟨⟨hx,?_⟩,(div_eq_iff hx).mpr eq⟩
     rw [eq,mul_pow,z1,one_mul]
theorem color_squares_eq {p u:ℕ} [Fact p.Prime] (hpu:p=3*u+1)
   {r:Zm p} (hr:IsPrimitiveRoot r 3) :
   (∑ a ∈ ({1,r,r^2} : Finset (Zm p)),
       ((univ:Finset (Zm p)).filter (fun x=>(x*(1-x))^u=a)).card^2) =
   ∑ z ∈ ((univ:Finset (Zm p)).filter (fun z=>z^u=1)),
       ((univ:Finset (Zm p × Zm p)).filter
         (fun v=>v.1*(1-v.1)≠0 ∧ v.2*(1-v.2)=z*(v.1*(1-v.1)))).card :=
 color_squares hpu hr (fun x:Zm p=>x*(1-x))
end CubicPairs
end
section
namespace bm
open Finset
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
def count (z:F):ℕ :=
 Fintype.card {v:F × F // v.1^2 - z*v.2^2=1-z}
abbrev gH (g:F → F):={v:F × F // v.1^2=g v.2}
theorem card_rootsOver (hF:ringChar F ≠ 2) (g:F → F) :
   (Fintype.card (gH g):ℤ) =
     (Fintype.card F:ℤ) + ∑ y:F,quadraticChar F (g y):=by
 classical
 let e:gH g ≃ (Σ y:F,{x:F // x^2=g y}) :=
   { toFun:=fun v=>⟨v.val.2,v.val.1,v.property⟩
     invFun:=fun v=>⟨(v.2.val,v.1),v.2.property⟩
     left_inv:=by intro v; rfl
     right_inv:=by intro v; rfl }
 rw [Fintype.card_congr e,Fintype.card_sigma,Nat.cast_sum]
 have each (y:F):(Fintype.card {x:F // x^2=g y} : ℤ)=quadraticChar F (g y)+1:=by
   have h:=quadraticChar_card_sqrts hF (g y)
   rw [Set.toFinset_card] at h
   convert! h using 1
 simp_rw [each]
 rw [sum_add_distrib]
 simp [add_comm]
omit [Fintype F] [DecidableEq F] in
theorem eS (hF:ringChar F ≠ 2):(2:F) ≠ 0:=by
 intro h
 apply Ring.neg_one_ne_one_of_char_ne_two hF
 linear_combination -h
theorem unit_count (hF:ringChar F ≠ 2) (a:F) (ha:a ≠ 0) :
   Fintype.card (gH (fun x:F=>x^2-a))=Fintype.card Fˣ:=by
 have ht:=eS hF
 have nonzero (v:gH (fun x:F=>x^2-a)):v.val.2-v.val.1 ≠ 0:=by
   intro h
   have h':=v.property
   dsimp at h'
   rw [sub_eq_zero.mp h] at h'
   apply ha
   linear_combination h'
 let e:gH (fun x:F=>x^2-a) ≃ Fˣ :=
   { toFun:=fun v=>Units.mk0 _ (nonzero v)
     invFun:=fun u=>⟨((a/(u:F)-(u:F))/2,((u:F)+a/(u:F))/2),by
       change ((a/(u:F)-(u:F))/2)^2=(((u:F)+a/(u:F))/2)^2 - a
       field_simp
       ring⟩
     left_inv:=by
       rintro ⟨⟨y,x⟩,h⟩
       change y^2=x^2-a at h
       have hxy:x-y ≠ 0:=nonzero ⟨(y,x),h⟩
       have hv:a/(x-y)=x+y:=(div_eq_iff hxy).2 (by linear_combination h)
       apply Subtype.ext
       change ((a/(x-y)-(x-y))/2,((x-y)+a/(x-y))/2)=(y,x)
       rw [hv]
       apply Prod.ext <;> dsimp <;> field_simp <;> ring
     right_inv:=by
       intro u
       apply Units.ext
       change ((u:F)+a/(u:F))/2 - (a/(u:F)-(u:F))/2=u
       field_simp
       ring }
 exact Fintype.card_congr e
theorem sum_square_sub (hF:ringChar F ≠ 2) (a:F) (ha:a ≠ 0) :
   ∑ x:F,quadraticChar F (x^2-a) = -1:=by
 have h:=card_rootsOver hF (fun x:F=>x^2-a)
 rw [unit_count hF a ha,Fintype.card_units] at h
 have hc:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty F)
 omega
theorem count_as_sum (hF:ringChar F ≠ 2) (z:F) :
   (count z:ℤ)=(Fintype.card F:ℤ) + ∑ y:F,quadraticChar F (z*y^2+(1-z)):=by
 let e : {v:F × F // v.1^2-z*v.2^2=1-z} ≃ gH (fun y=>z*y^2+(1-z)) :=
   Equiv.subtypeEquivRight fun v=>by dsimp; constructor <;> intro h <;> linear_combination h
 unfold count
 rw [Fintype.card_congr e]
 exact card_rootsOver hF _
theorem count_nontrivial (hF:ringChar F ≠ 2) (z:F) (hz:z ≠ 0) (h1:z ≠ 1) :
   (count z:ℤ)=(Fintype.card F:ℤ) - quadraticChar F z:=by
 have ha:(z-1)/z ≠ 0:=div_ne_zero (sub_ne_zero.mpr h1) hz
 have rep (y:F):z*y^2+(1-z)=z*(y^2 - (z-1)/z):=by field_simp; ring
 rw [count_as_sum hF]
 simp_rw [rep,map_mul]
 rw [← mul_sum,sum_square_sub hF _ ha]
 ring
theorem count_one (hF:ringChar F ≠ 2) :
   (count (1:F):ℤ)=2*(Fintype.card F:ℤ)-1:=by
 rw [count_as_sum hF]
 simp only [one_mul,sub_self,add_zero]
 have chars (y:F):quadraticChar F (y^2)=if y=0 then 0 else 1:=by
   split_ifs with hy
   · simp [hy]
   · exact quadraticChar_sq_one' hy
 simp_rw [chars]
 classical
 rw [sum_ite]
 simp [Finset.filter_ne',Finset.card_erase_of_mem]
 have hc:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty F)
 omega
end bm
end
section
namespace bm
open Finset
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
theorem iq (hF:ringChar F ≠ 2) (z:F) :
   count z=(univ.filter (fun xy:F×F =>
     xy.2*(1-xy.2)=z*(xy.1*(1-xy.1)) ∧ xy.1*(1-xy.1) ≠ 0)).card+4:=by
 classical
 have ht:(2:F) ≠ 0:=by
   intro h
   apply Ring.neg_one_ne_one_of_char_ne_two hF
   linear_combination -h
 let raw (v:F×F):=v.2*(1-v.2)=z*(v.1*(1-v.1))
 let e : {v:F×F // v.1^2-z*v.2^2=1-z} ≃ {v:F×F // raw v} :=
   { toFun:=fun v=>⟨((1-v.val.2)/2,(1-v.val.1)/2),by
       change (1-v.val.1)/2*(1-(1-v.val.1)/2) =
          z*((1-v.val.2)/2*(1-(1-v.val.2)/2))
       field_simp
       linear_combination -v.property⟩
     invFun:=fun v=>⟨(1-2*v.val.2,1-2*v.val.1),by
       have h:=v.property
       change v.val.2*(1-v.val.2)=z*(v.val.1*(1-v.val.1)) at h
       change (1-2*v.val.2)^2-z*(1-2*v.val.1)^2=1-z
       linear_combination -4*h⟩
     left_inv:=by
       rintro ⟨⟨x,y⟩,h⟩
       apply Subtype.ext
       apply Prod.ext <;> dsimp <;> field_simp <;> ring
     right_inv:=by
       rintro ⟨⟨x,y⟩,h⟩
       apply Subtype.ext
       apply Prod.ext <;> dsimp <;> field_simp <;> ring }
 have rawCount:count z=(univ.filter raw).card:=by
   unfold count
   rw [Fintype.card_congr e,Fintype.card_subtype]
 let nonzero (v:F×F):=v.1*(1-v.1) ≠ 0
 have split:=card_filter_add_card_filter_not (s:=univ.filter raw) nonzero
 have four:((univ.filter raw).filter fun v=> ¬nonzero v) =
     ({0,1} : Finset F) ×ˢ ({0,1} : Finset F):=by
   ext ⟨x,y⟩
   simp only [mem_filter,mem_univ,true_and,mem_product,mem_insert,mem_singleton,
     raw,nonzero,not_not]
   constructor
   · rintro ⟨h,hx⟩
     rw [hx,mul_zero] at h
     constructor
     · rcases mul_eq_zero.mp hx with h | h
       · exact Or.inl h
       · exact Or.inr (sub_eq_zero.mp h).symm
     · rcases mul_eq_zero.mp h with h | h
       · exact Or.inl h
       · exact Or.inr (sub_eq_zero.mp h).symm
   · rintro ⟨hx,hy⟩
     rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp
 rw [four,card_product] at split
 have hc:({0,1} : Finset F).card=2:=card_pair zero_ne_one
 rw [hc] at split
 rw [rawCount,← split,filter_filter]
end bm
end
section
namespace bd
open Finset
theorem cube_subgroup_card {p u:ℕ} [Fact p.Prime] (hp:p.Prime) (split:p=3*u+1) :
   ((univ:Finset (Zm p)).filter (fun z=>z^u=1)).card=u:=by
 classical
 have hu:u≠0:=by have:=hp.two_le; omega
 let H:=(univ:Finset (Zm p)).filter (fun z=>z^u=1)
 let K:=(powMonoidHom u:(Zm p)ˣ →* (Zm p)ˣ).ker
 have nonzero (x:H):x.val ≠0:=by
   intro hx
   have he:=(mem_filter.mp x.property).2
   rw [hx,zero_pow hu] at he
   exact zero_ne_one he
 let e:H ≃ K:={
   toFun:=fun x=>⟨Units.mk0 x.val (nonzero x),by
     change (Units.mk0 x.val (nonzero x))^u=1
     apply Units.ext
     simpa using (mem_filter.mp x.property).2⟩
   invFun:=fun x=>⟨x.val.val,mem_filter.mpr ⟨mem_univ _,by
     have h:=congrArg Units.val (show x.val^u=1 from x.property)
     simpa using h⟩⟩
   left_inv:=fun _=>rfl
   right_inv:=fun _=>Subtype.ext (Units.ext rfl)
 }
 change H.card=u
 calc
   H.card=Nat.card H:=by simp
   _=Nat.card K:=Nat.card_congr e
   _=(Nat.card (Zm p)ˣ).gcd u:=IsCyclic.card_powMonoidHom_ker (Zm p)ˣ u
   _=u:=by
     rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card,Nat.gcd_eq_right]
     exact ⟨3,by omega⟩
theorem cube_subgroup_char_sum {p u:ℕ} [Fact p.Prime] (_hp:p.Prime) (split:p=3*u+1) :
   ∑ z ∈ (univ:Finset (Zm p)).filter (fun z=>z^u=1),quadraticChar (Zm p) z=0:=by
 classical
 have hF:ringChar (Zm p) ≠ 2:=by rw [ZMod.ringChar_zmod_n]; omega
 obtain ⟨t,ht⟩:=quadraticChar_exists_neg_one' hF
 let a:(Zm p)ˣ:=t^3
 have ha:(a.val)^u=1:=by
   change (((t^3:(Zm p)ˣ):Zm p))^u=1
   rw [Units.val_pow_eq_pow_val,← pow_mul,show 3*u=p-1 by omega]
   exact ZMod.pow_card_sub_one_eq_one t.ne_zero
 have sign:quadraticChar (Zm p) a.val = -1:=by
   simp only [a,Units.val_pow_eq_pow_val,map_pow,ht]
   norm_num
 let f (z:Zm p):ℤ:=if z^u=1 then quadraticChar (Zm p) z else 0
 have flip (z:Zm p):f (a.val*z) = - f z:=by
   simp only [f,mul_pow,ha,one_mul,map_mul,sign,neg_one_mul]
   split <;> simp
 have hs:=Equiv.sum_comp (Equiv.mulLeft₀ a.val a.ne_zero) f
 change ∑ z,f (a.val*z) = ∑ z,f z at hs
 simp_rw [flip] at hs
 rw [Finset.sum_neg_distrib] at hs
 rw [Finset.sum_filter]
 change ∑ z,f z=0
 omega
end bd
end
section
namespace bd
open Finset
theorem subgroup_conic_sum {p u:ℕ} [Fact p.Prime] (hp:p.Prime) (split:p=3*u+1) :
   ∑ z ∈ (univ:Finset (Zm p)).filter (fun z=>z^u=1),
     ((bm.count z:ℤ)-4)=(u:ℤ)*((p:ℤ)-4)+p:=by
 classical
 let H:=(univ:Finset (Zm p)).filter (fun z=>z^u=1)
 have hF:ringChar (Zm p) ≠ 2:=by rw [ZMod.ringChar_zmod_n]; omega
 have oneH:(1:Zm p)∈H:=by simp [H]
 have hu:u≠0:=by have:=hp.two_le; omega
 have summand (z:Zm p) (hz:z∈H) :
     (bm.count z:ℤ)-4 =
     ((p:ℤ)-4-quadraticChar (Zm p) z)+(if z=1 then (p:ℤ) else 0):=by
   by_cases z1:z=1
   · subst z
     rw [bm.count_one hF,ZMod.card,map_one,if_pos rfl]
     ring
   have zn:z≠0:=by
     intro he
     have hy:=(mem_filter.mp hz).2
     rw [he,zero_pow hu] at hy
     exact zero_ne_one hy
   rw [bm.count_nontrivial hF z zn z1,ZMod.card,if_neg z1]
   ring
 change (∑ z ∈ H,_)=_
 rw [sum_congr rfl summand,sum_add_distrib,sum_sub_distrib]
 have hcard:H.card=u:=cube_subgroup_card hp split
 have hχ : ∑ z ∈ H,quadraticChar (Zm p) z=0:=cube_subgroup_char_sum hp split
 rw [hχ]
 simp [oneH,hcard]
 ring
end bd
end
section
namespace bd
open Finset Polynomial
theorem color_collision_sum {p u:ℕ} [Fact p.Prime] (hp:p.Prime) (split:p=3*u+1)
   {r:Zm p} (hr:IsPrimitiveRoot r 3) :
   (∑ a ∈ ({1,r,r^2} : Finset (Zm p)),(count p u a:ℤ)^2) =
     (u:ℤ)*((p:ℤ)-4)+p:=by
 classical
 let H:=(univ:Finset (Zm p)).filter (fun z=>z^u=1)
 let M (z:Zm p):=((univ:Finset (Zm p × Zm p)).filter
   (fun v=>v.1*(1-v.1)≠0 ∧ v.2*(1-v.2)=z*(v.1*(1-v.1)))).card
 have pairs:(∑ a ∈ ({1,r,r^2}:Finset (Zm p)),count p u a^2) =
     ∑ z ∈ H,M z:=CubicPairs.color_squares_eq split hr
 have hF:ringChar (Zm p)≠2:=by rw [ZMod.ringChar_zmod_n]; omega
 have cells (z:Zm p):(M z:ℤ)=(bm.count z:ℤ)-4:=by
   have coord:=bm.iq hF z
   have nat_eq:bm.count z=M z+4:=by simpa only [M,and_comm] using coord
   exact_mod_cast (show (M z:ℤ)=(bm.count z:ℤ)-4 by omega)
 calc
   _ = ∑ z ∈ H,(M z:ℤ):=by exact_mod_cast pairs
   _=_:=by simpa only [cells] using subgroup_conic_sum hp split
theorem color_collision {p u:ℕ} [Fact p.Prime] (hp:p.Prime) (split:p=3*u+1)
   (r:Zm p) (hr:r^3=1) (hne:r≠1) :
   3*((count p u 1:ℤ)^2+(count p u r:ℤ)^2+(count p u (r^2):ℤ)^2)
     = ((p:ℤ)-2)^2+2*p:=by
 have prim:IsPrimitiveRoot r 3:=isPrimitiveRoot_of_mem_nthRootsFinset (by decide:Nat.Prime 3)
   ((mem_nthRootsFinset (by decide:0<3) 1).2 hr) hne
 obtain ⟨_,_,h2,h3⟩:=dt hr hne
 have sum:=color_collision_sum hp split prim
 simp only [Finset.sum_insert (by simp [hne.symm,h2.symm] :
   (1:Zm p) ∉ ({r,r^2}:Finset (Zm p))),Finset.sum_pair h3] at sum
 have eq:(p:ℤ)=3*(u:ℤ)+1:=by exact_mod_cast split
 rw [← add_assoc] at sum
 linear_combination 3*sum+(4-(p:ℤ))*eq
end bd
end
section
namespace aX
open Finset bd
theorem weighted_fibers {p u:ℕ} [Fact p.Prime] {R:Type*} [Semiring R]
   (split:p=3*u+1) (r:Zm p) (hr:r^3=1) (hne:r≠1)
   (f:Zm p → R) (hz:f 0=0) :
   ∑ t:Zm p,f (weight u t) =
     (count p u 1:R)*f 1+(count p u r:R)*f r+(count p u (r^2):R)*f (r^2):=by
 obtain ⟨rz,sz,s1,rs⟩:=dt hr hne
 have pt (t:Zm p):f (weight u t) =
     (if weight u t=1 then (1:R) else 0)*f 1 +
     (if weight u t=r then (1:R) else 0)*f r +
     (if weight u t=r^2 then (1:R) else 0)*f (r^2):=by
   rcases weight_cases u split t r hr hne with h|h|h|h <;>
     simp [h,hz,rz.symm,sz.symm,s1,s1.symm,rs,rs.symm,hne,hne.symm]
 simp_rw [pt,sum_add_distrib,← sum_mul]
 simp only [sum_boole,count]
theorem cubic_sum_norm {R:Type*} [CommRing R] (z A B C:R) (hq:z^2+z+1=0) :
   (A+B*z+C*z^2)+(A+B*z^2+C*z)=2*A-B-C ∧
   (A+B*z+C*z^2)*(A+B*z^2+C*z)=A^2+B^2+C^2-A*B-A*C-B*C:=by
 constructor
 · linear_combination (B+C)*hq
 · linear_combination (A*B+A*C-B^2+B*C*z^2+B*C-C^2+z*(B^2-B*C+C^2))*hq
theorem hX {p:ℕ} [NeZero p] {a:Zm (p^2)} (h:red p a=0):a^2=0:=by
 obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective a
 rw [map_natCast,ZMod.natCast_eq_zero_iff] at h
 rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
 exact pow_dvd_pow_of_dvd h _
end aX
end
section
namespace aX
open Finset
variable {p:ℕ} [Fact p.Prime]
theorem teich_power_sum (e:ℕ) (he:0 < e) :
   (∑ x:Zm p,(teich x)^e) =
     if p-1∣e then ((p-1:ℕ):Zm (p^2)) else 0:=by
 classical
 by_cases hd:p-1∣e
 · rw [if_pos hd]
   obtain ⟨k,hk⟩:=hd
   have one (x:Zm p):teich x^e=if x≠0 then 1 else 0:=by
     split_ifs with nz
     · rw [hk,pow_mul,teich_pow_pred nz,one_pow]
     · simp [not_ne_iff.mp nz,zero_pow he.ne']
   simp_rw [one]
   rw [sum_boole]
   have seteq:(univ.filter (fun x:Zm p=>x≠0))=univ.erase 0:=by ext x; simp
   rw [seteq,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
 · rw [if_neg hd]
   have neg : ¬∀ g:(Zm p)ˣ,g^e=1:=by
     intro h
     exact hd (by simpa only [ZMod.card] using
       (FiniteField.forall_pow_eq_one_iff (Zm p) e).mp h)
   obtain ⟨g,hg⟩:=not_forall.mp neg
   have ne:(g:Zm p)^e≠1:=by
     intro eq
     exact hg (Units.ext (by simpa using eq))
   have unit:IsUnit (teich (g:Zm p)^e-1):=by
     apply bR
     simpa only [map_sub,map_pow,red_teich,map_one,sub_ne_zero] using ne
   have sm:=Equiv.sum_comp (Equiv.mulLeft₀ (g:Zm p) g.ne_zero)
     (fun x:Zm p=>teich x^e)
   change (∑ x:Zm p,teich ((g:Zm p)*x)^e)=_ at sm
   simp_rw [teich_mul,mul_pow,← mul_sum] at sm
   apply unit.mul_left_cancel
   rw [mul_zero,sub_mul,sm,one_mul,sub_self]
end aX
end
section
namespace aX
open Finset
theorem sum_lacunary_indices {A:Type*} [AddCommMonoid A] {p u:ℕ}
   (hu:0<u) (hs:p=3*u+1) (f:ℕ → A) :
   (∑ j ∈ (range (2*u*p+1)).filter (fun j=>p-1∣2*u+j),f j) =
     ∑ l ∈ range (2*u+1),f (u+l*(p-1)):=by
 have p1:0<p-1:=by omega
 have endpoint:2*u*p=2*u*(p-1)+2*u:=by
   calc
     _=2*u*((p-1)+1):=by congr 1; omega
     _=_:=by ring
 symm
 apply sum_bij (fun l _=>u+l*(p-1))
 · intro l hl
   have bound:=mem_range.mp hl
   refine mem_filter.mpr ⟨mem_range.mpr ?_,⟨l+1,?_⟩⟩
   · have hh:=Nat.mul_le_mul_right (p-1) (show l≤2*u by omega)
     omega
   · rw [Nat.mul_succ,Nat.mul_comm (p-1) l]
     omega
 · intro l _ m _ eq
   exact Nat.eq_of_mul_eq_mul_right p1 (Nat.add_left_cancel eq)
 · intro j hj
   obtain ⟨top,⟨k,hk⟩⟩:=mem_filter.mp hj
   have bound:=mem_range.mp top
   cases k with
   | zero=>simp at hk; omega
   | succ l =>
     rw [Nat.mul_succ,Nat.mul_comm (p-1) l] at hk
     have eq:u+l*(p-1)=j:=by omega
     refine ⟨l,mem_range.mpr ?_,eq⟩
     by_contra! nl
     have le:=Nat.mul_le_mul_right (p-1) nl
     rw [Nat.add_mul,one_mul] at le
     omega
 · intro _ _; rfl
end aX
end
section
namespace aX
open Finset
variable {p:ℕ} [Fact p.Prime]
theorem lacunary_sum {u:ℕ} (hs:p=3*u+1) :
   (∑ x:Zm p,teich (x*(1-x))^(2*u)) =
     ((p-1:ℕ):Zm (p^2)) *
       ∑ l ∈ range (2*u+1),((2*u*p).choose (u+l*(p-1)):Zm (p^2)):=by
 classical
 have hp:p.Prime:=Fact.out
 have h₂:=hp.two_le
 have hu:0<u:=by omega
 have odd:=hp.odd_of_ne_two (by omega)
 have eu:Even u:=by obtain ⟨v,hv⟩:=odd; exact ⟨u/2,by omega⟩
 let M:=2*u*p
 let C (j:ℕ):Zm (p^2):=((M.choose j:ℕ):Zm (p^2))
 have term (x:Zm p):teich (x*(1-x))^(2*u) =
     ∑ j ∈ range (M+1),((-1:Zm (p^2))^j*C j)*teich x^(2*u+j):=by
   have one:(1-teich x)^p=teich (1-x):=by simp [fi]
   rw [teich_mul,mul_pow,← one,← pow_mul,Nat.mul_comm p (2*u)]
   change teich x^(2*u)*(1-teich x)^M=_
   rw [show 1-teich x=(-teich x)+1 by ring,add_pow,mul_sum]
   apply sum_congr rfl
   intro j _
   rw [show -teich x=(-1:Zm (p^2))*teich x by simp,mul_pow,pow_add]
   simp only [one_pow,mul_one,C]
   ring
 have signs (l:ℕ):Even (u+l*(p-1)) :=
   eu.add ((show Even (p-1) by obtain ⟨v,hv⟩:=odd; exact ⟨v,by omega⟩).mul_left l)
 calc
   _ = ∑ j ∈ range (M+1),((-1:Zm (p^2))^j*C j) * ∑ x:Zm p,teich x^(2*u+j):=by
     simp_rw [term]
     rw [sum_comm]
     simp_rw [mul_sum]
   _ = ∑ j ∈ (range (M+1)).filter (fun j=>p-1∣2*u+j),
       ((-1:Zm (p^2))^j*C j)*((p-1:ℕ):Zm (p^2)):=by
     rw [sum_filter]
     apply sum_congr rfl
     intro j _
     rw [teich_power_sum _ (by omega)]
     split_ifs <;> simp
   _=_:=by
     rw [sum_lacunary_indices hu hs,mul_sum]
     apply sum_congr rfl
     intro l _
     rw [(signs l).neg_one_pow,one_mul,mul_comm]
end aX
end
section
namespace ci
open Finset
theorem off_center {p:ℕ} (hp:p.Prime) (a l j:ℕ) (ha:0<a) (hj:0<j) (hjlt:j<p) :
   ((a*p).choose (l*p+j):Zm (p^2)) =
     (a:Zm (p^2))*((a-1).choose l:Zm (p^2))*(p.choose j:Zm (p^2)):=by
 let:Fact p.Prime:=⟨hp⟩
 obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ha.ne'
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hj.ne'
 have hpp:p-1 < p:=by have:=hp.pos; omega
 have hjp:j<p:=by omega
 let N:=a*p+(p-1)
 let K:=l*p+j
 have digit:N.choose K ≡ (p-1).choose j*a.choose l [MOD p]:=by
   have h:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=N) (k:=K) (p:=p)
   have div (a b:ℕ) (hb:b<p):(a*p+b)/p=a:=by
     rw [Nat.add_comm,Nat.mul_comm a p,Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt hb,zero_add]
   simpa [N,K,Nat.mul_add_mod,Nat.mod_eq_of_lt hjp,Nat.mod_eq_of_lt hpp,div a (p-1) hpp,div l j hjp] using h
 have lift:(p:Zm (p^2))*(N.choose K:Zm (p^2))=(p:Zm (p^2))*((p-1).choose j:Zm (p^2))*(a.choose l:Zm (p^2)):=by
   have h:=digit.mul_left' p
   rw [← pow_two] at h
   have r:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr h
   push_cast at r
   exact r.trans (mul_assoc _ _ _).symm
 have first:(N.choose K:Zm (p^2))*((a+1:ℕ):Zm (p^2))*(p:Zm (p^2)) =
     (((a+1)*p).choose (l*p+(j+1)):Zm (p^2))*((l*p+(j+1):ℕ):Zm (p^2)):=by
   have h:=Nat.add_one_mul_choose_eq N K
   rw [show N+1=(a+1)*p by dsimp [N]; rw [Nat.succ_mul]; have:=hp.pos; omega,
     show K+1=l*p+(j+1) by dsimp [K]; omega] at h
   have hh:N.choose K*(a+1)*p=((a+1)*p).choose (l*p+(j+1))*(l*p+(j+1)):=by
     rw [←h]; ring
   simpa only [Nat.cast_mul] using congrArg (fun x:ℕ=>(x:Zm (p^2))) hh
 have small:(p:Zm (p^2))*((p-1).choose j:Zm (p^2))=(p.choose (j+1):Zm (p^2))*((j+1:ℕ):Zm (p^2)):=by
   have h:=Nat.add_one_mul_choose_eq (p-1) j
   rw [Nat.sub_add_cancel hp.one_le] at h
   simpa only [Nat.cast_mul] using congrArg (fun x:ℕ=>(x:Zm (p^2))) h
 have dz:(p:Zm (p^2))*(p.choose (j+1):Zm (p^2))=0:=by
   have d:=hp.dvd_choose_self (Nat.succ_ne_zero j) hjlt
   change (p:Zm (p^2))*(p.choose (j+1):Zm (p^2))=0
   rw [←Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]
   exact Nat.mul_dvd_mul_left p d
 have unit:IsUnit ((l*p+(j+1):ℕ):Zm (p^2)):=by
   apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide:0<2)).2
   intro h
   have dv:=(Nat.dvd_add_right (dvd_mul_left p l)).mp h
   exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hjlt) dv
 rw [Nat.succ_sub_one]
 apply unit.mul_left_cancel
 push_cast at first small ⊢
 linear_combination first.symm+(↑a+1)*lift+(↑a+1)*(a.choose l:Zm (p^2))*small -
   (l:Zm (p^2))*(↑a+1)*(a.choose l:Zm (p^2))*dz
end ci
end
section
namespace ci
open Finset
theorem middle_pair_sum {R:Type*} [CommRing R] (f:ℕ → R) (u:ℕ)
   (pair : ∀ i≤2*u,f (2*u-i)=f i) :
   ∑ i ∈ range (2*u+1),f i=f u+2*(∑ i ∈ range u,f i):=by
 rw [show 2*u+1=(u+1)+u by omega,sum_range_add,sum_range_succ]
 have last:(∑ i ∈ range u,f (u+1+i)) = ∑ i ∈ range u,f i:=by
   rw [←sum_range_reflect f u]
   apply sum_congr rfl
   intro i hi
   have low:=mem_range.mp hi
   rw [←pair (u+1+i) (by omega)]
   congr 1
   omega
 rw [last]
 ring
theorem paired_filter {p u:ℕ} (hp:p.Prime) (split:p=3*u+1) :
   ∑ l ∈ range (2*u+1),((2*u*p).choose (u+l*(p-1)):Zm (p^2)) =
   ((2*u).choose u:Zm (p^2))+
     4*u*(((p+2*u-1).choose u:Zm (p^2))-((2*u-1).choose u:Zm (p^2))):=by
 have hu:0<u:=by have:=hp.two_le; omega
 have per:(p-1)+1=p:=by have:=hp.pos; omega
 let f (l:ℕ):=((2*u*p).choose (u+l*(p-1)):Zm (p^2))
 have pair (i:ℕ) (hi:i≤2*u):f (2*u-i)=f i:=by
   unfold f
   congr 1
   apply Nat.choose_symm_of_eq_add
   have he:(2*u-i)*(p-1)+i*(p-1)=2*u*(p-1):=by rw [← Nat.add_mul,Nat.sub_add_cancel hi]
   nlinarith only [he,congrArg (2*u*·) per]
 change (∑ l ∈ range (2*u+1),f l)=_
 rw [middle_pair_sum f u pair]
 have cen:f u=((2*u).choose u:Zm (p^2)):=by
   dsimp only [f]
   rw [show u+u*(p-1)=u*p by nlinarith only [congrArg (u*·) per]]
   exact Babbage.middle_zmod hp u
 rw [cen]
 let term (l:ℕ):=(((2*u-1).choose l:ℕ):Zm (p^2))*(p.choose (u-l):ℕ)
 have half:(∑ l ∈ range u,f l)=(2*u)*(∑ l ∈ range u,term l):=by
   rw [mul_sum]
   apply sum_congr rfl
   intro l hl
   have low:=mem_range.mp hl
   dsimp only [f]
   rw [show u+l*(p-1)=l*p+(u-l) by
     have hed:u-l+l=u:=by omega
     nlinarith only [hed,congrArg (l*·) per],off_center hp (2*u) l (u-l) (by omega) (by omega) (by omega)]
   simp [term,Nat.cast_mul,mul_assoc]
 have van:=Nat.add_choose_eq (2*u-1) p u
 rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,show 2*u-1+p=p+2*u-1 by omega] at van
 have hv:(∑ l ∈ range (u+1),term l)=((p+2*u-1).choose u:Zm (p^2)):=by
   simpa only [term,Nat.cast_sum,Nat.cast_mul] using congrArg (fun x:ℕ=>(x:Zm (p^2))) van.symm
 rw [sum_range_succ] at hv
 simp only [term,Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one] at hv
 rw [half]
 change _+2*((2*↑u)*(∑ l ∈ range u,term l))=_
 linear_combination 4*(u:Zm (p^2))*hv
end ci
end
section
open Polynomial Finset
namespace ci
theorem eval_reflect {R:Type*} [CommRing R] (f:R[X]) (q:R) (hq:q^2=0) :
   f.eval q+f.eval (-q)=2*f.eval 0:=by
 induction f using Polynomial.induction_on' with
 | add f g hf hg =>
     simp only [eval_add]
     linear_combination hf+hg
 | monomial n a =>
     simp only [eval_monomial]
     rcases n with _|_ | n
     · simp; ring
     · simp
     · have zz (b:R) (hb:b^2=0):b^(n+1+1)=0:=by
         change b^(n+2)=0
         rw [pow_add,hb,mul_zero]
       simp [zz q hq,zz (-q) (by simpa using hq)]
theorem scaled_choose (a u:ℕ) :
   ∏ j ∈ range u,(a+1+j)=u.factorial*(a+u).choose u:=by
 rw [← Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_factorial_mul_choose]
theorem reflected_choose {p u:ℕ} (hp:p.Prime) (hs:p=3*u+1) :
   ((p+2*u).choose u:Zm (p^2))=((2*u).choose u:Zm (p^2)):=by
 let R:=Zm (p^2)
 let F:R[X]:= ∏ j ∈ range u,(X+C ((u+1+j:ℕ):R))
 have hp0:(p:R)^2=0:=by change (p:Zm (p^2))^2=0; rw [← Nat.cast_pow,ZMod.natCast_self]
 have ev (q:R):F.eval q = ∏ j ∈ range u,(q+((u+1+j:ℕ):R)):=by
   change (Polynomial.evalRingHom q) _=_
   simp only [F,map_prod]
   apply prod_congr rfl
   intro j _
   change Polynomial.eval q (X+C _)=_
   rw [eval_add,eval_X,eval_C]
 have even:Even u:=by
   obtain ⟨k,hk⟩:=hp.odd_of_ne_two (by omega)
   exact ⟨u/2,by omega⟩
 have href:F.eval (-(p:R))=F.eval 0:=by
   rw [ev,ev]
   calc
     _ = ∏ j ∈ range u,((-1:R)*((u+1+(u-1-j):ℕ):R)):=by
       apply prod_congr rfl
       intro j hj
       have lim:=mem_range.mp hj
       have e:u+1+j+(u+1+(u-1-j))=p:=by omega
       have ec:=congrArg (fun k:ℕ=>(k:R)) e
       push_cast at ec ⊢
       linear_combination ec
     _=_:=by rw [prod_mul_distrib,prod_const,card_range,even.neg_one_pow,one_mul]; simpa only [zero_add] using prod_range_reflect (fun j=>((u+1+j:ℕ):R)) u
 have eq:=eval_reflect F (p:R) hp0
 rw [href] at eq
 have same:F.eval (p:R)=F.eval 0:=by linear_combination eq
 rw [ev,ev] at same
 have lprod (q:ℕ):(∏ j ∈ range u,((q:R)+((u+1+j:ℕ):R))) =
     (u.factorial:R)*((q+u+u).choose u:R):=by
   have h:=congrArg (fun t:ℕ=>(t:R)) (scaled_choose (q+u) u)
   dsimp only [R] at h ⊢
   simp only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,add_assoc] at h ⊢
   exact h
 have h0:=lprod 0
 simp only [Nat.cast_zero,zero_add] at h0 same
 rw [lprod p,h0] at same
 have fac:IsUnit (u.factorial:Zm (p^2)) :=
   (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (by rw [hp.dvd_factorial]; omega)
 exact fac.mul_left_cancel (by simpa only [two_mul,add_assoc] using same)
theorem dN (n k:ℕ) (hk:k<n) :
   n*(n-1).choose k=(n-k)*n.choose k:=by
 have h:=Nat.add_one_mul_choose_eq (n-1) (n-1-k)
 rw [show n-1+1=n by omega,Nat.choose_symm (by omega:k ≤ n-1),
   show n-1-k+1=n-k by omega,Nat.choose_symm (by omega:k≤n),Nat.mul_comm _ (n-k)] at h
 exact h
theorem vandermonde_correction {p u:ℕ} (hp:p.Prime) (hs:p=3*u+1) :
   (4*u:Zm (p^2))*(((p+2*u-1).choose u:Zm (p^2)) - ((2*u-1).choose u:Zm (p^2))) =
     (p:Zm (p^2))*((2*u).choose u:Zm (p^2)):=by
 have hp2:=hp.two_le
 have u0:0<u:=by omega
 have h1:=congrArg (fun x:ℕ=>(x:Zm (p^2))) (dN (p+2*u) u (by omega))
 have h2:=congrArg (fun x:ℕ=>(x:Zm (p^2))) (dN (2*u) u (by omega))
 rw [show p+2*u-u=p+u by omega] at h1
 rw [show 2*u-u=u by omega] at h2
 push_cast at h1 h2
 rw [reflected_choose hp hs] at h1
 have unit:IsUnit ((p+2*u:ℕ):Zm (p^2)) :=
   (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (by
     rw [Nat.dvd_add_right dvd_rfl]
     exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
 apply unit.mul_left_cancel
 push_cast
 have z:(p:Zm (p^2))^2=0:=by rw [← Nat.cast_pow,ZMod.natCast_self]
 linear_combination 4*(u:Zm (p^2))*h1 - 2*((p:Zm (p^2))+2*u)*h2 - (((2*u).choose u:Zm (p^2)))*z
end ci
end
section
namespace ci
open Finset
theorem filter_evaluation {p u:ℕ} (hp:p.Prime) (split:p=3*u+1) :
   ((p:Zm (p^2))-1) *
       (∑ l ∈ range (2*u+1),((2*u*p).choose (u+l*(p-1)):Zm (p^2))) =
     -((2*u).choose u:Zm (p^2)):=by
 rw [paired_filter hp split,vandermonde_correction hp split]
 have nil:(p:Zm (p^2))^2=0:=by rw [←Nat.cast_pow,ZMod.natCast_self]
 linear_combination ((2*u).choose u:Zm (p^2))*nil
end ci
end
section
namespace df
open Finset aX bd
variable {p u:ℕ} [Fact p.Prime]
theorem dM (a:Zm p) (ha:(4:Zm p)^u*a≠1):Even (count p u a):=by
 classical
 let S:= ↥(univ.filter fun x:Zm p=>weight u x=a)
 have eqn (x:S):weight u x.val=a:=(mem_filter.mp x.property).2
 let F:Function.End S:=fun x=>⟨1-x.val,mem_filter.mpr ⟨mem_univ _,by
   rw [weight,sub_sub_cancel,mul_comm,← weight,eqn]⟩⟩
 have iter:F^2=1:=by
   funext x
   exact Subtype.ext (sub_sub_cancel 1 x.val)
 have empty:IsEmpty (Function.fixedPoints F):=by
   refine ⟨fun x=> ?_⟩
   have fixed:1-x.val.val=x.val.val:=congrArg Subtype.val x.property
   have one:4*(x.val.val*(1-x.val.val))=1:=by
     have h:2*x.val.val=1:=by linear_combination -fixed
     linear_combination (-2*x.val.val+1)*h
   apply ha
   rw [←eqn x.val,weight,←mul_pow,one,one_pow]
 have card:=Equiv.Perm.card_fixedPoints_modEq (p:=2) (n:=1)
     (f:=F) (by simpa only [pow_one] using iter)
 have z:Fintype.card (Function.fixedPoints F)=0:= @Fintype.card_eq_zero _ _ empty
 rw [z,Fintype.card_coe] at card
 exact even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp card)
theorem color_norm (hp:p.Prime) (hs:p=3*u+1) (r:Zm p) (hr:r^3=1) (hne:r≠1) :
   let A:ℤ:=count p u 1
   let B:ℤ:=count p u r
   let C:ℤ:=count p u (r^2)
   A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ):=by
 intro A B C
 have collision:=color_collision hp hs r hr hne
 have hp2:=hp.two_le
 have part:A+B+C=(p:ℤ)-2:=by
   have h:(↑(count p u 1+count p u r+count p u (r^2)):ℤ) = ↑(p-2):=by
     exact_mod_cast count_partition u hs r hr hne
   push_cast [hp2] at h
   exact h
 change 3*(A^2+B^2+C^2)=_ at collision
 have sqpart:=congrArg (fun k:ℤ=>k^2) part
 nlinarith only [collision,sqpart]
theorem binomial_jacobi (hp:p.Prime) (hs:p=3*u+1) :
   (∑ t:Zm p,teich (t*(1-t))^(2*u))= -((2*u).choose u:Zm (p^2)):=by
 have h:=lacunary_sum hs
 rwa [Nat.cast_sub hp.one_le,Nat.cast_one,ci.filter_evaluation hp hs] at h
end df
end
section
namespace df
theorem wedge_zero {p a b x y:ℤ} (hp:0 < p)
   (ha:a^2+3*b^2=p) (hx:x^2+3*y^2=p)
   (hd:p ∣ a*y-x*b):a*y-x*b=0:=by
 apply Int.eq_zero_of_abs_lt_dvd hd
 by_contra! h
 have bound:=mul_self_le_mul_self hp.le h
 rw [←sq,←sq,sq_abs] at bound
 have norm:3*(a*y-x*b)^2+(a*x+3*b*y)^2=p^2:=by
   calc
     _=(a^2+3*b^2)*(x^2+3*y^2):=by ring
     _=_:=by rw [ha,hx]; ring
 nlinarith only [norm,bound,sq_nonneg (a*x+3*b*y),sq_pos_of_pos hp]
theorem iX {p:ℕ} (hp:p.Prime) {a b x y:ℤ}
   (ha:a^2+3*b^2=(p:ℤ)) (hx:x^2+3*y^2=(p:ℤ)):a^2=x^2:=by
 have pos:(0:ℤ) < p:=by exact_mod_cast hp.pos
 have prod:(p:ℤ) ∣ (a*y-x*b)*(a*y+x*b):=by
   refine ⟨y^2-b^2, ?_⟩
   linear_combination y^2*ha - b^2*hx
 have eq:(a*y)^2=(x*b)^2:=by
   rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd prod with minus | plus
   · rw [sub_eq_zero.mp (wedge_zero pos ha hx minus)]
   · have hneg:a^2+3*(-b)^2=(p:ℤ):=by simpa using ha
     have hd:(p:ℤ) ∣ a*y-x*(-b):=by simpa using plus
     rw [sub_eq_zero.mp (wedge_zero pos hneg hx hd)]
     ring
 apply mul_left_cancel₀ pos.ne'
 linear_combination 3*eq+x^2*ha - a^2*hx
theorem square_of_color_norm {p:ℕ} (hp:p.Prime) {A B C x y:ℤ}
   (hn:A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ)) (he:Even (B-C))
   (hx:x^2+3*y^2=(p:ℤ)):(2*A-B-C)^2=4*x^2:=by
 obtain ⟨b,hb⟩:=he
 have hB:B=C+2*b:=by omega
 subst B
 have ha:(A-C-b)^2+3*b^2=(p:ℤ):=by linear_combination hn
 have hs:=iX hp ha hx
 linear_combination 4*hs
end df
end
section
namespace df
open aX bd Finset
variable {p u:ℕ} [Fact p.Prime]
omit [Fact p.Prime] in
theorem color_square {A B C x y:ℤ} (hp:p.Prime) (hn:A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ))
   (he:Even (B-C)) (rep:x^2+3*y^2=(p:ℤ)) (z:(Zm (p^2))) (hz:z^2+z+1=0)
   (nil:((A:(Zm (p^2)))+(B:(Zm (p^2)))*z+(C:(Zm (p^2)))*z^2)^2=0) :
   ((A:(Zm (p^2)))+(B:(Zm (p^2)))*z^2+(C:(Zm (p^2)))*z)^2=4*(x:(Zm (p^2)))^2-2*(p:(Zm (p^2))):=by
 obtain ⟨sum,prod⟩:=cubic_sum_norm z (A:(Zm (p^2))) (B:(Zm (p^2))) (C:(Zm (p^2))) hz
 have tr:=congrArg (Int.castRingHom (Zm (p^2))) (square_of_color_norm hp hn he rep)
 have norm:=congrArg (Int.castRingHom (Zm (p^2))) hn
 simp only [map_pow,map_mul,map_sub,map_add,map_ofNat,map_natCast] at tr norm
 change (2*(A:(Zm (p^2)))-B-C)^2=4*(x:(Zm (p^2)))^2 at tr
 change (A:(Zm (p^2)))^2+B^2+C^2-A*B-B*C-C*A=(p:(Zm (p^2))) at norm
 rw [←sum] at tr
 linear_combination tr - nil - 2*prod - 2*norm
theorem with_root (hp:p.Prime) (hs:p=3*u+1) (x y:ℤ) (rep:x^2+3*y^2=(p:ℤ))
   (r:Zm p) (hr:r^3=1) (hne:r≠1) (ht:(4:Zm p)^u=1 ∨ (4:Zm p)^u=r) :
   teich ((4:Zm p)^u)*((2*u).choose u:(Zm (p^2)))^2=4*(x:(Zm (p^2)))^2-2*(p:(Zm (p^2))):=by
 let A:ℤ:=count p u 1
 let B:ℤ:=count p u r
 let C:ℤ:=count p u (r^2)
 let z:=teich r
 obtain ⟨hc,hq⟩:=primitive_cubic_lift hr hne
 have hc' : z^3=1:=hc
 have four:z^4=z:=by rw [pow_succ z 3,hc',one_mul]
 have nil:((A:(Zm (p^2)))+B*z+C*z^2)^2=0:=by
   apply hX
   have pv:=weighted_fibers hs r hr hne id rfl
   have ss:=primary_sum hp hs
   simp only [id_eq,weight,mul_pow,mul_one] at pv
   rw [ss] at pv
   simpa [A,B,C,z,gG] using pv.symm
 have jac:(A:(Zm (p^2)))+B*z^2+C*z = -((2*u).choose u:(Zm (p^2))):=by
   have v:=weighted_fibers hs r hr hne (fun w=>teich w^2) (by simp)
   have e : ∀ t:Zm p,teich (weight u t)^2=teich (t*(1-t))^(2*u):=by
     intro t
     simp only [weight,gG,←pow_mul,Nat.mul_comm]
   simp_rw [e] at v
   rw [binomial_jacobi hp hs] at v
   simpa only [A,B,C,z,Int.cast_natCast,teich_one,one_pow,mul_one,gG,←pow_mul,
     (show 2*2=4 by decide),four] using v.symm
 have norm:=color_norm hp hs r hr hne
 change A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ) at norm
 obtain ⟨_,_,s1,_⟩:=dt hr hne
 rcases ht with t|t
 · have be:Even B:=by exact (Int.even_coe_nat _).mpr <| dM (u:=u) r (by simpa only [t,one_mul] using hne)
   have ce:Even C:=by exact (Int.even_coe_nat _).mpr <| dM (p:=p) (u:=u) (r^2) (by simpa only [t,one_mul] using s1)
   have a:=color_square hp norm (be.sub ce) rep z hq nil
   rw [t,teich_one,one_mul,←neg_sq ((2*u).choose u:(Zm (p^2))),←jac]
   exact a
 · have ae:Even A:=by exact (Int.even_coe_nat _).mpr <| dM (u:=u) (1:Zm p) (by simpa only [t,mul_one] using hne)
   have be:Even B:=by
     exact (Int.even_coe_nat _).mpr <| dM (u:=u) r (by simpa only [t,←pow_two] using s1)
   have hnorm:C^2+A^2+B^2-C*A-A*B-B*C=(p:ℤ):=by linear_combination norm
   have rotate:z*((A:(Zm (p^2)))+B*z+C*z^2)=(C:(Zm (p^2)))+A*z+B*z^2:=by linear_combination (C:(Zm (p^2)))*hc'
   have rotate' : z^2*((A:(Zm (p^2)))+B*z^2+C*z)=(C:(Zm (p^2)))+A*z^2+B*z:=by
     linear_combination (C:(Zm (p^2)))*hc' + (B:(Zm (p^2)))*four
   have ni:((C:(Zm (p^2)))+A*z+B*z^2)^2=0:=by rw [←rotate,mul_pow,nil,mul_zero]
   have a:=color_square hp hnorm (ae.sub be) rep z hq ni
   rw [←rotate',jac,mul_pow,←pow_mul,(show 2*2=4 by decide),four,neg_sq] at a
   rwa [t]
theorem cm_scalar_sq (hp:p.Prime) (hs:p=3*u+1) (x y:ℤ) (rep:x^2+3*y^2=(p:ℤ)) :
   teich ((4:Zm p)^u)*((2*u).choose u:(Zm (p^2)))^2=4*(x:(Zm (p^2)))^2-2*(p:(Zm (p^2))):=by
 by_cases t:(4:Zm p)^u=1
 · obtain ⟨r,hr,hne⟩:=exists_root u hs
   exact with_root hp hs x y rep r hr hne (Or.inl t)
 · have pos:=hp.one_lt
   have fourNe:(4:Zm p)≠0:=by
     intro eq
     have dvd:=(ZMod.natCast_eq_zero_iff 4 p).mp eq
     have div:p ∣ 2:=hp.dvd_of_dvd_pow (n:=2) (by simpa using dvd)
     have le:=Nat.le_of_dvd (by decide:0<2) div
     omega
   have cube:((4:Zm p)^u)^3=1:=by rw [←pow_mul,show u*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one fourNe]
   exact with_root hp hs x y rep _ cube t (Or.inr rfl)
end df
end
section
namespace aG
open Finset
theorem shifted_choose_diff (r k j:ℕ) :
   (fwdDiff 1)^[k] (fun t:ℕ=>(t.choose r:ℤ)) j =
   if k≤r then (j.choose (r-k):ℤ) else 0:=by
 induction k generalizing j with
 | zero=>simp
 | succ k ih =>
   rw [Function.iterate_succ_apply']
   change (fwdDiff 1)^[k] (fun t:ℕ=>(t.choose r:ℤ)) (j+1) -
     (fwdDiff 1)^[k] (fun t:ℕ=>(t.choose r:ℤ)) j=_
   rw [ih,ih]
   rcases lt_trichotomy k r with hk | rfl | hk
   · simp only [if_pos hk.le,if_pos (by omega:k+1 ≤ r)]
     rw [show r-k=(r-(k+1))+1 by omega,Nat.choose_succ_succ']
     push_cast
     ring
   · simp
   · simp [show ¬k ≤ r by omega,show ¬k+1 ≤ r by omega]
theorem shift_choose (r k j:ℕ) :
   ∑ t ∈ range (k+1),(k.choose t:ℤ)*(-1)^(k-t)*((j+t).choose r:ℤ) =
     if k≤r then (j.choose (r-k):ℤ) else 0:=by
 have eq:=shifted_choose_diff r k j
 rw [fwdDiff_iter_eq_sum_shift] at eq
 simpa [smul_eq_mul,mul_comm] using eq
theorem shift_expansion {R:Type*} [CommRing R] (w:ℕ → R) (s:Finset ℕ) (k:ℕ) :
   ∑ t ∈ range (k+1),(k.choose t:R)*(-1)^(k-t)*(∑ j ∈ s,w j*((j+t).choose (3*j):R)) =
     ∑ j ∈ s,w j*(if k≤3*j then (j.choose (3*j-k):R) else 0):=by
 simp_rw [mul_sum]
 rw [sum_comm]
 apply sum_congr rfl
 intro j _
 have he:=congrArg (Int.castRingHom R) (shift_choose (3*j) k j)
 by_cases hc:k ≤ 3*j <;> simp only [hc,if_true,if_false,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast,map_zero] at he ⊢ <;> rw [←he,mul_sum] <;> apply sum_congr rfl <;> intro t _ <;> ring
end aG
end
section
namespace fD
def lBack (N k:ℚ):ℚ:=(N-k)^3 / (2*N^2*(2*(N-k)-1))
def lStep (N k:ℚ):ℚ:=(2*k+1)*(N-k)^3 / ((k+1)^3*(2*(N-k)-1))
def lCert (N k:ℚ):ℚ :=
 k^3*(4*k^3-18*k^2*N+6*k^2+26*k*N^2-15*k*N-12*N^3+10*N^2) /
 (N^2*(2*(N-k)-1))
def rBack (N k:ℚ):ℚ:=(N-2*k)/(4*(N+k))
def rStep (N k:ℚ):ℚ:=(2*k+1)*(N+k+1)*(N-2*k)*(N-2*k-1)/(8*(k+1)^4)
def rCert (N k:ℚ):ℚ:= -12*k^4*(3*N-2)/((k+N)*(k+N-1))
theorem odd_ne (a b:ℕ):2*((a:ℚ) - b) - 1 ≠ 0:=by
 exact_mod_cast (show 2*((a:ℤ) - b) - 1 ≠ 0 by omega)
theorem l_identity (n k:ℕ) :
   let N:ℚ:=n+2
   let K:ℚ:=k
   N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*lBack N K +
     64*(N-1)^3*lBack (N-1) K*lBack N K =
     lCert N (K+1)*lStep N K - lCert N K:=by
 dsimp only
 have a:(2:ℚ)*((n+2:ℕ)- (k:ℚ))-1 ≠ 0:=odd_ne (n+2) k
 have b:(2:ℚ)*((n+1:ℕ)- (k:ℚ))-1 ≠ 0:=odd_ne (n+1) k
 push_cast at a b
 have c:(2:ℚ)*((n+2)-(k+1))-1 ≠ 0:=by convert b using 1; ring
 have e:(2:ℚ)*((n+2)-1-k)-1 ≠ 0:=by convert b using 1; ring
 have n0:(n:ℚ)+2 ≠ 0:=by positivity
 have n1:(n:ℚ)+2-1 ≠ 0:=by linarith [Nat.cast_nonneg (α:=ℚ) n]
 have k1:(k:ℚ)+1 ≠ 0:=by positivity
 unfold lBack lStep lCert
 field_simp [a,b,c,e,n0,n1,k1]
 ring
theorem r_identity (n k:ℕ) :
   let N:ℚ:=n+2
   let K:ℚ:=k
   N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*rBack N K +
     64*(N-1)^3*rBack (N-1) K*rBack N K =
     rCert N (K+1)*rStep N K - rCert N K:=by
 dsimp only
 have n0:(n:ℚ)+2+k ≠ 0:=by positivity
 have n1:(n:ℚ)+2-1+k ≠ 0:=by linarith [Nat.cast_nonneg (α:=ℚ) n,Nat.cast_nonneg (α:=ℚ) k]
 have k0:(k:ℚ)+(n+2) ≠ 0:=by positivity
 have k1:(k:ℚ)+(n+2)-1 ≠ 0:=by linarith [Nat.cast_nonneg (α:=ℚ) n,Nat.cast_nonneg (α:=ℚ) k]
 have k2:(k:ℚ)+1+(n+2) ≠ 0:=by positivity
 have k3:(k:ℚ)+1+(n+2)-1 ≠ 0:=by linarith [Nat.cast_nonneg (α:=ℚ) n,Nat.cast_nonneg (α:=ℚ) k]
 have k4:(k:ℚ)+1 ≠ 0:=by positivity
 unfold rBack rStep rCert
 field_simp [n0,n1,k0,k1,k2,k3,k4]
 ring
end fD
end
section
namespace fD
def dq (n k:ℕ):ℚ :=
 (n.choose k:ℚ)^2*((2*n-2*k).choose (n-k):ℚ)*((2*k).choose k:ℚ)
theorem jH {n k:ℕ} (h:n < k):dq n k=0:=by
 simp [dq,Nat.choose_eq_zero_of_lt h]
def fac (k:ℕ):ℚ:=(k.factorial:ℚ)
def core (k:ℕ):ℚ:=(k.centralBinom:ℚ) / fac k^2
theorem fac_ne (k:ℕ):fac k ≠ 0:=by
 unfold fac
 exact_mod_cast Nat.factorial_ne_zero k
theorem fac_succ (k:ℕ):fac (k+1)=((k:ℚ)+1)*fac k:=by
 simp [fac,Nat.factorial_succ]
theorem core_succ (k:ℕ) :
   core (k+1)=(2*(2*(k:ℚ)+1)/((k:ℚ)+1)^3)*core k:=by
 have eq:((k:ℚ)+1)*((k+1).centralBinom:ℚ) =
     2*(2*(k:ℚ)+1)*(k.centralBinom:ℚ):=by
   exact_mod_cast Nat.succ_mul_centralBinom_succ k
 have cent:((k+1).centralBinom:ℚ) =
     2*(2*(k:ℚ)+1)*(k.centralBinom:ℚ)/((k:ℚ)+1) :=
   (eq_div_iff (by positivity)).2 (by rw [mul_comm]; exact eq)
 rw [core,core,fac_succ,cent]
 field_simp [fac_ne,show (k:ℚ)+1≠0 by positivity]
theorem domb_at (k t:ℕ) :
   dq (k+t) k=fac (k+t)^2*core k*core t:=by
 have eq:=Nat.choose_mul_factorial_mul_factorial (show k ≤ k+t by omega)
 rw [show k+t-k=t by omega] at eq
 have choose:((k+t).choose k:ℚ)=fac (k+t)/(fac k*fac t):=by
   apply (eq_div_iff (mul_ne_zero (fac_ne _) (fac_ne _))).2
   simpa [fac,mul_assoc] using congrArg (fun x:ℕ=>(x:ℚ)) eq
 unfold dq core
 rw [choose,show 2*(k+t)-2*k=2*t by omega,show k+t-k=t by omega]
 change _=_*((2*k).choose k / fac k^2)*((2*t).choose t / fac t^2)
 ring
theorem domb_back (n k:ℕ) :
   dq n k=lBack ((n:ℚ)+1) k*dq (n+1) k:=by
 by_cases h:k ≤ n
 · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le h
   rw [domb_at,show k+t+1=k+(t+1) by omega,domb_at,core_succ,← Nat.add_assoc,fac_succ]
   unfold lBack
   push_cast
   rw [show (k:ℚ)+t+1-k=t+1 by ring]
   rw [show (2:ℚ)*(t+1)-1=2*t+1 by ring]
   have den:(2:ℚ)*t+1 ≠ 0:=by positivity
   field_simp [den,show (k:ℚ)+t+1≠0 by positivity,show (t:ℚ)+1≠0 by positivity]
 · rw [jH (by omega)]
   by_cases b:n+1<k
   · rw [jH b,mul_zero]
   · obtain rfl:k=n+1:=by omega
     simp [lBack]
theorem domb_step (n k:ℕ) :
   dq n (k+1)=lStep n k*dq n k:=by
 by_cases h:k+1 ≤ n
 · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le h
   rw [domb_at,show k+1+t=k+(t+1) by omega,domb_at,core_succ k,core_succ t]
   unfold lStep
   push_cast
   rw [show (k:ℚ)+(t+1)-k=t+1 by ring]
   rw [show (2:ℚ)*(t+1)-1=2*t+1 by ring]
   have den:(2:ℚ)*t+1 ≠ 0:=by positivity
   field_simp [den,show (k:ℚ)+1≠0 by positivity,show (t:ℚ)+1≠0 by positivity]
 · rw [jH (by omega)]
   by_cases b:n<k
   · rw [jH b,mul_zero]
   · obtain rfl:k=n:=by omega
     simp [lStep]
end fD
end
section
namespace bk
abbrev ax (j:ℕ):ℕ:=(2*j).choose j^2*(3*j).choose j
theorem cy {p j:ℕ} (hp:p.Prime) (hj:j < p) (h:p ≤ 2*j) :
   p^2 ∣ ax j:=by
 have dvd:p ∣ (2*j).choose j:=hp.dvd_choose hj (by omega) h
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dvd 2) _
theorem cQ {p j:ℕ} (hp:p.Prime) (lo:2*j < p) (hi:p ≤ 3*j) :
   p ∣ ax j:=by
 have dvd:p ∣ (3*j).choose j:=hp.dvd_choose (by omega) (by omega) hi
 exact dvd_mul_of_dvd_right dvd _
end bk
end
section
namespace fD
open bk
def dE (N k:ℕ):ℚ :=
 (4:ℚ)^(N - 2*k)*(ax k:ℚ)*((N+k).choose (3*k):ℚ)
theorem jg {N k:ℕ} (h:N < 2*k):dE N k=0:=by
 simp [dE,Nat.choose_eq_zero_of_lt (show N+k < 3*k by omega)]
def F (k:ℕ):ℚ:=(k.factorial:ℚ)
theorem F_ne (k:ℕ):F k ≠ 0:=by
 unfold F
 exact_mod_cast Nat.factorial_ne_zero k
theorem F_succ (k:ℕ):F (k+1)=(k+1:ℚ)*F k:=by
 simp [F,Nat.factorial_succ]
theorem chooseF (k t:ℕ):((k+t).choose k:ℚ)=F (k+t) / (F k*F t):=by
 have eq:=Nat.choose_mul_factorial_mul_factorial (show k ≤ k+t by omega)
 rw [show k+t-k=t by omega] at eq
 apply (eq_div_iff (mul_ne_zero (F_ne _) (F_ne _))).2
 simpa [F,mul_assoc] using congrArg (fun m:ℕ=>(m:ℚ)) eq
theorem sun_at (k t:ℕ):dE (2*k+t) k =
   (4:ℚ)^t*F (2*k)*F (3*k+t) / (F k^5*F t):=by
 unfold dE ax
 rw [show 2*k+t-2*k=t by omega,show 2*k+t+k=3*k+t by omega]
 push_cast
 rw [show (2*k).choose k=(k+k).choose k by congr 1; omega,
     show (3*k).choose k=(k+2*k).choose k by congr 1; omega,
     chooseF k k,chooseF k (2*k),chooseF (3*k) t,
     show k+k=2*k by omega,show k+2*k=3*k by omega]
 field_simp [F_ne]
theorem sun_back (N k:ℕ):dE N k =
   ((N:ℚ)+1-2*k) / (4*((N:ℚ)+1+k))*dE (N+1) k:=by
 by_cases active:2*k ≤ N
 · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le active
   rw [show 2*k+t+1=2*k+(t+1) by omega,sun_at k t,sun_at k (t+1),
     show 3*k+(t+1)=(3*k+t)+1 by omega,F_succ (3*k+t),F_succ t,pow_succ]
   push_cast
   have nz:4*(2*(k:ℚ)+t+1+k) ≠ 0:=by positivity
   field_simp [nz,F_ne]
   ring
 · rw [jg (by omega)]
   by_cases before:N+1<2*k
   · rw [jg before,mul_zero]
   · have edge:(N:ℚ)+1=2*k:=by exact_mod_cast (show N+1=2*k by omega)
     rw [edge,sub_self,zero_div,zero_mul]
theorem sun_step (N k:ℕ):dE N (k+1) =
   (2*(k:ℚ)+1)*((N:ℚ)+k+1)*((N:ℚ)-2*k)*((N:ℚ)-2*k-1) /
     (8*((k:ℚ)+1)^4)*dE N k:=by
 by_cases active:2*(k+1) ≤ N
 · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le active
   rw [sun_at (k+1) t,show 2*(k+1)+t=2*k+(t+2) by omega,sun_at k (t+2),
     show 2*(k+1)=2*k+1+1 by omega,show 3*(k+1)+t=(3*k+(t+2))+1 by omega,
     F_succ (2*k+1),F_succ (2*k),F_succ (3*k+(t+2)),F_succ k,F_succ (t+1),F_succ t,
     pow_add (4:ℚ) t 2]
   push_cast
   field_simp [F_ne,show (k:ℚ)+1≠0 by positivity,show (t:ℚ)+1≠0 by positivity,
     show (t:ℚ)+1+1≠0 by positivity]
   ring
 · rw [jg (by omega)]
   by_cases before:N<2*k
   · rw [jg before,mul_zero]
   · have edge:(N:ℚ)=2*k ∨ (N:ℚ)=2*k+1:=by
       rcases (show N=2*k ∨ N=2*k+1 by omega) with h | h
       · left; exact_mod_cast h
       · right; exact_mod_cast h
     rcases edge with edge | edge <;> rw [edge] <;> ring
end fD
end
section
namespace fD
open Finset
def row (T:ℕ → ℕ → ℚ) (n:ℕ):ℚ:= ∑ k ∈ range (n+1),T n k
theorem row_pad (T:ℕ → ℕ → ℚ) (support : ∀ {n k},n<k → T n k=0)
   (n m:ℕ) (hm:n < m):row T n = ∑ k ∈ range m,T n k:=by
 unfold row
 apply sum_subset (range_subset_range.mpr hm)
 intro k _ hout
 apply support
 simpa using hout
theorem row_recurrence (T:ℕ → ℕ → ℚ) (B S R:ℚ → ℚ → ℚ)
   (back : ∀ n k:ℕ,T n k=B ((n:ℚ)+1) k*T (n+1) k)
   (step : ∀ n k:ℕ,T n (k+1)=S n k*T n k)
   (support : ∀ {n k:ℕ},n<k → T n k=0)
   (initial : ∀ n:ℕ,R ((n:ℚ)+2) 0=0)
   (cert : ∀ n k:ℕ,let N:ℚ:=n+2; let K:ℚ:=k
     N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*B N K+64*(N-1)^3*B (N-1) K*B N K =
       R N (K+1)*S N K - R N K) (n:ℕ) :
   ((n:ℚ)+2)^3*row T (n+2) - 2*(2*((n:ℚ)+2)-1)*(5*((n:ℚ)+2)*((n:ℚ)+2-1)+2)*row T (n+1) +
     64*((n:ℚ)+2-1)^3*row T n=0:=by
 let N:ℚ:=n+2
 let G (k:ℕ):=R N k*T (n+2) k
 have single (k:ℕ):N^3*T (n+2) k - 2*(2*N-1)*(5*N*(N-1)+2)*T (n+1) k +
     64*(N-1)^3*T n k=G (k+1)-G k:=by
   have b1:T (n+1) k=B N k*T (n+2) k:=by
     have eq:(((n+1:ℕ):ℚ)+1)=N:=by simp [N]; ring
     rw [back (n+1) k,eq]
   have b0:T n k=B (N-1) k*T (n+1) k:=by
     rw [show N-1=(n:ℚ)+1 by dsimp [N]; ring,← back]
   have st:T (n+2) (k+1)=S N k*T (n+2) k:=by simpa [N] using step (n+2) k
   unfold G
   rw [b0,b1,st]
   push_cast
   have h:=cert n k
   change N^3 - 2*(2*N-1)*(5*N*(N-1)+2)*B N k+64*(N-1)^3*B (N-1) k*B N k =
     R N ((k:ℚ)+1)*S N k - R N k at h
   linear_combination T (n+2) k*h
 change N^3*row T (n+2) - 2*(2*N-1)*(5*N*(N-1)+2)*row T (n+1)+64*(N-1)^3*row T n=0
 rw [row_pad T support (n+2) (n+3) (by omega),row_pad T support (n+1) (n+3) (by omega),
   row_pad T support n (n+3) (by omega),mul_sum,mul_sum,mul_sum,
   ← sum_sub_distrib,← sum_add_distrib]
 simp_rw [single]
 rw [sum_range_sub]
 simp [G,N,initial,support (show n+2<n+3 by omega)]
end fD
end
section
namespace cm
open Finset aQ bk
def eR:Prop:= ∀ k:ℕ,domb k = ∑ j ∈ range (k / 2+1),
 (4:ℤ)^(k - 2*j)*(ax j:ℤ)*((k+j).choose (3*j):ℤ)
theorem scaled_expand (sun:eR) {p k:ℕ} (hp:0 < p) (hk:k ≤ 2*(p - 1)) :
   (4:ℤ)^(2*(p - 1) - k)*domb k = ∑ j ∈ range p,
     ((4:ℤ)^(2*(p - 1) - 2*j)*(ax j:ℤ)) *
       ((j+k).choose (3*j):ℤ):=by
 rw [sun k,mul_sum]
 let f (j:ℕ):ℤ:=(4:ℤ)^(2*(p - 1) - 2*j) *
   (ax j:ℤ)*((j+k).choose (3*j):ℤ)
 trans ∑ j ∈ range (k / 2+1),f j
 · apply sum_congr rfl
   intro j hj
   have bound:=mem_range.mp hj
   have exponents:2*(p - 1) - k+(k - 2*j)=2*(p - 1) - 2*j:=by omega
   simp only [f,← mul_assoc,← pow_add,exponents,Nat.add_comm k j]
 · apply sum_subset (range_subset_range.mpr (by omega))
   intro j _ hj
   have bound:k / 2+1 ≤ j:=by simpa using hj
   have fe:(j+k).choose (3*j)=0:=Nat.choose_eq_zero_of_lt (by omega)
   simp [f,fe]
end cm
end
section
namespace fD
open Finset bk
theorem rows_equal : ∀ n,row dq n=row dE n:=by
 refine Nat.twoStepInduction ?_ ?_ ?_
 · norm_num [row,Finset.sum_range_succ,dq,dE,ax,Nat.choose]
 · norm_num [row,Finset.sum_range_succ,dq,dE,ax,Nat.choose]
 intro n h₀ h₁
 have left:=row_recurrence dq lBack lStep lCert domb_back domb_step
   (fun h=>jH h) (by intro i; simp [lCert]) l_identity n
 have right:=row_recurrence dE rBack rStep rCert sun_back sun_step
   (fun h=>jg (by omega)) (by intro i; simp [rCert]) r_identity n
 rw [h₀,h₁] at left
 have nz:((n:ℚ)+2)^3 ≠ 0:=by positivity
 apply mul_left_cancel₀ nz
 linarith only [left,right]
theorem row_sun (n:ℕ) :
   row dE n = ∑ k ∈ range (n/2+1),dE n k:=by
 unfold row
 symm
 apply sum_subset (range_subset_range.mpr (by omega))
 intro k _ hk
 have bound:n/2+1≤k:=by simpa using hk
 exact jg (by omega)
open aQ
theorem gF:cm.eR:=by
 intro n
 have eq:=rows_equal n
 rw [row_sun] at eq
 unfold domb
 exact_mod_cast (show
     (∑ k ∈ range (n+1),(n.choose k:ℚ)^2*((2*n-2*k).choose (n-k):ℚ) *
         ((2*k).choose k:ℚ)) =
      ∑ k ∈ range (n/2+1),(4:ℚ)^(n-2*k)*(ax k:ℚ) *
        ((n+k).choose (3*k):ℚ) from eq)
end fD
end
section
namespace aG
open Finset bk aQ
def v (p k:ℕ):ℤ :=
 ∑ j ∈ range p,((4:ℤ)^(2*(p-1)-2*j)*(ax j:ℤ))*
   (if k≤3*j then (j.choose (3*j-k):ℤ) else 0)
theorem registered_shift {p k:ℕ} (hp:0<p) (hk:k≤2*(p-1)) :
   ∑ t ∈ range (k+1),(k.choose t:ℤ)*(-1)^(k-t)*((4:ℤ)^(2*(p-1)-t)*domb t)=v p k:=by
 unfold v
 rw [←shift_expansion]
 apply sum_congr rfl
 intro t ht
 rw [cm.scaled_expand fD.gF hp (by have:=mem_range.mp ht; omega)]
theorem p_dvd_weight {p j:ℕ} (hp:p.Prime) (hj:j<p) (h:p≤3*j) :
   (p:ℤ) ∣ (ax j:ℤ):=by
 by_cases he:p≤2*j
 · exact_mod_cast (dvd_pow_self p (by decide:(2:ℕ)≠0)).trans (cy hp hj he)
 exact_mod_cast cQ hp (by omega) h
theorem tail_dvd {p k:ℕ} (hp:p.Prime) (hk:p≤k):(p:ℤ) ∣ v p k:=by
 apply Finset.dvd_sum
 intro j hj
 by_cases h:k≤3*j
 · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (p_dvd_weight hp (mem_range.mp hj) (by omega)) _) _
 simp [h]
theorem split_head {p u:ℕ} (hp:p.Prime) (split:p=3*u+1) :
   (v p (p-1):Zm p)=(4:Zm p)^(2*(p-1)-2*u)*(ax u:ℕ):=by
 have base:p-1=3*u:=by omega
 unfold v
 rw [Int.cast_sum,Finset.sum_eq_single u]
 · simp [base]
 · intro j hj ne
   by_cases h:p-1 ≤ 3*j
   · have dv:=p_dvd_weight hp (mem_range.mp hj) (by omega)
     have hz:=(ZMod.intCast_zmod_eq_zero_iff_dvd (ax j:ℤ) p).2 dv
     push_cast at hz ⊢
     simp [hz]
   · simp [h]
 · intro hu
   exact False.elim (hu (mem_range.mpr (by omega)))
end aG
end
section
namespace aG
open bk
theorem fZ {p a b:ℕ} (hp:p.Prime) (hb:b ≤ a) (ha:a<p) :
   ¬p ∣ a.choose b:=by
 intro dv
 have prod:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv b.factorial) (a-b).factorial
 rw [Nat.choose_mul_factorial_mul_factorial hb] at prod
 exact ha.not_ge (hp.dvd_factorial.mp prod)
theorem four_prime {p u:ℕ} (hp:p.Prime) (split:p=3*u+1) : ¬p ∣ 4:=by
 intro hd
 have le:=Nat.le_of_dvd (by decide:0<4) hd
 have:=hp.two_le
 have p4:p ≠ 4:=fun he=>(by decide : ¬Nat.Prime 4) (he ▸ hp)
 omega
theorem gE {p u:ℕ} (hp:p.Prime) (split:p=3*u+1) :
   (v p (p-1):Zm p) ≠ 0:=by
 let:Fact p.Prime:=⟨hp⟩
 rw [split_head hp split]
 have p4:(4:Zm p) ≠ 0:=by
   exact_mod_cast fun (z:((4:ℕ):Zm p)=0) =>
     four_prime hp split ((ZMod.natCast_eq_zero_iff 4 p).mp z)
 apply mul_ne_zero (pow_ne_zero _ p4)
 apply mt (ZMod.natCast_eq_zero_iff _ p).mp
 intro hd
 rcases hp.dvd_mul.mp hd with a | b
 · exact fZ (a:=2*u) (b:=u) hp (by omega) (by omega) (hp.dvd_of_dvd_pow a)
 · exact fZ (a:=3*u) (b:=u) hp (by omega) (by omega) b
theorem head_unit {p u:ℕ} (hp:p.Prime) (split:p=3*u+1) :
   IsUnit (v p (p-1):Zm (p^2)):=by
 have nd : ¬ (p:ℤ) ∣ v p (p-1):=mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (gE hp split)
 rw [ZMod.coe_int_isUnit_iff_isCoprime]
 push_cast
 exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr nd).pow_left
theorem four_pow {p u:ℕ} (hp:p.Prime) (split:p=3*u+1) :
   (4:Zm (p^2))^(p*(p-1))=1:=by
 have hu:=ZMod.isUnit_iff_coprime 4 (p^2) |>.mpr
   ((hp.coprime_iff_not_dvd.mpr (four_prime hp split)).symm.pow_right 2)
 obtain ⟨b,hb⟩:=hu
 have eq:=congrArg (fun x:(Zm (p^2))ˣ=>(x:Zm (p^2))) (ZMod.pow_totient b)
 rw [Units.val_pow_eq_pow_val,hb,Nat.totient_prime_pow hp (by decide)] at eq
 simpa using eq
end aG
end
section
namespace aC
open bk
abbrev aN (p s:ℕ):ℤ:=(4:ℤ)^(2*(p-1)-2*s)*(ax s:ℤ)
theorem weight_sq_dvd {p m s:ℕ} (hp:p.Prime) (hm:p=6*m+1) (hs:s<p)
   (lo:3*m<s):(p:ℤ)^2 ∣ aN p s:=by
 have h:(p:ℤ)^2 ∣ (ax s:ℤ):=by
   exact_mod_cast cy hp hs (by omega)
 exact dvd_mul_of_dvd_right h _
theorem weight_dvd {p m s:ℕ} (hp:p.Prime) (hm:p=6*m+1) (hs:s<p)
   (lo:2*m<s):(p:ℤ) ∣ aN p s:=by
 by_cases h:3*m<s
 · exact (dvd_pow_self _ (by decide:(2:ℕ)≠0)).trans (weight_sq_dvd hp hm hs h)
 have div:(p:ℤ) ∣ (ax s:ℤ):=by
   exact_mod_cast cQ hp (by omega) (by omega)
 exact dvd_mul_of_dvd_right div _
theorem fA {p m s:ℕ} (hp:p.Prime) (hm:p=6*m+1) (hs:s<p)
   (lo:3*m<s):((aN p s/(p:ℤ):ℤ):Zm p)=0:=by
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
 obtain ⟨k,hk⟩:=weight_sq_dvd hp hm hs lo
 rw [hk,pow_two,mul_assoc,Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
 exact dvd_mul_right _ _
theorem gm {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) :
   (aN p (2*m):Zm p)≠0:=by
 have e:p=3*(2*m)+1:=by omega
 have h:=aG.gE hp e
 rw [aG.split_head hp e] at h
 simpa [aN] using h
end aC
end
section
namespace aC
open Polynomial
open scoped Polynomial
variable {K:Type*} [Field K]
theorem dY {N A Q R:K[X]} (hA:A ≠ 0)
   (h:A*Q+R=N) (hr:R.degree < A.degree):N / A=Q:=by
 by_contra ne
 have decomp:=EuclideanDomain.div_add_mod N A
 have e:A*(N/A - Q)=R - N % A:=by linear_combination decomp - h
 have ge:=Polynomial.degree_le_mul_left A (sub_ne_zero.mpr ne)
 rw [e] at ge
 exact (not_lt_of_ge ge) ((Polynomial.degree_sub_le _ _).trans_lt
   (max_lt hr (Polynomial.degree_mod_lt N hA)))
theorem quotient_sub {A:K[X]} (hA:A ≠ 0) (F G:K[X]) :
   (F-G)/A=F/A-G/A:=by
 apply dY hA (R:=F % A - G % A)
 · linear_combination EuclideanDomain.div_add_mod F A - EuclideanDomain.div_add_mod G A
 · exact (Polynomial.degree_sub_le _ _).trans_lt
     (max_lt (Polynomial.degree_mod_lt _ hA) (Polynomial.degree_mod_lt _ hA))
theorem cR (A F B W:K[X]) (ha:0 < A.natDegree)
   (hb:0 < B.natDegree) (hw:W.natDegree < B.natDegree) :
   (W*F.comp B) / A.comp B=W*(F/A).comp B:=by
 have hA:=ne_zero_of_natDegree_gt ha
 have hn:0 < (A.comp B).natDegree:=by simpa [Polynomial.natDegree_comp] using Nat.mul_pos ha hb
 have hAB:=ne_zero_of_natDegree_gt hn
 apply dY hAB (R:=W*(F % A).comp B)
 · have e:=congrArg (fun n:K[X]=>n.comp B) (EuclideanDomain.div_add_mod F A)
   simp [Polynomial.add_comp,Polynomial.mul_comp] at e
   rw [←e]
   ring
 · by_cases hz:W*(F % A).comp B=0
   · rw [hz,degree_zero,degree_eq_natDegree hAB]
     exact WithBot.bot_lt_coe _
   rw [degree_eq_natDegree hz,degree_eq_natDegree hAB,Nat.cast_lt]
   have hrem:=Polynomial.natDegree_mod_lt F (Nat.ne_of_gt ha)
   have h1:((F % A).natDegree+1)*B.natDegree ≤ A.natDegree*B.natDegree :=
     Nat.mul_le_mul_right _ (by omega)
   have h2:(W*(F % A).comp B).natDegree ≤ W.natDegree+((F % A).comp B).natDegree:=Polynomial.natDegree_mul_le
   rw [Polynomial.natDegree_comp] at h2 ⊢
   rw [Nat.add_mul,Nat.one_mul] at h1
   omega
noncomputable def cubic {R:Type*} [CommSemiring R]:R[X]:=X^3+X^2
theorem fp {R:Type*} [CommSemiring R] [Nontrivial R]:(cubic:R[X]).natDegree=3:=by
 rw [cubic,natDegree_add_eq_left_of_natDegree_lt (by simp)]
 simp
theorem cubic_euler_trace (A D:K[X]) (ha:0 < A.natDegree) :
   (((D.comp cubic+X*(D.comp cubic).derivative) / A.comp cubic).eval 0) =
     (((D+3*X*D.derivative) / A).eval 0):=by
 let B:K[X]:=cubic
 have hb:B.natDegree=3:=fp
 have hn:0 < (A.comp B).natDegree:=by
   rw [Polynomial.natDegree_comp,hb]; omega
 have hAB:=ne_zero_of_natDegree_gt hn
 have formula :
     D.comp B+X*(D.comp B).derivative =
       (D+3*X*D.derivative).comp B - X^2*D.derivative.comp B:=by
   rw [Polynomial.derivative_comp]
   simp [Polynomial.add_comp,Polynomial.mul_comp,B,cubic]
   rw [show C (2:K)=(2:K[X]) by exact map_ofNat C 2]
   ring
 change ((_/ A.comp B).eval 0)=_
 rw [formula,quotient_sub hAB]
 have l:=cR A (D+3*X*D.derivative) B 1 ha (by omega) (by simp [hb])
 have r:=cR A D.derivative B (X^2) ha (by omega) (by simp [hb])
 simp only [one_mul] at l
 rw [l,r]
 simp [Polynomial.eval_comp,B,cubic]
end aC
end
section
namespace aC
open Polynomial Finset
open scoped Polynomial
noncomputable def table {R:Type*} [Semiring R] (n:ℕ) (a:ℕ → R):R[X] :=
 ∑ s ∈ range n,monomial s (a s)
theorem cz {R:Type*} [Semiring R] (n:ℕ) (a:ℕ → R) (s:ℕ) :
   (table n a).coeff s=if s<n then a s else 0:=by
 classical
 simp [table,coeff_monomial]
theorem cubic_pow_coeff {R:Type*} [CommSemiring R] (s k:ℕ) :
   ((cubic:R[X])^s).coeff k=if k≤3*s then (s.choose (3*s-k):R) else 0:=by
 have eq:(cubic:R[X])=(X+1)*X^2:=by unfold cubic; ring
 rw [eq,mul_pow,←pow_mul,coeff_mul_X_pow']
 by_cases lo:2*s ≤ k
 · rw [if_pos lo,coeff_X_add_one_pow]
   by_cases hi:k≤3*s
   · rw [if_pos hi,←Nat.choose_symm (n:=s) (k:=k-2*s) (by omega)]
     congr 2; omega
   · simp [hi,Nat.choose_eq_zero_of_lt (by omega:s<k-2*s)]
 · simp [lo,show k≤3*s by omega,Nat.choose_eq_zero_of_lt (by omega:s<3*s-k)]
noncomputable def fj (p m:ℕ):ℤ[X] :=
 table p (fun s=>if s≤2*m then aN p s else 0)
noncomputable def cu (p m:ℕ):ℤ[X] :=
 table p (fun s=>if 2*m<s then aN p s/(p:ℤ) else 0)
theorem coeff_full (p k:ℕ) :
   (((table p (aN p)).comp cubic).coeff k)=aG.v p k:=by
 unfold table aG.v
 rw [Polynomial.sum_comp,finsetSum_coeff]
 apply sum_congr rfl
 intro s _
 rw [←C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,
     Polynomial.X_comp,coeff_C_mul,cubic_pow_coeff]
theorem fz {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) :
   fj p m+C (p:ℤ)*cu p m=table p (aN p):=by
 ext s
 simp only [fj,cu,coeff_add,coeff_C_mul,cz]
 by_cases hs:s<p
 · simp only [hs,if_true]
   by_cases lo:s≤2*m
   · simp [lo]
   · simp [lo,lt_of_not_ge lo,Int.mul_ediv_cancel' (weight_dvd hp hm hs (by omega))]
 · simp [hs]
theorem v_decomposition {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) (k:ℕ) :
   ((fj p m).comp cubic).coeff k+(p:ℤ)*((cu p m).comp cubic).coeff k =
      aG.v p k:=by
 rw [← coeff_full,← fz hp hm,add_comp,mul_comp,C_comp,coeff_add,coeff_C_mul]
theorem low_degree (p m:ℕ):(fj p m).natDegree ≤ 2*m:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro s hs
 simp [fj,cz,not_le.mpr hs]
theorem v_quot_eq_carry {p m j:ℕ} (hp:p.Prime) (hm:p=6*m+1) (hj:0<j) :
   (aG.v p (6*m+j))/(p:ℤ)=((cu p m).comp cubic).coeff (6*m+j):=by
 rw [←v_decomposition hp hm,coeff_eq_zero_of_natDegree_lt,zero_add,
   Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)]
 rw [Polynomial.natDegree_comp,fp]
 have:=low_degree p m
 omega
end aC
end
section
namespace aC
open Polynomial Finset
open scoped Polynomial
variable {K:Type*} [Field K]
theorem degree_quotient_bound {A N:K[X]} (ha:0 < A.natDegree) {n:ℕ}
   (hn:N.natDegree ≤ A.natDegree+n):(N/A).natDegree ≤ n:=by
 have hA:=ne_zero_of_natDegree_gt ha
 by_cases hq:N/A=0
 · simp [hq]
 have hle:=not_lt.mp (mt (Polynomial.div_eq_zero_iff hA).mpr hq)
 have h:=Polynomial.degree_add_div hA hle
 have hN:N ≠ 0:=by rintro rfl; simp at hq
 rw [degree_eq_natDegree hA,degree_eq_natDegree hq,degree_eq_natDegree hN,←Nat.cast_add] at h
 have e:A.natDegree+(N/A).natDegree=N.natDegree:=Nat.cast_injective h
 omega
theorem bP (A N:K[X]) (ha:0 < A.natDegree) {n:ℕ}
   (hn:N.natDegree ≤ A.natDegree+n) (G:Ps K)
   (hg:(A.reverse:Ps K)*G=1) :
   (∑ j ∈ range (n+1),PowerSeries.coeff j G*N.coeff (A.natDegree+j)) =
     (N/A).eval 0:=by
 let d:=A.natDegree
 have hq:=degree_quotient_bound ha hn
 have hr:=natDegree_mod_lt N (Nat.ne_of_gt ha)
 have reflected:=congrArg (reflect (d+n)) (EuclideanDomain.div_add_mod N A)
 rw [reflect_add,reflect_mul A (N/A) (F:=d) (by rfl) hq] at reflected
 have se:=congrArg (fun P:K[X]=>G*(P:Ps K)) reflected
 have hg' : G*(reflect d A:Ps K)=1:=by simpa [mul_comm,d,reverse] using hg
 change G*(↑(reflect d A*reflect n (N/A)+reflect (d+n) (N % A)):Ps K) =
   G*(reflect (d+n) N:Ps K) at se
 rw [Polynomial.coe_add,Polynomial.coe_mul,mul_add,←mul_assoc,hg',one_mul] at se
 have coef:=congrArg (PowerSeries.coeff n) se
 simp only [map_add,Polynomial.coeff_coe,coeff_reflect,revAt_le (by rfl:n ≤ n),
   Nat.sub_self,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at coef
 have idx (j:ℕ) (hj:j ∈ range (n+1)):revAt (d+n) (n-j)=d+j:=by
   rw [revAt_le (by omega)]
   have:=mem_range.mp hj
   omega
 have rem:(∑ j ∈ range (n+1),PowerSeries.coeff j G *
     (N % A).coeff (revAt (d+n) (n-j)))=0:=by
   apply sum_eq_zero
   intro j hj
   rw [idx j hj,coeff_eq_zero_of_natDegree_lt (by dsimp [d]; omega),mul_zero]
 rw [rem,add_zero] at coef
 rw [←Polynomial.coeff_zero_eq_eval_zero]
 refine (Finset.sum_congr rfl fun j hj=> ?_).trans coef.symm
 rw [idx j hj]
end aC
end
section
namespace aC
open Polynomial Finset
open scoped Polynomial
variable {K:Type*} [Field K]
noncomputable def weight (c:K) (F:K[X]):K[X] :=
 F+C c*(X*F.derivative)
theorem weight_coeff (c:K) (F:K[X]) (k:ℕ) :
   (weight c F).coeff k=(1+c*k)*F.coeff k:=by
 cases k with
 | zero=>simp [weight]
 | succ k=>simp [weight,coeff_X_mul,coeff_derivative]; ring
theorem jw (c:K) (F:K[X]):(weight c F).natDegree ≤ F.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro k hk
 rw [weight_coeff,coeff_eq_zero_of_natDegree_lt hk,mul_zero]
theorem jf {m:ℕ} (hm:0 < m) (hchar:6*(m:K)+1=0)
   (A D:K[X]) (ha:A.natDegree=2*m) (hd:D.natDegree ≤ 3*m)
   (G Q:Ps K)
   (hG:((A.comp cubic).reverse:Ps K)*G=1)
   (hQ:(A.reverse:Ps K)*Q=1) :
   (∑ j ∈ range (6*m+1),(j:K)*PowerSeries.coeff j G*(D.comp cubic).coeff (6*m+j)) =
     ∑ r ∈ range (m+1),(3*(r:K))*PowerSeries.coeff r Q*D.coeff (2*m+r):=by
 have ha' : 0 < A.natDegree:=by omega
 have hac:(A.comp cubic).natDegree=6*m:=by
   rw [Polynomial.natDegree_comp,fp,ha]; omega
 have hdc:(D.comp cubic).natDegree ≤ 9*m:=by
   rw [Polynomial.natDegree_comp,fp]; omega
 have h1:=bP (A.comp cubic) (weight 1 (D.comp cubic))
   (by omega) (n:=6*m) (by have:=jw (1:K) (D.comp cubic); omega) G hG
 have h2:=bP A (weight 3 D) ha' (n:=m)
   (by have:=jw (3:K) D; omega) Q hQ
 rw [hac] at h1
 rw [ha] at h2
 have he:((weight 1 (D.comp cubic) / A.comp cubic).eval 0)=((weight 3 D / A).eval 0):=by
   simpa [weight,mul_assoc,show C (3:K)=(3:K[X]) by exact map_ofNat C 3] using cubic_euler_trace A D ha'
 rw [← h1,← h2] at he
 calc
   _=_:= ?_
   _=_:=he
   _=_:= ?_
 · apply sum_congr rfl
   intro j _
   rw [weight_coeff]
   push_cast
   linear_combination -(PowerSeries.coeff j G*(D.comp cubic).coeff (6*m+j))*hchar
 · apply sum_congr rfl
   intro r _
   rw [weight_coeff]
   push_cast
   linear_combination (PowerSeries.coeff r Q*D.coeff (2*m+r))*hchar
end aC
end
section
namespace aC
open Polynomial Finset
open scoped Polynomial
theorem reversed_eq {K:Type*} [Field K] (F:K[X]) (d:ℕ) (hd:F.natDegree=d) :
   (F.reverse:Ps K)=PowerSeries.mk
    (fun j=>if j≤d then F.coeff (d-j) else 0):=by
 ext j
 rw [Polynomial.coeff_coe,coeff_reverse,PowerSeries.coeff_mk,hd]
 split_ifs with h
 · rw [revAt_le h]
 · rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
theorem inverse_reverse {K:Type*} [Field K] (F:K[X]) (hF:F≠0) :
   ∃ G:Ps K,(F.reverse:Ps K)*G=1:=by
 have hu:IsUnit (F.reverse:Ps K):=by
   rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe,coeff_zero_reverse,
     isUnit_iff_ne_zero,Ne,leadingCoeff_eq_zero]
   exact hF
 obtain ⟨u,e⟩:=hu
 exact ⟨↑u⁻¹,by rw [←e]; exact u.mul_inv⟩
theorem gk {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) :
   ∃ G Q:Ps (Zm p),
   PowerSeries.mk (fun j=>if j≤6*m then (aG.v p (6*m-j):Zm p) else 0)*G=1 ∧
   PowerSeries.mk (fun j=>if j≤2*m then (aN p (2*m-j):Zm p) else 0)*Q=1 ∧
   (∑ j ∈ range (6*m+1),(j:Zm p)*PowerSeries.coeff j G *
     ((aG.v p (6*m+j)/(p:ℤ):ℤ):Zm p)) =
   ∑ r ∈ range (m+1),(3*(r:Zm p))*PowerSeries.coeff r Q *
     ((aN p (2*m+r)/(p:ℤ):ℤ):Zm p):=by
 let:Fact p.Prime:=⟨hp⟩
 let f:=Int.castRingHom (Zm p)
 let A:=(fj p m).map f
 let D:=(cu p m).map f
 have pos:0 < m:=by have:=hp.two_le; omega
 have coeffA (s:ℕ) (hs:s ≤ 2*m):A.coeff s=(aN p s:Zm p):=by
   simp [A,fj,cz,hs,show s<p by omega,f]
 have ha:A.natDegree=2*m:=by
   apply Nat.le_antisymm (Polynomial.natDegree_map_le.trans (low_degree p m))
   apply le_natDegree_of_ne_zero
   rw [coeffA _ le_rfl]
   exact gm hp hm
 have hd:D.natDegree ≤ 3*m:=by
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro s hs
   by_cases sp:s<p
   · simpa [D,cu,cz,sp,show 2*m<s by omega,f]
       using fA hp hm sp hs
   · simp [D,cu,cz,sp,f]
 have hac:(A.comp cubic).natDegree=6*m:=by rw [Polynomial.natDegree_comp,fp,ha]; omega
 have mapped (T:ℤ[X]) (s:ℕ):((T.map f).comp cubic).coeff s =
     (((T.comp cubic).coeff s:ℤ):Zm p):=by
   rw [←show ((cubic:ℤ[X]).map f)=cubic by simp [cubic],
       ←Polynomial.map_comp,Polynomial.coeff_map]
   rfl
 have coeffAc (s:ℕ):(A.comp cubic).coeff s=(aG.v p s:Zm p):=by
   rw [mapped (fj p m),← v_decomposition hp hm]
   simp
 obtain ⟨Q,hQ⟩:=inverse_reverse A (ne_zero_of_natDegree_gt (by omega:0 < A.natDegree))
 obtain ⟨G,hG⟩:=inverse_reverse (A.comp cubic) (ne_zero_of_natDegree_gt (by omega:0 < (A.comp cubic).natDegree))
 refine ⟨G,Q,?_,?_,?_⟩
 · simpa [reversed_eq (A.comp cubic) _ hac,coeffAc] using hG
 · rw [reversed_eq A _ ha] at hQ
   simpa [coeffA _ (Nat.sub_le _ _)] using hQ
 · have hc:6*(m:Zm p)+1=0:=by
     exact_mod_cast (show ((6*m+1:ℕ):Zm p)=0 by rw [←hm]; exact ZMod.natCast_self _)
   have eq:=jf pos hc A D ha hd G Q hG hQ
   calc
     _=_:= ?_
     _=_:=eq
     _=_:= ?_
   · apply sum_congr rfl
     intro j _
     by_cases h:j=0
     · simp [h]
     · rw [v_quot_eq_carry hp hm (Nat.pos_of_ne_zero h),mapped (cu p m)]
   · apply sum_congr rfl
     intro r hr
     have h:=mem_range.mp hr
     by_cases hz:r=0
     · simp [hz]
     · simp [D,cu,cz,show 2*m+r<p by omega,show 2*m<2*m+r by omega,f]
end aC
end
section
noncomputable section
namespace bH
open Polynomial
variable {K:Type*} [Field K]
def centered (d:ℕ) (k:K[X]):K[X]:=X*k.derivative - (d:K[X])*k
def aI (h k:K[X]) (d:ℕ):K:=((centered d k / h).eval 0)
theorem cZ (d:ℕ) (k:K[X]) (n:ℕ) :
   (centered d k).coeff n=((n:K)-d)*k.coeff n:=by
 rw [centered,coeff_sub,← C_eq_natCast,coeff_C_mul]
 cases n with
 | zero=>simp
 | succ j=>rw [coeff_X_mul,coeff_derivative]; push_cast; ring
theorem centered_degree (f:K[X]) (hf:f ≠ 0) :
   (centered f.natDegree f).degree < f.degree:=by
 rw [degree_eq_natDegree hf,degree_lt_iff_coeff_zero]
 intro n hn
 by_cases eq:n=f.natDegree
 · simp [cZ,eq]
 · rw [cZ,coeff_eq_zero_of_natDegree_lt (by omega:f.natDegree<n),mul_zero]
theorem gg {f g q r:K[X]} (hg:g ≠ 0) (eq:f=g*q+r)
   (lt:r.degree<g.degree):f/g=q:=by
 have e:=EuclideanDomain.div_add_mod f g
 by_contra ne
 have diff:g*(f/g-q)=r - f%g:=by linear_combination e+eq
 have bound:=degree_le_mul_left g (sub_ne_zero.mpr ne)
 rw [diff] at bound
 have bad:=(degree_sub_le r (f%g)).trans_lt (max_lt_iff.mpr ⟨lt,degree_mod_lt _ hg⟩)
 exact (not_lt_of_ge bound) bad
theorem comp_ne {h φ:K[X]} (hh:h≠0) (hc:φ.natDegree≠0):h.comp φ≠0:=by
 rw [Ne,comp_eq_zero_iff]
 rintro (q|⟨_,q⟩)
 · exact hh q
 · exact hc (by rw [q,natDegree_C])
theorem fy (h φ r a:K[X]) (hc:φ.natDegree≠0) (hr:r.degree<h.degree)
   (ha:a.degree<φ.degree) :
   (a*r.comp φ).degree<(h.comp φ).degree:=by
 have hh:h ≠ 0:=by intro eq; simp [eq] at hr
 by_cases ra:r=0 ∨ a=0
 · have nz:=comp_ne hh hc
   rcases ra with e|e <;> simp [e,degree_eq_natDegree nz]
 · push Not at ra
   apply degree_lt_degree
   rw [natDegree_comp]
   calc
     _ ≤ a.natDegree+(r.comp φ).natDegree:=natDegree_mul_le
     _ ≤ (φ.natDegree-1)+(h.natDegree-1)*φ.natDegree:=by
       rw [natDegree_comp]
       exact Nat.add_le_add (by have:=natDegree_lt_natDegree ra.2 ha; omega)
         (Nat.mul_le_mul_right _ (by have:=natDegree_lt_natDegree ra.1 hr; omega))
     _ < _:=by
       have hd:=natDegree_lt_natDegree ra.1 hr
       have id:(h.natDegree-1+1)*φ.natDegree=h.natDegree*φ.natDegree:=by rw [Nat.sub_add_cancel (by omega)]
       rw [Nat.add_mul,one_mul] at id
       omega
theorem fv (h k φ:K[X]) (d:ℕ) (hh:h≠0) (hφ:φ.natDegree≠0) (h0:φ.eval 0=0) :
   aI (h.comp φ) (k.comp φ) (d*φ.natDegree) =
     (φ.natDegree:K)*aI h k d:=by
 let r:=φ.natDegree
 let n:=centered d k
 let δ:=centered r φ
 have hδ:=centered_degree φ (by intro e; simp [e] at hφ)
 have hp:=fy h φ (k.derivative%h) δ hφ (degree_mod_lt _ hh) hδ
 have hC:((r:K[X])).degree<φ.degree:=by
   exact (degree_natCast_le r).trans_lt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hφ))
 have hq:=fy h φ (n%h) (r:K[X]) hφ (degree_mod_lt _ hh) hC
 have e1:=congrArg (fun f:K[X]=>f.comp φ) (EuclideanDomain.div_add_mod n h)
 have e2:=congrArg (fun f:K[X]=>f.comp φ) (EuclideanDomain.div_add_mod k.derivative h)
 simp only [mul_comp,add_comp] at e1 e2
 have ee:centered (d*r) (k.comp φ)=(r:K[X])*n.comp φ+δ*k.derivative.comp φ:=by
   simp only [centered,n,δ,derivative_comp,sub_comp,mul_comp,X_comp,natCast_comp,Nat.cast_mul]
   ring
 rw [aI,gg (comp_ne hh hφ) (q:=(r:K[X])*(n/h).comp φ+δ*(k.derivative/h).comp φ)
   (r:=(r:K[X])*(n%h).comp φ+δ*(k.derivative%h).comp φ) (by
       rw [ee,← e1,← e2]
       ring) ((degree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨hq,hp⟩))]
 simp [δ,centered,aI,n,r,eval_comp,h0]
theorem gP (d:ℕ) (k:K[X]):(centered d k).degree ≤ k.degree:=by
 by_cases hk:k=0
 · simp [hk,centered]
 rw [degree_eq_natDegree hk,degree_le_iff_coeff_zero]
 intro j hj
 rw [cZ,coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hj),mul_zero]
theorem mul_proper {h a b:K[X]} (hh:h≠0) (ha:a.degree≤h.degree)
   (hb:b.degree<h.degree):(a*b).degree<(h^2).degree:=by
 by_cases z:a=0 ∨ b=0
 · rcases z with eq|eq <;> simp only [eq,zero_mul,mul_zero,degree_zero] <;>
     exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (pow_ne_zero 2 hh))
 · push Not at z
   apply degree_lt_degree
   rw [natDegree_pow]
   have u:=natDegree_le_natDegree ha
   have v:=natDegree_lt_natDegree z.2 hb
   exact natDegree_mul_le.trans_lt (by omega)
theorem traceQuot_square (h k:K[X]) (d:ℕ) (hh:h≠0) :
   aI (h^2) (2*h*k) (2*d)=4*aI h k d:=by
 let q:=k/h
 let rem:=k%h
 let n:=centered d k
 have ek:h*q+rem=k:=EuclideanDomain.div_add_mod k h
 have en:h*(n/h)+n%h=n:=EuclideanDomain.div_add_mod n h
 have er:rem.degree<h.degree:=degree_mod_lt _ hh
 let e:=centered d h*rem - h*centered d rem
 have hsmall:e.degree<(h^2).degree:=(degree_sub_le _ _).trans_lt (max_lt_iff.mpr
   ⟨mul_proper hh (gP d h) er,
     mul_proper hh le_rfl ((gP d rem).trans_lt er)⟩)
 let tail:=4*(h*(n%h))+2*e
 have ht:tail.degree<(h^2).degree:=by
   apply (degree_add_le _ _).trans_lt
   apply max_lt_iff.mpr
   constructor
   · rw [show (4:K[X])=C (4:K) from (map_ofNat C 4).symm,←smul_eq_C_mul]
     exact (degree_smul_le _ _).trans_lt (mul_proper hh le_rfl (degree_mod_lt n hh))
   · rw [show (2:K[X])=C (2:K) from (map_ofNat C 2).symm,←smul_eq_C_mul]
     exact (degree_smul_le _ _).trans_lt hsmall
 have ed:=congrArg derivative ek
 simp only [map_add,derivative_mul] at ed
 have eg:centered (2*d) (2*h*k)=(h^2)*(4*(n/h)-2*X*q.derivative)+tail:=by
   dsimp only [tail,e,n]
   dsimp only [n] at en
   dsimp only [centered] at *
   simp only [derivative_mul,derivative_ofNat,zero_mul,zero_add,Nat.cast_mul,Nat.cast_ofNat]
   linear_combination -4*h*en+2*X*h*ed - 2*X*h.derivative*ek
 rw [aI,gg (pow_ne_zero 2 hh) eg ht]
 simp [aI,n]
theorem traceQuot_congr_high (h k₁ k₂:K[X]) (d:ℕ) (hh:h≠0) (hd:h.natDegree=d)
   (hi : ∀ i:ℕ,d < i → k₁.coeff i=k₂.coeff i):aI h k₁ d=aI h k₂ d:=by
 let n:=centered d k₂
 have proper:(centered d k₁ - n).degree < h.degree:=by
   rw [degree_eq_natDegree hh,hd,degree_lt_iff_coeff_zero]
   intro i hj
   simp only [coeff_sub,n,cZ]
   by_cases eq:d=i
   · simp [eq]
   · rw [hi i (by omega),sub_self]
 have small:=(degree_add_le (centered d k₁-n) (n%h)).trans_lt
   (max_lt_iff.mpr ⟨proper,degree_mod_lt n hh⟩)
 have eq:centered d k₁=h*(n/h)+(centered d k₁-n+n%h):=by
   linear_combination -(EuclideanDomain.div_add_mod n h)
 rw [aI,gg hh eq small]
 rfl
end bH
end
end
section
noncomputable section
namespace bH
open Polynomial Finset
variable {K:Type*} [Field K]
theorem finite_trace_eq (h k:K[X]) (d n:ℕ) (hd:h.natDegree=d)
   (pos:0<d) (bound:k.natDegree≤d+n) (g:Ps K)
   (inverse:(h.reverse:Ps K)*g=1) :
   (∑ j ∈ range (n+1),(j:K)*PowerSeries.coeff j g*k.coeff (d+j))=aI h k d:=by
 have hc:(centered d k).natDegree≤k.natDegree:=by
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   rw [cZ,coeff_eq_zero_of_natDegree_lt hi,mul_zero]
 have e:=aC.bP h (centered d k) (by omega) (n:=n)
   (by omega) g inverse
 rw [hd] at e
 rw [aI,← e]
 apply sum_congr rfl
 intro j _
 rw [cZ]
 push_cast
 ring
end bH
end
end
section
noncomputable section
namespace aC
open Polynomial Finset
open scoped Polynomial
abbrev fN (p m:ℕ):(Zm p)[X]:=(fj p m).map (Int.castRingHom (Zm p))
abbrev fb (p m:ℕ):(Zm p)[X]:=(cu p m).map (Int.castRingHom (Zm p))
theorem modHead_coeff {p m:ℕ} (hm:p=6*m+1) {s:ℕ} (hs:s ≤ 2*m) :
   (fN p m).coeff s=(aN p s:Zm p):=by
 simp [fN,fj,cz,hs,show s<p by omega]
theorem modHead_degree {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) :
   (fN p m).natDegree=2*m:=by
 apply Nat.le_antisymm (Polynomial.natDegree_map_le.trans (low_degree p m))
 apply le_natDegree_of_ne_zero
 rw [modHead_coeff hm le_rfl]
 exact gm hp hm
theorem modCarry_degree {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) :
   (fb p m).natDegree ≤ 3*m:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro s hs
 by_cases sp:s<p
 · simpa [fb,cu,cz,sp,show 2*m<s by omega]
     using fA hp hm sp hs
 · simp [fb,cu,cz,sp]
theorem iO {p m:ℕ} [Fact p.Prime] (hm:p=6*m+1) :
   ∃ G:Ps (Zm p),
   PowerSeries.mk (fun j=>if j≤6*m then (aG.v p (6*m-j):Zm p) else 0)*G=1 ∧
   (∑ j ∈ range (6*m+1),(j:Zm p)*PowerSeries.coeff j G *
     ((aG.v p (6*m+j)/(p:ℤ):ℤ):Zm p)) =
   3*bH.aI (fN p m) (fb p m) (2*m):=by
 have hp:=(Fact.out:p.Prime)
 have pos:=hp.two_le
 obtain ⟨G,Q,hG,hQ,he⟩:=gk hp hm
 refine ⟨G,hG,he.trans ?_⟩
 have ha:=modHead_degree hp hm
 have inv:((fN p m).reverse:Ps (Zm p))*Q=1:=by
   have e:((fN p m).reverse:Ps (Zm p)) =
       PowerSeries.mk (fun j=>if j≤2*m then (aN p (2*m-j):Zm p) else 0):=by
     ext j
     rw [Polynomial.coeff_coe,coeff_reverse,PowerSeries.coeff_mk,ha]
     split_ifs with hj
     · rw [revAt_le hj,modHead_coeff hm (Nat.sub_le _ _)]
     · rw [revAt_eq_self_of_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
   rwa [e]
 have eq:=bH.finite_trace_eq (fN p m) (fb p m) (2*m) m ha (by omega)
   (by have:=modCarry_degree hp hm; omega) Q inv
 rw [←eq,mul_sum]
 apply sum_congr rfl
 intro r hr
 have h:=mem_range.mp hr
 by_cases hz:r=0
 · simp [hz]
 · simp [fb,cu,cz,show 2*m+r<p by omega,show 2*m<2*m+r by omega]
   ring
end aC
end
end
section
noncomputable section
namespace bM
open PowerSeries
abbrev S:=Ps ℚ
def theta (f:S):S:=X*derivative ℚ f
theorem iI (f:S) (n:ℕ):coeff n (theta f)=(n:ℚ)*coeff n f:=by
 cases n with
 | zero=>simp [theta]
 | succ n =>
   simp only [theta,coeff_succ_X_mul,coeff_derivative]
   push_cast
   ring
theorem theta_mul (f g:S):theta (f*g)=theta f*g+f*theta g:=by
 rw [theta,Derivation.leibniz]
 dsimp [theta]
 ring
def fP (a:ℚ) (f:S):S:=theta f+C a*f
theorem iz (a:ℚ) (f:S) (n:ℕ) :
   coeff n (fP a f)=((n:ℚ)+a)*coeff n f:=by
 rw [fP,map_add,iI,coeff_C_mul];ring
def aw (a b:ℚ):ℕ → ℚ
 | 0=>1
 | n+1=>((n:ℚ)+a)*((n:ℚ)+b)/(n+1:ℚ)^2*aw a b n
def gauss (a b:ℚ):S:=mk (aw a b)
def cA (a b c:ℚ):ℕ → ℚ
 | 0=>1
 | n+1=>((n:ℚ)+a)*((n:ℚ)+b)*((n:ℚ)+c)/(n+1:ℚ)^3*cA a b c n
def gauss3 (a b c:ℚ):S:=mk (cA a b c)
def Eq2 (a b:ℚ) (f:S):Prop:=derivative ℚ (theta f)=fP a (fP b f)
def Eq3 (a b c:ℚ) (f:S):Prop:=derivative ℚ (theta (theta f))=fP a (fP b (fP c f))
theorem gauss_eq2 (a b:ℚ):Eq2 a b (gauss a b):=by
 ext n
 rw [coeff_derivative,iI,iz,iz]
 simp [gauss,aw]
 field_simp
theorem eq2_unique {a b:ℚ} {f:S} (h:Eq2 a b f) (h0:coeff 0 f=1):f=gauss a b:=by
 ext n
 induction n with
 | zero=>simpa [gauss,aw] using h0
 | succ n ih =>
   have eq:=congrArg (coeff n) h
   simp only [coeff_derivative,iI,iz] at eq
   simp only [gauss,coeff_mk,aw] at ih ⊢
   rw [←ih]
   field_simp
   push_cast at eq
   linear_combination eq
theorem eq3_unique {a b c:ℚ} {f:S} (h:Eq3 a b c f) (h0:coeff 0 f=1):f=gauss3 a b c:=by
 ext n
 induction n with
 | zero=>simpa [gauss3,cA] using h0
 | succ n ih =>
   have eq:=congrArg (coeff n) h
   simp only [coeff_derivative,iI,iz] at eq
   simp only [gauss3,coeff_mk,cA] at ih ⊢
   rw [←ih]
   field_simp
   push_cast at eq
   linear_combination eq
end bM
end
end
section
namespace PascalHankel
open Finset Polynomial Matrix
variable {R:Type*} [CommRing R]
def jm (s:R) (f:ℕ → R) (n:ℕ):R :=
 ∑ k ∈ range (n+1),(n.choose k:R)*s^(n-k)*f k
def iK (s:R) (n:ℕ):Matrix (Fin n) (Fin n) R :=
 Matrix.of fun i j=>(i.val.choose j.val:R)*s^(i.val-j.val)
theorem det_pascal (s:R) (n:ℕ):(iK s n).det=1:=by
 rw [Matrix.det_of_isLowerTriangular]
 · simp [iK]
 · intro i j hij
   simp [iK,Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)]
noncomputable def moment (f:ℕ → R):R[X] →ₗ[R] R :=
 Polynomial.lsum (fun k=>(LinearMap.id:R →ₗ[R] R).smulRight (f k))
theorem moment_monomial (f:ℕ → R) (i:ℕ) (a:R) :
   moment f (monomial i a)=a*f i:=by
 change (monomial i a).sum (fun k x=>x*f k)=_
 exact sum_monomial_index _ _ (zero_mul _)
theorem deg_shift [Nontrivial R] (s:R) (n:ℕ) :
   ((X+C s)^n).natDegree ≤ n:=by
 simp
theorem moment_shift [Nontrivial R] (s:R) (f:ℕ → R) (n:ℕ) :
   moment f ((X+C s)^n)=jm s f n:=by
 change ((X+C s)^n).sum (fun k x=>x*f k)=_
 rw [sum_over_range' _ (f:=fun k x=>x*f k) (fun _=>zero_mul _) (n+1) ((deg_shift s n).trans_lt (by omega))]
 simp [jm,coeff_X_add_C_pow,mul_comm]
theorem expand [Nontrivial R] (s:R) {n:ℕ} (i:Fin n) :
   (X+C s)^i.val = ∑ a:Fin n,monomial a.val (iK s n i a):=by
 rw [as_sum_range' _ n ((deg_shift s i.val).trans_lt i.isLt)]
 simp only [iK,Matrix.of_apply]
 rw [Fin.sum_univ_eq_sum_range (fun a=>monomial a ((i.val.choose a:R)*s^(i.val-a))) n]
 simp [coeff_X_add_C_pow,mul_comm]
theorem matrix_transform (s:R) (f:ℕ → R) (n:ℕ) :
   Matrix.of (fun i j:Fin n=>jm s f (i.val+j.val)) =
     iK s n*(Matrix.of (fun i j:Fin n=>f (i.val+j.val))*(iK s n)ᵀ):=by
 nontriviality R
 ext i j
 rw [Matrix.of_apply,← moment_shift,pow_add,expand s i,expand s j]
 simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Finset.sum_mul,
   Finset.mul_sum,map_sum,monomial_mul_monomial,moment_monomial]
 rw [Finset.sum_comm]
 apply sum_congr rfl
 intro a _
 apply sum_congr rfl
 intro b _
 ring
theorem det_transform (s:R) (f:ℕ → R) (n:ℕ) :
   (Matrix.of (fun i j:Fin n=>jm s f (i.val+j.val))).det =
     (Matrix.of (fun i j:Fin n=>f (i.val+j.val))).det:=by
 rw [matrix_transform,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,det_pascal]
 simp
end PascalHankel
end
section
namespace bM
open Nat Finset PowerSeries
theorem cubic_step (n:ℕ) :
   (ad.c (n+1):ℚ)=3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) *
     ad.c n / ((n:ℚ)+1)^2:=by
 apply (eq_div_iff (by positivity)).2
 rw [mul_comm]
 exact_mod_cast ad.c_step n
theorem central_step (n:ℕ) :
   ((n+1).centralBinom:ℚ) =
     2*(2*(n:ℚ)+1)*n.centralBinom / ((n:ℚ)+1):=by
 apply (eq_div_iff (by positivity)).2
 rw [mul_comm]
 exact_mod_cast Nat.succ_mul_centralBinom_succ n
theorem jy (n:ℕ) :
   aw (1/3) (2/3) n=(ad.c n:ℚ) / 27^n:=by
 induction n with
 | zero=>norm_num [aw,ad.c]
 | succ n ih =>
   rw [aw,ih,cubic_step,pow_succ]
   field_simp
   ring
theorem gauss3Coeff_half (a b:ℚ) (n:ℕ) :
   cA a (1/2) b n=aw a b n*n.centralBinom / 4^n:=by
 induction n with
 | zero=>norm_num [aw,cA]
 | succ n ih =>
   rw [cA,aw,ih,central_step,pow_succ]
   field_simp
   ring
theorem gauss3Coeff_domb (n:ℕ) :
   cA (1/3) (1/2) (2/3) n=(bk.ax n:ℚ) / 108^n:=by
 rw [gauss3Coeff_half,jy,show (108:ℚ)=27*4 by norm_num,mul_pow]
 simp only [ad.c,bk.ax,Nat.centralBinom,
   Nat.cast_mul,Nat.cast_pow]
 ring
end bM
end
section
noncomputable section
namespace aB
open Finset bM
def aK (d a n:ℕ):ℕ:= ∏ j ∈ range n,(d*j+a)
def cM (d e n:ℕ):ℕ:=(d*e)^n*n.factorial^2
theorem gauss_product (d a e b n:ℕ) (hd:0 < d) (he:0 < e) :
   aw ((a:ℚ)/d) ((b:ℚ)/e) n =
     ((aK d a n*aK e b n:ℕ):ℚ) / cM d e n:=by
 induction n with
 | zero=>simp [aw,aK,cM]
 | succ n ih =>
   have hd' : (d:ℚ) ≠ 0:=by positivity
   have he' : (e:ℚ) ≠ 0:=by positivity
   simp only [aw,ih,aK,cM,prod_range_succ,
     Nat.factorial_succ,pow_succ (d*e),Nat.cast_mul,Nat.cast_add,Nat.cast_succ,Nat.cast_pow]
   field_simp
def residue (k:ℕ) (q:ℚ):Zm k:=(q.num:Zm k)*(q.den:Zm k)⁻¹
theorem fraction (k a d:ℕ) (q:ℚ) (hd:d ≠ 0)
   (hc:d.Coprime k) (he:q=(a:ℚ)/d) :
   IsUnit (q.den:Zm k) ∧ residue k q=(a:Zm k)*(d:Zm k)⁻¹:=by
 have dvd:q.den ∣ d:=by
   rw [he]
   apply Int.natCast_dvd_natCast.mp
   simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd (a:ℤ) (d:ℤ)
 have hq:=hc.coprime_dvd_left dvd
 refine ⟨(ZMod.isUnit_iff_coprime _ _).mpr hq, ?_⟩
 have ed:=ZMod.coe_mul_inv_eq_one d hc
 have eq:=ZMod.coe_mul_inv_eq_one q.den hq
 have cr:q.num*(d:ℤ)=(a:ℤ)*q.den:=by
   exact_mod_cast (div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hd)).mp
       (q.num_div_den.trans he)
 have cr' : (q.num:Zm k)*(d:Zm k)=(a:Zm k)*q.den:=by
   simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ=>(x:Zm k)) cr
 calc
   residue k q=residue k q*((d:Zm k)*(d:Zm k)⁻¹):=by rw [ed,mul_one]
   _=((q.num:Zm k)*(d:Zm k))*((q.den:Zm k)⁻¹*(d:Zm k)⁻¹):=by
     unfold residue
     ring
   _=(a:Zm k)*((q.den:Zm k)*(q.den:Zm k)⁻¹)*(d:Zm k)⁻¹:=by
     rw [cr']
     ring
   _=_:=by rw [eq,mul_one]
theorem eH {p:ℕ} [Fact p.Prime] (d a e b n t:ℕ)
   (hd:0 < d) (he:0 < e) (hden:(d*e).Coprime p) (hn:n < p) :
   IsUnit ((aw ((a:ℚ)/d) ((b:ℚ)/e) n).den:Zm (p^t)) ∧
   residue (p^t) (aw ((a:ℚ)/d) ((b:ℚ)/e) n) =
     ((aK d a n*aK e b n:ℕ):Zm (p^t)) *
     (cM d e n:Zm (p^t))⁻¹:=by
 have hf:=(Fact.out:p.Prime).coprime_factorial_of_lt hn
 have hco:(cM d e n).Coprime p:=by
   exact (hden.pow_left n).mul_left (hf.symm.pow_left 2)
 apply fraction _ _ _ _ _ (hco.pow_right t) (gauss_product d a e b n hd he)
 unfold cM
 positivity
abbrev gD:=aw (1/6) (1/3)
abbrev gA:=aw (1/3) (2/3)
theorem fX {p m:ℕ} [Fact p.Prime] (h:p=6*m+1) :
   (6*3).Coprime p ∧ (3*3).Coprime p:=by
 have pp:=(Fact.out:p.Prime)
 have hp:=pp.two_le
 have h2:(2:ℕ).Coprime p :=
   (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
 have h3:(3:ℕ).Coprime p :=
   (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
 exact ⟨(h2.mul_left h3).mul_left h3,h3.mul_left h3⟩
theorem cL {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) {n:ℕ} (hn:n<p) (t:ℕ) :
   IsUnit ((gD n).den:Zm (p^t)) ∧ IsUnit ((gA n).den:Zm (p^t)):=by
 obtain ⟨hD,hA⟩:=fX split
 exact ⟨(eH 6 1 3 1 n t (by decide) (by decide) hD hn).1,
   (eH 3 1 3 2 n t (by decide) (by decide) hA hn).1⟩
theorem cI {p d a j n:ℕ} (h:p ∣ d*j+a) (hj:j<n) :
   p ∣ aK d a n:=h.trans (dvd_prod_of_mem (fun i=>d*i+a) (mem_range.mpr hj))
theorem fe {p:ℕ} [Fact p.Prime] (d a e b n t:ℕ) (hd:0 < d) (he:0 < e)
   (hden:(d*e).Coprime p) (hn:n < p) (hdiv:p^t ∣ aK d a n*aK e b n) :
   residue (p^t) (aw ((a:ℚ)/d) ((b:ℚ)/e) n)=0:=by
 rw [(eH d a e b n t hd he hden hn).2,(ZMod.natCast_eq_zero_iff _ _).mpr hdiv,zero_mul]
theorem gD_mod_prime {p m n:ℕ} [Fact p.Prime] (split:p=6*m+1)
   (hlo:m<n) (hn:n<p):residue p (gD n)=0:=by
 have f:p ∣ aK 6 1 n:=cI (j:=m) (split ▸ dvd_rfl) hlo
 apply Eq.mp (congrArg (fun k:ℕ=>residue k (gD n)=0) (pow_one p))
 exact fe 6 1 3 1 n 1 (by decide) (by decide) (fX split).1 hn
   (by simpa using dvd_mul_of_dvd_left f (aK 3 1 n))
theorem gD_mod_square {p m n:ℕ} [Fact p.Prime] (split:p=6*m+1)
   (hlo:2*m<n) (hn:n<p):residue (p^2) (gD n)=0:=by
 have f:p ∣ aK 6 1 n:=cI (j:=m) (split ▸ dvd_rfl) (by omega)
 have g:p ∣ aK 3 1 n:=cI (j:=2*m) (by rw [show 3*(2*m)+1=p by omega]) hlo
 apply fe 6 1 3 1 n 2 (by decide) (by decide) (fX split).1 hn
 simpa [pow_two] using Nat.mul_dvd_mul f g
theorem gA_mod_prime {p m n:ℕ} [Fact p.Prime] (split:p=6*m+1)
   (hlo:2*m<n) (hn:n<p):residue p (gA n)=0:=by
 have f:p ∣ aK 3 1 n:=cI (j:=2*m) (by rw [show 3*(2*m)+1=p by omega]) hlo
 apply Eq.mp (congrArg (fun k:ℕ=>residue k (gA n)=0) (pow_one p))
 exact fe 3 1 3 2 n 1 (by decide) (by decide) (fX split).2 hn
   (by simpa using dvd_mul_of_dvd_left f (aK 3 2 n))
theorem gA_mod_square {p m n:ℕ} [Fact p.Prime] (split:p=6*m+1)
   (hlo:4*m<n) (hn:n<p):residue (p^2) (gA n)=0:=by
 have f:p ∣ aK 3 1 n:=cI (j:=2*m) (by rw [show 3*(2*m)+1=p by omega]) (by omega)
 have g:p ∣ aK 3 2 n:=cI (j:=4*m) (by rw [show 3*(4*m)+2=p*2 by omega]; exact dvd_mul_right _ _) hlo
 apply fe 3 1 3 2 n 2 (by decide) (by decide) (fX split).2 hn
 simpa [pow_two] using Nat.mul_dvd_mul f g
def av (k:ℕ) (q:ℕ → ℚ) (N:ℕ):Polynomial (Zm k) :=
 ∑ i ∈ range N,Polynomial.monomial i (residue k (q i))
theorem shorten {k d N:ℕ} {q:ℕ → ℚ} (hd:d < N)
   (hv : ∀ i,d < i → i < N → residue k (q i)=0) :
   av k q N=av k q (d+1):=by
 symm
 apply sum_subset (range_mono (by omega:d+1 ≤ N))
 intro i hi hnot
 have hin:=mem_range.mp hi
 have hout:=mt mem_range.mpr hnot
 rw [hv i (by omega) hin,map_zero]
theorem jK {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   av p gD p=av p gD (m+1) ∧
   av (p^2) gD p=av (p^2) gD (2*m+1) ∧
   av p gA p=av p gA (2*m+1) ∧
   av (p^2) gA p=av (p^2) gA (4*m+1) :=
 ⟨shorten (by omega) (fun _=>gD_mod_prime split),
  shorten (by omega) (fun _=>gD_mod_square split),
  shorten (by omega) (fun _=>gA_mod_prime split),
  shorten (by omega) (fun _=>gA_mod_square split)⟩
end aB
end
end
section
noncomputable section
namespace aC
open Polynomial Finset aB
open scoped Polynomial
abbrev gQ:=bM.cA (1/3) (1/2) (2/3)
abbrev gauss3Poly (p:ℕ):=av (p^2) gQ p
abbrev fullWeights (p:ℕ):=(table p (aN p)).map (Int.castRingHom (Zm (p^2)))
theorem split_coprime {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1):(108:ℕ).Coprime p:=by
 have pos:=hp.two_le
 have two:(2:ℕ).Coprime p:=(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
 have three:(3:ℕ).Coprime p:=(hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
 exact (two.pow_left 2).mul_left (three.pow_left 3)
theorem residue_times_108 {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) (s:ℕ) :
   aB.residue (p^2) (gQ s)*(108:Zm (p^2))^s =
     (bk.ax s:Zm (p^2)):=by
 have hc:=((split_coprime hp hm).pow_left s).pow_right 2
 have eq:=(fraction (p^2) (bk.ax s) (108^s) (gQ s) (by positivity) hc
   (by simpa [gQ] using bM.gauss3Coeff_domb s)).2
 rw [eq]
 have iu:=ZMod.coe_mul_inv_eq_one (108^s) hc
 rw [mul_assoc,mul_comm _ ((108:Zm (p^2))^s)]
 rw [show (108:Zm (p^2))^s=((108^s:ℕ):Zm (p^2)) by norm_cast,iu,mul_one]
theorem cleared_scale {p m:ℕ} (hp:p.Prime) (hm:p=6*m+1) :
   C ((4:Zm (p^2))^(2*(p-1)))*(gauss3Poly p).comp (C 108*X) =
   (fullWeights p).comp (C 16*X):=by
 let f:=Int.castRingHom (Zm (p^2))
 change C _*(∑ s ∈ range p,monomial s _).comp _ =
   ((∑ s ∈ range p,monomial s (aN p s)).map f).comp _
 rw [Polynomial.sum_comp,Finset.mul_sum,Polynomial.map_sum,Polynomial.sum_comp]
 apply sum_congr rfl
 intro s hs
 have ap:=mem_range.mp hs
 have common:(aN p s:Zm (p^2))*(16:Zm (p^2))^s =
     (4:Zm (p^2))^(2*(p-1))*(bk.ax s:Zm (p^2)):=by
   simp only [aN,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
   rw [show (16:Zm (p^2))=4^2 by norm_num,←pow_mul,mul_right_comm,←pow_add,
      show 2*(p-1)-2*s+2*s=2*(p-1) by omega]
 simp only [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
   Polynomial.map_X,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←C_pow]
 rw [←mul_assoc,←C_mul,←mul_assoc,←C_mul,←mul_assoc,←C_mul]
 congr 2
 change (4:Zm (p^2))^(2*(p-1))*residue (p^2) (gQ s)*108^s =
   (aN p s:Zm (p^2))*16^s
 rw [mul_assoc,residue_times_108 hp hm s,common]
end aC
end
end
section
noncomputable section
namespace bH
open Polynomial
variable {W K:Type*} [CommRing W] [Field K]
def Jet (red:W →+* K) (π:W) (F:W[X]) (d:ℕ) (h k:K[X]):Prop :=
 ∃ B T:W[X],B.natDegree≤d ∧ F=B+C π*T ∧ B.map red=h ∧ T.map red=k
namespace Jet
variable {red:W →+* K} {π:W} {F:W[X]} {d:ℕ} {h k:K[X]}
theorem head_eq (j:Jet red π F d h k) (hπ:red π=0):F.map red=h:=by
 obtain ⟨B,T,_,rfl,rfl,rfl⟩:=j
 simp [hπ]
theorem comp (j:Jet red π F d h k) (φ:W[X]) :
   Jet red π (F.comp φ) (d*φ.natDegree) (h.comp (φ.map red)) (k.comp (φ.map red)):=by
 obtain ⟨B,T,hB,rfl,rfl,rfl⟩:=j
 refine ⟨B.comp φ,T.comp φ,(natDegree_comp_le).trans (Nat.mul_le_mul_right _ hB),?_,?_,?_⟩
 · simp
 · rw [Polynomial.map_comp]
 · rw [Polynomial.map_comp]
theorem square (j:Jet red π F d h k) (hπ:red π=0) :
   Jet red π (F^2) (2*d) (h^2) (2*h*k):=by
 obtain ⟨B,T,hB,rfl,rfl,rfl⟩:=j
 refine ⟨B^2,2*B*T+C π*T^2,(natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hB)),?_,?_,?_⟩
 · ring
 · simp
 · simp [hπ]
theorem high_coeff (j:Jet red π F d h k) {i:ℕ} (hi:d < i) :
   ∃ t:W,F.coeff i=π*t ∧ red t=k.coeff i:=by
 obtain ⟨B,T,hB,rfl,rfl,rfl⟩:=j
 refine ⟨T.coeff i,?_,?_⟩
 · rw [coeff_add,coeff_eq_zero_of_natDegree_lt (hB.trans_lt hi),zero_add,coeff_C_mul]
 · rw [coeff_map]
theorem exists_of_degree (F:W[X]) (d:ℕ) (hπ:red π=0)
   (ker : ∀ a:W,red a=0 → π ∣ a) (deg:(F.map red).natDegree≤d) :
   ∃ k:K[X],Jet red π F d (F.map red) k:=by
 let B:=PowerSeries.trunc (d+1) (F:Ps W)
 have hb:B.natDegree≤d:=by
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   simp [B,PowerSeries.coeff_trunc,show ¬i < d+1 by omega]
 have dv:C π ∣ F-B:=by
   apply (C_dvd_iff_dvd_coeff _ _).mpr
   intro i
   rw [coeff_sub]
   by_cases hi:i < d+1
   · simp [B,PowerSeries.coeff_trunc,hi]
   · rw [coeff_eq_zero_of_natDegree_lt (by omega:B.natDegree < i),sub_zero]
     apply ker
     rw [←coeff_map]
     exact coeff_eq_zero_of_natDegree_lt (by omega)
 obtain ⟨T,e⟩:=dv
 have form:F=B+C π*T:=by linear_combination e
 refine ⟨T.map red,B,T,hb,form,?_,rfl⟩
 rw [form]
 simp [hπ]
theorem trace_eq {h' k' : K[X]} (j:Jet red π F d h k) (j' : Jet red π F d h' k')
   (hπ:red π=0) (cancel : ∀ a b:W,π*a=π*b → red a=red b)
   (hh:h≠0) (dh:h.natDegree=d) :
   aI h k d=aI h' k' d:=by
 have heads:=(j.head_eq hπ).symm.trans (j'.head_eq hπ)
 subst h'
 apply traceQuot_congr_high h k k' d hh dh
 intro i hi
 obtain ⟨a,ha,ra⟩:=j.high_coeff hi
 obtain ⟨b,hb,rb⟩:=j'.high_coeff hi
 exact ra.symm.trans ((cancel a b (ha.symm.trans hb)).trans rb)
theorem trace_comp {h' k' : K[X]} (j:Jet red π F d h k) (φ:W[X])
   (j' : Jet red π (F.comp φ) (d*φ.natDegree) h' k') (hπ:red π=0)
   (cancel : ∀ a b:W,π*a=π*b → red a=red b) (hh:h≠0) (hd:h.natDegree=d)
   (degree:(φ.map red).natDegree=φ.natDegree) (pos:φ.natDegree≠0)
   (zero:(φ.map red).eval 0=0) :
   aI h' k' (d*φ.natDegree)=(φ.natDegree:K)*aI h k d:=by
 have pos' : (φ.map red).natDegree≠0:=by rwa [degree]
 have nzc:h.comp (φ.map red)≠0:=by
   rw [Ne,comp_eq_zero_iff]
   rintro (e|⟨_,e⟩)
   · exact hh e
   · exact pos' (by rw [e,natDegree_C])
 have e:=(j.comp φ).trace_eq j' hπ cancel nzc (by rw [natDegree_comp,degree,hd])
 rw [←e,←degree]
 exact fv h k _ d hh pos' zero
end Jet
end bH
end
end
section
noncomputable section
namespace aC
open bH Polynomial
open scoped Polynomial
theorem jet_scale {W K:Type*} [CommRing W] [Field K] {red:W →+* K} {π:W}
   {F:W[X]} {d:ℕ} {h k:K[X]} (c:W) (j:Jet red π F d h k) :
   Jet red π (C c*F) d (C (red c)*h) (C (red c)*k):=by
 obtain ⟨B,T,hB,rfl,rfl,rfl⟩:=j
 refine ⟨C c*B,C c*T,(natDegree_C_mul_le _ _).trans hB,?_,?_,?_⟩
 · ring
 · simp
 · simp
theorem trace_scale {K:Type*} [Field K] {c:K} (hc:c≠0)
   (h k:K[X]) (d:ℕ) (hh:0 < h.natDegree) :
   aI (C c*h) (C c*k) d=aI h k d:=by
 have centered_scale:centered d (C c*k)=C c*centered d k:=by
   simp only [centered,derivative_mul,derivative_C,zero_mul,zero_add]; ring
 have divscale:=cR h (centered d k) X (C c) hh (by simp) (by simp)
 simp only [comp_X] at divscale
 rw [aI,centered_scale,div_C_mul,divscale,←mul_assoc,←C_mul,inv_mul_cancel₀ hc,C_1,one_mul]
 rfl
abbrev aJ (p:ℕ):Zm (p^2) →+* Zm p :=
 ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) _
theorem dR {p:ℕ} [Fact p.Prime] {x y:Zm (p^2)}
   (e:(p:Zm (p^2))*x=(p:Zm (p^2))*y):aJ p x=aJ p y:=by
 obtain ⟨a,rfl⟩:=ZMod.natCast_zmod_surjective x
 obtain ⟨b,rfl⟩:=ZMod.natCast_zmod_surjective y
 rw [map_natCast,map_natCast]
 have d:(p:ℤ)^2 ∣ (p:ℤ)*((a:ℤ)-b):=by
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mp
   simp [Int.cast_mul,Int.cast_sub,mul_sub,e]
 rw [sq,mul_dvd_mul_iff_left (show (p:ℤ)≠0 by exact_mod_cast (Fact.out:p.Prime).ne_zero)] at d
 have eq:=(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr d
 simpa only [Int.cast_sub,Int.cast_natCast,sub_eq_zero] using eq
end aC
end
end
section
noncomputable section
namespace aC
open bH Polynomial
open scoped Polynomial
variable {W K:Type*} [CommRing W] [Field K]
theorem cN {R:Type*} [CommRing R] {c:R} (hc:c≠0) :
   (C c*X:R[X]).natDegree=1:=by simpa using natDegree_C_mul_X_pow 1 c hc
theorem compare_scaled_jets {red:W →+* K} {π:W} {F₁ F₂:W[X]} {d:ℕ}
   {h₁ k₁ h₂ k₂:K[X]} (j₁:Jet red π F₁ d h₁ k₁) (j₂:Jet red π F₂ d h₂ k₂)
   (hπ:red π=0) (cancel : ∀ a b:W,π*a=π*b → red a=red b)
   (hd:0 < d) (hhead:h₁.natDegree=d)
   (a b c:W) (ha:red a ≠ 0) (hb:red b ≠ 0) (hc:red c ≠ 0)
   (e:C c*F₂.comp (C b*X)=F₁.comp (C a*X)) :
   h₂.natDegree=d ∧ aI h₁ k₁ d=aI h₂ k₂ d:=by
 have a0:a≠0:=fun eq=>ha (eq ▸ map_zero red)
 have b0:b≠0:=fun eq=>hb (eq ▸ map_zero red)
 have jl:=j₁.comp (C a*X)
 have jr:=jet_scale c (j₂.comp (C b*X))
 simp only [cN a0,cN b0,Nat.mul_one,Polynomial.map_mul,Polynomial.map_C,
   Polynomial.map_X] at jl jr
 rw [e] at jr
 have heads:=(jl.head_eq hπ).symm.trans (jr.head_eq hπ)
 have dh:(h₁.comp (C (red a)*X)).natDegree=d:=by rw [natDegree_comp,cN ha,mul_one,hhead]
 have dh₂:h₂.natDegree=d:=by
   rw [heads,natDegree_C_mul hc,natDegree_comp,cN hb,mul_one] at dh
   exact dh
 have tr:=jl.trace_eq jr hπ cancel (ne_zero_of_natDegree_gt (dh ▸ hd)) dh
 have lt₁:=fv h₁ k₁ (C (red a)*X) d (ne_zero_of_natDegree_gt (hhead ▸ hd))
   (by rw [cN ha]; decide) (by simp)
 have lt₂:=fv h₂ k₂ (C (red b)*X) d (ne_zero_of_natDegree_gt (dh₂ ▸ hd))
   (by rw [cN hb]; decide) (by simp)
 rw [cN ha,Nat.mul_one,Nat.cast_one,one_mul] at lt₁
 rw [cN hb,Nat.mul_one,Nat.cast_one,one_mul] at lt₂
 rw [trace_scale hc _ _ _ (by rw [natDegree_comp,cN hb,mul_one,dh₂]; exact hd),lt₁,lt₂] at tr
 exact ⟨dh₂,tr⟩
end aC
end
end
section
noncomputable section
namespace aC
open bH Polynomial Finset
open scoped Polynomial
theorem registered_weight_jet {p m:ℕ} [Fact p.Prime] (hm:p=6*m+1) :
   Jet (aJ p) (p:Zm (p^2)) (fullWeights p) (2*m) (fN p m) (fb p m):=by
 let f:=Int.castRingHom (Zm (p^2))
 refine ⟨(fj p m).map f,(cu p m).map f,natDegree_map_le.trans (low_degree p m),?_,?_,?_⟩
 · have e:=congrArg (fun q:ℤ[X]=>q.map f) (fz (Fact.out:p.Prime) hm)
   simpa [fullWeights,f] using e.symm
 · ext n; simp only [fN,Polynomial.coeff_map,Int.coe_castRingHom,map_intCast,f]
 · ext n; simp only [fb,Polynomial.coeff_map,Int.coe_castRingHom,map_intCast,f]
theorem normalized_jet_trace {p m:ℕ} [Fact p.Prime] (hm:p=6*m+1)
   {h k:(Zm p)[X]} (j:Jet (aJ p) (p:Zm (p^2)) (gauss3Poly p) (2*m) h k) :
   h.natDegree=2*m ∧
     aI (fN p m) (fb p m) (2*m)=aI h k (2*m):=by
 have hp:=(Fact.out:p.Prime)
 have pos:=hp.two_le
 have h2:(2:Zm p)≠0:=by
   exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
 have h4:(4:Zm p)≠0:=by rw [show (4:Zm p)=2^2 by norm_num]; exact pow_ne_zero _ h2
 have h16:(16:Zm p)≠0:=by rw [show (16:Zm p)=2^4 by norm_num]; exact pow_ne_zero _ h2
 have h108:(108:Zm p)≠0:=by
   have nz:=hp.coprime_iff_not_dvd.mp (split_coprime hp hm).symm
   exact_mod_cast mt (ZMod.natCast_eq_zero_iff 108 p).mp nz
 apply compare_scaled_jets (registered_weight_jet hm) j (by simp)
   (fun _ _ e=>dR e) (by omega) (modHead_degree hp hm)
   (16:Zm (p^2)) 108 (4^(2*(p-1)))
   (by rw [map_ofNat]; exact h16) (by rw [map_ofNat]; exact h108) (by rw [map_pow,map_ofNat]; exact pow_ne_zero _ h4)
   (cleared_scale hp hm)
theorem gW {p m:ℕ} [Fact p.Prime] (hm:p=6*m+1)
   {h k:(Zm p)[X]} (j:Jet (aJ p) (p:Zm (p^2)) (gauss3Poly p) (2*m) h k) :
   ∃ G:Ps (Zm p),
   PowerSeries.mk (fun i=>if i≤6*m then (aG.v p (6*m-i):Zm p) else 0)*G=1 ∧
   (∑ i ∈ range (6*m+1),(i:Zm p)*PowerSeries.coeff i G *
     ((aG.v p (6*m+i)/(p:ℤ):ℤ):Zm p))=3*aI h k (2*m):=by
 obtain ⟨G,hG,he⟩:=iO hm
 exact ⟨G,hG,he.trans (congrArg (3*·) (normalized_jet_trace hm j).2)⟩
end aC
end
end
section
noncomputable section
namespace bM
open PowerSeries
theorem tadd (f g:S):theta (f+g)=theta f+theta g:=by simp [theta,mul_add]
theorem tsub (f g:S):theta (f-g)=theta f-theta g:=by simp [theta,mul_sub]
theorem tc (c:ℚ) (f:S):theta (C c*f)=C c*theta f:=by
 simp [theta,Derivation.leibniz,smul_eq_mul,mul_left_comm]
theorem tx:theta (X:S)=X:=by simp [theta]
theorem ordinary_iff (a b:ℚ) (f:S):Eq2 a b f ↔
   X*(1-X)*(derivative ℚ) ((derivative ℚ) f)+(1-C (1+a+b)*X)*(derivative ℚ) f=C (a*b)*f:=by
 simp only [Eq2,fP,derivative_C,theta,map_add,map_one,map_mul,Derivation.leibniz,derivative_X,smul_eq_mul]
 constructor <;> intro h <;> linear_combination h
theorem theta3_iff (a b c:ℚ) (g:S):Eq3 a b c g ↔
   (1-X)*theta (theta (theta g)) =
   X*(C (a+b+c)*theta (theta g)+C (a*b+b*c+a*c)*theta g+C (a*b*c)*g):=by
 have nonzero:(X:S)≠0:=X_ne_zero
 rw [Eq3,←mul_right_inj' nonzero]
 change theta (theta (theta g))=X*fP a (fP b (fP c g)) ↔ _
 simp only [fP,tadd,tc,map_add,map_mul]
 constructor <;> intro h <;> linear_combination h
def small:S:=gauss (1/6) (1/3)
def large:S:=gauss (1/3) (2/3)
def cubic:S:=gauss3 (1/3) (1/2) (2/3)
theorem small_theta:18*(1-X)*theta (theta small)=X*(9*theta small+small):=by
 have h:=congrArg (fun g:S=>X*g) (gauss_eq2 (1/6) (1/3))
 change theta (theta small)=X*(fP (1/6) (fP (1/3) small)) at h
 simp only [fP,tadd,tc] at h
 simp only [C_eq_algebraMap] at h
 linear_combination (norm:=algebra) 18*h
theorem third_small:18*(1-X)*theta (theta (theta small))=
   X*(27*theta (theta small)+10*theta small+small):=by
 have h:=congrArg theta small_theta
 simp only [mul_assoc,theta_mul,tsub,tadd,tx] at h
 have one:theta (1:S)=0:=by simp [theta]
 have z18:theta (18:S)=0:=by rw [theta,show (derivative ℚ) (18:S)=0 from (derivative ℚ).map_natCast 18,mul_zero]
 have z9:theta (9:S)=0:=by rw [theta,show (derivative ℚ) (9:S)=0 from (derivative ℚ).map_natCast 9,mul_zero]
 rw [one,z18,z9] at h
 linear_combination h
theorem clausen:small^2=cubic:=by
 apply eq3_unique
 · apply (theta3_iff _ _ _ _).mpr
   simp only [sq,theta_mul,tadd,C_eq_algebraMap]
   linear_combination (norm:=algebra) ((algebraMap ℚ S (1/3))*theta small)*small_theta
     + (algebraMap ℚ S (1/9))*small*third_small
 · simp [sq,small,gauss,aw,coeff_zero_eq_constantCoeff]
end bM
end
end
section
noncomputable section
namespace aB
open Finset
def aO (k:ℕ) (q:ℚ) (r:Zm k):Prop :=
 ∃ a:ℤ,∃ d:ℕ,d ≠ 0 ∧ IsUnit (d:Zm k) ∧ q=(a:ℚ)/d ∧ r*(d:Zm k)=a
namespace aO
variable {k:ℕ} {q s:ℚ} {r t:Zm k}
theorem integral (h:aO k q r):IsUnit (q.den:Zm k):=by
 obtain ⟨a,d,_,hd,he,_⟩:=h
 apply (ZMod.isUnit_iff_coprime _ _).mpr
 apply ((ZMod.isUnit_iff_coprime _ _).mp hd).coprime_dvd_left
 rw [he]
 apply Int.natCast_dvd_natCast.mp
 simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Rat.den_dvd a (d:ℤ)
theorem iy (h:IsUnit (q.den:Zm k)):aO k q (residue k q):=by
 refine ⟨q.num,q.den,q.den_nz,h,q.num_div_den.symm,?_⟩
 rw [residue,mul_assoc,mul_comm _ (q.den:Zm k),ZMod.coe_mul_inv_eq_one _ ((ZMod.isUnit_iff_coprime _ _).mp h),mul_one]
theorem value (h:aO k q r):residue k q=r:=by
 have hq:=h.integral
 obtain ⟨a,d,hd,hu,he,hr⟩:=h
 have cross:q.num*(d:ℤ)=a*q.den:=by
   exact_mod_cast (div_eq_div_iff (by exact_mod_cast q.den_nz) (by exact_mod_cast hd)).mp (q.num_div_den.trans he)
 have cross' : (q.num:Zm k)*(d:Zm k)=(a:Zm k)*q.den:=by
   simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun x:ℤ=>(x:Zm k)) cross
 apply hu.mul_right_cancel
 rw [← hr] at cross'
 calc
   residue k q*d=((q.num:Zm k)*d)*(q.den:Zm k)⁻¹:=by unfold residue;ring
   _=(r*d)*((q.den:Zm k)*(q.den:Zm k)⁻¹):=by rw [cross'];ring
   _=_:=by rw [ZMod.coe_mul_inv_eq_one _ ((ZMod.isUnit_iff_coprime _ _).mp hq),mul_one]
theorem intCast (k:ℕ) (a:ℤ):aO k (a:ℚ) (a:Zm k) :=
 ⟨a,1,by decide,by simp,by simp,by simp⟩
theorem add (h:aO k q r) (j:aO k s t):aO k (q+s) (r+t):=by
 obtain ⟨a,d,hd,hu,hq,hr⟩:=h
 obtain ⟨b,e,he,hv,hs,ht⟩:=j
 refine ⟨a*e+b*d,d*e,mul_ne_zero hd he,by simpa using hu.mul hv,?_,?_⟩
 · rw [hq,hs];push_cast
   have:(d:ℚ) ≠ 0:=by exact_mod_cast hd
   have:(e:ℚ) ≠ 0:=by exact_mod_cast he
   field_simp
 · push_cast
   rw [← hr,← ht];ring
theorem mul (h:aO k q r) (j:aO k s t):aO k (q*s) (r*t):=by
 obtain ⟨a,d,hd,hu,hq,hr⟩:=h
 obtain ⟨b,e,he,hv,hs,ht⟩:=j
 refine ⟨a*b,d*e,mul_ne_zero hd he,by simpa using hu.mul hv,?_,?_⟩
 · rw [hq,hs];push_cast;exact div_mul_div_comm _ _ _ _
 · push_cast
   rw [← hr,← ht];ring
theorem sum {ι:Type*} (s:Finset ι) {f:ι → ℚ} {g:ι → Zm k}
   (h : ∀ i ∈ s,aO k (f i) (g i)) :
   aO k (∑ i ∈ s,f i) (∑ i ∈ s,g i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using intCast k 0
 | insert i s hi ih =>
   rw [sum_insert hi,sum_insert hi]
   exact (h i (mem_insert_self i s)).add (ih fun j hj=>h j (mem_insert_of_mem hj))
end aO
theorem bf (k:ℕ) (q:ℕ → ℚ) (N j:ℕ) :
   (av k q N).coeff j=if j < N then residue k (q j) else 0:=by
 simp [av,Polynomial.coeff_monomial]
theorem cp (k:ℕ) (q:ℕ → ℚ) {N:ℕ} (hN:0 < N) :
   (av k q N).natDegree < N:=by
 by_cases h:av k q N=0
 · simpa [h] using hN
 by_contra! hle
 apply Polynomial.leadingCoeff_ne_zero.mpr h
 rw [← Polynomial.coeff_natDegree,bf,if_neg (by omega)]
end aB
end
end
section
noncomputable section
namespace aB
open bM
abbrev gC:=cA (1/3) (1/2) (2/3)
theorem clausen_jet {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) {j:ℕ} (hj:j < p) :
   aO (p^2) (gC j) (((av (p^2) gD p)^2).coeff j):=by
 have ident:gC j=PowerSeries.coeff j (small^2):=by
   rw [clausen,cubic,gauss3,PowerSeries.coeff_mk]
 rw [ident,pow_two small,pow_two (av (p^2) gD p),PowerSeries.coeff_mul,Polynomial.coeff_mul]
 apply aO.sum
 intro ij hm
 have hm':=Finset.HasAntidiagonal.mem_antidiagonal.mp hm
 have hi:ij.1 < p:=by omega
 have hj' : ij.2 < p:=by omega
 simp only [small,gauss,PowerSeries.coeff_mk,bf,if_pos hi,if_pos hj']
 exact (aO.iy (cL split hi 2).1).mul
   (aO.iy (cL split hj' 2).1)
theorem clausen_mod_square {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   (av (p^2) gD (2*m+1))^2=av (p^2) gC p:=by
 have cut:=(jK split).2.1
 ext j
 by_cases hj:j < p
 · rw [← cut,bf,if_pos hj]
   exact (clausen_jet split hj).value.symm
 · rw [bf,if_neg hj]
   apply Polynomial.coeff_eq_zero_of_natDegree_lt
   have hdeg:=cp (p^2) gD (N:=2*m+1) (by omega)
   have hs:=Polynomial.natDegree_pow_le (p:=av (p^2) gD (2*m+1)) (n:=2)
   omega
end aB
end
end
section
noncomputable section
namespace bM
open PowerSeries
def phi:S:=4*X*(1-X)
theorem phi_zero:constantCoeff phi=0:=by simp [phi]
theorem fC:HasSubst phi:=HasSubst.of_constantCoeff_zero phi_zero
theorem dphi:(derivative ℚ) phi=4*(1-2*X):=by
 simp [phi,Derivation.leibniz,smul_eq_mul,show (derivative ℚ) (4:S)=0 from (derivative ℚ).map_natCast 4]
 ring
theorem ddphi:(derivative ℚ) ((derivative ℚ) phi) = -8:=by
 rw [dphi]
 simp [Derivation.leibniz,smul_eq_mul,show (derivative ℚ) (2:S)=0 from (derivative ℚ).map_natCast 2,show (derivative ℚ) (4:S)=0 from (derivative ℚ).map_natCast 4]
 ring
set_option maxHeartbeats 600000 in
theorem quadratic:small.subst phi=large:=by
 apply eq2_unique
 · apply (ordinary_iff _ _ _).mpr
   let E:S →ₐ[ℚ] S:=substAlgHom fC
   have h:=(ordinary_iff _ _ _).mp (gauss_eq2 (1/6) (1/3))
   change X*(1-X)*(derivative ℚ) ((derivative ℚ) small)+(1-C _*X)*(derivative ℚ) small=C _*small at h
   have mapped:=congrArg E h
   have eX:E X=phi:=substAlgHom_X fC
   have eC (c:ℚ):E (C c)=C c:=E.commutes c
   simp only [map_add,map_mul,map_sub,map_one,eX,eC] at mapped
   rw [derivative_subst fC,Derivation.leibniz,derivative_subst fC,ddphi,dphi]
   simp only [←coe_substAlgHom fC]
   change _=C _*E small
   simp only [smul_eq_mul,phi,C_eq_algebraMap] at mapped ⊢
   dsimp only [E] at mapped ⊢
   linear_combination (norm:=algebra) 4*mapped
 · rw [coeff_subst' fC,finsum_eq_single _ 0]
   · simp [small,gauss,aw]
   · intro n hn
     simp [coeff_zero_eq_constantCoeff,phi_zero,zero_pow hn]
end bM
end
end
section
noncomputable section
namespace aB
open Finset bM PowerSeries
open scoped Polynomial
def ak (R:Type*) [CommRing R]:R[X] :=
 4*Polynomial.X*(1 - Polynomial.X)
theorem parameter_map {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) :
   (ak R).map f=ak S:=by
 simp [ak]
theorem integral_kernel (R:Type*) [CommRing R] (i n:ℕ) :
   ((ak R^i).coeff n)=(((ak ℤ^i).coeff n:ℤ):R):=by
 have h:=Polynomial.coeff_map (p:=ak ℤ^i) (Int.castRingHom R) n
 simpa only [Polynomial.map_pow,parameter_map,Int.coe_castRingHom] using h
theorem rational_kernel (i n:ℕ) :
   coeff n (phi^i)=(((ak ℤ^i).coeff n:ℤ):ℚ):=by
 have h:(ak ℚ:Ps ℚ)=phi:=by
   have h4:((4:ℚ[X]):Ps ℚ)=4 :=
     map_ofNat Polynomial.coeToPowerSeries.ringHom 4
   simp only [ak,phi,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_sub,
     Polynomial.coe_one,h4]
 rw [←h,← Polynomial.coe_pow,Polynomial.coeff_coe,integral_kernel]
theorem iL (N n:ℕ) (hn:n < N) :
   gA n = ∑ i ∈ range N,gD i*(((ak ℤ^i).coeff n:ℤ):ℚ):=by
 rw [show gA n=coeff n large by simp [gA,large,gauss]]
 rw [← quadratic,coeff_subst' fC]
 simp only [smul_eq_mul]
 have hg (i:ℕ) (hi : ¬ i < N):coeff n (phi^i)=0:=by
   rw [show phi=PowerSeries.X*(4*(1-PowerSeries.X)) by unfold phi; ring,
     mul_pow,coeff_X_pow_mul',if_neg (by omega)]
 rw [finsum_eq_sum_of_support_subset _ (s:=range N) (by
   intro i hi
   simp only [Finset.mem_coe,mem_range]
   by_contra h
   exact hi (by simp [hg i h]))]
 apply sum_congr rfl
 intro i _
 rw [rational_kernel]
 simp [small,gauss,gD]
theorem compose_coeff (k:ℕ) (q:ℕ → ℚ) (N n:ℕ) :
   ((av k q N).comp (ak (Zm k))).coeff n =
     ∑ i ∈ range N,residue k (q i)*(((ak ℤ^i).coeff n:ℤ):Zm k):=by
 simp only [av,Polynomial.sum_comp,Polynomial.monomial_comp,
   Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]
 apply sum_congr rfl
 intro i _
 rw [integral_kernel (Zm k)]
theorem quadratic_mod_square {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   (av (p^2) gD (2*m+1)).comp (ak (Zm (p^2))) =
     av (p^2) gA (4*m+1):=by
 obtain ⟨_,hD,_,hA⟩:=jK split
 ext n
 by_cases hn:n < p
 · rw [← hD,← hA,compose_coeff,bf,if_pos hn]
   symm
   have hmatch:aO (p^2)
       (∑ i ∈ range p,gD i*(((ak ℤ^i).coeff n:ℤ):ℚ))
       (∑ i ∈ range p,residue (p^2) (gD i) *
         (((ak ℤ^i).coeff n:ℤ):Zm (p^2))):=by
     apply aO.sum
     intro i hi
     exact (aO.iy (cL split (mem_range.mp hi) 2).1).mul
       (aO.intCast _ _)
   rw [← iL p n hn] at hmatch
   exact hmatch.value
 · have hd:(av (p^2) gD (2*m+1)).natDegree ≤ 2*m :=
     Nat.le_of_lt_succ (cp _ _ (by omega))
   have hpdeg:(ak (Zm (p^2))).natDegree ≤ 2:=by
     unfold ak
     compute_degree
   have hc:=(Polynomial.natDegree_comp_le
       (p:=av (p^2) gD (2*m+1)) (q:=ak (Zm (p^2)))).trans (Nat.mul_le_mul hd hpdeg)
   rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hc (by omega)),
     bf,if_neg (by omega)]
end aB
end
end
section
noncomputable section
namespace aC
open bH aB Polynomial Finset
open scoped Polynomial
theorem jk {R:Type*} [CommRing R] (h4:(4:R)≠0) :
   (ak R).natDegree=2:=by
 have e:ak R=C (-(4:R))*X^2+C (4:R)*X^1:=by
   rw [ak,C_neg,show C (4:R)=(4:R[X]) by exact map_ofNat C 4]
   ring
 rw [e,natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr h4)]
 rw [natDegree_C_mul_X_pow _ _ h4,natDegree_C_mul_X_pow _ _ (neg_ne_zero.mpr h4)]
 decide
theorem eV {p m:ℕ} [Fact p.Prime] (hm:p=6*m+1)
   {hD kD hA kA:(Zm p)[X]}
   (jD:Jet (aJ p) (p:Zm (p^2)) (av (p^2) gD (2*m+1)) m hD kD)
   (hdeg:hD.natDegree=m)
   (jA:Jet (aJ p) (p:Zm (p^2)) (av (p^2) gA (4*m+1)) (2*m) hA kA) :
   ∃ G:Ps (Zm p),
   PowerSeries.mk (fun i=>if i≤6*m then (aG.v p (6*m-i):Zm p) else 0)*G=1 ∧
   (∑ i ∈ range (6*m+1),(i:Zm p)*PowerSeries.coeff i G *
     ((aG.v p (6*m+i)/(p:ℤ):ℤ):Zm p))=6*aI hA kA (2*m):=by
 have hp:=(Fact.out:p.Prime)
 have pos:=hp.two_le
 have hπ:aJ p (p:Zm (p^2))=0:=by rw [map_natCast,ZMod.natCast_self]
 have jC:=jD.square hπ
 rw [clausen_mod_square hm] at jC
 obtain ⟨G,hG,he⟩:=gW hm jC
 have hDnz:hD≠0:=ne_zero_of_natDegree_gt (by omega:0 < hD.natDegree)
 have h4:(4:Zm p)≠0:=by
   exact_mod_cast mt (ZMod.natCast_eq_zero_iff 4 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
 have hW:(4:Zm (p^2))≠0:=by
   intro hz
   have:=congrArg (aJ p) hz
   rw [map_ofNat,map_zero] at this
   exact h4 this
 let φ:=ak (Zm (p^2))
 have hw:=jk hW
 have hf:φ.map (aJ p)=ak (Zm p):=by
   simp only [φ,ak,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_one,
     Polynomial.map_X,Polynomial.map_ofNat]
 have hfdeg:(φ.map (aJ p)).natDegree=φ.natDegree:=by rw [hf,jk h4]; exact hw.symm
 have ja' : Jet (aJ p) (p:Zm (p^2)) ((av (p^2) gD (2*m+1)).comp φ)
     (m*φ.natDegree) hA kA:=by
   change Jet _ _ ((av _ _ _).comp (ak _)) _ _ _
   rw [quadratic_mod_square hm,show φ.natDegree=2 from hw,Nat.mul_comm m 2]
   exact jA
 have tr:=jD.trace_comp φ ja' hπ (fun _ _ e=>dR e) hDnz hdeg hfdeg
   (by rw [show φ.natDegree=2 from hw]; decide) (by rw [hf]; simp [ak])
 rw [show φ.natDegree=2 from hw,Nat.mul_comm m 2,Nat.cast_ofNat] at tr
 rw [traceQuot_square hD kD m hDnz] at he
 exact ⟨G,hG,by rw [he,tr]; ring⟩
end aC
end
end
section
noncomputable section
namespace bH
open Polynomial
abbrev gy (p:ℕ):Zm (p^2) →+* Zm p :=
 ZMod.castHom (dvd_pow_self p (by decide:2≠0)) _
theorem ker_reduceSquare (p:ℕ) [Fact p.Prime] (a:Zm (p^2)) (ha:gy p a=0) :
   (p:Zm (p^2)) ∣ a:=by
 obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective a
 rw [map_natCast] at ha
 obtain ⟨b,hb⟩:=(ZMod.natCast_eq_zero_iff n p).mp ha
 exact ⟨b,by rw [hb,Nat.cast_mul]⟩
theorem primeSquare_jet {p:ℕ} [Fact p.Prime] (F:(Zm (p^2))[X]) (d:ℕ)
   (hd:(F.map (gy p)).natDegree ≤ d) :
   ∃ k:(Zm p)[X],Jet (gy p) (p:Zm (p^2)) F d (F.map (gy p)) k :=
 Jet.exists_of_degree F d (by simp) (ker_reduceSquare p) hd
end bH
end
end
section
noncomputable section
namespace aB
open bH aC Polynomial Finset
open scoped Polynomial
theorem map_residue {p:ℕ} (q:ℚ) (hu:IsUnit (q.den:Zm (p^2))) :
   aJ p (residue (p^2) q)=residue p q:=by
 obtain ⟨a,d,hd,hunit,hq,hr⟩:=aO.iy hu
 have mh:aO p q (aJ p (residue (p^2) q)):=by
   refine ⟨a,d,hd,?_,hq,?_⟩
   · simpa using hunit.map (aJ p)
   · simpa using congrArg (aJ p) hr
 exact mh.value.symm
theorem iw {p:ℕ} (q:ℕ → ℚ) (d N:ℕ) (hd:d<N)
   (int : ∀ i < N,IsUnit ((q i).den:Zm (p^2)))
   (fe : ∀ i,d < i → i < N → residue p (q i)=0) :
   (av (p^2) q N).map (aJ p)=av p q (d+1):=by
 ext i
 rw [coeff_map,bf,bf]
 split_ifs with h h'
 · exact map_residue _ (int i h)
 · rw [map_residue _ (int i h),fe i (by omega) h]
 · omega
 · exact map_zero _
theorem D_head {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   (av (p^2) gD (2*m+1)).map (aJ p)=av p gD (m+1) :=
 iw _ _ _ (by omega) (fun i hi=>(cL split (by omega:i<p) 2).1)
   (fun i hi hj=>gD_mod_prime split hi (by omega))
theorem A_head {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   (av (p^2) gA (4*m+1)).map (aJ p)=av p gA (2*m+1) :=
 iw _ _ _ (by omega) (fun i hi=>(cL split (by omega:i<p) 2).2)
   (fun i hi hj=>gA_mod_prime split hi (by omega))
theorem je {p d a n:ℕ} [Fact p.Prime]
   (good : ∀ j<n,0 < d*j+a ∧ d*j+a<p):(aK d a n:Zm p) ≠ 0:=by
 simp only [aK,Nat.cast_prod]
 apply prod_ne_zero_iff.mpr
 intro i hi
 have h:=good i (mem_range.mp hi)
 exact fun z=>Nat.not_dvd_of_pos_of_lt h.1 h.2 ((ZMod.natCast_eq_zero_iff _ _).mp z)
theorem boundary {p:ℕ} [Fact p.Prime] (d a e b n:ℕ)
   (hd:0<d) (he:0<e) (hc:(d*e).Coprime p) (hn:n<p)
   (left : ∀ j<n,0<d*j+a ∧ d*j+a<p) (right : ∀ j<n,0<e*j+b ∧ e*j+b<p) :
   residue p (bM.aw ((a:ℚ)/d) ((b:ℚ)/e) n) ≠ 0:=by
 have eq:=(eH (p:=p) d a e b n 1 hd he hc hn).2
 have tr:=(Fact.out:p.Prime).coprime_factorial_of_lt hn
 have hden:(cM d e n).Coprime p:=(hc.pow_left n).mul_left (tr.symm.pow_left 2)
 have den:=((ZMod.isUnit_iff_coprime _ _).mpr hden).ne_zero
 have clean:residue p (bM.aw ((a:ℚ)/d) ((b:ℚ)/e) n) =
     ((aK d a n:Zm p)*(aK e b n:Zm p))*(cM d e n:Zm p)⁻¹:=by
   apply Eq.mp (congrArg (fun k:ℕ=>residue k (bM.aw ((a:ℚ)/d) ((b:ℚ)/e) n) =
     ((aK d a n:Zm k)*(aK e b n:Zm k))*(cM d e n:Zm k)⁻¹) (pow_one p))
   simpa only [Nat.cast_mul] using eq
 rw [clean]
 exact mul_ne_zero (mul_ne_zero (je left) (je right)) (inv_ne_zero den)
theorem coprimes {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   (6*3).Coprime p ∧ (3*3).Coprime p:=by
 have hp:=(Fact.out:p.Prime)
 have hmin:=hp.two_le
 have h2:(2:ℕ).Coprime p :=
   (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
 have h3:(3:ℕ).Coprime p :=
   (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
 exact ⟨(h2.mul_left h3).mul_left h3,h3.mul_left h3⟩
theorem D_degree {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   (av p gD (m+1)).natDegree=m:=by
 apply natDegree_eq_of_le_of_coeff_ne_zero (Nat.le_of_lt_succ (cp _ _ (by omega)))
 rw [bf,if_pos (by omega)]
 exact boundary 6 1 3 1 m (by decide) (by decide) (coprimes split).1 (by omega)
   (by intro j hj; omega) (by intro j hj; omega)
theorem A_degree {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   (av p gA (2*m+1)).natDegree=2*m:=by
 apply natDegree_eq_of_le_of_coeff_ne_zero (Nat.le_of_lt_succ (cp _ _ (by omega)))
 rw [bf,if_pos (by omega)]
 exact boundary 3 1 3 2 (2*m) (by decide) (by decide) (coprimes split).2 (by omega)
   (by intro j hj; omega) (by intro j hj; omega)
theorem A_head_degree {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) {h k:(Zm p)[X]}
   (jet:Jet (aJ p) (p:Zm (p^2)) (av (p^2) gA (4*m+1)) (2*m) h k) :
   h.natDegree=2*m:=by rw [←jet.head_eq (by simp),A_head split,A_degree split]
theorem canonical_D_jet {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   ∃ h k:(Zm p)[X],Jet (aJ p) (p:Zm (p^2)) (av (p^2) gD (2*m+1)) m h k ∧
     h.natDegree=m:=by
 let F:=av (p^2) gD (2*m+1)
 have hd:(F.map (aJ p)).natDegree=m:=(congrArg natDegree (D_head split)).trans (D_degree split)
 obtain ⟨k,hk⟩:=primeSquare_jet F m hd.le
 exact ⟨_,k,hk,hd⟩
theorem canonical_A_jet {p m:ℕ} [Fact p.Prime] (split:p=6*m+1) :
   ∃ h k:(Zm p)[X],Jet (aJ p) (p:Zm (p^2)) (av (p^2) gA (4*m+1)) (2*m) h k ∧
     h.natDegree=2*m:=by
 let F:=av (p^2) gA (4*m+1)
 have hd:(F.map (aJ p)).natDegree=2*m:=(congrArg natDegree (A_head split)).trans (A_degree split)
 obtain ⟨k,hk⟩:=primeSquare_jet F (2*m) hd.le
 exact ⟨_,k,hk,hd⟩
end aB
end
end
section
noncomputable section
namespace aC
open bH aB Polynomial Finset
open scoped Polynomial
theorem ip {p m:ℕ} [Fact p.Prime] (hm:p=6*m+1)
   {h k:(Zm p)[X]}
   (jA:Jet (aJ p) (p:Zm (p^2)) (av (p^2) gA (4*m+1)) (2*m) h k) :
   ∃ G:Ps (Zm p),
   PowerSeries.mk (fun i=>if i≤6*m then (aG.v p (6*m-i):Zm p) else 0)*G=1 ∧
   (∑ i ∈ range (6*m+1),(i:Zm p)*PowerSeries.coeff i G *
     ((aG.v p (6*m+i)/(p:ℤ):ℤ):Zm p))=6*aI h k (2*m):=by
 obtain ⟨_,_,jD,dD⟩:=canonical_D_jet hm
 exact eV hm jD dD jA
end aC
end
end
section
namespace df
open aX aG
variable {p u:ℕ} [Fact p.Prime]
theorem choose_top (hp:p.Prime) {k:ℕ} (hk:k<p) :
   ((p-1).choose k:Zm p)=(-1)^k:=by
 induction k with
 | zero=>simp
 | succ k ih =>
   have e:(p.choose (k+1):Zm p)=0 :=
     (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_self (Nat.succ_ne_zero _) hk)
   have a:=Nat.choose_succ_succ (p-1) k
   simp only [Nat.succ_eq_add_one,Nat.sub_add_cancel hp.one_le] at a
   have b:=congrArg (fun n:ℕ=>(n:Zm p)) a
   push_cast at b
   rw [e,ih (by omega)] at b
   rw [pow_succ]
   linear_combination -b
theorem four_ne (hp:p.Prime) (sp:p=3*u+1):(4:Zm p)≠0:=by
 intro e
 have dvd:=(ZMod.natCast_eq_zero_iff 4 p).mp e
 have div:p ∣ 2:=hp.dvd_of_dvd_pow (n:=2) (by simpa using dvd)
 have le:=Nat.le_of_dvd (by decide:0<2) div
 have pos:=hp.one_lt
 omega
theorem actual_head (hp:p.Prime) (sp:p=3*u+1) :
   (v p (p-1):Zm p)=(4:Zm p)^u*((2*u).choose u:Zm p)^2:=by
 have p3:3*u=p-1:=by omega
 have even:Even u:=by
   have h:=hp.odd_of_ne_two (by have:=hp.one_lt; omega)
   obtain ⟨k,hk⟩:=h
   exact ⟨u/2,by omega⟩
 have h:=choose_top hp (k:=u) (by omega)
 rw [←p3,even.neg_one_pow] at h
 rw [split_head hp sp]
 simp only [bk.ax,Nat.cast_mul,Nat.cast_pow,h,mul_one]
 rw [show 2*(p-1)-2*u=u+(p-1) by omega,pow_add,ZMod.pow_card_sub_one_eq_one (four_ne hp sp),mul_one]
theorem determinant_from_trace (hp:p.Prime) (sp:p=3*u+1) (x y:ℤ)
   (rep:x^2+3*y^2=(p:ℤ)) (t T:(Zm (p^2)))
   (head:red p t=(v p (p-1):Zm p))
   (trace:(p:(Zm (p^2)))*T=2*((((2*u).choose u):(Zm (p^2)))^(p-1)-1)) :
   t^p*(1-(p:(Zm (p^2)))*T)=4*(x:(Zm (p^2)))^2-2*(p:(Zm (p^2))):=by
 let b:=(((2*u).choose u):(Zm (p^2)))
 have nz:=gE hp sp
 rw [actual_head hp sp] at nz
 have bn:((2*u).choose u:Zm p)≠0:=by intro z; simp [z] at nz
 have nil:(b^(p-1)-1)^2=0:=hX (by
   simp [b,ZMod.pow_card_sub_one_eq_one bn])
 have lower:b^p=b*b^(p-1):=by
   rw [←pow_succ',Nat.sub_add_cancel hp.one_le]
 have l:(b^(p-1))^2*(1-2*(b^(p-1)-1))=1:=by
   linear_combination -(2*b^(p-1)+1)*nil
 rw [fi,head,actual_head hp sp,teich_mul,gG ((2*u).choose u:Zm p) 2,cP,trace]
 change teich ((4:Zm p)^u)*(b^p)^2*(1-2*(b^(p-1)-1))=_
 rw [lower,mul_pow,mul_assoc,show b^2*(b^(p-1))^2*(1-2*(b^(p-1)-1))=b^2 by rw [mul_assoc,l,mul_one]]
 exact cm_scalar_sq hp sp x y rep
end df
end
section
namespace df
open Matrix Finset aG aQ
theorem shifted_int_det {p:ℕ} (hp:0<p) :
   (Matrix.of fun i j:Fin p=>v p (i.val+j.val)).det=(4:ℤ)^(p*(p-1))*a p:=by
 classical
 let f (k:ℕ):=(4:ℤ)^(2*(p-1)-k)*domb k
 let D:Matrix (Fin p) (Fin p) ℤ:=diagonal (fun i:Fin p=>(4:ℤ)^(p-1-i.val))
 let M:Matrix (Fin p) (Fin p) ℤ:=Matrix.of fun i j=>domb (i.val+j.val)
 have ht:(Matrix.of fun i j:Fin p=>v p (i.val+j.val)) =
     Matrix.of (fun i j:Fin p=>PascalHankel.jm (-1:ℤ) f (i.val+j.val)):=by
   ext i j
   exact (registered_shift hp (by have:=i.isLt;have:=j.isLt;omega)).symm
 have hf:(Matrix.of fun i j:Fin p=>f (i.val+j.val))=D*M*D:=by
   ext i j
   simp only [Matrix.of_apply,f,D,M,Matrix.mul_diagonal,Matrix.diagonal_mul]
   rw [show 2*(p-1)-(i.val+j.val)=(p-1-i.val)+(p-1-j.val) by have:=i.isLt;have:=j.isLt;omega,pow_add]
   ring
 have exp:(∑ i:Fin p,(p-1-i.val))*2=p*(p-1):=by
   rw [Fin.sum_univ_eq_sum_range,sum_range_reflect (fun i:ℕ=>i),sum_range_id_mul_two]
 rw [ht,PascalHankel.det_transform,hf,det_mul,det_mul]
 change D.det*M.det*D.det=_*M.det
 rw [mul_right_comm]
 dsimp only [D]
 rw [det_diagonal,prod_pow_eq_pow_sum,←pow_two,←pow_mul,exp]
theorem registered_shifted_det {p u:ℕ} (hp:p.Prime) (sp:p=3*u+1) :
   (a p:Zm (p^2))=(Matrix.of fun i j:Fin p=>(v p (i.val+j.val):Zm (p^2))).det:=by
 have h:=congrArg (Int.castRingHom (Zm (p^2))) (shifted_int_det hp.pos)
 rw [RingHom.map_det,map_mul,map_pow,map_ofNat,four_pow hp sp,one_mul] at h
 exact h.symm
end df
end
section
namespace aG
open Matrix Finset
variable {R ι:Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem square_zero_product (ε:R) (sq:ε*ε=0) (f:ι → R) (s:Finset ι) :
   ∏ i ∈ s,(1+ε*f i)=1+ε*∑ i ∈ s,f i:=by
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert i s hi ih =>
   rw [prod_insert hi,sum_insert hi,ih]
   linear_combination (f i * ∑ j ∈ s,f j)*sq
theorem jx (ε:R) (sq:ε*ε=0) (M:Matrix ι ι R) :
   (1+ε • M).det=1+ε*M.trace:=by
 classical
 let A:=(1+ε • M:Matrix ι ι R)
 have off (i j:ι) (hne:i≠j):A i j=ε*M i j:=by simp [A,one_apply,hne]
 have fe (σ:Equiv.Perm ι) (hn:σ≠1):(∏ i,A (σ i) i)=0:=by
   obtain ⟨i,hi⟩ : ∃ i,σ i≠i:=by
     by_contra! hf
     exact hn (Equiv.ext fun j=>hf j)
   have hij:i ≠ σ.symm i:=by
     intro he
     exact hi (by simpa using congrArg σ he)
   have divis:=Finset.prod_dvd_prod_of_subset {i,σ.symm i} Finset.univ
     (fun k=>A (σ k) k) (Finset.subset_univ _)
   have zero:(∏ k ∈ ({i,σ.symm i} : Finset ι),A (σ k) k)=0:=by
     simp only [Finset.prod_pair hij,Equiv.apply_symm_apply,off _ _ hi,off _ _ hij]
     linear_combination (M (σ i) i*M i (σ.symm i))*sq
   rw [zero] at divis
   exact zero_dvd_iff.mp divis
 change A.det=_
 rw [Matrix.det_apply,Finset.sum_eq_single (1:Equiv.Perm ι)]
 · simpa [A,Matrix.trace] using square_zero_product ε sq (fun i=>M i i) Finset.univ
 · intro σ _ hn
   simp [fe σ hn]
 · simp
theorem det_add_square_zero (ε:R) (sq:ε*ε=0) (U G L:Matrix ι ι R) (inverse:U*G=1) :
   (U+ε•L).det=U.det*(1+ε*(G*L).trace):=by
 have hmat:U*(1+ε•(G*L))=U+ε•L:=by rw [mul_add,mul_one,Matrix.mul_smul,
   ← Matrix.mul_assoc,inverse,one_mul]
 rw [← hmat,Matrix.det_mul,jx ε sq]
end aG
end
section
namespace aG
open Matrix Finset
variable {R:Type*} [CommRing R]
def upper (n:ℕ) (h:ℕ → R):Matrix (Fin n) (Fin n) R :=
 Matrix.of fun i j=>if i.val ≤ j.val then h (j.val-i.val) else 0
theorem bounded_sum (n:ℕ) (i j:ℕ) (hj:j ≤ n) (f:ℕ → R) :
   ∑ k ∈ range n,(if i ≤ k ∧ k < j then f k else 0) =
     ∑ k ∈ range (j-i),f (i+k):=by
 rw [← sum_filter]
 have eq:(range n).filter (fun k=>i ≤ k ∧ k < j)=Finset.Ico i j:=by
   ext k
   simp
   omega
 rw [eq,sum_Ico_eq_sum_range]
theorem upper_inverse {n:ℕ} (h g:ℕ → R)
   (inv : ∀ k < n,∑ r ∈ range (k+1),h r*g (k-r)=if k=0 then 1 else 0) :
   upper n h*upper n g=1:=by
 ext i j
 rw [mul_apply,Matrix.one_apply]
 by_cases hij:i.val ≤ j.val
 · let d:=j.val-i.val
   have hd:d<n:=by dsimp [d]; omega
   let F (k:ℕ):=h (k-i.val)*g (j.val-k)
   trans ∑ k ∈ range n,if i.val ≤ k ∧ k < j.val+1 then F k else 0
   · rw [← Fin.sum_univ_eq_sum_range]
     apply sum_congr rfl
     intro k _
     simp only [upper,Matrix.of_apply,F]
     split_ifs <;> first | rfl | (exfalso; omega) | simp
   rw [bounded_sum _ _ _ (by omega)]
   have len:j.val+1-i.val=d+1:=by dsimp [d]; omega
   rw [len]
   have same:(∑ k ∈ range (d+1),F (i.val+k)) = ∑ k ∈ range (d+1),h k*g (d-k):=by
     apply sum_congr rfl
     intro k _
     simp [F,d,Nat.sub_sub]
   rw [same,inv _ hd]
   simp only [Fin.ext_iff]
   split_ifs <;> first | rfl | dsimp [d] at *; omega
 · have ne:i ≠ j:=fun he=>hij (he ▸ le_refl _)
   rw [if_neg ne]
   apply Finset.sum_eq_zero
   intro k _
   simp only [upper,Matrix.of_apply]
   split_ifs <;> first | (exfalso; omega) | simp
theorem row_tail {n:ℕ} (g e:ℕ → R) (i:Fin n) :
   (upper n g*(upper n e)ᵀ) i i = ∑ k ∈ range (n-i.val),g k*e k:=by
 rw [mul_apply]
 trans ∑ k ∈ range n,if i.val ≤ k ∧ k < n then g (k-i.val)*e (k-i.val) else 0
 · rw [← Fin.sum_univ_eq_sum_range]
   apply sum_congr rfl
   intro k _
   simp only [upper,Matrix.of_apply,Matrix.transpose_apply]
   by_cases le:i.val ≤ k.val
   · rw [if_pos le,if_pos le,if_pos ⟨le,k.isLt⟩]
   · rw [if_neg le,if_neg le,if_neg (fun h=>le h.1),zero_mul]
 rw [bounded_sum _ _ _ le_rfl]
 simp
theorem staircase (q:ℕ → R) (n:ℕ) :
   ∑ i ∈ range n,∑ k ∈ range (n-i),q k = ∑ k ∈ range n,(n-k:ℕ)*q k:=by
 have pad (i:ℕ) :
     ∑ k ∈ range (n-i),q k = ∑ k ∈ range n,if k < n-i then q k else 0:=by
   rw [←sum_filter]
   congr 1
   ext k
   simp
   omega
 simp_rw [pad]
 rw [sum_comm]
 apply sum_congr rfl
 intro k hk
 have cond (i:ℕ):k < n-i ↔ i < n-k:=by omega
 simp_rw [cond]
 rw [←sum_filter]
 have eq:(range n).filter (fun i=>i<n-k)=range (n-k):=by ext i; simp; omega
 simp [eq]
theorem upper_lower_trace (g e:ℕ → R) (n:ℕ) :
   (upper n g*(upper n e)ᵀ).trace = ∑ k ∈ range n,(n-k:ℕ)*(g k*e k):=by
 unfold Matrix.trace
 simp only [Matrix.diag_apply,row_tail]
 rw [Fin.sum_univ_eq_sum_range (fun i=> ∑ k ∈ range (n-i),g k*e k) n]
 exact staircase _ _
theorem toeplitz_lift {n:ℕ} (ε:R) (square:ε*ε=0) (h g e:ℕ → R)
   (inv : ∀ k < n,∑ r ∈ range (k+1),h r*g (k-r)=if k=0 then 1 else 0) :
   (upper n h+ε • (upper n e)ᵀ).det =
   (h 0)^n*(1+ε*(∑ k ∈ range n,(n-k:ℕ)*(g k*e k))):=by
 rw [det_add_square_zero ε square _ (upper n g) _ (upper_inverse h g inv),
   upper_lower_trace,Matrix.det_of_isUpperTriangular]
 · simp [upper]
 · intro i j hij
   exact if_neg (show ¬i.val ≤ j.val from Nat.not_le.mpr hij)
end aG
end
section
namespace A228289
open Finset Equiv.Perm
theorem sign_revPerm (n:ℕ) :
   sign (Fin.revPerm (n:=n))=(-1:ℤˣ)^(n/2):=by
 rw [sign_eq_prod_prod_Iio]
 have row (j:Fin n) :
     (∏ i ∈ Iio j,if Fin.revPerm i < Fin.revPerm j then (1:ℤˣ) else -1) =
       (-1:ℤˣ)^j.val:=by
   calc
     _ = ∏ _i ∈ Iio j,(-1:ℤˣ):=by
       apply prod_congr rfl
       intro i hi
       exact if_neg (by simpa only [Fin.revPerm_apply,Fin.rev_lt_rev] using
         (not_lt_of_ge (mem_Iio.mp hi).le))
     _=_:=by simp
 simp_rw [row]
 clear row
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [Fin.prod_univ_castSucc]
   simp only [Fin.val_castSucc,Fin.val_last,ih,← pow_add]
   apply Units.ext
   simp only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one]
   rw [neg_one_pow_eq_pow_mod_two (n/2+n),neg_one_pow_eq_pow_mod_two ((n+1)/2)]
   congr 1
   rw [Nat.add_mod]
   rcases Nat.mod_two_eq_zero_or_one n with he | ho
   · rw [he,add_zero,Nat.mod_mod,show (n+1)/2=n/2 by omega]
   · rw [ho,show (n+1)/2=n/2+1 by omega,Nat.add_mod (n/2) 1 2]
theorem gn {n:ℕ} {R:Type*} [CommRing R]
   (M:Matrix (Fin n) (Fin n) R) :
   (M.submatrix id Fin.rev).det=(-1:R)^(n/2)*M.det:=by
 rw [show M.submatrix id Fin.rev=M.submatrix id (Fin.revPerm (n:=n)) from rfl,
   Matrix.det_permute',sign_revPerm]
 simp
end A228289
end
section
namespace aG
open Matrix Finset
theorem hankel_lift {R:Type*} [CommRing R] {n:ℕ} (ε:R) (square:ε*ε=0)
   (v g e:ℕ → R) (e0:e 0=0)
   (tail : ∀ k,0 < k → k < n → v (n-1+k)=ε*e k)
   (inv : ∀ k < n,∑ r ∈ range (k+1),v (n-1-r)*g (k-r)=if k=0 then 1 else 0) :
   (Matrix.of (fun i j:Fin n=>v (i.val+j.val))).det =
     (-1:R)^(n/2)*(v (n-1))^n*(1+ε*(∑ k ∈ range n,(n-k:ℕ)*(g k*e k))):=by
 let h (k:ℕ):=v (n-1-k)
 let T:=upper n h+ε • (upper n e)ᵀ
 have he:Matrix.of (fun i j:Fin n=>v (i.val+j.val))=T.submatrix id Fin.rev:=by
   ext i j
   simp only [Matrix.of_apply,T,Matrix.submatrix_apply,id_eq,Matrix.add_apply,Matrix.smul_apply,
     Matrix.transpose_apply,smul_eq_mul,upper,Fin.val_rev]
   have hi:=i.isLt
   have hj:=j.isLt
   split_ifs <;> rename_i h1 h2
   · have hz:i.val - (n - (j.val+1))=0:=by omega
     have ne:n-1-(n-(j.val+1)-i.val)=i.val+j.val:=by omega
     simp [h,e0,hz,ne]
   · have ne:n-1-(n-(j.val+1)-i.val)=i.val+j.val:=by omega
     simp [h,ne]
   · have hk:0 < i.val-(n-(j.val+1)):=by omega
     have lt:i.val-(n-(j.val+1))<n:=by omega
     have he' : n-1+(i.val-(n-(j.val+1)))=i.val+j.val:=by omega
     simpa [he'] using tail _ hk lt
   · omega
 rw [he,A228289.gn]
 dsimp only [T]
 rw [toeplitz_lift ε square h g e inv]
 simp [h,mul_assoc]
end aG
end
section
namespace df
open PowerSeries Finset aX aG
variable {p:ℕ} [Fact p.Prime]
theorem p_mul_of_red_eq {a b:(Zm (p^2))} (h:red p a=red p b):(p:(Zm (p^2)))*a=(p:(Zm (p^2)))*b:=by
 have kill (z:(Zm (p^2))) (hz:red p z=0):(p:(Zm (p^2)))*z=0:=by
   obtain ⟨n,rfl⟩:=ZMod.natCast_zmod_surjective z
   rw [map_natCast,ZMod.natCast_eq_zero_iff] at hz
   obtain ⟨k,rfl⟩:=hz
   rw [Nat.cast_mul,←mul_assoc,←pow_two,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
 have zero:=kill (a-b) (by rw [map_sub,h,sub_self])
 linear_combination zero
theorem lift_reciprocal {u:ℕ} (hp:p.Prime) (sp:p=3*u+1) (G:Ps (Zm p))
   (inv:mk (fun j=>if j≤p-1 then (v p (p-1-j):Zm p) else 0)*G=1) :
   ∃ g:ℕ → (Zm (p^2)),(∀ k,red p (g k)=coeff k G) ∧
      ∀ k<p,∑ r ∈ range (k+1),(v p (p-1-r):(Zm (p^2)))*g (k-r)=if k=0 then 1 else 0:=by
 let H:Ps (Zm (p^2)):=mk fun j=>if j≤p-1 then (v p (p-1-j):(Zm (p^2))) else 0
 have hu:IsUnit H:=by
   rw [PowerSeries.isUnit_iff_constantCoeff]
   simpa [H,←coeff_zero_eq_constantCoeff_apply] using head_unit hp sp
 obtain ⟨a,ha⟩:=hu
 let L:Ps (Zm (p^2)):= ↑a⁻¹
 have prod:H*L=1:=by rw [←ha];exact a.mul_inv
 have mapH:PowerSeries.map (red p) H=mk (fun j=>if j≤p-1 then (v p (p-1-j):Zm p) else 0):=by
   ext j
   simp [H,apply_ite (red p)]
 have mapL:PowerSeries.map (red p) L=G:=by
   have g:=congrArg (PowerSeries.map (red p)) prod
   rw [map_mul,map_one] at g
   rw [←mapH] at inv
   calc
     _=(PowerSeries.map (red p) L)*(PowerSeries.map (red p) H*G):=by rw [inv,mul_one]
     _=(PowerSeries.map (red p) H*PowerSeries.map (red p) L)*G:=by ring
     _=G:=by rw [g,one_mul]
 refine ⟨fun i=>coeff i L,fun i=> ?_,fun k hk=> ?_⟩
 · rw [←mapL,coeff_map]
 · have c:=congrArg (coeff k) prod
   rw [coeff_one,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at c
   rw [←c]
   apply sum_congr rfl
   intro r hr
   dsimp only [H]
   rw [coeff_mk,if_pos (by have:=mem_range.mp hr;omega)]
theorem jL {u:ℕ} (hp:p.Prime) (sp:p=3*u+1) (G:Ps (Zm p))
   (inv:mk (fun j=>if j≤p-1 then (v p (p-1-j):Zm p) else 0)*G=1) :
   let T:= ∑ j ∈ range p,(j:Zm p)*coeff j G*((v p (p-1+j)/(p:ℤ):ℤ):Zm p)
   (aQ.a p:(Zm (p^2)))=(-1:(Zm (p^2)))^(p/2)*(v p (p-1):(Zm (p^2)))^p*(1-(p:(Zm (p^2)))*teich T):=by
 intro T
 let V (k:ℕ):(Zm (p^2)):=(v p k:(Zm (p^2)))
 let e (k:ℕ):(Zm (p^2)):=if k=0 then 0 else ((v p (p-1+k)/(p:ℤ):ℤ):(Zm (p^2)))
 obtain ⟨g,gred,gcoef⟩:=lift_reciprocal hp sp G inv
 have nil:(p:(Zm (p^2)))*(p:(Zm (p^2)))=0:=by rw [←pow_two,←Nat.cast_pow,ZMod.natCast_self]
 have tail (k:ℕ) (hk:0<k) (_:k<p):V (p-1+k)=(p:(Zm (p^2)))*e k:=by
   have dvd:=tail_dvd hp (k:=p-1+k) (by have:=hp.one_le;omega)
   dsimp [V,e]
   rw [if_neg hk.ne',←Int.cast_natCast p,←Int.cast_mul,mul_comm,Int.ediv_mul_cancel dvd]
 have det:=hankel_lift (n:=p) (p:(Zm (p^2))) nil V g e (by simp [e]) tail gcoef
 rw [registered_shifted_det hp sp,det]
 let A:= ∑ k ∈ range p,((p-k:ℕ):(Zm (p^2)))*(g k*e k)
 have r:red p A = -T:=by
   dsimp [A,T]
   rw [map_sum,←sum_neg_distrib]
   apply sum_congr rfl
   intro k hk
   have hle:k≤p:=(mem_range.mp hk).le
   by_cases kz:k=0
   · simp [kz,e]
   · simp only [e,if_neg kz,map_mul,map_sub,map_natCast,map_intCast,gred,Nat.cast_sub hle,ZMod.natCast_self,zero_sub]
     ring
 have eq:(p:(Zm (p^2)))*A=(p:(Zm (p^2)))*(-teich T):=p_mul_of_red_eq (by rw [map_neg,red_teich,r])
 change _*(1+(p:(Zm (p^2)))*A)=_
 rw [eq,mul_neg,←sub_eq_add_neg]
end df
end
section
namespace df
open Finset aX aG PowerSeries aQ
variable {p u:ℕ} [Fact p.Prime]
theorem ie (hp:p.Prime) (sp:p=3*u+1) (x y:ℤ)
   (rep:(p:ℤ)=x^2+3*y^2) (G:Ps (Zm p))
   (inv:mk (fun j=>if j≤p-1 then (v p (p-1-j):Zm p) else 0)*G=1)
   (value:(∑ j ∈ range p,(j:Zm p)*coeff j G*((v p (p-1+j)/(p:ℤ):ℤ):Zm p)) =
     2*(((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p)) :
   a p ≡ (-1)^((p-1)/2)*(4*x^2-2*p) [ZMOD (p:ℤ)^2]:=by
 let B:ℕ:=(2*u).choose u
 let q:ℤ:=((B:ℤ)^(p-1)-1)/(p:ℤ)
 let T:= ∑ j ∈ range p,(j:Zm p)*coeff j G*((v p (p-1+j)/(p:ℤ):ℤ):Zm p)
 have nz:=gE hp sp
 rw [actual_head hp sp] at nz
 have bn:(B:Zm p)≠0:=by intro z;dsimp [B] at z;simp [z] at nz
 have dvd:(p:ℤ) ∣ (B:ℤ)^(p-1)-1:=by
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
   push_cast
   rw [ZMod.pow_card_sub_one_eq_one bn,sub_self]
 have part:(p:ℤ)*q=(B:ℤ)^(p-1)-1:=by rw [mul_comm];exact Int.ediv_mul_cancel dvd
 have sq:(p:(Zm (p^2)))*(q:(Zm (p^2)))=(B:(Zm (p^2)))^(p-1)-1:=by exact_mod_cast congrArg (fun n:ℤ=>(n:(Zm (p^2)))) part
 have trace:(p:(Zm (p^2)))*teich T=2*((B:(Zm (p^2)))^(p-1)-1):=by
   have e:red p (teich T)=red p (2*(q:(Zm (p^2)))):=by simpa only [red_teich,map_mul,map_ofNat,map_intCast] using value
   rw [p_mul_of_red_eq e,←sq]; ring
 have c:=determinant_from_trace hp sp x y rep.symm (v p (p-1):(Zm (p^2))) (teich T) (by simp) trace
 have h:=jL hp sp G inv
 change (a p:(Zm (p^2)))=(-1:(Zm (p^2)))^(p/2)*(v p (p-1):(Zm (p^2)))^p*(1-(p:(Zm (p^2)))*teich T) at h
 rw [mul_assoc,c] at h
 have eqdiv:p/2=(p-1)/2:=by
   obtain ⟨n,eqn⟩:=hp.odd_of_ne_two (by have:=hp.one_lt; omega)
   omega
 rw [eqdiv] at h
 rw [←Nat.cast_pow,←ZMod.intCast_eq_intCast_iff]
 push_cast
 exact h
end df
end
section
namespace cm
open Finset Finset.Nat
theorem hockey (n k:ℕ) : ∑ i ∈ range n,i.choose k=n.choose (k+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>rw [sum_range_succ,ih,Nat.choose_succ_succ',Nat.add_comm]
theorem iQ (p j k:ℕ) :
   ∑ a ∈ range p,(j+a).choose k =
     ∑ i ∈ antidiagonal k,j.choose i.1*p.choose (i.2+1):=by
 simp_rw [Nat.add_choose_eq j]
 rw [sum_comm]
 exact sum_congr rfl (fun i _=>by rw [←mul_sum,hockey])
theorem double_window (p j k:ℕ) :
   ∑ a ∈ range p,∑ b ∈ range p,(j+a+b).choose k =
     ∑ i ∈ antidiagonal k,∑ t ∈ antidiagonal i.1,
       (j.choose t.1*p.choose (t.2+1))*p.choose (i.2+1):=by
 simp_rw [iQ p (j+_) k]
 rw [sum_comm]
 exact sum_congr rfl (fun i _=>by rw [←sum_mul,iQ,sum_mul])
theorem single_window_dvd {p:ℕ} (hp:p.Prime) (j k:ℕ) (low:k+1<p) :
   p ∣ ∑ a ∈ range p,(j+a).choose k:=by
 rw [iQ]
 apply Finset.dvd_sum
 intro i hi
 have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hi
 exact dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)) _
theorem double_window_dvd_sq {p:ℕ} (hp:p.Prime) (j k:ℕ) (low:k+2≤p) :
   p^2 ∣ ∑ a ∈ range p,∑ b ∈ range p,(j+a+b).choose k:=by
 rw [double_window,pow_two]
 apply Finset.dvd_sum
 intro i hi
 apply Finset.dvd_sum
 intro t ht
 have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hi
 have g:=Finset.HasAntidiagonal.mem_antidiagonal.mp ht
 apply Nat.mul_dvd_mul (dvd_mul_of_dvd_right _ _) _
 · exact hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)
 · exact hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)
theorem double_window_dvd {p:ℕ} (hp:p.Prime) (j k:ℕ) (mid:k+2<2*p) :
   p ∣ ∑ a ∈ range p,∑ b ∈ range p,(j+a+b).choose k:=by
 rw [double_window]
 apply Finset.dvd_sum
 intro i hi
 apply Finset.dvd_sum
 intro t ht
 have h:=Finset.HasAntidiagonal.mem_antidiagonal.mp hi
 have g:=Finset.HasAntidiagonal.mem_antidiagonal.mp ht
 by_cases lo:i.2+1<p
 · exact dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) lo) _
 · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_choose_self (Nat.succ_ne_zero _) (by omega)) _) _
end cm
end
section
namespace cm
open Finset bk
theorem inert_row {p:ℕ} (hp:p.Prime) (inert:p%3=2) (w:ℕ → ℤ) (a:ℕ) :
   (p:ℤ) ∣ ∑ b ∈ range p,∑ j ∈ range p,
     (w j*(ax j:ℤ))*((j+(a+b)).choose (3*j):ℤ):=by
 rw [sum_comm]
 apply Finset.dvd_sum
 intro j hj
 have jlt:=mem_range.mp hj
 simp_rw [←Nat.add_assoc,←mul_sum]
 by_cases high:p≤2*j
 · have d:=dvd_trans (dvd_pow_self p (by decide:2≠0)) (cy hp jlt high)
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
 by_cases mid:p≤3*j
 · have d:=cQ hp (by omega) mid
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
 have wdiv:=single_window_dvd hp (j+a) (3*j) (by omega)
 apply dvd_mul_of_dvd_right _ _
 exact_mod_cast wdiv
theorem inert_total {p:ℕ} (hp:p.Prime) (inert:p%3=2) (w:ℕ → ℤ) :
   (p:ℤ)^2 ∣ ∑ a ∈ range p,∑ b ∈ range p,∑ j ∈ range p,
     (w j*(ax j:ℤ))*((j+(a+b)).choose (3*j):ℤ):=by
 conv_rhs=>enter [2,a]; rw [sum_comm]
 rw [sum_comm]
 apply Finset.dvd_sum
 intro j hj
 have jlt:=mem_range.mp hj
 simp_rw [←Nat.add_assoc,←mul_sum]
 by_cases high:p≤2*j
 · have d:=cy hp jlt high
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast d) _) _
 by_cases mid:p≤3*j
 · have d:=cQ hp (by omega) mid
   have wdiv:=double_window_dvd hp j (3*j) (by omega)
   rw [pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right (by exact_mod_cast d) _) (by exact_mod_cast wdiv)
 have wdiv:=double_window_dvd_sq hp j (3*j) (by omega)
 exact dvd_mul_of_dvd_right (by exact_mod_cast wdiv) _
end cm
end
section
namespace cm
open Finset aQ bk
theorem weighted_entry (sun:eR) {p a b:ℕ} (ha:a<p) (hb:b<p) :
   4^(p-1-a)*domb (a+b)*4^(p-1-b) =
     ∑ j ∈ range p,((4:ℤ)^(2*(p-1)-2*j)*(ax j:ℤ))*
       ((j+(a+b)).choose (3*j):ℤ):=by
 rw [←scaled_expand sun (by omega) (by omega)]
 rw [show 2*(p-1)-(a+b)=(p-1-a)+(p-1-b) by omega,pow_add]
 ring
theorem weighted_row (sun:eR) {p:ℕ} (hp:p.Prime) (inert:p%3=2)
   (i:ℕ) (hi:i<p) :
   (p:ℤ) ∣ ∑ j ∈ range p,4^(p-1-i)*domb (i+j)*4^(p-1-j):=by
 convert inert_row hp inert (fun j=>(4:ℤ)^(2*(p-1)-2*j)) i using 1
 exact sum_congr rfl fun j hj=>weighted_entry sun hi (mem_range.mp hj)
theorem weighted_total (sun:eR) {p:ℕ} (hp:p.Prime) (inert:p%3=2) :
   (p:ℤ)^2 ∣ ∑ i ∈ range p,∑ j ∈ range p,4^(p-1-i)*domb (i+j)*4^(p-1-j):=by
 convert inert_total hp inert (fun j=>(4:ℤ)^(2*(p-1)-2*j)) using 1
 refine sum_congr rfl (fun i hi=>sum_congr rfl (fun j hj=> ?_))
 exact weighted_entry sun (mem_range.mp hi) (mem_range.mp hj)
end cm
end
section
open Finset Matrix
namespace A228289
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem iW (B:Matrix ι ι ℤ) (i:ι) (p:ℤ)
   (hr : ∀ j,p ∣ B i j) (hc : ∀ j,p ∣ B j i) (hb:p^2 ∣ B i i) :
   p^2 ∣ B.det:=by
 classical
 rw [Matrix.det_apply]
 apply Finset.dvd_sum
 intro σ _
 rw [Units.smul_def,zsmul_eq_mul]
 apply dvd_mul_of_dvd_right
 by_cases hi:σ i=i
 · have h:=Finset.dvd_prod_of_mem (fun j=>B (σ j) j) (Finset.mem_univ i)
   rw [hi] at h
   exact hb.trans h
 · have hij:i ≠ σ.symm i:=by
     intro he
     exact hi (by simpa using congrArg σ he)
   have h:=Finset.prod_dvd_prod_of_subset {i,σ.symm i} Finset.univ
     (fun k=>B (σ k) k) (Finset.subset_univ _)
   simp [hij] at h
   rw [pow_two]
   exact (mul_dvd_mul (hc (σ i)) (hr (σ.symm i))).trans h
theorem gS (A:Matrix ι ι ℤ) (hA:A.IsSymm)
   (i:ι) (v:ι → ℤ) (hv:v i=1) (p:ℤ)
   (hker : ∀ j,p ∣ (A *ᵥ v) j) (hquad:p^2 ∣ dotProduct v (A *ᵥ v)) :
   p^2 ∣ A.det:=by
 classical
 let T:=(1:Matrix ι ι ℤ).updateCol i v
 let B:=Tᵀ*(A*T)
 have ht:T.det=1:=by
   change ((1:Matrix ι ι ℤ).updateCol i v).det=1
   rw [← Matrix.cramer_apply,Matrix.cramer_one]
   exact hv
 have hsym:B.IsSymm:=by
   change (Tᵀ*(A*T))ᵀ=Tᵀ*(A*T)
   simp [Matrix.transpose_mul,hA.eq,Matrix.mul_assoc]
 have hi (k:ι):(A*T) k i=(A *ᵥ v) k:=by
   simp [Matrix.mul_apply,T,Matrix.mulVec,dotProduct]
 have hcol (j:ι):B j i = ∑ k,T k j*(A *ᵥ v) k:=by
   change (Tᵀ*(A*T)) j i=_
   rw [Matrix.mul_apply]
   simp only [Matrix.transpose_apply,hi]
 have hc (j:ι):p ∣ B j i:=by
   rw [hcol]
   exact Finset.dvd_sum (fun k _=>dvd_mul_of_dvd_right (hker k) _)
 have hr (j:ι):p ∣ B i j:=by rw [hsym.apply j i]; exact hc j
 have hb:p^2 ∣ B i i:=by simpa [hcol,T,dotProduct] using hquad
 have h:=iW B i p hr hc hb
 simpa [B,Matrix.det_mul,Matrix.det_transpose,ht] using h
end A228289
end
section
open Finset Matrix
namespace A228289
theorem gb (p:ℕ) (hp:Odd p) (f:ℕ → ℤ)
   (hrow : ∀ i < p,(p:ℤ) ∣ ∑ j ∈ range p,
     4^(p - 1 - i)*f (i+j)*4^(p - 1 - j))
   (htotal:(p:ℤ)^2 ∣ ∑ i ∈ range p,∑ j ∈ range p,
     4^(p - 1 - i)*f (i+j)*4^(p - 1 - j)) :
   (p:ℤ)^2 ∣ (Matrix.of fun i j:Fin p=>f (i.val+j.val)).det:=by
 classical
 have hpos:0 < p:=by obtain ⟨t,ht⟩:=hp; omega
 let d (i:Fin p):ℤ:=4^(p - 1 - i.val)
 let D:=diagonal d
 let A:=Matrix.of fun i j:Fin p=>f (i.val+j.val)
 let B:=D*A*D
 have hb (i j:Fin p):B i j=d i*f (i.val+j.val)*d j:=by
   simp [B,D,A,Matrix.mul_diagonal,Matrix.diagonal_mul]
 have hsym:B.IsSymm:=by
   ext i j
   simp only [transpose_apply,hb,add_comm (j:ℕ) (i:ℕ)]
   ring
 have hrow' (i:Fin p):(p:ℤ) ∣ (B *ᵥ fun _=>(1:ℤ)) i:=by
   simpa [mulVec,dotProduct,hb,d,← Fin.sum_univ_eq_sum_range] using hrow i i.isLt
 have ht' : (p:ℤ)^2 ∣ dotProduct (fun _=>1) (B *ᵥ fun _=>1):=by
   simpa [mulVec,dotProduct,hb,d,← Fin.sum_univ_eq_sum_range] using htotal
 have h:=gS B hsym ⟨0,hpos⟩ (fun _=>1) rfl _ hrow' ht'
 have hp2:IsCoprime (p:ℤ) 2:=by
   obtain ⟨k,hk⟩:=hp
   use 1, -(k:ℤ)
   rw [hk]
   push_cast
   ring
 have hfour:IsCoprime (p:ℤ) 4:=by convert hp2.pow_right (n:=2) using 1; norm_num
 have hD:IsCoprime ((p:ℤ)^2) D.det:=by
   rw [show D=diagonal d from rfl,det_diagonal]
   exact IsCoprime.prod_right (fun i _=>hfour.pow)
 rw [show B=D*A*D from rfl,det_mul,det_mul] at h
 exact hD.dvd_of_dvd_mul_left (hD.dvd_of_dvd_mul_right h)
end A228289
end
section
namespace cm
open aQ
theorem inert_branch_of_sun (sun:eR) (p:ℕ) (hp:p.Prime) (inert:p%3=2) :
   a p ≡ 0 [ZMOD (p:ℤ)^2]:=by
 apply Int.modEq_zero_iff_dvd.mpr
 rcases hp.eq_two_or_odd with rfl | odd
 · change (2:ℤ)^2 ∣ (Matrix.of fun i j:Fin 2=>domb (i.val+j.val)).det
   rw [Matrix.det_fin_two]
   decide
 · exact A228289.gb p (Nat.odd_iff.mpr odd) domb (weighted_row sun hp inert)
     (weighted_total sun hp inert)
end cm
end
section
namespace cm
open aQ
theorem inert_branch (p:ℕ) (hp:p.Prime) (inert:p%3=2) :
   a p ≡ 0 [ZMOD (p:ℤ)^2] :=
 inert_branch_of_sun fD.gF p hp inert
end cm
end
section
namespace A228289
theorem jJ {R:Type*} [CommRing R] (f:ℕ → R) (n:ℕ)
   (tail : ∀ k,n ≤ k → k ≤ 2*n-2 → f k=0) :
   (Matrix.of (fun i j:Fin n=>f (i.val+j.val))).det =
     (-1:R)^(n/2)*f (n-1)^n:=by
 let M:=Matrix.of fun i j:Fin n=>f (i.val+j.val)
 let U:=M.submatrix id Fin.rev
 have upper:U.IsUpperTriangular:=by
   intro i j h
   have hji:j.val < i.val:=h
   change f (i.val+(n-(j.val+1)))=0
   exact tail _ (by omega) (by omega)
 have middle (i:Fin n):U i i=f (n-1):=by
   change f (i.val+(n-(i.val+1)))=f (n-1)
   congr 1
   omega
 have unreverse:U.submatrix id Fin.rev=M:=by
   ext i j
   simp [U,Matrix.submatrix_apply]
 calc
   M.det=(-1:R)^(n/2)*U.det:=unreverse ▸ gn U
   _=_:=by rw [Matrix.det_of_isUpperTriangular upper]; simp [middle]
theorem int_hankel_eq_mod_of_zero_tail (f:ℕ → ℤ) (n modulus:ℕ)
   (tail : ∀ k,n ≤ k → k ≤ 2*n-2 → (f k:Zm modulus)=0) :
   ((Matrix.of (fun i j:Fin n=>f (i.val+j.val))).det:Zm modulus) =
     (-1:Zm modulus)^(n/2)*(f (n-1):Zm modulus)^n:=by
 let M:=Matrix.of (fun i j:Fin n=>f (i.val+j.val))
 change (Int.castRingHom (Zm modulus)) M.det=_
 rw [RingHom.map_det]
 exact jJ (fun k=>(f k:Zm modulus)) n tail
end A228289
end
section
namespace di
open Finset PowerSeries aG
theorem of_split_trace
   (trace : ∀ (p m:ℕ) [Fact p.Prime],p=6*m+1 →
      ∃ G:Ps (Zm p),
        mk (fun j=>if j≤6*m then (v p (6*m-j):Zm p) else 0)*G=1 ∧
        (∑ j ∈ range (6*m+1),(j:Zm p)*coeff j G*((v p (6*m+j)/(p:ℤ):ℤ):Zm p)) =
        2*(((((2*(2*m)).choose (2*m):ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p)) :
   aQ.MainStmt:=by
 refine ⟨?_,cm.inert_branch⟩
 intro p hp split x y rep
 let:Fact p.Prime:=⟨hp⟩
 have oddp:=hp.odd_of_ne_two (by intro e; simp [e] at split)
 obtain ⟨t,ht⟩:=oddp
 let m:=p/6
 have sp:p=6*m+1:=by dsimp [m]; omega
 obtain ⟨G,inv,eq⟩:=trace p m sp
 have pred:p-1=6*m:=by omega
 apply df.ie (u:=2*m) hp (by omega) x y rep G
 · simpa only [pred] using inv
 · simpa only [pred,show 6*m+1=p from sp.symm] using eq
end di
end
section
namespace dW
def fF (n:ℕ):ℤ:=((2*n).choose n:ℤ)*((3*n).choose n:ℤ)
def dK:Prop :=
 ∀ p u:ℕ,p.Prime → p=3*u+1 → ∀ b:ℕ → Zm p,
   (∀ k ≤ u,∑ r ∈ Finset.range (k+1),(fF (u-r):Zm p)*b (k-r) =
     if k=0 then 1 else 0) →
   (∑ d ∈ Finset.range (u+1),(3:Zm p)*d*b d*((fF (u+d)/(p:ℤ):ℤ):Zm p)) =
     (((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p)
end dW
end
section
noncomputable section
namespace dW
open Finset Polynomial
theorem fV (H:dK)
   {p u:ℕ} [Fact p.Prime] (sp:p=3*u+1)
   (h k:(Zm p)[X]) (dh:h.natDegree=u) (dk:k.natDegree≤u+u)
   (low : ∀ i ≤ u,h.coeff i=(fF i:Zm p))
   (high : ∀ j ≤ u,0<j → k.coeff (u+j)=((fF (u+j)/(p:ℤ):ℤ):Zm p)) :
   3*bH.aI h k u=(((((2*u).choose u:ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p):=by
 have hp:p.Prime:=Fact.out
 have pos:0<u:=by have:=hp.two_le; omega
 have hu:IsUnit (h.reverse:Ps (Zm p)):=by
   rw [PowerSeries.isUnit_iff_constantCoeff,Polynomial.constantCoeff_coe,coeff_zero_reverse,
     isUnit_iff_ne_zero,Ne,leadingCoeff_eq_zero]
   exact ne_zero_of_natDegree_gt (show 0<h.natDegree by omega)
 obtain ⟨v,hv⟩:=hu
 let g:Ps (Zm p):= ↑v⁻¹
 have inv:(h.reverse:Ps (Zm p))*g=1:=by rw [←hv]; exact v.mul_inv
 have hc (n:ℕ) (hn:n≤u) :
     ∑ i ∈ range (n+1),(fF (u-i):Zm p)*PowerSeries.coeff (n-i) g =
       if n=0 then 1 else 0:=by
   have eq:=congrArg (PowerSeries.coeff n) inv
   rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,PowerSeries.coeff_one] at eq
   rw [←eq]
   apply sum_congr rfl
   intro i hi
   have le:i≤u:=by have:=mem_range.mp hi; omega
   rw [Polynomial.coeff_coe,coeff_reverse,dh,revAt_le le,low _ (Nat.sub_le _ _)]
 have val:=H p u hp sp (fun i=>PowerSeries.coeff i g) hc
 rw [←val,←bH.finite_trace_eq h k u u dh pos dk g inv,Finset.mul_sum]
 apply sum_congr rfl
 intro j hj
 by_cases jz:j=0
 · simp [jz]
 · rw [high j (by simpa using mem_range.mp hj) (Nat.pos_of_ne_zero jz)]
   unfold fF
   ring
end dW
end
end
section
noncomputable section
namespace di
open bH aB Polynomial
theorem of_apery (apery : ∀ (p m:ℕ) [Fact p.Prime],p=6*m+1 →
   ∀ h k:(Zm p)[X],Jet (aC.aJ p) (p:Zm (p^2))
     (av (p^2) gA (4*m+1)) (2*m) h k → h.natDegree=2*m →
        3*aI h k (2*m)=(((((2*(2*m)).choose (2*m):ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p)) :
   aQ.MainStmt:=by
 apply of_split_trace
 intro p m inst sp
 obtain ⟨h,k,jet,degree⟩:=canonical_A_jet sp
 obtain ⟨G,inv,eq⟩:=aC.ip sp jet
 refine ⟨G,inv,?_⟩
 rw [eq,←apery p m sp h k jet degree]
 ring
end di
end
end
section
noncomputable section
open Polynomial bH aC aB
open scoped Polynomial
namespace dW
theorem dilation_coeff {R:Type*} [CommRing R] (f:R[X]) (c:R) (i:ℕ) :
   (f.comp (C c*X)).coeff i=f.coeff i*c^i:=by
 induction f using Polynomial.induction_on' with
 | add a b ha hb=>simp [add_comp,ha,hb,add_mul]
 | monomial n a =>
   rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←C_pow,←mul_assoc,←C_mul]
   simp only [C_mul_X_pow_eq_monomial,coeff_monomial]
   split_ifs with e <;> simp_all
theorem coprime27 {p m:ℕ} [Fact p.Prime] (sp:p=6*m+1) :
   (27:ℕ).Coprime p:=by
 have hp:=(Fact.out:p.Prime)
 have hmin:=hp.two_le
 have h3:(3:ℕ).Coprime p :=
   (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
 exact h3.pow_left 3
theorem eO {p m:ℕ} [Fact p.Prime] (sp:p=6*m+1) (i:ℕ) :
   ((av (p^2) gA (4*m+1)).comp (C (27:Zm (p^2))*X)).coeff i =
     if i < 4*m+1 then (fF i:Zm (p^2)) else 0:=by
 rw [dilation_coeff,bf]
 split_ifs with hi
 · have hc:=((coprime27 sp).pow_left i).pow_right 2
   have fr:=(fraction (p^2) (ad.c i) (27^i) (gA i) (by positivity) hc
     (by simpa only [gA,Nat.cast_pow,Nat.cast_ofNat] using bM.jy i)).2
   rw [fr,mul_assoc,mul_comm _ (27^i:Zm (p^2))]
   have can:=ZMod.coe_mul_inv_eq_one (27^i) hc
   push_cast at can ⊢
   rw [can,mul_one]
   simp [ad.c,fF]
 · simp
theorem dilation_degree {p m:ℕ} [Fact p.Prime] (sp:p=6*m+1) :
   (C (27:Zm p)*X).natDegree=1:=by
 apply natDegree_C_mul_X
 exact ((ZMod.isUnit_iff_coprime 27 p).mpr (coprime27 sp)).ne_zero
theorem scaled_jet_bounds {p m:ℕ} [Fact p.Prime] (sp:p=6*m+1)
   {h k:(Zm p)[X]}
   (j:Jet (aJ p) (p:Zm (p^2)) (av (p^2) gA (4*m+1)) (2*m) h k) :
   let h':=h.comp (C (27:Zm p)*X)
   let k':=k.comp (C (27:Zm p)*X)
   h'.natDegree=2*m ∧ k'.natDegree ≤ 4*m ∧
     (∀ i ≤ 2*m,h'.coeff i=(fF i:Zm p)) ∧
     (∀ l ≤ 2*m,0<l → k'.coeff (2*m+l)=((fF (2*m+l)/(p:ℤ):ℤ):Zm p)):=by
 dsimp only
 let φ:=C (27:Zm (p^2))*X
 have redφ:φ.map (aJ p)=C (27:Zm p)*X:=by
   unfold φ
   rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,map_ofNat]
 have degφ:φ.natDegree=1:=by
   apply natDegree_C_mul_X
   intro z
   have redz:=congrArg (aJ p) z
   have nz:=((ZMod.isUnit_iff_coprime 27 p).mpr (coprime27 sp)).ne_zero
   apply nz
   norm_num only [Nat.cast_ofNat] at *
   simpa only [map_ofNat,map_zero] using redz
 have jj:=j.comp φ
 rw [redφ,degφ,mul_one] at jj
 refine ⟨?_,?_,?_,?_⟩
 · rw [natDegree_comp,dilation_degree sp,mul_one,A_head_degree sp j]
 · apply natDegree_le_iff_coeff_eq_zero.mpr
   intro i hi
   obtain ⟨a,ha,ra⟩:=jj.high_coeff (show 2*m < i by omega)
   rw [show φ=C (27:Zm (p^2))*X from rfl,eO sp,if_neg (by omega)] at ha
   have eq:=dR (p:=p) (x:=a) (y:=0) (by simpa using ha.symm)
   simpa [←ra] using eq
 · intro i hi
   rw [←jj.head_eq (by simp),coeff_map,show φ=C (27:Zm (p^2))*X from rfl,
     eO sp,if_pos (by omega),map_intCast]
 · intro l hl pos
   obtain ⟨a,ha,ra⟩:=jj.high_coeff (show 2*m < 2*m+l by omega)
   rw [show φ=C (27:Zm (p^2))*X from rfl,eO sp,if_pos (by omega)] at ha
   have div:(p:ℤ) ∣ fF (2*m+l):=by
     apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
     have e:=congrArg (aJ p) ha
     simpa only [map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul] using e
   have e : ↑(fF (2*m+l))=(p:Zm (p^2))*((fF (2*m+l)/(p:ℤ):ℤ):Zm (p^2)):=by
     rw [←Int.cast_natCast,←Int.cast_mul,Int.mul_ediv_cancel' div]
   have red:=dR (p:=p) (ha.symm.trans e)
   simpa only [ra,map_intCast] using red
end dW
end
end
section
noncomputable section
open Polynomial bH aC aB
open scoped Polynomial
namespace dW
theorem apery_trace (H:dK) {p m:ℕ} [Fact p.Prime] (sp:p=6*m+1)
   {h k:(Zm p)[X]}
   (j:Jet (aJ p) (p:Zm (p^2)) (av (p^2) gA (4*m+1)) (2*m) h k) :
   3*aI h k (2*m)=(((((2*(2*m)).choose (2*m):ℤ)^(p-1)-1)/(p:ℤ):ℤ):Zm p):=by
 obtain ⟨dh,dk,low,high⟩:=scaled_jet_bounds sp j
 let φ:=C (27:Zm p)*X
 change (k.comp φ).natDegree ≤ 4*m at dk
 have degφ:φ.natDegree=1:=dilation_degree sp
 have hd:=A_head_degree sp j
 have hmin:=(Fact.out:p.Prime).two_le
 have eq:=fv h k φ (2*m) (ne_zero_of_natDegree_gt (show 0<h.natDegree by omega))
   (by omega) (by simp [φ])
 rw [degφ,mul_one,Nat.cast_one,one_mul] at eq
 rw [←eq]
 exact fV H (by omega) _ _ dh (by omega) low high
end dW
end
end
section
namespace di
theorem of_integer_trace (identity:dW.dK) :
   aQ.MainStmt:=by
 apply of_apery
 intro p m inst sp h k jet _
 exact dW.apery_trace identity sp jet
end di
end
namespace OMA.S_mo_368072
theorem domb_eq (n:ℕ):domb n=aQ.domb n:=by
 unfold domb aQ.domb
 apply Finset.sum_congr rfl
 intro k _
 rw [← Nat.mul_sub]
 ac_rfl
theorem hankel_eq (p:ℕ):hankelDet p=aQ.a p:=by
 simp only [hankelDet,aQ.a,aQ.hankelDet,domb_eq]
theorem jacobi_neg_one_eq {p:ℕ} (hp:p.Prime) (hgt:3 < p) :
   jacobiSym (-1) p=(-1)^((p - 1) / 2):=by
 have hodd:=hp.odd_of_ne_two (by omega)
 have hmod:=Nat.odd_iff.mp hodd
 rw [jacobiSym.at_neg_one hodd,ZMod.χ₄_eq_neg_one_pow hmod]
 rw [show p / 2=(p - 1) / 2 by omega]
theorem split_residue {p:ℕ} (hp:p.Prime) (hgt:3 < p) {x y:ℤ}
   (hxy:(p:ℤ)=x^2+3*y^2):p % 3=1:=by
 have hnonzero:p % 3 ≠ 0:=by
   intro h
   have hd:=(Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
   omega
 have hx:x ≡ x % 3 [ZMOD 3]:=by
   change x % 3=(x % 3) % 3
   rw [Int.emod_emod]
 have hy:3*y^2 ≡ 0 [ZMOD 3] :=
   Int.modEq_zero_iff_dvd.mpr (dvd_mul_right 3 _)
 have hmod:(p:ℤ) % 3=((x % 3)^2) % 3:=by
   simpa only [Int.ModEq,add_zero,← hxy] using (hx.pow 2).add hy
 have hsq:((x % 3)^2) % 3=0 ∨ ((x % 3)^2) % 3=1:=by
   have hr:x % 3=0 ∨ x % 3=1 ∨ x % 3=2:=by omega
   rcases hr with h | h | h <;> norm_num [h]
 rcases hsq with h | h
 · exact (hnonzero (by exact_mod_cast hmod.trans h)).elim
 · exact_mod_cast hmod.trans h
theorem js (core:aQ.MainStmt) :
   type_of% @OMA.S_mo_368072.main:=by
 intro p hp hgt
 constructor
 · intro x y hxy
   rw [hankel_eq,jacobi_neg_one_eq hp hgt]
   exact core.1 p hp (split_residue hp hgt hxy) x y hxy
 · intro hres
   rw [hankel_eq]
   exact core.2 p hp hres
end OMA.S_mo_368072
theorem parent_main:type_of% @OMA.S_mo_368072.main :=
 OMA.S_mo_368072.js
   (di.of_integer_trace ao.registered_H3_tate)
end
section
namespace A228Scalar
open Finset aQ
section Congruences
abbrev Sq (p:ℕ):=Zm (p^2)
def reduce (p:ℕ):Sq p →+* Zm p :=
 ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) _
lemma primeSq_neZero {p:ℕ} [Fact p.Prime]:NeZero (p^2) :=
 ⟨pow_ne_zero _ (Fact.out:p.Prime).ne_zero⟩
lemma bA (p:ℕ):(p:Sq p)^2=0:=by
 rw [← Nat.cast_pow,ZMod.natCast_self]
lemma znz {p n:ℕ} (h₀:0 < n) (h₁:n < p):(n:Zm p) ≠ 0 :=
 fun h=>Nat.not_dvd_of_pos_of_lt h₀ h₁ ((ZMod.natCast_eq_zero_iff _ _).1 h)
lemma iH {p:ℕ} [Fact p.Prime] {a:Sq p} (h:reduce p a ≠ 0):IsUnit a:=by
 let:=primeSq_neZero (p:=p)
 have he:a=(a.val:Sq p):=(ZMod.natCast_zmod_val a).symm
 have hh : ¬ p ∣ a.val:=by
   intro hd
   exact h (by rw [he,map_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hd)
 rw [he,ZMod.isUnit_iff_coprime]
 exact (((Fact.out:p.Prime).coprime_iff_not_dvd).2 hh).symm.pow_right 2
lemma bT {p n:ℕ} [Fact p.Prime] (h₀:0 < n) (h₁:n < p) :
   IsUnit (n:Sq p) :=
 iH (by rw [map_natCast]; exact znz h₀ h₁)
lemma fac_unit {p n:ℕ} [Fact p.Prime] (h:n < p) :
   IsUnit (n.factorial:Sq p) :=
 iH (by rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff,(Fact.out:p.Prime).dvd_factorial]
        exact not_le_of_gt h)
lemma in_kernel {p:ℕ} [Fact p.Prime] {a:Sq p} (h:reduce p a=0) :
   ∃ b:Sq p,a=(p:Sq p)*b:=by
 let:=primeSq_neZero (p:=p)
 have hh:(a.val:Zm p)=0:=by
   rw [← map_natCast (reduce p),ZMod.natCast_zmod_val,h]
 obtain ⟨k,hk⟩:=(ZMod.natCast_eq_zero_iff _ _).1 hh
 exact ⟨k,by rw [← ZMod.natCast_zmod_val a,hk,Nat.cast_mul]⟩
lemma ga {p:ℕ} [Fact p.Prime] {a b:Sq p}
   (h:reduce p a=reduce p b):(p:Sq p)*a=(p:Sq p)*b:=by
 obtain ⟨c,hc⟩:=in_kernel (a:=a-b) (by rw [map_sub,h,sub_self])
 linear_combination (p:Sq p)*hc+c*bA p
lemma kernel_sq {p:ℕ} [Fact p.Prime] {a:Sq p} (h:reduce p a=0):a^2=0:=by
 obtain ⟨b,rfl⟩:=in_kernel h
 rw [mul_pow,bA,zero_mul]
lemma eK {p:ℕ} [Fact p.Prime] {a:Sq p} (h:IsUnit a) :
   reduce p a⁻¹=(reduce p a)⁻¹:=by
 have hz:=(h.map (reduce p)).ne_zero
 have hc:=congrArg (reduce p) (ZMod.inv_mul_of_unit a h)
 simp only [map_mul,map_one] at hc
 exact (eq_div_iff hz).2 hc |>.trans (one_div _)
lemma prod_first_order {R ι:Type*} [CommRing R] (s:Finset ι) (f:ι → R)
   {e:R} (he:e^2=0) :
   ∏ i ∈ s,(1+e*f i)=1+e*∑ i ∈ s,f i:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert i s hi ih =>
   rw [prod_insert hi,sum_insert hi,ih]
   linear_combination (f i * ∑ j ∈ s,f j)*he
lemma gz {p:ℕ} (s:Finset ℕ) (u v:ℕ → Sq p)
   (hu : ∀ i ∈ s,IsUnit (u i)) :
   ∏ i ∈ s,(u i+(p:Sq p)*v i) =
     (∏ i ∈ s,u i)*(1+(p:Sq p)*∑ i ∈ s,v i*(u i)⁻¹):=by
 calc
   _ = ∏ i ∈ s,u i*(1+(p:Sq p)*(v i*(u i)⁻¹)):=by
     apply prod_congr rfl
     intro i hi
     have hh:=ZMod.mul_inv_of_unit _ (hu i hi)
     linear_combination -((p:Sq p)*v i)*hh
   _=_:=by rw [prod_mul_distrib,prod_first_order _ _ (bA p)]
lemma jB {R:Type*} [CommSemiring R] (n:ℕ) :
   (n.factorial:R) = ∏ i ∈ range n,((i:R)+1):=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,ih,prod_range_succ,mul_comm]
lemma choose_prod {R:Type*} [CommSemiring R] {n k:ℕ} (hk:k ≤ n) :
   (n.choose k:R)*(k.factorial:R) = ∏ i ∈ range k,((n-k:ℕ)+(i:R)+1):=by
 have h:n.choose k*k.factorial=(n-k+1).ascFactorial k:=by
   apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n-k))
   rw [Nat.factorial_mul_ascFactorial,Nat.sub_add_cancel hk]
   simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.choose_mul_factorial_mul_factorial hk
 rw [← Nat.cast_mul,h,Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
 push_cast
 apply prod_congr rfl
 intro i _
 ac_rfl
lemma choose_desc {R:Type*} [CommRing R] {n k:ℕ} (hk:k ≤ n) :
   (n.choose k:R)*(k.factorial:R) = ∏ i ∈ range k,((n:R) - i):=by
 rw [← Nat.cast_mul,mul_comm (n.choose k),← Nat.descFactorial_eq_factorial_mul_choose,
   Nat.descFactorial_eq_prod_range,Nat.cast_prod]
 exact prod_congr rfl fun i hi=>Nat.cast_sub (by have:=mem_range.mp hi; omega)
def harmonic (R:Type*) [NatCast R] [One R] [AddCommMonoid R] [Inv R] (n:ℕ):R :=
 ∑ i ∈ range n,((i:R)+1)⁻¹
def bo (R:Type*) [Ring R] [Inv R] (n:ℕ):R :=
 ∑ i ∈ range n,(2*(i:R)+1)⁻¹
lemma aV {p:ℕ} [Fact p.Prime] {n:ℕ} (hn:n < p) :
   reduce p (harmonic (Sq p) n)=harmonic (Zm p) n:=by
 rw [harmonic,harmonic,map_sum]
 apply sum_congr rfl
 intro i hi
 rw [← Nat.cast_succ,eK (bT (by omega) (by have:=mem_range.mp hi; omega)),
   map_natCast,Nat.cast_succ]
lemma cast_choose_shift {p:ℕ} [Fact p.Prime] {n k:ℕ} (hk:k ≤ n) (hn:n < p) :
   ((p+n).choose k:Sq p)=(n.choose k:Sq p) *
     (1+(p:Sq p)*(harmonic (Sq p) n - harmonic (Sq p) (n-k))):=by
 apply (fac_unit (p:=p) (show k < p by omega)).mul_left_inj.mp
 rw [choose_prod (show k ≤ p+n by omega)]
 have he:p+n-k=p+(n-k):=by omega
 rw [he,Nat.cast_add]
 calc
   _ = ∏ i ∈ range k,(((n-k:ℕ):Sq p)+(i:Sq p)+1+(p:Sq p)*1):=by
     apply prod_congr rfl
     intro i _
     ring
   _=_:=by
     rw [gz _ _ _ (fun i hi=>by
       have:=mem_range.mp hi
       convert bT (p:=p) (n:=n-k+i+1) (by omega) (by omega) using 1
       push_cast
       rfl),← choose_prod hk]
     have hh:(∑ i ∈ range k,(1:Sq p)*(((n-k:ℕ):Sq p)+i+1)⁻¹) =
         harmonic (Sq p) n - harmonic (Sq p) (n-k):=by
       unfold harmonic
       rw [show (∑ i ∈ range n,((i:Sq p)+1)⁻¹) =
           ∑ i ∈ range (n-k+k),((i:Sq p)+1)⁻¹ by rw [Nat.sub_add_cancel hk],
         sum_range_add]
       simp only [Nat.cast_add,one_mul,add_sub_cancel_left]
     rw [hh]
     ring
lemma odd_product {R:Type*} [CommSemiring R] (j:ℕ) :
   (2*j).choose j*(j.factorial:R)=(2:R)^j * ∏ i ∈ range j,(2*(i:R)+1):=by
 have hfac (j:ℕ):(2*j).factorial =
     (2:ℕ)^j*j.factorial * ∏ i ∈ range j,(2*i+1):=by
   induction j with
   | zero=>simp
   | succ j ih =>
     rw [show 2*(j+1)=(2*j+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ (2*j),ih,
       pow_succ,Nat.factorial_succ j,prod_range_succ]
     ring
 have hn:(2*j).choose j*j.factorial=(2:ℕ)^j * ∏ i ∈ range j,(2*i+1):=by
   apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j)
   calc
     _=(2*j).factorial:=by
       simpa [show 2*j-j=j by omega] using
         Nat.choose_mul_factorial_mul_factorial (n:=2*j) (k:=j) (by omega)
     _=_:=by rw [hfac]; ring
 simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
   using congrArg (fun z:ℕ=>(z:R)) hn
lemma double_harmonic {p:ℕ} [Fact p.Prime] (hp:2 < p) {n:ℕ} (hn:2*n < p) :
   harmonic (Sq p) (2*n)=bo (Sq p) n+(2:Sq p)⁻¹*harmonic (Sq p) n:=by
 have u₂:IsUnit (2:Sq p):=bT (n:=2) (by decide) hp
 induction n with
 | zero=>simp [harmonic,bo]
 | succ n ih =>
   rw [show 2*(n+1)=2*n+1+1 by omega]
   unfold harmonic bo at *
   rw [sum_range_succ,sum_range_succ (f:=fun i:ℕ=>((i:Sq p)+1)⁻¹),
     sum_range_succ (f:=fun i:ℕ=>(2*(i:Sq p)+1)⁻¹),
     sum_range_succ (f:=fun i:ℕ=>((i:Sq p)+1)⁻¹) n,ih (by omega)]
   push_cast
   have hu:IsUnit ((n:Sq p)+1):=by
     simpa only [Nat.cast_succ] using bT (p:=p) (n:=n+1) (by omega) (by omega)
   have h₂:((2:Sq p)*n+1+1)⁻¹=(2:Sq p)⁻¹*((n:Sq p)+1)⁻¹:=by
     have h:=u₂.mul hu
     rw [show (2:Sq p)*n+1+1=2*((n:Sq p)+1) by ring]
     apply h.mul_right_inj.mp
     rw [ZMod.mul_inv_of_unit _ h]
     have h1:=ZMod.mul_inv_of_unit _ u₂
     have h2:=ZMod.mul_inv_of_unit _ hu
     symm
     calc
       _=(2*(2:Sq p)⁻¹)*(((n:Sq p)+1)*((n:Sq p)+1)⁻¹):=by ring
       _=_:=by rw [h1,h2,one_mul]
   rw [h₂]
   ring
lemma central_ratio {p h j:ℕ} [Fact p.Prime] (hp:p=2*h+1) (hj:j ≤ h)
   (hp4:4 < p) :
   (((2*j).choose j:Sq p)*(4:Sq p)⁻¹^j)^2 =
     (h.choose j:Sq p)^2*(1+2*(p:Sq p)*bo (Sq p) j):=by
 let P:Sq p:=p
 let o:=bo (Sq p) j
 let F:Sq p:=j.factorial
 let A:Sq p:=((2*j).choose j:Sq p)*(4:Sq p)⁻¹^j
 let B:Sq p:=h.choose j
 have hf:IsUnit F:=fac_unit (by omega)
 have hu₂:IsUnit (2:Sq p):=bT (n:=2) (by decide) (by omega)
 have hu₄:IsUnit (4:Sq p):=bT (n:=4) (by decide) hp4
 have hd:(2:Sq p)^j*B*F =
     (-1:Sq p)^j*(∏ i ∈ range j,(2*(i:Sq p)+1))*(1-P*o):=by
   dsimp [B,F]
   rw [mul_assoc,choose_desc hj,← show (∏ _i ∈ range j,(2:Sq p))=(2:Sq p)^j by simp,
     ← prod_mul_distrib]
   calc
     _ = ∏ i ∈ range j,(-1:Sq p)*((2*(i:Sq p)+1)+P*(-1)):=by
       apply prod_congr rfl
       intro i _
       have hh:P=2*(h:Sq p)+1:=by dsimp [P]; rw [hp]; push_cast; rfl
       rw [hh]
       ring
     _=_:=by
       rw [prod_mul_distrib,prod_const,card_range,gz _ _ _ (fun i hi=>by
         have:=mem_range.mp hi
         convert bT (p:=p) (n:=2*i+1) (by omega) (by omega) using 1
         push_cast
         rfl)]
       simp only [neg_one_mul,sum_neg_distrib,o,bo,P,mul_neg,← sub_eq_add_neg,mul_assoc]
 have ha:(2:Sq p)^j*A*F = ∏ i ∈ range j,(2*(i:Sq p)+1):=by
   dsimp [A,F]
   calc
     _=((2*j).choose j:Sq p)*(j.factorial:Sq p) *
         ((2:Sq p)^j*(4:Sq p)⁻¹^j):=by ring
     _=_:=by
       rw [odd_product]
       have he:(2:Sq p)^j*((2:Sq p)^j*(4:Sq p)⁻¹^j)=1:=by
         rw [← mul_assoc,← mul_pow,show (2:Sq p)*2=4 by ring,
           ← mul_pow,ZMod.mul_inv_of_unit _ hu₄,one_pow]
       rw [mul_comm ((2:Sq p)^j),mul_assoc,he,mul_one]
 have he:B=(-1:Sq p)^j*A*(1-P*o):=by
   apply (hf.mul (hu₂.pow j)).mul_left_inj.mp
   calc
     _=(2:Sq p)^j*B*F:=by ring
     _=_:=by rw [hd,← ha]; ring
 have he' : A=(-1:Sq p)^j*B*(1+P*o):=by
   have hn:(-1:Sq p)^j*(-1:Sq p)^j=1:=by rw [← mul_pow]; simp
   have hz:(1-P*o)*(1+P*o)=1:=by
     linear_combination -o^2*bA p
   calc
     _=A*((-1:Sq p)^j*(-1:Sq p)^j)*((1-P*o)*(1+P*o)):=by rw [hn,hz,mul_one,mul_one]
     _=_:=by rw [he]; ring
 change A^2=B^2*(1+2*P*o)
 rw [he',mul_pow,mul_pow,← pow_mul,mul_comm j 2,pow_mul]
 simp only [neg_one_sq,one_pow,one_mul]
 linear_combination B^2*o^2*bA p
def weight (j:ℕ):ℕ :=
 (2*j).choose j^2*(3*j).choose j
theorem domb_transform (k:ℕ):domb k = ∑ j ∈ range (k/2+1),
   (4:ℤ)^(k-2*j)*(((2*j).choose j^2*(3*j).choose j:ℕ):ℤ) *
     ((k+j).choose (3*j):ℤ):=by
 exact fD.gF k
def eN (p j:ℕ):Sq p :=
 (4:Sq p)⁻¹^(2*j)*(weight j:Sq p)*((p+j).choose (3*j+1):Sq p)
lemma hockey (n j k:ℕ) :
   ∑ i ∈ range n,(j+i).choose k=(j+n).choose (k+1) - j.choose (k+1):=by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [sum_range_succ,ih,show j+(n+1)=j+n+1 by omega,Nat.choose_succ_succ]
   have hm:j.choose (k+1) ≤ (j+n).choose (k+1):=Nat.choose_le_choose _ (by omega)
   simp only [Nat.succ_eq_add_one]
   omega
lemma domb_window {p h:ℕ} [Fact p.Prime] (hp:p=2*h+1) (hp4:4 < p) :
   (∑ k ∈ range p,(domb k:Sq p)*(4:Sq p)⁻¹^k) =
     ∑ j ∈ range (h+1),eN p j:=by
 let V:Sq p:=(4:Sq p)⁻¹
 have hv:(4:Sq p)*V=1 :=
   ZMod.mul_inv_of_unit _ (bT (n:=4) (by decide) hp4)
 have he {k:ℕ} (hk:k < p) :
     (domb k:Sq p)*V^k =
       ∑ j ∈ range (h+1),V^(2*j)*(weight j:Sq p)*((j+k).choose (3*j):Sq p):=by
   rw [domb_transform k]
   push_cast
   rw [sum_mul]
   trans ∑ j ∈ range (k/2+1),V^(2*j)*(weight j:Sq p)*((j+k).choose (3*j):Sq p)
   · apply sum_congr rfl
     intro j hj
     have hj':=mem_range.mp hj
     rw [show V^k=V^(2*j)*V^(k-2*j) by rw [← pow_add]; congr 1; omega]
     have hcan:(4:Sq p)^(k-2*j)*V^(k-2*j)=1:=by rw [← mul_pow,hv,one_pow]
     rw [weight,Nat.cast_mul,Nat.cast_pow,Nat.add_comm k j]
     linear_combination (((2*j).choose j:Sq p)^2*((3*j).choose j:Sq p) *
       ((j+k).choose (3*j):Sq p)*V^(2*j))*hcan
   · apply sum_subset (range_mono (by omega))
     intro j _ hj
     simp only [mem_range] at hj
     rw [Nat.choose_eq_zero_of_lt (by omega:j+k<3*j),Nat.cast_zero,mul_zero]
 rw [show (4:Sq p)⁻¹=V from rfl,sum_congr rfl (fun k hk=>he (mem_range.mp hk)),
   sum_comm]
 apply sum_congr rfl
 intro j _
 rw [← mul_sum,← Nat.cast_sum,hockey,Nat.choose_eq_zero_of_lt (by omega:j<3*j+1),
   Nat.sub_zero,Nat.add_comm j p]
 rfl
lemma window_factor (p j:ℕ) :
   weight j*(p+j).choose (3*j+1)*(3*j+1)*j.factorial^3 =
     p*((2*j).choose j)*(∏ i ∈ range j,(p+i+1)) *
       ∏ i ∈ range (2*j),(p-1-i):=by
 have h₂:(2*j).choose j*j.factorial*j.factorial=(2*j).factorial:=by
   simpa [show 2*j-j=j by omega] using
     Nat.choose_mul_factorial_mul_factorial (n:=2*j) (k:=j) (by omega)
 have h₃:(3*j).choose j*j.factorial*(2*j).factorial=(3*j).factorial:=by
   simpa [show 3*j-j=2*j by omega] using
     Nat.choose_mul_factorial_mul_factorial (n:=3*j) (k:=j) (by omega)
 have hw:weight j*j.factorial^3=((2*j).choose j)*(3*j).factorial:=by
   unfold weight
   calc
     _=((2*j).choose j)*((3*j).choose j*j.factorial) *
         ((2*j).choose j*j.factorial*j.factorial):=by ring
     _=_:=by rw [h₂,mul_assoc,h₃]
 calc
   _=(weight j*j.factorial^3)*((3*j+1)*(p+j).choose (3*j+1)):=by ring
   _=((2*j).choose j)*(p+j).descFactorial (3*j+1):=by
     rw [hw,Nat.descFactorial_eq_factorial_mul_choose,Nat.factorial_succ]
     ring
   _=_:=by
     rw [Nat.descFactorial_eq_prod_range,show 3*j+1=j+1+2*j by omega,
       prod_range_add,prod_range_succ,Nat.add_sub_cancel]
     have hplus:(∏ i ∈ range j,(p+j-i)) = ∏ i ∈ range j,(p+i+1):=by
       rw [← prod_range_reflect (fun i=>p+i+1) j]
       apply prod_congr rfl
       intro i hi
       have:=mem_range.mp hi
       omega
     have hminus:(∏ i ∈ range (2*j),(p+j-(j+1+i))) = ∏ i ∈ range (2*j),(p-1-i):=by
       apply prod_congr rfl
       intro i _
       omega
     rw [hplus,hminus]
     ring
lemma window_product {p h j:ℕ} [Fact p.Prime] (hp:p=2*h+1) (hp4:4 < p)
   (hj:j ≤ h) :
   (4:Sq p)⁻¹^(2*j)*((2*j).choose j:Sq p) *
       (∏ i ∈ range j,((p:Sq p)+i+1)) *
       (∏ i ∈ range (2*j),((p:Sq p)-1-i)) =
     (j.factorial:Sq p)^3*(h.choose j:Sq p)^2 *
       (1+(p:Sq p)*harmonic (Sq p) (2*j)):=by
 let P:Sq p:=p
 let H:=harmonic (Sq p)
 let A:Sq p:=((2*j).choose j:Sq p)*(4:Sq p)⁻¹^j
 let B:Sq p:=h.choose j
 have hplus:(∏ i ∈ range j,(P+i+1))=(j.factorial:Sq p)*(1+P*H j):=by
   simp_rw [show ∀ i:ℕ,P+i+1=((i:Sq p)+1)+P*1 by intro; ring]
   rw [gz _ _ _ (fun i hi=>by
     rw [← Nat.cast_succ]; exact bT (by omega) (by have:=mem_range.mp hi; omega)),
     ← jB]
   simp [P,H,harmonic]
 have hminus:(∏ i ∈ range (2*j),(P-1-i))=((2*j).factorial:Sq p)*(1-P*H (2*j)):=by
   simp_rw [show ∀ i:ℕ,P-1-i=(-1:Sq p)*(((i:Sq p)+1)+P*(-1)) by intro; ring]
   rw [prod_mul_distrib,prod_const,card_range,pow_mul,neg_one_sq,one_pow,one_mul,
     gz _ _ _ (fun i hi=>by
       rw [← Nat.cast_succ]; exact bT (by omega) (by have:=mem_range.mp hi; omega)),
     ← jB]
   simp only [neg_one_mul,sum_neg_distrib,H,harmonic,P,mul_neg,sub_eq_add_neg]
 have hf:((2*j).factorial:Sq p) =
     ((2*j).choose j:Sq p)*(j.factorial:Sq p)^2:=by
   have hh:=Nat.choose_mul_factorial_mul_factorial (n:=2*j) (k:=j) (by omega)
   simpa only [show 2*j-j=j by omega,pow_two,← mul_assoc,Nat.cast_mul] using
     (congrArg (fun n:ℕ=>(n:Sq p)) hh).symm
 have ha:=central_ratio hp hj hp4
 have ht:=double_harmonic (p:=p) (by omega) (show 2*j<p by omega)
 have h₂:=ZMod.mul_inv_of_unit (2:Sq p) (bT (n:=2) (by decide) (by omega))
 have ho:2*bo (Sq p) j+H j - H (2*j)=H (2*j):=by
   change 2*bo (Sq p) j+harmonic (Sq p) j - harmonic (Sq p) (2*j) =
     harmonic (Sq p) (2*j)
   linear_combination -2*ht - H j*h₂
 change _=(j.factorial:Sq p)^3*B^2*(1+P*H (2*j))
 have hv:(4:Sq p)⁻¹^(2*j)=(4:Sq p)⁻¹^j*(4:Sq p)⁻¹^j:=by
   rw [← pow_add,← two_mul]
 rw [hv,hplus,hminus,hf]
 calc
   _=(j.factorial:Sq p)^3*A^2*(1+P*H j)*(1-P*H (2*j)):=by
     dsimp [A]
     ring
   _=_:=by
     change A^2=B^2*(1+2*P*bo (Sq p) j) at ha
     rw [ha]
     linear_combination (j.factorial:Sq p)^3*B^2*P*ho +
       (j.factorial:Sq p)^3*B^2 *
         (2*bo (Sq p) j*(H j - H (2*j)) - H j*H (2*j) -
           2*P*bo (Sq p) j*H j*H (2*j))*bA p
lemma window_nonspecial {p h j:ℕ} [Fact p.Prime] (hp:p=2*h+1) (hp4:4 < p)
   (hj:j ≤ h) (hne:3*j+1 ≠ p) :
   eN p j=(p:Sq p)*(h.choose j:Sq p)^2*((3*j+1:ℕ):Sq p)⁻¹:=by
 have hf:=fac_unit (p:=p) (n:=j) (by omega)
 have hu:IsUnit ((3*j+1:ℕ):Sq p):=by
   apply iH
   rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
   rintro ⟨k,hk⟩
   have hk₁:k ≠ 0:=by intro hz; simp [hz] at hk
   have hk₂:k < 2:=by
     by_contra hn
     have hm:=Nat.mul_le_mul_left p (show 2 ≤ k by omega)
     omega
   have:k=1:=by omega
   exact hne (by simpa [this] using hk)
 apply (hu.mul (hf.pow 3)).mul_left_inj.mp
 have hnat:=window_factor p j
 have hcast:((∏ i ∈ range (2*j),(p-1-i):ℕ):Sq p) =
     ∏ i ∈ range (2*j),((p:Sq p)-1-i):=by
   rw [Nat.cast_prod]
   apply prod_congr rfl
   intro i hi
   have:=mem_range.mp hi
   rw [Nat.cast_sub (by omega:i ≤ p-1),Nat.cast_sub (by omega:1 ≤ p),Nat.cast_one]
 have hh:=congrArg (fun n:ℕ=>(n:Sq p)) hnat
 simp only [Nat.cast_mul,Nat.cast_pow,hcast,Nat.cast_prod,Nat.cast_add,Nat.cast_one] at hh
 have hprod:=window_product hp hp4 hj
 have hi:=ZMod.mul_inv_of_unit _ hu
 push_cast at hi ⊢
 unfold eN
 linear_combination (4:Sq p)⁻¹^(2*j)*hh+(p:Sq p)*hprod -
   ((p:Sq p)*(h.choose j:Sq p)^2*(j.factorial:Sq p)^3)*hi +
   (j.factorial:Sq p)^3*(h.choose j:Sq p)^2 *
     harmonic (Sq p) (2*j)*bA p
lemma window_special {p h j:ℕ} [Fact p.Prime] (hp:p=2*h+1) (hp4:4 < p)
   (hj:j ≤ h) (hs:3*j+1=p) :
   eN p j=(h.choose j:Sq p)^2*(1+(p:Sq p)*harmonic (Sq p) (2*j)):=by
 have hf:=fac_unit (p:=p) (n:=j) (by omega)
 apply (hf.pow 3).mul_left_inj.mp
 have hnat:=window_factor p j
 rw [hs] at hnat
 have hnat' : weight j*(p+j).choose p*j.factorial^3 =
     ((2*j).choose j)*(∏ i ∈ range j,(p+i+1)) * ∏ i ∈ range (2*j),(p-1-i):=by
   apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
   convert hnat using 1 <;> ring
 have hcast:((∏ i ∈ range (2*j),(p-1-i):ℕ):Sq p) =
     ∏ i ∈ range (2*j),((p:Sq p)-1-i):=by
   rw [Nat.cast_prod]
   apply prod_congr rfl
   intro i hi
   have:=mem_range.mp hi
   rw [Nat.cast_sub (by omega:i ≤ p-1),Nat.cast_sub (by omega:1 ≤ p),Nat.cast_one]
 have hh:=congrArg (fun n:ℕ=>(n:Sq p)) hnat'
 simp only [Nat.cast_mul,Nat.cast_pow,hcast,Nat.cast_prod,Nat.cast_add,Nat.cast_one] at hh
 have h:=window_product hp hp4 hj
 unfold eN
 rw [hs]
 linear_combination (4:Sq p)⁻¹^(2*j)*hh+h
lemma range_erase (n j:ℕ) (hj:j ≤ n) :
   (range (n+1)).erase j =
     range j ∪ (range (n-j)).map ⟨fun i=>j+1+i,by intro a b h; change j+1+a=j+1+b at h; omega⟩:=by
 ext i
 simp only [mem_erase,mem_range,mem_union,mem_map]
 constructor
 · intro ⟨hne,hi⟩
   by_cases h:i<j
   · exact Or.inl h
   · exact Or.inr ⟨i-(j+1),by omega,by change j+1+(i-(j+1))=i; omega⟩
 · rintro (hi | ⟨a,ha,rfl⟩)
   · omega
   · change j+1+a ≠ j ∧ j+1+a < n+1
     omega
lemma fT (n j:ℕ) :
   Disjoint (range j) ((range (n-j)).map ⟨fun i=>j+1+i,by intro a b h; change j+1+a=j+1+b at h; omega⟩):=by
 rw [disjoint_left]
 simp only [mem_range,mem_map]
 rintro i hi ⟨a,ha,rfl⟩
 change j+1+a<j at hi
 omega
lemma erase_prod {M:Type*} [CommMonoid M] (n j:ℕ) (hj:j ≤ n) (f:ℕ → M) :
   ∏ i ∈ (range (n+1)).erase j,f i =
     (∏ i ∈ range j,f i) * ∏ i ∈ range (n-j),f (j+1+i):=by
 rw [range_erase _ _ hj,prod_union (fT _ _),prod_map]
 rfl
lemma erase_sum {M:Type*} [AddCommMonoid M] (n j:ℕ) (hj:j ≤ n) (f:ℕ → M) :
   ∑ i ∈ (range (n+1)).erase j,f i =
     (∑ i ∈ range j,f i) + ∑ i ∈ range (n-j),f (j+1+i):=by
 rw [range_erase _ _ hj,sum_union (fT _ _),sum_map]
 rfl
open Polynomial in
lemma residue_numerator {p h:ℕ} [Fact p.Prime] (hp:p=2*h+1) :
   (∑ j ∈ range (h+1),C ((h.choose j:Zm p)^2) *
     ∏ i ∈ (range (h+1)).erase j,(X+C (i:Zm p))) =
       ∏ i ∈ range h,(C ((i:Zm p)+1) - X):=by
 let f (i:ℕ):(Zm p)[X]:=X+C (i:Zm p)
 let g (i:ℕ):(Zm p)[X]:=C ((i:Zm p)+1) - X
 let s:=range (h+1)
 let a (j:Fin (h+1)):Zm p:= -(j.val:Zm p)
 have ainj:Function.Injective a:=by
   intro i j hij
   apply Fin.ext
   have hh:=congrArg ZMod.val (neg_injective hij)
   simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:i.val<p),
     Nat.mod_eq_of_lt (by omega:j.val<p)] using hh
 change (∑ j ∈ s,C ((h.choose j:Zm p)^2) * ∏ i ∈ s.erase j,f i) = ∏ i ∈ range h,g i
 apply eq_of_natDegree_lt_card_of_eval_eq _ _ ainj
 · intro j
   let k:=j.val
   have hk:k ≤ h:=by have:=j.isLt; omega
   have hks:k ∈ s:=mem_range.mpr j.isLt
   have eval_f (i:ℕ):eval (a j) (f i)=(i:Zm p)-k:=by simp [a,f,k]; ring
   have eval_g (i:ℕ):eval (a j) (g i)=(k:Zm p)+i+1:=by simp [a,g,k]; ring
   change (evalRingHom (a j)) _=(evalRingHom (a j)) _
   simp only [map_sum,map_mul,map_prod,coe_evalRingHom,eval_C,eval_f,eval_g]
   rw [← sum_erase_add _ _ hks,sum_eq_zero (fun l hl=>by
     have hl' : l ≠ k:=(mem_erase.mp hl).1
     have hkm:k ∈ s.erase l:=mem_erase.mpr ⟨Ne.symm hl',hks⟩
     rw [← prod_erase_mul _ _ hkm,sub_self,mul_zero,mul_zero]),zero_add]
   change (h.choose k:Zm p)^2*(∏ i ∈ (range (h+1)).erase k,((i:Zm p)-k)) =
     ∏ i ∈ range h,((k:Zm p)+i+1)
   rw [erase_prod _ _ hk]
   have hn:(∏ i ∈ range k,((i:Zm p)-k))=(-1:Zm p)^k*(k.factorial:Zm p):=by
     simp_rw [show ∀ i:ℕ,(i:Zm p)-k=(-1:Zm p)*((k:Zm p)-i) by intro; ring]
     rw [prod_mul_distrib,prod_const,card_range,← choose_desc le_rfl,Nat.choose_self,Nat.cast_one,one_mul]
   have hpos:(∏ i ∈ range (h-k),(((k+1+i:ℕ):Zm p)-k)) =
       ((h-k).factorial:Zm p):=by
     rw [jB]
     apply prod_congr rfl
     intro i _
     push_cast
     ring
   rw [hn,hpos]
   have hc:(h.choose k:Zm p)*(k.factorial:Zm p)*((h-k).factorial:Zm p) =
       (h.factorial:Zm p):=by
     rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hk]
   have hp0:(p:Zm p)=0:=ZMod.natCast_self p
   have hh:2*(h:Zm p)+1=0:=by
     simpa only [hp,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using hp0
   have hshift:(∏ i ∈ range k,((h:Zm p)+i+1)) =
       (-1:Zm p)^k*(h.choose k:Zm p)*(k.factorial:Zm p):=by
     simp_rw [show ∀ i:ℕ,(h:Zm p)+i+1=(-1:Zm p)*((h:Zm p)-i) by
       intro; linear_combination hh]
     rw [prod_mul_distrib,prod_const,card_range,← choose_desc hk,mul_assoc]
   have hfac:(k.factorial:Zm p) ≠ 0:=by
     rw [ne_eq,ZMod.natCast_eq_zero_iff,(Fact.out:p.Prime).dvd_factorial]
     omega
   apply mul_right_cancel₀ hfac
   have h₁:=jB (R:=Zm p) (k+h)
   have h₂:=jB (R:=Zm p) (h+k)
   rw [prod_range_add,← jB] at h₁ h₂
   simp only [Nat.cast_add] at h₁ h₂
   have heq:((k+h).factorial:Zm p)=((h+k).factorial:Zm p):=by rw [Nat.add_comm k h]
   rw [hshift] at h₂
   linear_combination (h.choose k:Zm p)*(-1:Zm p)^k*(k.factorial:Zm p)*hc +
     h₁ - h₂ - heq
 · have hf (i:ℕ):(f i).natDegree ≤ 1:=by dsimp [f]; rw [natDegree_X_add_C]
   have hg (i:ℕ):(g i).natDegree ≤ 1:=by
     dsimp [g]
     exact (natDegree_sub_le _ _).trans (by rw [natDegree_C,natDegree_X]; decide)
   rw [Fintype.card_fin,max_lt_iff]
   constructor
   · apply Nat.lt_succ_of_le
     apply natDegree_sum_le_of_forall_le
     intro j hj
     refine natDegree_mul_le.trans ?_
     simp only [natDegree_C,zero_add]
     refine (natDegree_prod_le _ _).trans ?_
     calc
       _ ≤ ∑ _i ∈ s.erase j,1:=sum_le_sum fun i _=>hf i
       _=h:=by simp [s,card_erase_of_mem hj]
   · apply Nat.lt_succ_of_le
     refine (natDegree_prod_le _ _).trans ?_
     calc
       _ ≤ ∑ _i ∈ range h,1:=sum_le_sum fun i _=>hg i
       _=h:=by simp
open Polynomial in
lemma fa {K:Type*} [Field K] (s:Finset ℕ) (f:ℕ → K)
   (a c:K) :
   eval a (derivative (∏ i ∈ s,(C c*X+C (f i)))) =
     ∑ i ∈ s,c * ∏ j ∈ s.erase i,(c*a+f j):=by
 rw [derivative_prod_finset]
 change (evalRingHom a) _=_
 simp only [map_sum,map_mul,map_prod,map_add,coe_evalRingHom,eval_C,eval_X,
   derivative_mul,derivative_C,zero_mul,derivative_X,mul_one,zero_add,add_zero,
   mul_comm _ c]
lemma fc {R:Type*} [Ring R] [Inv R] (n k:ℕ) :
   harmonic R (n+k) - harmonic R n =
     ∑ i ∈ range k,((n:R)+i+1)⁻¹:=by
 simp only [harmonic,sum_range_add,Nat.cast_add,add_sub_cancel_left]
open Polynomial in
lemma nonspecial_sum {p h m:ℕ} [Fact p.Prime] (hp:p=2*h+1) (hm:m ≤ h) :
   (∑ j ∈ (range (h+1)).erase m,(h.choose j:Zm p)^2*((j:Zm p)-m)⁻¹) =
     (h.choose m:Zm p)^2 *
       (2*harmonic (Zm p) m - harmonic (Zm p) (h+m) - harmonic (Zm p) (h-m)):=by
 let F:=Zm p
 let s:=range (h+1)
 let a:F:= -(m:F)
 let d (i:ℕ):F:=(i:F)-m
 let v (i:ℕ):F:=(m:F)+i+1
 let w (i:ℕ):F:=(h.choose i:F)^2
 let D:= ∏ i ∈ s.erase m,d i
 let U:= ∏ i ∈ range h,v i
 have hms:m ∈ s:=mem_range.mpr (by omega)
 have hdn (i:ℕ) (hi:i ∈ s.erase m):d i ≠ 0:=by
   obtain ⟨hne,hi⟩:=mem_erase.mp hi
   have ilt:=mem_range.mp hi
   intro he
   have hh:(i:Zm p)=(m:Zm p):=sub_eq_zero.mp he
   have hv:=congrArg ZMod.val hh
   exact hne (by simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:i<p),
     Nat.mod_eq_of_lt (by omega:m<p)] using hv)
 have hvn (i:ℕ) (hi:i ∈ range h):v i ≠ 0:=by
   have:=mem_range.mp hi
   simpa only [v,Nat.cast_add,Nat.cast_one] using znz (p:=p) (n:=m+i+1) (by omega) (by omega)
 have hD:D ≠ 0:=prod_ne_zero_iff.mpr hdn
 let l (i:ℕ):F[X]:=C (1:F)*X+C (i:F)
 let r (i:ℕ):F[X]:=C (-1:F)*X+C ((i:F)+1)
 have hpoly : ∑ j ∈ s,C (w j) * ∏ i ∈ s.erase j,l i = ∏ i ∈ range h,r i:=by
   simpa only [s,w,l,r,map_one,map_neg,one_mul,neg_one_mul,sub_eq_neg_add,add_comm] using
     residue_numerator hp
 have heval (i:ℕ):eval a (l i)=d i:=by simp [l,a,d]; ring
 have hreval (i:ℕ):eval a (r i)=v i:=by simp [r,a,v]; ring
 have hc:w m*D=U:=by
   have he:=congrArg (evalRingHom a) hpoly
   simp only [map_sum,map_mul,map_prod,coe_evalRingHom,eval_C,heval,hreval] at he
   rw [← sum_erase_add _ _ hms,sum_eq_zero (fun i hi=>by
     have hmi:m ∈ s.erase i:=mem_erase.mpr ⟨(mem_erase.mp hi).1.symm,hms⟩
     rw [← prod_erase_mul _ _ hmi,show d m=0 by simp [d],mul_zero,mul_zero]),zero_add] at he
   exact he
 have hder:=congrArg (fun P:F[X]=>eval a (derivative P)) hpoly
 have heL (j:ℕ) :
     eval a (derivative (∏ i ∈ s.erase j,l i)) =
       ∑ i ∈ s.erase j,∏ k ∈ (s.erase j).erase i,d k:=by
   simpa only [l,a,d,one_mul,sub_eq_neg_add] using
     fa (s.erase j) (fun i=>(i:F)) a 1
 have heR :
     eval a (derivative (∏ i ∈ range h,r i)) =
       -(U * ∑ i ∈ range h,(v i)⁻¹):=by
   rw [show (∏ i ∈ range h,r i) = ∏ i ∈ range h,(C (-1:F)*X+C ((i:F)+1)) from rfl,
     fa]
   have hneg : -(-(m:F))=(m:F):=neg_neg _
   simp only [a,neg_one_mul,hneg,← add_assoc]
   change (∑ i ∈ range h, -(∏ j ∈ (range h).erase i,v j)) =
     -(U * ∑ i ∈ range h,(v i)⁻¹)
   rw [sum_neg_distrib,neg_inj,mul_sum]
   apply sum_congr rfl
   intro i hi
   rw [show U=(∏ j ∈ (range h).erase i,v j)*v i from (prod_erase_mul _ _ hi).symm,
     mul_assoc,mul_inv_cancel₀ (hvn _ hi),mul_one]
 have helog :
     eval a (derivative (∏ i ∈ s.erase m,l i)) =
       D * ∑ i ∈ s.erase m,(d i)⁻¹:=by
   rw [heL,mul_sum]
   apply sum_congr rfl
   intro i hi
   rw [show D=(∏ j ∈ (s.erase m).erase i,d j)*d i from (prod_erase_mul _ _ hi).symm,
     mul_assoc,mul_inv_cancel₀ (hdn _ hi),mul_one]
 have heother (j:ℕ) (hj:j ∈ s.erase m) :
     eval a (derivative (∏ i ∈ s.erase j,l i))=D*(d j)⁻¹:=by
   have hmi:m ∈ s.erase j:=mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hms⟩
   rw [← prod_erase_mul _ _ hmi,derivative_mul,eval_add,eval_mul,eval_mul,heval,
     show d m=0 by simp [d],mul_zero,zero_add,
     show derivative (l m)=1 by simp [l],eval_one,mul_one]
   change (evalRingHom a) _=_
   rw [map_prod]
   simp only [coe_evalRingHom,heval]
   rw [erase_right_comm,show D=(∏ k ∈ (s.erase m).erase j,d k)*d j from
     (prod_erase_mul _ _ hj).symm,mul_assoc,mul_inv_cancel₀ (hdn _ hj),mul_one]
 simp only [derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C,heR] at hder
 rw [← sum_erase_add _ _ hms,helog,sum_congr rfl (fun j hj=>by rw [heother j hj]),
   show (∑ j ∈ s.erase m,w j*(D*(d j)⁻¹)) =
     D * ∑ j ∈ s.erase m,w j*(d j)⁻¹ by rw [mul_sum]; exact sum_congr rfl fun _ _=>by ring,
   ← hc] at hder
 have hUlog:(∑ i ∈ range h,(v i)⁻¹)=harmonic F (h+m) - harmonic F m:=by
   rw [Nat.add_comm h m,fc]
 have hDlog:(∑ i ∈ s.erase m,(d i)⁻¹)=harmonic F (h-m) - harmonic F m:=by
   rw [show s=range (h+1) by rfl,erase_sum _ _ hm]
   have hl:(∑ i ∈ range m,(d i)⁻¹) = -harmonic F m:=by
     rw [← sum_range_reflect (fun i=>(d i)⁻¹) m,harmonic,← sum_neg_distrib]
     apply sum_congr rfl
     intro i hi
     have:=mem_range.mp hi
     rw [show d (m-1-i) = -((i:F)+1) by
       dsimp [d]
       rw [Nat.cast_sub (by omega:i ≤ m-1),Nat.cast_sub (by omega:1 ≤ m),Nat.cast_one]
       ring,inv_neg]
   rw [hl,sub_eq_neg_add]
   congr 1
   unfold harmonic
   apply sum_congr rfl
   intro i _
   rw [show d (m+1+i)=(i:F)+1 by dsimp [d]; push_cast; ring]
 rw [hUlog,hDlog] at hder
 apply mul_left_cancel₀ hD
 change D*(∑ j ∈ s.erase m,w j*(d j)⁻¹) =
   D*(w m*(2*harmonic F m - harmonic F (h+m) - harmonic F (h-m)))
 linear_combination hder
lemma harm_reflect {p:ℕ} [Fact p.Prime] (hp2:2 < p) {k:ℕ} (hk:k < p) :
   harmonic (Zm p) (p-1-k)=harmonic (Zm p) k:=by
 let F:=Zm p
 let H:=harmonic F
 have neg_tail {a b:ℕ} (hab:a+b=p-1) :
     (∑ i ∈ range b,((a:F)+i+1)⁻¹) = -H b:=by
   rw [← sum_range_reflect (fun i:ℕ=>((a:F)+i+1)⁻¹),show H b=harmonic F b from rfl,
     harmonic,← sum_neg_distrib]
   apply sum_congr rfl
   intro i hi
   have hi':=mem_range.mp hi
   have he:(a:F)+((b-1-i:ℕ):F)+1 = -((i:F)+1):=by
     have hh:a+(b-1-i)+1+(i+1)=p:=by omega
     have hz:=congrArg (fun n:ℕ=>(n:F)) hh
     push_cast at hz
     change _=(p:Zm p) at hz
     rw [ZMod.natCast_self] at hz
     linear_combination hz
   rw [he,inv_neg]
 have h₀:H (p-1) = -H (p-1):=by
   simpa [H,harmonic] using neg_tail (a:=0) (b:=p-1) (by simp)
 have he:H (p-1)=0:=by
   have hz:(2:F)*H (p-1)=0:=by linear_combination h₀
   exact (mul_eq_zero.mp hz).resolve_left (znz (by decide:0<2) hp2)
 have hh:=fc (R:=F) (p-1-k) k
 rw [Nat.sub_add_cancel (by omega),neg_tail (by omega)] at hh
 change H (p-1) - H (p-1-k) = -H k at hh
 change H (p-1-k)=H k
 linear_combination he - hh
lemma harm_half {p t:ℕ} [Fact p.Prime] (hp:p=6*t+1) (ht:0<t) :
   harmonic (Zm p) (3*t)+harmonic (Zm p) (2*t)=harmonic (Zm p) t:=by
 let F:=Zm p
 let H:=harmonic F
 let S:=bo F
 have hu:IsUnit (2:Sq p):=bT (n:=2) (by decide) (by omega)
 have hz:(2:F) ≠ 0:=znz (n:=2) (by decide) (by omega)
 have hp0:(p:F)=0:=ZMod.natCast_self p
 have hodd:reduce p (bo (Sq p) t)=S t:=by
   unfold bo S
   rw [map_sum]
   apply sum_congr rfl
   intro i hi
   have hi':=mem_range.mp hi
   have hcast:((2:Sq p)*(i:Sq p)+1)=((2*i+1:ℕ):Sq p):=by
     simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
   rw [hcast,eK (bT (p:=p) (n:=2*i+1) (by omega) (by omega)),
     map_natCast]
   change (((2*i+1:ℕ):Zm p)⁻¹)=((2:Zm p)*i+1)⁻¹
   simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
 have hd:=congrArg (reduce p) (double_harmonic (p:=p) (n:=t) (by omega) (by omega))
 simp only [map_add,map_mul,eK hu,map_ofNat,aV (by omega:2*t<p),
   aV (by omega:t<p),hodd] at hd
 change H (2*t)=S t+(2:F)⁻¹*H t at hd
 have hr:S t = -(2:F)⁻¹*(H (3*t)-H (2*t)):=by
   rw [show H (3*t) - H (2*t) = ∑ i ∈ range t,((2*t:ℕ)+(i:F)+1)⁻¹ by
     rw [show 3*t=2*t+t by omega]; exact fc _ _]
   unfold S bo
   rw [← sum_range_reflect (fun i:ℕ=>(2*(i:F)+1)⁻¹),mul_sum]
   apply sum_congr rfl
   intro i hi
   have hi':=mem_range.mp hi
   have he:2*((t-1-i:ℕ):F)+1 = -(2*(((2*t:ℕ):F)+i+1)):=by
     have hh:2*(t-1-i)+1+2*(2*t+i+1)=p:=by omega
     have h:=congrArg (fun n:ℕ=>(n:F)) hh
     simp only [F,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
     rw [hp0] at h
     rw [Nat.cast_mul,Nat.cast_ofNat]
     linear_combination h
   rw [he,inv_neg,mul_inv_rev]
   ring
 have hcancel:=mul_inv_cancel₀ hz
 change H (3*t)+H (2*t)=H t
 linear_combination 2*hd+2*hr+(H t - H (3*t)+H (2*t))*hcancel
lemma domb_harmonic {p t:ℕ} [Fact p.Prime] (hp:p=6*t+1) (ht:0<t) :
   (∑ k ∈ range p,(domb k:Sq p)*(4:Sq p)⁻¹^k) =
     ((3*t).choose (2*t):Sq p)^2 *
       (1+(p:Sq p)*(3:Sq p)⁻¹*(5*harmonic (Sq p) (2*t)-2*harmonic (Sq p) t)):=by
 let h:=3*t
 let m:=2*t
 let P:Sq p:=p
 let R:=Sq p
 let F:=Zm p
 let H:=harmonic R
 let C:R:=h.choose m
 let D:=range (h+1)
 have hp' : p=2*h+1:=by dsimp [h]; omega
 have hm:m ≤ h:=by dsimp [h,m]; omega
 have hmp:3*m+1=p:=by dsimp [m]; omega
 have h₃:IsUnit (3:R):=bT (n:=3) (by decide) (by omega)
 rw [domb_window hp' (by omega)]
 change (∑ j ∈ D,eN p j)=C^2*(1+P*(3:R)⁻¹*(5*H m-2*H t))
 rw [← sum_erase_add _ _ (show m ∈ D from mem_range.mpr (by omega)),
   window_special hp' (by omega) hm hmp]
 have hs:(∑ j ∈ D.erase m,eN p j) =
     P * ∑ j ∈ D.erase m,(h.choose j:R)^2*((3*j+1:ℕ):R)⁻¹:=by
   rw [mul_sum]
   apply sum_congr rfl
   intro j hj
   have hj₁:=(mem_erase.mp hj).1
   have hj₂:=mem_range.mp (mem_erase.mp hj).2
   rw [window_nonspecial hp' (by omega) (by omega) (by omega)]
   ring
 rw [hs]
 have hs' : P*(∑ j ∈ D.erase m,(h.choose j:R)^2*((3*j+1:ℕ):R)⁻¹) =
     P*((3:R)⁻¹*C^2*(2*H m-H (h+m)-H (h-m))):=by
   apply ga
   have h₀:(3:F)*(m:F)+1=0:=by
     have h:=congrArg (fun n:ℕ=>(n:F)) hmp
     simp only [F,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at h
     rw [ZMod.natCast_self] at h
     exact h
   have hh (j:ℕ) (hj:j ∈ D.erase m) :
       reduce p ((3*j+1:ℕ):R)⁻¹=(3:F)⁻¹*((j:F)-m)⁻¹:=by
     have hj₁:=(mem_erase.mp hj).1
     have hj₂:=mem_range.mp (mem_erase.mp hj).2
     have he:reduce p ((3*j+1:ℕ):R)=(3:F)*((j:F)-m):=by
       rw [map_natCast]
       push_cast
       linear_combination h₀
     have hn:(j:F) - m ≠ 0:=by
       intro hz
       have hcast:(j:Zm p)=(m:Zm p):=sub_eq_zero.mp hz
       have hv:=congrArg ZMod.val hcast
       rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega:j<p),
         Nat.mod_eq_of_lt (by omega:m<p)] at hv
       exact hj₁ hv
     have hunit:=iH (by rw [he]; exact mul_ne_zero (znz (n:=3) (by decide) (by omega)) hn)
     rw [eK hunit,he,mul_inv_rev,mul_comm]
   simp only [map_sum,map_mul,map_pow,map_natCast,eK h₃,map_ofNat,
     map_sub,C,H]
   rw [aV (by omega:m<p),aV (by omega:h+m<p),
     aV (by omega:h-m<p)]
   rw [sum_congr rfl (fun j hj=>by rw [hh j hj])]
   rw [show (∑ j ∈ D.erase m,(h.choose j:F)^2*((3:F)⁻¹*((j:F)-m)⁻¹)) =
       (3:F)⁻¹ * ∑ j ∈ D.erase m,(h.choose j:F)^2*((j:F)-m)⁻¹ by
         rw [mul_sum]; exact sum_congr rfl fun _ _=>by ring,
     nonspecial_sum hp' hm]
   ring
 rw [hs']
 have hc:P*(H (2*m)+(3:R)⁻¹*(2*H m-H (h+m)-H (h-m))) =
     P*((3:R)⁻¹*(5*H m-2*H t)):=by
   apply ga
   simp only [H,map_add,map_sub,map_mul,map_ofNat,eK h₃]
   rw [
     aV (by omega:2*m<p),aV (by omega:m<p),
     aV (by omega:h+m<p),aV (by omega:h-m<p),
     aV (by omega:t<p)]
   have hr₁:=harm_reflect (p:=p) (k:=m) (by omega) (by omega)
   have hr₂:=harm_reflect (p:=p) (k:=t) (by omega) (by omega)
   rw [show p-1-m=2*m by dsimp [m]; omega] at hr₁
   rw [show p-1-t=h+m by dsimp [h,m]; omega] at hr₂
   rw [hr₁,hr₂,show h-m=t by dsimp [h,m]; omega]
   linear_combination -harmonic F m*mul_inv_cancel₀ (znz (p:=p) (n:=3) (by decide) (by omega))
 linear_combination C^2*hc
def cX (p t:ℕ):Sq p :=
 ((p:Sq p)-1) *
   ((1-(3*t:ℕ))*((3*t).choose (2*t):Sq p) +
     (3*t:ℕ)*(((9*t).choose (2*t):Sq p)+((9*t).choose t:Sq p)))
lemma jacobi_harmonic {p t:ℕ} [Fact p.Prime] (hp:p=6*t+1) (ht:0<t) :
   cX p t^2=((3*t).choose (2*t):Sq p)^2 *
     (1+(p:Sq p)*(3:Sq p)⁻¹*(5*harmonic (Sq p) (2*t)-2*harmonic (Sq p) t)):=by
 let R:=Sq p
 let F:=Zm p
 let P:R:=p
 let h:ℕ:=3*t
 let m:ℕ:=2*t
 let H:=harmonic R
 let C:R:=h.choose m
 have h₃:IsUnit (3:R):=bT (n:=3) (by decide) (by omega)
 have hp0:P^2=0:=bA p
 have hp' : P=2*(h:R)+1:=by
   have he:p=2*h+1:=by dsimp [h]; omega
   change (p:Sq p)=2*(h:Sq p)+1
   rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
 have hC:(h.choose t:R)=C:=by
   rw [show t=h-m by dsimp [h,m]; omega,Nat.choose_symm (by dsimp [h,m]; omega)]
 have he (k:ℕ) (hk:k ≤ h) :
     ((9*t).choose k:R)*(P+(h:R)) =
       ((h.choose k:ℕ):R)*(P+(h:R)-(k:R))*(1+P*(H h-H (h-k))):=by
   have he₁:9*t+1=p+h:=by dsimp [h]; omega
   have hc:=congrArg (fun n:ℕ=>(n:R)) (Nat.choose_mul_succ_eq (9*t) k)
   rw [he₁] at hc
   simp only [R,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show k ≤ p+h by omega)] at hc
   rw [cast_choose_shift (p:=p) hk (by dsimp [h]; omega)] at hc
   change _=(h.choose k:R)*(1+P*(H h-H (h-k)))*(P+(h:R)-k) at hc
   rw [hc]
   ring
 let L:R:=(h:R)*H h - (t:R)*H t - (m:R)*H m
 let J:=cX p t
 have h' : h=t+m:=by dsimp [h,m]; omega
 have hL:(t:R)*(H h-H t)+(m:R)*(H h-H m)=L:=by
   have hc:(h:R)=(t:R)+(m:R):=by rw [← Nat.cast_add,h']
   dsimp [L]
   linear_combination -(H h)*hc
 have hm:=he m (by dsimp [h,m]; omega)
 have ht':=he t (by dsimp [h]; omega)
 rw [show h-m=t by dsimp [h,m]; omega] at hm
 rw [show h-t=m by dsimp [h,m]; omega,hC] at ht'
 have hu:IsUnit (P+(h:R)):=iH (by
   simp only [P,map_add,map_natCast,ZMod.natCast_self,zero_add]
   exact znz (by dsimp [h]; omega) (by dsimp [h]; omega))
 have hdiff:(((9*t).choose m:R)+((9*t).choose t:R)-C)*(P+(h:R))=P*C*(1+L):=by
   have hc:(h:R)=(t:R)+(m:R):=by rw [← Nat.cast_add,h']
   change _=C*(P+(h:R)-(m:R))*(1+P*(H h-H t)) at hm
   change _=C*(P+(h:R)-(t:R))*(1+P*(H h-H m)) at ht'
   linear_combination hm+ht' + C*hc+C*P*(2*H h-H t-H m)*hc +
     C*(2*H h-H t-H m)*hp0+P*C*hL
 have hJ:J = -C*(1+P*L):=by
   apply hu.mul_left_inj.mp
   change J*(P+(h:R)) = -C*(1+P*L)*(P+(h:R))
   change (P-1)*((1-(h:R))*C+(h:R)*(((9*t).choose m:R)+((9*t).choose t:R)))*
       (P+(h:R))=_
   linear_combination (P-1)*(h:R)*hdiff+C*(1+(h:R))*(1+L)*hp0
 have hL' : P*(2*L)=P*((3:R)⁻¹*(5*H m-2*H t)):=by
   apply ga
   have hhalf:=harm_half hp ht
   have ht6:6*(t:F)+1=0:=by
     have he:=congrArg (fun n:ℕ=>(n:F)) hp
     simp only [F,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at he
     rw [ZMod.natCast_self] at he
     exact he.symm
   have h3:=mul_inv_cancel₀ (znz (p:=p) (n:=3) (by decide) (by omega))
   simp only [L,H,h,m,map_mul,map_sub,map_ofNat,map_natCast,eK h₃,
     Nat.cast_mul,Nat.cast_ofNat]
   rw [aV (by omega:3*t<p),aV (by omega:2*t<p),
     aV (by omega:t<p)]
   linear_combination -hhalf +
     (harmonic F (3*t)-(3:F)⁻¹*harmonic F t-2*(3:F)⁻¹*harmonic F (2*t))*ht6 +
     ((2*(t:F)+1)*harmonic F t+(4*(t:F)-1)*harmonic F (2*t))*h3
 change J^2=C^2*(1+P*(3:R)⁻¹*(5*H m-2*H t))
 rw [hJ]
 linear_combination C^2*hL' + C^2*L^2*hp0
lemma pow_perturb {R:Type*} [CommRing R] {e:R} (he:e^2=0)
   (x y:R) (n:ℕ) :
   (x+e*y)^n=x^n+(n:R)*x^(n-1)*e*y:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   cases n with
   | zero=>simp
   | succ n =>
     rw [pow_succ (x+e*y),ih,show n+1-1=n by omega,show n+1+1-1=n+1 by omega,
       pow_succ x (n+1),pow_succ x n]
     push_cast
     linear_combination ((n:R)+1)*x^n*y^2*he
lemma pow_lift_eq {p:ℕ} [Fact p.Prime] {a b:Sq p}
   (h:reduce p a=reduce p b):a^p=b^p:=by
 obtain ⟨c,hc⟩:=in_kernel (a:=a-b) (by rw [map_sub,h,sub_self])
 rw [show a=b+(p:Sq p)*c by linear_combination hc,pow_perturb (bA p)]
 linear_combination b^(p-1)*c*bA p
noncomputable def teich (p:ℕ) [Fact p.Prime]:Zm p →*₀ Sq p where
 toFun x:=(x.val:Sq p)^p
 map_zero':=by simp [zero_pow (Fact.out:p.Prime).ne_zero]
 map_one':=by
   have h:=ZMod.val_natCast p 1
   rw [Nat.cast_one,Nat.mod_eq_of_lt (Fact.out:p.Prime).one_lt] at h
   rw [h,Nat.cast_one,one_pow]
 map_mul' x y:=by
   let:=NeZero.of_pos (Fact.out:p.Prime).pos
   rw [← mul_pow]
   apply pow_lift_eq
   simp only [map_mul,map_natCast,ZMod.natCast_zmod_val]
lemma gt {p:ℕ} [Fact p.Prime] (x:Zm p):reduce p (teich p x)=x:=by
 let:=NeZero.of_pos (Fact.out:p.Prime).pos
 change reduce p ((x.val:Sq p)^p)=_
 rw [map_pow,map_natCast,ZMod.natCast_zmod_val,ZMod.pow_card]
lemma teich_reduce {p:ℕ} [Fact p.Prime] (x:Sq p):teich p (reduce p x)=x^p:=by
 let:=NeZero.of_pos (Fact.out:p.Prime).pos
 apply pow_lift_eq
 rw [map_natCast,ZMod.natCast_zmod_val]
lemma teich_fermat {p:ℕ} [Fact p.Prime] {x:Zm p} (hx:x ≠ 0) :
   (teich p x)^(p-1)=1:=by
 rw [← map_pow,ZMod.pow_card_sub_one_eq_one hx,map_one]
lemma teich_sum {p:ℕ} [Fact p.Prime] {n:ℕ} (hn:0<n) :
   (∑ x:Zm p,(teich p x)^n)=if p-1 ∣ n then ((p:Sq p)-1) else 0:=by
 classical
 by_cases hd:p-1 ∣ n
 · rw [if_pos hd,← sum_erase_add _ _ (mem_univ (0:Zm p))]
   simp only [map_zero,zero_pow hn.ne',add_zero]
   obtain ⟨k,hk⟩:=hd
   rw [sum_congr rfl (g:=fun _=>(1:Sq p)) (fun x hx=>by
     rw [hk,pow_mul,teich_fermat (mem_erase.mp hx).1,one_pow])]
   simp only [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ (0:Zm p)),
     card_univ,ZMod.card,Nat.cast_sub (Fact.out:p.Prime).one_lt.le,Nat.cast_one]
 · rw [if_neg hd]
   have hn' : ¬ ∀ a:(Zm p)ˣ,a^n=1:=by
     rw [FiniteField.forall_pow_eq_one_iff,ZMod.card]
     exact hd
   push Not at hn'
   obtain ⟨a,ha⟩:=hn'
   let A:Zm p:=a
   have he:=(Equiv.sum_comp (Equiv.mulLeft₀ A (Units.ne_zero a))
     (fun x=>(teich p x)^n))
   change (∑ x:Zm p,(teich p (A*x))^n)=_ at he
   simp only [map_mul,mul_pow,← mul_sum] at he
   have hu:IsUnit ((teich p A)^n-1):=iH (by
     simp only [map_sub,map_pow,map_one,gt]
     intro h
     exact ha (Units.ext (sub_eq_zero.mp h)))
   apply hu.mul_left_cancel
   rw [mul_zero,sub_mul,one_mul,he,sub_self]
lemma teich_binomial {p t n:ℕ} [Fact p.Prime] (hp:p=6*t+1)
   (ht:0<t) (hn:n≤9*t) :
   (∑ x:Zm p,(teich p x)^(4*t)*(1-teich p x)^n) =
     ((p:Sq p)-1)*((n.choose (2*t):Sq p)+(n.choose (8*t):Sq p)):=by
 let R:=Sq p
 let T:=teich p
 let P:R:=p
 have he (x:Zm p):(T x)^(4*t)*(1-T x)^n =
     ∑ j ∈ range (n+1),((-1:R)^j*(n.choose j:R))*(T x)^(4*t+j):=by
   rw [sub_eq_add_neg,add_comm 1 _,add_pow,mul_sum]
   apply sum_congr rfl
   intro j _
   rw [one_pow,mul_one,← neg_one_mul,mul_pow,pow_add]
   ring
 change (∑ x:Zm p,(T x)^(4*t)*(1-T x)^n)=_
 simp_rw [he]
 rw [sum_comm]
 let f (j:ℕ):R:=((-1:R)^j*(n.choose j:R))*
   (if p-1 ∣ 4*t+j then P-1 else 0)
 have hs (j:ℕ) :
     (∑ x:Zm p,((-1:R)^j*(n.choose j:R))*(T x)^(4*t+j))=f j:=by
   rw [← mul_sum]
   change ((-1:R)^j*(n.choose j:R)) *
     (∑ x:Zm p,(teich p x)^(4*t+j))=_
   rw [teich_sum (by omega:0<4*t+j)]
 rw [sum_congr rfl (fun j _=>hs j)]
 have heq:(∑ j ∈ range (n+1),f j) = ∑ j ∈ range (9*t+1),f j:=by
   apply sum_subset (range_mono (by omega))
   intro j _ hj
   have hh:n<j:=by simp only [mem_range] at hj; omega
   simp [f,Nat.choose_eq_zero_of_lt hh]
 change (∑ j ∈ range (n+1),f j)=_
 rw [heq]
 have h₂:(2*t) ∈ range (9*t+1):=mem_range.mpr (by omega)
 have h₈:(8*t) ∈ (range (9*t+1)).erase (2*t) :=
   mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
 rw [← sum_erase_add _ _ h₂,← sum_erase_add _ _ h₈]
 have hz:(∑ j ∈ ((range (9*t+1)).erase (2*t)).erase (8*t),f j)=0:=by
   apply sum_eq_zero
   intro j hj
   obtain ⟨hj₈,hj⟩:=mem_erase.mp hj
   obtain ⟨hj₂,hj⟩:=mem_erase.mp hj
   have hj':=mem_range.mp hj
   have hd : ¬ p-1 ∣ 4*t+j:=by
     rintro ⟨k,hk⟩
     have hp₁:p-1=6*t:=by omega
     have hk₁:k≠0:=by rintro rfl; simp at hk; omega
     have hk₃:k<3:=by
       by_contra hn
       have:=Nat.mul_le_mul_left (p-1) (show 3≤k by omega)
       omega
     have hk' : k=1 ∨ k=2:=by omega
     rcases hk' with rfl | rfl <;> omega
   simp [f,hd]
 rw [hz,zero_add]
 have hd₂:p-1 ∣ 4*t+2*t:=⟨1,by omega⟩
 have hd₈:p-1 ∣ 4*t+8*t:=⟨2,by omega⟩
 simp only [f,hd₂,hd₈,if_pos,pow_mul,show (-1:R)^2=1 by ring,
   show (-1:R)^8=1 by ring,one_pow,one_mul]
 ring
lemma teich_quadratic_poly {p t:ℕ} [Fact p.Prime] (hp:p=6*t+1)
   (ht:0<t) (z:Sq p) :
   (teich p (reduce p z))^(3*t) =
     (1-((3*t:ℕ):Sq p))*z^(3*t)+((3*t:ℕ):Sq p)*z^(9*t):=by
 rw [teich_reduce,← pow_mul]
 by_cases hz:reduce p z=0
 · have hs:=kernel_sq hz
   have fe {n:ℕ} (hn:2≤n):z^n=0:=by
     rw [show n=2+(n-2) by omega,pow_add,hs,zero_mul]
   rw [fe (by have:=(Fact.out:p.Prime).two_le; nlinarith),fe (by omega),fe (by omega)]
   ring
 · have hz' : reduce p (z^(p-1)-1)=0:=by
     rw [map_sub,map_pow,map_one,ZMod.pow_card_sub_one_eq_one hz,sub_self]
   obtain ⟨c,hc⟩:=in_kernel hz'
   have h₁:z^(p-1)=1+(p:Sq p)*c:=by linear_combination hc
   have hn:p*(3*t)=3*t+(p-1)*(3*t):=by
     have:=(Fact.out:p.Prime).pos
     calc
       _=(1+(p-1))*(3*t):=by rw [show 1+(p-1)=p by omega]
       _=_:=by rw [Nat.add_mul,one_mul]
   have hn' : 9*t=3*t+(p-1):=by omega
   rw [hn,hn',pow_add z (3*t) ((p-1)*(3*t)),pow_mul z (p-1) (3*t),
     pow_add z (3*t) (p-1),h₁,pow_perturb (bA p)]
   simp only [one_pow,mul_one]
   ring
lemma summed_teich_jacobi {p t:ℕ} [Fact p.Prime] (hp:p=6*t+1) (ht:0<t) :
   (∑ x:Zm p,(teich p x)^(4*t)*(teich p (1-x))^(3*t))=cX p t:=by
 have he (x:Zm p):reduce p (1-teich p x)=1-x:=by
   rw [map_sub,map_one,gt]
 have hexp (x:Zm p):(teich p x)^(4*t)*(teich p (1-x))^(3*t) =
     (1-((3*t:ℕ):Sq p))*((teich p x)^(4*t)*(1-teich p x)^(3*t)) +
       ((3*t:ℕ):Sq p)*((teich p x)^(4*t)*(1-teich p x)^(9*t)):=by
   conv_lhs=>rw [← he x,teich_quadratic_poly hp ht]
   ring
 simp_rw [hexp]
 rw [sum_add_distrib,← mul_sum,← mul_sum,teich_binomial hp ht (by omega),
   teich_binomial hp ht (by omega),Nat.choose_eq_zero_of_lt (by omega:3*t<8*t),Nat.cast_zero,add_zero,
   show (9*t).choose (8*t)=(9*t).choose t by
     rw [← Nat.choose_symm (by omega:8*t≤9*t),show 9*t-8*t=t by omega]]
 unfold cX
 ring
end Congruences
section Jacobi
open QuadraticAlgebra
abbrev E (R:Type*) [CommRing R]:=QuadraticAlgebra R (-1) (-1)
def changeRing {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) :
   E R →+* E S where
 toFun z:=⟨f z.re,f z.im⟩
 map_zero':=by ext <;> simp
 map_one':=by ext <;> simp
 map_add' x y:=by ext <;> simp
 map_mul' x y:=by ext <;> simp
@[simp] private lemma changeRing_re {R S:Type*} [CommRing R] [CommRing S]
   (f:R →+* S) (z:E R):(changeRing f z).re=f z.re:=rfl
@[simp] private lemma changeRing_im {R S:Type*} [CommRing R] [CommRing S]
   (f:R →+* S) (z:E R):(changeRing f z).im=f z.im:=rfl
abbrev red (p:ℕ):E ℤ →+* E (Zm p):=changeRing (Int.castRingHom _)
lemma norm_formula {R:Type*} [CommRing R] (z:E R) :
   norm z=z.re^2 - z.re*z.im+z.im^2:=by
 rw [norm_def]
 ring
lemma fM {R:Type*} [CommRing R] (z:E R) :
   z*star z=QuadraticAlgebra.C (norm z) :=
 (algebraMap_norm_eq_mul_star z).symm
lemma omega_sq {R:Type*} [CommRing R] :
   (QuadraticAlgebra.omega:E R)^2=⟨-1, -1⟩:=by
 rw [pow_two,omega_mul_omega_eq_mk]
lemma omega_cube {R:Type*} [CommRing R] :
   (QuadraticAlgebra.omega:E R)^3=1:=by
 rw [pow_succ,omega_sq]
 ext <;> simp
def evaluate {R:Type*} [CommRing R] (r:R) (hr:r^2+r+1=0):E ℤ →+* R where
 toFun z:=(z.re:R)+z.im*r
 map_zero':=by simp
 map_one':=by simp
 map_add' x y:=by simp; ring
 map_mul' x y:=by
   simp only [re_mul,im_mul,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_one]
   linear_combination -((x.im:R)*y.im)*hr
@[simp] private lemma evaluate_apply {R:Type*} [CommRing R] (r:R) (hr:r^2+r+1=0)
   (z:E ℤ):evaluate r hr z=(z.re:R)+z.im*r:=rfl
lemma gM {R:Type*} [CommRing R] {r:R} (hr:r^2+r+1=0) :
   (-1 - r)^2+(-1 - r)+1=0:=by
 linear_combination hr
lemma evaluate_star {R:Type*} [CommRing R] {r:R} (hr:r^2+r+1=0)
   (z:E ℤ):evaluate r hr (star z)=evaluate (-1 - r) (gM hr) z:=by
 simp
 ring
lemma eval_norm {R:Type*} [CommRing R] {r:R} (hr:r^2+r+1=0) (z:E ℤ) :
   evaluate r hr z*evaluate r hr (star z)=((QuadraticAlgebra.norm z:ℤ):R):=by
 rw [← map_mul,fM]
 simp
lemma eval_reduce {p:ℕ} [Fact p.Prime] {r:Sq p} (hr:r^2+r+1=0) (z:E ℤ) :
   reduce p (evaluate r hr z) =
     evaluate (reduce p r) (by simpa only [map_add,map_pow,map_one,map_zero] using congrArg (reduce p) hr) z:=by
 simp
lemma eisenstein_quotient {p:ℕ} [Fact p.Prime] (hp3:3<p)
   {r:Zm p} (hr:r^2+r+1=0) {α β:E ℤ}
   (hβ:norm β=(p:ℤ)) (ha:evaluate r hr α=0) (hb:evaluate r hr β=0) :
   ∃ γ:E ℤ,α=β*γ:=by
 let u:=α*star β
 have h₁:evaluate r hr u=0:=by
   change evaluate r hr (α*star β)=0
   rw [map_mul,ha,zero_mul]
 have h₂:evaluate (-1-r) (gM hr) u=0:=by
   have hh:=evaluate_star (gM hr) β
   simp only [show (-1:Zm p)-(-1-r)=r by ring,hb] at hh
   simp only [u,map_mul,hh,mul_zero]
 have hn:(2:Zm p)*r+1 ≠ 0:=by
   intro he
   have hz:(3:Zm p)=0:=by linear_combination 4*hr-(2*r+1)*he
   exact znz (n:=3) (by decide) hp3 hz
 simp only [evaluate_apply] at h₁ h₂
 have hb₀:(u.im:Zm p)=0:=by
   have hz:(u.im:Zm p)*(2*r+1)=0:=by linear_combination h₁-h₂
   exact (mul_eq_zero.mp hz).resolve_right hn
 have ha₀:(u.re:Zm p)=0:=by simpa [hb₀] using h₁
 obtain ⟨a,ha⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd u.re p).mp ha₀
 obtain ⟨b,hb⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd u.im p).mp hb₀
 let γ:E ℤ:=⟨a,b⟩
 have hγ:QuadraticAlgebra.C (p:ℤ)*γ=u:=by
   rw [C_mul_eq_smul]
   ext <;> simp [γ,ha,hb]
 have H:QuadraticAlgebra.C (p:ℤ)*α=QuadraticAlgebra.C (p:ℤ)*(β*γ):=by
   calc
     _=(β*star β)*α:=by rw [fM,hβ]
     _=β*u:=by dsimp [u]; ring
     _=_:=by rw [← hγ]; ring
 rw [C_mul_eq_smul,C_mul_eq_smul] at H
 have hp:(p:ℤ) ≠ 0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
 have hre:=congrArg QuadraticAlgebra.re H
 have him:=congrArg QuadraticAlgebra.im H
 simp only [re_smul,im_smul,smul_eq_mul] at hre him
 exact ⟨γ,QuadraticAlgebra.ext (mul_left_cancel₀ hp hre) (mul_left_cancel₀ hp him)⟩
def ft (z:E ℤ):ℤ:=2*z.re-z.im
lemma trace_star (z:E ℤ):ft (star z)=ft z:=by
 simp [ft]
 ring
lemma et {p:ℕ} [Fact p.Prime] (hp3:3<p) (hpodd:Odd p)
   {r:Zm p} (hr:r^2+r+1=0) {α β:E ℤ}
   (hα:norm α=(p:ℤ)) (hβ:norm β=(p:ℤ)) (ha:evaluate r hr α=0) (hb:evaluate r hr β=0)
   (ea:2 ∣ α.im) (eb:2 ∣ β.im):ft α^2=ft β^2:=by
 obtain ⟨γ,hγ⟩:=eisenstein_quotient hp3 hr hβ ha hb
 have hn:norm γ=1:=by
   have hh:=hα
   rw [hγ,map_mul,hβ] at hh
   exact mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero) (hh.trans (mul_one _).symm)
 have he:QuadraticAlgebra.C (p:ℤ)*γ=α*star β:=by
   rw [hγ]
   calc
     _=(β*star β)*γ:=by rw [fM,hβ]
     _=_:=by ring
 have hea:2 ∣ (α*star β).im:=by
   obtain ⟨a,ha⟩:=ea
   obtain ⟨b,hb⟩:=eb
   refine ⟨-α.re*b+a*β.re, ?_⟩
   simp only [im_mul,im_star,re_star,ha,hb]
   ring
 rw [← he,C_mul_eq_smul,im_smul,smul_eq_mul] at hea
 have hEven:2 ∣ γ.im:=by
   rcases hpodd with ⟨k,hk⟩
   rw [hk] at hea
   push_cast at hea
   obtain ⟨d,hd⟩:=hea
   exact ⟨d - (k:ℤ)*γ.im,by linear_combination hd⟩
 have hi:γ.im=0:=by
   rw [norm_formula] at hn
   obtain ⟨k,hk⟩:=hEven
   by_contra hnz
   have hh:γ.im ≤ -2 ∨ 2 ≤ γ.im:=by omega
   rcases hh with hh | hh
   · nlinarith [sq_nonneg (2*γ.re-γ.im),mul_nonneg (by omega:0 ≤ -γ.im) (by omega:0 ≤ -γ.im-2)]
   · nlinarith [sq_nonneg (2*γ.re-γ.im),mul_nonneg (by omega:0 ≤ γ.im) (by omega:0 ≤ γ.im-2)]
 have hre:γ.re^2=1:=by simpa [norm_formula,hi] using hn
 have hunit:γ=1 ∨ γ=-1:=by
   rcases sq_eq_one_iff.mp hre with h | h
   · exact Or.inl (QuadraticAlgebra.ext (by simpa using h) (by simpa using hi))
   · exact Or.inr (QuadraticAlgebra.ext (by simpa using h) (by simpa using hi))
 rcases hunit with rfl | rfl
 · simpa using congrArg (fun z:E ℤ=>ft z^2) hγ
 · rw [hγ,mul_neg,mul_one]
   simp [ft]
   ring
lemma ib {p:ℕ} [Fact p.Prime] (hp3:3<p) (hpodd:Odd p)
   {r:Zm p} (hr:r^2+r+1=0) {α:E ℤ} (hα:norm α=(p:ℤ))
   (ha:evaluate r hr α=0) (ea:2 ∣ α.im)
   (x y:ℤ) (hxy:(p:ℤ)=x^2+3*y^2):ft α^2=4*x^2:=by
 let β:E ℤ:=⟨x+y,2*y⟩
 have hβ:norm β=(p:ℤ):=by
   rw [norm_formula,hxy]
   change (x+y)^2-(x+y)*(2*y)+(2*y)^2=_
   ring
 have ht:ft β^2=4*x^2:=by dsimp [ft,β]; ring
 have eb:2 ∣ β.im:=⟨y,rfl⟩
 have he:=eval_norm hr β
 rw [hβ,Int.cast_natCast,ZMod.natCast_self] at he
 rcases mul_eq_zero.mp he with hz | hz
 · exact (et hp3 hpodd hr hα hβ ha hz ea eb).trans ht
 · have hs:norm (star β)=(p:ℤ):=by simpa using hβ
   have es:2 ∣ (star β).im:=by simpa using dvd_neg.mpr eb
   rw [← trace_star β] at ht
   exact (et hp3 hpodd hr hα hs ha hz ea es).trans ht
noncomputable def teichChar (p n:ℕ) [Fact p.Prime] (hn:0<n) :
   MulChar (Zm p) (Sq p) where
 toFun x:=(teich p x)^n
 map_one':=by simp
 map_mul' x y:=by simp [mul_pow]
 map_nonunit' x hx:=by
   have hx0:x=0:=by
     by_contra hne
     exact hx (isUnit_iff_ne_zero.mpr hne)
   simp [hx0,zero_pow hn.ne']
lemma jacobi_norm_parity {p:ℕ} [Fact p.Prime] {g:(Zm p)ˣ}
   (hg : ∀ a,a ∈ Subgroup.zpowers g)
   {χ ψ:MulChar (Zm p) (E ℤ)}
   (hχ:χ (g:Zm p)=QuadraticAlgebra.omega)
   (hψ:ψ (g:Zm p)=-1) :
   norm (jacobiSum χ ψ)=(p:ℤ) ∧ 2 ∣ (jacobiSum χ ψ).im:=by
 classical
 let:Fact (∀ r:ℚ,r^2 ≠ (-1:ℚ)+(-1:ℚ)*r) :=
   ⟨fun r hr=>by nlinarith [sq_nonneg (r+1/2)]⟩
 let f:E ℤ →+* E ℚ:=changeRing (Int.castRingHom _)
 have hf:Function.Injective f:=by
   intro a b hab
   apply QuadraticAlgebra.ext
   · exact Int.cast_injective (α:=ℚ) (congrArg QuadraticAlgebra.re hab)
   · exact Int.cast_injective (α:=ℚ) (congrArg QuadraticAlgebra.im hab)
 have hneχ:χ ≠ 1:=by
   intro he
   have hh:=congrArg QuadraticAlgebra.im hχ
   rw [he,MulChar.one_apply_coe] at hh
   norm_num at hh
 have hneψ:ψ ≠ 1:=by
   intro he
   have hh:=congrArg QuadraticAlgebra.re hψ
   rw [he,MulChar.one_apply_coe] at hh
   norm_num at hh
 have hneχψ:χ*ψ ≠ 1:=by
   intro he
   have hh:(χ*ψ) (g:Zm p)=(1:E ℤ):=by rw [he,MulChar.one_apply_coe]
   rw [MulChar.mul_apply,hχ,hψ] at hh
   have hi:=congrArg QuadraticAlgebra.im hh
   norm_num at hi
 have hstarχ:star χ=χ⁻¹:=by
   apply eq_inv_of_mul_eq_one_left
   apply (MulChar.eq_iff hg _ _).2
   rw [MulChar.mul_apply,MulChar.star_apply,hχ,MulChar.one_apply_coe]
   ext <;> norm_num
 have hstarψ:star ψ=ψ⁻¹:=by
   apply eq_inv_of_mul_eq_one_left
   apply (MulChar.eq_iff hg _ _).2
   rw [MulChar.mul_apply,MulChar.star_apply,hψ,MulChar.one_apply_coe]
   simp
 have hchar:ringChar (E ℚ) ≠ ringChar (Zm p):=by
   rw [ringChar.eq_zero,ZMod.ringChar_zmod_n]
   exact (Fact.out:p.Prime).ne_zero.symm
 have H:=jacobiSum_mul_jacobiSum_inv hchar
   ((MulChar.ringHomComp_ne_one_iff hf).2 hneχ)
   ((MulChar.ringHomComp_ne_one_iff hf).2 hneψ)
   (show χ.ringHomComp f*ψ.ringHomComp f ≠ 1 by
     rw [← MulChar.ringHomComp_mul]
     exact (MulChar.ringHomComp_ne_one_iff hf).2 hneχψ)
 have hJ:star (jacobiSum χ ψ)=jacobiSum χ⁻¹ ψ⁻¹:=by
   change (starRingEnd (E ℤ)) (jacobiSum χ ψ)=_
   rw [← jacobiSum_ringHomComp χ ψ (starRingEnd (E ℤ))]
   change jacobiSum (star χ) (star ψ)=_
   rw [hstarχ,hstarψ]
 have hn:jacobiSum χ ψ*star (jacobiSum χ ψ)=(p:E ℤ):=by
   apply hf
   rw [hJ,map_mul,← jacobiSum_ringHomComp χ ψ f,← jacobiSum_ringHomComp χ⁻¹ ψ⁻¹ f,
     ← MulChar.ringHomComp_inv,← MulChar.ringHomComp_inv,map_natCast]
   simpa only [ZMod.card] using H
 rw [fM] at hn
 refine ⟨congrArg QuadraticAlgebra.re hn, ?_⟩
 let:Fact (∀ r:Zm 2,r^2 ≠ (-1:Zm 2)+(-1:Zm 2)*r) :=
   ⟨by decide⟩
 have hpψ:ψ.ringHomComp (red 2)=1:=by
   apply (MulChar.eq_iff hg _ _).2
   rw [MulChar.one_apply_coe,MulChar.ringHomComp_apply,hψ]
   decide
 have hpχ:χ.ringHomComp (red 2) ≠ 1:=by
   intro he
   have hv:=(MulChar.eq_iff hg _ _).mp he
   rw [MulChar.one_apply_coe,MulChar.ringHomComp_apply,hχ] at hv
   have hh:=congrArg QuadraticAlgebra.im hv
   exact (by decide:(1:Zm 2) ≠ 0) hh
 have he:red 2 (jacobiSum χ ψ) = -1:=by
   rw [← jacobiSum_ringHomComp,hpψ,jacobiSum_comm,jacobiSum_one_nontrivial hpχ]
 apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
 simpa only [changeRing_im,Int.coe_castRingHom,im_neg,im_one,neg_zero] using
   congrArg QuadraticAlgebra.im he
lemma jacobi_matches {p t:ℕ} [Fact p.Prime] (hp:p=6*t+1) (ht:0<t) :
   ∃ (r:Sq p) (hr:r^2+r+1=0) (J:E ℤ),
     norm J=(p:ℤ) ∧ 2 ∣ J.im ∧ evaluate r hr J=cX p t:=by
 classical
 let F:=Zm p
 let R:=Sq p
 obtain ⟨g,hg⟩:=IsCyclic.exists_generator (α:=(Zm p)ˣ)
 let a:F:=g
 let T:=teich p
 have ord:orderOf g=6*t:=by
   rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,
     Fintype.card_units,ZMod.card]
   omega
 have hc:Fintype.card (Zm p)ˣ=6*t:=by rw [Fintype.card_units,ZMod.card]; omega
 have hgpow {n:ℕ} (hn:0<n) (hn' : n<6*t):(a:F)^n ≠ 1:=by
   intro he
   have hh:g^n=1:=Units.ext he
   have hd:=orderOf_dvd_of_pow_eq_one hh
   rw [ord] at hd
   exact Nat.not_dvd_of_pos_of_lt hn hn' hd
 have hT:(T a)^(6*t)=1:=by
   rw [show 6*t=p-1 by omega]
   exact teich_fermat (Units.ne_zero g)
 let r:R:=(T a)^(4*t)
 have hr₃:r^3=1:=by
   change ((T a)^(4*t))^3=_
   rw [← pow_mul,show 4*t*3=(6*t)*2 by omega,pow_mul,hT,one_pow]
 have hr₁:IsUnit (r-1):=iH (by
   simp only [r,T,map_sub,map_pow,gt,map_one,sub_ne_zero]
   exact hgpow (by omega) (by omega))
 have hr:r^2+r+1=0:=by
   apply hr₁.mul_left_cancel
   rw [mul_zero]
   linear_combination hr₃
 have hs:(T a)^(3*t)=-1:=by
   let s:=(T a)^(3*t)
   have hs₂:s^2=1:=by
     change ((T a)^(3*t))^2=_
     rw [← pow_mul,show 3*t*2=6*t by omega,hT]
   have hs₁:IsUnit (s-1):=iH (by
     simp only [s,T,map_sub,map_pow,gt,map_one,sub_ne_zero]
     exact hgpow (by omega) (by omega))
   have hh:s+1=0:=by
     apply hs₁.mul_left_cancel
     rw [mul_zero]
     linear_combination hs₂
   exact eq_neg_of_add_eq_zero_left hh
 let omegaUnit:(E ℤ)ˣ:=Units.ofPowEqOne QuadraticAlgebra.omega 3 omega_cube (by decide)
 have hω:omegaUnit ∈ rootsOfUnity (Fintype.card (Zm p)ˣ) (E ℤ):=by
   rw [mem_rootsOfUnity,hc,show 6*t=3*(2*t) by omega,pow_mul,
     Units.pow_ofPowEqOne omega_cube (by decide:3≠0),one_pow]
 let η:(E ℤ)ˣ:= -1
 have hη:η ∈ rootsOfUnity (Fintype.card (Zm p)ˣ) (E ℤ):=by
   rw [mem_rootsOfUnity,hc,show 6*t=2*(3*t) by omega,pow_mul]
   simp [η]
 let χ:=MulChar.ofRootOfUnity hω hg
 let ψ:=MulChar.ofRootOfUnity hη hg
 have hχ:χ (g:Zm p)=QuadraticAlgebra.omega:=MulChar.ofRootOfUnity_spec _ _
 have hψ:ψ (g:Zm p)=-1:=MulChar.ofRootOfUnity_spec _ _
 let f:=evaluate r hr
 have eχ:χ.ringHomComp f=teichChar p (4*t) (by omega):=by
   apply (MulChar.eq_iff hg _ _).2
   rw [MulChar.ringHomComp_apply,hχ]
   change f QuadraticAlgebra.omega=r
   simp [f]
 have eψ:ψ.ringHomComp f=teichChar p (3*t) (by omega):=by
   apply (MulChar.eq_iff hg _ _).2
   rw [MulChar.ringHomComp_apply,hψ,map_neg,map_one]
   exact hs.symm
 obtain ⟨hn,he⟩:=jacobi_norm_parity hg hχ hψ
 refine ⟨r,hr,jacobiSum χ ψ,hn,he, ?_⟩
 change f (jacobiSum χ ψ)=_
 rw [← jacobiSum_ringHomComp,eχ,eψ]
 exact summed_teich_jacobi hp ht
theorem jacobi_scalar {p t:ℕ} [Fact p.Prime] (hp:p=6*t+1) (ht:0<t)
   (x y:ℤ) (hxy:(p:ℤ)=x^2+3*y^2) :
   cX p t^2=((4*x^2-2*p:ℤ):Sq p):=by
 obtain ⟨r,hr,J,hJ,eJ,he⟩:=jacobi_matches hp ht
 let z:=evaluate r hr J
 let zb:=evaluate r hr (star J)
 have hn:z*zb=(p:Sq p):=by
   change evaluate r hr J*evaluate r hr (star J)=_
   rw [eval_norm hr,hJ,Int.cast_natCast]
 have hnz:reduce p z ≠ 0:=by
   intro hz
   have heq:=congrArg (reduce p) (jacobi_harmonic hp ht)
   rw [← he] at heq
   change reduce p (z^2)=_ at heq
   simp only [map_pow,hz,zero_pow (by decide:2≠0),map_mul,map_add,map_natCast,
     ZMod.natCast_self,zero_mul,add_zero,map_one,mul_one] at heq
   have hchoose:((3*t).choose (2*t):Zm p)=0:=by simpa using heq.symm
   have hfac:((3*t).factorial:Zm p)=0:=by
     have hh:=congrArg (fun n:ℕ=>(n:Zm p))
       (Nat.choose_mul_factorial_mul_factorial (n:=3*t) (k:=2*t) (by omega))
     simp only [Nat.cast_mul,hchoose,zero_mul] at hh
     exact hh.symm
   have hd:=(ZMod.natCast_eq_zero_iff _ _).1 hfac
   exact (not_le_of_gt (show 3*t<p by omega)) (((Fact.out:p.Prime).dvd_factorial).1 hd)
 have hz0:reduce p zb=0:=by
   have hh:=congrArg (reduce p) hn
   simp only [map_mul,map_natCast,ZMod.natCast_self] at hh
   exact (mul_eq_zero.mp hh).resolve_left hnz
 have hzb:zb^2=0:=kernel_sq hz0
 have hs:z+zb=(ft J:Sq p):=by
   change evaluate r hr J+evaluate r hr (star J)=_
   simp only [evaluate_apply,re_star,im_star,ft,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_neg]
   ring
 have hts:ft J^2=4*x^2:=by
   have hz:=eval_reduce hr (star J)
   change reduce p zb=_ at hz
   rw [hz0] at hz
   have hh:=ib (p:=p) (r:=reduce p r)
     (by omega) ((Fact.out:p.Prime).odd_of_ne_two (by omega))
     (by simpa only [map_add,map_pow,map_one,map_zero] using congrArg (reduce p) hr)
     (show norm (star J)=(p:ℤ) by simpa using hJ) hz.symm
     (show 2 ∣ (star J).im by simpa using dvd_neg.mpr eJ) x y hxy
   simpa only [trace_star] using hh
 have htt:=congrArg (fun n:ℤ=>(n:Sq p)) hts
 simp only [Int.cast_pow,Int.cast_mul,Int.cast_ofNat] at htt
 rw [← he]
 change z^2=_
 push_cast
 linear_combination htt+(z+zb+(ft J:Sq p))*hs - 2*hn - hzb
end Jacobi
end A228Scalar
end
theorem split_scalar_inverse {p:ℕ} (hp:p.Prime) (hsplit:p % 3=1)
   (x y:ℤ) (hxy:(p:ℤ)=x^2+3*y^2) :
   (∑ k ∈ Finset.range p,(aQ.domb k:Zm (p^2))*((4:Zm (p^2))⁻¹)^k) =
     ((4*x^2 - 2*p:ℤ):Zm (p^2)):=by
 let:Fact p.Prime:=⟨hp⟩
 have hodd:=hp.odd_of_ne_two (by omega)
 obtain ⟨t,ht,ht'⟩ : ∃ t:ℕ,p=6*t+1 ∧ 0<t:=by
   rcases hodd with ⟨k,hk⟩
   have:=hp.two_le
   exact ⟨p/6,by omega,by omega⟩
 rw [A228Scalar.domb_harmonic ht ht',← A228Scalar.jacobi_harmonic ht ht']
 exact A228Scalar.jacobi_scalar ht ht' x y hxy
section
namespace OMA.P_mo_368072_R1_H1
open Finset BigOperators OMA.S_mo_368072
open scoped Nat
lemma prod_Icc_id (n:ℕ) : ∏ i ∈ Icc 1 n,i=n !:=by
 induction n with
 | zero=>simp
 | succ n ih =>
   have h:Icc 1 (n+1)=insert (n+1) (Icc 1 n):=by
     ext i; simp only [mem_Icc,mem_insert]; omega
   rw [h,prod_insert (by simp),ih,Nat.factorial_succ]
lemma dX {R:Type*} [CommSemiring R] (n:ℕ) :
   (∏ i ∈ Icc 1 n,(i:R))=(n ! : R):=by
 rw [← Nat.cast_prod,prod_Icc_id]
lemma fm (p:ℕ):((p:Zm (p^2))^2)=0:=by
 rw [← Nat.cast_pow]; exact ZMod.natCast_self (p^2)
lemma zmod_castHom_val {p:ℕ} [NeZero p] (u:Zm (p^2)) :
   (u.val:Zm p)=ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p) u:=by
 have h:=map_natCast (ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p)) u.val
 rw [ZMod.natCast_zmod_val] at h
 exact h.symm
lemma ju {p n:ℕ} (_hp:p.Prime) (h0:0 < n) (hlt:n < p) :
   (n:Zm p) ≠ 0:=by
 rw [Ne,ZMod.natCast_eq_zero_iff]
 intro hd
 have hle:p ≤ n:=Nat.le_of_dvd h0 hd
 omega
lemma two_ne_zero_zmod {p:ℕ} (hp:p.Prime) (hp2:2 < p):(2:Zm p) ≠ 0:=by
 exact_mod_cast ju hp (by decide) hp2
lemma three_ne_zero_zmod {p:ℕ} (hp:p.Prime) (hp3:3 < p):(3:Zm p) ≠ 0:=by
 exact_mod_cast ju hp (by decide) hp3
lemma six_ne_zero_zmod {p:ℕ} (hp:p.Prime) (hp3:3 < p):(6:Zm p) ≠ 0:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have h2:=two_ne_zero_zmod hp (by omega)
 have h3:=three_ne_zero_zmod hp hp3
 rw [show (6:Zm p)=2*3 by norm_num]
 exact mul_ne_zero h2 h3
lemma domb_eq_ctyz (n:ℕ) :
   domb n = ∑ k ∈ range (n / 2+1),
     (((2*k).choose k:ℤ)^2*((3*k).choose k:ℤ) *
       ((n+k).choose (3*k):ℤ)*(4:ℤ)^(n - 2*k)):=by
 rw [OMA.S_mo_368072.domb_eq n,fD.gF n]
 apply sum_congr rfl
 intro k _
 simp [bk.ax]
 ring
lemma partial_fraction_rat (m:ℕ) (x:ℚ) (hx : ∀ k ≤ m,x+(k:ℚ) ≠ 0) :
   (∑ k ∈ range (m+1),
       (-1:ℚ)^k*(m.choose k:ℚ)*((m+k).choose k:ℚ) / (x+(k:ℚ))) *
     (∏ j ∈ range (m+1),(x+(j:ℚ))) =
   ∏ j ∈ Icc 1 m,((j:ℚ) - x):=by
 open Polynomial in
 let Q1:ℚ[X]:= ∑ k ∈ range (m+1),
   C ((-1:ℚ)^k*(m.choose k:ℚ)*((m+k).choose k:ℚ)) *
     ∏ j ∈ (range (m+1)).erase k,(X+C (j:ℚ))
 let Q2:ℚ[X]:= ∏ j ∈ Icc 1 m,(C (j:ℚ) - X)
 have hdeg1:Q1.natDegree ≤ m:=by
   refine (natDegree_sum_le _ _).trans ?_
   rw [Finset.fold_max_le]
   refine ⟨Nat.zero_le m,fun k hk=> ?_⟩
   refine (natDegree_mul_le).trans ?_
   rw [natDegree_C,zero_add]
   refine (natDegree_prod_le _ _).trans ?_
   have hsum : ∑ j ∈ (range (m+1)).erase k,(X+C (j:ℚ)).natDegree ≤
       ∑ _j ∈ (range (m+1)).erase k,1:=by
     apply sum_le_sum; intro j _
     exact (natDegree_add_le _ _).trans (by simp)
   refine hsum.trans ?_
   rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hk,card_range]
   omega
 have hdeg2:Q2.natDegree ≤ m:=by
   refine (natDegree_prod_le _ _).trans ?_
   have hsum : ∑ j ∈ Icc 1 m,(C (j:ℚ) - X).natDegree ≤ ∑ _j ∈ Icc 1 m,1:=by
     apply sum_le_sum; intro j _
     exact (natDegree_sub_le _ _).trans (by simp)
   refine hsum.trans ?_
   rw [sum_const,smul_eq_mul,mul_one,Nat.card_Icc]
   omega
 have heval : ∀ r ∈ range (m+1),Q1.eval (-(r:ℚ))=Q2.eval (-(r:ℚ)):=by
   intro r hr
   have hrm:r ≤ m:=Nat.lt_succ_iff.mp (mem_range.mp hr)
   have hQ1:Q1.eval (-(r:ℚ)) =
       ((-1:ℚ)^r*(m.choose r:ℚ)*((m+r).choose r:ℚ)) *
         ∏ j ∈ (range (m+1)).erase r,(-(r:ℚ)+(j:ℚ)):=by
     simp only [Q1,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X]
     rw [sum_eq_single r]
     · intro k hk hkr
       have hmem:r ∈ (range (m+1)).erase k:=mem_erase.mpr ⟨Ne.symm hkr,hr⟩
       have hzero : ∏ j ∈ (range (m+1)).erase k,(-(r:ℚ)+(j:ℚ))=0 :=
         prod_eq_zero hmem (by ring)
       rw [hzero,mul_zero]
     · intro h; exact absurd hr h
   have hprod1 : ∏ j ∈ (range (m+1)).erase r,(-(r:ℚ)+(j:ℚ)) =
       (-1:ℚ)^r*((r ! : ℚ)*((m - r)! : ℚ)):=by
     have hsplit:(range (m+1)).erase r=range r ∪ Icc (r+1) m:=by
       ext j; simp only [mem_erase,mem_range,mem_union,mem_Icc]; omega
     have hdisj:Disjoint (range r) (Icc (r+1) m):=by
       rw [disjoint_left]; intro j hj1 hj2
       rw [mem_range] at hj1; rw [mem_Icc] at hj2; omega
     rw [hsplit,prod_union hdisj]
     have hL : ∏ j ∈ range r,(-(r:ℚ)+(j:ℚ))=(-1:ℚ)^r*(r ! : ℚ):=by
       have h1 : ∏ j ∈ range r,(-(r:ℚ)+(j:ℚ)) =
           ∏ j ∈ range r,(-1:ℚ)*((r - j:ℕ):ℚ):=by
         apply prod_congr rfl; intro j hj
         rw [mem_range] at hj
         rw [Nat.cast_sub hj.le]; ring
       rw [h1,prod_mul_distrib,prod_const,card_range]
       congr 1
       have hbij : ∏ j ∈ range r,((r - j:ℕ):ℚ) = ∏ i ∈ Icc 1 r,(i:ℚ):=by
         refine prod_bij (fun j _=>r - j) ?_ ?_ ?_ ?_
         · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
         · intro a ha b hb h; rw [mem_range] at ha hb; omega
         · intro i hi; rw [mem_Icc] at hi; exact ⟨r - i,mem_range.mpr (by omega),by omega⟩
         · intro _ _; rfl
       rw [hbij]
       exact dX r
     have hR : ∏ j ∈ Icc (r+1) m,(-(r:ℚ)+(j:ℚ))=((m - r)! : ℚ):=by
       have hbij : ∏ j ∈ Icc (r+1) m,(-(r:ℚ)+(j:ℚ)) =
           ∏ i ∈ Icc 1 (m - r),(i:ℚ):=by
         refine prod_bij (fun j _=>j - r) ?_ ?_ ?_ ?_
         · intro j hj; rw [mem_Icc] at hj ⊢; omega
         · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
         · intro i hi; rw [mem_Icc] at hi
           exact ⟨r+i,mem_Icc.mpr (by omega),by omega⟩
         · intro j hj; rw [mem_Icc] at hj
           rw [Nat.cast_sub (by omega:r ≤ j)]; ring
       rw [hbij]
       exact dX (m - r)
     rw [hL,hR]; ring
   have hQ2:Q2.eval (-(r:ℚ))=((m+r)! : ℚ) / (r ! : ℚ):=by
     simp only [Q2,eval_prod,eval_sub,eval_C,eval_X]
     have hbij : ∏ j ∈ Icc 1 m,((j:ℚ) - -(r:ℚ)) =
         ∏ i ∈ Icc (r+1) (m+r),(i:ℚ):=by
       refine prod_bij (fun j _=>j+r) ?_ ?_ ?_ ?_
       · intro j hj; rw [mem_Icc] at hj ⊢; omega
       · intro a _ b _ h; omega
       · intro i hi; rw [mem_Icc] at hi
         exact ⟨i - r,mem_Icc.mpr (by omega),by omega⟩
       · intro j _; push_cast; ring
     rw [hbij]
     have hsplit:Icc 1 (m+r)=Icc 1 r ∪ Icc (r+1) (m+r):=by
       ext i; simp only [mem_Icc,mem_union]; omega
     have hdisj:Disjoint (Icc 1 r) (Icc (r+1) (m+r)):=by
       rw [disjoint_left]; intro i h1 h2; rw [mem_Icc] at h1 h2; omega
     have hfac:((m+r)! : ℚ)=(r ! : ℚ) * ∏ i ∈ Icc (r+1) (m+r),(i:ℚ):=by
       have h1:(∏ i ∈ Icc 1 (m+r),(i:ℚ))=((m+r)! : ℚ):=dX (m+r)
       have h2:(∏ i ∈ Icc 1 r,(i:ℚ))=(r ! : ℚ):=dX r
       rw [← h1,hsplit,prod_union hdisj,h2]
     have hr0:(r ! : ℚ) ≠ 0:=by positivity
     rw [hfac,mul_div_cancel_left₀ _ hr0]
   rw [hQ1,hprod1,hQ2]
   have hc1:(m.choose r:ℚ)*(r ! : ℚ)*((m - r)! : ℚ)=(m ! : ℚ):=by
     exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
   have hc2:((m+r).choose r:ℚ)*(r ! : ℚ)*(m ! : ℚ)=((m+r)! : ℚ):=by
     have:=Nat.choose_mul_factorial_mul_factorial (by omega:r ≤ m+r)
     rw [Nat.add_sub_cancel] at this
     exact_mod_cast this
   have hr0:(r ! : ℚ) ≠ 0:=by positivity
   have hsign:(-1:ℚ)^r*(-1:ℚ)^r=1:=by
     rw [← mul_pow]; norm_num
   rw [eq_div_iff hr0]
   calc (-1:ℚ)^r*(m.choose r:ℚ)*((m+r).choose r:ℚ) *
         ((-1:ℚ)^r*((r ! : ℚ)*((m - r)! : ℚ)))*(r ! : ℚ)
       = ((-1:ℚ)^r*(-1:ℚ)^r) *
         (((m.choose r:ℚ)*(r ! : ℚ)*((m - r)! : ℚ)) *
           (((m+r).choose r:ℚ)*(r ! : ℚ))):=by ring
     _=1*((m ! : ℚ)*(((m+r).choose r:ℚ)*(r ! : ℚ))):=by rw [hsign,hc1]
     _=((m+r).choose r:ℚ)*(r ! : ℚ)*(m ! : ℚ):=by ring
     _=((m+r)! : ℚ):=hc2
 have hpoly:Q1=Q2:=by
   by_contra hne
   have hsub:Q1 - Q2 ≠ 0:=sub_ne_zero.mpr hne
   have hdeg:(Q1 - Q2).natDegree ≤ m:=(natDegree_sub_le Q1 Q2).trans (max_le hdeg1 hdeg2)
   let S:Finset ℚ:=(range (m+1)).image (fun r:ℕ=> -(r:ℚ))
   have hScard:S.card=m+1:=by
     rw [card_image_of_injective _ (fun a b h=>by
       have:(a:ℚ)=(b:ℚ):=neg_inj.mp h
       exact Nat.cast_injective this),card_range]
   have hroots : ∀ z ∈ S,z ∈ (Q1 - Q2).roots:=by
     intro z hz
     rw [mem_roots hsub]
     obtain ⟨r,hr,rfl⟩:=mem_image.mp hz
     simp [heval r hr]
   have hle:S.card ≤ (Q1 - Q2).roots.card:=by
     calc S.card=S.val.card:=rfl
       _ ≤ (Q1 - Q2).roots.card:=Multiset.card_le_card
           ((Multiset.le_iff_subset S.nodup).mpr fun z hz=>hroots z hz)
   have hbd:=Polynomial.card_roots' (Q1 - Q2)
   omega
 have hx_eval:=congrArg (Polynomial.eval x) hpoly
 have hQ2x:Q2.eval x = ∏ j ∈ Icc 1 m,((j:ℚ) - x):=by
   simp [Q2,Polynomial.eval_prod]
 rw [hQ2x] at hx_eval
 rw [← hx_eval]
 simp only [Q1,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
   Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,sum_mul]
 apply sum_congr rfl
 intro k hk
 have hkm:k ≤ m:=Nat.lt_succ_iff.mp (mem_range.mp hk)
 have hxk:x+(k:ℚ) ≠ 0:=hx k hkm
 rw [← mul_prod_erase (range (m+1)) (fun j=>x+(j:ℚ)) hk]
 field_simp [hxk]
lemma partial_fraction_third (m:ℕ) :
   (∑ k ∈ range (m+1),
       (-1:ℚ)^k*(m.choose k:ℚ)*((m+k).choose k:ℚ) / (3*(k:ℚ)+1)) *
     (∏ j ∈ Icc 1 m,(3*(j:ℚ)+1)) =
   ∏ j ∈ Icc 1 m,(3*(j:ℚ) - 1):=by
 have h:=partial_fraction_rat m (1 / 3:ℚ) (fun k _=>by positivity)
 have hsum : ∑ k ∈ range (m+1),
     (-1:ℚ)^k*(m.choose k:ℚ)*((m+k).choose k:ℚ) / (1 / 3+(k:ℚ)) =
     3 * ∑ k ∈ range (m+1),
       (-1:ℚ)^k*(m.choose k:ℚ)*((m+k).choose k:ℚ) / (3*(k:ℚ)+1):=by
   rw [mul_sum]
   apply sum_congr rfl; intro k _
   have hd1:(3*(k:ℚ)+1) ≠ 0:=by positivity
   have hd2:(1 / 3+(k:ℚ)) ≠ 0:=by positivity
   field_simp [hd1,hd2]
   ring
 have hprod1 : ∏ j ∈ range (m+1),((1 / 3:ℚ)+(j:ℚ)) =
     (1 / 3:ℚ)*((1 / 3:ℚ)^m * ∏ j ∈ Icc 1 m,(3*(j:ℚ)+1)):=by
   have hsplit:range (m+1)=insert 0 (Icc 1 m):=by
     ext j; simp only [mem_range,mem_insert,mem_Icc]; omega
   rw [hsplit,prod_insert (by simp)]
   simp only [Nat.cast_zero,add_zero]
   congr 1
   have h1 : ∏ j ∈ Icc 1 m,((1 / 3:ℚ)+(j:ℚ)) =
       ∏ j ∈ Icc 1 m,(1 / 3:ℚ)*(3*(j:ℚ)+1):=by
     apply prod_congr rfl; intro j _; ring
   rw [h1,prod_mul_distrib,prod_const,Nat.card_Icc,Nat.add_sub_cancel]
 have hprod2 : ∏ j ∈ Icc 1 m,((j:ℚ) - (1 / 3:ℚ)) =
     (1 / 3:ℚ)^m * ∏ j ∈ Icc 1 m,(3*(j:ℚ) - 1):=by
   have h1 : ∏ j ∈ Icc 1 m,((j:ℚ) - (1 / 3:ℚ)) =
       ∏ j ∈ Icc 1 m,(1 / 3:ℚ)*(3*(j:ℚ) - 1):=by
     apply prod_congr rfl; intro j _; ring
   rw [h1,prod_mul_distrib,prod_const,Nat.card_Icc,Nat.add_sub_cancel]
 rw [hsum,hprod1,hprod2] at h
 have hpos:(1 / 3:ℚ)^m ≠ 0:=by positivity
 have h3:(3:ℚ)*(1 / 3:ℚ)=1:=by norm_num
 have h' : (1 / 3:ℚ)^m *
     ((∑ k ∈ range (m+1),
         (-1:ℚ)^k*(m.choose k:ℚ)*((m+k).choose k:ℚ) / (3*(k:ℚ)+1)) *
       ∏ j ∈ Icc 1 m,(3*(j:ℚ)+1)) =
     (1 / 3:ℚ)^m * ∏ j ∈ Icc 1 m,(3*(j:ℚ) - 1):=by
   linarith
 exact mul_left_cancel₀ hpos h'
lemma hockey_stick_Ico (p k:ℕ) (hk:2*k < p) :
   ∑ n ∈ Ico (2*k) p,(n+k).choose (3*k)=(p+k).choose (3*k+1):=by
 have h1 : ∑ n ∈ Ico (2*k) p,(n+k).choose (3*k) =
     ∑ i ∈ range (p - 2*k),(i+3*k).choose (3*k):=by
   refine sum_bij (fun n _=>n - 2*k) ?_ ?_ ?_ ?_
   · intro n hn; rw [mem_Ico] at hn; rw [mem_range]; omega
   · intro a ha b hb h; rw [mem_Ico] at ha hb; omega
   · intro i hi; rw [mem_range] at hi; exact ⟨i+2*k,mem_Ico.mpr (by omega),by omega⟩
   · intro n hn; rw [mem_Ico] at hn; congr 1; omega
 rw [h1]
 have h2 : ∀ t:ℕ,∑ i ∈ range t,(i+3*k).choose (3*k)=(t+3*k).choose (3*k+1):=by
   intro t
   induction t with
   | zero=>simp [Nat.choose_eq_zero_of_lt (by omega:3*k < 3*k+1)]
   | succ t ih =>
     rw [sum_range_succ,ih,show t+1+3*k=(t+3*k)+1 by omega,
       Nat.choose_succ_succ,add_comm]
 rw [h2 (p - 2*k),show p - 2*k+3*k=p+k by omega]
lemma choose_3k_mul_pk (p k:ℕ) (hk:2*k < p) :
   (3*k+1)*(3*k).choose k*(p+k).choose (3*k+1) =
     p*(p+k).choose k*(p - 1).choose (2*k):=by
 have h1:=Nat.choose_mul_factorial_mul_factorial (by omega:k ≤ 3*k)
 have h2:=Nat.choose_mul_factorial_mul_factorial (by omega:3*k+1 ≤ p+k)
 have h3:=Nat.choose_mul_factorial_mul_factorial (by omega:k ≤ p+k)
 have h4:=Nat.choose_mul_factorial_mul_factorial (by omega:2*k ≤ p - 1)
 have hf1:(3*k+1)! = (3*k+1)*(3*k)!:=Nat.factorial_succ (3*k)
 have hf2:p ! = p*(p - 1)!:=by
   rw [show p=(p - 1)+1 by omega,Nat.factorial_succ]; simp
 have hsub1:3*k - k=2*k:=by omega
 have hsub2:p+k - (3*k+1)=p - 1 - 2*k:=by omega
 have hsub3:p+k - k=p:=by omega
 rw [hsub1] at h1
 rw [hf1,hsub2] at h2
 rw [hsub3,hf2] at h3
 have hmul:(3*k+1)*(3*k).choose k*(p+k).choose (3*k+1) *
     (k ! * (2*k)! * (p - 1 - 2*k)! * (3*k)!) =
     p*(p+k).choose k*(p - 1).choose (2*k) *
     (k ! * (2*k)! * (p - 1 - 2*k)! * (3*k)!):=by
   calc _=((3*k).choose k*k ! * (2*k)!) *
           ((p+k).choose (3*k+1)*((3*k+1)*(3*k)!)*(p - 1 - 2*k)!):=by ring
     _=(3*k)! * (p+k)!:=by rw [h1,h2]
     _=(3*k)! * ((p+k).choose k*k ! * (p*(p - 1)!)):=by rw [h3]
     _=(3*k)! * ((p+k).choose k*k ! *
           (p*((p - 1).choose (2*k)*(2*k)! * (p - 1 - 2*k)!))):=by rw [h4]
     _=_:=by ring
 exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
lemma cH {p:ℕ} (hp:p.Prime) {n:ℕ} (hnd : ¬ p ∣ n) :
   IsUnit (n:Zm (p^2)):=by
 have hcop:Nat.Coprime n (p^2) :=
   (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right 2
 exact (ZMod.isUnit_iff_coprime n (p^2)).mpr hcop
lemma ep {p:ℕ} (hp:p.Prime) {k:ℕ} (hk:k < p) :
   IsUnit ((k ! : ℕ):Zm (p^2)) :=
 cH hp (fun h=>by
   have:=hp.dvd_factorial.mp h; omega)
lemma jE {p:ℕ} (hp:p.Prime) (hp3:3 < p)
   {a:ℤ} (ha:4*a ≡ 1 [ZMOD (p:ℤ)^2]) {k:ℕ} (hk:k ≤ (p - 1) / 2) :
   ((-1:Zm (p^2))^k*(((p - 1) / 2).choose k:Zm (p^2)) *
       ((((p - 1) / 2)+k).choose k:Zm (p^2))) =
     (((2*k).choose k:Zm (p^2))^2)*(a:Zm (p^2))^(2*k):=by
 set m:=(p - 1) / 2 with hm_def
 have h2m:2*m+1=p:=by
   have hodd:=hp.odd_of_ne_two (by omega)
   obtain ⟨t,ht⟩:=hodd
   omega
 have h4a:(4:Zm (p^2))*(a:Zm (p^2))=1:=by
   have h:=(ZMod.intCast_eq_intCast_iff _ _ (p^2)).mpr ha
   push_cast at h
   exact h
 have h16a2:(16:Zm (p^2))*((a:Zm (p^2))^2)=1:=by
   calc (16:Zm (p^2))*((a:Zm (p^2))^2)
       = ((4:Zm (p^2))*(a:Zm (p^2)))^2:=by ring
     _=1:=by rw [h4a,one_pow]
 have hfac_u:IsUnit (((k ! : ℕ):Zm (p^2))^2) :=
   (ep hp (by omega)).pow 2
 have h4_u:IsUnit ((4:Zm (p^2))^(2*k)):=by
   have h4:IsUnit (4:Zm (p^2)):=cH hp (by
     intro hd; have:=Nat.le_of_dvd (by decide:0 < 4) hd; omega)
   exact h4.pow (2*k)
 apply (hfac_u.mul h4_u).mul_right_cancel
 have hprod_id : ∀ j:ℕ,j ≤ m →
     ((m.choose j:ℤ)*(j ! : ℤ))*(((m+j).choose j:ℤ)*(j ! : ℤ)) *
       ((-1:ℤ)^j*(4:ℤ)^j) =
     ∏ i ∈ range j,((2*(i:ℤ)+1)^2 - (p:ℤ)^2):=by
   intro j hj
   induction j with
   | zero=>simp
   | succ j ih =>
     have h1:(m.choose (j+1):ℤ)*((j+1)! : ℤ) =
         ((m:ℤ) - (j:ℤ))*((m.choose j:ℤ)*(j ! : ℤ)):=by
       have hnat:=Nat.choose_succ_right_eq m j
       have hsub:((m - j:ℕ):ℤ)=(m:ℤ) - (j:ℤ):=Nat.cast_sub (by omega)
       have hq:(m.choose (j+1):ℤ)*((j+1:ℕ):ℤ) =
           (m.choose j:ℤ)*((m:ℤ) - (j:ℤ)):=by
         rw [← hsub]; exact_mod_cast hnat
       rw [Nat.factorial_succ,Nat.cast_mul]
       calc (m.choose (j+1):ℤ)*(((j+1:ℕ):ℤ)*(j ! : ℤ))
           = ((m.choose (j+1):ℤ)*((j+1:ℕ):ℤ))*(j ! : ℤ):=by ring
         _=(m.choose j:ℤ)*((m:ℤ) - (j:ℤ))*(j ! : ℤ):=by rw [hq]
         _=_:=by ring
     have h2:((m+(j+1)).choose (j+1):ℤ)*((j+1)! : ℤ) =
         ((m:ℤ)+(j:ℤ)+1)*(((m+j).choose j:ℤ)*(j ! : ℤ)):=by
       have hnat:=Nat.add_one_mul_choose_eq (m+j) j
       have hq:(((m+j+1:ℕ):ℤ))*((m+j).choose j:ℤ) =
           ((m+j+1).choose (j+1):ℤ)*((j+1:ℕ):ℤ):=by
         exact_mod_cast hnat
       rw [Nat.factorial_succ,Nat.cast_mul,show m+(j+1)=m+j+1 by omega]
       calc ((m+j+1).choose (j+1):ℤ)*(((j+1:ℕ):ℤ)*(j ! : ℤ))
           = (((m+j+1).choose (j+1):ℤ)*((j+1:ℕ):ℤ))*(j ! : ℤ):=by ring
         _=(((m+j+1:ℕ):ℤ)*((m+j).choose j:ℤ))*(j ! : ℤ):=by rw [← hq]
         _=_:=by push_cast; ring
     rw [prod_range_succ,← ih (by omega),h1,h2,pow_succ,pow_succ]
     have hpz:(p:ℤ)=2*(m:ℤ)+1:=by exact_mod_cast h2m.symm
     rw [hpz]; ring
 have hodd_prod : ∀ j:ℕ,((2*j).choose j:ℤ)*(j ! : ℤ) =
     (2:ℤ)^j * ∏ i ∈ range j,(2*(i:ℤ)+1):=by
   intro j
   induction j with
   | zero=>simp
   | succ j ih =>
     have hnat:(2*(j+1)).choose (j+1)*(j+1)=2*(2*j+1)*(2*j).choose j:=by
       have h1:(2*(j+1)).choose (j+1)*(j+1) =
           (2*j+2)*(2*j+1).choose j:=by
         have:=Nat.add_one_mul_choose_eq (2*j+1) j
         rw [show 2*j+1+1=2*(j+1) by omega] at this; linarith
       have h2:(2*j+1).choose j*(j+1)=(2*j+1)*(2*j).choose j:=by
         have hsym:(2*j+1).choose (j+1)=(2*j+1).choose j:=by
           rw [← Nat.choose_symm (by omega:j ≤ 2*j+1)]; congr 1; omega
         have:=Nat.add_one_mul_choose_eq (2*j) j
         rw [hsym] at this; linarith
       have:=congrArg (· * (j+1)) h1
       have hmul:(2*j+2)*(2*j+1).choose j*(j+1) =
           (2*j+2)*((2*j+1).choose j*(j+1)):=by ring
       rw [hmul,h2] at this
       exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) (by linarith)
     have hz:((2*(j+1)).choose (j+1):ℤ)*((j+1:ℕ):ℤ) =
         2*(2*(j:ℤ)+1)*((2*j).choose j:ℤ):=by exact_mod_cast hnat
     rw [Nat.factorial_succ,Nat.cast_mul,prod_range_succ,pow_succ]
     calc ((2*(j+1)).choose (j+1):ℤ)*(((j+1:ℕ):ℤ)*(j ! : ℤ))
         = (((2*(j+1)).choose (j+1):ℤ)*((j+1:ℕ):ℤ))*(j ! : ℤ):=by ring
       _=2*(2*(j:ℤ)+1)*(((2*j).choose j:ℤ)*(j ! : ℤ)):=by rw [hz]; ring
       _=2*(2*(j:ℤ)+1)*((2:ℤ)^j * ∏ i ∈ range j,(2*(i:ℤ)+1)):=by rw [ih]
       _=_:=by ring
 have h1:=congrArg (Int.cast (R:=Zm (p^2))) (hprod_id k hk)
 have h2:=congrArg (Int.cast (R:=Zm (p^2))) (hodd_prod k)
 push_cast at h1 h2
 have hp2_zero:((p:Zm (p^2))^2)=0:=fm p
 have hprod_eq : ∏ i ∈ range k,((2*(i:Zm (p^2))+1)^2 - (p:Zm (p^2))^2) =
     (∏ i ∈ range k,(2*(i:Zm (p^2))+1))^2:=by
   rw [hp2_zero]
   simp only [sub_zero,prod_pow]
 rw [hprod_eq] at h1
 have h4a_pow:(a:Zm (p^2))^(2*k)*(4:Zm (p^2))^(2*k)=1:=by
   rw [← mul_pow,mul_comm,h4a,one_pow]
 have h4_eq:(4:Zm (p^2))^(2*k)=(4:Zm (p^2))^k*((2:Zm (p^2))^k)^2:=by
   rw [← pow_mul,show (2:Zm (p^2))^(k*2)=((2:Zm (p^2))^2)^k by
     rw [← pow_mul,mul_comm]]
   norm_num
   rw [← pow_add,two_mul]
 calc ((-1:Zm (p^2))^k*(m.choose k:Zm (p^2))*((m+k).choose k:Zm (p^2))) *
       (((k ! : ℕ):Zm (p^2))^2*(4:Zm (p^2))^(2*k))
     = (((m.choose k:Zm (p^2))*(k ! : Zm (p^2))) *
         (((m+k).choose k:Zm (p^2))*(k ! : Zm (p^2))) *
         ((-1:Zm (p^2))^k*(4:Zm (p^2))^k)) *
         ((2:Zm (p^2))^k)^2:=by rw [h4_eq]; ring
   _=(∏ i ∈ range k,(2*(i:Zm (p^2))+1))^2*((2:Zm (p^2))^k)^2:=by
       rw [h1]
   _=((2:Zm (p^2))^k * ∏ i ∈ range k,(2*(i:Zm (p^2))+1))^2:=by ring
   _=(((2*k).choose k:Zm (p^2))*(k ! : Zm (p^2)))^2:=by rw [← h2]
   _=(((2*k).choose k:Zm (p^2))^2*((k ! : ℕ):Zm (p^2))^2) *
         ((a:Zm (p^2))^(2*k)*(4:Zm (p^2))^(2*k)):=by
       rw [h4a_pow,mul_one]; ring
   _=(((2*k).choose k:Zm (p^2))^2*(a:Zm (p^2))^(2*k)) *
         (((k ! : ℕ):Zm (p^2))^2*(4:Zm (p^2))^(2*k)):=by ring
lemma gj {p k:ℕ} (hp:p.Prime) (h2k:2*k < p) :
   (((p+k).choose k:Zm p)*((p - 1).choose (2*k):Zm p))=1:=by
 haveI:Fact p.Prime:=⟨hp⟩
 have h1:((p+k).choose k:Zm p)=1:=by
   have h:=(ZMod.intCast_eq_intCast_iff _ _ p).mpr
     (Choose.choose_modEq_choose_mod_mul_choose_div (n:=1*p+k) (k:=0*p+k) (p:=p))
   have hkp:k < p:=by omega
   rw [one_mul,zero_mul,zero_add] at h
   have hd1:(p+k) / p=1:=by
     rw [Nat.add_comm,Nat.add_div_right _ hp.pos,Nat.div_eq_of_lt hkp]
   have hm1:(p+k) % p=k:=by
     rw [Nat.add_mod_left,Nat.mod_eq_of_lt hkp]
   rw [hm1,hd1,Nat.mod_eq_of_lt hkp,Nat.div_eq_of_lt hkp] at h
   push_cast at h
   simpa using h
 have h2:((p - 1).choose (2*k):Zm p)=1:=by
   have hfac:(((2*k)! : ℕ):Zm p) ≠ 0:=by
     rw [Ne,ZMod.natCast_eq_zero_iff]
     intro hd; have:=hp.dvd_factorial.mp hd; omega
   apply mul_right_cancel₀ hfac
   have hprod : ∀ j:ℕ,j < p → ((p - 1).choose j:Zm p)*((j ! : ℕ):Zm p) =
       (-1:Zm p)^j*((j ! : ℕ):Zm p):=by
     intro j hj
     induction j with
     | zero=>simp
     | succ j ih =>
       have hnat:=Nat.choose_succ_right_eq (p - 1) j
       have hq:((p - 1).choose (j+1):Zm p)*((j+1:ℕ):Zm p) =
           ((p - 1).choose j:Zm p)*((p - 1 - j:ℕ):Zm p):=by
         have:=congrArg (Nat.cast (R:=Zm p)) hnat
         simpa only [Nat.cast_mul] using this
       have hsub:((p - 1 - j:ℕ):Zm p) = -((j+1:ℕ):Zm p):=by
         have hsum:(p - 1 - j)+(j+1)=p:=by omega
         have hz:((p - 1 - j:ℕ):Zm p)+((j+1:ℕ):Zm p)=0:=by
           rw [← Nat.cast_add,hsum]; exact ZMod.natCast_self p
         linear_combination hz
       rw [Nat.factorial_succ,Nat.cast_mul,← mul_assoc,hq,hsub]
       calc ((p - 1).choose j:Zm p) * -((j+1:ℕ):Zm p)*((j ! : ℕ):Zm p)
           = -((j+1:ℕ):Zm p)*(((p - 1).choose j:Zm p)*((j ! : ℕ):Zm p)):=by ring
         _ = -((j+1:ℕ):Zm p)*((-1:Zm p)^j*((j ! : ℕ):Zm p)):=by
             rw [ih (by omega)]
         _=(-1:Zm p)^(j+1)*(((j+1:ℕ):Zm p)*((j ! : ℕ):Zm p)):=by
             rw [pow_succ]; ring
   have:=hprod (2*k) h2k
   have hsign:(-1:Zm p)^(2*k)=1:=by rw [pow_mul]; norm_num
   rw [hsign,one_mul] at this
   simpa using this
 rw [h1,h2,mul_one]
lemma choose_p_add_mul_p_sub_even_mod_sq {p k:ℕ} (hp:p.Prime)
   (heven:Even k) (h3k:3*k+1=p) :
   (((p+k).choose k:Zm (p^2))*((p - 1).choose (2*k):Zm (p^2)))=1:=by
 have hsym:(p - 1).choose (2*k)=(p - 1).choose k:=by
   rw [← Nat.choose_symm (by omega:k ≤ p - 1)]
   congr 1; omega
 rw [hsym]
 have hu:IsUnit (((k ! : ℕ):Zm (p^2))^2) :=
   (ep hp (by omega)).pow 2
 apply hu.mul_right_cancel
 have hprod : ∀ j:ℕ,j < p →
     (((p+j).choose j:ℤ)*(j ! : ℤ))*(((p - 1).choose j:ℤ)*(j ! : ℤ)) =
       ∏ i ∈ Icc 1 j,((p:ℤ)^2 - (i:ℤ)^2):=by
   intro j hj
   induction j with
   | zero=>simp
   | succ j ih =>
     have h1:((p+(j+1)).choose (j+1):ℤ)*((j+1)! : ℤ) =
         ((p:ℤ)+((j:ℤ)+1))*(((p+j).choose j:ℤ)*(j ! : ℤ)):=by
       have hnat:=Nat.add_one_mul_choose_eq (p+j) j
       have hq:((p+j+1:ℕ):ℤ)*((p+j).choose j:ℤ) =
           ((p+j+1).choose (j+1):ℤ)*((j+1:ℕ):ℤ):=by exact_mod_cast hnat
       rw [Nat.factorial_succ,Nat.cast_mul,show p+(j+1)=p+j+1 by omega]
       calc ((p+j+1).choose (j+1):ℤ)*(((j+1:ℕ):ℤ)*(j ! : ℤ))
           = (((p+j+1).choose (j+1):ℤ)*((j+1:ℕ):ℤ))*(j ! : ℤ):=by ring
         _=(((p+j+1:ℕ):ℤ)*((p+j).choose j:ℤ))*(j ! : ℤ):=by rw [← hq]
         _=_:=by push_cast; ring
     have h2:((p - 1).choose (j+1):ℤ)*((j+1)! : ℤ) =
         ((p:ℤ) - ((j:ℤ)+1))*(((p - 1).choose j:ℤ)*(j ! : ℤ)):=by
       have hnat:=Nat.choose_succ_right_eq (p - 1) j
       have hsub:((p - 1 - j:ℕ):ℤ)=(p:ℤ) - ((j:ℤ)+1):=by
         have:=Nat.cast_sub (R:=ℤ) (by omega:j+1 ≤ p)
         rw [show p - 1 - j=p - (j+1) by omega,this]; push_cast; ring
       have hq:((p - 1).choose (j+1):ℤ)*((j+1:ℕ):ℤ) =
           ((p - 1).choose j:ℤ)*((p:ℤ) - ((j:ℤ)+1)):=by
         rw [← hsub]; exact_mod_cast hnat
       rw [Nat.factorial_succ,Nat.cast_mul]
       calc ((p - 1).choose (j+1):ℤ)*(((j+1:ℕ):ℤ)*(j ! : ℤ))
           = (((p - 1).choose (j+1):ℤ)*((j+1:ℕ):ℤ))*(j ! : ℤ):=by ring
         _=(((p - 1).choose j:ℤ)*((p:ℤ) - ((j:ℤ)+1)))*(j ! : ℤ):=by rw [hq]
         _=_:=by ring
     have hIcc:Icc 1 (j+1)=insert (j+1) (Icc 1 j):=by
       ext i; simp only [mem_Icc,mem_insert]; omega
     rw [hIcc,prod_insert (by simp),← ih (by omega),h1,h2]
     push_cast; ring
 have hc:=congrArg (Int.cast (R:=Zm (p^2))) (hprod k (by omega))
 push_cast at hc
 have hp2:((p:Zm (p^2))^2)=0:=fm p
 have hprod_eq : ∏ i ∈ Icc 1 k,((p:Zm (p^2))^2 - (i:Zm (p^2))^2) =
     (-1:Zm (p^2))^k*(((k ! : ℕ):Zm (p^2))^2):=by
   rw [hp2]
   have h1 : ∏ i ∈ Icc 1 k,(0 - (i:Zm (p^2))^2) =
       ∏ i ∈ Icc 1 k,(-1:Zm (p^2))*(i:Zm (p^2))^2:=by
     apply prod_congr rfl; intro i _; ring
   rw [h1,prod_mul_distrib,prod_const,Nat.card_Icc,Nat.add_sub_cancel,prod_pow]
   congr 1
   have hfac:=congrArg (Nat.cast (R:=Zm (p^2))) (prod_Icc_id k)
   push_cast at hfac
   rw [hfac]
 obtain ⟨t,rfl⟩:=heven
 have hsign:(-1:Zm (p^2))^(t+t)=1:=by
   rw [← two_mul,pow_mul]; norm_num
 rw [hprod_eq,hsign,one_mul] at hc
 calc (((p+(t+t)).choose (t+t):Zm (p^2)) *
         ((p - 1).choose (t+t):Zm (p^2)))*(((t+t)! : ℕ):Zm (p^2))^2
     = (((p+(t+t)).choose (t+t):Zm (p^2))*((t+t)! : Zm (p^2))) *
         (((p - 1).choose (t+t):Zm (p^2))*((t+t)! : Zm (p^2))):=by ring
   _=(((t+t)! : ℕ):Zm (p^2))^2:=hc
   _=1*(((t+t)! : ℕ):Zm (p^2))^2:=(one_mul _).symm
lemma p_mul_eq_of_mod_p {p:ℕ} [NeZero p] {x y:Zm (p^2)}
   (h:ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p) x =
        ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p) y) :
   (p:Zm (p^2))*x=(p:Zm (p^2))*y:=by
 have hdvd:(p:ℤ) ∣ (x.val:ℤ) - (y.val:ℤ):=by
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
   push_cast
   rw [sub_eq_zero]
   have hx:(x.val:Zm p)=ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p) x:=by
     have:=map_natCast (ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p)) x.val
     simpa [ZMod.natCast_zmod_val] using this.symm
   have hy:(y.val:Zm p)=ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p) y:=by
     have:=map_natCast (ZMod.castHom (dvd_pow_self p (by decide:2 ≠ 0)) (Zm p)) y.val
     simpa [ZMod.natCast_zmod_val] using this.symm
   rw [hx,hy,h]
 obtain ⟨c,hc⟩:=hdvd
 have hxy:(p:ℤ)*((x.val:ℤ) - (y.val:ℤ))=((p:ℤ)^2)*c:=by
   rw [hc]; ring
 have hz:(((p:ℤ)*((x.val:ℤ) - (y.val:ℤ)):ℤ):Zm (p^2))=0:=by
   rw [hxy]
   push_cast
   have hp2:((p:Zm (p^2))^2)=0:=fm p
   rw [hp2,zero_mul]
 push_cast at hz
 rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hz
 linear_combination hz
lemma sum_domb_reduce_mod_sq {p:ℕ} (hp:p.Prime) (hp3:3 < p)
   {a:ℤ} (ha:4*a ≡ 1 [ZMOD (p:ℤ)^2]) :
   let m:=(p - 1) / 2
   let S:Zm (p^2):= ∑ n ∈ range p,(domb n:Zm (p^2))*(a:Zm (p^2))^n
   (p % 3=2 → S=0):=by
 haveI:NeZero p:=⟨hp.ne_zero⟩
 intro m S
 have h2m:2*m+1=p:=by
   obtain ⟨t,ht⟩:=hp.odd_of_ne_two (by omega)
   omega
 have h4a:(4:Zm (p^2))*(a:Zm (p^2))=1:=by
   have h:=(ZMod.intCast_eq_intCast_iff _ _ (p^2)).mpr ha
   push_cast at h; exact h
 have hS_swap:S = ∑ k ∈ range (m+1),
     (((2*k).choose k:Zm (p^2))^2)*(a:Zm (p^2))^(2*k) *
       (((3*k).choose k:Zm (p^2))*((p+k).choose (3*k+1):Zm (p^2))):=by
   have hterm : ∀ n ∈ range p,
       (domb n:Zm (p^2))*(a:Zm (p^2))^n =
       ∑ k ∈ range (m+1),
         if 2*k ≤ n then
           (((2*k).choose k:Zm (p^2))^2)*(a:Zm (p^2))^(2*k) *
             (((3*k).choose k:Zm (p^2))*((n+k).choose (3*k):Zm (p^2)))
         else 0:=by
     intro n hn
     rw [mem_range] at hn
     rw [domb_eq_ctyz n]
     push_cast
     rw [sum_mul]
     have hsub:range (n / 2+1) ⊆ range (m+1):=range_mono (by omega)
     rw [← sum_filter]
     have hfilt:(range (m+1)).filter (fun k=>2*k ≤ n)=range (n / 2+1):=by
       ext k; simp only [mem_filter,mem_range]; omega
     rw [hfilt]
     apply sum_congr rfl
     intro k hk
     rw [mem_range] at hk
     have h2kn:2*k ≤ n:=by omega
     have hpow:(4:Zm (p^2))^(n - 2*k)*(a:Zm (p^2))^n =
         (a:Zm (p^2))^(2*k):=by
       have hn_eq:n=(n - 2*k)+2*k:=by omega
       calc (4:Zm (p^2))^(n - 2*k)*(a:Zm (p^2))^n
           = (4:Zm (p^2))^(n - 2*k)*((a:Zm (p^2))^(n - 2*k)*(a:Zm (p^2))^(2*k)):=by
             rw [← pow_add,← hn_eq]
         _=((4:Zm (p^2))*(a:Zm (p^2)))^(n - 2*k)*(a:Zm (p^2))^(2*k):=by
             rw [mul_pow]; ring
         _=(a:Zm (p^2))^(2*k):=by rw [h4a,one_pow,one_mul]
     calc (((2*k).choose k:Zm (p^2))^2*((3*k).choose k:Zm (p^2)) *
           ((n+k).choose (3*k):Zm (p^2))*(4:Zm (p^2))^(n - 2*k)) *
           (a:Zm (p^2))^n
         = (((2*k).choose k:Zm (p^2))^2*((3*k).choose k:Zm (p^2)) *
           ((n+k).choose (3*k):Zm (p^2))) *
           ((4:Zm (p^2))^(n - 2*k)*(a:Zm (p^2))^n):=by ring
       _=(((2*k).choose k:Zm (p^2))^2*((3*k).choose k:Zm (p^2)) *
           ((n+k).choose (3*k):Zm (p^2)))*(a:Zm (p^2))^(2*k):=by
           rw [hpow]
       _=_:=by ring
   calc S = ∑ n ∈ range p,∑ k ∈ range (m+1),
             if 2*k ≤ n then
              (((2*k).choose k:Zm (p^2))^2)*(a:Zm (p^2))^(2*k) *
               (((3*k).choose k:Zm (p^2))*((n+k).choose (3*k):Zm (p^2)))
             else 0:=sum_congr rfl hterm
     _ = ∑ k ∈ range (m+1),∑ n ∈ range p,
             if 2*k ≤ n then
              (((2*k).choose k:Zm (p^2))^2)*(a:Zm (p^2))^(2*k) *
               (((3*k).choose k:Zm (p^2))*((n+k).choose (3*k):Zm (p^2)))
             else 0:=sum_comm
     _ = ∑ k ∈ range (m+1),
           (((2*k).choose k:Zm (p^2))^2)*(a:Zm (p^2))^(2*k) *
             (((3*k).choose k:Zm (p^2))*((p+k).choose (3*k+1):Zm (p^2))):=by
         apply sum_congr rfl
         intro k hk
         rw [mem_range] at hk
         rw [← sum_filter]
         have hfilt:(range p).filter (fun n=>2*k ≤ n)=Ico (2*k) p:=by
           ext n; simp only [mem_filter,mem_range,mem_Ico]; omega
         rw [hfilt,← mul_sum,← mul_sum]
         have hh:=congrArg (Nat.cast (R:=Zm (p^2))) (hockey_stick_Ico p k (by omega))
         push_cast at hh
         rw [hh]
 have hpf_int : ∀ k ∈ range (m+1),
     ((-1:ℤ)^k*(m.choose k:ℤ)*((m+k).choose k:ℤ)) *
       (∏ j ∈ (Icc 1 m).erase k,(3*(j:ℤ)+1)) =
     ((-1:ℤ)^k*(m.choose k:ℤ)*((m+k).choose k:ℤ)) *
       (∏ j ∈ (Icc 1 m).erase k,(3*(j:ℤ)+1)):=fun _ _=>rfl
 have hpf_z :
     ∑ k ∈ range (m+1),
       ((-1:ℤ)^k*(m.choose k:ℤ)*((m+k).choose k:ℤ)) *
         (∏ j ∈ (Icc 1 m).erase k,(3*(j:ℤ)+1)) =
     ∏ j ∈ Icc 1 m,(3*(j:ℤ) - 1):=by
   apply Int.cast_injective (α:=ℚ)
   push_cast
   rw [← partial_fraction_third m,sum_mul]
   apply sum_congr rfl
   intro k hk
   rw [mem_range] at hk
   by_cases hk0:k=0
   · subst hk0
     have hnot:(0:ℕ) ∉ Icc 1 m:=by simp
     simp [erase_eq_of_notMem hnot]
   · have hkmem:k ∈ Icc 1 m:=mem_Icc.mpr (by omega)
     rw [← mul_prod_erase (Icc 1 m) (fun j=>3*(j:ℚ)+1) hkmem]
     have hd:(3*(k:ℚ)+1) ≠ 0:=by positivity
     field_simp [hd]
 have hpf_mod:=congrArg (Int.cast (R:=Zm (p^2))) hpf_z
 push_cast at hpf_mod
 intro hmod3
 have hndvd_3j1 : ∀ j ∈ Icc 1 m,¬ p ∣ (3*j+1):=by
   intro j hj hdvd
   rw [mem_Icc] at hj
   obtain ⟨q,hq⟩:=hdvd
   have hq1:q=1:=by nlinarith
   subst hq1; omega
 have hu_prod:IsUnit (∏ j ∈ Icc 1 m,(3*(j:Zm (p^2))+1)):=by
   refine IsUnit.prod_iff.mpr fun j hj=> ?_
   have:=cH hp (hndvd_3j1 j hj)
   simpa using this
 apply hu_prod.mul_right_cancel
 rw [zero_mul,hS_swap,sum_mul]
 have hterm_eq : ∀ k ∈ range (m+1),
     ((((2*k).choose k:Zm (p^2))^2)*(a:Zm (p^2))^(2*k) *
       (((3*k).choose k:Zm (p^2))*((p+k).choose (3*k+1):Zm (p^2)))) *
       (∏ j ∈ Icc 1 m,(3*(j:Zm (p^2))+1)) =
     (p:Zm (p^2)) *
       (((-1:Zm (p^2))^k*(m.choose k:Zm (p^2))*((m+k).choose k:Zm (p^2))) *
         (∏ j ∈ (Icc 1 m).erase k,(3*(j:Zm (p^2))+1))):=by
   intro k hk
   rw [mem_range] at hk
   have hleg:=jE hp hp3 ha (by omega:k ≤ m)
   rw [← hleg]
   have hid:=congrArg (Nat.cast (R:=Zm (p^2))) (choose_3k_mul_pk p k (by omega))
   push_cast at hid
   have hprod_k:(3*(k:Zm (p^2))+1) *
       (∏ j ∈ (Icc 1 m).erase k,(3*(j:Zm (p^2))+1)) =
       ∏ j ∈ Icc 1 m,(3*(j:Zm (p^2))+1):=by
     by_cases hk0:k=0
     · subst hk0; simp [erase_eq_of_notMem (by simp:(0:ℕ) ∉ Icc 1 m)]
     · exact mul_prod_erase (Icc 1 m) (fun j=>3*(j:Zm (p^2))+1)
         (mem_Icc.mpr (by omega))
   rw [← hprod_k]
   have hrearr :
       ((-1:Zm (p^2))^k*(m.choose k:Zm (p^2))*((m+k).choose k:Zm (p^2)) *
         (((3*k).choose k:Zm (p^2))*((p+k).choose (3*k+1):Zm (p^2)))) *
         ((3*(k:Zm (p^2))+1) * ∏ j ∈ (Icc 1 m).erase k,(3*(j:Zm (p^2))+1)) =
       (p:Zm (p^2)) *
         ((((p+k).choose k:Zm (p^2))*((p - 1).choose (2*k):Zm (p^2))) *
           ((-1:Zm (p^2))^k*(m.choose k:Zm (p^2))*((m+k).choose k:Zm (p^2)) *
             ∏ j ∈ (Icc 1 m).erase k,(3*(j:Zm (p^2))+1))):=by
     calc _=((-1:Zm (p^2))^k*(m.choose k:Zm (p^2))*((m+k).choose k:Zm (p^2)) *
             ∏ j ∈ (Icc 1 m).erase k,(3*(j:Zm (p^2))+1)) *
             ((3*(k:Zm (p^2))+1)*((3*k).choose k:Zm (p^2)) *
              ((p+k).choose (3*k+1):Zm (p^2))):=by ring
       _=((-1:Zm (p^2))^k*(m.choose k:Zm (p^2))*((m+k).choose k:Zm (p^2)) *
             ∏ j ∈ (Icc 1 m).erase k,(3*(j:Zm (p^2))+1)) *
             ((p:Zm (p^2))*((p+k).choose k:Zm (p^2)) *
              ((p - 1).choose (2*k):Zm (p^2))):=by rw [hid]
       _=_:=by ring
   rw [hrearr]
   apply p_mul_eq_of_mod_p
   simp only [map_mul,map_natCast,map_intCast]
   have h1:=gj hp (by omega:2*k < p)
   rw [← mul_assoc,h1,one_mul]
 rw [sum_congr rfl hterm_eq,← mul_sum,hpf_mod]
 have hj0_mem:(p+1) / 3 ∈ Icc 1 m:=mem_Icc.mpr (by omega)
 have hj0_eq:3*((p+1) / 3) - 1=p:=by omega
 rw [← mul_prod_erase (Icc 1 m) (fun j=>3*(j:Zm (p^2)) - 1) hj0_mem]
 have hfac_p:3*(((p+1) / 3:ℕ):Zm (p^2)) - 1=(p:Zm (p^2)):=by
   have hnat:3*((p+1) / 3)=p+1:=by omega
   have hq:3*(((p+1) / 3:ℕ):Zm (p^2))=(p:Zm (p^2))+1:=by
     have:=congrArg (Nat.cast (R:=Zm (p^2))) hnat
     simpa [Nat.cast_mul,Nat.cast_add] using this
   rw [hq]; ring
 rw [hfac_p,← mul_assoc]
 have hp2:(p:Zm (p^2))*(p:Zm (p^2))=0:=by
   rw [← sq]; exact fm p
 rw [hp2,zero_mul]
end OMA.P_mo_368072_R1_H1
end
section
namespace H2Glue
open Finset OMA.S_mo_368072
theorem representation_exists {p:ℕ} (hp:p.Prime) (hgt:3 < p) (hm:p % 3=1) :
   ∃ x y:ℤ,(p:ℤ)=x^2+3*y^2:=by
 letI:Fact p.Prime:=⟨hp⟩
 let u:=(p-1)/3
 have hs:p=3*u+1:=by dsimp [u]; omega
 by_cases t:(4:Zm p)^u=1
 · obtain ⟨r,hr,hne⟩:=bd.exists_root u hs
   let A:ℤ:=bd.count p u 1
   let B:ℤ:=bd.count p u r
   let C:ℤ:=bd.count p u (r^2)
   have norm:=df.color_norm hp hs r hr hne
   change A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ) at norm
   obtain ⟨_,_,s1,_⟩:=bd.dt hr hne
   have be:Even B:=by
     exact (Int.even_coe_nat _).mpr <| df.dM (u:=u) r
       (by simpa only [t,one_mul] using hne)
   have ce:Even C:=by
     exact (Int.even_coe_nat _).mpr <| df.dM (p:=p) (u:=u) (r^2)
       (by simpa only [t,one_mul] using s1)
   obtain ⟨b,hb⟩:=be.sub ce
   have hB:B=C+2*b:=by omega
   rw [hB] at norm
   have ha:(A-C-b)^2+3*b^2=(p:ℤ):=by linear_combination norm
   exact ⟨A-C-b,b,ha.symm⟩
 · let r:Zm p:=(4:Zm p)^u
   have fourNe:(4:Zm p) ≠ 0:=by
     intro eq
     have dvd:=(ZMod.natCast_eq_zero_iff 4 p).mp eq
     have div:p ∣ 2:=hp.dvd_of_dvd_pow (n:=2) (by simpa using dvd)
     have le:=Nat.le_of_dvd (by decide:0<2) div
     omega
   have cube:r^3=1:=by
     dsimp [r]
     rw [←pow_mul,show u*3=p-1 by omega,ZMod.pow_card_sub_one_eq_one fourNe]
   have hne:r ≠ 1:=by simpa [r] using t
   let A:ℤ:=bd.count p u 1
   let B:ℤ:=bd.count p u r
   let C:ℤ:=bd.count p u (r^2)
   have norm:=df.color_norm hp hs r cube hne
   change A^2+B^2+C^2-A*B-B*C-C*A=(p:ℤ) at norm
   obtain ⟨_,_,s1,_⟩:=bd.dt cube hne
   have ae:Even A:=by
     exact (Int.even_coe_nat _).mpr <| df.dM (u:=u) (1:Zm p)
       (by simpa only [mul_one] using t)
   have be:Even B:=by
     have hcond:(4:Zm p)^u*r ≠ 1:=by
       have hr2:(4:Zm p)^u*r=r^2:=by dsimp [r]; ring
       rw [hr2]
       exact s1
     exact (Int.even_coe_nat _).mpr <| df.dM (u:=u) r hcond
   obtain ⟨b,hb⟩:=ae.sub be
   have hA:A=B+2*b:=by omega
   have hnorm:C^2+A^2+B^2-C*A-A*B-B*C=(p:ℤ):=by linear_combination norm
   rw [hA] at hnorm
   have ha:(C-B-b)^2+3*b^2=(p:ℤ):=by linear_combination hnorm
   exact ⟨C-B-b,b,ha.symm⟩
theorem split_weighted_integer {p:ℕ} (hp:p.Prime) (hsplit:p % 3=1)
   {a:ℤ} (ha:4*a ≡ 1 [ZMOD (p:ℤ)^2]) (x y:ℤ)
   (hxy:(p:ℤ)=x^2+3*y^2) :
   (∑ k ∈ Finset.range p,domb k*a^k) ≡ 4*x^2-2*p [ZMOD (p:ℤ)^2]:=by
 let R:=Zm (p^2)
 have h4a:(4:R)*(a:R)=1:=by
   have h:=(ZMod.intCast_eq_intCast_iff _ _ (p^2)).mpr ha
   push_cast at h
   exact h
 have ainveq0:(4:R)⁻¹=(a:R) :=
   ZMod.inv_eq_of_mul_eq_one (p^2) 4 (a:R) h4a
 have ainveq:(a:R)=(4:R)⁻¹:=ainveq0.symm
 have hbridge:(∑ k ∈ Finset.range p,domb k*a^k) =
     ∑ k ∈ Finset.range p,aQ.domb k*a^k:=by
   apply Finset.sum_congr rfl
   intro k _
   rw [OMA.S_mo_368072.domb_eq k]
 have hzsum:((∑ k ∈ Finset.range p,domb k*a^k:ℤ):R) =
     ∑ k ∈ Finset.range p,(aQ.domb k:R)*((4:R)⁻¹)^k:=by
   rw [hbridge,Int.cast_sum]
   apply Finset.sum_congr rfl
   intro k _
   push_cast
   rw [ainveq]
 have hscalar:=split_scalar_inverse hp hsplit x y hxy
 have hz:((∑ k ∈ Finset.range p,domb k*a^k:ℤ):R) =
     ((4*x^2-2*p:ℤ):R):=by
   rw [hzsum]
   exact hscalar
 exact (ZMod.intCast_eq_intCast_iff _ _ (p^2)).mp hz
theorem inert_weighted_integer {p:ℕ} (hp:p.Prime) (hgt:3 < p)
   (hinert:p % 3=2) {a:ℤ} (ha:4*a ≡ 1 [ZMOD (p:ℤ)^2]) :
   (∑ k ∈ Finset.range p,domb k*a^k) ≡ 0 [ZMOD (p:ℤ)^2]:=by
 have hz:=(OMA.P_mo_368072_R1_H1.sum_domb_reduce_mod_sq hp hgt ha) hinert
 apply (ZMod.intCast_eq_intCast_iff _ _ (p^2)).mp
 push_cast
 simpa using hz
end H2Glue
end
theorem OMA.solution:OMA.R_mo_368072_R1.H2:=by
 intro p hp hgt a ha
 let S:ℤ:= ∑ k ∈ Finset.range p,OMA.S_mo_368072.domb k*a^k
 change (p:ℤ) ∣ (OMA.S_mo_368072.hankelDet p - jacobiSym (-1) p*S) / p
 have hcongr:jacobiSym (-1) p*S ≡ OMA.S_mo_368072.hankelDet p [ZMOD (p:ℤ)^2]:=by
   have hnot0:p % 3 ≠ 0:=by
     intro h0
     have hd:3 ∣ p:=Nat.dvd_of_mod_eq_zero h0
     have hc:=(Nat.dvd_prime hp).mp hd
     omega
   have hcases:p % 3=1 ∨ p % 3=2:=by
     have:=Nat.mod_lt p (by decide:0 < 3)
     omega
   rcases hcases with hsplit | hinert
   · obtain ⟨x,y,hxy⟩:=H2Glue.representation_exists hp hgt hsplit
     have hdet:=(parent_main p hp hgt).1 x y hxy
     have hsum:=H2Glue.split_weighted_integer hp hsplit ha x y hxy
     have hs:jacobiSym (-1) p*S ≡ jacobiSym (-1) p*(4*x^2-2*p) [ZMOD (p:ℤ)^2] :=
       hsum.mul_left (jacobiSym (-1) p)
     exact hs.trans hdet.symm
   · have hdet:=(parent_main p hp hgt).2 hinert
     have hsum:=H2Glue.inert_weighted_integer hp hgt hinert ha
     have hs:jacobiSym (-1) p*S ≡ 0 [ZMOD (p:ℤ)^2]:=by
       simpa using hsum.mul_left (jacobiSym (-1) p)
     exact hs.trans hdet.symm
 obtain ⟨q,hq⟩:=Int.modEq_iff_dvd.mp hcongr
 refine ⟨q,?_⟩
 have hp0:(p:ℤ) ≠ 0:=by exact_mod_cast hp.ne_zero
 have hdiv:(OMA.S_mo_368072.hankelDet p - jacobiSym (-1) p*S) / p=(p:ℤ)*q:=by
   rw [hq,pow_two,mul_assoc,Int.mul_ediv_cancel_left _ hp0]
 exact hdiv
