import OMAReductions.R_BealConjecture_beal_conjecture_R2_H1_R2
import Mathlib

namespace BealLayers.QuinticCubes

abbrev E := QuadraticAlgebra ℤ (-1) (-1)

theorem eis_norm (z : E) : z.norm=z.re^2-z.re*z.im+z.im^2 := by
  rw [QuadraticAlgebra.norm_def]; ring

theorem eis_norm_nonneg (z : E) : 0≤z.norm := by
  rw [eis_norm]; nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

theorem eis_norm_pos {z : E} (hz : z≠0) : 0<z.norm := by
  apply lt_of_le_of_ne (eis_norm_nonneg _)
  intro e
  rw [eis_norm] at e
  apply hz
  ext <;> simp <;> nlinarith [sq_nonneg (z.re-z.im),sq_nonneg z.re,sq_nonneg z.im]

private def normNat (z : E) := z.norm.natAbs
private theorem normNat_cast (z : E) : (normNat z:ℤ)=z.norm :=
  Int.natAbs_of_nonneg (eis_norm_nonneg _)
private theorem normNat_mul (x y : E) : normNat (x*y)=normNat x*normNat y := by
  simp [normNat,map_mul,Int.natAbs_mul]

private def quo (x y : E) : E :=
  ⟨round (((x*star y).re:ℚ)/y.norm),round (((x*star y).im:ℚ)/y.norm)⟩
private def rem (x y : E) := x-y*quo x y

private theorem round_bound (a b : ℤ) (hb : 0<b) :
    4*(a-b*round ((a:ℚ)/b))^2 ≤ b^2 := by
  let q := round ((a:ℚ)/b)
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  obtain ⟨lo,hi⟩ := abs_le.mp (abs_sub_round ((a:ℚ)/b))
  have hh := (div_le_iff₀ pos).mp (show (a:ℚ)/b ≤ q+1/2 by dsimp [q]; linarith)
  have hl := (le_div_iff₀ pos).mp (show (q:ℚ)-1/2 ≤ a/b by dsimp [q]; linarith)
  have sq := mul_nonneg (show (0:ℚ)≤b+2*(a-b*q) by linarith)
    (show (0:ℚ)≤b-2*(a-b*q) by linarith)
  change 4*(a-b*q)^2≤b^2
  exact_mod_cast (show (4:ℚ)*((a:ℚ)-b*q)^2≤b^2 by nlinarith)

private theorem rem_small (x y : E) (hy : y≠0) : normNat (rem x y)<normNat y := by
  have yp := eis_norm_pos hy
  let z := x*star y
  let r := z.re-y.norm*(quo x y).re
  let s := z.im-y.norm*(quo x y).im
  have rr : 4*r^2≤y.norm^2 := round_bound z.re y.norm yp
  have ss : 4*s^2≤y.norm^2 := round_bound z.im y.norm yp
  have rp : rem x y*star y=z-algebraMap ℤ E y.norm*quo x y := by
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [rem,z]; ring
  have np : (rem x y).norm*y.norm=r^2-r*s+s^2 := by
    rw [← QuadraticAlgebra.norm_star y, ←map_mul,rp,eis_norm]
    dsimp only [r,s]
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_eq]
  have strict : (rem x y).norm<y.norm := by
    by_contra! h
    have mul := mul_le_mul_of_nonneg_right h yp.le
    nlinarith [sq_nonneg (r+s),sq_pos_of_pos yp]
  exact_mod_cast (show (normNat (rem x y):ℤ)<normNat y by simpa [normNat_cast] using strict)

instance eisEuclideanDomain : EuclideanDomain E :=
  { (inferInstance : CommRing E), (inferInstance : Nontrivial E) with
    quotient := quo
    remainder := rem
    quotient_zero := by intro a; ext <;> simp [quo]
    quotient_mul_add_remainder_eq := by intro a b; dsimp [rem]; ring
    r := fun x y => normNat x < normNat y
    r_wellFounded := (measure normNat).wf
    remainder_lt := rem_small
    mul_left_not_lt := by
      intro x y hy
      change ¬ normNat (x*y)<normNat x
      rw [normNat_mul]
      apply not_lt_of_ge (Nat.le_mul_of_pos_right _ ?_)
      have h := eis_norm_pos hy
      exact_mod_cast (show (0:ℤ)<normNat y by rwa [normNat_cast]) }

theorem eis_unit_six (u : Eˣ) : (u:E)^6=1 := by
  let z : E := u
  have hn : IsUnit z.norm := u.isUnit.map QuadraticAlgebra.norm
  have e : z.norm=1 := by
    rcases Int.isUnit_iff.mp hn with h | h
    · exact h
    · have := eis_norm_nonneg z; omega
  have nn := eis_norm z
  have bz : -1≤z.im ∧ z.im≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*z.re-z.im)]
  have ar : -1≤z.re ∧ z.re≤1 := by
    constructor <;> by_contra! h <;> nlinarith [sq_nonneg (2*z.im-z.re)]
  change z^6=1
  generalize hz : z=zz at *
  obtain ⟨r,i⟩ := zz
  change (-1 ≤ i ∧ i ≤ 1) at bz
  change (-1 ≤ r ∧ r ≤ 1) at ar
  change _=r^2-r*i+i^2 at nn
  rw [e] at nn
  obtain ⟨r0,r1⟩ := ar
  obtain ⟨i0,i1⟩ := bz
  interval_cases r <;> interval_cases i <;> first | decide | norm_num at nn

theorem eis_fifth_root {A B : E} (cop : IsRelPrime A B) {v : E} (eq : A*B=v^5) :
    ∃ w : E, A=w^5 := by
  letI := UniqueFactorizationMonoid.toGCDMonoid E
  obtain ⟨w,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr cop) eq
  refine ⟨w*(e:E)^5,?_⟩
  have six := eis_unit_six e
  have p25 : (e:E)^25=e := by
    rw [show (25:ℕ)=6*4+1 by decide,pow_succ,pow_mul,six,one_pow,one_mul]
  rw [mul_pow,←pow_mul,show (5*5:ℕ)=25 by decide,p25]
  exact he.symm

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def quad (a d : ℕ) := 3*a^2+3*a*d+d^2

private theorem split_coprime {U V b : ℕ} (h : U.Coprime V) (eq : U*V=b^5) :
    ∃ u v : ℕ, U=u^5 ∧ V=v^5 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.gcd_eq_one) eq
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr h.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  exact ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (5:ℕ)≠0)).mp (by rw [mul_pow,←hu,←hv,eq])⟩

theorem split_cube_fifth {a b c : ℕ} (hb : 0<b) (hac : a.Coprime c) (eqn : a^3+b^5=c^3) :
    ∃ d u v : ℕ, 0<d ∧ 0<u ∧ 0<v ∧ c=a+d ∧ a.Coprime d ∧ u.Coprime v ∧
     ((¬3∣d ∧ d=u^5 ∧ quad a d=v^5 ∧ d.Coprime (quad a d) ∧ b=u*v) ∨
      (3∣d ∧ d=81*u^5 ∧ quad a d=3*v^5 ∧ ¬3∣v ∧ b=3*u*v)) := by
  have lt : a<c := by
    by_contra! he
    have le := Nat.pow_le_pow_left he 3
    have bp : 0<b^5 := by positivity
    omega
  let d := c-a
  have hd : 0<d := Nat.sub_pos_of_lt lt
  have ca : c=a+d := by dsimp [d]; omega
  have ad : a.Coprime d := by
    by_contra h
    obtain ⟨p,hp,pa,pd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,pa,ca ▸ dvd_add pa pd⟩) hac
  have Fpos : 0<quad a d := by dsimp [quad]; positivity
  have hfac : d*quad a d=b^5 := by dsimp [quad]; rw [ca] at eqn; nlinarith
  by_cases h : 3∣d
  · obtain ⟨j,hj⟩ := h
    let F := a^2+3*a*j+3*j^2
    have F3 : quad a d=3*F := by dsimp [F,quad]; rw [hj]; ring
    have no3a : ¬3∣a := fun e =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) e ⟨j,hj⟩) ad
    have no3F : ¬3∣F := by
      intro Fd
      have rem : 3∣3*a*j+3*j^2 := ⟨a*j+j^2,by ring⟩
      exact no3a (Nat.prime_three.dvd_of_dvd_pow
        ((Nat.dvd_add_left rem).mp (by simpa [F,add_assoc] using Fd)))
    have df : (3*d).Coprime F := by
      by_contra! n
      obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      rcases hp.dvd_mul.mp pd with p3 | pd
      · exact no3F (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pf)
      rw [hj] at pd
      rcases hp.dvd_mul.mp pd with p3 | pj
      · exact no3F (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pf)
      have rem : p ∣ 3*a*j+3*j^2 :=
        dvd_add (dvd_mul_of_dvd_right pj _) (dvd_mul_of_dvd_right (dvd_pow pj (by decide)) _)
      have pa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left rem).mp (by simpa [F,add_assoc] using pf))
      exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt pa (hj ▸ dvd_mul_of_dvd_right pj _)) ad
    have fac : (3*d)*F=b^5 := by rw [F3] at hfac; nlinarith only [hfac]
    obtain ⟨U,v,hU,hv,bv⟩ := split_coprime df fac
    have dU : 3 ∣ U := Nat.prime_three.dvd_of_dvd_pow
      (show 3 ∣ U^5 by rw [←hU]; exact dvd_mul_right _ _)
    obtain ⟨u,hu⟩ := dU
    rw [hu] at hU bv
    have dval : d=81*u^5 := by nlinarith only [hU]
    have uv : u.Coprime v := by
      by_contra hh
      obtain ⟨p,hp,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      exact ((Nat.Prime.not_coprime_iff_dvd).mpr ⟨p,hp,
          hU ▸ dvd_pow (dvd_mul_of_dvd_right pu 3) (by decide),
          hv ▸ dvd_pow pv (by decide)⟩) df
    exact ⟨d,u,v,hd,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
      ca,ad,uv,Or.inr ⟨⟨j,hj⟩,dval,F3.trans (by rw [hv]),fun e => no3F (hv ▸ dvd_pow e (by decide)),bv⟩⟩
  · have df : d.Coprime (quad a d) := by
      by_contra n
      obtain ⟨p,hp,pd,pf⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      have rem : p∣3*a*d+d^2 := dvd_add (dvd_mul_of_dvd_right pd _) (dvd_pow pd (by decide))
      have pa := (Nat.dvd_add_left rem).mp (by simpa [quad,add_assoc] using pf)
      rcases hp.dvd_mul.mp pa with p3|pa
      · exact h (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp p3) ▸ pd)
      · exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow pa) pd) ad
    obtain ⟨u,v,hu,hv,bv⟩ := split_coprime df hfac
    have uv : u.Coprime v := by
      by_contra n
      obtain ⟨p,hp,pu,pv⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hu ▸ dvd_pow pu (by decide),hv ▸ dvd_pow pv (by decide)⟩) df
    exact ⟨d,u,v,hd,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
      ca,ad,uv,Or.inl ⟨h,hu,hv,df,bv⟩⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def tr (z : E) : ℤ := 2*z.re-z.im

theorem trace_power_five (z : E) :
    tr (z^5)=(tr z)^5-5*(tr z)^3*z.norm+5*(tr z)*z.norm^2 := by
  simp only [tr,eis_norm,pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  ring

/-- The symmetric quotient of the Fermat quintic and its cubic twist. -/
theorem rational_quintic_quotient {t v u q : ℚ} (hu : u≠0) (hq : q≠0)
    (e : t^5-5*t^3*v+5*t*v^2=q*u^5) :
    t≠0 ∧ 5*((2*v-t^2)/t^2)^2=1+4*q*(u/t)^5 := by
  have tn : t≠0 := by rintro rfl; simp_all
  refine ⟨tn,?_⟩
  field_simp [tn]
  linear_combination 4*e

/-- Five-fold contact with a quadratic graph on y²=5+20q x⁵ forces qx⁵=1. -/
theorem quintic_five_contact {x q a b c : ℚ} (qx : q≠0) (xn : x≠0)
    (h4 : a^2=100*q*x) (h3 : 2*a*b= -200*q*x^2)
    (h2 : b^2+2*a*c=200*q*x^3) (h0 : c^2=5+20*q*x^5) : q*x^5=1 := by
  have an : a≠0 := by rintro rfl; simp_all
  have ba : b= -a*x := by
    apply mul_left_cancel₀ an
    linear_combination (1/2)*h3+x*h4
  rw [ba] at h2
  have ca : 2*c=a*x^2 := by
    apply mul_left_cancel₀ an
    linear_combination h2-2*x^2*h4
  have final := congrArg (fun y : ℚ => y^2) ca
  linear_combination -(1/20)*final+(1/5)*h0-(x^4/20)*h4

def eisen (a d : ℕ) : E := ⟨-(a:ℤ),-(2*(a:ℤ)+d)⟩

theorem eins (a d : ℕ) :
    eisen a d+star (eisen a d)=(d:E) ∧ (eisen a d).norm=(quad a d:ℕ) ∧
      tr (eisen a d)=(d:ℤ) := by
  constructor
  · ext <;> simp [eisen,QuadraticAlgebra.re_add,QuadraticAlgebra.re_star] <;> ring
  · constructor
    · simp [eis_norm,eisen,quad]; ring
    · simp [tr,eisen]

theorem unramified_quintic_trace {a d u v : ℕ} (cop : d.Coprime (quad a d))
    (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ z : E, z^5=eisen a d ∧ z.norm=(v:ℤ) ∧ tr (z^5)=(u:ℤ)^5 := by
  obtain ⟨st,norm,trace⟩ := eins a d
  let A := eisen a d
  have eq : A*star A=(v:E)^5 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [A]
    rw [norm,hf]
    push_cast
    rfl
  have hcop : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := st ▸ dvd_add g1 g2
    have num : g∣(quad a d:E) := by
      rw [hf]; push_cast
      exact eq ▸ dvd_mul_of_dvd_left g1 (star A)
    exact (cop.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,he⟩ := eis_fifth_root hcop eq
  have hn := congrArg QuadraticAlgebra.norm he
  have zn : z.norm=(v:ℤ) := by
    dsimp only [A] at hn
    rw [norm,hf,map_pow,Nat.cast_pow] at hn
    exact (show Odd 5 by decide : Odd 5).pow_injective hn.symm
  refine ⟨z,he.symm,zn,?_⟩
  rw [←he]
  exact trace.trans (by rw [hd,Nat.cast_pow])

theorem unramified_quintic_point {a d u v : ℕ} (ha : 0<a) (hu : 0<u)
    (cop : d.Coprime (quad a d)) (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ x y : ℚ, x≠0 ∧ x≠1 ∧ 5*y^2=1+4*x^5 := by
  obtain ⟨z,_,nv,tv⟩ := unramified_quintic_trace cop hd hf
  let t := tr z
  have id : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by
    rw [←tv,trace_power_five,nv]
  have e : (t:ℚ)^5-5*(t:ℚ)^3*v+5*(t:ℚ)*v^2=1*(u:ℚ)^5 := by
    rw [one_mul]; exact_mod_cast id
  have hp : (u:ℚ)≠0 := by exact_mod_cast hu.ne'
  obtain ⟨tn,p⟩ := rational_quintic_quotient hp one_ne_zero e
  refine ⟨(u:ℚ)/t,(2*(v:ℚ)-(t:ℚ)^2)/(t:ℚ)^2,div_ne_zero hp tn,?_,by simpa using p⟩
  intro h1
  have he := (div_eq_one_iff_eq tn).mp h1
  have tv : (t:ℤ)=(u:ℤ) := by exact_mod_cast he.symm
  rw [tv] at id
  have vp : 0<v := by
    by_contra! zo
    have ho : v=0 := by omega
    rw [ho] at hf
    simp [quad] at hf
    nlinarith [Nat.pow_pos ha (n:=2)]
  have relation : (5:ℤ)*u*v*(v-(u:ℤ)^2)=0 := by linear_combination id
  have vi : (v:ℤ)=(u:ℤ)^2 := sub_eq_zero.mp ((mul_eq_zero.mp relation).resolve_left (by positivity))
  have v_eq : v=u^2 := by exact_mod_cast vi
  rw [v_eq,←pow_mul] at hf
  dsimp [quad] at hf
  rw [hd] at hf
  nlinarith [Nat.pow_pos ha (n:=2)]

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem trace_in_ring (z : E) : algebraMap ℤ E (tr z)=z+star z := by
  change (⟨tr z,0⟩:E)=z+star z
  ext <;> simp [tr] <;> ring

theorem trace_norm_bound (z : E) : (tr z)^2 ≤ 4*z.norm := by
  rw [eis_norm]
  dsimp [tr]
  nlinarith [sq_nonneg z.im]

theorem trace_recurrence (z : E) (n : ℕ) :
    tr (z^(n+2))=tr z*tr (z^(n+1))-z.norm*tr (z^n) := by
  apply (QuadraticAlgebra.algebraMap_inj (R:=ℤ) (a:=-1) (b:=-1)).mp
  simp only [map_sub,map_mul,trace_in_ring,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    star_mul,star_pow,pow_succ]
  ring

/-- Trace expansion at the norm divisor through order one, uniformly in
the exponent, with an integral remainder divisible by the square of the norm. -/
theorem trace_second_order (z : E) (n : ℕ) : ∃ k : ℤ,
    tr (z^(n+2))=(tr z)^(n+2)-(n+2:ℤ)*(tr z)^n*z.norm+k*z.norm^2 := by
  let P (n : ℕ) := ∃ k : ℤ, tr (z^(n+2))=(tr z)^(n+2)-(n+2:ℤ)*(tr z)^n*z.norm+k*z.norm^2
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro m
  induction m with
  | zero =>
    have e0 : tr (1:E)=2 := rfl
    have e2 := trace_recurrence z 0
    have e3 := trace_recurrence z 1
    simp only [zero_add,pow_zero,pow_one,e0] at e2 e3
    constructor <;> refine ⟨0,?_⟩
    · change tr (z^2)=_
      norm_num at e2 ⊢
      linear_combination e2
    · change tr (z^3)=_
      norm_num at e3 ⊢
      linear_combination e3+(tr z)*e2
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    obtain ⟨k,hk⟩ := ih.1
    obtain ⟨j,hj⟩ := ih.2
    refine ⟨(tr z)*j-z.norm*k+(m+2:ℤ)*(tr z)^m,?_⟩
    have hrec :=  trace_recurrence z (m+2)
    change tr (z^(m+4))=_ at hrec ⊢
    change tr (z^(m+3))=_ at hj
    rw [hrec,hj,hk]
    push_cast
    simp only [pow_succ]; ring

theorem trace_mod_norm (z : E) {h : ℕ} (hh : 0<h) : z.norm ∣ tr (z^h)-(tr z)^h := by
  rcases h with _|(_|n)
  · omega
  · simp
  obtain ⟨k,eq⟩ := trace_second_order z n
  refine ⟨-(n+2:ℤ)*(tr z)^n+k*z.norm,?_⟩
  linear_combination eq

theorem eis_root_of_coprime_six {n : ℕ} (cop6 : n.Coprime 6)
    {A B v : E} (ab : IsRelPrime A B) (eq : A*B=v^n) : ∃ z : E, z^n=A := by
  letI := UniqueFactorizationMonoid.toGCDMonoid E
  obtain ⟨z,e,he⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr ab) eq
  have ep := Nat.ModEq.pow_totient cop6
  rw [show (6:ℕ).totient=2 by decide,sq] at ep
  have adjust : (e:E)^(n*n)=(e:E) := by
    simpa using pow_eq_pow_of_modEq ep (eis_unit_six e)
  exact ⟨z*(e:E)^n,by rw [mul_pow,←pow_mul,adjust,he]⟩

theorem unramified_power_trace {n a d u v : ℕ} (cop6 : n.Coprime 6)
    (hn : Odd n) (df : d.Coprime (quad a d)) (hd : d=u^n) (hf : quad a d=v^n) :
    ∃ z : E, z.norm=(v:ℤ) ∧ tr (z^n)=(u:ℤ)^n := by
  obtain ⟨st,norm,trace⟩ := eins a d
  let A := eisen a d
  have eq : A*star A=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    dsimp only [A]; rw [norm,hf]; push_cast; rfl
  have hcop : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := st ▸ dvd_add g1 g2
    have num : g∣(quad a d:E) := by
      rw [hf]; push_cast; exact eq ▸ dvd_mul_of_dvd_left g1 (star A)
    exact (df.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,he⟩ := eis_root_of_coprime_six cop6 hcop eq
  have zn : z.norm=(v:ℤ) := by
    have h := congrArg QuadraticAlgebra.norm he
    dsimp only [A] at h
    rw [norm,hf,map_pow,Nat.cast_pow] at h
    exact hn.pow_injective h
  exact ⟨z,zn,he ▸ trace.trans (by rw [hd,Nat.cast_pow])⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The positive fifth/pth roots and the Eisenstein parameter in the
unramified factorization of a signed sum of cubes. -/
structure SignedPowerLayer (x y : ℤ) (b n : ℕ) where
  u : ℕ
  v : ℕ
  z : E
  u_pos : 0<u
  v_pos : 0<v
  cop : u.Coprime v
  no_three : ¬3∣u
  base : b=u*v
  linear : x+y=(u:ℤ)^n
  quadratic : x^2-x*y+y^2=(v:ℤ)^n
  distinct : v≠u^2
  norm : z.norm=(v:ℤ)
  power_trace : tr (z^n)=(u:ℤ)^n
  split : ∀ q, q.Prime → q∣v → 3∣q-1

private theorem signed_third_order {x y : ℤ} {q : ℕ} (hq : q.Prime)
    (lin : ¬(q:ℤ)∣x+y) (quad : (q:ℤ)∣x^2-x*y+y^2) : 3∣q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have no := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp lin
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr quad
  push_cast at no eq
  have nx : (x:ZMod q)≠0 := by
    intro e
    rw [e] at eq no
    have hy : (y:ZMod q)=0 := by simpa using eq
    simp_all
  have neq : (-(y:ZMod q))/(x:ZMod q)≠1 := by
    intro e
    exact no (by linear_combination -(div_eq_one_iff_eq nx).mp e)
  have cube : (-(y:ZMod q)/(x:ZMod q))^3=1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ nx),one_mul]
    linear_combination (-(y:ZMod q)-(x:ZMod q))*eq
  have nz : -(y:ZMod q)/(x:ZMod q)≠0 := by intro e; rw [e] at cube; norm_num at cube
  exact (orderOf_eq_prime cube neq) ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem signed_power_layer {x y : ℤ} {b n : ℕ} (xn : x≠0) (yn : y≠0) (bb : 0<b)
    (xy : IsCoprime x y) (eq : x^3+y^3=(b:ℤ)^n) (no3 : ¬(3:ℤ)∣x+y)
    (nc : n.Coprime 6) (hn : Odd n) : Nonempty (SignedPowerLayer x y b n) := by
  let d := (x+y).natAbs
  let F := (x^2-x*y+y^2).natAbs
  let A : E := ⟨x,x-y⟩
  have fpos : 0<x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y),sq_pos_of_ne_zero xn,sq_nonneg y]
  have bp : 0<(b:ℤ)^n := by positivity
  have prod : (x+y)*(x^2-x*y+y^2)=(b:ℤ)^n := by linear_combination eq
  have dpos : 0<x+y := by
    by_contra! h
    have bad := mul_nonpos_of_nonpos_of_nonneg h fpos.le
    omega
  have di : (d:ℤ)=x+y := Int.natAbs_of_nonneg dpos.le
  have fi : (F:ℤ)=x^2-x*y+y^2 := Int.natAbs_of_nonneg fpos.le
  have df : d.Coprime F := by
    by_contra h
    obtain ⟨q,qp,qd,qf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    letI : Fact q.Prime := ⟨qp⟩
    have rd : (q:ℤ)∣x+y := di ▸ (by exact_mod_cast qd : (q:ℤ)∣(d:ℤ))
    have rf : (q:ℤ)∣x^2-x*y+y^2 := fi ▸ (by exact_mod_cast qf : (q:ℤ)∣(F:ℤ))
    have l := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rd
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rf
    push_cast at l h
    have e : (y:ZMod q)= -(x:ZMod q) := by linear_combination l
    rw [e] at h
    have n3 : (3:ZMod q)≠0 := by
      intro zero
      have ee := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp zero)
      exact no3 (by simpa [ee] using rd)
    have xx := (mul_eq_zero.mp (show 3*(x:ZMod q)^2=0 by linear_combination h)).resolve_left n3
    have xz : (x:ZMod q)=0 := by simpa using xx
    have hh := xy.map (Int.castRingHom (ZMod q))
    simpa [xz,e] using hh
  have fac : d*F=b^n := by
    exact_mod_cast (show (d:ℤ)*(F:ℤ)=(b:ℤ)^n by rw [di,fi,prod])
  obtain ⟨u,du⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.gcd_eq_one) fac
  obtain ⟨v,fv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  have nn : n≠0 := by obtain ⟨k,hk⟩ := hn; omega
  have bv : b=u*v := (Nat.pow_left_inj nn).mp (by rw [mul_pow,←du,←fv,fac])
  have uv : u.Coprime v := by
    by_contra hh
    obtain ⟨q,qp,qu,qv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt (du ▸ dvd_pow qu nn) (fv ▸ dvd_pow qv nn)) df
  have dv : x+y=(u:ℤ)^n := di.symm.trans (by exact_mod_cast du)
  have ff : x^2-x*y+y^2=(v:ℤ)^n := fi.symm.trans (by exact_mod_cast fv)
  have normA : A.norm=F := by rw [fi,eis_norm]; dsimp [A]; ring
  have sumA : A+star A=(d:E) := by
    have h : (tr A:ℤ)=(d:ℤ) := by rw [di]; dsimp [tr,A]; ring
    rw [← trace_in_ring,h]; simp
  have ep : A*star A=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,normA,fv]; push_cast; rfl
  have copA : IsRelPrime A (star A) := by
    intro g g1 g2
    have den : g∣(d:E) := sumA ▸ dvd_add g1 g2
    have num : g∣(F:E) := by rw [fv]; push_cast; exact ep ▸ dvd_mul_of_dvd_left g1 _
    exact (df.cast (R:=E)).isUnit_of_dvd' den num
  obtain ⟨z,hz⟩ := eis_root_of_coprime_six nc copA ep
  have nz : z.norm=(v:ℤ) := by
    have h := congrArg QuadraticAlgebra.norm hz
    rw [map_pow,normA,fv,Nat.cast_pow] at h
    exact hn.pow_injective h
  refine ⟨⟨u,v,z,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),uv,?_,bv,dv,ff,?_,nz,?_,?_⟩⟩
  · intro h
    exact no3 (dv ▸ dvd_pow (by exact_mod_cast h : (3:ℤ)∣(u:ℤ)) nn)
  · intro ev
    have ev' : (v:ℤ)=(u:ℤ)^2 := by exact_mod_cast ev
    rw [ev',←pow_mul,Nat.mul_comm,pow_mul,←dv] at ff
    exact mul_ne_zero xn yn (by nlinarith [ff])
  · rw [hz,←dv]; dsimp [tr,A]; ring
  · intro q qp qv
    have qF := fv ▸ dvd_pow qv nn
    have qd : ¬q∣d := fun h => (Nat.not_coprime_of_dvd_of_dvd qp.one_lt h qF) df
    apply signed_third_order qp (x:=x) (y:=y)
    · rw [←di]; exact_mod_cast qd
    · rw [←fi]; exact_mod_cast qF

theorem signed_power_size {x y : ℤ} {u v p : ℕ} (vp : 0<v) (pe : 3≤p)
    (linear : x+y=(u:ℤ)^p) (quad : x^2-x*y+y^2=(v:ℤ)^p) : u^2<2*v := by
  have bound : (u^2)^p≤4*v^p := by
    exact_mod_cast (show ((u:ℤ)^2)^p≤4*(v:ℤ)^p by
      rw [←pow_mul,Nat.mul_comm,pow_mul,←linear,←quad]
      nlinarith [sq_nonneg (x-y)])
  by_contra! h
  have up := Nat.pow_le_pow_left h p
  rw [mul_pow] at up
  have two := Nat.pow_le_pow_right (by decide : 0<2) pe
  have gm := Nat.mul_le_mul_right (v^p) two
  norm_num at gm
  have vn := Nat.pow_pos vp (n:=p)
  omega

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def phi5 (U T : ℤ) := U^4+U^3*T+U^2*T^2+U*T^3+T^4

theorem third_order_of_quad_prime {a d q : ℕ} (hq : q.Prime) (qf : q∣quad a d)
    (df : d.Coprime (quad a d)) :
    3 ∣ q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have qd : (d : ZMod q)≠0 := by
    intro h
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp h) qf) df
  have Fzero := (ZMod.natCast_eq_zero_iff _ _).mpr qf
  simp only [quad,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at Fzero
  let x : ZMod q := a
  let y : ZMod q := a+d
  have e : y^2+y*x+x^2=0 := by dsimp [x,y]; linear_combination Fzero
  have nx : x≠0 := by
    intro hz
    have e' : (d:ZMod q)^2=0 := by
      change (a:ZMod q)=0 at hz
      rw [hz] at Fzero
      simpa using Fzero
    exact pow_ne_zero _ qd e'
  have neq : y/x≠1 := by
    intro h
    have h' := (div_eq_one_iff_eq nx).mp h
    change x+(d:ZMod q)=x at h'
    exact qd (by linear_combination h')
  have pow3 : (y/x)^3=1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ nx),one_mul]
    linear_combination (y-x)*e
  have nratio : y/x≠0 := by intro h; rw [h] at pow3; norm_num at pow3
  have ord := orderOf_eq_prime pow3 neq
  exact ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nratio)

private theorem fifth_order {u v q : ℕ} {t : ℤ} (hq : q.Prime) (qu : ¬q∣u)
    (q5 : q≠5) (hp : (q:ℤ)∣phi5 u t) : 5∣q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nu : (u:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qu
  have cast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp
  simp only [phi5,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at cast
  have nt : (t:ZMod q)≠0 := by
    intro h
    rw [h] at cast
    exact nu (by simpa using cast)
  have n5 : (5:ZMod q) ≠ 0 := by
    intro h
    exact q5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp h))
  have diff : (u:ZMod q)/(t:ZMod q)≠1 := by
    intro h
    have eq := (div_eq_one_iff_eq nt).mp h
    rw [←eq] at cast
    exact mul_ne_zero n5 (pow_ne_zero 4 nu) (by linear_combination cast)
  have pw : ((u:ZMod q)/(t:ZMod q))^5=1 := by
    rw [div_pow,div_eq_iff (pow_ne_zero _ nt),one_mul]
    linear_combination ((u:ZMod q)-(t:ZMod q))*cast
  have ord := orderOf_eq_prime pw diff
  exact ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero nu nt))

theorem trace_bounds {a d u v : ℕ} (ha : 0<a) (hu : 0<u)
    (df : d.Coprime (quad a d)) (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ t : ℤ, t≠(u:ℤ) ∧ (u:ℤ)^2<v ∧ t^2≤4*v ∧
      t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by
  obtain ⟨z,_,zn,tz⟩ := unramified_quintic_trace df hd hf
  let t := tr z
  have e : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by rw [←tz,trace_power_five,zn]
  have lt : u^2<v := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 5
    rw [←pow_mul,show 2*5=5*2 by decide,pow_mul] at hle
    simp only [quad,hd] at hf
    have pos : 0<3*a^2 := by positivity
    omega
  have vi : (u:ℤ)^2<v := by exact_mod_cast lt
  have vp : 0<v := by omega
  have wrong : t≠(u:ℤ) := by
    intro h
    rw [h] at e
    have rel : (5:ℤ)*u*v*(v-(u:ℤ)^2)=0 := by linear_combination e
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr vi.ne') rel
  refine ⟨t,wrong,vi,?_,e⟩
  rw [←zn,eis_norm]
  dsimp [t,tr]
  nlinarith [sq_nonneg z.im]

private theorem minimum_norm {t : ℤ} {u v : ℕ} (hu : 0<u) (uv : (u:ℤ)^2<v)
    (st : t^2≤4*v) (e : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5) : 9≤v := by
  by_contra! low
  have vl : (v:ℤ)≤8 := by exact_mod_cast (by omega : v≤8)
  have ub : (u:ℤ)≤2 := by by_contra! h; nlinarith
  have ub' : u≤2 := by exact_mod_cast ub
  have th : t≤5 := by by_contra! h; nlinarith
  have tl : -5≤t := by by_contra! h; nlinarith
  interval_cases u <;> interval_cases v <;> interval_cases t <;> norm_num at *

/-- Every divisor of the quadratic fifth root supported outside the class
1 mod 15 divides the trace difference, and its square is strictly below 9v. -/
theorem sparse_divisor_bound {a d u v : ℕ} (ha : 0<a) (hu : 0<u) (uv : u.Coprime v)
    (df : d.Coprime (quad a d)) (hd : d=u^5) (hf : quad a d=v^5) :
    ∃ t : ℤ, t≠(u:ℤ) ∧ 9≤v ∧ ∀ w : ℕ, w∣v →
      (∀ q, q.Prime → q∣w → ¬15∣q-1) → (w:ℤ)∣(u:ℤ)-t ∧ w^2<9*v := by
  obtain ⟨t,ne,lt,up,e⟩ := trace_bounds ha hu df hd hf
  refine ⟨t,ne,minimum_norm hu lt up e,?_⟩
  intro w wv avoids
  have cop : IsCoprime (w:ℤ) (phi5 u t) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    rw [Int.natAbs_natCast]
    by_contra n
    obtain ⟨q,hq,qw,qp⟩ := Nat.Prime.not_coprime_iff_dvd.mp n
    have qv := qw.trans wv
    have q3 := third_order_of_quad_prime hq (hf ▸ dvd_pow qv (by decide : 5≠0)) df
    have q5 : q≠5 := by rintro rfl; norm_num at q3
    have qU := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) uv
    have pz : (q:ℤ)∣phi5 u t := Int.natAbs_dvd_natAbs.mp (by simpa using qp)
    have q5ord := fifth_order (v:=v) hq qU q5 pz
    exact avoids q hq qw ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd q3 q5ord)
  have vf : (v:ℤ)∣((u:ℤ)-t)*phi5 u t := by
    use 5*t*((v:ℤ)-t^2)
    dsimp [phi5]
    linear_combination -e
  have wz : (w:ℤ)∣(u:ℤ)-t := cop.dvd_of_dvd_mul_right ((by exact_mod_cast wv : (w:ℤ)∣v).trans vf)
  refine ⟨wz,?_⟩
  have nabs : 0 < ((u:ℤ)-t).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr ne.symm)
  have le := Nat.le_of_dvd nabs (Int.natAbs_dvd_natAbs.mpr wz)
  rw [Int.natAbs_natCast] at le
  have square := Nat.pow_le_pow_left le 2
  have iz : (w:ℤ)^2 ≤ ((u:ℤ)-t)^2 := by
    calc (w:ℤ)^2 ≤ (((u:ℤ)-t).natAbs:ℤ)^2 := by exact_mod_cast square
         _ = _ := by rw [Int.natCast_natAbs,sq_abs]
  have target : (w:ℤ)^2<9*v := by nlinarith [sq_nonneg (t+2*(u:ℤ))]
  exact_mod_cast target

theorem prime_fifteen_on_unramified_quintic {a b c : ℕ} (ha : 0<a) (hb : 0<b)
    (ac : a.Coprime c) (he : a^3+b^5=c^3) (unram : ¬3∣c-a) :
    ∃ q : ℕ, q.Prime ∧ q∣b ∧ 15∣q-1 := by
  obtain ⟨d,u,v,_,hu,_,ca,_,uv,raw | raw⟩ := split_cube_fifth hb ac he
  · obtain ⟨_,hd,hf,df,bv⟩ := raw
    obtain ⟨t,_,bound,sparse⟩ := sparse_divisor_bound ha hu uv df hd hf
    by_contra! noPrime
    have allBad (q:ℕ) (hq:q.Prime) (qv:q∣v) : ¬15∣q-1 := noPrime q hq
      (bv ▸ dvd_mul_of_dvd_right qv _)
    have small := (sparse v dvd_rfl allBad).2
    nlinarith [Nat.mul_le_mul_right v bound]
  · exact (unram (by simpa [ca] using raw.1)).elim

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

private theorem odd_trace {z : E} {n : ℕ} (no3 : ¬3∣n) (ht : (tr z:ZMod 2)=1)
    (hn : (z.norm:ZMod 2)=1) : (tr (z^n):ZMod 2)=1 := by
  let f (i : ℕ) : ZMod 2 := tr (z^i)
  have base0 : f 0=0 := by change ((tr (z^0):ℤ):ZMod 2)=0; rw [pow_zero]; decide
  have base1 : f 1=1 := by simpa [f] using ht
  have step (i : ℕ) : f (i+2)=f (i+1)+f i := by
    have e := congrArg (fun x:ℤ => (x:ZMod 2)) (trace_recurrence z i)
    push_cast at e
    rw [ht,hn,one_mul,one_mul] at e
    change (tr (z^(i+2)):ZMod 2)=_
    rw [e]
    exact (by decide : ∀ a b : ZMod 2, a-b=a+b) _ _
  have step3 (i : ℕ) : f (i+3)=f i := by
    have a := step i
    have b := step (i+1)
    change f (i+3)=f (i+2)+f (i+1) at b
    rw [b,a]
    exact (by decide : ∀ a b : ZMod 2, a+b+a=b) _ _
  have period (i k : ℕ) : f (i+3*k)=f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,step3,ih]
  have mod := (Nat.mod_add_div n 3) ▸ period (n%3) (n/3)
  change f n=1
  rw [mod]
  have m : n%3=1 ∨ n%3=2 := by omega
  rcases m with h|h
  · rw [h,base1]
  · rw [h]
    simpa only [zero_add,base0,base1,add_zero] using step 0

private theorem no_equal_trace {z : E} {u v p : ℕ} (pp : p.Prime) (uv : u.Coprime v)
    (vp : 1<v) (pv : ¬p∣v) (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    tr z≠u := by
  intro he
  obtain ⟨j,h⟩ := trace_second_order z (p-2)
  have pn := pp.two_le
  have ki : ((p-2:ℕ):ℤ)+2=p := by omega
  rw [Nat.sub_add_cancel pn,ki,he,norm,trp] at h
  have v0 : (v:ℤ)≠0 := by positivity
  have dv : (v:ℤ)∣(p:ℤ)*(u:ℤ)^(p-2) := by
    refine ⟨j,?_⟩
    apply mul_right_cancel₀ v0
    linear_combination h
  have dvc : (v:ℤ)∣(p:ℤ) := (uv.symm.cast (R:=ℤ)).pow_right.dvd_of_dvd_mul_right dv
  have vdp : v∣p := by exact_mod_cast dvc
  rcases (Nat.dvd_prime pp).mp vdp with h|h
  · omega
  · exact pv (h ▸ dvd_rfl)

theorem no_wrap_trace_of_ne {z : E} {u v p : ℕ} (pp : p.Prime) (no3 : ¬3∣p)
    (hu : 0<u) (arch : u^2<2*v) (v1 : 1<v) (u3 : ¬3∣u) (htne : tr z≠u)
    (mark : ∀ q, q.Prime → q∣v → 3∣q-1)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) : ¬(v:ℤ)∣(u:ℤ)-tr z := by
  let t := tr z
  have tneq : t≠u := htne
  have tb := trace_norm_bound z
  rw [norm] at tb
  change t^2 ≤ 4*(v:ℤ) at tb
  have ub : (u:ℤ)^2<2*v := by exact_mod_cast arch
  intro wrap
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr tneq.symm))
    (Int.natAbs_dvd_natAbs.mpr wrap)
  rw [Int.natAbs_natCast] at le
  have sq : (v:ℤ)^2 ≤ ((u:ℤ)-t)^2 := by
    calc (v:ℤ)^2 ≤ (((u:ℤ)-t).natAbs:ℤ)^2 := by exact_mod_cast Nat.pow_le_pow_left le 2
         _ = _ := by rw [Int.natCast_natAbs,sq_abs]
  have small : v ≤ 11 := by
    by_contra! big
    have lo : (12:ℤ)≤v := by exact_mod_cast big
    nlinarith [sq_nonneg (t+(u:ℤ)),mul_nonneg (sub_nonneg.mpr lo) (by positivity : (0:ℤ)≤v)]
  have V : v=7 := by
    interval_cases v <;> first
      | rfl
      | omega
      | exact False.elim ((by decide : ¬3∣2-1) (mark 2 Nat.prime_two (by decide)))
      | exact False.elim ((by decide : ¬3∣3-1) (mark 3 Nat.prime_three (by decide)))
      | exact False.elim ((by decide : ¬3∣5-1) (mark 5 (by decide) (by decide)))
      | exact False.elim ((by decide : ¬3∣11-1) (mark 11 (by decide) (by decide)))
  rw [V] at ub tb wrap norm
  change (7:ℤ)∣(u:ℤ)-t at wrap
  have ui : (u:ℤ)≤3 := by by_contra! h; nlinarith
  norm_num at tb
  have tupper : t≤5 := by
    by_contra! h
    have : 6≤t := by omega
    nlinarith [sq_nonneg (t-6)]
  have tlower : -5≤t := by
    by_contra! h
    have : t≤ -6 := by omega
    nlinarith [sq_nonneg (t+6)]
  have U : u=2 := by omega
  have T : t= -5 := by omega
  have tmod : (tr z:ZMod 2)=1 := by change (t:ZMod 2)=1; rw [T]; decide
  have vmod : (z.norm:ZMod 2)=1 := by rw [norm]; decide
  have odd := odd_trace no3 tmod vmod
  rw [trp,U] at odd
  push_cast at odd
  have zero : (2:ZMod 2)=0 := by decide
  rw [zero,zero_pow pp.ne_zero] at odd
  exact zero_ne_one odd

/-- An order-p prime in the norm of the Eisenstein root, valid for all
primes away from three that do not divide the norm itself. -/
theorem norm_prime_on_trace {z : E} {u v p : ℕ} (pp : p.Prime) (no3 : ¬3∣p)
    (uv : u.Coprime v) (hu : 0<u) (arch : u^2<2*v) (v1 : 1<v) (u3 : ¬3∣u) (pv : ¬p∣v)
    (mark : ∀ q, q.Prime → q∣v → 3∣q-1)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    ∃ q : ℕ, q.Prime ∧ q∣v ∧ ¬(q:ℤ)∣(u:ℤ)-tr z ∧
      (q:ℤ)∣(u:ℤ)^p-(tr z)^p ∧ p∣q-1 := by
  let t := tr z
  let D := ∑ i ∈ Finset.range p, (u:ℤ)^i*t^(p-1-i)
  have fact : D*((u:ℤ)-t)=(u:ℤ)^p-t^p := geom_sum₂_mul _ _ _
  have vp := trace_mod_norm z pp.pos
  rw [norm,trp,←fact] at vp
  have ng := no_wrap_trace_of_ne pp no3 hu arch v1 u3 (no_equal_trace pp uv v1 pv norm trp) mark norm trp
  have notCop : ¬ v.Coprime D.natAbs := by
    intro h
    have ic : IsCoprime (v:ℤ) D := Int.isCoprime_iff_nat_coprime.mpr (by simpa using h)
    exact ng (ic.dvd_of_dvd_mul_left vp)
  obtain ⟨q,hq,qv,qD⟩ := Nat.Prime.not_coprime_iff_dvd.mp notCop
  have dD : (q:ℤ)∣D := Int.natAbs_dvd_natAbs.mp (by simpa using qD)
  have qU : ¬q∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) uv
  have qT : ¬(q:ℤ)∣(u:ℤ)-t := by
    intro h
    dsimp [D] at dD
    exact (not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp hq) h
      (by exact_mod_cast qU) (by exact_mod_cast (show ¬q∣p from fun d =>
        pv (((Nat.prime_dvd_prime_iff_eq hq pp).mp d) ▸ qv)))) dD
  have qz : (q:ℤ)∣(u:ℤ)^p-t^p := fact ▸ dvd_mul_of_dvd_left dD _
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact p.Prime := ⟨pp⟩
  have un : (u:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qU
  have poweq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qz
  push_cast at poweq
  have powe := sub_eq_zero.mp poweq
  have tn : (t:ZMod q)≠0 := by intro h; rw [h,zero_pow pp.ne_zero] at powe; exact pow_ne_zero _ un powe
  have neq : (u:ZMod q)≠(t:ZMod q) := by
    intro h
    apply qT
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; rw [h,sub_self]
  have rp : ((u:ZMod q)/(t:ZMod q))^p=1 := by rw [div_pow,div_eq_iff (pow_ne_zero _ tn),one_mul,powe]
  have ord := orderOf_eq_prime rp (mt (div_eq_one_iff_eq tn).mp neq)
  exact ⟨q,hq,qv,qT,qz,ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero un tn))⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The integral third-order trace expansion of a quadratic algebra element. -/
theorem trace_third_order (z : E) (n : ℕ) : ∃ k : ℤ,
    2*tr (z^(n+4))=2*(tr z)^(n+4)-2*(n+4:ℤ)*(tr z)^(n+2)*z.norm
       +(n+4:ℤ)*(n+1)*(tr z)^n*z.norm^2+k*z.norm^3 := by
  let P (n : ℕ) := ∃ k : ℤ,
    2*tr (z^(n+4))=2*(tr z)^(n+4)-2*(n+4:ℤ)*(tr z)^(n+2)*z.norm
       +(n+4:ℤ)*(n+1)*(tr z)^n*z.norm^2+k*z.norm^3
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro m
  induction m with
  | zero =>
    constructor <;> refine ⟨0,?_⟩
    · change 2*tr (z^4)=_
      simp only [tr,eis_norm,pow_succ,pow_zero,one_mul,QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul]
      norm_num; ring
    · change 2*tr (z^5)=_
      rw [trace_power_five]; norm_num; ring
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    obtain ⟨k,hk⟩ := ih.1
    obtain ⟨j,hj⟩ := ih.2
    refine ⟨(tr z)*j-z.norm*k-(m+4:ℤ)*(m+1)*(tr z)^m,?_⟩
    have hrec := trace_recurrence z (m+4)
    change tr (z^(m+6))=_ at hrec
    change 2*tr (z^(m+6))=_
    change 2*tr (z^(m+5))=_ at hj
    calc 2*tr (z^(m+6)) = tr z*(2*tr (z^(m+5)))-z.norm*(2*tr (z^(m+4))) := by rw [hrec]; ring
         _ = _ := by rw [hj,hk]; push_cast; simp only [pow_succ]; ring

theorem unequal_at_exponent {z : E} {u v p : ℕ} (pp : p.Prime)
    (p5 : 5≤p) (uv : u.Coprime v) (v1 : 1<v) (pv : p∣v)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) : tr z≠u := by
  intro h
  let n := p-4
  have ni : n+4=p := by dsimp [n]; omega
  have ci : (n:ℤ)+4=p := by exact_mod_cast ni
  obtain ⟨k,e⟩ := trace_third_order z n
  rw [ni,ci,trp,h,norm] at e
  obtain ⟨w,hw⟩ := pv
  have vp : (v:ℤ)≠0 := by positivity
  have pi : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
  have wv : (v:ℤ)=(p:ℤ)*w := by exact_mod_cast hw
  have d : (p:ℤ)∣2*(u:ℤ)^(n+2) := by
    refine ⟨(n+1:ℤ)*(u:ℤ)^n*w+k*(w:ℤ)^2,?_⟩
    apply mul_right_cancel₀ (mul_ne_zero pi vp)
    rw [wv] at e ⊢
    linear_combination e
  have pu : ¬p∣u := fun pu => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pu ⟨w,hw⟩) uv
  have pri := Nat.prime_iff_prime_int.mp pp
  rcases pri.dvd_mul.mp d with two|up
  · have : p∣2 := by exact_mod_cast two
    have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp this; omega
  · have nz : ¬(p:ℤ)∣(u:ℤ) := by exact_mod_cast pu
    exact nz (pri.dvd_of_dvd_pow up)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem norm_prime_on_trace_all {z : E} {u v p : ℕ} (pp : p.Prime) (p5 : 5≤p)
    (uv : u.Coprime v) (hu : 0<u) (arch : u^2<2*v) (v1 : 1<v) (u3 : ¬3∣u)
    (mark : ∀ q, q.Prime → q∣v → 3∣q-1)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    ∃ q : ℕ, q.Prime ∧ q∣v ∧ ¬(q:ℤ)∣(u:ℤ)-tr z ∧ (q:ℤ)∣(u:ℤ)^p-(tr z)^p := by
  have no3 : ¬3∣p := fun h => (by omega : p≠3)
    (((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h).symm)
  by_cases pv : p∣v
  swap
  · obtain ⟨q,hq,qv,hn,hd,-⟩ := norm_prime_on_trace pp no3 uv hu arch v1 u3 pv mark norm trp
    exact ⟨q,hq,qv,hn,hd⟩
  let t := tr z
  let D := ∑ i ∈ Finset.range p, (u:ℤ)^i*t^(p-1-i)
  have fact : D*((u:ℤ)-t)=(u:ℤ)^p-t^p := geom_sum₂_mul _ _ _
  have ng := no_wrap_trace_of_ne pp no3 hu arch v1 u3 (unequal_at_exponent pp p5 uv v1 pv norm trp)
    mark norm trp
  have pU : ¬p∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd pp.one_lt h pv) uv
  have nz : ¬(p:ℤ)∣(u:ℤ) := by exact_mod_cast pU
  obtain ⟨w,hw⟩ : (p:ℤ)∣(v:ℤ) := by exact_mod_cast pv
  obtain ⟨k,e⟩ := trace_second_order z (p-2)
  have pp2 := pp.two_le
  have ci : ((p-2:ℕ):ℤ)+2=p := by omega
  rw [Nat.sub_add_cancel pp2,ci,trp,norm] at e
  have div : (p:ℤ)*v∣(u:ℤ)^p-t^p := by
    refine ⟨-t^(p-2)+k*w,?_⟩
    rw [hw] at e ⊢
    dsimp only [t]; linear_combination e
  let : Fact p.Prime := ⟨pp⟩
  have d0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((dvd_mul_right (p:ℤ) (v:ℤ)).trans div)
  push_cast at d0
  rw [ZMod.pow_card, ZMod.pow_card] at d0
  have gap : (p:ℤ)∣(u:ℤ)-t := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast; exact d0
  have valuation := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp pp)
    (pp.odd_of_ne_two (by omega)) gap nz
  change emultiplicity (p:ℤ) D = 1 at valuation
  rw [← Nat.cast_one] at valuation
  obtain ⟨dD,nsq⟩ := emultiplicity_eq_coe.mp valuation
  rw [pow_one] at dD
  obtain ⟨W,hW⟩ := dD
  have pW : ¬(p:ℤ)∣W := by
    intro bad
    apply nsq
    change (p:ℤ)^2∣D
    rw [hW,sq]
    exact mul_dvd_mul_left _ bad
  have product : (v:ℤ)∣W*((u:ℤ)-t) := by
    rw [←fact,hW,mul_assoc] at div
    exact (mul_dvd_mul_iff_left (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)).mp div
  have nc : ¬v.Coprime W.natAbs := by
    intro h
    have e := Int.isCoprime_iff_nat_coprime.mpr (show (v:ℤ).natAbs.Coprime W.natAbs by simpa using h)
    exact ng (e.dvd_of_dvd_mul_left product)
  obtain ⟨q,hq,qv,qW⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have dW : (q:ℤ)∣W := Int.natAbs_dvd_natAbs.mp (by simpa using qW)
  have dD : (q:ℤ)∣D := hW ▸ dvd_mul_of_dvd_right dW (p:ℤ)
  have qU : ¬q∣u := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) uv
  refine ⟨q,hq,qv,?_,fact ▸ dvd_mul_of_dvd_left dD _⟩
  intro h
  exact (not_dvd_geom_sum₂ (Nat.prime_iff_prime_int.mp hq) h
    (by exact_mod_cast qU) (by exact_mod_cast (show ¬q∣p from fun d =>
      pW (((Nat.prime_dvd_prime_iff_eq hq pp).mp d) ▸ dW)))) dD

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def quinticFactor (t v : ℤ) := t^4-5*t^2*v+5*v^2

private theorem one_above_square {n x : ℕ} (hn : 0<n) : n^2+1 ≠ x^2 := by
  intro h
  by_cases lo : x≤n
  · have := Nat.pow_le_pow_left lo 2
    omega
  have up := Nat.pow_le_pow_left (by omega : n+1≤x) 2
  nlinarith

private theorem at_least_one_square {A B S : ℕ} (cop : A.Coprime B) (eq : A*B=5*S^2) :
    (∃ x : ℕ, A=x^2) ∨ ∃ x : ℕ, B=x^2 := by
  have dvd5 : 5 ∣ A*B := eq ▸ dvd_mul_right _ _
  rcases (by decide : Nat.Prime 5).dvd_mul.mp dvd5 with h | h
  · obtain ⟨k,hk⟩ := h
    have kb : k.Coprime B := cop.coprime_dvd_left (hk ▸ dvd_mul_left _ _)
    have e : B*k=S^2 := by rw [hk] at eq; nlinarith only [eq]
    exact Or.inr (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr kb.symm.gcd_eq_one) e)
  · obtain ⟨k,hk⟩ := h
    have ak : A.Coprime k := cop.coprime_dvd_right (hk ▸ dvd_mul_left _ _)
    have e : A*k=S^2 := by rw [hk] at eq; nlinarith only [eq]
    exact Or.inl (exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr ak.gcd_eq_one) e)

private theorem sophie_mod_two : ∀ j : ZMod 2, ((2*j+1)-1)^2+1≠0 := by decide

private theorem sophie_factors_coprime {n : ℕ} (hn : Odd n) (hp : 0<n) :
    ((n-1)^2+1).Coprime ((n+1)^2+1) := by
  by_contra h
  obtain ⟨q,hq,l,r⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  letI : Fact q.Prime := ⟨hq⟩
  have ll := (ZMod.natCast_eq_zero_iff _ _).mpr l
  have rr := (ZMod.natCast_eq_zero_iff _ _).mpr r
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at ll
  push_cast at rr
  have q2 : q≠2 := by
    rintro rfl
    obtain ⟨j,hj⟩ := hn
    rw [hj] at ll
    push_cast at ll
    revert ll
    exact sophie_mod_two _
  have n2 : (2:ZMod q)≠0 := by
    intro zero
    exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp zero))
  have e : 4*(n:ZMod q)=0 := by linear_combination rr-ll
  have n4 : (4:ZMod q)≠0 := by simpa only [show (4:ZMod q)=2*2 by norm_num] using mul_ne_zero n2 n2
  rw [(mul_eq_zero.mp e).resolve_left n4] at ll
  exact n2 (by linear_combination ll)

/-- For fifth-power X>1 the equation X⁴+4=5Y² has no integer solution. -/
theorem no_sophie_quintic_square {u : ℕ} (hu : 1<u) (Y : ℤ) :
    ((u:ℤ)^5)^4+4 ≠ 5*Y^2 := by
  intro e
  rcases Nat.even_or_odd u with even | odd
  · obtain ⟨k,hk⟩ := even_iff_two_dvd.mp even
    have z := congrArg (fun m:ℤ => (m:ZMod 64)) e
    rw [hk] at z
    push_cast at z
    have h : ∀ y : ZMod 64, (4:ZMod 64)≠5*y^2 := by decide
    apply h (Y:ZMod 64)
    simpa only [mul_pow,←pow_mul,show (5*4:ℕ)=20 by decide,show (2:ZMod 64)^20=0 by decide,zero_mul,zero_add] using z
  · let n := u^5
    have hp : 1<n := Nat.one_lt_pow (by decide) hu
    have pos : 0<n := by omega
    have hs : (n-1)^2+1≠0 := by omega
    have eN : n^4+4=5*Y.natAbs^2 := by
      exact_mod_cast (show (n:ℤ)^4+4=5*(Y.natAbs:ℤ)^2 by
        rw [Int.natCast_natAbs,sq_abs]
        dsimp [n]; exact_mod_cast e)
    have split : ((n-1)^2+1)*((n+1)^2+1)=5*Y.natAbs^2 := by
      rw [←eN]
      obtain ⟨r,rr⟩ := Nat.exists_eq_add_of_le (by omega : 1≤n)
      rw [rr]
      simp
      ring
    rcases at_least_one_square (sophie_factors_coprime (odd.pow (n:=5)) pos) split with ⟨x,hx⟩|⟨x,hx⟩
    · exact one_above_square (by omega : 0<n-1) hx
    · exact one_above_square (by omega : 0<n+1) hx

theorem large_quintic_factor_general {u v : ℕ} {t : ℤ} (hu : 0<u) (vp : 0<v) (uv : v≠u^2)
    (eq : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5) : 1<(quinticFactor t v).natAbs := by
  let B := quinticFactor t v
  have fac : t*B=(u:ℤ)^5 := by dsimp [B,quinticFactor]; linear_combination eq
  have nz : B≠0 := by intro h; rw [h,mul_zero] at fac; exact (by positivity : (0:ℤ)<(u:ℤ)^5).ne fac
  change 1<B.natAbs
  by_contra! sm
  have one : B.natAbs=1 := by have := Int.natAbs_pos.mpr nz; omega
  have pm := Int.natAbs_eq_natAbs_iff.mp (show B.natAbs=(1:ℤ).natAbs from one)
  rcases pm with eh|eh
  · rw [eh,mul_one] at fac
    have eqS : ((u:ℤ)^5)^4+4=5*(2*(v:ℤ)-t^2)^2 := by
      rw [←fac]
      dsimp [B,quinticFactor] at eh
      linear_combination -4*eh
    by_cases un : u=1
    · simp [un] at fac eqS uv
      dsimp [B,quinticFactor] at eh
      rw [fac] at eh
      norm_num at eh
      have v1 : (1:ℤ)<v := by omega
      nlinarith [mul_pos (sub_pos.mpr v1) (by positivity : (0:ℤ)<v)]
    · exact no_sophie_quintic_square (by omega) _ eqS
  · dsimp [B,quinticFactor] at eh
    have m := congrArg (fun a : ℤ => (a:ZMod 5)) eh
    push_cast at m
    exact (by decide : ∀ z n : ZMod 5, z^4-5*z^2*n+5*n^2≠ -1) _ _ m

theorem large_quintic_factor {u v : ℕ} {t : ℤ} (hu : 0<u) (uv : (u:ℤ)^2<v)
    (eq : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5) : 1<(quinticFactor t v).natAbs :=
  by
  have h : u^2<v := by exact_mod_cast uv
  exact large_quintic_factor_general hu (by omega) h.ne' eq

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

abbrev EMod (q : ℕ) := QuadraticAlgebra (ZMod q) (-1) (-1)

def reduceE (q : ℕ) : E →+* EMod q where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by ext <;> simp [show (1:E).re=1 by rfl,show (1:E).im=0 by rfl,show (1:EMod q).re=1 by rfl,show (1:EMod q).im=0 by rfl]
  map_zero' := by ext <;> simp [show (0:E).re=0 by rfl,show (0:E).im=0 by rfl,show (0:EMod q).re=0 by rfl,show (0:EMod q).im=0 by rfl]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem quadratic_frobenius {q : ℕ} (hq : q.Prime) (z : EMod q) :
    (q%3=1 → z^q=z) ∧ (q%3=2 → z^q=star z) := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : CharP (EMod q) q := charP_of_injective_algebraMap (fun _ _ h => QuadraticAlgebra.algebraMap_inj.mp h) q
  let w : EMod q := QuadraticAlgebra.omega
  let c := algebraMap (ZMod q) (EMod q)
  have repr : z=c z.re+c z.im*w := by
    ext <;> simp [c,w,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have cube : w^3=1 := by
    ext <;> simp [w,pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (1:EMod q).re=1 by rfl,show (1:EMod q).im=0 by rfl]
  have sqstar : w^2=star w := by
    ext <;> simp [w,sq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have short : w^q=w^(q%3) := by
    calc w^q = w^(q%3+3*(q/3)) := congrArg (w^·) (Nat.mod_add_div q 3).symm
         _ = _ := by rw [pow_add,pow_mul,cube,one_pow,mul_one]
  have power : z^q=c z.re+c z.im*w^(q%3) := by
    calc z^q = (c z.re+c z.im*w)^q := congrArg (·^q) repr
         _ = _ := by rw [add_pow_char,mul_pow,←map_pow,←map_pow,ZMod.pow_card,ZMod.pow_card,short]
  constructor
  · intro h
    simpa only [power,h,pow_one] using repr.symm
  · intro h
    rw [power,h,sqstar]
    ext <;> simp [c,w,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

/-- A primitive odd pth root in the norm-one subgroup of the reduced
Eisenstein algebra has order dividing q−1 or q+1 according as q splits or is inert. -/
theorem quadratic_ratio_order {p q : ℕ} (pp : p.Prime) (po : Odd p) (hq : q.Prime)
    (q3 : q≠3) {z : EMod q} (zu : IsUnit z) (zero : z^p+(star z)^p=0)
    (diff : z+star z≠0) :
    (q%3=1 ∧ p∣q-1) ∨ (q%3=2 ∧ p∣q+1) := by
  letI : Fact p.Prime := ⟨pp⟩
  let U := zu.unit
  let W : (EMod q)ˣ := -U / star U
  have Uval : (U:EMod q)=z := zu.unit_spec
  have scale : W * star U = -U := by simp [W]
  have pw : W^p=1 := by
    apply mul_right_cancel (b:=(star U)^p)
    rw [←mul_pow,scale,one_mul,po.neg_pow]
    apply Units.ext
    change -((U:EMod q)^p)=(star (U:EMod q))^p
    rw [Uval]
    linear_combination -zero
  have ne : W≠1 := by
    intro e
    rw [e,one_mul] at scale
    apply diff
    have h := congrArg (fun V : (EMod q)ˣ => (V:EMod q)) scale
    change star (U:EMod q) = -(U:EMod q) at h
    rw [Uval] at h
    rw [h,add_neg_cancel]
  have ord := orderOf_eq_prime pw ne
  have sW : star W=W⁻¹ := by
    have sn (V : (EMod q)ˣ) : star (-V)= -star V := by
      apply Units.ext
      change star (-(V:EMod q))= -star (V:EMod q)
      rw [star_neg]
    simp only [W,star_div,sn,star_star,neg_div,inv_neg,inv_div]
  have nd : ¬3∣q := by
    intro h
    exact q3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm)
  have hmod : q%3=1 ∨ q%3=2 := by omega
  have fr := quadratic_frobenius hq (W:EMod q)
  rcases hmod with h|h
  · left
    refine ⟨h,?_⟩
    have he : W^q=W := Units.ext (fr.1 h)
    have ep : W^(q-1)=1 := by
      apply mul_right_cancel (b:=W)
      rw [one_mul,←pow_succ,Nat.sub_add_cancel (by have := hq.two_le; omega),he]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep
  · right
    refine ⟨h,?_⟩
    have he : W^q=star W := Units.ext (fr.2 h)
    have ep : W^(q+1)=1 := by rw [pow_succ,he,sW,inv_mul_cancel]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem reduced_trace (q : ℕ) (z : E) :
    reduceE q z+star (reduceE q z)=algebraMap (ZMod q) (EMod q) ((tr z:ℤ):ZMod q) := by
  ext <;> simp [reduceE,tr,QuadraticAlgebra.re_star] <;> ring

theorem reduced_norm (q : ℕ) (z : E) : (reduceE q z).norm=((z.norm:ℤ):ZMod q) := by
  simp [reduceE,QuadraticAlgebra.norm_def]

theorem signed_fifth_prime {u v : ℕ} (uv : u.Coprime v) (unram : ¬3∣u)
    (hu : 0<u) (vp : 0<v) (neq : v≠u^2) {z : E} (zn : z.norm=(v:ℤ)) (tz : tr (z^5)=(u:ℤ)^5) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ (r=5 ∨ 15∣r-1 ∨ 15∣r+1) := by
  let t := tr z
  have e : t^5-5*t^3*v+5*t*v^2=(u:ℤ)^5 := by rw [←tz,trace_power_five,zn]
  let B := quinticFactor t v
  have big := large_quintic_factor_general hu vp neq e
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : B.natAbs ≠ 1)
  have rB : (r:ℤ)∣B := Int.natAbs_dvd_natAbs.mp (by simpa using rd)
  have fac : t*B=(u:ℤ)^5 := by dsimp [B,quinticFactor]; linear_combination e
  have ruZ : (r:ℤ)∣(u:ℤ)^5 := fac ▸ dvd_mul_of_dvd_right rB _
  have ru : r∣u := hr.dvd_of_dvd_pow (by exact_mod_cast ruZ : r∣u^5)
  refine ⟨r,hr,ru,?_⟩
  by_cases r5 : r=5
  · exact Or.inl r5
  right
  have r3 : r≠3 := by rintro rfl; exact unram ru
  letI : Fact r.Prime := ⟨hr⟩
  have nv : (v:ZMod r)≠0 := by
    intro h
    exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru ((ZMod.natCast_eq_zero_iff _ _).mp h)) uv
  have unit : IsUnit (reduceE r z) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [reduced_norm,zn,Int.cast_natCast]
    exact isUnit_iff_ne_zero.mpr nv
  have sum : (reduceE r z)^5+(star (reduceE r z))^5=0 := by
    have h := reduced_trace r (z^5)
    rw [map_pow,star_pow,tz,Int.cast_pow,Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr ru,zero_pow (by decide),map_zero] at h
    exact h
  have nt : reduceE r z + star (reduceE r z)≠0 := by
    rw [reduced_trace]
    intro h
    have zero : (t:ZMod r)=0 := QuadraticAlgebra.algebraMap_inj.mp (h.trans (map_zero _).symm)
    have pzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rB
    dsimp [B,quinticFactor] at pzero
    push_cast at pzero
    rw [zero] at pzero
    have five : (5:ZMod r)=0 := (mul_eq_zero.mp (by simpa using pzero :
      (5:ZMod r)*(v:ZMod r)^2=0)).resolve_right (pow_ne_zero _ nv)
    exact r5 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 r).mp five))
  rcases quadratic_ratio_order (by decide : Nat.Prime 5) (by decide) hr r3 unit sum nt with
    ⟨h,h5⟩ | ⟨h,h5⟩
  · exact Or.inl ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (by omega) h5)
  · exact Or.inr ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (by omega) h5)

/-- Two distinct primes occur in the unramified quintic base. One occurs
in the linear fifth root and the other in the quadratic fifth root. -/
theorem two_primes_on_unramified_quintic {a b c : ℕ} (ha : 0<a) (hb : 0<b)
    (ac : a.Coprime c) (he : a^3+b^5=c^3) (unram : ¬3∣c-a) :
    ∃ u v r q : ℕ, b=u*v ∧ c-a=u^5 ∧ c^2+c*a+a^2=v^5 ∧ u.Coprime v ∧
      r.Prime ∧ r∣u ∧ (r=5 ∨ 15∣r-1 ∨ 15∣r+1) ∧ q.Prime ∧ q∣v ∧ 15∣q-1 ∧ r≠q := by
  obtain ⟨d,u,v,_,hu,_,ca,_,uv,raw | raw⟩ := split_cube_fifth hb ac he
  · obtain ⟨dn,hd,hf,df,bv⟩ := raw
    obtain ⟨z,_,zn,tz⟩ := unramified_quintic_trace df hd hf
    obtain ⟨_,_,lt,_,_⟩ := trace_bounds ha hu df hd hf
    have ltN : u^2<v := by exact_mod_cast lt
    obtain ⟨r,hr,ru,rs⟩ := signed_fifth_prime uv (fun h => dn (hd ▸ dvd_pow h (by decide))) hu (by omega) ltN.ne' zn tz
    obtain ⟨t,_,bound,sparse⟩ := sparse_divisor_bound ha hu uv df hd hf
    have qm : ∃ q, Nat.Prime q ∧ q∣v ∧ 15∣q-1 := by
      by_contra! no
      have sm := (sparse v dvd_rfl no).2
      nlinarith [Nat.mul_le_mul_right v bound]
    obtain ⟨q,hq,qv,q15⟩ := qm
    refine ⟨u,v,r,q,bv,by simpa [ca] using hd,?_,uv,hr,ru,rs,hq,qv,q15,?_⟩
    · rw [ca,←hf,quad]; ring
    · rintro rfl
      exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru qv) uv
  · exact (unram (by simpa [ca] using raw.1)).elim

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem order_on_signed_prime_power_layer {x y : ℤ} {b p k : ℕ} (L : SignedPowerLayer x y b (p^(k+1)))
    (pp : p.Prime) (p5 : 5≤p) :
    ∃ q : ℕ, q.Prime ∧ q∣L.v ∧ 6*p^(k+1)∣q-1 ∧
      orderOf ((L.u:ZMod q)*(tr L.z:ZMod q)⁻¹)=p^(k+1) := by
  let m := p^k
  let U := L.u^m
  let V := L.v^m
  let Z := L.z^m
  have mp : 0 < m := Nat.pow_pos pp.pos
  have hp : p^(k+1)=m*p := pow_succ _ _
  have expZ (a : ℤ) : a^(p^(k+1))=(a^m)^p :=
    (congrArg (a^·) hp).trans (pow_mul _ _ _)
  have expE (a : E) : a^(p^(k+1))=(a^m)^p :=
    (congrArg (a^·) hp).trans (pow_mul _ _ _)
  have norm : Z.norm=(V:ℤ) := by simp [Z,V,map_pow,L.norm]
  have trp : tr (Z^p)=(U:ℤ)^p := by
    calc tr (Z^p) = tr (L.z^(p^(k+1))) := congrArg tr (expE L.z).symm
         _ = _ := L.power_trace.trans (by simpa [U] using expZ (L.u:ℤ))
  have linear : x+y=(U:ℤ)^p := L.linear.trans (by simpa [U] using expZ (L.u:ℤ))
  have quad : x^2-x*y+y^2=(V:ℤ)^p := L.quadratic.trans (by simpa [V] using expZ (L.v:ℤ))
  have vp : 0<V := Nat.pow_pos L.v_pos
  have arch : U^2<2*V := signed_power_size vp (by omega) linear quad
  have v1 : 1<V := by
    by_contra! low
    have ev : V=1 := by omega
    have vl : L.v=1 := (Nat.pow_left_inj mp.ne').mp (by simpa only [one_pow] using ev)
    have uu : U=1 := by
      have un := Nat.pow_pos (n:=m) L.u_pos
      rw [ev] at arch
      dsimp [U] at *
      nlinarith
    have ul : L.u=1 := (Nat.pow_left_inj mp.ne').mp (by simpa only [one_pow] using uu)
    exact L.distinct (by rw [vl,ul]; norm_num)
  have no3 : ¬3∣U := fun h => L.no_three (Nat.prime_three.dvd_of_dvd_pow h)
  have cop : U.Coprime V := (L.cop.pow_left m).pow_right m
  have mark (q : ℕ) (hq : q.Prime) (qV : q∣V) := L.split q hq (hq.dvd_of_dvd_pow qV)
  obtain ⟨q,hq,qV,qno,qeq⟩ := norm_prime_on_trace_all pp p5 cop
    (Nat.pow_pos L.u_pos) arch v1 no3 mark norm trp
  have qv := hq.dvd_of_dvd_pow qV
  have qui := fun h => (Nat.not_coprime_of_dvd_of_dvd hq.one_lt h qv) L.cop
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨pp⟩
  have un : (L.u:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qui
  have dm := trace_mod_norm L.z mp
  rw [L.norm] at dm
  have dmt := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((by exact_mod_cast qv : (q:ℤ)∣(L.v:ℤ)).trans dm)
  push_cast at dmt
  have same : (tr Z:ZMod q)=(tr L.z:ZMod q)^m := sub_eq_zero.mp dmt
  have ecast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qeq
  have ncast := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp qno
  dsimp only [U] at ecast ncast
  push_cast at ecast ncast
  rw [same] at ecast ncast
  have e := sub_eq_zero.mp ecast
  have tn : (tr L.z:ZMod q)≠0 := by
    intro zero
    rw [zero,zero_pow mp.ne',zero_pow pp.ne_zero] at e
    exact pow_ne_zero _ (pow_ne_zero _ un) e
  let r := (L.u:ZMod q)/(tr L.z:ZMod q)
  have rp : r^(p^(k+1))=1 := by
    rw [hp,pow_mul,show r=(L.u:ZMod q)/(tr L.z:ZMod q) from rfl,div_pow,div_pow,
      div_eq_iff (pow_ne_zero _ (pow_ne_zero _ tn)),one_mul,e]
  have neg : r^(p^k)≠1 := by
    intro hh
    apply ncast
    apply sub_eq_zero.mpr
    change ((L.u:ZMod q)/(tr L.z:ZMod q))^m=1 at hh
    rw [div_pow,div_eq_iff (pow_ne_zero _ tn),one_mul] at hh
    exact hh
  have ord : orderOf r=p^(k+1) := orderOf_eq_prime_pow neg rp
  have full := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (div_ne_zero un tn))
  have third := L.split q hq qv
  have qo : Odd q := hq.odd_of_ne_two (by rintro rfl; norm_num at third)
  have two : 2∣q-1 := by obtain ⟨j,hj⟩ := qo; omega
  have six := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd two third
  have c6 : (6:ℕ).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using h) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)).symm
  exact ⟨q,hq,qv,(c6.pow_right _).mul_dvd_of_dvd_of_dvd six full,by simpa [r,div_eq_mul_inv] using ord⟩

/-- For each prime-power mark in the exponent of an unramified signed
cubic sum, the quadratic root supplies a prime congruent to one modulo
six times that entire prime power. -/
theorem signed_cubic_all_prime_power_marks {x y : ℤ} {b N p k : ℕ}
    (xn : x≠0) (yn : y≠0) (bb : 0<b) (xy : IsCoprime x y)
    (eq : x^3+y^3=(b:ℤ)^N) (no3 : ¬(3:ℤ)∣x+y) (pp : p.Prime) (p5 : 5≤p)
    (divide : p^(k+1)∣N) :
    ∃ q : ℕ, q.Prime ∧ q∣b ∧ 6*p^(k+1)∣q-1 := by
  obtain ⟨h,hh⟩ := divide
  let B := b^h
  have eq' : x^3+y^3=(B:ℤ)^(p^(k+1)) := by
    rw [eq,hh,Nat.mul_comm,pow_mul]; dsimp [B]
  have p6 : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)
  obtain ⟨L⟩ := signed_power_layer xn yn (Nat.pow_pos bb (n:=h)) xy eq' no3
    (p6.pow_left _) ((pp.odd_of_ne_two (by omega)).pow)
  obtain ⟨q,qp,qv,qo,_⟩ := order_on_signed_prime_power_layer L pp p5
  exact ⟨q,qp,qp.dvd_of_dvd_pow (show q∣b^h by rw [L.base]; exact dvd_mul_of_dvd_right qv _),qo⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- Projection from an exponent layer to a positive divisor of that exponent. -/
def SignedPowerLayer.project {x y : ℤ} {b n d h : ℕ}
    (L : SignedPowerLayer x y b n) (nh : n=h*d) (hp : 0<h) :
    SignedPowerLayer x y (b^h) d where
  u := L.u^h
  v := L.v^h
  z := L.z^h
  u_pos := Nat.pow_pos L.u_pos
  v_pos := Nat.pow_pos L.v_pos
  cop := (L.cop.pow_left _).pow_right _
  no_three dv := L.no_three (Nat.prime_three.dvd_of_dvd_pow dv)
  base := (congrArg (·^h) L.base).trans (mul_pow _ _ _)
  linear := by simpa only [Nat.cast_pow,←pow_mul,←nh] using L.linear
  quadratic := by simpa only [Nat.cast_pow,←pow_mul,←nh] using L.quadratic
  distinct e := L.distinct ((Nat.pow_left_inj hp.ne').mp (e.trans (pow_right_comm _ _ _)))
  norm := by rw [map_pow,L.norm,Nat.cast_pow]
  power_trace := by simpa only [Nat.cast_pow,←pow_mul,←nh] using L.power_trace
  split q hq dv := L.split q hq (hq.dvd_of_dvd_pow dv)

private theorem collect_marks {d v : ℕ} (dc : d.Coprime 6) (d1 : 1<d)
    (vp : 0<v) (marks : ∀ p k : ℕ, p.Prime → 5≤p → p^(k+1)∣d →
      ∃ q : ℕ, q.Prime ∧ q∣v ∧ 6*p^(k+1)∣q-1) :
    6*d∣v.primeFactors.lcm (fun q => q-1) ∧ 6*d < ∏ q ∈ v.primeFactors, q := by
  let c := v.primeFactors.lcm (fun q => q-1)
  have large (p : ℕ) (pp : p.Prime) (pd : p∣d) : 5≤p := by
    by_contra! hi
    have p2 := pp.two_le
    interval_cases p
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
    · norm_num at pp
  have order (p k : ℕ) (pp : p.Prime) (pd : p^(k+1)∣d) :
      ∃ q∈v.primeFactors, 6*p^(k+1)∣q-1 := by
    have dp : p∣d := (dvd_pow_self p (by omega : k+1≠0)).trans pd
    obtain ⟨q,hq,qv,qo⟩ := marks p k pp (large p pp dp) pd
    exact ⟨q,hq.mem_primeFactors qv vp.ne',qo⟩
  have dc' : d∣c := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pd
    obtain _|k := k
    · simp
    obtain ⟨q,qv,qo⟩ := order p k pp pd
    exact ((dvd_mul_left (p^(k+1)) 6).trans qo).trans (Finset.dvd_lcm qv)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have pd1 : p^(0+1)∣d := by simpa using pd
  obtain ⟨q,qv,qo⟩ := order p 0 pp pd1
  have sc : 6∣c := ((dvd_mul_right 6 (p^(0+1))).trans qo).trans (Finset.dvd_lcm qv)
  have full := dc.symm.mul_dvd_of_dvd_of_dvd sc dc'
  have pos (r : ℕ) (hr : r∈v.primeFactors) : 0<r-1 := by
    have := (Nat.prime_of_mem_primeFactors hr).one_lt
    omega
  refine ⟨full,?_⟩
  apply lt_of_le_of_lt (Nat.le_of_dvd (Finset.prod_pos pos)
    (full.trans (v.primeFactors.lcm_dvd_prod (fun r => r-1))))
  exact Finset.prod_lt_prod_of_nonempty pos (fun r hr => Nat.sub_lt (Nat.pos_of_mem_primeFactors hr)
    (by decide : 0<1)) ⟨q,qv⟩

/-- All prime-power exponent marks collect in the least common multiple belonging
to the single quadratic norm factor, even if one prime supplies several orders. -/
theorem signed_layer_exponent_bound {x y : ℤ} {b n d : ℕ}
    (L : SignedPowerLayer x y b n) (np : 0<n) (dc : d.Coprime 6) (d1 : 1<d) (dd : d∣n) :
    6*d∣L.v.primeFactors.lcm (fun q => q-1) ∧ 6*d < ∏ q ∈ L.v.primeFactors, q := by
  apply collect_marks dc d1 L.v_pos
  intro p k pp p5 pk
  obtain ⟨h,hh⟩ := pk.trans dd
  have hp : 0<h := Nat.pos_of_ne_zero (fun eq0 => np.ne' (by simpa [eq0] using hh))
  let S := L.project (hh.trans (Nat.mul_comm _ _)) hp
  obtain ⟨q,qp,qv,qo,-⟩ := order_on_signed_prime_power_layer S pp p5
  exact ⟨q,qp,qp.dvd_of_dvd_pow qv,qo⟩

/-- A reduced signed cubic sum of exponent coprime to six forces its quadratic
factor root to exceed six times that exponent already in its squarefree kernel. -/
theorem signed_cubic_exponent_bound {x y : ℤ} {b n : ℕ}
    (xn : x≠0) (yn : y≠0) (bb : 0<b) (xy : IsCoprime x y)
    (eq : x^3+y^3=(b:ℤ)^n) (no3 : ¬(3:ℤ)∣x+y) (nc : n.Coprime 6) (n1 : 1<n) :
    ∃ u v : ℕ, b=u*v ∧ x+y=(u:ℤ)^n ∧ x^2-x*y+y^2=(v:ℤ)^n ∧ u.Coprime v ∧
      (6*n∣v.primeFactors.lcm (fun q => q-1)) ∧ 6*n < ∏ q ∈ v.primeFactors, q ∧
      6*n<v := by
  have no2 : ¬2∣n := fun d =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) d (by decide)) nc
  obtain ⟨L⟩ := signed_power_layer xn yn bb xy eq no3 nc (by exact Nat.odd_iff.mpr (by omega))
  obtain ⟨a,c⟩ := signed_layer_exponent_bound L (by omega) nc n1 dvd_rfl
  exact ⟨L.u,L.v,L.base,L.linear,L.quadratic,L.cop,a,c,
    c.trans_le (Nat.le_of_dvd L.v_pos L.v.prod_primeFactors_dvd)⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem signed_layer_weighted_bound {x y : ℤ} {b n d : ℕ}
    (L : SignedPowerLayer x y b n) (np : 0<n) (dc : d.Coprime 6) (d1 : 1<d) (dd : d∣n) :
    d∣L.v.primeFactors.lcm (fun q => (q-1)/6) ∧
      (6^L.v.primeFactors.card*d∣∏ q ∈ L.v.primeFactors, (q-1)) ∧
      6^L.v.primeFactors.card*d < ∏ q ∈ L.v.primeFactors, q := by
  let s := L.v.primeFactors
  let c := s.lcm (fun q => (q-1)/6)
  have split (q : ℕ) (hq : q∈s) : 6∣q-1 := by
    have qp := Nat.prime_of_mem_primeFactors hq
    have third := L.split q qp (Nat.dvd_of_mem_primeFactors hq)
    have odd := qp.odd_of_ne_two (by rintro rfl; norm_num at third)
    have two : 2∣q-1 := by obtain ⟨j,hj⟩ := odd; omega
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd two third
  have eq (q : ℕ) (hq : q∈s) : 6*((q-1)/6)=q-1 := Nat.mul_div_cancel' (split q hq)
  obtain ⟨full,rad⟩ := signed_layer_exponent_bound L np dc d1 dd
  have big : s.lcm (fun q => q-1)∣6*c := by
    apply Finset.lcm_dvd
    intro q hq
    rw [←eq q hq]
    exact Nat.mul_dvd_mul_left 6 (Finset.dvd_lcm hq)
  have use : d∣c := (Nat.mul_dvd_mul_iff_left (by decide : 0<6)).mp (full.trans big)
  have transform : ∏ q ∈ s, (q-1) = 6^s.card*(∏ q ∈ s, (q-1)/6) := by
    calc _ = ∏ q ∈ s, 6*((q-1)/6) := Finset.prod_congr rfl (fun q hq => (eq q hq).symm)
         _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have dp : 6^s.card*d ∣ ∏ q ∈ s, (q-1) := by
    rw [transform]
    exact Nat.mul_dvd_mul_left _ (use.trans (s.lcm_dvd_prod _))
  refine ⟨use,dp,?_⟩
  have pos (q : ℕ) (hq : q∈s) : 0<q-1 := by
    have := (Nat.prime_of_mem_primeFactors hq).one_lt
    omega
  have nonempty : s.Nonempty := by
    by_contra! h
    change 6*d<∏ q ∈ s, q at rad
    rw [h,Finset.prod_empty] at rad
    omega
  apply lt_of_le_of_lt (Nat.le_of_dvd (Finset.prod_pos pos) dp)
  exact Finset.prod_lt_prod_of_nonempty pos (fun q hq =>
    Nat.sub_lt (Nat.pos_of_mem_primeFactors hq) (by decide : 0<1)) nonempty

/-- In the unramified chamber, every distinct prime in the quadratic root contributes
a factor of six to the necessary squarefree base height. -/
theorem signed_cubic_weighted_exponent_bound {x y : ℤ} {b n : ℕ}
    (xn : x≠0) (yn : y≠0) (bb : 0<b) (xy : IsCoprime x y)
    (eq : x^3+y^3=(b:ℤ)^n) (no3 : ¬(3:ℤ)∣x+y) (nc : n.Coprime 6) (n1 : 1<n) :
    ∃ u v : ℕ, b=u*v ∧ x+y=(u:ℤ)^n ∧ x^2-x*y+y^2=(v:ℤ)^n ∧ u.Coprime v ∧
      (n∣v.primeFactors.lcm (fun q => (q-1)/6)) ∧
      6^v.primeFactors.card*n < ∏ q ∈ v.primeFactors, q := by
  have no2 : ¬2∣n := fun d =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) d (by decide)) nc
  obtain ⟨L⟩ := signed_power_layer xn yn bb xy eq no3 nc (Nat.odd_iff.mpr (by omega))
  obtain ⟨a,-,c⟩ := signed_layer_weighted_bound L (by omega) nc n1 dvd_rfl
  exact ⟨L.u,L.v,L.base,L.linear,L.quadratic,L.cop,a,c⟩

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The odd trace divided by its linear factor, expanded modulo the square
of the initial trace. -/
theorem odd_trace_factor (z : E) (n : ℕ) : ∃ j : ℤ,
    tr (z^(2*n+1))=tr z*((2*n+1:ℤ)*(-z.norm)^n+(tr z)^2*j) := by
  let P (n : ℕ) := ∃ k j : ℤ, tr (z^(2*n))=2*(-z.norm)^n+(tr z)^2*k ∧
    tr (z^(2*n+1))=tr z*((2*n+1:ℤ)*(-z.norm)^n+(tr z)^2*j)
  suffices P n by obtain ⟨-,j,-,h⟩ := this; exact ⟨j,h⟩
  induction n with
  | zero =>
    refine ⟨0,0,?_,?_⟩ <;> norm_num [show tr (1:E)=2 by rfl]
  | succ n ih =>
    obtain ⟨k,j,he,ho⟩ := ih
    let K := (2*n+1:ℤ)*(-z.norm)^n+(tr z)^2*j-z.norm*k
    refine ⟨K,K-z.norm*j,?_,?_⟩
    · have recu := trace_recurrence z (2*n)
      rw [he,ho] at recu
      change tr (z^(2*(n+1)))=_
      rw [show 2*(n+1)=2*n+2 by omega,recu]; dsimp [K]; rw [pow_succ]; ring
    · have re0 := trace_recurrence z (2*n)
      have re1 := trace_recurrence z (2*n+1)
      change tr (z^(2*n+3))=tr z*tr (z^(2*n+2))-z.norm*tr (z^(2*n+1)) at re1
      rw [re0,he,ho] at re1
      change tr (z^(2*(n+1)+1))=_
      rw [show 2*(n+1)+1=2*n+3 by omega,re1]; dsimp [K]; rw [pow_succ]; ring

private theorem trace_cofactor_large {u v p : ℕ} {z : E} (p5 : 5≤p)
    (u2 : 2≤u) (small : v<u^2) (zn : z.norm=(v:ℤ)) (R : ℤ)
    (e : (u:ℤ)^p=tr z*R) : p<R.natAbs := by
  have tb := trace_norm_bound z
  rw [zn] at tb
  have su : (v:ℤ)<(u:ℤ)^2 := by exact_mod_cast small
  have lt : (tr z).natAbs<2*u := by
    have nn : (0:ℤ)≤|(tr z)| := abs_nonneg _
    have sqA := sq_abs (tr z)
    have : |tr z|<2*(u:ℤ) := by nlinarith
    exact_mod_cast (by simpa using this : ((tr z).natAbs:ℤ)<2*(u:ℤ))
  have prod : u^p=(tr z).natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs e
  have base (i : ℕ) : 2*(i+5)≤(2:ℕ)^(i+4) := by
    induction i with
    | zero => decide
    | succ i ih =>
      change 2*(i+6)≤2^(i+5)
      rw [show i+5=(i+4)+1 by omega,pow_succ]
      omega
  obtain ⟨i,hi⟩ : ∃ i : ℕ, p=i+5 := ⟨p-5,by omega⟩
  have exp : 2*p≤u^(i+4) := (hi ▸ base i).trans (Nat.pow_le_pow_left u2 _)
  by_contra! smallR
  have order : (tr z).natAbs*R.natAbs ≤ (tr z).natAbs*p := Nat.mul_le_mul_left _ smallR
  have strict := Nat.mul_lt_mul_of_pos_right lt (by omega : 0<p)
  have pw : u^p=u^(i+4)*u := by rw [hi,pow_succ]
  have bound := Nat.mul_le_mul_right u exp
  nlinarith

/-- In the positive-sum chamber the linear root contains a prime missing
from the initial trace of each prime-exponent layer. -/
theorem primitive_linear_trace_prime {u v p : ℕ} {z : E} (pp : p.Prime)
    (p5 : 5≤p) (u2 : 2≤u) (small : v<u^2) (uv : u.Coprime v)
    (norm : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ ¬(r:ℤ)∣tr z := by
  obtain ⟨i,hi⟩ := pp.odd_of_ne_two (by omega)
  have ii : 2*i+1=p := by omega
  have ci : (2*i+1:ℤ)=p := by exact_mod_cast ii
  obtain ⟨j,eq⟩ := odd_trace_factor z i
  rw [ii,ci,trp,norm] at eq
  let R := (p:ℤ)*(-(v:ℤ))^i+(tr z)^2*j
  change (u:ℤ)^p=tr z*R at eq
  have big := trace_cofactor_large p5 u2 small norm R eq
  have factor : u^p=(tr z).natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs eq
  have on_u (r : ℕ) (hr : r.Prime) (hR : r∣R.natAbs) : r∣u :=
    hr.dvd_of_dvd_pow (factor ▸ dvd_mul_of_dvd_right hR _)
  by_contra! none
  have only (r : ℕ) (hr : r.Prime) (hR : r∣R.natAbs) : r=p := by
    have ru := on_u r hr hR
    have rt := none r hr ru
    have rR : (r:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using hR)
    have rv : ¬r∣v := fun dv => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru dv) uv
    have pri := Nat.prime_iff_prime_int.mp hr
    have dt : (r:ℤ)∣(tr z)^2*j := dvd_mul_of_dvd_left (rt.trans (dvd_pow_self _ (by decide : 2≠0))) _
    have dp : (r:ℤ)∣(p:ℤ)*(-(v:ℤ))^i := by
      dsimp only [R] at rR
      exact (dvd_add_left dt).mp rR
    rcases pri.dvd_mul.mp dp with d|d
    · exact (Nat.prime_dvd_prime_iff_eq hr pp).mp (by exact_mod_cast d)
    · exact False.elim (rv (by exact_mod_cast (dvd_neg.mp (pri.dvd_of_dvd_pow d))))
  obtain ⟨r,hr,hrR⟩ := Nat.exists_prime_and_dvd (by omega : R.natAbs≠1)
  obtain rfl := only r hr hrR
  have pt := none r hr (on_u r hr hrR)
  have pu := on_u r hr hrR
  have pv : ¬r∣v := fun dv => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt pu dv) uv
  obtain ⟨h,hh⟩ := hrR
  have h1 : h≠1 := by rintro rfl; omega
  obtain ⟨s,hs,sh⟩ := Nat.exists_prime_and_dvd h1
  have sr := only s hs (hh ▸ dvd_mul_of_dvd_right sh _)
  subst s
  have sqR : r^2∣R.natAbs := by rw [hh,sq]; exact Nat.mul_dvd_mul_left _ sh
  have rR : (r:ℤ)^2∣R := Int.natAbs_dvd_natAbs.mp (by simpa using sqR)
  have tsq : (r:ℤ)^2∣(tr z)^2*j := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pt _) _
  have dp : (r:ℤ)^2∣(r:ℤ)*(-(v:ℤ))^i := (dvd_add_left tsq).mp rR
  rw [sq] at dp
  have d := (mul_dvd_mul_iff_left (by exact_mod_cast hr.ne_zero : (r:ℤ)≠0)).mp dp
  exact pv (by exact_mod_cast (dvd_neg.mp ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow d)))

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The exact order at a prime-power level in the norm-one group of a
reduced Eisenstein algebra divides the signed predecessor of the prime. -/
theorem quadratic_ratio_order_power {p k r : ℕ} (pp : p.Prime) (po : Odd p) (hr : r.Prime)
    (r3 : r≠3) {z : EMod r} (zu : IsUnit z)
    (zero : z^(p^(k+1))+(star z)^(p^(k+1))=0)
    (diff : z^(p^k)+(star z)^(p^k)≠0) :
    (r%3=1 ∧ p^(k+1)∣r-1) ∨ (r%3=2 ∧ p^(k+1)∣r+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let U := zu.unit
  let W : (EMod r)ˣ := -U/star U
  have Uval : (U:EMod r)=z := zu.unit_spec
  have scale : W*star U= -U := by simp [W]
  have test (m : ℕ) (odd : Odd m) : W^m=1 ↔ z^m+(star z)^m=0 := by
    constructor
    · intro e
      have raw := congrArg (fun V : (EMod r)ˣ => V^m) scale
      simp only [mul_pow,e,one_mul,odd.neg_pow] at raw
      have s := congrArg (fun V : (EMod r)ˣ => (V:EMod r)) raw
      change (star (U:EMod r))^m= -(U:EMod r)^m at s
      rw [Uval] at s
      rw [s,add_neg_cancel]
    · intro e
      apply mul_right_cancel (b:=(star U)^m)
      rw [←mul_pow,scale,one_mul,odd.neg_pow]
      apply Units.ext
      change -((U:EMod r)^m)=(star (U:EMod r))^m
      rw [Uval]
      linear_combination -e
  have ord := orderOf_eq_prime_pow (mt (test _ po.pow).mp diff) ((test _ po.pow).mpr zero)
  have sW : star W=W⁻¹ := by
    have sn (V : (EMod r)ˣ) : star (-V)= -star V := by
      apply Units.ext
      change star (-(V:EMod r))= -star (V:EMod r)
      rw [star_neg]
    simp only [W,star_div,sn,star_star,neg_div,inv_neg,inv_div]
  have nd : ¬3∣r := fun h => r3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h).symm)
  have hmod : r%3=1 ∨ r%3=2 := by omega
  have fr := quadratic_frobenius hr (W:EMod r)
  rcases hmod with h|h
  · left
    refine ⟨h,?_⟩
    have he : W^r=W := Units.ext (fr.1 h)
    have ep : W^(r-1)=1 := by
      apply mul_right_cancel (b:=W)
      rw [one_mul,←pow_succ,Nat.sub_add_cancel (by have := hr.two_le; omega),he]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep
  · right
    refine ⟨h,?_⟩
    have he : W^r=star W := Units.ext (fr.2 h)
    have ep : W^(r+1)=1 := by rw [pow_succ,he,sW,inv_mul_cancel]
    exact ord ▸ orderOf_dvd_of_pow_eq_one ep

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem positive_chamber {x y : ℤ} {b n : ℕ} (L : SignedPowerLayer x y b n)
    (xp : 0<x) (yp : 0<y) : 2≤L.u ∧ L.v<L.u^2 := by
  constructor
  · by_contra! low
    have pos := L.u_pos
    have one : L.u=1 := by omega
    have eq := L.linear
    rw [one,Nat.cast_one,one_pow] at eq
    omega
  · have less : (L.v:ℤ)^n < ((L.u:ℤ)^2)^n := by
      rw [pow_right_comm,←L.linear,←L.quadratic]
      nlinarith [mul_pos xp yp]
    have ln : L.v^n<(L.u^2)^n := by exact_mod_cast less
    by_contra! big
    exact (Nat.pow_le_pow_left big n).not_gt ln

/-- A second, disjoint prime of full prime-power order occurs in the
linear root of a primitive positive sum of two cubes. Its sign is determined
by its splitting in the Eisenstein integers. -/
theorem positive_linear_order_on_layer {x y : ℤ} {b p k : ℕ}
    (L : SignedPowerLayer x y b (p^(k+1))) (xp : 0<x) (yp : 0<y) (pp : p.Prime) (p5 : 5≤p) :
    ∃ r : ℕ, r.Prime ∧ r∣L.u ∧
      ((r%3=1 ∧ 6*p^(k+1)∣r-1) ∨ (r%3=2 ∧ 6*p^(k+1)∣r+1)) := by
  let m := p^k
  let U := L.u^m
  let V := L.v^m
  let Z := L.z^m
  have mp : 0 < m := Nat.pow_pos pp.pos
  have pk : p^(k+1)=m*p := pow_succ _ _
  have powE (z : E) : z^(p^(k+1))=(z^m)^p := (congrArg (z^·) pk).trans (pow_mul _ _ _)
  have powZ (a : ℤ) : a^(p^(k+1))=(a^m)^p := (congrArg (a^·) pk).trans (pow_mul _ _ _)
  have norm : Z.norm=(V:ℤ) := by simp [Z,V,map_pow,L.norm]
  have trp : tr (Z^p)=(U:ℤ)^p := by
    calc tr (Z^p)=tr (L.z^(p^(k+1))) := congrArg tr (powE L.z).symm
         _ = _ := L.power_trace.trans (by simpa [U] using powZ (L.u:ℤ))
  obtain ⟨u2,vsmall⟩ := positive_chamber L xp yp
  have U2 : 2≤U := u2.trans (Nat.le_of_dvd (Nat.pow_pos L.u_pos) (dvd_pow_self _ mp.ne'))
  have sm : V<U^2 := (Nat.pow_lt_pow_left vsmall mp.ne').trans_eq (pow_right_comm _ _ _)
  have cop : U.Coprime V := (L.cop.pow_left m).pow_right m
  obtain ⟨r,hr,rU,nt⟩ := primitive_linear_trace_prime pp p5 U2 sm cop norm trp
  have ru := hr.dvd_of_dvd_pow rU
  have r3 : r≠3 := by rintro rfl; exact L.no_three ru
  let : Fact r.Prime := ⟨hr⟩
  have nv : (L.v:ZMod r)≠0 := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru ((ZMod.natCast_eq_zero_iff _ _).mp h)) L.cop
  have unit : IsUnit (reduceE r L.z) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [reduced_norm,L.norm,Int.cast_natCast]
    exact isUnit_iff_ne_zero.mpr nv
  have sum : (reduceE r L.z)^(p^(k+1))+(star (reduceE r L.z))^(p^(k+1))=0 := by
    have h := reduced_trace r (L.z^(p^(k+1)))
    rw [map_pow,star_pow,L.power_trace,Int.cast_pow,Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr ru,zero_pow (pow_ne_zero _ pp.ne_zero),map_zero] at h
    exact h
  have nz : (reduceE r L.z)^m+(star (reduceE r L.z))^m≠0 := by
    have h := reduced_trace r (L.z^m)
    rw [map_pow,star_pow] at h
    rw [h]; intro e
    apply nt
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact QuadraticAlgebra.algebraMap_inj.mp (e.trans (map_zero _).symm)
  have c6 : (6:ℕ).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)).symm
  have pbig : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
    (dvd_pow_self _ (by omega : k+1≠0)))
  refine ⟨r,hr,ru,?_⟩
  rcases quadratic_ratio_order_power pp (pp.odd_of_ne_two (by omega)) hr r3 unit sum nz with
    ⟨h,rd⟩ | ⟨h,rd⟩
  · left; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    have odd := hr.odd_of_ne_two (by rintro rfl; norm_num at h)
    obtain ⟨j,hj⟩ := odd
    omega
  · right; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    have odd := hr.odd_of_ne_two (by rintro rfl; have := Nat.le_of_dvd (by decide : 0<2+1) rd; omega)
    obtain ⟨j,hj⟩ := odd
    omega

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

def eisensteinOmega : E := ⟨0,1⟩

def rotatedTraceNorm (u : ℕ) (z : E) (k : ℕ) : ℤ :=
  ((u:E)-eisensteinOmega^k*z).norm

theorem rotated_formula (u : ℕ) (z : E) :
    rotatedTraceNorm u z 1=(u:ℤ)^2+u*(z.re+z.im)+z.norm ∧
    rotatedTraceNorm u z 2=(u:ℤ)^2+u*(z.re-2*z.im)+z.norm := by
  constructor <;> simp only [rotatedTraceNorm,eisensteinOmega,pow_one,pow_two,eis_norm,
    QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

theorem rotated_product (u : ℕ) (z : E) :
    rotatedTraceNorm u z 1*rotatedTraceNorm u z 2 =
      ((u:ℤ)^2+z.norm)^2+u*tr z*((u:ℤ)^2+z.norm)+(u:ℤ)^2*((tr z)^2-3*z.norm) := by
  rw [(rotated_formula u z).1,(rotated_formula u z).2,eis_norm]
  dsimp only [tr]
  ring

/-- Neither rotated norm has a prime dividing the base of the primitive
positive cubic power. At least one of them is nontrivial. -/
theorem signed_layer_rotated_norms_off_base {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) :
    let R := rotatedTraceNorm L.u L.z 1
    let S := rotatedTraceNorm L.u L.z 2
    1<R*S ∧ C.Coprime (R*S).natAbs := by
  let R := rotatedTraceNorm L.u L.z 1
  let S := rotatedTraceNorm L.u L.z 2
  obtain ⟨ug,sm⟩ := positive_chamber L xp yp
  have u2 : (2:ℤ)≤L.u := by exact_mod_cast ug
  have ns (i : ℕ) : 0<rotatedTraceNorm L.u L.z i := by
    apply eis_norm_pos
    intro zero
    have eq := sub_eq_zero.mp zero
    have no := congrArg QuadraticAlgebra.norm eq
    have uN : (L.u:E).norm=(L.u:ℤ)^2 := by
      simp
    have om : eisensteinOmega.norm=1 := by decide
    rw [uN,map_mul,map_pow,om,one_pow,one_mul,L.norm] at no
    exact L.distinct (by exact_mod_cast no.symm)
  have posR : 0<R := ns 1
  have posS : 0<S := ns 2
  have rs : R+S=2*(L.u:ℤ)^2+(L.u:ℤ)*tr L.z+2*L.z.norm := by
    rw [show R=_ from (rotated_formula L.u L.z).1,show S=_ from (rotated_formula L.u L.z).2]
    dsimp only [tr]
    ring
  have big : 1<R*S := by
    have tb := trace_norm_bound L.z
    have hsum : 2<R+S := by nlinarith only [tb,rs,sq_nonneg ((L.u:ℤ)+tr L.z),u2]
    nlinarith only [mul_nonneg (by omega : 0≤R-1) (by omega : 0≤S-1),hsum]
  refine ⟨big,?_⟩
  by_contra no
  obtain ⟨q,qq,qc,qd⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
  have zdiv : (q:ℤ)∣R*S := Int.natAbs_dvd_natAbs.mp (by simpa using qd)
  let : Fact q.Prime := ⟨qq⟩
  have hit := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zdiv
  have prod := rotated_product L.u L.z
  change R*S=_ at prod
  rw [prod,L.norm] at hit
  push_cast at hit
  rw [L.base] at qc
  rcases qq.dvd_mul.mp qc with qu|qv
  · have xu := (ZMod.natCast_eq_zero_iff _ _).mpr qu
    have vv : (L.v:ZMod q)≠0 := fun h =>
      (Nat.not_coprime_of_dvd_of_dvd qq.one_lt qu ((ZMod.natCast_eq_zero_iff _ _).mp h)) L.cop
    simp [xu,vv] at hit
  · let X := (L.u:ZMod q)
    let Y := (tr L.z:ZMod q)
    have xu : X≠0 := fun h =>
      (Nat.not_coprime_of_dvd_of_dvd qq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp h) qv) L.cop
    have zv := (ZMod.natCast_eq_zero_iff _ _).mpr qv
    simp only [zv,add_zero,mul_zero,sub_zero] at hit
    change (X^2)^2+X*Y*X^2+X^2*Y^2=0 at hit
    have rel : X^2+X*Y+Y^2=0 := (mul_eq_zero.mp
      (show X^2*(X^2+X*Y+Y^2)=0 by linear_combination hit)).resolve_left (pow_ne_zero _ xu)
    have trp := trace_mod_norm L.z pp.pos
    rw [L.norm,L.power_trace] at trp
    have d := (show (q:ℤ)∣(L.v:ℤ) by exact_mod_cast qv).trans trp
    have mp := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
    push_cast at mp
    have hp : X^p=Y^p := sub_eq_zero.mp mp
    have yn : Y≠0 := by
      intro zero
      rw [zero,zero_pow pp.ne_zero] at hp
      exact pow_ne_zero _ xu hp
    have h3 : X^3=Y^3 := by linear_combination (X-Y)*rel
    let t := X/Y
    have t3 : t^3=1 := by dsimp only [t]; rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ yn),h3]
    have tp : t^p=1 := by dsimp only [t]; rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ yn),hp]
    have cp := pp.coprime_iff_not_dvd.mpr (show ¬p∣3 by
      intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)
    have one := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr tp) (orderOf_dvd_iff_pow_eq_one.mpr t3)
    rw [cp.gcd_eq_one] at one
    have same := (div_eq_one_iff_eq yn).mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp one) : t=1)
    rw [←same] at rel
    have zero3 : (3:ZMod q)=0 := (mul_eq_zero.mp
      (show (3:ZMod q)*X^2=0 by linear_combination rel)).resolve_right (pow_ne_zero _ xu)
    have q3 := (Nat.prime_dvd_prime_iff_eq qq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff 3 q).mp zero3)
    have split := L.split q qq qv
    rw [q3] at split
    exact (by decide : ¬3∣3-1) split

private theorem rotation_lower_bounds (u : ℕ) (z : E) :
    ((u:ℤ)+tr z)^2≤4*rotatedTraceNorm u z 1 ∧ ((u:ℤ)+tr z)^2≤4*rotatedTraceNorm u z 2 := by
  have first := (rotated_formula u z).1
  have next := (rotated_formula u z).2
  constructor
  ·
    rw [first,eis_norm]
    dsimp only [tr]
    nlinarith only [sq_nonneg ((u:ℤ)+z.im)]
  ·
    rw [next,eis_norm]
    dsimp only [tr]
    nlinarith only [sq_nonneg ((u:ℤ)-z.im)]

/-- When the initial trace is a unit and u is at least four, both
rotations separately have nontrivial norm. -/
theorem unit_trace_rotations_nontrivial {u : ℕ} (z : E) (ug : 4≤u) (unit : tr z=1 ∨ tr z= -1) :
    1<rotatedTraceNorm u z 1 ∧ 1<rotatedTraceNorm u z 2 := by
  obtain ⟨b1,b2⟩ := rotation_lower_bounds u z
  have lo : (4:ℤ)≤u := by exact_mod_cast ug
  rcases unit with h|h <;> rw [h] at b1 b2 <;> constructor <;> nlinarith

private theorem trace_scalar_mod (m : ℕ) (z : E) (a : ZMod m)
    (ht : (tr z:ZMod m)=2*a) (hn : (z.norm:ZMod m)=a^2) (n : ℕ) :
    (tr (z^n):ZMod m)=2*a^n := by
  let P (k : ℕ) := (tr (z^k):ZMod m)=2*a^k
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp [P,show tr (1:E)=2 from rfl]
    · simpa [P] using ht
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    have recu := congrArg (fun t:ℤ => (t:ZMod m)) (trace_recurrence z k)
    push_cast at recu
    change (tr (z^(k+2)):ZMod m)=2*a^(k+2)
    rw [recu,ht,hn,show (tr (z^(k+1)):ZMod m)=_ from ih.2,
      show (tr (z^k):ZMod m)=_ from ih.1]
    ring

private theorem three_not_dvd_first_rotation {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p) :
    ¬3∣(rotatedTraceNorm L.u L.z 1).natAbs := by
  intro dv
  let a : ZMod 3 := L.z.re+L.z.im
  let X : ZMod 3 := L.u
  have c3 : (3:ZMod 3)=0 := by decide
  have ht : (tr L.z:ZMod 3)=2*a := by
    dsimp only [tr,a]; push_cast
    linear_combination -(L.z.im:ZMod 3)*c3
  have hn : (L.z.norm:ZMod 3)=a^2 := by
    rw [eis_norm]; dsimp only [a]; push_cast
    linear_combination -(L.z.re:ZMod 3)*L.z.im*c3
  have hd : (3:ℤ)∣rotatedTraceNorm L.u L.z 1 := Int.natAbs_dvd_natAbs.mp dv
  have hit := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  rw [(rotated_formula L.u L.z).1] at hit
  push_cast at hit
  rw [hn] at hit
  change X^2+X*a+a^2=0 at hit
  have same : X=a := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
    (show (X-a)^2=0 by linear_combination hit-X*a*c3))
  have pw := trace_scalar_mod 3 L.z a ht hn p
  rw [L.power_trace] at pw
  push_cast at pw
  change X^p=2*a^p at pw
  rw [←same] at pw
  have zero : X^p=0 := by linear_combination -pw
  exact (pow_ne_zero p (fun h => L.no_three ((ZMod.natCast_eq_zero_iff _ _).mp h))) zero

/-- All common prime-power precision of the two rotations is bounded by seven. -/
theorem signed_layer_rotated_gcd_dvd_seven {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) :
    Nat.gcd (rotatedTraceNorm L.u L.z 1).natAbs (rotatedTraceNorm L.u L.z 2).natAbs∣7 := by
  let R := rotatedTraceNorm L.u L.z 1
  let S := rotatedTraceNorm L.u L.z 2
  let m := Nat.gcd R.natAbs S.natAbs
  have dr : m∣R.natAbs := Nat.gcd_dvd_left _ _
  have ds : m∣S.natAbs := Nat.gcd_dvd_right _ _
  have no3 : ¬3∣m := fun d => three_not_dvd_first_rotation L (d.trans dr)
  have m3 := (Nat.prime_three.coprime_iff_not_dvd.mpr no3).symm
  have off := (signed_layer_rotated_norms_off_base L xp yp pp pg).2
  have mu : m.Coprime L.u := ((off.coprime_dvd_left
    (show L.u∣C from ⟨L.v,L.base⟩)).coprime_dvd_right
    (dr.trans (show R.natAbs∣(R*S).natAbs by rw [Int.natAbs_mul]; exact dvd_mul_right _ _))).symm
  have drZ : (m:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using dr)
  have dsZ : (m:ℤ)∣S := Int.natAbs_dvd_natAbs.mp (by simpa using ds)
  have dif : R-S=3*(L.u:ℤ)*L.z.im := by
    rw [show R=_ from (rotated_formula L.u L.z).1,show S=_ from (rotated_formula L.u L.z).2]
    ring
  have imd := (m3.mul_right mu).cast (R:=ℤ) |>.dvd_of_dvd_mul_left
    (show (m:ℤ)∣((3*L.u:ℕ):ℤ)*L.z.im by rw [Nat.cast_mul]; exact dif ▸ dvd_sub drZ dsZ)
  have zi := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr imd
  let a : ZMod m := L.z.re
  let X : ZMod m := L.u
  have ht : (tr L.z:ZMod m)=2*a := by simp [tr,a,zi]
  have hn : (L.z.norm:ZMod m)=a^2 := by simp [eis_norm,a,zi]
  have hit := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr drZ
  rw [show R=_ from (rotated_formula L.u L.z).1] at hit
  push_cast at hit
  rw [zi,add_zero,hn] at hit
  change X^2+X*a+a^2=0 at hit
  have cub : X^3=a^3 := by linear_combination (X-a)*hit
  have cubp : (X^p)^3=(a^p)^3 := by
    simpa only [←pow_mul,Nat.mul_comm p 3] using congrArg (·^p) cub
  have pw := trace_scalar_mod m L.z a ht hn p
  rw [L.power_trace] at pw
  push_cast at pw
  change X^p=2*a^p at pw
  have seven : (7:ZMod m)*(X^p)^3=0 := by
    rw [pw] at cubp ⊢
    linear_combination 8*cubp
  have div := (ZMod.natCast_eq_zero_iff (7*(L.u^p)^3) m).mp (by push_cast; exact seven)
  exact ((mu.pow_right p).pow_right 3).dvd_of_dvd_mul_right div

private theorem differing_prime_factors {A B : ℕ} (ap : 0<A) (bp : 0<B)
    (nd : ¬A∣B) : ∃ q, q.Prime ∧ B.factorization q<A.factorization q ∧ q∣A := by
  have no := mt (Nat.factorization_prime_le_iff_dvd ap.ne' bp.ne').mp nd
  push Not at no
  obtain ⟨q,hq,d⟩ := no
  exact ⟨q,hq,d,by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_dvd bad] at d
    omega⟩

/-- When the trace is a unit, the rotations exhibit two distinct auxiliary
primes outside the original base, one from each rotation. -/
theorem signed_layer_unit_trace_two_off_base_primes {x y : ℤ} {C p : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p)
    (unit : tr L.z=1 ∨ tr L.z= -1) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧ q∣(rotatedTraceNorm L.u L.z 1).natAbs ∧
      s∣(rotatedTraceNorm L.u L.z 2).natAbs ∧ ¬q∣C ∧ ¬s∣C := by
  have mark {n : ℕ} (eq : n=p^(0+1)) (M : SignedPowerLayer x y C n) :
      ∃ r : ℕ, r.Prime ∧ r∣M.u ∧ (6*p∣r-1 ∨ 6*p∣r+1) := by
    subst n
    obtain ⟨r,rr,ru,hl|hr⟩ := positive_linear_order_on_layer (k:=0) M xp yp pp pg
    · exact ⟨r,rr,ru,Or.inl (by simpa using hl.2)⟩
    · exact ⟨r,rr,ru,Or.inr (by simpa using hr.2)⟩
  obtain ⟨r,hr,ru,con⟩ := mark (by simp) L
  have ug : 7≤L.u := by
    have bound := Nat.le_of_dvd L.u_pos ru
    rcases con with v|v
    · have := Nat.le_of_dvd (by have := hr.two_le; omega : 0<r-1) v
      omega
    · have := Nat.le_of_dvd (by omega : 0<r+1) v
      omega
  let R := rotatedTraceNorm L.u L.z 1
  let S := rotatedTraceNorm L.u L.z 2
  obtain ⟨b1,b2⟩ := rotation_lower_bounds L.u L.z
  change _≤4*R at b1
  change _≤4*S at b2
  have ui : (7:ℤ)≤L.u := by exact_mod_cast ug
  have both : 7<R ∧ 7<S := by
    rcases unit with h|h <;> rw [h] at b1 b2 <;> constructor <;> nlinarith
  have br : 7<R.natAbs := by omega
  have bs : 7<S.natAbs := by omega
  have gd := Nat.le_of_dvd (by decide : 0<7) (signed_layer_rotated_gcd_dvd_seven L xp yp pp pg)
  change Nat.gcd R.natAbs S.natAbs≤7 at gd
  have nr : ¬R.natAbs∣S.natAbs := by intro h; rw [Nat.gcd_eq_left h] at gd; omega
  have ns : ¬S.natAbs∣R.natAbs := by intro h; rw [Nat.gcd_eq_right h] at gd; omega
  obtain ⟨q,qq,dq,qr⟩ := differing_prime_factors (by omega) (by omega) nr
  obtain ⟨s,ss,ds,sd⟩ := differing_prime_factors (by omega) (by omega) ns
  have off := (signed_layer_rotated_norms_off_base L xp yp pp pg).2
  change C.Coprime (R*S).natAbs at off
  rw [Int.natAbs_mul] at off
  exact ⟨q,s,qq,ss,fun eq => by subst s; omega,qr,sd,
    fun c => (Nat.not_coprime_of_dvd_of_dvd qq.one_lt c (dvd_mul_of_dvd_left qr _)) off,
    fun c => (Nat.not_coprime_of_dvd_of_dvd ss.one_lt c (dvd_mul_of_dvd_right sd _)) off⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

theorem signed_layer_rotated_norm_lt_four {x y : ℤ} {C n : ℕ}
    (L : SignedPowerLayer x y C n) (xp : 0<x) (yp : 0<y) (k : ℕ) :
    rotatedTraceNorm L.u L.z k < 4*(L.u:ℤ)^2 := by
  let a := eisensteinOmega^k*L.z
  have om : eisensteinOmega.norm=1 := by decide
  have an : a.norm=(L.v:ℤ) := by simp [a,om,L.norm]
  have par : ((L.u:E)-a).norm+((L.u:E)+a).norm=2*(L.u:ℤ)^2+2*a.norm := by
    simp only [eis_norm,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast]
    ring
  have sm : (L.v:ℤ)<(L.u:ℤ)^2 := by exact_mod_cast (positive_chamber L xp yp).2
  change ((L.u:E)-a).norm<_
  linarith only [an,par,sm,eis_norm_nonneg ((L.u:E)+a)]

theorem four_mul_root_sq_lt_power_sq {u p : ℕ} (hu : 2≤u) (hp : 5≤p) :
    4*u^2 < (u^p)^2 := by
  have ub : u^3≤u^p := Nat.pow_le_pow_right (by omega) (by omega)
  have ge := Nat.pow_le_pow_left hu 2
  have g : 2*u<u^3 := by
    calc 2*u < u^2*u := Nat.mul_lt_mul_of_pos_right (by norm_num at ge; omega) (by omega)
         _ = _ := (pow_succ _ _).symm
  have sq := Nat.pow_lt_pow_left (lt_of_lt_of_le g ub) (by decide : 2≠0)
  simpa only [mul_pow,show 2^2=4 from rfl] using sq

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem eis_weighted_square (n : ℕ) (a b : E) :
    (n:ℤ)*(a+b).norm+(a-(n:E)*b).norm=(n+1)*a.norm+n*(n+1)*b.norm := by
  simp only [eis_norm,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_sub,
    QuadraticAlgebra.im_sub,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
  ring

/-- Integral Cauchy–Schwarz for a finite sum of Eisenstein integers. -/
theorem eisenstein_sum_norm_bound (f : ℕ → E) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i).norm ≤ (n:ℤ)*∑ i ∈ Finset.range n, (f i).norm := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ]
    by_cases nz : n=0
    · subst n; simp
    let S := ∑ i ∈ Finset.range n, f i
    let B := ∑ i ∈ Finset.range n, (f i).norm
    change S.norm≤(n:ℤ)*B at ih
    change (S+f n).norm≤((n:ℤ)+1)*(B+(f n).norm)
    have id := eis_weighted_square n S (f n)
    have n0 : 0<(n:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero nz
    apply (mul_le_mul_iff_right₀ n0).mp
    nlinarith only [id,eis_norm_nonneg (S-(n:E)*f n),
      mul_nonneg (by omega : 0≤(n:ℤ)+1) (sub_nonneg.mpr ih)]

private theorem geometric_norm_upper {u p : ℕ} (a : E) (au : a.norm≤(u:ℤ)^2) :
    (∑ i ∈ Finset.range p, (u:E)^i*a^(p-1-i)).norm ≤ (p:ℤ)^2*((u:ℤ)^2)^(p-1) := by
  let f (i : ℕ) := (u:E)^i*a^(p-1-i)
  apply (eisenstein_sum_norm_bound f p).trans
  have term (i : ℕ) (ip : i∈Finset.range p) : (f i).norm ≤ ((u:ℤ)^2)^(p-1) := by
    have bound := Finset.mem_range.mp ip
    dsimp only [f]
    rw [map_mul,map_pow,map_pow,show (u:E).norm=(u:ℤ)^2 by simp]
    calc _ ≤ ((u:ℤ)^2)^i*((u:ℤ)^2)^(p-1-i) :=
           mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (eis_norm_nonneg _) au _) (by positivity)
         _ = _ := by rw [←pow_add,show i+(p-1-i)=p-1 by omega]
  have ss := Finset.sum_le_sum term
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ss
  calc _ ≤ (p:ℤ)*((p:ℤ)*((u:ℤ)^2)^(p-1)) := mul_le_mul_of_nonneg_left ss (by positivity)
       _ = _ := by ring

private theorem omega_trace_pow {m : ℕ} (nd : ¬3∣m) : tr (star (eisensteinOmega^m))= -1 := by
  have per : eisensteinOmega^3=1 := by decide
  have eq : eisensteinOmega^m=eisensteinOmega^(m%3) := by
    calc _=eisensteinOmega^(m%3+3*(m/3)) := congrArg _ (Nat.mod_add_div m 3).symm
         _=_ := by rw [pow_add,pow_mul,per,one_pow,mul_one]
  rw [eq]
  have h : m%3=1 ∨ m%3=2 := by omega
  rcases h with h|h <;> rw [h] <;> decide

private theorem rotation_difference_lower {u p k : ℕ} (z : E) (trp : tr (z^p)=(u:ℤ)^p)
    (nd : ¬3∣k*p) :
    ((u:ℤ)^2)^p≤((u:E)^p-(eisensteinOmega^k*z)^p).norm := by
  let a := eisensteinOmega^k
  let D := star (a^p)*((u:E)^p-(a*z)^p)
  have om : eisensteinOmega.norm=1 := by decide
  have an : (a^p).norm=1 := by simp [a,om]
  have inv : star (a^p)*a^p=1 := by
    rw [mul_comm,←QuadraticAlgebra.algebraMap_norm_eq_mul_star,an,map_one]
  have rd : D=star (a^p)*(u:E)^p-z^p := by
    dsimp only [D]
    rw [mul_sub,mul_pow,←mul_assoc,inv,one_mul]
  have dd : D.norm=((u:E)^p-(a*z)^p).norm := by
    dsimp only [D]
    rw [map_mul,QuadraticAlgebra.norm_star,an,one_mul]
  have ts : tr (star (a^p))= -1 := by
    simpa only [a,←pow_mul] using omega_trace_pow nd
  have tlin (b c : E) (j : ℕ) : tr (b*(j:E)-c)=(j:ℤ)*tr b-tr c := by
    simp only [tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
    ring
  have td : tr D= -2*(u:ℤ)^p := by
    rw [rd,←Nat.cast_pow,tlin,ts,trp,Nat.cast_pow]; ring
  have lo := trace_norm_bound D
  rw [td,dd] at lo
  rw [pow_right_comm]
  nlinarith only [lo]

/-- Each rotated norm is at least the square of the linear root divided
by the square of the exponent. -/
theorem signed_layer_rotated_norm_size {x y : ℤ} {C p k : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) (kk : ¬3∣k) :
    (L.u:ℤ)^2 ≤ (p:ℤ)^2*rotatedTraceNorm L.u L.z k := by
  let a := eisensteinOmega^k*L.z
  let G := ∑ i ∈ Finset.range p, (L.u:E)^i*a^(p-1-i)
  have no3 : ¬3∣p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    omega
  have lower := rotation_difference_lower L.z L.power_trace (Nat.prime_three.not_dvd_mul kk no3)
  have fact := congrArg QuadraticAlgebra.norm (geom_sum₂_mul (L.u:E) a p)
  rw [map_mul] at fact
  change G.norm*rotatedTraceNorm L.u L.z k=((L.u:E)^p-a^p).norm at fact
  have om : eisensteinOmega.norm=1 := by decide
  have na : a.norm=(L.v:ℤ) := by simp [a,om,L.norm]
  have hi := geometric_norm_upper (p:=p) a (na ▸
    (show (L.v:ℤ)≤(L.u:ℤ)^2 by exact_mod_cast (positive_chamber L xp yp).2.le))
  change G.norm≤_ at hi
  have pos : 0<(L.u:ℤ) := by exact_mod_cast L.u_pos
  have ng : 0≤rotatedTraceNorm L.u L.z k := eis_norm_nonneg _
  let B := ((L.u:ℤ)^2)^(p-1)
  have bp : 0<B := by dsimp [B]; positivity
  apply (mul_le_mul_iff_right₀ bp).mp
  calc B*(L.u:ℤ)^2=((L.u:ℤ)^2)^p := by
         dsimp only [B]; rw [←pow_succ,show p-1+1=p by omega]
       _ ≤ G.norm*rotatedTraceNorm L.u L.z k := fact ▸ lower
       _ ≤ ((p:ℤ)^2*B)*rotatedTraceNorm L.u L.z k := mul_le_mul_of_nonneg_right hi ng
       _ = B*((p:ℤ)^2*rotatedTraceNorm L.u L.z k) := by ring

/-- The prime-order mark in the linear root makes the two rotated norms
at least thirty-four, uniformly even at the smallest admissible exponent. -/
theorem signed_layer_rotated_norm_ge_thirty_four {x y : ℤ} {C p k : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p)
    (kk : ¬3∣k) : 34≤rotatedTraceNorm L.u L.z k := by
  have mark {n : ℕ} (eq : n=p^(0+1)) (M : SignedPowerLayer x y C n) :
      ∃ r : ℕ, r.Prime ∧ r∣M.u ∧ (6*p∣r-1 ∨ 6*p∣r+1) := by
    subst n
    obtain ⟨r,rr,ru,hl|hr⟩ := positive_linear_order_on_layer (k:=0) M xp yp pp pg
    · exact ⟨r,rr,ru,Or.inl (by simpa using hl.2)⟩
    · exact ⟨r,rr,ru,Or.inr (by simpa using hr.2)⟩
  obtain ⟨r,rr,ru,con⟩ := mark (by simp) L
  have lin : 6*p≤L.u+1 := by
    have bound := Nat.le_of_dvd L.u_pos ru
    rcases con with v|v
    · have := Nat.le_of_dvd (by have := rr.two_le; omega : 0<r-1) v
      omega
    · have := Nat.le_of_dvd (by omega : 0<r+1) v
      omega
  have ratio : 29*(p:ℤ)≤5*L.u := by omega
  have a2 := mul_self_le_mul_self (by positivity : 0≤29*(p:ℤ)) ratio
  have size := signed_layer_rotated_norm_size L xp yp pp pg kk
  by_contra! small
  have cutoff : rotatedTraceNorm L.u L.z k≤33 := by omega
  nlinarith only [a2,size,mul_le_mul_of_nonneg_left cutoff (sq_nonneg (p:ℤ)),
    sq_pos_of_pos (show 0<(p:ℤ) by exact_mod_cast pp.pos)]

/-- Every positive unramified primitive layer supplies distinct auxiliary
primes on its two rotations, both outside the original power base. -/
theorem signed_layer_two_rotated_off_base_primes {x y : ℤ} {C p : ℕ}
    (L : SignedPowerLayer x y C p) (xp : 0<x) (yp : 0<y) (pp : p.Prime) (pg : 5≤p) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧ q∣(rotatedTraceNorm L.u L.z 1).natAbs ∧
      s∣(rotatedTraceNorm L.u L.z 2).natAbs ∧ ¬q∣C ∧ ¬s∣C := by
  let A := (rotatedTraceNorm L.u L.z 1).natAbs
  let B := (rotatedTraceNorm L.u L.z 2).natAbs
  let g := Nat.gcd A B
  have gd : g≤7 := Nat.le_of_dvd (by decide) (signed_layer_rotated_gcd_dvd_seven L xp yp pp pg)
  have hA : 34≤A := by
    have h := signed_layer_rotated_norm_ge_thirty_four (k:=1) L xp yp pp pg (by decide)
    dsimp only [A]; omega
  have hB : 34≤B := by
    have h := signed_layer_rotated_norm_ge_thirty_four (k:=2) L xp yp pp pg (by decide)
    dsimp only [B]; omega
  have aeq : A/g*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have beq : B/g*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have big {a : ℕ} (ha : 34≤a) (eq : a/g*g=a) : 1<a/g := by
    by_contra! low
    have bound := Nat.mul_le_mul_right g low
    rw [eq,one_mul] at bound
    omega
  obtain ⟨q,qq,qd⟩ := Nat.exists_prime_and_dvd (by have := big hA aeq; omega : A/g≠1)
  obtain ⟨s,ss,sd⟩ := Nat.exists_prime_and_dvd (by have := big hB beq; omega : B/g≠1)
  have neq : q≠s := by
    rintro rfl
    have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt qd sd) (Nat.coprime_div_gcd_div_gcd gp)
  have qA : q∣A := aeq ▸ dvd_mul_of_dvd_left qd g
  have sB : s∣B := beq ▸ dvd_mul_of_dvd_left sd g
  have off := (signed_layer_rotated_norms_off_base L xp yp pp pg).2
  rw [Int.natAbs_mul] at off
  exact ⟨q,s,qq,ss,neq,qA,sB,
    fun h => (Nat.not_coprime_of_dvd_of_dvd qq.one_lt h (dvd_mul_of_dvd_left qA B)) off,
    fun h => (Nat.not_coprime_of_dvd_of_dvd ss.one_lt h (dvd_mul_of_dvd_right sB A)) off⟩

end BealLayers.LocalGlobal

namespace BealLayers.QuinticCubes

/-- The Lucas sequence associated to a quadratic trace and norm. -/
def lucasU (t v : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => t*lucasU t v (n+1)-v*lucasU t v n

theorem im_power_lucas (z : E) (n : ℕ) :
    (z^n).im=z.im*lucasU (tr z) z.norm n := by
  have recur (n : ℕ) : (z^(n+2)).im=tr z*(z^(n+1)).im-z.norm*(z^n).im := by
    have ch : z^2=algebraMap ℤ E (tr z)*z-algebraMap ℤ E z.norm := by
      ext <;> simp [tr,eis_norm,sq,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,show (2:E).re=2 by rfl,show (2:E).im=0 by rfl] <;> ring
    have e : z^(n+2) = algebraMap ℤ E (tr z)*z^(n+1)-algebraMap ℤ E z.norm*z^n := by
      rw [pow_add,ch,pow_succ]; ring
    have h := congrArg QuadraticAlgebra.im e
    simpa [QuadraticAlgebra.im_mul] using h
  let P (n : ℕ) := (z^n).im=z.im*lucasU (tr z) z.norm n
  suffices ∀ k, P k ∧ P (k+1) from (this n).1
  intro i
  induction i with
  | zero => constructor <;> simp [P,lucasU,show (1:E).im=0 by rfl]
  | succ i ih =>
    refine ⟨ih.2,?_⟩
    change (z^(i+2)).im=_
    rw [recur,ih.1,ih.2,lucasU]; ring

/-- After scaling by a power of two the Lucas quotient is linear in its
index modulo the discriminant. -/
theorem lucas_at_discriminant (t v : ℤ) (n : ℕ) : ∃ k : ℤ,
    2^n*lucasU t v (n+1)=(n+1:ℤ)*t^n+(t^2-4*v)*k := by
  let P (n : ℕ) := ∃ k : ℤ, 2^n*lucasU t v (n+1)=(n+1:ℤ)*t^n+(t^2-4*v)*k
  suffices ∀ i, P i ∧ P (i+1) from (this n).1
  intro i
  induction i with
  | zero => constructor <;> refine ⟨0,?_⟩ <;> simp [lucasU]
  | succ i ih =>
    obtain ⟨j,hj⟩ := ih.1
    obtain ⟨k,hk⟩ := ih.2
    refine ⟨ih.2,⟨2*t*k-t^2*j+2^i*lucasU t v (i+1),?_⟩⟩
    change 2^(i+2)*lucasU t v (i+3)=_
    change 2^(i+1)*lucasU t v (i+2)=_ at hk
    change 2^i*lucasU t v (i+1)=_ at hj
    rw [show lucasU t v (i+3)=t*lucasU t v (i+2)-v*lucasU t v (i+1) from rfl]
    push_cast at hk ⊢
    simp only [pow_succ] at hk ⊢
    linear_combination 2*t*hk-t^2*hj

theorem eis_discriminant (z : E) : (tr z)^2-4*z.norm= -3*z.im^2 := by
  rw [eis_norm]; dsimp [tr]; ring

theorem lucas_odd_two {t v : ℤ} (dt : (2:ℤ)∣t) (nv : ¬(2:ℤ)∣v)
    (n : ℕ) : (lucasU t v (2*n+1):ZMod 2)=1 := by
  have vz : (v:ZMod 2)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nv
  have vo : (v:ZMod 2)=1 := (by decide : ∀ a : ZMod 2, a≠0 → a=1) _ vz
  have tz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dt
  induction n with
  | zero => simp [lucasU]
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,lucasU]
    push_cast
    rw [tz,vo,ih,zero_mul,one_mul]; decide

theorem derivative_large {u v p : ℕ} {z : E} (p5 : 5≤p) (u3 : 3≤u)
    (small : v≤u^2) (norm : z.norm=(v:ℤ)) (R : ℤ) (eq : (u:ℤ)^p= -9*z.im*R) :
    p<R.natAbs := by
  have disc := eis_discriminant z
  rw [norm] at disc
  have vi : (v:ℤ)≤(u:ℤ)^2 := by exact_mod_cast small
  have lt : 2*z.im.natAbs<3*u := by
    have nn := abs_nonneg z.im
    have sqA := sq_abs z.im
    have : 2*|z.im|<3*(u:ℤ) := by nlinarith [sq_nonneg (tr z),sq_nonneg (|z.im|-(u:ℤ))]
    exact_mod_cast (by simpa using this : 2*(z.im.natAbs:ℤ)<3*(u:ℤ))
  have prod : u^p=9*z.im.natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,show (9:ℤ).natAbs=9 by rfl] using congrArg Int.natAbs eq
  have base (i : ℕ) : 27*(i+5)≤2*(3:ℕ)^(i+4) := by
    induction i with
    | zero => decide
    | succ i ih =>
      change 27*(i+6)≤2*3^(i+5)
      rw [show i+5=(i+4)+1 by omega,pow_succ]
      omega
  obtain ⟨i,hi⟩ : ∃ i : ℕ, p=i+5 := ⟨p-5,by omega⟩
  have exp : 27*p≤2*u^(i+4) := (hi ▸ base i).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left u3 _))
  by_contra! smallR
  have ord := Nat.mul_le_mul_left (9*z.im.natAbs) smallR
  have strict := Nat.mul_lt_mul_of_pos_right lt (by omega : 0<9*p)
  have pw : u^p=u^(i+4)*u := by rw [hi,pow_succ]
  have bound := Nat.mul_le_mul_right u exp
  nlinarith

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem omega_prime_pow {p : ℕ} (pp : p.Prime) (pg : 5≤p) :
    (eisensteinOmega^p=eisensteinOmega ∧ (eisensteinOmega^2)^p=eisensteinOmega^2) ∨
    (eisensteinOmega^p=eisensteinOmega^2 ∧ (eisensteinOmega^2)^p=eisensteinOmega) := by
  have third : eisensteinOmega^3=1 := by decide
  have red : eisensteinOmega^p=eisensteinOmega^(p%3) := by
    conv_lhs => rw [←Nat.mod_add_div p 3]
    rw [pow_add,pow_mul,third,one_pow,mul_one]
  have nd : ¬3∣p := fun h => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h)
  rcases (show p%3=1 ∨ p%3=2 by omega) with h|h
  · rw [h,pow_one] at red
    exact Or.inl ⟨red,by rw [pow_right_comm,red]⟩
  · rw [h] at red
    exact Or.inr ⟨red,by rw [pow_right_comm,red,←pow_mul]; decide⟩

/-- Divisibility under the power map keeps each rotated norm separate.
The two branches exchange places precisely when the exponent is two modulo three. -/
theorem rotated_norm_power_pair {p : ℕ} (u : ℕ) (z : E) (pp : p.Prime) (pg : 5≤p) :
    let R := rotatedTraceNorm u z
    let T := rotatedTraceNorm (u^p) (z^p)
    (R 1∣T 1 ∧ R 2∣T 2) ∨ (R 1∣T 2 ∧ R 2∣T 1) := by
  have power (k : ℕ) : rotatedTraceNorm u z k ∣
      (((u^p:ℕ):E)-(eisensteinOmega^k)^p*z^p).norm := by
    have d := sub_dvd_pow_sub_pow (u:E) (eisensteinOmega^k*z) p
    simpa only [rotatedTraceNorm,mul_pow,Nat.cast_pow] using map_dvd QuadraticAlgebra.norm d
  have r1 := power 1
  have r2 := power 2
  simp only [pow_one] at r1
  dsimp only
  rcases omega_prime_pow pp pg with ⟨a,b⟩|⟨a,b⟩
  · left
    rw [a] at r1
    rw [b] at r2
    exact ⟨by simpa only [rotatedTraceNorm,pow_one] using r1,r2⟩
  · right
    rw [a] at r1
    rw [b] at r2
    exact ⟨r1,by simpa only [rotatedTraceNorm,pow_one] using r2⟩

/-- On the powered layer the rotated norms are explicit forms of the two
original inputs. Conjugating the Eisenstein root interchanges the two forms. -/
theorem cubic_powered_rotation_forms {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p) :
    let T := rotatedTraceNorm (L.u^p) (L.z^p)
    let P := x^2+2*x*y+4*y^2
    let Q := 4*x^2+2*x*y+y^2
    (T 1=P ∧ T 2=Q) ∨ (T 1=Q ∧ T 2=P) := by
  let Z := L.z^p
  have zn : Z.norm=x^2-x*y+y^2 := by dsimp [Z]; rw [map_pow,L.norm,←L.quadratic]
  have trc : tr Z=x+y := L.power_trace.trans L.linear.symm
  have roots := eis_discriminant Z
  rw [trc,zn] at roots
  have sq : Z.im^2=(x-y)^2 := by linarith only [roots]
  have trace := trc
  change 2*Z.re-Z.im=x+y at trace
  have eq1 := (rotated_formula (L.u^p) Z).1
  have eq2 := (rotated_formula (L.u^p) Z).2
  rw [Nat.cast_pow,←L.linear,zn] at eq1 eq2
  dsimp only
  change (rotatedTraceNorm (L.u^p) Z 1=_ ∧ rotatedTraceNorm (L.u^p) Z 2=_) ∨
    (rotatedTraceNorm (L.u^p) Z 1=_ ∧ rotatedTraceNorm (L.u^p) Z 2=_)
  rw [eq1,eq2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos|neg
  · have re : Z.re=x := by omega
    right; rw [pos,re]; constructor <;> ring
  · have re : Z.re=y := by omega
    left; rw [neg,re]; constructor <;> ring

/-- Each of the two rotated norms divides its corresponding original
chord factor, in one of the two conjugate orders. -/
theorem cubic_rotated_norm_chord_pair {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (pp : p.Prime) (pg : 5≤p) :
    let R := rotatedTraceNorm L.u L.z
    let P := x^2+2*x*y+4*y^2
    let Q := 4*x^2+2*x*y+y^2
    (R 1∣P ∧ R 2∣Q) ∨ (R 1∣Q ∧ R 2∣P) := by
  obtain h|h := cubic_powered_rotation_forms L <;> obtain ⟨first,second⟩ := h <;>
    rcases rotated_norm_power_pair L.u L.z pp pg with ⟨a,b⟩|⟨a,b⟩ <;>
    rw [first,second] at * <;> tauto

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
open BealLayers.QuinticCubes

/-- The two original chord forms have large proper divisors in the same height
window. Their common divisor is controlled independently of the power base. -/
theorem unramified_cubic_chord_window {U V C r p : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    let P := U^2+2*U*V+4*V^2
    let Q := 4*U^2+2*U*V+V^2
    ∃ u d e : ℕ, U+V=u^p ∧ 34≤d ∧ 34≤e ∧ d∣P ∧ e∣Q ∧
      d<P ∧ e<Q ∧ d<4*u^2 ∧ e<4*u^2 ∧ Nat.gcd d e∣7 := by
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using h) with t|t
    · have := Nat.le_of_dvd (by decide : 0<2) t; omega
    · have := Nat.le_of_dvd (by decide : 0<3) t; omega)
  have eqp : U^3+V^3=(C^(r/p))^p := by rwa [←pow_mul,Nat.div_mul_cancel pr]
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/p)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqp) (by exact_mod_cast nr) six (pp.odd_of_ne_two (by omega))
  have line : U+V=L.u^p := by exact_mod_cast L.linear
  have ux : (0:ℤ)<U := by exact_mod_cast up
  have vy : (0:ℤ)<V := by exact_mod_cast vp
  let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  change ∃ u d e : ℕ, U+V=u^p ∧ 34≤d ∧ 34≤e ∧ d∣P ∧ e∣Q ∧
    d<P ∧ e<Q ∧ d<4*u^2 ∧ e<4*u^2 ∧ Nat.gcd d e ∣ 7
  let R := fun k => (rotatedTraceNorm L.u L.z k).natAbs
  have ht (k : ℕ) (hk : ¬3∣k) : 34≤R k ∧ R k<4*L.u^2 := by
    have lb := signed_layer_rotated_norm_ge_thirty_four L ux vy pp pg hk
    have ub := signed_layer_rotated_norm_lt_four L ux vy k
    have c : ((R k:ℕ):ℤ)=rotatedTraceNorm L.u L.z k := Int.natAbs_of_nonneg (by omega)
    constructor
    · exact_mod_cast (by omega : (34:ℤ)≤(R k:ℤ))
    · exact_mod_cast (by omega : (R k:ℤ)<4*(L.u:ℤ)^2)
  obtain ⟨r1,r1u⟩ := ht 1 (by decide)
  obtain ⟨r2,r2u⟩ := ht 2 (by decide)
  have height := four_mul_root_sq_lt_power_sq (positive_chamber L ux vy).1 pg
  rw [←line] at height
  have plt : 4*L.u^2 < P := height.trans (by dsimp only [P]; nlinarith [sq_pos_of_pos vp])
  have qlt : 4*L.u^2 < Q := height.trans (by dsimp only [Q]; nlinarith [sq_pos_of_pos up])
  have bridge (a : ℤ) (b : ℕ) (d : a ∣ (b:ℤ)) : a.natAbs ∣ b := by
    simpa using Int.natAbs_dvd_natAbs.mpr d
  have g := signed_layer_rotated_gcd_dvd_seven L ux vy pp pg
  change Nat.gcd (R 1) (R 2) ∣ 7 at g
  rcases cubic_rotated_norm_chord_pair L pp pg with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨L.u,R 1,R 2,line,r1,r2,bridge _ P (by simpa [P] using h1),
      bridge _ Q (by simpa [Q] using h2),r1u.trans plt,r2u.trans qlt,r1u,r2u,g⟩
  · exact ⟨L.u,R 2,R 1,line,r2,r1,bridge _ P (by simpa [P] using h2),
      bridge _ Q (by simpa [Q] using h1),r2u.trans plt,r1u.trans qlt,r2u,r1u,
      (Nat.gcd_comm (R 1) (R 2)) ▸ g⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem quadratic_chord_root {q : ℕ} [Fact q.Prime] {a b : ZMod q}
    (three : (3:ZMod q)≠0) (primitive : ¬(a=0 ∧ b=0))
    (poly : a^2+a*b+b^2=0) :
    a≠0 ∧ b≠0 ∧ orderOf (a/b)=3 ∧ 3∣q-1 := by
  have an : a≠0 := by
    intro h
    have p : b^2=0 := by simpa [h] using poly
    exact primitive ⟨h,by by_contra nz; exact pow_ne_zero 2 nz p⟩
  have bn : b≠0 := by
    intro h
    have p : a^2=0 := by simpa [h] using poly
    exact primitive ⟨by by_contra nz; exact pow_ne_zero 2 nz p,h⟩
  have eq : a^3=b^3 := by linear_combination (a-b)*poly
  have cube : (a/b)^3=1 := by rw [div_pow,eq,div_self (pow_ne_zero _ bn)]
  have neq : a/b≠1 := by
    intro h
    have ab := (div_eq_one_iff_eq bn).mp h
    subst a
    have bad : (3:ZMod q)*b^2=0 := by linear_combination poly
    exact (mul_ne_zero three (pow_ne_zero _ bn)) bad
  have ord := orderOf_eq_prime (p:=3) cube neq
  exact ⟨an,bn,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one (div_ne_zero an bn)⟩

private theorem small_cast_nonzero {q n : ℕ} [Fact q.Prime] (hn : 0<n) (hnq : n<q) :
    (n:ZMod q)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt hn hnq)
      ((ZMod.natCast_eq_zero_iff _ _).mp h)

/-- Each large prime divisor of the pair of positive quadratic chords acts
with exact order three on the corresponding scaled input ratio. -/
theorem cubic_chord_prime_orders {U V q : ℕ} (co : U.Coprime V) (qq : q.Prime) (qg : 5≤q)
    (hit : q∣(U^2+2*U*V+4*V^2)*(4*U^2+2*U*V+V^2)) :
    letI : Fact q.Prime := ⟨qq⟩
    ¬q∣U ∧ ¬q∣V ∧ 3∣q-1 ∧ q%3=1 ∧
      ((q∣U^2+2*U*V+4*V^2 ∧ orderOf ((U:ZMod q)/(2*(V:ZMod q)))=3) ∨
       (q∣4*U^2+2*U*V+V^2 ∧ orderOf ((2*(U:ZMod q))/(V:ZMod q))=3)) := by
  let : Fact q.Prime := ⟨qq⟩
  have two : (2:ZMod q)≠0 := small_cast_nonzero (n:=2) (by decide) (by omega)
  have three : (3:ZMod q)≠0 := small_cast_nonzero (n:=3) (by decide) (by omega)
  have no (h : (U:ZMod q)=0 ∧ (V:ZMod q)=0) : False :=
    (Nat.not_coprime_of_dvd_of_dvd qq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp h.1)
      ((ZMod.natCast_eq_zero_iff _ _).mp h.2)) co
  rcases qq.dvd_mul.mp hit with h|h
  · have poly := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at poly
    obtain ⟨un,bn,ord,period⟩ := quadratic_chord_root (a:=(U:ZMod q)) (b:=2*(V:ZMod q))
      three (fun ⟨s,t⟩ => no ⟨s,(mul_eq_zero.mp t).resolve_left two⟩) (by linear_combination poly)
    exact ⟨fun d => un ((ZMod.natCast_eq_zero_iff _ _).mpr d),
      fun d => bn (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr d,mul_zero]),
      period,by omega,Or.inl ⟨h,ord⟩⟩
  · have poly := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at poly
    obtain ⟨an,vn,ord,period⟩ := quadratic_chord_root (a:=2*(U:ZMod q)) (b:=(V:ZMod q))
      three (fun ⟨s,t⟩ => no ⟨(mul_eq_zero.mp s).resolve_left two,t⟩) (by linear_combination poly)
    exact ⟨fun d => an (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr d,mul_zero]),
      fun d => vn ((ZMod.natCast_eq_zero_iff _ _).mpr d),
      period,by omega,Or.inr ⟨h,ord⟩⟩

/-- A common prime at least five requires modulus seven and equal input
residues. Both conclusions follow by subtracting the two quadratic chords. -/
theorem cubic_chord_common_prime {U V q : ℕ} (co : U.Coprime V) (qq : q.Prime) (qg : 5≤q)
    (left : q∣U^2+2*U*V+4*V^2) (right : q∣4*U^2+2*U*V+V^2) :
    q=7 ∧ U≡V [MOD q] := by
  let : Fact q.Prime := ⟨qq⟩
  obtain ⟨_,nv,_⟩ := cubic_chord_prime_orders co qq qg (dvd_mul_of_dvd_left left (4*U^2+2*U*V+V^2))
  have vn : (V:ZMod q)≠0 := fun e => nv ((ZMod.natCast_eq_zero_iff _ _).mp e)
  have v2 := pow_ne_zero 2 vn
  have three : (3:ZMod q)≠0 := small_cast_nonzero (n:=3) (by decide) (by omega)
  have a := (ZMod.natCast_eq_zero_iff _ _).mpr left
  have b := (ZMod.natCast_eq_zero_iff _ _).mpr right
  push_cast at a b
  have e : (3:ZMod q)*((U:ZMod q)-V)*((U:ZMod q)+V)=0 := by linear_combination b-a
  have eq : (U:ZMod q)=(V:ZMod q) := by
    rcases mul_eq_zero.mp e with h|h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left three)
    · have sign : (U:ZMod q)= -V := eq_neg_of_add_eq_zero_left h
      rw [sign] at a
      exact ((mul_ne_zero three v2) (by linear_combination a)).elim
  rw [eq] at a
  have seven : (7:ZMod q)=0 := (mul_eq_zero.mp (show (7:ZMod q)*(V:ZMod q)^2=0 by
    linear_combination a)).resolve_right v2
  have div : q∣7 := (ZMod.natCast_eq_zero_iff _ _).mp seven
  exact ⟨(Nat.prime_dvd_prime_iff_eq qq (by decide : Nat.Prime 7)).mp div,
    (ZMod.natCast_eq_natCast_iff _ _ _).mp eq⟩

/-- The full common prime-power precision of the two chords is determined
by the sum modulo 3 and the difference modulo 7. -/
theorem cubic_chord_exact_gcd {U V : ℕ} (co : U.Coprime V) :
    Nat.gcd (U^2+2*U*V+4*V^2) (4*U^2+2*U*V+V^2) =
      Nat.gcd 3 (U+V)*Nat.gcd 7 ((U:ℤ)-V).natAbs := by
  let F := U^2+2*U*V+4*V^2
  let G := 4*U^2+2*U*V+V^2
  let g := Nat.gcd F G
  change g=_
  have f : F=(U+V)^2+3*V^2 := by dsimp [F]; ring
  have g' : G=(U+V)^2+3*U^2 := by dsimp [G]; ring
  have lr {n : ℕ} : n∣g ↔ n∣F ∧ n∣G := Nat.dvd_gcd_iff
  have three : 3∣g ↔ 3∣U+V := by
    constructor
    · intro d
      have dl := (lr.mp d).1
      exact Nat.prime_three.dvd_of_dvd_pow (show 3∣(U+V)^2 by omega)
    · intro d
      have e := dvd_pow d (by decide : 2≠0)
      exact lr.mpr ⟨by omega,by omega⟩
  have castDiff : 7∣((U:ℤ)-V).natAbs ↔ (U:ZMod 7)=(V:ZMod 7) := by
    rw [←sub_eq_zero,←Int.cast_natCast (R:=ZMod 7) U,←Int.cast_natCast (R:=ZMod 7) V,
      ←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd_natAbs (a:=(7:ℤ)) (b:=(U:ℤ)-V)
  have seven : 7∣g ↔ 7∣((U:ℤ)-V).natAbs := by
    constructor
    · intro h
      obtain ⟨d,e⟩ := lr.mp h
      have s := (cubic_chord_common_prime co (by decide : Nat.Prime 7) (by decide) d e).2
      exact castDiff.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mpr s)
    · intro h
      have x := castDiff.mp h
      apply lr.mpr
      constructor <;> apply (ZMod.natCast_eq_zero_iff _ _).mp <;> dsimp [F,G] <;>
        push_cast <;> rw [x] <;> linear_combination (V:ZMod 7)^2*(by decide : (7:ZMod 7)=0)
  have bound : g∣21 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro s k sp h
    by_cases k0 : k=0
    · simp [k0]
    have sd := (dvd_pow_self s k0).trans h
    obtain ⟨sf,sg⟩ := lr.mp sd
    have options : s=3 ∨ s=7 := by
      by_cases sm : 5 ≤ s
      · exact Or.inr (cubic_chord_common_prime co sp sm sf sg).1
      · have s2 := sp.two_le
        interval_cases s <;> norm_num at *
        · have lf : F=U^2+2*(U*V+2*V^2) := by dsimp [F]; ring
          have rt : G=V^2+2*(U*V+2*U^2) := by dsimp [G]; ring
          have hu : 2∣U := Nat.prime_two.dvd_of_dvd_pow (show 2∣U^2 by rw [lf] at sf; omega)
          have hv : 2∣V := Nat.prime_two.dvd_of_dvd_pow (show 2∣V^2 by rw [rt] at sg; omega)
          exact (Nat.not_coprime_of_dvd_of_dvd (by decide) hu hv co).elim
    by_cases k1 : k=1
    · rcases options with rfl|rfl <;> simp [k1]
    have sq := (pow_dvd_pow s (by omega : 2≤k)).trans h
    obtain ⟨a,b⟩ := lr.mp sq
    exfalso
    rcases options with rfl|rfl
    · have sum := three.mp sd
      have su : 3^2∣(U+V)^2 := pow_dvd_pow_of_dvd sum 2
      have vv : 3∣V := Nat.prime_three.dvd_of_dvd_pow (show 3∣V^2 by omega)
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (by omega : 3∣U) vv co
    · have eq := castDiff.mp (seven.mp sd)
      have e : (7:ℤ)∣(U:ℤ)-V := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (by push_cast; exact sub_eq_zero.mpr eq)
      have es := pow_dvd_pow_of_dvd e 2
      have af : (49:ℤ)∣(F:ℤ) := by exact_mod_cast a
      have bg : (49:ℤ)∣(G:ℤ) := by exact_mod_cast b
      have sum := dvd_add (dvd_sub (dvd_mul_of_dvd_right af (5:ℤ)) (dvd_mul_of_dvd_right bg (2:ℤ)))
        (dvd_mul_of_dvd_right es (3:ℤ))
      have ident : 5*(F:ℤ)-2*(G:ℤ)+3*((U:ℤ)-V)^2=21*(V:ℤ)^2 := by dsimp [F,G]; ring
      rw [ident] at sum
      have div : (7:ℤ)∣(V:ℤ)^2 := by omega
      have vv : 7∣V := (show Nat.Prime 7 by decide).dvd_of_dvd_pow (by exact_mod_cast div : 7∣V^2)
      have uu : 7∣U := (ZMod.natCast_eq_zero_iff _ _).mp
        (eq.trans ((ZMod.natCast_eq_zero_iff _ _).mpr vv))
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<7) uu vv co
  have gcdPrime {s a b : ℕ} (sp : s.Prime) (same : s∣a ↔ s∣b) :
      Nat.gcd a s=Nat.gcd s b := by
    by_cases sa : s∣a
    · rw [Nat.gcd_eq_right sa,Nat.gcd_eq_left (same.mp sa)]
    · exact ((sp.coprime_iff_not_dvd.mpr sa).symm.gcd_eq_one).trans
        (sp.coprime_iff_not_dvd.mpr (mt same.mpr sa)).gcd_eq_one.symm
  rw [←(Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (by decide : Nat.Coprime 3 7)).mpr bound,
    gcdPrime Nat.prime_three three,gcdPrime (by decide : Nat.Prime 7) seven]

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem cast_factor_coordinates {q : ℕ} {H : E} (h : (q:E)∣H) :
    (q:ℤ)∣H.re ∧ (q:ℤ)∣H.im := by
  obtain ⟨K,rfl⟩ := h
  exact ⟨⟨K.re,by simp [QuadraticAlgebra.re_mul]⟩,⟨K.im,by simp [QuadraticAlgebra.im_mul]⟩⟩

private theorem powers_chord_coordinates {x y : ℤ} {q : ℕ} (co : IsCoprime x y)
    (qq : q.Prime) (qg : 3≤q) (Z : E) (re : Z.re=x) (im : Z.im=x-y) :
    (¬(q:E)∣((x+y:ℤ):E)-eisensteinOmega*Z) ∧
      (¬(q:E)∣((x+y:ℤ):E)-eisensteinOmega^2*Z) := by
  have two : ¬(q:ℤ)∣2 := by
    exact_mod_cast (fun h => (by omega : ¬q≤2) (Nat.le_of_dvd (by decide : 0<2) h) : ¬q∣2)
  have prime := Nat.prime_iff_prime_int.mp qq
  have no (d : (q:ℤ)∣x) (e : (q:ℤ)∣y) := prime.not_isUnit (co.isUnit_of_dvd' d e)
  constructor
  · intro h
    obtain ⟨a,b⟩:=cast_factor_coordinates h
    have ar : (((x+y:ℤ):E)-eisensteinOmega*Z).re=2*x := by
      simp [eisensteinOmega,QuadraticAlgebra.re_mul,im]; ring
    have bi : (((x+y:ℤ):E)-eisensteinOmega*Z).im= -y := by
      simp [eisensteinOmega,QuadraticAlgebra.im_mul,re,im]
    rw [ar] at a
    rw [bi,dvd_neg] at b
    exact no ((prime.dvd_mul.mp a).resolve_left two) b
  · intro h
    obtain ⟨a,b⟩:=cast_factor_coordinates h
    have ar : (((x+y:ℤ):E)-eisensteinOmega^2*Z).re=x+2*y := by
      simp [eisensteinOmega,pow_two,QuadraticAlgebra.re_mul,re,im]; ring
    have bi : (((x+y:ℤ):E)-eisensteinOmega^2*Z).im=x := by
      simp [eisensteinOmega,pow_two,QuadraticAlgebra.im_mul,re,im]; ring
    rw [ar] at a
    rw [bi] at b
    have e : (q:ℤ)∣2*y := by simpa using dvd_sub a b
    exact no b ((prime.dvd_mul.mp e).resolve_left two)

/-- No odd rational prime divides the powered input chord as an Eisenstein
element when the rotation survives the power map. -/
theorem cubic_no_odd_scalar_prime_on_powered_chord {x y : ℤ} {C p q k : ℕ}
    (L : SignedPowerLayer x y C p) (co : IsCoprime x y) (qq : q.Prime) (qg : 3≤q)
    (survives : ¬3∣k*p) :
    ¬(q:E)∣(L.u:E)^p-(eisensteinOmega^k*L.z)^p := by
  let Z := L.z^p
  have zn : Z.norm=x^2-x*y+y^2 := by dsimp [Z]; rw [map_pow,L.norm,←L.quadratic]
  have tc : tr Z=x+y := L.power_trace.trans L.linear.symm
  have roots := eis_discriminant Z
  rw [tc,zn] at roots
  have sq : Z.im^2=(x-y)^2 := by linarith only [roots]
  change 2*Z.re-Z.im=x+y at tc
  have chord : (¬(q:E)∣((x+y:ℤ):E)-eisensteinOmega*Z) ∧
      (¬(q:E)∣((x+y:ℤ):E)-eisensteinOmega^2*Z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with pos|neg
    · exact powers_chord_coordinates co qq qg Z (by omega) pos
    · rw [add_comm x y]
      exact powers_chord_coordinates co.symm qq qg Z (by omega) (by omega)
  have third : eisensteinOmega^3=1 := by decide
  have red : (eisensteinOmega^k)^p=eisensteinOmega^((k*p)%3) := by
    rw [←pow_mul]
    conv_lhs => rw [←Nat.mod_add_div (k*p) 3]
    rw [pow_add,pow_mul,third,one_pow,mul_one]
  have cast : (L.u:E)^p=((x+y:ℤ):E) := by
    rw [L.linear,Int.cast_pow,Int.cast_natCast]
  rw [cast,mul_pow,red]
  rcases (show (k*p)%3=1 ∨ (k*p)%3=2 by omega) with m|m
  · simpa only [m,pow_one] using chord.1
  · simpa only [m] using chord.2

/-- The norm of the geometric quotient measures the part of the powered
chord remaining after division by the initial linear Eisenstein factor. -/
def chordGeometricFactor (u : ℕ) (a : E) (p : ℕ) : E :=
  ∑ i ∈ Finset.range p, (u:E)^i*a^(p-1-i)

theorem chord_linear_times_geometric (u : ℕ) (a : E) (p : ℕ) :
    ((u:E)-a)*chordGeometricFactor u a p=(u:E)^p-a^p :=
  (Commute.all (u:E) a).mul_geom_sum₂ p

private theorem chord_geometric_linear_residue (u p : ℕ) (a : E) :
    (u:E)-a ∣ ((p*u^(p-1):ℕ):E)-chordGeometricFactor u a p := by
  rw [Nat.cast_mul,Nat.cast_pow,←geom_sum₂_self,chordGeometricFactor,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [←mul_sub]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow (u:E) a _) _

private theorem scalar_two_of_even_eisenstein_norm {z : E} (ev : (2:ℤ)∣z.norm) : (2:E)∣z := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ev
  rw [eis_norm] at e
  push_cast at e
  have zero : ∀ r s : ZMod 2, r^2-r*s+s^2=0 → r=0 ∧ s=0 := by decide
  obtain ⟨r,i⟩ := zero _ _ e
  obtain ⟨a,ar⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp r
  obtain ⟨b,br⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp i
  refine ⟨⟨a,b⟩,?_⟩
  have re : (2:E).re=2 := rfl
  have im : (2:E).im=0 := rfl
  ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,ar,br,re,im]

/-- A shared norm prime away from u and p divides the entire powered
chord, including both Eisenstein coordinates. -/
theorem shared_chord_norm_prime_divides_power {u p q : ℕ} (a : E) (qq : q.Prime)
    (qu : ¬q∣u) (qp : ¬q∣p) (left : (q:ℤ)∣((u:E)-a).norm)
    (geom : (q:ℤ)∣(chordGeometricFactor u a p).norm) :
    (q:E)∣(u:E)^p-a^p := by
  let A := (u:E)-a
  let B := chordGeometricFactor u a p
  let t := p*u^(p-1)
  have tk : A∣(t:E)-B := chord_geometric_linear_residue u p a
  obtain ⟨k,hk⟩ := tk
  have b : B=(t:E)-A*k := by linear_combination -hk
  have sb : star B=(t:E)-star A*star k := by rw [b,star_sub,star_mul,star_natCast,mul_comm]
  have dl : (q:E)∣A*star A := by
    have e := map_dvd (algebraMap ℤ E) left
    rw [map_natCast,QuadraticAlgebra.algebraMap_norm_eq_mul_star] at e
    exact e
  have dg : (q:E)∣B*star B := by
    have e := map_dvd (algebraMap ℤ E) geom
    rw [map_natCast,QuadraticAlgebra.algebraMap_norm_eq_mul_star] at e
    exact e
  have div : (q:E)∣(t:E)*(A*B) := by
    have id : (t:E)*(A*B)=A*(B*star B)+(A*star A)*(B*star k) := by rw [sb]; ring
    rw [id]
    exact dvd_add (dvd_mul_of_dvd_right dg _) (dvd_mul_of_dvd_left dl _)
  have cp : q.Coprime t := (qq.coprime_iff_not_dvd.mpr qp).mul_right
    ((qq.coprime_iff_not_dvd.mpr qu).pow_right _)
  have hz : IsCoprime (q:ℤ) (t:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cp)
  have ce : IsCoprime (q:E) (t:E) := by simpa only [map_natCast] using hz.map (algebraMap ℤ E)
  have hAB := ce.dvd_of_dvd_mul_left div
  rwa [show A*B=(u:E)^p-a^p from (Commute.all (u:E) a).mul_geom_sum₂ p] at hAB

/-- For either surviving cubic rotation every common odd prime of the two
norm factors divides u or the exponent. -/
theorem cubic_rotated_geometric_prime_support {x y : ℤ} {C p q k : ℕ}
    (L : SignedPowerLayer x y C p) (co : IsCoprime x y) (qq : q.Prime) (qg : 3≤q)
    (survives : ¬3∣k*p) (left : (q:ℤ)∣rotatedTraceNorm L.u L.z k)
    (geom : (q:ℤ)∣(chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm) :
    q∣L.u ∨ q∣p := by
  by_contra! no
  exact cubic_no_odd_scalar_prime_on_powered_chord L co qq qg survives
    (shared_chord_norm_prime_divides_power _ qq no.1 no.2 left geom)

/-- With primitive cubic inputs the exponent contains every common prime
of the two norm factors, including the prime two. -/
theorem cubic_common_chord_norm_prime_divides_exponent {x y : ℤ} {C p q k : ℕ}
    (L : SignedPowerLayer x y C p) (co : IsCoprime x y) (qq : q.Prime)
    (survives : ¬3∣k*p) (left : (q:ℤ)∣rotatedTraceNorm L.u L.z k)
    (geom : (q:ℤ)∣(chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm) :
    q∣p := by
  let a := eisensteinOmega^k*L.z
  have norm : a.norm=(L.v:ℤ) := by
    dsimp only [a]
    rw [map_mul,map_pow,show eisensteinOmega.norm=1 by decide,one_pow,one_mul,L.norm]
  have qu : ¬q∣L.u := by
    intro du
    have d : (q:ℤ)∣(L.u:ℤ) := by exact_mod_cast du
    have ds := dvd_sub (dvd_pow d (by decide : 2≠0)) (dvd_mul_of_dvd_right d (tr a))
    have e : rotatedTraceNorm L.u L.z k=(L.u:ℤ)^2-tr a*L.u+L.v := by
      change ((L.u:E)-a).norm=_
      rw [←norm]
      simp only [eis_norm,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
      ring
    have vd : (q:ℤ)∣(L.v:ℤ) := by simpa only [e,add_sub_cancel_left] using dvd_sub left ds
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt du (by exact_mod_cast vd)) L.cop
  by_cases odd : 3≤q
  · exact (cubic_rotated_geometric_prime_support L co qq odd survives left geom).resolve_left qu
  · obtain rfl : q=2 := by have := qq.two_le; omega
    have a0 : (2:E)∣(L.u:E)-a := scalar_two_of_even_eisenstein_norm left
    have b0 : (2:E)∣chordGeometricFactor L.u a p := scalar_two_of_even_eisenstein_norm geom
    have t0 := dvd_add (a0.trans (chord_geometric_linear_residue L.u p a)) b0
    rw [sub_add_cancel] at t0
    have ti := (cast_factor_coordinates (q:=2) t0).1
    rw [QuadraticAlgebra.re_natCast] at ti
    have td : 2∣p*L.u^(p-1) := by exact_mod_cast ti
    exact (Nat.prime_two.dvd_mul.mp td).resolve_right (fun uv => qu (Nat.prime_two.dvd_of_dvd_pow uv))

private theorem powered_chord_factor_representation {u p j : ℕ} (z : E)
    (jp : j=1 ∨ j=2) (nd : ¬3∣p) :
    ∃ k : ℕ, (k=1 ∨ k=2) ∧
      rotatedTraceNorm u z k * (chordGeometricFactor u (eisensteinOmega^k*z) p).norm =
        rotatedTraceNorm (u^p) (z^p) j := by
  have pp : p%3=1 ∨ p%3=2 := by omega
  have pre : ∃ k : ℕ, (k=1 ∨ k=2) ∧ (k*p)%3=j := by
    rcases jp with rfl|rfl <;> rcases pp with hp|hp
    · exact ⟨1,Or.inl rfl,by simpa using hp⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,by simpa using hp⟩
  obtain ⟨k,hk,m⟩ := pre
  have red : (eisensteinOmega^k)^p=eisensteinOmega^j := by
    rw [←pow_mul,←m]
    conv_lhs => rw [←Nat.mod_add_div (k*p) 3]
    rw [pow_add,pow_mul,show eisensteinOmega^3=1 by decide,one_pow,mul_one]
  have eq := congrArg QuadraticAlgebra.norm (chord_linear_times_geometric u (eisensteinOmega^k*z) p)
  rw [map_mul,mul_pow,red,←Nat.cast_pow] at eq
  exact ⟨k,hk,eq⟩

/-- A chord with only one prime in its support must be a power of the
exponent prime. That prime is necessarily one modulo three. -/
theorem unramified_cubic_chord_prime_power_exponent {U V C r p : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    let P := U^2+2*U*V+4*V^2
    let Q := 4*U^2+2*U*V+V^2
    ∀ s b : ℕ, s.Prime → (P=s^b ∨ Q=s^b) → s=p ∧ p%3=1 := by
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0<6) h
    interval_cases p <;> norm_num at *)
  have nd : ¬3∣p := fun d => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
  have eqp : U^3+V^3=(C^(r/p))^p := by rwa [←pow_mul,Nat.div_mul_cancel pr]
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/p)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqp) (by exact_mod_cast nr) six (pp.odd_of_ne_two (by omega))
  have line : U+V=L.u^p := by exact_mod_cast L.linear
  have ux : (0:ℤ)<U := by exact_mod_cast up
  have vy : (0:ℤ)<V := by exact_mod_cast vp
  let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  let T := rotatedTraceNorm (L.u^p) (L.z^p)
  have par : (T 1=(P:ℤ) ∧ T 2=(Q:ℤ)) ∨ (T 1=(Q:ℤ) ∧ T 2=(P:ℤ)) := by
    simpa [T,P,Q] using cubic_powered_rotation_forms L
  have height := four_mul_root_sq_lt_power_sq (positive_chamber L ux vy).1 pg
  rw [←line] at height
  have plt : 4*L.u^2 < P := height.trans (by dsimp only [P]; nlinarith [sq_pos_of_pos vp])
  have qlt : 4*L.u^2 < Q := height.trans (by dsimp only [Q]; nlinarith [sq_pos_of_pos up])
  change ∀ s b : ℕ, s.Prime → (P=s^b ∨ Q=s^b) → s=p ∧ p%3=1
  intro s b sp hp
  have pick : ∃ j : ℕ, (j=1 ∨ j=2) ∧ T j=((s^b:ℕ):ℤ) := by
    rcases par with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases hp with h|h
    · exact ⟨1,Or.inl rfl,h ▸ h1⟩
    · exact ⟨2,Or.inr rfl,h ▸ h2⟩
    · exact ⟨2,Or.inr rfl,h ▸ h2⟩
    · exact ⟨1,Or.inl rfl,h ▸ h1⟩
  obtain ⟨j,jp,ht⟩ := pick
  obtain ⟨k,kp,prod⟩ := powered_chord_factor_representation L.z jp nd (u:=L.u)
  have ks : ¬3∣k := by rcases kp with rfl|rfl <;> decide
  let A := (rotatedTraceNorm L.u L.z k).natAbs
  let B := (chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm.natAbs
  have ab : A*B=s^b := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,A,B] using congrArg Int.natAbs (prod.trans ht)
  have al := signed_layer_rotated_norm_ge_thirty_four L ux vy pp pg ks
  have ah := signed_layer_rotated_norm_lt_four L ux vy k
  have ac : (A:ℤ)=rotatedTraceNorm L.u L.z k := Int.natAbs_of_nonneg (by omega)
  have big : 1<A := by exact_mod_cast (by omega : (1:ℤ)<(A:ℤ))
  have small : A<s^b := by
    have ax : A<4*L.u^2 := by exact_mod_cast (by omega : (A:ℤ)<4*(L.u:ℤ)^2)
    rcases hp with h|h
    · exact ax.trans (h ▸ plt)
    · exact ax.trans (h ▸ qlt)
  have bb : 1<B := by
    by_contra! zero
    have le := Nat.mul_le_mul_left A zero
    rw [Nat.mul_one,ab] at le
    exact (not_lt.mpr le) small
  have both (n : ℕ) (large : 1<n) (d : n∣s^b) : s∣n := by
    obtain ⟨h,_,hn⟩ := (Nat.dvd_prime_pow sp).mp d
    have nz : h≠0 := by rintro rfl; simp_all
    exact hn ▸ dvd_pow_self s nz
  have dA := both A big (ab ▸ dvd_mul_right A B)
  have dB := both B bb (ab ▸ dvd_mul_left B A)
  have div := cubic_common_chord_norm_prime_divides_exponent L (co.cast (R:=ℤ)) sp
    (fun d => (Nat.prime_three.dvd_mul.mp d).elim ks nd)
    (Int.natAbs_dvd_natAbs.mp (by simpa [A] using dA))
    (Int.natAbs_dvd_natAbs.mp (by simpa [B] using dB))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq sp pp).mp div
  have d : s∣P*Q := by
    have powd : s∣s^b := dA.trans (ab ▸ dvd_mul_right A B)
    rcases hp with h|h
    · exact dvd_mul_of_dvd_left (h ▸ powd) _
    · exact dvd_mul_of_dvd_right (h ▸ powd) _
  exact ⟨rfl,(cubic_chord_prime_orders co pp pg d).2.2.2.1⟩

/-- At least one original chord has two distinct prime divisors. Both
do when the exponent has residue two modulo three. -/
theorem unramified_cubic_chord_distinct_prime_support {U V C r p : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    let P := U^2+2*U*V+4*V^2
    let Q := 4*U^2+2*U*V+V^2
    (2≤P.primeFactors.card ∨ 2≤Q.primeFactors.card) ∧
      (p%3=2 → 2≤P.primeFactors.card ∧ 2≤Q.primeFactors.card) := by
  let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  change (2≤P.primeFactors.card ∨ 2≤Q.primeFactors.card) ∧ _
  have pure := unramified_cubic_chord_prime_power_exponent up vp co rg eq nr pp pg pr
  obtain ⟨_,d,e,_,dl,el,_,_,dh,eh,_⟩ := unramified_cubic_chord_window up vp co rg eq nr pp pg pr
  change d<P at dh
  change e<Q at eh
  have only {n : ℕ} (two : 2≤n) (h : ¬2≤n.primeFactors.card) : ∃ s b : ℕ, s.Prime ∧ n=s^b := by
    have yes : IsPrimePow n := by
      by_contra nt
      exact h (Finset.one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le two).mp nt))
    obtain ⟨s,b,sp,_,nq⟩ := (isPrimePow_nat_iff n).mp yes
    exact ⟨s,b,sp,nq.symm⟩
  have gd : Nat.gcd P Q ∣ 21 := by
    rw [show Nat.gcd P Q=_ from cubic_chord_exact_gcd co]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  constructor
  · by_contra! bad
    obtain ⟨s,b,sp,sb⟩ := only (n:=P) (by omega) (by omega)
    obtain ⟨t,c,tp,tc⟩ := only (n:=Q) (by omega) (by omega)
    obtain ⟨rfl,_⟩ := pure s b sp (Or.inl sb)
    obtain ⟨rfl,_⟩ := pure t c tp (Or.inr tc)
    have bg : b≠0 := by rintro rfl; simp_all
    have cg : c≠0 := by rintro rfl; simp_all
    have divP : t∣P := sb ▸ dvd_pow_self t bg
    have divQ : t∣Q := tc ▸ dvd_pow_self t cg
    obtain rfl := (cubic_chord_common_prime co tp pg divP divQ).1
    have big {n m : ℕ} (hn : n=7^m) (hh : 7<n) : 49∣n := by
      have mg : 2 ≤ m := by by_contra! sm; interval_cases m <;> simp_all
      exact hn ▸ (pow_dvd_pow 7 mg)
    have no := (Nat.dvd_gcd (big sb (by omega)) (big tc (by omega))).trans gd
    exact (by decide : ¬49∣21) no
  · intro mod
    constructor
    · by_contra h
      obtain ⟨s,b,sp,hp⟩ := only (n:=P) (by omega) h
      have := (pure s b sp (Or.inl hp)).2
      omega
    · by_contra h
      obtain ⟨s,b,sp,hp⟩ := only (n:=Q) (by omega) h
      have := (pure s b sp (Or.inr hp)).2
      omega

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- The norm of the divided difference of the pth-power map at u and z. -/
def traceNormCofactor (u p : ℕ) (z : E) : ℤ :=
  (∑ i ∈ Finset.range p, (u:E)^i*z^(p-1-i)).norm

private theorem int_trace_as_sum (z : E) : ((tr z:ℤ):E)=z+star z := by
  simpa using trace_in_ring z

private theorem int_norm_as_product (z : E) : ((z.norm:ℤ):E)=z*star z := by
  simpa using QuadraticAlgebra.algebraMap_norm_eq_mul_star z

private theorem eisenstein_char_two (z : E) : z^2=(tr z:E)*z-(z.norm:E) := by
  rw [int_trace_as_sum,int_norm_as_product]
  ring

private theorem affine_norm (A B : ℤ) (z : E) :
    ((A:E)+(B:E)*z).norm=A^2+A*B*tr z+B^2*z.norm := by
  simp only [eis_norm,tr,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast,Int.cast_id]
  ring

/-- When the trace of z^p equals u^p, the norm of u-z multiplied by the
divided-difference norm is precisely v^p. -/
theorem trace_norm_factorization {u v p : ℕ} (z : E) (zn : z.norm=(v:ℤ))
    (trp : tr (z^p)=(u:ℤ)^p) :
    ((u:ℤ)^2-tr z*u+v)*traceNormCofactor u p z=(v:ℤ)^p := by
  have fac := geom_sum₂_mul (u:E) z p
  have st := int_trace_as_sum (z^p)
  rw [trp,Int.cast_pow,Int.cast_natCast] at st
  have d : (u:E)^p-z^p=star (z^p) := by linear_combination st
  rw [d] at fac
  have norms := congrArg QuadraticAlgebra.norm fac
  rw [map_mul,QuadraticAlgebra.norm_star,map_pow,zn] at norms
  have lin : ((u:E)-z).norm=(u:ℤ)^2-tr z*u+v := by
    have a := affine_norm (u:ℤ) (-1) z
    simp only [Int.cast_natCast,Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg,zn] at a
    rw [a]
    ring
  rw [lin] at norms
  exact (mul_comm ..).trans norms

private theorem geom_residues {u q : ℕ} (z : E) (m : ℕ)
    (nv : (z.norm:ZMod q)=0) (tu : (tr z:ZMod q)=(u:ZMod q)) :
    ∃ A B : ℤ, (∑ i ∈ Finset.range (m+1), (u:E)^i*z^(m-i))=(A:E)+(B:E)*z ∧
      (A:ZMod q)=(u:ZMod q)^m ∧
      (A:ZMod q)+(u:ZMod q)*(B:ZMod q)=((m:ZMod q)+1)*(u:ZMod q)^m := by
  induction m with
  | zero => exact ⟨1,0,by simp,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨A,B,hs,ha,hb⟩ := ih
    refine ⟨(u:ℤ)^(m+1)-z.norm*B,A+tr z*B,?_,?_,?_⟩
    · rw [geom_sum₂_succ_eq (u:E) z,show m+1-1=m by omega,hs]
      push_cast
      linear_combination (B:E)*eisenstein_char_two z
    · push_cast
      simp [nv]
    · push_cast
      rw [nv,tu,zero_mul,sub_zero,hb]
      ring

/-- At any divisor of v where u agrees with the original trace, the
cofactor norm has residue p times the square of u^(p-1). -/
theorem trace_norm_cofactor_residue {u v p q : ℕ} (z : E) (hp : 0<p) (zn : z.norm=(v:ℤ))
    (qv : q∣v) (qt : (q:ℤ)∣(u:ℤ)-tr z) :
    (traceNormCofactor u p z:ZMod q)=(p:ZMod q)*((u:ZMod q)^(p-1))^2 := by
  have nv : (z.norm:ZMod q)=0 := by rw [zn,Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).mpr qv
  have tu : (tr z:ZMod q)=(u:ZMod q) := by
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qt
    push_cast at e
    exact (sub_eq_zero.mp e).symm
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨A,B,hs,ha,hb⟩ := geom_residues z m nv tu
  change (((∑ i ∈ Finset.range (m+1), (u:E)^i*z^(m-i)).norm : ℤ):ZMod q) =
    ((m+1:ℕ):ZMod q)*((u:ZMod q)^m)^2
  rw [hs,affine_norm]
  push_cast
  rw [nv,tu]
  calc
    _ = (A:ZMod q)*((A:ZMod q)+(u:ZMod q)*(B:ZMod q)) := by ring
    _ = _ := by rw [hb,ha]; ring

/-- The divided-difference norm is a unit at every matching prime
coprime to the exponent and to the scalar base. -/
theorem trace_norm_cofactor_not_dvd {u v p q : ℕ} (z : E) (hp : 0<p) (zn : z.norm=(v:ℤ))
    (hq : q.Prime) (qv : q∣v) (qt : (q:ℤ)∣(u:ℤ)-tr z)
    (qu : ¬q∣u) (qp : ¬q∣p) : ¬(q:ℤ)∣traceNormCofactor u p z := by
  let : Fact q.Prime := ⟨hq⟩
  have rez := trace_norm_cofactor_residue z hp zn qv qt
  have np : (p:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qp
  have nu : (u:ZMod q)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp qu
  intro d
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d] at rez
  exact (mul_ne_zero np (pow_ne_zero _ (pow_ne_zero _ nu))) rez.symm

/-- If q is prime to u and p and the two linear residues match at q,
the norm of u-z receives the entire p-fold valuation of v. -/
theorem trace_norm_full_prime_power {u v p q k : ℕ} (z : E) (hp : 0<p) (zn : z.norm=(v:ℤ))
    (trp : tr (z^p)=(u:ℤ)^p) (hq : q.Prime) (qv : q∣v)
    (qt : (q:ℤ)∣(u:ℤ)-tr z) (qu : ¬q∣u) (qp : ¬q∣p) (vk : q^k∣v) :
    (q:ℤ)^(p*k)∣(u:ℤ)^2-tr z*u+v := by
  have nd : ¬q∣(traceNormCofactor u p z).natAbs := fun h =>
    trace_norm_cofactor_not_dvd z hp zn hq qv qt qu qp
      (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have e := congrArg Int.natAbs (trace_norm_factorization z zn trp)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have d : q^(p*k)∣v^p := by rw [mul_comm p k,pow_mul]; exact pow_dvd_pow_of_dvd vk p
  have cop := (hq.coprime_iff_not_dvd.mpr nd).pow_left (p*k)
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_pow,Int.natAbs_natCast]
  exact cop.dvd_of_dvd_mul_right (e ▸ d)

/-- For nonzero norm, the full exponent of q in the first norm factor
is exactly p times the exponent in v. -/
theorem trace_norm_matching_prime_order {u v p q : ℕ} (z : E) (hp : 0<p) (vp : 0<v)
    (zn : z.norm=(v:ℤ)) (trp : tr (z^p)=(u:ℤ)^p) (hq : q.Prime) (qv : q∣v)
    (qt : (q:ℤ)∣(u:ℤ)-tr z) (qu : ¬q∣u) (qp : ¬q∣p) :
    ((u:ℤ)^2-tr z*u+v).natAbs.factorization q=p*v.factorization q := by
  have nd : ¬q∣(traceNormCofactor u p z).natAbs := fun h =>
    trace_norm_cofactor_not_dvd z hp zn hq qv qt qu qp
      (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have e := congrArg Int.natAbs (trace_norm_factorization z zn trp)
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at e
  have nn := mul_ne_zero_iff.mp (e ▸ pow_ne_zero p vp.ne')
  have h := congrArg (fun a : ℕ => a.factorization q) e
  simpa only [Nat.factorization_mul nn.1 nn.2,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,add_zero,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul] using h

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem tame_chord_digit (u : ℕ) (a : E) {p : ℕ} (pp : p.Prime) (pg : 5≤p)
    (ne : a-(u:E)≠0) :
    ∃ K : E, chordGeometricFactor u a p=(a-(u:E))^(p-1)+
      (p:E)*((u:E)^(p-1)+(a-(u:E))*K) := by
  let X := a-(u:E)
  let f := fun i : ℕ => X^i*(u:E)^(p-i)*(p.choose i:E)
  have strip (n : ℕ) : ∑ i ∈ Finset.range (n+2), f i =
      (∑ i ∈ Finset.range n,f (i+2))+f 1+f 0 := by
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
  have st := strip (p-2)
  rw [show p-2+2=p by omega] at st
  have middle : (p:E)*X^2 ∣ ∑ i ∈ Finset.range (p-2),f (i+2) := by
    apply Finset.dvd_sum
    intro i hi
    have il := Finset.mem_range.mp hi
    obtain ⟨c,hc⟩:=pp.dvd_choose_self (k:=i+2) (by omega) (by omega)
    refine ⟨X^i*(u:E)^(p-(i+2))*(c:E),?_⟩
    simp only [f,hc,Nat.cast_mul,pow_add]
    ring
  obtain ⟨K,km⟩:=middle
  have sum : (X+(u:E))^p=(p:E)*X^2*K+X*(u:E)^(p-1)*(p:E)+(u:E)^p+X^p := by
    rw [add_pow]
    change ∑ i ∈ Finset.range (p+1),f i=_
    rw [Finset.sum_range_succ,st,km]
    simp [f]
  have prod := chord_linear_times_geometric u a p
  refine ⟨K,?_⟩
  apply mul_left_cancel₀ ne
  change X*chordGeometricFactor u a p=X*(X^(p-1)+(p:E)*((u:E)^(p-1)+X*K))
  have diff : X*chordGeometricFactor u a p=a^p-(u:E)^p := by dsimp only [X]; linear_combination -prod
  rw [diff,show a^p=(X+(u:E))^p by simp [X],sum]
  rw [show X^p=X*X^(p-1) by rw [←pow_succ',Nat.sub_add_cancel pp.pos]]
  ring

private theorem tame_norm_expansion (X K : E) (p t m : ℕ) :
    (X^(m+1)+(p:E)*((t:E)+X*K)).norm =
      X.norm^(m+1)+(p:ℤ)*((t:ℤ)*tr (X^(m+1))+X.norm*tr (X^m*star K))+
        (p:ℤ)^2*((t:E)+X*K).norm := by
  apply QuadraticAlgebra.algebraMap_injective (R:=ℤ) (a:=(-1:ℤ)) (b:=(-1:ℤ))
  simp only [map_add,map_mul,map_pow,map_natCast,QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    trace_in_ring,star_add,star_mul,star_pow,star_star,star_natCast,pow_succ,mul_pow]
  ring

private theorem prime_divides_scalar_from_trace_norm {p : ℕ} (pp : p.Prime) (pg : 5≤p)
    (X : E) (dt : (p:ℤ)∣tr X) (dn : (p:ℤ)∣X.norm) : (p:E)∣X := by
  have pi := Nat.prime_iff_prime_int.mp pp
  have d : (p:ℤ)∣3*X.im^2 := by
    rw [show 3*X.im^2=4*X.norm-(tr X)^2 by linarith only [eis_discriminant X]]
    exact dvd_sub (dvd_mul_of_dvd_right dn _) (dvd_pow dt (by decide : 2≠0))
  have notsmall (n : ℕ) (nn : 0<n) (lt : n<p) : ¬(p:ℤ)∣(n:ℤ) := by exact_mod_cast Nat.not_dvd_of_pos_of_lt nn lt
  have di := pi.dvd_of_dvd_pow ((pi.dvd_mul.mp d).resolve_left (notsmall 3 (by decide) (by omega)))
  have dr := pi.dvd_mul.mp (show (p:ℤ)∣2*X.re by
    rw [show 2*X.re=tr X+X.im by dsimp [tr]; ring]
    exact dvd_add dt di)
  obtain ⟨r,hr⟩ := dr.resolve_left (notsmall 2 (by decide) (by omega))
  obtain ⟨s,hs⟩ := di
  refine ⟨⟨r,s⟩,?_⟩
  ext
  · simp [hr]
  · simp [hs]

/-- For a primitive powered chord the rational exponent prime occurs at
most once in the norm of the geometric quotient. -/
theorem primitive_chord_geometric_norm_tame {u p : ℕ} (a : E) (pp : p.Prime) (pg : 5≤p)
    (co : u.Coprime a.norm.natAbs) (prim : ¬(p:E)∣(u:E)^p-a^p) :
    ¬(p:ℤ)^2∣(chordGeometricFactor u a p).norm := by
  let X := a-(u:E)
  let B := chordGeometricFactor u a p
  let m := p-2
  let t := u^(p-1)
  have e : m+1=p-1 := by dsimp [m]; omega
  have mp : 2 ≤ m+1 := by dsimp [m]; omega
  have nx : ¬(p:E)∣X := by
    intro dx
    have d : (p:E)∣(u:E)-a := by simpa only [X,neg_sub] using dvd_neg.mpr dx
    exact prim ((d.trans (dvd_mul_right _ B)).trans ((chord_linear_times_geometric u a p) ▸ dvd_rfl))
  have xn : X≠0 := fun z => nx (z ▸ dvd_zero _)
  obtain ⟨K,hd⟩:=tame_chord_digit u a pp pg xn
  have b : B=X^(m+1)+(p:E)*((t:E)+X*K) := by simpa only [X,B,t,e,Nat.cast_pow] using hd
  have form := tame_norm_expansion X K p t m
  rw [←b] at form
  intro twice
  change (p:ℤ)^2∣B.norm at twice
  have pi := Nat.prime_iff_prime_int.mp pp
  have pn : (p:ℤ)≠0 := by exact_mod_cast pp.ne_zero
  have dn : (p:ℤ)∣X.norm := by
    have dB := (dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans twice
    have d := dvd_sub (dvd_sub dB
      (dvd_mul_of_dvd_left (dvd_pow_self (p:ℤ) (by decide : 2≠0)) (((t:E)+X*K).norm)))
      (dvd_mul_right (p:ℤ) ((t:ℤ)*tr (X^(m+1))+X.norm*tr (X^m*star K)))
    apply pi.dvd_of_dvd_pow (n:=m+1)
    simpa only [form,add_sub_cancel_right] using d
  have du : ¬p∣u := by
    intro pu
    have ui : (p:ℤ)∣(u:ℤ) := by exact_mod_cast pu
    have xnorm : X.norm=a.norm+(u:ℤ)^2-tr a*u := by
      simp only [X,eis_norm,tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
        QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast]
      ring
    have av : (p:ℤ)∣a.norm := by
      rw [show a.norm=X.norm+tr a*u-(u:ℤ)^2 by rw [xnorm];ring]
      exact dvd_sub (dvd_add dn (dvd_mul_of_dvd_right ui _)) (dvd_pow ui (by decide : 2≠0))
    exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt pu (by simpa using Int.natAbs_dvd_natAbs.mpr av)) co
  have dt : ¬(p:ℤ)∣(t:ℤ) := by
    exact_mod_cast (fun d => du (pp.dvd_of_dvd_pow d) : ¬p∣u^(p-1))
  have dx2 : (p:ℤ)^2∣X.norm^(m+1) := (pow_dvd_pow_of_dvd dn 2).trans (pow_dvd_pow _ mp)
  have second := dvd_sub (dvd_sub twice (dvd_mul_right ((p:ℤ)^2) (((t:E)+X*K).norm))) dx2
  rw [form,add_sub_cancel_right,add_sub_cancel_left,pow_two (p:ℤ)] at second
  have inner := (mul_dvd_mul_iff_left pn).mp second
  have mult : (p:ℤ)∣(t:ℤ)*tr (X^(m+1)) := by
    simpa only [add_sub_cancel_right] using dvd_sub inner (dvd_mul_of_dvd_left dn (tr (X^m*star K)))
  have tracepow := (pi.dvd_mul.mp mult).resolve_left dt
  have dif := dn.trans (trace_mod_norm X (by omega : 0 < m+1))
  have trdiv : (p:ℤ)∣tr X := pi.dvd_of_dvd_pow (show (p:ℤ)∣(tr X)^(m+1) by
    simpa only [sub_sub_cancel] using dvd_sub tracepow dif)
  exact nx (prime_divides_scalar_from_trace_norm pp pg X trdiv dn)

/-- Every nontrivially rotated cubic chord has geometric-factor norm
with exponent-prime valuation at most one. -/
theorem cubic_chord_geometric_norm_tame {x y : ℤ} {C p k : ℕ}
    (L : SignedPowerLayer x y C p) (co : IsCoprime x y) (pp : p.Prime) (pg : 5≤p)
    (survives : ¬3∣k*p) :
    ¬(p:ℤ)^2∣(chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm := by
  apply primitive_chord_geometric_norm_tame _ pp pg _ (cubic_no_odd_scalar_prime_on_powered_chord L co pp (by omega) survives)
  simpa [map_mul,map_pow,show eisensteinOmega.norm=1 by decide,L.norm] using L.cop

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private def chord_eval {K : Type*} [Field K] (w : K) (hw : w^2+w+1=0) : E →+* K where
  toFun z := (z.re:K)+(z.im:K)*w
  map_one' := by change ((1:ℤ):K)+((0:ℤ):K)*w=1; simp
  map_zero' := by change ((0:ℤ):K)+((0:ℤ):K)*w=0; simp
  map_add' a b := by simp; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -(a.im:K)*(b.im:K)*hw

private theorem chord_geometric_ratio_order {K : Type*} [Field K] {q : ℕ} [CharP K q]
    {u v p : ℕ} (a : E) (f : E →+* K) (an : a.norm=(v:ℤ)) (co : u.Coprime v)
    (pp : p.Prime) (qq : q.Prime) (ne : q≠p) (hit : f (chordGeometricFactor u a p)=0) :
    orderOf (f a/(u:K))=p := by
  have hn := congrArg f (QuadraticAlgebra.algebraMap_norm_eq_mul_star a)
  change f ((a.norm:ℤ):E)=f (a*star a) at hn
  rw [map_mul,map_intCast,an,Int.cast_natCast] at hn
  have eq := congrArg f (chord_linear_times_geometric u a p)
  simp only [map_mul,map_sub,map_pow,map_natCast,hit,mul_zero] at eq
  have pow : (u:K)^p=(f a)^p := sub_eq_zero.mp eq.symm
  have un : (u:K)≠0 := by
    intro zero
    have az : f a=0 := by
      by_contra nz
      exact pow_ne_zero p nz (by simpa only [zero,zero_pow pp.ne_zero] using pow.symm)
    have vz : (v:K)=0 := by simpa only [az,zero_mul] using hn
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt ((CharP.cast_eq_zero_iff K q u).mp zero)
      ((CharP.cast_eq_zero_iff K q v).mp vz)) co
  have powratio : (f a/(u:K))^p=1 := by
    rw [div_pow,←pow,div_self (pow_ne_zero p un)]
  let : Fact p.Prime := ⟨pp⟩
  apply orderOf_eq_prime powratio
  intro one
  have same := (div_eq_one_iff_eq un).mp one
  have h := hit
  simp only [chordGeometricFactor,map_sum,map_mul,map_pow,map_natCast,same,geom_sum₂_self] at h
  have np : (p:K)≠0 := fun e => ne ((Nat.prime_dvd_prime_iff_eq qq pp).mp
    ((CharP.cast_eq_zero_iff K q p).mp e))
  exact (mul_ne_zero np (pow_ne_zero _ un)) h

/-- Every odd cofactor prime distinct from the exponent selects a cubic
coordinate in its own residue field. The geometric ratio has exact order p
there, and the selected cubic coordinate has exact order three. -/
theorem cubic_rotated_cofactor_prime_period {x y : ℤ} {C p q k : ℕ}
    (L : SignedPowerLayer x y C p) (co : IsCoprime x y) (pp : p.Prime) (pg : 5≤p)
    (qq : q.Prime) (odd : 3≤q) (ne : q≠p) (survives : ¬3∣k*p)
    (hit : (q:ℤ)∣(chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm) :
    letI : Fact q.Prime := ⟨qq⟩
    let a := eisensteinOmega^k*L.z
    3*p∣q-1 ∧ ∃ w : ZMod q, w^2+w+1=0 ∧ orderOf w=3 ∧
      orderOf (((a.re:ZMod q)+(a.im:ZMod q)*w)/(L.u:ZMod q))=p := by
  let : Fact q.Prime := ⟨qq⟩
  let a := eisensteinOmega^k*L.z
  let B := chordGeometricFactor L.u a p
  have normB : (B.norm:ZMod q)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hit
  rw [eis_norm] at normB
  push_cast at normB
  have ni : (B.im:ZMod q)≠0 := by
    intro iz
    have rz : (B.re:ZMod q)=0 := by
      by_contra e
      exact pow_ne_zero 2 e (by simpa [iz] using normB)
    obtain ⟨A,hA⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp rz
    obtain ⟨D,hD⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp iz
    have div : (q:E)∣B := ⟨⟨A,D⟩,by
      ext <;> simp [hA,hD]⟩
    apply cubic_no_odd_scalar_prime_on_powered_chord L co qq odd survives
    rw [←chord_linear_times_geometric]
    exact dvd_mul_of_dvd_right div _
  let w := -(B.re:ZMod q)/(B.im:ZMod q)
  have hw : w^2+w+1=0 := by dsimp [w]; field_simp; linear_combination normB
  let f := chord_eval w hw
  have kill : f B=0 := by
    change (B.re:ZMod q)+(B.im:ZMod q)*(-(B.re:ZMod q)/(B.im:ZMod q))=0
    field_simp
    ring
  have an : a.norm=(L.v:ℤ) := by simp [a,show eisensteinOmega.norm=1 by decide,L.norm]
  have ord := chord_geometric_ratio_order a f an L.cop pp qq ne kill
  have nz : f a/(L.u:ZMod q)≠0 := by
    intro zero
    rw [zero,orderOf_zero] at ord
    omega
  have pd : p∣q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have qbig := Nat.le_of_dvd (by omega : 0<q-1) pd
  have three : (3:ZMod q)≠0 := fun z => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<q))
    ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have pow3 : w^3=1 := by linear_combination (w-1)*hw
  have wne : w≠1 := by intro e; rw [e] at hw; exact three (by linear_combination hw)
  have w0 : w≠0 := by intro e; rw [e] at hw; simp at hw
  have o3 := orderOf_eq_prime (p:=3) pow3 wne
  have td : 3∣q-1 := o3 ▸ ZMod.orderOf_dvd_card_sub_one w0
  have cp := (Nat.coprime_primes Nat.prime_three pp).mpr (show 3≠p by omega)
  exact ⟨cp.mul_dvd_of_dvd_of_dvd td pd,w,hw,o3,ord⟩

/-- The field of four elements excludes the even prime from the geometric
factor of any primitive norm pair for a prime exponent of at least five. -/
theorem chord_geometric_norm_odd {u v p : ℕ} (a : E) (an : a.norm=(v:ℤ))
    (co : u.Coprime v) (pp : p.Prime) (pg : 5≤p) :
    ¬(2:ℤ)∣(chordGeometricFactor u a p).norm := by
  intro hit
  let K := GaloisField 2 2
  let B := chordGeometricFactor u a p
  have card : Nat.card K=4 := GaloisField.card 2 2 (by decide)
  have units : Nat.card Kˣ=3 := by rw [Nat.card_units,card]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Kˣ)
  let w : K := g
  have wo : orderOf w=3 := orderOf_units.trans (hg.trans units)
  have cn := pow_orderOf_eq_one w
  rw [wo] at cn
  have w1 : w≠1 := by intro h; rw [h,orderOf_one] at wo; omega
  have hw : w^2+w+1=0 := (mul_eq_zero.mp (show (w-1)*(w^2+w+1)=0 by linear_combination cn))
    |>.resolve_left (sub_ne_zero.mpr w1)
  have other : (-1-w)^2+(-1-w)+1=0 := by linear_combination hw
  have nz : (B.norm:K)=0 := by
    obtain ⟨t,ht⟩ := hit
    change (chordGeometricFactor u a p).norm=_ at ht
    change ((chordGeometricFactor u a p).norm:K)=0
    rw [ht,Int.cast_mul]
    have c : (2:K)=0 := CharP.cast_eq_zero K 2
    exact mul_eq_zero_of_left (by simpa only [Int.cast_ofNat] using c) _
  have split : chord_eval w hw B*chord_eval (-1-w) other B=0 := by
    change ((B.re:K)+(B.im:K)*w)*((B.re:K)+(B.im:K)*(-1-w))=0
    rw [eis_norm] at nz
    simp only [Int.cast_add,Int.cast_sub,Int.cast_pow,Int.cast_mul] at nz
    linear_combination nz-(B.im:K)^2*hw
  have impossible (f : E →+* K) (kill : f B=0) : False := by
    let z := f a/(u:K)
    have ord : orderOf z=p := chord_geometric_ratio_order a f an co pp Nat.prime_two
      (by omega) kill
    have zn : z≠0 := by intro zero; rw [zero,orderOf_zero] at ord; omega
    have eq : orderOf z=orderOf (Units.mk0 z zn) := orderOf_units (y:=Units.mk0 z zn)
    have pd := orderOf_dvd_natCard (Units.mk0 z zn)
    rw [←eq,ord,units] at pd
    have := Nat.le_of_dvd (by decide : 0<3) pd
    omega
  exact (mul_eq_zero.mp split).elim (impossible _) (impossible _)

/-- Every rational cofactor prime away from the exponent is one modulo
three times the exponent. This includes both surviving cubic rotations. -/
theorem cubic_chord_geometric_period {x y : ℤ} {C p q k : ℕ}
    (L : SignedPowerLayer x y C p) (co : IsCoprime x y) (pp : p.Prime) (pg : 5≤p)
    (qq : q.Prime) (ne : q≠p) (survives : ¬3∣k*p)
    (hit : (q:ℤ)∣(chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm) :
    3*p∣q-1 := by
  have odd : 3≤q := by
    by_contra! low
    obtain rfl : q=2 := by have := qq.two_le; omega
    exact chord_geometric_norm_odd (eisensteinOmega^k*L.z)
      (by simp [show eisensteinOmega.norm=1 by decide,L.norm]) L.cop pp pg hit
  exact (cubic_rotated_cofactor_prime_period L co pp pg qq odd ne survives hit).1

/-- The cofactor prime is odd, so its predecessor contains the full
factor six times the exponent. -/
theorem cubic_chord_geometric_period_six {x y : ℤ} {C p q k : ℕ}
    (L : SignedPowerLayer x y C p) (co : IsCoprime x y) (pp : p.Prime) (pg : 5≤p)
    (qq : q.Prime) (ne : q≠p) (survives : ¬3∣k*p)
    (hit : (q:ℤ)∣(chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm) :
    6*p∣q-1 := by
  have per := cubic_chord_geometric_period L co pp pg qq ne survives hit
  have qge := qq.two_le
  have large := Nat.le_of_dvd (by omega : 0<q-1) per
  have cp := (Nat.prime_two.coprime_iff_not_dvd.mpr (by decide : ¬2∣3)).mul_right
    ((Nat.coprime_primes Nat.prime_two pp).mpr (by omega : 2≠p))
  obtain ⟨d,hd⟩ := qq.odd_of_ne_two (by omega)
  simpa only [←Nat.mul_assoc] using cp.mul_dvd_of_dvd_of_dvd (by omega : 2∣q-1) per

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
open BealLayers.QuinticCubes

/-- The ratio of the two powered and unpowered chord norms leaves a
cofactor larger than every possible contribution from 2 and the index
prime with both multiplicities bounded by two. -/
theorem chord_geometric_height {u p A B M : ℕ} (pg : 5≤p) (pu : p≤u)
    (upper : A<4*u^2) (lower : (u^p)^2<M) (fac : A*B=M) : 4*p^2<B := by
  have up : 0<u := by omega
  have sq : 16≤u^2 := by have := Nat.pow_le_pow_left (show 4≤u by omega) 2; norm_num at this; omega
  have height : 16*u^4≤(u^p)^2 := by
    calc 16*u^4 ≤ u^2*u^4 := Nat.mul_le_mul_right _ sq
         _ = u^6 := by ring
         _ ≤ u^(p*2) := Nat.pow_le_pow_right up (by omega)
         _ = (u^p)^2 := pow_mul .. 
  by_contra! small
  have b : B≤4*u^2 := small.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left pu 2))
  have h := Nat.mul_le_mul upper.le b
  rw [fac,show 4*u^2*(4*u^2)=16*u^4 by ring] at h
  omega

/-- Removing the possible dyadic and index contributions leaves an odd
prime whenever the cofactor exceeds their combined height. -/
theorem chord_large_cofactor_odd_prime {B p : ℕ} (pp : p.Prime) (pg : 5≤p)
    (big : 4*p^2<B) (dyadic : ¬8∣B) (index : ¬p^3∣B) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣B := by
  have pos : 0<B := by omega
  have maxpos : 0<4*p^2 := by positivity
  by_contra! no
  have bound : B∣4*p^2 := (Nat.factorization_le_iff_dvd pos.ne' maxpos.ne').mp (by
    intro q
    by_cases supported : q∈B.primeFactors
    · have qq := Nat.prime_of_mem_primeFactors supported
      have qb := Nat.dvd_of_mem_primeFactors supported
      by_cases q2 : q=2
      · subst q
        have small : B.factorization 2≤2 := by
          by_contra! high
          exact dyadic ((Nat.prime_two.pow_dvd_iff_le_factorization pos.ne').mpr high)
        exact small.trans ((Nat.prime_two.pow_dvd_iff_le_factorization maxpos.ne').mp
          (show 2^2∣4*p^2 from dvd_mul_right _ _))
      · have same : q=p := by by_contra miss; exact no q qq q2 miss qb
        subst q
        have small : B.factorization p≤2 := by
          by_contra! high
          exact index ((pp.pow_dvd_iff_le_factorization pos.ne').mpr high)
        exact small.trans ((pp.pow_dvd_iff_le_factorization maxpos.ne').mp (dvd_mul_left _ _))
    · have zero : B.factorization q=0 := Finsupp.notMem_support_iff.mp (by simpa using supported)
      simp [zero])
  exact big.not_ge (Nat.le_of_dvd maxpos bound)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
open BealLayers.QuinticCubes

private theorem projected_chord_index_bound {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (xp:0<x) (yp:0<y) (pp:p.Prime) (pg:5≤p) : p≤L.u := by
  have gen {n : ℕ} (h : n=p^(0+1)) (M : SignedPowerLayer x y C n) :
      ∃ t : ℕ, t.Prime ∧ t∣M.u ∧ (6*p∣t-1 ∨ 6*p∣t+1) := by
    subst n
    obtain ⟨t,tt,tu,h|h⟩ := positive_linear_order_on_layer (k:=0) M xp yp pp pg
    · exact ⟨t,tt,tu,Or.inl (by simpa using h.2)⟩
    · exact ⟨t,tt,tu,Or.inr (by simpa using h.2)⟩
  obtain ⟨t,tt,tu,h|h⟩ := gen (by simp) L <;> have := Nat.le_of_dvd L.u_pos tu
  · have tt2 := tt.two_le
    have := Nat.le_of_dvd (by omega : 0<t-1) h
    omega
  · have := Nat.le_of_dvd (by omega : 0<t+1) h
    omega

private theorem projected_chord_geometric_split {u p j : ℕ} (z : E) (j12 : j=1 ∨ j=2)
    (survives : ¬3∣p) : ∃ k : ℕ, (k=1 ∨ k=2) ∧
      rotatedTraceNorm u z k*(chordGeometricFactor u (eisensteinOmega^k*z) p).norm =
      rotatedTraceNorm (u^p) (z^p) j := by
  have m : p%3=1 ∨ p%3=2 := by omega
  obtain ⟨k,k12,h⟩ : ∃ k : ℕ, (k=1 ∨ k=2) ∧ (k*p)%3=j := by
    rcases j12 with rfl|rfl <;> rcases m with hm|hm
    · exact ⟨1,Or.inl rfl,by simpa using hm⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,by simpa using hm⟩
  have root : (eisensteinOmega^k)^p=eisensteinOmega^j := by
    rw [←pow_mul,←h]
    conv_lhs => rw [←Nat.mod_add_div (k*p) 3]
    rw [pow_add,pow_mul,show eisensteinOmega^3=1 by decide,one_pow,mul_one]
  have fac := congrArg QuadraticAlgebra.norm (chord_linear_times_geometric u (eisensteinOmega^k*z) p)
  rw [map_mul,mul_pow,root,←Nat.cast_pow] at fac
  exact ⟨k,k12,fac⟩

/-- A prime in the geometric cofactor of either orientation can be chosen away from the exponent prime. -/
theorem signed_chord_cofactor_prime_witness {x y : ℤ} {C p M j : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (co : IsCoprime x y) (pp : p.Prime) (pg : 5≤p)
    (j12 : j=1 ∨ j=2) (mark : rotatedTraceNorm (L.u^p) (L.z^p) j=(M:ℤ))
    (lower : (L.u^p)^2<M) : ∃ k q : ℕ, (k=1 ∨ k=2) ∧ q.Prime ∧ q≠p ∧ q∣M ∧ ¬3∣k*p ∧
      (q:ℤ)∣(chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm := by
  have np : ¬3∣p := fun d => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
  obtain ⟨k,k12,fac⟩ := projected_chord_geometric_split (u:=L.u) L.z j12 np
  let A := (rotatedTraceNorm L.u L.z k).natAbs
  let B := (chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm.natAbs
  have prod : A*B=M := by
    simpa only [A,B,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs (fac.trans mark)
  have kk : ¬3∣k := by rcases k12 with rfl|rfl <;> decide
  have kp := Nat.prime_three.not_dvd_mul kk np
  have ap := signed_layer_rotated_norm_ge_thirty_four L xp yp pp pg kk
  have hi := signed_layer_rotated_norm_lt_four L xp yp k
  have cast : (A:ℤ)=rotatedTraceNorm L.u L.z k := Int.natAbs_of_nonneg (by omega)
  have au : A<4*L.u^2 := by exact_mod_cast (by omega : (A:ℤ)<4*(L.u:ℤ)^2)
  have big := chord_geometric_height pg (projected_chord_index_bound L xp yp pp pg) au lower prod
  have bp : p<B := by nlinarith [sq_nonneg (p-1:ℤ),show (p:ℤ)≤(p:ℤ)^2 by nlinarith [sq_nonneg ((p:ℤ)-1)]]
  have tame : ¬p^2∣B := by
    intro hit
    apply cubic_chord_geometric_norm_tame L co pp pg kp
    exact Int.natAbs_dvd_natAbs.mp (by simpa [B] using hit)
  obtain ⟨q,qq,ne,hit⟩ : ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣B := by
    by_cases pb : p∣B
    · obtain ⟨c,e⟩ := pb
      have ch : 1<c := by
        by_contra! small
        have := Nat.mul_le_mul_left p small
        rw [←e,mul_one] at this
        omega
      obtain ⟨q,qq,qc⟩ := Nat.exists_prime_and_dvd (by omega : c≠1)
      have ne : q≠p := by
        rintro rfl
        exact tame (by simpa only [e,pow_two] using Nat.mul_dvd_mul_left q qc)
      exact ⟨q,qq,ne,e ▸ dvd_mul_of_dvd_right qc p⟩
    · obtain ⟨q,qq,h⟩ := Nat.exists_prime_and_dvd (by omega : B≠1)
      exact ⟨q,qq,fun e => pb (e ▸ h),h⟩
  exact ⟨k,q,k12,qq,ne,prod ▸ dvd_mul_of_dvd_right hit A,kp,
    Int.natAbs_dvd_natAbs.mp (by simpa [B] using hit)⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- Cubing removes a cubic twist of a p-power without disturbing the
primitive top p-layer. The untwisted cube has the full prime-power order. -/
theorem order_of_projected_cubic_twist {G : Type*} [CommMonoid G] {p k j : ℕ}
    (pp : p.Prime) (pg : 5≤p) (w X : G) (wc : w^3=1)
    (ord : orderOf (w^j*X^(p^k))=p) : orderOf (X^3)=p^(k+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let t := w^j*X^(p^k)
  have cube : t^3=(X^3)^(p^k) := by
    dsimp only [t]
    rw [mul_pow,pow_right_comm w j 3,wc,one_pow,one_mul,pow_right_comm X (p^k) 3]
  have fin : t^p=1 := ord ▸ pow_orderOf_eq_one t
  apply orderOf_eq_prime_pow
  · intro small
    have dv : p∣3 := ord ▸ orderOf_dvd_of_pow_eq_one (cube.trans small)
    have := Nat.le_of_dvd (by decide : 0<3) dv
    omega
  · rw [pow_succ p k,pow_mul,←cube,pow_right_comm t 3 p,fin,one_pow]

/-- For the last p-step of a p^(k+1)-layer, every cofactor prime away
from p has predecessor divisible by six times the full prime power. -/
theorem cubic_chord_geometric_prime_power_period {x y : ℤ} {C p q k j : ℕ}
    (L : SignedPowerLayer x y C (p^(k+1))) (co : IsCoprime x y) (pp : p.Prime) (pg : 5≤p)
    (qq : q.Prime) (ne : q≠p) (survives : ¬3∣j*p)
    (hit : (q:ℤ)∣(chordGeometricFactor (L.u^(p^k)) (eisensteinOmega^j*L.z^(p^k)) p).norm) :
    6*p^(k+1)∣q-1 := by
  let S := L.project (pow_succ p k) (pow_pos pp.pos k)
  have small := cubic_chord_geometric_period_six S co pp pg qq ne survives hit
  have qg := Nat.le_of_dvd (by have := qq.two_le; omega : 0<q-1) small
  obtain ⟨_,w,hw,ow,ord⟩ := cubic_rotated_cofactor_prime_period S co pp pg qq (by omega)
    ne survives hit
  let : Fact q.Prime := ⟨qq⟩
  have poly : w*w=(-1:ℤ) • (1:ZMod q)+(-1:ℤ) • w := by
    simp; linear_combination hw
  let f : E →ₐ[ℤ] ZMod q := QuadraticAlgebra.lift ⟨w,poly⟩
  have eval (z : E) : f z=(z.re:ZMod q)+(z.im:ZMod q)*w := by
    change z.re • (1:ZMod q)+z.im • w=_
    simp [zsmul_eq_mul]
  have omegaEval : f eisensteinOmega=w := by rw [eval]; simp [eisensteinOmega]
  let X := f L.z/(L.u:ZMod q)
  have projected : orderOf (w^j*X^(p^k))=p := by
    change orderOf (((((eisensteinOmega^j*L.z^(p^k)).re):ZMod q)+
      (((eisensteinOmega^j*L.z^(p^k)).im):ZMod q)*w)/((L.u^(p^k):ℕ):ZMod q))=p at ord
    rw [←eval,map_mul,map_pow,map_pow,omegaEval,Nat.cast_pow] at ord
    simpa only [X,div_pow,mul_div_assoc] using ord
  have wc : w^3=1 := ow ▸ pow_orderOf_eq_one w
  have exactOrder := order_of_projected_cubic_twist pp pg w X wc projected
  have nz : X^3≠0 := by
    intro zero
    rw [zero,orderOf_zero] at exactOrder
    exact (pow_ne_zero _ pp.ne_zero) exactOrder.symm
  have pd : p^(k+1)∣q-1 := exactOrder ▸ ZMod.orderOf_dvd_card_sub_one nz
  have six := (dvd_mul_right 6 p).trans small
  have cop : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 from d) with e|e
    · have := Nat.le_of_dvd (by decide : 0<2) e; omega
    · have := Nat.le_of_dvd (by decide : 0<3) e; omega)
  exact (cop.symm.pow_right _).mul_dvd_of_dvd_of_dvd six pd

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

private theorem primitive_chord_avoids_cube_sum {U V : ℕ} (co : U.Coprime V) (nr : ¬3∣U+V) :
    (U^2+2*U*V+4*V^2).Coprime (U^3+V^3) := by
  by_contra bad
  obtain ⟨q,qq,d,s⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  let : Fact q.Prime := ⟨qq⟩
  have quad := (ZMod.natCast_eq_zero_iff _ _).mpr d
  have cube := (ZMod.natCast_eq_zero_iff _ _).mpr s
  push_cast at quad cube
  have vn : (V:ZMod q)≠0 := by
    intro vv
    have uu : (U:ZMod q)^3=0 := by simpa only [vv,zero_pow (by decide : 3≠0),add_zero] using cube
    have zero := (pow_eq_zero_iff (by decide : 3≠0)).mp uu
    exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp zero)
      ((ZMod.natCast_eq_zero_iff _ _).mp vv)) co
  have res : (3:ZMod q)^2*(V:ZMod q)^3=0 := by
    linear_combination cube-((U:ZMod q)-2*V)*quad
  have three := (pow_eq_zero_iff (by decide : 2≠0)).mp
    ((mul_eq_zero.mp res).resolve_right (pow_ne_zero _ vn))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq qq Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 q).mp three)
  apply nr
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [ZMod.pow_card,Nat.cast_add] using cube

/-- If the sum of two primitive inputs is nonzero modulo three, every
prime on either original quadratic chord avoids their sum of cubes. -/
theorem cubic_chords_coprime_output {U V : ℕ} (co : U.Coprime V) (nr : ¬3∣U+V) :
    ((U^2+2*U*V+4*V^2)*(4*U^2+2*U*V+V^2)).Coprime (U^3+V^3) := by
  apply (primitive_chord_avoids_cube_sum co nr).mul_left
  have rev := primitive_chord_avoids_cube_sum co.symm (by simpa only [Nat.add_comm V U] using nr)
  rwa [show V^2+2*V*U+4*U^2=4*U^2+2*U*V+V^2 by ring,Nat.add_comm (V^3) (U^3)] at rev

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- Each original chord carries a different prime whose residue group
contains the full specified prime-power part of the output exponent. -/
theorem unramified_cubic_prime_power_chord_pair {U V C r p k : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pk : p^(k+1)∣r) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧ q∣U^2+2*U*V+4*V^2 ∧
      s∣4*U^2+2*U*V+V^2 ∧ ¬q∣C ∧ ¬s∣C ∧ 6*p^(k+1)∣q-1 ∧ 6*p^(k+1)∣s-1 := by
  let n := p^(k+1)
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0<6) h
    interval_cases p <;> norm_num at *)
  have eqn : U^3+V^3=(C^(r/n))^n := by rwa [←pow_mul,Nat.div_mul_cancel pk]
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/n)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqn) (by exact_mod_cast nr) (six.pow_left (k+1))
    ((pp.odd_of_ne_two (by omega)).pow)
  let S := L.project (pow_succ p k) (pow_pos pp.pos k)
  have line : U+V=S.u^p := by exact_mod_cast S.linear
  have ux : (0:ℤ)<U := by exact_mod_cast up
  have vy : (0:ℤ)<V := by exact_mod_cast vp
  let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  let T := rotatedTraceNorm (S.u^p) (S.z^p)
  have par : (T 1=(P:ℤ) ∧ T 2=(Q:ℤ)) ∨ (T 1=(Q:ℤ) ∧ T 2=(P:ℤ)) := by
    simpa [T,P,Q] using cubic_powered_rotation_forms S
  have pbound : (S.u^p)^2<P := by rw [←line]; dsimp only [P]; nlinarith [sq_pos_of_pos vp]
  have qbound : (S.u^p)^2<Q := by rw [←line]; dsimp only [Q]; nlinarith [sq_pos_of_pos up]
  have each {M j : ℕ} (ij : j=1 ∨ j=2) (form : T j=(M:ℤ)) (height : (S.u^p)^2<M) :
      ∃ q : ℕ, q.Prime ∧ q∣M ∧ 6*p^(k+1)∣q-1 := by
    obtain ⟨i,q,_,qq,ne,div,live,hit⟩ :=
      signed_chord_cofactor_prime_witness S ux vy (co.cast (R:=ℤ)) pp pg ij form height
    exact ⟨q,qq,div,cubic_chord_geometric_prime_power_period L (co.cast (R:=ℤ)) pp pg qq ne live hit⟩
  have pair : (∃ q : ℕ, q.Prime ∧ q∣P ∧ 6*p^(k+1)∣q-1) ∧
      (∃ s : ℕ, s.Prime ∧ s∣Q ∧ 6*p^(k+1)∣s-1) := by
    rcases par with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨each (Or.inl rfl) a pbound,each (Or.inr rfl) b qbound⟩
    · exact ⟨each (Or.inr rfl) b pbound,each (Or.inl rfl) a qbound⟩
  obtain ⟨⟨q,qq,qP,qp⟩,⟨s,ss,sQ,sp⟩⟩ := pair
  have off : (P*Q).Coprime (C^r) := eq ▸ cubic_chords_coprime_output co nr
  have away {t : ℕ} (tt : t.Prime) (d : t∣P*Q) : ¬t∣C := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd tt.one_lt d (h.trans (dvd_pow_self C (by omega : r≠0)))) off
  have differ : q≠s := by
    rintro rfl
    have pn := Nat.le_of_dvd (pow_pos pp.pos (k+1)) (dvd_pow_self p (Nat.succ_ne_zero k))
    have q2 := qq.two_le
    have big := Nat.le_of_dvd (by omega : 0<q-1) qp
    have q7 := (cubic_chord_common_prime co qq (by omega) qP sQ).1
    omega
  exact ⟨q,s,qq,ss,differ,qP,sQ,away qq (dvd_mul_of_dvd_left qP Q),
    away ss (dvd_mul_of_dvd_right sQ P),qp,sp⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
open BealLayers.QuinticCubes

private theorem chord_index_le_linear {x y : ℤ} {C p : ℕ} (L : SignedPowerLayer x y C p)
    (xp:0<x) (yp:0<y) (pp:p.Prime) (pg:5≤p) : p≤L.u := by
  have gen {n : ℕ} (h : n=p^(0+1)) (M : SignedPowerLayer x y C n) :
      ∃ t : ℕ, t.Prime ∧ t∣M.u ∧ (6*p∣t-1 ∨ 6*p∣t+1) := by
    subst n
    obtain ⟨t,tt,tu,h|h⟩ := positive_linear_order_on_layer (k:=0) M xp yp pp pg
    · exact ⟨t,tt,tu,Or.inl (by simpa using h.2)⟩
    · exact ⟨t,tt,tu,Or.inr (by simpa using h.2)⟩
  obtain ⟨t,tt,tu,h|h⟩ := gen (by simp) L <;> have := Nat.le_of_dvd L.u_pos tu
  · have tt2 := tt.two_le
    have := Nat.le_of_dvd (by omega : 0<t-1) h
    omega
  · have := Nat.le_of_dvd (by omega : 0<t+1) h
    omega

private theorem oriented_chord_factors {u p j : ℕ} (z : E) (j12 : j=1 ∨ j=2)
    (survives : ¬3∣p) : ∃ k : ℕ, (k=1 ∨ k=2) ∧
      rotatedTraceNorm u z k*(chordGeometricFactor u (eisensteinOmega^k*z) p).norm =
      rotatedTraceNorm (u^p) (z^p) j := by
  have m : p%3=1 ∨ p%3=2 := by omega
  obtain ⟨k,k12,h⟩ : ∃ k : ℕ, (k=1 ∨ k=2) ∧ (k*p)%3=j := by
    rcases j12 with rfl|rfl <;> rcases m with hm|hm
    · exact ⟨1,Or.inl rfl,by simpa using hm⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,by simpa using hm⟩
  have root : (eisensteinOmega^k)^p=eisensteinOmega^j := by
    rw [←pow_mul,←h]
    conv_lhs => rw [←Nat.mod_add_div (k*p) 3]
    rw [pow_add,pow_mul,show eisensteinOmega^3=1 by decide,one_pow,mul_one]
  have fac := congrArg QuadraticAlgebra.norm (chord_linear_times_geometric u (eisensteinOmega^k*z) p)
  rw [map_mul,mul_pow,root,←Nat.cast_pow] at fac
  exact ⟨k,k12,fac⟩

/-- Every powered chord has a prime in its geometric cofactor, different
from the exponent prime, and hence congruent to one modulo six times p. -/
theorem signed_large_chord_period {x y : ℤ} {C p M j : ℕ} (L : SignedPowerLayer x y C p)
    (xp : 0<x) (yp : 0<y) (co : IsCoprime x y) (pp : p.Prime) (pg : 5≤p)
    (j12 : j=1 ∨ j=2) (mark : rotatedTraceNorm (L.u^p) (L.z^p) j=(M:ℤ))
    (lower : (L.u^p)^2<M) : ∃ q : ℕ, q.Prime ∧ q∣M ∧ 6*p∣q-1 := by
  have np : ¬3∣p := fun d => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
  obtain ⟨k,k12,fac⟩ := oriented_chord_factors (u:=L.u) L.z j12 np
  let A := (rotatedTraceNorm L.u L.z k).natAbs
  let B := (chordGeometricFactor L.u (eisensteinOmega^k*L.z) p).norm.natAbs
  have prod : A*B=M := by
    simpa only [A,B,Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs (fac.trans mark)
  have kk : ¬3∣k := by rcases k12 with rfl|rfl <;> decide
  have kp := Nat.prime_three.not_dvd_mul kk np
  have ap := signed_layer_rotated_norm_ge_thirty_four L xp yp pp pg kk
  have hi := signed_layer_rotated_norm_lt_four L xp yp k
  have cast : (A:ℤ)=rotatedTraceNorm L.u L.z k := Int.natAbs_of_nonneg (by omega)
  have au : A<4*L.u^2 := by exact_mod_cast (by omega : (A:ℤ)<4*(L.u:ℤ)^2)
  have big := chord_geometric_height pg (chord_index_le_linear L xp yp pp pg) au lower prod
  have bp : p<B := by nlinarith [sq_nonneg (p-1:ℤ),show (p:ℤ)≤(p:ℤ)^2 by nlinarith [sq_nonneg ((p:ℤ)-1)]]
  have tame : ¬p^2∣B := by
    intro hit
    apply cubic_chord_geometric_norm_tame L co pp pg kp
    exact Int.natAbs_dvd_natAbs.mp (by simpa [B] using hit)
  obtain ⟨q,qq,ne,hit⟩ : ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣B := by
    by_cases pb : p∣B
    · obtain ⟨c,e⟩ := pb
      have ch : 1<c := by
        by_contra! small
        have := Nat.mul_le_mul_left p small
        rw [←e,mul_one] at this
        omega
      obtain ⟨q,qq,qc⟩ := Nat.exists_prime_and_dvd (by omega : c≠1)
      have ne : q≠p := by
        rintro rfl
        exact tame (by simpa only [e,pow_two] using Nat.mul_dvd_mul_left q qc)
      exact ⟨q,qq,ne,e ▸ dvd_mul_of_dvd_right qc p⟩
    · obtain ⟨q,qq,h⟩ := Nat.exists_prime_and_dvd (by omega : B≠1)
      exact ⟨q,qq,fun e => pb (e ▸ h),h⟩
  exact ⟨q,qq,prod ▸ dvd_mul_of_dvd_right hit A,cubic_chord_geometric_period_six L co pp pg qq ne kp
    (Int.natAbs_dvd_natAbs.mp (by simpa [B] using hit))⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal
open BealLayers.QuinticCubes

/-- Each original chord of an unramified cubic power contains a prime
one modulo 6p outside C. The exact gcd bound forces two different primes. -/
theorem unramified_cubic_marked_chord_pair {U V C r p : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧ q∣U^2+2*U*V+4*V^2 ∧
      s∣4*U^2+2*U*V+V^2 ∧ ¬q∣C ∧ ¬s∣C ∧ 6*p∣q-1 ∧ 6*p∣s-1 := by
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0<6) h
    interval_cases p <;> norm_num at *)
  have eqp : U^3+V^3=(C^(r/p))^p := by rwa [←pow_mul,Nat.div_mul_cancel pr]
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/p)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqp) (by exact_mod_cast nr) six (pp.odd_of_ne_two (by omega))
  have line : U+V=L.u^p := by exact_mod_cast L.linear
  have ux : (0:ℤ)<U := by exact_mod_cast up
  have vy : (0:ℤ)<V := by exact_mod_cast vp
  let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  let T := rotatedTraceNorm (L.u^p) (L.z^p)
  have par : (T 1=(P:ℤ) ∧ T 2=(Q:ℤ)) ∨ (T 1=(Q:ℤ) ∧ T 2=(P:ℤ)) := by
    simpa [T,P,Q] using cubic_powered_rotation_forms L
  have pbound : (L.u^p)^2<P := by rw [←line]; dsimp only [P]; nlinarith [sq_pos_of_pos vp]
  have qbound : (L.u^p)^2<Q := by rw [←line]; dsimp only [Q]; nlinarith [sq_pos_of_pos up]
  have both : (∃ q : ℕ, q.Prime ∧ q∣P ∧ 6*p∣q-1) ∧ (∃ s : ℕ, s.Prime ∧ s∣Q ∧ 6*p∣s-1) := by
    rcases par with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨signed_large_chord_period L ux vy (co.cast (R:=ℤ)) pp pg (Or.inl rfl) a pbound,
        signed_large_chord_period L ux vy (co.cast (R:=ℤ)) pp pg (Or.inr rfl) b qbound⟩
    · exact ⟨signed_large_chord_period L ux vy (co.cast (R:=ℤ)) pp pg (Or.inr rfl) b pbound,
        signed_large_chord_period L ux vy (co.cast (R:=ℤ)) pp pg (Or.inl rfl) a qbound⟩
  obtain ⟨⟨q,qq,qP,qp⟩,⟨s,ss,sQ,sp⟩⟩ := both
  have off : (P*Q).Coprime (C^r) := eq ▸ cubic_chords_coprime_output co nr
  have away {t : ℕ} (tt : t.Prime) (d : t∣P*Q) : ¬t∣C := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd tt.one_lt d (h.trans (dvd_pow_self C (by omega : r≠0)))) off
  have differ : q≠s := by
    rintro rfl
    have q2 := qq.two_le
    have big := Nat.le_of_dvd (by omega : 0<q-1) qp
    have q7 := (cubic_chord_common_prime co qq (by omega) qP sQ).1
    omega
  exact ⟨q,s,qq,ss,differ,qP,sQ,away qq (dvd_mul_of_dvd_left qP Q),
    away ss (dvd_mul_of_dvd_right sQ P),qp,sp⟩

end BealLayers.LocalGlobal

/- Reconstruction of natural power roots from chosen p-adic branches. -/

namespace BealLayers.RootGluing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
local instance (p : Nat.Primes) : NeZero p.val := ⟨p.property.ne_zero⟩

abbrev Branches := (p : Nat.Primes) → ℤ_[p.val]

def modulus (L : List Nat.Primes) (k : Nat.Primes → ℕ) : ℕ :=
  (L.map fun p => p.val ^ k p).prod

private theorem prime_powers_pairwise (L : List Nat.Primes) (hL : L.Nodup)
    (k : Nat.Primes → ℕ) :
    L.Pairwise (fun p q => (p.val ^ k p).Coprime (q.val ^ k q)) := by
  apply hL.pairwise_of_forall_ne
  intro p _ q _ hpq
  exact ((Nat.coprime_primes p.property q.property).mpr
    (fun e => hpq (Subtype.ext e))).pow (k p) (k q)

private noncomputable def residue (z : Branches) (k : Nat.Primes → ℕ) (p : Nat.Primes) : ℕ :=
  (PadicInt.toZModPow (k p) (z p)).val

/-- The least nonnegative CRT representative for the chosen local roots
at independently assigned prime-power precisions. -/
noncomputable def representative (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) : ℕ :=
  (Nat.chineseRemainderOfList (residue z k) (fun p => p.val ^ k p) L
    (prime_powers_pairwise L hL k)).val

theorem representative_spec (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) :
    representative L hL z k < modulus L k ∧
    ∀ p ∈ L, ((representative L hL z k : ℕ) : ZMod (p.val ^ k p)) =
      PadicInt.toZModPow (k p) (z p) := by
  constructor
  · exact Nat.chineseRemainderOfList_lt_prod _ _ _ _ fun p _ => pow_ne_zero _ p.property.ne_zero
  · intro p hp
    have e := (Nat.chineseRemainderOfList (residue z k) (fun q => q.val ^ k q) L
        (prime_powers_pairwise L hL k)).prop p hp
    calc
      _ = ((residue z k p : ℕ) : ZMod (p.val ^ k p)) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
      _ = _ := ZMod.natCast_zmod_val _

/-- The full product divides the exact integer error of the reconstructed root. -/
theorem modulus_dvd_power_error (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ}
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val])) :
    (modulus L k : ℤ) ∣ (N : ℤ) - (representative L hL z k : ℤ)^r := by
  have congruence : (representative L hL z k)^r ≡ N [MOD modulus L k] := by
    apply (Nat.modEq_list_map_prod_iff (s := fun p : Nat.Primes => p.val ^ k p)
      (prime_powers_pairwise L hL k)).mpr
    intro p hp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow, (representative_spec L hL z k).2 p hp,
      ← map_pow, roots p hp, map_natCast]
  exact_mod_cast Nat.modEq_iff_dvd.mp congruence

/-- An Archimedean error smaller than the CRT modulus turns the finite
precisions into a unique positive natural root. -/
theorem crt_height_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val]))
    (gap : |(N : ℤ) - (representative L hL z k : ℤ)^r| < (modulus L k : ℤ)) :
    (representative L hL z k)^r = N ∧ ∃! c : ℕ, 0 < c ∧ c^r = N := by
  have zero := Int.eq_zero_of_abs_lt_dvd (modulus_dvd_power_error L hL z k roots) gap
  have e : (representative L hL z k)^r = N := by
    exact_mod_cast (sub_eq_zero.mp zero).symm
  refine ⟨e, representative L hL z k, ⟨?_, e⟩, ?_⟩
  · by_contra! h
    have hz : representative L hL z k = 0 := by omega
    rw [hz, zero_pow hr.ne'] at e
    omega
  · intro c hc
    exact Nat.pow_left_injective hr.ne' (hc.2.trans e.symm)

def agreesAt (S : Set Nat.Primes) (z : Branches) (b n : ℕ) : Prop :=
  ∀ p ∈ S, PadicInt.toZModPow n (z p) = PadicInt.toZModPow n (b : ℤ_[p.val])

private theorem agreesAt_mono {S : Set Nat.Primes} {z : Branches} {b n m : ℕ}
    (h : m ≤ n) (hn : agreesAt S z b n) : agreesAt S z b m := by
  intro p hp
  have e := congrArg (ZMod.cast : ZMod (p.val ^ n) → ZMod (p.val ^ m)) (hn p hp)
  simpa only [PadicInt.cast_toZModPow m n h] using e

/-- Bounded representatives at every precision are equivalent to one natural
number realizing all the chosen p-adic branches exactly. -/
theorem bounded_approximants_iff (S : Set Nat.Primes) (z : Branches) (B : ℕ) :
    (∀ n : ℕ, ∃ b ≤ B, agreesAt S z b n) ↔
      ∃ b ≤ B, ∀ p ∈ S, z p = (b : ℤ_[p.val]) := by
  classical
  constructor
  · intro H
    by_contra none
    have excludes (b : Fin (B+1)) : ∃ n, ¬ agreesAt S z b.val n := by
      by_contra! all
      apply none
      refine ⟨b.val, by omega, fun p hp => PadicInt.ext_of_toZModPow.mp ?_⟩
      exact fun n => all n p hp
    choose n hn using excludes
    let maxN := Finset.univ.sup n
    obtain ⟨b, hb, hmax⟩ := H maxN
    let t : Fin (B+1) := ⟨b, by omega⟩
    exact hn t (agreesAt_mono (Finset.le_sup (s := Finset.univ) (f := n)
      (Finset.mem_univ t)) hmax)
  · rintro ⟨b, hb, h⟩ n
    exact ⟨b, hb, fun p hp => congrArg (PadicInt.toZModPow n) (h p hp)⟩

private theorem representative_smallest (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {b : ℕ}
    (hmatch : ∀ p ∈ L, PadicInt.toZModPow (k p) (z p) = (b : ZMod (p.val ^ k p))) :
    representative L hL z k ≤ b := by
  have all : b ≡ representative L hL z k [MOD modulus L k] := by
    apply (Nat.modEq_list_map_prod_iff (s := fun p : Nat.Primes => p.val ^ k p)
      (prime_powers_pairwise L hL k)).mpr
    intro p hp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    exact ((representative_spec L hL z k).2 p hp |>.trans (hmatch p hp)).symm
  have eq : b % modulus L k = representative L hL z k % modulus L k := all
  rw [Nat.mod_eq_of_lt (representative_spec L hL z k).1] at eq
  rw [← eq]
  exact Nat.mod_le _ _

/-- Once the derivative is nonzero at the selected precision, the residue
of an integral power root distinguishes its exact p-adic branch. -/
theorem local_branch_of_derivative {p : ℕ} [Fact p.Prime] (k : ℕ)
    {z : ℤ_[p]} {b N r : ℕ} (zp : z^r = (N : ℤ_[p])) (bp : b^r = N)
    (res : PadicInt.toZModPow k z = (b : ZMod (p^k)))
    (sep : ¬ p^k ∣ r*b^(r-1)) : z = (b : ℤ_[p]) := by
  let D := r*b^(r-1)
  have size : (p : ℝ)^(-(k : ℤ)) < ‖(D : ℤ_[p])‖ := by
    apply lt_of_not_ge
    intro h
    apply sep
    have hd := (PadicInt.norm_int_le_pow_iff_dvd (p := p) (k := (D : ℤ)) (n := k)).mp
      (by simpa only [Int.cast_natCast] using h)
    exact_mod_cast hd
  have distance : ‖z - (b : ℤ_[p])‖ ≤ (p : ℝ)^(-(k : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_natCast, res, sub_self]
  let F : Polynomial ℤ_[p] := Polynomial.X^r - Polynomial.C (N : ℤ_[p])
  have root (x : ℤ_[p]) : F.aeval x = x^r-(N : ℤ_[p]) := by simp [F]
  have db : F.derivative.aeval (b : ℤ_[p]) = (D : ℤ_[p]) := by
    simp [F, D, Polynomial.derivative_X_pow]
  have rb : F.aeval (b : ℤ_[p]) = 0 := by
    rw [root, ← Nat.cast_pow, bp, sub_self]
  have normD : 0 < ‖(D : ℤ_[p])‖ := (norm_nonneg _).trans_lt (distance.trans_lt size)
  obtain ⟨w, _, _, _, unique⟩ := hensels_lemma (F := F) (a := (b : ℤ_[p]))
    (by rw [rb, norm_zero, db]; exact sq_pos_of_pos normD)
  exact (unique z (by rw [root, zp, sub_self]) (by rw [db]; exact distance.trans_lt size)).trans
    (unique _ rb (by rw [sub_self, norm_zero, db]; exact normD)).symm

/-- With one sufficiently large collection of prime-power precisions, checking
the size of the *computed* CRT representative decides whether all the given
local roots are the same natural power root of height at most H. -/
theorem finite_exact_branch_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r H : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val]))
    (outsize : N < modulus L k) (boxsize : H^r < modulus L k)
    (separate : ∀ p ∈ L, r*H^(r-1) < p.val^(k p)) :
    representative L hL z k ≤ H ↔
      ∃ b ≤ H, b^r = N ∧ ∀ p ∈ L, z p = (b : ℤ_[p.val]) := by
  constructor
  · intro inside
    let c := representative L hL z k
    have cp : c^r < modulus L k := (Nat.pow_le_pow_left inside r).trans_lt boxsize
    have g : |(N : ℤ) - (c : ℤ)^r| < (modulus L k : ℤ) := by
      have h1 : (N : ℤ) < (modulus L k : ℤ) := by exact_mod_cast outsize
      have h2 : (c : ℤ)^r < (modulus L k : ℤ) := by exact_mod_cast cp
      have h3 : 0 ≤ (c : ℤ)^r := by positivity
      rw [abs_lt]
      omega
    have e : c^r = N := (crt_height_gluing L hL z k hN hr roots g).1
    have hc : 0 < c := by
      by_contra! h
      have hz : c = 0 := by omega
      rw [hz, zero_pow hr.ne'] at e
      omega
    refine ⟨c, inside, e, ?_⟩
    intro p hp
    apply local_branch_of_derivative (k p) (roots p hp) e ((representative_spec L hL z k).2 p hp).symm
    exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hr (pow_pos hc _))
      ((Nat.mul_le_mul_left r (Nat.pow_le_pow_left inside _)).trans_lt (separate p hp))
  · rintro ⟨b, hb, _, branches⟩
    apply (representative_smallest L hL z k (b := b) ?_).trans hb
    intro p hp
    rw [branches p hp, map_natCast]

/-- A sufficient number of base-p digits, computed from integer input alone. -/
def separatingPrecision (N r H : ℕ) (p : Nat.Primes) : ℕ :=
  Nat.log p.val (max N (max (H^r) (r*H^(r-1)))) + 1

theorem logarithmic_branch_test (L : List Nat.Primes) (nonempty : L ≠ [])
    (hL : L.Nodup) (z : Branches) {N r H : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ L, (z p)^r = (N : ℤ_[p.val])) :
    representative L hL z (separatingPrecision N r H) ≤ H ↔
      ∃ b ≤ H, b^r = N ∧ ∀ p ∈ L, z p = (b : ℤ_[p.val]) := by
  let k := separatingPrecision N r H
  let T := max N (max (H^r) (r*H^(r-1)))
  have digits (p : Nat.Primes) : T < p.val ^ k p :=
    Nat.lt_pow_succ_log_self p.property.one_lt T
  have total : T < modulus L k := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil L nonempty
    apply (digits p).trans_le
    apply List.single_le_prod ?_ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.one_le_pow _ _ q.property.pos
  exact finite_exact_branch_gluing L hL z k hN hr roots
    ((le_max_left ..).trans_lt total)
    (((le_max_left ..).trans (le_max_right ..)).trans_lt total)
    (fun p _ => ((le_max_right ..).trans (le_max_right ..)).trans_lt (digits p))

/-- Even for an actual integer power, the plus branch at one place and the
minus branch at another cannot be the same signed integer when a is positive. -/
theorem mixed_sign_branches (p q : Nat.Primes) {a : ℕ} (ha : 0 < a) (d : ℕ) :
    (a : ℤ_[p.val])^(2*d) = ((a^(2*d) : ℕ) : ℤ_[p.val]) ∧
    (-(a : ℤ_[q.val]))^(2*d) = ((a^(2*d) : ℕ) : ℤ_[q.val]) ∧
    ¬ ∃ c : ℤ, (c : ℤ_[p.val]) = (a : ℤ_[p.val]) ∧
      (c : ℤ_[q.val]) = -(a : ℤ_[q.val]) := by
  refine ⟨by push_cast; rfl, ?_, ?_⟩
  · push_cast
    simp [pow_mul]
  · rintro ⟨c, hp, hq⟩
    have plus : c = (a : ℤ) := by exact_mod_cast hp
    have minus : c = -(a : ℤ) := by
      apply Int.cast_injective (α := ℤ_[q.val])
      simpa only [Int.cast_neg, Int.cast_natCast] using hq
    omega

end BealLayers.RootGluing

/- Exact roots-of-unity ambiguity for powers in the p-adic integers. -/
namespace BealLayers.RootGluing

variable {p : ℕ} [hp : Fact p.Prime]

private theorem reduction_close (x y : ℤ_[p]) :
    PadicInt.toZMod x = PadicInt.toZMod y ↔ ‖x-y‖ < 1 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
    RingHom.mem_ker, map_sub, sub_eq_zero]

/-- Simple finite-field roots of 1 lift with their specified residue. -/
theorem lift_residue_unity {d : ℕ} (primeToP : ¬p ∣ d) (u : (ZMod p)ˣ) (ud : u^d=1) :
    ∃ z : ℤ_[p], z^d=1 ∧ PadicInt.toZMod z=(u : ZMod p) := by
  let a : ℤ_[p] := (u.val.val : ℕ)
  have red : PadicInt.toZMod a = (u : ZMod p) := by
    dsimp [a]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have vpow : (u : ZMod p)^d=1 := congrArg Units.val ud
  have fa : ‖a^d-1‖<1 := (reduction_close _ _).mp (by rw [map_pow,red,vpow,map_one])
  have au : ‖a‖=1 := by
    have pos := PadicInt.norm_le_one a
    by_contra h
    have small : ‖a-0‖<1 := by simpa using lt_of_le_of_ne pos h
    have zero := (reduction_close _ _).mpr small
    rw [red,map_zero] at zero
    exact u.ne_zero zero
  let F : Polynomial ℤ_[p] := Polynomial.X^d - 1
  have ev (x : ℤ_[p]) : F.aeval x = x^d-1 := by simp [F]
  have der : ‖F.derivative.aeval a‖=1 := by
    simp [F, Polynomial.derivative_X_pow, norm_mul, norm_pow, au,
      PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr primeToP)]
  obtain ⟨z, eq, dist, _, _⟩ := hensels_lemma (F:=F) (a:=a)
    (by simpa only [der,ev,one_pow] using fa)
  exact ⟨z,sub_eq_zero.mp ((ev z).symm.trans eq),
    ((reduction_close _ _).mpr (by simpa only [der] using dist)).trans red⟩

/-- Every divisor d of p−1 is realized as the exact order of a p-adic unit. -/
theorem exists_padic_exact_order {d : ℕ} (divides : d ∣ p-1) : ∃ z : ℤ_[p], orderOf z=d := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp.out] at hg
  have pos : 0<p-1 := by have := hp.out.two_le; omega
  let a := (p-1)/d
  have da : a ∣ p-1 := ⟨d, (Nat.div_mul_cancel divides).symm⟩
  have ap : 0<a := Nat.div_pos (Nat.le_of_dvd pos divides) (Nat.pos_of_dvd_of_pos divides pos)
  let u := g^a
  have hu : orderOf u=d := by
    rw [show u=g^a from rfl,orderOf_pow_of_dvd ap.ne' (hg ▸ da),hg]
    exact Nat.div_div_self divides pos.ne'
  have dp : ¬p∣d := by
    intro pd
    have h := pd.trans divides
    have := Nat.le_of_dvd pos h
    omega
  obtain ⟨z,zd,rz⟩ := lift_residue_unity dp u (hu ▸ pow_orderOf_eq_one u)
  refine ⟨z, Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one zd) ?_⟩
  rw [←hu]
  apply orderOf_dvd_of_pow_eq_one
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val,Units.val_one,←rz,←map_pow,pow_orderOf_eq_one,map_one]

private theorem principal_prime_torsion {q : ℕ} (qp : q.Prime)
    (allowed : p≠2 ∨ q≠2) {z : ℤ_[p]} (red : PadicInt.toZMod z=1) (eq : z^q=1) : z=1 := by
  by_contra neq
  have hxy : (p : ℤ_[p]) ∣ z-1 :=
    (PadicInt.norm_lt_one_iff_dvd _).mp ((reduction_close _ _).mp (by simpa using red))
  have pr : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hx : ¬ (p : ℤ_[p]) ∣ z := by
    intro hd
    exact pr.not_dvd_one (by simpa using (dvd_sub hd hxy))
  have geom : (∑ i ∈ Finset.range q, z^i*(1 : ℤ_[p])^(q-1-i))=0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ Finset.range q,z^i*(1 : ℤ_[p])^(q-1-i))*(z-1)=0 by
      rw [geom_sum₂_mul,eq,one_pow,sub_self])).resolve_right
    exact sub_ne_zero.mpr neq
  by_cases ep : q=p
  · subst q
    have odd : Odd p := hp.out.odd_of_ne_two (allowed.elim id id)
    have h := emultiplicity_geom_sum₂_eq_one pr odd hxy hx
    rw [geom] at h
    simpa using h
  · have nd : ¬ (p : ℤ_[p]) ∣ (q : ℤ_[p]) := by
      intro hd
      have dvd : p∣q := PadicInt.norm_natCast_lt_one_iff.mp ((PadicInt.norm_lt_one_iff_dvd _).mpr hd)
      exact ep (((Nat.prime_dvd_prime_iff_eq hp.out qp).mp dvd).symm)
    have h := not_dvd_geom_sum₂ pr hxy hx nd
    exact h (geom ▸ dvd_zero _)

private theorem principal_torsion {r : ℕ} (hr : 0<r) (allowed : p≠2 ∨ Odd r)
    {z : ℤ_[p]} (red : PadicInt.toZMod z=1) (eq : z^r=1) : z=1 := by
  induction r using Nat.strong_induction_on generalizing z with
  | h r ih =>
    by_cases one : r=1
    · simpa [one] using eq
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨d, e⟩ := qd
    have dp : 0<d := Nat.pos_of_dvd_of_pos (show d∣r from ⟨q,e.trans (mul_comm ..)⟩) hr
    have small : d<r := by rw [e]; nlinarith [qp.two_le]
    have aq : p≠2 ∨ q≠2 := allowed.imp_right (fun odd hq => odd.not_two_dvd_nat ⟨d,by simpa [hq] using e⟩)
    have ad : p≠2 ∨ Odd d := allowed.imp_right (fun odd =>
      (Nat.odd_mul.mp (e ▸ odd)).2)
    have zd : (z^d)^q=1 := by rw [←pow_mul,mul_comm,←e,eq]
    have lift := principal_prime_torsion qp aq (z:=z^d) (by rw [map_pow,red,one_pow]) zd
    exact ih d small dp ad red lift

/-- Classification of the ambiguity of an r-th root of unity. -/
theorem padic_unity_iff {r : ℕ} (hr : 0<r) :
    (∀ z : ℤ_[p], z^r=1 → z=1) ↔ r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) := by
  constructor
  · intro H
    constructor
    · change r.gcd (p-1)=1
      obtain ⟨z,zo⟩ := exists_padic_exact_order (p:=p) (Nat.gcd_dvd_right r (p-1))
      obtain ⟨t,ht⟩ := Nat.gcd_dvd_left r (p-1)
      have eq : z^r=1 := by conv_lhs => rw [ht,←zo,pow_mul,pow_orderOf_eq_one,one_pow]
      exact zo ▸ orderOf_eq_one_iff.mpr (H z eq)
    · by_cases e : Odd r
      · exact Or.inr e
      · obtain ⟨t,ht⟩ := Nat.not_odd_iff_even.mp e
        have eq : (-1 : ℤ_[p])^r=1 := by rw [ht,←two_mul,pow_mul]; norm_num
        have bad := H (-1) eq
        have : (-1:ℤ)=1 := by exact_mod_cast bad
        omega
  · rintro ⟨co, allowed⟩ z eq
    have rz := congrArg (PadicInt.toZMod (p:=p)) eq
    rw [map_pow,map_one] at rz
    have nz : PadicInt.toZMod z≠0 := by intro h; rw [h,zero_pow hr.ne'] at rz; exact zero_ne_one rz
    have red := (pow_eq_one_iff_of_coprime co).mp ⟨rz,ZMod.pow_card_sub_one_eq_one nz⟩
    exact principal_torsion hr allowed red eq

/-- The power map is injective on the full ring (including roots of nonunit
targets) precisely when its kernel of roots of unity is trivial. -/
theorem padic_power_injective_iff {r : ℕ} (hr : 0<r) :
    Function.Injective (fun x : ℤ_[p] => x^r) ↔ r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) := by
  constructor
  · intro inj
    apply (padic_unity_iff hr).mp
    intro z hz
    exact inj (by simpa only [one_pow] using hz)
  · intro marks x y eq
    change x^r=y^r at eq
    by_cases zero : y=0
    · rw [zero,zero_pow hr.ne'] at eq
      rw [zero]
      by_contra h
      exact pow_ne_zero r h eq
    have yn : (y : ℚ_[p])≠0 := by
      intro h
      apply zero
      exact Subtype.ext h
    have powers : (x : ℚ_[p])^r=(y : ℚ_[p])^r := by
      exact congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) eq
    have normeq : ‖(x : ℚ_[p])‖ = ‖(y : ℚ_[p])‖ := by
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hr.ne').mp
      simpa only [norm_pow] using congrArg norm powers
    let u : ℤ_[p] := ⟨(x : ℚ_[p])/(y : ℚ_[p]), by rw [norm_div,normeq,div_self (norm_ne_zero_iff.mpr yn)]⟩
    have ur : u^r=1 := by
      apply Subtype.ext
      change ((x : ℚ_[p])/(y : ℚ_[p]))^r=1
      rw [div_pow, powers, div_self (pow_ne_zero _ yn)]
    have unity := (padic_unity_iff hr).mpr marks u ur
    have ratio : (x : ℚ_[p])/(y : ℚ_[p])=1 := congrArg Subtype.val unity
    exact Subtype.ext ((div_eq_one_iff_eq yn).mp ratio)

end BealLayers.RootGluing

namespace BealLayers.RootGluing

variable {p : ℕ} [hp : Fact p.Prime]

/-- Reduction on the roots of unity is injective at depth one, except
that the dyadic sign for an even exponent requires depth two. -/
theorem root_of_unity_eq_one_of_digit {r k : ℕ} (hr : 0<r) (hk : 1≤k)
    (dyadic : p=2 → Even r → 2≤k) {z : ℤ_[p]}
    (eq : z^r=1) (red : PadicInt.toZModPow k z=1) : z=1 := by
  induction r using Nat.strong_induction_on generalizing z with
  | h r ih =>
    by_cases one : r=1
    · simpa [one] using eq
    obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨d,fac⟩ := qd
    have dp : 0<d := Nat.pos_of_dvd_of_pos (show d∣r from ⟨q,fac.trans (mul_comm ..)⟩) hr
    have small : d<r := by rw [fac]; nlinarith [qp.two_le]
    let u := z^d
    have ur : u^q=1 := by dsimp only [u]; rw [←pow_mul,mul_comm,←fac,eq]
    have ud : PadicInt.toZModPow k u=1 := by simp [u,red]
    have done : u=1 := by
      by_cases same : q=p
      · subst q
        by_cases two : p=2
        · have depth := dyadic two (by rw [fac,two]; exact even_two_mul d)
          have roots : u=1 ∨ u= -1 := by
            apply sq_eq_one_iff.mp
            simpa [two] using ur
          rcases roots with yes|neg
          · exact yes
          · rw [neg,map_neg,map_one] at ud
            have dvd := (ZMod.natCast_eq_zero_iff 2 (p^k)).mp (by
              norm_num; linear_combination -ud)
            have upper := Nat.le_of_dvd (by decide : 0<2) dvd
            have lower := Nat.pow_le_pow_right (by decide : 0<2) depth
            rw [two] at upper
            omega
        · apply (padic_unity_iff hp.out.pos).mpr ⟨?_,Or.inl two⟩ u ur
          apply hp.out.coprime_iff_not_dvd.mpr
          intro dv
          have ge := hp.out.two_le
          have bd : p≤p-1 := Nat.le_of_dvd (by omega) dv
          omega
      · have sep : ¬p^k∣q*1^(q-1) := by
          simpa using (fun h : p^k∣q => same (((Nat.prime_dvd_prime_iff_eq hp.out qp).mp
            ((dvd_pow_self p (by omega : k≠0)).trans h)).symm))
        exact local_branch_of_derivative k (by simpa using ur : u^q=((1:ℕ):ℤ_[p]))
          (by simp : (1:ℕ)^q=1) (by simpa using ud) sep
    exact ih d small dp (fun atTwo ed => dyadic atTwo (fac ▸ ed.mul_left q)) done red

private theorem residue_iff_divides {k : ℕ} (z : ℤ_[p]) (b : ℕ) :
    PadicInt.toZModPow k z=(b:ZMod (p^k)) ↔ (p:ℤ_[p])^k∣z-(b:ℤ_[p]) := by
  rw [←Ideal.mem_span_singleton,←PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero]

/-- Knowing the integer root, its local valuation plus one normalized digit
selects its branch. Two normalized digits suffice in the even dyadic case. -/
theorem branch_iff_normalized_digit {b N r k : ℕ} (hr : 0<r) (hb : 0<b) {z : ℤ_[p]}
    (zp : z^r=(N:ℤ_[p])) (bp : b^r=N)
    (digits : b.factorization p + (if p=2 ∧ Even r then 2 else 1) ≤ k) :
    z=(b:ℤ_[p]) ↔ PadicInt.toZModPow k z=(b:ZMod (p^k)) := by
  constructor
  · rintro rfl; exact map_natCast _ _
  intro res
  let e := b.factorization p
  let s := k-e
  have sk : 1 ≤ s := by dsimp only [s,e]; split at digits <;> omega
  have dy : p=2 → Even r → 2 ≤ s := by
    intro two ev
    rw [if_pos ⟨two,ev⟩] at digits
    dsimp only [s,e]; omega
  have es : e+s=k := by dsimp only [s,e]; split at digits <;> omega
  have bn : (b:ℤ_[p])≠0 := by exact_mod_cast hb.ne'
  let B := PadicInt.unitCoeff bn
  have orderB : (b:ℤ_[p]).valuation=e := by
    apply Int.ofNat_inj.mp
    rw [←PadicInt.valuation_coe,PadicInt.coe_natCast,Padic.valuation_natCast,
      show e=b.factorization p from rfl,Nat.factorization_def b hp.out]
  have bfac : (b:ℤ_[p])=(B:ℤ_[p])*(p:ℤ_[p])^e := by
    simpa only [B,orderB] using PadicInt.unitCoeff_spec bn
  obtain ⟨t,zt⟩ := (residue_iff_divides z b).mp res
  rw [←es,pow_add] at zt
  let y := (B⁻¹:ℤ_[p]ˣ)*t
  let u : ℤ_[p] := 1+(p:ℤ_[p])^s*y
  have mult : z=u*(b:ℤ_[p]) := by
    have inv : ((B⁻¹:ℤ_[p]ˣ):ℤ_[p])*(B:ℤ_[p])=1 := B.inv_mul
    calc z = (b:ℤ_[p])+(p:ℤ_[p])^e*(p:ℤ_[p])^s*t := by linear_combination zt
         _ = u*(b:ℤ_[p]) := by
           rw [bfac,show u=1+(p:ℤ_[p])^s*y from rfl,add_mul,one_mul]
           dsimp only [y]
           linear_combination -((p:ℤ_[p])^e*(p:ℤ_[p])^s*t)*inv
  have up : u^r=1 := by
    apply mul_right_cancel₀ (pow_ne_zero r bn)
    rw [one_mul,←mul_pow,←mult,zp,←Nat.cast_pow,bp]
  have reduce : PadicInt.toZModPow s u=1 := by
    simpa only [Nat.cast_one] using (residue_iff_divides (k:=s) u 1).mpr ⟨y,by simp [u]⟩
  rw [root_of_unity_eq_one_of_digit hr sk dy up reduce,one_mul] at mult
  exact mult

/-- Least residue precision that distinguishes a known positive integer
root from all other local roots of the same positive power. -/
def optimalBranchDepth (p b r : ℕ) : ℕ :=
  if r.Coprime (p-1) ∧ (p≠2 ∨ Odd r) then 0
  else b.factorization p + (if p=2 ∧ Even r then 2 else 1)

private theorem base_pow_dvd (b p : ℕ) [Fact p.Prime] :
    (p:ℤ_[p])^(b.factorization p)∣(b:ℤ_[p]) := by
  obtain ⟨a,eq⟩ := Nat.ordProj_dvd b p
  exact ⟨(a:ℤ_[p]),by exact_mod_cast eq⟩

/-- Below the least separating precision a different exact root has the
same residue. The dyadic collision is already witnessed by the sign pair. -/
theorem branch_collision_below_optimal {b N r k : ℕ} (hr : 0<r) (hb : 0<b) (bp : b^r=N)
    (low : k<optimalBranchDepth p b r) :
    ∃ z : ℤ_[p], z^r=(N:ℤ_[p]) ∧ PadicInt.toZModPow k z=(b:ZMod (p^k)) ∧ z≠(b:ℤ_[p]) := by
  have bn : (b:ℤ_[p])≠0 := by exact_mod_cast hb.ne'
  have bpz : (b:ℤ_[p])^r=(N:ℤ_[p]) := by rw [←Nat.cast_pow,bp]
  unfold optimalBranchDepth at low
  split at low
  · omega
  rename_i amb
  by_cases exceptional : p=2 ∧ Even r
  · rw [if_pos exceptional] at low
    refine ⟨-(b:ℤ_[p]),(exceptional.2.neg_pow _).trans bpz,?_,?_⟩
    · apply (residue_iff_divides _ _).mpr
      apply (pow_dvd_pow (p:ℤ_[p]) (show k≤b.factorization p+1 by omega)).trans
      obtain ⟨a,ha⟩ := base_pow_dvd b p
      refine ⟨-a,?_⟩
      rw [pow_succ,ha]
      have cast : (p:ℤ_[p])=2 := by exact_mod_cast exceptional.1
      linear_combination ((p:ℤ_[p])^(b.factorization p)*a)*cast
    · intro eq
      exact mul_ne_zero (two_ne_zero : (2:ℤ_[p])≠0) bn
        (show (2:ℤ_[p])*(b:ℤ_[p])=0 by linear_combination -eq)
  · rw [if_neg exceptional] at low
    have no := mt (padic_unity_iff (p:=p) hr).mp amb
    push Not at no
    obtain ⟨t,tp,nt⟩ := no
    refine ⟨t*(b:ℤ_[p]),by rw [mul_pow,tp,one_mul,bpz],?_,?_⟩
    · apply (residue_iff_divides _ _).mpr
      have bd := (pow_dvd_pow (p:ℤ_[p]) (show k≤b.factorization p by omega)).trans
        (base_pow_dvd b p)
      exact dvd_sub (dvd_mul_of_dvd_right bd _) bd
    · intro eq
      apply nt
      exact mul_right_cancel₀ bn (eq.trans (one_mul _).symm)

/-- The threshold is both sufficient for every exact local branch and
necessary. In particular it equals zero at every injective place. -/
theorem optimal_branch_depth_iff {b N r k : ℕ} (hr : 0<r) (hb : 0<b) (bp : b^r=N) :
    optimalBranchDepth p b r≤k ↔
      ∀ z : ℤ_[p], z^r=(N:ℤ_[p]) → PadicInt.toZModPow k z=(b:ZMod (p^k)) → z=(b:ℤ_[p]) := by
  constructor
  · intro depth z zp res
    unfold optimalBranchDepth at depth
    split at depth
    · rename_i injective
      apply (padic_power_injective_iff hr).mpr injective
      simpa only [←Nat.cast_pow,bp] using zp
    · exact (branch_iff_normalized_digit hr hb zp bp depth).mpr res
  · intro test
    by_contra! low
    obtain ⟨z,zp,res,ne⟩ := branch_collision_below_optimal hr hb bp low
    exact ne (test z zp res)

end BealLayers.RootGluing

/- Positive integer powers detected on the finite prime support of their value. -/

namespace BealLayers.LocalGlobal

/-- The candidate root obtained by dividing every prime exponent by the target exponent. -/
def rootCandidate (N r : ℕ) : ℕ := ∏ p ∈ N.primeFactors, p ^ (N.factorization p / r)

theorem candidate_pow {N r : ℕ} (hN : 0 < N)
    (marks : ∀ p ∈ N.primeFactors, r ∣ N.factorization p) :
    N = (rootCandidate N r)^r := by
  calc
    N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏ p ∈ N.primeFactors, (p ^ (N.factorization p / r))^r := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (marks p hp)]
    _ = _ := Finset.prod_pow .. 

theorem power_iff_factorization {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, r ∣ N.factorization p := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    simp [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  · exact fun marks => ⟨_, candidate_pow hN marks⟩

theorem multiplicity_of_local_root {N r p : ℕ} [hp : Fact p.Prime]
    {z : ℤ_[p]} (eq : (N : ℤ_[p]) = z^r) : N.factorization p = r * z.valuation := by
  rw [Nat.factorization_def N hp.out]
  have ord : ((N : ℤ_[p])).valuation = padicValNat p N := by
    apply Int.ofNat_inj.mp
    rw [← PadicInt.valuation_coe, PadicInt.coe_natCast, Padic.valuation_natCast]
  rw [← ord, eq, PadicInt.valuation_pow]

theorem power_iff_support_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r := by
  constructor
  · rintro ⟨c, rfl⟩ p _ _
    exact ⟨c, Nat.cast_pow ..⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    obtain ⟨z, hz⟩ := roots p hp inferInstance
    exact ⟨z.valuation, multiplicity_of_local_root hz⟩

theorem unique_root_on_support {N r : ℕ} (hN : 0 < N) (hr : 0 < r)
    (roots : ∀ p ∈ N.primeFactors, ∀ _hp : Fact p.Prime, ∃ z : ℤ_[p], (N : ℤ_[p]) = z^r) :
    ∃! c : ℕ, N = c^r := by
  obtain ⟨c, hc⟩ := (power_iff_support_roots hN).2 roots
  exact ⟨c, hc, fun d hd => (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hr.ne').mp (hd.symm.trans hc)⟩

theorem power_sum_iff_support_roots {A B i j r : ℕ} (hA : 0 < A) :
    (∃ C : ℕ, A^i+B^j = C^r) ↔ ∀ p ∈ (A^i+B^j).primeFactors, ∀ _hp : Fact p.Prime,
      ∃ z : ℤ_[p], (A : ℤ_[p])^i + (B : ℤ_[p])^j = z^r := by
  simpa only [Nat.cast_add, Nat.cast_pow] using
    (power_iff_support_roots (r := r) (show 0 < A^i+B^j by positivity))

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

/-- One digit beyond the order of the output determines the exact order of any
integer representative of a local power root. -/
theorem multiplicity_of_root_congruence {N p r x : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hx : x^r ≡ N [MOD p^(N.factorization p + 1)]) :
    N.factorization p = r * x.factorization p := by
  let e := N.factorization p
  have cut : ¬ p^(e+1) ∣ x^r := fun dv => Nat.pow_succ_factorization_not_dvd hN.ne' hp ((hx.dvd_iff dvd_rfl).mp dv)
  have xnz : x^r ≠ 0 := fun hz => cut (hz ▸ dvd_zero _)
  have low : e ≤ (x^r).factorization p :=
    (hp.pow_dvd_iff_le_factorization xnz).mp ((hx.dvd_iff (pow_dvd_pow p (Nat.le_succ e))).mpr
      ((hp.pow_dvd_iff_le_factorization hN.ne').mpr le_rfl))
  have high : ¬ e+1 ≤ (x^r).factorization p :=
    fun h => cut ((hp.pow_dvd_iff_le_factorization xnz).mpr h)
  have eq : e = (x^r).factorization p := by omega
  simpa only [e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] using eq

theorem power_iff_precision_roots {N r : ℕ} (hN : 0 < N) :
    (∃ c : ℕ, N = c^r) ↔ ∀ p ∈ N.primeFactors,
       ∃ x : ℕ, x^r ≡ N [MOD p^(N.factorization p + 1)] := by
  constructor
  · rintro ⟨c, rfl⟩ p _
    exact ⟨c, Nat.ModEq.refl _⟩
  · intro roots
    apply (power_iff_factorization hN).2
    intro p hp
    obtain ⟨x,hx⟩ := roots p hp
    exact ⟨x.factorization p, multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩

/-- At every lower precision the zero residue passes, even at a prime whose
order rules out an integer root. -/
theorem zero_root_below_output_order {N p r k : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hr : 0 < r) (hk : k ≤ N.factorization p) : 0^r ≡ N [MOD p^k] := by
  rw [zero_pow hr.ne']
  exact ((hp.pow_dvd_iff_le_factorization hN.ne').mpr hk).zero_modEq_nat

theorem nonpower_has_precision_witness {N r : ℕ} (hN : 0 < N) (no : ¬∃ c : ℕ, N = c^r) :
    ∃ p ∈ N.primeFactors, ¬ r ∣ N.factorization p ∧
      ∀ x : ℕ, ¬ x^r ≡ N [MOD p^(N.factorization p+1)] := by
  have hm := mt (power_iff_factorization hN).2 no
  push_neg at hm
  obtain ⟨p,hp,mark⟩ := hm
  exact ⟨p,hp,mark,fun x hx => mark ⟨x.factorization p,
    multiplicity_of_root_congruence hN (Nat.prime_of_mem_primeFactors hp) hx⟩⟩

end BealLayers.LocalGlobal

namespace BealLayers.RootGluing

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- The least depth for a prescribed local branch, computed from the
target and exponent before an ordinary root is known. -/
def outputBranchDepth (q N r : ℕ) : ℕ :=
  if r.Coprime (q-1) ∧ (q≠2 ∨ Odd r) then 0
  else N.factorization q / r + (if q=2 ∧ Even r then 2 else 1)

private theorem depth_at_power {q b N r : ℕ} (hr : 0<r) (bp : b^r=N) :
    outputBranchDepth q N r=optimalBranchDepth q b r := by
  have val : N.factorization q=r*b.factorization q := by
    rw [←bp,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  simp only [outputBranchDepth,optimalBranchDepth,val,Nat.mul_div_cancel_left _ hr]

/-- At a power, each smaller depth admits an indistinguishable different
exact local branch; at this depth every matching exact branch is the integer. -/
theorem optimal_output_branch_depth_iff {q b N r k : ℕ} [Fact q.Prime]
    (hr : 0<r) (hb : 0<b) (bp : b^r=N) :
    outputBranchDepth q N r≤k ↔ ∀ z : ℤ_[q], z^r=(N:ℤ_[q]) →
      PadicInt.toZModPow k z=(b:ZMod (q^k)) → z=(b:ℤ_[q]) := by
  rw [depth_at_power hr bp]
  exact optimal_branch_depth_iff hr hb bp

/-- Finite congruences on the prime support determine the unique positive
integer root. A prescribed family on any set of primes matches it exactly
when every member passes its least universally separating depth. -/
theorem sharp_support_branch_gluing {N r : ℕ} (np : 0<N) (rp : 0<r)
    (support : ∀ q∈N.primeFactors, ∃ x : ℕ, x^r≡N [MOD q^(N.factorization q+1)])
    (S : Set Nat.Primes) (z : Branches) (roots : ∀ q∈S, (z q)^r=(N:ℤ_[q.val])) :
    ∃! b : ℕ, 0<b ∧ b^r=N ∧
      ((∀ q∈S, z q=(b:ℤ_[q.val])) ↔ ∀ q∈S,
       PadicInt.toZModPow (outputBranchDepth q.val N r) (z q)=(b:ZMod (q.val^outputBranchDepth q.val N r))) := by
  obtain ⟨b,eq⟩ := (LocalGlobal.power_iff_precision_roots np).mpr support
  have bp : 0<b := by by_contra! low; rw [Nat.le_zero.mp low,zero_pow rp.ne'] at eq; omega
  refine ⟨b,⟨bp,eq.symm,?_,?_⟩,fun a h => Nat.pow_left_injective rp.ne' (h.2.1.trans eq)⟩
  · intro common q hq
    rw [common q hq,map_natCast]
  · intro tests q hq
    exact (optimal_output_branch_depth_iff rp bp eq.symm).mp le_rfl (z q) (roots q hq) (tests q hq)

/-- The height gap certifies the ordinary root, and the sharp, target-based
precision at each prime certifies the chosen branches simultaneously. -/
theorem sharp_crt_branch_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r : ℕ} (np : 0<N) (rp : 0<r)
    (roots : ∀ q∈L, (z q)^r=(N:ℤ_[q.val]))
    (gap : |(N:ℤ)-(representative L hL z k:ℤ)^r|<(modulus L k:ℤ))
    (depth : ∀ q∈L, outputBranchDepth q.val N r≤k q) :
    (representative L hL z k)^r=N ∧ ∀ q∈L, z q=(representative L hL z k:ℤ_[q.val]) := by
  have eq := (crt_height_gluing L hL z k np rp roots gap).1
  have bp : 0<representative L hL z k := by
    by_contra! low
    rw [Nat.le_zero.mp low,zero_pow rp.ne'] at eq
    omega
  exact ⟨eq,fun q hq => (optimal_output_branch_depth_iff rp bp eq).mp
    (depth q hq) _ (roots q hq) ((representative_spec L hL z k).2 q hq).symm⟩

/-- A finite family has a common ordinary root of the prescribed height
exactly when its least CRT representative fits the height bound. -/
theorem sharp_crt_bounded_gluing (L : List Nat.Primes) (hL : L.Nodup)
    (z : Branches) (k : Nat.Primes → ℕ) {N r H : ℕ} (np : 0<N) (rp : 0<r)
    (roots : ∀ q∈L, (z q)^r=(N:ℤ_[q.val]))
    (out : N < modulus L k) (box : H^r < modulus L k)
    (depth : ∀ q∈L, outputBranchDepth q.val N r≤k q) :
    representative L hL z k≤H ↔ ∃ b≤H, b^r=N ∧ ∀ q∈L, z q=(b:ℤ_[q.val]) := by
  let a := representative L hL z k
  obtain ⟨small,spec⟩ := representative_spec L hL z k
  constructor
  · intro fit
    have high : (a:ℤ)^r<(modulus L k:ℤ) := by exact_mod_cast (Nat.pow_le_pow_left fit r).trans_lt box
    have highN : (N:ℤ)<(modulus L k:ℤ) := by exact_mod_cast out
    have low : 0≤(a:ℤ)^r := by positivity
    have gap : |(N:ℤ)-(a:ℤ)^r|<(modulus L k:ℤ) := by rw [abs_lt]; omega
    exact ⟨a,fit,sharp_crt_branch_gluing L hL z k np rp roots gap depth⟩
  · rintro ⟨b,bh,_,eq⟩
    have pw : L.Pairwise (fun p q : Nat.Primes => (p.val^k p).Coprime (q.val^k q)) :=
      hL.pairwise_of_forall_ne fun p _ q _ ne =>
        ((Nat.coprime_primes p.property q.property).mpr (fun h => ne (Subtype.ext h))).pow _ _
    have rem : b≡a [MOD modulus L k] := by
      apply (Nat.modEq_list_map_prod_iff (s:=fun p : Nat.Primes => p.val^k p) pw).mpr
      intro q hq
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [eq q hq,map_natCast] using (spec q hq).symm
    change b%modulus L k = a%modulus L k at rem
    have sm : a < modulus L k := small
    rw [Nat.mod_eq_of_lt sm] at rem
    change a≤H
    rw [←rem]
    exact (Nat.mod_le b _).trans bh

end BealLayers.RootGluing

namespace BealLayers.LocalGlobal

open BealLayers.RootGluing

private theorem marked_prime_depth {q p C r : ℕ} (qq : q.Prime) (pp : p.Prime)
    (pr : p∣r) (qc : ¬q∣C) (mark : 6*p∣q-1) : outputBranchDepth q (C^r) r=1 := by
  have pd : p∣q-1 := (dvd_mul_left p 6).trans mark
  have nc := Nat.not_coprime_of_dvd_of_dvd pp.one_lt pr pd
  have qg := Nat.le_of_dvd (by have := qq.two_le; omega : 0<q-1) mark
  have q2 : q≠2 := by have := pp.two_le; omega
  simp [outputBranchDepth,nc,q2,Nat.factorization_pow,Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd qc]

private theorem alternate_marked_branch {q p C r : ℕ} [Fact q.Prime] (pp : p.Prime)
    (pr : p∣r) (cp : 0<C) (mark : 6*p∣q-1) :
    ∃ w : ℤ_[q], orderOf w=p ∧ (w*C)^r=((C^r:ℕ):ℤ_[q]) ∧ w*C≠(C:ℤ_[q]) := by
  obtain ⟨w,ow⟩ := exists_padic_exact_order (p:=q) ((dvd_mul_left p 6).trans mark)
  have power := orderOf_dvd_iff_pow_eq_one.mp (ow ▸ pr : orderOf w∣r)
  refine ⟨w,ow,by rw [mul_pow,power,one_mul,Nat.cast_pow],?_⟩
  intro coll
  have one := mul_right_cancel₀ (by exact_mod_cast cp.ne' : (C:ℤ_[q])≠0) (coll.trans (one_mul _).symm)
  rw [one,orderOf_one] at ow
  exact pp.ne_one ow.symm

/-- Two exact-order units give an explicit grid of separate pairs of
local roots. The origin is the only pair induced by a positive integer. -/
theorem independent_local_root_grid {q s p C r : ℕ} [Fact q.Prime] [Fact s.Prime]
    (cp : 0<C) (rp : 0<r) (pr : p∣r) (wq : ℤ_[q]) (ws : ℤ_[s])
    (oq : orderOf wq=p) (os : orderOf ws=p) :
    let F (i : Fin p × Fin p) : ℤ_[q] × ℤ_[s] := (wq^i.1.val*C,ws^i.2.val*C)
    Function.Injective F ∧
      (∀ i, (F i).1^r=((C^r:ℕ):ℤ_[q]) ∧ (F i).2^r=((C^r:ℕ):ℤ_[s])) ∧
      (∀ i, (∃ b : ℕ, 0<b ∧ (F i).1=(b:ℤ_[q]) ∧ (F i).2=(b:ℤ_[s])) ↔
        i.1.val=0 ∧ i.2.val=0) := by
  have entry {h : ℕ} [Fact h.Prime] (w : ℤ_[h]) (ord : orderOf w=p) :
      Function.Injective (fun i : Fin p => w^i.val*C) ∧
        (∀ i : Fin p, (w^i.val*C)^r=((C^r:ℕ):ℤ_[h])) ∧
        (∀ i : Fin p, w^i.val*C=(C:ℤ_[h]) → i.val=0) := by
    have nz : (C:ℤ_[h])≠0 := by exact_mod_cast cp.ne'
    have sep (i j : Fin p) (same : w^i.val=w^j.val) : i.val=j.val :=
      pow_injOn_Iio_orderOf (ord ▸ i.isLt) (ord ▸ j.isLt) same
    refine ⟨fun i j e => Fin.ext (sep i j (mul_right_cancel₀ nz e)),?_,?_⟩
    · intro i
      have pw := orderOf_dvd_iff_pow_eq_one.mp (ord ▸ pr : orderOf w∣r)
      rw [mul_pow,pow_right_comm w i.val r,pw,one_pow,one_mul,Nat.cast_pow]
    · intro i e
      have zi : 0<p := (Nat.zero_le _).trans_lt i.isLt
      apply sep i ⟨0,zi⟩
      exact mul_right_cancel₀ nz (e.trans (by simp))
  obtain ⟨iq,pq,zq⟩ := entry wq oq
  obtain ⟨is,ps,zs⟩ := entry ws os
  refine ⟨fun i j e => Prod.ext (iq (congrArg Prod.fst e)) (is (congrArg Prod.snd e)),
    fun i => ⟨pq i.1,ps i.2⟩,?_⟩
  intro i
  constructor
  · rintro ⟨b,_,h1,h2⟩
    have he := pq i.1
    change wq^i.1.val*C=(b:ℤ_[q]) at h1
    rw [h1,←Nat.cast_pow] at he
    have eq : b=C := Nat.pow_left_injective rp.ne' (Nat.cast_injective (R:=ℤ_[q]) he)
    subst b
    exact ⟨zq i.1 h1,zs i.2 h2⟩
  · rintro ⟨e1,e2⟩
    exact ⟨C,cp,by simp [e1],by simp [e2]⟩

/-- The same marked primes on the two original chords have genuinely
different exact local roots. One residue digit distinguishes the ordinary
root at each, and both optimal depths are exactly one. -/
theorem unramified_cubic_chord_ambiguous_pair {U V C r p : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pr : p∣r) :
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧
      q∣U^2+2*U*V+4*V^2 ∧ s∣4*U^2+2*U*V+V^2 ∧ ¬q∣C ∧ ¬s∣C ∧
      6*p∣q-1 ∧ 6*p∣s-1 ∧ outputBranchDepth q (C^r) r=1 ∧ outputBranchDepth s (C^r) r=1 ∧
      ∀ (_hq : Fact q.Prime) (_hs : Fact s.Prime),
        (∃ (wq : ℤ_[q]) (ws : ℤ_[s]), orderOf wq=p ∧ orderOf ws=p ∧
          (wq*C)^r=((C^r:ℕ):ℤ_[q]) ∧ (ws*C)^r=((C^r:ℕ):ℤ_[s]) ∧
          wq*C≠(C:ℤ_[q]) ∧ ws*C≠(C:ℤ_[s])) ∧
        (∀ (zq : ℤ_[q]) (zs : ℤ_[s]), zq^r=((C^r:ℕ):ℤ_[q]) → zs^r=((C^r:ℕ):ℤ_[s]) →
          ((zq=(C:ℤ_[q]) ∧ zs=(C:ℤ_[s])) ↔
           (PadicInt.toZModPow 1 zq=(C:ZMod (q^1)) ∧ PadicInt.toZModPow 1 zs=(C:ZMod (s^1))))) := by
  obtain ⟨q,s,qq,ss,ne,qP,sQ,qc,sc,mq,ms⟩ :=
    unramified_cubic_marked_chord_pair up vp co rg eq nr pp pg pr
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have hu : 0<U^3 := by positivity
    omega
  have dq := marked_prime_depth qq pp pr qc mq
  have ds := marked_prime_depth ss pp pr sc ms
  refine ⟨q,s,qq,ss,ne,qP,sQ,qc,sc,mq,ms,dq,ds,?_⟩
  intro hq hs
  obtain ⟨wq,oq,pwq,nq⟩ := alternate_marked_branch pp pr cp mq
  obtain ⟨ws,os,pws,ns⟩ := alternate_marked_branch pp pr cp ms
  refine ⟨⟨wq,ws,oq,os,pwq,pws,nq,ns⟩,?_⟩
  intro zq zs zp sp
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨map_natCast _ _,map_natCast _ _⟩
  · rintro ⟨rq,rs⟩
    exact ⟨(optimal_output_branch_depth_iff (q:=q) (by omega : 0<r) cp rfl).mp dq.le zq zp rq,
      (optimal_output_branch_depth_iff (q:=s) (by omega : 0<r) cp rfl).mp ds.le zs sp rs⟩

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.RootGluing

/-- Each marked chord prime supports the full prime-power subgroup of local
root choices. The resulting square grid contains exactly one pair coming
from a positive ordinary integer. -/
theorem unramified_cubic_chord_prime_power_grid {U V C r p k : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pk : p^(k+1)∣r) :
    let n := p^(k+1)
    ∃ q s : ℕ, q.Prime ∧ s.Prime ∧ q≠s ∧ q∣U^2+2*U*V+4*V^2 ∧
      s∣4*U^2+2*U*V+V^2 ∧ ¬q∣C ∧ ¬s∣C ∧ 6*n∣q-1 ∧ 6*n∣s-1 ∧
      ∀ (_hq : Fact q.Prime) (_hs : Fact s.Prime),
        ∃ (wq : ℤ_[q]) (ws : ℤ_[s]), orderOf wq=n ∧ orderOf ws=n ∧
          let F (i : Fin n × Fin n) : ℤ_[q] × ℤ_[s] := (wq^i.1.val*C,ws^i.2.val*C)
          Function.Injective F ∧
            (∀ i, (F i).1^r=((C^r:ℕ):ℤ_[q]) ∧ (F i).2^r=((C^r:ℕ):ℤ_[s])) ∧
            (∀ i, (∃ b : ℕ, 0<b ∧ (F i).1=(b:ℤ_[q]) ∧ (F i).2=(b:ℤ_[s])) ↔
              i.1.val=0 ∧ i.2.val=0) := by
  let n := p^(k+1)
  obtain ⟨q,s,qq,ss,qs,qP,sQ,qc,sc,qp,sp⟩ :=
    unramified_cubic_prime_power_chord_pair up vp co rg eq nr pp pg pk
  refine ⟨q,s,qq,ss,qs,qP,sQ,qc,sc,qp,sp,?_⟩
  intro hq hs
  obtain ⟨wq,oq⟩ := exists_padic_exact_order (p:=q) ((dvd_mul_left n 6).trans qp)
  obtain ⟨ws,os⟩ := exists_padic_exact_order (p:=s) ((dvd_mul_left n 6).trans sp)
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have hu : 0<U^3 := by positivity
    omega
  exact ⟨wq,ws,oq,os,independent_local_root_grid cp (by omega) pk wq ws oq os⟩

end BealLayers.LocalGlobal

namespace BealLayers.QuinticCubes

/-- A primitive divisor of the Lucas quotient in the ramified cubic chamber.
The discriminant calculation explicitly excludes the ramification prime three. -/
theorem ramified_imaginary_prime {u v p : ℕ} {z : E} (pp : p.Prime)
    (p5 : 5≤p) (u3 : 3≤u) (small : v≤u^2) (uv : u.Coprime v)
    (norm : z.norm=(v:ℤ)) (val : (u:ℤ)^p= -9*(z^p).im) :
    ∃ r : ℕ, r.Prime ∧ r∣u ∧ r≠3 ∧ ¬(r:ℤ)∣z.im := by
  let R := lucasU (tr z) z.norm p
  have form : (u:ℤ)^p= -9*z.im*R := by rw [val,im_power_lucas]; dsimp [R]; ring
  have large := derivative_large p5 u3 small norm R form
  have prod : u^p=9*z.im.natAbs*R.natAbs := by
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg,show (9:ℤ).natAbs=9 by rfl] using congrArg Int.natAbs form
  have ur (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : r∣u :=
    hr.dvd_of_dvd_pow (prod ▸ dvd_mul_of_dvd_right d _)
  have nv (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : ¬r∣v :=
    fun rv => (Nat.not_coprime_of_dvd_of_dvd hr.one_lt (ur r hr d) rv) uv
  let n := p-1
  have pn : n+1=p := by dsimp [n]; omega
  have ci : (n:ℤ)+1=p := by exact_mod_cast pn
  obtain ⟨k,coeff⟩ := lucas_at_discriminant (tr z) z.norm n
  rw [pn,ci,eis_discriminant] at coeff
  change 2^n*R=(p:ℤ)*(tr z)^n+-3*z.im^2*k at coeff
  have discriminant := eis_discriminant z
  rw [norm] at discriminant
  have unitT (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣R.natAbs)
      (rd : (r:ℤ)∣ -3*z.im^2) : ¬(r:ℤ)∣tr z := by
    let : Fact r.Prime := ⟨hr⟩
    intro ht
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
    have d0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr rd
    have h := congrArg (fun a : ℤ => (a:ZMod r)) discriminant
    push_cast at h d0
    rw [zero,d0] at h
    have four : (4:ZMod r)≠0 := by
      intro f
      have rf := (ZMod.natCast_eq_zero_iff 4 r).mp (by simpa using f)
      have d2 := hr.dvd_of_dvd_pow (show r∣2^2 by simpa using rf)
      exact r2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp d2)
    apply nv r hr d
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    exact (mul_eq_zero.mp (show (4:ZMod r)*(v:ZMod r)=0 by linear_combination -h)).resolve_left four
  have force (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣R.natAbs)
      (disc : (r:ℤ)∣-3*z.im^2) : r=p := by
    have dR : (r:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using d)
    have e := dvd_mul_of_dvd_right dR (2^n:ℤ)
    rw [coeff] at e
    have df := (dvd_add_left (dvd_mul_of_dvd_left disc k)).mp e
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_mul.mp df with d|dt
    · exact (Nat.prime_dvd_prime_iff_eq hr pp).mp (by exact_mod_cast d)
    · exact False.elim (unitT r hr r2 d disc ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow dt))
  have r3free : ¬3∣R.natAbs := by
    intro d
    have eq := force 3 Nat.prime_three (by decide) d (dvd_mul_of_dvd_left (by decide : (3:ℤ)∣-3) _)
    omega
  by_contra! none
  have divim (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : (r:ℤ)∣z.im :=
    none r hr (ur r hr d) (by rintro rfl; exact r3free d)
  have only (r : ℕ) (hr : r.Prime) (d : r∣R.natAbs) : r=p := by
    have di := divim r hr d
    by_cases rt : r=2
    · subst r
      have dt : (2:ℤ)∣tr z := dvd_sub (dvd_mul_right 2 z.re) di
      have nV : ¬(2:ℤ)∣z.norm := by rw [norm]; exact_mod_cast nv 2 hr d
      obtain ⟨i,hi⟩ := pp.odd_of_ne_two (by omega)
      have m := lucas_odd_two dt nV i
      rw [show 2*i+1=p by omega] at m
      have zz : (2:ℤ)∣R := Int.natAbs_dvd_natAbs.mp (by simpa using d)
      exact False.elim (zero_ne_one (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr zz).symm.trans m))
    · exact force r hr rt d (dvd_mul_of_dvd_right (di.trans (dvd_pow_self _ (by decide : 2≠0))) _)
  obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd (by omega : R.natAbs≠1)
  obtain rfl := only r hr rd
  have di := divim r hr rd
  obtain ⟨j,hj⟩ := rd
  obtain ⟨s,hs,sd⟩ := Nat.exists_prime_and_dvd (by rintro rfl; omega : j≠1)
  have sr := only s hs (hj ▸ dvd_mul_of_dvd_right sd _)
  subst s
  have sqR : r^2∣R.natAbs := by rw [hj,sq]; exact Nat.mul_dvd_mul_left _ sd
  have R2 : (r:ℤ)^2∣R := Int.natAbs_dvd_natAbs.mp (by simpa using sqR)
  have d2 : (r:ℤ)^2∣-3*z.im^2*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd di _) _) _
  have D := dvd_mul_of_dvd_right R2 (2^n:ℤ)
  rw [coeff] at D
  have rt := (dvd_add_left d2).mp D
  rw [sq] at rt
  have td := (mul_dvd_mul_iff_left (by exact_mod_cast hr.ne_zero : (r:ℤ)≠0)).mp rt
  exact unitT r hr (by omega) ⟨j,hj⟩ (dvd_mul_of_dvd_right (di.trans (dvd_pow_self _ (by decide : 2≠0))) _)
    ((Nat.prime_iff_prime_int.mp hr).dvd_of_dvd_pow td)

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- The normalized ramified Eisenstein power underlying a positive sum of cubes. -/
structure RamifiedPowerLayer (x y b n : ℕ) where
  u : ℕ
  v : ℕ
  z : E
  u_pos : 0<u
  v_pos : 0<v
  three_u : 3∣u
  cop : u.Coprime v
  base : b=u*v
  linear : 3*(x+y)=u^n
  quadratic : (x:ℤ)^2-x*y+(y:ℤ)^2=3*(v:ℤ)^n
  small : v≤u^2
  norm : z.norm=(v:ℤ)
  imaginary : (u:ℤ)^n= -9*(z^n).im

theorem ramified_power_layer {x y b n : ℕ} (xp : 0<x) (yp : 0<y) (bp : 0<b)
    (xy : x.Coprime y) (eq : x^3+y^3=b^n) (ram : 3∣x+y) (nc : n.Coprime 6) (odd : Odd n) :
    Nonempty (RamifiedPowerLayer x y b n) := by
  obtain ⟨j,hj⟩ := ram
  let γ : E := ⟨(x:ℤ)-2*j,-(j:ℤ)⟩
  let F := γ.norm.natAbs
  have fi : (F:ℤ)=γ.norm := Int.natAbs_of_nonneg (eis_norm_nonneg _)
  have form : (F:ℤ)=(x:ℤ)^2-3*x*j+3*(j:ℤ)^2 := by rw [fi,eis_norm]; dsimp [γ]; ring
  have lin : (x:ℤ)+y=3*j := by exact_mod_cast hj
  have quad : (x:ℤ)^2-x*y+(y:ℤ)^2=3*F := by
    rw [form]
    linear_combination ((y:ℤ)-2*x+3*j)*lin
  have df : (9*j).Coprime F := by
    by_contra hh
    obtain ⟨q,qp,qd,qf⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    have qj : q∣3*j := by
      rw [show 9*j=3*(3*j) by ring] at qd
      rcases qp.dvd_mul.mp qd with d|d
      · exact dvd_mul_of_dvd_left d _
      · exact d
    have qji : (q:ℤ)∣3*(j:ℤ) := by exact_mod_cast qj
    have qfi : (q:ℤ)∣(F:ℤ) := by exact_mod_cast qf
    let : Fact q.Prime := ⟨qp⟩
    have jq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qji
    have fq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr qfi
    have frm := congrArg (fun a:ℤ => (a:ZMod q)) form
    push_cast at jq fq frm
    have xzero : (x:ZMod q)^2=0 := by linear_combination fq-frm+((x:ZMod q)-(j:ZMod q))*jq
    have qx := (ZMod.natCast_eq_zero_iff _ _).mp (show (x:ZMod q)=0 by simpa using xzero)
    have qy := (Nat.dvd_add_right qx).mp (show q∣x+y from hj ▸ qj)
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt qx qy) xy
  have prod : (9*j)*F=b^n := by
    have eqi : (x:ℤ)^3+(y:ℤ)^3=(b:ℤ)^n := by exact_mod_cast eq
    exact_mod_cast (show (9*(j:ℤ))*F=(b:ℤ)^n by
      linear_combination eqi-(x+y)*quad-3*(F:ℤ)*lin)
  have nn : n≠0 := by obtain ⟨e,h⟩ := odd; omega
  obtain ⟨u,du⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.gcd_eq_one) prod
  obtain ⟨v,dv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr df.symm.gcd_eq_one)
    ((mul_comm ..).trans prod)
  have bv : b=u*v := (Nat.pow_left_inj nn).mp (by rw [mul_pow,←du,←dv,prod])
  have uv : u.Coprime v := by
    by_contra hh
    obtain ⟨q,qp,qu,qv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
    exact (Nat.not_coprime_of_dvd_of_dvd qp.one_lt (du ▸ dvd_pow qu nn) (dv ▸ dvd_pow qv nn)) df
  have zn : γ.norm=(v:ℤ)^n := fi.symm.trans (by exact_mod_cast dv)
  have fac : γ*star γ=(v:E)^n := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,zn,map_pow,map_natCast]
  have diff : (γ-star γ)^2= -(3*(j:ℕ)^2:E) := by
    ext <;> simp [γ,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.star_mk,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
      show (3:E).re=3 by decide,show (3:E).im=0 by decide] <;> ring
  have cp : (3*j^2).Coprime F := (df.pow_left 2).of_dvd_left ⟨27,by ring⟩
  have cop : IsRelPrime γ (star γ) := by
    intro g g1 g2
    have A : g∣(v:E)^n := fac ▸ dvd_mul_of_dvd_left g1 _
    have D := dvd_pow (dvd_sub g1 g2) (by decide : (2:ℕ)≠0)
    rw [diff,dvd_neg] at D
    have h : IsCoprime (3*(j:E)^2) ((v:E)^n) := by
      rw [dv] at cp
      exact_mod_cast cp.cast (R:=E)
    exact h.isRelPrime D A
  obtain ⟨z,hz⟩ := eis_root_of_coprime_six nc cop fac
  have nor : z.norm=(v:ℤ) := by rw [←hz,map_pow] at zn; exact odd.pow_injective zn
  have ui : 3*(x+y)=u^n := by rw [hj,←du]; ring
  have vi : (x:ℤ)^2-x*y+(y:ℤ)^2=3*(v:ℤ)^n := quad.trans (by rw [dv,Nat.cast_pow])
  have small : v≤u^2 := by
    by_contra! neg
    have strict := Nat.pow_lt_pow_left neg nn
    rw [pow_right_comm,←ui] at strict
    have lt : (3*((x:ℤ)+y))^2 < (v:ℤ)^n := by exact_mod_cast strict
    nlinarith [sq_nonneg ((x:ℤ)+y),mul_nonneg (show 0≤(x:ℤ) by positivity) (show 0≤(y:ℤ) by positivity)]
  refine ⟨⟨u,v,z,Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.pos_of_ne_zero (by rintro rfl; simp at bv; omega),
    Nat.prime_three.dvd_of_dvd_pow (show 3∣u^n by rw [←ui]; exact dvd_mul_right _ _),
    uv,bv,ui,vi,small,nor,?_⟩⟩
  rw [hz]
  change (u:ℤ)^n= -9 * -(j:ℤ)
  have eqi : 9*(j:ℤ)=(u:ℤ)^n := by exact_mod_cast du
  linarith

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def skewE : E := ⟨1,2⟩

theorem skew_trace_odd (z : E) (a : ℕ) :
    tr ((skewE*z)^(2*a+1))=(-3:ℤ)^(a+1)*(z^(2*a+1)).im := by
  have sq : skewE^2=(-3:E) := by decide
  have first (w : E) : tr (skewE*w)= -3*w.im := by
    simp [skewE,tr,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring
  have scale (t : ℤ) (w : E) : tr (algebraMap ℤ E t*w)=t*tr w := by
    simp [tr,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring
  rw [mul_pow,pow_succ,pow_mul,sq]
  have c : (-3:E)^a=algebraMap ℤ E ((-3:ℤ)^a) := by simp
  rw [c,mul_assoc,scale,first,pow_succ]; ring

theorem skew_reduced_iff {r n : ℕ} {z : E} (hr : r.Prime) (r3 : r≠3) (odd : Odd n) :
    (reduceE r (skewE*z))^n+(star (reduceE r (skewE*z)))^n=0 ↔ (r:ℤ)∣(z^n).im := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨j,hj⟩ := odd
  have ni : n=2*j+1 := by omega
  have hz := reduced_trace r ((skewE*z)^n)
  rw [map_pow,star_pow] at hz
  rw [hz,ni,skew_trace_odd,Int.cast_mul,Int.cast_pow]
  have nonzero : ((-3:ℤ):ZMod r)≠0 := by
    rw [Int.cast_neg,neg_ne_zero]
    intro e
    have d := (ZMod.natCast_eq_zero_iff 3 r).mp (by norm_cast at e ⊢)
    exact r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d)
  constructor
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    exact (mul_eq_zero.mp (QuadraticAlgebra.algebraMap_inj.mp (h.trans (map_zero _).symm))).resolve_left
      (pow_ne_zero _ nonzero)
  · intro h
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h,mul_zero,map_zero]

theorem ramified_linear_order_on_layer {x y b p k : ℕ}
    (L : RamifiedPowerLayer x y b (p^(k+1))) (pp : p.Prime) (p5 : 5≤p) :
    ∃ r : ℕ, r.Prime ∧ r∣L.u ∧
      ((r%3=1 ∧ 6*p^(k+1)∣r-1) ∨ (r%3=2 ∧ 6*p^(k+1)∣r+1)) := by
  let m := p^k
  let U := L.u^m
  let V := L.v^m
  let Z := L.z^m
  have mp : 0 < m := Nat.pow_pos pp.pos
  have pk : p^(k+1)=m*p := pow_succ _ _
  have expE (z : E) : z^(p^(k+1))=(z^m)^p := (congrArg (z^·) pk).trans (pow_mul _ _ _)
  have expZ (a : ℤ) : a^(p^(k+1))=(a^m)^p := (congrArg (a^·) pk).trans (pow_mul _ _ _)
  have norm : Z.norm=(V:ℤ) := by simp [Z,V,map_pow,L.norm]
  have val : (U:ℤ)^p= -9*(Z^p).im := by
    dsimp [U,Z]
    rw [←expZ,←expE,L.imaginary]
  have u3 := Nat.le_of_dvd L.u_pos L.three_u
  have U3 : 3≤U := u3.trans (Nat.le_of_dvd (Nat.pow_pos L.u_pos) (dvd_pow_self _ mp.ne'))
  have sm : V≤U^2 := (Nat.pow_le_pow_left L.small m).trans_eq (pow_right_comm _ _ _)
  have cp : U.Coprime V := (L.cop.pow_left m).pow_right m
  obtain ⟨r,hr,rU,r3,ni⟩ := ramified_imaginary_prime pp p5 U3 sm cp norm val
  have ru := hr.dvd_of_dvd_pow rU
  let : Fact r.Prime := ⟨hr⟩
  have n3 : (3:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (fun d => r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d))
  have nv : (L.v:ZMod r)≠0 := fun h =>
    (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru ((ZMod.natCast_eq_zero_iff _ _).mp h)) L.cop
  have unit : IsUnit (reduceE r (skewE*L.z)) := by
    apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    rw [reduced_norm,map_mul,L.norm,show skewE.norm=3 by decide,Int.cast_mul,Int.cast_natCast]
    apply isUnit_iff_ne_zero.mpr
    norm_num
    exact ⟨n3,nv⟩
  have dip : (r:ℤ)∣(L.z^(p^(k+1))).im := by
    have eq := congrArg (fun a:ℤ => (a:ZMod r)) L.imaginary
    push_cast at eq
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr ru,zero_pow (pow_ne_zero _ pp.ne_zero)] at eq
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have c : -9=( -(3:ZMod r)) *3 := by norm_num
    rw [c] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr n3) n3)
  have po := pp.odd_of_ne_two (by omega)
  have sum := (skew_reduced_iff hr r3 po.pow).mpr dip
  have nz := mt (skew_reduced_iff hr r3 po.pow).mp ni
  have c6 : (6:ℕ).Coprime p := (pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)).symm
  have pbig : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
    (dvd_pow_self _ (by omega : k+1≠0)))
  refine ⟨r,hr,ru,?_⟩
  rcases quadratic_ratio_order_power pp po hr r3 unit sum nz with ⟨h,rd⟩ | ⟨h,rd⟩
  · left; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by rintro rfl; norm_num at h)
    omega
  · right; refine ⟨h,(c6.pow_right _).mul_dvd_of_dvd_of_dvd ?_ rd⟩
    obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by rintro rfl; have := Nat.le_of_dvd (by decide : 0<2+1) rd; omega)
    omega

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

def largePrimeFactors (u : ℕ) := u.primeFactors.filter (fun r => 5≤r)

theorem packed_linear_product (s : Finset ℕ) (large : ∀ r∈s, 5≤r) (ne : s.Nonempty) :
    6*(∏ r∈s, ((r+1)/6)) ≤ (∏ r∈s, r)+1 := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | insert a s fresh ih =>
    have size := large a (Finset.mem_insert_self a s)
    have frac : 6*((a+1)/6)≤a+1 := by omega
    rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
    by_cases ns : s.Nonempty
    · have bound := ih (fun r hr => large r (Finset.mem_insert_of_mem hr)) ns
      let P := ∏ r∈s, r
      let A := (a+1)/6
      have pos : 0<P := Finset.prod_pos (fun r hr => by have := large r (Finset.mem_insert_of_mem hr); omega)
      have small : A≤a := by dsimp [A]; omega
      have slope : 2*A≤a+1 := by dsimp [A]; omega
      have aa := Nat.mul_le_mul_left A bound
      have tail := Nat.mul_le_mul_left (a-A) (show 1≤P by omega)
      change 6*(A*_)≤a*P+1
      change A*(6*_)≤A*(P+1) at aa
      have e : a-A+A=a := Nat.sub_add_cancel small
      nlinarith [congrArg (·*P) e]
    · rw [Finset.not_nonempty_iff_eq_empty.mp ns,Finset.prod_empty,Finset.prod_empty,mul_one,mul_one]
      exact frac

/-- The exponent divides an lcm built solely from primes in the linear root.
The quotient (r+1)/6 accounts for both signs on primes congruent to ±1 mod 6. -/
theorem positive_linear_exponent_bound {x y : ℤ} {b n d : ℕ}
    (L : SignedPowerLayer x y b n) (xp : 0<x) (yp : 0<y) (np : 0<n)
    (dc : d.Coprime 6) (d1 : 1<d) (dd : d∣n) :
    d∣(largePrimeFactors L.u).lcm (fun r => (r+1)/6) ∧
      6*d ≤ (∏ r∈largePrimeFactors L.u, r)+1 := by
  let s := largePrimeFactors L.u
  let f (r : ℕ) := (r+1)/6
  have marks (p k : ℕ) (pp : p.Prime) (pk : p^(k+1)∣d) : ∃ r∈s, p^(k+1)∣f r := by
    have pd := (dvd_pow_self p (by omega : k+1≠0)).trans pk
    have p5 : 5≤p := by
      by_contra! small
      have := pp.two_le
      interval_cases p
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
      · norm_num at pp
    obtain ⟨h,hh⟩ := pk.trans dd
    have hp : 0<h := Nat.pos_of_ne_zero (fun eq0 => np.ne' (by simpa [eq0] using hh))
    let S := L.project (hh.trans (Nat.mul_comm _ _)) hp
    obtain ⟨r,hr,ru,rm⟩ := positive_linear_order_on_layer S xp yp pp p5
    have rl := hr.dvd_of_dvd_pow ru
    have pl : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
      (dvd_pow_self _ (by omega : k+1≠0)))
    have rp := hr.two_le
    have mark : 5≤r ∧ p^(k+1)∣f r := by
      rcases rm with ⟨_,h⟩|⟨_,h⟩
      · have bound := Nat.le_of_dvd (by omega : 0<r-1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
      · have bound := Nat.le_of_dvd (by omega : 0<r+1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
    exact ⟨r,Finset.mem_filter.mpr ⟨hr.mem_primeFactors rl L.u_pos.ne',mark.1⟩,mark.2⟩
  have lcm : d∣s.lcm f := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pd
    obtain _|k := k
    · simp
    obtain ⟨r,hr,rd⟩ := marks p k pp pd
    exact rd.trans (Finset.dvd_lcm hr)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  obtain ⟨r,hr,_⟩ := marks p 0 pp (by simpa using pd)
  have high (r : ℕ) (hr : r∈s) : 5≤r := (Finset.mem_filter.mp hr).2
  have positive (r : ℕ) (hr : r∈s) : 0<f r := by dsimp [f]; have := high r hr; omega
  have le := Nat.le_of_dvd (Finset.prod_pos positive) (lcm.trans (s.lcm_dvd_prod _))
  exact ⟨lcm,(Nat.mul_le_mul_left 6 le).trans (packed_linear_product s high ⟨r,hr⟩)⟩

/-- Two independent prime factors of full prime-power order in the public
positive sum-of-cubes entry point. -/
theorem positive_cubic_two_prime_marks {x y b N p k : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^N) (no3 : ¬3∣x+y)
    (pp : p.Prime) (p5 : 5≤p) (pk : p^(k+1)∣N) :
    ∃ r q : ℕ, r.Prime ∧ r∣b ∧ (6*p^(k+1)∣r-1 ∨ 6*p^(k+1)∣r+1) ∧
      q.Prime ∧ q∣b ∧ 6*p^(k+1)∣q-1 ∧ r≠q := by
  obtain ⟨h,hh⟩ := pk
  let B := b^h
  have pose : x^3+y^3=B^(p^(k+1)) := by rw [eq,hh,Nat.mul_comm,pow_mul]
  have p6 : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro d
    rcases pp.dvd_mul.mp (show p∣2*3 by simpa using d) with h|h
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp h; omega)
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')
    (Nat.pow_pos bp (n:=h)) (xy.cast (R:=ℤ)) (by exact_mod_cast pose) (by exact_mod_cast no3)
    (p6.pow_left _) ((pp.odd_of_ne_two (by omega)).pow)
  obtain ⟨r,hr,ru,rm⟩ := positive_linear_order_on_layer L (by exact_mod_cast xp) (by exact_mod_cast yp) pp p5
  obtain ⟨q,hq,qv,qm,-⟩ := order_on_signed_prime_power_layer L pp p5
  refine ⟨r,q,hr,hr.dvd_of_dvd_pow (show r∣b^h by rw [L.base]; exact dvd_mul_of_dvd_left ru _),
    rm.imp And.right And.right,hq,
    hq.dvd_of_dvd_pow (show q∣b^h by rw [L.base]; exact dvd_mul_of_dvd_right qv _),qm,?_⟩
  rintro rfl
  exact (Nat.not_coprime_of_dvd_of_dvd hr.one_lt ru qv) L.cop

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

/-- Explicit simultaneous lower bounds for the squarefree base and for the
size of the perfect power in the positive unramified cubic chamber. -/
theorem positive_cubic_global_bounds {x y b n : ℕ} (xp : 0<x) (yp : 0<y) (bp : 0<b)
    (xy : x.Coprime y) (eq : x^3+y^3=b^n) (no3 : ¬3∣x+y) (dc : n.Coprime 6) (n1 : 1<n) :
    36*n^2 ≤ (∏ q∈b.primeFactors, q)+1 ∧ (6*n-1)^(3*n)≤4*b^n := by
  have no2 : ¬2∣n := fun d =>
    (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) d (by decide)) dc
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')
    bp (xy.cast (R:=ℤ)) (by exact_mod_cast eq) (by exact_mod_cast no3) dc
    (Nat.odd_iff.mpr (by omega))
  obtain ⟨-,lb⟩ := positive_linear_exponent_bound L (by exact_mod_cast xp)
    (by exact_mod_cast yp) (by omega) dc n1 dvd_rfl
  obtain ⟨-,vb⟩ := signed_layer_exponent_bound L (by omega) dc n1 dvd_rfl
  let Ru := ∏ r∈L.u.primeFactors, r
  let Rv := ∏ r∈L.v.primeFactors, r
  have ru_pos : 0<Ru := Finset.prod_pos (fun r hr => Nat.pos_of_mem_primeFactors hr)
  have lu := Nat.le_of_dvd ru_pos (Finset.prod_dvd_prod_of_subset (largePrimeFactors L.u)
    L.u.primeFactors id (Finset.filter_subset _ _))
  change (∏ r∈largePrimeFactors L.u, r)≤Ru at lu
  have urad : 6*n-1≤Ru := by omega
  have uu := urad.trans (Nat.le_of_dvd L.u_pos L.u.prod_primeFactors_dvd)
  have rad : (∏ r∈b.primeFactors, r)=Ru*Rv := by
    calc _ = ∏ r∈(L.u*L.v).primeFactors, r := congrArg (fun w:ℕ => ∏ r∈w.primeFactors, r) L.base
         _ = _ := by rw [Nat.primeFactors_mul L.u_pos.ne' L.v_pos.ne',Finset.prod_union L.cop.disjoint_primeFactors]
  constructor
  · rw [rad]
    change 6*n<Rv at vb
    have lower := Nat.mul_le_mul urad (show 6*n+1≤Rv by omega)
    have off : 6*n-1+1=6*n := by omega
    nlinarith [congrArg (fun t:ℕ => t*t) off]
  · have l := L.linear
    have lin : x+y=L.u^n := by exact_mod_cast l
    have geo : (x+y)^3≤4*b^n := by
      have eqZ : (x:ℤ)^3+(y:ℤ)^3=(b:ℤ)^n := by exact_mod_cast eq
      have G : ((x:ℤ)+y)^3≤4*(b:ℤ)^n := by
        nlinarith [mul_nonneg (show 0≤(x:ℤ)+y by positivity) (sq_nonneg ((x:ℤ)-y))]
      exact_mod_cast G
    rw [lin,←pow_mul,Nat.mul_comm] at geo
    exact (Nat.pow_le_pow_left uu _).trans geo

end BealLayers.QuinticCubes

namespace BealLayers.QuinticCubes

theorem prime_ge_five_coprime_six {p : ℕ} (pp : p.Prime) (p5 : 5≤p) : p.Coprime 6 := by
  apply pp.coprime_iff_not_dvd.mpr
  intro div
  rcases pp.dvd_mul.mp (show p∣2*3 by simpa using div) with d|d
  · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d; omega
  · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp d; omega

/-- Every positive primitive sum of two cubes that is a power acquires a
full prime-power order mark in the common support of its base and linear
factor. This includes the ramified prime-three chamber. -/
theorem positive_cubic_global_linear_mark {x y b N p k : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^N) (pp : p.Prime) (p5 : 5≤p)
    (pk : p^(k+1)∣N) :
    ∃ r : ℕ, r.Prime ∧ r∣b ∧ r∣x+y ∧
      ((r%3=1 ∧ 6*p^(k+1)∣r-1) ∨ (r%3=2 ∧ 6*p^(k+1)∣r+1)) := by
  obtain ⟨h,hh⟩ := pk
  let B := b^h
  have pose : x^3+y^3=B^(p^(k+1)) := by rw [eq,hh,Nat.mul_comm,pow_mul]
  have cp := (prime_ge_five_coprime_six pp p5).pow_left (k+1)
  have po := (pp.odd_of_ne_two (by omega)).pow (n:=k+1)
  by_cases ram : 3∣x+y
  · obtain ⟨L⟩ := ramified_power_layer xp yp (Nat.pow_pos bp) xy pose ram cp po
    obtain ⟨r,hr,ru,rm⟩ := ramified_linear_order_on_layer L pp p5
    have rb : r∣b := hr.dvd_of_dvd_pow
      (show r∣b^h by rw [L.base]; exact dvd_mul_of_dvd_left ru _)
    have r3 : r≠3 := by rintro rfl; rcases rm with ⟨m,_⟩|⟨m,_⟩ <;> norm_num at m
    have rlin : r∣3*(x+y) := L.linear ▸ dvd_pow ru (pow_ne_zero _ pp.ne_zero)
    exact ⟨r,hr,rb,(hr.dvd_mul.mp rlin).resolve_left
      (fun d => r3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp d)),rm⟩
  · obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast xp.ne') (by exact_mod_cast yp.ne')
      (Nat.pow_pos bp (n:=h)) (xy.cast (R:=ℤ)) (by exact_mod_cast pose) (by exact_mod_cast ram) cp po
    obtain ⟨r,hr,ru,rm⟩ := positive_linear_order_on_layer L (by exact_mod_cast xp) (by exact_mod_cast yp) pp p5
    have rb : r∣b := hr.dvd_of_dvd_pow
      (show r∣b^h by rw [L.base]; exact dvd_mul_of_dvd_left ru _)
    have l : x+y=L.u^(p^(k+1)) := by exact_mod_cast L.linear
    exact ⟨r,hr,rb,l ▸ dvd_pow ru (pow_ne_zero _ pp.ne_zero),rm⟩

/-- All coprime-to-six exponent divisors simultaneously divide an explicit
least common multiple over the prime divisors of gcd(b,x+y). -/
theorem positive_cubic_global_spectrum {x y b N d : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^N) (dc : d.Coprime 6)
    (d1 : 1<d) (dd : d∣N) :
    d∣(largePrimeFactors (b.gcd (x+y))).lcm (fun r => (r+1)/6) ∧
      6*d ≤ (∏ r∈largePrimeFactors (b.gcd (x+y)), r)+1 := by
  let g := b.gcd (x+y)
  let s := largePrimeFactors g
  let f (r : ℕ) := (r+1)/6
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ bp
  have mark (p k : ℕ) (pp : p.Prime) (pk : p^(k+1)∣d) : ∃ r∈s, p^(k+1)∣f r := by
    have pd := (dvd_pow_self p (by omega : k+1≠0)).trans pk
    have p5 : 5≤p := by
      by_contra! bnd
      have := pp.two_le
      interval_cases p
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
      · norm_num at pp
    obtain ⟨r,hr,rb,rl,rm⟩ := positive_cubic_global_linear_mark xp yp bp xy eq pp p5 (pk.trans dd)
    have pl : 5≤p^(k+1) := p5.trans (Nat.le_of_dvd (Nat.pow_pos pp.pos)
      (dvd_pow_self _ (by omega : k+1≠0)))
    have rp := hr.two_le
    have result : 5≤r ∧ p^(k+1)∣f r := by
      rcases rm with ⟨_,h⟩|⟨_,h⟩
      · have := Nat.le_of_dvd (by omega : 0<r-1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
      · have := Nat.le_of_dvd (by omega : 0<r+1) h
        obtain ⟨j,hj⟩ := h
        rw [Nat.mul_assoc] at hj
        exact ⟨by omega,j,by dsimp [f]; omega⟩
    exact ⟨r,Finset.mem_filter.mpr ⟨hr.mem_primeFactors (Nat.dvd_gcd rb rl) gp.ne',result.1⟩,result.2⟩
  have all : d∣s.lcm f := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pk
    obtain _|k := k
    · simp
    obtain ⟨r,hr,rd⟩ := mark p k pp pk
    exact rd.trans (Finset.dvd_lcm hr)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  obtain ⟨r,hr,_⟩ := mark p 0 pp (by simpa using pd)
  have high (r : ℕ) (hr : r∈s) : 5≤r := (Finset.mem_filter.mp hr).2
  have pos (r : ℕ) (hr : r∈s) : 0<f r := by dsimp [f]; have := high r hr; omega
  have le := Nat.le_of_dvd (Finset.prod_pos pos) (all.trans (s.lcm_dvd_prod _))
  exact ⟨all,(Nat.mul_le_mul_left 6 le).trans (packed_linear_product s high ⟨r,hr⟩)⟩

end BealLayers.QuinticCubes

/-
The FermatTriangle namespace below is adapted from yachi/lean-playground,
LeanPlayground/PerfectCuboid/FermatTriangle.lean, commit
fa9f1abf44db835b54667120a3c545a7eb2c30e7, licensed under Apache-2.0.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/FermatTriangle.lean
Changes: use the pinned Mathlib imports and retain only the descent and the
square-area theorem needed for the power-mark application. The new application
in BealLayers follows the excerpt.
-/

namespace FermatTriangle

/-- A Pythagorean triangle with integer legs `x, y`, hypotenuse `z` and area `s²`: so
`x² + y² = z²` and `x y / 2 = s²`. Fermat's theorem says there is none. -/
def IsSqAreaTriangle (x y z s : ℤ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < s ∧ x ^ 2 + y ^ 2 = z ^ 2 ∧ x * y = 2 * s ^ 2

namespace IsSqAreaTriangle

variable {x y z s : ℤ}

theorem swap (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle y x z s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hy, hx, hs, by linear_combination h1, by linear_combination h2⟩

theorem abs_hyp (h : IsSqAreaTriangle x y z s) : IsSqAreaTriangle x y |z| s := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  exact ⟨hx, hy, hs, by rw [sq_abs]; exact h1, h2⟩

theorem hyp_pos (h : IsSqAreaTriangle x y z s) (hz : 0 ≤ z) : 0 < z := by
  obtain ⟨hx, hy, -, h1, -⟩ := h
  rcases hz.lt_or_eq with hz | rfl
  · exact hz
  · nlinarith

end IsSqAreaTriangle

/- ### Coprime factors of a square are squares -/

/-- If `a b = c²` with `a, b` coprime and `a > 0`, then `a` is the square of a positive integer. -/
theorem exists_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) : ∃ r : ℤ, 0 < r ∧ a = r ^ 2 := by
  obtain ⟨r, hr | hr⟩ := Int.sq_of_isCoprime h heq
  · refine ⟨|r|, abs_pos.mpr ?_, by rw [sq_abs, hr]⟩
    rintro rfl
    simp at hr
    omega
  · nlinarith [sq_nonneg r]

/-- If `a b = c²` with `a, b` coprime and positive, then both are squares. -/
theorem exists_sq_sq_eq_of_isCoprime {a b c : ℤ} (h : IsCoprime a b) (heq : a * b = c ^ 2)
    (ha : 0 < a) (hb : 0 < b) : ∃ r t : ℤ, 0 < r ∧ 0 < t ∧ a = r ^ 2 ∧ b = t ^ 2 := by
  obtain ⟨r, hr, hr'⟩ := exists_sq_eq_of_isCoprime h heq ha
  obtain ⟨t, ht, ht'⟩ := exists_sq_eq_of_isCoprime h.symm (by rw [mul_comm]; exact heq) hb
  exact ⟨r, t, hr, ht, hr', ht'⟩

/- ### Coprimality of `m, n, m - n, m + n` -/

theorem isCoprime_left_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u + v, -v, by linear_combination huv⟩

theorem isCoprime_left_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime m (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u - v, v, by linear_combination huv⟩

theorem isCoprime_right_sub {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m - n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v + u, u, by linear_combination huv⟩

theorem isCoprime_right_add {m n : ℤ} (h : IsCoprime m n) : IsCoprime n (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨v - u, u, by linear_combination huv⟩

/-- For coprime `m, n` of opposite parity, `m - n` and `m + n` are coprime. -/
theorem isCoprime_sub_add_of_odd {m n : ℤ} (h : IsCoprime m n) (hodd : Odd (m - n)) :
    IsCoprime (m - n) (m + n) := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hodd
  exact ⟨1 - k * (u - v), -(k * (u + v)), by linear_combination (-2 * k) * huv + hk⟩

/-- Coprime `u + v` and `u - v` force coprime `u` and `v`. -/
theorem isCoprime_of_isCoprime_add_sub {u v : ℤ} (h : IsCoprime (u + v) (u - v)) :
    IsCoprime u v := by
  obtain ⟨α, β, hαβ⟩ := h
  exact ⟨α + β, α - β, by linear_combination hαβ⟩

/- ### The descent step -/

/-- One step of Fermat's descent, for a primitive triangle whose odd leg is `x`. -/
theorem descent_of_odd {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z)
    (hc : IsCoprime x y) (hx : x % 2 = 1) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  obtain ⟨hx0, hy0, hs0, h1, h2⟩ := h
  have hpt : PythagoreanTriple x y z := by unfold PythagoreanTriple; linear_combination h1
  obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hx hz
  have hm : 0 < m := by
    rcases hm0.lt_or_eq with hm | rfl
    · exact hm
    · simp at hy0
  have hn : 0 < n := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  have hnm : n < m := by
    by_contra hnm
    rw [not_lt] at hnm
    nlinarith
  have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hmn
  have hodd : Odd (m - n) := by
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hprod : m * (n * ((m - n) * (m + n))) = s ^ 2 := by
    have : 2 * (m * (n * ((m - n) * (m + n)))) = 2 * s ^ 2 := by linear_combination h2
    exact mul_left_cancel₀ two_ne_zero this
  have hsub : 0 < m - n := by omega
  have hadd : 0 < m + n := by omega
  -- the four pairwise coprime factors are squares
  have hc1 : IsCoprime m (n * ((m - n) * (m + n))) :=
    hcop.mul_right ((isCoprime_left_sub hcop).mul_right (isCoprime_left_add hcop))
  obtain ⟨a, e, ha, -, ham, hen⟩ := exists_sq_sq_eq_of_isCoprime hc1 hprod hm (by positivity)
  have hc2 : IsCoprime n ((m - n) * (m + n)) :=
    (isCoprime_right_sub hcop).mul_right (isCoprime_right_add hcop)
  obtain ⟨b, f, hb, -, hbn, hf⟩ := exists_sq_sq_eq_of_isCoprime hc2 hen hn (by positivity)
  have hc3 : IsCoprime (m - n) (m + n) := isCoprime_sub_add_of_odd hcop hodd
  obtain ⟨d, c, hd, hc, hdmn, hcmn⟩ := exists_sq_sq_eq_of_isCoprime hc3 hf hsub hadd
  -- `c` and `d` have the same parity, so `u = (c + d)/2` and `v = (c - d)/2` are integers
  have hcd : Even (c + d) := by
    have h2m : Even (c ^ 2 + d ^ 2) := ⟨m, by linear_combination -hcmn - hdmn⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2m
    exact Int.even_add.mpr h2m
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, c = u + v := ⟨c - u, by ring⟩
  obtain rfl : d = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  -- the new triangle
  have hsq : u ^ 2 + v ^ 2 = a ^ 2 := by
    have : 2 * (u ^ 2 + v ^ 2) = 2 * a ^ 2 := by linear_combination -hcmn - hdmn + 2 * ham
    exact mul_left_cancel₀ two_ne_zero this
  have h2uv : 2 * (u * v) = b ^ 2 := by
    have : 2 * (2 * (u * v)) = 2 * b ^ 2 := by linear_combination hdmn - hcmn + 2 * hbn
    exact mul_left_cancel₀ two_ne_zero this
  have hbe : Even b := by
    rw [← Int.even_pow' two_ne_zero, ← h2uv]
    exact even_two_mul _
  obtain ⟨b', rfl⟩ := hbe
  have hb' : 0 < b' := by omega
  have huv : u * v = 2 * b' ^ 2 := by
    have : 2 * (u * v) = 2 * (2 * b' ^ 2) := by linear_combination h2uv
    exact mul_left_cancel₀ two_ne_zero this
  have hcop' : IsCoprime u v := by
    apply isCoprime_of_isCoprime_add_sub
    have := hc3.symm
    rw [hcmn, hdmn] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)
  have hlt : a < m ^ 2 + n ^ 2 := by
    have h1 : a ≤ a ^ 2 := by rw [sq]; exact le_mul_of_one_le_left ha.le (by omega)
    have h2 : m ≤ m ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hm.le (by omega)
    have h3 : 1 ≤ n ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le (by omega) (by omega)
    linarith
  exact ⟨u, v, a, b', ⟨hu0, hv, hb', hsq, huv⟩, ha, hcop', hlt⟩

/-- One step of Fermat's descent: a primitive triangle with square area and hypotenuse `z`
gives one with hypotenuse `z' < z`. -/
theorem descent {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) (hz : 0 < z) (hc : IsCoprime x y) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ 0 < z' ∧ IsCoprime x' y' ∧ z' < z := by
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
      rw [Int.isUnit_iff] at this
      omega
    · exact descent_of_odd h.swap hz hc.symm hy
  · exact descent_of_odd h hz hc hx

/-- No primitive triangle with square area: the descent cannot go on forever. -/
theorem not_isSqAreaTriangle_of_isCoprime :
    ∀ (k : ℕ) {x y z s : ℤ}, 0 < z → z ≤ k → IsSqAreaTriangle x y z s → IsCoprime x y → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y z s hz hzk h hc
    obtain ⟨x', y', z', s', h', hz', hc', hlt⟩ := descent h hz hc
    refine ih z'.toNat ?_ hz' (Int.self_le_toNat z') h' hc'
    omega

/- ### Removing a common factor -/

/-- Dividing a triangle with square area by `gcd (x, y)` gives a primitive one. -/
theorem IsSqAreaTriangle.exists_isCoprime {x y z s : ℤ} (h : IsSqAreaTriangle x y z s) :
    ∃ x' y' z' s', IsSqAreaTriangle x' y' z' s' ∧ IsCoprime x' y' := by
  obtain ⟨hx, hy, hs, h1, h2⟩ := h
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := by
    by_contra hx'
    rw [not_lt] at hx'
    nlinarith
  have hy' : 0 < y' := by
    by_contra hy'
    rw [not_lt] at hy'
    nlinarith
  -- `g ∣ z`
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -h1⟩
  have h1' : x' ^ 2 + y' ^ 2 = z' ^ 2 := by
    have : (g : ℤ) ^ 2 * (x' ^ 2 + y' ^ 2) = (g : ℤ) ^ 2 * z' ^ 2 := by linear_combination h1
    exact mul_left_cancel₀ hg2 this
  -- `g ∣ s`, in two steps: `g ∣ 2 s`, and the quotient is even
  obtain ⟨t, ht⟩ : (g : ℤ) ∣ 2 * s := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨2 * (x' * y'), by linear_combination -2 * h2⟩
  have ht2 : t ^ 2 = 2 * (x' * y') := by
    have : (g : ℤ) ^ 2 * t ^ 2 = (g : ℤ) ^ 2 * (2 * (x' * y')) := by
      linear_combination -(2 * s + g * t) * ht - 2 * h2
    exact mul_left_cancel₀ hg2 this
  have hte : Even t := by
    rw [← Int.even_pow' two_ne_zero, ht2]
    exact even_two_mul _
  obtain ⟨t', rfl⟩ := hte
  have hs' : s = g * t' := by
    have : 2 * s = 2 * (g * t') := by linear_combination ht
    exact mul_left_cancel₀ two_ne_zero this
  have hxy : x' * y' = 2 * t' ^ 2 := by
    have : 2 * (x' * y') = 2 * (2 * t' ^ 2) := by linear_combination -ht2
    exact mul_left_cancel₀ two_ne_zero this
  have ht' : 0 < t' := by
    by_contra ht'
    rw [not_lt] at ht'
    nlinarith
  exact ⟨x', y', z', t', ⟨hx', hy', ht', h1', hxy⟩, Int.isCoprime_iff_gcd_eq_one.mpr hcop⟩

/- ### Fermat's theorem -/

/-- **Fermat's right triangle theorem.** No Pythagorean triangle with integer sides has an area
that is a perfect square. -/
theorem not_isSqAreaTriangle (x y z s : ℤ) : ¬ IsSqAreaTriangle x y z s := by
  intro h
  obtain ⟨x', y', z', s', h', hc⟩ := h.exists_isCoprime
  have h'' := h'.abs_hyp
  exact not_isSqAreaTriangle_of_isCoprime |z'|.toNat (h''.hyp_pos (abs_nonneg _))
    (Int.self_le_toNat _) h'' hc

/-- The area `m n (m² − n²)` of the Pythagorean triangle `(m² − n², 2mn, m² + n²)` is never a
square. This is the form used in the fiber-by-fiber attacks on the perfect cuboid problem. -/
theorem not_isSquare_mul_mul_sq_sub_sq {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    ¬ IsSquare (m * n * (m ^ 2 - n ^ 2)) := by
  rintro ⟨s, hs⟩
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
  have hlt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm two_ne_zero
  apply not_isSqAreaTriangle ((m : ℤ) ^ 2 - n ^ 2) (2 * m * n) (m ^ 2 + n ^ 2) s
  have hs' : (m : ℤ) * n * (m ^ 2 - n ^ 2) = s * s := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub hle]
    exact_mod_cast hs
  have hm0 : (0 : ℤ) < m := by exact_mod_cast hn.trans hnm
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hsub : (0 : ℤ) < m ^ 2 - n ^ 2 := by
    have : (n : ℤ) ^ 2 < m ^ 2 := by exact_mod_cast hlt
    linarith
  have hs0 : (0 : ℤ) < s := by
    have : (0 : ℤ) < m * n * (m ^ 2 - n ^ 2) := mul_pos (mul_pos hm0 hn0) hsub
    rw [hs'] at this
    nlinarith
  exact ⟨hsub, mul_pos (mul_pos two_pos hm0) hn0, hs0, by ring, by linear_combination 2 * hs'⟩

end FermatTriangle

/- The following excerpt of Genocchi.lean and the definition from CongruentNumber.lean
are adapted from yachi/lean-playground, commit fa9f1abf44db835b54667120a3c545a7eb2c30e7,
under Apache-2.0. Only the part required for the noncongruence of 3 is included.
https://github.com/yachi/lean-playground/blob/fa9f1abf44db835b54667120a3c545a7eb2c30e7/LeanPlayground/PerfectCuboid/Genocchi.lean
-/

namespace PerfectCuboid.CongruentRank
def IsCongruent (N : ℚ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * N
end PerfectCuboid.CongruentRank

namespace FermatTriangle

/- ### Splitting `p w²` among coprime factors -/

/-- If `a b = p w²` with `a, b` coprime and positive and `p > 0` prime, then one of `a, b` is
`p` times a square and the other is a square. -/
theorem sq_split {p a b w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hab : IsCoprime a b) (ha : 0 < a)
    (hb : 0 < b) (h : a * b = p * w ^ 2) :
    (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = p * A ^ 2 ∧ b = B ^ 2) ∨
      (∃ A B : ℤ, 0 < A ∧ 0 < B ∧ a = A ^ 2 ∧ b = p * B ^ 2) := by
  rcases hp.dvd_or_dvd (⟨w ^ 2, h⟩ : p ∣ a * b) with ⟨a', rfl⟩ | ⟨b', rfl⟩
  · have ha' : 0 < a' := pos_of_mul_pos_right ha hp0.le
    have h' : a' * b = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_left_right) h' ha' hb
    exact Or.inl ⟨A, B, hA, hB, rfl, rfl⟩
  · have hb' : 0 < b' := pos_of_mul_pos_right hb hp0.le
    have h' : a * b' = w ^ 2 := mul_left_cancel₀ hp0.ne' (by linear_combination h)
    obtain ⟨A, B, hA, hB, rfl, rfl⟩ :=
      exists_sq_sq_eq_of_isCoprime (hab.of_mul_right_right) h' ha hb'
    exact Or.inr ⟨A, B, hA, hB, rfl, rfl⟩

/-- Four pairwise coprime positive factors with product `p w²`: `p` divides exactly one of them,
that one is `p` times a square, and the other three are squares. -/
theorem four_factor {p F₁ F₂ F₃ F₄ w : ℤ} (hp : Prime p) (hp0 : 0 < p)
    (h12 : IsCoprime F₁ F₂) (h13 : IsCoprime F₁ F₃) (h14 : IsCoprime F₁ F₄)
    (h23 : IsCoprime F₂ F₃) (h24 : IsCoprime F₂ F₄) (h34 : IsCoprime F₃ F₄)
    (h1 : 0 < F₁) (h2 : 0 < F₂) (h3 : 0 < F₃) (h4 : 0 < F₄)
    (h : F₁ * F₂ * F₃ * F₄ = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((F₁ = p * A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = p * B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = p * C ^ 2 ∧ F₄ = D ^ 2) ∨
        (F₁ = A ^ 2 ∧ F₂ = B ^ 2 ∧ F₃ = C ^ 2 ∧ F₄ = p * D ^ 2)) := by
  have hc1 : IsCoprime F₁ (F₂ * (F₃ * F₄)) := h12.mul_right (h13.mul_right h14)
  have hc2 : IsCoprime F₂ (F₃ * F₄) := h23.mul_right h24
  rcases sq_split hp hp0 hc1 h1 (by positivity)
      (by rw [← h]; ring : F₁ * (F₂ * (F₃ * F₄)) = p * w ^ 2) with
    ⟨A, R, hA, -, rfl, hR⟩ | ⟨A, R, hA, -, rfl, hR⟩
  · -- `p ∣ F₁`: the rest is a square
    obtain ⟨B, S, hB, -, rfl, hS⟩ :=
      exists_sq_sq_eq_of_isCoprime hc2 hR h2 (by positivity)
    obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
    exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · rcases sq_split hp hp0 hc2 h2 (by positivity) hR with
      ⟨B, S, hB, -, rfl, hS⟩ | ⟨B, S, hB, -, rfl, hS⟩
    · obtain ⟨C, D, hC, hD, rfl, rfl⟩ := exists_sq_sq_eq_of_isCoprime h34 hS h3 h4
      exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · rcases sq_split hp hp0 h34 h3 h4 hS with
        ⟨C, D, hC, hD, rfl, rfl⟩ | ⟨C, D, hC, hD, rfl, rfl⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
      · exact ⟨A, B, C, D, hA, hB, hC, hD, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩))⟩

/- ### Non-squares modulo `p` -/

/-- If `c` is not a square mod `p` and `p ∣ x² − c y²`, then `p` divides `x` and `y`. -/
theorem dvd_of_dvd_sq_sub_mul_sq {p : ℕ} [Fact p.Prime] {c x y : ℤ}
    (hc : ¬ IsSquare (c : ZMod p)) (h : (p : ℤ) ∣ x ^ 2 - c * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hy : (p : ℤ) ∣ y := by
    by_contra hy
    have hy0 : (y : ZMod p) ≠ 0 := by
      rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : ((x ^ 2 - c * y ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at h0
    apply hc
    refine ⟨(x : ZMod p) / y, ?_⟩
    field_simp
    linear_combination -h0
  refine ⟨hpr.dvd_of_dvd_pow (n := 2) ?_, hy⟩
  obtain ⟨k, hk⟩ := hy
  obtain ⟨l, hl⟩ := h
  exact ⟨l + c * p * k ^ 2, by rw [hk] at hl; linear_combination hl⟩

/- ### Triangles and the parameters `r, s` -/

/-- A primitive right triangle `(u, v, A)` is `(r² − s², 2rs, r² + s²)` up to order: so
`u v = 2 r s (r − s)(r + s)` and `A = r² + s²`, with `r > s > 0` coprime of opposite parity. -/
theorem exists_rs {u v A : ℤ} (hu : 0 < u) (hv : 0 < v) (hA : 0 < A) (h : u ^ 2 + v ^ 2 = A ^ 2)
    (hc : IsCoprime u v) :
    ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
  -- the case of an odd first leg
  have key : ∀ {u v : ℤ}, 0 < u → 0 < v → u ^ 2 + v ^ 2 = A ^ 2 → IsCoprime u v → u % 2 = 1 →
      ∃ r s : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
        u * v = 2 * (r * s * (r - s) * (r + s)) ∧ A = r ^ 2 + s ^ 2 := by
    intro u v hu hv h hc hodd
    have hpt : PythagoreanTriple u v A := by unfold PythagoreanTriple; linear_combination h
    obtain ⟨m, n, rfl, rfl, rfl, hmn, hpar, hm0⟩ :=
      hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc) hodd hA
    have hm : 0 < m := by
      rcases hm0.lt_or_eq with hm | rfl
      · exact hm
      · simp at hv
    have hn : 0 < n := by
      by_contra hn
      rw [not_lt] at hn
      nlinarith
    have hnm : n < m := by
      by_contra hnm
      rw [not_lt] at hnm
      nlinarith
    refine ⟨m, n, hn, hnm, Int.isCoprime_iff_gcd_eq_one.mpr hmn, ?_, by ring, rfl⟩
    rw [Int.odd_iff]
    rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rcases Int.emod_two_eq_zero_or_one u with hu2 | hu2
  · rcases Int.emod_two_eq_zero_or_one v with hv2 | hv2
    · exfalso
      have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hu2) (Int.dvd_of_emod_eq_zero hv2)
      rw [Int.isUnit_iff] at this
      omega
    · obtain ⟨r, s, h1, h2, h3, h4, h5, h6⟩ :=
        key hv hu (by linear_combination h) hc.symm hv2
      exact ⟨r, s, h1, h2, h3, h4, by rw [mul_comm]; exact h5, h6⟩
  · exact key hu hv h hc hu2

/-- Fermat's halving step. If `r = A²`, `r − s = C²` and `r + s = D²` are coprime squares, then
`u = (D + C)/2` and `v = (D − C)/2` form a primitive triangle with hypotenuse `A` and
`2 u v = s`. -/
theorem exists_half {r s A C D : ℤ} (hC : 0 < C) (hD : 0 < D) (hs : 0 < s) (hr : r = A ^ 2)
    (h3 : r - s = C ^ 2) (h4 : r + s = D ^ 2) (hcop : IsCoprime (r - s) (r + s)) :
    ∃ u v : ℤ, 0 < u ∧ 0 < v ∧ u ^ 2 + v ^ 2 = A ^ 2 ∧ 2 * (u * v) = s ∧ IsCoprime u v := by
  have hcd : Even (C + D) := by
    have h2 : Even (C ^ 2 + D ^ 2) := ⟨r, by linear_combination -h3 - h4⟩
    rw [Int.even_add, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero] at h2
    exact Int.even_add.mpr h2
  obtain ⟨u, hu⟩ := hcd
  obtain ⟨v, rfl⟩ : ∃ v, D = u + v := ⟨D - u, by ring⟩
  obtain rfl : C = u - v := by omega
  have hv : 0 < v := by nlinarith
  have hu0 : 0 < u := by omega
  refine ⟨u, v, hu0, hv, ?_, ?_, ?_⟩
  · have : 2 * (u ^ 2 + v ^ 2) = 2 * A ^ 2 := by linear_combination -h3 - h4 + 2 * hr
    exact mul_left_cancel₀ two_ne_zero this
  · have : 2 * (2 * (u * v)) = 2 * s := by linear_combination h3 - h4
    exact mul_left_cancel₀ two_ne_zero this
  · apply isCoprime_of_isCoprime_add_sub
    have := hcop.symm
    rw [h3, h4] at this
    exact (this.of_isCoprime_of_dvd_left (dvd_pow_self _ two_ne_zero)).of_isCoprime_of_dvd_right
      (dvd_pow_self _ two_ne_zero)

/-- The four factors `r, s, r − s, r + s` are pairwise coprime and positive. -/
theorem four_factor_rs {p r s w : ℤ} (hp : Prime p) (hp0 : 0 < p) (hs : 0 < s) (hsr : s < r)
    (hc : IsCoprime r s) (hodd : Odd (r - s)) (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ A B C D : ℤ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      ((r = p * A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = p * B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = p * C ^ 2 ∧ r + s = D ^ 2) ∨
        (r = A ^ 2 ∧ s = B ^ 2 ∧ r - s = C ^ 2 ∧ r + s = p * D ^ 2)) :=
  four_factor hp hp0 hc (isCoprime_left_sub hc) (isCoprime_left_add hc) (isCoprime_right_sub hc)
    (isCoprime_right_add hc) (isCoprime_sub_add_of_odd hc hodd) (by omega) hs (by omega)
    (by omega) h

/- ### The descent for `p ≡ 3 (mod 8)` -/

/-- **Genocchi's descent step for `p ≡ 3 (mod 8)`.** If `r s (r − s)(r + s) = p w²`, then the
same holds for a smaller `r`. Of the four places for `p`, three die modulo `p` and the fourth is
Fermat's halving step. -/
theorem descent_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ} (hs : 0 < s)
    (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn1 : ¬ IsSquare (((-1 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_one, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor_rs hP hP0 hs hsr hc hodd h
  rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · -- `r = p A²`: `C² + D² = 2 p A²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨-, k, hk⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨2 * A ^ 2, by linear_combination -h3 - h4 + 2 * h1⟩ : (p : ℤ) ∣ C ^ 2 - -1 * D ^ 2)
    exact hcop ⟨⟨A ^ 2, h1⟩, ⟨p * k ^ 2 - A ^ 2, by linear_combination h4 - h1 + (D + p * k) * hk⟩⟩
  · -- `s = p B²`: Fermat's halving step
    obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ :=
      exists_half hC hD hs h1 h3 h4 (isCoprime_sub_add_of_odd hc hodd)
    obtain ⟨r', s', hs', hsr', hc', hodd', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
    -- `p B² = 2 u v` is even, so `B` is even
    have hBe : Even B := by
      have : Even ((p : ℤ) * B ^ 2) := ⟨u * v, by linear_combination -h2 - h2uv⟩
      rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
      refine this.resolve_left fun hpe ↦ ?_
      have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
      omega
    obtain ⟨B', rfl⟩ := hBe
    refine ⟨r', s', B', hs', hsr', hc', hodd', ?_, ?_⟩
    · have : 4 * (r' * s' * (r' - s') * (r' + s')) = 4 * (p * B' ^ 2) := by
        linear_combination -2 * hprod + h2uv + h2
      exact mul_left_cancel₀ four_ne_zero this
    · have h1 : A ≤ A ^ 2 := by nlinarith
      nlinarith
  · -- `r − s = p C²`: `D² + p C² = 2 A²`, and `2` is not a square mod `p`
    exfalso
    obtain ⟨hD', hA'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
      (⟨-C ^ 2, by linear_combination -h4 - h3 + 2 * h1⟩ : (p : ℤ) ∣ D ^ 2 - 2 * A ^ 2)
    have hr : (p : ℤ) ∣ r := h1 ▸ dvd_pow hA' two_ne_zero
    have hrs : (p : ℤ) ∣ r + s := h4 ▸ dvd_pow hD' two_ne_zero
    exact hcop ⟨hr, by simpa using dvd_sub hrs hr⟩
  · -- `r + s = p D²`: `A² + B² = p D²`, and `−1` is not a square mod `p`
    exfalso
    obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn1
      (⟨D ^ 2, by linear_combination -h1 - h2 + h4⟩ : (p : ℤ) ∣ A ^ 2 - -1 * B ^ 2)
    exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, h2 ▸ dvd_pow hB' two_ne_zero⟩

/- ### The descent for `2p`, `p ≡ 5 (mod 8)` -/

/-- The square of an odd integer is `1` modulo `8`. -/
theorem sq_emod_eight_of_odd {X : ℤ} (h : Odd X) : X ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
  have : (2 * k + 1) ^ 2 = 8 * j + 1 := by linear_combination 4 * hj
  omega

/-- A square is `0` or `1` modulo `4`. -/
theorem sq_emod_four (X : ℤ) : X ^ 2 % 4 = 0 ∨ X ^ 2 % 4 = 1 := by
  rcases Int.even_or_odd X with ⟨k, rfl⟩ | h
  · left
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · have := sq_emod_eight_of_odd h
    omega

/-- An odd number of the form `X²` or `p X²`, `p ≡ 5 (mod 8)`, is `1` modulo `4`. -/
theorem emod_four_of_odd {p Y X : ℤ} (hp : p % 8 = 5) (hY : Odd Y) (h : Y = X ^ 2 ∨ Y = p * X ^ 2) :
    Y % 4 = 1 := by
  have hX : Odd X := by
    rcases h with rfl | rfl
    · exact (Int.odd_pow' two_ne_zero).mp hY
    · exact (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp hY).2
  have hX2 := sq_emod_eight_of_odd hX
  rcases h with rfl | rfl
  · omega
  · have : p * X ^ 2 % 8 = 5 := by rw [Int.mul_emod, hp, hX2]; rfl
    omega

/-- **Genocchi's descent step for `2p`, `p ≡ 5 (mod 8)`.** If `r s (r − s)(r + s) = 2p w²`,
then the same holds for a smaller `r`. The even one of `r, s` must be `s` (modulo `4`); then of
the four places for `p`, one dies modulo `8`, two die modulo `p` (`2` and `−2` are not squares)
and the last is Fermat's halving step. -/
theorem descent_two_mul_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = 2 * p * w ^ 2) :
    ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
      r' * s' * (r' - s') * (r' + s') = 2 * p * w' ^ 2 ∧ r' < r := by
  have := Fact.mk hp
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP8 : (p : ℤ) % 8 = 5 := by exact_mod_cast h8
  have hcop : ¬ ((p : ℤ) ∣ r ∧ (p : ℤ) ∣ s) := fun ⟨h1, h2⟩ ↦
    hP.not_isUnit (hc.isUnit_of_dvd' h1 h2)
  have hn2 : ¬ IsSquare (((2 : ℤ)) : ZMod p) := by
    rw [Int.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have hn2' : ¬ IsSquare (((-2 : ℤ)) : ZMod p) := by
    rw [Int.cast_neg, Int.cast_ofNat, ZMod.exists_sq_eq_neg_two_iff (by omega)]
    omega
  have hsub := isCoprime_sub_add_of_odd hc hodd
  have hodd' : Odd (r + s) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + s, by linear_combination hk⟩
  rcases Int.even_or_odd s with ⟨s₁, hs₁⟩ | hso
  · -- `s = 2 s₁`
    have hs₁0 : 0 < s₁ := by omega
    have hdvd : s₁ ∣ s := ⟨2, by rw [hs₁]; ring⟩
    have h' : r * s₁ * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r * s₁ * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hs₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, hA, hB, hC, hD, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_right hdvd) (isCoprime_left_sub hc) (isCoprime_left_add hc)
      ((isCoprime_right_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_right_add hc).of_isCoprime_of_dvd_left hdvd)
      hsub (by omega) hs₁0 (by omega) (by omega) h'
    rcases H with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · -- `r = p A²`: modulo `8`, `r ≡ 1` but `p A² ≡ 5`
      exfalso
      have hC8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h3 ▸ hodd))
      have hD8 := sq_emod_eight_of_odd ((Int.odd_pow' two_ne_zero).mp (h4 ▸ hodd'))
      have hro : Odd r := by
        rw [Int.odd_iff]
        obtain ⟨k, hk⟩ := hodd
        omega
      have hA8 : (p : ℤ) * A ^ 2 % 8 = 5 := by
        have hAo : Odd A := (Int.odd_pow' two_ne_zero).mp (Int.odd_mul.mp (h1 ▸ hro)).2
        rw [Int.mul_emod, hP8, sq_emod_eight_of_odd hAo]; rfl
      have hB4 := sq_emod_four B
      generalize C ^ 2 = c at *
      generalize D ^ 2 = d at *
      generalize B ^ 2 = b at *
      generalize (p : ℤ) * A ^ 2 = a at *
      omega
    · -- `s = 2 p B²`: Fermat's halving step
      obtain ⟨u, v, hu, hv, huv, h2uv, hcuv⟩ := exists_half hC hD hs h1 h3 h4 hsub
      obtain ⟨r', s', hs', hsr', hc', hodd'', hprod, hA'⟩ := exists_rs hu hv hA huv hcuv
      have huv' : u * v = p * B ^ 2 := by
        have : 2 * (u * v) = 2 * (p * B ^ 2) := by linear_combination h2uv + hs₁ + 2 * h2
        exact mul_left_cancel₀ two_ne_zero this
      -- `p B² = u v` is even, so `B` is even
      have hBe : Even B := by
        have : Even ((p : ℤ) * B ^ 2) :=
          ⟨r' * s' * (r' - s') * (r' + s'), by linear_combination -huv' + hprod⟩
        rw [Int.even_mul, Int.even_pow' two_ne_zero] at this
        refine this.resolve_left fun hpe ↦ ?_
        have : (p : ℤ) % 2 = 0 := Int.even_iff.mp hpe
        omega
      obtain ⟨B', rfl⟩ := hBe
      refine ⟨r', s', B', hs', hsr', hc', hodd'', ?_, ?_⟩
      · have : 2 * (r' * s' * (r' - s') * (r' + s')) = 2 * (2 * p * B' ^ 2) := by
          linear_combination -hprod + huv'
        exact mul_left_cancel₀ two_ne_zero this
      · have h1 : A ≤ A ^ 2 := by nlinarith
        nlinarith
    · -- `r − s = p C²`: `A² − 2 B² = p C²`, and `2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2
        (⟨C ^ 2, by linear_combination -h1 + h3 + hs₁ + 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - 2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
    · -- `r + s = p D²`: `A² + 2 B² = p D²`, and `−2` is not a square mod `p`
      exfalso
      obtain ⟨hA', hB'⟩ := dvd_of_dvd_sq_sub_mul_sq hn2'
        (⟨D ^ 2, by linear_combination -h1 + h4 - hs₁ - 2 * h2⟩ : (p : ℤ) ∣ A ^ 2 - -2 * B ^ 2)
      exact hcop ⟨h1 ▸ dvd_pow hA' two_ne_zero, by
        rw [hs₁, h2]; exact dvd_add (dvd_pow hB' two_ne_zero) (dvd_pow hB' two_ne_zero)⟩
  · -- `s` odd, so `r = 2 r₁`; but `r ± s ≡ 1 (mod 4)` forces `r` odd
    exfalso
    obtain ⟨r₁, hr₁⟩ : Even r := by
      rw [Int.even_iff]
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨j, hj⟩ := hso
      omega
    have hdvd : r₁ ∣ r := ⟨2, by rw [hr₁]; ring⟩
    have h' : r₁ * s * (r - s) * (r + s) = p * w ^ 2 := by
      have : 2 * (r₁ * s * (r - s) * (r + s)) = 2 * (p * w ^ 2) := by
        rw [hr₁] at h ⊢; linear_combination h
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨A, B, C, D, -, -, -, -, H⟩ := four_factor hP hP0
      (hc.of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_sub hc).of_isCoprime_of_dvd_left hdvd)
      ((isCoprime_left_add hc).of_isCoprime_of_dvd_left hdvd)
      (isCoprime_right_sub hc) (isCoprime_right_add hc) hsub (by omega) hs (by omega) (by omega) h'
    have key : (r - s = C ^ 2 ∨ r - s = p * C ^ 2) → (r + s = D ^ 2 ∨ r + s = p * D ^ 2) →
        False := fun h3 h4 ↦ by
      have := emod_four_of_odd hP8 hodd h3
      have := emod_four_of_odd hP8 hodd' h4
      omega
    rcases H with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    exacts [key (.inl h3) (.inl h4), key (.inl h3) (.inl h4), key (.inr h3) (.inl h4),
      key (.inl h3) (.inr h4)]

/- ### Infinite descent -/

/-- If every solution of `r s (r − s)(r + s) = m w²` gives one with a smaller `r`, there is none. -/
theorem ne_mul_sq_of_descent {m : ℤ}
    (step : ∀ {r s w : ℤ}, 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) = m * w ^ 2 →
      ∃ r' s' w' : ℤ, 0 < s' ∧ s' < r' ∧ IsCoprime r' s' ∧ Odd (r' - s') ∧
        r' * s' * (r' - s') * (r' + s') = m * w' ^ 2 ∧ r' < r)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ m * w ^ 2 := by
  suffices ∀ k : ℕ, ∀ {r s w : ℤ}, r ≤ k → 0 < s → s < r → IsCoprime r s → Odd (r - s) →
      r * s * (r - s) * (r + s) ≠ m * w ^ 2 from
    this r.toNat (Int.self_le_toNat r) hs hsr hc hodd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r s w hrk hs hsr hc hodd h
    obtain ⟨r', s', w', hs', hsr', hc', hodd', h', hlt⟩ := step hs hsr hc hodd h
    exact ih r'.toNat (by omega) (Int.self_le_toNat r') hs' hsr' hc' hodd' h'

/- ### From rational triangles to `r, s` -/

/-- If `R g² = m D²` with `m` squarefree and `g ≠ 0`, then `R = m w²`. -/
theorem eq_mul_sq_of_squarefree {m R g D : ℤ} (hm : Squarefree m) (hg : g ≠ 0)
    (h : R * g ^ 2 = m * D ^ 2) : ∃ w : ℤ, R = m * w ^ 2 := by
  obtain ⟨k, g₁, D₁, hk, hcop, rfl, rfl⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left D hg)
  have hk2 : ((k : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hk.ne')
  have h' : R * g₁ ^ 2 = m * D₁ ^ 2 :=
    mul_right_cancel₀ hk2 (by linear_combination h)
  have hdvd : g₁ ^ 2 ∣ m * D₁ ^ 2 := ⟨R, by linear_combination -h'⟩
  have hg₁ : g₁ * g₁ ∣ m := by
    rw [← sq]
    exact ((Int.isCoprime_iff_gcd_eq_one.mpr hcop).pow).dvd_of_dvd_mul_right hdvd
  rcases Int.isUnit_iff.mp (hm g₁ hg₁) with rfl | rfl <;>
    exact ⟨D₁, by linear_combination h'⟩

/-- A rational right triangle of squarefree area `m` gives coprime `r > s > 0` of opposite parity
with `r s (r − s)(r + s) = m w²`. -/
theorem exists_rs_of_isCongruent {m : ℕ} (hm : Squarefree m)
    (h : PerfectCuboid.CongruentRank.IsCongruent (m : ℚ)) :
    ∃ r s w : ℤ, 0 < s ∧ s < r ∧ IsCoprime r s ∧ Odd (r - s) ∧
      r * s * (r - s) * (r + s) = m * w ^ 2 := by
  obtain ⟨x, y, z, hx, hy, h1, h2⟩ := h
  -- clear denominators
  set D : ℤ := x.den * y.den * z.den with hD
  have hDq : (D : ℚ) = x.den * y.den * z.den := by simp [hD]
  have hD0 : (0 : ℚ) < D := by rw [hDq]; positivity
  have hX : (x.num : ℚ) * y.den * z.den = x * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hY : (y.num : ℚ) * x.den * z.den = y * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  have hZ : (z.num : ℚ) * x.den * y.den = z * D := by
    rw [hDq, ← Rat.mul_den_eq_num]; ring
  set X : ℤ := x.num * y.den * z.den
  set Y : ℤ := y.num * x.den * z.den
  set Z : ℤ := z.num * x.den * y.den
  have hX0 : 0 < X := by
    have : (0 : ℚ) < X := by push_cast [X]; rw [hX]; positivity
    exact_mod_cast this
  have hY0 : 0 < Y := by
    have : (0 : ℚ) < Y := by push_cast [Y]; rw [hY]; positivity
    exact_mod_cast this
  have hXYZ : X ^ 2 + Y ^ 2 = Z ^ 2 := by
    have : (X : ℚ) ^ 2 + (Y : ℚ) ^ 2 = (Z : ℚ) ^ 2 := by
      push_cast [X, Y, Z]; rw [hX, hY, hZ]; linear_combination (D : ℚ) ^ 2 * h1
    exact_mod_cast this
  have hXY : X * Y = 2 * m * D ^ 2 := by
    have : (X : ℚ) * Y = 2 * m * (D : ℚ) ^ 2 := by
      push_cast [X, Y]; rw [hX, hY]; linear_combination (D : ℚ) ^ 2 * h2
    exact_mod_cast this
  clear_value X Y Z D
  -- divide by `g = gcd (X, Y)`
  obtain ⟨g, x', y', hg0, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left Y hX0.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 hg.ne'
  have hx' : 0 < x' := pos_of_mul_pos_left hX0 hg.le
  have hy' : 0 < y' := pos_of_mul_pos_left hY0 hg.le
  obtain ⟨z', rfl⟩ : (g : ℤ) ∣ Z := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 2 + y' ^ 2, by linear_combination -hXYZ⟩
  have h1' : x' ^ 2 + y' ^ 2 = |z'| ^ 2 := by
    rw [sq_abs]
    exact mul_right_cancel₀ hg2 (by linear_combination hXYZ)
  have hz' : 0 < |z'| := by
    rcases (abs_nonneg z').lt_or_eq with h | h
    · exact h
    · rw [← h] at h1'; nlinarith
  obtain ⟨r, s, hs, hsr, hc, hodd, hprod, -⟩ :=
    exists_rs hx' hy' hz' h1' (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  obtain ⟨w, hw⟩ := eq_mul_sq_of_squarefree (Int.squarefree_natCast.mpr hm) hg.ne'
    (R := r * s * (r - s) * (r + s)) (D := D)
    (mul_left_cancel₀ two_ne_zero (by linear_combination -(g : ℤ) ^ 2 * hprod + hXY))
  exact ⟨r, s, w, hs, hsr, hc, hodd, hw⟩

/- ### Genocchi's theorems -/

/-- `r s (r − s)(r + s) ≠ p w²` for a prime `p ≡ 3 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_prime_mul_sq_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) {r s w : ℤ}
    (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_three_mod_eight hp h8) hs hsr hc hodd

/-- `r s (r − s)(r + s) ≠ 2p w²` for a prime `p ≡ 5 (mod 8)` and coprime `r > s > 0` of opposite
parity. -/
theorem ne_two_mul_prime_mul_sq_five_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5)
    {r s w : ℤ} (hs : 0 < s) (hsr : s < r) (hc : IsCoprime r s) (hodd : Odd (r - s)) :
    r * s * (r - s) * (r + s) ≠ 2 * p * w ^ 2 :=
  ne_mul_sq_of_descent (descent_two_mul_five_mod_eight hp h8) hs hsr hc hodd

/-- **Genocchi (1855).** A prime `p ≡ 3 (mod 8)` is not a congruent number. -/
theorem not_isCongruent_prime_three_mod_eight {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ¬ PerfectCuboid.CongruentRank.IsCongruent (p : ℚ) := fun h ↦ by
  obtain ⟨r, s, w, hs, hsr, hc, hodd, h⟩ := exists_rs_of_isCongruent hp.prime.squarefree h
  exact ne_prime_mul_sq_three_mod_eight hp h8 hs hsr hc hodd h


end FermatTriangle

namespace BealLayers

/-- Genocchi's noncongruence of 3 excludes a fourth-power gap whenever
its squarefree part is exactly 3. All three roots are positive. -/
theorem no_three_square_between_quartics {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : x^4 ≠ y^4+3*z^2 := by
  intro h
  have eqn : (x:ℚ)^4=(y:ℚ)^4+3*(z:ℚ)^2 := by exact_mod_cast h
  have gap : 0 < (x:ℚ)^4-(y:ℚ)^4 := by nlinarith [sq_pos_of_pos (by positivity : 0 < (z:ℚ))]
  let D : ℚ := (x:ℚ)*y*z
  have hd : 0 < D := by dsimp [D]; positivity
  apply FermatTriangle.not_isCongruent_prime_three_mod_eight (p:=3) (by decide) (by decide)
  refine ⟨((x:ℚ)^4-y^4)/D, (2*(x:ℚ)^2*y^2)/D, ((x:ℚ)^4+y^4)/D,
    div_pos gap hd, div_pos (by positivity) hd, ?_, ?_⟩
  · field_simp
    ring
  · change ((x:ℚ)^4-y^4)/D * (2*(x:ℚ)^2*y^2/D) = 2*3
    rw [show (x:ℚ)^4-y^4=3*(z:ℚ)^2 by linarith]
    dsimp [D]
    field_simp

/-- Eliminate the C1 split in which the factors 4 and 243 remain on
the same side. -/
theorem no_united_972_branch {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : 0 < s) : n^8 ≠ s^4 + 972*m^8 := by
  intro h
  apply no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4) (by positivity) hs (by positivity)
  linear_combination h

end BealLayers


/- A quartic descent for the positive mixed signature A³+B⁴=C³.
The fourth-power condition forces two explicit factorizations at the only
possible common prime, 3. -/

namespace BealLayers

private theorem shared_cubic_gap_prime {a s q : ℕ} (hcop : a.Coprime s)
    (hq : q.Prime) (hs : q ∣ s) (hf : q ∣ 3*a^2+3*a*s+s^2) : q = 3 := by
  have rem : q ∣ 3*a*s + s^2 := dvd_add (dvd_mul_of_dvd_right hs _) (dvd_pow hs (by decide))
  have hd := (Nat.dvd_add_left rem).mp (by simpa only [add_assoc] using hf)
  rcases hq.dvd_mul.mp hd with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q, hq, hq.dvd_of_dvd_pow h, hs⟩) hcop)

private theorem fourth_roots_of_product {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

/-- The two quartic factorizations, with exactly one 3 in the quadratic
factor in the ramified branch. The signs in the difference of cubes make
the statement apply directly to a mixed (3,4,3) Beal signature. -/
theorem cube_gap_quartic_descent {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
      ((¬ 3 ∣ c-a ∧ c-a = u^4 ∧ c^2+c*a+a^2 = v^4 ∧ b=u*v) ∨
       (3 ∣ c-a ∧ c-a = 27*u^4 ∧ c^2+c*a+a^2 = 3*v^4 ∧ b=3*u*v ∧ ¬ 3 ∣ v)) := by
  have hac : a < c := by
    by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    have pos := Nat.pow_pos hb (n := 4)
    omega
  let s := c-a
  have hs : 0 < s := Nat.sub_pos_of_lt hac
  have cform : c = a+s := by dsimp [s]; omega
  let F := 3*a^2+3*a*s+s^2
  have hf : F = c^2+c*a+a^2 := by rw [cform]; dsimp [F]; ring
  have fac : s*F=b^4 := by
    dsimp [F]
    rw [cform] at eqn
    nlinarith
  have hcop' : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,cform ▸ dvd_add hqa hqs⟩) hcop
  by_cases h3 : 3 ∣ s
  · obtain ⟨k,hk⟩ := h3
    have h3 : 3 ∣ s := ⟨k,hk⟩
    let G := a^2+3*a*k+3*k^2
    have hg : F=3*G := by dsimp [F,G]; rw [hk]; ring
    have h3a : ¬ 3 ∣ a := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h h3) hcop'
    have h3g : ¬ 3 ∣ G := by
      intro h
      have rem : 3 ∣ 3*a*k+3*k^2 := by use a*k+k^2; ring
      have hd := (Nat.dvd_add_left rem).mp (by simpa [G, add_assoc] using h)
      exact h3a ((by decide : Nat.Prime 3).dvd_of_dvd_pow hd)
    have cg : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply h3g
      have eq : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hd | hd
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd
        · have hqF : q ∣ F := hg ▸ dvd_mul_of_dvd_right hqg 3
          exact shared_cubic_gap_prime hcop' hq hd hqF
      exact eq ▸ hqg
    have fac' : (3*s)*G=b^4 := by rw [← fac,hg]; ring
    obtain ⟨U,v,hs4,hv,hb'⟩ := fourth_roots_of_product cg fac'
    have h3U : 3 ∣ U := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hs4 ▸ dvd_mul_right 3 s)
    obtain ⟨u,hu⟩ := h3U
    have hs' : s=27*u^4 := by rw [hu] at hs4; nlinarith
    have hF' : F = 3*v^4 := hg.trans (congrArg (fun z => 3*z) hv)
    have cop : u.Coprime v := by
      by_contra h
      obtain ⟨q,hq,hqu,hqv⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hqU : q ∣ U := hu ▸ dvd_mul_of_dvd_right hqu 3
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq, hs4 ▸ dvd_pow hqU (by decide),
        hv ▸ dvd_pow hqv (by decide)⟩) cg
    have hb'' : b=3*u*v := by rw [hb',hu]
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inr ⟨h3,hs',hf.symm.trans hF',hb'',
      fun h => h3g (hv ▸ dvd_pow h (by decide))⟩⟩
  · have cg : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared_cubic_gap_prime hcop' hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hb'⟩ := fourth_roots_of_product cg fac
    have cop : u.Coprime v := by
      rw [hu,hv] at cg
      simpa only [Nat.coprime_pow_left_iff (by decide : 0 < 4),
        Nat.coprime_pow_right_iff (by decide : 0 < 4)] using cg
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨u,v,pos.1,pos.2,cop,Or.inl ⟨h3,hu,hf.symm.trans hv,hb'⟩⟩

private theorem no_even_unramified_quartic_cover {k v t : ℕ} (ht : 0 < t)
    (hcop : k.Coprime v) (hvo : Odd v) (hk3 : ¬ 3 ∣ k) :
    v^4 ≠ (8*k^4)^2 + 3*t^2 := by
  intro eqn
  let M := 8*k^4
  have lt : M < v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    dsimp [M] at h
    nlinarith
  let f := v^2-M
  let g := v^2+M
  have sub : f+M=v^2 := Nat.sub_add_cancel lt.le
  have sum : f+g=2*v^2 := by dsimp [g]; omega
  have diff : f+2*M=g := by dsimp [g]; omega
  have prod : f*g=3*t^2 := by
    change f*(v^2+M)=_
    change v^4=M^2+3*t^2 at eqn
    nlinarith [congrArg (fun x : ℕ => x*(v^2+M)) sub]
  have copfg : f.Coprime g := by
    by_contra h
    obtain ⟨q,hq,hf,hg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have dsum : q ∣ 2*v^2 := sum ▸ dvd_add hf hg
    have ddiff : q ∣ 2*M := (Nat.dvd_add_iff_right hf).mpr (diff ▸ hg)
    by_cases q2 : q ∣ 2
    · have qeq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp q2
      subst q
      have em : 2 ∣ M := ⟨4*k^4, by dsimp [M]; ring⟩
      exact (hvo.pow (n := 2)).not_two_dvd_nat ((Nat.dvd_add_left em).mp hg)
    · have hqv := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp dsum).resolve_left q2)
      have hqm : q ∣ M := (hq.dvd_mul.mp ddiff).resolve_left q2
      have hq8 : ¬ q ∣ 8 := fun h => q2 (hq.dvd_of_dvd_pow (n := 3) h)
      have hqk := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hqm).resolve_left hq8)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqk,hqv⟩) hcop
  have kunit : (k : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff k 3).mp hk3
  have sq_unit : ∀ w : ZMod 3, w ≠ 0 → w^2=1 := by decide
  have km4 : (k : ZMod 3)^4=1 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, sq_unit _ kunit, one_pow]
  have hM : (M : ZMod 3)=2 := by dsimp [M]; push_cast; rw [km4]; decide
  have zz := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at zz
  rw [km4] at zz
  have vv : (v : ZMod 3) ≠ 0 := by
    intro hv
    rw [hv] at zz
    norm_num at zz
    revert zz
    generalize (t : ZMod 3) = z
    decide +revert
  have hfg := congrArg (fun n : ℕ => (n : ZMod 3)) sub
  push_cast at hfg
  rw [hM, sq_unit _ vv] at hfg
  have f2 : (f : ZMod 3) = 2 :=
    (by decide : ∀ z : ZMod 3, z+2=1 → z=2) _ hfg
  have g3 : 3 ∣ g := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    change (((v^2+M : ℕ) : ZMod 3)) = 0
    push_cast
    rw [hM, sq_unit _ vv]
    decide
  obtain ⟨G,hG⟩ := g3
  have cop' : f.Coprime G := copfg.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have he : f*G=t^2 := by rw [hG] at prod; nlinarith
  obtain ⟨w,hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop'.gcd_eq_one) he
  rw [hw] at f2
  push_cast at f2
  exact (by decide : ∀ z : ZMod 3, z^2 ≠ 2) _ f2

/-- A positive primitive even unramified quartic cover is impossible. -/
theorem even_unramified_quartic_factor_impossible {k v t : ℕ} (ht : 0<t)
    (cop : k.Coprime v) (vo : Odd v) (k3 : ¬3∣k) :
    v^4 ≠ (8*k^4)^2+3*t^2 :=
  no_even_unramified_quartic_cover ht cop vo k3

/-- If the primitive endpoints have even difference, the ramified branch
is compulsory. This follows by factoring the unramified quartic cover
over the integers and using the impossible square class 2 modulo 3. -/
theorem even_cube_gap_forces_three {a b c : ℕ} (hb : 0 < b) (hcop : a.Coprime c)
    (eqn : a^3 + b^4 = c^3) (heven : 2 ∣ c-a) : 3 ∣ c-a := by
  obtain ⟨u,v,hu,hv,hcopuv,h | h⟩ := cube_gap_quartic_descent hb hcop eqn
  · obtain ⟨hn,hs,hf,_⟩ := h
    have eu := Nat.prime_two.dvd_of_dvd_pow (hs ▸ heven : 2 ∣ u^4)
    obtain ⟨k,hk⟩ := eu
    have he' : 2 ∣ u := ⟨k,hk⟩
    have vo : Odd v := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) he' (even_iff_two_dvd.mp he)) hcopuv
    have k3 : ¬ 3 ∣ k := fun hd => hn (hs ▸ dvd_pow (hk ▸ dvd_mul_of_dvd_right hd 2) (by decide))
    have ac : a < c := by
      by_contra! hh
      have hle := Nat.pow_le_pow_left hh 3
      have pos := Nat.pow_pos hb (n := 4)
      omega
    have cf : c=a+u^4 := by omega
    have pos : 0 < a+8*k^4 := by
      have kk : 0 < k := by omega
      positivity
    apply False.elim
    apply no_even_unramified_quartic_cover pos
      (hcopuv.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo k3
    rw [cf, hk] at hf
    nlinarith
  · exact h.1

/-- Exact descent to two binary quartic covers. The auxiliary integer
c+a must have the displayed square, so a point on a cover retains the
original scale and recovers the candidate equation in the reverse direction. -/
theorem cube_gap_quartic_covers_iff {a b c : ℕ} (hb : 0 < b) (hac : a < c)
    (hcop : a.Coprime c) : a^3+b^4=c^3 ↔
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u.Coprime v ∧
    ((Odd u ∧ ¬ 3 ∣ u ∧ c-a=u^4 ∧ 4*v^4=u^8+3*(c+a)^2 ∧ b=u*v) ∨
     (¬ 3 ∣ v ∧ c-a=27*u^4 ∧ 4*v^4=(c+a)^2+243*u^8 ∧ b=3*u*v)) := by
  constructor
  · intro he
    obtain ⟨u,v,hu,hv,cop,branches⟩ := cube_gap_quartic_descent hb hcop he
    refine ⟨u,v,hu,hv,cop,?_⟩
    rcases branches with ⟨h3,hs,hf,hm⟩ | ⟨_,hs,hf,hm,h3⟩
    · have hodd : Odd u := by
        apply Nat.not_even_iff_odd.mp
        intro e
        exact h3 (even_cube_gap_forces_three hb hcop he
          (hs ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)))
      have cf : c=a+u^4 := by omega
      exact Or.inl ⟨hodd,fun h => h3 (hs ▸ dvd_pow h (by decide)),hs,by
        rw [cf] at hf ⊢; nlinarith,hm⟩
    · have cf : c=a+27*u^4 := by omega
      exact Or.inr ⟨h3,hs,by rw [cf] at hf ⊢; nlinarith,hm⟩
  · rintro ⟨u,v,_,_,_,(⟨_,_,hs,hf,hb'⟩ | ⟨_,hs,hf,hb'⟩)⟩
    · have cf : c=a+u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]
    · have cf : c=a+27*u^4 := by omega
      rw [cf] at hf ⊢
      rw [hb']
      nlinarith [congrArg (fun w : ℕ => w*u^4) hf]

private theorem separate_coprime_octics {s f b : ℕ} (hcop : s.Coprime f) (he : s*f=b^8) :
    ∃ u v : ℕ, s=u^8 ∧ f=v^8 ∧ b=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) he
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans he)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (8:ℕ) ≠ 0)).mp ?_⟩
  rw [mul_pow, ← hu, ← hv, he]

lemma three_twisted_octics {x y u : ℕ} (hcop : x.Coprime y) (h3 : ¬ 3 ∣ x)
    (he : x*y = 243*u^8) :
    ∃ s t : ℕ, x=s^8 ∧ y=243*t^8 ∧ u=s*t ∧ s.Coprime t := by
  have cop3 : x.Coprime 3 := Nat.Coprime.symm ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3)
  have cop' : x.Coprime (27*y) := (cop3.pow_right 3).mul_right hcop
  have adj : x*(27*y)=(3*u)^8 := by nlinarith [congrArg (fun n : ℕ => 27*n) he]
  obtain ⟨s,T,hx,hy,hu⟩ := separate_coprime_octics cop' adj
  have dd : 3 ∣ T := (by decide : Nat.Prime 3).dvd_of_dvd_pow
    (hy ▸ show 3 ∣ 27*y from ⟨9*y,by ring⟩)
  obtain ⟨t, ht⟩ := dd
  rw [ht] at hy hu
  have hy' : y=243*t^8 := by nlinarith
  refine ⟨s,t,hx,hy',by nlinarith,?_⟩
  by_contra bad
  obtain ⟨q,hq,hqs,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hx ▸ dvd_pow hqs (by decide),
    hy' ▸ dvd_mul_of_dvd_right (dvd_pow hqt (by decide)) 243⟩) hcop

/-- On the odd ramified branch, coprime factorization of the quartic
produces a binary octic, including the square class of its scale. -/
theorem odd_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (huo : Odd u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v)
    (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
      ((2*v^2-d=s^8 ∧ 2*v^2+d=243*t^8) ∨ (2*v^2+d=s^8 ∧ 2*v^2-d=243*t^8)) := by
  have lt : d<2*v^2 := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos hu (n := 8)
    nlinarith
  let L := 2*v^2-d
  let R := 2*v^2+d
  have sub : L+d=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have prod : L*R=243*u^8 := by
    change L*(2*v^2+d)=_
    nlinarith [congrArg (fun n : ℕ => n*(2*v^2+d)) sub]
  have copLR : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sum ▸ dvd_add hL hR
    have hd' : q ∣ 243*u^8 := prod ▸ dvd_mul_of_dvd_left hL R
    rcases hq.dvd_mul.mp hd with h4 | hv
    · have h2 : q ∣ 2 := hq.dvd_of_dvd_pow (n := 2) h4
      have qe := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
      subst q
      exact ((by decide : Odd 243).mul (huo.pow (n:=8))).not_two_dvd_nat hd'
    · have hqv := hq.dvd_of_dvd_pow hv
      rcases hq.dvd_mul.mp hd' with h243 | hqu
      · have h3' : q ∣ 3 := hq.dvd_of_dvd_pow (n:=5) h243
        exact h3 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h3' ▸ hqv)
      · exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨q,hq,hq.dvd_of_dvd_pow hqu,hqv⟩) hc
  have build {x y : ℕ} (co : x.Coprime y) (hx3 : ¬ 3 ∣ x)
      (fac : x*y=243*u^8) (su : x+y=4*v^2) :
      ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=s*t ∧ (2*v)^2=s^8+243*t^8 ∧
        x=s^8 ∧ y=243*t^8 := by
    obtain ⟨s,t,hs,ht,hu',cst⟩ := three_twisted_octics co hx3 fac
    have pos : 0<s ∧ 0<t := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨s,t,pos.1,pos.2,cst,hu',by rw [← hs,← ht,su]; ring,hs,ht⟩
  by_cases hL : 3 ∣ L
  · have hR : ¬ 3 ∣ R := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) hL h) copLR
    obtain ⟨s,t,hs,ht,cst,eq,he,hR',hL'⟩ := build copLR.symm hR
      ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inr ⟨hR',hL'⟩⟩
  · obtain ⟨s,t,hs,ht,cst,eq,he,hL',hR'⟩ := build copLR hL prod sum
    exact ⟨s,t,hs,ht,cst,eq,he,Or.inl ⟨hL',hR'⟩⟩

/-- At the odd ramified primitive gaps the rational square X=(s/t)² lies
on the explicit genus-two quotient Y²=X⁵+243X of a binary octic. Both
coordinates are reconstructed from the integer factors. -/
theorem odd_ramified_gap_genus_two {a b c : ℕ} (hb : 0<b) (hcop : a.Coprime c)
    (he : a^3+b^4=c^3) (h3 : 3 ∣ c-a) (ho : Odd (c-a)) :
    ∃ s t v : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ c-a=27*(s*t)^4 ∧ b=3*(s*t)*v ∧
      (2*v)^2=s^8+243*t^8 ∧
      let X := ((s:ℚ)/t)^2
      let Y := ((s:ℚ)/t)*(2*(v:ℚ)/t^4)
      Y^2=X^5+243*X := by
  have ac : a<c := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 3
    have pos := Nat.pow_pos hb (n:=4)
    omega
  obtain ⟨u,v,hu,_,cop,h | ⟨hv3,hs,curve,bval⟩⟩ := (cube_gap_quartic_covers_iff hb ac hcop).mp he
  · exact False.elim (h.2.1 ((by decide : Nat.Prime 3).dvd_of_dvd_pow (h.2.2.1 ▸ h3)))
  have uodd : Odd u := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact ho.not_two_dvd_nat (hs ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 27)
  obtain ⟨s,t,hs0,ht0,cst,hu',octic,_⟩ := odd_ramified_cube_gap_octic hu uodd hv3 cop curve
  refine ⟨s,t,v,hs0,ht0,cst,hu' ▸ hs,hu' ▸ bval,octic,?_⟩
  have hq : (2*(v:ℚ))^2=(s:ℚ)^8+243*(t:ℚ)^8 := by exact_mod_cast octic
  have t0 : (t:ℚ) ≠ 0 := by exact_mod_cast ht0.ne'
  dsimp only
  field_simp [t0]
  linear_combination hq

end BealLayers

namespace BealLayers

private theorem even_twisted_octic_factors {E O k v : ℕ} (cop : E.Coprime O)
    (ho : Odd O) (fac : E*O=3888*k^8) (sum : E+O=v^2) :
    ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
  have cop16 : (16:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat).pow_left 4
  have ed : 16 ∣ E := cop16.dvd_of_dvd_mul_right
    (fac ▸ show 16 ∣ 3888*k^8 from ⟨243*k^8,by ring⟩)
  obtain ⟨W,hW⟩ := ed
  have copW : W.Coprime O := cop.coprime_dvd_left (hW ▸ dvd_mul_left _ _)
  have prod : W*O=243*k^8 := by rw [hW] at fac; nlinarith
  by_cases h3 : 3 ∣ W
  · have no3 : ¬ 3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) copW
    obtain ⟨s,t,hs,ht,hk,hct⟩ := three_twisted_octics copW.symm no3 ((mul_comm ..).trans prod)
    exact ⟨s,t,hct,hk,by rw [hW,hs,ht] at sum; nlinarith⟩
  · obtain ⟨s,t,hs,ht,hk,_⟩ := three_twisted_octics copW h3 prod
    have tOdd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact ho.not_two_dvd_nat (ht ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    obtain ⟨j,hj⟩ := tOdd
    have sq := congrArg (fun n : ℕ => (n : ZMod 16)) sum
    rw [hW,hs,ht,hj] at sq
    push_cast at sq
    rw [show (16:ZMod 16)=0 by decide,zero_mul,zero_add] at sq
    exact False.elim ((by decide : ∀ j v : ZMod 16, 243*(2*j+1)^8 ≠ v^2) _ _ sq)

/-- The ramified cover with even u has a second binary octic, with a
different coefficient at 2. The other possible distribution of the factors
2 and 3 is impossible modulo 16. -/
theorem even_ramified_cube_gap_octic {d u v : ℕ} (hu : 0<u) (heven : 2 ∣ u)
    (h3 : ¬ 3 ∣ v) (hc : u.Coprime v) (eqn : 4*v^4=d^2+243*u^8) :
    ∃ s t : ℕ, 0<s ∧ 0<t ∧ s.Coprime t ∧ u=2*(s*t) ∧ v^2=s^8+3888*t^8 := by
  obtain ⟨k,hk⟩ := heven
  have hku : k ∣ u := hk ▸ dvd_mul_left _ _
  have hvodd : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ⟨k,hk⟩ (even_iff_two_dvd.mp e)) hc
  have hd2 : 2 ∣ d := by
    apply Nat.prime_two.dvd_of_dvd_pow (n:=2)
    have evenU : 2 ∣ 243*u^8 := dvd_mul_of_dvd_right (dvd_pow (show 2 ∣ u from ⟨k,hk⟩) (by decide)) 243
    exact (Nat.dvd_add_left evenU).mp (eqn ▸ show 2 ∣ 4*v^4 from ⟨2*v^4,by ring⟩)
  obtain ⟨W,hW⟩ := hd2
  have hQ : v^4=W^2+15552*k^8 := by rw [hk,hW] at eqn; nlinarith
  have Wodd : Odd W := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have two : 2 ∣ W^2 := dvd_pow (even_iff_two_dvd.mp e) (by decide)
    have fac : 2 ∣ 15552*k^8 := ⟨7776*k^8,by ring⟩
    exact (hvodd.pow (n:=4)).not_two_dvd_nat (hQ ▸ dvd_add two fac)
  have le : W ≤ v^2 := by
    by_contra! lt
    have hlt := Nat.pow_lt_pow_left lt (by decide : (2:ℕ)≠0)
    rw [← pow_mul] at hlt
    change v^4<W^2 at hlt
    omega
  have odd1 := Nat.odd_iff.mp Wodd
  have odd2 := Nat.odd_iff.mp (hvodd.pow (n:=2))
  have evenGap : 2 ∣ v^2-W := by omega
  obtain ⟨L,hL⟩ := evenGap
  let R := L+W
  have sum : L+R=v^2 := by dsimp [R]; omega
  have prod : L*R=3888*k^8 := by dsimp [R]; dsimp [R] at sum; nlinarith [congrArg (fun n : ℕ => n^2) sum]
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hqL,hqR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hqv := hq.dvd_of_dvd_pow (sum ▸ dvd_add hqL hqR : q ∣ v^2)
    have hd : q ∣ 3888*k^8 := prod ▸ dvd_mul_of_dvd_left hqL R
    rcases hq.dvd_mul.mp hd with h3888 | hqk
    · change q ∣ 2^4*3^5 at h3888
      rcases hq.dvd_mul.mp h3888 with h2 | h3'
      · have qt := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
        exact hvodd.not_two_dvd_nat (qt ▸ hqv)
      · have qt := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h3')
        exact h3 (qt ▸ hqv)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,(hq.dvd_of_dvd_pow hqk).trans hku,hqv⟩) hc
  have found : ∃ s t : ℕ, s.Coprime t ∧ k=s*t ∧ v^2=s^8+3888*t^8 := by
    by_cases hO : Odd R
    · exact even_twisted_octic_factors cop hO prod sum
    · have oddR : ¬R%2=1 := fun h => hO (Nat.odd_iff.mpr h)
      have oddL : Odd L := Nat.odd_iff.mpr (by omega)
      exact even_twisted_octic_factors cop.symm oddL ((mul_comm ..).trans prod) ((add_comm ..).trans sum)
  obtain ⟨s,t,copST,hk',octic⟩ := found
  have pos : 0<s ∧ 0<t := by
    constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
  exact ⟨s,t,pos.1,pos.2,copST,hk ▸ hk' ▸ rfl,octic⟩

end BealLayers

namespace BealLayers

private theorem unramified_quartic_conic {u v d : ℕ} (hd : 0<d) (hu : Odd u)
    (h3 : ¬ 3 ∣ u) (hc : u.Coprime v) (he : 4*v^4=u^8+3*d^2) :
    ∃ P Q : ℕ, Odd P ∧ Odd Q ∧ ¬ 3 ∣ P ∧ P.Coprime (u^2) ∧
      P^2+2*(u^2)^2=3*Q^2 ∧ P^2+(u^2)^2=2*v^2 := by
  have lt : u^4<2*v^2 := by
    by_contra! h
    have le := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_pos hd (n:=2)]
  let L := 2*v^2-u^4
  let R := 2*v^2+u^4
  have sub : L+u^4=2*v^2 := Nat.sub_add_cancel lt.le
  have sum : L+R=4*v^2 := by dsimp [R]; omega
  have diff : L+2*u^4=R := by dsimp [R]; omega
  have prod : L*R=3*d^2 := by
    dsimp [R]
    nlinarith [congrArg (fun z : ℕ => z*(2*v^2+u^4)) sub]
  have rOdd : Odd R := by
    obtain ⟨n,hn⟩ := hu.pow (n:=4)
    exact ⟨v^2+n,by dsimp [R]; omega⟩
  have cp : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hL,hR⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have d1 := sum ▸ dvd_add hL hR
    have d2 := (Nat.dvd_add_iff_right hL).mpr (diff ▸ hR)
    have q2 : ¬ q ∣ 2 := fun h => rOdd.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hR)
    have q4 : ¬ q ∣ 4 := fun h => q2 (hq.dvd_of_dvd_pow (n:=2) h)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d2).resolve_left q2),
      hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d1).resolve_left q4)⟩) hc
  have u0 : (u:ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp h3
  have u4 := (by decide : ∀ z : ZMod 3, z≠0 → z^4=1) _ u0
  have v0 : (v:ZMod 3) ≠ 0 := by
    intro ez
    have e := congrArg (fun z : ℕ => (z:ZMod 3)) he
    push_cast at e
    rw [ez,show (3:ZMod 3)=0 by decide,zero_mul,add_zero] at e
    exact u0 (by simpa using e.symm)
  have v2 := (by decide : ∀ z : ZMod 3, z≠0 → z^2=1) _ v0
  have r3 : 3 ∣ R := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [R]; push_cast; rw [u4,v2]; decide
  obtain ⟨G,hG⟩ := r3
  have cop : L.Coprime G := cp.coprime_dvd_right (hG ▸ dvd_mul_left _ _)
  have fac : L*G=d^2 := by rw [hG] at prod; nlinarith
  obtain ⟨P,hP⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) fac
  obtain ⟨Q,hQ⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm ..).trans fac)
  have Rq : R=3*Q^2 := hG.trans (congrArg (fun z : ℕ => 3*z) hQ)
  have pOdd : Odd P := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have dL : 2 ∣ L := hP ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide)
    exact (hu.pow (n:=4)).not_two_dvd_nat ((Nat.dvd_add_iff_right dL).mpr (sub ▸ dvd_mul_right 2 _))
  have qOdd : Odd Q := by
    apply Nat.not_even_iff_odd.mp
    intro e
    exact rOdd.not_two_dvd_nat (Rq ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 3)
  have p3 : ¬ 3 ∣ P := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
    (hP ▸ dvd_pow h (by decide)) (Rq ▸ dvd_mul_right 3 _)) cp
  have pcu : P.Coprime u := by
    by_contra h
    obtain ⟨q,hq,hp,hh⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hd := sub ▸ dvd_add (hP ▸ dvd_pow hp (by decide)) (dvd_pow hh (by decide : (4:ℕ)≠0))
    have q2 : ¬ q ∣ 2 := fun h => hu.not_two_dvd_nat ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hh)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hh,hq.dvd_of_dvd_pow ((hq.dvd_mul.mp hd).resolve_left q2)⟩) hc
  refine ⟨P,Q,pOdd,qOdd,p3,pcu.pow_right 2,?_,?_⟩
  · rw [← hP, ← Rq]; nlinarith
  · rw [← hP]; nlinarith

end BealLayers

namespace BealLayers

private theorem odd_fourth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^4=1 := by
  obtain ⟨j,hj⟩ := h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z+1)^4=1) _

private theorem odd_eighth_mod16 {w : ℕ} (h : Odd w) : (w:ZMod 16)^8=1 := by
  rw [show (8:ℕ)=4*2 by decide,pow_mul,odd_fourth_mod16 h,one_pow]

private theorem even_eighth_mod16 {w : ℕ} (h : Even w) : (w:ZMod 16)^8=0 := by
  obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
  rw [hj]; push_cast
  exact (by decide : ∀ z : ZMod 16, (2*z)^8=0) _

private theorem same_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 972*m^8+s^4=n^8 ∨ n^8+s^4=972*m^8) :
    s^4+972*m^8=n^8 ∧ Even m := by
  rcases h with h | h
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have mo := Nat.not_even_iff_odd.mp ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 mo,odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact (by decide : ¬((972:ZMod 16)*1+1=1)) e
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 1+1≠972*w^8) _ e)

private theorem split_primes_orientation {s m n : ℕ} (so : Odd s) (no : Odd n)
    (h : 4*m^8+s^4=243*n^8 ∨ 243*n^8+s^4=4*m^8) :
    s^4+243*n^8=4*m^8 ∧ Odd m := by
  rcases h with h | h
  · have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_fourth_mod16 so,odd_eighth_mod16 no] at e
    exact False.elim ((by decide : ∀ w : ZMod 16, 4*w^8+1≠243*1) _ e)
  · refine ⟨(add_comm ..).trans h,?_⟩
    by_contra ne
    have e := congrArg (fun z : ℕ => (z:ZMod 16)) h
    push_cast at e
    rw [odd_eighth_mod16 no,odd_fourth_mod16 so,even_eighth_mod16 (Nat.not_odd_iff_even.mp ne)] at e
    exact (by decide : ¬((243:ZMod 16)*1+1=4*0)) e

/-- Splitting (v−s⁴)/2 and (v+s⁴)/2 gives two exclusive orientations.
Each retains t=mn, the coprime factors, the parity of both roots, and v. -/
theorem even_ramified_octic_second_split {s t v : ℕ} (ts : 0<t) (so : Odd s)
    (sv : s.Coprime v) (eqn : v^2=s^8+3888*t^8) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧ t=m*n ∧ Odd n ∧
      ((Even m ∧ ¬ 3 ∣ n ∧ s^4+972*m^8=n^8 ∧ v=n^8+972*m^8) ∨
       (Odd m ∧ ¬ 3 ∣ m ∧ s^4+243*n^8=4*m^8 ∧ v=4*m^8+243*n^8)) := by
  have lt : s^4<v := by
    by_contra! le
    have h := Nat.pow_le_pow_left le 2
    have pos := Nat.pow_pos ts (n:=8)
    nlinarith
  have vo : Odd v := by
    apply Nat.not_even_iff_odd.mp
    intro e
    have hd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (2:ℕ)≠0)
    have hd' : 2 ∣ 3888*t^8 := ⟨1944*t^8,by ring⟩
    exact (so.pow (n:=8)).not_two_dvd_nat ((Nat.dvd_add_left hd').mp (eqn ▸ hd))
  have o := Nat.odd_iff.mp vo
  have os := Nat.odd_iff.mp (so.pow (n:=4))
  obtain ⟨L,hL⟩ := (show 2 ∣ v-s^4 by omega)
  let R := L+s^4
  have sum : L+R=v := by dsimp [R]; omega
  have mul : L*R=972*t^8 := by dsimp [R] at sum ⊢; rw [←sum] at eqn; nlinarith
  have cop : L.Coprime R := by
    by_contra h
    obtain ⟨q,hq,hl,hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨q,hq,hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_right hl).mpr hr),sum ▸ dvd_add hl hr⟩) sv
  obtain ⟨E,O,co,hO,prod,total,dirs⟩ : ∃ E O : ℕ, E.Coprime O ∧ Odd O ∧
      E*O=972*t^8 ∧ E+O=v ∧ (E+s^4=O ∨ O+s^4=E) := by
    by_cases oddR : Odd R
    · exact ⟨L,R,cop,oddR,mul,sum,Or.inl rfl⟩
    · have eo := mt Nat.odd_iff.mpr oddR
      exact ⟨R,L,cop.symm,Nat.odd_iff.mpr (by omega),(mul_comm ..).trans mul,
        (add_comm ..).trans sum,Or.inr rfl⟩
  have cop4 : (4:ℕ).Coprime O :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hO.not_two_dvd_nat).pow_left 2
  obtain ⟨W,hW⟩ := cop4.dvd_of_dvd_mul_right
    (prod ▸ show 4 ∣ 972*t^8 from ⟨243*t^8,by ring⟩)
  have cp := co.coprime_dvd_left (hW ▸ dvd_mul_left _ _ : W ∣ E)
  have fac : W*O=243*t^8 := by rw [hW] at prod; nlinarith
  by_cases h3 : 3 ∣ W
  · have n3 : ¬3 ∣ O := fun h => (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) h3 h) cp
    obtain ⟨n,m,On,Wm,tnm,nm⟩ := three_twisted_octics cp.symm n3 ((mul_comm ..).trans fac)
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_pow (even_iff_two_dvd.mp e) (by decide))
    have Em : E=972*m^8 := by rw [hW,Wm]; ring
    rw [Em,On] at dirs total
    have orien := same_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,nm.symm,tnm.trans (mul_comm ..),no,Or.inl ⟨orien.2,
      fun d => n3 (On ▸ dvd_pow d (by decide)),orien.1,by omega⟩⟩
  · obtain ⟨m,n,Wm,On,tmn,mn⟩ := three_twisted_octics cp h3 fac
    have no : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro e
      exact hO.not_two_dvd_nat (On ▸ dvd_mul_of_dvd_right (dvd_pow (even_iff_two_dvd.mp e) (by decide)) 243)
    have Em : E=4*m^8 := hW.trans (congrArg (fun n => 4*n) Wm)
    rw [Em,On] at dirs total
    have orien := split_primes_orientation so no dirs
    have pos : 0 < m ∧ 0 < n := by constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    exact ⟨m,n,pos.1,pos.2,mn,tmn,no,Or.inr ⟨orien.2,
      fun d => h3 (Wm ▸ dvd_pow d (by decide)),orien.1,total.symm⟩⟩

end BealLayers


namespace BealLayers

private theorem diagonal_split_octics {L R N:ℕ} (hc:L.Coprime R)
    (h3:¬3∣L) (he:L*R=243*N^8) :
    ∃ a b:ℕ, L=a^8 ∧ R=243*b^8 ∧ N=a*b ∧ a.Coprime b := by
  have hp := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left 5
  have hd : 243 ∣ R := hp.dvd_of_dvd_mul_left (he ▸ dvd_mul_right 243 _)
  obtain ⟨t,ht⟩ := hd
  have hct := hc.coprime_dvd_right (ht ▸ dvd_mul_left t 243)
  have h : L*t=N^8 := by rw [ht] at he; nlinarith
  obtain ⟨a,ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.gcd_eq_one) h
  obtain ⟨b,hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hct.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  refine ⟨a,b,ha,by rw [ht,hb],?_,?_⟩
  · apply (Nat.pow_left_inj (by decide : (8:ℕ)≠0)).mp
    rw [mul_pow,←ha,←hb,h]
  · rwa [ha,hb,Nat.coprime_pow_left_iff (by decide : 0<8),
      Nat.coprime_pow_right_iff (by decide : 0<8)] at hct

private theorem diagonal_double_split {A M N:ℕ} (hN:0<N) (hmn:M.Coprime N)
    (ho:Odd A) (hm3:¬3∣M) (ha3:¬3∣A) (he:A^4+243*N^8=4*M^4) :
    ∃ a b:ℕ, a.Coprime b ∧ N=a*b ∧ a^8+A^2=2*M^2 ∧ 2*M^2+A^2=243*b^8 := by
  have hlt : A^2<2*M^2 := by
    by_contra! h
    have hz := Nat.pow_le_pow_left h 2
    nlinarith only [he,hz,Nat.pow_pos (n:=8) hN]
  have hac : A.Coprime M := by
    apply Nat.coprime_of_dvd
    intro q hq hA hM
    have hrr : q∣4*M^4 := dvd_mul_of_dvd_right (dvd_pow hM (by decide)) 4
    have hh := (Nat.dvd_add_right (dvd_pow hA (by decide : (4:ℕ)≠0))).mp (he ▸ hrr)
    rcases hq.dvd_mul.mp hh with hq3|hqn
    · have hd := hq.dvd_of_dvd_pow (show q∣3^5 from hq3)
      exact hm3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd ▸ hM)
    · exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hM (hq.dvd_of_dvd_pow hqn)) hmn
  let L := 2*M^2-A^2
  let R := 2*M^2+A^2
  have hL : L+A^2=2*M^2 := Nat.sub_add_cancel hlt.le
  have hR : R=2*M^2+A^2 := rfl
  have prod : L*R=243*N^8 := by
    rw [hR]; nlinarith only [he,congrArg (fun t:ℕ => t*(2*M^2+A^2)) hL]
  have oddL : ¬2∣L := by have hh := (ho.pow (n:=2)).not_two_dvd_nat; omega
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have q2 : ¬q∣2 := fun h => oddL ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have d : q ∣ 2*A^2 := by
      have dif : R-L=2*A^2 := by omega
      exact dif ▸ Nat.dvd_sub hqR hqL
    have su : q ∣ 4*M^2 := by
      have sum : L+R=4*M^2 := by omega
      exact sum ▸ dvd_add hqL hqR
    have qA := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp d).resolve_left q2)
    have qM := hq.dvd_of_dvd_pow ((hq.dvd_mul.mp su).resolve_left (fun h => q2
      (hq.dvd_of_dvd_pow (show q∣2^2 from h))))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qA qM) hac
  have left3 : ¬3∣L := by
    intro hd
    have hZ := congrArg (fun t:ℕ => (t:ZMod 3)) hL
    push_cast at hZ
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at hZ
    have hAm : (A:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp ha3
    have hMm : (M:ZMod 3)≠0 := mt (ZMod.natCast_eq_zero_iff _ 3).mp hm3
    exact (by decide : ∀ a m : ZMod 3, a≠0 → m≠0 → a^2 ≠ 2*m^2) _ _ hAm hMm hZ
  obtain ⟨a,b,ha,hb,hn,hc⟩ := diagonal_split_octics cop left3 prod
  exact ⟨a,b,hc,hn,by omega,by omega⟩

private theorem diagonal_mod_seventeen {a c d m : ℕ} (cd:c.Coprime d)
    (h1:c^8+243*d^8=4*m^2) (h2:2*a^4+c^8=243*d^8) : False := by
  have hX := congrArg (fun t:ℕ => (t:ZMod 17)) h1
  have hY := congrArg (fun t:ℕ => (t:ZMod 17)) h2
  push_cast at hX hY
  have h8 : ∀ z:ZMod 17, z^8=0 ∨ z^8=1 ∨ z^8= -1 := by decide
  have hc8 := h8 c
  have hd8 := h8 d
  rcases hc8 with hc|hc|hc <;> rcases hd8 with hd|hd|hd <;> rw [hc,hd] at hX hY
  · have zer : ∀ z:ZMod 17, z^8=0 → z=0 := by decide
    have hc' : 17∣c := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hc)
    have hd' : 17∣d := (ZMod.natCast_eq_zero_iff _ _).mp (zer _ hd)
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<17) hc' hd') cd
  all_goals first
    | exact (by decide : ∀ w:ZMod 17, _ ≠ 4*w^2) _ hX
    | exact (by decide : ∀ w:ZMod 17, 2*w^4+_ ≠ _) _ hY

/-- The ramified diagonal cover of the primitive cubic/quartic/cubic
signature is empty. Two coprime splittings produce incompatible eighth,
fourth and square residues modulo seventeen. -/
theorem ramified_diagonal_impossible {s m n : ℕ} (hn : 0<n) (hmn : m.Coprime n)
    (hs : Odd s) (hm3 : ¬ 3 ∣ m) (hs3 : ¬ 3 ∣ s) :
    s^4 + 3*(3*n^2)^4 ≠ 4*(m^2)^4 := by
  intro h
  have he : s^4+243*n^8=4*(m^2)^4 := by nlinarith only [h]
  obtain ⟨a,b,hab,hnab,hsub,hadd⟩ := diagonal_double_split hn (hmn.pow_left 2) hs
    (fun h => hm3 (Nat.prime_three.dvd_of_dvd_pow h)) hs3 he
  have hb : 0<b := by
    by_contra! hz
    have hh : b=0 := by omega
    rw [hh,mul_zero] at hnab
    omega
  have haodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    intro hv
    have hd := dvd_pow (even_iff_two_dvd.mp hv) (by decide : (8:ℕ)≠0)
    exact (hs.pow (n:=2)).not_two_dvd_nat (by omega)
  have ha3 : ¬3∣a := by
    intro ha
    have hL := congrArg (fun t:ℕ => (t:ZMod 3)) hsub
    push_cast at hL
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr ha,zero_pow (by decide),zero_add] at hL
    have m0 := mt (ZMod.natCast_eq_zero_iff m 3).mp hm3
    have s0 := mt (ZMod.natCast_eq_zero_iff s 3).mp hs3
    exact (by decide : ∀ S M:ZMod 3, S≠0 → M≠0 → S^2 ≠ 2*(M^2)^2) _ _ s0 m0 hL
  have hh : (a^2)^4+243*b^8=4*m^4 := by nlinarith only [hsub,hadd]
  obtain ⟨c,d,hcd,_,hminus,hplus⟩ := diagonal_double_split hb
    (hmn.coprime_dvd_right (hnab ▸ dvd_mul_left b a)) (haodd.pow (n:=2)) hm3
    (fun h => ha3 (Nat.prime_three.dvd_of_dvd_pow h)) hh
  exact diagonal_mod_seventeen hcd (by nlinarith only [hminus,hplus])
    (by nlinarith only [hminus,hplus])

end BealLayers


namespace BealLayers

private theorem conic_split_three {a b c:ℕ} (hc:a.Coprime b) (he:a*b=3*c^2)
    (h3:3∣b) : ∃ s t:ℕ, a=s^2 ∧ b=3*t^2 := by
  obtain ⟨b',hb⟩ := h3
  have hcop := hc.coprime_dvd_right (hb ▸ dvd_mul_left b' 3)
  have h : a*b'=c^2 := by rw [hb] at he; nlinarith
  obtain ⟨s,hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) h
  obtain ⟨t,ht⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((mul_comm ..).trans h)
  exact ⟨s,t,hs,by rw [hb,ht]⟩

private theorem square_conic_three_factors {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    ∃ a b:ℕ, 0<b ∧ 4*v=3*a^2+b^2 ∧ (2*P+b^2=3*a^2 ∨ 2*P+3*a^2=b^2) := by
  have hlt : P<2*v := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    nlinarith only [hp,h2,Nat.pow_pos (n:=4) hu,Nat.zero_le (v^2)]
  let L := 2*v-P
  let R := 2*v+P
  have hL : L+P=2*v := Nat.sub_add_cancel hlt.le
  have hR : R=2*v+P := rfl
  have hd : R-L=2*P := by omega
  have hs : L+R=4*v := by omega
  have hpv : P.Coprime v := by
    apply Nat.coprime_of_dvd
    intro q hq hp hv
    have hrr : q∣2*v^2 := dvd_mul_of_dvd_right (dvd_pow hv (by decide)) 2
    have hU := (Nat.dvd_add_right (dvd_pow hp (by decide : (2:ℕ)≠0))).mp (h2 ▸ hrr)
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt hp (hq.dvd_of_dvd_pow hU)) hc
  have cop : L.Coprime R := by
    apply Nat.coprime_of_dvd
    intro q hq hqL hqR
    have hLo : ¬2∣L := by have ho := hodd.not_two_dvd_nat; omega
    have q2 : ¬q∣2 := fun h => hLo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h ▸ hqL)
    have qP := (hq.dvd_mul.mp (hd ▸ Nat.dvd_sub hqR hqL)).resolve_left q2
    have qv := (hq.dvd_mul.mp (hs ▸ dvd_add hqL hqR)).resolve_left
      (fun h => q2 (hq.dvd_of_dvd_pow (show q∣2^2 from h)))
    exact (Nat.not_coprime_of_dvd_of_dvd hq.one_lt qP qv) hpv
  have prod : L*R=3*Q^2 := by
    rw [hR]; nlinarith only [h1,h2,congrArg (fun t:ℕ => t*(2*v+P)) hL]
  have h3 := Nat.prime_three.dvd_mul.mp (show 3∣L*R from prod ▸ dvd_mul_right _ _)
  rcases h3 with h3|h3
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop.symm ((mul_comm ..).trans prod) h3
    refine ⟨a,b,?_,by omega,Or.inr (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega
  · obtain ⟨b,a,hb,ha⟩ := conic_split_three cop prod h3
    refine ⟨a,b,?_,by omega,Or.inl (by omega)⟩
    by_contra! hb0; have : b=0 := by omega
    rw [this] at hb; norm_num at hb; omega

/-- On the primitive intersection of the two conics, a square in the
middle coordinate forces the diagonal. This homogenizes Meyl's
factorization and uses Fermat's theorem on two fourth powers and a square. -/
theorem unramified_square_conic_rigid {P u v Q:ℕ} (hu:0<u) (hodd:Odd P)
    (hc:P.Coprime (u^2)) (h1:P^2+2*(u^2)^2=3*Q^2) (h2:P^2+(u^2)^2=2*v^2) :
    v=u^2 := by
  obtain ⟨a,b,hb,hs,hd⟩ := square_conic_three_factors hu hodd hc h1 h2
  have hdisc : (3*(a:ℤ)^2-3*(b:ℤ)^2)^2=8*((b:ℤ)^4-(u:ℤ)^4) := by
    have norm : (P:ℤ)^2+((u:ℤ)^2)^2=2*(v:ℤ)^2 := by exact_mod_cast h2
    have sum : 4*(v:ℤ)=3*(a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast hs
    have hh := congrArg (fun t:ℤ => t^2) sum
    rcases hd with hd|hd
    · have m : 2*(P:ℤ)+(b:ℤ)^2=3*(a:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=3*(a:ℤ)^2-(b:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
    · have m : 2*(P:ℤ)+3*(a:ℤ)^2=(b:ℤ)^2 := by exact_mod_cast hd
      have diff : 2*(P:ℤ)=(b:ℤ)^2-3*(a:ℤ)^2 := by linarith only [m]
      have d := congrArg (fun t:ℤ => t^2) diff
      linarith only [norm,hh,d]
  let T := 3*(a:ℤ)^2-3*(b:ℤ)^2
  have hT : T^2=8*((b:ℤ)^4-(u:ℤ)^4) := hdisc
  have flt : T^4+(4*(b:ℤ)*u)^4=(8*((b:ℤ)^4+(u:ℤ)^4))^2 := by
    rw [show T^4=(T^2)^2 by ring,hT]; ring
  have hzero : T=0 := by by_contra hz; exact not_fermat_42 hz (by positivity) flt
  have ab : a^2=b^2 := by
    have ht : (a:ℤ)^2=(b:ℤ)^2 := by dsimp [T] at hzero; linarith only [hzero]
    exact_mod_cast ht
  have ub : b^4=u^4 := by
    rw [hzero] at hT
    have ht : (b:ℤ)^4=(u:ℤ)^4 := by linarith only [hT]
    exact_mod_cast ht
  have bu := (Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ub
  rw [ab,bu] at hs
  omega

end BealLayers


namespace BealLayers

/-- The primitive odd unramified cover has just the diagonal possibility.
This formulation applies to either sign of the lower cube. -/
theorem unramified_quartic_cover_rigid {u v d:ℕ} (hu:0<u) (hd:0<d) (uo:Odd u)
    (u3:¬3∣u) (co:u.Coprime v) (eq:4*v^4=u^8+3*d^2) : d=u^4 := by
  obtain ⟨P,Q,Po,_,_,Cop,conic,norm⟩ := unramified_quartic_conic hd uo u3 co eq
  have vEq := unramified_square_conic_rigid hu Po Cop conic norm
  rw [vEq] at eq
  have dsq : d^2=(u^4)^2 := by nlinarith only [eq]
  exact (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp dsq

/-- The primitive ramified octic cover is empty for every value of d. -/
theorem ramified_quartic_cover_empty {u v d:ℕ} (hu:0<u) (v3:¬3∣v)
    (co:u.Coprime v) : 4*v^4≠d^2+243*u^8 := by
  intro eqn
  rcases Nat.even_or_odd u with ue|uo
  · have ud := even_iff_two_dvd.mp ue
    obtain ⟨s,t,hs,ht,_,uk,oct⟩ := even_ramified_cube_gap_octic hu ud v3 co eqn
    have sv : s.Coprime v := co.coprime_dvd_left
      (uk ▸ dvd_mul_of_dvd_right (dvd_mul_right s t) 2)
    have vo := Nat.not_even_iff_odd.mp (fun e : Even v =>
      (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ud (even_iff_two_dvd.mp e)) co)
    have so : Odd s := by
      apply Nat.not_even_iff_odd.mp
      intro e
      have dd := dvd_pow (even_iff_two_dvd.mp e) (by decide : (8:ℕ)≠0)
      exact (vo.pow (n:=2)).not_two_dvd_nat
        (oct ▸ dvd_add dd (show 2∣3888*t^8 from ⟨1944*t^8,by ring⟩))
    have s3 : ¬3∣s := by
      intro h
      apply v3 (Nat.prime_three.dvd_of_dvd_pow (n:=2) ?_)
      exact oct ▸ dvd_add (dvd_pow h (by decide)) (show 3∣3888*t^8 from ⟨1296*t^8,by ring⟩)
    obtain ⟨m,n,mp,np,mn,_,_,left|right⟩ := even_ramified_octic_second_split ht so sv oct
    · obtain ⟨_,_,h,_⟩ := left
      exact no_three_square_between_quartics (x:=n^2) (y:=s) (z:=18*m^4)
        (by positivity) hs (by positivity) (by nlinarith only [h])
    · obtain ⟨_,m3,h,_⟩ := right
      exact ramified_diagonal_impossible np mn so m3 s3 (by nlinarith only [h])
  · obtain ⟨s,t,_,_,_,ust,oct,_⟩ := odd_ramified_cube_gap_octic hu uo v3 co eqn
    rw [ust] at uo
    obtain ⟨so,hto⟩ := Nat.odd_mul.mp uo
    obtain ⟨j,hj⟩ := so
    obtain ⟨k,hk⟩ := hto
    have h := congrArg (fun n:ℕ => (n:ZMod 32)) oct
    rw [hj,hk] at h; push_cast at h
    have odd8 : ∀ t:ZMod 32, (2*t+1)^8=1 := by decide
    rw [odd8,odd8] at h
    exact (by decide : ∀ z:ZMod 32, z^2≠1+243*1) _ h

/-- Primitive positive cubes cannot differ by a fourth power. -/
theorem primitive_cubic_quartic_difference {a b c:ℕ} (ha:0<a) (hb:0<b) (co:a.Coprime c) :
    a^3+b^4≠c^3 := by
  intro eqn
  have ac : a<c := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 3
    have hp := Nat.pow_pos (n:=4) hb
    omega
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,gap,curve,_⟩|⟨v3,_,curve,_⟩⟩ :=
    (cube_gap_quartic_covers_iff hb ac co).mp eqn
  · have r := unramified_quartic_cover_rigid hu (by omega) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

end BealLayers



/- Descent for the positive sum-of-two-cubes chamber. The two factors
are s=a+b and F=a²−ab+b²; using b=a+d keeps every calculation in ℕ. -/

namespace BealLayers

private theorem sum_fourth_factor {s f c : ℕ} (hc : s.Coprime f) (eq : s*f=c^4) :
    ∃ u v : ℕ, s=u^4 ∧ f=v^4 ∧ c=u*v := by
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) eq
  obtain ⟨v,hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((mul_comm ..).trans eq)
  refine ⟨u,v,hu,hv,(Nat.pow_left_inj (by decide : (4:ℕ)≠0)).mp ?_⟩
  rw [mul_pow,←hu,←hv,eq]

set_option maxHeartbeats 1500000 in
/-- For strictly ordered positive inputs, a primitive fourth power
equal to a sum of cubes produces the same two quartic covers as the
difference-of-cubes chamber. Here d=b−a and s=a+b. -/
theorem cube_sum_quartic_covers {a b c : ℕ} (ha : 0<a) (ab : a<b) (cop : a.Coprime b)
    (eq : a^3+b^3=c^4) :
    ∃ u v : ℕ, 0<u ∧ 0<v ∧ u.Coprime v ∧
      ((Odd u ∧ ¬3∣u ∧ a+b=u^4 ∧ 4*v^4=u^8+3*(b-a)^2 ∧ c=u*v) ∨
       (¬3∣v ∧ a+b=27*u^4 ∧ 4*v^4=(b-a)^2+243*u^8 ∧ c=3*u*v)) := by
  let d := b-a
  let s := a+b
  let F := a^2+a*d+d^2
  have bd : b=a+d := by dsimp [d]; omega
  have hd : 0<d := Nat.sub_pos_of_lt ab
  have hs : 0<s := by dsimp [s]; omega
  have hc : 0<c := by
    by_contra! h
    have hh := Nat.pow_pos ha (n:=3)
    rw [show c=0 by omega] at eq; simp at eq; omega
  have sf : s*F=c^4 := by
    dsimp [s,F]; rw [bd] at eq ⊢; nlinarith
  have rel : F+3*a*s=3*a^2+s^2 := by dsimp [s,F]; rw [bd]; ring
  have cv : 4*F=s^2+3*d^2 := by dsimp [s,F]; rw [bd]; ring
  have ac : a.Coprime s := by
    by_contra h
    obtain ⟨q,hq,hqa,hqs⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,(Nat.dvd_add_iff_right hqa).mpr hqs⟩) cop
  have shared (q : ℕ) (hq : q.Prime) (hqs : q∣s) (hqf : q∣F) : q=3 := by
    have ht : q∣3*a^2+s^2 := rel ▸ dvd_add hqf (dvd_mul_of_dvd_right hqs _)
    have tmp := (Nat.dvd_add_left (dvd_pow hqs (by decide : (2:ℕ)≠0))).mp ht
    rcases hq.dvd_mul.mp tmp with q3|qa
    · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp q3
    · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hq.dvd_of_dvd_pow qa,hqs⟩) ac)
  by_cases h3 : 3∣s
  · obtain ⟨k,hk⟩ := h3
    have h3s : 3∣s := ⟨k,hk⟩
    have h3f : 3∣F := by
      have hdiv : 3∣3*a^2+s^2 := dvd_add (dvd_mul_right _ _) (dvd_pow h3s (by decide))
      rw [←rel] at hdiv
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right h3s (3*a))).mp hdiv
    obtain ⟨G,hG⟩ := h3f
    have hrel : G+3*a*k=a^2+3*k^2 := by rw [hk,hG] at rel; nlinarith
    have n3 : ¬3∣G := by
      intro dd
      have hg : 3∣a^2+3*k^2 := hrel ▸ dvd_add dd (show 3∣3*a*k from ⟨a*k,by ring⟩)
      have qa := (by decide : Nat.Prime 3).dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hg)
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) qa h3s) ac
    have cp : (3*s).Coprime G := by
      by_contra h
      obtain ⟨q,hq,hq3s,hqg⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      apply n3
      have q3 : q=3 := by
        rcases hq.dvd_mul.mp hq3s with hqt|hqs
        · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqt
        · exact shared q hq hqs (hG ▸ dvd_mul_of_dvd_right hqg _)
      exact q3 ▸ hqg
    have fac : (3*s)*G=c^4 := by rw [←sf,hG]; ring
    obtain ⟨U,v,hU,hv,hc'⟩ := sum_fourth_factor cp fac
    obtain ⟨u,hu⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow (hU ▸ dvd_mul_right 3 s)
    have su : s=27*u^4 := by rw [hu] at hU; nlinarith
    have pos : 0<u ∧ 0<v := by
      rw [hu] at hc'
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have co : u.Coprime v := by
      rw [hU,hv] at cp
      have cp'' : U.Coprime v := by
        simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
      exact cp''.coprime_dvd_left (hu ▸ dvd_mul_left _ _)
    refine ⟨u,v,pos.1,pos.2,co,Or.inr ⟨fun h => n3 (hv ▸ dvd_pow h (by decide)),su,?_,?_⟩⟩
    · change 4*v^4=d^2+243*u^8
      rw [su,hG,hv] at cv; nlinarith
    · rw [hc',hu]
  · have cp : s.Coprime F := by
      by_contra h
      obtain ⟨q,hq,hqs,hqf⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact h3 (shared q hq hqs hqf ▸ hqs)
    obtain ⟨u,v,hu,hv,hc'⟩ := sum_fourth_factor cp sf
    have n3 : ¬3∣u := fun h => h3 (hu ▸ dvd_pow h (by decide))
    have co : u.Coprime v := by
      rw [hu,hv] at cp
      simpa only [Nat.coprime_pow_left_iff (by decide : 0<4),Nat.coprime_pow_right_iff (by decide : 0<4)] using cp
    have pos : 0<u ∧ 0<v := by
      constructor <;> by_contra! h <;> simp_all [Nat.eq_zero_of_le_zero h]
    have curve : 4*v^4=u^8+3*d^2 := by rw [hu,hv] at cv; nlinarith
    have uo : Odd u := by
      apply Nat.not_even_iff_odd.mp
      intro ev
      obtain ⟨k,hk⟩ := even_iff_two_dvd.mp ev
      have eu : 2∣u := ⟨k,hk⟩
      have vo : Odd v := Nat.not_even_iff_odd.mp (fun e =>
        (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) eu (even_iff_two_dvd.mp e)) co)
      have es : 2∣s := hu ▸ dvd_pow eu (by decide)
      have ed : 2∣d := by
        have hsd : s=2*a+d := by dsimp [s]; rw [bd]; ring
        exact (Nat.dvd_add_iff_right (dvd_mul_right 2 a)).mpr (hsd ▸ es)
      obtain ⟨t,ht⟩ := ed
      have tpos : 0<t := by omega
      apply no_even_unramified_quartic_cover tpos
        (co.coprime_dvd_left (hk ▸ dvd_mul_left _ _)) vo (fun h => n3 (hk ▸ dvd_mul_of_dvd_right h 2))
      rw [ht,hk] at curve; nlinarith
    exact ⟨u,v,pos.1,pos.2,co,Or.inl ⟨uo,n3,hu,curve,hc'⟩⟩

end BealLayers

namespace BealLayers

private theorem ordered_cube_sum_impossible {a b c : ℕ} (ha : 0<a) (ab : a<b)
    (cop : a.Coprime b) : a^3+b^3≠c^4 := by
  intro h
  obtain ⟨u,v,hu,_,uv,⟨uo,u3,s,curve,_⟩|⟨v3,_,curve,_⟩⟩ := cube_sum_quartic_covers ha ab cop h
  · have d := unramified_quartic_cover_rigid hu (Nat.sub_pos_of_lt ab) uo u3 uv curve
    omega
  · exact ramified_quartic_cover_empty hu v3 uv curve

/-- A fourth power cannot be the sum of two positive coprime cubes. -/
theorem primitive_cubic_quartic_sum {a b c : ℕ} (ha : 0<a) (hb : 0<b) (cop : a.Coprime b) :
    a^3+b^3≠c^4 := by
  rcases lt_trichotomy a b with ab|rfl|ba
  · exact ordered_cube_sum_impossible ha ab cop
  · have one : a=1 := by simpa using cop
    subst a
    intro h
    norm_num at h
    by_cases hc : 2≤c
    · have cl := Nat.pow_le_pow_left hc 4; norm_num at cl; omega
    · interval_cases c <;> norm_num at h
  · rw [add_comm]; exact ordered_cube_sum_impossible hb ba cop.symm

/-- All primitive signed integer solutions of x³+y³=z⁴ have a zero coordinate. -/
theorem signed_primitive_cubic_quartic {x y z : ℤ} (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (cop : x.natAbs.Coprime y.natAbs) : x^3+y^3≠z^4 := by
  intro eqn
  have pos (t : ℤ) (nz : t≠0) : 0<t.natAbs := Int.natAbs_pos.mpr nz
  have sg (t : ℤ) : t=(t.natAbs:ℤ) ∨ t= -(t.natAbs:ℤ) := by omega
  have z4 : z^4=(z.natAbs:ℤ)^4 := by
    rcases sg z with h|h
    · exact congrArg (fun t:ℤ => t^4) h
    · calc
        z^4 = (-(z.natAbs:ℤ))^4 := congrArg (fun t:ℤ => t^4) h
        _ = _ := by ring
  rw [z4] at eqn
  have ax := pos x hx
  have ay := pos y hy
  have az := pos z hz
  rcases sg x with ex|ex <;> rcases sg y with ey|ey <;> rw [ex,ey] at eqn
  · exact primitive_cubic_quartic_sum ax ay cop (by exact_mod_cast eqn)
  · apply primitive_cubic_quartic_difference ay az cop.symm
    exact_mod_cast (show (y.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(x.natAbs:ℤ)^3 by nlinarith only [eqn])
  · apply primitive_cubic_quartic_difference ax az cop
    exact_mod_cast (show (x.natAbs:ℤ)^3+(z.natAbs:ℤ)^4=(y.natAbs:ℤ)^3 by nlinarith only [eqn])
  · have p : (0:ℤ)<(z.natAbs:ℤ)^4 := by positivity
    have u : (0:ℤ)≤(x.natAbs:ℤ)^3 := by positivity
    have v : (0:ℤ)≤(y.natAbs:ℤ)^3 := by positivity
    nlinarith only [eqn,p,u,v]

end BealLayers

namespace BealLayers.QuinticCubes

/-- For every exponent above two, the cubical and quartic obstructions
leave an odd index (equal to the exponent or half of it) in a concrete
finite spectrum supported on the linear factor. -/
theorem all_cubic_exponent_spectrum {x y b n : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^n) (n3 : 3≤n) :
    ∃ d : ℕ, 1<d ∧ d.Coprime 6 ∧ (n=d ∨ n=2*d) ∧
      (d∣(largePrimeFactors (b.gcd (x+y))).lcm (fun r => (r+1)/6)) ∧
      6*d≤(∏r∈largePrimeFactors (b.gcd (x+y)), r)+1 := by
  have no3 : ¬3∣n := by
    rintro ⟨i,hi⟩
    apply fermatLastTheoremThree x y (b^i) xp.ne' yp.ne' (pow_ne_zero _ bp.ne')
    rw [eq,hi,Nat.mul_comm,pow_mul]
  have no4 : ¬4∣n := by
    rintro ⟨i,hi⟩
    apply BealLayers.primitive_cubic_quartic_sum xp yp xy (c:=b^i)
    rw [eq,hi,Nat.mul_comm,pow_mul]
  obtain ⟨d,d1,dd,do2⟩ : ∃ d : ℕ, 1<d ∧ (n=d ∨ n=2*d) ∧ ¬2∣d := by
    by_cases ev : 2∣n
    · obtain ⟨i,hi⟩ := ev
      exact ⟨i,by omega,Or.inr hi,by omega⟩
    · exact ⟨n,by omega,Or.inl rfl,ev⟩
  have dn : d∣n := by rcases dd with h|h <;> rw [h] <;> simp
  have do3 : ¬3∣d := fun h => no3 (h.trans dn)
  have dc : d.Coprime 6 := by
    apply Nat.Coprime.mul_right (n:=2) (m:=3)
    · exact (Nat.prime_three.coprime_iff_not_dvd.mpr do3).symm
    · exact (Nat.prime_two.coprime_iff_not_dvd.mpr do2).symm
  obtain ⟨D,B⟩ := positive_cubic_global_spectrum xp yp bp xy eq dc d1 dn
  exact ⟨d,d1,dc,dd,D,B⟩

/-- A primitive positive sum of two cubes that is a perfect power of
exponent at least three must have a prime at least 29 in its base and
in its linear factor. -/
theorem cubic_requires_large_prime {x y b n : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^n) (n3 : 3≤n) :
    ∃ r : ℕ, r.Prime ∧ 29≤r ∧ r∣b ∧ r∣x+y := by
  obtain ⟨d,d1,dc,dd,-,-⟩ := all_cubic_exponent_spectrum xp yp bp xy eq n3
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  have p5 : 5≤p := by
    by_contra! hi
    have := pp.two_le
    interval_cases p
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
    · norm_num at pp
  have pn : p∣n := by rcases dd with hi|hi <;> rw [hi]; exact pd; exact dvd_mul_of_dvd_right pd _
  obtain ⟨r,hr,rb,rl,hm⟩ := positive_cubic_global_linear_mark xp yp bp xy eq pp p5
    (k:=0) (by simpa using pn)
  have rp := hr.two_le
  rcases hm with ⟨_,h⟩|⟨_,h⟩
  · have := Nat.le_of_dvd (by omega : 0<r-1) (show 6*p∣r-1 by simpa using h)
    exact ⟨r,hr,by omega,rb,rl⟩
  · have := Nat.le_of_dvd (by omega : 0<r+1) (show 6*p∣r+1 by simpa using h)
    exact ⟨r,hr,by omega,rb,rl⟩

theorem cubic_exponent_bound_by_base {x y b n : ℕ} (xp : 0<x) (yp : 0<y)
    (bp : 0<b) (xy : x.Coprime y) (eq : x^3+y^3=b^n) (n3 : 3≤n) :
    3*n ≤ (∏r∈b.primeFactors, r)+1 := by
  obtain ⟨d,_,_,dd,-,bound⟩ := all_cubic_exponent_spectrum xp yp bp xy eq n3
  have sub : largePrimeFactors (b.gcd (x+y))⊆b.primeFactors := by
    intro q h
    have qg := (Finset.mem_filter.mp h).1
    exact (Nat.prime_of_mem_primeFactors qg).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors qg).trans (Nat.gcd_dvd_left _ _)) bp.ne'
  have l := Nat.le_of_dvd (Finset.prod_pos (fun q hq => Nat.pos_of_mem_primeFactors hq))
    (Finset.prod_dvd_prod_of_subset _ _ id sub)
  change (∏r∈largePrimeFactors (b.gcd (x+y)), r)≤∏r∈b.primeFactors,r at l
  rcases dd with hi|hi <;> omega

end BealLayers.QuinticCubes

namespace BealLayers.LocalGlobal
open BealLayers.QuinticCubes

/-- The two chord supports can share 7. All periods supported by the
prime-power theorem occur strictly beyond 7. -/
def chordPeriodPrimes (M : ℕ) := M.primeFactors.filter fun q => 7<q ∧ q%6=1

/-- The least common multiple of the available sixths of residue-field
group orders, with empty lcm equal to one. -/
def chordExponentBudget (M : ℕ) := (chordPeriodPrimes M).lcm fun q => (q-1)/6

private theorem collect_chord_budget {d M : ℕ} (dc : d.Coprime 6) (dg : 1<d) (mp : 0<M)
    (marks : ∀ p k : ℕ, p.Prime → 5≤p → p^(k+1)∣d →
        ∃ q : ℕ, q.Prime ∧ q∣M ∧ 6*p^(k+1)∣q-1) :
    d∣chordExponentBudget M ∧
      6^(chordPeriodPrimes M).card*d < ∏ q∈chordPeriodPrimes M,q := by
  let S := chordPeriodPrimes M
  have locate {p k : ℕ} (pp : p.Prime) (pd : p^(k+1)∣d) :
      ∃ q∈S, p^(k+1)∣(q-1)/6 := by
    have pd1 := (dvd_pow_self p (by omega : k+1≠0)).trans pd
    have pg : 5≤p := by
      by_contra! small
      have := pp.two_le
      interval_cases p
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd1 (by decide)) dc
      · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd1 (by decide)) dc
      · norm_num at pp
    obtain ⟨q,qq,qd,h⟩ := marks p k pp pg pd
    have q2 := qq.two_le
    have high := Nat.le_of_dvd (by omega : 0<q-1) h
    have pg' := Nat.le_self_pow (by omega : k+1≠0) p
    have six : 6∣q-1 := (dvd_mul_right 6 _).trans h
    obtain ⟨a,ha⟩ := h
    have div : (q-1)/6=p^(k+1)*a := by rw [ha,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨q,Finset.mem_filter.mpr ⟨qq.mem_primeFactors qd mp.ne',by omega,by omega⟩,
      div ▸ dvd_mul_right _ _⟩
  have bound : d∣chordExponentBudget M := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k pp pd
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨q,hit,div⟩ := locate pp pd
      exact div.trans (Finset.dvd_lcm hit)
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  obtain ⟨q,hit,_⟩ := locate (k:=0) pp (by simpa using pd)
  have units (t : ℕ) (ht : t∈S) : 0<(t-1)/6 ∧ 6*((t-1)/6)=t-1 := by
    obtain ⟨_,hi,mod⟩ := Finset.mem_filter.mp ht
    omega
  have prodpos := Finset.prod_pos (fun t (ht : t∈S) => (units t ht).1)
  have orderle : d≤∏t∈S,(t-1)/6 :=
    Nat.le_of_dvd prodpos (bound.trans (S.lcm_dvd_prod (fun t => (t-1)/6)))
  refine ⟨bound,?_⟩
  calc 6^S.card*d ≤ 6^S.card*(∏t∈S,(t-1)/6) := Nat.mul_le_mul_left _ orderle
       _ = ∏t∈S,6*((t-1)/6) := by rw [Finset.prod_mul_distrib]; simp
       _ = ∏t∈S,(t-1) := Finset.prod_congr rfl fun t ht => (units t ht).2
       _ < ∏t∈S,t := Finset.prod_lt_prod_of_nonempty
         (fun t ht => by have := (Finset.mem_filter.mp ht).2.1; omega)
         (fun t ht => by have := (Finset.mem_filter.mp ht).2.1; omega) ⟨q,hit⟩

/-- Both disjoint external chord supports must separately accommodate
the full odd component of the exponent, counted with multiplicity. -/
theorem unramified_cubic_chord_exponent_budget {U V C r : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) :
    let P := U^2+2*U*V+4*V^2
    let Q := 4*U^2+2*U*V+V^2
    ∃ d : ℕ, 1<d ∧ d.Coprime 6 ∧ (r=d ∨ r=2*d) ∧
      d∣Nat.gcd (chordExponentBudget P) (chordExponentBudget Q) ∧
      r∣2*Nat.gcd (chordExponentBudget P) (chordExponentBudget Q) ∧
      6^(chordPeriodPrimes P).card*d < ∏q∈chordPeriodPrimes P,q ∧
      6^(chordPeriodPrimes Q).card*d < ∏q∈chordPeriodPrimes Q,q := by
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3; omega
  obtain ⟨d,dg,dc,shape,-,-⟩ := all_cubic_exponent_spectrum up vp cp co eq rg
  have dr : d∣r := by rcases shape with h|h <;> simp [h]
  let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  have marks (p k : ℕ) (pp : p.Prime) (pg : 5≤p) (pd : p^(k+1)∣d) :=
    unramified_cubic_prime_power_chord_pair up vp co rg eq nr pp pg (pd.trans dr)
  obtain ⟨dp,ph⟩ := collect_chord_budget (M:=P) dc dg (by dsimp [P]; positivity) (by
    intro p k pp pg pd
    obtain ⟨q,_,qq,_,_,qP,_,_,_,per,_⟩ := marks p k pp pg pd
    exact ⟨q,qq,qP,per⟩)
  obtain ⟨dq,qh⟩ := collect_chord_budget (M:=Q) dc dg (by dsimp [Q]; positivity) (by
    intro p k pp pg pd
    obtain ⟨_,s,_,ss,_,_,sQ,_,_,_,per⟩ := marks p k pp pg pd
    exact ⟨s,ss,sQ,per⟩)
  have both := Nat.dvd_gcd dp dq
  exact ⟨d,dg,dc,shape,both,shape.elim (fun h => h ▸ dvd_mul_of_dvd_right both 2)
    (fun h => h ▸ Nat.mul_dvd_mul_left 2 both),ph,qh⟩

/-- Even without a proposed exponent, having no common prime at least five
in the two finite chord budgets rules out all powers of degree at least three. -/
theorem unramified_low_chord_budget_no_high_power {U V C r : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r) (nr : ¬3∣U+V)
    (missing : ∀ p : ℕ, p.Prime → 5≤p →
       ¬p∣Nat.gcd (chordExponentBudget (U^2+2*U*V+4*V^2))
          (chordExponentBudget (4*U^2+2*U*V+V^2))) : U^3+V^3≠C^r := by
  intro eq
  obtain ⟨d,dg,dc,_,div,_⟩ := unramified_cubic_chord_exponent_budget up vp co rg eq nr
  obtain ⟨p,pp,pd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  apply missing p pp _ (pd.trans div)
  by_contra! sm
  have := pp.two_le
  interval_cases p
  · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) pd (by decide)) dc
  · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) pd (by decide)) dc
  · norm_num at pp

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- The geometric quotient between consecutive powers in one fixed
Eisenstein chord. -/
def towerChordFactor (u : ℕ) (a : E) (p j : ℕ) : E :=
  chordGeometricFactor (u^(p^j)) (a^(p^j)) p

theorem tower_chord_factorization (u : ℕ) (a : E) (p j : ℕ) :
    ((u:E)^(p^j)-a^(p^j))*towerChordFactor u a p j=(u:E)^(p^(j+1))-a^(p^(j+1)) := by
  have fac := chord_linear_times_geometric (u^(p^j)) (a^(p^j)) p
  simpa only [towerChordFactor,Nat.cast_pow,pow_succ p j,pow_mul] using fac

theorem tower_chord_divides_later (u : ℕ) (a : E) (p : ℕ) {i j : ℕ} (le : i≤j) :
    ((u:E)^(p^i)-a^(p^i)) ∣ (u:E)^(p^j)-a^(p^j) := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_mul,pow_mul]
  exact sub_dvd_pow_sub_pow _ _ _

/-- Outside the linear base and exponent, a common norm prime of two
different levels divides the final powered chord as a rational scalar. -/
theorem repeated_tower_norm_prime_divides_chord {u p q i j n : ℕ} (a : E) (qq : q.Prime)
    (qu : ¬q∣u) (qp : ¬q∣p) (ij : i<j) (jn : j<n)
    (early : (q:ℤ)∣(towerChordFactor u a p i).norm)
    (late : (q:ℤ)∣(towerChordFactor u a p j).norm) :
    (q:E)∣(u:E)^(p^n)-a^(p^n) := by
  have div : towerChordFactor u a p i ∣ (u:E)^(p^j)-a^(p^j) :=
    ((tower_chord_factorization u a p i) ▸ dvd_mul_left _ _).trans (tower_chord_divides_later u a p ij)
  have d := early.trans (map_dvd QuadraticAlgebra.norm div)
  have t := shared_chord_norm_prime_divides_power (u:=u^(p^j)) (a^(p^j)) qq
    (fun h => qu (qq.dvd_of_dvd_pow h)) qp (by simpa only [Nat.cast_pow] using d) late
  have out : (q:E)∣(u:E)^(p^(j+1))-a^(p^(j+1)) := by
    simpa only [Nat.cast_pow,pow_succ p j,pow_mul] using t
  exact out.trans (tower_chord_divides_later u a p jn)

/-- A prime outside the base and exponent can occur on at most one
cofactor level of a chord that is primitive at that prime. -/
theorem tower_chord_norm_prime_unique_level {u p q i j n : ℕ} (a : E) (qq : q.Prime)
    (qu : ¬q∣u) (qp : ¬q∣p) (prim : ¬(q:E)∣(u:E)^(p^n)-a^(p^n)) (hi : i<n) (hj : j<n)
    (first : (q:ℤ)∣(towerChordFactor u a p i).norm)
    (second : (q:ℤ)∣(towerChordFactor u a p j).norm) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (prim (repeated_tower_norm_prime_divides_chord a qq qu qp h hj first second)).elim
  · exact h
  · exact (prim (repeated_tower_norm_prime_divides_chord a qq qu qp h hi second first)).elim

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- For a fixed primitive powered chord, a cofactor larger than the exponent
at every intermediate level supplies distinct primes in the final chord norm. -/
theorem primitive_chord_distinct_level_primes {u v p n : ℕ} (a : E)
    (pp : p.Prime) (pg : 5≤p) (norm : a.norm=(v:ℤ)) (co : u.Coprime v)
    (prim : ∀ q : ℕ, q.Prime → 3≤q → ¬(q:E)∣(u:E)^(p^n)-a^(p^n))
    (away : ∀ q : ℕ, q.Prime → (q:ℤ)∣((u:E)^(p^n)-a^(p^n)).norm → ¬q∣u)
    (height : ∀ j<n, p<(towerChordFactor u a p j).norm.natAbs) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ j, (f j).Prime ∧ 3≤f j ∧ f j≠p ∧ ¬f j∣u ∧
      ((f j:ℕ):ℤ)∣(towerChordFactor u a p j).norm ∧
      ((f j:ℕ):ℤ)∣((u:E)^(p^n)-a^(p^n)).norm := by
  have pick (j : Fin n) :
      ∃ q : ℕ, q.Prime ∧ 3≤q ∧ q≠p ∧ ¬q∣u ∧ (q:ℤ)∣(towerChordFactor u a p j).norm ∧
        (q:ℤ)∣((u:E)^(p^n)-a^(p^n)).norm := by
    let h := p^j.val
    let B := (towerChordFactor u a p j).norm.natAbs
    have wz : (a^h).norm=((v^h:ℕ):ℤ) := by rw [map_pow,norm,Nat.cast_pow]
    have cop := (co.pow_left h).pow_right h
    have clean : ¬(p:E)∣((u^h:ℕ):E)^p-(a^h)^p := by
      intro d
      have e : (p:E)∣(u:E)^(p^(j.val+1))-a^(p^(j.val+1)) := by
        simpa only [h,Nat.cast_pow,pow_succ p j.val,pow_mul] using d
      exact prim p pp (by omega) (e.trans (tower_chord_divides_later u a p j.isLt))
    have tame : ¬p^2∣B := by
      intro d
      apply primitive_chord_geometric_norm_tame (a^h) pp pg (by simpa only [wz,Int.natAbs_natCast] using cop) clean
      exact Int.natAbs_dvd_natAbs.mp (by simpa only [B,h,towerChordFactor,Int.natAbs_pow,Int.natAbs_natCast] using d)
    have big : p<B := height _ j.isLt
    obtain ⟨q,qq,qp,d⟩ : ∃ q : ℕ, q.Prime ∧ q≠p ∧ q∣B := by
      by_cases pd : p∣B
      · obtain ⟨c,e⟩ := pd
        have large : 1<c := by
          by_contra! low
          have le := Nat.mul_le_mul_left p low
          rw [←e,mul_one] at le
          omega
        obtain ⟨q,qq,qc⟩ := Nat.exists_prime_and_dvd (by omega : c≠1)
        exact ⟨q,qq,fun eq => tame (by subst q; simpa only [e,pow_two] using Nat.mul_dvd_mul_left p qc),
          e ▸ dvd_mul_of_dvd_right qc p⟩
      · obtain ⟨q,qq,d⟩ := Nat.exists_prime_and_dvd (by omega : B≠1)
        exact ⟨q,qq,fun e => pd (e ▸ d),d⟩
    have hit : (q:ℤ)∣(towerChordFactor u a p j).norm := Int.natAbs_dvd_natAbs.mp
      (by simpa only [Int.natAbs_natCast] using d)
    have qg : 3≤q := by
      by_contra! small
      obtain rfl : q=2 := by have := qq.two_le; omega
      exact chord_geometric_norm_odd (a^h) wz cop pp pg hit
    have fac : towerChordFactor u a p j ∣ (u:E)^(p^n)-a^(p^n) :=
      ((tower_chord_factorization u a p j) ▸ dvd_mul_left _ _).trans (tower_chord_divides_later u a p j.isLt)
    have finalhit := hit.trans (map_dvd QuadraticAlgebra.norm fac)
    exact ⟨q,qq,qg,qp,away q qq finalhit,hit,finalhit⟩
  choose f prop using pick
  refine ⟨f,?_,prop⟩
  intro i j same
  have a1 := prop i
  have a2 := prop j
  apply Fin.ext
  exact tower_chord_norm_prime_unique_level a a1.1 a1.2.2.2.1
    (fun d => a1.2.2.1 ((Nat.prime_dvd_prime_iff_eq a1.1 pp).mp d)) (prim _ a1.1 a1.2.1)
    i.isLt j.isLt a1.2.2.2.2.1 (same ▸ a2.2.2.2.2.1)

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- A large powered chord has a nonunit initial factor whenever its
linear base is at least as large as its exponent. -/
theorem chord_initial_norm_nontrivial {u n : ℕ} (a : E) (nu : n≤u) (np : 0<n)
    (chamber : a.norm≤(u:ℤ)^2) (large : (u:ℤ)^(n*2)<((u:E)^n-a^n).norm) :
    1<((u:E)-a).norm.natAbs := by
  let base := (u:ℤ)^2
  let term (i : ℕ) := (u:E)^i*a^(n-1-i)
  have terms {i : ℕ} (hi : i∈Finset.range n) : (term i).norm≤base^(n-1) := by
    have il := Finset.mem_range.mp hi
    dsimp only [term]
    rw [map_mul,map_pow,map_pow,show (u:E).norm=base by simp [base]]
    calc _ ≤ base^i*base^(n-1-i) := mul_le_mul_of_nonneg_left
           (pow_le_pow_left₀ (eis_norm_nonneg _) chamber _) (by dsimp [base]; positivity)
         _ = _ := by rw [←pow_add,show i+(n-1-i)=n-1 by omega]
  have sum := Finset.sum_le_sum fun i hi => terms hi
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  have bound := (eisenstein_sum_norm_bound term n).trans (mul_le_mul_of_nonneg_left sum (by positivity))
  have fact := congrArg QuadraticAlgebra.norm (chord_linear_times_geometric u a n)
  rw [map_mul] at fact
  change (chordGeometricFactor u a n).norm≤(n:ℤ)*((n:ℤ)*base^(n-1)) at bound
  by_contra! low
  have atmost : ((u:E)-a).norm≤1 := by
    rw [←Int.natAbs_of_nonneg (eis_norm_nonneg ((u:E)-a))]
    exact_mod_cast low
  have top : (n:ℤ)*((n:ℤ)*base^(n-1)) ≤ (u:ℤ)^(n*2) := by
    have nn : (n:ℤ)^2≤base := by dsimp [base]; exact_mod_cast Nat.pow_le_pow_left nu 2
    calc _ = (n:ℤ)^2*base^(n-1) := by ring
         _ ≤ base*base^(n-1) := mul_le_mul_of_nonneg_right nn (by dsimp [base]; positivity)
         _ = (u:ℤ)^(n*2) := by rw [←pow_succ',Nat.sub_add_cancel np]; exact pow_right_comm (u:ℤ) 2 n |>.trans (pow_mul ..).symm
  have ab := mul_le_mul atmost bound (eis_norm_nonneg _) (by positivity)
  rw [one_mul,fact] at ab
  exact large.not_ge (ab.trans top)

/-- One initial prime and one separate prime per geometric level divide
the norm of the final primitive chord. -/
theorem primitive_chord_tower_support {u v p n : ℕ} (a : E)
    (pp : p.Prime) (pg : 5≤p) (norm : a.norm=(v:ℤ)) (co : u.Coprime v)
    (prim : ∀ q : ℕ, q.Prime → 3≤q → ¬(q:E)∣(u:E)^(p^n)-a^(p^n))
    (away : ∀ q : ℕ, q.Prime → (q:ℤ)∣((u:E)^(p^n)-a^(p^n)).norm → ¬q∣u)
    (height : ∀ j<n, p<(towerChordFactor u a p j).norm.natAbs)
    (initial : 1<((u:E)-a).norm.natAbs)
    (nz : ((u:E)^(p^n)-a^(p^n)).norm.natAbs≠0) :
    n+1≤((u:E)^(p^n)-a^(p^n)).norm.natAbs.primeFactors.card := by
  classical
  obtain ⟨f,inj,all⟩ := primitive_chord_distinct_level_primes a pp pg norm co prim away height
  let F := Finset.univ.image f
  let N := ((u:E)^(p^n)-a^(p^n)).norm.natAbs
  obtain ⟨s,ss,si⟩ := Nat.exists_prime_and_dvd (by omega : ((u:E)-a).norm.natAbs≠1)
  have sd : (s:ℤ)∣((u:E)-a).norm := Int.natAbs_dvd_natAbs.mp (by simpa using si)
  have initial_dvd (j : ℕ) : (u:E)-a ∣ (u:E)^(p^j)-a^(p^j) :=
    sub_dvd_pow_sub_pow _ _ _
  have sf : s∉F := by
    intro mem
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mem
    subst s
    obtain ⟨qq,qg,ne,qu,hit,_⟩ := all j
    let h := p^j.val
    have lin := sd.trans (map_dvd QuadraticAlgebra.norm (initial_dvd j.val))
    have cut := shared_chord_norm_prime_divides_power (u:=u^h) (a^h) qq
      (fun d => qu (qq.dvd_of_dvd_pow d)) (fun d => ne ((Nat.prime_dvd_prime_iff_eq qq pp).mp d))
      (by simpa only [h,Nat.cast_pow] using lin) hit
    have step : ((f j:ℕ):E)∣(u:E)^(p^(j.val+1))-a^(p^(j.val+1)) := by
      simpa only [h,Nat.cast_pow,pow_succ p j.val,pow_mul] using cut
    exact prim _ qq qg (step.trans (tower_chord_divides_later u a p j.isLt))
  have sub : insert s F ⊆ N.primeFactors := by
    intro t mem
    rcases Finset.mem_insert.mp mem with rfl|other
    · have d := Int.natAbs_dvd_natAbs.mpr (sd.trans (map_dvd QuadraticAlgebra.norm (initial_dvd n)))
      exact ss.mem_primeFactors (by simpa only [N,Int.natAbs_natCast] using d) nz
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp other
      have d := Int.natAbs_dvd_natAbs.mpr (all j).2.2.2.2.2
      exact (all j).1.mem_primeFactors (by simpa only [N,Int.natAbs_natCast] using d) nz
  have count : F.card=n := by simp [F,Finset.card_image_of_injective _ inj]
  simpa only [Finset.card_insert_of_notMem sf,count,N] using Finset.card_le_card sub

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

/-- A geometric cofactor is large throughout the tower, using only the
strict inequality between the squared scalar and the Eisenstein norm. -/
theorem chord_tower_cofactor_height {u p : ℕ} (a : E) (pg : 5≤p) (pu : p≤u)
    (chamber : a.norm<(u:ℤ)^2) : 4*p^2<(chordGeometricFactor u a p).norm.natAbs := by
  let S := (u:ℤ)^(p-2)
  let D := (u:E)^p-a^p
  let A := (u:E)-a
  let B := chordGeometricFactor u a p
  have vn := eis_norm_nonneg a
  have s0 : 0≤S := by dsimp only [S]; positivity
  have identity (x : ℤ) : x^p=x^(p-2)*x^2 := by rw [←pow_add,show p-2+2=p by omega]
  have trsq := trace_norm_bound (a^p)
  rw [map_pow] at trsq
  have small : a.norm^p≤(S*a.norm)^2 := by
    rw [identity,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [show S^2=((u:ℤ)^2)^(p-2) from pow_right_comm _ _ _]
    exact pow_le_pow_left₀ vn chamber.le _
  have trle : tr (a^p)≤2*(S*a.norm) := by
    by_contra! bad
    have sq := pow_lt_pow_left₀ bad (by positivity : 0≤2*(S*a.norm)) (by decide : 2≠0)
    nlinarith only [sq,small,trsq]
  have td : tr D=2*(u:ℤ)^p-tr (a^p) := by
    dsimp only [D]; rw [←Nat.cast_pow (α:=E)]
    simp only [tr,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast]
    rw [Nat.cast_pow]
    ring
  have sc : S≤S*((u:ℤ)^2-a.norm) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1:ℤ)≤(u:ℤ)^2-a.norm by omega) s0
  have tdlo : 2*S≤tr D := by
    rw [td,identity]
    change _≤2*(S*(u:ℤ)^2)-_
    linarith only [sc,trle]
  have u3 : (u:ℤ)^3≤S := by
    dsimp only [S]
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0<u) (by omega : 3≤p-2))
  have usq := mul_self_le_mul_self (by positivity : (0:ℤ)≤2*(u:ℤ)^3)
    (show 2*(u:ℤ)^3≤tr D by linarith only [u3,tdlo])
  have lower : (u:ℤ)^6≤D.norm := by nlinarith only [usq,trace_norm_bound D]
  have sum : A.norm+((u:E)+a).norm=2*(u:ℤ)^2+2*a.norm := by
    simp only [A,eis_norm,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_natCast,
      QuadraticAlgebra.im_natCast]
    ring
  have upper : A.norm≤4*(u:ℤ)^2 := by linarith only [sum,eis_norm_nonneg ((u:E)+a),chamber]
  have ab : A.norm*B.norm=D.norm := by
    simpa only [A,B,D,map_mul] using congrArg QuadraticAlgebra.norm (chord_linear_times_geometric u a p)
  by_contra! smallB
  change B.norm.natAbs≤4*p^2 at smallB
  have bi : B.norm≤4*(p:ℤ)^2 := by
    rw [←Int.natAbs_of_nonneg (eis_norm_nonneg B)]
    exact_mod_cast smallB
  have p2 := Nat.pow_le_pow_left pu 2
  have bound : B.norm≤4*(u:ℤ)^2 := bi.trans
    (by exact_mod_cast Nat.mul_le_mul_left 4 p2)
  have both := mul_le_mul upper bound (eis_norm_nonneg B) (by positivity)
  have ularge : 16<(u:ℤ)^2 := by
    have ug : (5:ℤ)≤u := by exact_mod_cast (pg.trans pu)
    nlinarith
  have positive : (0:ℤ)<(u:ℤ)^4 := pow_pos (by omega) _
  nlinarith only [mul_lt_mul_of_pos_right ularge positive,both,lower,ab]

end BealLayers.LocalGlobal

namespace BealLayers.LocalGlobal

open BealLayers.QuinticCubes

private theorem initial_rotation_above {n i : ℕ} (nd : ¬3∣n) (it : i=1 ∨ i=2) :
    ∃ j : ℕ, (j=1 ∨ j=2) ∧ (eisensteinOmega^j)^n=eisensteinOmega^i := by
  have rem : n%3=1 ∨ n%3=2 := by omega
  obtain ⟨j,hj,m⟩ : ∃ j : ℕ, (j=1 ∨ j=2) ∧ (j*n)%3=i := by
    rcases it with rfl|rfl <;> rcases rem with h|h
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨2,Or.inr rfl,by omega⟩
    · exact ⟨1,Or.inl rfl,by simpa using h⟩
  refine ⟨j,hj,?_⟩
  rw [←pow_mul,←m]
  conv_lhs => rw [←Nat.mod_add_div (j*n) 3]
  rw [pow_add,pow_mul,show eisensteinOmega^3=1 by decide,one_pow,mul_one]

/-- A prime-power divisor of the output exponent requires one initial
prime and one additional, distinct prime for each level on each chord. -/
theorem unramified_cubic_chord_support_at_prime_power {U V C r p k : ℕ}
    (up : 0<U) (vp : 0<V) (co : U.Coprime V) (rg : 3≤r)
    (eq : U^3+V^3=C^r) (nr : ¬3∣U+V) (pp : p.Prime) (pg : 5≤p) (pk : p^(k+1)∣r) :
    k+2≤(U^2+2*U*V+4*V^2).primeFactors.card ∧
      k+2≤(4*U^2+2*U*V+V^2).primeFactors.card := by
  let n := p^(k+1)
  have np : 0<n := pow_pos pp.pos _
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : r≠0)] at eq
    have := pow_pos up 3
    omega
  have six : p.Coprime 6 := pp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0<6) h
    interval_cases p <;> norm_num at *)
  have eqn : U^3+V^3=(C^(r/n))^n := by rwa [←pow_mul,Nat.div_mul_cancel pk]
  obtain ⟨L⟩ := signed_power_layer (by exact_mod_cast up.ne' : (U:ℤ)≠0)
    (by exact_mod_cast vp.ne' : (V:ℤ)≠0) (pow_pos cp (r/n)) (co.cast (R:=ℤ))
    (by exact_mod_cast eqn) (by exact_mod_cast nr) (six.pow_left (k+1)) (pp.odd_of_ne_two (by omega)).pow
  have ux : (0:ℤ)<U := by exact_mod_cast up
  have vy : (0:ℤ)<V := by exact_mod_cast vp
  have line : U+V=L.u^n := by exact_mod_cast L.linear
  have n3 : ¬3∣n := fun h => (show 3≠p by omega)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow h))
  have un : n≤L.u := by
    obtain ⟨q,qq,qd,oh|oh⟩ := positive_linear_order_on_layer L ux vy pp pg
    · have bound := Nat.le_of_dvd L.u_pos qd
      have q2 := qq.two_le
      have h : 6*n∣q-1 := oh.2
      have := Nat.le_of_dvd (by omega : 0<q-1) h
      omega
    · have bound := Nat.le_of_dvd L.u_pos qd
      have h : 6*n∣q+1 := oh.2
      have := Nat.le_of_dvd (by omega : 0<q+1) h
      omega
  have pu := (Nat.le_of_dvd np (dvd_pow_self p (Nat.succ_ne_zero k))).trans un
  let P := U^2+2*U*V+4*V^2
  let Q := 4*U^2+2*U*V+V^2
  let T := rotatedTraceNorm (L.u^n) (L.z^n)
  have par : (T 1=(P:ℤ) ∧ T 2=(Q:ℤ)) ∨ (T 1=(Q:ℤ) ∧ T 2=(P:ℤ)) := by
    simpa [T,P,Q] using cubic_powered_rotation_forms L
  have pbound : (L.u^n)^2<P := by rw [←line]; dsimp only [P]; nlinarith [sq_pos_of_pos vp]
  have qbound : (L.u^n)^2<Q := by rw [←line]; dsimp only [Q]; nlinarith [sq_pos_of_pos up]
  have off : (P*Q).Coprime (C^r) := eq ▸ cubic_chords_coprime_output co nr
  have each {M i : ℕ} (loc : M∣P*Q) (it : i=1 ∨ i=2) (form : T i=(M:ℤ))
      (lower : (L.u^n)^2<M) : k+2≤M.primeFactors.card := by
    obtain ⟨j,ht,rotate⟩ := initial_rotation_above n3 it
    let a := eisensteinOmega^j*L.z
    have an : a.norm=(L.v:ℤ) := by simp [a,show eisensteinOmega.norm=1 by decide,L.norm]
    have e : ((L.u:E)^n-a^n).norm=(M:ℤ) := by
      dsimp only [a]
      rw [mul_pow,rotate,←Nat.cast_pow]
      exact form
    have large : (L.u:ℤ)^(n*2)<((L.u:E)^n-a^n).norm := by rw [e,pow_mul]; exact_mod_cast lower
    have vsmall := (positive_chamber L ux vy).2
    have init := chord_initial_norm_nontrivial a un np (by rw [an]; exact_mod_cast vsmall.le) large
    have odd : ¬3∣j*n := Nat.prime_three.not_dvd_mul (by rcases ht with rfl|rfl <;> decide) n3
    have prim (q : ℕ) (qq : q.Prime) (qg : 3≤q) :=
      cubic_no_odd_scalar_prime_on_powered_chord L (co.cast (R:=ℤ)) qq qg odd
    have away (q : ℕ) (qq : q.Prime) (qd : (q:ℤ)∣((L.u:E)^n-a^n).norm) : ¬q∣L.u := by
      intro qu
      rw [e] at qd
      have qm : q∣M := by exact_mod_cast qd
      have qc := qq.dvd_of_dvd_pow (L.base ▸ dvd_mul_of_dvd_left qu L.v : q∣C^(r/n))
      exact (Nat.not_coprime_of_dvd_of_dvd qq.one_lt (qm.trans loc)
        (qc.trans (dvd_pow_self C (by omega : r≠0)))) off
    have height (h : ℕ) (_ : h<k+1) : p<(towerChordFactor L.u a p h).norm.natAbs := by
      let d := p^h
      have dp : d≠0 := pow_ne_zero _ pp.ne_zero
      have uge : L.u≤L.u^d := by
        simpa only [pow_one] using Nat.pow_le_pow_right L.u_pos (by omega : 1≤d)
      have ch : (a^d).norm<((L.u^d:ℕ):ℤ)^2 := by
        rw [map_pow,an,Nat.cast_pow,pow_right_comm]
        exact_mod_cast Nat.pow_lt_pow_left vsmall dp
      have big := chord_tower_cofactor_height (a^d) pg (pu.trans uge) ch
      have ps : p≤p^2 := by simpa only [pow_one] using Nat.pow_le_pow_right pp.pos (by decide : 1≤2)
      change p<(chordGeometricFactor (L.u^d) (a^d) p).norm.natAbs
      omega
    have ez : ((L.u:E)^n-a^n).norm.natAbs=M := by rw [e,Int.natAbs_natCast]
    have nz : ((L.u:E)^n-a^n).norm.natAbs≠0 := by rw [ez];omega
    have count := primitive_chord_tower_support a pp pg an L.cop prim away height init nz
    simpa only [←ez,n] using count
  rcases par with ⟨l,h⟩|⟨l,h⟩
  · exact ⟨each (dvd_mul_right P Q) (Or.inl rfl) l pbound,each (dvd_mul_left Q P) (Or.inr rfl) h qbound⟩
  · exact ⟨each (dvd_mul_right P Q) (Or.inr rfl) h pbound,each (dvd_mul_left Q P) (Or.inl rfl) l qbound⟩

end BealLayers.LocalGlobal

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H1_R2.H1 := by
  classical
  intro U V C n up vp co eq ng nr
  dsimp only
  refine ⟨BealLayers.LocalGlobal.unramified_cubic_chord_exponent_budget up vp co ng eq nr,?_⟩
  intro p k pp pg pk
  let m := p^(k+1)
  obtain ⟨q,s,qq,ss,qs,qP,sQ,qc,sc,qm,sm,units⟩ :=
    BealLayers.LocalGlobal.unramified_cubic_chord_prime_power_grid up vp co ng eq nr pp pg pk
  have large {t M:ℕ} (tt : t.Prime) (mark : 6*m∣t-1) (hit : t∣M) (pos : 0<M) : 6*m<M := by
    have := tt.two_le
    have := Nat.le_of_dvd (by omega : 0<t-1) mark
    have := Nat.le_of_dvd pos hit
    omega
  obtain ⟨countP,countQ⟩ := BealLayers.LocalGlobal.unramified_cubic_chord_support_at_prime_power up vp co ng eq nr pp pg pk
  refine ⟨countP,countQ,lt_min (large qq qm qP (by positivity)) (large ss sm sQ (by positivity)),
    q,s,qq,ss,qs,qP,sQ,qc,sc,qm,sm,?_⟩
  intro hq hs
  obtain ⟨w,v,ow,ov,_⟩ := units hq hs
  refine ⟨⟨w,v,ow,ov⟩,?_⟩
  have cp : 0<C := by
    by_contra! zero
    rw [Nat.le_zero.mp zero,zero_pow (by omega : n≠0)] at eq
    have := pow_pos up 3
    omega
  have pm : p∣m := dvd_pow_self p (by omega : k+1≠0)
  have depth {t:ℕ} (tt : t.Prime) (mark : 6*m∣t-1) (tc : ¬t∣C) :
      BealLayers.RootGluing.outputBranchDepth t (C^n) n=1 := by
    have mt : m∣t-1 := (dvd_mul_left m 6).trans mark
    have nc := Nat.not_coprime_of_dvd_of_dvd pp.one_lt (pm.trans pk) (pm.trans mt)
    have ge := Nat.le_of_dvd (by have := tt.two_le; omega : 0<t-1) (pm.trans mt)
    simp [BealLayers.RootGluing.outputBranchDepth,nc,show t≠2 by omega,Nat.factorization_pow,
      Finsupp.smul_apply,Nat.factorization_eq_zero_of_not_dvd tc]
  intro x y hx hy
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨map_natCast _ _,map_natCast _ _⟩
  · rintro ⟨xd,yd⟩
    exact ⟨(BealLayers.RootGluing.optimal_output_branch_depth_iff (q:=q) (by omega : 0<n) cp rfl).mp
        (depth qq qm qc).le x hx xd,
      (BealLayers.RootGluing.optimal_output_branch_depth_iff (q:=s) (by omega : 0<n) cp rfl).mp
        (depth ss sm sc).le y hy yd⟩
