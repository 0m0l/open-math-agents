import OMAReductions.R_Erdos396_erdos_396_R34_H2_R2
import Mathlib

/- A uniform version of the Balog–Wooley smooth-run construction.
Choose pairwise coprime exponents with small totient ratios, solve the
exponent congruences by CRT, and bound each cyclotomic factor. -/

namespace ThinExponents396
open Finset

private theorem rich (M : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ M < p) ∧
    7 < ∑ p ∈ S, (p:ℝ)⁻¹ := by
  classical
  let f := Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1:ℝ)/n)
  have ns : ¬Summable (fun n => f (n+(M+1))) := by
    intro h
    exact not_summable_one_div_on_primes ((summable_nat_add_iff (M+1)).mp h)
  have some : ∃ s : Finset ℕ, 7 < ∑ i ∈ s, f (i+(M+1)) := by
    by_contra! h
    apply ns
    apply summable_of_sum_le _ h
    intro i
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  obtain ⟨s,big⟩ := some
  let T := s.image (fun i => i+(M+1))
  refine ⟨T.filter Nat.Prime,?_,?_⟩
  · intro p hp
    obtain ⟨mem,prime⟩ := mem_filter.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact ⟨prime,by omega⟩
  · rw [sum_filter]
    unfold T
    rw [sum_image (by intro i _ j _ eq; exact Nat.add_right_cancel eq)]
    simpa [f,Set.indicator,one_div] using big

private theorem attenuation (S : Finset ℕ) (all : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1-(p:ℝ)⁻¹))*(1+∑ p ∈ S, (p:ℝ)⁻¹) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hA := all a (mem_insert_self a S)
    have old : ∀ p ∈ S, p.Prime := fun p hp => all p (mem_insert_of_mem hp)
    specialize ih old
    rw [prod_insert ha,sum_insert ha]
    let P : ℝ := ∏ p ∈ S, (1-(p:ℝ)⁻¹)
    let r : ℝ := ∑ p ∈ S, (p:ℝ)⁻¹
    let t : ℝ := (a:ℝ)⁻¹
    have Ppos : 0 ≤ P := by
      apply prod_nonneg
      intro p hp
      have po : (1:ℝ) ≤ p := by exact_mod_cast (old p hp).one_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ po)
    have rpos : 0 ≤ r := sum_nonneg fun _ _ => by positivity
    have tpos : 0 ≤ t := by dsimp [t]; positivity
    change (1-t)*P*(1+(t+r)) ≤ 1
    calc
      _ = P*((1-t)*(1+(t+r))) := by ring
      _ ≤ P*(1+r) := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg tpos rpos]) Ppos
      _ ≤ 1 := ih

/-- Exponents of arbitrarily small fixed totient ratio may be chosen
coprime to any specified positive modulus. -/
theorem thin (M : ℕ) (hM : 0<M) : ∃ d : ℕ, 0<d ∧ d.Coprime M ∧ 6*d.totient+1≤d := by
  obtain ⟨S,all,mass⟩ := rich M
  let d := ∏ p ∈ S, p
  have dp : 0<d := prod_pos fun p hp => (all p hp).1.pos
  have cp : d.Coprime M := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply (all p hp).1.coprime_iff_not_dvd.mpr
    exact fun dv => (all p hp).2.not_ge (Nat.le_of_dvd hM dv)
  have fac : d.primeFactors=S := Nat.primeFactors_prod fun p hp => (all p hp).1
  have eqn := congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at eqn
  rw [fac] at eqn
  have prodpos : 0 ≤ ∏ p ∈ S, (1-(p:ℝ)⁻¹) := by
    apply prod_nonneg
    intro p hp
    apply sub_nonneg.mpr
    apply inv_le_one_of_one_le₀
    exact_mod_cast (all p hp).1.one_le
  have att := attenuation S fun p hp => (all p hp).1
  have prodle : 8*(∏ p ∈ S, (1-(p:ℝ)⁻¹)) ≤ 1 := by
    nlinarith [mul_nonneg prodpos (sub_nonneg.mpr mass.le)]
  have h8 : 8*d.totient ≤ d := by
    exact_mod_cast (show (8:ℝ)*d.totient ≤ d by
      rw [eqn]
      nlinarith [mul_nonneg (show (0:ℝ)≤d by positivity) (sub_nonneg.mpr prodle)])
  exact ⟨d,dp,cp,by have := Nat.totient_pos.mpr dp; omega⟩

end ThinExponents396

namespace SmoothPowerFamily396
open Finset Polynomial

private theorem thin (C M : ℕ) (mp : 0<M) :
    ∃ d : ℕ,0<d ∧ d.Coprime M ∧ C*d.totient+1 ≤ d := by
  have aux (c m : ℕ) (pos : 0 < m) : ∃ d : ℕ,0<d ∧ d.Coprime m ∧ (c+1)*d.totient ≤ d := by
    induction c generalizing m with
    | zero => exact ⟨1,by decide,by simp,by simp⟩
    | succ c ih =>
      obtain ⟨d,dp,dm,old⟩ := ih m pos
      obtain ⟨v,vp,vm,thin_v⟩ := ThinExponents396.thin (d*m) (Nat.mul_pos dp pos)
      have both := Nat.coprime_mul_iff_right.mp vm
      refine ⟨d*v,Nat.mul_pos dp vp,dm.mul_left both.2,?_⟩
      rw [Nat.totient_mul both.1.symm]
      have scale : c+1+1 ≤ 2*(c+1) := by omega
      have ratio : 2*v.totient ≤ v := by omega
      have a := Nat.mul_le_mul old ratio
      have b := Nat.mul_le_mul_right (d.totient*v.totient) scale
      nlinarith only [a,b]
  obtain ⟨d,dp,dm,good⟩ := aux C M mp
  exact ⟨d,dp,dm,by have := Nat.totient_pos.mpr dp; nlinarith only [this,good]⟩

private noncomputable def factor (x e : ℕ) := ((cyclotomic e ℤ).eval (x:ℤ)).natAbs

private theorem factor_real {x : ℕ} (hx : 2 ≤ x) (e : ℕ) :
    (factor x e : ℝ) = (cyclotomic e ℝ).eval (x:ℝ) := by
  have pos := sub_one_pow_totient_le_cyclotomic_eval (q:=(x:ℝ))
    (by exact_mod_cast (show 1<x by omega)) e
  have xtwo : (2:ℝ) ≤ x := by exact_mod_cast hx
  have non : 0 ≤ (cyclotomic e ℝ).eval (x:ℝ) :=
    le_trans (pow_nonneg (by linarith) _) pos
  have cast : (cyclotomic e ℝ).eval (x:ℝ) = (((cyclotomic e ℤ).eval (x:ℤ) : ℤ):ℝ) := by
    simpa using cyclotomic.eval_apply (x:ℤ) e (algebraMap ℤ ℝ)
  rw [factor,Nat.cast_natAbs,Int.cast_abs,←cast,abs_of_nonneg non]

private theorem factors_prod {x d : ℕ} (hx : 2 ≤ x) (hd : 0 < d) :
    ∏ e ∈ d.divisors, factor x e = x^d-1 := by
  have eqn := congrArg (eval (x:ℝ)) (prod_cyclotomic_eq_X_pow_sub_one hd ℝ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at eqn
  have power : 1 ≤ x^d := Nat.one_le_pow _ _ (by omega)
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_prod,Nat.cast_sub power,Nat.cast_pow,Nat.cast_one]
  simpa only [factor_real hx] using eqn

/-- For a small totient ratio every prime factor of x^d-1 is small to the given power, uniformly in the base. -/
theorem prime_power (g : ℕ) {x d p : ℕ} (hx : 2 ≤ x) (hd : 0<d)
    (thin : 2*g*d.totient+1 ≤ d) (hp : p.Prime) (div : p ∣ x^d-1) :
    2*p^g ≤ x^d := by
  rw [←factors_prod hx hd] at div
  obtain ⟨e,he,hpe⟩ := (hp.prime.dvd_finsetProd_iff _).mp div
  have rho : 0 < (cyclotomic e ℝ).eval (x:ℝ) := by
    apply lt_of_lt_of_le _ (sub_one_pow_totient_le_cyclotomic_eval (q:=(x:ℝ))
      (by exact_mod_cast (show 1<x by omega)) e)
    apply pow_pos
    have : (2:ℝ) ≤ x := by exact_mod_cast hx
    linarith
  have fp : 0 < factor x e := by
    exact_mod_cast (show (0:ℝ)< (factor x e : ℝ) by rw [factor_real hx]; exact rho)
  have fe : factor x e ≤ (x+1)^e.totient := by
    have ub := cyclotomic_eval_le_add_one_pow_totient (q:=(x:ℝ))
      (by exact_mod_cast (show 1<x by omega)) e
    rw [←factor_real hx] at ub
    exact_mod_cast ub
  have leD := Nat.le_of_dvd (Nat.totient_pos.mpr hd)
    (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp he).1)
  have baseBound : x+1 ≤ x^2 := by nlinarith
  have pBound : p ≤ x^(2*d.totient) := calc
    p ≤ factor x e := Nat.le_of_dvd fp hpe
    _ ≤ (x+1)^e.totient := fe
    _ ≤ (x^2)^e.totient := Nat.pow_le_pow_left baseBound _
    _ ≤ (x^2)^d.totient := Nat.pow_le_pow_right (by positivity) leD
    _ = _ := (pow_mul _ _ _).symm
  calc
    2*p^g ≤ x*(x^(2*d.totient))^g := Nat.mul_le_mul hx (Nat.pow_le_pow_left pBound g)
    _ = x^(2*g*d.totient+1) := by rw [←pow_mul,pow_succ]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by omega) thin


private theorem moduli (g : ℕ) (S : Finset ℕ) :
    ∃ d : ℕ → ℕ, (∀ i ∈ S, 0<d i ∧ 2*g*(d i).totient+1 ≤ d i) ∧
      Set.Pairwise (↑S : Set ℕ) (fun i j => (d i).Coprime (d j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by simp⟩
  | insert a S ha ih =>
    obtain ⟨d,h,pair⟩ := ih
    let M := ∏ i ∈ S, d i
    obtain ⟨v,pv,cv,tv⟩ := thin (2*g) M (prod_pos fun i hi => (h i hi).1)
    let f := fun i => if i=a then v else d i
    have cop (i : ℕ) (hi : i ∈ S) : v.Coprime (d i) :=
      (Nat.coprime_prod_right_iff.mp cv) i hi
    refine ⟨f,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | old
      · simpa [f] using And.intro pv tv
      · have ne : i≠a := fun e => ha (e ▸ old)
        simpa [f,ne] using h i old
    · intro i hi j hj ne
      rcases mem_insert.mp hi with rfl | oi <;> rcases mem_insert.mp hj with rfl | oj
      · exact (ne rfl).elim
      · simpa [f,ne.symm] using cop j oj
      · simpa [f,ne] using (cop i oi).symm
      · have ni : i≠a := fun e => ha (e ▸ oi)
        have nj : j≠a := fun e => ha (e ▸ oj)
        simpa [f,ni,nj] using pair oi oj ne

theorem simultaneous_coefficients (g W : ℕ) : ∃ A D : ℕ, 0 < A ∧ 0 < D ∧
    ∀ T ≥ W+2, ∀ i ∈ Icc 1 W,
      ∃ x d : ℕ, 2 ≤ x ∧ 0 < d ∧ 2*g*d.totient+1 ≤ d ∧ T^D*A=i*x^d ∧
        d∣D ∧ ∃ q : ℕ, 0 < q ∧ A=i*q^d := by
  classical
  let S := Icc 1 W
  obtain ⟨d,good,pair⟩ := moduli g S
  let D := ∏ j ∈ S, d j
  have Dpos : 0 < D := prod_pos fun j hj => (good j hj).1
  let sel := fun (i j : ℕ) => if i=j then 1 else 0
  let crt := fun i => Nat.chineseRemainderOfFinset (sel i) d S
    (fun j hj => (good j hj).1.ne') pair
  let E := fun i => (crt i).val+D
  have congr (i j : ℕ) (hj : j∈S) : Nat.ModEq (d j) (E i) (sel i j) := by
    have hz : Nat.ModEq (d j) D 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_prod_of_mem d hj)
    simpa [E] using ((crt i).property j hj).add hz
  let P := ∏ j ∈ S, j^(E j)
  have Ppos : 0<P := prod_pos fun j hj => pow_pos (mem_Icc.mp hj).1 _
  refine ⟨P,D,Ppos,Dpos,?_⟩
  intro T Tbig
  let n := T^D*P
  have Tle : T ≤ n := le_trans (Nat.le_self_pow Dpos.ne' T) (Nat.le_mul_of_pos_right _ Ppos)
  intro i hi
  have hiS : i∈S := hi
  let delt := fun j => sel j i
  let exp := fun j => (E j - delt j)/(d i)
  let Q := ∏ j ∈ S, j^(exp j)
  have de (j : ℕ) : delt j ≤ E j := by
    dsimp [delt,sel,E]
    split <;> omega
  have fac (j : ℕ) (hj : j∈S) : j^(E j) = (if j=i then i else 1)*(j^(exp j))^(d i) := by
    have dv : d i ∣ E j-delt j := (Nat.modEq_iff_dvd' (de j)).mp (congr j i hiS).symm
    have splitExp : E j = delt j + (exp j)*(d i) := by
      dsimp [exp]
      rw [Nat.div_mul_cancel dv]
      have := de j
      omega
    conv_lhs => rw [splitExp,pow_add,pow_mul]
    by_cases same : j=i <;> simp [delt,sel,same]
  have Pid : P=i*Q^(d i) := calc
    P = ∏ j ∈ S, (if j=i then i else 1)*(j^(exp j))^(d i) := prod_congr rfl fac
    _ = _ := by rw [prod_mul_distrib,prod_pow]; simp [hiS,Q]
  have vD : d i ∣ D := dvd_prod_of_mem d hiS
  let x := T^(D/d i)*Q
  have nid : n=i*x^(d i) := by
    dsimp only [n,x]
    rw [Pid,mul_pow,←pow_mul,Nat.div_mul_cancel vD]
    ring
  have xlo : 2 ≤ x := by
    by_contra! small
    have powle : x^(d i) ≤ 1 := by simpa using Nat.pow_le_pow_left (show x ≤ 1 by omega) (d i)
    have nb : n ≤ i := by rw [nid]; simpa using Nat.mul_le_mul_left i powle
    have iw := (mem_Icc.mp hi).2
    omega
  have qpos : 0 < Q := prod_pos fun j hj => pow_pos (mem_Icc.mp hj).1 _
  exact ⟨x,d i,xlo,(good i hiS).1,(good i hiS).2,nid,vD,Q,qpos,Pid⟩

theorem simultaneous (g W : ℕ) : ∃ A D : ℕ, 0 < A ∧ 0 < D ∧
    ∀ T ≥ W+2, ∀ i ∈ Icc 1 W,
      ∃ x d : ℕ, 2 ≤ x ∧ 0 < d ∧ 2*g*d.totient+1 ≤ d ∧ T^D*A=i*x^d := by
  obtain ⟨A,D,ap,dp,h⟩ := simultaneous_coefficients g W
  refine ⟨A,D,ap,dp,?_⟩
  intro T ht i hi
  obtain ⟨x,d,xl,dd,thin,eq,_⟩ := h T ht i hi
  exact ⟨x,d,xl,dd,thin,eq⟩

end SmoothPowerFamily396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R34_H2_R2.H1 := by
  intro g k
  obtain ⟨A,D,ha,hd,repr⟩ := SmoothPowerFamily396.simultaneous g (k+1)
  refine ⟨A,D,ha,hd,?_⟩
  intro x hx i hi p hp pk hit
  obtain ⟨z,d,hz,dd,thin,eq⟩ := repr x (by omega) (i+1)
    (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [Nat.mul_comm (x^D) A] at eq
  have pos : 1 ≤ z^d := Nat.one_le_pow _ _ (by omega)
  have split : A*x^D-1-i = (i+1)*(z^d-1) := by
    rw [eq,Nat.mul_sub,Nat.mul_one]
    omega
  rw [split] at hit
  have div := (hp.dvd_mul.mp hit).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have bound := SmoothPowerFamily396.prime_power g hz dd thin hp div
  have l := Nat.le_mul_of_pos_left (z^d) (show 0 < i+1 by omega)
  have pg := pow_pos hp.pos g
  omega
