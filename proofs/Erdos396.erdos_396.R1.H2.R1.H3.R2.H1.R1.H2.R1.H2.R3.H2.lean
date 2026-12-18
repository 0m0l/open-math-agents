import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3

/-! Construct a prime-candidate family and its finite-prime alignment for every width. -/

-- Credit: @JinhyeokYun

section
/- Split the arithmetic certificate into a polynomial-quotient construction
and independent finite-prime alignment on an admissible subprogression. -/


namespace AlignedArithmetic396

open Polynomial Finset Filter

/-- Interior square phase, with an error of at most one twentieth, forces
the second Kummer boundary at the actual integer. -/
theorem square_phase {n p z a b e : ℤ} (hp : 0<p) (hb : 0<b)
    (identity : b*n=(b*z+a)*p^2+e)
    (lower : 3*b≤5*a) (upper : 10*a≤9*b)
    (errlo : -(b*p^2)≤20*e) (errhi : 20*e≤b*p^2) :
    p^2≤2*(n%p^2) := by
  let r := n-z*p^2
  have rel : b*r=a*p^2+e := by dsimp [r]; nlinarith only [identity]
  have lo := mul_le_mul_of_nonneg_right lower (sq_nonneg p)
  have hi := mul_le_mul_of_nonneg_right upper (sq_nonneg p)
  have strict := mul_pos hb (sq_pos_of_pos hp)
  have rlo : p^2≤2*r := (mul_le_mul_iff_right₀ hb).mp (by nlinarith only [rel,lo,errlo,strict])
  have rhi : r<p^2 := (mul_lt_mul_iff_right₀ hb).mp (by nlinarith only [rel,hi,errhi,strict])
  have rn : 0≤r := by nlinarith only [rlo,sq_nonneg p]
  have eq : n=r+p^2*z := by dsimp [r]; ring
  calc
    p^2 ≤ 2*r := rlo
    _ = 2*(n%p^2) := by conv_rhs => rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt rn rhi]


theorem polynomial_tail (f r : ℤ[X]) (hd : r.degree<(f^2).degree) :
    ∀ᶠ t : ℕ in atTop, 20*|r.eval (t:ℤ)|≤(f.eval (t:ℤ))^2 := by
  let cast := Int.castRingHom ℝ
  have inj : Function.Injective cast := by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h
  have deg : (r.map cast).degree<((f^2).map cast).degree := by
    simpa only [degree_map_eq_of_injective inj] using hd
  have litt := Polynomial.isLittleO_atTop_of_degree_lt (r.map cast) ((f^2).map cast) deg
  have ev := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (litt.bound (by norm_num : (0:ℝ)<1/20))
  filter_upwards [ev] with t ht
  have eval_cast (P : ℤ[X]) : (P.map cast).eval (t:ℝ)=((P.eval (t:ℤ):ℤ):ℝ) := by
    have eq : (t:ℝ)=cast (t:ℤ) := by simp [cast]
    rw [eq,Polynomial.eval_map_apply]; rfl
  change ‖(r.map cast).eval (t:ℝ)‖≤1/20*‖((f^2).map cast).eval (t:ℝ)‖ at ht
  rw [eval_cast,eval_cast,Polynomial.eval_pow] at ht
  simp only [Real.norm_eq_abs,Int.cast_pow] at ht
  rw [abs_of_nonneg (sq_nonneg ((f.eval (t:ℤ):ℤ):ℝ))] at ht
  have hc : (20:ℝ)*|((r.eval (t:ℤ):ℤ):ℝ)|≤((f.eval (t:ℤ):ℤ):ℝ)^2 := by linarith
  exact_mod_cast hc

private theorem eventual_square (E f : ℤ[X]) {b a : ℤ} (V R : ℤ[X])
    (hb : 0<b) (low : 3*b≤5*a) (high : 10*a≤9*b)
    (id : C b*E=f^2*V+R) (deg : R.degree<(f^2).degree)
    (res : ∀ t : ℕ, V.eval (t:ℤ)%b=a) :
    ∀ᶠ t : ℕ in atTop, 0≤E.eval (t:ℤ) → 0<f.eval (t:ℤ) →
      (f.eval (t:ℤ)).natAbs^2≤2*((E.eval (t:ℤ)).natAbs%(f.eval (t:ℤ)).natAbs^2) := by
  filter_upwards [polynomial_tail f R deg] with t err
  intro en fp
  have pos : 1≤b := by omega
  have absR := abs_le.mp (show |R.eval (t:ℤ)|≤|R.eval (t:ℤ)| by rfl)
  have mul := mul_le_mul_of_nonneg_right pos (sq_nonneg (f.eval (t:ℤ)))
  have div := Int.emod_add_mul_ediv (V.eval (t:ℤ)) b
  rw [res t] at div
  have eid := congrArg (Polynomial.eval (t:ℤ)) id
  simp only [eval_mul,eval_C,eval_add,eval_pow] at eid
  have alg : b*E.eval (t:ℤ)=(b*(V.eval (t:ℤ)/b)+a)*(f.eval (t:ℤ))^2+R.eval (t:ℤ) := by
    rw [show b*(V.eval (t:ℤ)/b)+a=V.eval (t:ℤ) by omega,eid]; ring
  have sq := square_phase fp hb alg low high
    (by nlinarith only [err,absR.1,mul]) (by nlinarith only [err,absR.2,mul])
  have ce := Int.natAbs_of_nonneg en
  have cf := Int.natAbs_of_nonneg fp.le
  exact_mod_cast (show ((f.eval (t:ℤ)).natAbs:ℤ)^2≤
    2*(((E.eval (t:ℤ)).natAbs:ℤ)%((f.eval (t:ℤ)).natAbs:ℤ)^2) by simpa [ce,cf] using sq)

/-- A polynomial identity for each candidate leaves a remainder of smaller degree.
The quotient always lies in a fixed upper-half residue class. -/
def H1 : Prop := ∀ L d : ℕ, 19≤L → 0<d →
  ∃ (E : ℤ[X]) (fs : Finset ℤ[X]) (K T : ℕ), 0<E.natDegree ∧ 0<K ∧
    (∀ f∈fs, BunyakovskyCondition f) ∧ SchinzelCondition fs ∧
    (∀ t≥T, let n := (E.eval (t:ℤ)).natAbs
            let U := fs.image (fun f => (f.eval (t:ℤ)).natAbs)
            (L:ℤ)≤E.eval (t:ℤ) ∧ d∣n+1 ∧ n.descFactorial L∣K*U.prod id ∧
            ∀ f∈fs, (K:ℤ)<f.eval (t:ℤ)) ∧
    ∀ f∈fs, ∃ (b a : ℤ) (V R : ℤ[X]), 0<b ∧ 3*b≤5*a ∧ 10*a≤9*b ∧
      C b*E=f^2*V+R ∧ R.degree<(f^2).degree ∧ ∀ t : ℕ, V.eval (t:ℤ)%b=a

/-- On one affine progression an admissible family stays admissible and the
fixed prime divisors of an arbitrary fixed integer have enough carries. -/
def H2 : Prop := ∀ (E : ℤ[X]) (fs : Finset ℤ[X]) (K : ℕ), 0<E.natDegree → 0<K →
  (∀ f∈fs, BunyakovskyCondition f) → SchinzelCondition fs →
  ∃ m a : ℕ, 0 < m ∧
    (let A : ℤ[X] := C (m:ℤ)*X+C (a:ℤ)
     let gs := fs.image (fun f => f.comp A)
     (∀ g∈gs, BunyakovskyCondition g) ∧ SchinzelCondition gs ∧
     ∀ (t p : ℕ), p∈K.primeFactors → K.factorization p≤
       (E.eval ((m*t+a:ℕ):ℤ)).natAbs.centralBinom.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H2 := by
  classical
  intro h1 h2 L d hL hd
  obtain ⟨E,fs,K,T,dE,hK,bun,adm,base,ident⟩ := h1 L d hL hd
  obtain ⟨m,a,hm,gbun,gadm,localp⟩ := h2 E fs K dE hK bun adm
  let A : ℤ[X] := C (m:ℤ)*X+C (a:ℤ)
  let gs := fs.image (fun f => f.comp A)
  have phase (f : ℤ[X]) (hf : f∈fs) : ∀ᶠ t : ℕ in atTop, 0≤E.eval (t:ℤ) → 0<f.eval (t:ℤ) →
      (f.eval (t:ℤ)).natAbs^2≤2*((E.eval (t:ℤ)).natAbs%(f.eval (t:ℤ)).natAbs^2) := by
    obtain ⟨b,c,V,R,hb,lo,hi,eq,deg,res⟩ := ident f hf
    exact eventual_square E f V R hb lo hi eq deg res
  obtain ⟨T',hT'⟩ := eventually_atTop.mp ((eventually_all_finset fs).2 phase)
  refine ⟨E.comp A,gs,K,max T T',?_,hK,gbun,gadm,?_⟩
  · rw [Polynomial.natDegree_comp,show A.natDegree=1 from Polynomial.natDegree_linear (by exact_mod_cast hm.ne')]
    simpa
  intro t ht
  let s := m*t+a
  have ts : t ≤ s := by dsimp [s]; nlinarith only [Nat.mul_le_mul_right t (show 1 ≤ m by omega)]
  have evalA (g : ℤ[X]) : (g.comp A).eval (t:ℤ)=g.eval (s:ℤ) := by simp [Polynomial.eval_comp,A,s]
  have image : gs.image (fun g => (g.eval (t:ℤ)).natAbs)=fs.image (fun f => (f.eval (s:ℤ)).natAbs) := by
    ext u; simp [gs,evalA]
  dsimp only
  rw [evalA,image]
  obtain ⟨nlarge,align,cover,large⟩ := base s ((le_max_left _ _).trans (ht.trans ts))
  have sT : T' ≤ s := (le_max_right _ _).trans (ht.trans ts)
  have en : 0≤E.eval (s:ℤ) := by omega
  have ce := Int.natAbs_of_nonneg en
  refine ⟨by exact_mod_cast (show (L:ℤ)≤((E.eval (s:ℤ)).natAbs:ℤ) by simpa [ce] using nlarge),
    align,cover,(fun p hp _ => localp t p hp),?_⟩
  intro u hu
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hu
  have positive : 0<f.eval (s:ℤ) := by have := large f hf; omega
  have cf := Int.natAbs_of_nonneg positive.le
  exact ⟨by exact_mod_cast (show (K:ℤ)<((f.eval (s:ℤ)).natAbs:ℤ) by simpa [cf] using large f hf),
    hT' s sT f hf en positive⟩

end AlignedArithmetic396
end

section
/- Construct the aligned polynomial certificate at arbitrary width. -/


section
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
end

section
/- The polynomial form of the Balog--Wooley construction, with the degree
fixed before the denominator is selected. -/
open Polynomial Finset
namespace CyclotomicCertificate

private theorem thin_moduli (A : ℕ) (Ap : 0<A) (S : Finset ℕ) :
    ∃ d : ℕ→ℕ, (∀ i∈S, 0<d i ∧ 6*(d i).totient<d i ∧ (d i).Coprime A) ∧
      Set.Pairwise (↑S : Set ℕ) (fun i j => (d i).Coprime (d j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by simp⟩
  | insert a S ha ih =>
    obtain ⟨d,h,pair⟩ := ih
    let M := ∏ i∈S,d i
    obtain ⟨v,pv,avoid,tv⟩ := ThinExponents396.thin (A*M) (Nat.mul_pos Ap (prod_pos fun i hi => (h i hi).1))
    obtain ⟨ca,cv⟩ := Nat.coprime_mul_iff_right.mp avoid
    let g (i : ℕ) := if i=a then v else d i
    have cop (i : ℕ) (hi : i∈S) := (Nat.coprime_prod_right_iff.mp cv) i hi
    refine ⟨g,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|old
      · exact ⟨by simpa [g] using pv,by simpa [g] using tv,by simpa [g] using ca⟩
      · have ne : i≠a := fun eq => ha (eq ▸ old)
        simpa [g,ne] using h i old
    · intro i hi j hj ne
      rcases mem_insert.mp hi with rfl|oi <;> rcases mem_insert.mp hj with rfl|oj
      · exact (ne rfl).elim
      · simpa [g,ne.symm] using cop j oj
      · simpa [g,ne] using (cop i oi).symm
      · have ni : i≠a := fun e => ha (e ▸ oi)
        have nj : j≠a := fun e => ha (e ▸ oj)
        simpa [g,ni,nj] using pair oi oj ne

/-- The same D works for arbitrary positive site coefficients, including
coefficients 1+iL where L was chosen using D. -/
theorem coefficients_avoiding (W A : ℕ) (Ap : 0<A) :
    ∃ D : ℕ, 0<D ∧ D.Coprime A ∧ ∀ (L : ℕ), ∃ c : ℕ, 0<c ∧ Nat.ModEq L c 1 ∧
      ∀ i<W, ∃ q d : ℕ, 0<q ∧ 0<d ∧ d∣D ∧ 6*d.totient<d ∧ c=(1+i*L)*q^d := by
  classical
  let S := range W
  obtain ⟨d,good,pair⟩ := thin_moduli A Ap S
  let D := ∏ j∈S,d j
  have Dpos : 0<D := prod_pos fun i hi => (good i hi).1
  let sel := fun (i j : ℕ) => if i=j then 1 else 0
  let crt := fun i => Nat.chineseRemainderOfFinset (sel i) d S
    (fun j hj => (good j hj).1.ne') pair
  let E := fun i => (crt i).val+D
  have congr (i j : ℕ) (hj : j∈S) : Nat.ModEq (d j) (E i) (sel i j) := by
    have hz := Nat.modEq_zero_iff_dvd.mpr (dvd_prod_of_mem d hj)
    simpa [E,D] using ((crt i).property j hj).add hz
  refine ⟨D,Dpos,Nat.coprime_prod_left_iff.mpr (fun i hi => (good i hi).2.2),?_⟩
  intro L
  let b (j : ℕ) := 1+j*L
  let c := ∏ j∈S,(b j)^(E j)
  have bp (j : ℕ) : 0<b j := by dsimp [b]; omega
  have bc (j : ℕ) : Nat.ModEq L (b j) 1 := by simp [b,Nat.ModEq]
  refine ⟨c,prod_pos (fun j _ => pow_pos (bp j) _),?_,?_⟩
  · have eq : Nat.ModEq L c (∏ j∈S,(1:ℕ)^(E j)) :=
      Nat.ModEq.prod fun j _ => (bc j).pow _
    simpa using eq
  intro i hi
  have hiS : i∈S := mem_range.mpr hi
  let exp (j : ℕ) := (E j-sel j i)/(d i)
  let q := ∏ j∈S,(b j)^(exp j)
  have de (j : ℕ) : sel j i≤E j := by dsimp [sel,E]; split <;> omega
  have fac (j : ℕ) (hj : j∈S) :
      (b j)^(E j)=(if j=i then b j else 1)*((b j)^(exp j))^(d i) := by
    have dv : d i∣E j-sel j i := (Nat.modEq_iff_dvd' (de j)).mp (congr j i hiS).symm
    have splitExp : E j=sel j i+exp j*d i := by
      dsimp [exp]; rw [Nat.div_mul_cancel dv]; have := de j; omega
    conv_lhs => rw [splitExp,pow_add,pow_mul]
    by_cases eq : j=i <;> simp [sel,eq]
  refine ⟨q,d i,prod_pos (fun j _=>pow_pos (bp j) _),(good i hiS).1,
    dvd_prod_of_mem d hiS,(good i hiS).2.1,?_⟩
  calc
    c = ∏ j∈S,(if j=i then b j else 1)*((b j)^(exp j))^(d i) := prod_congr rfl fac
    _ = _ := by rw [prod_mul_distrib,prod_pow]; simp [b,q,hiS]

theorem coefficients (W : ℕ) :
    ∃ D : ℕ, 0<D ∧ ∀ (L : ℕ), ∃ c : ℕ, 0<c ∧ Nat.ModEq L c 1 ∧
      ∀ i<W, ∃ q d : ℕ, 0<q ∧ 0<d ∧ d∣D ∧ 6*d.totient<d ∧ c=(1+i*L)*q^d := by
  obtain ⟨D,dp,_,h⟩ := coefficients_avoiding W 1 (by decide)
  exact ⟨D,dp,h⟩

theorem factors {c D b q d : ℕ} (hp : 0<q) (dp : 0<d) (bp : 0<b)
    (vD : d∣D) (Dh : 0<D) (thin : 6*d.totient<d) (coef : c=b*q^d) :
    ∀ F : ℤ[X], Irreducible F → 0<F.natDegree →
    F∣C (c:ℤ)*X^D-C (b:ℤ) → 6*F.natDegree<D := by
  let e := D/d
  have ed : e*d=D := Nat.div_mul_cancel vD
  have ep : 0<e := by
    by_contra! h
    have hz : e=0 := Nat.eq_zero_of_le_zero h
    rw [hz,zero_mul] at ed
    omega
  let A : ℤ[X] := C (q:ℤ)*X^e
  have qz : (q:ℤ)≠0 := by exact_mod_cast hp.ne'
  have aD : A.natDegree=e := natDegree_C_mul_X_pow _ _ qz
  have pr := congrArg (fun H : ℤ[X] => H.comp A) (prod_cyclotomic_eq_X_pow_sub_one dp ℤ)
  simp only [Polynomial.prod_comp,sub_comp,pow_comp,X_comp,one_comp] at pr
  have split : C (c:ℤ)*X^D-C (b:ℤ)=C (b:ℤ)*∏ j∈d.divisors,(cyclotomic j ℤ).comp A := by
    rw [pr,coef]
    dsimp [A]
    simp only [mul_pow,←map_pow,←pow_mul,ed,map_mul]
    ring
  intro F irr Fpos divides
  rw [split] at divides
  rcases irr.prime.dvd_mul.mp divides with h|h
  · have bz : (b:ℤ)≠0 := by exact_mod_cast bp.ne'
    have cap := natDegree_le_of_dvd h (C_ne_zero.mpr bz)
    simp at cap
    omega
  obtain ⟨j,hj,hd⟩ := (irr.prime.dvd_finsetProd_iff _).mp h
  have jp := Nat.pos_of_mem_divisors hj
  have tpos := Nat.totient_pos.mpr jp
  have deg : ((cyclotomic j ℤ).comp A).natDegree=j.totient*e := by
    rw [natDegree_comp,natDegree_cyclotomic,aD]
  have nn : (cyclotomic j ℤ).comp A≠0 := by
    intro z
    rw [z,natDegree_zero] at deg; have := Nat.mul_pos tpos ep; omega
  have cap := natDegree_le_of_dvd hd nn
  rw [deg] at cap
  have tj := Nat.le_of_dvd (Nat.totient_pos.mpr dp) (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hj).1)
  have h1 := Nat.mul_le_mul_right e tj
  have h2 := Nat.mul_lt_mul_of_pos_right thin ep
  nlinarith only [cap,h1,h2,ed]

/-- Every positive-degree irreducible integer polynomial in any site has
degree strictly less than a sixth of the common endpoint degree. -/
theorem all_factors (W : ℕ) : ∃ D : ℕ, 0<D ∧ ∀ L : ℕ, ∃ c : ℕ, 0<c ∧
    Nat.ModEq L c 1 ∧ ∀ i<W, ∀ F : ℤ[X], Irreducible F → 0<F.natDegree →
    F∣C (c:ℤ)*X^D-C ((1+i*L:ℕ):ℤ) → 6*F.natDegree<D := by
  obtain ⟨D,Dp,all⟩ := coefficients W
  refine ⟨D,Dp,?_⟩
  intro L
  obtain ⟨c,cp,cm,data⟩ := all L
  refine ⟨c,cp,cm,?_⟩
  intro i hi
  obtain ⟨q,d,qp,dp,vd,thin,coef⟩ := data i hi
  exact factors qp dp (by omega) vd Dp thin coef

end CyclotomicCertificate
end

section
/- Extract the actual finite set of distinct positive-leading candidates
from a polynomial with unit constant term and no repeated rational factor. -/
open Polynomial Finset UniqueFactorizationMonoid
namespace PrimitiveTuple

theorem extract (P : ℤ[X]) (positive : 0<P.leadingCoeff) (constant : IsUnit (P.eval 0))
    (no_repeats : Squarefree (P.map (Int.castRingHom ℚ))) :
    ∃ fs : Finset ℤ[X], fs.prod id=P ∧ fs.card≤P.natDegree ∧
      ∀ f∈fs, BunyakovskyCondition f ∧ f∣P ∧ IsUnit (f.eval 0) := by
  classical
  let cast := Int.castRingHom ℚ
  have inj : Function.Injective cast := by intro a b h; change (a:ℚ)=(b:ℚ) at h; exact_mod_cast h
  have root_unit (f : ℤ[X]) (div : f∣P) : IsUnit (f.eval 0) :=
    isUnit_of_dvd_unit (map_dvd (evalRingHom 0) div) constant
  have natpos (f : ℤ[X]) (irr : Irreducible f) (div : f∣P) : 0<f.natDegree := by
    by_contra! h
    have fc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    have u := root_unit f div
    apply irr.not_isUnit
    rw [fc,eval_C] at u
    rw [fc]
    exact u.map C
  have pn : P≠0 := leadingCoeff_ne_zero.mp positive.ne'
  have sq : Squarefree P := by
    apply (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero pn).mpr
    intro f irr twice
    have d := natpos f irr ((dvd_mul_right f f).trans twice)
    have twiceQ := map_dvd (Polynomial.mapRingHom cast) twice
    have us := no_repeats (f.map cast) (by simpa [cast] using twiceQ)
    exact (not_isUnit_of_natDegree_pos _ (by rw [natDegree_map_eq_of_injective inj]; exact d)) us
  let factors := normalizedFactors P
  let fs : Finset ℤ[X] := ⟨factors,(squarefree_iff_nodup_normalizedFactors pn).mp sq⟩
  have prod : fs.prod id=P := by
    change (factors.map id).prod=P
    rw [Multiset.map_id]
    change (normalizedFactors P).prod=P
    rw [prod_normalizedFactors_eq pn]
    simp [normalize_apply,Int.normUnit_eq,positive.le]
  have all (f : ℤ[X]) (hf : f∈fs) : BunyakovskyCondition f ∧ f∣P ∧ IsUnit (f.eval 0) := by
    have mem : f∈normalizedFactors P := hf
    have irr := irreducible_of_normalized_factor _ mem
    have div := dvd_of_mem_normalizedFactors mem
    have d := natpos f irr div
    have nc := congrArg Polynomial.leadingCoeff (normalize_normalized_factor f mem)
    rw [leadingCoeff_normalize] at nc
    have non := Int.nonneg_of_normalize_eq_self nc
    refine ⟨⟨?_,irr,lt_of_le_of_ne non (leadingCoeff_ne_zero.mpr irr.ne_zero).symm⟩,div,root_unit f div⟩
    rw [degree_eq_natDegree irr.ne_zero]
    exact_mod_cast d
  refine ⟨fs,prod,?_,all⟩
  have nd := natDegree_prod (s:=fs) id (fun f hf => (all f hf).1.2.1.ne_zero)
  rw [prod] at nd
  have bound := sum_le_sum (s:=fs) (fun f hf => show 1≤f.natDegree from natpos f (all f hf).1.2.1 (all f hf).2.1)
  rw [nd]
  simpa only [id_eq,sum_const,smul_eq_mul,mul_one] using bound

end PrimitiveTuple
end

section
/- Distinctness and separability for every site of the polynomial family. -/
open Polynomial Finset
namespace SeparatedSites

theorem whole_squarefree {W L c D : ℕ} (lp : 0<L) (cp : 0<c) (dp : 0<D) :
    Squarefree (∏ i∈range W,(C (c:ℚ)*X^D-C ((1+i*L:ℕ):ℚ))) := by
  let site (i : ℕ) : ℚ[X] := C (c:ℚ)*X^D-C ((1+i*L:ℕ):ℚ)
  have simple (i : ℕ) : (site i).Separable := by
    have cq : (c:ℚ)≠0 := by exact_mod_cast cp.ne'
    have dq : (D:ℚ)≠0 := by exact_mod_cast dp.ne'
    have nz : ((1+i*L:ℕ):ℚ)≠0 := by positivity
    have mon := separable_X_pow_sub_C (((1+i*L:ℕ):ℚ)/c) dq (div_ne_zero nz cq)
    apply mon.of_dvd
    refine ⟨C (c:ℚ)⁻¹,?_⟩
    change X^D-C (((1+i*L:ℕ):ℚ)/c)=(C (c:ℚ)*X^D-C ((1+i*L:ℕ):ℚ))*C (c:ℚ)⁻¹
    rw [sub_mul,mul_right_comm,←map_mul,mul_inv_cancel₀ cq,map_one,one_mul,←map_mul,div_eq_mul_inv]
  have pair (i j : ℕ) (ij : i≠j) : IsCoprime (site i) (site j) := by
    let a : ℚ := (1+i*L:ℕ)
    let b : ℚ := (1+j*L:ℕ)
    have ne : a≠b := by
      change ((1+i*L:ℕ):ℚ)≠((1+j*L:ℕ):ℚ)
      have h : 1+i*L≠1+j*L := fun eq => ij (Nat.eq_of_mul_eq_mul_right lp (Nat.add_left_cancel eq))
      exact_mod_cast h
    have diff : site i-site j=C (b-a) := by dsimp [site,a,b]; rw [map_sub]; ring
    refine ⟨C (b-a)⁻¹,-C (b-a)⁻¹,?_⟩
    calc
      _ = C (b-a)⁻¹*(site i-site j) := by ring
      _ = _ := by rw [diff,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne.symm),map_one]
  exact (separable_prod' (fun i _ j _ ne => pair i j ne) (fun i _ => simple i)).squarefree

end SeparatedSites
end

section
/- Integer polynomial division after multiplying by a power of the leading
coefficient. This controls every prime in the denominator of the quotient. -/
open Polynomial
namespace IntegralRemainder

theorem quotient (Q H : ℤ[X]) (qpos : 0<Q.natDegree) :
    ∃ (e : ℕ) (V R : ℤ[X]), C (Q.leadingCoeff^e)*H=Q*V+R ∧ R.degree<Q.degree := by
  by_cases small : H.degree<Q.degree
  · exact ⟨0,0,H,by simp,small⟩
  have q0 : Q≠0 := by intro z; simp [z] at qpos
  have h0 : H≠0 := by rintro rfl; exact small (by simpa using (degree_ne_bot.mpr q0).bot_lt)
  have nd : Q.natDegree≤H.natDegree := natDegree_le_natDegree (le_of_not_gt small)
  let U : ℤ[X] := C H.leadingCoeff*X^(H.natDegree-Q.natDegree)
  let P := C Q.leadingCoeff*H-Q*U
  have lcq := leadingCoeff_ne_zero.mpr q0
  have lch := leadingCoeff_ne_zero.mpr h0
  have dl : (C Q.leadingCoeff*H).degree=H.degree := degree_C_mul lcq
  have du : U.degree=↑(H.natDegree-Q.natDegree) := degree_C_mul_X_pow _ lch
  have dr : (Q*U).degree=H.degree := by
    rw [degree_mul,du,degree_eq_natDegree q0,degree_eq_natDegree h0,← Nat.cast_add]
    congr 1; omega
  have eq : (C Q.leadingCoeff*H).leadingCoeff=(Q*U).leadingCoeff := by
    simp only [U,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_X,one_pow,mul_one]
  have drop : P.degree<H.degree := by
    rw [←dl]; exact degree_sub_lt_left (dl.trans dr.symm) (mul_ne_zero (C_ne_zero.mpr lcq) h0) eq
  by_cases p0 : P=0
  · refine ⟨1,U,0,?_,by simpa using (degree_ne_bot.mpr q0).bot_lt⟩
    simpa [P,sub_eq_zero] using p0
  obtain ⟨e,V,R,idR,degr⟩ := quotient Q P qpos
  refine ⟨e+1,C (Q.leadingCoeff^e)*U+V,R,?_,degr⟩
  rw [pow_succ,map_mul]
  dsimp [P] at idR
  linear_combination idR
termination_by H.natDegree
decreasing_by
  rw [degree_eq_natDegree p0,degree_eq_natDegree h0] at drop
  exact_mod_cast drop

theorem square_quotient (F H : ℤ[X]) (fpos : 0<F.natDegree) :
    ∃ (e : ℕ) (V R : ℤ[X]), 0 < F.leadingCoeff^(2*e) ∧
      C (F.leadingCoeff^(2*e))*H=F^2*V+R ∧ R.degree<(F^2).degree := by
  have f0 : F≠0 := by intro z; simp [z] at fpos
  obtain ⟨e,V,R,id,deg⟩ := quotient (F^2) H (by simp [natDegree_pow]; omega)
  refine ⟨e,V,R,?_,?_,deg⟩
  · rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr f0)) _
  · simpa [leadingCoeff_pow,pow_mul] using id

end IntegralRemainder
end

section
open Polynomial
open Filter
namespace SchinzelCarry396

/-- A separately assigned splitting prime supplies a root where both the
site factor and its squared-division quotient are units. -/
theorem choose_residue {K : Type*} [Field K] (s : Finset K) (f v : K[X])
    (fne : f≠0) (vne : v≠0) (small : (f*v).natDegree<s.card) :
    ∃ x∈s,f.eval x≠0 ∧ v.eval x≠0 := by
  classical
  by_contra! all
  have sub : s.val ⊆ (f*v).roots := by
    intro x hx
    apply (mem_roots (mul_ne_zero fne vne)).mpr
    change (f*v).eval x=0
    rw [eval_mul]
    by_cases hf : f.eval x=0
    · simp [hf]
    · simp [all x hx hf]
  exact (not_lt_of_ge (card_le_degree_of_subset_roots sub)) small
end SchinzelCarry396
end

section
/- An actual D-th root of unity at each private prime avoids both the site
factor and its integral division quotient. -/
open Polynomial Finset
namespace UnityCenters

private theorem root_count {p D : ℕ} [Fact p.Prime] (_dp : 0<D) (dv : D∣p-1) :
    (nthRootsFinset D (1:ZMod p)).card=D := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  have order : orderOf g=p-1 := by simpa [Nat.card_units,Nat.card_eq_fintype_card,Nat.totient_prime (Fact.out : p.Prime)] using hg
  have hg1 : IsPrimitiveRoot g (p-1) := order ▸ IsPrimitiveRoot.orderOf g
  obtain ⟨k,hk⟩ := dv
  have pk : 0<p-1 := by have := (Fact.out : p.Prime).one_lt; omega
  have kp : 0<k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
  have div : k∣p-1 := ⟨D,by rw [hk,mul_comm]⟩
  have h := hg1.pow_of_dvd kp.ne' div
  have eq : (p-1)/k=D := by rw [hk,Nat.mul_div_cancel _ kp]
  rw [eq] at h
  exact (IsPrimitiveRoot.coe_units_iff.mpr h).card_nthRootsFinset

theorem unit_center {p D : ℕ} [Fact p.Prime] (dp : 0<D) (dv : D∣p-1)
    (F V R : (ZMod p)[X]) (u : ZMod p) (un : u≠0) (fp : 0<F.natDegree)
    (small : 2*F.natDegree<D) (rem : R.natDegree<2*F.natDegree)
    (id : C u*(X^D-1)=F^2*V+R) :
    ∃ z : ZMod p, z^D=1 ∧ F.eval z≠0 ∧ V.eval z≠0 := by
  have degH : (C u*(X^D-1)).natDegree=D := by
    rw [natDegree_C_mul un,←C_1,natDegree_X_pow_sub_C]
  have eq : C u*(X^D-1)-R=F^2*V := by rw [id]; ring
  have deq : (F^2*V).natDegree=D := by
    have cmp : R.natDegree<(C u*(X^D-1)).natDegree := by rw [degH]; exact rem.trans small
    rw [←eq,natDegree_sub_eq_left_of_natDegree_lt cmp,degH]
  have fn : F≠0 := by intro zero; simp [zero] at fp
  have vn : V≠0 := by intro zero; simp [zero] at deq; omega
  rw [natDegree_mul (pow_ne_zero _ fn) vn,natDegree_pow] at deq
  have hc := root_count (p:=p) dp dv
  obtain ⟨z,hz,fu,vu⟩ := SchinzelCarry396.choose_residue (nthRootsFinset D (1:ZMod p)) F V fn vn
    (by rw [natDegree_mul fn vn,hc]; omega)
  exact ⟨z,(mem_nthRootsFinset dp 1).mp hz,fu,vu⟩

/-- The denominator of integral division, the degree of the reduced factor,
and the center all follow from actual divisibility of the original site. -/
theorem center_for_quotient {p D c i L : ℕ} [Fact p.Prime] (dp : 0<D) (dv : D∣p-1)
    (cone : (c:ZMod p)=1) (F : ℤ[X]) (fp : 0<F.natDegree) (small : 2*F.natDegree<D)
    (divides : F∣C (c:ℤ)*X^D-C ((1+i*L:ℕ):ℤ)) (e : ℕ) (V R : ℤ[X])
    (id : C (F.leadingCoeff^(2*e))*(C (c:ℤ)*X^D-1)=F^2*V+R) (degree : R.degree<(F^2).degree) :
      ∃ z : ZMod p, z^D=1 ∧
        (F.map (Int.castRingHom (ZMod p))).eval z≠0 ∧ (V.map (Int.castRingHom (ZMod p))).eval z≠0 ∧
          (F.leadingCoeff:ZMod p)≠0 := by
  let cast := Int.castRingHom (ZMod p)
  have cn : c≠0 := by intro z; simp [z] at cone
  have cz : (c:ℤ)≠0 := by exact_mod_cast cn
  have cap : (C ((1+i*L:ℕ):ℤ)).degree<(C (c:ℤ)*X^D).degree := by
    rw [degree_C_mul_X_pow _ cz]
    exact degree_C_le.trans_lt (by exact_mod_cast dp)
  have lc := leadingCoeff_dvd_leadingCoeff divides
  rw [leadingCoeff_sub_of_degree_lt cap,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_X,one_pow,mul_one] at lc
  have fu : cast F.leadingCoeff≠0 := by
    obtain ⟨k,hk⟩ := lc
    intro z
    have h := congrArg cast hk
    rw [map_mul,z,zero_mul] at h
    have c1 : cast (c:ℤ)=1 := by simpa [cast] using cone
    exact one_ne_zero (c1.symm.trans h)
  have degF : (F.map cast).natDegree=F.natDegree := natDegree_map_eq_iff.mpr (Or.inl fu)
  have nr : R.natDegree<2*F.natDegree := by
    by_cases rz : R=0
    · simp [rz]; omega
    · have zz : F^2≠0 := pow_ne_zero _ (by intro h; simp [h] at fp)
      rw [degree_eq_natDegree rz,degree_eq_natDegree zz] at degree
      rw [natDegree_pow] at degree
      exact_mod_cast degree
  have mapped := congrArg (Polynomial.map cast) id
  have c1 : cast (c:ℤ)=1 := by simpa [cast] using cone
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_sub,Polynomial.map_add,c1,map_one,one_mul] at mapped
  obtain ⟨z,root,fv,vv⟩ := unit_center dp dv (F.map cast) (V.map cast) (R.map cast) (cast (F.leadingCoeff^(2*e)))
    (by rw [map_pow]; exact pow_ne_zero _ fu) (by simpa [degF] using fp) (by simpa [degF] using small)
    (by rw [degF]; exact natDegree_map_le.trans_lt nr) mapped
  exact ⟨z,root,fv,vv,fu⟩

end UnityCenters
end

section
/- A common free-denominator tuple, with all initial admissibility,
low-degree and private-root data. -/
open Polynomial Finset
namespace RawCertificate

theorem tuple (W A : ℕ) (Ap : 0<A) : ∃ D : ℕ, 0<D ∧ D.Coprime A ∧ ∀ L : ℕ, 0<L →
    ∃ (c : ℕ) (fs : Finset ℤ[X]), 0<c ∧ Nat.ModEq L c 1 ∧
    (∏ i∈range W,(C (c:ℤ)*X^D-C ((1+i*L:ℕ):ℤ)))=
       C ((∏ i∈range W,(1+i*L):ℕ):ℤ)*(fs.prod id) ∧ fs.card≤W*D ∧
    SchinzelCondition fs ∧ ∀ F∈fs, BunyakovskyCondition F ∧ IsUnit (F.eval 0) ∧
      6*F.natDegree<D ∧ ∃ (e : ℕ) (V R : ℤ[X]), 0<F.leadingCoeff^(2*e) ∧
        C (F.leadingCoeff^(2*e))*(C (c:ℤ)*X^D-1)=F^2*V+R ∧ R.degree<(F^2).degree ∧
        ∀ p : ℕ, p.Prime → p∣L → D∣p-1 → ∃ z : ZMod p, z^D=1 ∧
          (F.map (Int.castRingHom (ZMod p))).eval z≠0 ∧ (V.map (Int.castRingHom (ZMod p))).eval z≠0 ∧
          (F.leadingCoeff:ZMod p)≠0 := by
  classical
  obtain ⟨D,Dp,avoid,coeffs⟩ := CyclotomicCertificate.coefficients_avoiding W A Ap
  refine ⟨D,Dp,avoid,?_⟩
  intro L Lp
  obtain ⟨c,cp,cm,each⟩ := coeffs L
  choose! q d qp dp vd thin ci using each
  let I := range W
  let b (i : ℕ) := 1+i*L
  let r (i : ℕ) := (q i)^(d i)
  let H (i : ℕ) : ℤ[X] := C (r i:ℤ)*X^D-1
  let site (i : ℕ) : ℤ[X] := C (c:ℤ)*X^D-C ((b i:ℕ):ℤ)
  let P := ∏ i∈I,H i
  have scale (i : ℕ) (hi : i∈I) : site i=C (b i:ℤ)*H i := by
    have rep : c=b i*r i := ci i (mem_range.mp hi)
    dsimp only [site,H]
    rw [rep,Nat.cast_mul,map_mul]
    ring
  have raw : (∏ i∈I,site i)=C ((∏ i∈I,b i:ℕ):ℤ)*P := by
    rw [show (∏ i∈I,site i)=∏ i∈I,C (b i:ℤ)*H i from prod_congr rfl scale,prod_mul_distrib,
      Nat.cast_prod,map_prod]
  have rp (i : ℕ) (hi : i∈I) : 0<r i := pow_pos (qp i (mem_range.mp hi)) _
  have degreeH (i : ℕ) (hi : i∈I) : (H i).natDegree=D := by
    have rz : (r i:ℤ)≠0 := by exact_mod_cast (rp i hi).ne'
    dsimp [H]
    rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_C_mul_X_pow _ _ rz]
    rw [natDegree_one,natDegree_C_mul_X_pow _ _ rz]; exact Dp
  have leading (i : ℕ) (hi : i∈I) : (H i).leadingCoeff=(r i:ℤ) := by
    have rz : (r i:ℤ)≠0 := by exact_mod_cast (rp i hi).ne'
    dsimp [H]
    rw [leadingCoeff_sub_of_degree_lt,leadingCoeff_C_mul_X_pow]
    rw [degree_one,degree_C_mul_X_pow _ rz]; exact_mod_cast Dp
  have lcP : 0<P.leadingCoeff := by
    rw [show P.leadingCoeff=∏ i∈I,(H i).leadingCoeff from leadingCoeff_prod _ _]
    exact prod_pos fun i hi => by rw [leading i hi]; exact_mod_cast rp i hi
  have degP : P.natDegree=W*D := by
    have nn (i : ℕ) (hi : i∈I) : H i≠0 := by intro z; have := degreeH i hi; simp [z] at this; omega
    rw [show P.natDegree=∑ i∈I,(H i).natDegree from natDegree_prod (s:=I) H nn]
    simp [sum_congr rfl degreeH,I]
  have u0 : IsUnit (P.eval 0) := by
    dsimp [P]
    rw [eval_prod]
    simpa [H,zero_pow Dp.ne'] using (isUnit_neg_one.pow I.card : IsUnit ((-1:ℤ)^I.card))
  have Pdv : P∣∏ i∈I,site i := raw ▸ dvd_mul_left _ _
  have dQ := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) Pdv
  have sq : Squarefree (P.map (Int.castRingHom ℚ)) := by
    apply Squarefree.squarefree_of_dvd _ (SeparatedSites.whole_squarefree (W:=W) Lp cp Dp)
    simpa [I,site,b,Polynomial.map_prod] using dQ
  obtain ⟨fs,prod,card,cand⟩ := PrimitiveTuple.extract P lcP u0 sq
  refine ⟨c,fs,cp,cm,by simpa only [prod] using raw,card.trans degP.le,?_,?_⟩
  · intro p hp
    refine ⟨0,?_⟩
    intro f hf
    have := (cand f hf).2.2
    exact fun h => (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).not_isUnit (isUnit_of_dvd_unit h this)
  intro F hf
  obtain ⟨bun,div,unit⟩ := cand F hf
  have irr := bun.2.1
  have fp : 0<F.natDegree := natDegree_pos_iff_degree_pos.mpr (by exact lt_of_lt_of_le (by norm_num) bun.1)
  obtain ⟨i,hi,fi⟩ := (irr.prime.dvd_finsetProd_iff site).mp (div.trans Pdv)
  have iw := mem_range.mp hi
  have low := CyclotomicCertificate.factors (qp i iw) (dp i iw) (show 0<1+i*L by omega)
    (vd i iw) Dp (thin i iw) (ci i iw) F irr fp fi
  obtain ⟨e,V,R,bp,id,deg⟩ := IntegralRemainder.square_quotient F (C (c:ℤ)*X^D-1) fp
  refine ⟨bun,unit,low,e,V,R,bp,id,deg,?_⟩
  intro p prime pl dd
  let : Fact p.Prime := ⟨prime⟩
  have cone := (ZMod.natCast_eq_natCast_iff c 1 p).mpr (cm.of_dvd pl)
  apply UnityCenters.center_for_quotient Dp dd (by simpa using cone) F fp (by omega) fi e V R id deg

end RawCertificate
end

section
/- Align the numerator modulo the requested endpoint divisor by one
ordinary first-order congruence that is independent of all private primes. -/
namespace EndpointAlignment

private theorem expansion (D : ℕ) (a v : ℤ) : ∃ k : ℤ,
    (1+a*v)^D=1+(D:ℤ)*a*v+a^2*k := by
  induction D with
  | zero => exact ⟨0,by simp⟩
  | succ D ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+(D:ℤ)*v^2+a*v*k,?_⟩
    rw [pow_succ,h,Nat.cast_succ]; ring

/-- For L=A*S the seed class fixes only T modulo A². The private-prime
centers are free subject to T^D=1 modulo S. -/
theorem prime_to_degree {D A S c : ℕ} (da : D.Coprime A) (cop : A.Coprime S)
    (cm : Nat.ModEq (A*S) c 1) :
    ∃ t₀ : ℤ, ∀ t : ℤ, (A:ℤ)^2∣t-t₀ → (S:ℤ)∣t^D-1 →
      ∃ n : ℤ, (c:ℤ)*t^D-1=((A:ℤ)*S)*n ∧ (A:ℤ)∣n+1 := by
  obtain ⟨x,y,bez⟩ := Nat.isCoprime_iff_coprime.mpr da
  have hc := Nat.modEq_iff_dvd.mp cm.symm
  push_cast at hc
  obtain ⟨h,ch⟩ := hc
  let B : ℤ := (S:ℤ)*h+S
  let v : ℤ := -x*B
  let t₀ : ℤ := 1+(A:ℤ)*v
  obtain ⟨k,eq⟩ := expansion D (A:ℤ) v
  have ca : (c:ℤ)=1+(A:ℤ)*S*h := by linarith
  have bv : B+(D:ℤ)*v=(A:ℤ)*y*B := by
    dsimp [v]
    linear_combination -B*bez
  have center : (A:ℤ)^2∣(c:ℤ)*t₀^D-1+(A:ℤ)*S := by
    refine ⟨(c:ℤ)*k+(S:ℤ)*h*D*v+y*B,?_⟩
    dsimp only [t₀]
    rw [eq]
    calc
      _ = (A:ℤ)*(B+(D:ℤ)*v)+(A:ℤ)^2*((c:ℤ)*k+(S:ℤ)*h*D*v) := by
        rw [ca]; dsimp [B]; ring
      _ = _ := by rw [bv]; ring
  refine ⟨t₀,?_⟩
  intro t row sroot
  have d := dvd_mul_of_dvd_right (row.trans (sub_dvd_pow_sub_pow t t₀ D)) (c:ℤ)
  have apos := dvd_add d center
  rw [show (c:ℤ)*(t^D-t₀^D)+((c:ℤ)*t₀^D-1+(A:ℤ)*S)=(c:ℤ)*t^D-1+(A:ℤ)*S by ring] at apos
  obtain ⟨k',hk⟩ := sroot
  have spos : (S:ℤ)∣(c:ℤ)*t^D-1+(A:ℤ)*S := by
    refine ⟨(c:ℤ)*k'+(A:ℤ)*h+A,?_⟩
    linear_combination (c:ℤ)*hk+ch
  obtain ⟨b,hb⟩ := (Nat.isCoprime_iff_coprime.mpr cop).pow_left.mul_dvd apos spos
  exact ⟨(A:ℤ)*b-1,by linear_combination hb,⟨b,by ring⟩⟩

end EndpointAlignment
end

section
/- Combine the private primes, the alignment class and a fixed integer
polynomial endpoint on one arithmetic progression. -/
open Polynomial Finset
namespace AssignedCenters

theorem assign {F : Type*} [DecidableEq F] (fs : Finset F) (S : Finset ℕ) (J D : ℕ)
    (cap : fs.card*J≤S.card) (works : (f : F) → (p : ℕ) → ZMod p → Prop)
    (possible : ∀ f∈fs, ∀ p∈S,∃ z : ZMod p, z^D=1 ∧ works f p z) :
    ∃ (owner : (↥fs × Fin J) ↪ ↥S) (z : (p : ℕ)→ZMod p),
      (∀ p∈S,(z p)^D=1) ∧ ∀ a : ↥fs × Fin J, works a.1.1 (owner a).1 (z (owner a).1) := by
  classical
  obtain ⟨owner⟩ := Function.Embedding.nonempty_of_card_le (α:=↥fs × Fin J) (β:=↥S) (by simpa using cap)
  let loc (p : ℕ) (hp : p∈S) := if h : ∃ a,owner a=⟨p,hp⟩ then
      (possible h.choose.1.1 h.choose.1.2 p hp).choose else 1
  let z (p : ℕ) := if hp : p∈S then loc p hp else 1
  refine ⟨owner,z,?_,?_⟩
  · intro p hp
    simp only [z,dif_pos hp,loc]
    split
    · rename_i h
      exact (possible h.choose.1.1 h.choose.1.2 p hp).choose_spec.1
    · simp
  · intro a
    have h : ∃ v,owner v=owner a := ⟨a,rfl⟩
    have eq : h.choose=a := owner.injective h.choose_spec
    simp only [z,dif_pos (owner a).2,loc,dif_pos h]
    have work := (possible h.choose.1.1 h.choose.1.2 (owner a).1 (owner a).2).choose_spec.2
    simpa only [eq] using work

private theorem divide_affine (D : ℕ) (c m a L : ℤ) (div : L∣m) (constant : L∣c*a^D-1) :
    ∃ E : ℤ[X], C c*(C m*X+C a)^D-1=C L*E := by
  let T : ℤ[X] := C m*X+C a
  have sub : C L∣T-C a := by
    dsimp [T]; rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (map_dvd C div) _
  have varying := dvd_mul_of_dvd_right (sub.trans (sub_dvd_pow_sub_pow T (C a) D)) (C c)
  have fixed : C L∣C c*(C a)^D-1 := by simpa only [map_sub,map_mul,map_pow,map_one] using map_dvd C constant
  have f := dvd_add varying fixed
  rw [show C c*(T^D-(C a)^D)+(C c*(C a)^D-1)=C c*T^D-1 by ring] at f
  exact f

theorem progression {D A c : ℕ} (S : Finset ℕ) (prime : ∀ p∈S,p.Prime)
    (ap : 0<A) (dp : 0<D) (cp : 0<c) (da : D.Coprime A) (cop : A.Coprime (S.prod id))
    (cm : Nat.ModEq (A*S.prod id) c 1) (z : (p : ℕ)→ZMod p) (roots : ∀ p∈S,(z p)^D=1) :
    ∃ (m : ℕ) (a : ℤ) (E : ℤ[X]), 0 < m ∧ E.natDegree=D ∧ 0<E.leadingCoeff ∧
      C (c:ℤ)*(C (m:ℤ)*X+C a)^D-1=C ((A*S.prod id:ℕ):ℤ)*E ∧
      (∀ t : ℤ, (A:ℤ)∣E.eval t+1) ∧
      ∀ (t : ℤ) (p : ℕ), p∈S → (((m:ℤ)*t+a:ℤ):ZMod p)=z p := by
  classical
  let s := S.prod id
  let m := A^2*s
  have sp : 0 < s := prod_pos fun p hp => (prime p hp).pos
  have mp : 0 < m := Nat.mul_pos (pow_pos ap _) sp
  have pd (p : ℕ) (hp : p∈S) : p∣s := dvd_prod_of_mem id hp
  have pair : Set.Pairwise (↑S : Set ℕ) (fun p q => p.Coprime q) :=
    fun p hp q hq ne => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne
  let r := Nat.chineseRemainderOfFinset (fun p => (z p).val) id S (fun p hp => (prime p hp).ne_zero) pair
  obtain ⟨u,uwork⟩ := EndpointAlignment.prime_to_degree da cop cm
  obtain ⟨x,y,bez⟩ := (Nat.isCoprime_iff_coprime.mpr cop).pow_left (m:=2)
  let a : ℤ := x*(A:ℤ)^2*r.val+y*(s:ℤ)*u
  have au : (A:ℤ)^2∣a-u := by refine ⟨x*((r.val:ℤ)-u),?_⟩; dsimp [a]; linear_combination u*bez
  have ar : (s:ℤ)∣a-(r.val:ℤ) := by refine ⟨y*(u-r.val),?_⟩; dsimp [a]; linear_combination (r.val:ℤ)*bez
  have ms : (s:ℤ)∣(m:ℤ) := by dsimp [m]; exact_mod_cast dvd_mul_left s (A^2)
  have ma : (A:ℤ)^2∣(m:ℤ) := by dsimp [m]; exact_mod_cast dvd_mul_right (A^2) s
  have row (t : ℤ) (p : ℕ) (hp : p∈S) : (((m:ℤ)*t+a:ℤ):ZMod p)=z p := by
    let : NeZero p := ⟨(prime p hp).ne_zero⟩
    have h := dvd_add (dvd_mul_of_dvd_left ms t) ar
    rw [show (m:ℤ)*t+(a-(r.val:ℤ))=(m:ℤ)*t+a-(r.val:ℤ) by ring] at h
    have full : (p:ℤ)∣(m:ℤ)*t+a-(r.val:ℤ) := (Int.natCast_dvd_natCast.mpr (pd p hp)).trans h
    have congr := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (Int.modEq_iff_dvd.mpr full)
    have rr := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (r.property p hp)
    change (r.val:ZMod p)=((z p).val:ZMod p) at rr
    rw [ZMod.natCast_zmod_val] at rr
    exact congr.symm.trans (by simpa using rr)
  have valid (t : ℤ) : ∃ n : ℤ, (c:ℤ)*((m:ℤ)*t+a)^D-1=((A:ℤ)*s)*n ∧ (A:ℤ)∣n+1 := by
    apply uwork
    · have hh := dvd_add (dvd_mul_of_dvd_left ma t) au
      rw [show (m:ℤ)*t+(a-u)=(m:ℤ)*t+a-u by ring] at hh
      exact hh
    · rw [Nat.cast_prod]
      apply Finset.prod_dvd_of_coprime
      · intro p hp q hq ne
        exact Nat.isCoprime_iff_coprime.mpr (pair hp hq ne)
      · intro p hp
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        push_cast
        have zr := roots p hp
        have hr := row t p hp
        push_cast at hr
        rw [hr,zr,sub_self]
  obtain ⟨n,h,hn⟩ := valid 0
  have dl : ((A:ℤ)*s)∣(m:ℤ) := by refine ⟨A,?_⟩; dsimp [m]; ring
  obtain ⟨E,poly⟩ := divide_affine D c m a ((A:ℤ)*s) dl ⟨n,by simpa using h⟩
  have Lz : (0:ℤ)<(A:ℤ)*s := by positivity
  have cz : (c:ℤ)≠0 := by exact_mod_cast cp.ne'
  have mz : (m:ℤ)≠0 := by exact_mod_cast mp.ne'
  let T : ℤ[X] := C (m:ℤ)*X+C a
  have dt : T.natDegree=1 := natDegree_linear mz
  have high : (C (c:ℤ)*T^D).natDegree=D := by rw [natDegree_C_mul cz,natDegree_pow,dt,mul_one]
  have sub : (1:ℤ[X]).degree<(C (c:ℤ)*T^D).degree := degree_lt_degree (by rw [natDegree_one,high]; exact dp)
  have deg := congrArg Polynomial.natDegree poly
  change (C (c:ℤ)*T^D-1).natDegree=(C ((A:ℤ)*s)*E).natDegree at deg
  rw [natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt sub),high,natDegree_C_mul Lz.ne'] at deg
  have lead := congrArg Polynomial.leadingCoeff poly
  change (C (c:ℤ)*T^D-1).leadingCoeff=(C ((A:ℤ)*s)*E).leadingCoeff at lead
  have ltT : T.leadingCoeff=(m:ℤ) := by
    rw [leadingCoeff,dt]; simp only [T,coeff_add,coeff_C_mul_X,coeff_C_succ,add_zero,if_true]
  rw [leadingCoeff_sub_of_degree_lt sub,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,ltT,
    leadingCoeff_mul,leadingCoeff_C] at lead
  have epos : 0<E.leadingCoeff := by
    have pos : (0:ℤ)<(c:ℤ)*(m:ℤ)^D := by positivity
    rw [lead] at pos
    exact pos_of_mul_pos_right pos Lz.le
  refine ⟨m,a,E,mp,deg.symm,epos,by simpa [s] using poly,?_,row⟩
  intro t
  obtain ⟨n',nh,pay⟩ := valid t
  have id := congrArg (eval t) poly
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one] at id
  rw [nh] at id
  have eq : n'=E.eval t := mul_left_cancel₀ Lz.ne' id
  simpa [eq] using pay

end AssignedCenters
end

section
/- Reserve distinct prime divisors of the common denominator before the
polynomial factors are known. -/
open Finset
namespace PrimeSupply

theorem reserve (D N seed B : ℕ) (dp : 0<D) (sp : 0<seed) :
    ∃ S : Finset ℕ, S.card=N ∧ ∀ p∈S, p.Prime ∧ B<p ∧ D∣p-1 ∧
      p∣seed*S.prod id ∧ (seed*S.prod id).factorization p=1 := by
  classical
  have supply (n : ℕ) : ∃ S : Finset ℕ, S.card=n ∧
      ∀ p∈S, p.Prime ∧ seed+B<p ∧ D∣p-1 := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,size,all⟩ := ih
      obtain ⟨p,prime,large,cong⟩ := Nat.exists_prime_gt_modEq_one (S.sup id+seed+B) dp.ne'
      have fresh : p∉S := fun h => by have := le_sup (f:=id) h; simp only [id_eq] at this; omega
      refine ⟨insert p S,by simp [fresh,size],?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl|old
      · exact ⟨prime,by omega,(Nat.modEq_iff_dvd' prime.one_le).mp cong.symm⟩
      · exact all q old
  obtain ⟨S,num,all⟩ := supply N
  refine ⟨S,num,?_⟩
  intro p hp
  obtain ⟨prime,large,dv⟩ := all p hp
  have old : ¬p∣seed := fun hd => by have := Nat.le_of_dvd sp hd; omega
  have rest : ¬p∣(S.erase p).prod id := by
    intro h
    obtain ⟨q,hq,pq⟩ := (prime.prime.dvd_finsetProd_iff id).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq prime (all q (mem_of_mem_erase hq)).1).mp pq
    exact (mem_erase.mp hq).1 eq.symm
  have positive : 0<(S.erase p).prod id := prod_pos fun q hq => (all q (mem_of_mem_erase hq)).1.pos
  have factor : S.prod id=p*(S.erase p).prod id := by
    conv_lhs => rw [←insert_erase hp,prod_insert (notMem_erase _ _)]
    rfl
  refine ⟨prime,by omega,dv, dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _,?_⟩
  rw [factor,Nat.factorization_mul sp.ne' (Nat.mul_pos prime.pos positive).ne',
    Nat.factorization_mul prime.ne_zero positive.ne']
  simp only [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd old,
    Nat.factorization_eq_zero_of_not_dvd rest,prime.factorization_self,add_zero,zero_add]

end PrimeSupply
end

section
/- A squarefree polynomial tuple and a single aligned endpoint progression
with a disjoint block of private primes for each actual factor. -/
open Polynomial Finset
namespace PreparedCertificate

theorem prepare (W A : ℕ) (ap : 0<A) :
    ∃ (D c m : ℕ) (a : ℤ) (S : Finset ℕ) (fs : Finset ℤ[X]) (E : ℤ[X])
      (V R : ℤ[X]→ℤ[X]) (e : ℤ[X]→ℕ) (own : (↥fs × Fin (256*D)) ↪ ↥S),
      let L := A*S.prod id
      let T : ℤ[X] := C (m:ℤ)*X+C a
      0<D ∧ 0 < m ∧ E.natDegree=D ∧ 0<E.leadingCoeff ∧
      C (c:ℤ)*T^D-1=C (L:ℤ)*E ∧ (∀ t : ℤ,(A:ℤ)∣E.eval t+1) ∧
      fs.card≤W*D ∧ SchinzelCondition fs ∧
      (∏ i∈range W,(C (L:ℤ)*(E-C (i:ℤ))))=
        C ((∏ i∈range W,(1+i*L):ℕ):ℤ)*∏ F∈fs,F.comp T ∧
      (∀ F∈fs, BunyakovskyCondition F ∧ IsUnit (F.eval 0) ∧ 6*F.natDegree<D ∧
        0<F.leadingCoeff^(2*e F) ∧ C (F.leadingCoeff^(2*e F))*(C (c:ℤ)*X^D-1)=F^2*V F+R F ∧
        (R F).degree<(F^2).degree) ∧
      ∀ k : ↥fs × Fin (256*D), let p := (own k).1
        p.Prime ∧ 256*D<p ∧ D∣p-1 ∧ L.factorization p=1 ∧
        ∀ t : ℤ, let v := ((T.eval t:ℤ):ZMod p)
          v^D=1 ∧ (k.1.1.map (Int.castRingHom (ZMod p))).eval v≠0 ∧
          ((V k.1.1).map (Int.castRingHom (ZMod p))).eval v≠0 ∧ (k.1.1.leadingCoeff:ZMod p)≠0 := by
  classical
  obtain ⟨D,Dp,da,raw⟩ := RawCertificate.tuple W A ap
  let J := 256*D
  obtain ⟨S,size,info⟩ := PrimeSupply.reserve D (W*D*J) A (J+A) Dp ap
  let L := A*S.prod id
  have all (p : ℕ) (hp : p∈S) := info p hp
  have cop : A.Coprime (S.prod id) := Nat.coprime_prod_right_iff.mpr fun p hp => by
    have h := all p hp
    exact (h.1.coprime_iff_not_dvd.mpr (fun dv => by have := Nat.le_of_dvd ap dv; omega)).symm
  have sp : 0<S.prod id := prod_pos fun p hp => (all p hp).1.pos
  obtain ⟨c,fs,cp,cm,product,cap,adm,good⟩ := raw L (Nat.mul_pos ap sp)
  have data (F : ℤ[X]) (hf : F∈fs) := (good F hf).2.2.2
  choose! e V R pos quot deg center using data
  let works := fun (F : ℤ[X]) (p : ℕ) (z : ZMod p) =>
    (F.map (Int.castRingHom (ZMod p))).eval z≠0 ∧ ((V F).map (Int.castRingHom (ZMod p))).eval z≠0 ∧
      (F.leadingCoeff:ZMod p)≠0
  obtain ⟨own,z,roots,chosen⟩ := AssignedCenters.assign fs S J D
    (size ▸ Nat.mul_le_mul_right J cap) works (fun F hf p hp =>
      center F hf p (all p hp).1 (all p hp).2.2.2.1 (all p hp).2.2.1)
  obtain ⟨m,a,E,mp,dd,ep,poly,align,row⟩ := AssignedCenters.progression S
    (fun p hp => (all p hp).1) ap Dp cp da cop cm z roots
  let T : ℤ[X] := C (m:ℤ)*X+C a
  refine ⟨D,c,m,a,S,fs,E,V,R,e,own,Dp,mp,dd,ep,poly,align,cap,adm,?_,?_,?_⟩
  · have specialized := congrArg (fun P : ℤ[X] => P.comp T) product
    simp only [Polynomial.prod_comp,sub_comp,mul_comp,C_comp,pow_comp,X_comp,id_eq] at specialized
    have shift (i : ℕ) : C (c:ℤ)*T^D-C ((1+i*L:ℕ):ℤ)=C (L:ℤ)*(E-C (i:ℤ)) := by
      change C (c:ℤ)*T^D-1=C (L:ℤ)*E at poly
      push_cast
      simp only [map_add,map_mul,map_one]
      linear_combination poly
    simpa only [shift] using specialized
  · intro F hf
    exact ⟨(good F hf).1,(good F hf).2.1,(good F hf).2.2.1,pos F hf,quot F hf,deg F hf⟩
  · intro k
    let p := (own k).1
    have hp : p∈S := (own k).2
    obtain ⟨prime,large,dv,_,one⟩ := all p hp
    refine ⟨prime,by omega,dv,one,?_⟩
    intro t
    have eq : ((T.eval t:ℤ):ZMod p)=z p := by simpa [T] using row t p hp
    rw [eq]
    exact ⟨roots p hp,chosen k⟩

end PreparedCertificate
end

section
/- Elementary selection in the residues at the independent private primes. -/
open Finset
namespace FinitePhase

theorem grid_pair {l D : ℕ} (Dpos : 0<D) (large : 256*D<l) (S : Finset ℕ)
    (grid : ∀ x∈S,x<l) (dense : l≤2*D*S.card) :
    ∃ a∈S,∃ b∈S, l≤128*D*(b-a) ∧ 16*(b-a)<l := by
  let k := S.card/32
  have lpos : 0<l := by omega
  have cardpos : 0<S.card := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at dense; omega
  have key : S.card<32*(k+1) := by dsimp [k]; omega
  have scale : l<64*D*(k+1) := by
    have v := Nat.mul_lt_mul_of_pos_left key (show 0<2*D by omega)
    nlinarith only [v,dense]
  have kpos : 0<k := by
    by_contra! h
    have kz : k=0 := by omega
    rw [kz] at scale
    omega
  have small : 16*k<S.card := by dsimp [k]; omega
  let bin (x : ℕ) := 16*x/l
  have bins (x : ℕ) (hx : x∈S) : bin x∈range 16 := by
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul lpos).mpr
    have := grid x hx; omega
  obtain ⟨j,hj,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to bins (by simpa using small)
  let I := S.filter (fun x=>bin x=j)
  have cnt : k<I.card := many
  have ne : I.Nonempty := card_pos.mp (by omega)
  let a := I.min' ne
  let b := I.max' ne
  have ha : a∈I := min'_mem _ _
  have hb : b∈I := max'_mem _ _
  have ab : a≤b := I.min'_le _ hb
  have sub : I⊆Icc a b := fun x hx => mem_Icc.mpr ⟨I.min'_le _ hx,I.le_max' _ hx⟩
  have width : k≤b-a := by have := card_le_card sub; rw [Nat.card_Icc] at this; omega
  have low : l≤128*D*(b-a) := by
    have h := Nat.mul_le_mul_left (64*D) (show k+1≤2*(b-a) by omega)
    nlinarith only [scale,h]
  obtain ⟨aS,aj⟩ := mem_filter.mp ha
  obtain ⟨bS,bj⟩ := mem_filter.mp hb
  refine ⟨a,aS,b,bS,low,?_⟩
  have va := Nat.div_mul_le_self (16*a) l
  change bin a*l≤16*a at va
  rw [aj] at va
  have vb : 16*b<(j+1)*l := (Nat.div_lt_iff_lt_mul lpos).mp (by change bin b<j+1; omega)
  rw [Nat.add_mul,one_mul] at vb
  omega

private theorem crossing {N : ℕ} (d : ℕ→ℝ) (B z : ℝ) (start : B≤z)
    (jumps : ∀ i<N, d i≤1/16) (reach : z≤B+∑i∈range N,d i) :
    ∃ k≤N, z≤B+∑i∈range k,d i ∧ B+∑i∈range k,d i≤z+1/16 := by
  induction N with
  | zero =>
    refine ⟨0,le_rfl,reach,?_⟩
    simp; linarith
  | succ N ih =>
    by_cases old : z≤B+∑i∈range N,d i
    · obtain ⟨k,hk,lo,hi⟩ := ih (fun i h => jumps i (Nat.lt_succ_of_lt h)) old
      exact ⟨k,by omega,lo,hi⟩
    · refine ⟨N+1,le_rfl,reach,?_⟩
      rw [sum_range_succ]
      linarith [jumps N (Nat.lt_succ_self _)]

theorem phase {D : ℕ} (hD : 0<D) (d : ℕ→ℝ) (B : ℝ)
    (delta : ∀ i<256*D, 1/(128*(D:ℝ))≤d i ∧ d i≤1/16) :
    ∃ (k : ℕ) (j : ℤ), k≤256*D ∧ 3/5≤B+(∑i∈range k,d i)-j ∧
      B+(∑i∈range k,d i)-j≤9/10 := by
  let j : ℤ := ⌈B-2/3⌉
  have lo : B≤(j:ℝ)+2/3 := by have := Int.le_ceil (B-2/3); dsimp [j]; linarith
  have hi : (j:ℝ)+2/3<B+1 := by have := Int.ceil_lt_add_one (B-2/3); dsimp [j]; linarith
  have tot : 2≤∑i∈range (256*D),d i := by
    have v := sum_le_sum (s:=range (256*D)) (fun i hi => (delta i (mem_range.mp hi)).1)
    have dz : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
    norm_num [nsmul_eq_mul,mul_assoc,div_eq_mul_inv,dz] at v
    exact v
  obtain ⟨k,hk,x,y⟩ := crossing d B ((j:ℝ)+2/3) lo (fun i hi => (delta i hi).2) (by linarith)
  exact ⟨k,j,hk,by linarith,by linarith⟩

end FinitePhase
end

section
/- At a private prime, two nonzero values can be selected in the correct
short interval uniformly in all coefficients of the phase polynomial. -/
open Polynomial Finset
namespace PrivatePrimePhase

theorem two_values {l D : ℕ} [Fact l.Prime] (large : 256*D<l)
    (F : (ZMod l)[X]) (d : 0<F.natDegree) (bound : F.natDegree≤D) :
    ∃ x y : ZMod l, F.eval x≠0 ∧ F.eval y≠0 ∧
      l≤128*D*((F.eval y).val-(F.eval x).val) ∧ 16*((F.eval y).val-(F.eval x).val)<l := by
  classical
  let U := univ.image (fun x : ZMod l => F.eval x)
  let S := U.erase 0
  let B := S.image ZMod.val
  have image (x : ZMod l) (_ : x∈univ) : F.eval x∈U := mem_image_of_mem _ (mem_univ x)
  have total : l≤U.card*D := by
    by_contra! small
    have cnt : U.card*D<(univ : Finset (ZMod l)).card := by simpa using small
    obtain ⟨z,_,fiber⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to image cnt
    have ne : F-C z≠0 := by
      rintro zero
      have eq := sub_eq_zero.mp zero
      simp [eq] at d
    have sub : (univ.filter (fun x : ZMod l => F.eval x=z)).val⊆(F-C z).roots := by
      intro x hx
      apply (mem_roots ne).mpr
      change (F-C z).eval x=0
      simp [(mem_filter.mp hx).2]
    have cap := card_le_degree_of_subset_roots sub
    rw [natDegree_sub_C] at cap
    omega
  have er : U.card≤S.card+1 := by
    by_cases z : 0∈U
    · exact (card_erase_add_one z).ge
    · simp [S,erase_eq_of_notMem z]
  have cardB : B.card=S.card := card_image_of_injective _ (ZMod.val_injective l)
  have pos : 0<S.card := by
    by_contra! h
    have sc : S.card=0 := by omega
    rw [sc] at er
    have h := Nat.mul_le_mul_right D er
    omega
  have dense : l≤2*D*B.card := by
    rw [cardB]
    have h := Nat.mul_le_mul_right D (show U.card≤2*S.card by omega)
    nlinarith only [h,total]
  have grid (v : ℕ) (hv : v∈B) : v<l := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact ZMod.val_lt x
  obtain ⟨a,ha,b,hb,lo,hi⟩ := FinitePhase.grid_pair (d.trans_le bound) large B grid dense
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨un,uU⟩ := mem_erase.mp hu
  obtain ⟨vn,vU⟩ := mem_erase.mp hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp uU
  obtain ⟨y,_,rfl⟩ := mem_image.mp vU
  exact ⟨x,y,un,vn,lo,hi⟩


/-- Independent choices at a finite list of primes place a translated sum in
the fixed upper-half interval with margin. Each polynomial value is a unit. -/
theorem simultaneous {D : ℕ} (dpos : 0<D) (l : ℕ→ℕ) (prime : ∀ i,(l i).Prime)
    (F : (i : ℕ)→(ZMod (l i))[X]) (large : ∀ i,256*D<l i)
    (degrees : ∀ i,0<(F i).natDegree ∧ (F i).natDegree≤D) (R : ℝ) :
    ∃ (w : (i : ℕ)→ZMod (l i)) (j : ℤ), (∀ i,(F i).eval (w i)≠0) ∧
      3/5≤R+(∑ i∈range (256*D), ((F i).eval (w i)).val/(l i:ℝ))-j ∧
      R+(∑ i∈range (256*D), ((F i).eval (w i)).val/(l i:ℝ))-j≤9/10 := by
  classical
  have choice (i : ℕ) := @two_values (l i) D ⟨prime i⟩ (large i) (F i) (degrees i).1 (degrees i).2
  choose x y xn yn lower upper using choice
  let a (i : ℕ) : ℝ := ((F i).eval (x i)).val/(l i:ℝ)
  let b (i : ℕ) : ℝ := ((F i).eval (y i)).val/(l i:ℝ)
  let delta (i : ℕ) := b i-a i
  have step (i : ℕ) (_ : i<256*D) : 1/(128*(D:ℝ))≤delta i ∧ delta i≤1/16 := by
    have big := lower i
    have short := upper i
    have lp := (prime i).pos
    have lt : ((F i).eval (x i)).val≤((F i).eval (y i)).val := by
      by_contra! h
      rw [Nat.sub_eq_zero_of_le h.le,mul_zero] at big
      omega
    have wide : (l i:ℝ)≤128*(D:ℝ)*(((F i).eval (y i)).val-(((F i).eval (x i)).val:ℝ)) := by
      have cast := (Nat.cast_le.mpr big : (l i:ℝ)≤_)
      push_cast [Nat.cast_sub lt] at cast; exact cast
    have slim := (Nat.cast_lt.mpr short : _<(l i:ℝ))
    push_cast [Nat.cast_sub lt] at slim
    have dz : (0:ℝ)<D := by exact_mod_cast dpos
    have lz : (0:ℝ)<l i := by exact_mod_cast lp
    dsimp [delta,b,a]
    rw [←sub_div]
    constructor
    · apply (div_le_div_iff₀ (by positivity) lz).mpr; linarith
    · apply (div_le_div_iff₀ lz (by norm_num)).mpr; linarith
  obtain ⟨k,j,cap,lo,hi⟩ := FinitePhase.phase dpos delta (R+∑i∈range (256*D),a i) step
  let w (i : ℕ) := if i<k then y i else x i
  have vals (i : ℕ) : ((F i).eval (w i)).val/(l i:ℝ)=a i+(if i<k then delta i else 0) := by
    by_cases h : i<k <;> simp [w,h,a,b,delta]
  have rangeEq : (range (256*D)).filter (fun i => i<k)=range k := by
    ext i; simp; omega
  have eq : (∑i∈range (256*D),((F i).eval (w i)).val/(l i:ℝ))=
      (∑i∈range (256*D),a i)+∑i∈range k,delta i := by
    simp_rw [vals]
    rw [sum_add_distrib,←Finset.sum_filter,rangeEq]
  refine ⟨w,j,?_,?_,?_⟩
  · intro i; by_cases h : i<k <;> simp [w,h,xn,yn]
  · rw [eq]; linarith
  · rw [eq]; linarith

end PrivatePrimePhase
end

section
/- Clear the common denominator in the private-phase sum and recover
the original simultaneous Chinese-remainder conditions on an integer. -/
open Polynomial Finset
namespace IntegerPhase

theorem clear_sum {D Q : ℕ} (dp : 0<D) (qp : 0<Q) (l : ℕ→ℕ)
    (prime : ∀ i,(l i).Prime) (large : ∀ i,256*D<l i)
    (div : ∀ i<256*D,l i∣Q) (P : (i : ℕ)→(ZMod (l i))[X])
    (degrees : ∀ i,0<(P i).natDegree ∧ (P i).natDegree≤D) (b : ℤ) :
    ∃ (w : (i : ℕ)→ZMod (l i)) (r : ℤ), (∀ i,(P i).eval (w i)≠0) ∧
      3*(Q:ℤ)≤5*r ∧ 10*r≤9*(Q:ℤ) ∧
      (Q:ℤ) ∣ b+(∑ i∈range (256*D),((Q/l i:ℕ):ℤ)*((P i).eval (w i)).val)-r := by
  classical
  obtain ⟨w,j,non,lo,hi⟩ := PrivatePrimePhase.simultaneous dp l prime P large degrees (b/Q)
  let C : ℤ := ∑ i∈range (256*D),((Q/l i:ℕ):ℤ)*((P i).eval (w i)).val
  let r : ℤ := b+C-j*Q
  have Qz : (0:ℝ)<Q := by exact_mod_cast qp
  have frac (i : ℕ) (hi : i∈range (256*D)) :
      ((Q/l i:ℕ):ℝ)*((P i).eval (w i)).val=(Q:ℝ)*(((P i).eval (w i)).val/(l i:ℝ)) := by
    have hz : (l i:ℝ)≠0 := by exact_mod_cast (prime i).ne_zero
    field_simp
    have eq : ((Q/l i:ℕ):ℝ)*(l i:ℝ)=Q := by exact_mod_cast Nat.div_mul_cancel (div i (mem_range.mp hi))
    linear_combination (((P i).eval (w i)).val:ℝ)*eq
  have e : (C:ℝ)=(Q:ℝ)*∑ i∈range (256*D),((P i).eval (w i)).val/(l i:ℝ) := by
    dsimp [C]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl frac
  have rr : (r:ℝ)=(Q:ℝ)*((b:ℝ)/Q+(∑ i∈range (256*D), ((P i).eval (w i)).val/(l i:ℝ))-j) := by
    dsimp only [r]; push_cast; rw [e]; field_simp
  refine ⟨w,r,non,?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left lo Qz.le
    rw [←rr] at h
    exact_mod_cast (show 3*(Q:ℝ)≤5*(r:ℝ) by linarith)
  · have h := mul_le_mul_of_nonneg_left hi Qz.le
    rw [←rr] at h
    exact_mod_cast (show 10*(r:ℝ)≤9*(Q:ℝ) by linarith)
  · refine ⟨j,?_⟩; change b+C-(b+C-j*Q)=Q*j; ring

end IntegerPhase
end

section
/- A positive integer cofactor can be chosen as an actual value F(w),
while w keeps a prescribed residual class away from the private moduli. -/
open Polynomial Finset
namespace CofactorPhase

private theorem parameter {n k : ℕ} (l : ℕ→ℕ) (pl : ∀ i,(l i).Prime)
    (sep : Set.Pairwise (range n : Set ℕ) (fun i j => (l i).Coprime (l j)))
    (cop : k.Coprime (∏i∈range n,l i)) (kp : 0<k)
    (v : (i : ℕ)→ZMod (l i)) (w₀ T : ℕ) :
    ∃ w : ℕ,T≤w ∧ Nat.ModEq k w w₀ ∧ ∀ i<n,(w:ZMod (l i))=v i := by
  let s := ∏ i∈range n,l i
  let r := Nat.chineseRemainderOfFinset (fun i=>(v i).val) l (range n) (fun i _=>(pl i).ne_zero) sep
  let a := Nat.chineseRemainder cop w₀ r.val
  have sp : 0 < s := prod_pos fun i _=> (pl i).pos
  refine ⟨a.val+k*s*T,?_,?_,?_⟩
  · have := Nat.le_mul_of_pos_left T (Nat.mul_pos kp sp); omega
  · have zero : Nat.ModEq k (k*s*T) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right k s) T)
    simpa using a.property.1.add zero
  intro i hi
  let : NeZero (l i) := ⟨(pl i).ne_zero⟩
  have ld : l i∣s := dvd_prod_of_mem l (mem_range.mpr hi)
  have zero : Nat.ModEq (l i) (k*s*T) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ld k) T)
  have cong := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (((a.property.2.of_dvd ld).trans (r.property i (mem_range.mpr hi))).add zero)
  simpa using cong

/-- q is the phase denominator. M is its nonprivate part and k is any
stronger nonprivate modulus on the argument. The given base numerator
promotes the local CRT terms to a single residue modulo q. -/
theorem choose_value {D q M k : ℕ} (dp : 0<D) (qp : 0<q) (kp : 0<k) (mk : M∣k)
    (l : ℕ→ℕ) (pl : ∀ i,(l i).Prime) (large : ∀ i,256*D<l i)
    (sep : Set.Pairwise (range (256*D) : Set ℕ) (fun i j => (l i).Coprime (l j)))
    (Kcop : k.Coprime (∏i∈range (256*D),l i)) (qeq : q=M*∏i∈range (256*D),l i)
    (F : ℤ[X]) (u : ℤ) (w₀ T : ℕ)
    (deg : ∀ i, let f := F.map (Int.castRingHom (ZMod (l i))); 0<f.natDegree ∧ 2*f.natDegree≤D)
    (unit : ∀ i, (u:ZMod (l i))≠0 ∧ ((q/l i:ℕ):ZMod (l i))≠0) :
    ∃ w : ℕ, T≤w ∧ Nat.ModEq k w w₀ ∧ (∀ i<256*D, ¬(l i:ℤ)∣F.eval (w:ℤ)) ∧
      3*(q:ℤ)≤5*((u*(F.eval (w:ℤ))^2)%q) ∧
      10*((u*(F.eval (w:ℤ))^2)%q)≤9*(q:ℤ) := by
  classical
  let I := range (256*D)
  let s := ∏i∈I,l i
  let (i : ℕ) : Fact (l i).Prime := ⟨pl i⟩
  let f (i : ℕ) := F.map (Int.castRingHom (ZMod (l i)))
  let coeff (i : ℕ) : ZMod (l i) := (u:ZMod (l i))/((q/l i:ℕ):ZMod (l i))
  let P (i : ℕ) := C (coeff i)*(f i)^2
  have degrees (i : ℕ) : 0<(P i).natDegree ∧ (P i).natDegree≤D := by
    have cu : coeff i≠0 := div_ne_zero (unit i).1 (unit i).2
    have eq : (P i).natDegree=2*(f i).natDegree := by dsimp [P]; rw [natDegree_C_mul cu,natDegree_pow]
    rw [eq]
    have dd := deg i
    change 0<(f i).natDegree ∧ 2*(f i).natDegree≤D at dd
    omega
  have sp : 0 < s := prod_pos fun i _=> (pl i).pos
  have Mcop : M.Coprime s := Kcop.coprime_dvd_left mk
  obtain ⟨x,y,bez⟩ := Nat.isCoprime_iff_coprime.mpr Mcop
  let b : ℤ := u*(F.eval (w₀:ℤ))^2*y*s
  have ls (i : ℕ) (hi : i∈I) : l i∣s := dvd_prod_of_mem l hi
  have lq (i : ℕ) (hi : i∈I) : l i∣q := qeq ▸ dvd_mul_of_dvd_right (ls i hi) M
  obtain ⟨v,r,non,lo,hi,phase⟩ := IntegerPhase.clear_sum dp qp l pl large
    (fun i h=>lq i (mem_range.mpr h)) P degrees b
  obtain ⟨w,wt,w0,rows⟩ := parameter l pl sep Kcop kp v w₀ T
  have eval_at (i : ℕ) (hi : i∈I) : ((F.eval (w:ℤ):ℤ):ZMod (l i))=(f i).eval (v i) := by
    rw [←rows i (mem_range.mp hi)]
    simp [f]
  have fu (i : ℕ) : (f i).eval (v i)≠0 := by
    intro z; apply non i; simp [P,z]
  let n : ℤ := u*(F.eval (w:ℤ))^2
  let val (i : ℕ) : ℤ := ((P i).eval (v i)).val
  let term (i : ℕ) : ℤ := ((q/l i:ℕ):ℤ)*val i
  have phase' : (q:ℤ)∣b+(∑i∈I,term i)-r := phase
  have zi (i : ℕ) (hi : i∈I) : (r:ZMod (l i))=(n:ZMod (l i)) := by
    let c := Int.castRingHom (ZMod (l i))
    have h : (l i:ℤ)∣b+(∑j∈I,term j)-r := (Int.natCast_dvd_natCast.mpr (lq i hi)).trans phase'
    have bz : c b=0 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (ls i hi)) _
    have sum : ∑j∈I,c (term j)=c (term i) := by
      apply sum_eq_single_of_mem i hi
      intro j hj ji
      have dl := (sep hj hi ji).mul_dvd_of_dvd_of_dvd (lq j hj) (lq i hi)
      have dif : l i∣q/l j := (Nat.dvd_div_iff_mul_dvd (lq j hj)).mpr (by simpa [mul_comm] using dl)
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr dif) _
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    change c (b+(∑j∈I,term j)-r)=0 at eq
    rw [map_sub,map_add,bz,zero_add,map_sum,sum,sub_eq_zero] at eq
    change c r=c n
    rw [←eq]
    change (((((q/l i:ℕ):ℤ)*((P i).eval (v i)).val:ℤ):ZMod (l i)))=(((u*(F.eval (w:ℤ))^2:ℤ):ZMod (l i)))
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [eval_at i hi]
    simp only [P,eval_mul,eval_C,eval_pow,coeff]
    field_simp [(unit i).2]
  have mi : (M:ℤ)∣b-n := by
    have cong : (M:ℤ)∣(w:ℤ)-(w₀:ℤ) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (w0.of_dvd mk).symm)
    have fd := cong.trans (Polynomial.sub_dvd_eval_sub (w:ℤ) (w₀:ℤ) F)
    have delta := dvd_mul_of_dvd_right (fd.trans (sub_dvd_pow_sub_pow _ _ 2)) u
    obtain ⟨v',hv⟩ := delta
    refine ⟨-u*(F.eval (w₀:ℤ))^2*x-v',?_⟩
    dsimp [b,n]; linear_combination u*(F.eval (w₀:ℤ))^2*bez-hv
  have md : M∣q := qeq ▸ dvd_mul_right M s
  have rM : (M:ℤ)∣r-n := by
    have sm : (M:ℤ)∣∑i∈I,term i := by
      apply Finset.dvd_sum
      intro i hin
      have v : M∣q/l i := (Nat.dvd_div_iff_mul_dvd (lq i hin)).mpr (by
        rw [qeq,mul_comm (l i) M]; exact mul_dvd_mul_left M (ls i hin))
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr v) _
    have hh := dvd_sub (dvd_add mi sm) ((Int.natCast_dvd_natCast.mpr md).trans phase')
    rw [show (b-n)+(∑i∈I,term i)-(b+(∑i∈I,term i)-r)=r-n by ring] at hh
    exact hh
  have rS : (s:ℤ)∣r-n := by
    change ((∏i∈I,l i:ℕ):ℤ) ∣ r-n
    rw [Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime (fun i hi j hj ne => Nat.isCoprime_iff_coprime.mpr (sep hi hj ne))
    intro i hi
    exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (zi i hi).symm)
  have rq := (Nat.isCoprime_iff_coprime.mpr Mcop).mul_dvd rM rS
  have qcast : (q:ℤ)=(M:ℤ)*s := by exact_mod_cast qeq
  rw [←qcast] at rq
  have bound : 0≤r ∧ r<(q:ℤ) := by
    have qp' : (0:ℤ)<q := by positivity
    omega
  have eq : n%(q:ℤ)=r := calc
    _ = r%(q:ℤ) := (Int.modEq_iff_dvd.mpr rq : n≡r [ZMOD (q:ℤ)])
    _ = r := Int.emod_eq_of_lt bound.1 bound.2
  refine ⟨w,wt,w0,?_,by change 3*(q:ℤ)≤5*(n%q); rw [eq]; exact lo,by change 10*(n%q)≤9*(q:ℤ); rw [eq]; exact hi⟩
  intro i hin dvd
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd
  rw [eval_at i (mem_range.mpr hin)] at z
  exact fu i z

end CofactorPhase
end

section
/- Choose the extra parts of the cofactors pairwise coprime and make the
resulting parameter constraints simultaneous on one further progression. -/
open Finset
namespace FreshCofactors

theorem extra_part {g h k P : ℕ} (gp : 0<g) (hp : 0<h) (private_unit : h.Coprime P)
    (fixed : ((g*k:ℕ):ℤ)∣(h:ℤ)-(g:ℤ)) :
    ∃ u : ℕ, 0<u ∧ h=g*u ∧ u.Coprime (k*P) := by
  obtain ⟨b,hb⟩ := fixed
  push_cast at hb
  let v : ℤ := 1+k*b
  have eq : (h:ℤ)=(g:ℤ)*v := by dsimp [v]; linear_combination hb
  have vp : 0<v := pos_of_mul_pos_right (eq ▸ (by exact_mod_cast hp : (0:ℤ)<h)) (by positivity)
  let u := v.toNat
  have cast : (u:ℤ)=v := Int.toNat_of_nonneg vp.le
  have prod : h=g*u := by exact_mod_cast (show (h:ℤ)=g*(u:ℤ) by rw [cast,eq])
  have up : 0<u := by dsimp [u]; omega
  have uk : u.Coprime k := Nat.isCoprime_iff_coprime.mp ⟨1,-b,by rw [cast]; dsimp [v]; ring⟩
  have priv := private_unit.coprime_dvd_left (show u∣h by rw [prod]; exact dvd_mul_left _ _)
  exact ⟨u,up,prod,Nat.coprime_mul_iff_right.mpr ⟨uk,priv⟩⟩

theorem family {ι : Type*} [DecidableEq ι] (S : Finset ι) (B : ℕ) (good : ι→ℕ→Prop)
    (pick : ∀ i∈S,∀ old : ℕ,0<old → old.Coprime B →
      ∃ u : ℕ,0<u ∧ u.Coprime B ∧ u.Coprime old ∧ good i u) :
    ∃ u : ι→ℕ, (∀ i∈S,0<u i ∧ (u i).Coprime B ∧ good i (u i)) ∧
      Set.Pairwise (↑S : Set ι) (fun i j => (u i).Coprime (u j)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _=>1,by simp,by simp⟩
  | insert i S fresh ih =>
    obtain ⟨u,data,pair⟩ := ih (fun j hj => pick j (mem_insert_of_mem hj))
    let old := ∏j∈S,u j
    have op : 0<old := prod_pos fun j hj => (data j hj).1
    have oc : old.Coprime B := Nat.coprime_prod_left_iff.mpr fun j hj => (data j hj).2.1
    obtain ⟨v,vp,vb,vo,vg⟩ := pick i (mem_insert_self _ _) old op oc
    let f (j : ι) := if j=i then v else u j
    have each (j : ι) (hj : j∈S) : v.Coprime (u j) := (Nat.coprime_prod_right_iff.mp vo) j hj
    refine ⟨f,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|old
      · simpa [f] using And.intro vp (And.intro vb vg)
      · have ne : j≠i := fun e=>fresh (e ▸ old)
        simpa [f,ne] using data j old
    · intro j hj k hk ne
      rcases mem_insert.mp hj with rfl|oj <;> rcases mem_insert.mp hk with rfl|ok
      · exact (ne rfl).elim
      · simpa [f,ne.symm] using each k ok
      · simpa [f,ne] using (each j oj).symm
      · have nj : j≠i := fun e=>fresh (e ▸ oj)
        have nk : k≠i := fun e=>fresh (e ▸ ok)
        simpa [f,nj,nk] using pair oj ok ne

theorem common_row {ι : Type*} [DecidableEq ι] (S : Finset ι) (u w : ι→ℕ)
    (B v m : ℕ) (a : ℤ) (bp : 0<B) (mb : m∣B)
    (up : ∀ i∈S,0<u i ∧ (u i).Coprime B)
    (pair : Set.Pairwise (↑S : Set ι) (fun i j => (u i).Coprime (u j))) :
    ∃ C z : ℕ, 0<C ∧ ∀ t : ℤ, let y : ℤ := (C:ℤ)*t+z
      (B:ℤ)∣y-v ∧ ∀ i∈S,(u i:ℤ)^2∣(m:ℤ)*y+a-w i := by
  classical
  let n (i : ι) := (u i)^2
  have np (i : ι) (hi : i∈S) : 0<n i := pow_pos (up i hi).1 _
  have pp : Set.Pairwise (↑S : Set ι) (fun i j => (n i).Coprime (n j)) :=
    fun _ hi _ hj ne => ((pair hi hj ne).pow_left 2).pow_right 2
  have avoid (i : ι) (hi : i∈S) : m.Coprime (n i) :=
    (((up i hi).2.symm).coprime_dvd_left mb).pow_right 2
  have inverse (i : ι) (hi : i∈S) : ∃ r : ℕ,(n i:ℤ)∣(m:ℤ)*r+a-w i := by
    obtain ⟨b,c,bez⟩ := Nat.isCoprime_iff_coprime.mpr (avoid i hi)
    let x := b*((w i:ℤ)-a)
    let r := (x%(n i:ℤ)).toNat
    have nz : (n i:ℤ)≠0 := by exact_mod_cast (np i hi).ne'
    have rc : (r:ℤ)=x%(n i:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ nz)
    have diff : (n i:ℤ)∣(r:ℤ)-x := by
      rw [rc]; apply Int.modEq_iff_dvd.mp; exact (Int.emod_emod _ _).symm
    obtain ⟨k,h⟩ := diff
    refine ⟨r,(m:ℤ)*k-c*((w i:ℤ)-a),?_⟩
    dsimp [x] at h
    linear_combination (m:ℤ)*h+((w i:ℤ)-a)*bez
  choose! r congr using inverse
  let crt := Nat.chineseRemainderOfFinset r n S (fun i hi=>(np i hi).ne') pp
  let N := ∏ i∈S,n i
  have Np : 0<N := prod_pos np
  have co : B.Coprime N := Nat.coprime_prod_right_iff.mpr fun i hi => ((up i hi).2.symm).pow_right 2
  let z := Nat.chineseRemainder co v crt.val
  let C := B*N
  have full (t : ℤ) : (C:ℤ)∣((C:ℤ)*t+z.val)-(z.val:ℤ) := by simp
  refine ⟨C,z.val,Nat.mul_pos bp Np,?_⟩
  intro t
  have reduce (h q : ℕ) (hC : h∣C) (zh : Nat.ModEq h z.val q) :
      (h:ℤ)∣((C:ℤ)*t+z.val)-(q:ℤ) := by
    have first := (Int.natCast_dvd_natCast.mpr hC).trans (full t)
    have second := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr zh.symm)
    have h := dvd_add first second
    rw [show ((C:ℤ)*t+z.val-(z.val:ℤ))+((z.val:ℤ)-q)=(C:ℤ)*t+z.val-q by ring] at h
    exact h
  refine ⟨reduce B v (dvd_mul_right B N) z.property.1,?_⟩
  intro i hi
  have ni : n i∣N := dvd_prod_of_mem n hi
  have rel := reduce (n i) (r i) (dvd_mul_of_dvd_right ni B) ((z.property.2.of_dvd ni).trans (crt.property i hi))
  obtain ⟨k,hk⟩ := rel
  obtain ⟨d,hd⟩ := congr i hi
  refine ⟨(m:ℤ)*k+d,?_⟩
  dsimp only [n] at hk hd
  push_cast at hk hd
  linear_combination (m:ℤ)*hk+hd

end FreshCofactors
end

section
/- An arbitrary forbidden coprime factor can be carried through the
selection of the actual positive cofactor. -/
open Polynomial Finset
namespace CofactorOracle

theorem one {D q b T w₀ G U : ℕ} (dp : 0<D) (qp : 0<q) (up : 0<U) (gp : 0<G)
    (l : ℕ→ℕ) (pl : ∀ i,(l i).Prime) (large : ∀ i,256*D<l i)
    (sep : Set.Pairwise (range (256*D) : Set ℕ) (fun i j => (l i).Coprime (l j)))
    (F : ℤ[X]) (v : ℤ) (actual : F.eval (w₀:ℤ)=(G:ℤ)) (positive : ∀ w≥T,0<F.eval (w:ℤ))
    (deg : ∀ i, let f := F.map (Int.castRingHom (ZMod (l i))); 0<f.natDegree ∧ 2*f.natDegree≤D)
    (unit : ∀ i, (v:ZMod (l i))≠0 ∧ ((q/l i:ℕ):ZMod (l i))≠0)
    (qeq : q=b*∏i∈range (256*D),l i)
    (cop : (G*b*U).Coprime (∏i∈range (256*D),l i)) :
    ∃ w h u : ℕ, T≤w ∧ 0<h ∧ 0<u ∧ F.eval (w:ℤ)=(h:ℤ) ∧ h=G*u ∧
      u.Coprime (U*∏i∈range (256*D),l i) ∧
      3*(q:ℤ)≤5*((v*(h:ℤ)^2)%q) ∧ 10*((v*(h:ℤ)^2)%q)≤9*(q:ℤ) := by
  classical
  let S := range (256*D)
  let P := ∏i∈S,l i
  let k := G*b*U
  have bp : 0<b := by
    by_contra! h; have bz : b=0 := Nat.eq_zero_of_le_zero h
    rw [bz,zero_mul] at qeq; omega
  have kp : 0<k := Nat.mul_pos (Nat.mul_pos gp bp) up
  have kb : b∣k := dvd_mul_of_dvd_left (dvd_mul_left b G) U
  obtain ⟨w,wt,cong,nodiv,lo,hi⟩ := CofactorPhase.choose_value dp qp kp kb l pl large sep cop qeq F v w₀ T deg unit
  have fw := positive w wt
  let h := (F.eval (w:ℤ)).natAbs
  have hz : (h:ℤ)=F.eval (w:ℤ) := Int.natAbs_of_nonneg fw.le
  have hp : 0<h := by exact_mod_cast (hz ▸ fw : (0:ℤ)<h)
  have priv : h.Coprime P := Nat.coprime_prod_right_iff.mpr fun i he => by
    apply Nat.Coprime.symm
    apply (pl i).coprime_iff_not_dvd.mpr
    intro pd
    exact nodiv i (mem_range.mp he) (hz ▸ Int.natCast_dvd_natCast.mpr pd)
  have dvdK := (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr cong.symm)).trans
    (Polynomial.sub_dvd_eval_sub (w:ℤ) (w₀:ℤ) F)
  have gu : G*U∣k := ⟨b,by dsimp [k]; ring⟩
  rw [actual,←hz] at dvdK
  obtain ⟨u,pu,hu,co⟩ := FreshCofactors.extra_part gp hp priv ((Int.natCast_dvd_natCast.mpr gu).trans dvdK)
  exact ⟨w,h,u,wt,hp,pu,hz.symm,hu,co,by simpa [hz] using lo,by simpa [hz] using hi⟩

end CofactorOracle
end

section
/- The cofactor phase choices for a whole tuple can share one baseline,
including its private prime divisors, and have pairwise coprime new parts. -/
open Polynomial Finset
namespace CofactorFamilies

theorem choose {ι : Type*} [DecidableEq ι] (S : Finset ι) {B D T w₀ : ℕ}
    (bp : 0<B) (dp : 0<D) (F : ι→ℤ[X]) (v : ι→ℤ) (G q b : ι→ℕ) (l : ι→ℕ→ℕ)
    (gp : ∀ j∈S,0<G j) (qp : ∀ j∈S,0<q j)
    (at_center : ∀ j∈S,(F j).eval (w₀:ℤ)=(G j:ℤ))
    (pos : ∀ j∈S,∀ w≥T,0<(F j).eval (w:ℤ))
    (primes : ∀ j∈S,∀ i,(l j i).Prime ∧ 256*D<l j i)
    (pair : ∀ j∈S,Set.Pairwise (range (256*D):Set ℕ) (fun i k => (l j i).Coprime (l j k)))
    (deg : ∀ j∈S,∀ i,let f := (F j).map (Int.castRingHom (ZMod (l j i)))
      0<f.natDegree ∧ 2*f.natDegree≤D)
    (unit : ∀ j∈S,∀ i,(v j:ZMod (l j i))≠0 ∧ ((q j/l j i:ℕ):ZMod (l j i))≠0)
    (base : ∀ j∈S, let P := ∏i∈range (256*D),l j i
        P∣B ∧ q j=b j*P ∧ (G j*b j).Coprime P) :
    ∃ w u : ι→ℕ, (∀ j∈S,T≤w j ∧ 0<u j ∧ (u j).Coprime B ∧
      (F j).eval (w j:ℤ)=(G j:ℤ)*u j ∧
      3*(q j:ℤ)≤5*((v j*((G j:ℤ)*u j)^2)%q j) ∧
      10*((v j*((G j:ℤ)*u j)^2)%q j)≤9*(q j:ℤ)) ∧
      Set.Pairwise (↑S:Set ι) (fun j k => (u j).Coprime (u k)) := by
  classical
  let good (j : ι) (u : ℕ) := ∃ w : ℕ,T≤w ∧ (F j).eval (w:ℤ)=(G j:ℤ)*u ∧
    3*(q j:ℤ)≤5*((v j*((G j:ℤ)*u)^2)%q j) ∧ 10*((v j*((G j:ℤ)*u)^2)%q j)≤9*(q j:ℤ)
  have pick (j : ι) (hj : j∈S) (old : ℕ) (op : 0<old) (oc : old.Coprime B) :
      ∃ u,0<u ∧ u.Coprime B ∧ u.Coprime old ∧ good j u := by
    let P := ∏i∈range (256*D),l j i
    let ex := B.primeFactors.filter (fun p=>¬p∣P)
    let N := ex.prod id
    have np : 0<N := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    have nc : N.Coprime P := Nat.coprime_prod_left_iff.mpr fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
    have ocp : old.Coprime P := oc.coprime_dvd_right (base j hj).1
    have cop := Nat.coprime_mul_iff_left.mpr ⟨(base j hj).2.2,Nat.coprime_mul_iff_left.mpr ⟨nc,ocp⟩⟩
    obtain ⟨w,h,u,wt,_,up,fw,hh,uc,lo,hi⟩ := CofactorOracle.one dp (qp j hj)
      (Nat.mul_pos np op) (gp j hj) (l j) (fun i=>(primes j hj i).1) (fun i=>(primes j hj i).2)
      (pair j hj) (F j) (v j) (at_center j hj) (pos j hj) (deg j hj) (unit j hj)
      (base j hj).2.1 cop
    have parts := Nat.coprime_mul_iff_right.mp uc
    have pieces := Nat.coprime_mul_iff_right.mp parts.1
    have ub : u.Coprime B := by
      apply Nat.coprime_of_dvd
      intro p prime pu pb
      by_cases pp : p∣P
      · exact Nat.not_coprime_of_dvd_of_dvd prime.one_lt pu pp parts.2
      · have mem : p∈ex := mem_filter.mpr ⟨prime.mem_primeFactors pb bp.ne',pp⟩
        exact Nat.not_coprime_of_dvd_of_dvd prime.one_lt pu (dvd_prod_of_mem id mem) pieces.1
    refine ⟨u,up,ub,pieces.2,w,wt,?_,?_,?_⟩
    · simpa [hh] using fw
    · simpa [hh] using lo
    · simpa [hh] using hi
  obtain ⟨u,each,sep⟩ := FreshCofactors.family S B good pick
  choose! w wt using fun j hj => (each j hj).2.2
  exact ⟨w,u,fun j hj=>⟨(wt j hj).1,(each j hj).1,(each j hj).2.1,(wt j hj).2⟩,sep⟩

end CofactorFamilies
end

section
/- Read the private block of a prepared factor as the squarefree part of
its actual phase denominator. -/
open Polynomial Finset
namespace PrivateBlocks

theorem unpack {D L G c : ℕ} (dp : 0<D) (lp : 0<L) (cp : 0<c)
    (F : ℤ[X]) (v : ℤ) (fd : 0<F.natDegree) (small : 2*F.natDegree≤D)
    (p : Fin (256*D)→ℕ) (pinj : Function.Injective p)
    (input : ∀ j, (p j).Prime ∧ 256*D<p j ∧ L.factorization (p j)=1 ∧
      ¬p j∣c ∧ ¬p j∣G ∧ (v:ZMod (p j))≠0 ∧ (F.leadingCoeff:ZMod (p j))≠0) :
    ∃ (l : ℕ→ℕ) (b : ℕ),
      (∀ i,(l i).Prime ∧ 256*D<l i) ∧
      Set.Pairwise (range (256*D):Set ℕ) (fun i k=>(l i).Coprime (l k)) ∧
      (∀ i,let f := F.map (Int.castRingHom (ZMod (l i))); 0<f.natDegree ∧ 2*f.natDegree≤D) ∧
      (∀ i,(v:ZMod (l i))≠0 ∧ ((L*c/l i:ℕ):ZMod (l i))≠0) ∧
      let P := ∏i∈range (256*D),l i
      P∣L ∧ L*c=b*P ∧ (G*b).Coprime P := by
  classical
  let J := 256*D
  have jp : 0<J := Nat.mul_pos (by decide) dp
  let j (i : ℕ) : Fin J := ⟨i%J,Nat.mod_lt _ jp⟩
  let l (i : ℕ) := p (j i)
  let q := L*c
  let S := range J
  let P := ∏i∈S,l i
  have prime (i : ℕ) : (l i).Prime := (input (j i)).1
  have pd (i : ℕ) : l i∣L := by
    by_contra h
    exact one_ne_zero ((input (j i)).2.2.1.symm.trans (Nat.factorization_eq_zero_of_not_dvd h))
  have sep : Set.Pairwise (↑S:Set ℕ) (fun i k=>(l i).Coprime (l k)) := by
    intro i hi k hk ne
    apply (prime i).coprime_iff_not_dvd.mpr
    intro h
    have eq := congrArg Fin.val (pinj ((Nat.prime_dvd_prime_iff_eq (prime i) (prime k)).mp h))
    exact ne (by simpa [j,Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hk)] using eq)
  have PL : P∣L := Finset.prod_dvd_of_isRelPrime (fun _ hi _ hk ne =>
    Nat.coprime_iff_isRelPrime.mp (sep hi hk ne)) (fun i _ => pd i)
  have pq : P∣q := PL.trans (dvd_mul_right L c)
  let b := q/P
  have qb : q=b*P := (Nat.div_mul_cancel pq).symm
  have qp : 0<q := Nat.mul_pos lp cp
  have only (i : ℕ) : ¬(l i)^2∣q := by
    intro dvd
    have two := ((prime i).pow_dvd_iff_le_factorization qp.ne').mp dvd
    dsimp only [q] at two
    rw [Nat.factorization_mul lp.ne' cp.ne',Finsupp.add_apply,
      (input (j i)).2.2.1,Nat.factorization_eq_zero_of_not_dvd (input (j i)).2.2.2.1] at two
    omega
  have quotient (i : ℕ) : ¬l i∣q/l i := by
    intro d
    have mult := mul_dvd_mul_right d (l i)
    have rel : l i∣q := (pd i).trans (dvd_mul_right L c)
    exact only i (by simpa [pow_two,Nat.div_mul_cancel rel] using mult)
  have bc : b.Coprime P := Nat.coprime_prod_right_iff.mpr fun i hi => by
    apply Nat.Coprime.symm
    apply (prime i).coprime_iff_not_dvd.mpr
    intro dv
    exact only i (qb ▸ (by simpa [pow_two] using mul_dvd_mul dv (dvd_prod_of_mem l hi) : (l i)^2∣b*P))
  have gc : G.Coprime P := Nat.coprime_prod_right_iff.mpr fun i _ =>
    ((prime i).coprime_iff_not_dvd.mpr (input (j i)).2.2.2.2.1).symm
  refine ⟨l,b,fun i=>⟨prime i,(input (j i)).2.1⟩,sep,?_,?_,PL,qb,Nat.coprime_mul_iff_left.mpr ⟨gc,bc⟩⟩
  · intro i
    let : Fact (l i).Prime := ⟨prime i⟩
    have deg : (F.map (Int.castRingHom (ZMod (l i)))).natDegree=F.natDegree :=
      natDegree_map_eq_iff.mpr (Or.inl (input (j i)).2.2.2.2.2.2)
    exact ⟨deg ▸ fd,deg ▸ small⟩
  · intro i
    exact ⟨(input (j i)).2.2.2.2.2.1,fun z=>quotient i ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩

end PrivateBlocks
end

section
/- A finite integer accounts for every prime at which two distinct
positive-leading primitive candidates can vanish at the same integer. -/
open Polynomial Finset
namespace ExceptionalDivisors

theorem distinct {f g : ℤ[X]} (bf : BunyakovskyCondition f) (bg : BunyakovskyCondition g)
    (ne : f≠g) : f.resultant g≠0 ∧ ∀ (x p : ℤ), p∣f.eval x → p∣g.eval x → p∣f.resultant g := by
  let cast := Int.castRingHom ℚ
  have inj : Function.Injective cast := by intro a b h; change (a:ℚ)=(b:ℚ) at h; exact_mod_cast h
  have fd : 0<f.natDegree := natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) bf.1)
  have fprim := bf.2.1.isPrimitive fd.ne'
  have irr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast fprim).mp bf.2.1
  have cop : IsCoprime (f.map cast) (g.map cast) := by
    rcases irr.isCoprime_or_dvd (g.map cast) with h|dvd
    · exact h
    have zd := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast f g fprim).mpr dvd
    have assoc := bf.2.1.associated_of_dvd bg.2.1 zd
    have nf : normalize f=f := by simp [normalize_apply,Int.normUnit_eq,bf.2.2.le]
    have ng : normalize g=g := by simp [normalize_apply,Int.normUnit_eq,bg.2.2.le]
    exact (ne (by simpa [nf,ng] using normalize_eq_normalize_iff_associated.mpr assoc)).elim
  have res : (f.map cast).resultant (g.map cast)≠0 := fun z => ((resultant_eq_zero_iff.mp z).2 cop).elim
  refine ⟨?_,?_⟩
  · intro z; apply res
    simp only [natDegree_map_eq_of_injective inj,resultant_map_map,z,map_zero]
  · intro x p fx gx
    obtain ⟨U,V,_,_,e⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (Or.inl fd.ne')
    have eval := congrArg (Polynomial.eval x) e
    rw [eval_add,eval_mul,eval_mul,eval_C] at eval
    exact eval ▸ dvd_add (dvd_mul_of_dvd_left fx _) (dvd_mul_of_dvd_left gx _)

theorem finite_exception (fs : Finset ℤ[X]) (bun : ∀ f∈fs,BunyakovskyCondition f) :
    ∃ M : ℕ, 0 < M ∧ ∀ (p : ℕ), ¬p∣M → ∀ (x : ℤ) (f g : ℤ[X]), f∈fs → g∈fs →
      (p:ℤ)∣f.eval x → (p:ℤ)∣g.eval x → f=g := by
  classical
  let b (f g : ℤ[X]) := if f=g then 1 else (f.resultant g).natAbs
  let M := ∏ f∈fs, ∏ g∈fs,b f g
  have bp (f g : ℤ[X]) (hf : f∈fs) (hg : g∈fs) : 0<b f g := by
    by_cases eq : f=g
    · simp [b,eq]
    · simpa [b,eq] using Int.natAbs_pos.mpr (distinct (bun f hf) (bun g hg) eq).1
  refine ⟨M,prod_pos (fun f hf => prod_pos (fun g hg => bp f g hf hg)),?_⟩
  intro p good x f g hf hg fx gx
  by_contra ne
  have dvd := (distinct (bun f hf) (bun g hg) ne).2 x p fx gx
  have h : p∣b f g := by simpa [b,ne] using (Int.natCast_dvd.mp dvd)
  exact good ((h.trans (dvd_prod_of_mem (b f) hg)).trans (dvd_prod_of_mem (fun f=>∏g∈fs,b f g) hf))

end ExceptionalDivisors
end

section
/- Apply the simultaneous phase theorem to the actual private blocks of
the endpoint construction, with all old primes in one common baseline. -/
open Polynomial Finset Filter
namespace SelectedCertificate

private theorem positive_on_tail (fs : Finset ℤ[X]) (bun : ∀ f∈fs,BunyakovskyCondition f) :
    ∃ T : ℕ,∀ t≥T,∀ f∈fs,0<f.eval (t:ℤ) := by
  apply eventually_atTop.mp
  apply (eventually_all_finset fs).mpr
  intro f hf
  let cast := Int.castRingHom ℝ
  have inj : Function.Injective cast := by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h
  have deg : 0<(f.map cast).degree := by
    rw [degree_map_eq_of_injective inj]; exact lt_of_lt_of_le (by norm_num) (bun f hf).1
  have lc : 0≤(f.map cast).leadingCoeff := by
    rw [leadingCoeff_map_of_injective inj]; change 0≤(f.leadingCoeff:ℝ); exact_mod_cast (bun f hf).2.2.le
  have tend := ((f.map cast).tendsto_atTop_of_leadingCoeff_nonneg deg lc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tend.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  change 0<(f.map cast).eval (t:ℝ) at ht
  rw [show (t:ℝ)=cast (t:ℤ) by simp [cast],Polynomial.eval_map_apply] at ht
  change 0<((f.eval (t:ℤ):ℤ):ℝ) at ht
  exact_mod_cast ht

theorem select (fs : Finset ℤ[X]) (S : Finset ℕ) (V : ℤ[X]→ℤ[X]) (e : ℤ[X]→ℕ)
    (D L m : ℕ) (a : ℤ) (dp : 0<D) (lp : 0<L) (mp : 0 < m)
    (bun : ∀ f∈fs,BunyakovskyCondition f) (thin : ∀ f∈fs,2*f.natDegree≤D)
    (own : (↥fs × Fin (256*D)) ↪ ↥S)
    (blocks : ∀ k : ↥fs×Fin (256*D),let p := (own k).1
      p.Prime ∧ 256*D<p ∧ L.factorization p=1 ∧
      ∀ t : ℤ,let y := (((m:ℤ)*t+a:ℤ):ZMod p)
        (k.1.1.map (Int.castRingHom (ZMod p))).eval y≠0 ∧
        ((V k.1.1).map (Int.castRingHom (ZMod p))).eval y≠0 ∧ (k.1.1.leadingCoeff:ZMod p)≠0) :
    ∃ (M v : ℕ) (G u w : ℤ[X]→ℕ),let x₀ := (m:ℤ)*v+a
      0<M ∧ m∣M ∧
      (∀ f∈fs, 0<G f ∧ G f∣M ∧ f.eval x₀=(G f:ℤ)) ∧
      (∀ f∈fs, 0<u f ∧ (u f).Coprime M ∧ f.eval (w f:ℤ)=(G f:ℤ)*u f) ∧
      Set.Pairwise (↑fs:Set ℤ[X]) (fun f j=>(u f).Coprime (u j)) ∧
      (∀ p : ℕ,¬p∣M → ∀ (x : ℤ) (f j : ℤ[X]),f∈fs → j∈fs →
        (p:ℤ)∣f.eval x → (p:ℤ)∣j.eval x → f=j) ∧
      ∀ f∈fs,let q := (L:ℤ)*f.leadingCoeff^(2*e f)
        q∣(M:ℤ) ∧ 3*q≤5*(((V f).eval x₀*((G f:ℤ)*u f)^2)%q) ∧
        10*(((V f).eval x₀*((G f:ℤ)*u f)^2)%q)≤9*q := by
  classical
  obtain ⟨T,positive⟩ := positive_on_tail fs bun
  let v := T+a.natAbs
  let x₀ := (m:ℤ)*v+a
  have tall : (T:ℤ)≤x₀ := by
    have h : (1:ℤ) ≤ m := by exact_mod_cast mp
    have mag : -(a.natAbs:ℤ)≤a := by simpa using neg_abs_le a
    dsimp only [x₀,v]; rw [Nat.cast_add]
    nlinarith only [mag,mul_nonneg (sub_nonneg.mpr h) (show 0≤(T:ℤ)+a.natAbs by positivity)]
  let w₀ := x₀.toNat
  have wz : (w₀:ℤ)=x₀ := Int.toNat_of_nonneg ((by positivity : (0:ℤ)≤T).trans tall)
  have wt : T≤w₀ := by exact_mod_cast (wz ▸ tall : (T:ℤ)≤w₀)
  let G (f : ℤ[X]) := (f.eval x₀).natAbs
  have pos (f : ℤ[X]) (hf : f∈fs) : 0<f.eval x₀ := wz ▸ positive w₀ wt f hf
  have Gz (f : ℤ[X]) (hf : f∈fs) : (G f:ℤ)=f.eval x₀ := Int.natAbs_of_nonneg (pos f hf).le
  have Gp (f : ℤ[X]) (hf : f∈fs) : 0<G f := Int.natAbs_pos.mpr (pos f hf).ne'
  let c (f : ℤ[X]) := (f.leadingCoeff^(2*e f)).natAbs
  have cz (f : ℤ[X]) (hf : f∈fs) : (c f:ℤ)=f.leadingCoeff^(2*e f) :=
    Int.natAbs_of_nonneg (pow_pos (bun f hf).2.2 _).le
  have cp (f : ℤ[X]) (hf : f∈fs) : 0<c f := Int.natAbs_pos.mpr (pow_ne_zero _ (bun f hf).2.2.ne')
  let q (f : ℤ[X]) := L*c f
  have qp (f : ℤ[X]) (hf : f∈fs) : 0<q f := Nat.mul_pos lp (cp f hf)
  let vv (f : ℤ[X]) := (V f).eval x₀
  have unpack (f : ℤ[X]) (hf : f∈fs) := by
    let p (i : Fin (256*D)) := (own (⟨f,hf⟩,i)).val
    have inj : Function.Injective p := by
      intro i j eq; exact congrArg Prod.snd (own.injective (Subtype.ext eq))
    have input (i : Fin (256*D)) : (p i).Prime ∧ 256*D<p i ∧ L.factorization (p i)=1 ∧
        ¬p i∣c f ∧ ¬p i∣G f ∧ (vv f:ZMod (p i))≠0 ∧ (f.leadingCoeff:ZMod (p i))≠0 := by
      have k := blocks (⟨f,hf⟩,i)
      obtain ⟨pf,size,one,rest⟩ := k
      obtain ⟨fu,vu,lc⟩ := rest (v:ℤ)
      let cast := Int.castRingHom (ZMod (p i))
      have adapt (P : ℤ[X]) : (P.map cast).eval (cast x₀)=cast (P.eval x₀) := Polynomial.eval_map_apply _ _
      change (f.map cast).eval (cast x₀)≠0 at fu
      change ((V f).map cast).eval (cast x₀)≠0 at vu
      rw [adapt] at fu vu
      let : Fact (p i).Prime := ⟨pf⟩
      refine ⟨pf,size,one,?_,?_,vu,lc⟩
      · intro dv
        have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
        have czm := congrArg cast (cz f hf)
        have nn : (f.leadingCoeff:ZMod (p i))^(2*e f)≠0 := pow_ne_zero _ lc
        apply nn
        simpa [cast,z] using czm.symm
      · intro dv
        apply fu
        rw [←Gz f hf]
        simpa [cast] using (ZMod.natCast_eq_zero_iff _ _).mpr dv
    exact PrivateBlocks.unpack dp lp (cp f hf) f (vv f)
      (natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) (bun f hf).1)) (thin f hf) p inj input
  choose! l b per using unpack
  obtain ⟨R,rp,unique⟩ := ExceptionalDivisors.finite_exception fs bun
  let A := ∏f∈fs,G f
  let B := ∏f∈fs,q f
  let M := m*R*L*A*B
  have mpos : 0<M := by dsimp [M,A,B]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos mp rp) lp) (prod_pos Gp)) (prod_pos qp)
  have Gdiv (f : ℤ[X]) (hf : f∈fs) : G f∣M := (dvd_prod_of_mem G hf).trans
    (dvd_mul_of_dvd_left (dvd_mul_left A _) B)
  have Qdiv (f : ℤ[X]) (hf : f∈fs) : q f∣M := (dvd_prod_of_mem q hf).trans (dvd_mul_left B _)
  have Lv : L∣M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left L _) A) B
  have Rv : R∣M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left R m) L) A) B
  have mv : m∣M := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right m R) L) A) B
  obtain ⟨w,u,each,pair⟩ := CofactorFamilies.choose fs (w₀:=w₀) (T:=T) mpos dp id vv G q b l Gp qp
    (fun f hf=>by simpa [wz] using (Gz f hf).symm) (fun f hf w hw=>positive w hw f hf)
    (fun f hf=>(per f hf).1) (fun f hf=>(per f hf).2.1) (fun f hf=>(per f hf).2.2.1)
    (fun f hf=>(per f hf).2.2.2.1) (fun f hf=>⟨(per f hf).2.2.2.2.1.trans Lv,(per f hf).2.2.2.2.2⟩)
  refine ⟨M,v,G,u,w,mpos,mv,fun f hf=>⟨Gp f hf,Gdiv f hf,(Gz f hf).symm⟩,
    fun f hf=>⟨(each f hf).2.1,(each f hf).2.2.1,(each f hf).2.2.2.1⟩,pair,
    fun p pn=>unique p (fun d=>pn (d.trans Rv)),?_⟩
  intro f hf
  have qz : (q f:ℤ)=(L:ℤ)*f.leadingCoeff^(2*e f) := by dsimp [q]; rw [cz f hf]
  rw [←qz]
  exact ⟨Int.natCast_dvd_natCast.mpr (Qdiv f hf),(each f hf).2.2.2.2⟩

end SelectedCertificate
end

section
/- The normalized tuple on the final common row retains a simultaneous
unit value at every prime, including the freshly introduced primes. -/
open Polynomial Finset
namespace FinalAdmissibility

private theorem contradiction {p : ℕ} (prime : p.Prime) {x : ℤ}
    (dvdx : (p:ℤ)∣x) (dvdprev : (p:ℤ)∣x-1) : False := by
  have one : (p:ℤ)∣1 := by simpa using dvd_sub dvdx dvdprev
  exact prime.not_dvd_one (by exact_mod_cast one)

private theorem unit_point {p m : ℕ} (prime : p.Prime) (pm : ¬p∣m) (a : ℤ) :
    ∃ t : ℕ,(p:ℤ)∣(m:ℤ)*t+a := by
  let : Fact p.Prime := ⟨prime⟩
  let z : ZMod p := -(a:ZMod p)/(m:ZMod p)
  have mz := fun h => pm ((ZMod.natCast_eq_zero_iff m p).mp h)
  refine ⟨z.val,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [z]; field_simp; ring

theorem admissible (fs : Finset ℤ[X]) (g : ℤ[X]→ℤ[X]) (G u : ℤ[X]→ℕ)
    (w : ℤ[X]→ℤ) (m M : ℕ) (a x₀ : ℤ) (gpos : ∀ f∈fs,0<G f) (upos : ∀ f∈fs,0<u f)
    (unit : ∀ f∈fs,IsUnit (f.eval 0)) (cop : ∀ f∈fs,(u f).Coprime (G f))
    (center : ∀ f∈fs,f.eval x₀=(G f:ℤ)) (picked : ∀ f∈fs,f.eval (w f)=(G f:ℤ)*u f)
    (baseline : ∀ f∈fs, ((M:ℤ)*G f)∣a-x₀) (fresh : ∀ f∈fs,(u f:ℤ)^2∣a-w f)
    (period : ∀ p : ℕ,p.Prime → p∣m → p∣M ∨ ∃ f∈fs,p∣u f)
    (unique : ∀ p : ℕ,¬p∣M → ∀ (x : ℤ) (f f' : ℤ[X]), f∈fs → f'∈fs →
      (p:ℤ)∣f.eval x → (p:ℤ)∣f'.eval x → f=f')
    (id : ∀ f∈fs,f.comp (C (m:ℤ)*X+C a)=C ((G f:ℤ)*u f)*g f) :
    SchinzelCondition (fs.image g) := by
  intro p prime
  have product (f : ℤ[X]) (hf : f∈fs) (t : ℕ) :
      f.eval ((m:ℤ)*t+a)=((G f:ℤ)*u f)*(g f).eval (t:ℤ) := by
    have h := congrArg (eval (t:ℤ)) (id f hf)
    simpa [eval_comp] using h
  have base (f : ℤ[X]) (hf : f∈fs) : f.eval a=((G f:ℤ)*u f)*(g f).eval 0 := by simpa using product f hf 0
  by_cases pm : p∣m
  · refine ⟨0,?_⟩
    intro g' gh
    obtain ⟨f,hf,rfl⟩ := mem_image.mp gh
    change ¬(p:ℤ)∣(g f).eval 0
    intro bad
    by_cases pb : p∣M
    · have dv := (baseline f hf).trans (Polynomial.sub_dvd_eval_sub a x₀ f)
      rw [center f hf,base f hf] at dv
      obtain ⟨k,hk⟩ := dv
      have g0 : (G f:ℤ)≠0 := by exact_mod_cast (gpos f hf).ne'
      have eq : (u f:ℤ)*(g f).eval 0-1=(M:ℤ)*k := by
        apply mul_left_cancel₀ g0
        linear_combination hk
      apply contradiction prime (dvd_mul_of_dvd_right bad (u f:ℤ))
      exact (Int.natCast_dvd_natCast.mpr pb).trans ⟨k,eq⟩
    · obtain ⟨j,hj,pj⟩ := (period p prime pm).resolve_left pb
      have pju : (p:ℤ)∣(u j:ℤ) := Int.natCast_dvd_natCast.mpr pj
      by_cases eq : f=j
      · subst j
        obtain ⟨k,hk⟩ := (fresh f hf).trans (Polynomial.sub_dvd_eval_sub a (w f) f)
        rw [base f hf,picked f hf] at hk
        have un : (u f:ℤ)≠0 := by exact_mod_cast (upos f hf).ne'
        have eq : (G f:ℤ)*((g f).eval 0-1)=(u f:ℤ)*k := by
          apply mul_left_cancel₀ un
          linear_combination hk
        have dv := (Nat.isCoprime_iff_coprime.mpr (cop f hf)).dvd_of_dvd_mul_left (show (u f:ℤ)∣(G f:ℤ)*((g f).eval 0-1) from ⟨k,eq⟩)
        exact contradiction prime bad (pju.trans dv)
      · apply eq
        have rem := ((pju.trans (dvd_pow_self (u j:ℤ) (by decide : 2≠0))).trans (fresh j hj)).trans
          (Polynomial.sub_dvd_eval_sub a (w j) f)
        have fa : (p:ℤ)∣f.eval a := (base f hf) ▸ dvd_mul_of_dvd_right bad _
        have fw : (p:ℤ)∣f.eval (w j) := by simpa using dvd_sub fa rem
        have jw : (p:ℤ)∣j.eval (w j) := (picked j hj) ▸ dvd_mul_of_dvd_right pju _
        exact unique p pb (w j) f j hf hj fw jw
  · obtain ⟨t,hit⟩ := unit_point prime pm a
    refine ⟨t,?_⟩
    intro g' gh
    obtain ⟨f,hf,rfl⟩ := mem_image.mp gh
    intro bad
    have fa : (p:ℤ)∣f.eval ((m:ℤ)*t+a) := (product f hf t) ▸ dvd_mul_of_dvd_right bad _
    have row : (p:ℤ)∣((m:ℤ)*t+a)-0 := by simpa using hit
    have diff := row.trans (Polynomial.sub_dvd_eval_sub _ 0 f)
    have fd : (p:ℤ)∣f.eval 0 := by simpa using dvd_sub fa diff
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using prime)).not_isUnit (isUnit_of_dvd_unit fd (unit f hf))

end FinalAdmissibility
end

section
/- Primitive irreducible candidates stay irreducible after affine substitution
whenever the new tuple has no fixed prime divisor. -/

open Polynomial Finset
namespace AffineAdmissibility

theorem primitive {f : ℤ[X]} (avoid : ∀ p : ℕ,p.Prime → ∃ t : ℕ,¬(p:ℤ)∣f.eval (t:ℤ)) :
    f.IsPrimitive := by
  intro a ha
  by_contra h
  have ne : a.natAbs≠1 := fun e => h (Int.isUnit_iff_natAbs_eq.mpr e)
  obtain ⟨p,hp,pa⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨t,nd⟩ := avoid p hp
  obtain ⟨g,hg⟩ := ha
  apply nd
  rw [hg,Polynomial.eval_mul,Polynomial.eval_C]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr pa) _

theorem affine {f : ℤ[X]} (good : BunyakovskyCondition f) {m : ℕ} (hm : 0 < m) (a : ℕ)
    (avoid : ∀ p : ℕ,p.Prime → ∃ t : ℕ,¬(p:ℤ)∣(f.comp (C (m:ℤ)*X+C (a:ℤ))).eval (t:ℤ)) :
    BunyakovskyCondition (f.comp (C (m:ℤ)*X+C (a:ℤ))) := by
  let A : ℤ[X] := C (m:ℤ)*X+C (a:ℤ)
  have m0 : (m:ℤ)≠0 := by exact_mod_cast hm.ne'
  have dA : A.natDegree=1 := natDegree_linear m0
  obtain ⟨fd,fi,fl⟩ := good
  have fpos : 0<f.natDegree := natDegree_pos_iff_degree_pos.mpr (by exact lt_of_lt_of_le (by norm_num) fd)
  have fnd : f≠0 := by intro z; simp [z] at fpos
  have prim := primitive avoid
  have mq : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
  let : Invertible (m:ℚ) := invertibleOfNonzero mq
  let φ := Polynomial.algEquivCMulXAddC (m:ℚ) (a:ℚ)
  have irr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (fi.isPrimitive fpos.ne')).mp fi
  have trans := (MulEquiv.irreducible_iff φ.toMulEquiv).mpr irr
  have eq : φ (f.map (Int.castRingHom ℚ))=(f.comp A).map (Int.castRingHom ℚ) := by
    simp [φ,A,Polynomial.map_comp,← Polynomial.comp_eq_aeval]
  change Irreducible (φ (f.map (Int.castRingHom ℚ))) at trans
  rw [eq] at trans
  refine ⟨?_,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mpr trans,?_⟩
  · have dpos : 0<(f.comp A).natDegree := by rw [Polynomial.natDegree_comp,dA,mul_one]; exact fpos
    have nde : f.comp A≠0 := by intro z; simp [z] at dpos
    rw [degree_eq_natDegree nde]
    exact_mod_cast dpos
  · change 0<(f.comp A).leadingCoeff
    rw [Polynomial.leadingCoeff_comp (by omega : A.natDegree≠0)]
    have lc : A.leadingCoeff=(m:ℤ) := by rw [Polynomial.leadingCoeff,dA]; simp [A]
    rw [lc]
    positivity

end AffineAdmissibility
end

section
/- Convert aligned affine factors and integral polynomial quotients into
the normalized algebraic identities used by the arithmetic certificate. -/
open Polynomial Finset
namespace NormalizedFactors396

theorem affine_quotient {f g : ℤ[X]} {h m a : ℤ} (mh : 0 < m) (hh : 0<h)
    (bun : BunyakovskyCondition f) (id : f.comp (C m*X+C a)=C h*g) (prim : g.IsPrimitive) :
    BunyakovskyCondition g := by
  let T : ℤ[X] := C m*X+C a
  obtain ⟨fd,fi,fl⟩ := bun
  have df := natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num : (0:WithBot ℕ)<1) fd)
  have dt : T.natDegree=1 := natDegree_linear mh.ne'
  have dd := congrArg Polynomial.natDegree id
  change (f.comp T).natDegree=(C h*g).natDegree at dd
  rw [natDegree_comp,dt,mul_one,natDegree_C_mul hh.ne'] at dd
  have dg : 0<g.natDegree := dd ▸ df
  have gn : g≠0 := by intro z; simp [z] at dg
  have ml : T.leadingCoeff=m := by
    rw [leadingCoeff,dt]; simp only [T,coeff_add,coeff_C_mul_X,coeff_C_succ,add_zero,if_true]
  have lead := congrArg Polynomial.leadingCoeff id
  change (f.comp T).leadingCoeff=(C h*g).leadingCoeff at lead
  rw [leadingCoeff_comp (by omega : T.natDegree≠0),ml,leadingCoeff_mul,leadingCoeff_C] at lead
  have gl : 0<g.leadingCoeff := by
    have v := mul_pos fl (pow_pos mh f.natDegree)
    rw [lead] at v
    exact pos_of_mul_pos_right v hh.le
  have mq : (m:ℚ)≠0 := by exact_mod_cast mh.ne'
  have hq : (h:ℚ)≠0 := by exact_mod_cast hh.ne'
  let : Invertible (m:ℚ) := invertibleOfNonzero mq
  let φ := Polynomial.algEquivCMulXAddC (m:ℚ) (a:ℚ)
  have irr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (fi.isPrimitive df.ne')).mp fi
  have tr := (MulEquiv.irreducible_iff φ.toMulEquiv).mpr irr
  have eq : φ (f.map (Int.castRingHom ℚ))=(C (h:ℚ))*(g.map (Int.castRingHom ℚ)) := by
    have q := congrArg (Polynomial.map (Int.castRingHom ℚ)) id
    simpa [φ,Polynomial.map_comp,←Polynomial.comp_eq_aeval] using q
  change Irreducible (φ (f.map (Int.castRingHom ℚ))) at tr
  rw [eq] at tr
  have gi := (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hq))).mp tr
  refine ⟨?_,(IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mpr gi,gl⟩
  rw [degree_eq_natDegree gn]
  exact_mod_cast dg

/-- A rational scalar in front of a primitive product is automatically a
positive integer when both sides have an integer polynomial model. -/
theorem exact_constant {P G : ℤ[X]} {a b : ℤ} (ap : 0<a) (bp : 0<b)
    (eq : C a*P=C b*G) (prim : G.IsPrimitive) :
    ∃ K : ℕ, 0<K ∧ b=a*K ∧ P=C (K:ℤ)*G := by
  have co := congrArg Polynomial.content eq
  rw [content_C_mul,content_C_mul,Int.normalize_of_nonneg ap.le,Int.normalize_of_nonneg bp.le,
    prim.content_eq_one,mul_one] at co
  have kp := pos_of_mul_pos_right (co ▸ bp : 0<a*P.content) ap.le
  refine ⟨P.content.toNat,by omega,by simpa [Int.toNat_of_nonneg kp.le] using co.symm,?_⟩
  rw [Int.toNat_of_nonneg kp.le]
  apply mul_left_cancel₀ (C_ne_zero.mpr ap.ne' : C a≠(0:ℤ[X]))
  rw [eq,←mul_assoc,←map_mul,co]

theorem divide_progression (F : ℤ[X]) {m a h : ℤ} (period : h∣m) (at_a : h∣F.eval a) :
    ∃ g : ℤ[X], F.comp (C m*X+C a)=C h*g := by
  let T : ℤ[X] := C m*X+C a
  have row : C h∣T-C a := by dsimp [T]; rw [add_sub_cancel_right]; exact dvd_mul_of_dvd_left (map_dvd C period) _
  obtain ⟨U,eq⟩ := X_sub_C_dvd_sub_C_eval (p:=F) (a:=a)
  have spec := congrArg (fun P : ℤ[X] => P.comp T) eq
  simp only [sub_comp,C_comp,mul_comp,X_comp] at spec
  have diff : C h∣F.comp T-C (F.eval a) := spec ▸ dvd_mul_of_dvd_left row _
  change C h ∣ F.comp T
  simpa using dvd_add diff (map_dvd C at_a)

end NormalizedFactors396
end

section
/- A simultaneous choice of fresh cofactor parts gives one genuine
integer-polynomial normalization of the whole tuple on an aligned row. -/
open Polynomial Finset
namespace NormalizedRow

theorem obtain_tuple (fs : Finset ℤ[X]) (G u w : ℤ[X]→ℕ) (m M v : ℕ) (a : ℤ)
    (mp : 0 < m) (bp : 0<M) (mb : m∣M) (bun : ∀ f∈fs,BunyakovskyCondition f)
    (units : ∀ f∈fs,IsUnit (f.eval 0))
    (Ginfo : ∀ f∈fs,0<G f ∧ G f∣M ∧ f.eval ((m:ℤ)*v+a)=(G f:ℤ))
    (Uinfo : ∀ f∈fs,0<u f ∧ (u f).Coprime M ∧ f.eval (w f:ℤ)=(G f:ℤ)*u f)
    (pair : Set.Pairwise (↑fs:Set ℤ[X]) (fun i j=>(u i).Coprime (u j)))
    (unique : ∀ p : ℕ,¬p∣M → ∀ (x : ℤ) (f j : ℤ[X]),f∈fs → j∈fs →
      (p:ℤ)∣f.eval x → (p:ℤ)∣j.eval x → f=j) :
    ∃ (s z : ℕ) (g : ℤ[X]→ℤ[X]), 0<s ∧
      (∀ t : ℤ,(M:ℤ)∣(s:ℤ)*t+z-v) ∧ SchinzelCondition (fs.image g) ∧
      ∀ f∈fs, BunyakovskyCondition (g f) ∧
        f.comp (C ((m*s:ℕ):ℤ)*X+C ((m:ℤ)*z+a))=C ((G f:ℤ)*u f)*g f := by
  classical
  let B := M^2
  let N := ∏ f∈fs,(u f)^2
  let s := B*N
  have MB : M∣B := dvd_pow_self _ (by decide : 2≠0)
  have np : 0<N := prod_pos fun f hf => pow_pos (Uinfo f hf).1 _
  have sp : 0<s := Nat.mul_pos (pow_pos bp _) np
  obtain ⟨_,z,_,row⟩ := FreshCofactors.common_row fs u w B v m a (pow_pos bp _) (mb.trans MB)
    (fun f hf=>⟨(Uinfo f hf).1,(Uinfo f hf).2.1.pow_right 2⟩) pair
  have base : (B:ℤ)∣(z:ℤ)-v := by simpa using (row 0).1
  let x := (m:ℤ)*z+a
  let x₀ := (m:ℤ)*v+a
  have direct (f : ℤ[X]) (hf : f∈fs) : (u f:ℤ)^2∣x-w f := by simpa [x] using (row 0).2 f hf
  have baseline (f : ℤ[X]) (hf : f∈fs) : (M:ℤ)*G f∣x-x₀ := by
    have d : M*G f∣B := by simpa [B,pow_two] using mul_dvd_mul_left M (Ginfo f hf).2.1
    obtain ⟨k,hk⟩ := (Int.natCast_dvd_natCast.mpr d).trans base
    refine ⟨(m:ℤ)*k,?_⟩
    dsimp [x,x₀]; push_cast at hk; linear_combination (m:ℤ)*hk
  have co (f : ℤ[X]) (hf : f∈fs) : (u f).Coprime (G f) :=
    (Uinfo f hf).2.1.coprime_dvd_right (Ginfo f hf).2.1
  have form (f : ℤ[X]) (hf : f∈fs) :
      ∃ g : ℤ[X], f.comp (C ((m*s:ℕ):ℤ)*X+C x)=C ((G f:ℤ)*u f)*g := by
    apply NormalizedFactors396.divide_progression
    · have gS : G f∣s := ((Ginfo f hf).2.1.trans MB).trans (dvd_mul_right B N)
      have uS : u f∣s := ((dvd_pow_self (u f) (by decide : 2≠0)).trans
        (dvd_prod_of_mem (fun i=>(u i)^2) hf)).trans (dvd_mul_left N B)
      exact_mod_cast (((co f hf).symm.mul_dvd_of_dvd_of_dvd gS uS).trans (dvd_mul_left s m))
    · have forward {b : ℤ} (c : ℤ) (dy : b∣x-c) (dc : b∣f.eval c) : b∣f.eval x := by
        simpa using dvd_add (dy.trans (Polynomial.sub_dvd_eval_sub x c f)) dc
      apply (Nat.isCoprime_iff_coprime.mpr (co f hf).symm).mul_dvd
      · apply forward x₀ ((dvd_mul_left (G f:ℤ) (M:ℤ)).trans (baseline f hf))
        rw [(Ginfo f hf).2.2]
      · apply forward (w f:ℤ) ((dvd_pow_self (u f:ℤ) (by decide : 2≠0)).trans (direct f hf))
        rw [(Uinfo f hf).2.2]; exact dvd_mul_left _ _
  choose! g eq using form
  have support (p : ℕ) (prime : p.Prime) (dvd : p∣m*s) : p∣M ∨ ∃ f∈fs,p∣u f := by
    rcases prime.dvd_mul.mp dvd with h|h
    · exact Or.inl (h.trans mb)
    rcases prime.dvd_mul.mp h with h|h
    · exact Or.inl (prime.dvd_of_dvd_pow h)
    · obtain ⟨f,hf,div⟩ := (Nat.prime_iff.mp prime).exists_mem_finset_dvd h
      exact Or.inr ⟨f,hf,prime.dvd_of_dvd_pow div⟩
  have adm := FinalAdmissibility.admissible fs g G u (fun f=>(w f:ℤ)) (m*s) M x x₀
    (fun f hf=>(Ginfo f hf).1) (fun f hf=>(Uinfo f hf).1) units co
    (fun f hf=>(Ginfo f hf).2.2) (fun f hf=>(Uinfo f hf).2.2) baseline direct support unique eq
  refine ⟨s,z,g,sp,?_,adm,?_⟩
  · intro t
    have Ms : M∣s := MB.trans (dvd_mul_right B N)
    have d := dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr Ms) t)
      ((Int.natCast_dvd_natCast.mpr MB).trans base)
    simpa only [add_sub_assoc] using d
  · intro f hf
    refine ⟨NormalizedFactors396.affine_quotient (by exact_mod_cast Nat.mul_pos mp sp)
      (mul_pos (by exact_mod_cast (Ginfo f hf).1) (by exact_mod_cast (Uinfo f hf).1))
      (bun f hf) (eq f hf) (AffineAdmissibility.primitive ?_),eq f hf⟩
    intro p pp
    obtain ⟨t,ht⟩ := adm p pp
    exact ⟨t,ht _ (mem_image_of_mem _ hf)⟩

end NormalizedRow
end

section
/- An exact polynomial product gives the finite-set product of distinct
natural values used in the competition statement, uniformly on a tail. -/
open Polynomial Finset Filter
namespace CertificateTail

private theorem grows (F : ℤ[X]) (d : 0<F.natDegree) (lc : 0<F.leadingCoeff) (B : ℤ) :
    ∀ᶠ t : ℕ in atTop,B<F.eval (t:ℤ) := by
  let cast := Int.castRingHom ℝ
  have inj : Function.Injective cast := by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h
  have deg : 0<(F.map cast).degree := by
    rw [degree_map_eq_of_injective inj]; exact natDegree_pos_iff_degree_pos.mp d
  have lead : 0≤(F.map cast).leadingCoeff := by
    rw [leadingCoeff_map_of_injective inj]; change 0≤(F.leadingCoeff:ℝ); exact_mod_cast lc.le
  have tend := ((F.map cast).tendsto_atTop_of_leadingCoeff_nonneg deg lead).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tend.eventually (eventually_gt_atTop (B:ℝ))] with t h
  change (B:ℝ)<(F.map cast).eval (t:ℝ) at h
  have eq : (t:ℝ)=cast (t:ℤ) := by simp [cast]
  rw [eq,Polynomial.eval_map_apply] at h
  change (B:ℝ)<((F.eval (t:ℤ):ℤ):ℝ) at h
  exact_mod_cast h

theorem numeric {W A K : ℕ} (E : ℤ[X]) (fs : Finset ℤ[X]) (d : 0<E.natDegree)
    (lc : 0<E.leadingCoeff) (bun : ∀ f∈fs,BunyakovskyCondition f)
    (align : ∀ t : ℤ,(A:ℤ)∣E.eval t+1)
    (identity : (∏i∈range W,(E-C (i:ℤ)))=C (K:ℤ)*fs.prod id) :
    ∃ T : ℕ, ∀ t≥T, let n := (E.eval (t:ℤ)).natAbs
      let U := fs.image (fun f => (f.eval (t:ℤ)).natAbs)
      (W:ℤ)≤E.eval (t:ℤ) ∧ A∣n+1 ∧ n.descFactorial W=K*U.prod id ∧
      ∀ f∈fs,(K:ℤ)<f.eval (t:ℤ) := by
  classical
  have pos : ∀ᶠ t : ℕ in atTop,∀ f∈fs,(K:ℤ)<f.eval (t:ℤ) := by
    apply (eventually_all_finset fs).mpr
    intro f hf
    exact grows f (natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) (bun f hf).1)) (bun f hf).2.2 K
  have sep : ∀ᶠ t : ℕ in atTop,∀ f∈fs,∀ g∈fs, f.eval (t:ℤ)=g.eval (t:ℤ) → f=g := by
    apply (eventually_all_finset fs).mpr; intro f _
    apply (eventually_all_finset fs).mpr; intro g _
    by_cases eq : f=g
    · exact Eventually.of_forall fun _ _ => eq
    · obtain ⟨B,bound⟩ := (f-g).exists_max_root (sub_ne_zero.mpr eq)
      filter_upwards [eventually_gt_atTop B.natAbs] with t ht
      intro e
      have root : (f-g).IsRoot (t:ℤ) := by simp [Polynomial.IsRoot,e]
      have tall := bound _ root
      have bmag : B≤(B.natAbs:ℤ) := by simpa using le_abs_self B
      omega
  apply eventually_atTop.mp
  filter_upwards [pos,sep,grows E d lc W] with t high distinct enough
  let n := (E.eval (t:ℤ)).natAbs
  have en : (n:ℤ)=E.eval (t:ℤ) := Int.natAbs_of_nonneg (by omega)
  have fn (f : ℤ[X]) (hf : f∈fs) : ((f.eval (t:ℤ)).natAbs:ℤ)=f.eval (t:ℤ) :=
    Int.natAbs_of_nonneg (by have := high f hf; omega)
  have inj : Set.InjOn (fun f : ℤ[X] => (f.eval (t:ℤ)).natAbs) fs := by
    intro f hf g hg h
    apply distinct f hf g hg
    have ci := congrArg (fun a : ℕ => (a:ℤ)) h
    change ((f.eval (t:ℤ)).natAbs:ℤ)=((g.eval (t:ℤ)).natAbs:ℤ) at ci
    simpa only [fn f hf,fn g hg] using ci
  refine ⟨enough.le,?_,?_,high⟩
  · have dv := align (t:ℤ)
    rw [←en] at dv
    exact_mod_cast dv
  · change n.descFactorial W=K*(fs.image (fun f : ℤ[X] => (f.eval (t:ℤ)).natAbs)).prod id
    rw [prod_image inj,Nat.descFactorial_eq_prod_range]
    apply Nat.cast_injective (R:=ℤ)
    rw [Nat.cast_prod,Nat.cast_mul,Nat.cast_prod]
    have spec := congrArg (eval (t:ℤ)) identity
    simp only [eval_prod,eval_sub,eval_C,eval_mul,id_eq] at spec
    have left (i : ℕ) (hi : i∈range W) : ((n-i:ℕ):ℤ)=E.eval (t:ℤ)-(i:ℤ) := by
      have := mem_range.mp hi
      rw [Nat.cast_sub (by omega),en]
    simpa only [prod_congr rfl left,id_eq,prod_congr rfl fn] using spec

end CertificateTail
end

section
/- Polynomial identities after division by chosen fixed cofactors. -/
open Polynomial Finset
namespace QuotientTransfer

theorem transfer {F g V R H E T : ℤ[X]} {h b L : ℤ}
    (dt : T.degree=1) (hh : h≠0)
    (endpoint : H.comp T=C L*E) (factor : F.comp T=C h*g)
    (id : C b*H=F^2*V+R) (small : R.degree<(F^2).degree) :
    C (L*b)*E=g^2*(C (h^2)*V.comp T)+R.comp T ∧ (R.comp T).degree<(g^2).degree := by
  have eq := congrArg (fun P : ℤ[X]=>P.comp T) id
  simp only [mul_comp,C_comp,pow_comp,add_comp,endpoint,factor] at eq
  constructor
  · rw [map_mul,map_pow]; linear_combination eq
  · have dpass (P : ℤ[X]) : (P.comp T).degree=P.degree := by
      rw [degree_comp (by rw [dt]; norm_num),dt,mul_one]
    have same := dpass (F^2)
    rw [pow_comp,factor,mul_pow,←map_pow,degree_C_mul (pow_ne_zero _ hh)] at same
    rw [dpass,same]; exact small

theorem no_collision {f f' g T : ℤ[X]} {h h' : ℤ} (bf : BunyakovskyCondition f)
    (bf' : BunyakovskyCondition f') (dg : 0<g.natDegree)
    (left : f.comp T=C h*g) (right : f'.comp T=C h'*g) : f=f' := by
  by_contra ne
  have resultant := (ExceptionalDivisors.distinct bf bf' ne).1
  have fd := natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) bf.1)
  obtain ⟨U,V,_,_,id⟩ := exists_mul_add_mul_eq_C_resultant f f' le_rfl le_rfl (Or.inl fd.ne')
  have eq := congrArg (fun P : ℤ[X]=>P.comp T) id
  simp only [add_comp,mul_comp,C_comp,left,right] at eq
  have dvd : g∣C (f.resultant f') := by
    rw [←eq]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left g (C h)) _) (dvd_mul_of_dvd_left (dvd_mul_left g (C h')) _)
  have cap := natDegree_le_of_dvd dvd (C_ne_zero.mpr resultant)
  simp at cap; omega

end QuotientTransfer
end

section
/- The collective normalization of every site factor gives the exact
positive scalar and the distinct-value product in the arithmetic target. -/
open Polynomial Finset
namespace CertificateProduct

theorem tail {W A L : ℕ} (lp : 0<L) (E Z : ℤ[X]) (fs : Finset ℤ[X])
    (g : ℤ[X]→ℤ[X]) (h : ℤ[X]→ℤ) (hp : ∀ f∈fs,0<h f)
    (deg : 0<E.natDegree) (lc : 0<E.leadingCoeff) (align : ∀ t : ℤ,(A:ℤ)∣E.eval t+1)
    (bun : ∀ f∈fs,BunyakovskyCondition f) (newbun : ∀ f∈fs,BunyakovskyCondition (g f))
    (adm : SchinzelCondition (fs.image g))
    (each : ∀ f∈fs,f.comp Z=C (h f)*g f)
    (form : (∏i∈range W,(C (L:ℤ)*(E-C (i:ℤ))))=
      C ((∏i∈range W,(1+i*L):ℕ):ℤ)*∏f∈fs,f.comp Z) :
    ∃ K T : ℕ,0<K ∧ ∀ t≥T, let n := (E.eval (t:ℤ)).natAbs
      let U := (fs.image g).image (fun f=>(f.eval (t:ℤ)).natAbs)
      (W:ℤ)≤E.eval (t:ℤ) ∧ A∣n+1 ∧ n.descFactorial W∣K*U.prod id ∧
      ∀ f∈fs.image g,(K:ℤ)<f.eval (t:ℤ) := by
  classical
  let gs := fs.image g
  have bun' (f : ℤ[X]) (hf : f∈gs) : BunyakovskyCondition f := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf; exact newbun i hi
  have inj : Set.InjOn g (↑fs:Set ℤ[X]) := by
    intro f hf j hj eq
    apply QuotientTransfer.no_collision (bun f hf) (bun j hj)
      (natDegree_pos_iff_degree_pos.mpr (lt_of_lt_of_le (by norm_num) (newbun f hf).1)) (each f hf)
    rw [eq]; exact each j hj
  have prim : (gs.prod id).IsPrimitive := by
    apply AffineAdmissibility.primitive
    intro p prime
    obtain ⟨t,good⟩ := adm p prime
    refine ⟨t,?_⟩
    rw [eval_prod]
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using prime)).not_dvd_finsetProd (fun j hj=>good j hj)
  let b : ℤ := ((∏i∈range W,(1+i*L):ℕ):ℤ) * ∏f∈fs,h f
  have bp : 0<b := mul_pos (by exact_mod_cast (prod_pos (s:=range W) (f:=fun i=>1+i*L) (fun i _=>by omega) : (0:ℕ)<_)) (prod_pos hp)
  have gp : gs.prod id=∏f∈fs,g f := prod_image inj
  have exactId : C ((L:ℤ)^W)*(∏i∈range W,(E-C (i:ℤ)))=C b*gs.prod id := by
    rw [prod_mul_distrib,prod_const,card_range,←map_pow] at form
    rw [show (∏f∈fs,f.comp Z)=∏f∈fs,(C (h f)*g f) from prod_congr rfl each,prod_mul_distrib,←map_prod] at form
    simpa only [b,map_mul,mul_assoc,gp] using form
  obtain ⟨K,kp,_,id⟩ := NormalizedFactors396.exact_constant (pow_pos (by exact_mod_cast lp) W) bp exactId prim
  obtain ⟨T,num⟩ := CertificateTail.numeric E gs deg lc bun' align id
  exact ⟨K,T,kp,fun t ht=>⟨(num t ht).1,(num t ht).2.1,(num t ht).2.2.1.dvd,(num t ht).2.2.2⟩⟩

end CertificateProduct
end

section
/- The polynomial arithmetic certificate at every width and every
positive endpoint modulus. -/
open Polynomial Finset
namespace KernelH1

theorem all_widths : AlignedArithmetic396.H1 := by
  classical
  intro W A _ ap
  obtain ⟨D,c,m,a,S,fs,E,V,R,e,own,dp,mp,deg,lc,endpoint,align,_,_,product,raw,privateBlocks⟩ :=
    PreparedCertificate.prepare W A ap
  let L := A*S.prod id
  let T : ℤ[X] := C (m:ℤ)*X+C a
  let H : ℤ[X] := C (c:ℤ)*X^D-1
  have td : T.natDegree=1 := natDegree_linear (by exact_mod_cast mp.ne')
  have ep : H.comp T=C (L:ℤ)*E := by simpa [H,T,L] using endpoint
  have lp : 0<L := by
    by_contra! h
    have z : L=0 := Nat.eq_zero_of_le_zero h
    have id : C (c:ℤ)*T^D=1 := by
      change C (c:ℤ)*T^D-1=C (L:ℤ)*E at endpoint
      simpa [z,sub_eq_zero] using endpoint
    by_cases cz : c=0
    · simp [cz] at id
    · have dd := congrArg Polynomial.natDegree id
      rw [natDegree_C_mul (by exact_mod_cast cz),natDegree_pow,td,mul_one,natDegree_one] at dd
      omega
  have bun (f : ℤ[X]) (hf : f∈fs) := (raw f hf).1
  obtain ⟨M,v,G,u,w,Mp,mb,ginfo,uinfo,pair,unique,ph⟩ :=
    SelectedCertificate.select fs S V e D L m a dp lp mp bun
      (fun f hf=>by have := (raw f hf).2.2.1; omega) own (fun k=>by
        obtain ⟨prime,large,_,fac,rows⟩ := privateBlocks k
        refine ⟨prime,large,fac,fun t=>?_⟩
        simpa only [eval_add,eval_mul,eval_C,eval_X] using (rows t).2)
  obtain ⟨s,z,g,sp,base,adm,norm⟩ := NormalizedRow.obtain_tuple fs G u w m M v a mp Mp mb bun
    (fun f hf=>(raw f hf).2.1) ginfo uinfo pair unique
  let Y : ℤ[X] := C (s:ℤ)*X+C (z:ℤ)
  let Z : ℤ[X] := C ((m*s:ℕ):ℤ)*X+C ((m:ℤ)*z+a)
  let E' := E.comp Y
  let h (f : ℤ[X]) := (G f:ℤ)*u f
  have yz : T.comp Y=Z := by
    dsimp [T,Y,Z]; simp only [add_comp,mul_comp,C_comp,X_comp,map_mul,map_add]; ring
  have yd : Y.natDegree=1 := natDegree_linear (by exact_mod_cast sp.ne')
  have zd : Z.degree=1 := degree_linear (by exact_mod_cast (Nat.mul_pos mp sp).ne')
  have yl : Y.leadingCoeff=(s:ℤ) := by rw [leadingCoeff,yd]; simp [Y]
  have ed : 0<E'.natDegree := by dsimp only [E']; rw [natDegree_comp,yd,mul_one,deg]; exact dp
  have el : 0<E'.leadingCoeff := by
    dsimp only [E']; rw [leadingCoeff_comp (by omega : Y.natDegree≠0),yl]
    exact mul_pos lc (pow_pos (by exact_mod_cast sp) _)
  have alg : H.comp Z=C (L:ℤ)*E' := by
    have eq := congrArg (fun P : ℤ[X]=>P.comp Y) ep
    simpa only [comp_assoc,yz,mul_comp,C_comp] using eq
  have newprod := congrArg (fun P : ℤ[X]=>P.comp Y) product
  simp only [Polynomial.prod_comp,mul_comp,C_comp,sub_comp,comp_assoc] at newprod
  change (∏ i∈range W,(C (L:ℤ)*(E'-C (i:ℤ))))=
    C ((∏i∈range W,(1+i*L):ℕ):ℤ)*∏f∈fs,f.comp (T.comp Y) at newprod
  rw [yz] at newprod
  have positive (f : ℤ[X]) (hf : f∈fs) : 0<h f := mul_pos
    (by exact_mod_cast (ginfo f hf).1) (by exact_mod_cast (uinfo f hf).1)
  have al (t : ℤ) : (A:ℤ)∣E'.eval t+1 := by simpa [E',eval_comp] using align (Y.eval t)
  obtain ⟨K,B,kp,tail⟩ := CertificateProduct.tail lp E' Z fs g h positive ed el al bun
    (fun f hf=>(norm f hf).1) adm (fun f hf=>(norm f hf).2) newprod
  refine ⟨E',fs.image g,K,B,ed,kp,?_,adm,tail,?_⟩
  · intro j hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    exact (norm f hf).1
  · intro j hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    let b := f.leadingCoeff^(2*e f)
    let q := (L:ℤ)*b
    let x₀ := (m:ℤ)*v+a
    let phase := ((V f).eval x₀*(h f)^2)%q
    have phaseInfo := ph f hf
    obtain ⟨div,lo,hi⟩ := phaseInfo
    obtain ⟨bp,eq,rem⟩ := (raw f hf).2.2.2
    have transferred := QuotientTransfer.transfer zd (positive f hf).ne' alg (norm f hf).2 eq rem
    refine ⟨q,phase,C ((h f)^2)*(V f).comp Z,(R f).comp Z,
      mul_pos (by exact_mod_cast lp) bp,lo,hi,transferred.1,transferred.2,?_⟩
    intro t
    have d := div.trans (base (t:ℤ))
    have diff : q∣Z.eval (t:ℤ)-x₀ := by
      obtain ⟨k,hk⟩ := d
      refine ⟨(m:ℤ)*k,?_⟩
      dsimp [Z,x₀,q,b]; simp only [eval_add,eval_mul,eval_C,eval_X]
      linear_combination (m:ℤ)*hk
    have dv := diff.trans (Polynomial.sub_dvd_eval_sub (Z.eval (t:ℤ)) x₀ (V f))
    have md := (Int.modEq_iff_dvd.mpr dv).symm.mul_left ((h f)^2)
    change ((h f)^2*(V f).eval (Z.eval (t:ℤ)))%q=((h f)^2*(V f).eval x₀)%q at md
    simpa only [eval_mul,eval_C,eval_comp,phase,mul_comm ((V f).eval x₀)] using md

end KernelH1
end
end

section
/- Taylor expansion at a simple archimedean center, followed by one negative
displacement, creates arbitrarily many consecutive Kummer carries at a fixed prime. -/

open Polynomial Finset
namespace FixedPrimeAlignment

theorem levels {n p A s : ℕ} (prime : p.Prime) (ha : 1≤A)
    (hits : ∀ i<s, p^(A+i)≤2*(n%p^(A+i))) :
    s≤n.centralBinom.factorization p := by
  have eq : n.centralBinom.factorization p=
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun j=>p^j≤2*(n%p^j))).card := by
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' prime (Nat.lt_succ_self _)]
    congr 1
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  have sub : Ico A (A+s) ⊆ (Ico 1 (Nat.log p (2*n)+1)).filter (fun j=>p^j≤2*(n%p^j)) := by
    intro j hj
    obtain ⟨ja,jb⟩ := mem_Ico.mp hj
    have h := hits (j-A) (by omega)
    rw [show A+(j-A)=j by omega] at h
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,?_⟩,h⟩
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le prime.one_lt (h.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))))
  rw [eq]
  simpa using card_le_card sub

/-- A negative first-order term leaves a residue in the upper half at every
divisor of the square of the step where its magnitude is at most half. -/
theorem shifted_digit (G : ℤ[X]) {a t h m : ℤ} (div : m∣h^2)
    (row : m∣t-(a+h)) (negative : G.eval a+G.derivative.eval a*h<0)
    (size : 0 ≤ m+2*(G.eval a+G.derivative.eval a*h)) : m≤2*(G.eval t%m) := by
  have c1 := row.trans (Polynomial.sub_dvd_eval_sub t (a+h) G)
  obtain ⟨v,hv⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add G a h
  have c2 : m∣G.eval (a+h)-(G.eval a+G.derivative.eval a*h) := by
    rw [← hv,show v*h^2+G.derivative.eval a*h+G.eval a-(G.eval a+G.derivative.eval a*h)=v*h^2 by ring]
    exact dvd_mul_of_dvd_right div v
  have comb := dvd_add c1 c2
  rw [show G.eval t-G.eval (a+h)+(G.eval (a+h)-(G.eval a+G.derivative.eval a*h))=
        G.eval t-(G.eval a+G.derivative.eval a*h) by ring] at comb
  obtain ⟨w,hw⟩ := comb
  have eq : G.eval t=(m+(G.eval a+G.derivative.eval a*h))+m*(w-1) := by nlinarith only [hw]
  rw [eq,Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  omega


/-- For any center with nonzero derivative, one explicit residue class
preserves the center modulo p and supplies an arbitrary number of carries. -/
theorem local_class (G : ℤ[X]) (a : ℤ) (p s : ℕ) (prime : p.Prime)
    (der : G.derivative.eval a≠0) :
    ∃ j : ℕ, 0<j ∧ ∃ w : ℤ, (p:ℤ)∣w-a ∧ ∀ t : ℕ,
      (p:ℤ)^j∣(t:ℤ)-w → 0≤G.eval (t:ℤ) → s≤(G.eval (t:ℤ)).natAbs.centralBinom.factorization p := by
  let e := G.eval a
  let c := G.derivative.eval a
  let B := 2*e.natAbs+2*(c^2).natAbs+1
  let A := B+s+1
  let h := -c*(p:ℤ)^A
  have pz : (1:ℤ)≤p := by exact_mod_cast prime.one_le
  have Bsmall : (B:ℤ)<(p:ℤ)^B := by exact_mod_cast (Nat.lt_pow_self prime.one_lt : B<p^B)
  have size : 2*|e|+2*c^2<(p:ℤ)^B := by
    dsimp [B] at Bsmall ⊢
    push_cast at Bsmall
    rw [abs_of_nonneg (sq_nonneg c)] at Bsmall
    omega
  have cpos : 1≤c^2 := by have q := sq_pos_of_ne_zero der; change 0<c^2 at q; omega
  have BtoA : (p:ℤ)^B≤(p:ℤ)^A := pow_le_pow_right₀ pz (by dsimp [A]; omega)
  have Ap : 1≤(p:ℤ)^A := one_le_pow₀ pz
  have posj : 0<A := by dsimp [A]; omega
  refine ⟨2*A,by omega,a+h,?_,?_⟩
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_right (dvd_pow_self (p:ℤ) posj.ne') _
  intro t tc en
  apply levels prime (show 1≤A+B by omega)
  intro i hi
  let j := A+B+i
  have jcap : j≤2*A := by dsimp [j,A]; omega
  have dv := pow_dvd_pow (p:ℤ) jcap
  have hdiv : (p:ℤ)^j∣h^2 := by
    have q : h^2=c^2*(p:ℤ)^(2*A) := by dsimp [h]; rw [mul_comm 2 A,pow_mul]; ring
    rw [q]; exact dvd_mul_of_dvd_right dv _
  have er : G.eval a+G.derivative.eval a*h=e-c^2*(p:ℤ)^A := by dsimp [h,e,c]; ring
  have neg : G.eval a+G.derivative.eval a*h<0 := by
    rw [er]
    nlinarith only [size,BtoA,le_abs_self e,abs_nonneg e,sq_nonneg c,
      mul_le_mul_of_nonneg_right cpos (show 0≤(p:ℤ)^A by omega)]
  have exp : (p:ℤ)^j=(p:ℤ)^A*(p:ℤ)^(B+i) := by simp [j,pow_add,mul_assoc]
  have big : 2*|e|+2*c^2≤(p:ℤ)^(B+i) := size.le.trans (pow_le_pow_right₀ pz (by omega))
  have non : 0 ≤ (p:ℤ)^j+2*(G.eval a+G.derivative.eval a*h) := by
    rw [er,exp]
    nlinarith only [mul_le_mul_of_nonneg_left big (show 0≤(p:ℤ)^A by omega),
      mul_le_mul_of_nonneg_right Ap (abs_nonneg e), neg_abs_le e]
  have dig := shifted_digit G hdiv (dv.trans tc) neg non
  have ca := Int.natAbs_of_nonneg en
  exact_mod_cast (show (p:ℤ)^j≤2*(((G.eval (t:ℤ)).natAbs:ℤ)%(p:ℤ)^j) by simpa [ca] using dig)

end FixedPrimeAlignment
end

section
/- Align the finitely many prime divisors of a fixed positive integer while
preserving admissibility of an entire polynomial tuple. -/

open Polynomial Finset Filter
namespace FixedPrimeTuple

private theorem positive_tail (G : ℤ[X]) (d : 0<G.natDegree) (l : 0<G.leadingCoeff) :
    ∃ T : ℕ, ∀ t≥T, 0≤G.eval (t:ℤ) := by
  let cast := Int.castRingHom ℝ
  have inj : Function.Injective cast := by intro a b h; change (a:ℝ)=(b:ℝ) at h; exact_mod_cast h
  have deg : 0<(G.map cast).degree := by
    rw [degree_map_eq_of_injective inj]; exact natDegree_pos_iff_degree_pos.mp d
  have lc : 0≤(G.map cast).leadingCoeff := by
    rw [leadingCoeff_map_of_injective inj]
    change 0≤(G.leadingCoeff:ℝ)
    exact_mod_cast l.le
  have ev := ((G.map cast).tendsto_atTop_of_leadingCoeff_nonneg deg lc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply eventually_atTop.1
  filter_upwards [ev.eventually (eventually_ge_atTop (0:ℝ))] with t ht
  change 0≤(G.map cast).eval (t:ℝ) at ht
  have cast_t : (t:ℝ)=cast (t:ℤ) := by simp [cast]
  rw [cast_t,Polynomial.eval_map_apply] at ht
  change 0≤((G.eval (t:ℤ):ℤ):ℝ) at ht
  exact_mod_cast ht

private theorem units {f : ℤ[X]} {p x y : ℤ} (row : p∣x-y)
    (unit : ¬p∣f.eval y) : ¬p∣f.eval x := by
  intro dx
  have dif := row.trans (Polynomial.sub_dvd_eval_sub x y f)
  apply unit
  simpa using dvd_sub dx dif

private theorem spot (G : ℤ[X]) (fs : Finset ℤ[X]) (K p : ℕ) (prime : p.Prime)
    (d : 0<G.natDegree) (adm : SchinzelCondition fs) :
    ∃ j : ℕ, 0<j ∧ ∃ w : ℤ, (∀ f∈fs, ¬(p:ℤ)∣f.eval w) ∧
      ∀ t : ℕ, (p:ℤ)^j∣(t:ℤ)-w → 0≤G.eval (t:ℤ) →
      K.factorization p≤(G.eval (t:ℤ)).natAbs.centralBinom.factorization p := by
  obtain ⟨base,good⟩ := adm p prime
  obtain ⟨b,bnd⟩ := G.derivative.exists_max_root (derivative_ne_zero.mpr d.ne')
  let a : ℤ := base+(p:ℤ)*(b.natAbs+1:ℤ)
  have bz : b<a := by
    have pbig : (1:ℤ)≤p := by exact_mod_cast prime.one_le
    have bb : b≤(b.natAbs:ℤ) := by simpa using le_abs_self b
    have mult := mul_le_mul_of_nonneg_right pbig (show 0≤(b.natAbs:ℤ)+1 by positivity)
    dsimp [a]; omega
  have der : G.derivative.eval a≠0 := fun h => (not_le_of_gt bz) (bnd a h)
  obtain ⟨j,jpos,w,moda,pay⟩ := FixedPrimeAlignment.local_class G a p (K.factorization p) prime der
  refine ⟨j,jpos,w,?_,pay⟩
  intro f hf
  apply units moda
  apply units (y:=(base:ℤ)) _ (good f hf)
  exact ⟨(b.natAbs:ℤ)+1,by dsimp [a]; ring⟩

private theorem solve_residue {p m : ℕ} (hp : p.Prime) (hm : ¬p∣m) (a x : ℕ) :
    ∃ t : ℕ, (p:ℤ)∣((m*t+a:ℕ):ℤ)-(x:ℤ) := by
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := ((x:ZMod p)-(a:ZMod p))/(m:ZMod p)
  have mz : (m:ZMod p)≠0 := fun h => hm ((ZMod.natCast_eq_zero_iff m p).mp h)
  refine ⟨z.val, Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ?_)⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [z]; field_simp; ring

private theorem positive (G : ℤ[X]) (fs : Finset ℤ[X]) (K : ℕ) (d : 0<G.natDegree)
    (lc : 0<G.leadingCoeff) (bun : ∀ f∈fs, BunyakovskyCondition f) (adm : SchinzelCondition fs) :
    ∃ m a : ℕ, 0 < m ∧
    (let A : ℤ[X] := C (m:ℤ)*X+C (a:ℤ)
     let gs := fs.image (fun f => f.comp A)
     (∀ g∈gs, BunyakovskyCondition g) ∧ SchinzelCondition gs ∧
      ∀ (t p : ℕ), p∈K.primeFactors → K.factorization p≤
        (G.eval ((m*t+a:ℕ):ℤ)).natAbs.centralBinom.factorization p) := by
  classical
  obtain ⟨T,tail⟩ := positive_tail G d lc
  let S := K.primeFactors
  have each (p : ℕ) (hp : p∈S) := spot G fs K p (Nat.prime_of_mem_primeFactors hp) d adm
  choose! j jpos w unit pay using each
  let modl (p : ℕ) := p^(j p)
  have pos (p : ℕ) (hp : p∈S) : 0 < modl p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have pair : Set.Pairwise (↑S : Set ℕ) (fun p q => (modl p).Coprime (modl q)) := by
    intro p hp q hq ne
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr ne).pow_left _).pow_right _
  let val (p : ℕ) := ((w p)%(modl p:ℤ)).toNat
  let crt := Nat.chineseRemainderOfFinset val modl S (fun p hp => (pos p hp).ne') pair
  let m := ∏ p∈S, modl p
  let a := crt.val+m*T
  have hm : 0 < m := prod_pos pos
  have cls (t p : ℕ) (hp : p∈S) : (p:ℤ)^(j p) ∣ ((m*t+a:ℕ):ℤ)-w p := by
    have dv : modl p∣m := dvd_prod_of_mem modl hp
    have m0 := Nat.modEq_zero_iff_dvd.mpr dv
    have row : Nat.ModEq (modl p) (m*t+a) (val p) := by
      simpa [a] using ((m0.mul_right t).add ((crt.property p hp).add (m0.mul_right T)))
    have pz : (modl p:ℤ)≠0 := by exact_mod_cast (pos p hp).ne'
    have eq : (val p:ℤ)=(w p)%(modl p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ pz)
    have valw : Int.ModEq (modl p:ℤ) (w p) (val p:ℤ) := by
      rw [eq]; exact (Int.emod_emod _ _).symm
    have full := Int.modEq_iff_dvd.mp (valw.trans (Int.natCast_modEq_iff.mpr row).symm)
    simpa [modl] using full
  let A : ℤ[X] := C (m:ℤ)*X+C (a:ℤ)
  let gs := fs.image (fun f => f.comp A)
  have evalA (f : ℤ[X]) (t : ℕ) : (f.comp A).eval (t:ℤ)=f.eval ((m*t+a:ℕ):ℤ) := by
    simp [A,Polynomial.eval_comp]
  have safe : SchinzelCondition gs := by
    intro p hp
    by_cases pm : p∣m
    · obtain ⟨q,hq,dvq⟩ := (hp.prime.dvd_finsetProd_iff modl).mp pm
      have pq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp (hp.dvd_of_dvd_pow dvq)
      subst q
      refine ⟨0,?_⟩
      intro g hg
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
      rw [evalA]
      exact units ((dvd_pow_self (p:ℤ) (jpos p hq).ne').trans (cls 0 p hq)) (unit p hq f hf)
    · obtain ⟨x,hx⟩ := adm p hp
      obtain ⟨t,ht⟩ := solve_residue hp pm a x
      refine ⟨t,?_⟩
      intro g hg
      obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
      rw [evalA]
      exact units ht (hx f hf)
  refine ⟨m,a,hm,?_,safe,?_⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hg
    apply AffineAdmissibility.affine (bun f hf) hm a
    intro p hp
    obtain ⟨t,ht⟩ := safe p hp
    exact ⟨t,ht _ (mem_image_of_mem _ hf)⟩
  · intro t p hp
    apply pay p hp _ (cls t p hp)
    apply tail
    have mt := Nat.le_mul_of_pos_left T hm
    dsimp [a]; omega

theorem main : AlignedArithmetic396.H2 := by
  intro E fs K d _ bun adm
  by_cases lp : 0<E.leadingCoeff
  · exact positive E fs K d lp bun adm
  · have nz : E≠0 := by intro h; simp [h] at d
    have cne := leadingCoeff_ne_zero.mpr nz
    have nlc : 0<(-E).leadingCoeff := by rw [leadingCoeff_neg]; omega
    have nd : 0<(-E).natDegree := by simpa using d
    simpa using positive (-E) fs K nd nlc bun adm

end FixedPrimeTuple
end

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3.H2 := AlignedArithmetic396.main KernelH1.all_widths FixedPrimeTuple.main
