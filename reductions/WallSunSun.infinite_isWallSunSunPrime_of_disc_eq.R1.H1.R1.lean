import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1

-- Credit: @ordinarybob

/-! A reduction from real-quadratic Wall–Sun–Sun primes to standard Lucas–Wieferich primes. -/

namespace OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1

open scoped NumberField

theorem fourth_power_test {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    (a : R) (u : Rˣ) : a^2 ∣ (u:R)-1 ↔ a^4 ∣ (u:R)+(↑(u⁻¹):R)-2 := by
  have identity : ((u:R)-1)^2=(u:R)*((u:R)+(↑(u⁻¹):R)-2) := by
    have h := u.mul_inv
    linear_combination -h
  have cancel (v : R) : a^4 ∣ (u:R)*v ↔ a^4 ∣ v := by
    constructor
    · rintro ⟨b,eq⟩
      refine ⟨(↑(u⁻¹):R)*b,?_⟩
      calc v = (↑(u⁻¹):R)*((u:R)*v) := by rw [←mul_assoc,u.inv_mul,one_mul]
           _ = _ := by rw [eq]; ring
    · rintro ⟨b,rfl⟩
      exact ⟨(u:R)*b,by ring⟩
  rw [←IsIntegrallyClosed.pow_dvd_pow_iff (n:=2) (by decide),identity,←pow_mul]
  exact cancel _

/-- A unit and its inverse generate one scalar recurrence. -/
theorem lucas_identity {R : Type*} [CommRing R] (u : Rˣ) (t : ℤ)
    (base : (t:R)=(u:R)+(↑(u⁻¹):R)) (n : ℕ) :
    ((LucasSequence.V t 1 n:ℤ):R)=(u:R)^n+(↑(u⁻¹):R)^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LucasSequence.V]; ring
  | one => simpa [LucasSequence.V] using base
  | more n ih next =>
    simp only [LucasSequence.V,one_mul]
    rw [Int.cast_sub,Int.cast_mul,base,next,ih]
    have uinv := u.mul_inv
    have left : (u:R)^(n+1)*(↑(u⁻¹):R)=(u:R)^n := by rw [pow_succ,mul_assoc,uinv,mul_one]
    have right : (↑(u⁻¹):R)^(n+1)*(u:R)=(↑(u⁻¹):R)^n := by rw [pow_succ,mul_assoc,u.inv_mul,mul_one]
    rw [show n+2=(n+1)+1 by omega,pow_succ (u:R) (n+1),pow_succ (↑(u⁻¹):R) (n+1)]
    linear_combination left+right

private theorem integral_rational {K : Type*} [Field K] [CharZero K] (r : ℚ)
    (integral : IsIntegral ℤ (algebraMap ℚ K r)) : ∃ t : ℤ, (t:ℚ)=r := by
  have h : IsIntegral ℤ r := (isIntegral_algebraMap_iff (algebraMap ℚ K).injective).mp integral
  exact IsIntegrallyClosed.isIntegral_iff.mp h

theorem integer_dvd_iff {K : Type*} [Field K] [NumberField K] (a b : ℤ) (nonzero : a≠0) :
    (a:𝓞 K) ∣ (b:𝓞 K) ↔ a∣b := by
  constructor
  · rintro ⟨q,eq⟩
    let r : ℚ := (b:ℚ)/(a:ℚ)
    have e : (b:K)=(a:K)*(q:K) := by
      have he := congrArg (algebraMap (𝓞 K) K) eq
      simpa only [map_intCast,map_mul] using he
    have cast : algebraMap ℚ K r=(q:K) := by
      dsimp [r]
      rw [map_div₀,map_intCast,map_intCast]
      exact (div_eq_iff (by exact_mod_cast nonzero)).mpr (by simpa [mul_comm] using e)
    obtain ⟨t,ht⟩ := integral_rational r (K:=K) (by rw [cast]; exact q.property)
    have hq : (t:ℚ)*(a:ℚ)=(b:ℚ) := (eq_div_iff (by exact_mod_cast nonzero)).mp ht
    exact ⟨t,by exact_mod_cast (by simpa [mul_comm] using hq.symm : (b:ℚ)=(a:ℚ)*(t:ℚ))⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by push_cast; rfl⟩

theorem scalar_test {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) (t : ℤ)
    (base : (t:𝓞 K)=(u:𝓞 K)+(↑(u⁻¹):𝓞 K)) (p n : ℕ) (positive : 0<p) :
    (p:𝓞 K)^2 ∣ (u:𝓞 K)^n-1 ↔ (p:ℤ)^4 ∣ LucasSequence.V t 1 n-2 := by
  have atPow := fourth_power_test (p:𝓞 K) (u^n)
  have calcTrace := lucas_identity u t base n
  have bridge := integer_dvd_iff (K:=K) ((p:ℤ)^4) (LucasSequence.V t 1 n-2) (by positivity)
  push_cast at bridge
  simp only [←inv_pow,Units.val_pow_eq_pow_val,←calcTrace] at atPow
  exact atPow.trans bridge

private theorem trace_scalar (d : ℤ) [Fact (Squarefree d)] [Fact (d≠1)]
    (z : QuadraticAlgebra ℚ (d:ℚ) 0) :
    (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0)) (QuadraticAlgebra.trace z)=z+star z := by
  exact (DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0)) _) _).trans
    (QuadraticAlgebra.algebraMap_trace_eq_add_star z)

private theorem norm_scalar (d : ℤ) [Fact (Squarefree d)] [Fact (d≠1)]
    (z : QuadraticAlgebra ℚ (d:ℚ) 0) :
    (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0)) (QuadraticAlgebra.norm z)=z*star z := by
  exact (DFunLike.congr_fun (Subsingleton.elim (algebraMap ℚ (QuadraticAlgebra ℚ (d:ℚ) 0)) _) _).trans
    (QuadraticAlgebra.algebraMap_norm_eq_mul_star z)

/-- The norm and trace of an algebraic integer in the concrete quadratic
algebra are rational algebraic integers, hence ordinary integers. -/
theorem integral_coordinates (d : ℤ) [Fact (Squarefree d)] [Fact (d≠1)]
    (x : 𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0)) :
    (∃ a : ℤ, (a:ℚ)=QuadraticAlgebra.trace (x : QuadraticAlgebra ℚ (d:ℚ) 0)) ∧
    (∃ e : ℤ, (e:ℚ)=QuadraticAlgebra.norm (x : QuadraticAlgebra ℚ (d:ℚ) 0)) := by
  let K := QuadraticAlgebra ℚ (d:ℚ) 0
  let z : K := x
  have zi : IsIntegral ℤ z := x.property
  have si : IsIntegral ℤ (star z) := map_isIntegral_int (starRingEnd K) zi
  refine ⟨integral_rational (K:=K) (QuadraticAlgebra.trace z) ?_,
    integral_rational (K:=K) (QuadraticAlgebra.norm z) ?_⟩
  · rw [trace_scalar d z]
    exact zi.add si
  · rw [norm_scalar d z]
    exact zi.mul si

/-- Squaring the original unit kills its norm sign. Its trace is a fixed
integer t=A²−2e with e=±1, providing a scalar recurrence for every prime. -/
theorem square_unit_coordinates (d : ℤ) [Fact (Squarefree d)] [Fact (d≠1)]
    (η : (𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))ˣ) :
    ∃ A e : ℤ, (e=1 ∨ e= -1) ∧
      (A:ℚ)=QuadraticAlgebra.trace ((η:𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0)) : QuadraticAlgebra ℚ (d:ℚ) 0) ∧
      (e:ℚ)=QuadraticAlgebra.norm ((η:𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0)) : QuadraticAlgebra ℚ (d:ℚ) 0) ∧
      ((A^2-2*e:ℤ):𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0)) =
        ((η^2:(𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))ˣ):𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))+
        ((η^2)⁻¹:(𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))ˣ) := by
  let K := QuadraticAlgebra ℚ (d:ℚ) 0
  let x : K := (η:𝓞 K)
  let y : K := ((η⁻¹: (𝓞 K)ˣ):𝓞 K)
  obtain ⟨⟨A,hA⟩,⟨e,he⟩⟩ := integral_coordinates d (η:𝓞 K)
  obtain ⟨f,hf⟩ := (integral_coordinates d (↑(η⁻¹):𝓞 K)).2
  have xy : x*y=1 := by
    have eq := congrArg (algebraMap (𝓞 K) K) η.mul_inv
    simpa only [map_mul,map_one] using eq
  have pair : e*f=1 := by
    have h : (e:ℚ)*(f:ℚ)=1 := by
      rw [he,hf]
      change QuadraticAlgebra.norm x*QuadraticAlgebra.norm y=1
      rw [←map_mul,xy,map_one]
    exact_mod_cast h
  have unit : IsUnit e := isUnit_iff_exists.mpr ⟨f,pair,by simpa [mul_comm] using pair⟩
  have sign : e=1 ∨ e= -1 := Int.isUnit_iff.mp unit
  have esq : (e:K)^2=1 := by rcases sign with h|h <;> simp [h]
  have trace : (A:K)=x+star x := by
    have h := congrArg (algebraMap ℚ K) hA
    exact (by simpa only [map_intCast] using h : (A:K)=algebraMap ℚ K (QuadraticAlgebra.trace x)).trans (trace_scalar d x)
  have norm : (e:K)=x*star x := by
    have h := congrArg (algebraMap ℚ K) he
    exact (by simpa only [map_intCast] using h : (e:K)=algebraMap ℚ K (QuadraticAlgebra.norm x)).trans (norm_scalar d x)
  have st : star x=(e:K)*y := by calc
    star x = (x*y)*star x := by rw [xy,one_mul]
    _ = (x*star x)*y := by ring
    _ = _ := by rw [←norm]
  have sy : (star x)^2=y^2 := by rw [st,mul_pow,esq,one_mul]
  refine ⟨A,e,sign,hA,he,?_⟩
  apply NumberField.RingOfIntegers.ext
  change algebraMap (𝓞 K) K _=algebraMap (𝓞 K) K _
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,map_add,Units.val_pow_eq_pow_val,map_pow]
  change (A:K)^2-2*(e:K)=x^2+y^2
  rw [trace,norm,←sy]
  ring


/-- Cassini's identity when the second Lucas parameter is one. -/
theorem cassini (t : ℤ) (n : ℕ) :
    LucasSequence.U t 1 (n+1)^2 - t*LucasSequence.U t 1 (n+1)*LucasSequence.U t 1 n
      + LucasSequence.U t 1 n^2=1 := by
  induction n with
  | zero => simp [LucasSequence.U]
  | succ n ih =>
    simp only [LucasSequence.U,one_mul]
    linear_combination ih

theorem companion_trace (t : ℤ) (n : ℕ) :
    LucasSequence.V t 1 n=2*LucasSequence.U t 1 (n+1)-t*LucasSequence.U t 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LucasSequence.V,LucasSequence.U]
  | one => simp [LucasSequence.V,LucasSequence.U]; ring
  | more n ih next =>
    simp only [LucasSequence.V,one_mul]
    rw [next,ih]
    simp only [LucasSequence.U,one_mul]
    ring

theorem companion_product (t : ℤ) (n : ℕ) :
    (LucasSequence.V t 1 n-2)*(LucasSequence.V t 1 n+2) =
    (t^2-4)*(LucasSequence.U t 1 n)^2 := by
  rw [companion_trace t n]
  linear_combination 4*cassini t n

/-- At indices where the two conjugate factors can be cancelled, the
fourth-power trace test is exactly a square divisibility test on U. -/
theorem companion_test (a t : ℤ) (n : ℕ) (disc : IsCoprime a (t^2-4))
    (other : IsCoprime a (LucasSequence.V t 1 n+2)) :
    a^4 ∣ LucasSequence.V t 1 n-2 ↔ a^2 ∣ LucasSequence.U t 1 n := by
  let V := LucasSequence.V t 1 n
  let U := LucasSequence.U t 1 n
  have product : (V-2)*(V+2)=(t^2-4)*U^2 := companion_product t n
  have sq : a^4 ∣ U^2 ↔ a^2 ∣ U := by
    rw [show a^4=(a^2)^2 by ring]
    exact IsIntegrallyClosed.pow_dvd_pow_iff (n:=2) (by decide)
  constructor
  · intro h
    apply sq.mp
    apply disc.pow_left.dvd_of_dvd_mul_left
    rw [←product]
    exact dvd_mul_of_dvd_left h _
  · intro h
    apply other.pow_left.dvd_of_dvd_mul_right
    rw [product]
    exact dvd_mul_of_dvd_right (sq.mpr h) _


/-- A nontrivial real quadratic unit gives a nondegenerate integer trace. -/
theorem trace_at_least_three {R : Type*} [CommRing R] [IsDomain R] (η : Rˣ)
    (posUnit : η≠1) (negUnit : η≠ -1) (d A e : ℤ) (positive : 2≤d)
    (sign : e=1 ∨ e= -1) (square : ∃ r : ℚ, (A:ℚ)^2-4*(e:ℚ)=(d:ℚ)*r^2)
    (base : ((A^2-2*e:ℤ):R)=((η^2:Rˣ):R)+((η^2)⁻¹:Rˣ)) : 3≤A^2-2*e := by
  obtain ⟨r,hr⟩ := square
  have lower : 2≤A^2-2*e := by
    rcases sign with he|he
    · subst e
      simp only [Int.cast_one,mul_one] at hr
      have hd : 0≤(d:ℚ) := by exact_mod_cast (by omega : 0≤d)
      have h : 4≤(A:ℚ)^2 := by nlinarith [mul_nonneg hd (sq_nonneg r)]
      have hi : 4≤A^2 := by exact_mod_cast h
      omega
    · subst e
      nlinarith [sq_nonneg A]
  by_contra! small
  have ht : A^2-2*e=2 := by omega
  let u := η^2
  have h : (2:R)=(u:R)+(↑(u⁻¹):R) := by simpa only [ht,Int.cast_ofNat] using base
  have vanish : ((u:R)-1)^2=0 := by
    have eq := congrArg (fun z : R => (u:R)*z) h
    linear_combination -eq - u.mul_inv
  have one : (u:R)=1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero vanish)
  have either : (η:R)=1 ∨ (η:R)= -1 := sq_eq_one_iff.mp (by simpa [u] using one)
  rcases either with eq|eq
  · exact posUnit (Units.ext eq)
  · exact negUnit (Units.ext eq)


/-- Outside the finitely many prime divisors of the sequence discriminant,
the fourth-power test requires only a mod-p choice of trace sign and a
mod-p² companion term. -/
theorem prime_companion_test (p : ℕ) (prime : p.Prime) (odd : Odd p) (t : ℤ) (n : ℕ)
    (good : ¬(p:ℤ) ∣ t^2-4) :
    (p:ℤ)^4 ∣ LucasSequence.V t 1 n-2 ↔
      (p:ℤ) ∣ LucasSequence.V t 1 n-2 ∧ (p:ℤ)^2 ∣ LucasSequence.U t 1 n := by
  let V := LucasSequence.V t 1 n
  have hp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp prime
  have four : ¬(p:ℤ) ∣ 4 := by
    intro h
    have hn : p ∣ 4 := by exact_mod_cast h
    have two : p ∣ 2 := prime.dvd_of_dvd_pow (n:=2) (by simpa using hn)
    have same := (Nat.dvd_prime Nat.prime_two).mp two
    obtain ⟨k,hk⟩ := odd
    have low := prime.two_le
    omega
  have other (residue : (p:ℤ) ∣ V-2) : IsCoprime (p:ℤ) (V+2) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro plus
    have difference := dvd_sub plus residue
    rw [show V+2-(V-2)=4 by ring] at difference
    exact four difference
  have first : (p:ℤ) ∣ (p:ℤ)^4 := dvd_pow_self _ (by decide)
  constructor
  · intro h
    have residue := first.trans h
    exact ⟨residue,(companion_test _ _ _ (hp.coprime_iff_not_dvd.mpr good) (other residue)).mp h⟩
  · rintro ⟨residue,h⟩
    exact (companion_test _ _ _ (hp.coprime_iff_not_dvd.mpr good) (other residue)).mpr h


theorem finite_exceptional_primes (t : ℤ) (large : 3≤t) :
    {p : ℕ | (p:ℤ) ∣ t^2-4}.Finite := by
  have positive : 0<t^2-4 := by nlinarith [sq_nonneg (t-3)]
  have nonzero : (t^2-4).natAbs≠0 := by
    simpa using (ne_of_gt positive)
  apply (Set.finite_Iic (t^2-4).natAbs).subset
  intro p hp
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) (Int.natCast_dvd.mp hp)


/-- Frobenius fixes the two quadratic roots at split primes and
interchanges them at inert primes. This supplies the required trace sign. -/
theorem trace_two_mod_prime (A e : ℤ) (sign : e=1 ∨ e= -1) (p : ℕ)
    (prime : p.Prime) (odd : Odd p) (good : ¬(p:ℤ) ∣ A^2-4*e) :
    (p:ℤ) ∣ LucasSequence.V (A^2-2*e) 1
      (if jacobiSym (A^2-4*e) p=1 then (p-1)/2 else p+1)-2 := by
  let : Fact p.Prime := ⟨prime⟩
  let F := AlgebraicClosure (ZMod p)
  let emb := algebraMap (ZMod p) F
  let δ : ℤ := A^2-4*e
  let χ : ℤ := jacobiSym δ p
  have parity : 2*(p/2)+1=p := by obtain ⟨k,hk⟩ := odd; omega
  have nz2 : (2:ZMod p)≠0 := by
    intro h
    have hp2 : p ∣ 2 := by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h)
    have same := (Nat.dvd_prime Nat.prime_two).mp hp2
    obtain ⟨k,hk⟩ := odd
    have low := prime.two_le
    omega
  have two : (2:F)≠0 := by
    have h := (map_ne_zero_iff emb emb.injective).mpr nz2
    simpa only [map_ofNat] using h
  have frob (z : ℤ) : (z:F)^p=(z:F) := by
    have h := congrArg emb (ZMod.pow_card (z:ZMod p))
    simpa only [map_pow,map_intCast] using h
  have euler : (δ:F)^(p/2)=(χ:F) := by
    have h := congrArg emb (legendreSym.eq_pow p δ).symm
    simpa only [map_pow,map_intCast,jacobiSym.legendreSym.to_jacobiSym,χ] using h
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (δ:F) (n:=2) (by decide)
  have fs : s^p=(χ:F)*s := by
    calc s^p=s^(2*(p/2)+1) := congrArg (s^·) parity.symm
         _=(s^2)^(p/2)*s := by rw [pow_succ,pow_mul]
         _=_ := by rw [hs,euler]
  let x : F := ((A:F)+s)/2
  let y : F := ((A:F)-s)/2
  have sum : x+y=(A:F) := by
    dsimp only [x,y]
    rw [←add_div,div_eq_iff two]
    ring
  have scale (k : ℤ) : ((k*e:ℤ):F)=(k:F)*(e:F) := map_mul (Int.castRingHom F) k e
  have prod : x*y=(e:F) := by
    have h : s^2=(A:F)^2-4*(e:F) := by simpa only [δ,Int.cast_sub,Int.cast_pow,scale,Int.cast_ofNat] using hs
    dsimp only [x,y]
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero two two)]
    linear_combination -h
  have esq : (e:F)^2=1 := by rcases sign with h|h <;> simp [h]
  have roots : x^2*y^2=1 := by rw [←mul_pow,prod,esq]
  let u : Fˣ := ⟨x^2,y^2,roots,by simpa [mul_comm] using roots⟩
  have base : ((A^2-2*e:ℤ):F)=(u:F)+(↑(u⁻¹):F) := by
    change ((A^2-2*e:ℤ):F)=x^2+y^2
    simp only [Int.cast_sub,Int.cast_pow,scale,Int.cast_ofNat]
    rw [←sum,←prod]
    ring
  have fx : x^p=((A:F)+(χ:F)*s)/2 := by
    dsimp [x]
    rw [div_pow,add_pow_char,frob A,fs]
    have h : (2:F)^p=2 := by simpa only [Int.cast_ofNat] using frob 2
    rw [h]
  have fy : y^p=((A:F)-(χ:F)*s)/2 := by
    dsimp [y]
    rw [div_pow,sub_pow_char,frob A,fs]
    have h : (2:F)^p=2 := by simpa only [Int.cast_ofNat] using frob 2
    rw [h]
  have choices : χ=1 ∨ χ= -1 := by
    rw [show χ=legendreSym p δ from (jacobiSym.legendreSym.to_jacobiSym p δ).symm]
    exact legendreSym.eq_one_or_neg_one p (fun h => good ((ZMod.intCast_zmod_eq_zero_iff_dvd δ p).mp h))
  let n := if χ=1 then (p-1)/2 else p+1
  have powers : (x^2)^n=1 ∧ (y^2)^n=1 := by
    rcases choices with hc|hc
    · have index : 2*n=p-1 := by dsimp [n]; rw [if_pos hc]; omega
      have xfixed : x^p=x := by simpa [hc,x] using fx
      have yfixed : y^p=y := by simpa [hc,y] using fy
      have lower (z : F) (nonzero : z≠0) (fixed : z^p=z) : z^(p-1)=1 := by
        apply mul_right_cancel₀ nonzero
        rw [←pow_succ,show p-1+1=p by have := prime.pos; omega,one_mul,fixed]
      have xp : x≠0 := by intro h; simp [h] at roots
      have yp : y≠0 := by intro h; simp [h] at roots
      rw [←pow_mul,←pow_mul,index]
      exact ⟨lower x xp xfixed,lower y yp yfixed⟩
    · have index : n=p+1 := by simp [n,hc]
      have xswap : x^p=y := by simpa only [hc,Int.cast_neg,Int.cast_one,neg_one_mul,←sub_eq_add_neg,y] using fx
      have yswap : y^p=x := by simpa only [hc,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add,x] using fy
      have xpower : x^(p+1)=(e:F) := by rw [pow_succ,xswap,mul_comm,prod]
      have ypower : y^(p+1)=(e:F) := by rw [pow_succ,yswap,prod]
      rw [index,←pow_mul,←pow_mul,Nat.mul_comm 2 (p+1),pow_mul,pow_mul,xpower,ypower,esq]
      exact ⟨rfl,rfl⟩
  have trace := lucas_identity u (A^2-2*e) base n
  change ((LucasSequence.V (A^2-2*e) 1 n:ℤ):F)=(x^2)^n+(y^2)^n at trace
  rw [powers.1,powers.2] at trace
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  apply emb.injective
  rw [map_intCast,map_zero,Int.cast_sub,Int.cast_ofNat]
  change ((LucasSequence.V (A^2-2*e) 1 n:ℤ):F)-2=0
  rw [trace]
  ring


private theorem rational_trace (d : ℚ) (x : QuadraticAlgebra ℚ d 0) :
    Algebra.trace ℚ (QuadraticAlgebra ℚ d 0) x=2*x.re := by
  let b := QuadraticAlgebra.basis d (0:ℚ)
  have b0 : b 0=⟨1,0⟩ := by simp [b,QuadraticAlgebra.basis,Module.Basis.coe_ofEquivFun]
  have b1 : b 1=⟨0,1⟩ := by simp [b,QuadraticAlgebra.basis,Module.Basis.coe_ofEquivFun]
  rw [Algebra.trace_eq_matrix_trace b,Matrix.trace,Fin.sum_univ_two]
  simp only [Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply,
    b0,b1,Matrix.diag_apply]
  change (x*⟨1,0⟩).re+(x*⟨0,1⟩).im=_
  simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

private theorem rational_discr (d : ℚ) (v : Fin 2 → QuadraticAlgebra ℚ d 0) :
    Algebra.discr ℚ v=d*(2*((v 0).re*(v 1).im-(v 0).im*(v 1).re))^2 := by
  rw [Algebra.discr_def,Matrix.det_fin_two]
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,rational_trace,QuadraticAlgebra.re_mul]
  ring

theorem field_discr_square_class (d : ℤ) [Fact (Squarefree d)] [Fact (d≠1)] :
    ∃ r : ℚ, (NumberField.discr (QuadraticAlgebra ℚ (d:ℚ) 0):ℚ)=(d:ℚ)*r^2 := by
  classical
  let K := QuadraticAlgebra ℚ (d:ℚ) 0
  let b := NumberField.integralBasis K
  let c := QuadraticAlgebra.basis (d:ℚ) (0:ℚ)
  let e := b.indexEquiv c
  let v : Fin 2 → K := b ∘ e.symm
  refine ⟨2*((v 0).re*(v 1).im-(v 0).im*(v 1).re),?_⟩
  rw [NumberField.coe_discr,←Algebra.discr_reindex ℚ b e]
  exact rational_discr _ v

/-- Rationally square-equivalent nonzero integer discriminants have the
same prime character outside the divisors of a single numerator and denominator. -/
theorem eventual_jacobi (D Δ : ℤ) (hΔ : Δ≠0) (q : ℚ) (square : (Δ:ℚ)=(D:ℚ)*q^2) :
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → jacobiSym D p=jacobiSym Δ p := by
  have qnz : q≠0 := by
    intro h
    have h' : (Δ:ℚ)=0 := by simpa [h] using square
    exact hΔ (by exact_mod_cast h')
  have frac : (q.num:ℚ)/(q.den:ℚ)=q := Rat.num_div_den q
  have nnz : q.num≠0 := by
    intro h
    apply qnz
    rw [←frac,h]
    simp
  have dnz : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  have clear : Δ*(q.den:ℤ)^2=D*q.num^2 := by
    have h : (Δ:ℚ)*(q.den:ℚ)^2=(D:ℚ)*(q.num:ℚ)^2 := by
      calc (Δ:ℚ)*(q.den:ℚ)^2=(D:ℚ)*((q.num:ℚ)/(q.den:ℚ))^2*(q.den:ℚ)^2 := by rw [frac,square]
           _=_ := by field_simp
    exact_mod_cast h
  refine ⟨max q.den q.num.natAbs,?_⟩
  intro p prime bound
  let : Fact p.Prime := ⟨prime⟩
  have dn : ¬(p:ℤ) ∣ (q.den:ℤ) := by
    intro h
    have le := Nat.le_of_dvd q.den_pos (Int.natCast_dvd_natCast.mp h)
    omega
  have nn : ¬(p:ℤ) ∣ q.num := by
    intro h
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr nnz) (Int.natCast_dvd.mp h)
    omega
  have sq1 (a : ℤ) (h : ¬(p:ℤ) ∣ a) : legendreSym p (a^2)=1 :=
    legendreSym.sq_one' p (fun zero => h ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp zero))
  have char := congrArg (legendreSym p) clear
  rw [legendreSym.mul,legendreSym.mul,sq1 _ dn,sq1 _ nn,mul_one,mul_one] at char
  simpa only [jacobiSym.legendreSym.to_jacobiSym] using char.symm

/-- Fixed scalar data for a squared quadratic unit. The rational square
records the original quadratic radicand. -/
def H1 : Prop := ∀ (d : ℤ) [Fact (Squarefree d)] [Fact (d≠1)]
    (η : (𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))ˣ), ∃ A e : ℤ, (e=1 ∨ e= -1) ∧
      (∃ r : ℚ, (A:ℚ)^2-4*(e:ℚ)=(d:ℚ)*r^2) ∧
      ((A^2-2*e:ℤ):𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0)) =
        ((η^2:(𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))ˣ):𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))+
        ((η^2)⁻¹:(𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))ˣ)

theorem fixed_coordinates : H1 := by
  intro d _ _ η
  obtain ⟨A,e,sign,tr,no,base⟩ := square_unit_coordinates d η
  let x : QuadraticAlgebra ℚ (d:ℚ) 0 := (η:𝓞 (QuadraticAlgebra ℚ (d:ℚ) 0))
  refine ⟨A,e,sign,⟨2*x.im,?_⟩,base⟩
  rw [tr,no]
  change (QuadraticAlgebra.trace x)^2-4*QuadraticAlgebra.norm x=_
  rw [QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def]
  ring

private def halfIndex (D : ℤ) (p : ℕ) := if jacobiSym D p=1 then (p-1)/2 else p+1

/-- Every second term of U follows the Lucas recurrence attached to the
squared quadratic roots. -/
theorem even_sequence (A e : ℤ) (sign : e=1 ∨ e= -1) (n : ℕ) :
    LucasSequence.U A e (2*n)=A*LucasSequence.U (A^2-2*e) 1 n := by
  have esq : e^2=1 := by rcases sign with h|h <;> simp [h]
  have step (k : ℕ) : LucasSequence.U A e (k+4)=
      (A^2-2*e)*LucasSequence.U A e (k+2)-LucasSequence.U A e k := by
    simp only [LucasSequence.U]
    linear_combination -LucasSequence.U A e k * esq
  induction n using Nat.twoStepInduction with
  | zero => simp [LucasSequence.U]
  | one => simp [LucasSequence.U]
  | more n ih next =>
    rw [show 2*(n+2)=2*n+4 by omega,step,show 2*n+2=2*(n+1) by omega,next,ih]
    simp only [LucasSequence.U,one_mul]
    ring

theorem lucas_addition (A e : ℤ) (m n : ℕ) : LucasSequence.U A e (m+n+1)=
    LucasSequence.U A e (m+1)*LucasSequence.U A e (n+1)-
      e*LucasSequence.U A e m*LucasSequence.U A e n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LucasSequence.U]
  | one =>
    rw [show m+1+1=m+2 by omega]
    simp [LucasSequence.U]
    ring
  | more n ih next =>
    rw [show m+(n+2)+1=(m+n+1)+2 by omega,LucasSequence.U,show m+n+1+1=m+(n+1)+1 by omega,next,ih]
    simp only [LucasSequence.U]
    ring

theorem divides_double_index (A e : ℤ) (n : ℕ) :
    LucasSequence.U A e n ∣ LucasSequence.U A e (2*n) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [show 2*(k+1)=(k+1)+k+1 by omega,lucas_addition]
    exact ⟨LucasSequence.U A e (k+1+1)-e*LucasSequence.U A e k,by ring⟩

/-- At every eligible prime outside the divisors of A, the project's
standard Lucas–Wieferich congruence supplies the squared-unit companion
congruence, for both the split and the inert index. -/
theorem of_lucas_wieferich (A e : ℤ) (sign : e=1 ∨ e= -1) (p : ℕ)
    (eligible : IsLucasWieferichPrime A e p) (away : ¬(p:ℤ) ∣ A) :
    (p:ℤ)^2 ∣ LucasSequence.U (A^2-2*e) 1 (halfIndex (A^2-4*e) p) := by
  let Δ := A^2-4*e
  have hp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp eligible.prime
  have prime : Fact p.Prime := ⟨eligible.prime⟩
  have choices : jacobiSym Δ p=1 ∨ jacobiSym Δ p= -1 := by
    rw [←jacobiSym.legendreSym.to_jacobiSym p Δ]
    exact legendreSym.eq_one_or_neg_one p (fun h => eligible.not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp h))
  have old := Int.modEq_zero_iff_dvd.mp eligible.modeq
  have h : (p:ℤ)^2 ∣ LucasSequence.U A e (2*halfIndex Δ p) := by
    rcases choices with split|inert
    · have odd := eligible.odd
      obtain ⟨k,hk⟩ := odd
      have index : ((p:ℤ)-jacobiSym Δ p).toNat=2*halfIndex Δ p := by
        simp only [halfIndex,split,if_true]
        omega
      change (p:ℤ)^2 ∣ LucasSequence.U A e ((p:ℤ)-jacobiSym Δ p).toNat at old
      rwa [index] at old
    · have index : ((p:ℤ)-jacobiSym Δ p).toNat=halfIndex Δ p := by
        simp [halfIndex,inert]
      change (p:ℤ)^2 ∣ LucasSequence.U A e ((p:ℤ)-jacobiSym Δ p).toNat at old
      rw [index] at old
      exact old.trans (divides_double_index _ _ _)
  rw [even_sequence A e sign] at h
  exact (hp.coprime_iff_not_dvd.mpr away).pow_left.dvd_of_dvd_mul_left h

/-- Linear evaluation of the two adjacent U terms for concrete certificates. -/
private def consecutiveU (A e : ℤ) : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | n+1 => let z := consecutiveU A e n
           (z.2,A*z.2-e*z.1)

private theorem consecutiveU_correct (A e : ℤ) (n : ℕ) :
    consecutiveU A e n=(LucasSequence.U A e n,LucasSequence.U A e (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [consecutiveU,ih,LucasSequence.U]

/-- Eight concrete Lucas–Wieferich witnesses for four real quadratic
fields, checked by reduction in Lean's kernel. -/
theorem concrete_witnesses :
    IsLucasWieferichPrime 3 (-1) 241 ∧ IsLucasWieferichPrime 5 (-1) 3 ∧
    IsLucasWieferichPrime 5 (-1) 11 ∧ IsLucasWieferichPrime 12 (-1) 7 ∧
    IsLucasWieferichPrime 12 (-1) 89 ∧ IsLucasWieferichPrime 12 (-1) 257 ∧
    IsLucasWieferichPrime 12 (-1) 631 ∧ IsLucasWieferichPrime 7 (-1) 5 := by
  have evalU (A e : ℤ) (n : ℕ) : LucasSequence.U A e n=(consecutiveU A e n).1 :=
    (congrArg Prod.fst (consecutiveU_correct A e n)).symm
  repeat' apply And.intro
  all_goals
    refine ⟨by norm_num,by decide,by decide,?_⟩
    rw [Int.modEq_zero_iff_dvd,evalU]
    decide +kernel

theorem exponent_eq_twice (D : ℤ) (p : ℕ) (odd : Odd p) :
    (if jacobiSym D p=1 then p-1 else 2*p+2)=2*halfIndex D p := by
  dsimp [halfIndex]
  obtain ⟨k,hk⟩ := odd
  split_ifs <;> omega

/-- The remaining conjecture is the infinitude of the project's standard
Lucas–Wieferich primes for a fixed nondegenerate quadratic-unit signature. -/
def H2 : Prop := ∀ (d A e : ℤ), 2≤d → Squarefree d → d ≡ 1 [ZMOD 4] →
    (e=1 ∨ e= -1) → 3≤A^2-2*e → (∃ r : ℚ, (A:ℚ)^2-4*(e:ℚ)=(d:ℚ)*r^2) →
    {p : ℕ | IsLucasWieferichPrime A e p}.Infinite

theorem main : H1 → H2 → OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1.H1 := by
  intro coordinates search d hd squarefree _ residue η posUnit negUnit _
  let K := QuadraticAlgebra ℚ (d:ℚ) 0
  let D := NumberField.discr K
  obtain ⟨A,e,sign,square,base⟩ := coordinates d η
  have lower := trace_at_least_three η posUnit negUnit d A e hd sign square base
  let t := A^2-2*e
  let Δ := A^2-4*e
  have dt : t^2-4≠0 := by change 3≤t at lower; nlinarith [sq_nonneg (t-3)]
  have prod : t^2-4=A^2*Δ := by rcases sign with h|h <;> simp only [t,Δ,h] <;> ring
  have hn : Δ≠0 := by intro zero; exact dt (by rw [prod,zero,mul_zero])
  have hA : A≠0 := by intro zero; exact dt (by rw [prod,zero]; ring)
  have hD : D≠0 := NumberField.discr_ne_zero K
  obtain ⟨s,den⟩ := field_discr_square_class d
  change (D:ℚ)=(d:ℚ)*s^2 at den
  have snz : s≠0 := by
    intro zero
    have h : (D:ℚ)=0 := by simpa [zero] using den
    exact hD (by exact_mod_cast h)
  obtain ⟨r,num⟩ := square
  have ratio : (Δ:ℚ)=(D:ℚ)*(r/s)^2 := by
    simp only [Δ,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat]
    rw [num,den]
    field_simp
  obtain ⟨B,chars⟩ := eventual_jacobi D Δ hn (r/s) ratio
  have candidates := search d A e hd squarefree.out residue sign lower ⟨r,num⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro k
  obtain ⟨p,hp,high⟩ := candidates.exists_gt (max k (max B (max A.natAbs (max D.natAbs (max Δ.natAbs (t^2-4).natAbs)))))
  change IsLucasWieferichPrime A e p at hp
  have prime := hp.prime
  have odd := hp.odd
  have beyond (a : ℤ) (nz : a≠0) (large : a.natAbs<p) : ¬(p:ℤ) ∣ a :=
    fun h => (not_le_of_gt large) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natCast_dvd.mp h))
  have companion := of_lucas_wieferich A e sign p hp (beyond A hA (by omega))
  have unramified := beyond D hD (by omega)
  have good := beyond (t^2-4) dt (by omega)
  have primeDelta := beyond Δ hn (by omega)
  have same : halfIndex D p=halfIndex Δ p := by unfold halfIndex; rw [chars p prime (by omega)]
  have trace := trace_two_mod_prime A e sign p prime odd primeDelta
  have test := (prime_companion_test p prime odd t (halfIndex Δ p) good).mpr ⟨trace,companion⟩
  refine ⟨p,⟨prime,odd,unramified,?_⟩,by omega⟩
  change (p:𝓞 K)^2 ∣ (η:𝓞 K)^(if jacobiSym D p=1 then p-1 else 2*p+2)-1
  rw [exponent_eq_twice D p odd,pow_mul,same]
  exact (scalar_test (K:=K) (η^2) t base p (halfIndex Δ p) prime.pos).mpr test
end OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H1_R1
