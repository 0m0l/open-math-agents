import OMAReductions.R_oeis_a085044_R3
import Mathlib

/-! Simultaneous prime values suffice for the residual divisor-count equation.
For even divisor count we formalize the local calculation for the two linear
forms described in the parent reduction. For odd divisor count, write
τ(n)+1=2b. Lift a square root of −n modulo an odd prime power A=r^b and
write n+T²=AC. We check that T+Az and C+2Tz+Az² have no common local
obstruction. Prime values t and q with q>r give the witness k=t², since
n+k=Aq and its divisor count is 2(b+1)=τ(n)+3.
-/

-- Credit: @nixhound
namespace OMA.R_oeis_a085044_R3_H2_R2

/-- A prime pair at even separation after multiplication by a prime power.
The local condition says that no prime always divides one of the forms. -/
def H1 : Prop := ∀ n r t : ℕ, 0 < n → Even n → n < r → r.Prime →
  n.divisors.card = 2*t →
  (∀ p : ℕ, p.Prime → ∃ z : ℕ, ¬p ∣ (z+n)*(r^t*z+(r^t-1)*n)) →
  ∃ z : ℕ, r < z+n ∧ (z+n).Prime ∧ (r^t*z+(r^t-1)*n).Prime

/-- One simultaneous prime value of a linear form and a quadratic form of
negative discriminant, on the progression adapted to an even shift. -/
def H2 : Prop := ∀ n r b T C : ℕ, 0 < n → Even n → r.Prime → Odd r →
  0 < b → n.divisors.card+1 = 2*b → 0 < T → T.Coprime r → r^b*C = n+T^2 →
  Irreducible (Polynomial.C ((r^b : ℕ) : ℚ)*Polynomial.X^2 +
    Polynomial.C (2*(T:ℚ))*Polynomial.X + Polynomial.C (C:ℚ)) →
  (∀ p : ℕ, p.Prime → ∃ z : ℕ, ¬p ∣ (T+r^b*z)*(C+2*T*z+r^b*z^2)) →
  ∃ z : ℕ, r < C+2*T*z+r^b*z^2 ∧
    (T+r^b*z).Prime ∧ (C+2*T*z+r^b*z^2).Prime


lemma tau_pair_residue {n A p : ℕ} (even : Even n) (cop : A.Coprime n) (hp : p.Prime) :
    ∃ x : ℕ, ¬p ∣ x ∧ ¬ A*x ≡ n [MOD p] := by
  by_cases one : A ≡ n [MOD p]
  · have two : p ≠ 2 := by
      rintro rfl
      have hn : 2 ∣ n := even.two_dvd
      exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes cop ((one.dvd_iff (dvd_refl _)).mpr hn) hn)
    refine ⟨2, fun d => two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d), ?_⟩
    intro both
    have dA := (one.trans both.symm).dvd'
    have hA : p ∣ A := by simpa [Nat.mul_two] using dA
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes cop hA ((one.dvd_iff (dvd_refl _)).mp hA))
  · exact ⟨1, hp.not_dvd_one, by simpa using one⟩

lemma tau_pair_admissible {n A p : ℕ} (even : Even n) (cop : A.Coprime n)
    (hA : 0 < A) (hp : p.Prime) :
    ∃ x : ℕ, ¬ p ∣ x+n ∧ ¬ p ∣ A*x+(A-1)*n := by
  obtain ⟨u, hunit, hgap⟩ := tau_pair_residue even cop hp
  let x := (p-1)*n+u
  have size : x+n = p*n+u := calc
    _ = (p-1+1)*n+u := by dsimp [x]; ring
    _ = _ := by rw [Nat.sub_add_cancel hp.pos]
  have residue : x+n ≡ u [MOD p] := by rw [size]; simp [Nat.ModEq,Nat.add_mod]
  refine ⟨x, fun d => hunit ((residue.dvd_iff (dvd_refl _)).mp d), ?_⟩
  intro d
  have eqn : A*(x+n) = (A*x+(A-1)*n)+n := calc
    _ = A*x+(A-1+1)*n := by rw [Nat.sub_add_cancel hA, Nat.mul_add]
    _ = _ := by ring
  have h : A*(x+n) ≡ n [MOD p] := by
    rw [eqn]
    simpa using (d.modEq_zero_nat.add_right n)
  exact hgap ((residue.mul_left A).symm.trans h)

theorem even_count_from_prime_pairs
    (pairs : H1)
    {n : ℕ} (hn : 0 < n) (en : Even n) (ec : Even n.divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card+k.divisors.card = (n+k).divisors.card := by
  obtain ⟨t, ht⟩ := ec
  obtain ⟨l, hl, pl⟩ := Nat.exists_infinite_primes (n+1)
  let A := l^t
  have hpA : 0 < A := pow_pos pl.pos t
  have cop : A.Coprime n := (pl.coprime_iff_not_dvd.mpr
    (fun d => Nat.not_lt_of_ge (Nat.le_of_dvd hn d) (by omega))).pow_left t
  obtain ⟨z, hz, hq, hk⟩ := pairs n l t hn en (by omega) pl (by omega) (by
    intro p hp
    obtain ⟨x, hx, hy⟩ := tau_pair_admissible en cop hpA hp
    exact ⟨x, by simpa using hp.not_dvd_mul hx hy⟩)
  refine ⟨A*z+(A-1)*n, OMA.R_oeis_a085044_R3.prime_pair (b := t) (by omega) pl hq hk hz.ne ?_⟩
  change n+(A*z+(A-1)*n) = A*(z+n)
  calc
    _ = A*z+(A-1+1)*n := by ring
    _ = _ := by rw [Nat.sub_add_cancel hpA, Nat.mul_add]


lemma square_polynomial_root (n b : ℕ) (hn : 0 < n) (he : Even n) (_hb : 0 < b) :
    ∃ r T : ℕ, r.Prime ∧ Odd r ∧ 0 < T ∧ T.Coprime r ∧
      r^b ∣ n+T^2 ∧ (3 ∣ n+1 → r = 3) := by
  have obtain_prime : ∃ r : ℕ, r.Prime ∧ r ∣ n+1 ∧ (3 ∣ n+1 → r = 3) := by
    by_cases h : 3 ∣ n+1
    · exact ⟨3, by decide, h, fun _ => rfl⟩
    · obtain ⟨r, hr, d⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
      exact ⟨r,hr,d,fun h' => (h h').elim⟩
  obtain ⟨r, hr, d, special⟩ := obtain_prime
  have hodd : Odd r := hr.odd_of_ne_two (by
    rintro rfl
    obtain ⟨v,hv⟩ := he
    omega)
  have unit : ¬ r ∣ n := by
    intro h
    have div1 : r ∣ 1 := by simpa using Nat.dvd_sub d h
    exact hr.not_dvd_one div1
  let : Fact r.Prime := ⟨hr⟩
  have power_odd : Odd (r^b) := hodd.pow
  have lift := padicValNat.pow_add_pow (p:=r) (x:=n) (y:=1) hodd d unit power_odd
  simp only [one_pow,padicValNat.prime_pow] at lift
  have multiple : r^b ∣ n^(r^b)+1 := (padicValNat_dvd_iff_le (p:=r) (by positivity)).2 (by omega)
  obtain ⟨v, hv⟩ := power_odd
  refine ⟨r,n^(v+1),hr,hodd,pow_pos hn _,(hr.coprime_iff_not_dvd.mpr unit).symm.pow_left _,?_,special⟩
  have eq : n+(n^(v+1))^2 = (n^(r^b)+1)*n := by
    have ex : (v+1)*2 = r^b + 1 := by omega
    rw [←pow_mul,ex,pow_succ]
    ring
  rw [eq]
  exact dvd_mul_of_dvd_left multiple n


theorem quadratic_local_admissible {n r b T C : ℕ} (evenN : Even n)
    (hr : r.Prime) (oddR : Odd r) (hb : 0 < b) (cop : T.Coprime r)
    (eq : r^b*C = n+T^2) (three : 3 ∣ n+1 → r=3) :
    ∀ p : ℕ, p.Prime → ∃ z : ℕ, ¬p ∣ (T+r^b*z)*(C+2*T*z+r^b*z^2) := by
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := (r : ZMod p)^b
  have rel : A*(C:ZMod p) = (n:ZMod p)+(T:ZMod p)^2 := by
    dsimp [A]
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add] using congrArg (fun v : ℕ => (v:ZMod p)) eq
  suffices hh : ∃ x : ZMod p, ((T:ZMod p)+A*x)*((C:ZMod p)+2*T*x+A*x^2) ≠ 0 by
    obtain ⟨x,hx⟩ := hh
    refine ⟨x.val, fun hd => hx ?_⟩
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    simpa [A] using h
  by_cases same : p = r
  · subst r
    have az : A = 0 := by simp [A,hb.ne']
    have tz : (T:ZMod p) ≠ 0 := fun h => (hp.coprime_iff_not_dvd.mp cop.symm) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have ht : (2:ZMod p) ≠ 0 := by
      intro h
      have div : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by norm_cast at h ⊢)
      have same2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp div
      obtain ⟨k,hk⟩ := oddR
      omega
    by_cases cz : (C:ZMod p) = 0
    · exact ⟨1,by simp [az,cz,tz,ht]⟩
    · exact ⟨0,by simp [tz,cz]⟩
  · have ar : (r:ZMod p) ≠ 0 := fun h => same ((Nat.prime_dvd_prime_iff_eq hp hr).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))
    have ha : A ≠ 0 := pow_ne_zero _ ar
    have choose (u : ZMod p) (hu : u ≠ 0) (hn : (n:ZMod p)+u^2 ≠ 0) :
        ∃ x : ZMod p, ((T:ZMod p)+A*x)*((C:ZMod p)+2*T*x+A*x^2) ≠ 0 := by
      let x : ZMod p := (u-T)/A
      have hx : (T:ZMod p)+A*x = u := by dsimp [x]; field_simp; ring
      refine ⟨x, mul_ne_zero (hx ▸ hu) (fun h => hn ?_)⟩
      calc
        (n:ZMod p)+u^2 = (n:ZMod p)+((T:ZMod p)+A*x)^2 := by rw [hx]
        _ = A*((C:ZMod p)+2*T*x+A*x^2) := by linear_combination -rel
        _ = 0 := by rw [h,mul_zero]
    by_cases h : (n:ZMod p)+1 = 0
    · have dv : p ∣ n+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h)
      have not2 : p ≠ 2 := by
        intro e
        rw [e] at dv
        obtain ⟨k,hk⟩ := evenN
        omega
      have not3 : p ≠ 3 := by
        rintro rfl
        exact same (three dv).symm
      have c2 : (2:ZMod p) ≠ 0 := by
        intro h2
        exact not2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)))
      have c3 : (3:ZMod p) ≠ 0 := by
        intro h3
        exact not3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)))
      apply choose 2 c2
      intro contrary
      apply c3
      linear_combination contrary - h
    · exact choose 1 one_ne_zero (by simpa using h)

open Polynomial

theorem quadratic_irreducible {n A T c : ℕ} (hn : 0 < n) (hA : 0 < A)
    (eq : A*c = n+T^2) :
    Irreducible (C (A:ℚ)*X^2 + C (2*(T:ℚ))*X + C (c:ℚ)) := by
  have Ap : 0 < (A:ℚ) := by exact_mod_cast hA
  have np : 0 < (n:ℚ) := by exact_mod_cast hn
  have link : (A:ℚ)*c = n+(T:ℚ)^2 := by exact_mod_cast eq
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic Ap.ne']
    decide
  · intro x hx
    rw [IsRoot.def] at hx
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at hx
    have square : ((A:ℚ)*x+T)^2 + n = 0 := by
      linear_combination A*hx - link
    nlinarith [sq_nonneg ((A:ℚ)*x+T)]

lemma prime_power_divisor_count {p : ℕ} (h : p.Prime) (a : ℕ) :
    (p^a).divisors.card = a+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow h]

theorem odd_count_from_prime_values (values : H2) {n : ℕ} (hn : 0<n) (en : Even n)
    (oddCount : Odd n.divisors.card) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card+k.divisors.card = (n+k).divisors.card := by
  obtain ⟨v,hv⟩ := oddCount
  let b := v+1
  have hb : 0 < b := Nat.succ_pos _
  have count : n.divisors.card + 1 = 2*b := by dsimp [b]; omega
  obtain ⟨r,T,hr,oddR,hT,cop,div,three⟩ := square_polynomial_root n b hn en hb
  obtain ⟨C,hC⟩ := div
  have eq := hC.symm
  obtain ⟨z,large,primeT,primeQ⟩ := values n r b T C hn en hr oddR hb count hT cop eq
    (quadratic_irreducible hn (pow_pos hr.pos b) eq)
    (quadratic_local_admissible en hr oddR hb cop eq three)
  let t := T+r^b*z
  let q := C+2*T*z+r^b*z^2
  change t.Prime at primeT
  change q.Prime at primeQ
  change r < q at large
  have identity : n+t^2 = r^b*q := by
    change n+(T+r^b*z)^2 = r^b*(C+2*T*z+r^b*z^2)
    calc
      _ = (n+T^2)+2*T*(r^b)*z+(r^b)^2*z^2 := by ring
      _ = _ := by rw [hC]; ring
  refine ⟨t^2,pow_pos primeT.pos _,?_⟩
  have cq := ((Nat.coprime_primes hr primeQ).mpr large.ne).pow_left b
  have qcount := prime_power_divisor_count primeQ 1
  simp only [pow_one] at qcount
  rw [identity,cq.card_divisors_mul,prime_power_divisor_count hr,prime_power_divisor_count primeT,qcount]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a085044_R3.H2 := by
  intro pairs values e m he hm _ _ _ _
  have pos : 0 < 2^e*m := Nat.mul_pos (pow_pos (by decide) _) (by obtain ⟨v,hv⟩ := hm; omega)
  have en : Even (2^e*m) := (even_two.pow_of_ne_zero he.ne').mul_right m
  rcases Nat.even_or_odd (2^e*m).divisors.card with ec | oc
  · exact even_count_from_prime_pairs pairs pos en ec
  · exact odd_count_from_prime_values values pos en oc


end OMA.R_oeis_a085044_R3_H2_R2
