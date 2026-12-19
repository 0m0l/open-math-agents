import OMAStatements.S_mse_3202090

/- MSE 3202090. The first reduction (marcusbuffett) gives
non-Wieferich/exponent restrictions. Here we instead eliminate the smaller
base's exponent by two different floor-square-root formulas, with no
import or assumption of those restrictions.

For odd m write t=q^((m-1)/2)=ph+e, e=±1, using p | t^2 - 1.
The cubic case forces p=4q±1 and q | 9. For n=4 or 5 put r=p^(n-4),
k=p^2*r-q*h^2 and D=k^2-4*q*r. Then D*p^2=2*k*(p-2*q)-1 and |D|≥3.
Squaring and completing a sum of nonnegative terms (boundGap) contradicts
2*(p-2*q)^2*(q*r) ≤ p^4. This removes every odd-m case through n=5.
For even m, the power gap rules out even n, and the smaller base is 1
modulo 8. The two remaining prime-divisor assertions are open hypotheses,
not consequences of the reductions or of numerical testing. -/

namespace OMA.R_mse_3202090_R2

/-- Odd smaller-base exponent: recover the possible half power by integer
square root. Only large larger-base exponents remain; a second prime factor
would rule out an exact power of q. -/
def H1 : Prop :=
  ∀ p q n : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p → 6 ≤ n →
    let t := Nat.sqrt (p^n / q)
    p < t → q^3 ∣ t → (p ∣ t-1 ∨ p ∣ t+1) →
    p^n = q*t^2 + (p-q) → ∃ r : ℕ, r.Prime ∧ r ∣ t ∧ ¬ r ∣ q

/-- Even smaller-base exponent: both the prospective half power and the
smaller prime are recovered from p and the odd exponent 2s+1 alone. -/
def H2 : Prop :=
  ∀ p s : ℕ, p.Prime → Odd p → 0 < s →
    let t := Nat.sqrt (p^(2*s+1))
    let q := p - (p^(2*s+1) - t^2)
    q.Prime → q < p → q % 8 = 1 → q^2 ∣ t →
    ∃ r : ℕ, r.Prime ∧ r ∣ t ∧ ¬ r ∣ q

theorem squareRoot {y t : Nat} (lo : t*t ≤ y) (hi : y < (t+1)*(t+1)) :
    Nat.sqrt y = t := by
  have a := Nat.sqrt_le y
  have b := Nat.lt_succ_sqrt y
  have c := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt a hi)
  have d := Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt lo b)
  omega

theorem sweep {p q n m : Nat} (hq : 3 ≤ q) (hp : q < p) (hn : 1 < n) (hm : 1 < m)
    (eqn : p^n-p=q^m-q) : p^n = q^m+(p-q) ∧ n < m := by
  have u := Nat.le_self_pow (n:=n) (by omega) p
  have v := Nat.le_self_pow (n:=m) (by omega) q
  refine ⟨by omega,?_⟩
  by_cases b : m ≤ n
  · have a := Nat.pow_le_pow_right (show 0<q by omega) b
    have c := Nat.pow_lt_pow_left hp (show n-1 ≠ 0 by omega)
    have d := Nat.mul_le_mul_left p (show q^(n-1)+1 ≤ p^(n-1) from c)
    rw [Nat.mul_add,Nat.mul_one, Nat.mul_comm p (p^(n-1)),← Nat.pow_succ,
      show (n-1).succ = n by omega] at d
    have r := Nat.mul_le_mul_right (q^(n-1)) (show q ≤ p by omega)
    rw [Nat.mul_comm q,← Nat.pow_succ, show (n-1).succ=n by omega] at r
    omega
  · omega

theorem powDiv {a n : Nat} (hn : 0 < n) : a ∣ a^n := by
  have e := Nat.pow_dvd_pow a (show 1≤n from hn)
  rw [Nat.pow_one] at e
  exact e

theorem splitPrime {p x : Nat} (a : p.Prime)  (u : p ∣ x^2-1) :
    p ∣ x-1 ∨ p ∣ x+1 := by
  have calc1 : (x-1)*(x+1)=x^2-1 := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.pow_two]
    omega
  exact a.dvd_mul.mp (by rw [calc1];exact u)

theorem splitLeft {p q n t : Nat} (a : p.Prime) (h : q < p) (hq : 0<q)
    (hn : 1 < n) (eqn : p^n-p = q*t^2-q) :
    p ∣ t-1 ∨ p ∣ t+1 := by
  have e : p ∣ q*(t^2-1) := by
    rw [Nat.mul_sub,Nat.mul_one,←eqn]
    exact Nat.dvd_sub (powDiv (by omega)) (Nat.dvd_refl _)
  exact splitPrime a ((a.dvd_mul.mp e).resolve_left fun b =>
    Nat.not_le_of_lt h (Nat.le_of_dvd hq b))

theorem intSign {p t : Nat} (p1 : 1≤t) (g : p ∣ t-1 ∨ p ∣ t+1) :
    ∃ h e : Int, e*e=1 ∧ (t : Int)=p*h+e := by
  rcases g with ⟨u,e⟩ | ⟨u,e⟩
  · refine ⟨u,1,rfl,?_⟩
    have z : t = p*u+1 := by omega
    rw [z,Int.natCast_add,Int.natCast_mul]
    rfl
  · refine ⟨u,-1,by decide,?_⟩
    have z := congrArg (fun n : Nat => (n : Int)) e
    rw [Int.natCast_add,Int.natCast_mul] at z
    omega

theorem noSquareGap {p q a b : Nat} (d : q < p) (hq : 3 ≤ q) (ha : p ≤ a)
    (e : a*a = b*b+(p-q)) : False := by
  have l := Nat.mul_self_lt_mul_self_iff.mp (show b*b<a*a by omega)
  have u := Nat.mul_le_mul_right a (show b+1 ≤ a from l)
  have v := Nat.mul_le_mul_left b (show b ≤ a by omega)
  rw [Nat.add_mul,Nat.one_mul] at u
  omega

theorem noTwo {p q t : Nat} (hq : 3 ≤ q) (ht : q ≤ t)
    (eqn : p^2=q*t^2+(p-q)) (k : p ∣ t-1 ∨ p ∣ t+1) : False := by
  have b : p ≤ t+1 := by
    rcases k with k|k
    · have := Nat.le_of_dvd (show 0<t-1 by omega) k
      omega
    · exact Nat.le_of_dvd (by omega) k
  have u := Nat.mul_self_le_mul_self b
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at u
  have v := Nat.mul_le_mul_right (t*t) hq
  have w := Nat.mul_le_mul_left t ht
  have x := Nat.mul_le_mul_right t hq
  rw [Nat.mul_comm q] at x
  rw [Nat.pow_two,Nat.pow_two] at eqn
  omega

theorem identity (p q h e t : Int) (he : e*e=1) (ht : t=p*h+e) (hp : 0<p)
    (hw : p^3-p = q*t^2-q) : p*(p-q*h^2)=1+2*(e*q*h) := by
  apply Int.eq_of_mul_eq_mul_left (a:=p) (by omega)
  grind only

theorem sqIdentity (p q h e k : Int) (he : e*e=1) (hk : p*k=1+2*(e*q*h))
    (hu : k=p-q*h^2) : (p*k-1)*(p*k-1)=4*q*(p-k) := by
  rw [show p*k-1=2*(e*q*h) by omega]
  grind only

theorem small (p q k : Int) (hq : 0<q) (hp : q<p)
    (h : (p*k-1)*(p*k-1)=4*q*(p-k)) : -1 ≤ k ∧ k ≤ 1 := by
  by_cases pos : 2 ≤ k
  · have H := Int.mul_le_mul_of_nonneg_left pos (show 0≤p by omega)
    rw [Int.mul_comm p 2] at H
    have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k) ≤ p*k-1 by omega) (show 0≤2*q by omega)
    have V := Int.mul_lt_mul_of_pos_right (show 2*q < p*k-1 by omega) (show 0<p*k-1 by omega)
    rw [show 2*q*(2*(p-k))=4*q*(p-k) by grind only] at U
    omega
  · by_cases neg : k ≤ -2
    · have H := Int.mul_le_mul_of_nonneg_left neg (show 0≤p-2 by omega)
      rw [show (p-2)*k = p*k-2*k by grind only, show (p-2)*(-2)=4-2*p by grind only] at H
      have U := Int.mul_le_mul_of_nonneg_left (show 2*(p-k)-3 ≤ 1-p*k by omega) (show 0≤2*p+1 by omega)
      have V := Int.mul_le_mul_of_nonneg_right (show 2*p+1 ≤ 1-p*k by omega) (show 0≤1-p*k by omega)
      have W := Int.mul_le_mul_of_nonneg_right (show 4*q≤4*(p-1) by omega) (show 0≤p-k by omega)
      rw [show (1-p*k)*(1-p*k)=(p*k-1)*(p*k-1) by grind only] at V
      rw [show (2*p+1)*(2*(p-k)-3)=4*(p-1)*(p-k)-6*k-3 by grind only] at U
      omega
    · omega

theorem signs (p q h e t : Int) (he : e*e=1) (ht : t=p*h+e) (hp : q<p) (hq : 0<q)
    (hw : p^3-p = q*t^2-q) : p=4*q+1 ∨ p=4*q-1 := by
  have a := identity p q h e t he ht (by omega) hw
  have b := sqIdentity p q h e _ he a rfl
  have nz : p-q*h^2 ≠ 0 := by
    intro f
    rw [f, Int.mul_zero] at a
    omega
  have w := small p q _ hq hp b
  by_cases pos : p-q*h^2=1
  · rw [pos, Int.mul_one, Int.mul_comm (4*q)] at b
    have := Int.eq_of_mul_eq_mul_left (show p-1≠0 by omega) b
    omega
  · rw [show p-q*h^2 = -1 by omega] at b
    have u : (p+1)*(p+1)=(p+1)*(4*q) := by grind only
    have := Int.eq_of_mul_eq_mul_left (show p+1≠0 by omega) u
    omega
theorem divisor (q w : Int) (hq : 3≤q) (eqn : q*w=9) : q=3 ∨ q=9 := by
  have h : 0<w := by
    by_cases bad : w≤0
    · have H := Int.mul_le_mul_of_nonneg_left bad (show 0≤q by omega)
      rw [Int.mul_zero] at H
      omega
    · omega
  have H := Int.mul_le_mul_of_nonneg_right hq (show 0≤w by omega)
  have cases : w=1 ∨ w=2 ∨ w=3 := by omega
  rcases cases with a|a|a <;> rw [a, Int.mul_comm] at eqn <;> omega

theorem classify (p q h e t u : Int) (he : e*e=1) (ht : t=p*h+e) (hp : q<p)
    (hq : 3≤q) (div : t=q^2*u)
    (hw : p^3-p = q*t^2-q) : p=13 ∧ q=3 ∧ t^2=729 := by
  have S := signs p q h e t he ht hp (by omega) hw
  have B : ∃ s : Int, p=4*q+s ∧ s*s=1 := by
    rcases S with f|f
    · exact ⟨1,f,rfl⟩
    · exact ⟨-1,by omega,by decide⟩
  obtain ⟨s,ps,ss⟩ := B
  have v : q*(q^3*u^2-64*q-48*s)=9 := by
    apply Int.eq_of_mul_eq_mul_left (a:=q) (by omega)
    rw [ps,div] at hw
    clear S ht he hp ps div
    grind only
  have eq := divisor q _ hq v
  rcases eq with eq|eq
  case inr =>
    subst q
    have fs : s=1 ∨ s= -1 := by omega
    have g : 729*u^2 = 577+48*s := by grind only
    omega
  case inl =>
    clear ps
    subst q
    rcases S with f|f
    · have a : p=13 := by omega
      subst p
      exact ⟨rfl,rfl,by grind only⟩
    · have a : p=11 := by omega
      subst p
      rw [div] at hw
      have g : 81*u^2=441 := by grind only
      omega

theorem oddExp (p q h e : Int) (d : Nat) (he : e*e=1) (ht : q^(2+d)=p*h+e)
    (hp : q<p) (hq : 3≤q) (hw : p^3-p = q^((2+d)*2+1)-q) :
    p=13 ∧ q=3 ∧ (2+d)*2+1=7 := by
  rw [Int.pow_add, Int.pow_mul, Int.pow_one, Int.mul_comm] at hw
  have A := classify p q h e _ (q^d) he ht hp hq (Int.pow_add q 2 d) hw
  refine ⟨A.1,A.2.1,?_⟩
  have T := A.2.2
  rw [← Int.pow_mul, A.2.1, show (729:Int)=3^6 by decide] at T
  by_cases lt : (2+d)*2 < 6
  · have := Int.pow_lt_pow_of_lt (show 1<(3:Int) by decide) lt
    omega
  by_cases gt : 6 < (2+d)*2
  · have := Int.pow_lt_pow_of_lt (show 1<(3:Int) by decide) gt
    omega
  omega


theorem boundGap (P U V D d : Int)
    (big : 9 ≤ P) (nn : 0 ≤ U) (mx : U ≤ P)
    (small : 2*U*V ≤ P*P)
    (d3 : 3 ≤ d) (same : d*d = D*D) (lo : -d ≤ D) (hi : D ≤ d)
    (eqn : (D*P+1)*(D*P+1)=4*U*(4*V+D)) : False := by
  have hp : 0 ≤ P := by omega
  have k := Int.mul_le_mul_of_nonneg_right (show 6 ≤ d+3 by omega) hp
  rw [Int.mul_comm 6] at k
  have h1 := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ d-3 by omega) hp)
    (show 0 ≤ (d+3)*P-2 by omega)
  have h2 := Int.mul_nonneg hp (show 0 ≤ P-6 by omega)
  have h3 := Int.mul_nonneg (show 0 ≤ d+D by omega) (show 0 ≤ P-U by omega)
  have h4 := Int.mul_nonneg (show 0 ≤ d-D by omega) nn
  have z : (d-3)*P*((d+3)*P-2) + P*(P-6) + 8*(P*P-2*U*V)
      + 2*((d+D)*(P-U)) + 2*((d-D)*U) + 1 = 0 := by grind only
  omega

theorem gap45 {p q k r : Int}
    (hq : 3 ≤ q) (hp : q < p) (odd : (q*r)%2=1)
    (range : r=1 ∨ (r=p ∧ 3*q≤2*p))
    (eqn : (k*k-4*(q*r))*(p*p)=2*k*(p-2*q)-1) : False := by
  let D := k*k-4*(q*r)
  let x := p-2*q
  have p2 := Int.mul_self_le_mul_self (show (0:Int) ≤ 3 by omega) (show 3 ≤ p by omega)
  have xx : 0 ≤ x*x := by
    by_cases h : x < 0
    · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
      rw [Int.neg_mul_neg] at this
      exact this
    exact Int.mul_nonneg (by omega) (by omega)
  have px : x*x ≤ p*p := by
    have := Int.mul_nonneg (show 0 ≤ p-x by omega) (show 0 ≤ p+x by omega)
    grind only
  have small : 2*(x*x)*(q*r) ≤ (p*p)*(p*p) := by
    have pp := Int.mul_le_mul_of_nonneg_right (show 3 ≤ p by omega) (show 0 ≤ p by omega)
    rw [Int.mul_comm 3] at pp
    rcases range with hr|⟨hr,b⟩
    · subst r
      rw [Int.mul_one]
      have := Int.mul_le_mul px (show 2*q ≤ p*p by omega) (by omega) (by omega)
      grind only
    subst r
    by_cases low : 2*q ≤ p
    · have h := Int.mul_le_mul_of_nonneg_right low (show 0 ≤ p by omega)
      have := Int.mul_le_mul px h (Int.mul_nonneg (by omega) (by omega)) (by omega)
      grind only
    · have a := Int.mul_self_le_mul_self (show 0 ≤ -(2*x) by omega)
        (show -(2*x) ≤ p by omega)
      rw [Int.neg_mul_neg, show 2*x*(2*x)=4*(x*x) by grind only] at a
      have v := Int.mul_le_mul_of_nonneg_right (show q ≤ p by omega) (show 0 ≤ p by omega)
      exact Int.mul_le_mul (by omega) v (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have nz : D ≠ 0 := by
    intro h
    change D*(p*p) = _ at eqn
    rw [h, Int.zero_mul, Int.mul_assoc] at eqn
    omega
  have c : D ≤ -3 ∨ 3 ≤ D := by
    have mod8 := Int.mul_emod k k 8
    have e : k%8=0 ∨ k%8=1 ∨ k%8=2 ∨ k%8=3 ∨ k%8=4 ∨
        k%8=5 ∨ k%8=6 ∨ k%8=7 := by omega
    rcases e with h | h | h | h | h | h | h | h <;> rw [h] at mod8 <;> omega
  have eq : (D*(p*p)+1)*(D*(p*p)+1) = 4*(x*x)*(4*(q*r)+D) := by
    unfold D x
    grind only
  rcases c with l | l
  · exact boundGap _ _ _ D (-D) p2 xx px small (by omega) (Int.neg_mul_neg ..)
      (by omega) (by omega) eq
  · exact boundGap _ _ _ D D p2 xx px small l rfl (by omega) (by omega) eq

theorem all45 {p q k e t r : Int} (he : e*e=1) (ht : t=p*k+e)
    (hq : 3 ≤ q) (hp : q<p) (odd : (q*r)%2=1)
    (rg : r=1 ∨ (r=p ∧ 3*q≤2*p))
    (eqn : p^4*r-p=q*t^2-q) : False := by
  let j := p^2*r-q*k^2
  have h1 : p*j = 1+2*(e*q*k) := by
    apply Int.eq_of_mul_eq_mul_left (a:=p) (by omega)
    unfold j
    grind only
  have h2 : (p*j-1)*(p*j-1) = 4*q*(p^2*r-j) := by
    rw [show p*j-1=2*(e*q*k) by omega]
    unfold j
    grind only
  exact gap45 (k:=j) hq hp odd rg (by grind only)

theorem grow5 {p q m : Nat} (hq : 3 ≤ q) (hm : 7 ≤ m) (lt : q^m < p^5) :
    3*q ≤ 2*p := by
  have a := Nat.pow_le_pow_right (show 0<q by omega) hm
  have b := Nat.pow_le_pow_left hq 2
  have c : 3^5 ≤ 2^5*q^2 := by omega
  have z := Nat.mul_le_mul_right (q^5) c
  rw [←Nat.mul_pow,Nat.mul_assoc,←Nat.pow_add] at z
  change (3*q)^5 ≤ 2^5 * q^7 at z
  have v := Nat.lt_of_le_of_lt a lt
  have w := Nat.mul_lt_mul_of_pos_left v (show 0<2^5 by decide)
  rw [←Nat.mul_pow] at w
  by_cases l : 2*p<3*q
  · have := Nat.pow_le_pow_left (show 2*p ≤ 3*q by omega) 5
    omega
  · omega

theorem window {p q n t : Nat} (hp : q < p) (hq : 0<q) (hn : 3 ≤ n)
    (eqn : p^n = q*t^2+(p-q)) : p<t ∧ Nat.sqrt (p^n / q) = t := by
  have p2 := Nat.mul_self_le_mul_self (show 2 ≤ p by omega)
  have a : p < t := by
    by_cases u : t ≤ p
    · have v := Nat.pow_le_pow_right (show 0<p by omega) hn
      have w := Nat.mul_le_mul_left q (Nat.mul_self_le_mul_self u)
      have y := Nat.mul_le_mul_left (p-q) p2
      rw [Nat.mul_comm (p-q) (2*2),Nat.sub_mul p q, Nat.mul_comm p (p*p)] at y
      rw [Nat.pow_two] at eqn
      rw [show p^3=p*p*p by grind only] at v
      omega
    · omega
  refine ⟨a, squareRoot ((Nat.le_div_iff_mul_le hq).mpr ?_)
    ((Nat.div_lt_iff_lt_mul hq).mpr ?_)⟩
  · rw [Nat.mul_comm]
    rw [Nat.pow_two] at eqn
    omega
  · have u := Nat.mul_le_mul_right (2*t+1) (show 1 ≤ q from hq)
    rw [Nat.one_mul] at u
    rw [Nat.mul_comm ((t+1)*(t+1)),show (t+1)*(t+1) = t^2+(2*t+1) by grind only,
        Nat.mul_add]
    omega

theorem evenWindow {p q n t : Nat} (hp : q < p) (hq : 3 ≤ q) (hn : 3 ≤ n)
    (eqn : p^n = t^2 + (p-q)) :
    Nat.sqrt (p^n) = t ∧ p - (p^n-t^2) = q := by
  have a := Nat.pow_le_pow_right (show 0<p by omega) hn
  have v : (p+1)*(p+1) ≤ p^3 := by
    have u := Nat.mul_le_mul_left p (show 3≤p by omega)
    have w := Nat.mul_le_mul_left (p*p) (show 3≤p by omega)
    grind only
  have h : p ≤ t := by
    by_cases l : t < p
    · have y := Nat.mul_self_le_mul_self (show t≤p by omega)
      rw [Nat.pow_two] at eqn
      rw [show (p+1)*(p+1)=p*p+2*p+1 by grind only] at v
      omega
    · omega
  refine ⟨squareRoot ?_ ?_,by omega⟩
  · rw [Nat.pow_two] at eqn
    omega
  · rw [show (t+1)*(t+1)=t^2+2*t+1 by grind only]
    omega

theorem oddSq {p : Nat} (h : Odd p) : p^2%8=1 := by
  obtain ⟨s,u⟩ := h
  rw [Nat.pow_two, Nat.mul_mod]
  have e : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rcases e with e|e|e|e <;> rw [e] <;> decide

theorem evenResidue {p q s d : Nat} (op : Odd p) (oq : Odd q) (hp : q<p)
    (eqn : p^(2*s+1)=q^(2*d)+(p-q)) : q%8=1 := by
  have e (x j : Nat) (o : Odd x) : x^(2*j)%8=1 := by
    rw [Nat.pow_mul,Nat.pow_mod,oddSq o,Nat.one_pow]
  have f : p^(2*s+1)%8 = p%8 := by
    rw [Nat.pow_succ,Nat.mul_mod,e _ _ op,Nat.one_mul,Nat.mod_mod]
  have y := e _ d oq
  rw [eqn] at f
  omega

theorem smallOdd (h1 : H1) (p q n d : ℕ) (a : p.Prime) (b : q.Prime)
    (op : Odd p) (oq : Odd q) (hp : q<p) (hq : 3≤q) (hn : 1<n) (hm : n<2*d+1)
    (eqn : p^n = q^(2*d+1)+(p-q)) :
    p=13 ∧ n=3 ∧ q=3 ∧ 2*d+1=7 := by
  have u : q^(2*d+1)=q*(q^d)^2 := by
    rw [Nat.pow_succ,Nat.mul_comm 2,Nat.pow_mul,Nat.mul_comm]
  rw [u] at eqn
  have g := splitLeft (t:=q^d) a hp b.pos hn (by omega)
  have pos : q ≤ q^d := Nat.le_self_pow (by omega) _
  by_cases n2 : n=2
  · subst n
    exact False.elim (noTwo hq pos eqn g)
  by_cases n6 : 6 ≤ n
  · obtain ⟨lo,t⟩ := window hp b.pos (by omega) eqn
    have z := h1 p q n a b op oq hp n6
    rw [t] at z
    obtain ⟨r,hr,div,bad⟩ := z lo (Nat.pow_dvd_pow q (by omega)) g eqn
    exact False.elim (bad (hr.dvd_of_dvd_pow div))
  have q1 : 1 ≤ q^d := by omega
  obtain ⟨k,e,he,ht⟩ := intSign q1 g
  rw [Int.natCast_pow] at ht
  have em : (p : Int)^n-p=q*(q^d : Int)^2-q := by
    have v := congrArg (fun x : Nat => (x : Int)) eqn
    rw [Int.natCast_pow,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natCast_pow,
      Int.natCast_sub (show q ≤ p by omega)] at v
    omega
  have cases : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases cases with m3 | m4 | m5
  · subst n
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤d by omega)
    rw [← Int.pow_mul,Int.mul_comm,← Int.pow_succ] at em
    obtain ⟨x,y,z⟩ := oddExp p q k e l he ht (by omega) (by omega) em
    omega
  · subst n
    have odd : ((q:Int)*1)%2=1 := by
      obtain ⟨s,os⟩ := oq
      rw [Int.mul_one]
      omega
    exact False.elim (all45 he ht (by omega) (by omega) odd (.inl rfl)
      (by rw [Int.mul_one];exact em))
  · subst n
    have odd : ((q:Int)*p)%2=1 := by
      obtain ⟨s,os⟩ := oq
      obtain ⟨t,ot⟩ := op
      rw [Int.mul_emod,show (q:Int)%2=1 by omega,show (p:Int)%2=1 by omega]
      decide
    have l := grow5 (m:=2*d+1) (p:=p) hq (by omega) (by rw [u];omega)
    exact False.elim (all45 he ht (by omega) (by omega) odd (.inr ⟨rfl,by omega⟩)
      (by rw [←Int.pow_succ];exact em))

theorem evenCase (h2 : H2) (p q n d : ℕ) (a : p.Prime) (b : q.Prime)
    (op : Odd p) (oq : Odd q) (hp : q<p) (hq : 3≤q) (hn : 1<n) (hm : n<2*d)
    (eqn : p^n = q^(2*d)+(p-q)) : False := by
  have u : q^(2*d) = (q^d)^2 := by rw [Nat.mul_comm,Nat.pow_mul]
  by_cases hs : n=2*(n/2)
  · have v : p^n=(p^(n/2))^2 := by
      rw [← Nat.pow_mul, Nat.mul_comm (n/2), ← hs]
    rw [v,u,Nat.pow_two,Nat.pow_two] at eqn
    exact noSquareGap hp hq (Nat.le_self_pow (by omega) _) eqn
  let s := n/2
  have e : n=2*s+1 := by omega
  have c := evenResidue (s:=s) (d:=d) op oq hp (by rw [←e]; exact eqn)
  rw [u] at eqn
  obtain ⟨ht, he⟩ := evenWindow hp hq (by omega) eqn
  have z := h2 p s a op (by omega)
  rw [←e,ht] at z
  dsimp only at z
  rw [he] at z
  obtain ⟨r,hr,div,bad⟩ := z b hp c (Nat.pow_dvd_pow q (by omega))
  exact bad (hr.dvd_of_dvd_pow div)

theorem main : H1 → H2 → type_of% @OMA.S_mse_3202090.main := by
  intro h1 h2 p q n m a b op oq hp hn hm eqn
  have hq : 3 ≤ q := by
    obtain ⟨s,os⟩ := oq
    have := b.one_lt
    omega
  obtain ⟨z,r⟩ := sweep hq hp hn hm eqn
  by_cases u : m = 2*(m/2)
  · exact False.elim (evenCase h2 p q n (m/2) a b op oq hp hq hn (by omega) (by rwa [←u]))
  · have w : m=2*(m/2)+1 := by omega
    have h := smallOdd h1 p q n (m/2) a b op oq hp hq hn (by omega) (by rwa [←w])
    omega

end OMA.R_mse_3202090_R2
