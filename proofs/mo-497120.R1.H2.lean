import OMAReductions.R_mo_497120_R1
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.LegendreSymbol

noncomputable section

/-
Formalization by ATLAS (ATLAS33137).
Mathematical credit: Kevin Calderon, Supercongruences for Domb Numbers,
arXiv:2610.04772v1, Theorem 1.3(ii).
-/

namespace MO497120PrimeChoose

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k+1)

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem choose_weight (n k : Nat) :
    (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp [choose] at h ⊢
      omega
    | succ k =>
      have a := ih k
      have b := ih (k+1)
      change (k+1)*(choose n k + choose n (k+1)) = _ at a
      change (k+2)*(choose n (k+1) + choose n (k+2)) = _ at b
      change (k+2)*((choose n k + choose n (k+1)) +
        (choose n (k+1) + choose n (k+2))) =
        (n+2)*(choose n k + choose n (k+1))
      grind

theorem interior_dvd (p k : Nat) (hp : Prime p) (hk : k+1 < p) :
    p ∣ choose p (k+1) := by
  have hd := Nat.gcd_dvd_left p (k+1)
  have he := Nat.gcd_dvd_right p (k+1)
  have hc : p.Coprime (k+1) := by
    rcases hp.2 _ hd with h | h
    · exact h
    · rw [h] at he
      have := Nat.le_of_dvd (by omega : 0 < k+1) he
      omega
  apply hc.dvd_of_dvd_mul_left
  have h := choose_weight (p-1) k
  have hs : p-1+1=p := by omega
  rw [hs] at h
  exact ⟨_, h⟩

theorem signed_choose_sub_one (p k : Nat) (hp : Prime p) (hk : k < p) :
    (p : Int) ∣ (-1 : Int)^k * (choose (p-1) k : Int) - 1 := by
  induction k with
  | zero => simp [choose]
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    have hb := interior_dvd p k hp hk
    obtain ⟨b,hb⟩ := (Int.ofNat_dvd.mpr hb)
    have hs : p-1+1=p := by omega
    have hc : choose p (k+1) = choose (p-1) k + choose (p-1) (k+1) := by
      calc
        _ = choose ((p-1)+1) (k+1) := congrArg (fun m => choose m (k+1)) hs.symm
        _ = _ := rfl
    rw [hc, Int.natCast_add] at hb
    refine ⟨a - (-1 : Int)^k * b, ?_⟩
    rw [Int.pow_succ]
    grind

def sumBelow : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumBelow n f + f n

theorem sum_congr_dvd (p n : Nat) (f g : Nat → Int)
    (h : ∀ k, k < n → (p : Int) ∣ f k - g k) :
    (p : Int) ∣ sumBelow n f - sumBelow n g := by
  induction n with
  | zero => simp [sumBelow]
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨b, hb⟩ := h n (by omega)
    exact ⟨a+b, by simp only [sumBelow]; grind⟩

theorem signed_sum (p n : Nat) (hp : Prime p) (hn : n ≤ p) (f : Nat → Int) :
    (p : Int) ∣ sumBelow n (fun k => (-1 : Int)^k * (choose (p-1) k : Int) * f k)
      - sumBelow n f := by
  apply sum_congr_dvd
  intro k hk
  obtain ⟨a, ha⟩ := signed_choose_sub_one p k hp (by omega)
  exact ⟨a*f k, by grind⟩


end MO497120PrimeChoose

namespace MO497120BinomialODE
open MO497120PrimeChoose (choose sumBelow)
def C (n k : Nat) : Int := choose n k

theorem pascal (n k : Nat) : C (n+1) (k+1) = C n k + C n (k+1) := by
  simp [C, choose, Int.natCast_add]

theorem weight (n k : Nat) : (k+1:Int)* C (n+1) (k+1) = (n+1:Int)*C n k := by
  have h := congrArg Int.ofNat (MO497120PrimeChoose.choose_weight n k)
  simpa [C, Int.natCast_mul,Int.natCast_add] using h

theorem nextK (n k : Nat) : (k+1:Int)* C n (k+1) = (n-k:Int)*C n k := by
  have h := weight n k
  rw [pascal] at h
  grind

theorem down (n k : Nat) : ((n:Int)+1-k)*C (n+1) k = ((n:Int)+1)*C n k := by
  cases k with
  | zero => simp [C,choose]
  | succ k =>
    have w := weight n k
    rw [pascal]
    have h := nextK n k
    simp only [Int.natCast_succ] at *
    grind

theorem central (k : Nat) :
    (k+1:Int)*C (2*(k+1)) (k+1) = (4*k+2:Int)*C (2*k) k := by
  have w := weight (2*k+1) k
  have d := down (2*k) k
  rw [show 2*(k+1)=2*k+1+1 by omega]
  simp only [Int.natCast_succ,Int.natCast_mul, Int.cast_ofNat_Int] at *
  grind

def term (n k : Nat) := C n k ^ 2 * C (2*k) k
def flux (n k : Nat) := (k:Int)^3*(3*k-4*n)*term n k

theorem stepK (n k : Nat) :
    (k+1:Int)^3*term n (k+1) = (4*k+2:Int)*(n-k:Int)^2*term n k := by
  have h := nextK n k
  have g := central k
  unfold term
  calc
    _ = ((k+1:Int)*C n (k+1))^2*((k+1:Int)*C (2*(k+1)) (k+1)) := by grind
    _ = _ := by rw [h,g]; grind

theorem stepN (n k : Nat) :
    ((n:Int)+1)^2 * term n k = ((n:Int)+1-k)^2 * term (n+1) k := by
  have h := down n k
  unfold term
  calc
    _ = (((n:Int)+1)*C n k)^2*C (2*k) k := by grind
    _ = _ := by rw [←h]; grind

private theorem cert (N k A B D E : Int)
    (kStep : (k+1)^3*E=(4*k+2)*(N-k)^2*A)
    (nStep : N^2*B=(N-k)^2*A)
    (nPrev : (N-1)^2*D=(N-1-k)^2*B) :
    (k+1)^3*(3*(k+1)-4*N)*E-k^3*(3*k-4*N)*A =
    N^2*(N^2*A-(10*N^2-10*N+3)*B+9*(N-1)^2*D) := by
  let M := 10*N^2-10*N+3
  have lhs : (k+1)^3*(3*(k+1)-4*N)*E=(3*(k+1)-4*N)*((k+1)^3*E) := by grind
  have rhs : N^2*(N^2*A-M*B+9*(N-1)^2*D) =
      N^4*A-M*(N^2*B)+9*N^2*((N-1)^2*D) := by grind
  change _ = N^2*(N^2*A-M*B+9*(N-1)^2*D)
  rw [lhs,kStep,rhs,nPrev]
  rw [show 9*N^2*((N-1-k)^2*B) = 9*(N-1-k)^2*(N^2*B) by grind,nStep]
  dsimp [M]
  grind only

theorem telescope (n k : Nat) :
    flux (n+2) (k+1)-flux (n+2) k = ((n:Int)+2)^2*(
      ((n:Int)+2)^2*term (n+2) k -
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*term (n+1) k +
      9*((n:Int)+1)^2*term n k) := by
  have hs : ((n:Int)+2)-1=n+1 := by omega
  have h2 : ((n:Int)+1)+1=n+2 := by omega
  have hc := cert ((n:Int)+2) k (term (n+2) k) (term (n+1) k) (term n k) (term (n+2) (k+1))
  have hk := stepK (n+2) k
  have hd := stepN (n+1) k
  simp only [Int.natCast_succ, h2] at hk hd
  have hc' := hc hk hd (by rw [hs]; exact stepN n k)
  simpa only [flux,Int.natCast_succ,h2,hs] using hc'

private theorem choose_out (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem term_out (n k : Nat) (h : n < k) : term n k = 0 := by
  simp [term,C,choose_out n k h]

def period (n : Nat) := sumBelow (n+1) (term n)

theorem partialRec (n m : Nat) :
    flux (n+2) m = ((n:Int)+2)^2*(
      ((n:Int)+2)^2*sumBelow m (term (n+2)) -
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*sumBelow m (term (n+1)) +
      9*((n:Int)+1)^2*sumBelow m (term n)) := by
  induction m with
  | zero => simp [flux,sumBelow]
  | succ m ih =>
    have st := telescope n m
    simp only [sumBelow]
    rw [show flux (n+2) (m+1) = flux (n+2) m +
      ((n:Int)+2)^2*(((n:Int)+2)^2*term (n+2) m -
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*term (n+1) m +
      9*((n:Int)+1)^2*term n m) by omega, ih]
    grind only

theorem periodRec (n : Nat) :
    ((n:Int)+2)^2 * period (n+2) =
      (10*((n:Int)+2)^2-10*((n:Int)+2)+3)*period (n+1) -
      9*((n:Int)+1)^2 * period n := by
  have h := partialRec n (n+3)
  have h1 : sumBelow (n+3) (term (n+1)) = period (n+1) := by
    change sumBelow (n+2) (term (n+1)) + term (n+1) (n+2) = _
    rw [term_out _ _ (by omega),Int.add_zero]; rfl
  have h0 : sumBelow (n+3) (term n) = period n := by
    change sumBelow (n+1) (term n) + term n (n+1) + term n (n+2) = _
    rw [term_out _ _ (by omega),term_out n (n+2) (by omega),Int.add_zero,Int.add_zero]; rfl
  rw [h1,h0] at h
  unfold flux at h
  rw [term_out (n+2) (n+3) (by omega),Int.mul_zero] at h
  change 0 = ((n:Int)+2)^2 * (((n:Int)+2)^2*period (n+2) - _ + _) at h
  have hne : ((n:Int)+2)^2 ≠ 0 := by
    simp [Int.pow_succ,Int.mul_eq_zero]; omega
  rcases Int.mul_eq_zero.mp h.symm with bad | done
  · contradiction
  · omega

theorem seeds : period 0 = 1 ∧ period 1 = 3 := by decide +kernel

-- Coefficient at x^n of (x*(1-10x+9x²)*A')' + (9x-3)*A.
-- At n=0 the backwards term is killed by its scalar n².
theorem zagierResidual (n : Nat) :
    ((n:Int)+1)^2*period (n+1) - (10*(n:Int)^2+10*n+3)*period n
      + 9*(n:Int)^2*period (n-1) = 0 := by
  cases n with
  | zero => rw [show 0+1=1 by decide,seeds.1,seeds.2]; decide
  | succ n =>
    have h := periodRec n
    simp only [Nat.succ_sub_one,Int.natCast_succ]
    rw [show ((n:Int)+1+1)=(n:Int)+2 by omega,h]
    grind only

end MO497120BinomialODE

namespace MO497120DombTelescoper

-- The flux at (n,k) is k^3 * poly n k * T(n,k)/(2*(n-k)-1),
-- with T the defining Domb summand; sum the flux differences over k=0..n.
def poly (n k : Int) :=
  4*k^3 + (6-18*n)*k^2 + (26*n^2-15*n)*k + (10-12*n)*n^2

theorem clearedFlux (n k : Int) :
    let l := n-k
    l^3*(2*k+1)*poly n (k+1) - k^3*(2*l-3)*poly n k =
    n^5*(2*l-1)*(2*l-3) - (2*n-1)*(5*n*(n-1)+2)*l^3*(2*l-3)
      +16*(n-1)*l^3*(l-1)^3 := by dsimp [poly]; grind
open MO497120BinomialODE (C term central stepK stepN)
def T (n k : Nat) := term n k * C (2*(n-k)) (n-k)

theorem actualRow (n k : Nat) (hk : k ≤ n) :
    2*((n:Int)+1)^2*(2*((n-k:Nat):Int)+1)*T n k =
      (((n-k:Nat):Int)+1)^3*T (n+1) k := by
  have h := stepN n k
  have hc := central (n-k)
  have l : ((n-k:Nat):Int) = (n:Int)-k := by omega
  unfold T
  rw [show n+1-k=(n-k)+1 by omega]
  grind

theorem actualNext (n k : Nat) (hk : k < n) :
    ((k:Int)+1)^3*(2*((n-k:Nat):Int)-1)*T n (k+1) =
      (((n-k:Nat):Int))^3*(2*(k:Int)+1)*T n k := by
  have h := stepK n k
  have hc := central (n-(k+1))
  have e : n-k = (n-(k+1))+1 := by omega
  have l : ((n-k:Nat):Int) = (n:Int)-k := by omega
  unfold T
  rw [←e] at hc
  grind

end MO497120DombTelescoper

namespace MO497120DombRecurrence
open MO497120DombTelescoper
open MO497120PrimeChoose (sumBelow)

theorem outside (n k : Nat) (hk : n < k) : T n k = 0 := by
  simp [T, MO497120BinomialODE.term_out _ _ hk]

theorem row (n k : Nat) :
    2*((n:Int)+1)^2*(2*((n:Int)+1-k)-1)*T n k =
      ((n:Int)+1-k)^3*T (n+1) k := by
  by_cases h : k ≤ n
  · have e := actualRow n k h
    have l : ((n-k:Nat):Int) = (n:Int)-k := by omega
    rw [l] at e; grind
  · rw [outside n k (by omega)]
    by_cases t : k=n+1
    · subst k; simp [Int.natCast_add]
    · rw [outside (n+1) k (by omega)]; grind

theorem next (n k : Nat) :
    ((k:Int)+1)^3*(2*((n:Int)-k)-1)*T n (k+1) =
      ((n:Int)-k)^3*(2*(k:Int)+1)*T n k := by
  by_cases h : k < n
  · have e := actualNext n k h
    simpa [show ((n-k:Nat):Int)=(n:Int)-k by omega] using e
  · rw [outside _ _ (by omega)]
    by_cases t : n=k
    · subst k; simp
    · rw [outside _ _ (by omega)]; grind

def M (n : Int) := (2*n-1)*(5*n*(n-1)+2)
def res (n a b c : Int) := n^2*(n^3*a-2*M n*b+64*(n-1)^3*c)
def numer (n k : Int) (a : Int) := k^3*poly n k*a

private theorem localCert (n k a b c d : Int)
    (st : (k+1)^3*(2*(n-k)-1)*d = (n-k)^3*(2*k+1)*a)
    (r1 : 2*n^2*(2*(n-k)-1)*b = (n-k)^3*a)
    (r2 : 2*(n-1)^2*(2*(n-k)-3)*c = (n-k-1)^3*b) :
    (2*(n-k)-1)*numer n (k+1) d - (2*(n-k)-3)*numer n k a =
      (2*(n-k)-1)*(2*(n-k)-3)*res n a b c := by
  let L := n-k
  let A := 2*L-1
  let B := 2*L-3
  have first : A * numer n (k+1) d = poly n (k+1)*((k+1)^3*A*d) := by unfold numer; grind only
  have second : A*B*res n a b c =
      n^5*A*B*a-M n*B*(2*n^2*A*b)+
      32*n^2*A*(n-1)*(2*(n-1)^2*B*c) := by unfold res; grind only
  change A*_ - B*_ = A*B*_
  rw [first,st, second,r2]
  rw [show 32*n^2*A*(n-1)*((n-k-1)^3*b) =
      16*(n-1)*(n-k-1)^3*(2*n^2*A*b) by grind only,r1]
  have h := congrArg (fun z : Int => z*a) (clearedFlux n k)
  unfold A B L M numer
  grind only

theorem weightedStep (n k : Nat) :
    let N : Int := n+2
    let K : Int := k
    (2*(N-K)-1)*numer N (K+1) (T (n+2) (k+1)) -
    (2*(N-K)-3)*numer N K (T (n+2) k) =
    (2*(N-K)-1)*(2*(N-K)-3)*res N (T (n+2) k) (T (n+1) k) (T n k) := by
  dsimp only
  apply localCert
  · simpa [Int.natCast_add] using next (n+2) k
  · have h := row (n+1) k
    simp only [Int.natCast_succ] at h
    grind only
  · have h := row n k
    grind only

theorem resAdd (n a b c d e f : Int) :
    res n (a+d) (b+e) (c+f) = res n a b c + res n d e f := by
  unfold res; grind only

theorem partialTel (n m : Nat) :
    let N : Int := n+2
    let K : Int := m
    (2*(N-K)-1)*res N (sumBelow m (T (n+2))) (sumBelow m (T (n+1))) (sumBelow m (T n)) =
       numer N K (T (n+2) m) := by
  dsimp only
  induction m with
  | zero => simp [sumBelow,numer,res]
  | succ k ih =>
    have e := weightedStep n k
    dsimp only at e
    simp only [sumBelow,Int.natCast_succ,resAdd]
    let N : Int := n+2
    let A := 2*(N-k)-1
    let B := 2*(N-k)-3
    let old := res N (sumBelow k (T (n+2))) (sumBelow k (T (n+1))) (sumBelow k (T n))
    let diff := res N (T (n+2) k) (T (n+1) k) (T n k)
    have h0 : A*old = numer N k (T (n+2) k) := ih
    have h1 : A*numer N (k+1) (T (n+2) (k+1)) - B*numer N k (T (n+2) k) = A*B*diff := e
    rw [←h0] at h1
    have he : 2*(N-((k:Int)+1))-1 = B := by dsimp [B]; omega
    change (2*(N-((k:Int)+1))-1)*(old+diff) = _
    rw [he]
    apply Int.eq_of_mul_eq_mul_left (a:=A) (by dsimp [A]; omega)
    grind only

def domb (n : Nat) := sumBelow (n+1) (T n)

theorem recurrence (n : Nat) :
    ((n:Int)+2)^3*domb (n+2) =
    2*M ((n:Int)+2)*domb (n+1)-64*((n:Int)+1)^3*domb n := by
  have h := partialTel n (n+3)
  dsimp only at h
  have h1 : sumBelow (n+3) (T (n+1)) = domb (n+1) := by
    change sumBelow (n+2) (T (n+1))+T (n+1) (n+2) = _
    rw [outside _ _ (by omega),Int.add_zero]; rfl
  have h0 : sumBelow (n+3) (T n) = domb n := by
    change sumBelow (n+1) (T n)+T n (n+1)+T n (n+2) = _
    rw [outside _ _ (by omega),outside n (n+2) (by omega),Int.add_zero,Int.add_zero]; rfl
  rw [h1,h0,outside (n+2) (n+3) (by omega)] at h
  unfold numer at h
  change (2*(((n:Int)+2)-(↑(n+3:Nat):Int))-1)*res ((n:Int)+2) (domb (n+2)) (domb (n+1)) (domb n) = _ at h
  simp only [Int.natCast_add,Int.cast_ofNat_Int,Int.mul_zero] at h
  have e : 2*(((n:Int)+2)-(n+3))-1 = -3 := by omega
  rw [e] at h
  have z : res ((n:Int)+2) (domb (n+2)) (domb (n+1)) (domb n)=0 := by omega
  unfold res at z
  have nz : ((n:Int)+2)^2 ≠ 0 := by simp [Int.pow_succ,Int.mul_eq_zero]; omega
  rcases Int.mul_eq_zero.mp z with bad | yes
  · contradiction
  · rw [show ((n:Int)+2)-1 = n+1 by omega] at yes
    omega

theorem seeds : domb 0 = 1 ∧ domb 1 = 4 := by decide +kernel
def twisted (n : Nat) := (-1:Int)^n * domb n

theorem twistedRec (n : Nat) :
    ((n:Int)+2)^3*twisted (n+2) +
    2*M ((n:Int)+2)*twisted (n+1)+64*((n:Int)+1)^3*twisted n = 0 := by
  have e := congrArg (fun z : Int => (-1:Int)^n*z) (recurrence n)
  unfold twisted
  simp only [Int.pow_succ]
  grind only

end MO497120DombRecurrence

namespace MO497120LowerOperator

-- Integer polynomials, constant coefficient first; trailing zeroes are allowed.
abbrev P := List Int
def add : P → P → P
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q
def scale (a : Int) (p : P) : P := p.map (a*·)
def mul : P → P → P
  | [], _ => []
  | a::p, q => add (scale a q) (0::mul p q)
def der (p : P) : P := p.tail.zipIdx.map (fun (a,i) => a*(i+1 : Nat))
def sub (p q : P) : P := add p (scale (-1) q)
def power (p : P) : Nat → P
  | 0 => [1]
  | n+1 => mul p (power p n)

def d : P := [1,-10,9]
def l : P := 0::d
def e : P := [1,0,-9]
def h : P := [-3,9]
abbrev Row := P × P × P
def times (v : P) (a : Row) : Row := (mul v a.1, mul v a.2.1, mul v a.2.2)
def plus (a b : Row) : Row := (add a.1 b.1,add a.2.1 b.2.1,add a.2.2 b.2.2)

-- l*D applied to a row in the basis A², AA', A'²; l*A'' = -l'*A' - h*A.
def basisDerivative (row : Row) : Row :=
  let (a,b,c) := row
  (sub (mul l (der a)) (mul h b),
   sub (sub (add (scale 2 (mul l a)) (mul l (der b))) (mul (der l) b)) (scale 2 (mul h c)),
   sub (add (mul l b) (mul l (der c))) (scale 2 (mul (der l) c)))

-- numerator of theta_w^i (d A²), using denominator e^(2i).
def jet : Nat → Row
  | 0 => (d,[],[])
  | i+1 => plus (times e (basisDerivative (jet i)))
                (times (scale (-2*(i:Int)) (mul l (der e))) (jet i))

def op (c0 c1 c2 : Int) := add (scale c0 (mul d d)) (add (scale c1 l) [0,0,c2])
def residual : Row := plus (times (op 1 20 64) (jet 3))
  (plus (times (mul (op 0 30 192) (power e 2)) (jet 2))
   (plus (times (mul (op 0 18 192) (power e 4)) (jet 1))
         (times (mul (op 0 4 64) (power e 6)) (jet 0))))
def zero (p : P) := p.all (· == 0)

-- Equality of integer polynomials, not a finite set of x evaluations.
theorem annihilation : zero residual.1 = true ∧ zero residual.2.1 = true ∧
    zero residual.2.2 = true := by decide +kernel

-- The signed Domb operator determines its normalized solution in characteristic zero.
def relation (b : Nat → Int) (n : Nat) : Int :=
  let k : Int := n+2
  k^3*b (n+2) + 2*(2*k-1)*(5*k*(k-1)+2)*b (n+1) + 64*(k-1)^3*b n

theorem unique (a b : Nat → Int) (h0 : a 0=b 0) (h1 : a 1=b 1)
    (ha : ∀ n, relation a n=0) (hb : ∀ n, relation b n=0) : ∀ n, a n=b n := by
  have pair (n : Nat) : a n=b n ∧ a (n+1)=b (n+1) := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have s := ha n
      have t := hb n
      unfold relation at s t
      rw [ih.1,ih.2] at s
      apply Int.eq_of_mul_eq_mul_left (a := ((n:Int)+2)^3)
      · simp [Int.pow_succ, Int.mul_eq_zero]; omega
      · grind
  exact fun n => (pair n).1

end MO497120LowerOperator

namespace MO497120DombIdentification
open MO497120DombRecurrence
open MO497120LowerOperator (relation)

theorem actual_residual (n : Nat) : relation twisted n = 0 := by
  have h := twistedRec n
  unfold relation
  unfold M at h
  grind only

-- A candidate from formal substitution has a single remaining condition
-- once the first two coefficients and its cleared ODE are computed.
theorem identify (candidate : Nat → Int) (a : candidate 0 = 1) (b : candidate 1 = -4)
    (ode : ∀ n, relation candidate n = 0) :
    ∀ n, candidate n = (-1:Int)^n*domb n := by
  apply MO497120LowerOperator.unique candidate twisted
  · simp [twisted,seeds.1,a]
  · simp [twisted,seeds.2,b]
  · exact ode
  · exact actual_residual

end MO497120DombIdentification

namespace MO497120ReciprocalGauge
variable {R : Type} [Lean.Grind.CommRing R]
def mid (p n : R) := 10*n*(n+1)+3-5*p*(2*n+1)
def residual (p n prev here nxt : R) :=
  3*(n+1)^2*nxt - mid p n*here + 3*(n-p)^2*prev

theorem reflect (p n a b c : R) :
    residual p (p-1-n) c b a = residual p n a b c := by
  grind [residual,mid]

theorem homogeneous (p n u a b c : R) :
    residual p n (u*a) (u*b) (u*c) = u*residual p n a b c := by
  grind [residual,mid]

-- Both endpoint equations ignore the exterior coefficient in characteristic p².
theorem endpoints (p a b c d : R) (hp : p^2=0) :
    residual p 0 a b c = residual p 0 d b c ∧
    residual p (p-1) b c a = residual p (p-1) b c d := by
  grind [residual,mid]

theorem step_unique (p n a b c d inv : R) (unit : (3*(n+1)^2)*inv=1)
    (hc : residual p n a b c=0) (hd : residual p n a b d=0) : c=d := by
  have h : (3*(n+1)^2)*(c-d)=0 := by grind [residual]
  calc
    c = d+((3*(n+1)^2)*inv)*(c-d) := by rw [unit]; grind
    _ = d+inv*((3*(n+1)^2)*(c-d)) := by grind
    _ = d := by rw [h]; grind

-- Replace R derivatives after R=Δ^(p/2)A. Clearing 4Δ leaves precisely
-- the p² term from the square of the logarithmic derivative.
theorem gaugeCancel (p x d h j r r1 r2 : R) (hp:p^2=0)
    (input : x*(4*d^2*r2-4*p*d*h*r1 + (p*(p+2)*h^2-2*p*d*j)*r)
       + (d+x*h)*(4*d*r1-2*p*h*r) + 4*(9*x-3)*d*r=0) :
    2*d*(2*x*d*r2+2*(d+x*h-p*x*h)*r1+
      (2*(9*x-3)-p*(h+x*j))*r)=0 := by grind

theorem square_scale (s a b : R) (hs:s^2=1) : (s*a)*(s*b)=a*b := by grind

-- Uniform finite uniqueness with the exterior value fixed at degree zero.
theorem prefixUnique (m : Nat) (r s : Nat → R) (h0 : r 0=s 0)
    (h1 : 0 < m → r 1=s 1)
    (step : ∀ n, n+2 ≤ m → r n=s n → r (n+1)=s (n+1) → r (n+2)=s (n+2)) :
    ∀ i, i ≤ m → r i=s i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro h
    cases i with
    | zero => exact h0
    | succ i =>
      cases i with
      | zero => exact h1 (by omega)
      | succ n => exact step n h (ih n (by omega) (by omega)) (ih (n+1) (by omega) (by omega))

theorem endpointsScale (m : Nat) (r : Nat → R) (h0 : r 0=1)
    (mirror : ∀ i, i ≤ m → r (m-i)=r m*r i) : (r m)^2=1 := by
  have h := mirror m (by omega)
  rw [Nat.sub_self,h0] at h
  grind

end MO497120ReciprocalGauge

namespace MO497120ReciprocalClosure
open MO497120ReciprocalGauge
variable {R : Type} [Lean.Grind.CommRing R]

def ix : Nat → R
  | 0 => 0
  | n+1 => ix n + 1

theorem ix_add (a b : Nat) : ix (R:=R) (a+b) = ix a + ix b := by
  induction b with
  | zero => simp [ix]; grind
  | succ b ih => simp only [ix]; grind

-- Indices are integers only to allow the two exterior slots at -1 and m+1.
def Sol (m : Nat) (p : R) (r : Int → R) : Prop :=
  ∀ i : Nat, i ≤ m →
    residual p (ix i) (r ((i:Int)-1)) (r i) (r ((i:Int)+1)) = 0

theorem mirrorSol (m : Nat) (p : R) (r : Int → R) (hm : p=ix m + 1)
    (h : Sol m p r) : Sol m p (fun i => r ((m:Int)-i)) := by
  intro i hi
  have j := h (m-i) (by omega)
  have hix := ix_add (R:=R) (m-i) i
  rw [Nat.sub_add_cancel hi] at hix
  have he : p-1-ix i = ix (m-i) := by grind
  have jj : ((m-i:Nat):Int) = (m:Int)-i := by omega
  rw [jj] at j
  have hs := reflect p (ix i) (r ((m:Int)-i+1)) (r ((m:Int)-i)) (r ((m:Int)-i-1))
  rw [he,j] at hs
  simpa only [show (m:Int)-(i-1)=(m:Int)-i+1 by omega,
    show (m:Int)-(i+1)=(m:Int)-i-1 by omega] using hs.symm

theorem scaledSol (m : Nat) (p u : R) (r : Int → R) (h : Sol m p r) :
    Sol m p (fun i => u*r i) := by
  intro i hi
  rw [homogeneous,h i hi]; grind

theorem uniqueSol (m : Nat) (p : R) (r s : Int → R)
    (hp : p^2=0) (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (hr : Sol m p r) (hs : Sol m p s) (h0 : r 0=s 0) :
    ∀ i : Nat, i ≤ m → r i=s i := by
  apply prefixUnique m (fun i => r i) (fun i => s i) h0
  · intro h
    obtain ⟨v,hv⟩ := units 0 h
    have a := hr 0 (by omega)
    have b := hs 0 (by omega)
    simp [ix] at a b hv
    have e := (endpoints p (r (-1)) (r 0) (s 1) (s (-1)) hp).1
    rw [h0] at e a
    rw [←e] at b
    apply step_unique p 0 _ _ _ _ v _ a b
    simpa [ix] using hv
  · intro n hn hh hj
    obtain ⟨v,hv⟩ := units (n+1) (by omega)
    have a := hr (n+1) (by omega)
    have b := hs (n+1) (by omega)
    simp only [Int.natCast_succ,Int.add_sub_cancel] at a b hh hj ⊢
    rw [hh,hj] at a
    exact step_unique p _ _ _ _ _ v hv a b

theorem reciprocal (m : Nat) (p : R) (r : Int → R) (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (hr : Sol m p r) (h0 : r 0=1) :
    (∀ i : Nat, i ≤ m → r ((m:Int)-i) = r m*r i) ∧ (r m)^2=1 := by
  have first := uniqueSol m p (fun i => r ((m:Int)-i)) (fun i => r m*r i) hp units
    (mirrorSol m p r hm hr) (scaledSol m p (r m) r hr) (by simp [h0]; grind)
  refine ⟨first, ?_⟩
  have e := first m (by omega)
  simp [h0] at e
  grind

def upto (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => f 0
  | k+1 => upto k f + f (k+1)

theorem upto_congr (n : Nat) (f g : Nat → R) (h : ∀ i, i ≤ n → f i=g i) :
    upto n f = upto n g := by
  induction n with
  | zero => exact h 0 (by omega)
  | succ n ih => rw [upto,upto,ih (fun i hi => h i (by omega)), h (n+1) (by omega)]

-- Coefficient of the square of the degree-m truncation. For the upper half,
-- index terms by their distances from the top coefficient.
def convolution (m : Nat) (r : Int → R) (k : Nat) : R :=
  if k ≤ m then upto k (fun j => r j * r (↑(k-j:Nat)))
  else if k ≤ 2*m then upto (2*m-k) (fun j =>
     r ((m:Int)-j) * r ((m:Int)-↑(2*m-k-j:Nat)))
  else 0

-- Coverage and uniqueness: exactly the ordinary convolution pairs i+j=k.
theorem upperPair (m k t : Nat) (hk : m < k) (hK : k ≤ 2*m) (ht : t ≤ 2*m-k) :
    m-t ≤ m ∧ m-(2*m-k-t) ≤ m ∧ (m-t) + (m-(2*m-k-t)) = k := by omega

theorem upperPairUnique (m k i j : Nat) (hk : m < k) (hi : i ≤ m) (hj : j ≤ m) (eq : i+j=k) :
    ∃ t, t ≤ 2*m-k ∧ i=m-t ∧ j=m-(2*m-k-t) ∧
       ∀ u, u ≤ 2*m-k → i=m-u → u=t := by
  refine ⟨m-i, by omega, by omega, by omega, ?_⟩
  intro u hu he; omega

theorem convolutionMirror (m : Nat) (r : Int → R)
    (mirror : ∀ i : Nat, i ≤ m → r ((m:Int)-i)=r m*r i) (hs : (r m)^2=1)
    (k : Nat) (hk : m < k) (hK : k ≤ 2*m) :
    convolution m r k = convolution m r (2*m-k) := by
  simp only [convolution, if_neg (show ¬k ≤ m by omega), if_pos hK,
    if_pos (show 2*m-k ≤ m by omega)]
  apply upto_congr
  intro j hj
  rw [mirror j (by omega),mirror (2*m-k-j) (by omega)]
  exact square_scale _ _ _ hs

theorem globalSquare (m : Nat) (p : R) (r : Int → R) (F : Nat → R)
    (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (rec : Sol m p r) (h0 : r 0=1)
    (low : ∀ k, k ≤ m → F k=convolution m r k)
    (rev : ∀ k, m < k → k ≤ 2*m → F k=F (2*m-k)) :
    ∀ k, k ≤ 2*m → F k=convolution m r k := by
  have ⟨mirror,scale⟩ := reciprocal m p r hp hm units rec h0
  intro k hk
  by_cases h : k ≤ m
  · exact low k h
  · rw [rev k (by omega) hk,convolutionMirror m r mirror scale k (by omega) hk,
      low (2*m-k) (by omega)]

-- Coefficients of ∑ b_j z^j (1 + c*z + z²)^(m-j), j=0,...,m.
-- Increasing m multiplies the old polynomial by the quadratic and inserts
-- just the new central monomial.
def pull (b : Nat → R) (c : R) : Nat → Int → R
  | 0, k => if k=0 then b 0 else 0
  | m+1, k => pull b c m k + c*pull b c m (k-1) + pull b c m (k-2) +
      (if k=(m+1:Nat) then b (m+1) else 0)

theorem pullMirror (b : Nat → R) (c : R) (m : Nat) (k : Int) :
    pull b c m k = pull b c m (2*(m:Int)-k) := by
  induction m generalizing k with
  | zero =>
    simp only [pull,Int.natCast_zero,Int.mul_zero,Int.zero_sub]
    split <;> split <;> grind
  | succ m ih =>
    simp only [pull,Int.natCast_succ]
    have a := ih k
    have h := ih (k-1)
    have j := ih (k-2)
    have i : (k=(m:Int)+1) ↔ 2*((m:Int)+1)-k=(m:Int)+1 := by omega
    simp only [←i]
    grind

theorem pullbackSquare (m : Nat) (p c : R) (r : Int → R) (b : Nat → R)
    (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ i : Nat, i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (rec : Sol m p r) (h0 : r 0=1)
    (low : ∀ k : Nat, k ≤ m → pull b c m k=convolution m r k) :
    ∀ k : Nat, k ≤ 2*m → pull b c m k=convolution m r k := by
  apply globalSquare m p r (fun k => pull b c m k) hp hm units rec h0 low
  intro k hk hK
  have e := pullMirror b c m k
  simpa only [show (↑(2*m-k:Nat):Int)=2*(m:Int)-k by omega] using e

end MO497120ReciprocalClosure

namespace MO497120GaugedPeriod
open PowerSeries
variable {R : Type} [CommRing R]
private abbrev d' {T : Type} [CommRing T] := PowerSeries.derivative T

noncomputable def A : R⟦X⟧ := PowerSeries.mk fun n => (MO497120BinomialODE.period n : R)

noncomputable def delta : R⟦X⟧ := 1 - C 10 * X + C 9 * X^2

noncomputable def gauged (e : ℕ) : R⟦X⟧ := (delta : R⟦X⟧)^e * A

private theorem delta_unit : IsUnit (delta : R⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp [delta]

private theorem delta_derivative : d' (delta : R⟦X⟧) = -C 10 + C 18 * X := by
  simp only [delta, map_add, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow]
  simp [map_ofNat]
  ring

private theorem delta_derivative_two : d' (d' (delta : R⟦X⟧)) = C 18 := by
  rw [delta_derivative]
  simp [Derivation.leibniz]

private theorem odex (p : R) (f : R⟦X⟧) (n : ℕ) :
    coeff n (C 2 * X * delta * d' (d' f) +
      C 2 * (delta + X*d' delta - C p*X*d' delta) * d' f +
      (C 2 * (C 9*X - C 3) - C p*(d' delta+X*d' (d' delta))) * f) =
    2*((n:R)+1)^2*coeff (n+1) f -
      2*MO497120ReciprocalGauge.mid p (n:R)*coeff n f +
      (18*(n:R)^2-36*p*(n:R))*coeff (n-1) f := by
  rw [delta_derivative_two, delta_derivative]
  rw [show C 2 * X * (delta : R⟦X⟧) =
      C 2*X - C 20*X^2 + C 18*X^3 by
    simp only [delta, map_ofNat]
    ring]
  rw [show C 2 * ((delta : R⟦X⟧) + X * (-C 10 + C 18*X) - C p*X*(-C 10+C 18*X)) =
      C 2 + C (-40+20*p)*X + C (54-36*p)*X^2 by
    simp only [delta, map_add, map_sub, map_neg, map_mul, map_ofNat]
    ring]
  rw [show C 2 * (C 9*X - C 3) - C p*((-C 10 + C 18*X)+X*C 18) =
      C (-6+10*p) + C (18-36*p)*X by
    simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]
    ring]
  simp only [add_mul, sub_mul, mul_assoc, map_add, map_sub, coeff_C_mul]
  simp_rw [mul_comm (_ ^ _) (d' _), mul_comm (X : R⟦X⟧) (d' _), mul_comm (X : R⟦X⟧) f]
  have shift (f : R⟦X⟧) : coeff n (f*X) = if 1 ≤ n then coeff (n-1) f else 0 := by
    simpa only [pow_one] using coeff_mul_X_pow' f 1 n
  simp only [shift]
  simp only [coeff_mul_X_pow', coeff_derivative, MO497120ReciprocalGauge.mid]
  rcases n with _ | _ | _ | n <;> norm_num [Nat.succ_eq_add_one]
  all_goals try ring_nf
  simp only [show 3+n-2=1+n by omega, show 3+n-3=n by omega,
    show 2+(1+n)=3+n by omega, show 1+(1+n)=2+n by omega]
  ring

private noncomputable def operator (p : R) (f : R⟦X⟧) : R⟦X⟧ :=
  C 2 * X * delta * d' (d' f) +
    C 2 * (delta + X*d' delta - C p*X*d' delta) * d' f +
    (C 2 * (C 9*X - C 3) - C p*(d' delta+X*d' (d' delta))) * f

private theorem coeff_A (n : ℕ) : coeff n (A : R⟦X⟧) = (MO497120BinomialODE.period n : R) := by
  simp [A]

private theorem operator_A : operator 0 (A : R⟦X⟧) = 0 := by
  ext n
  rw [operator, odex]
  have h := congrArg (fun x : ℤ => (x : R)) (MO497120BinomialODE.zagierResidual n)
  push_cast at h
  simp only [coeff_A, MO497120ReciprocalGauge.mid, map_zero, zero_mul,
    mul_zero, sub_zero]
  linear_combination 2*h

theorem zagier_ode (h2 : IsUnit (2:R)) :
    X*(delta : R⟦X⟧)*d' (d' A) + (delta+X*d' delta)*d' A + (C 9*X-C 3)*A = 0 := by
  have eq := operator_A (R:=R)
  have hz : (C 2 : R⟦X⟧) * (X*delta*d' (d' A) +
      (delta+X*d' delta)*d' A + (C 9*X-C 3)*A) = 0 := by
    simp [operator] at eq
    simp only [map_ofNat] at eq ⊢
    linear_combination eq
  exact (h2.map C).mul_left_cancel (by simpa only [mul_zero] using hz)

private theorem derivative_mul (a b : R⟦X⟧) :
    d' (a*b) = a*d' b + b*d' a := by simp [Derivation.leibniz]

private theorem first_identity (p : R) (e : ℕ) (he : 2*(e:R)=p) :
    C 2 * delta * d' ((delta : R⟦X⟧)^e) = C p*d' delta*delta^e := by
  have he' := congrArg (C : R →+* R⟦X⟧) he
  cases e with
  | zero =>
    norm_num at he
    simp [← he]
  | succ e =>
    simp only [PowerSeries.derivative_pow, Nat.succ_sub_one]
    rw [pow_succ (delta : R⟦X⟧) e]
    simp only [Nat.cast_succ, map_ofNat, map_mul, map_add, map_one, map_natCast] at he' ⊢
    linear_combination (delta : R⟦X⟧) ^ e * delta * d' delta * he'

private theorem operator_gauged (p : R) (e : ℕ) (he : 2*(e:R)=p)
    (hp : p^2=0) (h2 : IsUnit (2:R)) : operator p (gauged e : R⟦X⟧) = 0 := by
  let d : R⟦X⟧ := delta
  let S : R⟦X⟧ := d^e
  let f : R⟦X⟧ := A
  have hS : C 2*d*d' S=C p*d' d*S := first_identity p e he
  have hSd := congrArg d' hS
  simp only [derivative_mul, derivative_C, mul_zero, add_zero] at hSd
  have hA := operator_A (R:=R)
  have hA' : C 2*X*d*d' (d' f) + C 2*(d+X*d' d)*d' f +
      C 2*(C 9*X-C 3)*f=0 := by simpa [operator, d, f] using hA
  have hpp := congrArg (C : R →+* R⟦X⟧) hp
  simp only [map_pow, map_zero] at hpp
  have hz : (C 2*d) * operator p (gauged e : R⟦X⟧) = 0 := by
    change (C 2*d) * operator p (S*f) = 0
    simp only [operator, ← show d=delta from rfl, derivative_mul, map_add]
    simp only [map_ofNat] at hA' hS hSd ⊢
    linear_combination (2*d*S)*hA' + (2*d*X*f)*hSd +
      (2*d*(2*X*d' f+f) - (C p*X*f*d' d))*hS -
      (X*f*(d' d)^2*S)*hpp
  exact ((h2.map C).mul delta_unit).mul_left_cancel (by simpa only [mul_zero] using hz)

private theorem ix_eq (n : ℕ) : MO497120ReciprocalClosure.ix (R:=R) n = (n:R) := by
  induction n with
  | zero => simp [MO497120ReciprocalClosure.ix]
  | succ n ih => rw [MO497120ReciprocalClosure.ix, ih, Nat.cast_succ]

/-- The normalized finite gauged-period recurrence for the actual Zagier coefficients. -/
theorem gaugedSol (p : R) (e m : ℕ) (he : 2*(e:R)=p)
    (hp : p^2=0) (h2 : IsUnit (2:R)) (u : R) (hu : 3*u=1) :
    MO497120ReciprocalClosure.Sol m p
      (fun k => u^k.toNat * coeff k.toNat (gauged e : R⟦X⟧)) := by
  intro n _
  have hh := congrArg (coeff n) (operator_gauged p e he hp h2)
  rw [operator, odex, map_zero] at hh
  simp only [ix_eq, MO497120ReciprocalGauge.residual, Int.toNat_natCast,
    show ((n : ℤ)+1).toNat = n+1 by omega, show ((n : ℤ)-1).toNat = n-1 by omega]
  cases n with
  | zero =>
    simp only [zero_add, Nat.cast_zero, zero_sub, neg_sq, hp, mul_zero, zero_mul, add_zero,
      pow_zero, one_mul, pow_one] at hh ⊢
    apply h2.mul_left_cancel
    rw [mul_zero]
    linear_combination hh + (2 * coeff 1 (gauged e : R⟦X⟧)) * hu
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ] at hh ⊢
    apply h2.mul_left_cancel
    rw [mul_zero]
    linear_combination (u^n*u)*hh +
      (2*((n:R)+1+1)^2*(u^n*u)*coeff (n+1+1) (gauged e : R⟦X⟧) -
       6*((n:R)+1-p)^2*u^n*coeff n (gauged e : R⟦X⟧))*hu +
      (18*u^n*u*coeff n (gauged e : R⟦X⟧))*hp


/-- Integer gauge exponent. For odd p, twice this exponent is p + p². -/
def gaugeExponent (p : ℕ) : ℕ := p * (p / 2 + 1)

theorem twice_gaugeExponent (p : ℕ) (hp : Odd p) : 2*gaugeExponent p = p+p^2 := by
  obtain ⟨n, hn⟩ := hp
  have eq : 2*(p/2)+1=p := by omega
  unfold gaugeExponent
  calc 2 * (p * (p / 2 + 1)) = p * ((2*(p/2)+1)+1) := by ring
    _ = p+p^2 := by rw [eq]; ring

theorem gauge_scalar (p : ℕ) (hodd : Odd p) (h : (p:R)^2=0) :
    2*(gaugeExponent p:R)=(p:R) := by
  have eq := congrArg (fun n : ℕ => (n:R)) (twice_gaugeExponent p hodd)
  push_cast at eq
  simpa only [h, add_zero] using eq

private theorem prime_power_dvd_small_choose (p a k : ℕ) (hp : p.Prime)
    (h0 : 0 < k) (hk : k < p) : p^a ∣ (p^a).choose k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero a hp.ne_zero)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0)
  have hc : p.Coprime (j+1) := hp.coprime_iff_not_dvd.mpr fun hd =>
    (not_le_of_gt hk) (Nat.le_of_dvd (by omega) hd)
  apply (hc.pow_left a).dvd_of_dvd_mul_right
  rw [hm, ← Nat.add_one_mul_choose_eq]
  exact dvd_mul_right _ _

theorem delta_power_low (p a : ℕ) (hp : p.Prime) (hc : ((p^a:ℕ):R)=0) :
    (X : R⟦X⟧)^p ∣ (delta : R⟦X⟧)^(p^a)-1 := by
  obtain ⟨v, hv⟩ : (X : R⟦X⟧) ∣ (delta : R⟦X⟧)-1 := by
    rw [X_dvd_iff]
    simp [delta]
  have hd : (delta : R⟦X⟧) = X*v+1 := by linear_combination hv
  rw [hd, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
    add_sub_cancel_right]
  apply Finset.dvd_sum
  intro k _
  by_cases hk : k+1 < p
  · obtain ⟨b, hb⟩ := prime_power_dvd_small_choose p a (k+1) hp (by omega) hk
    rw [hb, Nat.cast_mul, ← map_natCast (C : R →+* R⟦X⟧) (p^a), hc,
      map_zero, zero_mul, mul_zero]
    exact dvd_zero _
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

private theorem pow_sub_one_dvd (x : R⟦X⟧) (n : ℕ) : x-1 ∣ x^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show x^n*x-1 = (x^n-1)*x+(x-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

theorem gauge_mod_prime_low (p : ℕ) (hp : p.Prime) (hc : (p:R)=0) :
    (X : R⟦X⟧)^p ∣ (delta : R⟦X⟧)^gaugeExponent p-1 := by
  unfold gaugeExponent
  rw [pow_mul]
  have h : (X : R⟦X⟧)^p ∣ (delta : R⟦X⟧)^p-1 := by
    simpa using (delta_power_low (R:=R) p 1 hp (by simpa using hc))
  exact dvd_trans h (pow_sub_one_dvd _ _)

theorem gauge_square_low (p : ℕ) (hp : p.Prime) (hodd : Odd p) (hc : (p:R)^2=0) :
    (X : R⟦X⟧)^p ∣ (gauged (gaugeExponent p) : R⟦X⟧)^2-delta^p*A^2 := by
  have h := delta_power_low p 2 hp (by simpa using hc)
  have he := twice_gaugeExponent p hodd
  unfold gauged
  rw [mul_pow, ← pow_mul, Nat.mul_comm _ 2, he, pow_add]
  rw [show (delta : R⟦X⟧)^p * delta^(p^2) * A^2 - delta^p*A^2 =
    (delta^(p^2)-1)*(delta^p*A^2) by ring]
  exact dvd_mul_of_dvd_left h _

theorem gauge_agrees_mod_prime (p : ℕ) (hp : p.Prime) (hc : (p:R)=0) :
    (X : R⟦X⟧)^p ∣ (gauged (gaugeExponent p) : R⟦X⟧)-A := by
  rw [gauged, ← sub_one_mul]
  exact dvd_mul_of_dvd_left (gauge_mod_prime_low p hp hc) _

theorem gauged_constant (e : ℕ) : coeff 0 (gauged e : R⟦X⟧) = 1 := by
  simp [coeff_zero_eq_constantCoeff, gauged, delta, A, MO497120BinomialODE.seeds.1]

end MO497120GaugedPeriod

namespace MO497120DombSeries
open PowerSeries
variable {R : Type} [CommRing R]

noncomputable def B : R⟦X⟧ := PowerSeries.mk fun n => (MO497120DombRecurrence.twisted n : R)

noncomputable def theta (f : R⟦X⟧) : R⟦X⟧ := X * PowerSeries.derivative R f

noncomputable def operator (f : R⟦X⟧) : R⟦X⟧ :=
  theta (theta (theta f)) +
    X * (C 20 * theta (theta (theta f)) + C 30 * theta (theta f) +
      C 18 * theta f + C 4 * f) +
    X ^ 2 * (C 64 * theta (theta (theta f)) + C 192 * theta (theta f) +
      C 192 * theta f + C 64 * f)

private theorem coeff_theta (f : R⟦X⟧) (n : ℕ) :
    coeff n (theta f) = (n:R) * coeff n f := by
  rw [theta, mul_comm]
  simpa only [pow_one, coeff_derivative] using (show coeff n (PowerSeries.derivative R f * X ^ 1) =
      (n:R) * coeff n f from by
    rw [coeff_mul_X_pow']
    cases n with
    | zero => simp
    | succ n => simp [coeff_derivative, Nat.cast_succ, mul_comm])

private theorem coeff_operator (f : R⟦X⟧) (n : ℕ) :
    coeff (n+2) (operator f) =
      ((n:R)+2)^3 * coeff (n+2) f +
      2*(2*((n:R)+2)-1)*(5*((n:R)+2)*((n:R)+1)+2)*coeff (n+1) f +
      64*((n:R)+1)^3*coeff n f := by
  have x₁ (q : R⟦X⟧) : coeff (n+2) (X*q) = coeff (n+1) q := by
    rw [mul_comm, ← pow_one (X : R⟦X⟧), coeff_mul_X_pow']
    simp
  have x₂ (q : R⟦X⟧) : coeff (n+2) (X^2*q) = coeff n q := by
    rw [mul_comm, coeff_mul_X_pow']
    simp
  simp only [operator, map_add, x₁, x₂, coeff_C_mul, coeff_theta, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat]
  ring

theorem operator_B : operator (B : R⟦X⟧) = 0 := by
  ext n
  cases n with
  | zero =>
    simp [operator, theta]
  | succ n =>
    cases n with
    | zero =>
      have h₀ : coeff 0 (B : R⟦X⟧) = 1 := by simp [B, MO497120DombRecurrence.twisted, MO497120DombRecurrence.seeds.1]
      have h₁ : coeff 1 (B : R⟦X⟧) = -4 := by simp [B, MO497120DombRecurrence.twisted, MO497120DombRecurrence.seeds.2]
      have x₁ (q : R⟦X⟧) : coeff 1 (X*q) = coeff 0 q := by
        rw [mul_comm, ← pow_one (X : R⟦X⟧), coeff_mul_X_pow']
        rfl
      have x₂ (q : R⟦X⟧) : coeff 1 (X^2*q) = 0 := by
        rw [mul_comm, coeff_mul_X_pow']
        rfl
      simp only [operator, map_add, x₁, x₂, coeff_theta, coeff_C_mul, h₀, h₁]
      norm_num
    | succ n =>
      change coeff (n+2) (operator (B : R⟦X⟧))=coeff (n+2) 0
      rw [coeff_operator, map_zero]
      have h := congrArg (fun x : ℤ => (x:R)) (MO497120DombIdentification.actual_residual n)
      unfold MO497120LowerOperator.relation at h
      push_cast at h
      simp only [B, coeff_mk]
      linear_combination h

theorem series_unique {K : Type} [Field K] [CharZero K] {f g : K⟦X⟧}
    (h₀ : coeff 0 f = coeff 0 g) (h₁ : coeff 1 f = coeff 1 g)
    (hf : operator f = 0) (hg : operator g = 0) : f = g := by
  ext n
  have hpair (n : ℕ) : coeff n f = coeff n g ∧ coeff (n+1) f = coeff (n+1) g := by
    induction n with
    | zero => exact ⟨h₀,h₁⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := congrArg (coeff (n+2)) hf
      have k := congrArg (coeff (n+2)) hg
      rw [coeff_operator, map_zero, ih.1, ih.2] at h
      rw [coeff_operator, map_zero] at k
      have hne : (n:K)+2 ≠ 0 := by
        exact_mod_cast (show n+2 ≠ 0 by omega)
      apply mul_left_cancel₀ (a := ((n:K)+2)^3) (pow_ne_zero 3 hne)
      linear_combination h-k
  exact (hpair n).1

end MO497120DombSeries

namespace MO497120SeriesPullback
open PowerSeries
open MO497120GaugedPeriod (A delta)
open MO497120DombSeries (B theta operator)

private abbrev S := PowerSeries ℚ
private abbrev D := PowerSeries.derivative ℚ
private abbrev x : S := PowerSeries.X
private abbrev d : S := delta
private abbrev a : S := A

noncomputable def ell : S := x*d
noncomputable def eps : S := 1-9*x^2
noncomputable def w : S := x*d⁻¹
noncomputable def T (f : S) : S := ell*eps⁻¹*D f

private theorem dc : constantCoeff d = 1 := by simp [delta]
private theorem ec : constantCoeff eps = 1 := by simp [eps]
private theorem dd : d*d⁻¹ = 1 := PowerSeries.mul_inv_cancel d (by simp [dc])
private theorem ee : eps*eps⁻¹ = 1 := PowerSeries.mul_inv_cancel eps (by simp [ec])
private theorem dD : D d = -10+18*x := by
  simp only [delta, map_add, map_sub, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow]
  simp [map_ofNat]
  ring

private theorem w0 : constantCoeff w = 0 := by simp [w]

private theorem w1 : coeff 1 w = 1 := by
  rw [w, show (1:ℕ)=0+1 by decide, ← pow_one x, coeff_X_pow_mul]
  simp [dc]

private theorem hw : HasSubst w := HasSubst.of_constantCoeff_zero w0

private theorem wD : D w = eps*d⁻¹^2 := by
  simp only [w, Derivation.leibniz, PowerSeries.derivative_X, PowerSeries.derivative_inv', smul_eq_mul]
  rw [dD]
  unfold eps
  have hd : d=1-10*x+9*x^2 := by simp [delta, map_ofNat]
  linear_combination (-d⁻¹) * dd + (d⁻¹^2) * hd

private theorem wtheta (f : S) :
    T (f.subst w) = (theta f).subst w := by
  rw [T, derivative_subst hw, wD, theta, subst_mul hw, subst_X hw]
  change ell*eps⁻¹*((D f).subst w*(eps*d⁻¹^2)) = (x*d⁻¹)*(D f).subst w
  unfold ell
  linear_combination
    (x*d*d⁻¹^2*(D f).subst w)*ee + (x*d⁻¹*(D f).subst w)*dd

private noncomputable def inverse : S := w.substInvOfIsUnit (by rw [w1]; exact isUnit_one)
private theorem hi : HasSubst inverse := PowerSeries.HasSubst.substInvOfIsUnit _ _
private theorem inverse_w : inverse.subst w = x := PowerSeries.subst_substInvOfIsUnit_left _ w0 _
private theorem w_inverse : w.subst inverse = x := PowerSeries.subst_substInvOfIsUnit_right _ w0 _

private theorem subst_w_inj : Function.Injective (fun f : S => f.subst w) := by
  intro f g h
  have hh := congrArg (fun z : S => z.subst inverse) h
  simpa [PowerSeries.subst_comp_subst_apply hw hi, w_inverse] using hh

private theorem candidate_subst : PowerSeries.subst w (PowerSeries.subst inverse (d*a^2)) = d*a^2 := by
  rw [PowerSeries.subst_comp_subst_apply hi hw, inverse_w, X_subst]

noncomputable def pulledOperator (f : S) : S :=
  T (T (T f)) +
    w * (C 20 * T (T (T f)) + C 30 * T (T f) + C 18 * T f + C 4 * f) +
    w^2 * (C 64 * T (T (T f)) + C 192 * T (T f) + C 192 * T f + C 64 * f)

theorem operator_subst (f : S) :
    pulledOperator (f.subst w) = (operator f).subst w := by
  simp only [pulledOperator, operator, wtheta, subst_add hw, subst_mul hw, subst_pow hw, subst_C, subst_X hw]
  rfl

/-- The pulled-back candidate has the two defining initial coefficients. -/
theorem candidate_initial :
    coeff 0 ((d*a^2).subst inverse) = coeff 0 (B : S) ∧
    coeff 1 ((d*a^2).subst inverse) = coeff 1 (B : S) := by
  have a0 : constantCoeff a = 1 := by simp [A, MO497120BinomialODE.seeds.1]
  have a1 : coeff 1 a = 3 := by simp [A, MO497120BinomialODE.seeds.2]
  have i0 : constantCoeff inverse = 0 := by simp [inverse]
  have i1 : coeff 1 inverse = 1 := by simp [inverse, w1]
  have c_sub (f : S) : constantCoeff (f.subst inverse) = constantCoeff f := by
    change MvPowerSeries.constantCoeff (f.subst inverse) = constantCoeff f
    rw [PowerSeries.constantCoeff_subst hi, finsum_eq_single _ 0]
    · simp [coeff_zero_eq_constantCoeff]
    · intro n hn
      have hz : MvPowerSeries.constantCoeff inverse = 0 := i0
      simp [hz, zero_pow hn]
  have d0 : constantCoeff (D d) = -10 := by simp [dD, map_ofNat]
  have ad0 : constantCoeff (D a) = 3 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
    simpa using a1
  constructor
  · rw [coeff_zero_eq_constantCoeff, c_sub]
    simp [dc, a0, B, MO497120DombRecurrence.twisted, MO497120DombRecurrence.seeds.1]
  · have coeff1 (f : S) : coeff 1 f = constantCoeff (D f) := by
      rw [← coeff_zero_eq_constantCoeff, coeff_derivative]
      simp
    rw [coeff1 ((d*a^2).subst inverse), derivative_subst hi, map_mul,
      c_sub, ← coeff1 inverse, i1, mul_one]
    simp [Derivation.leibniz, dc, a0, d0, ad0, B, MO497120DombRecurrence.twisted,
      MO497120DombRecurrence.seeds.2, map_ofNat]
    norm_num

/-- Equation (2.6) is reduced to the explicit transformed ODE on the candidate. -/
theorem pullback_of_candidate (h : pulledOperator (d*a^2) = 0) :
    (B : S).subst w = d*a^2 := by
  have ho : operator ((d*a^2).subst inverse) = 0 := by
    apply subst_w_inj
    change (operator ((d*a^2).subst inverse)).subst w = (0:S).subst w
    rw [← operator_subst, candidate_subst]
    simpa only [← coe_substAlgHom hw, map_zero] using h
  have he := MO497120DombSeries.series_unique candidate_initial.1 candidate_initial.2 ho
    MO497120DombSeries.operator_B
  rw [← he, candidate_subst]


private abbrev Row := S × S × S
private noncomputable def rEval (r : Row) : S :=
  r.1*a^2 + r.2.1*a*D a + r.2.2*(D a)^2
private noncomputable def rScale (f : S) (r : Row) : Row := (f*r.1,f*r.2.1,f*r.2.2)
private noncomputable def rAdd (r s : Row) : Row :=
  (r.1+s.1,r.2.1+s.2.1,r.2.2+s.2.2)
private noncomputable def rDeriv (r : Row) : Row :=
  (ell*D r.1-(9*x-3)*r.2.1,
   2*ell*r.1+ell*D r.2.1-D ell*r.2.1-2*(9*x-3)*r.2.2,
   ell*r.2.1+ell*D r.2.2-2*D ell*r.2.2)

private theorem rEval_scale (f : S) (r : Row) : rEval (rScale f r) = f*rEval r := by
  unfold rEval rScale
  ring

private theorem rEval_add (r s : Row) : rEval (rAdd r s) = rEval r+rEval s := by
  unfold rEval rAdd
  ring

private theorem rEval_deriv (r : Row) : ell*D (rEval r) = rEval (rDeriv r) := by
  have h := MO497120GaugedPeriod.zagier_ode (R := ℚ) (by norm_num)
  have hL : D ell = d+x*D d := by simp [ell, Derivation.leibniz, mul_comm]
  have hA : ell*D (D a)+D ell*D a+(9*x-3)*a = 0 := by
    rw [hL]
    simpa [ell, map_ofNat] using h
  simp only [rEval, rDeriv, map_add, Derivation.leibniz, smul_eq_mul,
    PowerSeries.derivative_pow, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  linear_combination (r.2.1*a+2*r.2.2*D a)*hA

private noncomputable def jStep (i : ℕ) (r : Row) : Row :=
  rAdd (rScale eps (rDeriv r)) (rScale (-(2*(i:S))*ell*D eps) r)

private theorem T_rEval (i : ℕ) (r : Row) :
    T (eps⁻¹^(2*i)*rEval r) = eps⁻¹^(2*(i+1))*rEval (jStep i r) := by
  rw [T, jStep, rEval_add, rEval_scale, rEval_scale]
  by_cases hi : i=0
  · subst i
    simp only [pow_zero, one_mul, Nat.zero_add, Nat.mul_one,
      Nat.cast_zero, mul_zero, neg_zero, zero_mul, add_zero]
    linear_combination (ell*D (rEval r)*eps⁻¹)*(-ee) + eps⁻¹^2*eps*rEval_deriv r
  · have hidx : 2*(i+1) = (2*i-1)+3 := by omega
    have hidx' : 2*i = (2*i-1)+1 := by omega
    rw [hidx]
    simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_pow,
      PowerSeries.derivative_inv', Nat.cast_mul, Nat.cast_ofNat]
    rw [hidx', pow_add, pow_one, pow_add, Nat.add_sub_cancel]
    linear_combination (eps⁻¹^(2*i-1)*eps⁻¹^2*ell*D (rEval r))*(-ee) +
      (eps⁻¹^(2*i-1)*eps⁻¹^3*eps)*rEval_deriv r

private noncomputable def jet : ℕ → Row
  | 0 => (d,0,0)
  | n+1 => jStep n (jet n)

private theorem jet_eval (n : ℕ) :
    (T^[n]) (d*a^2) = eps⁻¹^(2*n)*rEval (jet n) := by
  induction n with
  | zero => simp [jet, rEval]
  | succ n ih => rw [Function.iterate_succ_apply', ih, T_rEval, jet]


private noncomputable def W (b₀ b₁ b₂ : S) : S :=
  b₀*d^2+b₁*ell+b₂*x^2

private theorem W_eq (b₀ b₁ b₂ : S) :
    d^2*(b₀+b₁*w+b₂*w^2) = W b₀ b₁ b₂ := by
  have hw : d*w=x := by
    unfold w
    linear_combination x*dd
  have hww := congrArg (fun f : S => f^2) hw
  simp only [mul_pow] at hww
  unfold W ell
  linear_combination (b₁*d)*hw + b₂*hww

private noncomputable def residualRow : Row :=
  rAdd (rScale (W 1 20 64) (jet 3))
    (rAdd (rScale (W 0 30 192*eps^2) (jet 2))
      (rAdd (rScale (W 0 18 192*eps^4) (jet 1))
        (rScale (W 0 4 64*eps^6) (jet 0))))

private theorem derivative_num (n : ℕ) : D (n : S) = 0 := by
  have hn := PowerSeries.derivative_C (R:=ℚ) (r := (n:ℚ))
  simpa only [map_natCast] using hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem residualRow_zero : residualRow = (0,0,0) := by
  have h₂ : D (2:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 2
  have h₃ : D (3:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 3
  have h₉ : D (9:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 9
  have h₁₀ : D (10:S) = 0 := (PowerSeries.derivative ℚ).map_natCast 10
  simp only [residualRow, W, jet, jStep, rAdd, rScale, rDeriv, ell, eps, delta,
    map_add, map_sub, map_neg, map_zero, PowerSeries.derivative_one, Derivation.leibniz,
    PowerSeries.derivative_X, PowerSeries.derivative_pow,
    smul_eq_mul, h₂, h₃, h₉, h₁₀, Prod.mk.injEq, map_ofNat, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, zero_mul,
    add_zero, zero_add, sub_zero, neg_zero]
  constructor
  · ring
  constructor <;> ring

private theorem eps_cancel (n : ℕ) : eps^n*eps⁻¹^n = 1 := by rw [← mul_pow, ee, one_pow]

private theorem residualEval :
    d^2*eps^6*pulledOperator (d*a^2) = rEval residualRow := by
  have t₁ : T (d*a^2) = eps⁻¹^2*rEval (jet 1) := by exact jet_eval 1
  have t₂ : T (T (d*a^2)) = eps⁻¹^4*rEval (jet 2) := by exact jet_eval 2
  have t₃ : T (T (T (d*a^2))) = eps⁻¹^6*rEval (jet 3) := by exact jet_eval 3
  have t₀ : rEval (jet 0) = d*a^2 := by simp [jet, rEval]
  unfold pulledOperator
  rw [t₃,t₂,t₁]
  simp only [residualRow, rEval_add, rEval_scale, t₀, map_ofNat]
  simp only [← W_eq]
  linear_combination
    (d^2*(1+20*w+64*w^2)*rEval (jet 3))*eps_cancel 6 +
    (d^2*(0+30*w+192*w^2)*eps^2*rEval (jet 2))*eps_cancel 4 +
    (d^2*(0+18*w+192*w^2)*eps^4*rEval (jet 1))*eps_cancel 2

theorem exact_pullback : (B : S).subst w = d*a^2 := by
  apply pullback_of_candidate
  have h := residualEval
  rw [residualRow_zero] at h
  simp only [rEval, zero_mul, add_zero] at h
  have dunit : IsUnit d := isUnit_iff_constantCoeff.mpr (by rw [dc]; exact isUnit_one)
  have eunit : IsUnit eps := isUnit_iff_constantCoeff.mpr (by rw [ec]; exact isUnit_one)
  exact ((dunit.pow 2).mul (eunit.pow 6)).mul_left_cancel (by simpa only [mul_zero] using h)

end MO497120SeriesPullback

namespace MO497120FiniteDescent
open PowerSeries
open MO497120DombSeries (B)
open MO497120GaugedPeriod (A delta)
open MO497120SeriesPullback (w exact_pullback)

variable {R S : Type} [CommRing R] [CommRing S]

/-- The denominator-cleared Domb truncation through degree m. -/
noncomputable def finite (m : ℕ) : PowerSeries R :=
  ∑ j ∈ Finset.range (m+1),
    C (MO497120DombRecurrence.twisted j : R) * X^j * delta^(m-j)

theorem map_A (f : R →+* S) : (A : PowerSeries R).map f = (A : PowerSeries S) := by
  ext n
  simp [A, coeff_map]

theorem map_delta (f : R →+* S) : (delta : PowerSeries R).map f = (delta : PowerSeries S) := by
  simp [delta, map_X, map_ofNat]

theorem map_finite (f : R →+* S) (m : ℕ) :
    (finite (R:=R) m).map f = finite (R:=S) m := by
  simp only [finite, map_sum, map_mul, map_pow, map_X, map_intCast, map_delta]

theorem map_gauged (f : R →+* S) (e : ℕ) :
    (MO497120GaugedPeriod.gauged (R:=R) e).map f = MO497120GaugedPeriod.gauged (R:=S) e := by
  simp only [MO497120GaugedPeriod.gauged, map_mul, map_pow, map_delta, map_A]

/-- Truncation of the gauge reduces to truncation of the original period modulo p. -/
theorem map_trunc_gauge (f : R →+* S) (p : ℕ) (hp : p.Prime) (hc : (p:S)=0) :
    (trunc p (MO497120GaugedPeriod.gauged (R:=R)
      (MO497120GaugedPeriod.gaugeExponent p))).map f = trunc p (A : PowerSeries S) := by
  rw [← trunc_map, map_gauged]
  ext n
  rw [coeff_trunc, coeff_trunc]
  split_ifs with hn
  · have h := (X_pow_dvd_iff.mp
      (MO497120GaugedPeriod.gauge_agrees_mod_prime p hp hc)) n hn
    rwa [map_sub, sub_eq_zero] at h
  · rfl

/-- Reduction of the unscaled gauged truncation at any point changes its value by a
multiple of p. This gives the correction at arbitrary characteristic p² lifts. -/
theorem trunc_gauge_eval_dvd (p : ℕ) (hp : p.Prime) (t : R) :
    (p : R) ∣
      (trunc p (MO497120GaugedPeriod.gauged (R:=R)
        (MO497120GaugedPeriod.gaugeExponent p))).eval t -
      (trunc p (A : PowerSeries R)).eval t := by
  let I : Ideal R := Ideal.span {(p : R)}
  let q : R →+* (R ⧸ I) := Ideal.Quotient.mk I
  have hc : (p : R ⧸ I) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hg := map_trunc_gauge q p hp hc
  have ha : (trunc p (A : PowerSeries R)).map q = trunc p (A : PowerSeries (R ⧸ I)) := by
    rw [← trunc_map, map_A]
  have he := congrArg (Polynomial.eval (q t)) (hg.trans ha.symm)
  simp only [Polynomial.eval_map_apply] at he
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (_ - _) = 0
  rw [map_sub, he, sub_self]

private theorem coeff_B (j : ℕ) :
    coeff j (B : PowerSeries R) = (MO497120DombRecurrence.twisted j : R) := by
  simp [B]

private theorem D_unit :
    (delta : PowerSeries ℚ) * (delta : PowerSeries ℚ)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [delta])

private theorem w_subst : HasSubst w := HasSubst.of_constantCoeff_zero (by
  change PowerSeries.constantCoeff w = 0
  simp [w])

private theorem trunc_series (m : ℕ) :
    ((trunc (m+1) B : Polynomial ℚ) : PowerSeries ℚ) =
      ∑ j ∈ Finset.range (m+1),
        C (MO497120DombRecurrence.twisted j : ℚ) * X^j := by
  rw [trunc_apply, Nat.Ico_zero_eq_range]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    PowerSeries.monomial_eq_C_mul_X_pow, coeff_B]

private theorem finite_subst (m : ℕ) :
    finite (R:=ℚ) m =
      (delta : PowerSeries ℚ)^m * (PowerSeries.subst w ((trunc (m+1) B : Polynomial ℚ) : PowerSeries ℚ)) := by
  rw [trunc_series, ← coe_substAlgHom w_subst, map_sum, Finset.mul_sum]
  unfold finite
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m := by
    have := Finset.mem_range.mp hj
    omega
  have hc : (delta : PowerSeries ℚ)^j * ((delta : PowerSeries ℚ)⁻¹)^j = 1 := by
    rw [← mul_pow, D_unit, one_pow]
  simp only [map_mul, map_pow, coe_substAlgHom w_subst, subst_C, subst_X w_subst]
  change C (MO497120DombRecurrence.twisted j : ℚ) * X^j * delta^(m-j) =
    delta^m * (C (MO497120DombRecurrence.twisted j : ℚ)*w^j)
  unfold w
  conv_rhs =>
    rw [show m = j+(m-j) by omega, pow_add, mul_pow]
  linear_combination
    (-C (MO497120DombRecurrence.twisted j : ℚ) * (X : PowerSeries ℚ)^j * delta^(m-j)) * hc

private theorem finite_low_rat (m : ℕ) :
    (X : PowerSeries ℚ)^(m+1) ∣ finite (R:=ℚ) m -
      (delta : PowerSeries ℚ)^(m+1)*(A : PowerSeries ℚ)^2 := by
  let T : PowerSeries ℚ := (trunc (m+1) B : Polynomial ℚ)
  let h : PowerSeries ℚ := PowerSeries.mk fun j => coeff (j+(m+1)) (B : PowerSeries ℚ)
  let sub := (substAlgHom (R:=ℚ) w_subst)
  have hB : (B : PowerSeries ℚ) = X^(m+1)*h+T :=
    eq_X_pow_mul_shift_add_trunc (m+1) B
  have hs := congrArg sub hB
  have he : (delta : PowerSeries ℚ) * (A : PowerSeries ℚ)^2 =
      w^(m+1)*sub h+sub T := by
    change sub B = sub (X^(m+1)*h+T) at hs
    rw [map_add, map_mul, map_pow] at hs
    have ho : sub X = w := substAlgHom_X w_subst
    have ht : sub B = (delta : PowerSeries ℚ)*(A : PowerSeries ℚ)^2 := by
      simpa only [sub, coe_substAlgHom] using exact_pullback
    rwa [ho, ht] at hs
  rw [finite_subst, ← coe_substAlgHom w_subst]
  change (X : PowerSeries ℚ)^(m+1) ∣ delta^m*(sub T)-delta^(m+1)*A^2
  rw [show (delta : PowerSeries ℚ)^(m+1)*A^2 = delta^m*(delta*A^2) by
    rw [pow_succ, mul_assoc], he]
  rw [show (delta : PowerSeries ℚ)^m*sub T-delta^m*(w^(m+1)*sub h+sub T) =
    w^(m+1)*(-delta^m*sub h) by ring]
  rw [w, mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem coeff_finite_int (m n : ℕ) (hn : n ≤ m) :
    coeff n (finite (R:=ℤ) m) =
        coeff n ((delta : PowerSeries ℤ)^(m+1)*(A : PowerSeries ℤ)^2) := by
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  apply (Int.cast_injective (α:=ℚ))
  change f _ = f _
  rw [← coeff_map f, ← coeff_map f, map_finite, map_mul, map_pow, map_pow, map_delta, map_A]
  have h := (X_pow_dvd_iff.mp (finite_low_rat m)) n (by omega)
  rwa [map_sub, sub_eq_zero] at h

/-- Exact identity in every coefficient through m, over any commutative coefficient ring. -/
theorem coeff_finite (m n : ℕ) (hn : n ≤ m) :
    coeff n (finite (R:=R) m) =
        coeff n ((delta : PowerSeries R)^(m+1)*(A : PowerSeries R)^2) := by
  let f : ℤ →+* R := Int.castRingHom R
  have h := congrArg f (coeff_finite_int m n hn)
  rwa [← coeff_map f, ← coeff_map f, map_finite, map_mul, map_pow, map_pow, map_delta, map_A] at h

end MO497120FiniteDescent

namespace MO497120DombLiftCertificate
open MO497120DombRecurrence
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

-- Generate the exact binomial Domb coefficients using the proved recurrence.
def generate : Nat → Nat → Int → Int → List Int
  | 0,_,_,_ => []
  | k+1,n,a,b => a::generate k (n+1) b
      ((2*M ((n:Int)+2)*b-64*((n:Int)+1)^3*a)/((n:Int)+2)^3)

theorem generate_spec (k n : Nat) :
    generate k n (domb n) (domb (n+1)) = (List.range' n k).map domb := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h : ((n:Int)+2)^3 ≠ 0 := by simp [Int.pow_succ,Int.mul_eq_zero]; omega
    rw [generate,← recurrence,Int.mul_ediv_cancel_left _ h, ih]
    rfl

def coeffs (p : Nat) := generate p 0 1 4
def eval (x : R) [Lean.Grind.CommRing R] : List Int → R
  | [] => 0
  | a::l => (a:R)+x*eval x l

theorem actual (p : Nat) : coeffs p = (List.range p).map domb := by
  simpa only [coeffs,seeds.1,seeds.2,List.range_eq_range'] using generate_spec p 0

-- Four coordinates in the basis 1,X,Q,XQ, with Q=X²-11X+1.
abbrev Jet := Int × Int × Int × Int
def jet : List Int → Jet
  | [] => (0,0,0,0)
  | a::l => let (u,v,w,z) := jet l; (a-v,u+11*v,v-z,w+11*z)

end MO497120DombLiftCertificate

namespace MO497120CubicExpansion

open MO497120PrimeChoose (choose)

/-- Laurent coefficients indexed by total degree and exponent of u. -/
abbrev Coeff := Int → Int → Int

def pos (f : Coeff) (d x : Int) := f d x + f (d-1) (x-1) + f (d-1) x
def neg (f : Coeff) (d x : Int) := f d x + f (d+1) (x+1) + f (d+1) x
def iter (a : Coeff → Coeff) : Nat → Coeff → Coeff
  | 0, f => f
  | k+1, f => a (iter a k f)

def delta (d x : Int) : Int := if d = 0 ∧ x = 0 then 1 else 0

/-- Multiplication by F/(uv) on Laurent coefficients. -/
def cubic (t : Int) (f : Coeff) (d x : Int) := f d x - t * pos (neg f) d x

def layer (k : Nat) := iter pos k (iter neg k delta)
def balanced (k : Nat) : Int := iter pos k (iter neg k delta) 0 0

def isum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => isum n f + f n

theorem isum_head (n : Nat) (f : Nat → Int) :
    isum (n+1) f = f 0 + isum n (fun k => f (k+1)) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => change isum (n+1) f + _ = _ + (isum n _ + _); rw [ih]; dsimp; omega

theorem isum_add (n : Nat) (f g : Nat → Int) :
    isum n (fun k => f k + g k) = isum n f + isum n g := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp only [isum, ih]; omega

private theorem choose_diag (n : Nat) : choose n (n+1) = 0 := by
  have h : ∀ n k, n < k → choose n k = 0 := by
    intro a
    induction a with
    | zero => intro b hb; cases b <;> first | omega | rfl
    | succ a ih =>
      intro b hb
      cases b with
      | zero => omega
      | succ b => change choose a b + choose a (b+1) = 0
                  rw [ih b (by omega), ih (b+1) (by omega)]
  exact h n (n+1) (by omega)

def row (n : Nat) (f : Nat → Int) := isum (n+1) (fun k => (choose n k : Int) * f k)

theorem row_succ (n : Nat) (f : Nat → Int) :
    row (n+1) f = row n f + row n (fun k => f (k+1)) := by
  unfold row
  rw [isum_head (n+1)]
  change (1 : Int) * f 0 + isum (n+1)
    (fun k => ((choose n k + choose n (k+1) : Nat) : Int) * f (k+1)) = _
  simp only [Int.natCast_add, Int.add_mul, isum_add]
  have h := isum_head n (fun k => (choose n k : Int) * f k)
  have h0 : choose n 0 = 1 := by cases n <;> rfl
  simp only [h0, Int.natCast_one, Int.one_mul] at h
  change _ + (_ + (isum n _ + (choose n (n+1) : Int) * f (n+1))) = _
  simp only [choose_diag, Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.one_mul]
  omega

theorem neg_pos (f : Coeff) : neg (pos f) = pos (neg f) := by
  funext d x
  simp [pos, neg, Int.sub_add_cancel, Int.add_sub_cancel]
  omega

theorem neg_iter_pos (k : Nat) (f : Coeff) :
    neg (iter pos k f) = iter pos k (neg f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, neg_pos, ih]

theorem layer_next (k : Nat) : pos (neg (layer k)) = layer (k+1) := by
  unfold layer
  rw [neg_iter_pos]
  rfl

private theorem apply_sum (n : Nat) (a : Nat → Int) (f : Nat → Coeff) (d x : Int) :
    pos (neg (fun j i => isum n (fun k => a k * f k j i))) d x =
      isum n (fun k => a k * pos (neg (f k)) d x) := by
  induction n with
  | zero => simp [pos, neg, isum]
  | succ n ih =>
    simp only [pos, neg, isum] at ih ⊢
    grind

private theorem sum_scale (n : Nat) (c : Int) (f : Nat → Int) :
    c * isum n f = isum n (fun k => c * f k) := by
  induction n with
  | zero => simp [isum]
  | succ n ih => simp [isum, Int.mul_add, ih]

/-- Coefficientwise expansion of every power of the normalized cubic. -/
theorem expand (n : Nat) (t : Int) : ∀ d x,
    iter (cubic t) n delta d x =
      row n (fun k => (-t)^k * layer k d x) := by
  induction n with
  | zero => intro d x; simp [iter, row, isum, layer, choose]
  | succ n ih =>
    intro d x
    change cubic t (iter (cubic t) n delta) d x = _
    have hh : iter (cubic t) n delta = fun d x => row n (fun k => (-t)^k * layer k d x) :=
      funext fun d => funext (ih d)
    rw [hh, row_succ]
    unfold cubic row
    simp only [← Int.mul_assoc]
    rw [apply_sum]
    simp only [layer_next, Int.pow_succ]
    rw [Int.sub_eq_add_neg, ← Int.neg_mul, sum_scale]
    congr 1
    apply congrArg (isum (n+1))
    funext k
    grind

theorem hasse_expansion (p : Nat) (t : Int) :
    iter (cubic t) (p-1) delta 0 0 =
      isum (p-1+1) (fun k => (choose (p-1) k : Int) * ((-t)^k * balanced k)) :=
  expand (p-1) t 0 0

theorem isum_eq_sumBelow (n : Nat) (f : Nat → Int) :
    isum n f = MO497120PrimeChoose.sumBelow n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [isum, MO497120PrimeChoose.sumBelow, ih]

theorem hasse_mod_prime (p : Nat) (hp : MO497120PrimeChoose.Prime p) (t : Int) :
    (p : Int) ∣ iter (cubic t) (p-1) delta 0 0 -
      MO497120PrimeChoose.sumBelow p (fun k => t^k * balanced k) := by
  have bound := hp.1
  have hs : p-1+1 = p := by omega
  rw [hasse_expansion, hs, isum_eq_sumBelow]
  have e : (fun k => (choose (p-1) k : Int) * ((-t)^k * balanced k)) =
      (fun k => (-1 : Int)^k * (choose (p-1) k : Int) * (t^k * balanced k)) := by
    funext k
    have h : -t = (-1 : Int) * t := by grind
    rw [h, Int.mul_pow]
    grind
  rw [e]
  exact MO497120PrimeChoose.signed_sum p p hp (Nat.le_refl p) _

end MO497120CubicExpansion

namespace CubicBinomial
open MO497120CubicExpansion

/-- Coefficients of (1+X)^n, extended by zero outside the support. -/
def row : Nat → Int → Int
  | 0, r => if r = 0 then 1 else 0
  | n+1, r => row n r + row n (r-1)

def choose (n i : Nat) : Int := row n i

theorem outside (n : Nat) (r : Int) (h : r < 0 ∨ (n : Int) < r) : row n r = 0 := by
  induction n generalizing r with
  | zero => simp [row, show r ≠ 0 by omega]
  | succ n ih =>
    rw [row, ih r (by omega), ih (r-1) (by omega)]
    decide

def sumTo : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n+1, f => sumTo n f + f (n+1)

private theorem sum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i ≤ n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => exact h _ (by omega)
  | succ n ih => rw [sumTo, sumTo, ih (fun i hi => h i (by omega)), h _ (by omega)]

private theorem sum_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

private theorem sum_head (n : Nat) (f : Nat → Int) :
    sumTo (n+1) f = f 0 + sumTo n (fun i => f (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sumTo (n+1) f + f (n+2) = f 0 + (sumTo n _ + f (n+2))
    rw [ih]; omega

def bin (n : Nat) (f : Nat → Int) := sumTo n (fun i => choose n i * f i)

private theorem bin_succ (n : Nat) (f : Nat → Int) :
    bin (n+1) f = bin n f + bin n (fun i => f (i+1)) := by
  unfold bin choose
  simp only [row, Int.add_mul, sum_add]
  rw [sum_head n (fun i => row n ((i:Int)-1) * f i), sumTo]
  simp only [Int.natCast_succ, Int.reduceNeg, Int.natCast_zero,
    show (0:Int)-1 = -1 by decide, outside n (-1) (by omega),
    outside n ((n:Int)+1) (by omega), Int.zero_mul, Int.zero_add, Int.add_zero,
    Int.add_sub_cancel]

/-- Pure active steps. The integer offset distinguishes the two horizontal directions. -/
def run : Nat → (Int → Int) → Int → Int
  | 0, f, x => f x
  | n+1, f, x => run n f x + run n f (x+1)

private theorem run_comp (i j : Nat) (f : Int → Int) (x : Int) :
    run i (run j f) x = run (i+j) f x := by
  induction i generalizing x with
  | zero => simp [run]
  | succ i ih => simp only [Nat.succ_add, run, ih]

private theorem run_bin (i k : Nat) (f : Nat → Int → Int) (x : Int) :
    run i (fun z => bin k (fun j => f j z)) x = bin k (fun j => run i (f j) x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [run]; rw [ih, ih]; simp only [bin, Int.mul_add, sum_add]

private theorem bin_add (n : Nat) (f g : Nat → Int) :
    bin n (fun i => f i + g i) = bin n f + bin n g := by
  simp only [bin, Int.mul_add, sum_add]

private theorem bin_zero (f : Nat → Int) : bin 0 f = f 0 := by
  simp [bin, sumTo, choose, row]

/-- In total degree and u-exponent coordinates, each positive active step
lowers the queried total degree by one, with two adjacent horizontal choices. -/
private theorem positive (n : Nat) (f : Coeff) (d x : Int) :
    iter pos n f d x = bin n (fun i => run i (f (d-i)) (x-i)) := by
  induction n generalizing d x with
  | zero => simp [iter, bin_zero, run]
  | succ n ih =>
    simp only [iter, pos, ih, bin_succ, run, bin_add, Int.natCast_succ]
    simp only [show ∀ a b : Int, a - (b+1) = a-1-b by omega,
      show ∀ a b : Int, a-1-b+1 = a-b by omega]
    omega

private theorem negative (n : Nat) (f : Coeff) (d x : Int) :
    iter neg n f d x = bin n (fun i => run i (f (d+i)) x) := by
  induction n generalizing d x with
  | zero => simp [iter, bin_zero, run]
  | succ n ih =>
    simp only [iter, neg, ih, bin_succ, run, bin_add, Int.natCast_succ]
    simp only [show ∀ a b : Int, a+(b+1) = a+1+b by omega]
    omega

private theorem run_delta (n : Nat) (d x : Int) :
    run n (delta d) x = if d = 0 then row n (-x) else 0 := by
  induction n generalizing x with
  | zero =>
    simp only [run, delta, row]
    split <;> split <;> simp_all
  | succ n ih =>
    simp only [run, ih, row, show -(x+1) = -x-1 by omega]
    split <;> simp_all

private theorem pick (n i : Nat) (f : Nat → Int) (hi : i ≤ n) :
    sumTo n (fun j => if j = i then f j else 0) = f i := by
  induction n with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    rw [sumTo]
    by_cases h : i = n+1
    · subst i
      have hz : sumTo n (fun j => if j = n+1 then f j else 0) =
          sumTo n (fun _ => 0) :=
        sum_congr (fun j hj => by simp [show j ≠ n+1 by omega])
      have zeros (m : Nat) : sumTo m (fun _ => 0) = 0 := by
        induction m with
        | zero => rfl
        | succ m hm => simp [sumTo, hm]
      rw [hz, zeros]; simp
    · rw [ih (by omega)]; simp [Ne.symm h]

/-- Matching total degrees forces the same number of active steps on each side.
Their horizontal choices then form one row of length 2*i. -/
private theorem pure_term (k i : Nat) (hi : i ≤ k) :
    run i (iter neg k delta (0-i)) (0-i) = choose k i * choose (2*i) i := by
  have hn : iter neg k delta (0-i) = fun z => bin k (fun j => run j (delta (0-i+j)) z) :=
    funext (negative k delta (0-i))
  rw [hn]
  rw [run_bin]
  simp only [run_comp, run_delta]
  unfold bin
  have h : sumTo k (fun j => choose k j *
        (if (0:Int)-↑i+↑j = 0 then row (i+j) (-(0-↑i)) else 0)) =
      sumTo k (fun j => if j=i then choose k j * choose (2*j) j else 0) := by
    apply sum_congr
    intro j _
    by_cases hj : j=i
    · subst j
      simp [choose, show i+i=2*i by omega, show -(i:Int)+(i:Int) = 0 by omega]
    · simp [hj, show -(i:Int)+(j:Int) ≠ 0 by omega]
  exact h.trans (pick k i _ hi)

theorem balanced_eq (k : Nat) :
    balanced k = sumTo k (fun i => choose k i ^ 2 * choose (2*i) i) := by
  unfold balanced
  rw [positive]
  unfold bin
  apply sum_congr
  intro i hi
  dsimp only
  rw [pure_term k i hi]
  grind

end CubicBinomial

namespace MO497120CubicChooseBridge

theorem choose_eq (n k : Nat) :
    CubicBinomial.choose n k = (MO497120PrimeChoose.choose n k : Int) := by
  unfold CubicBinomial.choose
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [CubicBinomial.row, MO497120PrimeChoose.choose]; omega
  | succ n ih =>
    cases k with
    | zero =>
      change CubicBinomial.row n 0 + CubicBinomial.row n (-1) = 1
      rw [CubicBinomial.outside n (-1) (Or.inl (by decide)), Int.add_zero]
      exact (ih 0).trans (by cases n <;> rfl)
    | succ k =>
      change CubicBinomial.row n (↑(k+1)) + CubicBinomial.row n ((↑(k+1):Int)-1)
        = ((MO497120PrimeChoose.choose n k + MO497120PrimeChoose.choose n (k+1) : Nat) : Int)
      rw [show ((↑(k+1):Int)-1) = (↑k:Int) by omega, ih, ih, Int.natCast_add, Int.add_comm]

theorem sumTo_eq (n : Nat) (f : Nat → Int) :
    CubicBinomial.sumTo n f = MO497120PrimeChoose.sumBelow (n+1) f := by
  induction n with
  | zero => simp [CubicBinomial.sumTo, MO497120PrimeChoose.sumBelow]
  | succ n ih => simp only [CubicBinomial.sumTo, MO497120PrimeChoose.sumBelow, ih]

theorem balanced_prime_choose (k : Nat) :
    MO497120CubicExpansion.balanced k = MO497120PrimeChoose.sumBelow (k+1)
     (fun i => (MO497120PrimeChoose.choose k i : Int)^2 * (MO497120PrimeChoose.choose (2*i) i : Int)) := by
  simp only [CubicBinomial.balanced_eq, choose_eq, sumTo_eq]

end MO497120CubicChooseBridge

namespace MO497120H2Adapter

open OMA.S_mo_497120
open MO497120DombLiftCertificate

private theorem choose_eq (n k : ℕ) : MO497120PrimeChoose.choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [MO497120PrimeChoose.choose]
  | succ n ih => cases k <;> simp [MO497120PrimeChoose.choose, Nat.choose_succ_succ, ih]

private theorem sumBelow_eq (n : ℕ) (f : ℕ → ℤ) :
    MO497120PrimeChoose.sumBelow n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [MO497120PrimeChoose.sumBelow]
  | succ n ih => rw [MO497120PrimeChoose.sumBelow, ih, Finset.sum_range_succ]

theorem domb_eq_D (n : ℕ) : MO497120DombRecurrence.domb n = D n := by
  unfold MO497120DombRecurrence.domb D
  rw [sumBelow_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp [MO497120DombTelescoper.T, MO497120BinomialODE.term, MO497120BinomialODE.C,
    choose_eq]

private def weighted (k : ℕ) : List ℤ → ℤ
  | [] => 0
  | a :: rest => a*v k + weighted (k+1) rest

private theorem weighted_jet (l : List ℤ) (k : ℕ) :
    weighted k l = (jet l).1*v k + (jet l).2.1*v (k+1) := by
  induction l generalizing k with
  | nil => simp [weighted,jet]
  | cons a rest ih =>
    rcases h : jet rest with ⟨b,c,d,e⟩
    simp only [weighted,ih,h,jet]
    rw [show v (k+1+1) = 11*v (k+1)-v k from rfl]
    ring

private theorem weighted_range (n k : ℕ) (f : ℕ → ℤ) :
    weighted k ((List.range n).map f) = ∑ i ∈ Finset.range n, f i*v (k+i) := by
  induction n generalizing k f with
  | zero => simp [weighted]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, weighted, ih,
      Finset.sum_range_succ']
    simp only [Function.comp_apply,Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 2
    omega

/-- Trace on the quadratic quotient, in the exact upstream integer sum.
Only the linear combination of the two remainder coordinates is required. -/
theorem upstream_trace (p : ℕ) :
    (∑ k ∈ Finset.range p, D k * v k) =
      2*(jet (coeffs p)).1 + 11*(jet (coeffs p)).2.1 := by
  rw [actual]
  rw [show MO497120DombRecurrence.domb = D from funext domb_eq_D]
  have lhs := weighted_range p 0 D
  have rhs := weighted_jet ((List.range p).map D) 0
  simp only [Nat.zero_add, v] at lhs rhs
  rw [← lhs,rhs]
  ring

set_option maxHeartbeats 4000000 in
/-- Exact upstream divisibility throughout the finite exceptional range. -/
theorem small_primes (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p) (h37 : p ≤ 37)
    (hj : jacobiSym p 3 = -jacobiSym p 13) :
    (p : ℤ)^2 ∣ ∑ k ∈ Finset.range p, D k * v k := by
  rw [upstream_trace]
  interval_cases p <;> (try norm_num at pp) <;> decide +kernel

end MO497120H2Adapter

namespace MO497120QuotientHasse
open MO497120BinomialODE (C down nextK)

-- After factoring out choose(m,k) * a^(m-2k) * b^k, these are the
-- two coefficients of the central term before and after the 2-isogeny.
def before (m k : Nat) : Int := C (m-k) k
def after (m k : Nat) : Int := (-1)^m * (-4)^k * C (2*m-2*k) m

private theorem stepBefore (m k : Nat) (bound : 2*(k+1) ≤ m) :
    ((k:Int)+1)*(m-k:Int)*before m (k+1) =
      (m-2*k:Int)*(m-2*k-1:Int)*before m k := by
  let j := m-(k+1)
  have hj : (j:Int)=(m:Int)-k-1 := by dsimp [j]; omega
  have h := nextK j k
  have d := down j k
  have ne : m-k=j+1 := by dsimp [j]; omega
  unfold before
  rw [ne]
  change _ * _ * C j (k+1) = _
  calc
    _ = (m-k:Int)*(((k:Int)+1)*C j (k+1)) := by grind
    _ = (j-k:Int)*(((j:Int)+1)*C j k) := by rw [h]; grind
    _ = _ := by rw [← d]; grind

private theorem stepAfter (m k : Nat) (bound : 2*(k+1) ≤ m) :
    (2*m-2*k:Int)*(2*m-2*k-1:Int)*after m (k+1) =
      -4*(m-2*k:Int)*(m-2*k-1:Int)*after m k := by
  let j := 2*m-2*(k+1)
  have hj : (j:Int)=2*(m:Int)-2*k-2 := by dsimp [j]; omega
  have ne : 2*m-2*k=(j+1)+1 := by dsimp [j]; omega
  unfold after
  rw [ne,Int.pow_succ]
  change _ * _ * (_ * _ * C j m) = _
  have one := down j m
  have two := down (j+1) m
  simp only [Int.natCast_succ] at two
  rw [show (j:Int)+1+1=j+2 by omega] at two
  calc
    _ = ((-1:Int)^m*((-4:Int)^k*(-4)))*((j:Int)+2)*(((j:Int)+1)*C j m) := by grind
    _ = ((-1:Int)^m*((-4:Int)^k*(-4)))*((j:Int)+1-m)*(((j:Int)+2)*C (j+1) m) := by rw [←one]; grind
    _ = _ := by rw [←two]; grind

private theorem bezout (a b : Nat) : ∃ x y : Int, x*a+y*b = Nat.gcd a b := by
  induction a,b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 m n h ih =>
    obtain ⟨u,v,e⟩ := ih
    have t := congrArg Int.ofNat (Nat.div_add_mod n m)
    change ((m*(n/m)+n%m:Nat):Int)=(n:Int) at t
    simp only [Int.natCast_add,Int.natCast_mul] at t
    refine ⟨v-u*(n/m:Nat),u,?_⟩
    rw [Nat.gcd_rec]; grind

private theorem cancel {p n : Nat} (pr : MO497120PrimeChoose.Prime p)
    (hn : 0 < n) (small : n < p) (d : Int) (h : (p:Int) ∣ n*d) : (p:Int) ∣ d := by
  have cop : Nat.gcd p n = 1 := by
    rcases pr.2 _ (Nat.gcd_dvd_left p n) with h | h
    · exact h
    · have e := Nat.gcd_dvd_right p n
      rw [h] at e
      have := Nat.le_of_dvd hn e
      omega
  obtain ⟨x,y,e⟩ := bezout p n
  rw [cop] at e
  obtain ⟨z,hz⟩ := h
  exact ⟨x*d+y*z, by grind⟩

theorem centralFactors (m k : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (bound : 2*k ≤ m) : ((2*m+1:Nat):Int) ∣ after m k-before m k := by
  induction k with
  | zero =>
    have h := MO497120PrimeChoose.signed_choose_sub_one (2*m+1) m pr (by omega)
    simp [after,before,C, MO497120PrimeChoose.choose] at * 
    exact h
  | succ k ih =>
    let p := 2*m+1
    have hp : (p:Int)=2*(m:Int)+1 := by simp [p]
    have a := stepAfter m k bound
    have b := stepBefore m k bound
    obtain ⟨z,hz⟩ := ih (by omega)
    change after m k-before m k = (p:Int)*z at hz
    let diff := after m (k+1)-before m (k+1)
    have eq : 4*((k:Int)+1)*(m-k:Int)*diff =
        (p:Int)*(2*(m-k:Int)*after m (k+1)+4*(m-2*k:Int)*(m-2*k-1:Int)*z) := by
      dsimp [diff]
      calc
        _ = (p:Int)*(2*(m-k:Int)*after m (k+1)) -
          ((2*m-2*k:Int)*(2*m-2*k-1:Int)*after m (k+1)) -
          4*(((k:Int)+1)*(m-k:Int)*before m (k+1)) := by rw [hp]; grind only
        _ = (p:Int)*(2*(m-k:Int)*after m (k+1)) +
          4*(m-2*k:Int)*(m-2*k-1:Int)*(after m k-before m k) := by rw [a,b]; grind only
        _ = _ := by rw [hz]; grind only
    have pbig : 4 < p := by dsimp [p]; omega
    apply cancel pr (n:=k+1) (by omega) (by dsimp [p] at *; omega)
    apply cancel pr (n:=m-k) (by omega) (by dsimp [p] at *; omega)
    apply cancel pr (n:=4) (by decide) pbig
    refine ⟨2*(m-k:Int)*after m (k+1)+4*(m-2*k:Int)*(m-2*k-1:Int)*z, ?_⟩
    have mk : ((m-k:Nat):Int)=(m-k:Int) := by omega
    simp only [Int.natCast_succ, mk]
    change (4:Int)*(_*(_*diff))=_
    grind

variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def partialSum (g : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => partialSum g n + g n

-- Binomial expansion of the ordinary coefficient [X^m] of the source
-- and target quadratics to the mth power.
def expanded (f : Nat → Nat → Int) (m : Nat) (a b : R) :=
  partialSum (fun k => (C m k : R) * (f m k : R) * a^(m-2*k) * b^k) (m/2+1)

theorem quotientHasse (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (a b : R) :
    expanded after m a b = expanded before m a b := by
  unfold expanded
  have pref (n : Nat) (bound : n ≤ m/2+1) :
       partialSum (fun k => (C m k : R) * (after m k : R) * a^(m-2*k) * b^k) n =
       partialSum (fun k => (C m k : R) * (before m k : R) * a^(m-2*k) * b^k) n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      obtain ⟨w, hw⟩ := centralFactors m k pr (by omega)
      have he := congrArg (fun z : Int => (z : R)) hw
      change ((after m k - before m k : Int):R) = ((((2*m+1:Nat):Int)*w:Int):R) at he
      rw [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_mul, hp] at he
      have e : (after m k:R) = (before m k:R) := by grind
      simp only [partialSum, ih (by omega),e]
  exact pref _ (by omega)

end MO497120QuotientHasse

namespace MO497120OrdinaryQuotient
open MO497120QuotientHasse (partialSum expanded before after)
open MO497120BinomialODE (C)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
def row (n : Nat) (f : Nat → R) := partialSum (fun k => (C n k:R)*f k) (n+1)

theorem addSum (n : Nat) (f g : Nat → R) :
    partialSum (fun k => f k + g k) n = partialSum f n + partialSum g n := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih => simp only [partialSum,ih]; grind

theorem congrSum (n : Nat) (f g : Nat → R) (h : ∀ k, k < n → f k=g k) :
    partialSum f n=partialSum g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialSum,partialSum,ih (fun k hk => h k (by omega)),h n (by omega)]

theorem splitHead (n : Nat) (f : Nat → R) :
    partialSum f (n+1) = f 0 + partialSum (fun k => f (k+1)) n := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih => change partialSum f (n+1)+f (n+1)=_; rw [ih,partialSum]; grind

theorem outside (n k : Nat) (h : n < k) : C n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | omega | rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [MO497120BinomialODE.pascal,ih k (by omega),ih (k+1) (by omega)]; decide

theorem c0 (n : Nat) : C n 0=1 := by cases n <;> rfl
theorem diag (n : Nat) : C n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [MO497120BinomialODE.pascal,ih,outside n (n+1) (by omega)]; decide

theorem row_succ (n : Nat) (f : Nat → R) :
    row (n+1) f = row n f + row n (fun k => f (k+1)) := by
  unfold row
  rw [splitHead (n+1)]
  simp only [MO497120BinomialODE.pascal, Lean.Grind.Ring.intCast_add, c0,
    Lean.Grind.Ring.intCast_one, Lean.Grind.Semiring.one_mul,
    Lean.Grind.Semiring.right_distrib, addSum]
  have h := splitHead n (fun k => (C n k:R)*f k)
  simp only [c0,Lean.Grind.Ring.intCast_one, Lean.Grind.Semiring.one_mul] at h
  rw [h]
  simp only [partialSum,outside n (n+1) (by omega),Lean.Grind.Ring.intCast_zero,
    Lean.Grind.Semiring.zero_mul, Lean.Grind.AddCommMonoid.add_zero]
  grind

theorem scale (n : Nat) (c : R) (f : Nat → R) :
    partialSum (fun k => c*f k) n = c*partialSum f n := by
  induction n with
  | zero => simp [partialSum]; grind
  | succ n ih => simp [partialSum,ih]; grind

theorem row_eq (n : Nat) (f g : Nat → R) (h : ∀ k, k ≤ n → f k=g k) :
    row n f = row n g :=
  congrSum (n+1) _ _ (fun k hk => by rw [h k (by omega)])

theorem row_linear (n : Nat) (s t:R) (f g : Nat → R) :
    row n (fun k => s*f k+t*g k) = s*row n f+t*row n g := by
  unfold row
  have e := congrSum (n+1) (fun k => (C n k:R)*(s*f k+t*g k))
    (fun k => s*((C n k:R)*f k)+t*((C n k:R)*g k)) (fun k _ => by grind)
  rw [e,addSum,scale,scale]

-- Coefficients are tested by f; i records the current power of X.
def lin (a : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => a*lin a f n i + lin a f n (i+1)

def poly (a b : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => b*poly a b f n i + a*poly a b f n (i+1) + poly a b f n (i+2)

def weight (m : Nat) (i : Nat) : R := if i=m then 1 else 0
def central (m : Nat) (a b : R) := poly a b (weight m) m 0

theorem lin_sum (n : Nat) (a : R) (f : Nat → R) (i : Nat) :
    lin a f n i = row n (fun j => a^(n-j)*f (i+j)) := by
  induction n generalizing i with
  | zero =>
    simp [lin,row,partialSum,c0,Lean.Grind.Ring.intCast_one]; grind
  | succ n ih =>
    rw [lin, ih, ih, row_succ]
    have h := row_eq n (fun j => a^(n+1-j)*f (i+j)) (fun j => a*(a^(n-j)*f (i+j)) + 0*(a^(n-j)*f (i+j))) (by
      intro j hj; rw [show n+1-j=n-j+1 by omega,Lean.Grind.Semiring.pow_succ];grind)
    rw [h,row_linear]
    have g := row_eq n (fun j => a^(n+1-(j+1))*f (i+(j+1))) (fun j => a^(n-j)*f ((i+1)+j)) (by intro j _; rw [Nat.succ_sub_succ_eq_sub, show i+(j+1)=i+1+j by omega]); rw [g]
    grind

theorem atom (n j : Nat) (w : Nat → R) :
    partialSum (fun k => if k=j then w k else 0) n = if j < n then w j else 0 := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [partialSum,ih]; split <;> split <;> split <;> (try omega) <;> grind

theorem lin_pick (n m i : Nat) (a : R) (hi : i ≤ m) :
    lin a (weight m) n i = (C n (m-i) : R)*a^(n-(m-i)) := by
  rw [lin_sum]; unfold row
  have h := congrSum (n+1) (fun k => (C n k:R)*(a^(n-k)*weight (R:=R) m (i+k)))
    (fun k => if k=m-i then (C n k:R)*a^(n-k) else 0) (by
      intro k _; unfold weight; split <;> split <;> (try omega) <;> grind)
  rw [h,atom]; split
  · rfl
  · next hh => rw [outside n (m-i) (by omega),Lean.Grind.Ring.intCast_zero]; grind

theorem row_zero (n : Nat) (f : Nat → R) : row 0 f = f 0 := by
  simp [row,partialSum,c0,Lean.Grind.Ring.intCast_one];grind

theorem spread (a b s : R) (f : Nat → R) (base : Nat → Nat → R)
    (zero : ∀ i, base 0 i=f i)
    (step : ∀ n i, base (n+1) i=s*base n i+a*base n (i+1)+base n (i+2))
    (n i : Nat) :
    poly a (s+b) f n i = row n (fun k => b^k * base (n-k) i) := by
  induction n generalizing i with
  | zero => rw [row_zero 0];simp [poly,zero];grind
  | succ n ih =>
    rw [poly,ih,ih,ih,row_succ]
    have h := row_eq n (fun k => b^k * base (n+1-k) i)
      (fun k => s*(b^k*base (n-k) i)+1*(a*(b^k*base (n-k) (i+1))+1*(b^k*base (n-k) (i+2)))) (by
        intro k hk; rw [show n+1-k=n-k+1 by omega,step];grind)
    rw [h,row_linear,row_linear]
    have g := row_eq n (fun k => b^(k+1)*base (n+1-(k+1)) i)
      (fun k => b*(b^k*base (n-k) i)+0*(b^k*base (n-k) i)) (by
        intro k _;rw [Lean.Grind.Semiring.pow_succ]; simp;grind)
    rw [g,row_linear];grind

theorem trim (n j : Nat) (f : Nat → R) (hjn : j ≤ n) (hz : ∀ i, j ≤ i → i < n → f i=0) :
    partialSum f n = partialSum f j := by
  induction n with
  | zero => rw [show j=0 by omega]
  | succ n ih =>
    by_cases e:j=n+1
    · rw [e]
    · rw [partialSum, hz n (by omega) (by omega),ih (by omega) (by intro i h₁ h₂;exact hz i h₁ (by omega))];grind

theorem source (m : Nat) (a b : R) : central m a b = expanded before m a b := by
  let f := weight (R:=R) m
  have e := spread a b 0 f (fun n i => lin a f n (i+n))
    (by intro i; simp [lin])
    (by intro n i; rw [lin]; rw [show i+(n+1)=(i+1)+n by omega,
                                    show (i+1+n)+1=(i+2)+n by omega];grind) m 0
  rw [show (0:R)+b=b by grind] at e
  rw [central,e]; unfold row expanded
  rw [trim (m+1) (m/2+1) _ (by omega) (by
    intro k hk hm
    simp only [Nat.zero_add]; dsimp [f]; rw [lin_pick _ _ _ _ (by omega),
      show m-(m-k)=k by omega, outside (m-k) k (by omega),Lean.Grind.Ring.intCast_zero]; grind)]
  apply congrSum
  intro k hk
  simp only [Nat.zero_add]; dsimp [f]
  rw [lin_pick _ _ _ _ (by omega),show m-(m-k)=k by omega,show m-k-k=m-2*k by omega]
  unfold before;grind

private theorem neg_even (a : R) (n : Nat) : (-1:R)^(2*n)=1 := by
  induction n with
  | zero => simp [Lean.Grind.Semiring.pow_zero]
  | succ n ih => rw [show 2*(n+1)=2*n+1+1 by omega, Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ,ih];grind

private theorem minus_power (a : R) (n : Nat) : (-a)^n=(-1:R)^n*a^n := by
  induction n with
  | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih => simp only [Lean.Grind.Semiring.pow_succ,ih];grind

theorem target (m : Nat) (a b : R) :
    central m (-2*a) (a^2-4*b) = expanded after m a b := by
  let f := weight (R:=R) m
  have e := spread (-2*a) (-4*b) (a^2) f (fun n i => lin (-a) f (2*n) i)
    (by intro i; simp [lin])
    (by intro n i; rw [show 2*(n+1)=2*n+1+1 by omega];simp only [lin];grind) m 0
  rw [show a^2+-4*b=a^2-4*b by grind] at e
  rw [central,e]; unfold row expanded
  rw [trim (m+1) (m/2+1) _ (by omega) (by
    intro k hk hm
    dsimp [f];rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero,outside (2*(m-k)) m (by omega),Lean.Grind.Ring.intCast_zero]; grind)]
  apply congrSum
  intro k hk
  dsimp [f];rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero,show 2*(m-k)-m=m-2*k by omega,
    show 2*(m-k)=2*m-2*k by omega,minus_power]
  have e1 : (-1:R)^m=(-1:R)^(m-2*k) := by
    calc
      _ = (-1:R)^((m-2*k)+2*k) := by congr 1; omega
      _ = _ := by rw [Lean.Grind.Semiring.pow_add,neg_even a];grind
  unfold after
  simp only [Lean.Grind.Ring.intCast_mul, Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,
    Lean.Grind.Ring.intCast_one]
  rw [e1,Lean.Grind.CommSemiring.mul_pow];grind

theorem ordinary_quotient (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (a b : R) :
    central m (-2*a) (a^2-4*b) = central m a b := by
  rw [target,source,MO497120QuotientHasse.quotientHasse m pr hp]

end MO497120OrdinaryQuotient

namespace MO497120HasseTranslation
open MO497120PrimeChoose (choose Prime choose_weight)

theorem translated_tail (p k : Nat) (hp : MO497120PrimeChoose.Prime p) (lo : p ≤ k) (hi : k+1 < 2*p) :
    p ∣ choose k (p-1) := by
  have hd := Nat.gcd_dvd_left p (k+1)
  have he := Nat.gcd_dvd_right p (k+1)
  have hc : p.Coprime (k+1) := by
    rcases hp.2 _ hd with h | h
    · exact h
    · rw [h] at he
      obtain ⟨u, hu⟩ := he
      have hp2 := hp.1
      cases u with
      | zero => simp_all
      | succ u => cases u with
        | zero => simp_all; omega
        | succ u => simp [Nat.mul_succ] at hu; omega
  apply hc.dvd_of_dvd_mul_left
  have h := choose_weight k (p-1)
  have e : p-1+1=p := by omega
  rw [e] at h
  exact ⟨_,h.symm⟩

variable {R : Type} [Lean.Grind.CommRing R]
def scalar : Nat → R
  | 0 => 0
  | n+1 => scalar n + 1

theorem scalar_add (a b : Nat) : scalar (R:=R) (a+b) = scalar a + scalar b := by
  induction b with
  | zero => simp [scalar]; grind
  | succ b ih => change scalar (a+b)+1 = scalar a+(scalar b+1); rw [ih]; grind

theorem scalar_mul (a b : Nat) : scalar (R:=R) (a*b) = scalar a * scalar b := by
  induction b with
  | zero => simp [scalar]; grind
  | succ b ih => rw [Nat.mul_succ,scalar_add,ih]; change _ = scalar a*(scalar b+1); grind

-- Contribution of the higher monomials after X ↦ X+r. The unshifted
-- coefficient at degree p−1 is unchanged by its own monomial.
def tail (p : Nat) (r : R) (a : Nat → R) : Nat → R
  | 0 => 0
  | n+1 => tail p r a n + a (p+n) * (scalar (R:=R) (choose (p+n) (p-1))) * r^(n+1)

theorem tail_zero (p : Nat) (hp : MO497120PrimeChoose.Prime p) (char : scalar (R:=R) p=0) (r : R) (a : Nat → R)
    (n : Nat) (bound : p+n < 2*p) : tail p r a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u, hu⟩ := translated_tail p (p+n) hp (by omega) (by omega)
    have hz : (scalar (R:=R) (choose (p+n) (p-1))) = 0 := by rw [hu,scalar_mul,char]; grind
    rw [tail,ih (by omega),hz]; grind

end MO497120HasseTranslation

namespace MO497120IntegralLoop
-- Integral basis coordinates 1,J,J²,J³, with H_{-39}(J)=0.
structure K where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq
def k (x : Int) : K := ⟨x,0,0,0⟩
def add (x y : K) : K := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def sm (s : Int) (x : K) : K := ⟨s*x.a,s*x.b,s*x.c,s*x.d⟩
def timesJ (x : K) : K :=
  ⟨-20919104368024767633*x.d,x.a-109873509788637459*x.d,
    x.b+429878960946*x.d,x.c-331531596*x.d⟩
def mul (x y : K) : K :=
  add (sm x.a y) (timesJ (add (sm x.b y) (timesJ (add (sm x.c y) (timesJ (sm x.d y))))))
structure L where
  u : K
  v : K
deriving DecidableEq
def liftK (x : K) : L := ⟨x,k 0⟩
def plus (x y : L) : L := ⟨add x.u y.u,add x.v y.v⟩
def sc (s : Int) (x : L) : L := ⟨sm s x.u,sm s x.v⟩
def D : Int := 8798138791654725594473421393
def a : K := ⟨-1780402206175318760577125989164272394934072643872476875508506737532297902117306799199422295493473096013485197571,21032314807465222249224861033859894406940997826468292463835714437245262210427144507845316322489135767819136,48758008998684369150583435463649588935307464974112871246102862369226396553752877669038717114987634180864,147068199390672320923562529912225622710878575132655054748290890870524968867844119552334102966336⟩
def b : K := ⟨-91877354602323975244817065872649944070594087349038760837476633431013139975692065220708939329660799859368537507741424201023928424802294338412616445900378581630371979586,1085369046932592923689396980060009332950906881886700017882468078165563303414425692324401173001344306991940917150670818660939860850155178534625708753728526999301376,2516148804431608884450235433238928241602846365091239965692519504228489848801744945469114788482176103191968089746564798768189522120992626487274058508491332698624,7589429545343709956740986415105976621532158152196006594174284284702824771852331035866291342954640973563092227032250908111395529340491354308847874696576⟩
def h0 : K := ⟨20244769939575794039849362734659879234710768101818018478,-1138889763925944305379973552900569671649373666412880,471224542144692627785409049327117422832339509504,1421361155675356952153643299816403095664⟩
def h1 : K := ⟨6596075069726556532914545463,9617412716577664005672,49760379247808654208,150091743816⟩
def r0 : L := ⟨⟨0,0,0,0⟩,⟨8798138791654725594473421393,0,0,0⟩⟩
def r1 : L := ⟨⟨38271652857744178283984249356534126869857185880248214466,4299674552011788882566672481332157646277145594448464,410772479524151601142842006145522788473221813104,1238970810440469398602071493130935077360⟩,⟨45374898921374293900905579219,-525441688314490615007592,172444912668572216904,520149007336⟩⟩
def r2 : L := ⟨⟨-69120589814862968752662267710089219704691982383756882470,23401973625669238270051074847131740906403480755469936,274693495298925843579812841565472688106027485888,828340029471745663816558902591423555072⟩,⟨-90919113931390301120137979853,-830822533902507883649976,-257976698955964275168,-778125807872⟩⟩
def r3 : L := ⟨⟨-140214784009447153319218808198573550629846929575637140822,-54772639638782901708340392025107007754036663308897968,-886384425491072565797558229528145729505473573632,-2673108466310271300143704490088415121904⟩,⟨-88144375576621219127743310469,1808403577482566920023000,-228599450887899208320,-689540569480⟩⟩
def s : L := ⟨⟨-62499392179638847826327131581092362182582473991945991890,6364234266406621701049154601723115773262003300815600,-804499878643118131438903779271130428850580635904,-2426669453104671423178533811221293954256⟩,⟨-78127339154611549623504643071,-696324235499732884746744,-237807401058374491008,-717290789656⟩⟩
def prod (x y : L) : L :=
  let vv := mul x.v y.v
  ⟨add (mul x.u y.u) (sm (-1) (mul h0 vv)),
   add (add (mul x.u y.v) (mul x.v y.u)) (sm (-1) (mul h1 vv))⟩
def sq (x : L) := prod x x
def cube (x : L) := prod (sq x) x
abbrev Model := L × L
def start : Model := (liftK a,liftK b)
def step (m : Model) (r : L) : Model :=
  (plus (sc (-4) m.1) (sc (-15) (sq r)),
   plus (sc (-22) (cube r)) (sc (-8) (prod m.1 r)))
def onKernel (m : Model) (r : L) :=
  plus (cube r) (plus (prod m.1 r) m.2) = liftK (k 0)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def J : K := ⟨0,1,0,0⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem canon : mul a (add (k 1728) (sm (-1) J)) = sm (3*D^4) J ∧
    mul b (add (k 1728) (sm (-1) J)) = sm (2*D^6) J := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem chain : onKernel start r0 ∧ onKernel (step start r0) r1 ∧
    onKernel (step (step start r0) r1) r2 ∧
    onKernel (step (step (step start r0) r1) r2) r3 := by unfold onKernel; decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def endpoint := step (step (step (step start r0) r1) r2) r3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem closure : sc (D^8) endpoint.1 = prod (sq (sq s)) start.1 ∧
    sc (D^12) endpoint.2 = prod (sq (cube s)) start.2 ∧
    plus (sq s) (liftK (k (16*D^4))) = sc (5*D^2) s := by decide +kernel

variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def ek (j : R) (v : K) : R := v.a + j*(v.b+j*(v.c+j*v.d))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def el (j z : R) (v : L) := ek j v.u + z*ek j v.v
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def H (j : R) := j^4+331531596*j^3-429878960946*j^2+109873509788637459*j+20919104368024767633
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_k (j : R) (n : Int) : ek j (k n) = n := by simp only [ek,k,Lean.Grind.Ring.intCast_zero]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_add (j : R) (v w : K) : ek j (add v w)=ek j v+ek j w := by simp only [ek,add,Lean.Grind.Ring.intCast_add]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_sm (j : R) (n : Int) (v : K) : ek j (sm n v)=n*ek j v := by simp only [ek,sm,Lean.Grind.Ring.intCast_mul]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_times (j : R) (h : H j = 0) (v : K) : ek j (timesJ v)=j*ek j v := by
  unfold H at h
  simp only [ek,timesJ,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_neg]
  grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem ek_mul (j : R) (h : H j = 0) (v w : K) : ek j (mul v w)=ek j v*ek j w := by
  simp only [mul,ek_add,ek_sm,ek_times j h]
  unfold ek; grind only
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_plus (j z : R) (v w : L) : el j z (plus v w)=el j z v+el j z w := by
  simp only [el,plus,ek_add]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_sc (j z : R) (n : Int) (v : L) : el j z (sc n v)=n*el j z v := by
  simp only [el,sc,ek_sm]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_k (j z : R) (n : Int) : el j z (liftK (k n))=n := by
  simp only [el,liftK,ek_k]; grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem el_prod (j z : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0) (v w : L) :
    el j z (prod v w)=el j z v*el j z w := by
  simp only [el,prod,ek_add,ek_sm,ek_mul j hj]
  grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def advance (m : R × R) (r : R) : R × R :=
  (-4*m.1-15*r^2, -22*r^3-8*m.1*r)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def evModel (j z : R) (m : Model) := (el j z m.1, el j z m.2)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem step_eval (j z : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0)
    (m : Model) (r : L) : evModel j z (step m r)=advance (evModel j z m) (el j z r) := by
  simp only [evModel,advance,step,el_plus,el_sc,cube,sq,el_prod j z hj hz]
  congr 1 <;> grind
set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem kernel_eval (j z : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0)
    (m : Model) (r : L) (ok : onKernel m r) :
    (el j z r)^3 + (el j z m.1)*(el j z r) + el j z m.2=0 := by
  have e := congrArg (el j z) ok
  unfold onKernel at ok
  change el j z (plus (cube r) (plus (prod m.1 r) m.2)) = el j z (liftK (k 0)) at e
  simp only [el_plus,el_k,cube,sq,el_prod j z hj hz] at e
  grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem specializes (j z u : R) (hj : H j=0) (hz : z^2+ek j h1*z+ek j h0=0)
    (unit : (D:R)*u=1) :
    let a := evModel j z start
    let s := el j z MO497120IntegralLoop.s*u^2
    let q := fun (r : L) => el j z r
    let b := advance a (q r0)
    let c := advance b (q r1)
    let d := advance c (q r2)
    (q r0)^3+a.1*q r0+a.2=0 ∧ (q r1)^3+b.1*q r1+b.2=0 ∧
    (q r2)^3+c.1*q r2+c.2=0 ∧ (q r3)^3+d.1*q r3+d.2=0 ∧
    advance d (q r3) = (s^4*a.1,s^6*a.2) ∧ s^2-5*s+16=0 := by
  dsimp only
  simp only [← step_eval j z hj hz]
  refine ⟨kernel_eval _ _ hj hz _ _ chain.1,kernel_eval _ _ hj hz _ _ chain.2.1,
    kernel_eval _ _ hj hz _ _ chain.2.2.1,kernel_eval _ _ hj hz _ _ chain.2.2.2,?_,?_⟩
  · have A := congrArg (el j z) closure.1
    have B := congrArg (el j z) closure.2.1
    simp only [el_sc,el_prod j z hj hz,sq,cube,Lean.Grind.Ring.intCast_pow] at A B
    change evModel j z endpoint = _
    unfold evModel
    congr 1 <;> grind
  · have e := congrArg (el j z) closure.2.2
    simp only [el_sc,el_prod j z hj hz,sq,el_plus,el_k,Lean.Grind.Ring.intCast_pow,
      Lean.Grind.Ring.intCast_mul] at e
    grind

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem canonical_start (j z : R) (hj : H j=0) :
    (evModel j z start).1*(1728-j)=3*(D:R)^4*j ∧
    (evModel j z start).2*(1728-j)=2*(D:R)^6*j := by
  have A := congrArg (ek j) canon.1
  have B := congrArg (ek j) canon.2
  have v : ek j J=j := by simp only [ek,J,Lean.Grind.Ring.intCast_zero,Lean.Grind.Ring.intCast_one]; grind
  simp only [ek_mul j hj,ek_add,ek_sm,ek_k,v,Lean.Grind.Ring.intCast_pow,
    Lean.Grind.Ring.intCast_mul] at A B
  simp only [evModel,start,el,liftK,ek_k]
  constructor <;> grind

end MO497120IntegralLoop

namespace MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]

-- Coefficient k of (1+a*z²+b*z³)^n. For the short cubic raised to n
-- this indexes the deficit from its leading degree 3n.
def atDegree (a b : R) : Nat → Nat → R
  | 0,k => if k=0 then 1 else 0
  | n+1,0 => atDegree a b n 0
  | n+1,1 => atDegree a b n 1
  | n+1,2 => atDegree a b n 2 + a*atDegree a b n 0
  | n+1,k+3 => atDegree a b n (k+3) + a*atDegree a b n (k+1) + b*atDegree a b n k

theorem scaled (a b s : R) (n k : Nat) :
    atDegree (s^4*a) (s^6*b) n k = (s^2)^k * atDegree a b n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [atDegree,Lean.Grind.Semiring.pow_zero] <;> grind
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ k =>
      cases k with
      | zero => exact ih 1
      | succ k =>
        cases k with
        | zero => simp only [atDegree,ih,Lean.Grind.Semiring.pow_zero]; grind
        | succ k =>
          simp only [atDegree]
          rw [ih (k+3), ih (k+1), ih k]
          simp only [Lean.Grind.Semiring.pow_succ]
          grind only

theorem closedLoop (a b s : R) (m : Nat)
    (preserved : atDegree (s^4*a) (s^6*b) m m = atDegree a b m m)
    (inverse : ∃ v : R, ((s^2)^m-1)*v=1) : atDegree a b m m=0 := by
  obtain ⟨v,hv⟩ := inverse
  rw [scaled] at preserved
  have hz : ((s^2)^m-1)*atDegree a b m m=0 := by grind
  calc
    _ = (((s^2)^m-1)*v)*atDegree a b m m := by rw [hv]; grind
    _ = v*(((s^2)^m-1)*atDegree a b m m) := by grind
    _ = 0 := by rw [hz]; grind

-- In the inert case the other root of X²−5X+16 is 5−s.
-- Cancellation works over an algebra as soon as −39 is a unit.
theorem closedInertLoop (a b s u : R) (m : Nat)
    (root : s^2-5*s+16=0) (unit : (-39)*u=1)
    (conjugate : s*(s^2)^m=5-s)
    (preserved : atDegree (s^4*a) (s^6*b) m m = atDegree a b m m) :
    atDegree a b m m=0 := by
  apply closedLoop a b s m preserved
  refine ⟨s*((5-2*s)*u), ?_⟩
  calc
    _ = (s*(s^2)^m - s)*((5-2*s)*u) := by grind only
    _ = (5-2*s)^2*u := by rw [conjugate]; grind only
    _ = 1 := by grind

end MO497120ShortScaling

namespace MO497120IntegralVanishing
open MO497120IntegralLoop
open MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem denominator_factors : D = 3^11*7^8*13*17^2*19^4*23^2*29*31*37 := by decide +kernel

-- The only coefficient-transport premise concerns a single normalized quotient.
theorem vanishing (j u v : R) (m : Nat) (hj : H j=0) (unit : (D:R)*u=1)
    (disc : (-39:R)*v=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0)
    (inert : ∀ t : R, t^2-5*t+16=0 → t*(t^2)^m=5-t)
    (transport : ∀ (a : R × R) (r : R), r^3+a.1*r+a.2=0 →
      atDegree (advance a r).1 (advance a r).2 m m=atDegree a.1 a.2 m m) :
    atDegree (ek j a) (ek j b) m m=0 := by
  obtain ⟨z,hz⟩ := quad (ek j h1) (ek j h0)
  obtain ⟨k0,k1,k2,k3,hend,hs⟩ := specializes j z u hj hz unit
  let M := evModel j z start
  let root := fun (r : L) => el j z r
  let M1 := advance M (root r0)
  let M2 := advance M1 (root r1)
  let M3 := advance M2 (root r2)
  let M4 := advance M3 (root r3)
  let t := el j z s*u^2
  have preserved : atDegree M4.1 M4.2 m m = atDegree M.1 M.2 m m :=
    (transport M3 _ k3).trans ((transport M2 _ k2).trans
      ((transport M1 _ k1).trans (transport M _ k0)))
  change M4=(t^4*M.1,t^6*M.2) at hend
  rw [hend] at preserved
  have out := closedInertLoop M.1 M.2 t v m hs disc (inert _ hs) preserved
  have M_eq : M=(ek j a,ek j b) := by
    simp only [M,evModel,start,el,liftK,ek_k]
    congr 1 <;> grind
  simpa only [M_eq] using out

end MO497120IntegralVanishing

namespace MO497120ShortTransport
open MO497120OrdinaryQuotient MO497120ShortScaling MO497120IntegralLoop
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

-- Test the coefficients of X^i (X^3+aX+b)^n against f.
def cubic (a b : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => b*cubic a b f n i+a*cubic a b f n (i+1)+cubic a b f n (i+3)

theorem supported (a b : R) (f g : Nat → R) (n i : Nat)
    (h : ∀ j, i ≤ j → j ≤ i+3*n → f j=g j) : cubic a b f n i=cubic a b g n i := by
  induction n generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ n ih =>
    simp only [cubic]
    rw [ih i (by intro j lo hi; exact h j lo (by omega)),
        ih (i+1) (by intro j lo hi; exact h j (by omega) (by omega)),
        ih (i+3) (by intro j lo hi; exact h j (by omega) (by omega))]

private theorem lin_quad (q d r : R) (g : Nat → R) (n i : Nat) :
    lin r (fun j => d*g (j+1)+q*g (j+2)+g (j+3)) n i =
      d*lin r g n (i+1)+q*lin r g n (i+2)+lin r g n (i+3) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [lin, ih]; grind only

-- Shift X by the chosen two-torsion root. The resulting cubic is
-- X (X²+3rX+3r²+a), so n powers supply the additional index n.
theorem shifted (a b r : R) (root : r^3+a*r+b=0) (f : Nat → R) (n i : Nat) :
    cubic a b (fun j => lin r f j 0) n i =
      lin r (fun j => poly (3*r) (3*r^2+a) f n (j+n)) i 0 := by
  induction n generalizing i with
  | zero => simp [cubic,poly]
  | succ n ih =>
    let g := fun j => poly (3*r) (3*r^2+a) f n (j+n)
    have hfun : (fun j => poly (3*r) (3*r^2+a) f (n+1) (j+(n+1))) =
        (fun j => (3*r^2+a)*g (j+1)+(3*r)*g (j+2)+g (j+3)) := by
      funext j
      simp only [poly,g]
      rw [show j+(n+1)=j+1+n by omega, show j+1+n+1=j+2+n by omega,
          show j+1+n+2=j+3+n by omega]
    simp only [cubic,ih,hfun,lin_quad]
    change b*lin r g i 0+a*lin r g (i+1) 0+lin r g (i+3) 0=_
    simp only [lin]
    grind only

private theorem test_shift (r : R) (m i : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (hi : i ≤ 3*m) :
    lin r (weight (2*m)) i 0 = weight (2*m) i := by
  rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero]
  unfold weight
  split
  · next e => subst i; simp [diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero]; grind
  · next ne =>
      by_cases small : i < 2*m
      · rw [outside _ _ small,Lean.Grind.Ring.intCast_zero]; grind
      · obtain ⟨k,hk⟩ := MO497120HasseTranslation.translated_tail (2*m+1) i pr (by omega) (by omega)
        have eq : 2*m+1-1=2*m := by omega
        rw [eq] at hk
        simp only [MO497120BinomialODE.C,hk,Int.natCast_mul,Lean.Grind.Ring.intCast_mul,hp]
        grind

-- A test above the largest reachable exponent is zero.
private theorem above (a b : R) (n i t : Nat) (h : i+3*n < t) :
    cubic a b (weight t) n i=0 := by
  induction n generalizing i with
  | zero => simp [cubic,weight,show i≠t by omega]
  | succ n ih => simp only [cubic,ih i (by omega),ih (i+1) (by omega),ih (i+3) (by omega)];grind

-- Deficit k counts down from the top degree i+3n.
private theorem deficit (a b : R) (n k t i : Nat) (h : t+k=i+3*n) :
    cubic a b (weight t) n i=atDegree a b n k := by
  induction n generalizing k i with
  | zero =>
    simp only [cubic,weight,atDegree]
    split <;> split <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 0 (i+3) (by omega)];grind
    | succ k =>
      cases k with
      | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 1 (i+3) (by omega)];grind
      | succ k =>
        cases k with
        | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),ih 0 (i+1) (by omega),ih 2 (i+3) (by omega)];grind
        | succ k => rw [cubic,atDegree,ih k i (by omega),ih (k+1) (i+1) (by omega),ih (k+3) (i+3) (by omega)];grind

private theorem poly_offset (a b : R) (m n i : Nat) :
    poly a b (weight (2*m)) n (i+m) = poly a b (weight m) n i := by
  induction n generalizing i with
  | zero => simp only [poly,weight]; split <;> split <;> first | rfl | omega
  | succ n ih =>
    simp only [poly,ih,show i+m+1=i+1+m by omega,show i+m+2=i+2+m by omega]

theorem to_central (a b r : R) (m : Nat) (root : r^3+a*r+b=0)
    (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0) :
    atDegree a b m m=central m (3*r) (3*r^2+a) := by
  rw [← deficit a b m m (2*m) 0 (by omega)]
  rw [supported a b (weight (2*m)) (fun i => lin r (weight (2*m)) i 0) m 0
    (by intro i _ hi; exact (test_shift r m i pr hp (by omega)).symm),shifted a b r root]
  exact poly_offset _ _ m m 0

theorem advance_preserves (a : R × R) (r : R) (m : Nat)
    (root : r^3+a.1*r+a.2=0) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) :
    atDegree (advance a r).1 (advance a r).2 m m=atDegree a.1 a.2 m m := by
  have root' : (-2*r)^3+(advance a r).1*(-2*r)+(advance a r).2=0 := by
    simp only [advance]; grind only
  rw [to_central _ _ _ m root' pr hp,to_central _ _ _ m root pr hp]
  rw [show 3*(-2*r) = -2*(3*r) by grind only,
    show 3*(-2*r)^2+(advance a r).1=(3*r)^2-4*(3*r^2+a.1) by
      simp only [advance]; grind only]
  exact ordinary_quotient m pr hp _ _

theorem integral_vanishing (j u v : R) (m : Nat)
    (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (hj : H j=0) (unit : (D:R)*u=1) (disc : (-39:R)*v=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0)
    (inert : ∀ t : R, t^2-5*t+16=0 → t*(t^2)^m=5-t) :
    atDegree (ek j MO497120IntegralLoop.a) (ek j MO497120IntegralLoop.b) m m=0 := by
  exact MO497120IntegralVanishing.vanishing j u v m hj unit disc quad inert
    (fun model r root => advance_preserves model r m root pr hp)

end MO497120ShortTransport

namespace MO497120PlaneShear
open MO497120OrdinaryQuotient
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev Test (R : Type) := Nat → Nat → Nat → R
inductive Expr (R : Type)
  | con (s : R) | x | y | z
  | add (P Q : Expr R) | mul (P Q : Expr R)
open Expr

def run : Expr R → Test R → Test R
  | con s,f => fun i j k => s*f i j k
  | x,f => fun i j k => f (i+1) j k
  | y,f => fun i j k => f i (j+1) k
  | z,f => fun i j k => f i j (k+1)
  | add p q,f => fun i j k => run p f i j k+run q f i j k
  | mul p q,f => run p (run q f)

def subX (r : R) : Expr R → Expr R
  | x => add x (mul (con r) y)
  | y => y | z => z | con s => con s
  | add p q => add (subX r p) (subX r q)
  | mul p q => mul (subX r p) (subX r q)

def mix (r : R) (f : Test R) : Nat → Test R
  | 0 => f
  | n+1 => fun i j k => mix r f n (i+1) j k + r*mix r f n i (j+1) k

def T (r : R) (f : Test R) : Test R := fun i j k => mix r f i 0 j k

private theorem mixed_add (r : R) (f g : Test R) (n i j k : Nat) :
    mix r (fun a b c => f a b c+g a b c) n i j k =
    mix r f n i j k+mix r g n i j k := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [mix,ih]; grind only

private theorem mixed_scale (r s : R) (f : Test R) (n i j k : Nat) :
    mix r (fun a b c => s*f a b c) n i j k=s*mix r f n i j k := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [mix,ih]; grind only

private theorem mixed_move (r : R) (f : Test R) (n i j k u v w : Nat) :
    mix r (fun a b c => f (u+a) (v+b) (w+c)) n i j k =
      mix r f n (u+i) (v+j) (w+k) := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp only [mix,ih,Nat.add_assoc]

theorem substitution (r : R) (e : Expr R) (f : Test R) :
    run e (T r f) = T r (run (subX r e) f) := by
  induction e generalizing f with
  | con s => funext i j k; exact (mixed_scale r s f i 0 j k).symm
  | x =>
    funext i j k
    simp only [T,subX,run,mixed_add,mixed_scale,mix]
    have ex := mixed_move r f i 0 j k 1 0 0
    have ey := mixed_move r f i 0 j k 0 1 0
    simp only [Nat.zero_add,Nat.one_add] at ex ey
    rw [ex,ey]
  | y =>
    funext i j k
    simpa [T,run,subX,Nat.one_add] using (mixed_move r f i 0 j k 0 1 0).symm
  | z =>
    funext i j k
    simpa [T,run,subX,Nat.one_add] using (mixed_move r f i 0 j k 0 0 1).symm
  | add e q he hq =>
    funext i j k
    simp only [subX,run,he,hq,T,mixed_add]
  | mul e q he hq => simp only [subX,run,he,hq]

def diag (d : Nat) : Test R := fun i j k => if i=d ∧ j=d ∧ k=d then 1 else 0

private theorem mix_off (r : R) (d n i j k : Nat) (h : n+i+j≠2*d ∨ k≠d) :
    mix r (diag d) n i j k=0 := by
  induction n generalizing i j with
  | zero => simp only [mix,diag]; split <;> first | rfl | omega
  | succ n ih =>
    simp only [mix,ih (i+1) j (by omega),ih i (j+1) (by omega)];grind

private theorem mix_on (r : R) (d n i j : Nat) (h : n+i+j=2*d) :
    mix r (diag d) n i j d=lin r (weight d) n i := by
  induction n generalizing i j with
  | zero =>
    by_cases eq : i=d
    · have ej : j=d := by omega
      simp [mix,diag,lin,weight,eq,ej]
    · simp [mix,diag,lin,weight,eq]
  | succ n ih =>
    simp only [mix,lin,ih (i+1) j (by omega),ih i (j+1) (by omega)];grind

theorem invariant_test (r : R) (p : Nat) (pr : MO497120PrimeChoose.Prime p)
    (hp : ((p:Int):R)=0) : T r (diag (p-1))=diag (p-1) := by
  funext i j k
  let d := p-1
  have pd := pr.1
  change mix r (diag d) i 0 j k=diag d i j k
  by_cases h : i+j=2*d ∧ k=d
  · obtain ⟨h,hk⟩:=h
    subst k
    rw [mix_on r d i 0 j (by omega),lin_pick _ _ _ _ (by omega),Nat.sub_zero]
    unfold diag
    by_cases e : i=d
    · have ej : j=d := by omega
      subst i; subst j
      simp [MO497120OrdinaryQuotient.diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero]; grind
    · simp only [e,false_and,if_false]
      by_cases lt : i < d
      · rw [outside _ _ lt,Lean.Grind.Ring.intCast_zero]; grind
      · obtain ⟨u,hu⟩ := MO497120HasseTranslation.translated_tail p i pr
          (by dsimp [d] at *; omega) (by dsimp [d] at *; omega)
        change MO497120PrimeChoose.choose i d = p*u at hu
        simp only [MO497120BinomialODE.C,hu,Int.natCast_mul,Lean.Grind.Ring.intCast_mul,hp]; grind
  · rw [mix_off _ _ _ _ _ _ (by omega)]
    simp only [diag]; split <;> first | rfl | omega

def middle (d : Nat) (e : Expr R) := run e (diag d) 0 0 0

theorem shear_middle (r : R) (p : Nat) (pr : MO497120PrimeChoose.Prime p)
    (hp : ((p:Int):R)=0) (e : Expr R) :
    middle (p-1) (subX r e)=middle (p-1) e := by
  have h:=congrFun (congrFun (congrFun (substitution r e (diag (p-1))) 0) 0) 0
  rw [invariant_test r p pr hp] at h
  exact h.symm

end MO497120PlaneShear

namespace MO497120PlaneCoordinates
open MO497120PlaneShear MO497120PlaneShear.Expr
variable {R : Type} [Lean.Grind.CommRing R]

local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def swapXY : Expr R → Expr R
  | x => y | y => x | z => z | con s => con s
  | add p q => add (swapXY p) (swapXY q)
  | mul p q => mul (swapXY p) (swapXY q)
def swapXZ : Expr R → Expr R
  | x => z | y => y | z => x | con s => con s
  | add p q => add (swapXZ p) (swapXZ q)
  | mul p q => mul (swapXZ p) (swapXZ q)
def sx (s : R) : Expr R → Expr R
  | x => mul (con s) x | y => y | z => z | con a => con a
  | add p q => add (sx s p) (sx s q)
  | mul p q => mul (sx s p) (sx s q)
def xy (f : Test R) : Test R := fun i j k => f j i k
def xz (f : Test R) : Test R := fun i j k => f k j i
def sc (s : R) (f : Test R) : Test R := fun i j k => s^i*f i j k

theorem run_xy (e : Expr R) (f : Test R) : run e (xy f)=xy (run (swapXY e) f) := by
  induction e generalizing f with
  | con | x | y | z => rfl
  | add p q hp hq => funext i j k; simp only [run,swapXY,hp,hq,xy]
  | mul p q hp hq => simp only [run,swapXY,hp,hq]
theorem run_xz (e : Expr R) (f : Test R) : run e (xz f)=xz (run (swapXZ e) f) := by
  induction e generalizing f with
  | con | x | y | z => rfl
  | add p q hp hq => funext i j k; simp only [run,swapXZ,hp,hq,xz]
  | mul p q hp hq => simp only [run,swapXZ,hp,hq]
theorem run_sc (s : R) (e : Expr R) (f : Test R) : run e (sc s f)=sc s (run (sx s e) f) := by
  induction e generalizing f with
  | con | x | y | z => funext i j k; simp only [run,sc,sx,Lean.Grind.Semiring.pow_succ] <;> grind only
  | add p q hp hq => funext i j k; simp only [run,sx,hp,hq,sc]; grind only
  | mul p q hp hq => simp only [run,sx,hp,hq]
theorem run_scale (s : R) (e : Expr R) (f : Test R) :
    run e (fun i j k => s*f i j k) = fun i j k => s*run e f i j k := by
  induction e generalizing f with
  | con | x | y | z => funext i j k; simp only [run] <;> grind only
  | add p q hp hq => funext i j k; simp only [run,hp,hq];grind only
  | mul p q hp hq => simp only [run,hp,hq]

theorem middle_xy (d : Nat) (e : Expr R) : middle d (swapXY e)=middle d e := by
  have h : xy (diag (R:=R) d)=diag d := by funext i j k; simp [xy,diag]; split <;> split <;> grind
  have eq:=congrFun (congrFun (congrFun (run_xy e (diag d)) 0) 0) 0
  rw [h] at eq; exact eq.symm
theorem middle_xz (d : Nat) (e : Expr R) : middle d (swapXZ e)=middle d e := by
  have h : xz (diag (R:=R) d)=diag d := by funext i j k; simp [xz,diag]; split <;> split <;> grind
  have eq:=congrFun (congrFun (congrFun (run_xz e (diag d)) 0) 0) 0
  rw [h] at eq; exact eq.symm
theorem middle_sx (s : R) (d : Nat) (e : Expr R) : middle d (sx s e)=s^d*middle d e := by
  have h : sc s (diag d)=fun i j k => s^d*diag d i j k := by
    funext i j k; simp only [sc,diag]; split <;> grind
  have eq:=congrFun (congrFun (congrFun (run_sc s e (diag d)) 0) 0) 0
  rw [h,run_scale] at eq
  change _=s^0*middle d (sx s e) at eq
  rw [Lean.Grind.Semiring.pow_zero] at eq
  grind [middle]

def sy (s : R) (e : Expr R) := swapXY (sx s (swapXY e))
def sz (s : R) (e : Expr R) := swapXZ (sx s (swapXZ e))
def shearYZ (s : R) (e : Expr R) := swapXZ (swapXY (subX s (swapXY (swapXZ e))))
def shearZY (s : R) (e : Expr R) := swapXZ (subX s (swapXZ e))
def shearZX (s : R) (e : Expr R) := swapXY (shearZY s (swapXY e))
-- Map (X,Y,W) to (Z, t(U−V), (1−t)Z−t(U+V)).
def chartMap (t : R) (e : Expr R) :=
  swapXY (swapXZ (shearYZ (-1) (sy t (sz (-2*t) (shearZY (-1) (shearZX (1-t) e))))))

theorem chart_covariance (t : R) (p : Nat) (pr : MO497120PrimeChoose.Prime p)
    (hp : ((p:Int):R)=0) (e : Expr R) :
    middle (p-1) (chartMap t e)=t^(p-1)*((-2*t)^(p-1)*middle (p-1) e) := by
  have hs (s : R) (a : Expr R) := shear_middle s p pr hp a
  simp only [chartMap,sy,sz,shearYZ,shearZX,shearZY,middle_xy,middle_xz,middle_sx,
    hs]

end MO497120PlaneCoordinates

namespace MO497120InertFiber
open MO497120PrimeChoose (Prime)
open MO497120OrdinaryQuotient
open MO497120QuotientHasse (partialSum)
open MO497120BinomialODE (C)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem lin_geometric (a b : R) (n i : Nat) :
    lin a (fun k => b^k) n i = (a+b)^n*b^i := by
  induction n generalizing i with
  | zero => simp [lin,Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih => rw [lin,ih,ih]; simp only [Lean.Grind.Semiring.pow_succ]; grind

theorem cast_vanish (p : Nat) (hp : ((p:Int):R)=0) (n : Int) (h : (p:Int) ∣ n) :
    (n:R)=0 := by
  obtain ⟨d,hd⟩ := h
  rw [hd,Lean.Grind.Ring.intCast_mul,hp]; grind

theorem prime_row (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0) (f : Nat → R) :
    row p f = f 0+f p := by
  unfold row
  rw [partialSum,trim p 1 _ (by have := pr.1; omega) (by
    intro k hk hl
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have d := MO497120PrimeChoose.interior_dvd p j pr hl
    rw [cast_vanish p hp (C p (j+1)) (Int.ofNat_dvd.mpr d)]; grind)]
  simp only [partialSum, c0,diag,Lean.Grind.Ring.intCast_one]; grind

theorem freshman (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0) (a b : R) :
    (a+b)^p=a^p+b^p := by
  have e := lin_sum p a (fun k => b^k) 0
  rw [lin_geometric,prime_row p pr hp] at e
  simp only [Nat.zero_add,Nat.sub_zero,Nat.sub_self,Lean.Grind.Semiring.pow_zero] at e
  grind

theorem one_power (p : Nat) : (1:R)^p=1 := by
  induction p with
  | zero => exact Lean.Grind.Semiring.pow_zero _
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ,ih]; grind

theorem inert_root_of_euler (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (eu' : (-39:R)^m = -1) (t : R) (root : t^2-5*t+16=0) :
    t*(t^2)^m=5-t := by
  let p := 2*m+1
  let s := 2*t-5
  have sq : s^2=(-39:R) := by dsimp [s]; grind
  have even (x : R) (n : Nat) : x^(2*n)=(x^2)^n := by
    induction n with
    | zero => simp [Lean.Grind.Semiring.pow_zero]
    | succ n ih => rw [Nat.mul_succ,Lean.Grind.Semiring.pow_add,ih,Lean.Grind.Semiring.pow_succ (x^2) n]
  have sp : s^p = -s := by
    dsimp [p]; rw [Lean.Grind.Semiring.pow_succ,even,sq,eu']; grind
  have two : (2:R)^p=2 := by
    rw [show (2:R)=1+1 by grind,freshman p pr hp,one_power]
  have four : (4:R)^p=4 := by
    rw [show (4:R)=2+2 by grind,freshman p pr hp,two]
  have five : (5:R)^p=5 := by
    rw [show (5:R)=4+1 by grind,freshman p pr hp,four,one_power]
  have trace := freshman p pr hp s (5:R)
  rw [show s+5=2*t by dsimp [s]; grind,Lean.Grind.CommSemiring.mul_pow,two,sp,five] at trace
  have charOdd : (2:R)*((m:Int):R)+1=0 := by
    have hh := hp
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int,
      Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul,
      Lean.Grind.Ring.intCast_one] at hh
    grind
  have half : (2:R)*(-((m:Int):R))=1 := by grind
  have eq : 2*t^p=2*(5-t) := by dsimp [s] at trace; grind
  have cancel := congrArg (fun v : R => v*(-((m:Int):R))) eq
  have canon : t^p=5-t := by
    calc
      _ = (2*t^p)*(-((m:Int):R)) := by grind
      _ = (2*(5-t))*(-((m:Int):R)) := cancel
      _ = _ := by grind
  dsimp [p] at canon
  rw [Lean.Grind.Semiring.pow_succ,even] at canon
  grind

theorem inert_root (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (inert : ((2*m+1:Nat):Int) ∣ (-39:Int)^m+1) (t : R) (root : t^2-5*t+16=0) :
    t*(t^2)^m=5-t := by
  apply inert_root_of_euler m pr hp _ t root
  have eu := cast_vanish (R:=R) (2*m+1) hp _ inert
  simp only [Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_pow,
    Lean.Grind.Ring.intCast_one] at eu
  grind

end MO497120InertFiber

namespace MO497120PlaneCover
open MO497120PlaneShear MO497120OrdinaryQuotient
open MO497120BinomialODE (C)
open MO497120PlaneShear.Expr
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def cover (l M N : R) : Expr R :=
  add (add (add (mul (con l) (mul x (mul x x))) (mul (con M) (mul x (mul x z))))
    (add (mul (con N) (mul x (mul z z))) (mul z (mul z z)))) (mul (con (-1)) (mul z (mul y y)))

def power (P : Expr R) : Nat → Expr R
  | 0 => con 1
  | n+1 => mul P (power P n)

def binary (l M N : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => binary l M N f n i+N*binary l M N f n (i+1)+
      M*binary l M N f n (i+2)+l*binary l M N f n (i+3)

def coeff (l M N : R) (n d i j k : Nat) :=
  run (power (cover l M N) n) (diag d) i j k

theorem step (l M N : R) (n d i j k : Nat) :
    coeff l M N (n+1) d i j k =
    coeff l M N n d i j (k+3) + N*coeff l M N n d (i+1) j (k+2) +
    M*coeff l M N n d (i+2) j (k+1) + l*coeff l M N n d (i+3) j k -
    coeff l M N n d i (j+2) (k+1) := by
  simp only [coeff,power,cover,run]; grind only

private theorem off (l M N : R) (n d i j k : Nat) (h : d < j ∨ j+2*n < d) :
    coeff l M N n d i j k=0 := by
  induction n generalizing i j k with
  | zero => simp only [coeff,power,run,MO497120PlaneShear.diag]; split <;> grind
  | succ n ih =>
    rw [step, ih _ _ _ (by omega),ih _ _ _ (by omega),ih _ _ _ (by omega),
      ih _ _ _ (by omega),ih _ _ _ (by omega)]
    grind only

-- Choose v copies of -WY² and u copies of the binary cubic.
theorem extract (l M N : R) (n u v d i j k : Nat) (hn : n=u+v)
    (hy : j+2*v=d) (hh : i+j+k+3*n=3*d) :
    coeff l M N n d i j k =
      (C n v:R)*(-1:R)^v * binary l M N (weight d) u i := by
  induction n generalizing u v i j k with
  | zero =>
    have hu : u=0 := by omega
    have hv : v=0 := by omega
    subst u; subst v
    simp only [coeff,power,run,MO497120PlaneShear.diag,binary,weight,Lean.Grind.Semiring.pow_zero,
      c0,Lean.Grind.Ring.intCast_one]
    split <;> split <;> grind
  | succ n ih =>
    rw [step]
    cases v with
    | zero =>
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u≠0)
      rw [ih u 0 _ _ _ (by omega) (by omega) (by omega),
        ih u 0 _ _ _ (by omega) (by omega) (by omega),
        ih u 0 _ _ _ (by omega) (by omega) (by omega),
        ih u 0 _ _ _ (by omega) (by omega) (by omega),
        off _ _ _ _ _ _ _ _ (by omega)]
      simp only [binary,c0,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero];grind
    | succ v =>
      rw [ih u v i (j+2) (k+1) (by omega) (by omega) (by omega)]
      cases u with
      | zero =>
        have e : n=v := by omega
        subst n
        rw [off _ _ _ _ _ _ _ _ (by omega),off _ _ _ _ _ _ _ _ (by omega),
          off _ _ _ _ _ _ _ _ (by omega),off _ _ _ _ _ _ _ _ (by omega)]
        simp only [MO497120OrdinaryQuotient.diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_succ];grind
      | succ u =>
        rw [ih u (v+1) _ _ _ (by omega) (by omega) (by omega),
          ih u (v+1) _ _ _ (by omega) (by omega) (by omega),
          ih u (v+1) _ _ _ (by omega) (by omega) (by omega),
          ih u (v+1) _ _ _ (by omega) (by omega) (by omega)]
        simp only [binary,MO497120BinomialODE.pascal,Lean.Grind.Ring.intCast_add,
          Lean.Grind.Semiring.pow_succ]
        grind only

theorem middle_cover (l M N : R) (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) :
    middle (2*m) (power (cover l M N) (2*m)) = binary l M N (weight (2*m)) m 0 := by
  have e := extract l M N (2*m) m m (2*m) 0 0 0 (by omega) (by omega) (by omega)
  have h := MO497120PrimeChoose.signed_choose_sub_one (2*m+1) m pr (by omega)
  have hz := MO497120InertFiber.cast_vanish _ hp _ h
  simp only [Nat.add_sub_cancel,Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one] at hz
  change coeff l M N (2*m) (2*m) 0 0 0 = _
  rw [e]; unfold C; grind

end MO497120PlaneCover

namespace MO497120CubicTransport
variable {R : Type} [Lean.Grind.CommRing R]
def F (t u v : R) := u*v-t*(u+v+1)*(u*v+u+v)
def l (t : R) := -4*t*(1-t)
def m (t : R) := 1+6*t-3*t^2
def n (t : R) := -2-2*t
def a (t : R) := 81*l t*n t-27*(m t)^2
def b (t : R) := 27*(2*(m t)^3-9*m t*l t*n t+27*(l t)^2)

theorem symmetric (t u v : R) :
    F t u v = u*v*(1-t*(u+v+1))-t*(u+v)*(u+v+1) := by grind [F]

theorem sum_chart (t u v x : R) (unit : x*(1-t*(u+v+1))=1) :
    t*x*(u+v)=(1-t)*x-1 := by grind

theorem product_chart (t u v x : R) (unit : x*(1-t*(u+v+1))=1)
    (on_curve : F t u v = 0) : u*v=(x-1)*(u+v) := by
  rw [symmetric] at on_curve
  calc u*v = (u*v*(1-t*(u+v+1)))*x := by grind
       _ = _ := by rw [show u*v*(1-t*(u+v+1))=t*(u+v)*(u+v+1) by grind]; grind

theorem quadratic_chart (t u v x : R) (unit : x*(1-t*(u+v+1))=1)
    (on_curve : F t u v=0) :
    (t*x*(u-v))^2 = ((1-t)*x-1)*(-4*t*x^2+(1+3*t)*x-1) := by
  have hs := sum_chart t u v x unit
  have hp := product_chart t u v x unit on_curve
  calc
    _ = (t*x*(u+v))^2-4*(t*x)^2*(u*v) := by grind
    _ = (t*x*(u+v))^2-4*(t*x)*(x-1)*(t*x*(u+v)) := by rw [hp];grind
    _ = _ := by rw [hs];grind

theorem expand_cubic (t x : R) :
    ((1-t)*x-1)*(-4*t*x^2+(1+3*t)*x-1)=l t*x^3+m t*x^2+n t*x+1 := by
  grind [l,m,n]

theorem to_short (t x y : R) (hy : y^2=l t*x^3+m t*x^2+n t*x+1) :
    (27*l t*y)^2=(9*l t*x+3*m t)^3+a t*(9*l t*x+3*m t)+b t := by
  calc
    _ = 729*(l t)^2*y^2 := by grind
    _ = _ := by rw [hy]; unfold a b; grind only

theorem short_invariant (t : R) :
   a t = -27*(9*t^4-12*t^3+30*t^2-12*t+1) := by unfold a l m n; grind only
theorem short_discriminant (t : R) :
   4*(a t)^3+27*(b t)^2 = -136048896*t^6*(1-t)^3*(1-9*t) := by
   unfold a b l m n; grind only

def fv (t u v : R) := u-t*((u*v+u+v)+(u+v+1)*(u+1))
def fu (t u v : R) := v-t*((u*v+u+v)+(u+v+1)*(v+1))
theorem tangent (t u v du dv : R) (tan : fu t u v *du+fv t u v *dv=0) :
    fv t u v*(du+dv)=(u-v)*(1-t*(u+v+1))*du := by
  have e : fv t u v-fu t u v=(u-v)*(1-t*(u+v+1)) := by unfold fv fu; grind only
  grind

theorem differential (t u v x du dv : R) (unit : x*(1-t*(u+v+1))=1)
    (tan : fu t u v *du+fv t u v *dv=0) :
    6*(9*l t*t*x^2*(du+dv))*fv t u v=2*(27*l t*(t*x*(u-v)))*du := by
  have h := tangent t u v du dv tan
  calc
    _ = 54*l t*t*x^2*(fv t u v*(du+dv)) := by grind
    _ = _ := by rw [h]; grind

theorem twist (A B k h : R) (unit : ∃ u, (A*B)*u=1)
    (_k_eq : 27*B^2*k=4*A^3) (_h_eq : 2*A*h=3*B)
    (six : ∃ v, 6*v=1) : 3*k*h^2=A ∧ 2*k*h^3=B := by
  obtain ⟨u,hu⟩ := unit
  obtain ⟨v,hv⟩ := six
  constructor <;> grind

-- These linear reconstruction equations determine u and v on the dense chart.
theorem inverse_chart (t x y u v w : R)
    (inv : (2*t*x)*w=1)
    (hu : (2*t*x)*u=(1-t)*x-1+y) (hv : (2*t*x)*v=(1-t)*x-1-y)
    (hy : y^2=((1-t)*x-1)*(-4*t*x^2+(1+3*t)*x-1)) :
    F t u v=0 ∧ x*(1-t*(u+v+1))=1 ∧ t*x*(u-v)=y := by
  have hs : t*x*(u+v)=(1-t)*x-1 := by grind
  have hd : t*x*(u-v)=y := by grind
  have hx : x*(1-t*(u+v+1))=1 := by grind
  have hraw : ((2*t*x)*u)*((2*t*x)*v)=(2*t*x)^2*((x-1)*(u+v)) := by
    rw [hu,hv]
    calc
      _ = ((1-t)*x-1)^2 - y^2 := by grind
      _ = 4*t*x*(x-1)*((1-t)*x-1) := by rw [hy]; grind
      _ = _ := by rw [← hs]; grind
  have hp : u*v=(x-1)*(u+v) := by
    calc
      u*v = w^2*(((2*t*x)*u)*((2*t*x)*v)) := by grind
      _ = _ := by rw [hraw]; grind
  refine ⟨?_,hx,hd⟩
  rw [symmetric,hp]
  grind

-- The factor connecting the prescribed loop model to the short cubic is h.
-- Choosing its square root over the algebraic closure gives the map on points.
theorem square_root_scaling (A B k h lambda x y : R)
    (hA : 3*k*h^2=A) (hB : 2*k*h^3=B) (hl : lambda^2=h)
    (pt : y^2=x^3+3*k*x+2*k) :
    (lambda^3*y)^2=(lambda^2*x)^3+A*(lambda^2*x)+B := by
  calc _ = lambda^6*y^2 := by grind
       _ = _ := by rw [pt,← hA,← hB,← hl];grind

-- A constant change of differential normalization preserves the multiplier
-- of an endomorphism: unlike an isogeny between unrelated charts the
-- same unit occurs on both sides of the conjugation.
theorem conjugate_differential (c ci s before after : R)
    (unit : c*ci=1) (scaled : c*after=s*(c*before)) : after=s*before := by grind

def classValue (j : Int) := j^4+331531596*j^3-429878960946*j^2+
    109873509788637459*j+20919104368024767633

theorem special_j :
    classValue 0 = 3^15*17^3*23^3*29^3 ∧
    classValue 1728 = 3^12*7^8*19^4*23^2 := by decide +kernel

end MO497120CubicTransport

namespace MO497120ChartCoefficient
open MO497120OrdinaryQuotient MO497120ShortTransport MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev binary (l M N : R) := MO497120PlaneCover.binary l M N

def general (a b c d : R) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => a*general a b c d f n i+b*general a b c d f n (i+1)+
      c*general a b c d f n (i+2)+d*general a b c d f n (i+3)

private theorem lin_four (a b c d r : R) (f : Nat → R) (i n : Nat) :
    lin r (fun j => a*f j+b*f (j+1)+c*f (j+2)+d*f (j+3)) n i =
      a*lin r f n i+b*lin r f n (i+1)+c*lin r f n (i+2)+d*lin r f n (i+3) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [lin,ih]; grind only

theorem shift_power (a b r : R) (f : Nat→R) (n i : Nat) :
    cubic a b (fun j => lin r f j 0) n i =
    lin r (general (r^3+a*r+b) (3*r^2+a) (3*r) 1 f n) i 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    let g := general (r^3+a*r+b) (3*r^2+a) (3*r) 1 f n
    have hn : general (r^3+a*r+b) (3*r^2+a) (3*r) 1 f (n+1) =
      fun j => (r^3+a*r+b)*g j+(3*r^2+a)*g (j+1)+(3*r)*g (j+2)+1*g (j+3) := rfl
    simp only [cubic,ih,hn,lin_four]
    change b*lin r g i 0+a*lin r g (i+1) 0+lin r g (i+3) 0=_
    simp only [lin];grind only

private theorem shift_middle (r : R) (m i : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) (hi : i ≤ 3*m) :
    lin r (weight (2*m)) i 0 = weight (2*m) i := by
  rw [lin_pick _ _ _ _ (by omega),Nat.sub_zero]
  unfold weight
  split
  · next e => subst i; simp [diag,Lean.Grind.Ring.intCast_one,Lean.Grind.Semiring.pow_zero];grind
  · next ne =>
      by_cases small : i < 2*m
      · rw [outside _ _ small,Lean.Grind.Ring.intCast_zero]; grind
      · obtain ⟨k,hk⟩ := MO497120HasseTranslation.translated_tail (2*m+1) i pr (by omega) (by omega)
        have eq : 2*m+1-1=2*m := by omega
        rw [eq] at hk
        simp only [MO497120BinomialODE.C,hk,Int.natCast_mul,Lean.Grind.Ring.intCast_mul,hp]
        grind

private theorem above (a b : R) (n i t : Nat) (h : i+3*n < t) :
    cubic a b (weight t) n i=0 := by
  induction n generalizing i with
  | zero => simp [cubic,weight,show i≠t by omega]
  | succ n ih => simp only [cubic,ih i (by omega),ih (i+1) (by omega),ih (i+3) (by omega)];grind

-- Deficit k counts down from the top degree i+3n.
private theorem deficit (a b : R) (n k t i : Nat) (h : t+k=i+3*n) :
    cubic a b (weight t) n i=atDegree a b n k := by
  induction n generalizing k i with
  | zero =>
    simp only [cubic,weight,atDegree]
    split <;> split <;> first | rfl | omega
  | succ n ih =>
    cases k with
    | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 0 (i+3) (by omega)];grind
    | succ k =>
      cases k with
      | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),above _ _ _ _ _ (by omega),ih 1 (i+3) (by omega)];grind
      | succ k =>
        cases k with
        | zero => rw [cubic,atDegree,above _ _ _ _ _ (by omega),ih 0 (i+1) (by omega),ih 2 (i+3) (by omega)];grind
        | succ k => rw [cubic,atDegree,ih k i (by omega),ih (k+1) (i+1) (by omega),ih (k+3) (i+3) (by omega)];grind

private theorem short_deficit (a b : R) (m : Nat) :
    cubic a b (weight (2*m)) m 0 = atDegree a b m m := by
  exact deficit a b m m (2*m) 0 (by omega)

theorem short_shift (a b r : R) (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1))
    (hp : (((2*m+1:Nat):Int):R)=0) :
    atDegree a b m m=general (r^3+a*r+b) (3*r^2+a) (3*r) 1 (weight (2*m)) m 0 := by
  rw [←short_deficit, supported _ _ _ (fun j => lin r (weight (2*m)) j 0) m 0
    (by intro j _ hi;exact (shift_middle r m j pr hp (by omega)).symm),shift_power];rfl

theorem scaled (l M N s c a b d e : R) (f : Nat→R) (n i : Nat)
    (ha : a=c) (hb : b*s=c*N) (hd : d*s^2=c*M) (he : e*s^3=c*l) :
    general a b d e (fun j => s^j*f j) n i =
      c^n*s^i*binary l M N f n i := by
  induction n generalizing i with
  | zero => simp only [general,binary,MO497120PlaneCover.binary,Lean.Grind.Semiring.pow_zero];grind only
  | succ n ih =>
    simp only [general,binary,MO497120PlaneCover.binary,ih,Lean.Grind.Semiring.pow_succ]
    grind only

private theorem scalar_general (a b c d s : R) (f : Nat→R) (n i : Nat) :
    general a b c d (fun j=>s*f j) n i=s*general a b c d f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [general,ih];grind only

open MO497120CubicTransport in
theorem chart_comparison (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) :
    (9*l t)^(2*m₀)*atDegree (a t) (b t) m₀ m₀ =
      (729*(l t)^2)^m₀*binary (l t) (m t) (n t) (weight (2*m₀)) m₀ 0 := by
  let r := 3*m t
  rw [short_shift _ _ r _ pr hp]
  have e := scaled (l t) (m t) (n t) (9*l t) (729*(l t)^2)
    (r^3+a t*r+b t) (3*r^2+a t) (3*r) 1 (weight (2*m₀)) m₀ 0
    (by dsimp [r,a,b];grind only) (by dsimp [r,a];grind only)
    (by dsimp [r];grind only) (by grind only)
  have w : (fun j => (9*l t)^j*weight (R:=R) (2*m₀) j) =
      (fun j => (9*l t)^(2*m₀)*weight (R:=R) (2*m₀) j) := by
    funext j; unfold weight; split <;> grind
  rw [w,scalar_general,Lean.Grind.Semiring.pow_zero] at e
  grind only

end MO497120ChartCoefficient

namespace MO497120Gauss39
open MO497120PrimeChoose (Prime)
open MO497120OrdinaryQuotient
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev Weights := List (Int × Nat)
def act : Weights → (Nat → R) → Nat → R
  | [], _, _ => 0
  | (w,k)::ws, f, i => (w:R)*f (i+k) + act ws f i

def iter (ws : Weights) (f : Nat → R) : Nat → Nat → R
  | 0,i => f i
  | n+1,i => act ws (iter ws f n) i

theorem linear (ws : Weights) (a b : R) (f g : Nat → R) (i : Nat) :
    act ws (fun j => a*f j+b*g j) i = a*act ws f i+b*act ws g i := by
  induction ws generalizing i with
  | nil => simp [act];grind
  | cons hd ws ih => rcases hd with ⟨w,k⟩;simp only [act,ih];grind

theorem shifted (ws : Weights) (f : Nat → R) (i d : Nat) :
    act ws (fun j => f (j+d)) i = act ws f (i+d) := by
  induction ws generalizing i with
  | nil => rfl
  | cons hd ws ih => rcases hd with ⟨w,k⟩;simp only [act,ih];rw [show i+k+d=i+d+k by omega]

theorem act_sum (ws : Weights) (n : Nat) (F : Nat → Nat → R) (i : Nat) :
    act ws (fun j => row n (fun k => F k j)) i = row n (fun k => act ws (F k) i) := by
  induction ws generalizing i with
  | nil =>
    simp only [act];have e := row_linear n (0:R) 0 (fun _ => (0:R)) (fun _ => 0)
    simpa only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.zero_add] using e.symm
  | cons hd ws ih =>
    rcases hd with ⟨w,d⟩
    simp only [act,ih]
    have e := row_linear n (w:R) 1 (fun k => F k (i+d)) (fun k => act ws (F k) i)
    simpa only [Lean.Grind.Semiring.one_mul] using e.symm

theorem scaled (ws : Weights) (w : R) (f : Nat → R) (d i : Nat) :
    act ws (fun j => w*f (j+d)) i = w*act ws f (i+d) := by
  have e := linear ws w 0 (fun j => f (j+d)) f i
  simpa only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero,shifted] using e

theorem expand (ws : Weights) (w : Int) (d : Nat) (f : Nat → R) (n i : Nat) :
    iter ((w,d)::ws) f n i = row n (fun k => (w:R)^k*iter ws f (n-k) (i+k*d)) := by
  induction n generalizing i with
  | zero => rw [row_zero 0];simp [iter,Lean.Grind.Semiring.pow_zero];grind
  | succ n ih =>
    simp only [iter,act,ih]
    rw [funext ih,act_sum ws n (fun k j => (w:R)^k * iter ws f (n-k) (j+k*d)),row_succ]
    have h := row_eq n (fun k => (w:R)^k*iter ws f (n+1-k) (i+k*d))
      (fun k => act ws (fun j => (w:R)^k * iter ws f (n-k) (j+k*d)) i) (by
        intro k hk;rw [scaled,show n+1-k=n-k+1 by omega,iter])
    rw [h]
    have g := row_linear n (w:R) 0 (fun k => (w:R)^k*iter ws f (n-k) (i+d+k*d)) (fun _ => (0:R))
    simp only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero] at g
    have e := row_eq n (fun k => (w:R)^(k+1)*iter ws f (n+1-(k+1)) (i+(k+1)*d))
      (fun k => (w:R)*((w:R)^k*iter ws f (n-k) (i+d+k*d))) (by
      intro k _;rw [Nat.succ_sub_succ_eq_sub,Nat.succ_mul,show i+(k*d+d)=i+d+k*d by omega,
        Lean.Grind.Semiring.pow_succ];grind)
    rw [e,g];grind

def actP (p : Nat) : Weights → (Nat → R) → Nat → R
  | [], _, _ => 0
  | (w,k)::ws,f,i => (w:R)^p * f (i+p*k) + actP p ws f i

theorem freshman (ws : Weights) (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0)
    (f : Nat → R) (i : Nat) : iter ws f p i = actP p ws f i := by
  induction ws generalizing i with
  | nil =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := pr.1;omega : p≠0)
    rfl
  | cons hd ws ih =>
    rcases hd with ⟨w,d⟩
    rw [expand,MO497120InertFiber.prime_row p pr hp]
    simp only [Nat.sub_zero,Nat.sub_self,Nat.zero_mul,Nat.add_zero,iter,actP,
      Lean.Grind.Semiring.pow_zero,ih];grind


-- Product of the quadratic characters modulo 3 and 13.
def gauss : Weights := [(1,1), (1,2), (1,4), (1,5), (-1,7), (1,8), (1,10), (1,11), (-1,14), (1,16), (-1,17), (-1,19), (1,20), (1,22), (-1,23), (1,25), (-1,28), (-1,29), (-1,31), (1,32), (-1,34), (-1,35), (-1,37), (-1,38)]

def seed (i : Nat) : Int :=
  if i=0 ∨ i=16 then 1 else if i=3 ∨ i=13 then -1 else 0

def coeff (r : Nat) : Weights → (Nat → Int) → Nat → Int
  | [],_,_ => 0
  | (w,k)::ws,f,i => w*f ((i+r*k)%39) + coeff r ws f i

def next (i : Nat) : Int := coeff 1 gauss seed i

def eligible (r : Nat) : Prop :=
  r=7 ∨ r=14 ∨ r=17 ∨ r=19 ∨ r=23 ∨ r=28 ∨
  r=29 ∨ r=31 ∨ r=34 ∨ r=35 ∨ r=37 ∨ r=38

instance (r : Nat) : Decidable (eligible r) := by unfold eligible; infer_instance

set_option maxRecDepth 6000 in
theorem gauss_table :
    (∀ i : Fin 39, coeff 1 gauss next i = -39*seed i) ∧
    (∀ r : Fin 39, eligible r → coeff r gauss seed 0 = -1) ∧
    next 0 = 1 ∧ ∀ v ∈ gauss, v.1=1 ∨ v.1= -1 := by decide +kernel

def liftSeq (f : Nat → Int) (i : Nat) : R := (f (i%39) : R)

theorem act_lift (ws : Weights) (f : Nat → Int) (i : Nat) :
    act ws (liftSeq (R:=R) f) i = (coeff 1 ws f (i%39):R) := by
  induction ws with
  | nil => simp [act,coeff,Lean.Grind.Ring.intCast_zero]
  | cons hd ws ih =>
    rcases hd with ⟨w,k⟩
    simp only [act,liftSeq,ih,coeff,Nat.one_mul,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
    rw [Nat.mod_add_mod]

theorem gauss_first : act gauss (liftSeq (R:=R) seed) = liftSeq next := by
  funext i; exact act_lift _ _ _

theorem gauss_second : act gauss (liftSeq (R:=R) next) = fun i => -39*liftSeq seed i := by
  funext i;rw [act_lift,gauss_table.1 ⟨i%39,Nat.mod_lt _ (by decide)⟩]
  simp only [Lean.Grind.Ring.intCast_mul,liftSeq];grind

theorem scalar (ws : Weights) (s : R) (f : Nat → R) (i : Nat) :
    act ws (fun j => s*f j) i = s*act ws f i := by
  simpa only [Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero] using linear ws s 0 f f i

theorem gauss_even (m : Nat) :
    iter gauss (liftSeq (R:=R) seed) (2*m) = fun i => (-39:R)^m * liftSeq seed i := by
  induction m with
  | zero => funext i;simp [iter,Lean.Grind.Semiring.pow_zero];grind
  | succ m ih =>
    funext i;rw [Nat.mul_succ];change act gauss (fun j => act gauss (iter gauss (liftSeq seed) (2*m)) j) i=_
    rw [ih];simp only [scalar,gauss_first,gauss_second,Lean.Grind.Semiring.pow_succ];grind

theorem signed_fixed (m : Nat) (w : Int) (h : w=1 ∨ w= -1) : (w:R)^(2*m+1)=(w:R) := by
  rcases h with rfl | rfl
  · simp only [Lean.Grind.Ring.intCast_one,MO497120InertFiber.one_power]
  · induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_succ];grind
    | succ m ih =>
      rw [show 2*(m+1)+1=(2*m+1)+2 by omega,Lean.Grind.Semiring.pow_add,ih];grind

theorem actP_lift (m : Nat) (ws : Weights) (signs : ∀ v ∈ ws, v.1=1 ∨ v.1= -1)
    (f : Nat → Int) :
    actP (2*m+1) ws (liftSeq (R:=R) f) 0 = (coeff ((2*m+1)%39) ws f 0:R) := by
  induction ws with
  | nil => simp [actP,coeff,Lean.Grind.Ring.intCast_zero]
  | cons hd ws ih =>
    rcases hd with ⟨w,k⟩
    simp only [actP,coeff,Nat.zero_add,liftSeq,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul]
    rw [signed_fixed m w (signs (w,k) (by simp)),ih (by intro v hv;exact signs v (by simp [hv]))]
    rw [Nat.mod_mul_mod]

theorem eligible_euler (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (residue : eligible ((2*m+1)%39)) : (-39:R)^m = -1 := by
  have e := freshman gauss (2*m+1) pr hp (liftSeq seed) 0
  rw [actP_lift _ _ gauss_table.2.2.2,gauss_table.2.1 ⟨_,Nat.mod_lt _ (by decide)⟩ residue] at e
  change act gauss (iter gauss (liftSeq seed) (2*m)) 0 = _ at e
  rw [gauss_even,scalar,gauss_first] at e
  simp only [liftSeq,Nat.zero_mod,gauss_table.2.2.1,Lean.Grind.Ring.intCast_one] at e
  grind

end MO497120Gauss39

namespace MO497120EligibleVanishing
open MO497120Gauss39
open MO497120IntegralLoop
open MO497120ShortScaling
open MO497120PrimeChoose (Prime)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem residue_classes (p : Nat) :
    eligible (p%39) ↔
      (p%3=1 ∧ ∀ x : Fin 13, x.val^2%13≠p%13) ∨
      (p%3=2 ∧ p%13≠0 ∧ ∃ x : Fin 13, x.val^2%13=p%13) := by
  have table : ∀ r : Fin 39, eligible r.val ↔
      (r.val%3=1 ∧ ∀ x : Fin 13, x.val^2%13≠r.val%13) ∨
      (r.val%3=2 ∧ r.val%13≠0 ∧ ∃ x : Fin 13, x.val^2%13=r.val%13) := by decide +kernel
  have h := table ⟨p%39,Nat.mod_lt _ (by decide)⟩
  simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 39),
    Nat.mod_mod_of_dvd p (by decide : 13 ∣ 39)] using h

theorem eligible_root (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (res : eligible ((2*m+1)%39)) (t : R) (h : t^2-5*t+16=0) :
    t*(t^2)^m=5-t :=
  MO497120InertFiber.inert_root_of_euler m pr hp (eligible_euler m pr hp res) t h

theorem vanishing (j u : R) (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (res : eligible ((2*m+1)%39)) (hj : H j=0) (unit : (D:R)*u=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0) :
    atDegree (ek j a) (ek j b) m m=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := pr.1;omega : m≠0)
  have eu := eligible_euler (k+1) pr hp res
  rw [Lean.Grind.Semiring.pow_succ] at eu
  exact MO497120ShortTransport.integral_vanishing j u (-((-39:R)^k)) (k+1)
    pr hp hj unit (by grind) quad (eligible_root _ pr hp res)

end MO497120EligibleVanishing

namespace MO497120CMClass
variable {R : Type} [Lean.Grind.CommRing R]
def fiber (t : R) := 81*t^4-81*t^3+9*t^2-9*t+1
def invI (t : R) := 9*t^4-12*t^3+30*t^2-12*t+1
def denom (t : R) := t^6*(1-t)^3*(1-9*t)
def homogeneousClass (a b : R) :=
  a^4+331531596*a^3*b-429878960946*a^2*b^2+
    109873509788637459*a*b^3+20919104368024767633*b^4
set_option maxHeartbeats 4000000 in
theorem factorization (t : R) :
    homogeneousClass (invI t ^ 3) (denom t) =
      fiber t * ((1)*t^0 + (-135)*t^1 + (8640)*t^2 + (-348768)*t^3 + (9966348)*t^4 + (-214501581)*t^5 + (3943368387)*t^6 + (-85587328404)*t^7 + (2451369963834)*t^8 + (-66847014708930)*t^9 + (1436862428356509)*t^10 + (-23684773832956971)*t^11 + (303263665810850430)*t^12 + (-3064983222108535056)*t^13 + (24746184198628337502)*t^14 + (-160743438976621472505)*t^15 + (841843984177366009506)*t^16 + (-3544195935011726512287)*t^17 + (11895304587627010466259)*t^18 + (-31429178894880941990571)*t^19 + (64930926151265946998877)*t^20 + (-110554926045835102057854)*t^21 + (201793278528400717787373)*t^22 + (-534274557147579117432573)*t^23 + (1590237308487593773061460)*t^24 + (-3962884434200736620508324)*t^25 + (7739582061054869670336867)*t^26 + (-11962341713593266708839616)*t^27 + (14938318410198618162834045)*t^28 + (-15327945659914454098533348)*t^29 + (13037825009897486987592744)*t^30 + (-9190632682885385583560583)*t^31 + (5324161651619109218786853)*t^32 + (-2498615172139531000383576)*t^33 + (932642675503023348220329)*t^34 + (-270692757822138985305891)*t^35 + (59063048189755351651179)*t^36 + (-8981354365500779549865)*t^37 + (750172624168209608898)*t^38 + (-7579665659403563607)*t^39 + (1490468283802870218)*t^40 + (-201387996531216180)*t^41 + (14271844013922636)*t^42 + (-52301766015)*t^43 + (3486784401)*t^44) := by
  unfold homogeneousClass fiber invI denom
  grind

theorem classVanishing (t : R) (h : fiber t = 0) :
    homogeneousClass (invI t ^ 3) (denom t) = 0 := by
  rw [factorization, h]
  grind
theorem denominatorFactors (t : R) (h : fiber t = 0) :
    t*(9-9*t+81*t^2-81*t^3) = 1 ∧
    (1-t)*(9*t+81*t^3) = 1 ∧
    (1-9*t)*(-80+9*t-648*t^2+729*t^3) = 1 := by
  unfold fiber at h
  grind

theorem unitProduct (a b c u v w : R)
    (ha : a*u = 1) (hb : b*v = 1) (hc : c*w = 1) :
    (a^6*b^3*c)*(u^6*v^3*w) = 1 := by
  calc
    _ = (a*u)^6*(b*v)^3*(c*w) := by grind
    _ = 1 := by rw [ha,hb,hc]; grind

theorem denominatorUnit (t : R) (h : fiber t = 0) :
    ∃ v, denom t * v = 1 := by
  obtain ⟨ha,hb,hc⟩ := denominatorFactors t h
  exact ⟨_, unitProduct _ _ _ _ _ _ ha hb hc⟩

theorem homogeneousScaling (a b u : R) (h : b*u = 1) :
    homogeneousClass (a*u) 1 = homogeneousClass a b * u^4 := by
  calc
    _ = homogeneousClass (a*u) (b*u) := by rw [h]
    _ = _ := by unfold homogeneousClass; grind

theorem actualClassRoot (t : R) (h : fiber t = 0) :
    ∃ j, j*denom t = invI t ^ 3 ∧ homogeneousClass j 1 = 0 := by
  obtain ⟨u,hu⟩ := denominatorUnit t h
  refine ⟨invI t ^ 3*u, ?_, ?_⟩
  · calc
      _ = invI t ^ 3*(denom t*u) := by grind
      _ = _ := by rw [hu]; grind
  · rw [homogeneousScaling _ _ _ hu, classVanishing t h]; grind

-- At an eligible prime two double roots appear in the class polynomial.
-- A squarefree supersingular polynomial cannot in general contain H itself.
theorem collision19 (x : Int) :
    19 ∣ homogeneousClass x 1 - ((x+1)*(x+12))^2 := by
  refine ⟨(331531596-26)/19*x^3+((-429878960946-193)/19)*x^2+
     ((109873509788637459-312)/19)*x+(20919104368024767633-144)/19,?_⟩
  unfold homogeneousClass
  grind

end MO497120CMClass

namespace MO497120ChartMiddle
open MO497120ShortScaling
variable {R : Type} [Lean.Grind.CommRing R]

-- Quadratic twists already scale this coefficient over the base ring.
theorem twist_weight (a b s : R) (n k : Nat) :
    atDegree (s^2*a) (s^3*b) n k = s^k * atDegree a b n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [atDegree,Lean.Grind.Semiring.pow_zero] <;> grind
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ k =>
      cases k with
      | zero => exact ih 1
      | succ k =>
        cases k with
        | zero => simp only [atDegree,ih,Lean.Grind.Semiring.pow_zero]; grind
        | succ k =>
          simp only [atDegree]
          rw [ih (k+3), ih (k+1), ih k]
          simp only [Lean.Grind.Semiring.pow_succ]
          grind only

theorem cross_scale (a b c d s r : R) (n k : Nat)
    (h1 : s^2*c=r^2*a) (h2 : s^3*d=r^3*b) :
    s^k * atDegree c d n k = r^k * atDegree a b n k := by
  rw [← twist_weight, ← twist_weight, h1, h2]

theorem remove_unit (x r v : R) (m : Nat) (hr : r*v=1) (h : r^m*x=0) : x=0 := by
  have hv : r^m*v^m=1 := by
    induction m with
    | zero => simp only [Lean.Grind.Semiring.pow_zero]; grind
    | succ m ih => simp only [Lean.Grind.Semiring.pow_succ]; grind
  calc
    x = v^m*(r^m*x) := by grind
    _ = 0 := by rw [h]; grind

open MO497120CubicTransport in
theorem chart_ratio (t j : R) (hj : j*MO497120CMClass.denom t=MO497120CMClass.invI t ^3)
    :
    27*b t^2*j = 4*a t^3*(1728-j) := by
  have hd := short_discriminant t
  have hdisc : 4*a t^3+27*b t^2= -136048896 * MO497120CMClass.denom t := by unfold MO497120CMClass.denom; grind only
  have ha : a t= -27 * MO497120CMClass.invI t := short_invariant t
  grind only

theorem transfer (a b c d j D w v : R) (m : Nat)
    (ratio : 27*b^2*j=4*a^3*(1728-j))
    (hc : c*(1728-j)=3*D^4*j) (hd : d*(1728-j)=2*D^6*j)
    (hw : (1728-j)*w=1) (hv : (2*D^2*a)*v=1)
    (van : atDegree c d m m=0) : atDegree a b m m=0 := by
  have e1 : (3*b)^2*c=(2*D^2*a)^2*a := by
    calc
      _ = D^4*(27*b^2*j)*w := by grind
      _ = _ := by rw [ratio]; grind
  have e2 : (3*b)^3*d=(2*D^2*a)^3*b := by
    calc
      _ = 2*b*D^6*(27*b^2*j)*w := by grind
      _ = _ := by rw [ratio]; grind
  have rel := cross_scale a b c d (3*b) (2*D^2*a) m m e1 e2
  rw [van] at rel
  apply remove_unit _ _ _ m hv
  grind

local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast
open MO497120IntegralLoop
private def divided (x y : R) :=
  x^3+x^2*y+x*y^2+y^3+331531596*(x^2+x*y+y^2)-429878960946*(x+y)+109873509788637459

-- H(j)=0 and a unit D give inverses of both j and 1728-j, via integral certificates.
theorem chart_units (j u : R) (hj : H j=0) (hu : (D:R)*u=1) :
    (∃ v:R, j*v=1) ∧ (∃ v:R, (1728-j)*v=1) := by
  have bridge (y : R) : (j-y)*divided j y = -H y := by unfold H divided at *; grind only
  have d3 : (D:R)^3*u^3=1 := by grind
  have z : H (0:R)*32555872543181521364159274133816584527923091261212253142062757729=(D:R)^3 := by unfold H D; grind only
  have w : H (1728:R)*3224504398026583169931285342965493879049923619630337781702193953=(D:R)^3 := by unfold H D; grind only
  constructor
  · refine ⟨-(divided j 0)*32555872543181521364159274133816584527923091261212253142062757729*u^3,?_⟩
    have e := bridge 0
    grind only
  · refine ⟨divided j 1728*3224504398026583169931285342965493879049923619630337781702193953*u^3,?_⟩
    have e := bridge 1728
    grind only

-- Vanishing on the actual short cubic attached to a root of the CM parameter quartic.
theorem actual_chart (t u : R) (m : Nat) (fiber : MO497120CMClass.fiber t=0)
    (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (eligible : MO497120Gauss39.eligible ((2*m+1)%39))
    (hu : (D:R)*u=1)
    (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0) :
    atDegree (MO497120CubicTransport.a t) (MO497120CubicTransport.b t) m m=0 := by
  obtain ⟨j,hj,hclass⟩ := MO497120CMClass.actualClassRoot t fiber
  have hc : H j=0 := by unfold H; unfold MO497120CMClass.homogeneousClass at hclass; grind only
  obtain ⟨⟨ji,hji⟩,⟨w,hw⟩⟩ := chart_units j u hc hu
  obtain ⟨di,hdi⟩ := MO497120CMClass.denominatorUnit t fiber
  let I := MO497120CMClass.invI t
  have hi : I*(I^2*ji*di)=1 := by
    calc
      _ = MO497120CMClass.invI t ^3*(ji*di) := by dsimp [I]; grind only
      _ = _ := by rw [← hj]; grind
  have h27 : (27:R)*(325856992283508355350867459:R)=(D:R) := by unfold D; grind only
  have h2 : (2:R)*(-((m:Int):R))=1 := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at hp
    simp only [Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_one] at hp
    grind
  have ha : MO497120CubicTransport.a t= -27*I := MO497120CubicTransport.short_invariant t
  have hunit : ∃ y:R, (2*(D:R)^2*MO497120CubicTransport.a t)*y=1 := by
    refine ⟨(-((m:Int):R))*u^2*(-325856992283508355350867459*u)*(I^2*ji*di),?_⟩
    rw [ha]
    grind
  obtain ⟨y,hy⟩ := hunit
  have can := canonical_start j (0:R) hc
  have eq : evModel j (0:R) start = (ek j a,ek j b) := by
    simp only [evModel,start,el,liftK]; congr 1 <;> grind
  rw [eq] at can
  apply transfer _ _ _ _ j (D:R) w y m (chart_ratio t j hj) can.1 can.2 hw hy
  exact MO497120EligibleVanishing.vanishing j u m pr hp eligible hc hu quad

end MO497120ChartMiddle

namespace MO497120PlanePeriod
open MO497120PlaneShear MO497120PlaneShear.Expr
open MO497120CubicExpansion (layer)
open MO497120OrdinaryQuotient
open MO497120PlaneCover (power)
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

def xyz : Expr R := mul x (mul y z)
def kernelExpr : Expr R := mul (add x (add y z)) (add (mul x y) (add (mul x z) (mul y z)))
def plane (t : R) := add xyz (mul (con (-t)) kernelExpr)

-- The displaced lattice index of the normalized Laurent coefficient.
def sample (d n h : Nat) : Test R := fun i j _ =>
  ((layer h (2*(d:Int)-i-j-2*n) ((d:Int)-i-n)):R)

private theorem one_step (d n h i j k : Nat) :
    run (kernelExpr : Expr R) (sample d n h) i j k = sample (R:=R) d (n+1) (h+1) i j k := by
  simp only [kernelExpr,run,sample,← MO497120CubicExpansion.layer_next,
    MO497120CubicExpansion.pos,MO497120CubicExpansion.neg,Int.natCast_add,Int.cast_ofNat_Int,
    Lean.Grind.Ring.intCast_add]
  grind only

private theorem xyz_step (d n h i j k : Nat) :
    run (xyz : Expr R) (sample d n h) i j k = sample (R:=R) d (n+1) h i j k := by
  simp only [xyz,run,sample,Int.natCast_add,Int.cast_ofNat_Int];grind only

private theorem run_rows (e : Expr R) (n : Nat) (f : Nat → Test R) :
    run e (fun i j k => row n (fun h => f h i j k)) =
      fun i j k => row n (fun h => run e (f h) i j k) := by
  induction e generalizing f with
  | con a =>
    funext i j k
    have h := row_linear n a (0:R) (fun h=>f h i j k) (fun _=>(0:R))
    simpa only [run,Lean.Grind.Semiring.zero_mul,Lean.Grind.AddCommMonoid.add_zero] using h.symm
  | x | y | z => rfl
  | add a b ha hb =>
    funext i j k
    simp only [run,ha,hb]
    have e := row_linear n (1:R) 1 (fun h=>run a (f h) i j k) (fun h=>run b (f h) i j k)
    simpa only [Lean.Grind.Semiring.one_mul] using e.symm
  | mul a b ha hb => simp only [run,hb,ha]

private theorem run_scale (e : Expr R) (s:R) (f : Test R) :
    run e (fun i j k=>s*f i j k)= fun i j k=>s*run e f i j k := by
  induction e generalizing f with
  | con a => funext i j k; simp only [run];grind only
  | x | y | z => rfl
  | add a b ha hb => funext i j k; simp only [run,ha,hb];grind only
  | mul a b ha hb => simp only [run,hb,ha]

private theorem plane_congr (t:R) (f g : Test R) (i j k : Nat)
    (eq : ∀ a b c, a+b+c=i+j+k+3 → f a b c=g a b c) :
    run (plane t) f i j k=run (plane t) g i j k := by
  simp only [plane,xyz,kernelExpr,run]
  grind

theorem plane_expand (t:R) (n d i j k : Nat) (h : i+j+k+3*n=3*d) :
    run (power (plane t) n) (MO497120PlaneShear.diag d) i j k =
      row n (fun a => (-t)^a*sample d n a i j k) := by
  induction n generalizing i j k with
  | zero =>
    rw [row_zero 0];simp only [power,run,MO497120PlaneShear.diag,sample,layer,
      MO497120CubicExpansion.iter, MO497120CubicExpansion.delta,Lean.Grind.Semiring.pow_zero]
    split <;> split <;> simp only [Lean.Grind.Ring.intCast_one,Lean.Grind.Ring.intCast_zero] <;> grind
  | succ n ih =>
    change run (plane t) (run (power (plane t) n) _) i j k=_
    rw [plane_congr t _ (fun a b c => row n (fun l => (-t)^l*sample d n l a b c)) i j k
      (fun a b c eq => ih a b c (by omega))]
    rw [run_rows (plane t) n (fun l a b c => (-t)^l*sample d n l a b c)]
    simp only [run_scale]
    rw [row_succ]
    have e := row_linear n (1:R) 1
      (fun a => (-t)^a*sample d (n+1) a i j k)
      (fun a => (-t)^(a+1)*sample d (n+1) (a+1) i j k)
    simp only [Lean.Grind.Semiring.one_mul] at e
    rw [← e]
    apply row_eq
    intro a _
    change (-t)^a*(run xyz _ i j k + (-t)*run kernelExpr _ i j k)=_
    rw [one_step,xyz_step,Lean.Grind.Semiring.pow_succ]; grind only

def zagier (n : Nat) := MO497120PrimeChoose.sumBelow (n+1) (fun k =>
  (MO497120PrimeChoose.choose n k:Int)^2*(MO497120PrimeChoose.choose (2*k) k:Int))
def period (p : Nat) (t : R) := MO497120QuotientHasse.partialSum (fun a=>t^a*(zagier a:R)) p

theorem plane_period (p : Nat) (t : R) (pr : MO497120PrimeChoose.Prime p)
    (char : ((p:Int):R)=0) :
    middle (p-1) (power (plane t) (p-1))=period p t := by
  unfold middle
  rw [plane_expand _ _ _ _ _ _ (by omega)]
  have h : p-1+1=p := by have := pr.1;omega
  unfold row period
  rw [h]
  apply congrSum
  intro a ha
  have sign := MO497120PrimeChoose.signed_choose_sub_one p a pr ha
  have hz := MO497120InertFiber.cast_vanish _ char _ sign
  simp only [Lean.Grind.Ring.intCast_sub,Lean.Grind.Ring.intCast_mul,
    Lean.Grind.Ring.intCast_pow,Lean.Grind.Ring.intCast_neg,Lean.Grind.Ring.intCast_one] at hz
  have hw : sample (R:=R) (p-1) (p-1) a 0 0 0 = (zagier a:R) := by
    unfold sample
    rw [show (2*(↑(p-1):Int)-↑(0:Nat)-↑(0:Nat)-2*↑(p-1))=0 by grind,
      show ((↑(p-1):Int)-↑(0:Nat)-↑(p-1))=0 by grind]
    exact congrArg (fun z:Int => (z:R)) (MO497120CubicChooseBridge.balanced_prime_choose a)
  dsimp only
  rw [hw,show -t=(-1:R)*t by grind,Lean.Grind.CommSemiring.mul_pow]
  unfold MO497120BinomialODE.C
  grind

end MO497120PlanePeriod

namespace MO497120ChartScalar
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

theorem nat_frobenius (p : Nat) (pr : MO497120PrimeChoose.Prime p) (hp : ((p:Int):R)=0) (n : Nat) :
    (((n:Int):R))^p=((n:Int):R) := by
  induction n with
  | zero =>
    have e := MO497120InertFiber.freshman p pr hp (0:R) 1
    simp only [Lean.Grind.AddCommMonoid.zero_add] at e
    simp only [Int.natCast_zero,Lean.Grind.Ring.intCast_zero]; grind only
  | succ n ih =>
    rw [Int.natCast_succ,Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_one,
      MO497120InertFiber.freshman p pr hp,ih,MO497120InertFiber.one_power]
theorem six (m : Nat) (pr : MO497120PrimeChoose.Prime (2*m+1)) (hp : (((2*m+1:Nat):Int):R)=0)
    (u:R) (hu : 6*u=1) : (6:R)^(2*m)=1 := by
  have h : (6:R)^(2*m+1)=6 := by
    have v := nat_frobenius (2*m+1) pr hp 6
    have c : (((6:Nat):Int):R)=(6:R) := by grind only
    rwa [c] at v
  rw [Lean.Grind.Semiring.pow_succ] at h
  calc
    _ = ((6:R)^(2*m)*6)*u := by rw [Lean.Grind.Semiring.mul_assoc,hu]; grind only
    _ = 1 := by rw [h,hu]
end MO497120ChartScalar

namespace MO497120GeometricPeriod
open MO497120PlaneShear MO497120PlaneShear.Expr MO497120PlaneCoordinates MO497120PlaneCover
open MO497120CubicTransport
variable {R : Type} [Lean.Grind.CommRing R]
local instance {T : Type} [Lean.Grind.Ring T] : IntCast T := Lean.Grind.Ring.intCast

abbrev plane (t : R) := MO497120PlanePeriod.plane t

theorem chart_form (t : R) (f : Test R) (i j k : Nat) :
    run (chartMap t (cover (l t) (m t) (n t))) f i j k =
      (4*t^2)*run (plane t) f i j k := by
  simp only [chartMap,cover,sy,sz,shearYZ,shearZX,shearZY,swapXY,swapXZ,sx,subX,run,plane,MO497120PlanePeriod.plane,MO497120PlanePeriod.xyz,MO497120PlanePeriod.kernelExpr,l,m,n]
  grind only

private theorem map_mul (t : R) (e f : Expr R) :
    chartMap t (mul e f)=mul (chartMap t e) (chartMap t f) := by
  simp only [chartMap,sy,sz,shearYZ,shearZX,shearZY,swapXY,swapXZ,sx,subX]

theorem chart_power (t : R) (n₀ : Nat) (f : Test R) :
    run (chartMap t (power (cover (l t) (m t) (n t)) n₀)) f =
      fun i j k => (4*t^2)^n₀*run (power (plane t) n₀) f i j k := by
  induction n₀ with
  | zero => funext i j k; simp only [power,chartMap,sy,sz,shearYZ,shearZX,shearZY,
      swapXY,swapXZ,sx,subX,run,Lean.Grind.Semiring.pow_zero];grind only
  | succ n₀ ih =>
    funext i j k; simp only [power,map_mul,run,chart_form,ih,run_scale,Lean.Grind.Semiring.pow_succ]
    grind only

theorem middle_comparison (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) :
    (4*t^2)^(2*m₀)*middle (2*m₀) (power (plane t) (2*m₀)) =
      t^(2*m₀)*((-2*t)^(2*m₀)*binary (l t) (m t) (n t)
        (MO497120OrdinaryQuotient.weight (2*m₀)) m₀ 0) := by
  have e:=chart_covariance t _ pr hp (power (cover (l t) (m t) (n t)) (2*m₀))
  simp only [Nat.add_sub_cancel,middle_cover _ _ _ _ pr hp] at e
  change run _ (diag _) 0 0 0=_ at e
  rw [chart_power] at e;exact e

private theorem pow_double (a : R) (m : Nat) : a^(2*m)=(a^2)^m := by
  induction m with
  | zero => simp only [Nat.mul_zero,Lean.Grind.Semiring.pow_zero]
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega]
    simp only [Lean.Grind.Semiring.pow_succ,ih]; grind only

private theorem cancel_common (a u x y : R) (m : Nat) (unit : a*u=1)
    (h : a^m*x=a^m*y) : x=y := by
  have z := MO497120ChartMiddle.remove_unit (x-y) a u m unit (by grind only)
  grind only

private theorem unit_four (a b c : R) (h : a*b=1) (k : 2*c=1) :
    (4*a^4)*(c^2*b^4)=1 := by
  calc _ = (2*c)^2*(a*b)^4 := by grind only
       _ = 1 := by rw [h,k];grind only

private theorem unit_short (a b c : R) (k : 3*c=1) (h : a*b=1) :
    (81*a^2)*(c^4*b^2)=1 := by
  calc _ = (3*c)^4*(a*b)^2 := by grind only
       _ = 1 := by rw [h,k];grind only

-- The chart has H_short = 6^(p−1) A_p; the displayed units suffice for cancellation.
theorem actual_comparison (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) (ti li v w : R)
    (ht : t*ti=1) (hl : l t*li=1) (h₂ : 2*v=1) (h₃ : 3*w=1) :
    MO497120ShortScaling.atDegree (a t) (b t) m₀ m₀ =
      (6:R)^(2*m₀)*MO497120PlanePeriod.period (2*m₀+1) t := by
  let P := middle (2*m₀) (power (plane t) (2*m₀))
  let B := binary (l t) (m t) (n t) (MO497120OrdinaryQuotient.weight (2*m₀)) m₀ 0
  let H := MO497120ShortScaling.atDegree (a t) (b t) m₀ m₀
  have e := MO497120ChartCoefficient.chart_comparison t m₀ pr hp
  change (9*l t)^(2*m₀)*H=(729*l t^2)^m₀*B at e
  have h : H=(9:R)^m₀*B := by
    apply cancel_common (81*l t^2) (w^4*li^2) _ _ m₀ (unit_short _ _ _ h₃ hl)
    rw [pow_double,show (9*l t)^2=81*l t^2 by grind only,
        show 729*l t^2=(81*l t^2)*9 by grind only,Lean.Grind.CommSemiring.mul_pow (81*l t^2) 9] at e
    grind only
  have g:=middle_comparison t m₀ pr hp
  change (4*t^2)^(2*m₀)*P=t^(2*m₀)*((-2*t)^(2*m₀)*B) at g
  have b : B=(4:R)^m₀*P := by
    apply cancel_common (4*t^4) (v^2*ti^4) _ _ m₀ (unit_four _ _ _ ht h₂)
    simp only [pow_double] at g
    have left : (4*t^2)^2=(4*t^4)*4 := by grind only
    have right : t^2*(-2*t)^2=4*t^4 := by grind only
    rw [left,Lean.Grind.CommSemiring.mul_pow] at g
    have eq := congrArg (fun x : R => x^m₀) right
    rw [Lean.Grind.CommSemiring.mul_pow] at eq
    grind only
  have period := MO497120PlanePeriod.plane_period (2*m₀+1) t pr hp
  change P=MO497120PlanePeriod.period (2*m₀+1) t at period
  change H=_
  rw [h,b,←period,pow_double,show (6:R)^2=9*4 by grind only,
    Lean.Grind.CommSemiring.mul_pow];grind only

theorem short_equals_period (t : R) (m₀ : Nat) (pr : MO497120PrimeChoose.Prime (2*m₀+1))
    (hp : (((2*m₀+1:Nat):Int):R)=0) (ti li v w : R)
    (ht : t*ti=1) (hl : l t*li=1) (h₂ : 2*v=1) (h₃ : 3*w=1) :
    MO497120ShortScaling.atDegree (a t) (b t) m₀ m₀=MO497120PlanePeriod.period (2*m₀+1) t := by
  rw [actual_comparison t m₀ pr hp ti li v w ht hl h₂ h₃,
    MO497120ChartScalar.six m₀ pr hp (v*w) (by grind only)];grind only

open MO497120IntegralLoop in
theorem cm_period_zero (t u : R) (m₀ : Nat) (fiber : MO497120CMClass.fiber t=0)
    (pr : MO497120PrimeChoose.Prime (2*m₀+1)) (hp : (((2*m₀+1:Nat):Int):R)=0)
    (eligible : MO497120Gauss39.eligible ((2*m₀+1)%39))
    (hu : (D:R)*u=1) (quad : ∀ c d : R, ∃ z : R, z^2+c*z+d=0) :
    MO497120PlanePeriod.period (2*m₀+1) t=0 := by
  obtain ⟨v,hv⟩:=MO497120CMClass.denominatorUnit t fiber
  let ti := t^5*(1-t)^3*(1-9*t)*v
  let wi := t^6*(1-t)^2*(1-9*t)*v
  have ht : t*ti=1 := by dsimp [ti]; unfold MO497120CMClass.denom at hv;grind only
  have hw : (1-t)*wi=1 := by dsimp [wi]; unfold MO497120CMClass.denom at hv;grind only
  let v₂ := -((m₀:Int):R)
  have h₂ : (2:R)*v₂=1 := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int] at hp
    simp only [Lean.Grind.Ring.intCast_add,Lean.Grind.Ring.intCast_mul,Lean.Grind.Ring.intCast_one] at hp
    dsimp [v₂];grind
  have h₃ : (3:R)*(2932712930551575198157807131*u)=1 := by unfold D at hu;grind only
  have hl : l t*(-(v₂^2*ti*wi))=1 := by
    calc _ = (2*v₂)^2*(t*ti)*((1-t)*wi) := by unfold l;grind only
         _ = 1 := by rw [h₂,ht,hw];grind only
  rw [←short_equals_period _ _ pr hp _ _ _ _ ht hl h₂ h₃]
  exact MO497120ChartMiddle.actual_chart t u m₀ fiber pr hp eligible hu quad

end MO497120GeometricPeriod

namespace MO497120Nonsplit19

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fac n

def choose (n k : Nat) := fac n / (fac k * fac (n-k))

def domb (n : Nat) : Int :=
  ((List.range (n+1)).map (fun k =>
    choose n k ^ 2 * choose (2*k) k * choose (2*(n-k)) (n-k))).sum

-- Horner remainder modulo (X² - 11X + 1)², coefficients in ascending order.
def quartic (p : Int) (n : Nat) :=
  (List.range n).foldr (fun k (v : Int × Int × Int × Int) =>
    let (a,b,c,d) := v
    ((domb k-d)%p,(a+22*d)%p,(b-123*d)%p,(c+22*d)%p)) (0,0,0,0)

def traceSum (p : Nat) : Int :=
  let (a,b) := (List.range p).foldr (fun k (v : Int × Int) =>
    ((domb k-v.2)%(p*p:Int),(v.1+11*v.2)%(p*p:Int))) (0,0)
  (2*a+11*b)%(p*p:Int)

theorem nonsplit19 :
    (∀ x : Fin 19, (x.val*x.val + 19*11 + 1 - 11*x.val) % 19 ≠ 0) ∧
    quartic 19 19 = (0,0,0,0) ∧ traceSum 19 = 0 := by decide +kernel

def exactNorm (m : Nat) : Int :=
  let (a,b) := (List.range m).foldr (fun k (v : Int × Int) =>
    (domb k - v.2, v.1 + 11*v.2)) (0,0)
  a^2 + 11*a*b + b^2

theorem norm19Sharp : exactNorm 19 % (19^5) = 8 * 19^4 := by decide +kernel

end MO497120Nonsplit19

namespace MO497120InertChecks
open MO497120Nonsplit19 (domb choose)

def period (n : Nat) : Int :=
  ((List.range (n+1)).map (fun i => choose n i ^ 2 * choose (2*i) i)).sum

-- x=y/3 in the quartic y^4=3y^3-y²+3y-1. Coefficients are ascending.
def quarticPeriod (p : Nat) (third : Int) :=
  (List.range p).foldr (fun n (z : Int × Int × Int × Int) =>
    let (a,b,c,d) := z
    ((period n-third*d)%p,third*(a+3*d)%p,
     third*(b-d)%p,third*(c+3*d)%p)) (0,0,0,0)

-- Evaluate at both weighted roots by reducing modulo X²−11X+1.
def quadraticDomb (p : Nat) :=
  (List.range p).foldr (fun n (z : Int × Int) =>
    ((domb n-z.2)%(p^2:Int),(z.1+11*z.2)%(p^2:Int))) (0,0)

set_option maxRecDepth 4000 in
theorem inert_fibers :
    (3*13:Int)%19=1 ∧ quarticPeriod 19 13=(0,0,0,0) ∧ quadraticDomb 19=(0,0) ∧
    (3*21:Int)%31=1 ∧ quarticPeriod 31 21=(0,0,0,0) ∧ quadraticDomb 31=(0,0) := by
  decide +kernel

end MO497120InertChecks

namespace MO497120FourLoopExceptions
open MO497120InertChecks

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime7 : (3*5:Int)%7=1 ∧ quarticPeriod 7 5=(0,0,0,0) ∧ quadraticDomb 7=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime17 : (3*6:Int)%17=1 ∧ quarticPeriod 17 6=(0,0,0,0) ∧ quadraticDomb 17=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime19 : (3*13:Int)%19=1 ∧ quarticPeriod 19 13=(0,0,0,0) ∧ quadraticDomb 19=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime23 : (3*8:Int)%23=1 ∧ quarticPeriod 23 8=(0,0,0,0) ∧ quadraticDomb 23=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime29 : (3*10:Int)%29=1 ∧ quarticPeriod 29 10=(0,0,0,0) ∧ quadraticDomb 29=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime31 : (3*21:Int)%31=1 ∧ quarticPeriod 31 21=(0,0,0,0) ∧ quadraticDomb 31=(0,0) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem prime37 : (3*25:Int)%37=1 ∧ quarticPeriod 37 25=(0,0,0,0) ∧ quadraticDomb 37=(0,0) := by decide +kernel
end MO497120FourLoopExceptions

namespace MO497120UniformHasse

private theorem eligible_of_mixed_residue (r : ℕ) (hr : r < 39) (h₀ : r ≠ 0)
    (hmix : jacobiSym (r : ℤ) 3 = -jacobiSym (r : ℤ) 13) :
    MO497120Gauss39.eligible r := by
  interval_cases r <;> norm_num [MO497120Gauss39.eligible] at *

theorem eligible_of_mixed (p : ℕ) (hp : p.Prime)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13) :
    MO497120Gauss39.eligible (p % 39) := by
  have residue (b : ℕ) (hb : b ∣ 39) :
      jacobiSym ((p % 39 : ℕ) : ℤ) b = jacobiSym (p : ℤ) b := by
    apply jacobiSym.mod_left'
    simpa only [← Int.natCast_emod] using
      congrArg (fun n : ℕ => (n : ℤ)) (Nat.mod_mod_of_dvd p hb)
  have hnot : p % 39 ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero hz) with hc | rfl
    · omega
    · exact (by decide : ¬ Nat.Prime 39) hp
  apply eligible_of_mixed_residue _ (Nat.mod_lt _ (by decide)) hnot
  rwa [residue 3 (by decide), residue 13 (by decide)]

private theorem roots_of_quadratic {K : Type*} [Field K] [IsAlgClosed K]
    (c d : K) : ∃ z : K, z ^ 2 + c * z + d = 0 := by
  open Polynomial in
  let f : K[X] := X ^ 2 + C c * X + C d
  have hf : f.natDegree = 2 := by
    simpa [f] using Polynomial.natDegree_quadratic
      (b := c) (c := d) (a := 1) (one_ne_zero : (1 : K) ≠ 0)
  have hf₀ : f ≠ 0 := by
    intro hz
    simp [hz] at hf
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root f (by
    rw [Polynomial.degree_eq_natDegree hf₀, hf]
    decide)
  exact ⟨z, by simpa [f, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow] using hz⟩

private theorem denominator_nonzero {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (hp : 37 < p) : (MO497120IntegralLoop.D : K) ≠ 0 := by
  have cast_ne (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : K) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff K p]
    exact fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hn hd)
  have h (n : ℕ) (hn : 0 < n) (hlt : n ≤ 37) : (n : K) ≠ 0 :=
    cast_ne n hn (lt_of_le_of_lt hlt hp)
  rw [MO497120IntegralVanishing.denominator_factors]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (h 3 (by decide) (by decide)))
      (pow_ne_zero _ (h 7 (by decide) (by decide)))) (h 13 (by decide) (by decide)))
      (pow_ne_zero _ (h 17 (by decide) (by decide))))
      (pow_ne_zero _ (h 19 (by decide) (by decide))))
      (pow_ne_zero _ (h 23 (by decide) (by decide)))) (h 29 (by decide) (by decide)))
      (h 31 (by decide) (by decide))) (h 37 (by decide) (by decide))

/-- Vanishing of the actual Hasse period, for either orientation of the mixed Jacobi
condition, at all good primes in an algebraically closed field of characteristic p. -/
theorem period_zero_large {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
    (hp : p.Prime) (hp37 : 37 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (t : K) (hfiber : MO497120CMClass.fiber (R := K) t = 0) :
    MO497120PlanePeriod.period (R := K) p t = 0 := by
  have he := eligible_of_mixed p hp hmix
  have hpcast : (((p : ℤ) : K)) = 0 := by
    simpa only [Int.cast_natCast] using CharP.cast_eq_zero K p
  have hD := denominator_nonzero (K := K) p hp37
  have hPrime : MO497120PrimeChoose.Prime p := ⟨hp.two_le, fun _ => (Nat.dvd_prime hp).1⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  subst p
  exact MO497120GeometricPeriod.cm_period_zero (R := K) t _ m hfiber hPrime hpcast he
    (mul_inv_cancel₀ hD) roots_of_quadratic

section SmallPrime
open MO497120InertChecks (quarticPeriod)
variable {K : Type} [Field K] (p : ℕ) [CharP K p]

private def evaluateQuartic (y : K) (z : ℤ × ℤ × ℤ × ℤ) : K :=
  (z.1 : K) + y*z.2.1 + y^2*z.2.2.1 + y^3*z.2.2.2

private def quarticStep (p : ℕ) (third : ℤ) (n : ℕ)
    (z : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ((MO497120InertChecks.period n-third*z.2.2.2)%p,third*(z.1+3*z.2.2.2)%p,
   third*(z.2.1-z.2.2.2)%p,third*(z.2.2.1+3*z.2.2.2)%p)

private theorem emod_cast (a : ℤ) : ((a % p : ℤ) : K) = (a : K) := by
  have h := congrArg (fun x : ℤ => (x : K)) (Int.emod_add_mul_ediv a (p : ℤ))
  simpa [CharP.cast_eq_zero K p] using h

private theorem step_value (t : K) (ht : MO497120CMClass.fiber (R := K) t = 0)
    (third : ℤ) (hthird : (3 * third : ℤ) % p = 1) (n : ℕ)
    (z : ℤ × ℤ × ℤ × ℤ) :
    evaluateQuartic (3*t) (quarticStep p third n z) =
      (MO497120InertChecks.period n : K) + t * evaluateQuartic (3*t) z := by
  have h := congrArg (fun x : ℤ => (x : K)) hthird
  simp only [emod_cast p, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at h
  change (3 : K)*third=1 at h
  have ht' : 81*t^4-81*t^3+9*t^2-9*t+1=0 := ht
  simp only [evaluateQuartic, quarticStep, emod_cast p, Int.cast_mul, Int.cast_add,
    Int.cast_sub, Int.cast_ofNat]
  linear_combination
    (t * z.1 + 3*t^2*z.2.1 + 9*t^3*z.2.2.1 + 27*t^4*z.2.2.2) * h -
    (third : K) * (z.2.2.2 : K) * ht'

private theorem fold_value (t : K) (ht : MO497120CMClass.fiber (R := K) t = 0)
    (third : ℤ) (hthird : (3 * third : ℤ) % p = 1) (l : List ℕ) (n : ℕ)
    (hl : l = List.range' n l.length) :
    t^n * evaluateQuartic (3*t) (l.foldr (quarticStep p third) (0,0,0,0)) =
      (l.map (fun i => t^i * (MO497120InertChecks.period i : K))).sum := by
  induction l generalizing n with
  | nil => simp [evaluateQuartic]
  | cons i l ih =>
    simp [List.range'_succ] at hl
    obtain ⟨rfl, hl⟩ := hl
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, step_value p t ht third hthird,
      mul_add, ← mul_assoc, ← pow_succ, ih _ hl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem period_matches_small : ∀ n : Fin 37,
    MO497120PlanePeriod.zagier n.val = MO497120InertChecks.period n.val := by
  decide +kernel

private theorem partialSum_eq_sum (g : ℕ → K) (n : ℕ) :
    MO497120QuotientHasse.partialSum g n = ((List.range n).map g).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MO497120QuotientHasse.partialSum, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private theorem period_zero_small (hp : p ≤ 37) (t : K)
    (ht : MO497120CMClass.fiber (R := K) t = 0)
    (third : ℤ) (hthird : (3 * third : ℤ) % p = 1)
    (hq : quarticPeriod p third = (0,0,0,0)) :
    MO497120PlanePeriod.period (R := K) p t = 0 := by
  have h := fold_value p t ht third hthird (List.range p) 0 (by
    simp [List.range_eq_range'])
  change (t^0 * evaluateQuartic (3*t) (quarticPeriod p third)) = _ at h
  simp only [hq, evaluateQuartic, Int.cast_zero, mul_zero, add_zero] at h
  rw [MO497120PlanePeriod.period, partialSum_eq_sum, h]
  congr 1
  apply List.map_congr_left
  intro n hn
  have hn' := List.mem_range.mp hn
  have heq := period_matches_small ⟨n, lt_of_lt_of_le hn' hp⟩
  exact congrArg (fun z : ℤ => t ^ n * (z : K)) heq

private theorem small_certificate (r : ℕ) (h₃ : 3 < r) (h₃₇ : r ≤ 37)
    (hr : r.Prime) (he : MO497120Gauss39.eligible (r % 39)) :
    ∃ third : ℤ, (3 * third : ℤ) % r = 1 ∧ quarticPeriod r third = (0,0,0,0) := by
  have possible : r = 7 ∨ r = 17 ∨ r = 19 ∨ r = 23 ∨ r = 29 ∨ r = 31 ∨ r = 37 := by
    interval_cases r <;> norm_num [MO497120Gauss39.eligible] at * <;> exact absurd hr (by decide)
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, MO497120FourLoopExceptions.prime7.1, MO497120FourLoopExceptions.prime7.2.1⟩
  · exact ⟨6, MO497120FourLoopExceptions.prime17.1, MO497120FourLoopExceptions.prime17.2.1⟩
  · exact ⟨13, MO497120FourLoopExceptions.prime19.1, MO497120FourLoopExceptions.prime19.2.1⟩
  · exact ⟨8, MO497120FourLoopExceptions.prime23.1, MO497120FourLoopExceptions.prime23.2.1⟩
  · exact ⟨10, MO497120FourLoopExceptions.prime29.1, MO497120FourLoopExceptions.prime29.2.1⟩
  · exact ⟨21, MO497120FourLoopExceptions.prime31.1, MO497120FourLoopExceptions.prime31.2.1⟩
  · exact ⟨25, MO497120FourLoopExceptions.prime37.1, MO497120FourLoopExceptions.prime37.2.1⟩

end SmallPrime

/-- Exact mixed-Jacobi condition, including all eligible primes dividing the certificate
denominator. -/
theorem period_zero {K : Type} [Field K] [IsAlgClosed K] (p : ℕ) [CharP K p]
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (t : K) (hfiber : MO497120CMClass.fiber (R := K) t = 0) :
    MO497120PlanePeriod.period (R := K) p t = 0 := by
  by_cases h : 37 < p
  · exact period_zero_large p hp h hmix t hfiber
  · have hle := le_of_not_gt h
    obtain ⟨third, hthird, hq⟩ := small_certificate p hp3 hle hp (eligible_of_mixed p hp hmix)
    exact period_zero_small p hle t hfiber third hthird hq

end MO497120UniformHasse

namespace MO497120HasseDescent
open Polynomial

noncomputable def fiberPolynomial (K : Type) [Field K] : K[X] :=
  C 81 * X^4 - C 81 * X^3 + C 9 * X^2 - C 9 * X + 1

noncomputable def periodPolynomial (K : Type) [Field K] (n : ℕ) : K[X] :=
  MO497120QuotientHasse.partialSum (fun i => C (MO497120PlanePeriod.zagier i : K) * X^i) n

private theorem eval_fiber {K : Type} [Field K] (x : K) :
    (fiberPolynomial K).eval x = MO497120CMClass.fiber (R := K) x := by
  simp only [fiberPolynomial, MO497120CMClass.fiber, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]

private theorem eval_period {K : Type} [Field K] (n : ℕ) (x : K) :
    (periodPolynomial K n).eval x = MO497120PlanePeriod.period (R := K) n x := by
  induction n with
  | zero => simp [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum]
  | succ n ih =>
    simp only [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum,
      eval_add, eval_mul, eval_C, eval_pow, eval_X] at *
    rw [ih, mul_comm]

private theorem root_simple {K : Type} [Field K] (h351 : (351 : K) ≠ 0) {x : K}
    (h : (fiberPolynomial K).IsRoot x) : ¬ (derivative (fiberPolynomial K)).IsRoot x := by
  intro hd
  have hf : 81*x^4-81*x^3+9*x^2-9*x+1 = 0 := (eval_fiber x).symm.trans h
  have hdf : 324*x^3-243*x^2+18*x-9 = 0 := by
    simp only [IsRoot, fiberPolynomial, derivative_add, derivative_sub, derivative_C_mul,
      derivative_X_pow, derivative_X, derivative_one, eval_add, eval_sub, eval_mul,
      eval_C, eval_pow, eval_X, eval_one, eval_zero] at hd
    linear_combination hd
  apply h351
  linear_combination (63+1116*x-1728*x^2)*hf + (-32-3*x-387*x^2+432*x^3)*hdf

private theorem fiber_dvd_over_closure {K : Type} [Field K] [IsAlgClosed K] (p : ℕ)
    [CharP K p] (hp : p.Prime) (hp3 : 3 < p) (h351 : (351 : K) ≠ 0)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13) :
    fiberPolynomial K ∣ periodPolynomial K p := by
  classical
  by_cases hg : periodPolynomial K p = 0
  · simp [hg]
  have hf : fiberPolynomial K ≠ 0 := by
    intro h
    have he := congrArg (fun f : K[X] => f.eval 0) h
    simp [fiberPolynomial] at he
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hf
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases hx : (fiberPolynomial K).IsRoot x
  · have hr : x ∈ (periodPolynomial K p).roots := by
      apply (mem_roots hg).mpr
      rw [IsRoot, eval_period]
      exact MO497120UniformHasse.period_zero p hp hp3 hmix x ((eval_fiber x).symm.trans hx)
    have hm : ¬ 1 < (fiberPolynomial K).rootMultiplicity x :=
      fun hm => root_simple h351 hx ((one_lt_rootMultiplicity_iff_isRoot hf).1 hm).2
    rw [count_roots]
    exact le_trans (Nat.le_of_not_gt hm) (Multiset.count_pos.mpr hr)
  · rw [count_roots, rootMultiplicity_eq_zero hx]
    exact Nat.zero_le _

/-- Divisibility over the base field, hence Hasse vanishing in its quartic quotient. -/
theorem fiber_dvd_period {K : Type} [Field K] (p : ℕ) [CharP K p]
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13) :
    fiberPolynomial K ∣ periodPolynomial K p := by
  let L := AlgebraicClosure K
  let e : K →+* L := algebraMap K L
  have : CharP L p := ⟨fun n => by
    rw [← map_natCast e n, ← map_zero e, e.injective.eq_iff]
    exact CharP.cast_eq_zero_iff K p n⟩
  have h13 : p ≠ 13 := by
    intro he
    subst p
    norm_num at hmix
  have h351 : (351 : L) ≠ 0 := by
    change (↑(351 : ℕ) : L) ≠ 0
    rw [ne_eq, CharP.cast_eq_zero_iff L p, show 351 = 3^3*13 by decide, hp.dvd_mul]
    rintro (h | h)
    · have h' := hp.dvd_of_dvd_pow h
      have h'' := Nat.le_of_dvd (by decide : 0 < 3) h'
      omega
    · exact h13 ((Nat.dvd_prime (by decide : Nat.Prime 13)).1 h |>.resolve_left hp.ne_one)
  have h := fiber_dvd_over_closure (K := L) p hp hp3 h351 hmix
  have hmap_fiber : (fiberPolynomial K).map e = fiberPolynomial L := by
    simp [fiberPolynomial, e, map_ofNat]
  have hmap_period (n : ℕ) : (periodPolynomial K n).map e = periodPolynomial L n := by
    induction n with
    | zero => simp [periodPolynomial, MO497120QuotientHasse.partialSum]
    | succ n ih =>
      simp only [periodPolynomial, MO497120QuotientHasse.partialSum, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.map_pow, map_X, map_intCast] at *
      rw [ih, Polynomial.map_intCast, C_eq_intCast]
  exact (Polynomial.map_dvd_map' e).1 (by rwa [hmap_fiber, hmap_period])


private theorem period_map {R S : Type} [CommRing R] [CommRing S]
    (e : R →+* S) (n : ℕ) (x : R) :
    e (MO497120PlanePeriod.period (R := R) n x) =
      MO497120PlanePeriod.period (R := S) n (e x) := by
  induction n with
  | zero => simp [MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum]
  | succ n ih =>
    simp only [MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum,
      map_add, map_mul, map_pow, map_intCast] at *
    rw [ih]

private theorem fiber_map {R S : Type} [CommRing R] [CommRing S]
    (e : R →+* S) (x : R) :
    e (MO497120CMClass.fiber (R := R) x) = MO497120CMClass.fiber (R := S) (e x) := by
  simp [MO497120CMClass.fiber, map_ofNat]

theorem period_zero_char_p_ring {R : Type} [CommRing R] (p : ℕ) [CharP R p]
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (x : R) (hx : MO497120CMClass.fiber (R := R) x = 0) :
    MO497120PlanePeriod.period (R := R) p x = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let e : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  have evf : (fiberPolynomial (ZMod p)).eval₂ e x = 0 := by
    simpa only [fiberPolynomial, MO497120CMClass.fiber, eval₂_add, eval₂_sub, eval₂_mul,
      eval₂_pow, eval₂_X, eval₂_C, eval₂_one, eval₂_ofNat, map_ofNat] using hx
  have evp (n : ℕ) :
      (periodPolynomial (ZMod p) n).eval₂ e x = MO497120PlanePeriod.period (R := R) n x := by
    induction n with
    | zero => simp [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum]
    | succ n ih =>
      simp only [periodPolynomial, MO497120PlanePeriod.period, MO497120QuotientHasse.partialSum,
        eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, map_intCast] at *
      rw [ih, ← C_eq_intCast, eval₂_C, map_intCast, mul_comm]
  obtain ⟨f, hf⟩ := fiber_dvd_period (K := ZMod p) p hp hp3 hmix
  rw [← evp, hf, eval₂_mul, evf, zero_mul]

/-- Arithmetic input A=p*k for the mixed-characteristic pullback. -/
theorem period_dvd_of_fiber_dvd {R : Type} [CommRing R] (p : ℕ)
    (hp : p.Prime) (hp3 : 3 < p)
    (hmix : jacobiSym (p : ℤ) 3 = -jacobiSym (p : ℤ) 13)
    (x : R) (hx : (p : R) ∣ MO497120CMClass.fiber (R := R) x) :
    (p : R) ∣ MO497120PlanePeriod.period (R := R) p x := by
  by_cases hunit : IsUnit (p : R)
  · exact hunit.dvd
  let I : Ideal R := Ideal.span {(p : R)}
  let q : R →+* R ⧸ I := Ideal.Quotient.mk I
  let : Fact p.Prime := ⟨hp⟩
  have : CharP (R ⧸ I) p := CharP.quotient R p hunit
  have he : q (MO497120CMClass.fiber (R := R) x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  rw [fiber_map] at he
  have h := period_zero_char_p_ring p hp hp3 hmix (q x) he
  rw [← period_map q] at h
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

end MO497120HasseDescent

namespace MO497120CMLocalPullback
variable {R : Type} [Lean.Grind.CommRing R]

def delta (x : R) := 1 - 10*x + 9*x^2
def fiber (x : R) := (delta x)^2 + 11*x*delta x + x^2
def invDelta (x : R) :=
  let u := 10 - 9*x
  delta x + 2*u*x - u^2*(delta x+11*x)

theorem fiber_quartic (x : R) :
    fiber x = 81*x^4-81*x^3+9*x^2-9*x+1 := by
  unfold fiber delta
  grind

-- Integral Bezout certificate. It applies in mixed characteristic and
-- on the nonreduced CM fiber as well as on its geometric points.
theorem fiber_bezout (x : R) :
    delta x * invDelta x = 1-(10-9*x)^2*fiber x := by
  unfold invDelta fiber delta
  grind

theorem inverse_on_residual_fiber (x p h : R) (hp : p^2 = 0)
    (hf : fiber x = p*h) :
    delta x * (invDelta x * (1+(10-9*x)^2*p*h)) = 1 := by
  have he := fiber_bezout x
  rw [hf] at he
  calc
    _ = (delta x*invDelta x)*(1+(10-9*x)^2*p*h) := by grind
    _ = 1 := by rw [he]; grind

private theorem inverse_power (d i : R) (hi : d*i=1) (n : Nat) :
    d^n*i^n=1 := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.pow_zero]; grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_succ]
    calc
      _ = (d^n*i^n)*(d*i) := by grind
      _ = 1 := by rw [ih,hi]; grind

-- The defect and cleared Frobenius relation are obtained from the two
-- arithmetic comparisons in Calderon's Lemma 2.4. No cusp inputs.
theorem local_pullback (m n : Nat) (d i p A B C D N k e t : R)
    (hi : d*i=1) (ha : A=p*k) (hD : D=d^n+p*t)
    (defect : d^m*B=A^2+p*C) (cleared : D*C=A*N+p*e) :
    B=p^2*(i^m*(k^2+i^n*(k*N+e-t*C))) := by
  have hC : d^n*C=p*(k*N+e-t*C) := by rw [hD,ha] at cleared; grind
  have cn : C=i^n*(p*(k*N+e-t*C)) := by
    calc
      C = (d^n*i^n)*C := by rw [inverse_power d i hi n]; grind
      _ = i^n*(d^n*C) := by grind
      _ = _ := by rw [hC]
  calc
    B = (d^m*i^m)*B := by rw [inverse_power d i hi m]; grind
    _ = i^m*(d^m*B) := by grind
    _ = _ := by rw [defect,ha,cn]; grind

theorem cm_pullback_mod_square (m n : Nat) (x p A B C D N k e t h : R)
    (hp : p^2=0) (hf : fiber x=p*h) (ha : A=p*k)
    (hD : D=(delta x)^n+p*t) (defect : (delta x)^m*B=A^2+p*C)
    (cleared : D*C=A*N+p*e) : B=0 := by
  have hB := local_pullback m n _ _ _ _ _ _ _ _ _ _ _
    (inverse_on_residual_fiber x p h hp hf) ha hD defect cleared
  rw [hp] at hB
  grind

private def coeffs (domb : Bool) : List Nat :=
  (List.range 7).map fun n =>
    ((List.range (n+1)).map fun j =>
      MO497120PrimeChoose.choose n j ^ 2 * MO497120PrimeChoose.choose (2*j) j *
        (if domb then MO497120PrimeChoose.choose (2*(n-j)) (n-j) else 1)).sum

private theorem coefficients7 :
    coeffs false = [1,3,15,93,639,4653,35169] ∧
    coeffs true = [1,4,28,256,2716,31504,387136] := by decide +kernel

private def eval (x : R) : List Nat → R
  | [] => 0
  | c :: rest => OfNat.ofNat c + x*eval x rest

def zagier7 (x : R) : R := eval x (coeffs false)
def domb7 (r : R) : R := eval r (coeffs true)

theorem zagier7_cm (x h : R) (hx : fiber x=7*h) :
    ∃ k : R, zagier7 x=7*k := by
  refine ⟨(1+5*x+2*x^2)*h+x+7*x^2+21*x^3+135*x^4+630*x^5+5001*x^6, ?_⟩
  have hp := fiber_quartic x
  unfold zagier7
  rw [coefficients7.1]
  simp only [eval]
  grind

-- Valid for any lift of the residual Domb parameter, across all residue
-- extensions. This fixed-prime result takes no arithmetic congruence as input.
theorem domb7_cm (r h : R) (hr : r^2-11*r+1=7*h) :
    ∃ k : R, domb7 r=49*k := by
  refine ⟨-113662907+1239872148*r +
    h*(775575792+292427720*r) + h^2*(140451900+8548496*r+387136*r^2), ?_⟩
  unfold domb7
  rw [coefficients7.2]
  simp only [eval]
  have cert : 1+4*r+28*r^2+256*r^3+2716*r^4+31504*r^5+387136*r^6 =
      49*(-113662907+1239872148*r) +
      7*(r^2-11*r+1)*(775575792+292427720*r) +
      (r^2-11*r+1)^2*(140451900+8548496*r+387136*r^2) := by grind
  rw [hr] at cert
  grind

end MO497120CMLocalPullback

namespace MO497120Trace
open OMA.S_mo_497120
variable {R : Type*} [CommRing R]

private theorem root_step (r : R) (h : r^2 = 11*r-1) (k : ℕ) :
    r^(k+2) = 11*r^(k+1)-r^k := by rw [pow_add, h, pow_succ]; ring

theorem trace (r s : R) (hs : r+s=11) (hr : r^2=11*r-1) (ht : s^2=11*s-1) (k : ℕ) :
    (v k : R) = r^k+s^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [v]; ring
  | one => simpa [v] using hs.symm
  | more k h0 h1 =>
    simp only [v, Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    rw [h0,h1,root_step r hr k,root_step s ht k]; ring

def transform (m : ℕ) (r : R) := ∑ k ∈ Finset.range m, (D k : R)*r^k

theorem weighted_trace (m : ℕ) (r s : R) (hs : r+s=11)
    (hr : r^2=11*r-1) (ht : s^2=11*s-1) :
    (∑ k ∈ Finset.range m, (D k : R)*(v k : R)) = transform m r + transform m s := by
  unfold transform
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by rw [trace r s hs hr ht k, mul_add])

theorem split17 :
    (94 : ZMod 289)^2 = 11*94-1 ∧ (206 : ZMod 289)^2 = 11*206-1 ∧
    (94 : ZMod 289)+206 = 11 ∧
    transform 17 (94 : ZMod 289) = 0 ∧ transform 17 (206 : ZMod 289) = 0 := by decide +kernel
end MO497120Trace

namespace MO497120CorrectionTransfer

open OMA.S_mo_497120
open MO497120CMLocalPullback (delta invDelta)

variable {R : Type} [CommRing R]

/-- The actual Domb polynomial with Calderon's denominators cleared. -/
def clearedDomb (p : ℕ) (x : R) : R :=
  ∑ k ∈ Finset.range p, (D k : R) * (-x)^k * delta x^(p-1-k)

def dombValue (p : ℕ) (r : R) : R :=
  ∑ k ∈ Finset.range p, (D k : R) * r^k

theorem cleared_eq (p : ℕ) (x i : R) (hi : delta x * i = 1) :
    delta x^(p-1) * dombValue p (-x*i) = clearedDomb p x := by
  unfold clearedDomb dombValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hle : k ≤ p-1 := by have := Finset.mem_range.mp hk; omega
  conv_lhs => rw [show p-1 = p-1-k+k by omega, pow_add, mul_pow]
  calc
    _ = (D k : R) * (-x)^k * delta x^(p-1-k) * (delta x*i)^k := by
      rw [mul_pow]
      ring
    _ = _ := by rw [hi, one_pow, mul_one]

/-- The arithmetic correction and cleared Frobenius relation imply the actual
modulo-square evaluation. The Hasse divisibility and the denominator inverse
are derived from the exact upstream prime condition and CM fiber. -/
theorem transfer (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (hj : jacobiSym p 3 = -jacobiSym p 13)
    (x C Df N e t : R) (hpsq : (p : R)^2 = 0)
    (hx : MO497120CMClass.fiber x = 0)
    (hDf : Df = delta x^p + (p : R)*t)
    (defect : clearedDomb p x = (MO497120PlanePeriod.period p x)^2 + (p : R)*C)
    (correction : Df*C = MO497120PlanePeriod.period p x*N + (p : R)*e) :
    dombValue p (-x*invDelta x) = 0 := by
  have hf : MO497120CMLocalPullback.fiber x = 0 := by
    rwa [MO497120CMLocalPullback.fiber_quartic]
  have hi : delta x * invDelta x = 1 := by
    rw [MO497120CMLocalPullback.fiber_bezout, hf, mul_zero, sub_zero]
  obtain ⟨k, hk⟩ := MO497120HasseDescent.period_dvd_of_fiber_dvd p pp (by omega) hj x
    (hx.symm ▸ dvd_zero (p : R))
  rw [← cleared_eq p x (invDelta x) hi] at defect
  have h := MO497120CMLocalPullback.local_pullback (p-1) p (delta x) (invDelta x)
    (p : R) (MO497120PlanePeriod.period p x) (dombValue p (-x*invDelta x)) C Df N k e t
    hi hk hDf defect correction
  simpa only [hpsq, zero_mul] using h

/-- The rational CM pullback parameter satisfies the upstream Lucas quadratic. -/
theorem lucas_root (x : R) (hx : MO497120CMClass.fiber x = 0) :
    (-x*invDelta x)^2 = 11*(-x*invDelta x)-1 := by
  have hf : MO497120CMLocalPullback.fiber x = 0 := by
    rwa [MO497120CMLocalPullback.fiber_quartic]
  have hi : delta x * invDelta x = 1 := by
    rw [MO497120CMLocalPullback.fiber_bezout, hf, mul_zero, sub_zero]
  unfold MO497120CMLocalPullback.fiber at hf
  linear_combination (invDelta x)^2 * hf -
    (delta x * invDelta x + 1 + 11*x*invDelta x) * hi

/-- Vanishing at both roots gives the exact integer trace divisibility. -/
theorem exact_trace_of_root_values (p : ℕ) [CharP R (p^2)]
    (r s : R) (hs : r+s=11) (hr : r^2=11*r-1) (ht : s^2=11*s-1)
    (h₁ : dombValue p r=0) (h₂ : dombValue p s=0) :
    (p : ℤ)^2 ∣ ∑ k ∈ Finset.range p, D k * v k := by
  have h := MO497120Trace.weighted_trace p r s hs hr ht
  change _ = dombValue p r + dombValue p s at h
  rw [h₁, h₂, add_zero] at h
  simp only [← Int.cast_mul, ← Int.cast_sum] at h
  exact_mod_cast (CharP.intCast_eq_zero_iff R (p^2) _).1 h

/-- A square of a gauged period congruent to the original period produces
the correction term in (2.9). -/
theorem correction_of_gauged_square (p : ℕ) (x g : R)
    (hp : (p : R)^2 = 0)
    (h : (p : R) ∣ g - MO497120PlanePeriod.period p x)
    (hsq : clearedDomb p x = g^2) :
    ∃ q : R, clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*q := by
  obtain ⟨r, hr⟩ := h
  refine ⟨2*r, ?_⟩
  have hg : g = MO497120PlanePeriod.period p x + (p : R)*r := by
    linear_combination hr
  rw [hsq, hg]
  linear_combination r^2*hp

/-- Equation (2.9) evaluated at one CM root suffices for that Domb value. -/
theorem of_lemma24_at_root (p : ℕ) (pp : p.Prime) (hp : 17 ≤ p)
    (hj : jacobiSym p 3 = -jacobiSym p 13)
    (x q : R) (hpsq : (p : R)^2 = 0) (hx : MO497120CMClass.fiber x = 0)
    (heq : clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*q) :
    dombValue p (-x*invDelta x) = 0 := by
  let a := MO497120PlanePeriod.period p x
  apply transfer p pp hp hj x (a*q) (delta x^p) (delta x^p*q) 0 0 hpsq hx
  · simp
  · calc
      _ = a^2 + (p : R)*a*q := heq
      _ = _ := by ring
  · ring

/-- Exact upstream conclusion from the two CM evaluations of Calderon's
polynomial identity in a common ring of characteristic p². -/
theorem of_lemma24_at_both_roots (p : ℕ) [CharP R (p^2)]
    (pp : p.Prime) (hp : 17 ≤ p) (hj : jacobiSym p 3 = -jacobiSym p 13)
    (x y qx qy : R) (hx : MO497120CMClass.fiber x = 0) (hy : MO497120CMClass.fiber y = 0)
    (hs : -x*invDelta x + -y*invDelta y = 11)
    (ex : clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*qx)
    (ey : clearedDomb p y = (MO497120PlanePeriod.period p y)^2 +
      (p : R)*MO497120PlanePeriod.period p y*qy) :
    (p : ℤ)^2 ∣ ∑ k ∈ Finset.range p, D k * v k := by
  have hpsq : (p : R)^2 = 0 := by
    rw [← Nat.cast_pow]
    exact CharP.cast_eq_zero R (p^2)
  exact exact_trace_of_root_values p _ _ hs (lucas_root x hx) (lucas_root y hy)
    (of_lemma24_at_root p pp hp hj x qx hpsq hx ex)
    (of_lemma24_at_root p pp hp hj y qy hpsq hy ey)

open Polynomial in
private theorem with_quadratic {T : Type} [CommRing T] [Nontrivial T] (a b : T)
    {P : Prop} (h : ∀ {S : Type} [CommRing S] [Nontrivial S] (f : T →+* S),
      Function.Injective f → ∀ z : S, z^2 = f a*z + f b → P) : P := by
  let g : T[X] := X^2 + (C (-a)*X + C (-b))
  have hg : g.Monic := monic_X_pow_add degree_linear_lt
  have dg : g.natDegree = 2 := by
    simpa only [g, C_1, one_mul, add_assoc] using
      (natDegree_quadratic (a := (1:T)) (b := -a) (c := -b) one_ne_zero)
  have inj : Function.Injective (AdjoinRoot.of g) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hg (C_ne_zero.mpr hne)
      (by rw [natDegree_C, dg]; decide) (by simpa using hc)
  let : Nontrivial (AdjoinRoot g) := Function.Injective.nontrivial inj
  apply h (AdjoinRoot.of g) inj (AdjoinRoot.root g)
  have e := AdjoinRoot.eval₂_root g
  simp only [g, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_neg, eval₂_C, map_neg] at e
  linear_combination e

private theorem normalized_cm (s z b : R) (hs : s^2=3*s+1) (hz : z^2=s*z-1)
    (hb : 3*b=1) :
    MO497120CMClass.fiber (z*b) = 0 ∧ -(z*b)*invDelta (z*b) = 1+3*s := by
  let x := z*b
  have hx : 3*x=z := by
    dsimp [x]
    linear_combination z*hb
  have hd : delta x = (3*s-10)*x := by
    unfold delta
    linear_combination hz + (3*x+z-s)*hx
  have hf : MO497120CMClass.fiber x = 0 := by
    change 81*x^4-81*x^3+9*x^2-9*x+1=0
    rw [← MO497120CMLocalPullback.fiber_quartic]
    unfold MO497120CMLocalPullback.fiber
    rw [hd]
    linear_combination 9*x^2*hs
  have hi : delta x * invDelta x = 1 := by
    rw [MO497120CMLocalPullback.fiber_bezout, MO497120CMLocalPullback.fiber_quartic]
    change 1 - _ * MO497120CMClass.fiber x = 1
    rw [hf, mul_zero, sub_zero]
  refine ⟨hf, ?_⟩
  have h : delta x*(1+3*s) = -x := by
    rw [hd]
    linear_combination 9*x*hs
  calc
    -x * invDelta x = (delta x * (1+3*s)) * invDelta x := by rw [h]
    _ = (1+3*s) * (delta x * invDelta x) := by ring
    _ = _ := by rw [hi, mul_one]

/-- A uniform proof of equation (2.9) for the actual coefficients gives the
exact upstream H2. Both CM roots are constructed in a ring of characteristic p²
by adjoining three monic quadratics. -/
theorem exact_h2_of_lemma24
    (lemma24 : ∀ (p : ℕ), p.Prime → 37 < p →
      ∀ {S : Type} [CommRing S] [CharP S (p^2)] (x : S), ∃ q : S,
        clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
          (p : S)*MO497120PlanePeriod.period p x*q) :
    OMA.R_mo_497120_R1.H2 := by
  intro p pp h17 hj
  by_cases hp : 37 < p
  · let : NeZero (p^2) := ⟨pow_ne_zero _ pp.ne_zero⟩
    let : Fact (1 < p^2) := ⟨by nlinarith [pp.two_le]⟩
    have cop : Nat.Coprime 3 p := ((pp.coprime_iff_not_dvd).2 (fun h =>
      (not_le_of_gt (show 3 < p by omega)) (Nat.le_of_dvd (by decide) h))).symm
    let u := ZMod.unitOfCoprime 3 (cop.pow_right 2)
    have hu : (3 : ZMod (p^2)) * ((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2)) = 1 := by
      have he := ZMod.coe_unitOfCoprime 3 (cop.pow_right 2)
      change (u : ZMod (p^2)) = 3 at he
      rw [← he, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    refine with_quadratic (3 : ZMod (p^2)) 1 ?_
    intro A _ _ f fi s hs
    let : CharP A (p^2) := charP_of_injective_ringHom fi _
    have hs : s^2=3*s+1 := by simpa [map_ofNat] using hs
    refine with_quadratic s (-1 : A) ?_
    intro B _ _ g gi z hz
    let : CharP B (p^2) := charP_of_injective_ringHom gi _
    have hsB : (g s)^2=3*g s+1 := by simpa [map_ofNat] using congrArg g hs
    have hz : z^2=g s*z-1 := by simpa [sub_eq_add_neg] using hz
    refine with_quadratic (3-g s) (-1 : B) ?_
    intro S _ _ j ji w hw
    let : CharP S (p^2) := charP_of_injective_ringHom ji _
    let b := j (g (f ((u⁻¹ : (ZMod (p^2))ˣ) : ZMod (p^2))))
    have hb : 3*b=1 := by
      simpa [b, map_ofNat] using congrArg (fun v => j (g (f v))) hu
    let a := j (g s)
    have ha : a^2=3*a+1 := by simpa [a, map_ofNat] using congrArg j hsB
    have ha' : (3-a)^2=3*(3-a)+1 := by linear_combination ha
    have hzS : (j z)^2=a*(j z)-1 := by simpa [a, map_ofNat] using congrArg j hz
    have hw : w^2=(3-a)*w-1 := by simpa [a, sub_eq_add_neg, map_ofNat] using hw
    obtain ⟨hzf, hzr⟩ := normalized_cm a (j z) b ha hzS hb
    obtain ⟨hwf, hwr⟩ := normalized_cm (3-a) w b ha' hw hb
    have hsum : -(j z*b)*invDelta (j z*b) + -(w*b)*invDelta (w*b) = 11 := by
      rw [hzr, hwr]
      ring
    obtain ⟨qx, hx⟩ := lemma24 p pp hp (j z*b)
    obtain ⟨qy, hy⟩ := lemma24 p pp hp (w*b)
    exact of_lemma24_at_both_roots p pp h17 hj _ _ qx qy hzf hwf hsum hx hy
  · exact MO497120H2Adapter.small_primes p pp h17 (by omega) hj

end MO497120CorrectionTransfer

namespace MO497120FiniteSquare
open Polynomial
open MO497120GaugedPeriod (gauged gaugeExponent)
variable {R : Type} [CommRing R]

noncomputable def del (c : R) : R[X] := 1 + C c * X + X^2

noncomputable def finitePoly (b : ℕ → R) (c : R) (m : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (m+1), (C (b j) * X^j) * del c^(m-j)

private theorem degree_del (c : R) : (del c).natDegree ≤ 2 := by
  have h : (C c * (X : R[X])).natDegree ≤ 1 := by simpa using natDegree_C_mul_X_pow_le c 1
  have h1 : (1 + C c * (X : R[X])).natDegree ≤ 1 :=
    natDegree_add_le_of_le (by rw [natDegree_one]) h
  exact natDegree_add_le_of_le (h1.trans (by decide : 1 ≤ 2)) (natDegree_X_pow_le _)

private theorem reflect_del (c : R) : (del c).reflect 2 = del c := by
  unfold del
  rw [reflect_add, reflect_add, reflect_one, reflect_monomial]
  rw [show C c * X = C c * (X : R[X])^1 by rw [pow_one], reflect_C_mul_X_pow]
  rw [revAt_le (by decide : 1 ≤ 2), revAt_le (by decide : 2 ≤ 2)]
  norm_num
  ring

private theorem degree_term (b : R) (c : R) (j n : ℕ) :
    ((C b * X^j) * del c^n).natDegree ≤ j+2*n := by
  apply natDegree_mul_le_of_le
  · exact natDegree_C_mul_X_pow_le _ _
  · simpa [Nat.mul_comm] using natDegree_pow_le_of_le n (degree_del c)

private theorem reflect_del_pow (c : R) (n : ℕ) :
    (del c ^ n).reflect (2*n) = del c ^ n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ, reflect_mul _ _ (show (del c ^ n).natDegree ≤ 2*n by
      simpa [Nat.mul_comm] using natDegree_pow_le_of_le n (degree_del c))
      (degree_del c), ih, reflect_del]

theorem finite_degree (b : ℕ → R) (c : R) (m : ℕ) :
    (finitePoly b c m).natDegree ≤ 2*m := by
  unfold finitePoly
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact (degree_term (b j) c j (m-j)).trans (by omega)

theorem finite_reflect (b : ℕ → R) (c : R) (m : ℕ) :
    (finitePoly b c m).reflect (2*m) = finitePoly b c m := by
  unfold finitePoly
  have term (j : ℕ) (hj : j ≤ m) :
      ((C (b j) * X^j) * del c^(m-j)).reflect (2*m) =
        (C (b j) * X^j) * del c^(m-j) := by
    rw [show 2*m = 2*j + 2*(m-j) by omega,
      reflect_mul _ _ ((natDegree_C_mul_X_pow_le _ _).trans (show j ≤ 2*j by omega))
        (show (del c ^ (m-j)).natDegree ≤ 2*(m-j) by
          simpa [Nat.mul_comm] using natDegree_pow_le_of_le (m-j) (degree_del c)), reflect_C_mul_X_pow, reflect_del_pow]
    rw [revAt_le (show j ≤ 2*j by omega), show 2*j-j = j by omega]
  ext n
  rw [coeff_reflect, finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have h := congrArg (fun f : R[X] => f.coeff n) (term j (by have := Finset.mem_range.mp hj; omega))
  simpa only [coeff_reflect] using h

open MO497120ReciprocalClosure (ix Sol)

theorem square_of_low (b : ℕ → R) (c p : R) (m : ℕ) (g : PowerSeries R)
    (hp : p^2=0) (hm : p=ix m+1)
    (units : ∀ (i : ℕ), i < m → ∃ v : R, (3*(ix i+1)^2)*v=1)
    (hrec : Sol m p (fun k => PowerSeries.coeff k.toNat g))
    (h0 : PowerSeries.coeff 0 g = 1)
    (low : ∀ (k : ℕ), k ≤ m → (finitePoly b c m).coeff k = PowerSeries.coeff k (g^2)) :
    finitePoly b c m = (PowerSeries.trunc (m+1) g)^2 := by
  let G := PowerSeries.trunc (m+1) g
  have dG : G.natDegree ≤ m := Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt g m)
  obtain ⟨mirror, scale⟩ := MO497120ReciprocalClosure.reciprocal m p
    (fun k => PowerSeries.coeff k.toNat g) hp hm units hrec h0
  have gr : G.reflect m = C (PowerSeries.coeff m g) * G := by
    ext k
    rw [coeff_reflect, coeff_C_mul]
    by_cases hk : k ≤ m
    · rw [revAt_le hk]
      simp only [G, PowerSeries.coeff_trunc, if_pos (by omega : m-k < m+1),
        if_pos (by omega : k < m+1)]
      simpa only [Int.toNat_natCast, show ((m:ℤ)-k).toNat=m-k by omega] using mirror k hk
    · rw [revAt_eq_self_of_lt (by omega)]
      simp [G, PowerSeries.coeff_trunc, show ¬ k < m+1 by omega]
  have sqr : (G^2).reflect (2*m) = G^2 := by
    rw [pow_two, two_mul, reflect_mul _ _ dG dG, gr, ← pow_two]
    rw [mul_pow, ← map_pow, show (PowerSeries.coeff m g)^2 = 1 from scale, map_one, one_mul, pow_two]
  have dSq : (G^2).natDegree ≤ 2*m := by
    simpa [Nat.mul_comm] using natDegree_pow_le_of_le 2 dG
  have low' (k : ℕ) (hk : k ≤ m) : (finitePoly b c m).coeff k = (G^2).coeff k := by
    rw [low k hk, pow_two, pow_two]
    simpa only [G, ← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc (n := m+1) g g (by omega : k < m+1)
  ext k
  by_cases hk : k ≤ m
  · exact low' k hk
  by_cases htop : k ≤ 2*m
  · have f := congrArg (fun f : R[X] => f.coeff k) (finite_reflect b c m)
    have s := congrArg (fun f : R[X] => f.coeff k) sqr
    simp only [coeff_reflect, revAt_le htop] at f s
    rw [← f, ← s]
    exact low' _ (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((finite_degree b c m).trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (dSq.trans_lt (by omega))]

open MO497120FiniteDescent (finite coeff_finite)
open MO497120GaugedPeriod (A delta)
open MO497120DombRecurrence (twisted)

private theorem rescale_C (c a : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n
  by_cases hn : n=0 <;> simp [PowerSeries.coeff_C, hn]

private theorem rescale_delta (u : R) (hu : 3*u=1) :
    PowerSeries.rescale u (delta : PowerSeries R) = (del (-10*u) : R[X]) := by
  have h : 9*u^2=1 := by linear_combination (3*u+1)*hu
  simp only [delta, del, map_add, map_sub, map_mul, map_pow, map_one, rescale_C,
    PowerSeries.rescale_X, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
  rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
  have h9 : PowerSeries.C (9:R) * (PowerSeries.C u ^ 2) = 1 := by
    rw [← map_pow, ← map_mul, h, map_one]
  rw [show PowerSeries.C (9:R) * (PowerSeries.C (u^2) * PowerSeries.X^2) =
    PowerSeries.X^2 by rw [← mul_assoc, map_pow, h9, one_mul]]
  simp only [← map_mul, neg_mul, map_neg]
  ring

theorem finite_rescale (u : R) (hu : 3*u=1) (m : ℕ) :
    (finitePoly (fun j => (twisted j : R)*u^j) (-10*u) m : PowerSeries R) =
      PowerSeries.rescale u (finite m) := by
  unfold finitePoly
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [finite, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, Polynomial.coe_C, map_sum, map_mul, map_pow, rescale_C, PowerSeries.rescale_X,
    rescale_delta u hu]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]

private theorem rescale_trunc (u : R) (f : PowerSeries R) (p : ℕ) :
    (PowerSeries.trunc p (PowerSeries.rescale u f) : PowerSeries R) =
      PowerSeries.rescale u (PowerSeries.trunc p f : PowerSeries R) := by
  ext n
  by_cases hn : n < p <;> simp [Polynomial.coeff_coe, PowerSeries.coeff_trunc, hn]

private theorem rescale_inj (u : R) (hu : 3*u=1) :
    Function.Injective (PowerSeries.rescale u) := by
  intro f g h
  have hh := congrArg (PowerSeries.rescale (3:R)) h
  simpa only [PowerSeries.rescale_rescale, mul_comm u 3, hu,
    PowerSeries.rescale_one, RingHom.id_apply] using hh

theorem unscaled_square (p : ℕ) (pp : p.Prime) (hodd : Odd p) (hp : (p:R)^2=0)
    (h2 : IsUnit (2:R)) (u : R) (hu : 3*u=1)
    (units : ∀ (i : ℕ), i < p-1 → ∃ v : R, (3*(ix i+1)^2)*v=1) :
    finite (R:=R) (p-1) = (PowerSeries.trunc p (gauged (gaugeExponent p)) : R[X])^2 := by
  have eqp : p-1+1=p := by have := pp.two_le; omega
  let g := PowerSeries.rescale u (gauged (R:=R) (gaugeExponent p))
  have ix_eq (n : ℕ) : ix (R:=R) n = (n:R) := by
    induction n with
    | zero => simp [ix]
    | succ n ih => rw [ix, ih, Nat.cast_succ]
  have hm : (p:R)=ix (p-1)+1 := by rw [ix_eq, ← Nat.cast_succ, Nat.succ_eq_add_one, eqp]
  have hrec : Sol (p-1) (p:R) (fun k => PowerSeries.coeff k.toNat g) := by
    simpa only [g, PowerSeries.coeff_rescale] using
      MO497120GaugedPeriod.gaugedSol (p:R) (gaugeExponent p) (p-1)
        (MO497120GaugedPeriod.gauge_scalar p hodd hp) hp h2 u hu
  have low (k : ℕ) (hk : k ≤ p-1) :
      (finitePoly (fun j => (twisted j : R)*u^j) (-10*u) (p-1)).coeff k =
        PowerSeries.coeff k (g^2) := by
    have h := (PowerSeries.X_pow_dvd_iff.mp
      (MO497120GaugedPeriod.gauge_square_low p pp hodd hp)) k (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [← Polynomial.coeff_coe, finite_rescale u hu, PowerSeries.coeff_rescale,
      coeff_finite _ _ hk, eqp, ← h]
    simp only [g, ← map_pow, PowerSeries.coeff_rescale]
  have sq := square_of_low (fun j => (twisted j : R)*u^j) (-10*u) (p:R) (p-1) g
    hp hm units hrec (by simp [g, MO497120GaugedPeriod.gauged_constant]) low
  have sq' := congrArg (fun f : R[X] => (f : PowerSeries R)) sq
  simp only [finite_rescale u hu, Polynomial.coe_pow, eqp, g, rescale_trunc, ← map_pow] at sq'
  exact rescale_inj u hu sq'

private theorem unit_at_prime (p a : ℕ) [CharP R (p^2)]
    (pp : p.Prime) (ha : 0 < a) (hlt : a < p) : IsUnit (a:R) := by
  have hn : ¬p ∣ a := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd ha hd)
  have hc : a.Coprime (p^2) := ((pp.coprime_iff_not_dvd.2 hn).symm).pow_right 2
  let e : ZMod (p^2) →+* R := ZMod.castHom (dvd_refl _) R
  have h := (ZMod.unitOfCoprime a hc).isUnit.map e
  rw [ZMod.coe_unitOfCoprime, map_natCast] at h
  exact h

theorem unscaled_square_char (p : ℕ) [CharP R (p^2)] (pp : p.Prime) (hp : 3 < p) :
    finite (R:=R) (p-1) = (PowerSeries.trunc p (gauged (gaugeExponent p)) : R[X])^2 := by
  have h2 : IsUnit (2:R) := unit_at_prime p 2 pp (by decide) (by omega)
  have h3 : IsUnit (3:R) := unit_at_prime p 3 pp (by decide) hp
  have hp2 : (p:R)^2=0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero R (p^2)]
  obtain ⟨u, hu⟩ := h3.exists_right_inv
  refine unscaled_square p pp (pp.odd_of_ne_two (by omega)) hp2 h2 u hu ?_
  intro i hi
  have ix_eq (n : ℕ) : ix (R:=R) n = (n:R) := by
    induction n with
    | zero => simp [ix]
    | succ n ih => rw [ix, ih, Nat.cast_succ]
  rw [ix_eq, ← Nat.cast_succ]
  exact (h3.mul ((unit_at_prime p (i+1) pp (by omega) (by omega)).pow 2)).exists_right_inv

end MO497120FiniteSquare

namespace MO497120CorrectionEvaluation
open Polynomial
open MO497120GaugedPeriod (A gauged gaugeExponent)
open MO497120FiniteDescent (finite trunc_gauge_eval_dvd)
open MO497120CorrectionTransfer (clearedDomb)

variable {R : Type} [CommRing R]

/-- Polynomial version of the unnormalized denominator-cleared truncation. -/
noncomputable def unscaledFinite (m : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (m+1),
    C (MO497120DombRecurrence.twisted j : R) * X^j *
      (1 - C 10*X + C 9*X^2)^(m-j)

theorem coe_unscaledFinite (m : ℕ) :
    ((unscaledFinite (R:=R) m : R[X]) : PowerSeries R) = finite m := by
  rw [unscaledFinite, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X,
    finite, MO497120GaugedPeriod.delta]

theorem eval_unscaledFinite (p : ℕ) (hp : 0 < p) (x : R) :
    (unscaledFinite (R:=R) (p-1)).eval x = clearedDomb p x := by
  unfold unscaledFinite clearedDomb
  rw [show p-1+1=p by omega, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [eval_mul, eval_pow, eval_C, eval_X, eval_add, eval_sub, eval_one,
    MO497120CMLocalPullback.delta, MO497120DombRecurrence.twisted, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, MO497120H2Adapter.domb_eq_D]
  rw [neg_eq_neg_one_mul x, mul_pow]
  ring

private theorem period_eq_zagier (n : ℕ) :
    MO497120BinomialODE.period n = MO497120PlanePeriod.zagier n := rfl

private theorem partialSum_eq_sum (f : ℕ → R) (n : ℕ) :
    MO497120QuotientHasse.partialSum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [MO497120QuotientHasse.partialSum]
  | succ n ih => rw [MO497120QuotientHasse.partialSum, ih, Finset.sum_range_succ]

theorem eval_trunc_A (p : ℕ) (x : R) :
    (PowerSeries.trunc p (A : PowerSeries R)).eval x = MO497120PlanePeriod.period p x := by
  rw [← eval₂_id, PowerSeries.eval₂_trunc_eq_sum_range, MO497120PlanePeriod.period,
    partialSum_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp [A, period_eq_zagier, mul_comm]

/-- Finite square implies the explicit coefficient correction of Lemma 2.4 at every point. -/
theorem correction_of_square (p : ℕ) (hp : p.Prime) (hpsq : (p : R)^2 = 0)
    (h : finite (R:=R) (p-1) =
      ((PowerSeries.trunc p (gauged (R:=R) (gaugeExponent p)))^2 : R[X]))
    (x : R) :
    ∃ q : R, clearedDomb p x = (MO497120PlanePeriod.period p x)^2 +
      (p : R)*MO497120PlanePeriod.period p x*q := by
  let G := PowerSeries.trunc p (gauged (R:=R) (gaugeExponent p))
  have hg : unscaledFinite (R:=R) (p-1) = G^2 := by
    apply Polynomial.coe_injective R
    rw [coe_unscaledFinite]
    exact h
  have he := congrArg (eval x) hg
  rw [eval_unscaledFinite p hp.pos x, eval_pow] at he
  obtain ⟨k, hk⟩ := trunc_gauge_eval_dvd p hp x
  change G.eval x - _ = _ at hk
  rw [eval_trunc_A] at hk
  refine ⟨2*k, ?_⟩
  rw [he, sub_eq_iff_eq_add.mp hk]
  linear_combination k^2*hpsq

end MO497120CorrectionEvaluation

/-!
# MO497120.R1.H2

Formalization of the mixed-character Domb supercongruence proved by Kevin
Calderon in *Supercongruences for Domb Numbers*, arXiv:2610.04772v1,
Theorem 1.3(ii). The proof establishes the transfer in Lemma 2.4 by
formal power series and a reciprocal polynomial square.
-/

namespace MO497120H2

theorem lemma24 (p : ℕ) (pp : p.Prime) (hp : 3 < p)
    {R : Type} [CommRing R] [CharP R (p^2)] (x : R) :
    ∃ q : R, MO497120CorrectionTransfer.clearedDomb p x =
      (MO497120PlanePeriod.period p x)^2 + (p:R)*MO497120PlanePeriod.period p x*q := by
  have hp2 : (p:R)^2 = 0 := by rw [← Nat.cast_pow, CharP.cast_eq_zero R (p^2)]
  exact MO497120CorrectionEvaluation.correction_of_square p pp hp2
    (by simpa only [Polynomial.coe_pow] using
      (MO497120FiniteSquare.unscaled_square_char (R:=R) p pp hp)) x

theorem main : OMA.R_mo_497120_R1.H2 := by
  apply MO497120CorrectionTransfer.exact_h2_of_lemma24
  intro p pp hp R _ _ x
  exact lemma24 p pp (by omega) x

end MO497120H2

theorem OMA.solution : OMA.R_mo_497120_R1.H2 := MO497120H2.main
