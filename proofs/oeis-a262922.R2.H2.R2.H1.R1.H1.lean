import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1
import Mathlib

/-!
A262922, at most two dividing classes. Source https://oeis.org/A262922
and the reduction by @Takagi-Masao. Credit @AHU1929.
Every four consecutive steps include a division. For T = 7 we can shift
any triple to even parity. For T = 8 two dividing classes must be opposite.
From a flat value to the next reset the moves are then three additions,
one division and three additions. An affine error bound rules this out.
-/
namespace AHU1929.A262922Division

def Tail (a : Nat → Nat) (T N : Nat) : Prop :=
  ∀ n, N ≤ n → a (n + 2*T) + a n = 2 * a (n + T)

theorem advance {R z n : Nat} (h : (OMA.S_oeis_a262922.sequence R z n).gcd (n+2) = 1) :
    OMA.S_oeis_a262922.sequence R z (n+1) = OMA.S_oeis_a262922.sequence R z n + (n+2) + R := by
  simp only [OMA.S_oeis_a262922.sequence, h, if_true]

theorem shrink {R z n d : Nat} (h : (OMA.S_oeis_a262922.sequence R z n).gcd (n+2) = d)
    (hd : d ≠ 1) : OMA.S_oeis_a262922.sequence R z (n+1) = OMA.S_oeis_a262922.sequence R z n / d := by
  simp only [OMA.S_oeis_a262922.sequence, h, if_neg hd]

theorem positive {R z : Nat} (hz : 0 < z) (n : Nat) : 0 < OMA.S_oeis_a262922.sequence R z n := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_cases h : (OMA.S_oeis_a262922.sequence R z n).gcd (n+2) = 1
    · rw [advance h]; omega
    · rw [shrink rfl h]
      have mul := Nat.mul_div_cancel' (Nat.gcd_dvd_left (OMA.S_oeis_a262922.sequence R z n) (n+2))
      by_cases b : OMA.S_oeis_a262922.sequence R z n / (OMA.S_oeis_a262922.sequence R z n).gcd (n+2) = 0
      · rw [b,Nat.mul_zero] at mul
        omega
      · exact Nat.pos_of_ne_zero b

theorem addIfUp {R z n : Nat} (hz : 0 < z)
    (up : OMA.S_oeis_a262922.sequence R z n ≤ OMA.S_oeis_a262922.sequence R z (n+1)) :
    (OMA.S_oeis_a262922.sequence R z n).gcd (n+2) = 1 := by
  by_cases h : (OMA.S_oeis_a262922.sequence R z n).gcd (n+2) = 1
  · exact h
  · have hpos := positive (R := R) hz n
    let d := (OMA.S_oeis_a262922.sequence R z n).gcd (n+2)
    have hd : d ≠ 1 := h
    have dz : d ≠ 0 := by
      intro zero
      have b : d ∣ OMA.S_oeis_a262922.sequence R z n := Nat.gcd_dvd_left _ _
      rw [zero] at b
      obtain ⟨k,hk⟩ := b
      rw [Nat.zero_mul] at hk
      omega
    have splitVal : d * OMA.S_oeis_a262922.sequence R z (n+1) = OMA.S_oeis_a262922.sequence R z n := by
      rw [shrink (d := d) rfl hd]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have b := Nat.mul_le_mul_right (OMA.S_oeis_a262922.sequence R z (n+1)) (show 2 ≤ d by omega)
    omega


/- On any progression in the tail, the values are affine in the round number. -/
set_option maxHeartbeats 1500000 in
theorem affine {a : Nat → Nat} {T N p : Nat} (tail : Tail a T N) (hp : N ≤ p) :
    ∃ A : Nat, ∀ k : Nat, a (p+k*T) = a p + k*A := by
  have diff (k : Nat) : a (p+k*T+T) + a p = a (p+k*T) + a (p+T) := by
    induction k with
    | zero => simp [Nat.add_comm]
    | succ k ih =>
      have b := tail (p+k*T) (by omega)
      rw [show p+k*T+2*T = p+k*T+T+T by omega] at b
      rw [Nat.succ_mul k T, ← Nat.add_assoc p]
      omega
  have le : a p ≤ a (p+T) := by
    by_cases h : a p ≤ a (p+T)
    · exact h
    · have fall (k : Nat) : a (p+k*T) + k ≤ a p := by
        induction k with
        | zero => simp
        | succ k ih =>
          have b := diff k
          rw [Nat.succ_mul k T, ← Nat.add_assoc p]
          omega
      have := fall (a p+1)
      omega
  refine ⟨a (p+T)-a p,?_⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have b := diff k
    rw [Nat.succ_mul k T, ← Nat.add_assoc p, Nat.succ_mul k (a (p+T)-a p)]
    omega

def Flat (a : Nat → Nat) (T p : Nat) : Prop := a (p+T) = a p

theorem flatAll {a : Nat → Nat} {T N p : Nat}
    (t : Tail a T N) (hp : N ≤ p) (h : Flat a T p) (k : Nat) :
    a (p+k*T) = a p := by
  obtain ⟨A,b⟩ := affine t hp
  have u := b 1
  simp only [Nat.one_mul] at u
  unfold Flat at h
  have z : A = 0 := by omega
  rw [b k,z,Nat.mul_zero,Nat.add_zero]

/- If a positive affine function divides another on a whole ray and
    the divisor grows, the two functions are proportional. -/
set_option maxHeartbeats 1500000 in
theorem proportional {x y A B : Nat} (_hy : 0 < y) (hb : 0 < B)
    (dv : ∀ k : Nat, y+k*B ∣ x+k*A) : y*A = x*B := by
  let k := y*A+x*B+1
  let q := y+k*B
  have low : k ≤ k*B := by
    have h := Nat.mul_le_mul_left k (show 1 ≤ B from hb)
    rw [Nat.mul_one] at h
    exact h
  have big : y*A+x*B < q := by
    change y*A+x*B < y+k*B
    have ke : k = y*A+x*B+1 := rfl
    omega
  have l : q ∣ q*A := ⟨A,rfl⟩
  have r : q ∣ (x+k*A)*B := Nat.dvd_mul_right_of_dvd (dv k) _
  have left : q*A = y*A + k*A*B := by
    dsimp [q]
    rw [Nat.add_mul,Nat.mul_assoc k B A,Nat.mul_comm B A,← Nat.mul_assoc k A B]
  have right : (x+k*A)*B = x*B + k*A*B := Nat.add_mul _ _ _
  by_cases h : y*A = x*B
  · exact h
  · by_cases lt : y*A < x*B
    · have u := Nat.le_of_dvd (show 0 < (x+k*A)*B - q*A by omega) (Nat.dvd_sub r l)
      omega
    · have u := Nat.le_of_dvd (show 0 < q*A - (x+k*A)*B by omega) (Nat.dvd_sub l r)
      omega

variable {R z T N : Nat}

abbrev up (R z n : Nat) := Nat.gcd (OMA.S_oeis_a262922.sequence R z n) (n+2) = 1

theorem factor (n : Nat) (d : ¬ up R z n) :
    Nat.gcd (OMA.S_oeis_a262922.sequence R z n) (n+2) * OMA.S_oeis_a262922.sequence R z (n+1) = OMA.S_oeis_a262922.sequence R z n := by
  rw [shrink (R:=R) (z:=z) (n:=n) rfl d]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem boundStep (R z n : Nat) :
    OMA.S_oeis_a262922.sequence R z (n+1) ≤ OMA.S_oeis_a262922.sequence R z n + (n+2) + R := by
  by_cases h : up R z n
  · exact Nat.le_of_eq (advance h)
  · rw [shrink (R:=R) (z:=z) (n:=n) rfl h]
    exact Nat.le_trans (Nat.div_le_self _ _) (by omega)

/- An addition on a progression implies an addition one round earlier. -/
set_option maxHeartbeats 1500000 in
theorem upBack (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) T N) {n : Nat}
    (hn : N ≤ n) (h : up R z (n+T)) : up R z n := by
  apply addIfUp hz
  have e := advance (R:=R) (z:=z) (n:=n+T) h
  have x := t n hn
  have y := t (n+1) (by omega)
  rw [show n+1+2*T=n+2*T+1 by omega,show n+1+T=n+T+1 by omega] at y
  have b := boundStep R z (n+2*T)
  omega

theorem alwaysDown (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) T N) {n : Nat}
    (hn : N ≤ n) (h : ¬ up R z n) (k : Nat) : ¬ up R z (n+k*T) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.succ_mul k T,← Nat.add_assoc n]
    exact fun u => ih (upBack hz t (by omega) u)

theorem oddInput {n : Nat} (u : up R z n) (e : n%2 = 0) :
    OMA.S_oeis_a262922.sequence R z n % 2 = 1 := by
  by_cases h : OMA.S_oeis_a262922.sequence R z n % 2 = 0
  · have dv : 2 ∣ Nat.gcd (OMA.S_oeis_a262922.sequence R z n) (n+2) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero (by omega))
    unfold up at u
    rw [u] at dv
    omega
  · omega

theorem threeSteps {p : Nat} (even : p%2 = 0) (u : up R z p)
    (v : up R z (p+1)) : ¬ up R z (p+2) := by
  intro w
  have a := oddInput u even
  have b := oddInput w (by omega)
  have e := advance (R:=R) (z:=z) (n:=p) u
  have f : OMA.S_oeis_a262922.sequence R z (p+2) = OMA.S_oeis_a262922.sequence R z (p+1)+(p+3)+R := advance v
  omega

theorem distinctWithinPeriod {a b t : Nat} (lt : a < b) (short : b < a+t) :
    a % t ≠ b % t := by
  intro e
  have x := Nat.mod_add_div a t
  have y := Nat.mod_add_div b t
  by_cases h : b/t ≤ a/t
  · have z := Nat.mul_le_mul_left t h
    omega
  · have z := Nat.mul_le_mul_left t (show a/t+1 ≤ b/t by omega)
    rw [Nat.mul_succ] at z
    omega

theorem divisionInFour (R z a : Nat) :
    ∃ b, a ≤ b ∧ b ≤ a+3 ∧ ¬ up R z b := by
  by_cases u : up R z a
  · by_cases v : up R z (a+1)
    · by_cases w : up R z (a+2)
      · have odd : a%2 ≠ 0 := fun e => threeSteps e u v w
        exact ⟨a+3, by omega, by omega, threeSteps (p:=a+1) (by omega) v w⟩
      · exact ⟨a+2, by omega, by omega, w⟩
    · exact ⟨a+1, by omega, by omega, v⟩
  · exact ⟨a, by omega, by omega, u⟩

/- Three distinct dividing residues occur after any cutoff if T > 8. -/
theorem threeDivisions (R z N : Nat) (ht : 8 < T) :
    ∃ n m l : Nat, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
      n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
      ¬ up R z n ∧ ¬ up R z m ∧ ¬ up R z l := by
  obtain ⟨n, hn, _, dn⟩ := divisionInFour R z N
  obtain ⟨m, hm, em, dm⟩ := divisionInFour R z (n+1)
  obtain ⟨l, hl, el, dl⟩ := divisionInFour R z (m+1)
  exact ⟨n, m, l, hn, by omega, by omega,
    distinctWithinPeriod (by omega) (by omega),
    distinctWithinPeriod (by omega) (by omega),
    distinctWithinPeriod (by omega) (by omega), dn, dm, dl⟩

set_option maxHeartbeats 1500000 in
theorem sameDivisor (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) T N) {n : Nat}
    (hn : N ≤ n) (down : ¬ up R z n) (grows : ¬ Flat (OMA.S_oeis_a262922.sequence R z) T (n+1)) :
    Nat.gcd (OMA.S_oeis_a262922.sequence R z n) (n+2) = Nat.gcd (OMA.S_oeis_a262922.sequence R z (n+T)) (n+T+2) := by
  obtain ⟨A,ax⟩ := affine t hn
  obtain ⟨B,byy⟩ := affine t (show N ≤ n+1 by omega)
  have eq1 := byy 1
  rw [Nat.one_mul,Nat.one_mul] at eq1
  have hb : 0 < B := by unfold Flat at grows; omega
  have dv (k : Nat) : OMA.S_oeis_a262922.sequence R z (n+1)+k*B ∣ OMA.S_oeis_a262922.sequence R z n+k*A := by
    rw [← byy k,← ax k,show n+1+k*T=n+k*T+1 by omega]
    exact ⟨_,(factor _ (alwaysDown hz t hn down k)).symm.trans (Nat.mul_comm _ _)⟩
  have prop := proportional (positive hz (n+1)) hb dv
  let d := Nat.gcd (OMA.S_oeis_a262922.sequence R z n) (n+2)
  let e := Nat.gcd (OMA.S_oeis_a262922.sequence R z (n+T)) (n+T+2)
  have base : d * OMA.S_oeis_a262922.sequence R z (n+1) = OMA.S_oeis_a262922.sequence R z n := factor n down
  have diff : A = d*B := by
    apply Nat.eq_of_mul_eq_mul_left (positive (R:=R) hz (n+1))
    rw [prop, ← base, Nat.mul_comm d (OMA.S_oeis_a262922.sequence R z (n+1)), Nat.mul_assoc]
  have no : ¬ up R z (n+T) := fun u => down (upBack hz t hn u)
  have eq2 : e * OMA.S_oeis_a262922.sequence R z (n+T+1) = OMA.S_oeis_a262922.sequence R z (n+T) := factor _ no
  have one := ax 1
  rw [Nat.one_mul,Nat.one_mul] at one
  have de : d = e := by
    apply Nat.eq_of_mul_eq_mul_right (positive (R:=R) hz (n+T+1))
    rw [eq2,one,show n+T+1=n+1+T by omega,eq1,Nat.mul_add,base,diff]
  exact de

/- On a late progression both steps have the same kind. -/
set_option maxHeartbeats 1500000 in
theorem eightUp (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) 8 N) {n : Nat}
    (hn : N+8 ≤ n) (a : up R z n) : up R z (n+8) := by
  have h : up R z (n-8+8) := by
    rw [show n-8+8=n by omega]
    exact a
  have b := upBack hz t (show N ≤ n-8 by omega) h
  have u := advance (R:=R) (z:=z) (n:=n-8) b
  have v := advance (R:=R) (z:=z) (n:=n) a
  have s := t (n-8) (by omega)
  have q := t (n-8+1) (by omega)
  rw [show n-8+2*8=n+8 by omega,show n-8+8=n by omega] at s
  rw [show n-8+1+2*8=n+8+1 by omega,show n-8+1+8=n+1 by omega] at q
  apply addIfUp hz
  omega

def err (R z M n : Nat) : Int :=
  ((M+8)*OMA.S_oeis_a262922.sequence R z n : Nat) - ((M*OMA.S_oeis_a262922.sequence R z (n+8) : Nat) : Int)

set_option maxHeartbeats 1500000 in
theorem errAdd (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) 8 N) {n : Nat}
    (hn : N+8 ≤ n) (a : up R z n) (M : Nat) :
    err R z M (n+1) + 8*(M : Int) = err R z M n + 8*((n : Int)+2+R) := by
  have v := eightUp hz t hn a
  have dist (x : Nat) : (M+8)*x + 8*M = M*(x+8)+8*x := by
    rw [Nat.add_mul M 8 x,Nat.mul_add M x 8,Nat.mul_comm M 8]
    omega
  have d := dist (n+2+R)
  unfold err
  rw [show n+1+8=n+8+1 by omega,advance (n:=n) a,advance (n:=n+8) v,
    Nat.add_assoc (OMA.S_oeis_a262922.sequence R z n),Nat.add_assoc (OMA.S_oeis_a262922.sequence R z (n+8)),
    show n+8+2+R=n+2+R+8 by omega,
    Nat.mul_add (M+8) (OMA.S_oeis_a262922.sequence R z n),Nat.mul_add M (OMA.S_oeis_a262922.sequence R z (n+8))]
  omega

set_option maxHeartbeats 1500000 in
theorem errDown (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) 8 N) {n : Nat}
    (hn : N ≤ n) (a : ¬ up R z n) (g : ¬ Flat (OMA.S_oeis_a262922.sequence R z) 8 (n+1))
    (M : Nat) :
    (err R z M (n+1) ≤ 0 → err R z M n ≤ 2*err R z M (n+1)) := by
  let d := Nat.gcd (OMA.S_oeis_a262922.sequence R z n) (n+2)
  have neq : d ≠ 1 := a
  have nz : d ≠ 0 := by
    intro e
    have dv : d ∣ n+2 := Nat.gcd_dvd_right _ _
    rw [e] at dv
    omega
  have dd : 2 ≤ d := by omega
  intro neg
  have same : d = Nat.gcd (OMA.S_oeis_a262922.sequence R z (n+8)) (n+8+2) :=
    sameDivisor hz t hn a g
  have low := factor n a
  have high := factor (n+8) (show ¬ up R z (n+8) from fun u => a (upBack hz t hn u))
  rw [← same] at high
  have lt : (M+8)*OMA.S_oeis_a262922.sequence R z (n+1) ≤ M*OMA.S_oeis_a262922.sequence R z (n+8+1) := by
    unfold err at neg
    rw [show n+1+8=n+8+1 by omega] at neg
    omega
  let b := (M+8)*OMA.S_oeis_a262922.sequence R z (n+1)
  let c := M*OMA.S_oeis_a262922.sequence R z (n+8+1)
  have e : d*(c-b) + d*b = d*c := by
    rw [← Nat.mul_add d, Nat.sub_add_cancel (show b ≤ c from lt)]
  have lower := Nat.mul_le_mul_right (c-b) dd
  have left : d*b = (M+8)*OMA.S_oeis_a262922.sequence R z n := by
    dsimp [b]
    rw [Nat.mul_left_comm d (M+8),show d*OMA.S_oeis_a262922.sequence R z (n+1)=OMA.S_oeis_a262922.sequence R z n from low]
  have right : d*c = M*OMA.S_oeis_a262922.sequence R z (n+8) := by
    dsimp [c]
    rw [Nat.mul_left_comm d M,high]
  unfold err
  rw [show n+1+8=n+8+1 by omega]
  change (((M+8)*OMA.S_oeis_a262922.sequence R z n : Nat) : Int) - ((M*OMA.S_oeis_a262922.sequence R z (n+8) : Nat) : Int) ≤
    2*((b : Int) - (c : Int))
  have bc : b ≤ c := lt
  omega

set_option maxHeartbeats 1500000 in
theorem zeroBeforeReturn (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) 8 N) {n : Nat}
    (hn : N+8 ≤ n) (g : ¬ Flat (OMA.S_oeis_a262922.sequence R z) 8 n)
    (f : Flat (OMA.S_oeis_a262922.sequence R z) 8 (n+1)) : err R z (n+2) n = 0 := by
  obtain ⟨A,h⟩ := affine t (show N ≤ n by omega)
  have one := h 1
  rw [Nat.one_mul,Nat.one_mul] at one
  have pos : 0 < A := by unfold Flat at g; omega
  have down : ¬ up R z n := by
    intro u
    have e := advance (R:=R) (z:=z) (n:=n) u
    have e' := advance (R:=R) (z:=z) (n:=n+8) (eightUp hz t hn u)
    unfold Flat at f
    rw [show n+1+8=n+8+1 by omega] at f
    omega
  let L := OMA.S_oeis_a262922.sequence R z (n+1)
  have dv (k : Nat) : OMA.S_oeis_a262922.sequence R z n + k*A ∣ (n+2)*L + k*(8*L) := by
    have v := factor (n+k*8) (alwaysDown hz t (by omega : N ≤ n) down k)
    have w := flatAll t (show N ≤ n+1 by omega) f k
    rw [show n+1+k*8=n+k*8+1 by omega] at w
    rw [w] at v
    have a := Nat.gcd_dvd_right (OMA.S_oeis_a262922.sequence R z (n+k*8)) (n+k*8+2)
    obtain ⟨j,hj⟩ := a
    refine ⟨j,?_⟩
    rw [← Nat.mul_assoc k 8 L,← Nat.add_mul,← h k,
      show n+2+k*8=n+k*8+2 by omega,hj]
    rw [Nat.mul_assoc _ j L,Nat.mul_comm j L,← Nat.mul_assoc _ L j]
    exact congrArg (fun w => w*j) v
  have prop := proportional (positive hz n) pos dv
  have eq : OMA.S_oeis_a262922.sequence R z n * 8 = (n+2)*A := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < L from positive hz _)
    rw [Nat.mul_assoc (OMA.S_oeis_a262922.sequence R z n) 8 L,prop,
      Nat.mul_assoc (n+2) L A,Nat.mul_comm L A,Nat.mul_assoc (n+2) A L]
  unfold err
  rw [one,Nat.add_mul (n+2) 8,Nat.mul_add (n+2) (OMA.S_oeis_a262922.sequence R z n),
    Nat.mul_comm 8 (OMA.S_oeis_a262922.sequence R z n),eq]
  omega


theorem startError {p : Nat} (hz : 0 < z) (f : Flat (OMA.S_oeis_a262922.sequence R z) 8 p) (M : Nat) :
    8 ≤ err R z M p := by
  unfold Flat at f
  unfold err
  rw [f,Nat.add_mul M 8]
  have h := positive (R:=R) hz p
  omega

abbrev Few (R z T N : Nat) : Prop :=
  ∀ n m l : Nat, N ≤ n → N ≤ m → N ≤ l →
    n % T ≠ m % T → n % T ≠ l % T → m % T ≠ l % T →
    up R z n ∨ up R z m ∨ up R z l

theorem evenBlock (R z a : Nat) (ha : a%2 = 0) :
    ∃ b, a ≤ b ∧ b ≤ a+2 ∧ ¬ up R z b := by
  by_cases u : up R z a
  · by_cases v : up R z (a+1)
    · exact ⟨a+2, by omega, by omega, threeSteps ha u v⟩
    · exact ⟨a+1, by omega, by omega, v⟩
  · exact ⟨a, by omega, by omega, u⟩

theorem blockSeven (R z a : Nat) :
    ∃ i m, a ≤ i ∧ i ≤ a+2 ∧ a ≤ m ∧ m%7 = i%7 ∧ ¬ up R z m := by
  by_cases e : a%2 = 0
  · obtain ⟨i,hi,hj,h⟩ := evenBlock R z a e
    exact ⟨i,i,hi,hj,hi,rfl,h⟩
  · obtain ⟨m,hm,hj,h⟩ := evenBlock R z (a+7) (by omega)
    refine ⟨m-7,m,by omega,by omega,by omega,?_,h⟩
    exact (show m%7 = (m-7+7)%7 by rw [show m-7+7=m by omega]).trans (Nat.add_mod_right _ _)

set_option maxHeartbeats 1500000 in
theorem noSeven (few : Few R z 7 N) : False := by
  obtain ⟨n, hn, _, a⟩ := divisionInFour R z N
  obtain ⟨i,m,hi,hj,hm,em,b⟩ := blockSeven R z (n+1)
  obtain ⟨j,l,hk,hq,hl,el,c⟩ := blockSeven R z (n+4)
  have g := few n m l hn (by omega) (by omega)
    (by rw [em]; exact distinctWithinPeriod (by omega) (by omega))
    (by rw [el]; exact distinctWithinPeriod (by omega) (by omega))
    (by rw [em,el]; exact distinctWithinPeriod (by omega) (by omega))
  exact g.elim a (fun v => v.elim b c)

set_option maxHeartbeats 1500000 in
theorem opposite (few : Few R z 8 N) {p : Nat} (hp : N+8 ≤ p)
    (d : ¬ up R z (p-1)) :
    ¬ up R z (p+3) ∧
    ∀ i, p ≤ i → i < p+7 → i ≠ p+3 → up R z i := by
  obtain ⟨m,hm,em,b⟩ := divisionInFour R z p
  obtain ⟨l,hl,el,c⟩ := divisionInFour R z (m+1)
  have mid : m = p+3 := by
    by_cases e : m = p+3
    · exact e
    have w := few (p-1) m l (by omega) (by omega) (by omega)
      (distinctWithinPeriod (by omega) (by omega))
      (distinctWithinPeriod (by omega) (by omega))
      (distinctWithinPeriod (by omega) (by omega))
    exact False.elim (w.elim d (fun v => v.elim b c))
  subst m
  refine ⟨b,?_⟩
  intro i hi hj ne
  have g : (p+3)%8 ≠ i%8 := by
    by_cases h : p+3 < i
    · exact distinctWithinPeriod h (by omega)
    · exact Ne.symm (distinctWithinPeriod (by omega) (by omega))
  have w := few (p-1) (p+3) i (by omega) (by omega) (by omega)
    (distinctWithinPeriod (by omega) (by omega))
    (distinctWithinPeriod (by omega) (by omega)) g
  exact (w.resolve_left d).resolve_left b

set_option maxHeartbeats 1500000 in
theorem errorBlock (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) 8 N)
    {p : Nat} (hp : N+8 ≤ p) (a : up R z p) (b : up R z (p+1))
    (c : up R z (p+2)) (M : Nat) :
    err R z M (p+3) + 24*(M : Int) =
      err R z M p + 24*((p : Int)+3+R) := by
  have u := errAdd hz t hp a M
  have v := errAdd hz t (by omega : N+8 ≤ p+1) b M
  have w := errAdd hz t (by omega : N+8 ≤ p+2) c M
  rw [show p+1+1 = p+2 by omega] at v
  rw [show p+2+1 = p+3 by omega] at w
  omega

set_option maxHeartbeats 1500000 in
theorem noEight (hr : 4 ≤ R) (hz : 0 < z) (t : Tail (OMA.S_oeis_a262922.sequence R z) 8 N)
    (few : Few R z 8 N) {n : Nat} (hn : N+1 ≤ n)
    (flat : OMA.S_oeis_a262922.sequence R z (n+8) = OMA.S_oeis_a262922.sequence R z n)
    (rise : OMA.S_oeis_a262922.sequence R z (n-1) < OMA.S_oeis_a262922.sequence R z (n-1+8)) : False := by
  have down : ¬ up R z (n+8-1) := by
    intro u
    have a := advance (R:=R) (z:=z) (n:=n+8-1) u
    have b := boundStep R z (n-1)
    rw [show n+8-1+1=n+8 by omega,show n+8-1=n-1+8 by omega] at a
    rw [show n-1+1=n by omega] at b
    omega
  let p := n+8
  have hp : N+8 ≤ p := by unfold p; omega
  obtain ⟨mid,v⟩ := opposite few hp down
  have fp : Flat (OMA.S_oeis_a262922.sequence R z) 8 p := by
    unfold p Flat
    have g := t n (by omega)
    rw [show n+2*8 = n+8+8 by omega] at g
    omega
  have last : Flat (OMA.S_oeis_a262922.sequence R z) 8 (p+8) := by
    have g := t p (by omega)
    rw [show p+2*8 = p+8+8 by omega] at g
    unfold Flat at fp ⊢
    omega
  have rise2 : ¬ Flat (OMA.S_oeis_a262922.sequence R z) 8 (p+7) := by
    have a := t (n-1) (by omega)
    have b := t (n-1+8) (by omega)
    unfold Flat
    rw [show n-1+2*8=p+7 by unfold p; omega] at a
    rw [show n-1+8+2*8=p+7+8 by unfold p; omega,
        show n-1+8+8=p+7 by unfold p; omega] at b
    omega
  have hi : err R z (p+9) (p+7) = 0 :=
    zeroBeforeReturn hz t (n:=p+7) (by omega) rise2 last
  have low := startError hz fp (p+9)
  have left := errorBlock hz t hp (v p (by omega) (by omega) (by omega))
    (v (p+1) (by omega) (by omega) (by omega))
    (v (p+2) (by omega) (by omega) (by omega)) (p+9)
  have right := errorBlock hz t (p:=p+4) (by omega)
    (v (p+4) (by omega) (by omega) (by omega))
    (v (p+5) (by omega) (by omega) (by omega))
    (v (p+6) (by omega) (by omega) (by omega)) (p+9)
  rw [show p+4+3=p+7 by omega] at right
  have neg : err R z (p+9) (p+4) ≤ -48 := by omega
  have grows : ¬ Flat (OMA.S_oeis_a262922.sequence R z) 8 (p+4) := by
    intro eq
    have := startError hz eq (p+9)
    omega
  have bound := errDown hz t (n:=p+3) (by omega) mid grows (p+9) (show err R z (p+9) (p+4) ≤ 0 by omega)
  rw [show p+3+1=p+4 by omega] at bound
  omega

end AHU1929.A262922Division

open AHU1929.A262922Division

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H1 := by
  intro R u T N hr hu ht hT _ tail _ _ reset few
  have small : T ≤ 8 := by
    by_cases h : T ≤ 8
    · exact h
    obtain ⟨n,m,l,hn,hm,hl,nm,nl,ml,dn,dm,dl⟩ := threeDivisions R u N (T:=T) (by omega)
    rcases few n m l hn hm hl nm nl ml with e | e | e
    · exact False.elim (dn e)
    · exact False.elim (dm e)
    · exact False.elim (dl e)
  have cases : T = 7 ∨ T = 8 := by omega
  rcases cases with h | h
  · subst T
    exact noSeven (R:=R) (z:=u) (N:=N) few
  · subst T
    obtain ⟨n,hn,flat,rise,_⟩ := reset
    exact noEight hr hu tail few hn flat rise
