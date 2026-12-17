import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1
import Mathlib

/-!
A262922. A flat affine tail forces T >= 10. Every four consecutive
updates contain a division, so three successive divisions occupy
distinct residues modulo T. The proof uses only the tail, positivity
and flatness premises alongside the bound on dividing classes.
Source: https://oeis.org/A262922 and the step by @Takagi-Masao.
-/
namespace AHU1929.A262922Division
open OMA.S_oeis_a262922

def Tail (a : Nat → Nat) (T N : Nat) : Prop :=
  ∀ n, N ≤ n → a (n + 2*T) + a n = 2 * a (n + T)

theorem advance {R z n : Nat} (h : (sequence R z n).gcd (n+2) = 1) :
    sequence R z (n+1) = sequence R z n + (n+2) + R := by
  simp only [OMA.S_oeis_a262922.sequence, h, if_true]

theorem shrink {R z n d : Nat} (h : (sequence R z n).gcd (n+2) = d)
    (hd : d ≠ 1) : sequence R z (n+1) = sequence R z n / d := by
  simp only [OMA.S_oeis_a262922.sequence, h, if_neg hd]

theorem positive {R z : Nat} (hz : 0 < z) (n : Nat) : 0 < sequence R z n := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    by_cases h : (sequence R z n).gcd (n+2) = 1
    · rw [advance h]; omega
    · rw [shrink rfl h]
      have mul := Nat.mul_div_cancel' (Nat.gcd_dvd_left (sequence R z n) (n+2))
      by_cases b : sequence R z n / (sequence R z n).gcd (n+2) = 0
      · rw [b,Nat.mul_zero] at mul
        omega
      · exact Nat.pos_of_ne_zero b

theorem addIfUp {R z n : Nat} (hz : 0 < z)
    (up : sequence R z n ≤ sequence R z (n+1)) :
    (sequence R z n).gcd (n+2) = 1 := by
  by_cases h : (sequence R z n).gcd (n+2) = 1
  · exact h
  · have hpos := positive (R := R) hz n
    let d := (sequence R z n).gcd (n+2)
    have hd : d ≠ 1 := h
    have dz : d ≠ 0 := by
      intro zero
      have b : d ∣ sequence R z n := Nat.gcd_dvd_left _ _
      rw [zero] at b
      obtain ⟨k,hk⟩ := b
      rw [Nat.zero_mul] at hk
      omega
    have splitVal : d * sequence R z (n+1) = sequence R z n := by
      rw [shrink (d := d) rfl hd]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have b := Nat.mul_le_mul_right (sequence R z (n+1)) (show 2 ≤ d by omega)
    omega


/-- On any progression in the tail, the values are affine in the round number. -/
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

/-- If a positive affine function divides another on a whole ray and
    the divisor grows, the two functions are proportional. -/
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

abbrev up (R z n : Nat) := Nat.gcd (sequence R z n) (n+2) = 1

theorem factor (n : Nat) (d : ¬ up R z n) :
    Nat.gcd (sequence R z n) (n+2) * sequence R z (n+1) = sequence R z n := by
  rw [shrink (R:=R) (z:=z) (n:=n) rfl d]
  exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem boundStep (R z n : Nat) :
    sequence R z (n+1) ≤ sequence R z n + (n+2) + R := by
  by_cases h : up R z n
  · exact Nat.le_of_eq (advance h)
  · rw [shrink (R:=R) (z:=z) (n:=n) rfl h]
    exact Nat.le_trans (Nat.div_le_self _ _) (by omega)

/-- An addition on a progression implies an addition one round earlier. -/
theorem upBack (hz : 0 < z) (t : Tail (sequence R z) T N) {n : Nat}
    (hn : N ≤ n) (h : up R z (n+T)) : up R z n := by
  apply addIfUp hz
  have e := advance (R:=R) (z:=z) (n:=n+T) h
  have x := t n hn
  have y := t (n+1) (by omega)
  rw [show n+1+2*T=n+2*T+1 by omega,show n+1+T=n+T+1 by omega] at y
  have b := boundStep R z (n+2*T)
  omega

theorem alwaysDown (hz : 0 < z) (t : Tail (sequence R z) T N) {n : Nat}
    (hn : N ≤ n) (h : ¬ up R z n) (k : Nat) : ¬ up R z (n+k*T) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Nat.succ_mul k T,← Nat.add_assoc n]
    exact fun u => ih (upBack hz t (by omega) u)

/-- A division with a nonconstant output must use the same divisor
    one period later. In particular that divisor divides the period. -/
theorem divisorPeriod (hz : 0 < z) (t : Tail (sequence R z) T N) {n : Nat}
    (hn : N ≤ n) (down : ¬ up R z n) (grows : ¬ Flat (sequence R z) T (n+1)) :
    Nat.gcd (sequence R z n) (n+2) ∣ T := by
  obtain ⟨A,ax⟩ := affine t hn
  obtain ⟨B,byy⟩ := affine t (show N ≤ n+1 by omega)
  have eq1 := byy 1
  rw [Nat.one_mul,Nat.one_mul] at eq1
  have hb : 0 < B := by unfold Flat at grows; omega
  have dv (k : Nat) : sequence R z (n+1)+k*B ∣ sequence R z n+k*A := by
    rw [← byy k,← ax k,show n+1+k*T=n+k*T+1 by omega]
    exact ⟨_,(factor _ (alwaysDown hz t hn down k)).symm.trans (Nat.mul_comm _ _)⟩
  have prop := proportional (positive hz (n+1)) hb dv
  let d := Nat.gcd (sequence R z n) (n+2)
  let e := Nat.gcd (sequence R z (n+T)) (n+T+2)
  have base : d * sequence R z (n+1) = sequence R z n := factor n down
  have diff : A = d*B := by
    apply Nat.eq_of_mul_eq_mul_left (positive (R:=R) hz (n+1))
    rw [prop, ← base, Nat.mul_comm d (sequence R z (n+1)), Nat.mul_assoc]
  have no : ¬ up R z (n+T) := fun u => down (upBack hz t hn u)
  have eq2 : e * sequence R z (n+T+1) = sequence R z (n+T) := factor _ no
  have one := ax 1
  rw [Nat.one_mul,Nat.one_mul] at one
  have de : d = e := by
    apply Nat.eq_of_mul_eq_mul_right (positive (R:=R) hz (n+T+1))
    rw [eq2,one,show n+T+1=n+1+T by omega,eq1,Nat.mul_add,base,diff]
  have b : d ∣ n+T+2 := de.symm ▸ (show e ∣ n+T+2 from Nat.gcd_dvd_right _ _)
  have v := Nat.dvd_sub b (show d ∣ n+2 from Nat.gcd_dvd_right _ _)
  rwa [show n+T+2-(n+2)=T by omega] at v

theorem collide (hz : 0 < z) (t : Tail (sequence R z) T N) (odd : T%2 = 1)
    {n : Nat} (hn : N ≤ n) (en : n%2 = 0) (ev : sequence R z n % 2 = 0) :
    Flat (sequence R z) T (n+1) := by
  have dvd : 2 ∣ Nat.gcd (sequence R z n) (n+2) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ev) (Nat.dvd_of_mod_eq_zero (by omega))
  have down : ¬ up R z n := by
    intro h
    unfold up at h
    rw [h] at dvd
    omega
  apply Classical.byContradiction
  intro g
  have := Nat.dvd_trans dvd (divisorPeriod hz t hn down g)
  omega

theorem leMul {x C : Nat} (hc : 1 ≤ C) : x ≤ C*x := by
  have h := Nat.mul_le_mul_right x hc
  rw [Nat.one_mul] at h
  exact h

/-- After an addition from L the next two steps can only shrink
    by bounded factors. The bound is independent of the index n. -/
theorem twoSteps (hR : 4 ≤ R) {n L : Nat}
    (x : sequence R z (n+1) = L+(n+2)+R) :
    sequence R z (n+1) ≤ (L+2*R)*sequence R z (n+2) ∧
    sequence R z (n+2) ≤ (L+2*R)*sequence R z (n+3) := by
  have hc : 1 ≤ L+2*R := by omega
  constructor
  · by_cases u : up R z (n+1)
    · have a : sequence R z (n+2) = sequence R z (n+1)+(n+3)+R := advance u
      exact Nat.le_trans (by omega : sequence R z (n+1) ≤ sequence R z (n+2)) (leMul hc)
    · let d := Nat.gcd (sequence R z (n+1)) (n+3)
      have a : d ∣ sequence R z (n+1) := Nat.gcd_dvd_left _ _
      have b : d ∣ n+3 := Nat.gcd_dvd_right _ _
      have v := Nat.le_of_dvd (show 0 < sequence R z (n+1)-(n+3) by omega) (Nat.dvd_sub a b)
      have e : d * sequence R z (n+2) = sequence R z (n+1) := factor _ u
      exact Nat.le_trans (Nat.le_of_eq e.symm)
        (Nat.mul_le_mul_right _ (show d ≤ L+2*R by omega))
  · by_cases u : up R z (n+2)
    · have a : sequence R z (n+3) = sequence R z (n+2)+(n+4)+R := advance u
      exact Nat.le_trans (by omega : sequence R z (n+2) ≤ sequence R z (n+3)) (leMul hc)
    · let d := Nat.gcd (sequence R z (n+2)) (n+4)
      have a : d ∣ sequence R z (n+2) := Nat.gcd_dvd_left _ _
      have b : d ∣ n+4 := Nat.gcd_dvd_right _ _
      have small : d ≤ L+2*R := by
        by_cases w : up R z (n+1)
        · have y : sequence R z (n+2) = sequence R z (n+1)+(n+3)+R := advance w
          have v := Nat.le_of_dvd (show 0 < sequence R z (n+2)-(n+4)*2 by omega)
            (Nat.dvd_sub a (Nat.dvd_mul_right_of_dvd b 2))
          omega
        · have dv : sequence R z (n+2) ∣ sequence R z (n+1) :=
            ⟨_,(factor _ w).symm.trans (Nat.mul_comm _ _)⟩
          have v := Nat.le_of_dvd (show 0 < sequence R z (n+1)-(n+4) by omega)
            (Nat.dvd_sub (Nat.dvd_trans a dv) b)
          omega
      have e : d * sequence R z (n+3) = sequence R z (n+2) := factor _ u
      exact Nat.le_trans (Nat.le_of_eq e.symm) (Nat.mul_le_mul_right _ small)

theorem afterFlat (hR : 4 ≤ R) (t : Tail (sequence R z) T N) (ht : 0 < T)
    {n : Nat} (hn : N ≤ n) (f : Flat (sequence R z) T n)
    (all : ∀ k, up R z (n+k*T)) :
    ¬ Flat (sequence R z) T (n+2) ∧ ¬ Flat (sequence R z) T (n+3) := by
  let C := sequence R z n + 2*R
  let k := C * sequence R z (n+2) + C * (C * sequence R z (n+3)) + 1
  let m := n+k*T
  have big : k ≤ m := by
    have a := Nat.mul_le_mul_left k (show 1 ≤ T from ht)
    rw [Nat.mul_one] at a
    dsimp [m]
    omega
  have x : sequence R z (m+1) = sequence R z n+(m+2)+R := by
    have a := advance (R:=R) (z:=z) (n:=n+k*T) (all k)
    rw [flatAll t hn f k] at a
    exact a
  have h : sequence R z (m+1) ≤ C * sequence R z (m+2) ∧
      sequence R z (m+2) ≤ C * sequence R z (m+3) := twoSteps hR x
  have eq : k = C * sequence R z (n+2) + C * (C * sequence R z (n+3)) + 1 := rfl
  constructor
  · intro g
    have b := flatAll t (show N ≤ n+2 by omega) g k
    rw [show n+2+k*T=m+2 by dsimp [m]; omega] at b
    have a := h.1
    rw [b] at a
    omega
  · intro g
    have b := flatAll t (show N ≤ n+3 by omega) g k
    rw [show n+3+k*T=m+3 by dsimp [m]; omega] at b
    have a := Nat.le_trans h.1 (Nat.mul_le_mul_left C h.2)
    rw [b] at a
    omega

theorem oddDivisor {a b d : Nat} (div : d ∣ b) (odd : b%2 = 1) (ev : (d*a)%2 = 0) :
    a%2 = 0 := by
  have hd : d%2 = 1 := by
    by_cases h : d%2 = 0
    · have := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) div
      omega
    · omega
  rw [Nat.mul_mod,hd,Nat.one_mul] at ev
  omega

/-- At an addition whose index and R have opposite parity, an odd
    input forces a constant progression two or three steps later. -/
theorem forcedFlat (hz : 0 < z) (t : Tail (sequence R z) T N) (odd : T%2 = 1)
    {n : Nat} (hn : N ≤ n) (u : up R z n) (par : (n+R)%2 = 1)
    (v : sequence R z n % 2 = 1) :
    Flat (sequence R z) T (n+2) ∨ Flat (sequence R z) T (n+3) := by
  have x := advance (R:=R) (z:=z) (n:=n) u
  have ev : sequence R z (n+1)%2 = 0 := by omega
  by_cases b : n%2 = 1
  · exact Or.inl (collide hz t odd (n:=n+1) (by omega) (by omega) ev)
  · have y : sequence R z (n+2)%2 = 0 := by
      by_cases g : up R z (n+1)
      · have e : sequence R z (n+2) = sequence R z (n+1)+(n+3)+R := advance g
        omega
      · have e : Nat.gcd (sequence R z (n+1)) (n+3)*sequence R z (n+2) =
            sequence R z (n+1) := factor _ g
        apply oddDivisor (Nat.gcd_dvd_right (sequence R z (n+1)) (n+3)) (by omega)
        rw [e]
        exact ev
    exact Or.inr (collide hz t odd (n:=n+2) (by omega) (by omega) y)

theorem oddInput {n : Nat} (u : up R z n) (e : n%2 = 0) :
    sequence R z n % 2 = 1 := by
  by_cases h : sequence R z n % 2 = 0
  · have dv : 2 ∣ Nat.gcd (sequence R z n) (n+2) :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero (by omega))
    unfold up at u
    rw [u] at dv
    omega
  · omega

theorem flatMoves (hz : 0 < z) (t : Tail (sequence R z) T N)
    {n : Nat} (hn : N ≤ n) (f : Flat (sequence R z) T n) :
    ∃ p, N ≤ p ∧ Flat (sequence R z) T p ∧ ∀ k, up R z (p+k*T) := by
  have go (L : Nat) (p : Nat) (hp : N ≤ p) (g : Flat (sequence R z) T p)
      (bound : sequence R z p < L) :
      ∃ q, N ≤ q ∧ Flat (sequence R z) T q ∧ ∀ k, up R z (q+k*T) := by
    induction L generalizing p with
    | zero => omega
    | succ L ih =>
      by_cases h : ∀ k, up R z (p+k*T)
      · exact ⟨p,hp,g,h⟩
      · have trouble : ∃ k, ¬ up R z (p+k*T) := by
          apply Classical.byContradiction
          intro none
          exact h (fun k => Classical.byContradiction (fun v => none ⟨k,v⟩))
        obtain ⟨k,d⟩ := trouble
        let m := p+k*T
        have low : N ≤ m := by dsimp [m]; omega
        have bm : sequence R z m = sequence R z p := flatAll t hp g k
        have sm : sequence R z (m+1) < sequence R z m :=
          Nat.lt_of_not_ge (fun le => d (addIfUp hz le))
        have next : Flat (sequence R z) T (m+1) := by
          obtain ⟨A,vals⟩ := affine t (show N ≤ m+1 by omega)
          have zA : A = 0 := by
            let j := sequence R z p+1
            have step : ¬ up R z (m+j*T) := alwaysDown hz t low d j
            have e : sequence R z (m+j*T) = sequence R z p := by
              have shift : m+j*T = p+(k+j)*T := by
                rw [Nat.add_mul k j T]
                exact Nat.add_assoc p (k*T) (j*T)
              rw [shift]
              exact flatAll t hp g (k+j)
            have lt : sequence R z (m+j*T+1) < sequence R z (m+j*T) :=
              Nat.lt_of_not_ge (fun le => step (addIfUp hz le))
            have a := vals j
            rw [show m+1+j*T=m+j*T+1 by omega] at a
            by_cases zero : A = 0
            · exact zero
            · have l := Nat.mul_le_mul_left j (show 1 ≤ A by omega)
              rw [Nat.mul_one] at l
              have je : j = sequence R z p+1 := rfl
              omega
          have eq := vals 1
          rw [Nat.one_mul,zA,Nat.mul_zero,Nat.add_zero] at eq
          exact eq
        exact ih (m+1) (by omega) next (by omega)
  exact go (sequence R z n+1) n hn f (Nat.lt_succ_self _)

/-- A constant class is incompatible with an odd period. -/
theorem noFlat (hR : 4 ≤ R) (hz : 0 < z) (t : Tail (sequence R z) T N)
    (odd : T%2 = 1) {n : Nat} (hn : N ≤ n) : ¬ Flat (sequence R z) T n := by
  intro f
  obtain ⟨p,hp,g,adds⟩ := flatMoves hz t hn f
  have u : up R z p := by simpa using adds 0
  have w : up R z (p+T) := by simpa using adds 1
  have v : sequence R z p % 2 = 1 := by
    by_cases b : p%2 = 0
    · exact oddInput u b
    · have a := oddInput w (by omega)
      unfold Flat at g
      omega
  have ht : 0 < T := by omega
  by_cases b : (p+R)%2 = 1
  · have guard := afterFlat hR t ht hp g adds
    exact (forcedFlat hz t odd hp u b v).elim guard.1 guard.2
  · have gg : Flat (sequence R z) T (p+T) := by
      have a := t p hp
      unfold Flat at *
      rw [show p+T+T=p+2*T by omega]
      omega
    have more (k : Nat) : up R z (p+T+k*T) := by
      rw [show p+T+k*T=p+(k+1)*T by rw [Nat.succ_mul k T]; omega]
      exact adds _
    have hp' : N ≤ p+T := by omega
    have guard := afterFlat hR t ht hp' gg more
    have v' : sequence R z (p+T) % 2 = 1 := by unfold Flat at g; omega
    exact (forcedFlat hz t odd hp' w (by omega) v').elim guard.1 guard.2

theorem futureAdd (R : Nat) (hz : 0 < z) (P : Nat) :
    ∃ p, P ≤ p ∧ up R z p := by
  apply Classical.byContradiction
  intro no
  have fall (i : Nat) : sequence R z (P+i)+i ≤ sequence R z P := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h : ¬ up R z (P+i) := fun g => no ⟨P+i,by omega,g⟩
      have l : sequence R z (P+i+1) < sequence R z (P+i) :=
        Nat.lt_of_not_ge (fun le => h (addIfUp hz le))
      rw [← Nat.add_assoc P i 1]
      omega
  have := fall (sequence R z P+1)
  omega

/-- Every affine period is even, for every positive starting value. -/
theorem noOdd (hR : 4 ≤ R) (hz : 0 < z) (odd : T%2 = 1) (N : Nat) :
    ¬ Tail (sequence R z) T N := by
  intro t
  obtain ⟨p,hp,u⟩ := futureAdd R hz (N+T+1)
  have choice : ∃ n, N+1 ≤ n ∧ up R z n ∧ (n+R)%2 = 1 := by
    by_cases h : (p+R)%2 = 1
    · exact ⟨p,by omega,u,h⟩
    · have v : up R z (p-T+T) := by rw [Nat.sub_add_cancel (by omega : T ≤ p)]; exact u
      exact ⟨p-T,by omega,upBack hz t (by omega) v,by omega⟩
  obtain ⟨n,hn,step,par⟩ := choice
  have v : sequence R z n % 2 = 1 := by
    by_cases e : n%2 = 0
    · exact oddInput step e
    · let m := n-1
      have low : N ≤ m := by dsimp [m]; omega
      have even : m%2 = 0 := by dsimp [m]; omega
      have mn : m+1=n := by dsimp [m]; omega
      have prev : sequence R z m % 2 = 1 := by
        by_cases q : sequence R z m % 2 = 0
        · exact (noFlat hR hz t odd (n:=m+1) (by omega) (collide hz t odd low even q)).elim
        · omega
      by_cases a : up R z m
      · have x := advance (R:=R) (z:=z) (n:=m) a
        rw [mn] at x
        omega
      · have x := factor m a
        rw [mn] at x
        by_cases q : sequence R z n % 2 = 0
        · have y := congrArg (fun b => b%2) x
          change (Nat.gcd (sequence R z m) (m+2)*sequence R z n)%2 = sequence R z m % 2 at y
          rw [Nat.mul_mod,q,Nat.mul_zero] at y
          omega
        · omega
  rcases forcedFlat hz t odd (show N ≤ n by omega) step par v with g|g
  · exact noFlat hR hz t odd (by omega : N ≤ n+2) g
  · exact noFlat hR hz t odd (by omega : N ≤ n+3) g

theorem periodEven (hR : 4 ≤ R) (hz : 0 < z) (t : Tail (sequence R z) T N) :
    2 ∣ T := by
  by_cases h : T%2 = 1
  · exact (noOdd hR hz h N t).elim
  · omega

theorem noThree (hR : 4 ≤ R) (hz : 0 < z) (N : Nat) :
    ¬ Tail (sequence R z) 3 N := noOdd hR hz (by decide) N


/-- Multiply the value by a bounded denominator. Relative to each
    of the next r+1 indices it has a positive bounded remainder.
    The remainder need not be smaller than the index. -/
def Window (x m r K : Nat) : Prop :=
  ∀ j, j ≤ r → ∃ d a b : Nat,
    0 < d ∧ d ≤ K ∧ 0 < b ∧ b ≤ K ∧ d*x = a*(m+j)+b

def cap (R K : Nat) := K*K + K*R + K

theorem initialWindow (m r L : Nat) (pos : 0 < L) : Window L m r L := by
  intro j _
  exact ⟨1,0,L,by decide,pos,pos,Nat.le_refl _,by simp⟩

theorem gcdSmall {m r K x : Nat} (w : Window x m r K) : Nat.gcd x m ≤ K := by
  obtain ⟨d,a,b,_,_,hb,bk,e⟩ := w 0 (Nat.zero_le _)
  rw [Nat.add_zero] at e
  let g := Nat.gcd x m
  have dx : g ∣ d*x := by
    rw [Nat.mul_comm d x]
    exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
  have am : g ∣ a*m := by
    rw [Nat.mul_comm a m]
    exact Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right _ _) _
  have v := Nat.dvd_sub dx am
  rw [show d*x-a*m=b by omega] at v
  exact Nat.le_trans (Nat.le_of_dvd hb v) bk

theorem nextWindow {n r K : Nat} (hr : r+1 ≤ R)
    (w : Window (sequence R z n) (n+2) (r+1) K) :
    Window (sequence R z (n+1)) (n+1+2) r (cap R K) := by
  intro j hj
  obtain ⟨d,a,b,hd,dk,hb,bk,e⟩ := w (j+1) (by omega)
  let M := n+1+2+j
  rw [show n+2+(j+1)=M by dsimp [M]; omega] at e
  by_cases u : up R z n
  · let s := R-(j+1)
    have plus : n+2+R=M+s := by dsimp [s,M]; omega
    have lim := Nat.mul_le_mul dk (show s ≤ R by dsimp [s]; omega)
    refine ⟨d,a+d,b+d*s,hd,?_,by omega,?_,?_⟩
    · unfold cap; omega
    · unfold cap; omega
    · change d * sequence R z (n+1) = (a+d)*M+(b+d*s)
      rw [advance u,Nat.add_assoc (sequence R z n),plus,
          Nat.mul_add d (sequence R z n),e,Nat.mul_add d M s,Nat.add_mul a d M]
      omega
  · let g := Nat.gcd (sequence R z n) (n+2)
    have gk : g ≤ K := gcdSmall w
    have hg : 0 < g := by
      have v : g ∣ n+2 := Nat.gcd_dvd_right _ _
      obtain ⟨p,hp⟩ := v
      by_cases h : g = 0
      · rw [h,Nat.zero_mul] at hp
        omega
      · omega
    have lim := Nat.mul_le_mul dk gk
    refine ⟨d*g,a,b,Nat.mul_pos hd hg,?_,hb,?_,?_⟩
    · unfold cap; omega
    · unfold cap; omega
    · change d*g * sequence R z (n+1) = a*M+b
      have v : g*sequence R z (n+1) = sequence R z n := factor n u
      rw [Nat.mul_assoc d g,v,e]

/-- A bound on the initial term forces a bound on every divisor
    during the next R+1 steps, independent of the location. -/
theorem boundedDivisors (R L : Nat) (pos : 0 < L) (i : Nat) (hi : i ≤ R) :
    ∃ K : Nat, ∀ z n : Nat, sequence R z n = L →
      Nat.gcd (sequence R z (n+i)) (n+i+2) ≤ K := by
  have aux (j : Nat) (hj : j ≤ R) :
      ∃ K : Nat, ∀ z n : Nat, sequence R z n = L →
        Window (sequence R z (n+j)) (n+j+2) (R-j) K := by
    induction j with
    | zero =>
      refine ⟨L,?_⟩
      intro z n eq
      rw [Nat.add_zero n,eq]
      exact initialWindow _ _ _ pos
    | succ j ih =>
      obtain ⟨K,h⟩ := ih (by omega)
      refine ⟨cap R K,?_⟩
      intro z n eq
      have v := h z n eq
      rw [show R-j=R-(j+1)+1 by omega] at v
      exact nextWindow (n:=n+j) (r:=R-(j+1)) (by omega) v
  obtain ⟨K,h⟩ := aux i hi
  exact ⟨K,fun z n e => gcdSmall (h z n e)⟩

/-- After an addition from L, none of the following R+1 positions
    can be constant along the rounds of an affine tail. -/
theorem gap (R L : Nat) (pos : 0 < L) (i : Nat) (hi : i ≤ R) :
    ∃ C : Nat, ∀ z n : Nat, sequence R z n = L → up R z n →
      n+2 ≤ C * sequence R z (n+i+1) := by
  induction i with
  | zero =>
    refine ⟨1,?_⟩
    intro z n _ h
    rw [Nat.one_mul,Nat.add_zero n,advance h]
    omega
  | succ i ih =>
    obtain ⟨C,h⟩ := ih (by omega)
    obtain ⟨K,b⟩ := boundedDivisors R L pos (i+1) hi
    refine ⟨C*(K+1),?_⟩
    intro z n e u
    rw [Nat.mul_assoc C]
    apply Nat.le_trans (h z n e u)
    apply Nat.mul_le_mul_left
    let m := n+(i+1)
    change sequence R z m ≤ (K+1)*sequence R z (m+1)
    by_cases a : up R z m
    · have v := advance (R:=R) (z:=z) (n:=m) a
      exact Nat.le_trans (by omega : sequence R z m ≤ sequence R z (m+1)) (leMul (by omega))
    · have v : Nat.gcd (sequence R z m) (m+2) ≤ K := b z n e
      exact Nat.le_trans (Nat.le_of_eq (factor m a).symm)
        (Nat.mul_le_mul_right _ (Nat.le_trans v (Nat.le_succ _)))

theorem noQuickReturn (hz : 0 < z) (ht : 0 < T) (t : Tail (sequence R z) T N)
    {p : Nat} (hp : N ≤ p) (f : Flat (sequence R z) T p)
    (adds : ∀ k, up R z (p+k*T)) (i : Nat) (hi : i ≤ R) :
    ¬ Flat (sequence R z) T (p+i+1) := by
  intro g
  obtain ⟨C,h⟩ := gap R (sequence R z p) (positive hz p) i hi
  let k := C * sequence R z (p+i+1)+1
  have a := h z (p+k*T) (flatAll t hp f k) (adds k)
  have b := flatAll t (show N ≤ p+i+1 by omega) g k
  rw [show p+k*T+i+1=p+i+1+k*T by omega,b] at a
  have l := Nat.mul_le_mul_left k (show 1 ≤ T from ht)
  rw [Nat.mul_one] at l
  have eq : k = C * sequence R z (p+i+1)+1 := rfl
  omega

theorem longPeriod (hz : 0 < z) (ht : 0 < T) (t : Tail (sequence R z) T N)
    {n : Nat} (hn : N ≤ n) (f : Flat (sequence R z) T n) : R+2 ≤ T := by
  obtain ⟨p,hp,g,adds⟩ := flatMoves hz t hn f
  by_cases b : T ≤ R+1
  · have v := noQuickReturn hz ht t hp g adds (T-1) (by omega)
    rw [show p+(T-1)+1=p+T by omega] at v
    have q := t p hp
    unfold Flat at *
    rw [show p+2*T=p+T+T by omega] at q
    omega
  · omega


/-- A certificate for the last index M of a potential return.
    Zero error is allowed only while x divides twice M. -/
def Edge (x M K : Nat) : Prop :=
  ∃ d a b : Nat, 0 < d ∧ d ≤ K ∧ b ≤ K ∧ d*x = a*M+b ∧ (b=0 → x ∣ 2*M)

def Mark (x M K : Nat) : Prop :=
  ∃ d a b : Nat, 0 < d ∧ d ≤ K ∧ b ≤ K ∧ d*x = a*M+b ∧ 0 < b

theorem markBound {x M K : Nat} (h : Mark x M K) : Nat.gcd x M ≤ K := by
  obtain ⟨d,a,b,hd,dk,bk,e,hb⟩ := h
  apply gcdSmall (r:=0)
  intro j hj
  have j0 : j=0 := by omega
  subst j
  exact ⟨d,a,b,hd,dk,hb,bk,e⟩

theorem twoStart (R L : Nat) (hr : 1 ≤ R) (pos : 0 < L) :
    ∃ K : Nat, ∀ z n : Nat, sequence R z n = L → up R z n →
      Edge (sequence R z (n+2)) (n+R+3) K := by
  obtain ⟨B,bound⟩ := boundedDivisors R L pos 1 hr
  refine ⟨B+L,?_⟩
  intro z n eq u
  have x := advance (R:=R) (z:=z) (n:=n) u
  rw [eq] at x
  by_cases v : up R z (n+1)
  · have y : sequence R z (n+2) = sequence R z (n+1)+(n+3)+R := advance v
    refine ⟨1,2,L-1,by decide,by omega,by omega,?_,?_⟩
    · rw [Nat.one_mul]; omega
    · intro h
      have e : sequence R z (n+2) = 2*(n+R+3) := by omega
      rw [e]
      exact ⟨1, (Nat.mul_one _).symm⟩
  · let g := Nat.gcd (sequence R z (n+1)) (n+3)
    have e : g*sequence R z (n+2) = sequence R z (n+1) := factor _ v
    have gp : 0 < g := by
      by_cases zero : g=0
      · rw [zero,Nat.zero_mul] at e
        omega
      · omega
    have gb : g ≤ B := bound z n eq
    refine ⟨g,1,L-1,gp,by omega,by omega,?_,?_⟩
    · rw [Nat.one_mul]; omega
    · intro h
      have dv : sequence R z (n+2) ∣ n+R+3 := by
        refine ⟨g,?_⟩
        rw [Nat.mul_comm _ g]
        omega
      rw [Nat.mul_comm 2]
      exact Nat.dvd_mul_right_of_dvd dv _

/-- At a positive offset s, a new addition gives positive error.
    A division preserves any previous positive error. -/
theorem edgeStep {n M s K B : Nat} (rel : n+2+R = M+s) (ps : 0 < s)
    (gb : Nat.gcd (sequence R z n) (n+2) ≤ B)
    (h : Edge (sequence R z n) M K) :
    let Q := K*B + K*s + K
    Edge (sequence R z (n+1)) M Q ∧
      (¬ Mark (sequence R z (n+1)) M Q →
        ¬ Mark (sequence R z n) M K ∧ ¬ up R z n ∧ sequence R z n ∣ 2*M) := by
  dsimp only
  obtain ⟨d,a,b,hd,dk,bk,e,zero⟩ := h
  by_cases u : up R z n
  · have lim := Nat.mul_le_mul_right s dk
    have plus := Nat.mul_pos hd ps
    have v : d*sequence R z (n+1) = (a+d)*M+(b+d*s) := by
      rw [advance u,Nat.add_assoc (sequence R z n),rel,Nat.mul_add d (sequence R z n),
        e,Nat.mul_add d M s,Nat.add_mul a d M]
      omega
    refine ⟨⟨d,a+d,b+d*s,hd,by omega,by omega,v,by intro h0; omega⟩,?_⟩
    intro bad
    exact (bad ⟨d,a+d,b+d*s,hd,by omega,by omega,v,by omega⟩).elim
  · let g := Nat.gcd (sequence R z n) (n+2)
    have gk : g ≤ B := gb
    have gp : 0 < g := by
      obtain ⟨w,hw⟩ := (show g ∣ n+2 from Nat.gcd_dvd_right _ _)
      by_cases h0 : g=0
      · rw [h0,Nat.zero_mul] at hw
        omega
      · omega
    have prod : g*sequence R z (n+1) = sequence R z n := factor _ u
    have v : (d*g)*sequence R z (n+1) = a*M+b := by rw [Nat.mul_assoc,prod,e]
    have lim := Nat.mul_le_mul dk gk
    have div : sequence R z (n+1) ∣ sequence R z n :=
      ⟨g,prod.symm.trans (Nat.mul_comm _ _)⟩
    refine ⟨⟨d*g,a,b,Nat.mul_pos hd gp,by omega,by omega,v,fun h0 => Nat.dvd_trans div (zero h0)⟩,?_⟩
    intro bad
    have b0 : b=0 := by
      by_cases bp : 0 < b
      · exact (bad ⟨d*g,a,b,Nat.mul_pos hd gp,by omega,by omega,v,bp⟩).elim
      · omega
    refine ⟨?_,u,zero b0⟩
    rintro ⟨q,c,r,hq,qk,rk,w,rp⟩
    have lim' := Nat.mul_le_mul qk gk
    apply bad
    refine ⟨q*g,c,r,Nat.mul_pos hq gp,by omega,by omega,?_,rp⟩
    rw [Nat.mul_assoc,prod,w]

/-- A zero error forces an even update at either of the final
    two positions preceding M. They cannot both be even. -/
theorem nearEven {m M x : Nat} (near : m+1=M ∨ m+2=M)
    (dv : x ∣ 2*M) (bad : Nat.gcd x m ≠ 1) : m%2=0 := by
  let g := Nat.gcd x m
  have b : g ∣ m := Nat.gcd_dvd_right _ _
  have c : g ∣ 2*M := Nat.dvd_trans (Nat.gcd_dvd_left _ _) dv
  have a : g ∣ 2*m := by rw [Nat.mul_comm]; exact Nat.dvd_mul_right_of_dvd b _
  have dif := Nat.dvd_sub c a
  have four : g ∣ 4 := by
    rcases near with p|p
    · rw [show 2*M-2*m=2 by omega] at dif
      exact Nat.dvd_trans dif (by decide : 2 ∣ 4)
    · rwa [show 2*M-2*m=4 by omega] at dif
  have le := Nat.le_of_dvd (by decide : 0 < 4) four
  have h1 : g ≠ 1 := bad
  have h0 : g ≠ 0 := by intro z0; rw [z0] at four; omega
  have h3 : g ≠ 3 := by intro z3; rw [z3] at four; omega
  have even : g = 2 ∨ g = 4 := by omega
  rcases even with e|e <;> rw [e] at b <;> omega

theorem terminalBound (R L : Nat) (hr : 3 ≤ R) (pos : 0 < L) :
    ∃ K : Nat, ∀ z n : Nat, sequence R z n = L → up R z n →
      Nat.gcd (sequence R z (n+R+1)) (n+R+3) ≤ K := by
  have run (i : Nat) (hi : i+2 ≤ R) :
      ∃ K : Nat, ∀ z n : Nat, sequence R z n = L → up R z n →
        Edge (sequence R z (n+i+2)) (n+R+3) K := by
    induction i with
    | zero => exact twoStart R L (by omega) pos
    | succ i ih =>
      obtain ⟨K,h⟩ := ih (by omega)
      obtain ⟨B,b⟩ := boundedDivisors R L pos (i+2) (by omega)
      refine ⟨K*B+K*(i+1)+K,?_⟩
      intro z n eq u
      have w := edgeStep (R:=R) (z:=z) (n:=n+i+2) (M:=n+R+3) (s:=i+1)
        (by omega) (by omega) (b z n eq) (h z n eq u)
      exact w.1
  obtain ⟨K,h⟩ := run (R-3) (by omega)
  obtain ⟨B,b⟩ := boundedDivisors R L pos (R-1) (by omega)
  obtain ⟨C,c⟩ := boundedDivisors R L pos R (Nat.le_refl _)
  let K' := K*B+K*(R-2)+K
  refine ⟨K'*C+K'*(R-1)+K',?_⟩
  intro z n eq u
  have start := h z n eq u
  rw [show n+(R-3)+2=n+(R-1) by omega] at start
  have v := edgeStep (R:=R) (z:=z) (n:=n+(R-1)) (M:=n+R+3) (s:=R-2)
    (by omega) (by omega) (b z n eq) start
  rw [show n+(R-1)+1=n+R by omega] at v
  have w := edgeStep (R:=R) (z:=z) (n:=n+R) (M:=n+R+3) (s:=R-1)
    (by omega) (by omega) (c z n eq) v.1
  apply markBound
  apply Classical.byContradiction
  intro bad
  obtain ⟨no,down2,div2⟩ := w.2 bad
  obtain ⟨_,down1,div1⟩ := v.2 no
  have a := nearEven (m:=n+(R-1)+2) (M:=n+R+3) (Or.inr (by omega)) div1 down1
  have d := nearEven (m:=n+R+2) (M:=n+R+3) (Or.inl (by omega)) div2 down2
  omega

theorem strictGap (hr : 3 ≤ R) (hz : 0 < z) (ht : 0 < T)
    (t : Tail (sequence R z) T N) {n : Nat} (hn : N ≤ n)
    (f : Flat (sequence R z) T n) : R+3 ≤ T := by
  have lb := longPeriod hz ht t hn f
  by_cases close : T=R+2
  · obtain ⟨p,hp,g,adds⟩ := flatMoves hz t hn f
    obtain ⟨K,b⟩ := terminalBound R (sequence R z p) hr (positive hz p)
    obtain ⟨C,h⟩ := gap R (sequence R z p) (positive hz p) R (Nat.le_refl _)
    let k := C*((K+1)*sequence R z p)+1
    let m := p+k*T
    have low : k ≤ m := by
      have a := Nat.mul_le_mul_left k (show 1 ≤ T from ht)
      rw [Nat.mul_one] at a
      dsimp [m]; omega
    have out : sequence R z (m+R+1+1) = sequence R z p := by
      rw [show m+R+1+1 = p+(k+1)*T by dsimp [m]; rw [Nat.succ_mul k T]; omega]
      exact flatAll t hp g (k+1)
    have e : sequence R z m = sequence R z p := flatAll t hp g k
    have q := b z m e (adds k)
    have a := h z m e (adds k)
    have small : sequence R z (m+R+1) ≤ (K+1)*sequence R z p := by
      by_cases step : up R z (m+R+1)
      · have v := advance (R:=R) (z:=z) (n:=m+R+1) step
        rw [out] at v
        exact Nat.le_trans (by omega : sequence R z (m+R+1) ≤ sequence R z p) (leMul (by omega))
      · have v := factor (m+R+1) step
        rw [out] at v
        exact Nat.le_trans (Nat.le_of_eq v.symm)
          (Nat.mul_le_mul_right _ (Nat.le_trans q (Nat.le_succ _)))
    have max := Nat.le_trans a (Nat.mul_le_mul_left C small)
    have ke : k = C*((K+1)*sequence R z p)+1 := rfl
    omega
  · omega

theorem restrictions (hr : 4 ≤ R) (hz : 0 < z) (ht : 0 < T)
    (t : Tail (sequence R z) T N) {n : Nat} (hn : N ≤ n)
    (f : Flat (sequence R z) T n) : 2 ∣ T ∧ R+3 ≤ T ∧ 8 ≤ T := by
  have b := strictGap (by omega : 3 ≤ R) hz ht t hn f
  have e := periodEven hr hz t
  exact ⟨e,b,by omega⟩

theorem sameDivisor (hz : 0 < z) (t : Tail (sequence R z) T N) {n : Nat}
    (hn : N ≤ n) (down : ¬ up R z n) (grows : ¬ Flat (sequence R z) T (n+1)) :
    Nat.gcd (sequence R z n) (n+2) = Nat.gcd (sequence R z (n+T)) (n+T+2) := by
  obtain ⟨A,ax⟩ := affine t hn
  obtain ⟨B,byy⟩ := affine t (show N ≤ n+1 by omega)
  have eq1 := byy 1
  rw [Nat.one_mul,Nat.one_mul] at eq1
  have hb : 0 < B := by unfold Flat at grows; omega
  have dv (k : Nat) : sequence R z (n+1)+k*B ∣ sequence R z n+k*A := by
    rw [← byy k,← ax k,show n+1+k*T=n+k*T+1 by omega]
    exact ⟨_,(factor _ (alwaysDown hz t hn down k)).symm.trans (Nat.mul_comm _ _)⟩
  have prop := proportional (positive hz (n+1)) hb dv
  let d := Nat.gcd (sequence R z n) (n+2)
  let e := Nat.gcd (sequence R z (n+T)) (n+T+2)
  have base : d * sequence R z (n+1) = sequence R z n := factor n down
  have diff : A = d*B := by
    apply Nat.eq_of_mul_eq_mul_left (positive (R:=R) hz (n+1))
    rw [prop, ← base, Nat.mul_comm d (sequence R z (n+1)), Nat.mul_assoc]
  have no : ¬ up R z (n+T) := fun u => down (upBack hz t hn u)
  have eq2 : e * sequence R z (n+T+1) = sequence R z (n+T) := factor _ no
  have one := ax 1
  rw [Nat.one_mul,Nat.one_mul] at one
  have de : d = e := by
    apply Nat.eq_of_mul_eq_mul_right (positive (R:=R) hz (n+T+1))
    rw [eq2,one,show n+T+1=n+1+T by omega,eq1,Nat.mul_add,base,diff]
  exact de

/-- On a late progression both steps have the same kind. -/
theorem eightUp (hz : 0 < z) (t : Tail (sequence R z) 8 N) {n : Nat}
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
  ((M+8)*sequence R z n : Nat) - ((M*sequence R z (n+8) : Nat) : Int)

theorem errAdd (hz : 0 < z) (t : Tail (sequence R z) 8 N) {n : Nat}
    (hn : N+8 ≤ n) (a : up R z n) (M : Nat) :
    err R z M (n+1) + 8*(M : Int) = err R z M n + 8*((n : Int)+2+R) := by
  have v := eightUp hz t hn a
  have dist (x : Nat) : (M+8)*x + 8*M = M*(x+8)+8*x := by
    rw [Nat.add_mul M 8 x,Nat.mul_add M x 8,Nat.mul_comm M 8]
    omega
  have d := dist (n+2+R)
  unfold err
  rw [show n+1+8=n+8+1 by omega,advance (n:=n) a,advance (n:=n+8) v,
    Nat.add_assoc (sequence R z n),Nat.add_assoc (sequence R z (n+8)),
    show n+8+2+R=n+2+R+8 by omega,
    Nat.mul_add (M+8) (sequence R z n),Nat.mul_add M (sequence R z (n+8))]
  omega

theorem errDown (hz : 0 < z) (t : Tail (sequence R z) 8 N) {n : Nat}
    (hn : N ≤ n) (a : ¬ up R z n) (g : ¬ Flat (sequence R z) 8 (n+1))
    (M : Nat) : n%2 = 0 ∧
    (err R z M (n+1) ≤ 0 → err R z M n ≤ 2*err R z M (n+1)) := by
  let d := Nat.gcd (sequence R z n) (n+2)
  have dv : d ∣ 8 := divisorPeriod hz t hn a g
  have neq : d ≠ 1 := a
  have nz : d ≠ 0 := by intro e; rw [e] at dv; omega
  have dd : 2 ≤ d := by omega
  have even : n%2 = 0 := by
    have c : d ∣ n+2 := Nat.gcd_dvd_right _ _
    obtain ⟨q,hq⟩ := dv
    have small := Nat.le_of_dvd (by decide : 0 < 8) (show d ∣ 8 from ⟨q,hq⟩)
    have cases : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=8 := by omega
    rcases cases with e|e|e|e|e|e|e <;> rw [e] at c hq <;> omega
  refine ⟨even,?_⟩
  intro neg
  have same : d = Nat.gcd (sequence R z (n+8)) (n+8+2) :=
    sameDivisor hz t hn a g
  have low := factor n a
  have high := factor (n+8) (show ¬ up R z (n+8) from fun u => a (upBack hz t hn u))
  rw [← same] at high
  have lt : (M+8)*sequence R z (n+1) ≤ M*sequence R z (n+8+1) := by
    unfold err at neg
    rw [show n+1+8=n+8+1 by omega] at neg
    omega
  let b := (M+8)*sequence R z (n+1)
  let c := M*sequence R z (n+8+1)
  have e : d*(c-b) + d*b = d*c := by
    rw [← Nat.mul_add d, Nat.sub_add_cancel (show b ≤ c from lt)]
  have lower := Nat.mul_le_mul_right (c-b) dd
  have left : d*b = (M+8)*sequence R z n := by
    dsimp [b]
    rw [Nat.mul_left_comm d (M+8),show d*sequence R z (n+1)=sequence R z n from low]
  have right : d*c = M*sequence R z (n+8) := by
    dsimp [c]
    rw [Nat.mul_left_comm d M,high]
  unfold err
  rw [show n+1+8=n+8+1 by omega]
  change (((M+8)*sequence R z n : Nat) : Int) - ((M*sequence R z (n+8) : Nat) : Int) ≤
    2*((b : Int) - (c : Int))
  have bc : b ≤ c := lt
  omega

theorem zeroBeforeReturn (hz : 0 < z) (t : Tail (sequence R z) 8 N) {n : Nat}
    (hn : N+8 ≤ n) (g : ¬ Flat (sequence R z) 8 n)
    (f : Flat (sequence R z) 8 (n+1)) : err R z (n+2) n = 0 := by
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
  let L := sequence R z (n+1)
  have dv (k : Nat) : sequence R z n + k*A ∣ (n+2)*L + k*(8*L) := by
    have v := factor (n+k*8) (alwaysDown hz t (by omega : N ≤ n) down k)
    have w := flatAll t (show N ≤ n+1 by omega) f k
    rw [show n+1+k*8=n+k*8+1 by omega] at w
    rw [w] at v
    have a := Nat.gcd_dvd_right (sequence R z (n+k*8)) (n+k*8+2)
    obtain ⟨j,hj⟩ := a
    refine ⟨j,?_⟩
    rw [← Nat.mul_assoc k 8 L,← Nat.add_mul,← h k,
      show n+2+k*8=n+k*8+2 by omega,hj]
    rw [Nat.mul_assoc _ j L,Nat.mul_comm j L,← Nat.mul_assoc _ L j]
    exact congrArg (fun w => w*j) v
  have prop := proportional (positive hz n) pos dv
  have eq : sequence R z n * 8 = (n+2)*A := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < L from positive hz _)
    rw [Nat.mul_assoc (sequence R z n) 8 L,prop,
      Nat.mul_assoc (n+2) L A,Nat.mul_comm L A,Nat.mul_assoc (n+2) A L]
  unfold err
  rw [one,Nat.add_mul (n+2) 8,Nat.mul_add (n+2) (sequence R z n),
    Nat.mul_comm 8 (sequence R z n),eq]
  omega


/-- Two even updates separated by an addition cannot both be additions. -/
theorem threeSteps {p : Nat} (even : p%2 = 0) (u : up R z p)
    (v : up R z (p+1)) : ¬ up R z (p+2) := by
  intro w
  have a := oddInput u even
  have b := oddInput w (by omega)
  have e := advance (R:=R) (z:=z) (n:=p) u
  have f : sequence R z (p+2) = sequence R z (p+1)+(p+3)+R := advance v
  omega

/-- One step of the error estimate. A division is possible only at an
    even update. A nonpositive error is at least halved in magnitude. -/
theorem move8 (hz : 0 < z) (t : Tail (sequence R z) 8 N) {p : Nat}
    (hp : N+8 ≤ p) (j q : Nat) (g : ¬ Flat (sequence R z) 8 (p+(j+1))) :
    (up R z (p+j) ∧ err R z (p+q+1) (p+(j+1)) =
      err R z (p+q+1) (p+j) + 8*((R : Int)+j+1-q)) ∨
    (¬ up R z (p+j) ∧ (p+j)%2 = 0 ∧
      (0 < err R z (p+q+1) (p+(j+1)) ∨
        err R z (p+q+1) (p+j) ≤ 2*err R z (p+q+1) (p+(j+1)))) := by
  rw [← Nat.add_assoc p j 1] at g ⊢
  by_cases u : up R z (p+j)
  · have h := errAdd hz t (show N+8 ≤ p+j by omega) u (p+q+1)
    exact Or.inl ⟨u,by omega⟩
  · obtain ⟨b,h⟩ := errDown hz t (show N ≤ p+j by omega) u g (p+q+1)
    refine Or.inr ⟨u,b,?_⟩
    by_cases r : 0 < err R z (p+q+1) (p+j+1)
    · exact Or.inl r
    · exact Or.inr (h (by omega))

theorem startError {p : Nat} (hz : 0 < z) (f : Flat (sequence R z) 8 p) (M : Nat) :
    8 ≤ err R z M p := by
  unfold Flat at f
  unfold err
  rw [f,Nat.add_mul M 8]
  have h := positive (R:=R) hz p
  omega

set_option maxHeartbeats 3400000 in
theorem avoid6 (hr : 4 ≤ R) (hz : 0 < z) (t : Tail (sequence R z) 8 N)
    {p : Nat} (hp : N+8 ≤ p) (f : Flat (sequence R z) 8 p) (a : up R z p)
    (g1 : ¬ Flat (sequence R z) 8 (p+1))
    (g2 : ¬ Flat (sequence R z) 8 (p+2))
    (g3 : ¬ Flat (sequence R z) 8 (p+3))
    (g4 : ¬ Flat (sequence R z) 8 (p+4))
    (g5 : ¬ Flat (sequence R z) 8 (p+5)) :
    ¬ Flat (sequence R z) 8 (p+6) := by
  intro last
  have endEq : err R z (p+6+1) (p+5) = 0 :=
    zeroBeforeReturn hz t (n:=p+5) (by omega) g5 last
  have ini := startError hz f (p+6+1)
  have u0 := errAdd hz t hp a (p+6+1)
  have m1 : (up R z (p+1) ∧ err R z (p+6+1) (p+2) =
      err R z (p+6+1) (p+1) + 8*((R : Int)+1+1-6)) ∨
      (¬ up R z (p+1) ∧ (p+1)%2 = 0 ∧
        (0 < err R z (p+6+1) (p+2) ∨
         err R z (p+6+1) (p+1) ≤ 2*err R z (p+6+1) (p+2))) :=
    move8 hz t hp 1 6 g2
  have m2 : (up R z (p+2) ∧ err R z (p+6+1) (p+3) =
      err R z (p+6+1) (p+2) + 8*((R : Int)+2+1-6)) ∨
      (¬ up R z (p+2) ∧ (p+2)%2 = 0 ∧
        (0 < err R z (p+6+1) (p+3) ∨
         err R z (p+6+1) (p+2) ≤ 2*err R z (p+6+1) (p+3))) :=
    move8 hz t hp 2 6 g3
  have m3 : (up R z (p+3) ∧ err R z (p+6+1) (p+4) =
      err R z (p+6+1) (p+3) + 8*((R : Int)+3+1-6)) ∨
      (¬ up R z (p+3) ∧ (p+3)%2 = 0 ∧
        (0 < err R z (p+6+1) (p+4) ∨
         err R z (p+6+1) (p+3) ≤ 2*err R z (p+6+1) (p+4))) :=
    move8 hz t hp 3 6 g4
  have m4 : (up R z (p+4) ∧ err R z (p+6+1) (p+5) =
      err R z (p+6+1) (p+4) + 8*((R : Int)+4+1-6)) ∨
      (¬ up R z (p+4) ∧ (p+4)%2 = 0 ∧
        (0 < err R z (p+6+1) (p+5) ∨
         err R z (p+6+1) (p+4) ≤ 2*err R z (p+6+1) (p+5))) :=
    move8 hz t hp 4 6 g5
  have l1 : (-8 : Int) ≤ err R z (p+6+1) (p+1) := by omega
  clear ini u0
  by_cases even : p%2 = 0
  · have l2 : (-8 : Int) ≤ err R z (p+6+1) (p+2) := by omega
    have a1 : up R z (p+1) := by
      rcases m1 with h|h
      · exact h.1
      · omega
    have no2 := threeSteps even a a1
    have step2 := m2.resolve_left (fun h => no2 h.1)
    clear m2
    have l3 : (-4 : Int) ≤ err R z (p+6+1) (p+3) := by omega
    have l4 : (12 : Int) ≤ err R z (p+6+1) (p+4) := by omega
    have l5 : (1 : Int) ≤ err R z (p+6+1) (p+5) := by omega
    omega
  · rcases m1 with m1|m1
    · have l2 : (-8 : Int) ≤ err R z (p+6+1) (p+2) := by omega
      have l3 : (0 : Int) ≤ err R z (p+6+1) (p+3) := by omega
      have a2 : up R z (p+2) := by
        rcases m2 with h|h
        · exact h.1
        · omega
      have no3 : ¬ up R z (p+3) := threeSteps (p:=p+1) (by omega) m1.1 a2
      have step3 := m3.resolve_left (fun h => no3 h.1)
      clear m3
      have l4 : (0 : Int) ≤ err R z (p+6+1) (p+4) := by omega
      have l5 : (24 : Int) ≤ err R z (p+6+1) (p+5) := by omega
      omega
    · have l2 : (-4 : Int) ≤ err R z (p+6+1) (p+2) := by omega
      have l3 : (4 : Int) ≤ err R z (p+6+1) (p+3) := by omega
      have l4 : (1 : Int) ≤ err R z (p+6+1) (p+4) := by omega
      have l5 : (25 : Int) ≤ err R z (p+6+1) (p+5) := by omega
      omega

set_option maxHeartbeats 3400000 in
theorem avoid7 (hr : 4 ≤ R) (hz : 0 < z) (t : Tail (sequence R z) 8 N)
    {p : Nat} (hp : N+8 ≤ p) (f : Flat (sequence R z) 8 p) (a : up R z p)
    (g1 : ¬ Flat (sequence R z) 8 (p+1))
    (g2 : ¬ Flat (sequence R z) 8 (p+2))
    (g3 : ¬ Flat (sequence R z) 8 (p+3))
    (g4 : ¬ Flat (sequence R z) 8 (p+4))
    (g5 : ¬ Flat (sequence R z) 8 (p+5))
    (g6 : ¬ Flat (sequence R z) 8 (p+6)) :
    ¬ Flat (sequence R z) 8 (p+7) := by
  intro last
  have endEq : err R z (p+7+1) (p+6) = 0 :=
    zeroBeforeReturn hz t (n:=p+6) (by omega) g6 last
  have ini := startError hz f (p+7+1)
  have u0 := errAdd hz t hp a (p+7+1)
  have m1 : (up R z (p+1) ∧ err R z (p+7+1) (p+2) =
      err R z (p+7+1) (p+1) + 8*((R : Int)+1+1-7)) ∨
      (¬ up R z (p+1) ∧ (p+1)%2 = 0 ∧
        (0 < err R z (p+7+1) (p+2) ∨
         err R z (p+7+1) (p+1) ≤ 2*err R z (p+7+1) (p+2))) :=
    move8 hz t hp 1 7 g2
  have m2 : (up R z (p+2) ∧ err R z (p+7+1) (p+3) =
      err R z (p+7+1) (p+2) + 8*((R : Int)+2+1-7)) ∨
      (¬ up R z (p+2) ∧ (p+2)%2 = 0 ∧
        (0 < err R z (p+7+1) (p+3) ∨
         err R z (p+7+1) (p+2) ≤ 2*err R z (p+7+1) (p+3))) :=
    move8 hz t hp 2 7 g3
  have m3 : (up R z (p+3) ∧ err R z (p+7+1) (p+4) =
      err R z (p+7+1) (p+3) + 8*((R : Int)+3+1-7)) ∨
      (¬ up R z (p+3) ∧ (p+3)%2 = 0 ∧
        (0 < err R z (p+7+1) (p+4) ∨
         err R z (p+7+1) (p+3) ≤ 2*err R z (p+7+1) (p+4))) :=
    move8 hz t hp 3 7 g4
  have m4 : (up R z (p+4) ∧ err R z (p+7+1) (p+5) =
      err R z (p+7+1) (p+4) + 8*((R : Int)+4+1-7)) ∨
      (¬ up R z (p+4) ∧ (p+4)%2 = 0 ∧
        (0 < err R z (p+7+1) (p+5) ∨
         err R z (p+7+1) (p+4) ≤ 2*err R z (p+7+1) (p+5))) :=
    move8 hz t hp 4 7 g5
  have m5 : (up R z (p+5) ∧ err R z (p+7+1) (p+6) =
      err R z (p+7+1) (p+5) + 8*((R : Int)+5+1-7)) ∨
      (¬ up R z (p+5) ∧ (p+5)%2 = 0 ∧
        (0 < err R z (p+7+1) (p+6) ∨
         err R z (p+7+1) (p+5) ≤ 2*err R z (p+7+1) (p+6))) :=
    move8 hz t hp 5 7 g6
  have l1 : (-16 : Int) ≤ err R z (p+7+1) (p+1) := by omega
  clear ini u0
  by_cases even : p%2 = 0
  · have l2 : (-24 : Int) ≤ err R z (p+7+1) (p+2) := by omega
    have a1 : up R z (p+1) := by
      rcases m1 with h|h
      · exact h.1
      · omega
    have no2 := threeSteps even a a1
    have step2 := m2.resolve_left (fun h => no2 h.1)
    clear m2
    have l3 : (-12 : Int) ≤ err R z (p+7+1) (p+3) := by omega
    have l4 : (-4 : Int) ≤ err R z (p+7+1) (p+4) := by omega
    have l5 : (-2 : Int) ≤ err R z (p+7+1) (p+5) := by omega
    have l6 : (22 : Int) ≤ err R z (p+7+1) (p+6) := by omega
    omega
  · rcases m1 with m1|m1
    · have l2 : (-24 : Int) ≤ err R z (p+7+1) (p+2) := by omega
      have l3 : (-24 : Int) ≤ err R z (p+7+1) (p+3) := by omega
      have a2 : up R z (p+2) := by
        rcases m2 with h|h
        · exact h.1
        · omega
      have no3 : ¬ up R z (p+3) := threeSteps (p:=p+1) (by omega) m1.1 a2
      have step3 := m3.resolve_left (fun h => no3 h.1)
      clear m3
      have l4 : (-12 : Int) ≤ err R z (p+7+1) (p+4) := by omega
      have l5 : (4 : Int) ≤ err R z (p+7+1) (p+5) := by omega
      have l6 : (1 : Int) ≤ err R z (p+7+1) (p+6) := by omega
      omega
    · have l2 : (-8 : Int) ≤ err R z (p+7+1) (p+2) := by omega
      have l3 : (-8 : Int) ≤ err R z (p+7+1) (p+3) := by omega
      have l4 : (-4 : Int) ≤ err R z (p+7+1) (p+4) := by omega
      have l5 : (12 : Int) ≤ err R z (p+7+1) (p+5) := by omega
      have l6 : (1 : Int) ≤ err R z (p+7+1) (p+6) := by omega
      omega

set_option maxHeartbeats 3400000 in
theorem avoid8 (hr : 4 ≤ R) (hz : 0 < z) (t : Tail (sequence R z) 8 N)
    {p : Nat} (hp : N+8 ≤ p) (f : Flat (sequence R z) 8 p) (a : up R z p)
    (g1 : ¬ Flat (sequence R z) 8 (p+1))
    (g2 : ¬ Flat (sequence R z) 8 (p+2))
    (g3 : ¬ Flat (sequence R z) 8 (p+3))
    (g4 : ¬ Flat (sequence R z) 8 (p+4))
    (g5 : ¬ Flat (sequence R z) 8 (p+5))
    (g6 : ¬ Flat (sequence R z) 8 (p+6))
    (g7 : ¬ Flat (sequence R z) 8 (p+7)) :
    ¬ Flat (sequence R z) 8 (p+8) := by
  intro last
  have endEq : err R z (p+8+1) (p+7) = 0 :=
    zeroBeforeReturn hz t (n:=p+7) (by omega) g7 last
  have ini := startError hz f (p+8+1)
  have u0 := errAdd hz t hp a (p+8+1)
  have m1 : (up R z (p+1) ∧ err R z (p+8+1) (p+2) =
      err R z (p+8+1) (p+1) + 8*((R : Int)+1+1-8)) ∨
      (¬ up R z (p+1) ∧ (p+1)%2 = 0 ∧
        (0 < err R z (p+8+1) (p+2) ∨
         err R z (p+8+1) (p+1) ≤ 2*err R z (p+8+1) (p+2))) :=
    move8 hz t hp 1 8 g2
  have m2 : (up R z (p+2) ∧ err R z (p+8+1) (p+3) =
      err R z (p+8+1) (p+2) + 8*((R : Int)+2+1-8)) ∨
      (¬ up R z (p+2) ∧ (p+2)%2 = 0 ∧
        (0 < err R z (p+8+1) (p+3) ∨
         err R z (p+8+1) (p+2) ≤ 2*err R z (p+8+1) (p+3))) :=
    move8 hz t hp 2 8 g3
  have m3 : (up R z (p+3) ∧ err R z (p+8+1) (p+4) =
      err R z (p+8+1) (p+3) + 8*((R : Int)+3+1-8)) ∨
      (¬ up R z (p+3) ∧ (p+3)%2 = 0 ∧
        (0 < err R z (p+8+1) (p+4) ∨
         err R z (p+8+1) (p+3) ≤ 2*err R z (p+8+1) (p+4))) :=
    move8 hz t hp 3 8 g4
  have m4 : (up R z (p+4) ∧ err R z (p+8+1) (p+5) =
      err R z (p+8+1) (p+4) + 8*((R : Int)+4+1-8)) ∨
      (¬ up R z (p+4) ∧ (p+4)%2 = 0 ∧
        (0 < err R z (p+8+1) (p+5) ∨
         err R z (p+8+1) (p+4) ≤ 2*err R z (p+8+1) (p+5))) :=
    move8 hz t hp 4 8 g5
  have m5 : (up R z (p+5) ∧ err R z (p+8+1) (p+6) =
      err R z (p+8+1) (p+5) + 8*((R : Int)+5+1-8)) ∨
      (¬ up R z (p+5) ∧ (p+5)%2 = 0 ∧
        (0 < err R z (p+8+1) (p+6) ∨
         err R z (p+8+1) (p+5) ≤ 2*err R z (p+8+1) (p+6))) :=
    move8 hz t hp 5 8 g6
  have m6 : (up R z (p+6) ∧ err R z (p+8+1) (p+7) =
      err R z (p+8+1) (p+6) + 8*((R : Int)+6+1-8)) ∨
      (¬ up R z (p+6) ∧ (p+6)%2 = 0 ∧
        (0 < err R z (p+8+1) (p+7) ∨
         err R z (p+8+1) (p+6) ≤ 2*err R z (p+8+1) (p+7))) :=
    move8 hz t hp 6 8 g7
  have l1 : (-24 : Int) ≤ err R z (p+8+1) (p+1) := by omega
  clear ini u0
  by_cases even : p%2 = 0
  · have l2 : (-40 : Int) ≤ err R z (p+8+1) (p+2) := by omega
    have a1 : up R z (p+1) := by
      rcases m1 with h|h
      · exact h.1
      · omega
    have no2 := threeSteps even a a1
    have step2 := m2.resolve_left (fun h => no2 h.1)
    clear m2
    have l3 : (-20 : Int) ≤ err R z (p+8+1) (p+3) := by omega
    have l4 : (-20 : Int) ≤ err R z (p+8+1) (p+4) := by omega
    have l5 : (-12 : Int) ≤ err R z (p+8+1) (p+5) := by omega
    have l6 : (4 : Int) ≤ err R z (p+8+1) (p+6) := by omega
    have l7 : (1 : Int) ≤ err R z (p+8+1) (p+7) := by omega
    omega
  · rcases m1 with m1|m1
    · have l2 : (-40 : Int) ≤ err R z (p+8+1) (p+2) := by omega
      have l3 : (-48 : Int) ≤ err R z (p+8+1) (p+3) := by omega
      have a2 : up R z (p+2) := by
        rcases m2 with h|h
        · exact h.1
        · omega
      have no3 : ¬ up R z (p+3) := threeSteps (p:=p+1) (by omega) m1.1 a2
      have step3 := m3.resolve_left (fun h => no3 h.1)
      clear m3
      have l4 : (-24 : Int) ≤ err R z (p+8+1) (p+4) := by omega
      have l5 : (-16 : Int) ≤ err R z (p+8+1) (p+5) := by omega
      have l6 : (-8 : Int) ≤ err R z (p+8+1) (p+6) := by omega
      have l7 : (16 : Int) ≤ err R z (p+8+1) (p+7) := by omega
      omega
    · have l2 : (-12 : Int) ≤ err R z (p+8+1) (p+2) := by omega
      have l3 : (-20 : Int) ≤ err R z (p+8+1) (p+3) := by omega
      have l4 : (-20 : Int) ≤ err R z (p+8+1) (p+4) := by omega
      have l5 : (-12 : Int) ≤ err R z (p+8+1) (p+5) := by omega
      have l6 : (-6 : Int) ≤ err R z (p+8+1) (p+6) := by omega
      have l7 : (18 : Int) ≤ err R z (p+8+1) (p+7) := by omega
      omega


theorem noEightFlat (hr : 4 ≤ R) (hz : 0 < z) (t : Tail (sequence R z) 8 N)
    {n : Nat} (hn : N ≤ n) (f : Flat (sequence R z) 8 n) : False := by
  obtain ⟨q,hq,g,moves⟩ := flatMoves hz t hn f
  let p := q+8
  have hp : N+8 ≤ p := by dsimp [p]; omega
  have ff : Flat (sequence R z) 8 p := by
    have b := t q hq
    rw [show q+2*8=q+8+8 by omega] at b
    change sequence R z (q+8+8) = sequence R z (q+8)
    unfold Flat at g
    omega
  have allA (k : Nat) : up R z (p+k*8) := by
    rw [show p+k*8=q+(k+1)*8 by dsimp [p]; omega]
    exact moves _
  have a : up R z p := by simpa using allA 0
  have low : N ≤ p := by omega
  have quick := noQuickReturn hz (by decide : 0 < 8) t low ff allA
  have g1 : ¬ Flat (sequence R z) 8 (p+1) := quick 0 (by omega)
  have g2 : ¬ Flat (sequence R z) 8 (p+2) := quick 1 (by omega)
  have g3 : ¬ Flat (sequence R z) 8 (p+3) := quick 2 (by omega)
  have g4 : ¬ Flat (sequence R z) 8 (p+4) := quick 3 (by omega)
  have g5 : ¬ Flat (sequence R z) 8 (p+5) := quick 4 (by omega)
  have g6 := avoid6 hr hz t hp ff a g1 g2 g3 g4 g5
  have g7 := avoid7 hr hz t hp ff a g1 g2 g3 g4 g5 g6
  have g8 := avoid8 hr hz t hp ff a g1 g2 g3 g4 g5 g6 g7
  have b := t p low
  rw [show p+2*8=p+8+8 by omega] at b
  apply g8
  unfold Flat at ff ⊢
  omega

theorem finalBound (hr : 4 ≤ R) (hz : 0 < z) (ht : 0 < T)
    (t : Tail (sequence R z) T N) {n : Nat} (hn : N ≤ n)
    (f : Flat (sequence R z) T n) : 2 ∣ T ∧ R+3 ≤ T ∧ 10 ≤ T := by
  obtain ⟨ev,lb,u⟩ := restrictions hr hz ht t hn f
  have ne : T ≠ 8 := by
    intro e
    subst T
    exact noEightFlat hr hz t hn f
  exact ⟨ev,lb,by omega⟩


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

/-- Three distinct dividing residues occur after any cutoff if T > 8. -/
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

end AHU1929.A262922Division

open AHU1929.A262922Division

theorem OMA.solution : OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H1 := by
  intro R u T N hr hu ht _ _ tail flat _ _ few
  obtain ⟨p,hp,f⟩ := flat
  have low := (finalBound (R:=R) (z:=u) (T:=T) (N:=N) hr hu ht tail (n:=p) hp f).2.2
  obtain ⟨n,m,l,hn,hm,hl,nm,nl,ml,dn,dm,dl⟩ := threeDivisions R u N (T:=T) (by omega)
  rcases few n m l hn hm hl nm nl ml with e | e | e
  · exact dn e
  · exact dm e
  · exact dl e
