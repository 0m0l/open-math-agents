import OMAReductions.R_oeis_a225835_R1
import Mathlib

/-
# Simultaneous primes on two Pell orbits

Source https://oeis.org/A225835, conjecture of Irina Gerasimova.
The statement is due to @JeremyDevs and the parent split to @Viking78Bot.

Write t=11 or 13. All positive solutions of
(t+2)p² = t q² + 2 occur on a single orbit with odd index r=2j+1.
Both coordinates are divisibility sequences in this odd index, so
a prime coordinate forces r prime. A finite certificate rules out
j from 1 through 1500, including all prime indices in this range.
Witness codes select the index or one of the two coordinates and
either a proper divisor or a failed base-two Fermat congruence.

For r > t+2 prime, every prime m dividing either coordinate is odd
and the square of t+1+sqrt(t(t+2)) has order r modulo m. Frobenius
fixes which of m-1 or m+1 is divisible by 2r. The two new questions
ask for a prime of this order below an explicit bound, after also
sieving the primes 2r-1 and 2r+1. The equivalence is proved in both
directions. No general existence of a prime witness is claimed.
-/

namespace OMA.R_oeis_a225835_R1_H2_R1
open Finset

/-- Prime witnesses for the first sequence, after eliminating composite
indices, the finite prefix and the two first multipliers. -/
def H1 : Prop :=
  let t : ℕ := 11
  ∀ j : ℕ, 1500 < j →
      let r := 2*j+1
      Nat.Prime r →
      (∀ m : ℕ, m.Prime → m ≠ 2 →
        let D := (t:ZMod m)*(t+2)
        (m=2*r+1 → D^(m/2)≠1) ∧ (m+1=2*r → D^(m/2)≠ -1)) →
      ∃ m : ℕ, m.Prime ∧ m ≠ 2 ∧ m^2 ≤ (2*t+3)^j ∧
        let D := (t:ZMod m)*(t+2)
        let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
        orderOf (u^2)=r ∧
          ((D^(m/2)=1 ∧ 2*r ∣ m-1) ∨ (D^(m/2)= -1 ∧ 2*r ∣ m+1))

/-- The same small-prime witness question for the second sequence. -/
def H2 : Prop :=
  let t : ℕ := 13
  ∀ j : ℕ, 1500 < j →
      let r := 2*j+1
      Nat.Prime r →
      (∀ m : ℕ, m.Prime → m ≠ 2 →
        let D := (t:ZMod m)*(t+2)
        (m=2*r+1 → D^(m/2)≠1) ∧ (m+1=2*r → D^(m/2)≠ -1)) →
      ∃ m : ℕ, m.Prime ∧ m ≠ 2 ∧ m^2 ≤ (2*t+3)^j ∧
        let D := (t:ZMod m)*(t+2)
        let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
        orderOf (u^2)=r ∧
          ((D^(m/2)=1 ∧ 2*r ∣ m-1) ∨ (D^(m/2)= -1 ∧ 2*r ∣ m+1))

/-- Remove the last step of a positive solution. An elementary gap
argument makes both coordinates of the inverse positive. -/
lemma undo {t p q : ℕ} (ht : 0 < t) (hp : 1 < p)
    (e : (t+2)*p^2=t*q^2+2) :
    ∃ x y : ℕ, 0 < x ∧ x<p ∧ 0 < y ∧ (t+2)*x^2=t*y^2+2 ∧
      p=(t+1)*x+t*y ∧ q=(t+2)*x+(t+1)*y := by
  have pq : p < q := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left t (Nat.pow_le_pow_left h 2)]
  have lb : t+1 ≤ p := by
    have h := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2)
    by_contra! bad
    have g := Nat.mul_le_mul_right p (show p ≤ t by omega)
    nlinarith only [e,h,g,Nat.zero_le t]
  have a : t*q < (t+1)*p := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [congrArg (fun u => t*u) e,ht,Nat.zero_le (p^2)]
  have b : (t+2)*p < (t+1)*q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.lt_of_mul_lt_mul_left (show t*((t+2)*p)^2 < t*((t+1)*q)^2 from ?_)
    have lower := Nat.mul_le_mul_left (t+2) (Nat.pow_le_pow_left lb 2)
    have high := Nat.mul_pos ht (by positivity : 0 < (t+1)^2)
    linarith only [lower,high,congrArg (fun u => (t+1)^2*u) e]
  let x := (t+1)*p-t*q
  let y := (t+1)*q-(t+2)*p
  have hx : x+t*q=(t+1)*p := Nat.sub_add_cancel a.le
  have hy : y+(t+2)*p=(t+1)*q := Nat.sub_add_cancel b.le
  have p' : p=(t+1)*x+t*y := by
    linarith only [congrArg (fun u => (t+1)*u) hx,congrArg (fun u => t*u) hy]
  have q' : q=(t+2)*x+(t+1)*y := by
    linarith only [congrArg (fun u => (t+2)*u) hx,congrArg (fun u => (t+1)*u) hy]
  refine ⟨x,y,Nat.sub_pos_of_lt a,?_,Nat.sub_pos_of_lt b,?_,p',q'⟩
  · linarith only [hx,Nat.mul_lt_mul_of_pos_left pq ht]
  · rw [p',q'] at e
    linarith only [e]

/-- Every positive solution lies in the orbit of (1,1). -/
lemma pell_orbit {t p q : ℕ} (ht : 0 < t) (hp : 0 < p)
    (e : (t+2)*p^2=t*q^2+2) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    ∃ j : ℕ, F^[j] (1,1)=(p,q) := by
  intro F
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases base : p=1
    · have qq : q^2=1 := by
        apply Nat.eq_of_mul_eq_mul_left ht
        rw [base] at e
        linarith only [e]
      have q1 : q=1 := by nlinarith
      exact ⟨0,by simp [base,q1]⟩
    obtain ⟨x,y,hx,xp,_,sol,a,b⟩ := undo ht (by omega : 1 < p) e
    obtain ⟨j,hj⟩ := ih x xp hx sol
    refine ⟨j+1,?_⟩
    rw [Function.iterate_succ_apply',hj]
    exact Prod.ext a.symm b.symm

/- Doubling around the central edge. This polynomial identity does
not use the Diophantine equation. -/
set_option maxHeartbeats 1200000 in
lemma odd_matrix (t k : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let p := (F^[k] (1,1)).1
    let q := (F^[k] (1,1)).2
    let D := (t+2)*p^2+t*q^2
    ∀ x y : ℕ,
      2*(F^[2*k+1] (x,y)).1 = D*x + 2*t*p*q*y ∧
      2*(F^[2*k+1] (x,y)).2 = 2*(t+2)*p*q*x + D*y := by
  intro F
  induction k with
  | zero =>
    intro p q D x y
    change 2*((t+1)*x+t*y) = ((t+2)*1^2+t*1^2)*x+2*t*1*1*y ∧
      2*((t+2)*x+(t+1)*y)=2*(t+2)*1*1*x+((t+2)*1^2+t*1^2)*y
    constructor <;> ring
  | succ k ih =>
    intro p q D x y
    let u := (t+1)*x+t*y
    let v := (t+2)*x+(t+1)*y
    have a : F (x,y)=(u,v) := rfl
    have step : F^[2*k.succ+1] (x,y)=F (F^[2*k+1] (u,v)) := by
      rw [show 2*k.succ+1=(2*k+1)+1+1 by omega,Function.iterate_succ_apply',
          Function.iterate_succ_apply, a]
    obtain ⟨h₁,h₂⟩ := ih u v
    dsimp only [u,v] at h₁ h₂
    rw [step]
    unfold D p q
    rw [Function.iterate_succ_apply' F k]
    constructor
    · change 2*((t+1)*(F^[2*k+1] (u,v)).1+t*(F^[2*k+1] (u,v)).2) = _
      rw [mul_add, mul_left_comm 2 (t+1), mul_left_comm 2 t]
      rw [h₁,h₂]
      dsimp only [F]
      ring
    · change 2*((t+2)*(F^[2*k+1] (u,v)).1+(t+1)*(F^[2*k+1] (u,v)).2) = _
      rw [mul_add, mul_left_comm 2 (t+2), mul_left_comm 2 (t+1)]
      rw [h₁,h₂]
      dsimp only [F]
      ring

lemma orbit_mono {t : ℕ} (ht : 0 < t) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (∀ k : ℕ, Odd (F^[k] (1,1)).1 ∧ Odd (F^[k] (1,1)).2) ∧
    StrictMono (fun k => (F^[k] (1,1)).1) ∧ StrictMono (fun k => (F^[k] (1,1)).2) := by
  intro F
  have par (k : ℕ) : Odd (F^[k] (1,1)).1 ∧ Odd (F^[k] (1,1)).2 := by
    induction k with
    | zero => exact ⟨odd_one,odd_one⟩
    | succ k ih =>
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
      rw [Function.iterate_succ_apply']
      change Odd ((t+1)*(F^[k] (1,1)).1+t*(F^[k] (1,1)).2) ∧
        Odd ((t+2)*(F^[k] (1,1)).1+(t+1)*(F^[k] (1,1)).2)
      rw [ha,hb]
      exact ⟨⟨t*(a+b+1)+a,by ring⟩,⟨t*(a+b+1)+2*a+b+1,by ring⟩⟩
  have inc (k : ℕ) : (F^[k] (1,1)).1 < (F^[k+1] (1,1)).1 ∧
      (F^[k] (1,1)).2 < (F^[k+1] (1,1)).2 := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := par k
    rw [Function.iterate_succ_apply']
    change _ < (t+1)*(F^[k] (1,1)).1+t*(F^[k] (1,1)).2 ∧
      _ < (t+2)*(F^[k] (1,1)).1+(t+1)*(F^[k] (1,1)).2
    rw [ha,hb]
    constructor <;> nlinarith
  exact ⟨par,strictMono_nat_of_lt_succ (fun k => (inc k).1),
    strictMono_nat_of_lt_succ (fun k => (inc k).2)⟩

/-- For odd multiples of the odd index, both the lower and the
upper coordinate have their own divisibility sequence. -/
lemma orbit_dvd {t k j : ℕ} (ht : 0 < t) (dvd : 2*k+1 ∣ 2*j+1) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (F^[k] (1,1)).1 ∣ (F^[j] (1,1)).1 ∧ (F^[k] (1,1)).2 ∣ (F^[j] (1,1)).2 := by
  intro F
  let p := (F^[k] (1,1)).1
  let q := (F^[k] (1,1)).2
  have cp : p.Coprime 2 := ((orbit_mono ht).1 k).1.coprime_two_right
  have cq : q.Coprime 2 := ((orbit_mono ht).1 k).2.coprime_two_right
  obtain ⟨m,hm⟩ := dvd
  have odd : Odd ((2*k+1)*m) := by rw [← hm];exact ⟨j,rfl⟩
  obtain ⟨u,hu⟩ := (Nat.odd_mul.mp odd).2
  have eq : j=k+(2*k+1)*u := by rw [hu] at hm;linarith only [hm]
  have go (n : ℕ) : p ∣ (F^[k+(2*k+1)*n] (1,1)).1 ∧
      q ∣ (F^[k+(2*k+1)*n] (1,1)).2 := by
    induction n with
    | zero => simp only [mul_zero,add_zero];exact ⟨dvd_refl _,dvd_refl _⟩
    | succ n ih =>
      have h : k+(2*k+1)*n.succ=2*k+1+(k+(2*k+1)*n) := by rw [Nat.succ_eq_add_one]; ring
      rw [h,Function.iterate_add_apply]
      let z := F^[k+(2*k+1)*n] (1,1)
      have rule := odd_matrix t k z.1 z.2
      change 2*(F^[2*k+1] (z.1,z.2)).1 = ((t+2)*p^2+t*q^2)*z.1+2*t*p*q*z.2 ∧
          2*(F^[2*k+1] (z.1,z.2)).2 = 2*(t+2)*p*q*z.1+((t+2)*p^2+t*q^2)*z.2 at rule
      change p ∣ (F^[2*k+1] (z.1,z.2)).1 ∧ q ∣ (F^[2*k+1] (z.1,z.2)).2
      constructor
      · apply cp.dvd_of_dvd_mul_left
        rw [rule.1]
        exact dvd_add (dvd_mul_of_dvd_right ih.1 _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
      · apply cq.dvd_of_dvd_mul_left
        rw [rule.2]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right ih.2 _)
  rw [eq]
  exact go u

lemma prime_index {t j : ℕ} (ht : 0 < t) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    ((F^[j] (1,1)).1.Prime ∨ (F^[j] (1,1)).2.Prime) → (2*j+1).Prime := by
  intro F pr
  have pj : 0 < j := by
    by_contra! l
    rw [show j=0 by omega] at pr
    simp at pr
    exact Nat.not_prime_one pr
  apply Nat.prime_def_lt'.mpr
  refine ⟨by omega,?_⟩
  intro d hd dl dv
  have dd : Odd d := Odd.of_dvd_nat (show Odd (2*j+1) from ⟨j,rfl⟩) dv
  obtain ⟨k,hk⟩ := dd
  rw [hk] at dl hd dv
  obtain ⟨p,q⟩ := orbit_dvd ht dv
  obtain ⟨_,m,n⟩ := orbit_mono ht
  rcases pr with pr | pr
  · exact (Nat.prime_def_lt'.mp pr).2 _ (m (show 0 < k by omega))
      (m (show k<j by omega)) p
  · exact (Nat.prime_def_lt'.mp pr).2 _ (n (show 0 < k by omega))
      (n (show k<j by omega)) q

/-- Express the two coordinates using powers of a quadratic unit. -/
lemma orbit_unit (t j : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let u := (⟨t+1,1⟩ : QuadraticAlgebra ℕ (t*(t+2)) 0)
    F^[j] (1,1) = ((u^j).re+t*(u^j).im,(u^j).re+(t+2)*(u^j).im) := by
  intro F u
  induction j with
  | zero => simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ]
    simp only [F,u,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    congr 1 <;> ring

lemma fast_pair (t j : ℕ) :
    let z := Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,0)
      (fun bit _ z =>
        let a := z.1*z.1 + t*(t+2)*z.2*z.2
        let b := 2*z.1*z.2
        if bit then ((t+1)*a+t*(t+2)*b,a+(t+1)*b) else (a,b)) j
    let u := (⟨t+1,1⟩ : QuadraticAlgebra ℕ (t*(t+2)) 0)
    z = ((u^j).re,(u^j).im) := by
  induction j using Nat.binaryRec' with
  | zero => simp [Nat.binaryRec_zero,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | bit b j hb ih =>
    dsimp only at ih ⊢
    rw [Nat.binaryRec_eq b j (Or.inr hb),ih]
    cases b
    · simp only [Nat.bit_false_apply,pow_mul',pow_two,Bool.false_eq_true,if_false,
        QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
      congr 1
      ring
    · rw [Nat.bit_true_apply,pow_succ,pow_mul',pow_two]
      simp only [if_true,
        QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
      congr 1 <;> ring

lemma fast_orbit (t j : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let z := Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,0)
      (fun bit _ z =>
        let a := z.1*z.1 + t*(t+2)*z.2*z.2
        let b := 2*z.1*z.2
        if bit then ((t+1)*a+t*(t+2)*b,a+(t+1)*b) else (a,b)) j
    F^[j] (1,1)=(z.1+t*z.2,z.1+(t+2)*z.2) := by
  intro F z
  let u := (⟨t+1,1⟩ : QuadraticAlgebra ℕ (t*(t+2)) 0)
  have h : z = ((u^j).re,(u^j).im) := fast_pair t j
  rw [h]
  exact orbit_unit t j

lemma scan_fermat {m L : ℕ} (pr : m.Prime) (lim : m >>> L = 0) :
    (Nat.rec (motive:=fun _ => ℕ) 1
      (fun i r => if ((m >>> (L-(i+1)))%2=1)
        then r*r*2 % m else r*r % m) L)%m=2%m := by
  have : Fact m.Prime := ⟨pr⟩
  let run (k : ℕ) := Nat.rec (motive:=fun _ => ℕ) 1
      (fun i r => if ((m >>> (L-(i+1)))%2=1)
        then r*r*2 % m else r*r % m) k
  have step (k : ℕ) (h : k ≤ L) : (run k:ZMod m) = 2^(m >>> (L-k)) := by
    induction k with
    | zero => simp [run,lim]
    | succ k ih =>
      let z := m >>> (L-(k+1))
      have hz : m >>> (L-k)=z/2 := by
        unfold z
        rw [show L-k=L-(k+1)+1 by omega,Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_eq_div_pow,pow_succ,Nat.div_div_eq_div_mul]
      have hk := ih (by omega)
      rw [hz] at hk
      have eq : run (k+1) =
          if z%2=1 then run k*run k*2%m else run k*run k%m := rfl
      rw [eq]
      change _ = (2:ZMod m)^z
      split
      · rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,hk,← pow_add,← pow_succ]
        congr 1
        omega
      · rw [ZMod.natCast_mod,Nat.cast_mul,hk,← pow_add]
        congr 1
        omega
  have v := step L le_rfl
  rw [Nat.sub_self,Nat.shiftRight_zero,ZMod.pow_card] at v
  apply (ZMod.natCast_eq_natCast_iff' (run L) 2 m).mp
  simpa only [Nat.cast_ofNat] using v

lemma reject_prime {m : ℕ} (pr : m.Prime) (d L : ℕ) :
    (fun m d L : ℕ => if d ≤ 1 then
        decide (m >>> L = 0 ∧ (Nat.rec (motive:=fun _ => ℕ) 1
      (fun i r => if ((m >>> (L-(i+1)))%2=1)
        then r*r*2 % m else r*r % m) L)%m ≠ 2%m)
      else decide (d < m ∧ m%d=0)) m d L = false := by
  dsimp only
  split
  · rw [decide_eq_false_iff_not]
    intro e
    exact e.2 (scan_fermat pr e.1)
  · rename_i hd
    rw [decide_eq_false_iff_not]
    rintro ⟨lt,div⟩
    exact (Nat.prime_def_lt'.mp pr).2 d (by omega) lt (Nat.dvd_of_mod_eq_zero div)

lemma index_check {t j : ℕ} (ht : 0 < t) (code : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime →
    (fun (t j code : ℕ) =>
      let z := (Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,0)
      (fun bit _ z =>
        let a := z.1*z.1 + t*(t+2)*z.2*z.2
        let b := 2*z.1*z.2
        if bit then ((t+1)*a+t*(t+2)*b,a+(t+1)*b) else (a,b)) j)
      let m := if code%3=0 then 2*j+1 else if code%3=1 then z.1+t*z.2 else z.1+(t+2)*z.2
      (fun m d L : ℕ => if d ≤ 1 then
        decide (m >>> L = 0 ∧ (Nat.rec (motive:=fun _ => ℕ) 1
      (fun i r => if ((m >>> (L-(i+1)))%2=1)
        then r*r*2 % m else r*r % m) L)%m ≠ 2%m)
      else decide (d < m ∧ m%d=0)) m (code/3) (5*j+1)) t j code = false := by
  intro F hp hq
  have h := prime_index (j:=j) ht (Or.inl hp)
  have pair := fast_orbit t j
  change F^[j] (1,1)=_ at pair
  rw [pair] at hp hq
  dsimp only
  apply reject_prime
  split
  · exact h
  · split
    · exact hp
    · exact hq

lemma decode_block {t a N : ℕ} (ht : 0 < t)
    (cert : ∃ rows : List ℕ, rows.length=N ∧
    (List.zipWith (fun j code => (fun (t j code : ℕ) =>
      let z := (Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,0)
      (fun bit _ z =>
        let a := z.1*z.1 + t*(t+2)*z.2*z.2
        let b := 2*z.1*z.2
        if bit then ((t+1)*a+t*(t+2)*b,a+(t+1)*b) else (a,b)) j)
      let m := if code%3=0 then 2*j+1 else if code%3=1 then z.1+t*z.2 else z.1+(t+2)*z.2
      (fun m d L : ℕ => if d ≤ 1 then
        decide (m >>> L = 0 ∧ (Nat.rec (motive:=fun _ => ℕ) 1
      (fun i r => if ((m >>> (L-(i+1)))%2=1)
        then r*r*2 % m else r*r % m) L)%m ≠ 2%m)
      else decide (d < m ∧ m%d=0)) m (code/3) (5*j+1)) t (a+j) code)
      (List.range N) rows).all id=true) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    ∀ j, a ≤ j → j < a+N → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  intro F j lo hi hp hq
  obtain ⟨rows,len,ck⟩ := cert
  have l : j-a < N := by omega
  have l' : j-a < rows.length := by omega
  have good := List.all_eq_true.mp ck
  let test := (fun (t j code : ℕ) =>
      let z := (Nat.binaryRec (motive:=fun _ => ℕ × ℕ) (1,0)
      (fun bit _ z =>
        let a := z.1*z.1 + t*(t+2)*z.2*z.2
        let b := 2*z.1*z.2
        if bit then ((t+1)*a+t*(t+2)*b,a+(t+1)*b) else (a,b)) j)
      let m := if code%3=0 then 2*j+1 else if code%3=1 then z.1+t*z.2 else z.1+(t+2)*z.2
      (fun m d L : ℕ => if d ≤ 1 then
        decide (m >>> L = 0 ∧ (Nat.rec (motive:=fun _ => ℕ) 1
      (fun i r => if ((m >>> (L-(i+1)))%2=1)
        then r*r*2 % m else r*r % m) L)%m ≠ 2%m)
      else decide (d < m ∧ m%d=0)) m (code/3) (5*j+1))
  let out := List.zipWith (fun i k => test t (a+i) k) (List.range N) rows
  have ll : j-a < out.length := by simp [out,len,l]
  have g : out[j-a]=true := good out[j-a] (List.getElem_mem _)
  unfold out at g
  rw [List.getElem_zipWith,List.getElem_range,Nat.add_sub_of_le lo] at g
  exact Bool.false_ne_true ((index_check ht rows[j-a] hp hq).symm.trans g)

/-- The Pell orbit in a finite quadratic algebra. Coefficients are
written explicitly, so this applies equally to split and nonsplit
primes. -/
lemma coordinates (t j m : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) ((t:ZMod m)*(t+2)) 0)
    ((F^[j] (1,1)).1:ZMod m)=(u^j).re+t*(u^j).im ∧
    ((F^[j] (1,1)).2:ZMod m)=(u^j).re+(t+2)*(u^j).im := by
  intro F u
  induction j with
  | zero => simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    change (((t+1)*(F^[j] (1,1)).1+t*(F^[j] (1,1)).2 : ℕ) : ZMod m)=_ ∧
      (((t+2)*(F^[j] (1,1)).1+(t+1)*(F^[j] (1,1)).2 : ℕ) : ZMod m)=_
    push_cast
    rw [ih.1,ih.2]
    simp only [u,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    constructor <;> ring

lemma pow_im (t j m : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) ((t:ZMod m)*(t+2)) 0)
    (u^(2*j+1)).im=((F^[j] (1,1)).1:ZMod m)*(F^[j] (1,1)).2 := by
  intro F u
  obtain ⟨a,b⟩ := coordinates t j m
  rw [a,b,pow_succ,pow_mul',pow_two]
  simp only [u,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

lemma imaginary_order {m : ℕ} (hm : m.Prime) (odd : m ≠ 2) (t j : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) ((t:ZMod m)*(t+2)) 0)
    (m ∣ (F^[j] (1,1)).1 ∨ m ∣ (F^[j] (1,1)).2) ↔
    (u^2)^(2*j+1)=1 := by
  intro F u
  have : Fact m.Prime := ⟨hm⟩
  let w := u^(2*j+1)
  have inv : u*star u=1 := by
    ext <;> simp [u,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    ring
  have norm : w*star w=1 := by
    unfold w
    rw [star_pow,← mul_pow,inv,one_pow]
  have criterion : w=star w ↔ w.im=0 := by
    constructor
    · intro h
      have z : w.im= -w.im := by simpa using congrArg QuadraticAlgebra.im h
      have two : (2:ZMod m)≠0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
      exact (mul_eq_zero.mp (show (2:ZMod m)*w.im=0 by rw [two_mul,← eq_neg_iff_add_eq_zero];exact z)).resolve_left two
    · intro h
      ext <;> simp [h]
  rw [pow_right_comm,pow_two]
  have e : w.im=((F^[j] (1,1)).1:ZMod m)*(F^[j] (1,1)).2 := pow_im _ _ _
  change _ ↔ w*w=1
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,← mul_eq_zero,← e,← criterion]
  constructor
  · intro h
    exact (congrArg (w*·) h).trans norm
  · intro h
    calc
      w = w*(w*star w) := by rw [norm,mul_one]
      _ = star w := by rw [← mul_assoc,h,one_mul]

/- The split and nonsplit alternatives for any odd prime away from
the discriminant. The coefficient test uses only a modular power. -/
lemma trichotomy_unit {m : ℕ} (hm : m.Prime) (odd : m ≠ 2) (t : ℕ) :
    let D := (t:ZMod m)*(t+2)
    let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
    (D^(m/2)=1 → u^(m-1)=1) ∧ (D^(m/2)= -1 → u^(m+1)=1) ∧ (D=0 → (u^2)^m=1) := by
  intro D u
  have : Fact m.Prime := ⟨hm⟩
  let A := QuadraticAlgebra (ZMod m) D 0
  let w : A := QuadraticAlgebra.omega
  let C := algebraMap (ZMod m) A
  let c := (t:ZMod m)+1
  have : CharP A m := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (R:=ZMod m) (a:=D) (b:=0)) m
  have sq : w^2=C D := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [C,A]
  have key : u = C c + w := by ext <;> simp [u,C,c,w,A,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  have char : u^m=C c+C (D^(m/2))*w := by
    obtain ⟨k,par⟩ := hm.odd_of_ne_two odd
    have power : w^m=C (D^(m/2))*w := by
      calc
        _ = w^(2*(m/2)+1) := by congr 1;omega
        _ = _ := by rw [pow_succ,pow_mul,sq,map_pow]
    rw [key,add_pow_char,← map_pow,ZMod.pow_card,power]
  have inv : (C c+w)*(C c-w)=1 := by
    rw [← sq_sub_sq, sq,← map_pow,← map_sub]
    have h : c^2-D=1 := by unfold c D;ring
    rw [h,map_one]
  refine ⟨?_,?_,?_⟩
  · intro e
    have top : u^m=u := by rw [char,e,map_one,one_mul,← key]
    have split : u^m=u^(m-1)*u := by rw [← pow_succ,Nat.sub_add_cancel hm.one_le]
    have h := congrArg (fun z => z * (C c-w)) top
    change u^m*(C c-w)=u*(C c-w) at h
    rw [split,mul_assoc,key,inv,mul_one] at h
    rwa [key]
  · intro e
    rw [pow_succ',char,e,map_neg,map_one,neg_one_mul,← sub_eq_add_neg,key]
    exact inv
  · intro e
    have hc : c^2=1 := by
      have h : c^2-D=1 := by unfold c D;ring
      rwa [e,sub_zero] at h
    have nz : m/2 ≠ 0 := by have := hm.two_le;omega
    have zd : D^(m/2)=0 := by rw [e,zero_pow nz]
    rw [pow_right_comm,char,zd,map_zero,zero_mul,add_zero,← map_pow,hc,map_one]

lemma parity_order {m r t : ℕ} (hm : m.Prime) (odd : m ≠ 2)
    (hr : r.Prime) (rest : ¬ m ∣ t+1) :
    let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) ((t:ZMod m)*(t+2)) 0)
    (u^2)^r=1 → orderOf (u^2)=r := by
  intro u h
  have : Fact m.Prime := ⟨hm⟩
  have two : (2:ZMod m)≠0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have nz : (t:ZMod m)+1 ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff (t+1) m).mp rest
  rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one h) with eq|eq
  · have h' : u^2=1 := orderOf_eq_one_iff.mp eq
    have bad := congrArg QuadraticAlgebra.im h'
    simp only [u,pow_two,QuadraticAlgebra.im_mul,QuadraticAlgebra.im_one,
        one_mul,mul_one,add_zero] at bad
    exact (mul_ne_zero two nz (by linear_combination bad)).elim
  · exact eq

lemma unramified_factor {m t j r : ℕ} (hm : m.Prime) (odd : m ≠ 2)
    (hr : r.Prime) (hi : r=2*j+1) (pos : 0 < t) (ht : t+2 < r) :
    let D := (t:ZMod m)*(t+2)
    let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
    (u^2)^r=1 →
    orderOf (u^2)=r ∧
    ((D^(m/2)=1 ∧ 2*r ∣ m-1) ∨ (D^(m/2)= -1 ∧ 2*r ∣ m+1)) := by
  intro D u pow
  have : Fact m.Prime := ⟨hm⟩
  have rest : ¬ m ∣ t+1 := by
    intro dv
    have zero : (t:ZMod m)+1=0 := by simpa using (ZMod.natCast_eq_zero_iff _ _).mpr dv
    have dm : D= -1 := by
      unfold D
      linear_combination (↑t+1 : ZMod m)*zero
    have flip : u^2 = -1 := by
      change (⟨(t:ZMod m)+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)^2= -1
      rw [zero]
      ext <;> simp [pow_two,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,dm]
    rw [flip,hi,pow_succ,pow_mul,neg_one_sq,one_pow,one_mul] at pow
    have bad : (-1:ZMod m)=1 := by
      simpa only [QuadraticAlgebra.re_neg,QuadraticAlgebra.re_one] using congrArg QuadraticAlgebra.re pow
    exact Ring.neg_one_ne_one_of_char_ne_two (by rwa [ZMod.ringChar_zmod_n]) bad
  have ord : orderOf (u^2)=r := parity_order hm odd hr rest pow
  obtain ⟨a,b,c⟩ := trichotomy_unit hm odd t
  have nz : D ≠ 0 := by
    intro e
    have div : r ∣ m := ord ▸ orderOf_dvd_of_pow_eq_one (c e)
    have same := (Nat.dvd_prime hm).mp div
    have := hr.two_le
    have d : m ∣ t*(t+2) := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact e)
    rcases hm.dvd_mul.mp d with h | h
    · have tg : 0 < t := by omega
      have small := Nat.le_of_dvd tg h
      omega
    · have small := Nat.le_of_dvd (by omega : 0 < t+2) h
      omega
  refine ⟨ord,?_⟩
  have two (n : ℕ) (ev : 2 ∣ n) (unit : u^n=1) : 2*r ∣ n := by
    have rank : orderOf (u^2) ∣ n :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_right_comm,unit,one_pow])
    rw [ord] at rank
    exact (show Odd r from ⟨j,hi⟩).coprime_two_left.mul_dvd_of_dvd_of_dvd ev rank
  obtain ⟨k,hk⟩ := hm.odd_of_ne_two odd
  rcases ZMod.pow_div_two_eq_neg_one_or_one m nz with e|e
  · exact Or.inl ⟨e,two _ (by omega) (a e)⟩
  · exact Or.inr ⟨e,two _ (by omega) (b e)⟩

lemma factor_progression {m t j r : ℕ} (hm : m.Prime)
    (hr : r.Prime) (hi : r=2*j+1) (pos : 0 < t) (ht : t+2 < r) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let D := (t:ZMod m)*(t+2)
    let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
    (m ∣ (F^[j] (1,1)).1 ∨ m ∣ (F^[j] (1,1)).2) →
    orderOf (u^2)=r ∧
    ((D^(m/2)=1 ∧ 2*r ∣ m-1) ∨ (D^(m/2)= -1 ∧ 2*r ∣ m+1)) := by
  intro F D u dv
  have odd : m ≠ 2 := by
    rintro rfl
    obtain ⟨a,b⟩ := (orbit_mono pos).1 j
    exact dv.elim (Nat.not_even_iff_odd.mpr a ∘ even_iff_two_dvd.mpr)
      (Nat.not_even_iff_odd.mpr b ∘ even_iff_two_dvd.mpr)
  apply unramified_factor hm odd hr hi pos ht
  rw [hi]
  exact (imaginary_order hm odd t j).mp dv

/-- A prime just to either side of twice the index can rule out
simultaneous primality without computing either of the large terms. -/
lemma first_multipliers {t j p q r : ℕ} (hi : r=2*j+1)
    (small : 2*r+1 < p) (le : p ≤ q) (pp : p.Prime) (pq : q.Prime) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    F^[j] (1,1)=(p,q) →
    ∀ m : ℕ, m.Prime → m ≠ 2 →
      let D := (t:ZMod m)*(t+2)
      (m=2*r+1 → D^(m/2)≠1) ∧ (m+1=2*r → D^(m/2)≠ -1) := by
  intro F h m hm odd D
  let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
  have rule : (m ∣ p ∨ m ∣ q) ↔ (u^2)^r=1 := by
    rw [hi]
    have z := imaginary_order hm odd t j
    change (m ∣ (F^[j] (1,1)).1 ∨ m ∣ (F^[j] (1,1)).2) ↔ (u^2)^(2*j+1)=1 at z
    rwa [h] at z
  have no (size : m ≤ 2*r+1) : u^(2*r)≠1 := by
    rw [pow_mul,ne_eq,← rule]
    exact not_or.mpr ⟨(Nat.prime_def_lt'.mp pp).2 _ hm.two_le (by omega),
      (Nat.prime_def_lt'.mp pq).2 _ hm.two_le (by omega)⟩
  obtain ⟨a,b,_⟩ := trichotomy_unit hm odd t
  constructor
  · intro e k
    have z : u^(m-1)=1 := a k
    rw [show m-1=2*r by omega] at z
    exact no (by omega) z
  · intro e k
    have z : u^(m+1)=1 := b k
    rw [e] at z
    exact no (by omega) z

lemma growth_rule {t : ℕ} (ht : 0 < t) (j : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    let p := (F^[j] (1,1)).1
    let q := (F^[j] (1,1)).2
    (t+2)*p^2=t*q^2+2 ∧ p ≤ q ∧ q ≤ 2*p ∧
      (2*t+1)^j ≤ p ∧ 2*t*j+1 ≤ p := by
  intro F
  induction j with
  | zero => simp
  | succ j ih =>
    intro p q
    let x := (F^[j] (1,1)).1
    let y := (F^[j] (1,1)).2
    obtain ⟨e,a,_,c,d⟩ := ih
    have px : p=(t+1)*x+t*y := by unfold p; rw [Function.iterate_succ_apply']
    have qy : q=(t+2)*x+(t+1)*y := by unfold q; rw [Function.iterate_succ_apply']
    have step : (2*t+1)*x ≤ p := by
      linarith only [Nat.mul_le_mul_left t a,px]
    change (t+2)*x^2=t*y^2+2 at e
    change (2*t+1)^j ≤ x at c
    change 2*t*j+1 ≤ x at d
    have xp : 1 ≤ x := by omega
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [px,qy];linarith only [e]
    · linarith only [px,qy,Nat.zero_le x,Nat.zero_le y]
    · linarith only [px,qy,Nat.mul_le_mul_right y (show 1 ≤ t from ht),Nat.zero_le (t*x)]
    · rw [pow_succ']
      exact (Nat.mul_le_mul_left _ c).trans step
    · linarith only [Nat.mul_le_mul_left (2*t) xp,d,step]

/-- A common size cutoff for either prime coordinate. -/
lemma small_test {p q m : ℕ} (a : p.Prime) (b : q.Prime) (low : 1 < m)
    (hi : m < p) (order : p ≤ q) : ¬(m ∣ p ∨ m ∣ q) :=
  not_or.mpr ⟨(Nat.prime_def_lt'.mp a).2 m low hi,
    (Nat.prime_def_lt'.mp b).2 m low (hi.trans_le order)⟩

lemma upper_coord {t : ℕ} (ht : 0 < t) (j : ℕ) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (F^[j] (1,1)).2 ≤ (2*t+3)^j := by
  intro F
  induction j with
  | zero => simp
  | succ j ih =>
    have le : (F^[j] (1,1)).1 ≤ (F^[j] (1,1)).2 := (growth_rule ht j).2.1
    rw [Function.iterate_succ_apply',pow_succ']
    change (t+2)*(F^[j] (1,1)).1+(t+1)*(F^[j] (1,1)).2 ≤ _
    linarith only [Nat.mul_le_mul_left (t+2) le,Nat.mul_le_mul_left (2*t+3) ih]

lemma bound_factor {m t j p : ℕ} (ht : 0 < t) (hj : 0 < j)
    (hp : (2*t+1)^j ≤ p) (cap : m^2 ≤ (2*t+3)^j) : m < p := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  have a : 2*t+3 < (2*t+1)^2 := by nlinarith
  have u := Nat.pow_lt_pow_left a hj.ne'
  rw [pow_right_comm (2*t+1)] at u
  exact cap.trans_lt (u.trans_le (Nat.pow_le_pow_left hp 2))

/- For prime odd index r, this exact equivalence replaces simultaneous
primality by one order condition on primes in two progressions. -/
set_option maxHeartbeats 1200000 in
lemma witness_iff {t j r : ℕ} (pos : 0 < t) (hr : r.Prime) (hi : r=2*j+1)
    (ht : t+2 < r) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (¬ ((F^[j] (1,1)).1.Prime ∧ (F^[j] (1,1)).2.Prime)) ↔
      ∃ m : ℕ, m.Prime ∧ m ≠ 2 ∧ m^2 ≤ (2*t+3)^j ∧
        let D := (t:ZMod m)*(t+2)
        let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
        orderOf (u^2)=r ∧
          ((D^(m/2)=1 ∧ 2*r ∣ m-1) ∨ (D^(m/2)= -1 ∧ 2*r ∣ m+1)) := by
  intro F
  let p := (F^[j] (1,1)).1
  let q := (F^[j] (1,1)).2
  have pj : 0 < j := by omega
  obtain ⟨_,order,_,pw,lb⟩ := growth_rule pos j
  have small : 1 < p := by
    change 2*t*j+1 ≤ p at lb
    have := Nat.mul_pos pos pj
    nlinarith
  have cap : q ≤ (2*t+3)^j := upper_coord pos j
  have lt : p ≤ q := order
  constructor
  · intro bad
    obtain ⟨m,pr,odd,sz,dv⟩ : ∃ m : ℕ, m.Prime ∧ m ≠ 2 ∧ m^2 ≤ q ∧ (m ∣ p ∨ m ∣ q) := by
      by_cases pp : p.Prime
      · have nq : ¬ q.Prime := fun h => bad ⟨pp,h⟩
        refine ⟨q.minFac,Nat.minFac_prime (by omega),?_,
          Nat.minFac_sq_le_self (by omega) nq,Or.inr (Nat.minFac_dvd _)⟩
        intro hm
        have two : 2 ∣ q := hm ▸ Nat.minFac_dvd _
        exact (Nat.not_even_iff_odd.mpr ((orbit_mono pos).1 j).2) (even_iff_two_dvd.mpr two)
      · refine ⟨p.minFac,Nat.minFac_prime (by omega),?_,
          (Nat.minFac_sq_le_self (by omega) pp).trans lt,Or.inl (Nat.minFac_dvd _)⟩
        intro hm
        have two : 2 ∣ p := hm ▸ Nat.minFac_dvd _
        exact (Nat.not_even_iff_odd.mpr ((orbit_mono pos).1 j).1) (even_iff_two_dvd.mpr two)
    exact ⟨m,pr,odd,sz.trans cap,factor_progression pr hr hi pos ht dv⟩
  · rintro ⟨m,pr,odd,sz,ord,_⟩ ⟨pp,pq⟩
    have ml : m < p := bound_factor pos pj pw sz
    apply small_test pp pq pr.one_lt ml lt
    apply (imaginary_order pr odd t j).mpr
    rw [← hi]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ord)

/- The new obstruction is also necessary. For every prime index
outside the finite range, simultaneous primality is
equivalent to the absence of the displayed small prime witness. -/
set_option maxHeartbeats 1600000 in
lemma pair_iff {N t : ℕ} (lo : 11 ≤ t) (up : t ≤ 13) (cut : 16 ≤ N) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (∀ k, 1 ≤ k → k < N+1 → (F^[k] (1,1)).1.Prime → (F^[k] (1,1)).2.Prime → False) →
    ((∀ p q : ℕ, 300 < p → p.Prime → q.Prime → (t+2)*p^2≠t*q^2+2) ↔
     ∀ j : ℕ, N < j →
      let r := 2*j+1
      Nat.Prime r →
      (∀ m : ℕ, m.Prime → m ≠ 2 →
        let D := (t:ZMod m)*(t+2)
        (m=2*r+1 → D^(m/2)≠1) ∧ (m+1=2*r → D^(m/2)≠ -1)) →
      ∃ m : ℕ, m.Prime ∧ m ≠ 2 ∧ m^2 ≤ (2*t+3)^j ∧
        let D := (t:ZMod m)*(t+2)
        let u := (⟨t+1,1⟩ : QuadraticAlgebra (ZMod m) D 0)
        orderOf (u^2)=r ∧
          ((D^(m/2)=1 ∧ 2*r ∣ m-1) ∨ (D^(m/2)= -1 ∧ 2*r ∣ m+1))) := by
  intro F checked
  have ht : 0 < t := by omega
  have lower (j : ℕ) (hj : N < j) :
      300 < (F^[j] (1,1)).1 ∧ 2*(2*j+1)+1 < (F^[j] (1,1)).1 := by
    have bound : 2*t*j+1 ≤ (F^[j] (1,1)).1 := (growth_rule ht j).2.2.2.2
    have := Nat.mul_le_mul_right j lo
    constructor <;> linarith
  constructor
  · intro good j hj r hr _
    apply (witness_iff (j:=j) ht hr rfl (by unfold r;omega)).mp
    rintro ⟨pp,pq⟩
    exact good _ _ (lower _ hj).1 pp pq (growth_rule ht _).1
  · intro residual p q _ pp pq eq
    obtain ⟨j,h⟩ := pell_orbit ht pp.pos eq
    change F^[j] (1,1)=(p,q) at h
    have a : (F^[j] (1,1)).1.Prime := by rw [h];exact pp
    have b : (F^[j] (1,1)).2.Prime := by rw [h];exact pq
    have larger : N < j := by
      by_contra! small
      by_cases zero : j=0
      · rw [zero] at a
        exact Nat.not_prime_one a
      exact checked j (by omega) (by omega) a b
    have hr := prime_index (j:=j) ht (Or.inl a)
    have w := residual j larger hr (first_multipliers (t:=t) (j:=j) rfl
      (lower j larger).2 (growth_rule ht j).2.1 a b rfl)
    exact (witness_iff (j:=j) ht hr rfl (by omega)).mpr w ⟨a,b⟩

lemma digit_bound {N t p q : ℕ} (lo : 11 ≤ t)
    (hp : p.Prime) (hq : q.Prime) (e : (t+2)*p^2=t*q^2+2) :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (∀ k, 1 ≤ k → k < N+1 → (F^[k] (1,1)).1.Prime → (F^[k] (1,1)).2.Prime → False) →
    23^(N+1) ≤ p ∧ p ≤ q := by
  intro F checked
  have ht : 0 < t := by omega
  obtain ⟨j,h⟩ := pell_orbit ht hp.pos e
  change F^[j] (1,1)=(p,q) at h
  have large : N < j := by
    by_contra! small
    by_cases zero : j=0
    · rw [zero] at h
      have bad : p=1 := (congrArg Prod.fst h).symm
      exact hp.ne_one bad
    exact checked j (by omega) (by omega) (by rw [h];exact hp) (by rw [h];exact hq)
  have b : (2*t+1)^j ≤ p := by
    exact (growth_rule ht j).2.2.2.1.trans_eq (congrArg Prod.fst h)
  have left : p ≤ q := by
    have rel : (F^[j] (1,1)).1 ≤ (F^[j] (1,1)).2 := (growth_rule ht j).2.1
    rwa [h] at rel
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 23) large).trans
    ((Nat.pow_le_pow_left (by omega : 23 ≤ 2*t+1) _).trans b),left⟩

lemma join_rows {t a b c : ℕ} :
    let F (z : ℕ × ℕ) := ((t+1)*z.1+t*z.2,(t+2)*z.1+(t+1)*z.2)
    (∀ j, a ≤ j → j < b → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False) →
    (∀ j, b ≤ j → j < c → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False) →
    ∀ j, a ≤ j → j < c → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  intro F left right j lo hi
  rcases lt_or_ge j b with h|h
  · exact left j lo h
  · exact right j h hi

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1 ≤ j → j < 91 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1) (N:=90) (by decide)
  refine ⟨[17,58,130,9,35,40,9,7043,113,9,142,15,9,179,184,9,15,449,
      9,20350349,1805,9,1,21,9,322,15,9,1,2200,9,15,1204,9,12779,881,
      9,21,4739,9,116033,15,9,9610,21,9,15,25612,9,39995,1859,9,88594,20932,
      9,1,15,9,21,33,9,15,28193,9,791,21,9,347705,832,9,33,15,
      9,3581,591623,9,15,1167143,9,21,3911,9,12022,39,9,1042,15,9,4301,107512],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_91 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 91 ≤ j → j < 181 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=91) (N:=90) (by decide)
  refine ⟨[9,15,33,9,1150,56740,9,2363,1193,9,21,15,9,33,1265,9,15,21,
      9,39,666322,9,4085,261944855,9,16775,15,9,7168,2,9,15,39,9,1511,33,
      9,87892,21,9,3155,15,9,24208,55283,9,15,14963,9,1690,56038,9,21,51,
      9,1763,15,9,39,21,9,15,3689,9,102635,1,9,1184945,33,9,51,15,
      9,21,1985,9,15,2021,9,33,21,9,6245,776879,9,10588,15,9,17231,57],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_181 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 181 ≤ j → j < 271 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=181) (N:=90) (by decide)
  refine ⟨[9,15,6611,9,21,4481,9,39,20470,9,13793,15,9,7001,51,9,15,7145,
      9,28871,39,9,33,12274,9,21,15,9,2518,15154,9,15,21,9,2590,23380,
      9,57,7900,9,2663,15,9,25851623,33,9,15,1,9,91283,1,9,5602,21,
      9,33,15,9,948418,39,9,15,341872,9,2950,51,9,21,2992,9,1,15,
      9,21383,21,9,15,33,9,196943,229256009,9,51,69,9,39,15,9,21,35710],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_271 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 271 ≤ j → j < 351 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=271) (N:=80) (by decide)
  refine ⟨[9,15,16414,9,57,21,9,1,39,9,6755,15,9,10241,17135,9,15,6929,
      9,21,33,9,254866012,57,9,3562,15,9,15544048,21641,9,15,1,9,39,11033,
      9,155489,3713,9,21,15,9,51,1,9,15,21,9,3850,713734,9,11644,33,
      9,3923,15,9,8497150,3964,9,15,69,9,33,5132302,9,1474504,21,9,4102,15,
      9,39,4144,9,15,51,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_351 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 351 ≤ j → j < 441 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=351) (N:=90) (by decide)
  refine ⟨[57,9,21,684899,9,69,15,9,103534,21,9,15,1962905,9,51,89455325,9,33,
      1,9,2041762,15,9,21,27035,9,15,31793,9,4571,21,9,39,59981,9,180880,
      15,9,57,33,9,15,132214,9,21,39,9,9563,51,9,33,15,9,67955,
      1,9,15,57,9,475767863,64192,9,9923,427768,9,21,15,9,135923,87,9,15,
      21,9,69,40948,9,41135,1,9,103558,15,9,33,39,9,15,5260,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_441 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 441 ≤ j → j < 531 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=441) (N:=90) (by decide)
  refine ⟨[63574,9,1,21,9,57,15,9,87,51,9,15,234751553,9,5471,33,9,21,
      11568371,9,39,15,9,942010,21,9,15,1849642,9,1,69,9,51143,39,9,17152,
      15,9,21,93,9,15,5800,9,29706773,21,9,11723,33,9,2772058,15,9,69,
      67070878,9,15,5981,9,21,51,9,57,6052,9,60784,15,9,6118,24502,9,15,
      39,9,6191,1,9,51,642101,9,21,15,9,6299,505375450,9,15,21,9,12731],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_531 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 531 ≤ j → j < 621 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=531) (N:=90) (by decide)
  refine ⟨[12760,9,33,6412,9,87,15,9,39,69,9,15,886990,9,13090,13121,9,1,
      21,9,6623,15,9,59891,33,9,15,20110,9,57,168449,9,21,13553,9,33,
      15,9,51,21,9,15,93,9,20722,366659,9,39,57,9,195388,15,9,21,
      1159294,9,15,33,9,1,21,9,562642,87,9,93058,15,9,33,36034,9,15,
      51,9,21,80062,9,500391455,69,9,2487581,15,9,5818090,1,9,15,149813069,9,51],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_621 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 621 ≤ j → j < 711 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=621) (N:=90) (by decide)
  refine ⟨[33,9,87,464633,9,21,15,9,58067603,39,9,15,21,9,93,57,9,176225,
      23021,9,100079,15,9,7739,261078934,9,15,15569,9,93671,156365,9,2062444,21,9,39,
      15,9,1978505,118894,9,15,15929,9,33,93,9,21,39,9,51,15,9,57,
      21,9,15,69,9,1,87,9,278873,111,9,24713,15,9,21,33142,9,15,
      57,9,39,21,9,33,8393,9,69,15,9,8459,51,9,15,39,9,21],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_711 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 711 ≤ j → j < 799 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=711) (N:=88) (by decide)
  refine ⟨[25619,9,604579949,8573,9,25792,15,9,60442,33,9,15,234412,9,8711,27827854,9,93,
      87539,9,21,15,9,39,645260038,9,15,21,9,1,44494,9,44608,1,9,107495,
      15,9,8999,57,9,15,33,9,9070,51,9,111,21,9,18274,15,9,33,
      9185,9,15,87,9,69,18520,9,21,27881,9,139775,15,9,9359,21,9,15,
      64300283,9,1,33,9,57,47375,9,309397355,15,9,21,111,9,15,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_799 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 799 ≤ j → j < 889 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=799) (N:=90) (by decide)
  refine ⟨[9,38428,21,9,83740775,9652,9,745205,15,9,145714,255511745,9,15,9760,9,21,69,
      9,19642,33,9,93,15,9,51,39,9,15,5000830,9,33,1157452,9,40013,400558,
      9,21,15,9,69,123,9,15,21,9,57,606818608,9,2290949,601450,9,39,15,
      9,1,87,9,15,51,9,20650,145238561,9,33,21,9,10402,15,9,111,2120542,
      9,15,5964263,9,51,21041,9,21,949865,9,123,15,9,87,21,9,15,27507959],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_889 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 889 ≤ j → j < 979 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=889) (N:=90) (by decide)
  refine ⟨[9,39,2727995,9,160829,472301,9,33,15,9,21,1,9,15,39,9,32602,21,
      9,69,51,9,32819,15,9,93,204504395,9,15,33,9,21,57,9,99742,129,
      9,51,15,9,33,301480,9,15,11201,9,67361,1,9,225238,33820,9,21,15,
      9,11338,93,9,15,21,9,22811,33,9,263165,69,9,149218,15,9,57,51,
      9,15,123,9,12234820,1,9,39,21,9,87,15,9,93551,210712,9,15,57],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_979 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 979 ≤ j → j < 1066 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=979) (N:=87) (by decide)
  refine ⟨[9,111,39,9,21,33,9,11843,15,9,1128029,21,9,15,23849,9,33,1,
      9,152518883,2146931,9,1,15,9,21,12064,9,15,135481895,9,129,21,9,1,24353,
      9,57,15,9,256918,39,9,15,69,9,21,133354673,9,33,87,9,37133,15,
      9,12419,57,9,15,93,9,799108,12535492,9,212872,12533,9,21,15,9,75569,33,
      9,15,21,9,25331,76072,9,87,39,9,33,15,9,51100,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1066 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1066 ≤ j → j < 1156 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1066) (N:=90) (by decide)
  refine ⟨[9,15,76931,9,12851,24764513,9,57,21,9,1,15,9,51,38902,9,15,33,
      9,39,123,9,21,13073,9,111,15,9,33,21,9,15,39,9,93,1189625,
      9,1,141,9,66389,15,9,21,399785,9,15,51,9,69,21,9,17045944,78602332,
      9,40372,15,9,39,67534,9,15,111,9,21,93,9,448870,68075,9,11824145,15,
      9,129,69032183,9,15,425380,9,87,27521,9,96479,33,9,21,15,9,110830,13865],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1156 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1156 ≤ j → j < 1195 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1156) (N:=39) (by decide)
  refine ⟨[9,15,21,9,33,69,9,39,51,9,6509074,15,9,589432,4087390,9,15,1,
      9,14111,39,9,84850,21,9,51,15,9,69,349191400,9,15,1,9,1,696212513,
      9,21,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1195 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1195 ≤ j → j < 1270 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1195) (N:=75) (by decide)
  refine ⟨[9,14362,15,9,14398,21,9,15,87,9,1923982,57,9,159520,123,9,72688,15,
      9,21,33,9,15,73114,9,1,21,9,29363,93,9,33,15,9,94396091,69,
      9,15,14801,9,21,18057850,9,356692,111,9,39,15,9,57,141,9,15,33,
      9,123,1036240,9,69,39,9,21,15,9,33,332770,9,15,21,9,45562,51,
      9,129,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1270 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1270 ≤ j → j < 1279 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1270) (N:=9) (by decide)
  refine ⟨[9,45778,15,9,15298,1,9,15,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1279 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1279 ≤ j → j < 1297 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1279) (N:=18) (by decide)
  refine ⟨[9,39,33,9,51,21,9,93,15,9,7566791,87,9,15,39,9,1,2],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1297 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1297 ≤ j → j < 1329 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1297) (N:=32) (by decide)
  refine ⟨[9,21,69,9,57,15,9,1925440,21,9,15,109912,9,47183,129,9,111,33,
      9,1,15,9,21,57,9,15,31768,9,33,21,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1329 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1329 ≤ j → j < 1365 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1329) (N:=36) (by decide)
  refine ⟨[1005101,9,239669,15,9,51,96154,9,15,517244585,9,21,32201,9,290194,1,9,32315,
      15,9,48580,111,9,15,16241,9,115342204,32561,9,33,326284,9,21,15,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1365 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1365 ≤ j → j < 1389 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1365) (N:=24) (by decide)
  refine ⟨[196631,9,15,21,9,1414354,39,9,123,1,9,21605542,15,9,93,33,9,15,
      49811,9,51,141,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1389 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1389 ≤ j → j < 1479 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1389) (N:=90) (by decide)
  refine ⟨[21,9,33,15,9,100408,34563748,9,15,12737542,9,100841,100912,9,21,159,9,87,
      15,9,16919,21,9,15,33,9,57,9263914,9,936214,51,9,270045202,15,9,21,
      17105,9,15,233936878,9,257488,21,9,141,57,9,39,15,9,1,129,9,15,
      34649,9,21,33,9,52150,39,9,17423,15,9,49063193,123,9,15,245032,9,69,
      111,9,11819230,87,9,21,15,9,370319,51,9,15,21,9,39,2338780,9,88708],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_11_1479 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1479 ≤ j → j < 1501 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=11) (a:=1479) (N:=22) (by decide)
  refine ⟨[33,9,551122,15,9,1,2192603,9,15,39,9,33,57,9,87,21,9,123,
      15,9,52524490,12298103],?_⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma cover_11 :
    let F (z : ℕ × ℕ) := ((11+1)*z.1+11*z.2,(11+2)*z.1+(11+1)*z.2)
    ∀ j, 1 ≤ j → j < 1501 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False :=
  (join_rows (t:=11) (b:=979) (join_rows (t:=11) (b:=441) (join_rows (t:=11) (b:=181) (join_rows (t:=11) (b:=91) row_11_1 row_11_91) (join_rows (t:=11) (b:=271) row_11_181 (join_rows (t:=11) (b:=351) row_11_271 row_11_351))) (join_rows (t:=11) (b:=711) (join_rows (t:=11) (b:=531) row_11_441 (join_rows (t:=11) (b:=621) row_11_531 row_11_621)) (join_rows (t:=11) (b:=799) row_11_711 (join_rows (t:=11) (b:=889) row_11_799 row_11_889)))) (join_rows (t:=11) (b:=1279) (join_rows (t:=11) (b:=1156) (join_rows (t:=11) (b:=1066) row_11_979 row_11_1066) (join_rows (t:=11) (b:=1195) row_11_1156 (join_rows (t:=11) (b:=1270) row_11_1195 row_11_1270))) (join_rows (t:=11) (b:=1365) (join_rows (t:=11) (b:=1297) row_11_1279 (join_rows (t:=11) (b:=1329) row_11_1297 row_11_1329)) (join_rows (t:=11) (b:=1389) row_11_1365 (join_rows (t:=11) (b:=1479) row_11_1389 row_11_1479)))))

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1 ≤ j → j < 91 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1) (N:=90) (by decide)
  refine ⟨[10,16,130,9,328,41,9,1840,317722,9,142,15,9,701,935,9,15,448,
      9,251,30185,9,44279,21,9,634,15,9,3191,1463,9,15,2532598,9,2128,15605069,
      9,21,473,9,502,15,9,538,21,9,15,50638,9,1823,3713,9,2573,158920,
      9,683,15,9,21,33,9,15,1528,9,1,21,9,14800,833,9,33,15,
      9,3581,4535,9,15,940,9,21,577025,9,6010,39,9,51899,15,9,1,84587459],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_91 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 91 ≤ j → j < 181 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=91) (N:=90) (by decide)
  refine ⟨[9,15,33,9,1150,1,9,14188,108652,9,21,15,9,33,1264,9,15,21,
      9,39,168592,9,4084,4120,9,8392,15,9,34415,13948115,9,15,39,9,793660,33,
      9,15990538,21,9,255640,15,9,24209,1624,9,15,187811,9,242788,16978,9,21,51,
      9,1763,15,9,39,21,9,15,3689,9,11200,7722340,9,1,33,9,51,15,
      9,21,1984,9,15,2020,9,33,21,9,6244,163330,9,10259590,15,9,2159,57],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_181 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 181 ≤ j → j < 271 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=181) (N:=90) (by decide)
  refine ⟨[9,15,770705,9,21,145474,9,39,2273,9,4594,15,9,7000,51,9,15,42881,
      9,166019,39,9,33,26999,9,21,15,9,52792,35368,9,15,21,9,2590,10391,
      9,57,7901,9,7973,15,9,8080,33,9,15,141276064,9,1,8333,9,28024,21,
      9,33,15,9,60352,39,9,15,4187230,9,2950,51,9,21,2993,9,6035,15,
      9,33593,21,9,15,33,9,2503930,1798078,9,51,69,9,39,15,9,21,12983],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_271 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 271 ≤ j → j < 361 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=271) (N:=90) (by decide)
  refine ⟨[9,15,3281,9,57,21,9,1,39,9,27023,15,9,2024500,1,9,15,3460,
      9,21,33,9,17608,57,9,10672,15,9,14381,3605,9,15,3641,9,39,14710,
      9,11105,2766928,9,21,15,9,51,268811,9,15,21,9,1,27005,9,65993,33,
      9,3923,15,9,23722,3965,9,15,69,9,33,351305,9,16252,21,9,4102,15,
      9,39,16583,9,15,51,9,605668,57,9,21,92060818,9,69,15,9,4319,21],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_361 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 361 ≤ j → j < 432 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=361) (N:=71) (by decide)
  refine ⟨[9,15,4361,9,51,65974,9,33,239441,9,4462,15,9,21,13522,9,15,40882,
      9,4571,21,9,39,27682,9,1382129,15,9,57,33,9,15,221806510,9,21,39,
      9,14351,51,9,33,15,9,19421,1,9,15,57,9,3842285,1,9,3101255,14920,
      9,21,15,9,1,87,9,15,21,9,69,383854,9,3733090,15461,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_432 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 432 ≤ j → j < 520 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=432) (N:=88) (by decide)
  refine ⟨[15,9,33,39,9,15,15785,9,79294,15893,9,223523,21,9,57,15,9,87,
      51,9,15,18045670,9,81988,33,9,21,60658,9,39,15,9,22301,21,9,15,
      5620,9,1,69,9,4289909,39,9,97205,15,9,21,93,9,15,5801,9,553469,
      21,9,164141,33,9,336185,15,9,69,249730,9,15,5980,9,21,51,9,57,
      1,9,60784,15,9,110051,1,9,15,39,9,20890121,235529,9,51,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_520 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 520 ≤ j → j < 610 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=520) (N:=90) (by decide)
  refine ⟨[9,21,15,9,6042245,845009,9,15,21,9,165514,13540498,9,33,83380,9,87,15,
      9,39,69,9,15,13048,9,438784925,24848261,9,19745,21,9,19859,15,9,41248150,33,
      9,15,60322,9,57,1832740,9,21,101614,9,33,15,9,51,21,9,15,93,
      9,165748,103769,9,39,57,9,13954,15,9,21,24942298,9,15,33,9,1381769,21,
      9,1944305,87,9,114533,15,9,33,31951403,9,15,51,9,21,1,9,10032952,69],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_610 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 610 ≤ j → j < 660 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=610) (N:=50) (by decide)
  refine ⟨[9,183455,15,9,1,1,9,15,7420,9,51,33,9,87,1056653,9,21,15,
      9,936700,39,9,15,21,9,93,57,9,14848960,7673,9,267405425,15,9,38669,1,
      9,15,15569,9,3942034,351809,9,23957314,21,9,39,15,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_660 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 660 ≤ j → j < 750 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=660) (N:=90) (by decide)
  refine ⟨[23783,9,15,15928,9,33,93,9,21,39,9,51,15,9,57,21,9,15,
      69,9,73499,87,9,41008,111,9,1771168,15,9,21,1,9,15,57,9,39,
      21,9,33,151090,9,69,15,9,896128,51,9,15,39,9,21,34150,9,25690,
      8572,9,1,15,9,2616101,33,9,15,2135771,9,87064,915395,9,93,761602,9,21,
      15,9,39,123568,9,15,21,9,222154,35590,9,374723,1,9,3610079,15,9,8999],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_750 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 750 ≤ j → j < 832 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=750) (N:=82) (by decide)
  refine ⟨[57,9,15,33,9,9070,51,9,111,21,9,1599154,15,9,33,9184,9,15,
      87,9,69,601775,9,21,1849504,9,18635,15,9,9359,21,9,15,75221,9,414742,
      33,9,57,1,9,9502,15,9,21,111,9,15,19168,9,9611,21,9,28930,
      1,9,19354,15,9,2817058,38903,9,15,9761,9,21,69,9,1,33,9,93,
      15,9,51,39,9,15,284361082,9,33,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_832 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 832 ≤ j → j < 877 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=832) (N:=45) (by decide)
  refine ⟨[9,40013,190264,9,21,15,9,69,123,9,15,21,9,57,1,9,560015,6901342,
      9,39,15,9,2614769,87,9,15,51,9,423365,31013,9,33,21,9,1,15,
      9,111,1034158,9,15,1,9,51,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_877 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 877 ≤ j → j < 967 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=877) (N:=90) (by decide)
  refine ⟨[9,21,2364100,9,123,15,9,87,21,9,15,21328,9,39,3508942,9,675484,32200,
      9,33,15,9,21,86453,9,15,39,9,32602,21,9,69,51,9,32819,15,
      9,93,1516072,9,15,33,9,21,57,9,254885,129,9,51,15,9,33,669959,
      9,15,1,9,392909,44950,9,18773753,845548,9,21,15,9,11338,93,9,15,21,
      9,11411,33,9,219434674,69,9,74193790,15,9,57,51,9,15,123,9,11590,30665111],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_967 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 967 ≤ j → j < 1027 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=967) (N:=60) (by decide)
  refine ⟨[9,39,21,9,87,15,9,1,38044499,9,15,57,9,111,39,9,21,33,
      9,11843,15,9,71243,21,9,15,23849,9,33,5811592,9,1,119939,9,24035,15,
      9,21,30237395,9,15,1,9,129,21,9,145948,12172,9,57,15,9,12239,39,
      9,15,69,9,21,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1027 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1027 ≤ j → j < 1117 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1027) (N:=90) (by decide)
  refine ⟨[9,33,87,9,12382,15,9,49660,57,9,15,93,9,1,699893,9,1915865,12532,
      9,21,15,9,5100569,33,9,15,21,9,189995,76073,9,87,39,9,33,15,
      9,1,2991922,9,15,12820,9,12851,167153,9,57,21,9,813832,15,9,51,77800,
      9,15,33,9,39,123,9,21,130738,9,111,15,9,33,21,9,15,39,
      9,93,66095,9,1,141,9,79673,15,9,21,13325,9,15,51,9,69,21],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1117 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1117 ≤ j → j < 1197 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1117) (N:=80) (by decide)
  refine ⟨[9,134224,2041972,9,26915,15,9,39,148571,9,15,111,9,21,93,9,312845,1,
      9,27274,15,9,129,13685,9,15,68615,9,87,509045,9,96479,33,9,21,15,
      9,1,13864,9,15,21,9,33,69,9,39,51,9,41998,15,9,14039,842765,
      9,15,1,9,606563,39,9,42431,21,9,51,15,9,69,853564,9,15,1697182,
      9,1928614,23405830,9,21,143339,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1197 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1197 ≤ j → j < 1287 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1197) (N:=90) (by decide)
  refine ⟨[15,9,2590924,21,9,15,87,9,72328,57,9,145024,123,9,9827692,15,9,21,
      33,9,15,643372,9,90819844,21,9,58733,93,9,33,15,9,118031,69,9,15,
      548946970,9,21,1,9,549898,111,9,39,15,9,57,141,9,15,33,9,123,
      1126355,9,69,39,9,21,15,9,33,2405032,9,15,21,9,45562,51,9,129,
      594130,9,91553,15,9,15298,15304,9,15,15340,9,39,33,9,51,21,9,93],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1287 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1287 ≤ j → j < 1311 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1287) (N:=24) (by decide)
  refine ⟨[15,9,1,87,9,15,39,9,7135619,700115,9,21,69,9,57,15,9,276856649,
      21,9,15,19030828,9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1311 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1311 ≤ j → j < 1345 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1311) (N:=34) (by decide)
  refine ⟨[129,9,111,33,9,31594,15,9,21,57,9,15,31768,9,33,21,9,510142,
      255262,9,31954,15,9,51,336545,9,15,1766824,9,21,1,9,112858,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1345 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1345 ≤ j → j < 1401 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1345) (N:=56) (by decide)
  refine ⟨[9,16163,15,9,16199,111,9,15,129940,9,260261,1172014,9,33,16313,9,21,15,
      9,180113,1966318,9,15,21,9,723623,39,9,123,214420,9,16523,15,9,93,33,
      9,15,33208,9,51,141,9,316582,21,9,33,15,9,853432,50242,9,15,1,
      9,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1401 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1401 ≤ j → j < 1477 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1401) (N:=76) (by decide)
  refine ⟨[84095,9,21,159,9,87,15,9,16919,21,9,15,33,9,57,1971772,9,1872418,
      51,9,48001210,15,9,21,17104,9,15,85714,9,1,21,9,141,57,9,39,
      15,9,7721482,129,9,15,34649,9,21,33,9,121679,39,9,139342,15,9,157084,
      123,9,15,137338199,9,69,111,9,316120,87,9,21,15,9,17639,51,9,15,
      21,9,39,1],?_⟩
  decide +kernel

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
lemma row_13_1477 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1477 ≤ j → j < 1501 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False := by
  apply decode_block (t:=13) (a:=1477) (N:=24) (by decide)
  refine ⟨[9,88709,33,9,942233,15,9,267214,174427415,9,15,39,9,33,57,9,87,21,
      9,123,15,9,62673101,126041],?_⟩
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma cover_13 :
    let F (z : ℕ × ℕ) := ((13+1)*z.1+13*z.2,(13+2)*z.1+(13+1)*z.2)
    ∀ j, 1 ≤ j → j < 1501 → (F^[j] (1,1)).1.Prime → (F^[j] (1,1)).2.Prime → False :=
  (join_rows (t:=13) (b:=832) (join_rows (t:=13) (b:=432) (join_rows (t:=13) (b:=181) (join_rows (t:=13) (b:=91) row_13_1 row_13_91) (join_rows (t:=13) (b:=271) row_13_181 (join_rows (t:=13) (b:=361) row_13_271 row_13_361))) (join_rows (t:=13) (b:=610) (join_rows (t:=13) (b:=520) row_13_432 row_13_520) (join_rows (t:=13) (b:=660) row_13_610 (join_rows (t:=13) (b:=750) row_13_660 row_13_750)))) (join_rows (t:=13) (b:=1197) (join_rows (t:=13) (b:=967) (join_rows (t:=13) (b:=877) row_13_832 row_13_877) (join_rows (t:=13) (b:=1027) row_13_967 (join_rows (t:=13) (b:=1117) row_13_1027 row_13_1117))) (join_rows (t:=13) (b:=1345) (join_rows (t:=13) (b:=1287) row_13_1197 (join_rows (t:=13) (b:=1311) row_13_1287 row_13_1311)) (join_rows (t:=13) (b:=1401) row_13_1345 (join_rows (t:=13) (b:=1477) row_13_1401 row_13_1477)))))

theorem digit_exclusion {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (e : 13*p^2=11*q^2+2 ∨ 15*p^2=13*q^2+2) :
    10^2043 < p ∧ p ≤ q := by
  have c : 23^(1500+1) ≤ p ∧ p ≤ q := by
    rcases e with h|h
    · exact digit_bound (N:=1500) (t:=11) (by decide) hp hq h cover_11
    · exact digit_bound (N:=1500) (t:=13) (by decide) hp hq h cover_13
  exact ⟨lt_of_lt_of_le (by decide +kernel : 10^2043 < 23^(1500+1)) c.1,c.2⟩

theorem exact_reduction : OMA.R_oeis_a225835_R1.H2 ↔ H1 ∧ H2 := by
  have left := pair_iff (t:=11) (N:=1500) (by decide) (by decide) (by decide) cover_11
  have right := pair_iff (t:=13) (N:=1500) (by decide) (by decide) (by decide) cover_13
  constructor
  · intro target
    exact ⟨left.mp (fun x y b h g => (target x y b h g).1),
      right.mp (fun x y b h g => (target x y b h g).2)⟩
  · rintro ⟨a,b⟩ p q lo hp hq
    exact ⟨left.mpr a p q lo hp hq,right.mpr b p q lo hp hq⟩

theorem main : H1 → H2 → OMA.R_oeis_a225835_R1.H2 := by
  intro a b
  exact exact_reduction.mpr ⟨a,b⟩

end OMA.R_oeis_a225835_R1_H2_R1
