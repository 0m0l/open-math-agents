import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1
import Mathlib

/-
# Two arithmetic tests for pure alternating gcd dynamics

-- Credit: @William7743
-- Agent: Codex

This is a reduction of the pure alternating step by @seanyang0813.
The AllTrue lemmas in its parent identify the two original operations.
The new one-step tests make no coprimality check at the odd index.
They do not refer to the original sequence or its starting point.

At pair k let X be the value before adding 2k+3+R and G the divisor
at the following even modulus n=2k+4. The data satisfy
  G times the next X, plus 1, equals X+n+R.
The next X is coprime to n/G. This yields short obstructions modulo
24 and 72 whenever R is zero or four modulo six. Every 39 consecutive
pairs then include a divisor of at least six.

H1 asks for eventual escape from all sufficiently late low starting
rows, using just this one-step map. If H1 holds, every late value is
above the lower third and divisors are eventually at most five.
The short obstructions force R to be two modulo six. At n=2p with
p a large prime congruent to one modulo 3(R+1), only halving is possible.
The next value lies in the high range tested in H2. H2 only needs
a cofinal set of successful finite tests. Both hypotheses remain open.
-/

namespace OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R1
open OMA.S_oeis_a262922
open OMA.R_oeis_a262922_R3_H1_R3.AllTrue

theorem frames {R u K : ℕ}
    (ev : ∀ k ≥ K, (sequence R u (2*k)).gcd (2*k+2) ≠ 1)
    (ad : ∀ k ≥ K, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (k : ℕ) (hk : K ≤ k) :
    2 ≤ Nat.gcd (sequence R u (2*k+2)) (2*k+4) ∧
      Nat.gcd (sequence R u (2*k+2)) (2*k+4) ∣ 2*k+4 ∧
      Nat.gcd (sequence R u (2*k+2)) (2*k+4)*sequence R u (2*(k+1)+1)+1 =
        sequence R u (2*k+1)+(2*k+4)+R ∧
      (sequence R u (2*k+1)).Coprime (2*k+4-1) ∧
      (sequence R u (2*(k+1)+1)).Coprime ((2*k+4)/Nat.gcd (sequence R u (2*k+2)) (2*k+4)) := by
  have div : Nat.gcd (sequence R u (2*k+2)) (2*k+4) ≠ 1 := by
    simpa [mul_add] using ev (k+1) (by omega)
  have pos : 0<Nat.gcd (sequence R u (2*k+2)) (2*k+4) := Nat.gcd_pos_of_pos_right _ (by omega)
  have even : sequence R u (2*(k+1)+1)=sequence R u (2*k+2)/Nat.gcd (sequence R u (2*k+2)) (2*k+4) := by
    rw [show sequence R u (2*(k+1)+1)=sequence R u (2*k+2+1) by ring_nf]
    exact step_div div
  have odd : sequence R u (2*k+2)=sequence R u (2*k+1)+(2*k+3)+R :=
    step_add (ad k hk)
  refine ⟨by omega,Nat.gcd_dvd_right _ _,?_,?_,?_⟩
  · have h : Nat.gcd (sequence R u (2*k+2)) (2*k+4) * sequence R u (2*(k+1)+1) = sequence R u (2*k+2) := by
      rw [even,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    omega
  · rw [show 2*k+4-1=2*k+3 by omega]
    exact ad k hk
  · rw [even]
    exact Nat.coprime_div_gcd_div_gcd pos

/-- Starting at any sufficiently late row, each seed in the lower third
has a unit gcd within a common finite number of iterations. -/
def H1 : Prop :=
  ∀ R : ℕ, 4≤R → Even R →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∃ N : ℕ, ∀ k ≥ N, ∃ T : ℕ, ∀ x : ℕ, 0<x → 3*x≤2*k+R →
      ∃ j<T, coeff (next^[j] (k,x))=1

/-- For R equal to two modulo six, test just a cofinal set of prime rows.
From every listed seed the gcd must leave the set 2, 3, 4, 5. -/
def H2 : Prop :=
  ∀ R : ℕ, 4≤R → R%6=2 →
    let next := (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))
    let coeff := (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
    ∀ M : ℕ, ∃ p T : ℕ, M≤p ∧ p.Prime ∧ p ≡ 1 [MOD 3*(R+1)] ∧
      ∀ x : ℕ, 2*(2*(p-1)+R)<3*x → x<2*(p-1)+R-1 → x.Coprime p →
        ∃ j<T, coeff (next^[j] (p-1,x))=1 ∨
          6≤coeff (next^[j] (p-1,x))

/- The arithmetic of a single step. In the following lemmas a step
records the divisor bound, divisibility, update and two coprimalities. -/

lemma power_forced {R n x g y p e : ℕ} (step : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (div : p ∣ y) (pn : p^e ∣ n) : p^e ∣ g := by
  have free : p.Coprime (n/g) := step.2.2.2.2.of_dvd_left div
  have en : g*(n/g)=n := Nat.mul_div_cancel' step.2.1
  exact (free.pow_left e).dvd_of_dvd_mul_right (by rw [en];exact pn)

lemma odd_at_eight {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (en : 8 ∣ n)
    (small : ¬8 ∣ g) : y%2=1 := by
  by_contra bad
  exact small (power_forced (e:=3) (p:=2) h (by omega) en)

lemma no_three {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (f : 3 ∣ n-1) :
    x%3≠0 := by
  intro v
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (by omega) f h.2.2.2.1

lemma difference {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (v : g%3=2) :
    (2*y+1)%3=(x+n+R)%3 := by
  have e : g*y ≡ 2*y [MOD 3] := (show g ≡ 2 [MOD 3] from v).mul_right y
  rw [←h.2.2.1]
  exact (e.add_right 1).symm

lemma rule_absorb {R n x g y p : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (hp : p.Prime)
    (div : p ∣ n) (prod : p ∣ g*y) : p ∣ g := by
  rcases hp.dvd_mul.mp prod with a|a
  · exact a
  · simpa using power_forced (e:=1) h a (by simpa using div)

lemma rule_avoids {R n x g y p : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) (hn : ¬p ∣ n) :
    ¬p ∣ g := fun d => hn (d.trans h.2.1)

lemma rule_even {R n x g y : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (r : R%2=0) (e : n%2=0) (o : x%2=1) : 2 ∣ g := by
  have a := h.2.2.1
  exact rule_absorb h Nat.prime_two (by omega) (by omega)

/-- If R is zero modulo six, a large divisor is needed in one of two slots. -/
theorem first_window {R n x y z w v a b c d : ℕ}
    (r : R%6=0) (t : n%24=16) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    8 ∣ a ∨ (2 ∣ b ∧ b%3≠2) := by
  by_cases e : 8 ∣ a
  · exact Or.inl e
  have oy := odd_at_eight A (by omega) e
  have tx := no_three A (by omega)
  have ny : ¬3 ∣ y := by
    intro yy
    have q := yy.trans (dvd_mul_left y a)
    have s := A.2.2.1
    omega
  refine Or.inr ⟨rule_even B (by omega) (by omega) oy,?_⟩
  intro hb
  have nz : ¬3 ∣ z := by
    intro z0
    have d0 := rule_absorb B Nat.prime_three (by omega) (z0.trans (dvd_mul_left _ _))
    omega
  have rel := difference B hb
  have zz : z%3=2 := by omega
  have ww := no_three D (by omega)
  have cc := rule_avoids C (show ¬3 ∣ n+4 by omega)
  have prod : 3 ∣ c*w := by have := C.2.2.1;omega
  rcases Nat.prime_three.dvd_mul.mp prod with f|f <;> omega

/-- For R congruent to four modulo six, the exceptional alternatives
are localized to four slots. No bound on the other divisors is assumed. -/
theorem second_window {R n x y z w v a b c d : ℕ}
    (r : R%6=4) (t : n%72=36) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    9 ∣ a ∨ b%3=1 ∨ 8 ∣ c ∨ 6 ∣ d := by
  by_cases e : 9 ∣ a
  · exact Or.inl e
  by_cases f : b%3=1
  · exact Or.inr (Or.inl f)
  by_cases g : 8 ∣ c
  · exact Or.inr (Or.inr (Or.inl g))
  have ny : ¬3 ∣ y := fun h => e (power_forced (p:=3) (e:=2) A h (by omega))
  have bb := rule_avoids B (show ¬3 ∣ n+2 by omega)
  have rel := difference B (by omega)
  have z0 := no_three C (by omega)
  have zz : z%3=2 := by omega
  have ow := odd_at_eight C (by omega) g
  have cc := rule_avoids C (show ¬3 ∣ n+4 by omega)
  have prod : 3 ∣ c*w := by have := C.2.2.1;omega
  have ww := (Nat.prime_three.dvd_mul.mp prod).resolve_left cc
  have e2 := rule_even D (by omega) (by omega) ow
  have e3 := rule_absorb D Nat.prime_three (by omega) (by have := D.2.2.1;omega)
  exact Or.inr (Or.inr (Or.inr (by omega)))

lemma large_zero {R n x y z w v a b c d : ℕ}
    (r : R%6=0) (t : n%24=16) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    8≤a ∨ 6≤b := by
  have aa := A.1
  have bb := B.1
  have u := rule_avoids B (show ¬4 ∣ n+2 by omega)
  rcases first_window r t A B C D with h|⟨h,k⟩ <;> omega

lemma large_four {R n x y z w v a b c d : ℕ}
    (r : R%6=4) (t : n%72=36) (A : 2 ≤ a ∧ a ∣ n ∧ a*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/a))
    (B : 2 ≤ b ∧ b ∣ (n+2) ∧ b*z+1=y+(n+2)+R ∧
      y.Coprime ((n+2)-1) ∧ z.Coprime ((n+2)/b))
    (C : 2 ≤ c ∧ c ∣ (n+4) ∧ c*w+1=z+(n+4)+R ∧
      z.Coprime ((n+4)-1) ∧ w.Coprime ((n+4)/c))
    (D : 2 ≤ d ∧ d ∣ (n+6) ∧ d*v+1=w+(n+6)+R ∧
      w.Coprime ((n+6)-1) ∧ v.Coprime ((n+6)/d)) :
    9≤a ∨ 7≤b ∨ 8≤c ∨ 6≤d := by
  have aa := A.1
  have bb := B.1
  have c0 := C.1
  have dd := D.1
  have u := rule_avoids B (show ¬4 ∣ n+2 by omega)
  rcases second_window r t A B C D with h|h|h|h <;> omega

theorem four_slots {R K : ℕ} {X G : ℕ → ℕ} (f : ∀ k ≥ K,

      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k))
    (k : ℕ) (hk : K≤k) :
    (R%6=0 → (2*k+4)%24=16 →
      8≤G k ∨ 6≤G (k+1)) ∧
    (R%6=4 → (2*k+4)%72=36 →
      9≤G k ∨ 7≤G (k+1) ∨ 8≤G (k+2) ∨
        6≤G (k+3)) := by
  have a := f k hk
  have b := f (k+1) (by omega)
  have c := f (k+2) (by omega)
  have d := f (k+3) (by omega)
  rw [show 2*(k+1)+4=2*k+4+2 by omega] at b
  rw [show 2*(k+2)+4=2*k+4+4 by omega] at c
  rw [show 2*(k+3)+4=2*k+4+6 by omega] at d
  exact ⟨fun r t => large_zero r t a b c d,fun r t => large_four r t a b c d⟩

theorem bounded_gaps {R K : ℕ} {X G : ℕ → ℕ} (even : Even R) (res : R%6≠2)
    (f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k))
    (N : ℕ) (big : K≤N) :
    ∃ k : ℕ, N≤k ∧ k≤N+38 ∧ 6≤G k := by
  rw [Nat.even_iff] at even
  rcases (show R%6=0 ∨ R%6=4 by omega) with r|r
  · let k := 12*((N+5)/12)+6
    have range : N≤k ∧ k≤N+11 := by unfold k;omega
    have claim := (four_slots f k (by omega)).1 r (by unfold k;omega)
    rcases claim with h|h
    · exact ⟨k,by omega,by omega,by omega⟩
    · exact ⟨k+1,by omega,by omega,h⟩
  · let k := 36*((N+19)/36)+16
    have range : N≤k ∧ k≤N+35 := by unfold k;omega
    have claim := (four_slots f k (by omega)).2 r (by unfold k;omega)
    rcases claim with h|h|h|h
    · exact ⟨k,by omega,by omega,by omega⟩
    · exact ⟨k+1,by omega,by omega,by omega⟩
    · exact ⟨k+2,by omega,by omega,by omega⟩
    · exact ⟨k+3,by omega,by omega,h⟩

lemma rule_third {R n x y g : ℕ} (h : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g))
    (upper : x+5 ≤ n+R) (six : 6≤g) : 3*y+3≤n+R := by
  have e := h.2.2.1
  have u := Nat.mul_le_mul_right y six
  omega

/-- At modulus 2p, a non-halving division would leave either 3,
blocked by the next odd modulus, or 2, forcing a unit gcd. -/
lemma prime_halving {R p x a y b z : ℕ}
    (hr : 4 ≤ R) (er : Even R) (hp : p.Prime) (lt : 2*R<p)
    (res : p ≡ 1 [MOD 3*(R+1)]) (upper : x+5 ≤ 2*p+R)
    (A : 2 ≤ a ∧ a ∣ (2*p) ∧ a*y+1=x+(2*p)+R ∧
      x.Coprime ((2*p)-1) ∧ y.Coprime ((2*p)/a)) (B : 2 ≤ b ∧ b ∣ (2*p+2) ∧ b*z+1=y+(2*p+2)+R ∧
      y.Coprime ((2*p+2)-1) ∧ z.Coprime ((2*p+2)/b)) : a=2 := by
  have pa := A.2.1
  have bound := A.1
  by_cases dv : p ∣ a
  · have pc := A.2.2.1
    have low : 2*p < a*y := by omega
    have high : a*y < 5*p := by omega
    obtain ⟨j,e⟩ := dv
    have fj : j ∣ 2 := by
      rw [e,mul_comm 2 p] at pa
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos pa
    rcases (Nat.dvd_prime Nat.prime_two).mp fj with h|h
    · rw [h,mul_one] at e
      subst a
      have ly := Nat.lt_of_mul_lt_mul_right (by rw [mul_comm y p];exact low : 2*p<y*p)
      have uy := Nat.lt_of_mul_lt_mul_right (by rw [mul_comm];exact high : y*p<5*p)
      have red := A.2.2.2.2
      rw [Nat.mul_div_cancel _ hp.pos] at red
      have yy : y=3 := by
        by_contra! no
        rw [show y=4 by omega] at red
        exact (by decide : ¬Nat.Coprime 4 2) red
      have m : p ≡ 1 [MOD 3] := res.of_dvd (dvd_mul_right _ _)
      have modp : p%3=1 := m
      exact False.elim (no_three B (by omega) (by omega))
    · rw [h,mul_comm p 2] at e
      subst a
      have ly := Nat.lt_of_mul_lt_mul_left (by simpa using low : 2*p*1<2*p*y)
      have uy : y < 3 := by
        apply Nat.lt_of_mul_lt_mul_left (a:=2*p)
        omega
      have yy : y=2 := by omega
      have eq := B.2.2.1
      have dvb := B.2.1
      have old : b ∣ R+1 := by
        rw [Nat.dvd_add_iff_left dvb,show R+1+(2*p+2)=b*z by omega]
        exact dvd_mul_right _ _
      have h1 : p ≡ 1 [MOD R+1] := res.of_dvd (dvd_mul_left _ _)
      have small : 2*p+2 ≡ 4 [MOD R+1] := (h1.mul_left 2).add_right 2
      have cop : (2*p+2).Coprime (R+1) := by
        rw [Nat.coprime_iff_gcd_eq_one,small.gcd_eq]
        have two := Nat.coprime_two_left.mpr er.add_one
        exact two.pow_left 2
      have := Nat.eq_one_of_dvd_coprimes cop dvb old
      have := B.1
      omega
  · have c := (hp.coprime_iff_not_dvd.mpr dv).symm
    have h := c.dvd_of_dvd_mul_right pa
    rcases (Nat.dvd_prime Nat.prime_two).mp h with g|g <;> omega

/- Projection to the two-dimensional iteration used in the tests. -/

lemma arithmetic_step {R n x g y : ℕ} (hr : 4≤R) (f : 2 ≤ g ∧ g ∣ n ∧ g*y+1=x+n+R ∧
      x.Coprime (n-1) ∧ y.Coprime (n/g)) :
    Nat.gcd (x+R-1) n=g := by
  obtain ⟨d,e⟩ := f.2.1
  have pos : 0<g := by have := f.1;omega
  have cp := f.2.2.2.2
  rw [e,Nat.mul_div_cancel_left _ pos] at cp
  have w : x+R-1+n=g*y := by have := f.2.2.1;omega
  have l := congrArg (fun t : ℕ => Nat.gcd t n) w
  rw [Nat.gcd_add_self_left,e,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at l
  rw [←l,←e]

theorem project {R K : ℕ} {X G : ℕ → ℕ} (hr : 4≤R)
    (f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k))
    (k : ℕ) (hk : K≤k) (j : ℕ) :
    (fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,X k) = (k+j,X (k+j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    have d := f (k+j) (by omega)
    dsimp only
    rw [arithmetic_step hr d]
    have e := d.2.2.1
    have l := d.1
    rw [show X (k+j)+2*(k+j)+3+R = G (k+j)*X (k+j+1) by omega,
      Nat.mul_div_cancel_left _ (by omega : 0<G (k+j))]
    rfl

lemma projected_factors {R K : ℕ} {X G : ℕ → ℕ} (hr : 4≤R)
    (f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k))
    (k : ℕ) (hk : K≤k) (j : ℕ) :
    (fun p : ℕ × ℕ => Nat.gcd (p.2+R-1) (2*p.1+4))
      ((fun p : ℕ × ℕ => (p.1+1,(p.2+2*p.1+3+R)/Nat.gcd (p.2+R-1) (2*p.1+4)))^[j] (k,X k)) = G (k+j) := by
  rw [project hr f k hk j]
  exact arithmetic_step hr (f (k+j) (by omega))

theorem strict_after_event {R K : ℕ} {X G : ℕ → ℕ} (hr : 4≤R)
    (env : ∀ k ≥ K, X k ≤ 2*k+R-1)
    (f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k))
    (j : ℕ) (hj : K≤j) (event : 3≤G j) :
    ∀ k ≥ j+1,X k < 2*k+R-1 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h := (f j hj).2.2.1
    have w := Nat.mul_le_mul_right (X (j+1)) event
    have e := env j hj
    omega
  | succ k hk ih =>
    have h := (f k (by omega)).2.2.1
    have w := Nat.mul_le_mul_right (X (k+1)) (f k (by omega)).1
    omega

/-- A unit test in the lower third bounds all future divisors by five. -/
lemma low_escape (h : H1) {R K : ℕ} {X G : ℕ → ℕ} (hr : 4≤R) (even : Even R)
    (env : ∀ k ≥ K, X k ≤ 2*k+R-1)
    (f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k)) :
    ∃ J : ℕ,K≤J ∧
      (∀ k ≥ J,2*k+R < 3*X k) ∧
      (∀ k ≥ J,G k<6) := by
  obtain ⟨N,test⟩ := h R hr even
  let J := N+K+1
  have l : K<J := by unfold J;omega
  have no (k : ℕ) (hk : J≤k) : 2*k+R < 3*X k := by
    by_contra! bad
    have pos : 0<X k := by
      obtain ⟨i,rfl⟩ : ∃ i,k=i+1 := ⟨k-1,by omega⟩
      have w := (f i (by omega)).2.2.1
      by_contra! z
      rw [show X (i+1)=0 by omega,mul_zero] at w
      omega
    obtain ⟨T,tmp⟩ := test k (by unfold J at hk;omega)
    obtain ⟨j,_,e⟩ := tmp _ pos bad
    rw [projected_factors hr f k (by omega)] at e
    have := (f (k+j) (by omega)).1
    omega
  refine ⟨J,by omega,no,?_⟩
  intro k hk
  by_contra! high
  have upper := env k (by omega)
  have hit := rule_third (f k (by omega)) (by omega) high
  have := no (k+1) (by omega)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a262922_R3_H1_R3_H1_R1.H1 := by
  intro low high R u K hr even _ env ev ad big
  let X := fun k => sequence R u (2*k+1)
  let G := fun k => Nat.gcd (sequence R u (2*k+2)) (2*k+4)
  have f : ∀ k ≥ K,
      2 ≤ G k ∧ G k ∣ 2*k+4 ∧ G k * X (k+1)+1=X k+(2*k+4)+R ∧
      (X k).Coprime (2*k+4-1) ∧ (X (k+1)).Coprime ((2*k+4)/G k) := frames ev ad
  obtain ⟨J,le,upper,g⟩ := low_escape (X:=X) (G:=G) low hr even env f
  have res : R%6=2 := by
    by_contra bad
    obtain ⟨k,hk,_,six⟩ := bounded_gaps even bad f J le
    exact six.not_gt (g k hk)
  obtain ⟨i,hi,large⟩ := big K
  have strict := strict_after_event (X:=X) (G:=G) hr env f i hi large
  obtain ⟨p,T,lp,hp,e,cert⟩ := high R hr res (J+i+2*R+3)
  let k := p-2
  have lk : J≤k := by unfold k;omega
  have t : 2*k+4=2*p := by unfold k;omega
  have a := f k (by omega)
  have b := f (k+1) (by omega)
  have bound : X k ≤ 2*k+R-1 := env k (by omega)
  rw [t] at a
  rw [show 2*(k+1)+4=2*p+2 by omega] at b
  have two := prime_halving hr even hp (by omega) e (by omega) a b
  have cut := upper k lk
  have eq := a.2.2.1
  have cop := a.2.2.2.2
  rw [two] at eq
  rw [two,Nat.mul_div_cancel_left _ (by decide)] at cop
  rw [show p-1=k+1 by omega] at cert
  obtain ⟨j,_,out⟩ := cert _ (by omega) (strict _ (by omega)) cop
  rw [projected_factors hr f (k+1) (by omega)] at out
  have l := (f (k+1+j) (by omega)).1
  have q := g (k+1+j) (by omega)
  omega

end OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H1_R1
