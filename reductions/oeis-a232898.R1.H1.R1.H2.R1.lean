import OMAReductions.R_oeis_a232898_R1_H1_R1

/-!
# Sun's central binomial residues for odd prime powers

Credit: @Cameron-Lyons
Source: Zhi-Wei Sun, OEIS A232898, part (i), first assertion.
This is a reduction of the prime-power step in @ordinarybob's odd-modulus
reduction. The proof uses its saved_block lemma in the case of an existing carry.

The theorem higher proves a stronger bound for all exponents e ≥ 3,
including the cases with a carry. Write C(a) for the central binomial
coefficient at a. We choose an upper block B whose low digit is prescribed
and whose C(B) is congruent to −p^(e−1) modulo p^e. In particular, with
the low e−1 digits fixed at A, use the prescribed digit y + C(A) modulo p
where y is the desired top digit. A reflected digit cancels C(a) when
the prescribed digit a lies in the lower half.

For e = 2, one carry suffices. A free top digit l multiplies the correction
by C(l). The two remaining hypotheses concern products modulo p alone.
Primes below 43 are checked here. The threshold excludes 41, for which
the two quarter conditions do not hold for every x.
-/

namespace OMA.R_oeis_a232898_R1_H1_R1_H2_R1
open Nat

lemma double_fac (n : ℕ) : centralBinom n * (n !) ^ 2 = (2*n)! := by
  simpa only [centralBinom, two_mul, pow_two, mul_assoc] using
    add_choose_mul_factorial_mul_factorial n n

lemma small_unit {p a : ℕ} (hp : p.Prime) (ha : 2*a < p) :
    p.Coprime (centralBinom a) := by
  refine (hp.coprime_factorial_of_lt ha).of_dvd_right ?_
  exact ⟨(a !)^2,(double_fac a).symm⟩

lemma full_strip (p q a : ℕ) :
    (p*q+1).ascFactorial a ≡ a ! [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    rw [ascFactorial_succ, factorial_succ, show p*q+1+a=p*q+(a+1) by omega]
    exact (Nat.ModEq.modulus_mul_add (m:=p) (a:=q) (b:=a+1)).mul ih

/-- Split off all multiples of p and retain the first digit of the remaining unit. -/
lemma strip {p : ℕ} (hp : p.Prime) (q a : ℕ) :
    ∃ u : ℕ, (p*q+a)! = p^q * q ! * u ∧ u ≡ ((p-1)!)^q * a ! [MOD p] := by
  have core (n : ℕ) : ∃ u : ℕ, (p*n)! = p^n * n ! * u ∧ u ≡ ((p-1)!)^n [MOD p] := by
    induction n with
    | zero => exact ⟨1,by simp,by simp [Nat.ModEq]⟩
    | succ n ih =>
      obtain ⟨u,eq,hu⟩ := ih
      refine ⟨u*(p*n+1).ascFactorial (p-1),?_,?_⟩
      · have sp : p*(n+1)=p*n+(p-1)+1 := by rw [Nat.mul_succ]; have := hp.pos; omega
        rw [sp, factorial_succ, ← factorial_mul_ascFactorial, eq, ← sp, pow_succ,
          factorial_succ]
        ring
      · rw [pow_succ]
        exact hu.mul (full_strip _ _ _)
  obtain ⟨u,eq,hu⟩ := core q
  exact ⟨u*(p*q+1).ascFactorial a,
    by rw [← factorial_mul_ascFactorial,eq,mul_assoc],hu.mul (full_strip _ _ _)⟩

lemma lift_unit {p s x u v : ℕ} (dx : p^s ∣ x) (h : u ≡ v [MOD p]) :
    x*u ≡ x*v [MOD p^(s+1)] := by
  rw [pow_succ]
  exact (h.mul_left' x).of_dvd (Nat.mul_dvd_mul dx (dvd_refl _))

lemma move_unit {p s x y u v a b : ℕ} (eq : x*u = y*v)
    (hu : u ≡ a [MOD p]) (hv : v ≡ b [MOD p]) (cop : p.Coprime a) (div : p^s ∣ y) :
    x*a ≡ y*b [MOD p^(s+1)] := by
  have cop' : p.Coprime u := by
    rw [Coprime, Nat.gcd_comm,hu.gcd_eq,Nat.gcd_comm]
    exact cop
  have dx : p^s ∣ x :=
    (cop'.pow_left s).dvd_of_dvd_mul_right (by rw [eq];exact dvd_mul_of_dvd_left div _)
  exact (lift_unit dx hu).symm.trans (by rw [eq];exact lift_unit div hv)

lemma low_digit {p q a s : ℕ} (hp : p.Prime) (small : 2*a < p)
    (dv : p^s ∣ centralBinom q) :
    centralBinom (p*q+a) ≡ centralBinom q * centralBinom a [MOD p^(s+1)] := by
  obtain ⟨u,eu,hu⟩ := strip hp q a
  obtain ⟨v,ev,hv⟩ := strip hp (2*q) (2*a)
  have eq : centralBinom (p*q+a) * u^2 = centralBinom q * v := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (p^q * q !)^2 by
      have := hp.pos; positivity)
    calc
      _ = centralBinom (p*q+a) * ((p*q+a)!)^2 := by rw [eu]; ring
      _ = (p*(2*q)+2*a)! := by rw [double_fac]; ring_nf
      _ = _ := by rw [ev,← double_fac, mul_comm 2 q,pow_mul]; ring
  have cop := ((hp.coprime_factorial_of_lt (show p-1 < p by have := hp.pos;omega)).pow_right q
    |>.mul_right (hp.coprime_factorial_of_lt (show a < p by omega))).pow_right 2
  have h := move_unit eq (hu.pow 2) hv cop dv
  apply Nat.ModEq.cancel_right_of_coprime (cop.pow_left (s+1))
  convert h using 1
  rw [← double_fac, mul_comm 2 q,pow_mul]
  ring

/-- Consecutive products of complementary factorials differ by a sign. -/
lemma reverse_fact {p j : ℕ} (hj : j < p) :
    (↑((p-1-j)!) : ℤ) * ↑(j !) ≡ (-1 : ℤ)^j * ↑((p-1)!) [ZMOD p] := by
  induction j with
  | zero => simp [Int.ModEq]
  | succ j ih =>
    have e := ih (by omega)
    let a := p-1-(j+1)
    have ea : p-1-j = a+1 := by unfold a; omega
    rw [ea,factorial_succ,Nat.cast_mul] at e
    rw [pow_succ, factorial_succ,Nat.cast_mul]
    calc
      _ ≡ -1 * (↑(a+1 : ℕ) * ↑(a !) * ↑(j !)) [ZMOD p] := by
        apply Int.modEq_of_dvd
        refine ⟨-↑(a !) * ↑(j !),?_⟩
        rw [show p - 1 - j.succ = a by rfl]
        push_cast
        have ex : (p : ℤ) = ↑a + ↑j + 2 := by unfold a;omega
        -- Only replace the factor outside the factorial.
        conv_rhs => lhs; rw [ex]
        ring
      _ ≡ -1 * ((-1 : ℤ)^j * ↑((p-1)!)) [ZMOD p] := e.mul_left _
      _ = _ := by ring

lemma reflect_digit {p j : ℕ} (hp : p.Prime) (hj : 2*j < p) :
    centralBinom j * ((p-1)!) * ((p-1-2*j)!) ≡ ((p-1-j)!)^2 [MOD p] := by
  apply Nat.ModEq.cancel_right_of_coprime
    ((hp.coprime_factorial_of_lt (show j < p by omega)).pow_right 2)
  have double : (p-1-2*j)! * (2*j)! ≡ (p-1)! [MOD p] := by
    have h := reverse_fact hj
    rw [pow_mul,neg_one_sq,one_pow,one_mul] at h
    exact_mod_cast h
  have one : ((p-1-j)! * j !)^2 ≡ ((p-1)!)^2 [MOD p] := by
    have h := (reverse_fact (show j < p by omega)).pow 2
    rw [mul_pow ((-1 : ℤ)^j), ← pow_mul, mul_comm j, pow_mul, neg_one_sq,one_pow,one_mul] at h
    exact_mod_cast h
  calc
    _ = (p-1)! * ((p-1-2*j)! * (2*j)!) := by rw [← double_fac];ring
    _ ≡ (p-1)! * (p-1)! [MOD p] := double.mul_left _
    _ = ((p-1)!)^2 := by ring
    _ ≡ ((p-1-j)! * j !)^2 [MOD p] := one.symm
    _ = _ := by ring

lemma odd_fac (n : ℕ) : (2*n+1)*centralBinom n*(n !)^2 = (2*n+1)! := by
  rw [mul_assoc,double_fac,factorial_succ]

/-- In a continuing carry, a digit complementary to j cancels the factor C(2j,j). -/
lemma high_digit {p q j s : ℕ} (hp : p.Prime) (small : 2*j < p)
    (dv : p^s ∣ (2*q+1)*centralBinom q) :
    let n := p*q+(p-1-j)
    centralBinom j*((2*n+1)*centralBinom n) ≡ p*((2*q+1)*centralBinom q) [MOD p^(s+2)] := by
  let n := p*q+(p-1-j)
  dsimp only
  obtain ⟨u,eu,hu⟩ := strip hp q (p-1-j)
  obtain ⟨v,ev,hv⟩ := strip hp (2*q+1) (p-1-2*j)
  have eq : (centralBinom j*((2*n+1)*centralBinom n)) * u^2 =
      p*((2*q+1)*centralBinom q) * (centralBinom j*v) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < (p^q * q !)^2 by
      have := hp.pos; positivity)
    calc
      _ = centralBinom j * ((2*n+1)*centralBinom n*(n !)^2) := by
        rw [show n ! = _ from eu];ring
      _ = centralBinom j * (p*(2*q+1)+(p-1-2*j))! := by
        rw [odd_fac,show 2*n+1=p*(2*q+1)+(p-1-2*j) by
          unfold n
          rw [mul_add p, mul_one, ← mul_assoc p, mul_comm p 2, mul_assoc]
          omega]
      _ = _ := by
        rw [ev,← odd_fac,pow_succ, mul_comm 2 q,pow_mul];ring
  have cop := ((hp.coprime_factorial_of_lt (show p-1 < p by omega)).pow_right q
    |>.mul_right (hp.coprime_factorial_of_lt (show p-1-j < p by omega))).pow_right 2
  have dv' : p^(s+1) ∣ p*((2*q+1)*centralBinom q) := by
    rw [pow_succ, mul_comm];exact Nat.mul_dvd_mul_left p dv
  have hv' : centralBinom j * v ≡ (((p-1)!)^q * (p-1-j)!)^2 [MOD p] := by
    calc
      _ ≡ centralBinom j * (((p-1)!)^(2*q+1) * (p-1-2*j)!) [MOD p] := hv.mul_left _
      _ = (((p-1)!)^q)^2 * (centralBinom j * ((p-1)!) * ((p-1-2*j)!)) := by
        rw [pow_succ,mul_comm 2 q,pow_mul];ring
      _ ≡ (((p-1)!)^q)^2 * ((p-1-j)!)^2 [MOD p] := (reflect_digit hp small).mul_left _
      _ = _ := by ring
  exact Nat.ModEq.cancel_right_of_coprime (cop.pow_left (s+2))
    (move_unit eq (hu.pow 2) hv' cop dv')

lemma below_power {p s x y : ℕ} (h : x ≡ y [MOD p^(s+1)]) (d : p^s ∣ y) :
    p^s ∣ x := (h.dvd_iff (pow_dvd_pow p (Nat.le_succ _))).2 d

lemma times_p {p s x : ℕ} (d : p^s ∣ x) : p^(s+1) ∣ p*x := by
  rw [pow_succ,mul_comm]; exact Nat.mul_dvd_mul_left _ d

/-- At the beginning of a run of carries, the sign changes. -/
lemma begin_run {p q j s : ℕ} (hp : p.Prime) (small : 2*j+1 < p)
    (dv : p^s ∣ (2*q+1)*centralBinom q) :
    let n := p*q+(p-1-j)
    (2*j+1)*centralBinom j * centralBinom n + p*((2*q+1)*centralBinom q)
      ≡ 0 [MOD p^(s+2)] := by
  intro n
  have sum : p ∣ (2*j+1)+(2*n+1) := by
    refine ⟨2*(q+1),?_⟩
    dsimp only [n]
    rw [← mul_assoc p, mul_comm p 2, mul_assoc, Nat.mul_succ]
    omega
  have cop : p.Coprime (2*n+1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hn
    exact Nat.not_dvd_of_pos_of_lt (by omega) small ((Nat.dvd_add_iff_left hn).mpr sum)
  have hc := high_digit (j:=j) hp (by omega) dv
  apply Nat.ModEq.cancel_left_of_coprime (cop.pow_left (s+2))
  rw [mul_zero]
  calc
    _ = (2*j+1) * (centralBinom j*((2*n+1)*centralBinom n)) +
        (2*n+1) * (p*((2*q+1)*centralBinom q)) := by ring
    _ ≡ (2*j+1) * (p*((2*q+1)*centralBinom q)) +
        (2*n+1) * (p*((2*q+1)*centralBinom q)) [MOD p^(s+2)] :=
      (hc.mul_left _).add_right _
    _ = (p*((2*q+1)*centralBinom q)) * ((2*j+1)+(2*n+1)) := by ring
    _ ≡ 0 [MOD p^(s+2)] := by
      apply Nat.modEq_zero_iff_dvd.mpr
      rw [pow_succ p (s+1)]
      exact Nat.mul_dvd_mul (times_p dv) sum

/-- Put d copies of p−1 below q. They contribute d factors of p. -/
lemma stretch {p : ℕ} (hp : p.Prime) (q d : ℕ) :
    ∃ u : ℕ, u+1 = p^d * (q+1) ∧
      (2*u+1)*centralBinom u ≡ p^d*((2*q+1)*centralBinom q) [MOD p^(d+1)] := by
  induction d with
  | zero => exact ⟨q,by simp,by simp [Nat.ModEq]⟩
  | succ d ih =>
    obtain ⟨v,ev,hv⟩ := ih
    have dv := below_power hv (dvd_mul_right _ _)
    refine ⟨p*v+(p-1),?_,?_⟩
    · rw [pow_succ,mul_comm (p^d),mul_assoc,← ev,Nat.mul_succ]
      have := hp.pos; omega
    · have hv' := high_digit (j:=0) hp (by have := hp.pos;omega) dv
      simp only [Nat.sub_zero, centralBinom_zero, one_mul] at hv'
      refine hv'.trans ?_
      simpa only [← mul_assoc,← _root_.pow_succ'] using hv.mul_left' p

lemma last_digit {p j d : ℕ} (hp : p.Prime) (hj : 2*j+1 < p) :
    ∃ B : ℕ, 0 < B ∧ B < p^(d+2) ∧ B ≡ p-1-j [MOD p] ∧
      centralBinom B + p^(d+1) ≡ 0 [MOD p^(d+2)] := by
  obtain ⟨q,eq,hq⟩ := stretch hp j d
  have dq := below_power hq (dvd_mul_right _ _)
  let B := p*q+(p-1-j)
  have small : 2*j < p := by omega
  refine ⟨B,by dsimp [B];omega,?_,Nat.ModEq.modulus_mul_add,?_⟩
  · have bound : q+1 ≤ p^(d+1) := by
      rw [eq,pow_succ];exact Nat.mul_le_mul_left _ (by omega)
    have h := Nat.mul_le_mul_left p bound
    rw [Nat.mul_succ, ← _root_.pow_succ'] at h
    change p*q + p ≤ p^(d+2) at h
    dsimp [B];omega
  · have cop : p.Coprime ((2*j+1)*centralBinom j) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hj)).mul_right
        (small_unit hp small)
    apply Nat.ModEq.cancel_left_of_coprime (cop.pow_left (d+2))
    rw [mul_add,mul_zero]
    have lifted : p*((2*q+1)*centralBinom q) ≡
        ((2*j+1)*centralBinom j) * p^(d+1) [MOD p^(d+2)] := by
      rw [mul_comm _ (p^(d+1))]
      simpa only [← mul_assoc, ← _root_.pow_succ'] using hq.mul_left' p
    exact (lifted.symm.add_left _).trans (begin_run hp hj dq)

/-- If a is in the lower half, use an extra carry digit p−1−a.
Its contribution cancels that of a exactly to the precision needed. -/
lemma lower_half_block {p a : ℕ} (hp : p.Prime) (small : 2*a < p) (d : ℕ) :
    ∃ B : ℕ, 0 < B ∧ B < p^(d+3) ∧ B ≡ a [MOD p] ∧
      centralBinom B + p^(d+2) ≡ 0 [MOD p^(d+3)] := by
  obtain ⟨q,eq,hq⟩ := stretch hp 0 d
  simp only [mul_zero,zero_add,centralBinom_zero,mul_one] at eq hq
  let u := p*q+(p-1-a)
  let v := p*u+(p-1)
  have dp : p^d ∣ (2*q+1)*centralBinom q := below_power hq (dvd_refl _)
  have hu : centralBinom a * ((2*u+1)*centralBinom u) ≡ p^(d+1) [MOD p^(d+2)] := by
    apply (high_digit hp small dp).trans
    simpa only [← _root_.pow_succ'] using hq.mul_left' p
  have du := ((small_unit hp small).pow_left (d+1)).dvd_of_dvd_mul_left
    (below_power hu (dvd_refl _))
  have hv : centralBinom v + p*((2*u+1)*centralBinom u) ≡ 0 [MOD p^(d+3)] := by
    have h := begin_run (j:=0) hp (by have := hp.one_lt;omega) du
    simpa only [mul_zero,zero_add,Nat.sub_zero,centralBinom_zero,one_mul] using h
  have dv : p^(d+2) ∣ centralBinom v := by
    have h := below_power hv (dvd_zero _)
    exact (Nat.dvd_add_iff_left (times_p du)).mpr h
  refine ⟨p*v+a,?_,?_,Nat.ModEq.modulus_mul_add,?_⟩
  · have := hp.one_lt
    have h : 0 < v := by unfold v;omega
    exact Nat.add_pos_left (Nat.mul_pos hp.pos h) _
  · have hu' : u+1 ≤ p^(d+1) := by
      rw [_root_.pow_succ',← eq, Nat.mul_succ]
      dsimp [u];omega
    have hv' : v+1 ≤ p^(d+2) := by
      have hv' := Nat.mul_le_mul_left p hu'
      rw [Nat.mul_succ] at hv'
      rw [_root_.pow_succ' p (d+1)]
      dsimp [v];omega
    have hx := Nat.mul_le_mul_left p hv'
    rw [Nat.mul_succ] at hx
    rw [_root_.pow_succ' p (d+2)]
    omega
  · have lift : p * (centralBinom a * ((2*u+1)*centralBinom u)) ≡
        p^(d+2) [MOD p^(d+3)] := by
      simpa only [← _root_.pow_succ'] using hu.mul_left' p
    calc
      _ ≡ centralBinom v * centralBinom a +
          p * (centralBinom a * ((2*u+1)*centralBinom u)) [MOD p^(d+3)] :=
        (low_digit hp small dv).add lift.symm
      _ = (centralBinom v + p*((2*u+1)*centralBinom u)) * centralBinom a := by ring
      _ ≡ 0 [MOD p^(d+3)] := by simpa only [zero_mul] using hv.mul_right (centralBinom a)

lemma choose_block {p a m : ℕ} (hp : p.Prime) (odd : Odd p)
    (ha : a < p) (hm : 2 ≤ m) :
    ∃ B : ℕ, 0 < B ∧ B < p^(m+1) ∧ B ≡ a [MOD p] ∧
      centralBinom B + p^m ≡ 0 [MOD p^(m+1)] := by
  rcases Nat.exists_eq_add_of_le hm with ⟨d, hd⟩
  rw [show m = d+2 by omega]
  by_cases small : 2*a < p
  · exact lower_half_block hp small d
  obtain ⟨h,he⟩ := odd
  have hj : 2*(p-1-a)+1 < p := by omega
  have last := last_digit (d:=d+1) hp hj
  rw [show p-1-(p-1-a) = a by omega] at last
  exact last

/-- Append the low digits of r, none of which makes a carry.
The relative precision is one digit even if the upper block has many carries. -/
lemma attach {p B s : ℕ} (hp : p.Prime) (dv : p^s ∣ centralBinom B)
    (t r : ℕ) (clear : ∀ i : ℕ, 0 < i → i ≤ t → 2*(r % p^i) < p^i) :
    centralBinom (p^t * B + r % p^t) ≡ centralBinom B * centralBinom (r % p^t)
      [MOD p^(s+1)] := by
  induction t generalizing r with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ t ih =>
    have small : 2 * (r % p) < p := by simpa using clear 1 (by omega) (by omega)
    have rest (i : ℕ) (h₁ : 0 < i) (h₂ : i ≤ t) : 2*(r/p % p^i) < p^i := by
      have h := clear (i+1) (by omega) (by omega)
      rw [_root_.pow_succ',Nat.mod_mul] at h
      apply (Nat.mul_lt_mul_left hp.pos).mp
      rw [mul_left_comm p 2]
      omega
    have prev := ih (r/p) rest
    have div := below_power prev (dvd_mul_of_dvd_left dv _)
    have base : centralBinom (r % p^(t+1)) ≡
        centralBinom (r/p % p^t) * centralBinom (r%p) [MOD p] := by
      rw [_root_.pow_succ', Nat.mod_mul,add_comm]
      simpa only [zero_add,pow_one] using
        low_digit (s:=0) (q:=r/p%p^t) hp small (by simp)
    calc
      _ = centralBinom (p*(p^t*B+r/p%p^t)+r%p) := by
        rw [_root_.pow_succ', Nat.mod_mul];congr 1;ring
      _ ≡ centralBinom (p^t*B+r/p%p^t) * centralBinom (r%p) [MOD p^(s+1)] :=
        low_digit hp small div
      _ ≡ centralBinom B * centralBinom (r/p%p^t) * centralBinom (r%p)
          [MOD p^(s+1)] := prev.mul_right _
      _ ≡ _ [MOD p^(s+1)] := by rw [mul_assoc]; exact lift_unit dv base.symm

lemma put_together {p B m r : ℕ} (hp : p.Prime)
    (clear : ∀ i : ℕ, 0 < i → i ≤ m → 2*(r % p^i) < p^i)
    (pos : 0 < B) (short : B < p^(m+1))
    (digit : B ≡ r / p^m + centralBinom (r % p^m) [MOD p])
    (unit : centralBinom B + p^m ≡ 0 [MOD p^(m+1)]) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p^m * p^(m+1) ∧ centralBinom k + k ≡ r [MOD p^(m+1)] := by
  let c := centralBinom (r % p^m)
  let k := p^m * B + r % p^m
  have pw := pow_pos hp.pos m
  have dk : k ≡ r + p^m*c [MOD p^(m+1)] := by
    have eq : p^m*(r/p^m+c) + r%p^m = r + p^m*c := by
      rw [mul_add];have := Nat.mod_add_div r (p^m);omega
    rw [← eq, pow_succ]
    exact (digit.mul_left' _).add_right _
  have db := (Nat.dvd_add_iff_left (dvd_refl (p^m))).mpr (below_power unit (dvd_zero _))
  have ck : centralBinom k + p^m*c ≡ 0 [MOD p^(m+1)] := by
    refine ((attach hp db m r clear).add_right _).trans ?_
    change centralBinom B * c + p^m * c ≡ 0 [MOD p^(m+1)]
    rw [← add_mul]
    simpa only [zero_mul] using unit.mul_right c
  refine ⟨k, Nat.add_pos_left (Nat.mul_pos pw pos) _, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left (p^m) (show B+1 ≤ p^(m+1) from short)
    rw [Nat.mul_succ] at h
    have hr := Nat.mod_lt r pw
    dsimp [k];omega
  · calc
      _ ≡ centralBinom k + (r + p^m*c) [MOD p^(m+1)] := dk.add_left _
      _ = (centralBinom k + p^m*c) + r := by ring
      _ ≡ r [MOD p^(m+1)] := by simpa only [zero_add] using ck.add_right r

theorem higher_no_carry {p m r : ℕ} (hp : p.Prime) (odd : Odd p)
    (hm : 2 ≤ m) (clear : ∀ i : ℕ, 0 < i → i ≤ m → 2*(r % p^i) < p^i) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p^m * p^(m+1) ∧ centralBinom k + k ≡ r [MOD p^(m+1)] := by
  obtain ⟨B,hB,hs,ha,hu⟩ := choose_block hp odd
    (Nat.mod_lt (r/p^m + centralBinom (r%p^m)) hp.pos) hm
  exact put_together hp clear hB hs (ha.trans (Nat.mod_modEq _ _)) hu

/-- Sun's bound for every odd prime power with exponent at least three.
In fact the indices are all strictly below p^(2e−1). -/
theorem higher {p e r : ℕ} (hp : p.Prime) (odd : Odd p)
    (he : 3 ≤ e) (hr : r < p^e) :
    ∃ k : ℕ, 1 ≤ k ∧ k < p^(e-1) * p^e ∧ (centralBinom k + k) % p^e = r := by
  cases e with
  | zero => omega
  | succ m =>
    have hm : 2 ≤ m := by omega
    by_cases clear : ∀ i : ℕ, 0 < i → i ≤ m → 2*(r % p^i) < p^i
    · obtain ⟨k,hk,small,eq⟩ := higher_no_carry hp odd hm clear
      exact ⟨k,hk,small,Eq.trans eq (Nat.mod_eq_of_lt hr)⟩
    push Not at clear
    obtain ⟨i,hi,him,carry⟩ := clear
    let N := p^(m+1)
    let W := p^m * N
    let k := W-N+r
    have big : 2*N ≤ W :=
      Nat.mul_le_mul_right N (hp.two_le.trans (Nat.le_self_pow (by omega) p))
    have eq : k+N = W+r := by dsimp only [k];omega
    have ha : k + p^(m+1) ≡ r [MOD p^((m+1)+(m+1-1))] := by
      rw [eq,pow_add, Nat.add_sub_cancel, mul_comm]
      exact Nat.ModEq.add_right r (show W ≡ 0 [MOD p^m*N] from Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
        |>.trans (by rw [zero_add])
    have kp : k ≡ r [MOD N] := by
      have d : N ∣ W-N := Nat.dvd_sub (dvd_mul_left _ _) (dvd_refl _)
      exact ((Nat.modEq_zero_iff_dvd.mpr d).add_right r).trans (by rw [zero_add])
    have eqi : k % p^i = r % p^i := kp.of_dvd (Nat.pow_dvd_pow p (by omega : i ≤ m+1))
    have dv := OMA.R_oeis_a232898_R1_H1_R1.saved_block (witness:=k) hp hr hi (by omega)
      (show p^i ≤ k%p^i+k%p^i by omega) ha
    change r < N at hr
    change ∃ k, 1 ≤ k ∧ k < W ∧ (centralBinom k + k) % N = r
    refine ⟨k,by omega,by omega,?_⟩
    have h := (Nat.modEq_zero_iff_dvd.mpr dv).add kp
    rw [zero_add] at h
    exact Eq.trans h (Nat.mod_eq_of_lt hr)

lemma bound_power {p e k : ℕ} (hp : p.Prime) (he : 0 < e) (hk : k < p^(e-1) * p^e) :
    2*k ≤ (p^e)^2 + 6 := by
  have h : 2 * (p^(e-1) * p^e) ≤ (p^e)^2 := by
    rw [← mul_assoc, pow_two]
    apply Nat.mul_le_mul_right
    apply (Nat.mul_le_mul_right _ hp.two_le).trans
    rw [← _root_.pow_succ', Nat.sub_add_cancel he]
  omega

lemma square_high {p j l : ℕ} (hp : p.Prime) (hj : 2*j+1 < p) :
    let B := p*(p*l+j)+(p-1-j)
    centralBinom B + p * centralBinom l ≡ 0 [MOD p^2] := by
  intro B
  have js : 2*j < p := by omega
  have cop := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hj)).mul_right
      (small_unit hp js)
  have no : centralBinom (p*l+j) ≡ centralBinom l * centralBinom j [MOD p] := by
    simpa only [zero_add,pow_one] using low_digit (s:=0) (q:=l) hp js (by simp)
  have lin : 2*(p*l+j)+1 ≡ 2*j+1 [MOD p] :=
    ((Nat.ModEq.modulus_mul_add (m:=p) (a:=l) (b:=j)).mul_left _).add_right _
  have eq : (2*j+1)*centralBinom j * (p * centralBinom l) ≡
      p * ((2*(p*l+j)+1)*centralBinom (p*l+j)) [MOD p^2] := by
    rw [show (2*j+1)*centralBinom j * (p * centralBinom l) =
      p * ((2*j+1)*(centralBinom l * centralBinom j)) by ring, pow_two]
    exact (lin.mul no).symm.mul_left' _
  apply Nat.ModEq.cancel_left_of_coprime (cop.pow_left 2)
  rw [mul_add,mul_zero]
  exact (eq.add_left _).trans
    (begin_run (s:=0) (q:=p*l+j) hp hj (by simp))

/-- For a prime square, multiply the digit contribution by an independent
central binomial coefficient. Putting l in the very top position is safe
even at l = (p−1)/2 because the digit below it is strictly smaller. -/
lemma square_hit {p x y l : ℕ} (hp : p.Prime) (hx : 2*x < p)
    (hl : 2*l < p) (hit : p < 2*((y + centralBinom x * centralBinom l) % p)) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧ centralBinom k + k ≡ x+p*y [MOD p^2] := by
  let a := (y + centralBinom x * centralBinom l) % p
  let j := p-1-a
  let q := p*l+j
  let B := p*q+a
  let k := p*B+x
  have ha : a < p := Nat.mod_lt _ hp.pos
  change p < 2*a at hit
  have hj : 2*j+1 < p := by dsimp [j];omega
  have eq := square_high (l:=l) hp hj
  dsimp only at eq
  rw [show p-1-j=a by dsimp [j];omega] at eq
  change centralBinom B + p * centralBinom l ≡ 0 [MOD p^2] at eq
  have db : p ∣ centralBinom B := by
    have h := below_power (s:=1) eq (dvd_zero _)
    rw [pow_one] at h
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr h
  have add : centralBinom k + p*(centralBinom x * centralBinom l) ≡ 0 [MOD p^2] := by
    have low := low_digit (s:=1) hp hx (show p^1 ∣ centralBinom B by simpa)
    calc
      _ ≡ centralBinom B * centralBinom x + p*(centralBinom x * centralBinom l) [MOD p^2] :=
        low.add_right _
      _ = (centralBinom B + p * centralBinom l) * centralBinom x := by ring
      _ ≡ 0 [MOD p^2] := by simpa only [zero_mul] using eq.mul_right (centralBinom x)
  have db' : B ≡ y + centralBinom x * centralBinom l [MOD p] :=
    Nat.ModEq.modulus_mul_add.trans (Nat.mod_modEq _ _)
  refine ⟨k, ?_, ?_, ?_⟩
  · have bp : 0 < B := by dsimp [B];omega
    exact Nat.add_pos_left (Nat.mul_pos hp.pos bp) _
  · have hq : 2*q+1 < p^2 := by
      have u := Nat.mul_le_mul_left p (show 2*l+1 ≤ p by omega)
      rw [mul_add, mul_one,mul_left_comm p 2] at u
      rw [pow_two];dsimp [q];omega
    have hb : 2*B < p*p^2 := by
      have u := Nat.mul_le_mul_left p (show 2*q+2 ≤ p^2 by omega)
      rw [mul_add,mul_left_comm p 2] at u
      dsimp [B];omega
    have hk := Nat.mul_le_mul_left p (show 2*B+1 ≤ p*p^2 by omega)
    rw [mul_add,mul_one,mul_left_comm p 2,← mul_assoc p p,← pow_two p, ← pow_two (p^2)] at hk
    dsimp [k];omega
  · have move : k ≡ p*(y+centralBinom x*centralBinom l)+x [MOD p^2] := by
      rw [pow_two]
      exact (db'.mul_left' _).add_right _
    calc
      _ ≡ centralBinom k + (p*(y+centralBinom x*centralBinom l)+x) [MOD p^2] := move.add_left _
      _ = centralBinom k + p*(centralBinom x*centralBinom l) + (x+p*y) := by ring
      _ ≡ x+p*y [MOD p^2] := by simpa only [zero_add] using add.add_right (x+p*y)

lemma fast_binom (n : ℕ) : centralBinom n = (2*n)! / (n !)^2 := by
  exact Nat.eq_div_of_mul_eq_left (by have := factorial_pos n; positivity) (double_fac n)

/- All but five of the small digit pairs can also use the high-digit construction. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma small_check :
    ∀ (p : Fin 43), p.val.Prime → Odd p.val → ∀ x y : Fin 21,
      2*x.val < p.val → 2*y.val < p.val →
      (p.val = 5 ∧ (x.val+p.val*y.val = 0 ∨ x.val+p.val*y.val = 2)) ∨
      (p.val = 7 ∧ (x.val+p.val*y.val = 7 ∨ x.val+p.val*y.val = 16 ∨ x.val+p.val*y.val = 17)) ∨
      ∃ l : Fin 21, 2*l.val < p.val ∧ p.val <
        2*((y.val + centralBinom x.val * centralBinom l.val) % p.val) := by
  simp only [fast_binom]
  decide +kernel

set_option maxRecDepth 20000 in
lemma small_hit {p x y : ℕ} (hp : p.Prime) (odd : Odd p) (small : p < 43)
    (hx : 2*x < p) (hy : 2*y < p) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧ centralBinom k + k ≡ x+p*y [MOD p^2] := by
  have cases' := small_check ⟨p,small⟩ hp odd ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy
  dsimp only at cases'
  rcases cases' with ⟨rfl,h|h⟩ | ⟨rfl,h|h|h⟩ | ⟨l,hl,hit⟩
  · rw [h]
    exact ⟨136, by rw [fast_binom]; decide +kernel⟩
  · rw [h]
    exact ⟨25, by rw [fast_binom]; decide +kernel⟩
  · rw [h]
    exact ⟨77, by rw [fast_binom]; decide +kernel⟩
  · rw [h]
    exact ⟨205, by rw [fast_binom]; decide +kernel⟩
  · rw [h]
    exact ⟨113, by rw [fast_binom]; decide +kernel⟩
  · exact square_hit hp hx hl hit

/-- For every low digit, one product lies in the second quarter of the residue interval. -/
def H1 : Prop :=
  ∀ p x : ℕ, p.Prime → 43 ≤ p → 2*x < p →
    ∃ l : ℕ, 2*l < p ∧
      p < 4*((centralBinom x * centralBinom l) % p) ∧
      2*((centralBinom x * centralBinom l) % p) < p

/-- For every low digit, one product lies in the third quarter of the residue interval. -/
def H2 : Prop :=
  ∀ p x : ℕ, p.Prime → 43 ≤ p → 2*x < p →
    ∃ l : ℕ, 2*l < p ∧
      p < 2*((centralBinom x * centralBinom l) % p) ∧
      4*((centralBinom x * centralBinom l) % p) < 3*p

lemma square {p x y : ℕ} (second : H1) (third : H2) (hp : p.Prime) (odd : Odd p)
    (hx : 2*x < p) (hy : 2*y < p) :
    ∃ k : ℕ, 1 ≤ k ∧ 2*k ≤ (p^2)^2+6 ∧ centralBinom k + k ≡ x+p*y [MOD p^2] := by
  by_cases small : p < 43
  · exact small_hit hp odd small hx hy
  by_cases low : 4*y ≤ p
  · obtain ⟨l,hl,lo,hi⟩ := third p x hp (by omega) hx
    apply square_hit hp hx hl
    rw [← Nat.add_mod_mod, Nat.mod_eq_of_lt (show y + (centralBinom x * centralBinom l) % p < p by omega)]
    omega
  · obtain ⟨l,hl,lo,hi⟩ := second p x hp (by omega) hx
    apply square_hit hp hx hl
    rw [← Nat.add_mod_mod, Nat.mod_eq_of_lt (show y + (centralBinom x * centralBinom l) % p < p by omega)]
    omega

theorem main : H1 → H2 → OMA.R_oeis_a232898_R1_H1_R1.H2 := by
  intro second third p e r hp he hodd hr clear
  have odd := (Nat.odd_pow_iff (show e ≠ 0 by omega)).mp hodd
  by_cases high : 3 ≤ e
  · obtain ⟨k,hk,hb,h⟩ := higher hp odd high hr
    exact ⟨k,hk,bound_power hp (by omega) hb,h⟩
  have : e = 2 := by omega
  subst e
  have hx : 2*(r%p) < p := by simpa using clear 1 (by decide) (by decide)
  have hy : 2*(r/p) < p := by
    have low := clear 2 (by decide) (by decide)
    rw [Nat.mod_eq_of_lt hr,pow_two] at low
    apply (Nat.mul_lt_mul_left hp.pos).mp
    rw [mul_left_comm p 2]
    have := Nat.mod_add_div r p
    omega
  obtain ⟨k,hk,hb,h⟩ := square second third hp odd hx hy
  rw [Nat.mod_add_div] at h
  exact ⟨k,hk,hb,Eq.trans h (Nat.mod_eq_of_lt hr)⟩

end OMA.R_oeis_a232898_R1_H1_R1_H2_R1

