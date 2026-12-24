import OMAReductions.R_oeis_a247342_R1
import Mathlib

/-!
# A verified odd prime after concatenating threes and powers of two

Credit: @William7743 with OpenAI Codex.
Source: https://oeis.org/A247342 by Vladimir Shevelev. Formalization by
@eltociear. This proves the finite step in @vmancier's R1 reduction.

Robert Israel's table https://oeis.org/A247342/b247342.txt supplies the
candidate lengths. For each n from 19 through 100 we certify one length.
Neither leastness nor the conjecture for all larger n is claimed.

Theorem window checks the original digit counts and exact values.
All but one of the large witnesses use recursive Pocklington proofs.
The remaining one, n=73 and k=150, uses a 23-step point-order certificate
derived from PARI/GP 2.19.1 primecert. We use the stronger size test
4*n < (q-2)^2 at every step. The first-coordinate pigeonhole proof
point_bound thus suffices and no estimate for the trace of Frobenius
is needed. We work with the nonsingular affine points from Mathlib.

All certificate data are natural numbers. The displayed modular
computations are checked by the kernel. The primality statements do
not depend on any external prover or external table lookup.
-/

/-!
# A Pocklington certificate for decimal concatenations

Adapted from the elementary verifier in our earlier MO 498971 work.
-/

namespace ThreeCheck

lemma power_capture {d a r e : ℕ} (prime : r.Prime) (hd : d ∣ a*r)
    (fail : ¬ d ∣ a) (hr : r^e ∣ a*r) : r^e ∣ d := by
  obtain ⟨c,eq⟩ := hd
  have cop : r.Coprime c := by
    apply prime.coprime_iff_not_dvd.mpr
    rintro ⟨k,he⟩
    apply fail
    refine ⟨k,Nat.eq_of_mul_eq_mul_right prime.pos ?_⟩
    rw [eq,he]
    ring
  exact (cop.pow_left e).dvd_of_dvd_mul_right (eq ▸ hr)


/-- Binary modular powering, expressed without an auxiliary definition. -/
lemma modular_power (a n k : ℕ) {q : ℕ} (qd : q ∣ n) :
    ((Nat.binaryRec (motive:=fun _ => ℕ) 1
      (fun b _ t => if b then (t*t*a)%n else (t*t)%n) k : ℕ) : ZMod q) =
       (a:ZMod q)^k := by
  have cast (x : ℕ) : ((x%n : ℕ):ZMod q)=x := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact (Nat.mod_modEq x n).of_dvd qd
  induction k using Nat.binaryRec' with
  | zero => simp
  | bit b k hb ih =>
    rw [Nat.binaryRec_eq b k (Or.inr hb)]
    cases b
    · simp only [Nat.bit_false_apply,Bool.false_eq_true,if_false,cast,Nat.cast_mul,ih,
        pow_mul',pow_two]
    · simp only [Nat.bit_true_apply,if_true,cast,Nat.cast_mul,ih,pow_succ,pow_mul',pow_zero,one_mul]

lemma order_component {N r q a : ℕ} (qpr : q.Prime)
    (hn : 1 < N) (rpr : r.Prime) (rd : r ∣ N-1)
    (full : (a : ZMod q)^(N-1)=1)
    (part : (a : ZMod q)^((N-1)/r)≠1) :
    ∀ e : ℕ, r^e ∣ N-1 → r^e ∣ q-1 := by
  have : Fact q.Prime := ⟨qpr⟩
  have nz : (a:ZMod q)≠0 := by
    intro z
    rw [z,zero_pow (by omega : N-1≠0)] at full
    exact zero_ne_one full
  have a1 := orderOf_dvd_of_pow_eq_one full
  have a2 : ¬ orderOf (a:ZMod q) ∣ (N-1)/r :=
    fun d => part (orderOf_dvd_iff_pow_eq_one.mp d)
  intro e h
  have key := power_capture rpr (a:=(N-1)/r) (e:=e)
      (by rwa [Nat.div_mul_cancel rd]) a2 (by rwa [Nat.div_mul_cancel rd])
  exact key.trans (ZMod.orderOf_dvd_card_sub_one nz)

/-- A Pocklington certificate with one common base for the listed
prime factors. The list may contain repeated prime factors. -/
lemma certify (n a : ℕ) (L : List ℕ) (plist : ∀ x ∈ L, Nat.Prime x)
    (data :
      let f := Nat.binaryRec (motive:=fun _ => ℕ) 1
        (fun b _ t => if b then (t*t*a)%n else (t*t)%n)
      1 < n ∧ L.prod ∣ n-1 ∧ n < L.prod^2 ∧ f (n-1)=1 ∧
        L.all (fun r => decide (Nat.gcd n (f ((n-1)/r)+(n-1))=1)) = true) :
    n.Prime := by
  let f := Nat.binaryRec (motive:=fun _ => ℕ) 1
    (fun b _ t => if b then (t*t*a)%n else (t*t)%n)
  obtain ⟨hn,d,large,power,others⟩ := data
  change f (n-1)=1 at power
  by_contra hcomp
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ n := Nat.minFac_dvd _
  have full : (a:ZMod q)^(n-1)=1 := by
    have t : ((f (n-1)):ZMod q) = (a:ZMod q)^(n-1) := modular_power a n _ hd
    rw [power,Nat.cast_one] at t
    exact t.symm
  have incl : L.prod ∣ q-1 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro r e hr he
    by_cases z : e=0
    · simp [z]
    have rd : r ∣ L.prod := (dvd_pow_self r z).trans he
    obtain ⟨x,hx,h⟩ := hr.prime.dvd_prod_iff.mp rd
    have re := (Nat.prime_dvd_prime_iff_eq hr (plist _ hx)).mp h
    have inL : r ∈ L := re.symm ▸ hx
    have cop : Nat.Coprime n (f ((n-1)/r)+(n-1)) :=
      of_decide_eq_true (List.all_eq_true.mp others r inL)
    have fail : (a:ZMod q)^((n-1)/r) ≠ 1 := by
      intro ha
      have t : (f ((n-1)/r):ZMod q)=1 := (modular_power a n _ hd).trans ha
      have nn : (n:ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have bad : q ∣ f ((n-1)/r)+(n-1) := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        rw [Nat.cast_add,t,Nat.cast_sub (by omega),nn,Nat.cast_one]
        ring
      exact hq.not_dvd_one ((Nat.dvd_gcd hd bad).trans (dvd_of_eq cop.gcd_eq_one))
    exact order_component hq hn hr (rd.trans d) full fail e (he.trans d)
  have qs : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have hq1 := hq.one_lt
  have le := Nat.le_of_dvd (by omega : 0 < q-1) incl
  exact (Nat.not_lt_of_le ((Nat.pow_le_pow_left (by omega : L.prod ≤ q) 2).trans qs)) large

lemma add_prime {q : ℕ} {L : List ℕ} (hq : q.Prime) (h : ∀ r ∈ L, Nat.Prime r) :
    ∀ r ∈ q::L, Nat.Prime r := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|t
  · exact hq
  · exact h r t

lemma prime_nil : ∀ r ∈ ([] : List ℕ), Nat.Prime r := by simp

end ThreeCheck

/-!
# Recursive witnesses for the listed primality tests
-/

namespace ThreeCheck

lemma p1 : Nat.Prime 131 :=
  certify 131 2 [13]
    (add_prime (by decide +kernel : Nat.Prime 13) prime_nil) (by decide +kernel)

lemma p2 : Nat.Prime 137 :=
  certify 137 2 [17]
    (add_prime (by decide +kernel : Nat.Prime 17) prime_nil) (by decide +kernel)

lemma p3 : Nat.Prime 139 :=
  certify 139 2 [23]
    (add_prime (by decide +kernel : Nat.Prime 23) prime_nil) (by decide +kernel)

lemma p4 : Nat.Prime 173 :=
  certify 173 2 [43]
    (add_prime (by decide +kernel : Nat.Prime 43) prime_nil) (by decide +kernel)

lemma p5 : Nat.Prime 179 :=
  certify 179 2 [89]
    (add_prime (by decide +kernel : Nat.Prime 89) prime_nil) (by decide +kernel)

lemma p6 : Nat.Prime 181 :=
  certify 181 2 [5,3]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p7 : Nat.Prime 193 :=
  certify 193 5 [3,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)))) (by decide +kernel)

lemma p8 : Nat.Prime 197 :=
  certify 197 2 [7,7]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p9 : Nat.Prime 199 :=
  certify 199 2 [11,3]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p10 : Nat.Prime 211 :=
  certify 211 2 [7,5]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p11 : Nat.Prime 223 :=
  certify 223 2 [37]
    (add_prime (by decide +kernel : Nat.Prime 37) prime_nil) (by decide +kernel)

lemma p12 : Nat.Prime 229 :=
  certify 229 2 [19]
    (add_prime (by decide +kernel : Nat.Prime 19) prime_nil) (by decide +kernel)

lemma p13 : Nat.Prime 233 :=
  certify 233 2 [29]
    (add_prime (by decide +kernel : Nat.Prime 29) prime_nil) (by decide +kernel)

lemma p14 : Nat.Prime 239 :=
  certify 239 2 [17]
    (add_prime (by decide +kernel : Nat.Prime 17) prime_nil) (by decide +kernel)

lemma p15 : Nat.Prime 241 :=
  certify 241 7 [5,3,2]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))) (by decide +kernel)

lemma p16 : Nat.Prime 251 :=
  certify 251 3 [5,5]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p17 : Nat.Prime 271 :=
  certify 271 2 [5,3,3]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma p18 : Nat.Prime 311 :=
  certify 311 2 [31]
    (add_prime (by decide +kernel : Nat.Prime 31) prime_nil) (by decide +kernel)

lemma p19 : Nat.Prime 313 :=
  certify 313 2 [13,3]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p20 : Nat.Prime 317 :=
  certify 317 2 [79]
    (add_prime (by decide +kernel : Nat.Prime 79) prime_nil) (by decide +kernel)

lemma p21 : Nat.Prime 337 :=
  certify 337 2 [7,3]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p22 : Nat.Prime 349 :=
  certify 349 2 [29]
    (add_prime (by decide +kernel : Nat.Prime 29) prime_nil) (by decide +kernel)

lemma p23 : Nat.Prime 359 :=
  certify 359 2 [179]
    (add_prime p5 prime_nil) (by decide +kernel)

lemma p24 : Nat.Prime 389 :=
  certify 389 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma p25 : Nat.Prime 409 :=
  certify 409 2 [17,3]
    (add_prime (by decide +kernel : Nat.Prime 17) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p26 : Nat.Prime 431 :=
  certify 431 2 [43]
    (add_prime (by decide +kernel : Nat.Prime 43) prime_nil) (by decide +kernel)

lemma p27 : Nat.Prime 439 :=
  certify 439 2 [73]
    (add_prime (by decide +kernel : Nat.Prime 73) prime_nil) (by decide +kernel)

lemma p28 : Nat.Prime 443 :=
  certify 443 2 [17,13]
    (add_prime (by decide +kernel : Nat.Prime 17) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma p29 : Nat.Prime 449 :=
  certify 449 3 [7,2,2]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))) (by decide +kernel)

lemma p30 : Nat.Prime 457 :=
  certify 457 3 [19,3]
    (add_prime (by decide +kernel : Nat.Prime 19) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p31 : Nat.Prime 463 :=
  certify 463 2 [11,7]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p32 : Nat.Prime 479 :=
  certify 479 2 [239]
    (add_prime p14 prime_nil) (by decide +kernel)

lemma p33 : Nat.Prime 499 :=
  certify 499 2 [83]
    (add_prime (by decide +kernel : Nat.Prime 83) prime_nil) (by decide +kernel)

lemma p34 : Nat.Prime 503 :=
  certify 503 2 [251]
    (add_prime p16 prime_nil) (by decide +kernel)

lemma p35 : Nat.Prime 509 :=
  certify 509 2 [127]
    (add_prime (by decide +kernel : Nat.Prime 127) prime_nil) (by decide +kernel)

lemma p36 : Nat.Prime 521 :=
  certify 521 2 [13,5]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p37 : Nat.Prime 547 :=
  certify 547 2 [13,7]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p38 : Nat.Prime 593 :=
  certify 593 2 [37]
    (add_prime (by decide +kernel : Nat.Prime 37) prime_nil) (by decide +kernel)

lemma p39 : Nat.Prime 599 :=
  certify 599 2 [23,13]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma p40 : Nat.Prime 601 :=
  certify 601 2 [5,5]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p41 : Nat.Prime 619 :=
  certify 619 2 [103]
    (add_prime (by decide +kernel : Nat.Prime 103) prime_nil) (by decide +kernel)

lemma p42 : Nat.Prime 631 :=
  certify 631 3 [7,5]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p43 : Nat.Prime 643 :=
  certify 643 2 [107]
    (add_prime (by decide +kernel : Nat.Prime 107) prime_nil) (by decide +kernel)

lemma p44 : Nat.Prime 661 :=
  certify 661 2 [11,5]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p45 : Nat.Prime 683 :=
  certify 683 3 [31]
    (add_prime (by decide +kernel : Nat.Prime 31) prime_nil) (by decide +kernel)

lemma p46 : Nat.Prime 691 :=
  certify 691 2 [23,5]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p47 : Nat.Prime 719 :=
  certify 719 2 [359]
    (add_prime p23 prime_nil) (by decide +kernel)

lemma p48 : Nat.Prime 743 :=
  certify 743 2 [53]
    (add_prime (by decide +kernel : Nat.Prime 53) prime_nil) (by decide +kernel)

lemma p49 : Nat.Prime 751 :=
  certify 751 2 [5,5,5]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil))) (by decide +kernel)

lemma p50 : Nat.Prime 769 :=
  certify 769 11 [3,2,2,2,2]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))))) (by decide +kernel)

lemma p51 : Nat.Prime 773 :=
  certify 773 2 [193]
    (add_prime p7 prime_nil) (by decide +kernel)

lemma p52 : Nat.Prime 809 :=
  certify 809 2 [101]
    (add_prime (by decide +kernel : Nat.Prime 101) prime_nil) (by decide +kernel)

lemma p53 : Nat.Prime 811 :=
  certify 811 3 [5,3,3]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma p54 : Nat.Prime 827 :=
  certify 827 2 [59]
    (add_prime (by decide +kernel : Nat.Prime 59) prime_nil) (by decide +kernel)

lemma p55 : Nat.Prime 887 :=
  certify 887 2 [443]
    (add_prime p28 prime_nil) (by decide +kernel)

lemma p56 : Nat.Prime 929 :=
  certify 929 3 [29,2]
    (add_prime (by decide +kernel : Nat.Prime 29) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)) (by decide +kernel)

lemma p57 : Nat.Prime 947 :=
  certify 947 2 [43]
    (add_prime (by decide +kernel : Nat.Prime 43) prime_nil) (by decide +kernel)

lemma p58 : Nat.Prime 971 :=
  certify 971 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma p59 : Nat.Prime 1013 :=
  certify 1013 3 [23,11]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 11) prime_nil)) (by decide +kernel)

lemma p60 : Nat.Prime 1021 :=
  certify 1021 2 [17,5]
    (add_prime (by decide +kernel : Nat.Prime 17) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p61 : Nat.Prime 1031 :=
  certify 1031 2 [103]
    (add_prime (by decide +kernel : Nat.Prime 103) prime_nil) (by decide +kernel)

lemma p62 : Nat.Prime 1033 :=
  certify 1033 2 [43]
    (add_prime (by decide +kernel : Nat.Prime 43) prime_nil) (by decide +kernel)

lemma p63 : Nat.Prime 1049 :=
  certify 1049 2 [131]
    (add_prime p1 prime_nil) (by decide +kernel)

lemma p64 : Nat.Prime 1087 :=
  certify 1087 2 [181]
    (add_prime p6 prime_nil) (by decide +kernel)

lemma p65 : Nat.Prime 1117 :=
  certify 1117 2 [31,3]
    (add_prime (by decide +kernel : Nat.Prime 31) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p66 : Nat.Prime 1129 :=
  certify 1129 2 [47]
    (add_prime (by decide +kernel : Nat.Prime 47) prime_nil) (by decide +kernel)

lemma p67 : Nat.Prime 1217 :=
  certify 1217 3 [19,2]
    (add_prime (by decide +kernel : Nat.Prime 19) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil)) (by decide +kernel)

lemma p68 : Nat.Prime 1231 :=
  certify 1231 2 [41]
    (add_prime (by decide +kernel : Nat.Prime 41) prime_nil) (by decide +kernel)

lemma p69 : Nat.Prime 1259 :=
  certify 1259 2 [37]
    (add_prime (by decide +kernel : Nat.Prime 37) prime_nil) (by decide +kernel)

lemma p70 : Nat.Prime 1279 :=
  certify 1279 2 [71]
    (add_prime (by decide +kernel : Nat.Prime 71) prime_nil) (by decide +kernel)

lemma p71 : Nat.Prime 1297 :=
  certify 1297 2 [3,3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)))) (by decide +kernel)

lemma p72 : Nat.Prime 1433 :=
  certify 1433 2 [179]
    (add_prime p5 prime_nil) (by decide +kernel)

lemma p73 : Nat.Prime 1451 :=
  certify 1451 2 [29,5]
    (add_prime (by decide +kernel : Nat.Prime 29) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p74 : Nat.Prime 1471 :=
  certify 1471 2 [7,7]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p75 : Nat.Prime 1553 :=
  certify 1553 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma p76 : Nat.Prime 1559 :=
  certify 1559 2 [41]
    (add_prime (by decide +kernel : Nat.Prime 41) prime_nil) (by decide +kernel)

lemma p77 : Nat.Prime 1567 :=
  certify 1567 2 [29,3]
    (add_prime (by decide +kernel : Nat.Prime 29) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p78 : Nat.Prime 1627 :=
  certify 1627 2 [271]
    (add_prime p17 prime_nil) (by decide +kernel)

lemma p79 : Nat.Prime 1847 :=
  certify 1847 2 [71]
    (add_prime (by decide +kernel : Nat.Prime 71) prime_nil) (by decide +kernel)

lemma p80 : Nat.Prime 2053 :=
  certify 2053 2 [19,3]
    (add_prime (by decide +kernel : Nat.Prime 19) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p81 : Nat.Prime 2063 :=
  certify 2063 2 [1031]
    (add_prime p61 prime_nil) (by decide +kernel)

lemma p82 : Nat.Prime 2081 :=
  certify 2081 2 [13,5]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p83 : Nat.Prime 2099 :=
  certify 2099 2 [1049]
    (add_prime p63 prime_nil) (by decide +kernel)

lemma p84 : Nat.Prime 2113 :=
  certify 2113 5 [11,3,2]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 2) prime_nil))) (by decide +kernel)

lemma p85 : Nat.Prime 2243 :=
  certify 2243 2 [59]
    (add_prime (by decide +kernel : Nat.Prime 59) prime_nil) (by decide +kernel)

lemma p86 : Nat.Prime 2297 :=
  certify 2297 2 [41,7]
    (add_prime (by decide +kernel : Nat.Prime 41) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p87 : Nat.Prime 2357 :=
  certify 2357 2 [31,19]
    (add_prime (by decide +kernel : Nat.Prime 31) (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma p88 : Nat.Prime 2473 :=
  certify 2473 2 [103]
    (add_prime (by decide +kernel : Nat.Prime 103) prime_nil) (by decide +kernel)

lemma p89 : Nat.Prime 2477 :=
  certify 2477 2 [619]
    (add_prime p41 prime_nil) (by decide +kernel)

lemma p90 : Nat.Prime 2521 :=
  certify 2521 2 [7,5,3]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma p91 : Nat.Prime 2591 :=
  certify 2591 2 [37,7]
    (add_prime (by decide +kernel : Nat.Prime 37) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p92 : Nat.Prime 2687 :=
  certify 2687 2 [79]
    (add_prime (by decide +kernel : Nat.Prime 79) prime_nil) (by decide +kernel)

lemma p93 : Nat.Prime 2749 :=
  certify 2749 2 [229]
    (add_prime p12 prime_nil) (by decide +kernel)

lemma p94 : Nat.Prime 2903 :=
  certify 2903 2 [1451]
    (add_prime p73 prime_nil) (by decide +kernel)

lemma p95 : Nat.Prime 2971 :=
  certify 2971 2 [11,5]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p96 : Nat.Prime 3049 :=
  certify 3049 2 [127]
    (add_prime (by decide +kernel : Nat.Prime 127) prime_nil) (by decide +kernel)

lemma p97 : Nat.Prime 3083 :=
  certify 3083 2 [67]
    (add_prime (by decide +kernel : Nat.Prime 67) prime_nil) (by decide +kernel)

lemma p98 : Nat.Prime 3299 :=
  certify 3299 2 [97]
    (add_prime (by decide +kernel : Nat.Prime 97) prime_nil) (by decide +kernel)

lemma p99 : Nat.Prime 3371 :=
  certify 3371 2 [337]
    (add_prime p21 prime_nil) (by decide +kernel)

lemma p100 : Nat.Prime 3539 :=
  certify 3539 2 [61]
    (add_prime (by decide +kernel : Nat.Prime 61) prime_nil) (by decide +kernel)

lemma p101 : Nat.Prime 3797 :=
  certify 3797 2 [73]
    (add_prime (by decide +kernel : Nat.Prime 73) prime_nil) (by decide +kernel)

lemma p102 : Nat.Prime 4099 :=
  certify 4099 2 [683]
    (add_prime p45 prime_nil) (by decide +kernel)

lemma p103 : Nat.Prime 4153 :=
  certify 4153 2 [173]
    (add_prime p4 prime_nil) (by decide +kernel)

lemma p104 : Nat.Prime 4219 :=
  certify 4219 2 [37,19]
    (add_prime (by decide +kernel : Nat.Prime 37) (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma p105 : Nat.Prime 4289 :=
  certify 4289 2 [67]
    (add_prime (by decide +kernel : Nat.Prime 67) prime_nil) (by decide +kernel)

lemma p106 : Nat.Prime 4513 :=
  certify 4513 7 [47,3]
    (add_prime (by decide +kernel : Nat.Prime 47) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p107 : Nat.Prime 4729 :=
  certify 4729 2 [197]
    (add_prime p8 prime_nil) (by decide +kernel)

lemma p108 : Nat.Prime 4861 :=
  certify 4861 3 [5,3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 5) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)))) (by decide +kernel)

lemma p109 : Nat.Prime 5009 :=
  certify 5009 2 [313]
    (add_prime p19 prime_nil) (by decide +kernel)

lemma p110 : Nat.Prime 5209 :=
  certify 5209 2 [31,7]
    (add_prime (by decide +kernel : Nat.Prime 31) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p111 : Nat.Prime 5323 :=
  certify 5323 2 [887]
    (add_prime p55 prime_nil) (by decide +kernel)

lemma p112 : Nat.Prime 5749 :=
  certify 5749 2 [479]
    (add_prime p32 prime_nil) (by decide +kernel)

lemma p113 : Nat.Prime 5843 :=
  certify 5843 2 [127]
    (add_prime (by decide +kernel : Nat.Prime 127) prime_nil) (by decide +kernel)

lemma p114 : Nat.Prime 5953 :=
  certify 5953 3 [31,3]
    (add_prime (by decide +kernel : Nat.Prime 31) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p115 : Nat.Prime 6067 :=
  certify 6067 2 [337]
    (add_prime p21 prime_nil) (by decide +kernel)

lemma p116 : Nat.Prime 6079 :=
  certify 6079 2 [1013]
    (add_prime p59 prime_nil) (by decide +kernel)

lemma p117 : Nat.Prime 6133 :=
  certify 6133 2 [73,7]
    (add_prime (by decide +kernel : Nat.Prime 73) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p118 : Nat.Prime 6473 :=
  certify 6473 2 [809]
    (add_prime p52 prime_nil) (by decide +kernel)

lemma p119 : Nat.Prime 6553 :=
  certify 6553 7 [13,7]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p120 : Nat.Prime 6991 :=
  certify 6991 2 [233]
    (add_prime p13 prime_nil) (by decide +kernel)

lemma p121 : Nat.Prime 7043 :=
  certify 7043 2 [503]
    (add_prime p34 prime_nil) (by decide +kernel)

lemma p122 : Nat.Prime 7079 :=
  certify 7079 2 [3539]
    (add_prime p100 prime_nil) (by decide +kernel)

lemma p123 : Nat.Prime 7129 :=
  certify 7129 2 [11,3,3]
    (add_prime (by decide +kernel : Nat.Prime 11) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma p124 : Nat.Prime 7829 :=
  certify 7829 2 [103]
    (add_prime (by decide +kernel : Nat.Prime 103) prime_nil) (by decide +kernel)

lemma p125 : Nat.Prime 7867 :=
  certify 7867 2 [23,19]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma p126 : Nat.Prime 8461 :=
  certify 8461 3 [47,5]
    (add_prime (by decide +kernel : Nat.Prime 47) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p127 : Nat.Prime 8599 :=
  certify 8599 2 [1433]
    (add_prime p72 prime_nil) (by decide +kernel)

lemma p128 : Nat.Prime 8693 :=
  certify 8693 2 [53,41]
    (add_prime (by decide +kernel : Nat.Prime 53) (add_prime (by decide +kernel : Nat.Prime 41) prime_nil)) (by decide +kernel)

lemma p129 : Nat.Prime 8861 :=
  certify 8861 2 [443]
    (add_prime p28 prime_nil) (by decide +kernel)

lemma p130 : Nat.Prime 9311 :=
  certify 9311 2 [19,7]
    (add_prime (by decide +kernel : Nat.Prime 19) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p131 : Nat.Prime 9337 :=
  certify 9337 2 [389]
    (add_prime p24 prime_nil) (by decide +kernel)

lemma p132 : Nat.Prime 9829 :=
  certify 9829 3 [13,7,3]
    (add_prime (by decide +kernel : Nat.Prime 13) (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma p133 : Nat.Prime 10639 :=
  certify 10639 2 [197]
    (add_prime p8 prime_nil) (by decide +kernel)

lemma p134 : Nat.Prime 10973 :=
  certify 10973 2 [211]
    (add_prime p10 prime_nil) (by decide +kernel)

lemma p135 : Nat.Prime 11171 :=
  certify 11171 2 [1117]
    (add_prime p65 prime_nil) (by decide +kernel)

lemma p136 : Nat.Prime 11257 :=
  certify 11257 2 [67,7]
    (add_prime (by decide +kernel : Nat.Prime 67) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p137 : Nat.Prime 12251 :=
  certify 12251 2 [7,7,5]
    (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 7) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil))) (by decide +kernel)

lemma p138 : Nat.Prime 12577 :=
  certify 12577 2 [131]
    (add_prime p1 prime_nil) (by decide +kernel)

lemma p139 : Nat.Prime 12781 :=
  certify 12781 2 [71,5]
    (add_prime (by decide +kernel : Nat.Prime 71) (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p140 : Nat.Prime 14159 :=
  certify 14159 2 [7079]
    (add_prime p122 prime_nil) (by decide +kernel)

lemma p141 : Nat.Prime 14879 :=
  certify 14879 2 [173]
    (add_prime p4 prime_nil) (by decide +kernel)

lemma p142 : Nat.Prime 15887 :=
  certify 15887 2 [47,13]
    (add_prime (by decide +kernel : Nat.Prime 47) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma p143 : Nat.Prime 16411 :=
  certify 16411 2 [547]
    (add_prime p37 prime_nil) (by decide +kernel)

lemma p144 : Nat.Prime 21737 :=
  certify 21737 2 [19,13]
    (add_prime (by decide +kernel : Nat.Prime 19) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma p145 : Nat.Prime 22343 :=
  certify 22343 2 [11171]
    (add_prime p135 prime_nil) (by decide +kernel)

lemma p146 : Nat.Prime 25117 :=
  certify 25117 3 [23,13]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 13) prime_nil)) (by decide +kernel)

lemma p147 : Nat.Prime 25189 :=
  certify 25189 2 [2099]
    (add_prime p83 prime_nil) (by decide +kernel)

lemma p148 : Nat.Prime 26947 :=
  certify 26947 2 [499]
    (add_prime p33 prime_nil) (by decide +kernel)

lemma p149 : Nat.Prime 28517 :=
  certify 28517 2 [7129]
    (add_prime p123 prime_nil) (by decide +kernel)

lemma p150 : Nat.Prime 29759 :=
  certify 29759 2 [14879]
    (add_prime p141 prime_nil) (by decide +kernel)

lemma p151 : Nat.Prime 30631 :=
  certify 30631 2 [1021]
    (add_prime p60 prime_nil) (by decide +kernel)

lemma p152 : Nat.Prime 31271 :=
  certify 31271 2 [59,53]
    (add_prime (by decide +kernel : Nat.Prime 59) (add_prime (by decide +kernel : Nat.Prime 53) prime_nil)) (by decide +kernel)

lemma p153 : Nat.Prime 32467 :=
  certify 32467 2 [773]
    (add_prime p51 prime_nil) (by decide +kernel)

lemma p154 : Nat.Prime 33809 :=
  certify 33809 2 [2113]
    (add_prime p84 prime_nil) (by decide +kernel)

lemma p155 : Nat.Prime 35059 :=
  certify 35059 2 [5843]
    (add_prime p113 prime_nil) (by decide +kernel)

lemma p156 : Nat.Prime 40387 :=
  certify 40387 2 [127,53]
    (add_prime (by decide +kernel : Nat.Prime 127) (add_prime (by decide +kernel : Nat.Prime 53) prime_nil)) (by decide +kernel)

lemma p157 : Nat.Prime 41947 :=
  certify 41947 2 [6991]
    (add_prime p120 prime_nil) (by decide +kernel)

lemma p158 : Nat.Prime 44687 :=
  certify 44687 2 [22343]
    (add_prime p145 prime_nil) (by decide +kernel)

lemma p159 : Nat.Prime 54413 :=
  certify 54413 2 [223,61]
    (add_prime p11 (add_prime (by decide +kernel : Nat.Prime 61) prime_nil)) (by decide +kernel)

lemma p160 : Nat.Prime 55661 :=
  certify 55661 2 [23,11]
    (add_prime (by decide +kernel : Nat.Prime 23) (add_prime (by decide +kernel : Nat.Prime 11) prime_nil)) (by decide +kernel)

lemma p161 : Nat.Prime 56737 :=
  certify 56737 2 [197,3]
    (add_prime p8 (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p162 : Nat.Prime 56821 :=
  certify 56821 2 [947]
    (add_prime p57 prime_nil) (by decide +kernel)

lemma p163 : Nat.Prime 59723 :=
  certify 59723 2 [2297]
    (add_prime p86 prime_nil) (by decide +kernel)

lemma p164 : Nat.Prime 61637 :=
  certify 61637 2 [811]
    (add_prime p53 prime_nil) (by decide +kernel)

lemma p165 : Nat.Prime 62633 :=
  certify 62633 2 [7829]
    (add_prime p124 prime_nil) (by decide +kernel)

lemma p166 : Nat.Prime 68111 :=
  certify 68111 2 [139,7]
    (add_prime p3 (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p167 : Nat.Prime 74377 :=
  certify 74377 2 [1033]
    (add_prime p62 prime_nil) (by decide +kernel)

lemma p168 : Nat.Prime 77951 :=
  certify 77951 2 [1559]
    (add_prime p76 prime_nil) (by decide +kernel)

lemma p169 : Nat.Prime 79901 :=
  certify 79901 2 [47,17]
    (add_prime (by decide +kernel : Nat.Prime 47) (add_prime (by decide +kernel : Nat.Prime 17) prime_nil)) (by decide +kernel)

lemma p170 : Nat.Prime 81019 :=
  certify 81019 2 [643]
    (add_prime p43 prime_nil) (by decide +kernel)

lemma p171 : Nat.Prime 81839 :=
  certify 81839 2 [83,29]
    (add_prime (by decide +kernel : Nat.Prime 83) (add_prime (by decide +kernel : Nat.Prime 29) prime_nil)) (by decide +kernel)

lemma p172 : Nat.Prime 94307 :=
  certify 94307 2 [773]
    (add_prime p51 prime_nil) (by decide +kernel)

lemma p173 : Nat.Prime 94439 :=
  certify 94439 2 [2053]
    (add_prime p80 prime_nil) (by decide +kernel)

lemma p174 : Nat.Prime 98893 :=
  certify 98893 2 [67,41]
    (add_prime (by decide +kernel : Nat.Prime 67) (add_prime (by decide +kernel : Nat.Prime 41) prime_nil)) (by decide +kernel)

lemma p175 : Nat.Prime 100469 :=
  certify 100469 2 [25117]
    (add_prime p146 prime_nil) (by decide +kernel)

lemma p176 : Nat.Prime 103483 :=
  certify 103483 2 [5749]
    (add_prime p112 prime_nil) (by decide +kernel)

lemma p177 : Nat.Prime 104849 :=
  certify 104849 2 [6553]
    (add_prime p119 prime_nil) (by decide +kernel)

lemma p178 : Nat.Prime 111323 :=
  certify 111323 2 [55661]
    (add_prime p160 prime_nil) (by decide +kernel)

lemma p179 : Nat.Prime 113437 :=
  certify 113437 2 [137,23]
    (add_prime p2 (add_prime (by decide +kernel : Nat.Prime 23) prime_nil)) (by decide +kernel)

lemma p180 : Nat.Prime 133571 :=
  certify 133571 2 [37,19]
    (add_prime (by decide +kernel : Nat.Prime 37) (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma p181 : Nat.Prime 138041 :=
  certify 138041 2 [29,17]
    (add_prime (by decide +kernel : Nat.Prime 29) (add_prime (by decide +kernel : Nat.Prime 17) prime_nil)) (by decide +kernel)

lemma p182 : Nat.Prime 138821 :=
  certify 138821 2 [631]
    (add_prime p42 prime_nil) (by decide +kernel)

lemma p183 : Nat.Prime 144577 :=
  certify 144577 5 [251,3]
    (add_prime p16 (add_prime (by decide +kernel : Nat.Prime 3) prime_nil)) (by decide +kernel)

lemma p184 : Nat.Prime 161881 :=
  certify 161881 2 [71,19]
    (add_prime (by decide +kernel : Nat.Prime 71) (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma p185 : Nat.Prime 164809 :=
  certify 164809 2 [109,7]
    (add_prime (by decide +kernel : Nat.Prime 109) (add_prime (by decide +kernel : Nat.Prime 7) prime_nil)) (by decide +kernel)

lemma p186 : Nat.Prime 169181 :=
  certify 169181 2 [769]
    (add_prime p50 prime_nil) (by decide +kernel)

lemma p187 : Nat.Prime 169891 :=
  certify 169891 2 [809]
    (add_prime p52 prime_nil) (by decide +kernel)

lemma p188 : Nat.Prime 183119 :=
  certify 183119 2 [7043]
    (add_prime p121 prime_nil) (by decide +kernel)

lemma p189 : Nat.Prime 190369 :=
  certify 190369 2 [661]
    (add_prime p44 prime_nil) (by decide +kernel)

lemma p190 : Nat.Prime 194863 :=
  certify 194863 2 [691]
    (add_prime p46 prime_nil) (by decide +kernel)

lemma p191 : Nat.Prime 219389 :=
  certify 219389 2 [4219]
    (add_prime p104 prime_nil) (by decide +kernel)

lemma p192 : Nat.Prime 222647 :=
  certify 222647 2 [111323]
    (add_prime p178 prime_nil) (by decide +kernel)

lemma p193 : Nat.Prime 267143 :=
  certify 267143 2 [133571]
    (add_prime p180 prime_nil) (by decide +kernel)

lemma p194 : Nat.Prime 278363 :=
  certify 278363 2 [337,59]
    (add_prime p21 (add_prime (by decide +kernel : Nat.Prime 59) prime_nil)) (by decide +kernel)

lemma p195 : Nat.Prime 281849 :=
  certify 281849 2 [719]
    (add_prime p47 prime_nil) (by decide +kernel)

lemma p196 : Nat.Prime 322559 :=
  certify 322559 2 [179,53]
    (add_prime p5 (add_prime (by decide +kernel : Nat.Prime 53) prime_nil)) (by decide +kernel)

lemma p197 : Nat.Prime 329191 :=
  certify 329191 2 [10973]
    (add_prime p134 prime_nil) (by decide +kernel)

lemma p198 : Nat.Prime 365107 :=
  certify 365107 2 [8693]
    (add_prime p128 prime_nil) (by decide +kernel)

lemma p199 : Nat.Prime 409993 :=
  certify 409993 2 [1553]
    (add_prime p75 prime_nil) (by decide +kernel)

lemma p200 : Nat.Prime 425329 :=
  certify 425329 2 [8861]
    (add_prime p129 prime_nil) (by decide +kernel)

lemma p201 : Nat.Prime 442831 :=
  certify 442831 2 [509,29]
    (add_prime p35 (add_prime (by decide +kernel : Nat.Prime 29) prime_nil)) (by decide +kernel)

lemma p202 : Nat.Prime 470663 :=
  certify 470663 2 [127,109]
    (add_prime (by decide +kernel : Nat.Prime 127) (add_prime (by decide +kernel : Nat.Prime 109) prime_nil)) (by decide +kernel)

lemma p203 : Nat.Prime 543679 :=
  certify 543679 2 [79,37]
    (add_prime (by decide +kernel : Nat.Prime 79) (add_prime (by decide +kernel : Nat.Prime 37) prime_nil)) (by decide +kernel)

lemma p204 : Nat.Prime 556727 :=
  certify 556727 2 [278363]
    (add_prime p194 prime_nil) (by decide +kernel)

lemma p205 : Nat.Prime 798451 :=
  certify 798451 2 [5323]
    (add_prime p111 prime_nil) (by decide +kernel)

lemma p206 : Nat.Prime 857741 :=
  certify 857741 2 [3299]
    (add_prime p98 prime_nil) (by decide +kernel)

lemma p207 : Nat.Prime 867463 :=
  certify 867463 2 [144577]
    (add_prime p183 prime_nil) (by decide +kernel)

lemma p208 : Nat.Prime 1082317 :=
  certify 1082317 2 [101,47]
    (add_prime (by decide +kernel : Nat.Prime 101) (add_prime (by decide +kernel : Nat.Prime 47) prime_nil)) (by decide +kernel)

lemma p209 : Nat.Prime 1434019 :=
  certify 1434019 2 [827,17]
    (add_prime p54 (add_prime (by decide +kernel : Nat.Prime 17) prime_nil)) (by decide +kernel)

lemma p210 : Nat.Prime 1458343 :=
  certify 1458343 2 [81019]
    (add_prime p170 prime_nil) (by decide +kernel)

lemma p211 : Nat.Prime 1481143 :=
  certify 1481143 2 [1117,17]
    (add_prime p65 (add_prime (by decide +kernel : Nat.Prime 17) prime_nil)) (by decide +kernel)

lemma p212 : Nat.Prime 1488653 :=
  certify 1488653 2 [1471]
    (add_prime p74 prime_nil) (by decide +kernel)

lemma p213 : Nat.Prime 1883087 :=
  certify 1883087 2 [32467]
    (add_prime p153 prime_nil) (by decide +kernel)

lemma p214 : Nat.Prime 1975147 :=
  certify 1975147 2 [329191]
    (add_prime p197 prime_nil) (by decide +kernel)

lemma p215 : Nat.Prime 2045557 :=
  certify 2045557 2 [56821]
    (add_prime p162 prime_nil) (by decide +kernel)

lemma p216 : Nat.Prime 2110259 :=
  certify 2110259 2 [28517]
    (add_prime p149 prime_nil) (by decide +kernel)

lemma p217 : Nat.Prime 2121341 :=
  certify 2121341 2 [199,41]
    (add_prime p9 (add_prime (by decide +kernel : Nat.Prime 41) prime_nil)) (by decide +kernel)

lemma p218 : Nat.Prime 2242957 :=
  certify 2242957 2 [457,409]
    (add_prime p30 (add_prime p25 prime_nil)) (by decide +kernel)

lemma p219 : Nat.Prime 2255749 :=
  certify 2255749 2 [743,23]
    (add_prime p48 (add_prime (by decide +kernel : Nat.Prime 23) prime_nil)) (by decide +kernel)

lemma p220 : Nat.Prime 2484191 :=
  certify 2484191 2 [83,73]
    (add_prime (by decide +kernel : Nat.Prime 83) (add_prime (by decide +kernel : Nat.Prime 73) prime_nil)) (by decide +kernel)

lemma p221 : Nat.Prime 2643661 :=
  certify 2643661 2 [773,19]
    (add_prime p51 (add_prime (by decide +kernel : Nat.Prime 19) prime_nil)) (by decide +kernel)

lemma p222 : Nat.Prime 2879791 :=
  certify 2879791 2 [1627,59]
    (add_prime p78 (add_prime (by decide +kernel : Nat.Prime 59) prime_nil)) (by decide +kernel)

lemma p223 : Nat.Prime 2934901 :=
  certify 2934901 2 [1087,5]
    (add_prime p64 (add_prime (by decide +kernel : Nat.Prime 5) prime_nil)) (by decide +kernel)

lemma p224 : Nat.Prime 2946929 :=
  certify 2946929 2 [2749]
    (add_prime p93 prime_nil) (by decide +kernel)

lemma p225 : Nat.Prime 3187973 :=
  certify 3187973 2 [41947]
    (add_prime p157 prime_nil) (by decide +kernel)

lemma p226 : Nat.Prime 4220519 :=
  certify 4220519 2 [2110259]
    (add_prime p216 prime_nil) (by decide +kernel)

lemma p227 : Nat.Prime 5191723 :=
  certify 5191723 2 [1217,79]
    (add_prime p67 (add_prime (by decide +kernel : Nat.Prime 79) prime_nil)) (by decide +kernel)

lemma p228 : Nat.Prime 5204779 :=
  certify 5204779 2 [867463]
    (add_prime p207 prime_nil) (by decide +kernel)

lemma p229 : Nat.Prime 5425327 :=
  certify 5425327 2 [100469]
    (add_prime p175 prime_nil) (by decide +kernel)

lemma p230 : Nat.Prime 5433619 :=
  certify 5433619 2 [223,131]
    (add_prime p11 (add_prime p1 prime_nil)) (by decide +kernel)

lemma p231 : Nat.Prime 5889913 :=
  certify 5889913 2 [35059]
    (add_prime p155 prime_nil) (by decide +kernel)

lemma p232 : Nat.Prime 6176207 :=
  certify 6176207 2 [6067]
    (add_prime p115 prime_nil) (by decide +kernel)

lemma p233 : Nat.Prime 6833443 :=
  certify 6833443 2 [2113,11]
    (add_prime p84 (add_prime (by decide +kernel : Nat.Prime 11) prime_nil)) (by decide +kernel)

lemma p234 : Nat.Prime 8886859 :=
  certify 8886859 2 [1481143]
    (add_prime p211 prime_nil) (by decide +kernel)

lemma p235 : Nat.Prime 9313471 :=
  certify 9313471 2 [103483]
    (add_prime p176 prime_nil) (by decide +kernel)

lemma p236 : Nat.Prime 10427077 :=
  certify 10427077 2 [131,67]
    (add_prime p1 (add_prime (by decide +kernel : Nat.Prime 67) prime_nil)) (by decide +kernel)

lemma p237 : Nat.Prime 11867501 :=
  certify 11867501 3 [101,47]
    (add_prime (by decide +kernel : Nat.Prime 101) (add_prime (by decide +kernel : Nat.Prime 47) prime_nil)) (by decide +kernel)

lemma p238 : Nat.Prime 12855103 :=
  certify 12855103 2 [164809]
    (add_prime p185 prime_nil) (by decide +kernel)

lemma p239 : Nat.Prime 13042571 :=
  certify 13042571 2 [4513]
    (add_prime p106 prime_nil) (by decide +kernel)

lemma p240 : Nat.Prime 13784503 :=
  certify 13784503 2 [2473,929]
    (add_prime p88 (add_prime p56 prime_nil)) (by decide +kernel)

lemma p241 : Nat.Prime 14694703 :=
  certify 14694703 2 [222647]
    (add_prime p192 prime_nil) (by decide +kernel)

lemma p242 : Nat.Prime 15961507 :=
  certify 15961507 2 [4099]
    (add_prime p102 prime_nil) (by decide +kernel)

lemma p243 : Nat.Prime 16801243 :=
  certify 16801243 2 [431,89]
    (add_prime p26 (add_prime (by decide +kernel : Nat.Prime 89) prime_nil)) (by decide +kernel)

lemma p244 : Nat.Prime 17172413 :=
  certify 17172413 2 [2081,2063]
    (add_prime p82 (add_prime p81 prime_nil)) (by decide +kernel)

lemma p245 : Nat.Prime 17278747 :=
  certify 17278747 2 [2879791]
    (add_prime p222 prime_nil) (by decide +kernel)

lemma p246 : Nat.Prime 19056529 :=
  certify 19056529 2 [2243,59]
    (add_prime p85 (add_prime (by decide +kernel : Nat.Prime 59) prime_nil)) (by decide +kernel)

lemma p247 : Nat.Prime 24669083 :=
  certify 24669083 2 [425329]
    (add_prime p200 prime_nil) (by decide +kernel)

lemma p248 : Nat.Prime 25257917 :=
  certify 25257917 2 [3049,109]
    (add_prime p96 (add_prime (by decide +kernel : Nat.Prime 109) prime_nil)) (by decide +kernel)

lemma p249 : Nat.Prime 25845587 :=
  certify 25845587 2 [463,113]
    (add_prime p31 (add_prime (by decide +kernel : Nat.Prime 113) prime_nil)) (by decide +kernel)

lemma p250 : Nat.Prime 27139067 :=
  certify 27139067 2 [30631]
    (add_prime p151 prime_nil) (by decide +kernel)

lemma p251 : Nat.Prime 30228089 :=
  certify 30228089 2 [179,101]
    (add_prime p5 (add_prime (by decide +kernel : Nat.Prime 101) prime_nil)) (by decide +kernel)

lemma p252 : Nat.Prime 31602353 :=
  certify 31602353 2 [1975147]
    (add_prime p214 prime_nil) (by decide +kernel)

lemma p253 : Nat.Prime 33764153 :=
  certify 33764153 2 [4220519]
    (add_prime p226 prime_nil) (by decide +kernel)

lemma p254 : Nat.Prime 38767343 :=
  certify 38767343 2 [14159]
    (add_prime p140 prime_nil) (by decide +kernel)

lemma p255 : Nat.Prime 47210707 :=
  certify 47210707 2 [73,61,31]
    (add_prime (by decide +kernel : Nat.Prime 73) (add_prime (by decide +kernel : Nat.Prime 61) (add_prime (by decide +kernel : Nat.Prime 31) prime_nil))) (by decide +kernel)

lemma p256 : Nat.Prime 54253271 :=
  certify 54253271 2 [5425327]
    (add_prime p229 prime_nil) (by decide +kernel)

lemma p257 : Nat.Prime 92137231 :=
  certify 92137231 2 [2687,127]
    (add_prime p92 (add_prime (by decide +kernel : Nat.Prime 127) prime_nil)) (by decide +kernel)

lemma p258 : Nat.Prime 99780557 :=
  certify 99780557 2 [470663]
    (add_prime p202 prime_nil) (by decide +kernel)

lemma p259 : Nat.Prime 128047211 :=
  certify 128047211 2 [556727]
    (add_prime p204 prime_nil) (by decide +kernel)

lemma p260 : Nat.Prime 129578087 :=
  certify 129578087 2 [5889913]
    (add_prime p231 prime_nil) (by decide +kernel)

lemma p261 : Nat.Prime 130143661 :=
  certify 130143661 2 [94307]
    (add_prime p172 prime_nil) (by decide +kernel)

lemma p262 : Nat.Prime 131523143 :=
  certify 131523143 2 [2121341]
    (add_prime p217 prime_nil) (by decide +kernel)

lemma p263 : Nat.Prime 136539941 :=
  certify 136539941 2 [62633]
    (add_prime p165 prime_nil) (by decide +kernel)

lemma p264 : Nat.Prime 139192519 :=
  certify 139192519 2 [593,71]
    (add_prime p38 (add_prime (by decide +kernel : Nat.Prime 71) prime_nil)) (by decide +kernel)

lemma p265 : Nat.Prime 164631479 :=
  certify 164631479 2 [6079,1231]
    (add_prime p116 (add_prime p68 prime_nil)) (by decide +kernel)

lemma p266 : Nat.Prime 170161963 :=
  certify 170161963 2 [29759]
    (add_prime p150 prime_nil) (by decide +kernel)

lemma p267 : Nat.Prime 178911463 :=
  certify 178911463 2 [5953,5009]
    (add_prime p114 (add_prime p109 prime_nil)) (by decide +kernel)

lemma p268 : Nat.Prime 195724141 :=
  certify 195724141 2 [2591,1259]
    (add_prime p91 (add_prime p69 prime_nil)) (by decide +kernel)

lemma p269 : Nat.Prime 257792851 :=
  certify 257792851 2 [81839]
    (add_prime p171 prime_nil) (by decide +kernel)

lemma p270 : Nat.Prime 288166157 :=
  certify 288166157 2 [2484191]
    (add_prime p220 prime_nil) (by decide +kernel)

lemma p271 : Nat.Prime 291249877 :=
  certify 291249877 2 [94439]
    (add_prime p173 prime_nil) (by decide +kernel)

lemma p272 : Nat.Prime 302560343 :=
  certify 302560343 2 [322559]
    (add_prime p196 prime_nil) (by decide +kernel)

lemma p273 : Nat.Prime 329262959 :=
  certify 329262959 2 [164631479]
    (add_prime p265 prime_nil) (by decide +kernel)

lemma p274 : Nat.Prime 356726543 :=
  certify 356726543 2 [2521,509]
    (add_prime p90 (add_prime p35 prime_nil)) (by decide +kernel)

lemma p275 : Nat.Prime 536047483 :=
  certify 536047483 2 [31271]
    (add_prime p152 prime_nil) (by decide +kernel)

lemma p276 : Nat.Prime 598683343 :=
  certify 598683343 2 [99780557]
    (add_prime p258 prime_nil) (by decide +kernel)

lemma p277 : Nat.Prime 765976307 :=
  certify 765976307 2 [68111]
    (add_prime p166 prime_nil) (by decide +kernel)

lemma p278 : Nat.Prime 858346399 :=
  certify 858346399 2 [12781,41]
    (add_prime p139 (add_prime (by decide +kernel : Nat.Prime 41) prime_nil)) (by decide +kernel)

lemma p279 : Nat.Prime 860805371 :=
  certify 860805371 2 [1279,107]
    (add_prime p70 (add_prime (by decide +kernel : Nat.Prime 107) prime_nil)) (by decide +kernel)

lemma p280 : Nat.Prime 924631129 :=
  certify 924631129 2 [442831]
    (add_prime p201 prime_nil) (by decide +kernel)

lemma p281 : Nat.Prime 1164999509 :=
  certify 1164999509 2 [291249877]
    (add_prime p271 prime_nil) (by decide +kernel)

lemma p282 : Nat.Prime 1291748567 :=
  certify 1291748567 2 [365107]
    (add_prime p198 prime_nil) (by decide +kernel)

lemma p283 : Nat.Prime 1695421529 :=
  certify 1695421529 2 [521,271]
    (add_prime p36 (add_prime p17 prime_nil)) (by decide +kernel)

lemma p284 : Nat.Prime 1738560253 :=
  certify 1738560253 2 [2903,349]
    (add_prime p94 (add_prime p22 prime_nil)) (by decide +kernel)

lemma p285 : Nat.Prime 1824722633 :=
  certify 1824722633 2 [161881]
    (add_prime p184 prime_nil) (by decide +kernel)

lemma p286 : Nat.Prime 2057859913 :=
  certify 2057859913 2 [1129,439]
    (add_prime p66 (add_prime p27 prime_nil)) (by decide +kernel)

lemma p287 : Nat.Prime 2167821641 :=
  certify 2167821641 2 [3187973]
    (add_prime p225 prime_nil) (by decide +kernel)

lemma p288 : Nat.Prime 2261609071 :=
  certify 2261609071 2 [44687,241]
    (add_prime p158 (add_prime p15 prime_nil)) (by decide +kernel)

lemma p289 : Nat.Prime 2604157009 :=
  certify 2604157009 2 [54253271]
    (add_prime p256 prime_nil) (by decide +kernel)

lemma p290 : Nat.Prime 3188877487 :=
  certify 3188877487 2 [104849]
    (add_prime p177 prime_nil) (by decide +kernel)

lemma p291 : Nat.Prime 3253001701 :=
  certify 3253001701 2 [8599,97]
    (add_prime p127 (add_prime (by decide +kernel : Nat.Prime 97) prime_nil)) (by decide +kernel)

lemma p292 : Nat.Prime 3256147429 :=
  certify 3256147429 2 [15961507]
    (add_prime p242 prime_nil) (by decide +kernel)

lemma p293 : Nat.Prime 3720014027 :=
  certify 3720014027 2 [8461,599]
    (add_prime p126 (add_prime p39 prime_nil)) (by decide +kernel)

lemma p294 : Nat.Prime 4335643283 :=
  certify 4335643283 2 [2167821641]
    (add_prime p287 prime_nil) (by decide +kernel)

lemma p295 : Nat.Prime 5198434931 :=
  certify 5198434931 2 [7867,23]
    (add_prime p125 (add_prime (by decide +kernel : Nat.Prime 23) prime_nil)) (by decide +kernel)

lemma p296 : Nat.Prime 6116676439 :=
  certify 6116676439 2 [17278747]
    (add_prime p245 prime_nil) (by decide +kernel)

lemma p297 : Nat.Prime 6455139373 :=
  certify 6455139373 2 [5433619]
    (add_prime p230 prime_nil) (by decide +kernel)

lemma p298 : Nat.Prime 9384364009 :=
  certify 9384364009 2 [12251,10639]
    (add_prime p137 (add_prime p133 prime_nil)) (by decide +kernel)

lemma p299 : Nat.Prime 11318172581 :=
  certify 11318172581 2 [2357,73]
    (add_prime p87 (add_prime (by decide +kernel : Nat.Prime 73) prime_nil)) (by decide +kernel)

lemma p300 : Nat.Prime 11450333633 :=
  certify 11450333633 2 [178911463]
    (add_prime p267 prime_nil) (by decide +kernel)

lemma p301 : Nat.Prime 12049745749 :=
  certify 12049745749 2 [27139067]
    (add_prime p250 prime_nil) (by decide +kernel)

lemma p302 : Nat.Prime 16229330231 :=
  certify 16229330231 2 [98893,16411]
    (add_prime p174 (add_prime p143 prime_nil)) (by decide +kernel)

lemma p303 : Nat.Prime 28050274487 :=
  certify 28050274487 2 [1847,107]
    (add_prime p79 (add_prime (by decide +kernel : Nat.Prime 107) prime_nil)) (by decide +kernel)

lemma p304 : Nat.Prime 29550677899 :=
  certify 29550677899 2 [15887,661]
    (add_prime p142 (add_prime p44 prime_nil)) (by decide +kernel)

lemma p305 : Nat.Prime 32552083549 :=
  certify 32552083549 2 [40387,439]
    (add_prime p156 (add_prime p27 prime_nil)) (by decide +kernel)

lemma p306 : Nat.Prime 34372716527 :=
  certify 34372716527 2 [170161963]
    (add_prime p266 prime_nil) (by decide +kernel)

lemma p307 : Nat.Prime 42569197003 :=
  certify 42569197003 2 [77951,3371]
    (add_prime p168 (add_prime p99 prime_nil)) (by decide +kernel)

lemma p308 : Nat.Prime 69778501811 :=
  certify 69778501811 2 [113437,449]
    (add_prime p179 (add_prime p29 prime_nil)) (by decide +kernel)

lemma p309 : Nat.Prime 103282229969 :=
  certify 103282229969 2 [6455139373]
    (add_prime p297 prime_nil) (by decide +kernel)

lemma p310 : Nat.Prime 107577412903 :=
  certify 107577412903 2 [21737,2477]
    (add_prime p144 (add_prime p89 prime_nil)) (by decide +kernel)

lemma p311 : Nat.Prime 108732603559 :=
  certify 108732603559 2 [409993]
    (add_prime p199 prime_nil) (by decide +kernel)

lemma p312 : Nat.Prime 130208334197 :=
  certify 130208334197 2 [32552083549]
    (add_prime p305 prime_nil) (by decide +kernel)

lemma p313 : Nat.Prime 166493973857 :=
  certify 166493973857 2 [7129,6133]
    (add_prime p123 (add_prime p117 prime_nil)) (by decide +kernel)

lemma p314 : Nat.Prime 167125759331 :=
  certify 167125759331 2 [19056529]
    (add_prime p246 prime_nil) (by decide +kernel)

lemma p315 : Nat.Prime 277885888697 :=
  certify 277885888697 2 [92137231]
    (add_prime p257 prime_nil) (by decide +kernel)

lemma p316 : Nat.Prime 407031011537 :=
  certify 407031011537 2 [4153,59,47]
    (add_prime p103 (add_prime (by decide +kernel : Nat.Prime 59) (add_prime (by decide +kernel : Nat.Prime 47) prime_nil))) (by decide +kernel)

lemma p317 : Nat.Prime 534326904931 :=
  certify 534326904931 2 [195724141]
    (add_prime p268 prime_nil) (by decide +kernel)

lemma p318 : Nat.Prime 651041277769 :=
  certify 651041277769 2 [1291748567]
    (add_prime p282 prime_nil) (by decide +kernel)

lemma p319 : Nat.Prime 651042064201 :=
  certify 651042064201 2 [5191723]
    (add_prime p227 prime_nil) (by decide +kernel)

lemma p320 : Nat.Prime 662820135671 :=
  certify 662820135671 2 [860805371]
    (add_prime p279 prime_nil) (by decide +kernel)

lemma p321 : Nat.Prime 835590745411 :=
  certify 835590745411 2 [11867501]
    (add_prime p237 prime_nil) (by decide +kernel)

lemma p322 : Nat.Prime 942683567383 :=
  certify 942683567383 2 [128047211]
    (add_prime p259 prime_nil) (by decide +kernel)

lemma p323 : Nat.Prime 1040252882437 :=
  certify 1040252882437 2 [129578087]
    (add_prime p260 prime_nil) (by decide +kernel)

lemma p324 : Nat.Prime 1291727874781 :=
  certify 1291727874781 2 [56737,317]
    (add_prime p161 (add_prime p20 prime_nil)) (by decide +kernel)

lemma p325 : Nat.Prime 1536635250749 :=
  certify 1536635250749 2 [29550677899]
    (add_prime p304 prime_nil) (by decide +kernel)

lemma p326 : Nat.Prime 1627604667841 :=
  certify 1627604667841 2 [1695421529]
    (add_prime p283 prime_nil) (by decide +kernel)

lemma p327 : Nat.Prime 1627621445057 :=
  certify 1627621445057 2 [190369,1297]
    (add_prime p189 (add_prime p71 prime_nil)) (by decide +kernel)

lemma p328 : Nat.Prime 1851318116143 :=
  certify 1851318116143 2 [28050274487]
    (add_prime p303 prime_nil) (by decide +kernel)

lemma p329 : Nat.Prime 1908748899949 :=
  certify 1908748899949 2 [38767343]
    (add_prime p254 prime_nil) (by decide +kernel)

lemma p330 : Nat.Prime 2336570399699 :=
  certify 2336570399699 2 [6116676439]
    (add_prime p296 prime_nil) (by decide +kernel)

lemma p331 : Nat.Prime 2426257312847 :=
  certify 2426257312847 2 [13042571]
    (add_prime p239 prime_nil) (by decide +kernel)

lemma p332 : Nat.Prime 3978259276633 :=
  certify 3978259276633 2 [257792851]
    (add_prime p269 prime_nil) (by decide +kernel)

lemma p333 : Nat.Prime 5104119867361 :=
  certify 5104119867361 2 [25257917]
    (add_prime p248 prime_nil) (by decide +kernel)

lemma p334 : Nat.Prime 5718066227597 :=
  certify 5718066227597 2 [30228089]
    (add_prime p251 prime_nil) (by decide +kernel)

lemma p335 : Nat.Prime 7388951453999 :=
  certify 7388951453999 2 [16801243]
    (add_prime p243 prime_nil) (by decide +kernel)

lemma p336 : Nat.Prime 7832732248553 :=
  certify 7832732248553 2 [42569197003]
    (add_prime p307 prime_nil) (by decide +kernel)

lemma p337 : Nat.Prime 16217409847339 :=
  certify 16217409847339 2 [9337,1567]
    (add_prime p131 (add_prime p77 prime_nil)) (by decide +kernel)

lemma p338 : Nat.Prime 16844049872401 :=
  certify 16844049872401 2 [24669083]
    (add_prime p247 prime_nil) (by decide +kernel)

lemma p339 : Nat.Prime 27700234214753 :=
  certify 27700234214753 2 [329262959]
    (add_prime p273 prime_nil) (by decide +kernel)

lemma p340 : Nat.Prime 28448140247687 :=
  certify 28448140247687 2 [74377,26947]
    (add_prime p167 (add_prime p148 prime_nil)) (by decide +kernel)

lemma p341 : Nat.Prime 34690771378931 :=
  certify 34690771378931 2 [79901,9311]
    (add_prime p169 (add_prime p130 prime_nil)) (by decide +kernel)

lemma p342 : Nat.Prime 37767340009813 :=
  certify 37767340009813 2 [598683343]
    (add_prime p276 prime_nil) (by decide +kernel)

lemma p343 : Nat.Prime 38797536488707 :=
  certify 38797536488707 2 [5204779,138041]
    (add_prime p228 (add_prime p181 prime_nil)) (by decide +kernel)

lemma p344 : Nat.Prime 42385500683783 :=
  certify 42385500683783 2 [107577412903]
    (add_prime p310 prime_nil) (by decide +kernel)

lemma p345 : Nat.Prime 44262578317561 :=
  certify 44262578317561 2 [798451,9829]
    (add_prime p205 (add_prime p132 prime_nil)) (by decide +kernel)

lemma p346 : Nat.Prime 47455465903523 :=
  certify 47455465903523 2 [2242957,4729]
    (add_prime p218 (add_prime p107 prime_nil)) (by decide +kernel)

lemma p347 : Nat.Prime 50846127316493 :=
  certify 50846127316493 2 [219389,601]
    (add_prime p191 (add_prime p40 prime_nil)) (by decide +kernel)

lemma p348 : Nat.Prime 57066215044001 :=
  certify 57066215044001 2 [2934901,4861]
    (add_prime p223 (add_prime p108 prime_nil)) (by decide +kernel)

lemma p349 : Nat.Prime 59419482239927 :=
  certify 59419482239927 2 [1291727874781]
    (add_prime p324 prime_nil) (by decide +kernel)

lemma p350 : Nat.Prime 71435831774513 :=
  certify 71435831774513 2 [536047483]
    (add_prime p275 prime_nil) (by decide +kernel)

lemma p351 : Nat.Prime 91301491292597 :=
  certify 91301491292597 2 [103282229969]
    (add_prime p309 prime_nil) (by decide +kernel)

lemma p352 : Nat.Prime 115161133895321 :=
  certify 115161133895321 2 [2261609071]
    (add_prime p288 prime_nil) (by decide +kernel)

lemma p353 : Nat.Prime 126434765579513 :=
  certify 126434765579513 2 [3797,3083]
    (add_prime p101 (add_prime p97 prime_nil)) (by decide +kernel)

lemma p354 : Nat.Prime 209782407059821 :=
  certify 209782407059821 2 [166493973857]
    (add_prime p313 prime_nil) (by decide +kernel)

lemma p355 : Nat.Prime 254608593704513 :=
  certify 254608593704513 2 [3978259276633]
    (add_prime p332 prime_nil) (by decide +kernel)

lemma p356 : Nat.Prime 303694480966291 :=
  certify 303694480966291 2 [12855103,971]
    (add_prime p238 (add_prime p58 prime_nil)) (by decide +kernel)

lemma p357 : Nat.Prime 345926659326823 :=
  certify 345926659326823 2 [1082317,281849]
    (add_prime p208 (add_prime p195 prime_nil)) (by decide +kernel)

lemma p358 : Nat.Prime 406901708507449 :=
  certify 406901708507449 2 [1164999509]
    (add_prime p281 prime_nil) (by decide +kernel)

lemma p359 : Nat.Prime 443265372659587 :=
  certify 443265372659587 2 [2946929,11257]
    (add_prime p224 (add_prime p136 prime_nil)) (by decide +kernel)

lemma p360 : Nat.Prime 606490070732471 :=
  certify 606490070732471 2 [16229330231]
    (add_prime p302 prime_nil) (by decide +kernel)

lemma p361 : Nat.Prime 733079237576207 :=
  certify 733079237576207 2 [4335643283]
    (add_prime p294 prime_nil) (by decide +kernel)

lemma p362 : Nat.Prime 1076137567948279 :=
  certify 1076137567948279 2 [47210707]
    (add_prime p255 prime_nil) (by decide +kernel)

lemma p363 : Nat.Prime 1627604158779233 :=
  certify 1627604158779233 2 [136539941]
    (add_prime p263 prime_nil) (by decide +kernel)

lemma p364 : Nat.Prime 1711986451320031 :=
  certify 1711986451320031 2 [57066215044001]
    (add_prime p348 prime_nil) (by decide +kernel)

lemma p365 : Nat.Prime 2034507468795421 :=
  certify 2034507468795421 2 [17172413,12577]
    (add_prime p244 (add_prime p138 prime_nil)) (by decide +kernel)

lemma p366 : Nat.Prime 2170155464776979 :=
  certify 2170155464776979 2 [2045557,6473]
    (add_prime p215 (add_prime p118 prime_nil)) (by decide +kernel)

lemma p367 : Nat.Prime 3318269060237689 :=
  certify 3318269060237689 2 [31602353,1458343]
    (add_prime p252 (add_prime p210 prime_nil)) (by decide +kernel)

lemma p368 : Nat.Prime 4069010143983353 :=
  certify 4069010143983353 2 [1536635250749]
    (add_prime p325 prime_nil) (by decide +kernel)

lemma p369 : Nat.Prime 8138020886170853 :=
  certify 8138020886170853 2 [2255749,138821]
    (add_prime p219 (add_prime p182 prime_nil)) (by decide +kernel)

lemma p370 : Nat.Prime 8741556389547727 :=
  certify 8741556389547727 2 [1824722633]
    (add_prime p285 prime_nil) (by decide +kernel)

lemma p371 : Nat.Prime 9366508272311371 :=
  certify 9366508272311371 2 [34690771378931]
    (add_prime p341 prime_nil) (by decide +kernel)

lemma p372 : Nat.Prime 10172520164107921 :=
  certify 10172520164107921 2 [42385500683783]
    (add_prime p344 prime_nil) (by decide +kernel)

lemma p373 : Nat.Prime 19443035949996661 :=
  certify 19443035949996661 2 [11318172581]
    (add_prime p299 prime_nil) (by decide +kernel)

lemma p374 : Nat.Prime 20345051122569949 :=
  certify 20345051122569949 2 [3188877487]
    (add_prime p290 prime_nil) (by decide +kernel)

lemma p375 : Nat.Prime 25431335668922569 :=
  certify 25431335668922569 2 [14694703,751]
    (add_prime p241 (add_prime p49 prime_nil)) (by decide +kernel)

lemma p376 : Nat.Prime 29007952149302437 :=
  certify 29007952149302437 2 [277885888697]
    (add_prime p315 prime_nil) (by decide +kernel)

lemma p377 : Nat.Prime 46747553320169771 :=
  certify 46747553320169771 2 [33764153,4289]
    (add_prime p253 (add_prime p105 prime_nil)) (by decide +kernel)

lemma p378 : Nat.Prime 50862596525572309 :=
  certify 50862596525572309 2 [858346399]
    (add_prime p278 prime_nil) (by decide +kernel)

lemma p379 : Nat.Prime 53951774380478971 :=
  certify 53951774380478971 2 [857741,2971]
    (add_prime p206 (add_prime p95 prime_nil)) (by decide +kernel)

lemma p380 : Nat.Prime 65985303369463883 :=
  certify 65985303369463883 2 [169181,59723]
    (add_prime p186 (add_prime p163 prime_nil)) (by decide +kernel)

lemma p381 : Nat.Prime 118371212121212189 :=
  certify 118371212121212189 2 [5198434931]
    (add_prime p295 prime_nil) (by decide +kernel)

lemma p382 : Nat.Prime 125117594684101457 :=
  certify 125117594684101457 2 [302560343,25845587]
    (add_prime p272 (add_prime p249 prime_nil)) (by decide +kernel)

lemma p383 : Nat.Prime 127156403466705901 :=
  certify 127156403466705901 2 [3720014027]
    (add_prime p293 prime_nil) (by decide +kernel)

lemma p384 : Nat.Prime 157572035703713801 :=
  certify 157572035703713801 2 [356726543,169891]
    (add_prime p274 (add_prime p187 prime_nil)) (by decide +kernel)

lemma p385 : Nat.Prime 271343625552567209 :=
  certify 271343625552567209 2 [1488653,33809]
    (add_prime p212 (add_prime p154 prime_nil)) (by decide +kernel)

lemma p386 : Nat.Prime 280485319921018627 :=
  certify 280485319921018627 2 [46747553320169771]
    (add_prime p377 prime_nil) (by decide +kernel)

lemma p387 : Nat.Prime 317894834030291957 :=
  certify 317894834030291957 2 [11450333633]
    (add_prime p300 prime_nil) (by decide +kernel)

lemma p388 : Nat.Prime 323710646282873827 :=
  certify 323710646282873827 2 [53951774380478971]
    (add_prime p379 prime_nil) (by decide +kernel)

lemma p389 : Nat.Prime 402761405482508621 :=
  certify 402761405482508621 2 [27700234214753]
    (add_prime p339 prime_nil) (by decide +kernel)

lemma p390 : Nat.Prime 519092429853357623 :=
  certify 519092429853357623 2 [1040252882437]
    (add_prime p323 prime_nil) (by decide +kernel)

lemma p391 : Nat.Prime 697120794122752871 :=
  certify 697120794122752871 2 [47455465903523]
    (add_prime p346 prime_nil) (by decide +kernel)

lemma p392 : Nat.Prime 933062538894289103 :=
  certify 933062538894289103 2 [942683567383]
    (add_prime p322 prime_nil) (by decide +kernel)

lemma p393 : Nat.Prime 1017252602584075217 :=
  certify 1017252602584075217 2 [7832732248553]
    (add_prime p336 prime_nil) (by decide +kernel)

lemma p394 : Nat.Prime 1038184859706715247 :=
  certify 1038184859706715247 2 [519092429853357623]
    (add_prime p390 prime_nil) (by decide +kernel)

lemma p395 : Nat.Prime 3703221008468126669 :=
  certify 3703221008468126669 2 [534326904931]
    (add_prime p317 prime_nil) (by decide +kernel)

lemma p396 : Nat.Prime 4903306158548416517 :=
  certify 4903306158548416517 2 [13784503,194863]
    (add_prime p240 (add_prime p190 prime_nil)) (by decide +kernel)

lemma p397 : Nat.Prime 5208333333333336317 :=
  certify 5208333333333336317 2 [118371212121212189]
    (add_prime p381 prime_nil) (by decide +kernel)

lemma p398 : Nat.Prime 5786330320522592573 :=
  certify 5786330320522592573 2 [167125759331]
    (add_prime p314 prime_nil) (by decide +kernel)

lemma p399 : Nat.Prime 7947617141361920749 :=
  certify 7947617141361920749 2 [6833443,1883087]
    (add_prime p233 (add_prime p213 prime_nil)) (by decide +kernel)

lemma p400 : Nat.Prime 15894483363128943289 :=
  certify 15894483363128943289 2 [6176207,543679]
    (add_prime p232 (add_prime p203 prime_nil)) (by decide +kernel)

lemma p401 : Nat.Prime 37949755367557340969 :=
  certify 37949755367557340969 2 [1851318116143]
    (add_prime p328 prime_nil) (by decide +kernel)

lemma p402 : Nat.Prime 63578298994773935041 :=
  certify 63578298994773935041 2 [38797536488707]
    (add_prime p343 prime_nil) (by decide +kernel)

lemma p403 : Nat.Prime 99277762348044354593 :=
  certify 99277762348044354593 2 [924631129,311]
    (add_prime p280 (add_prime p18 prime_nil)) (by decide +kernel)

lemma p404 : Nat.Prime 112974454284916644853 :=
  certify 112974454284916644853 2 [115161133895321]
    (add_prime p352 prime_nil) (by decide +kernel)

lemma p405 : Nat.Prime 189831192151911096779 :=
  certify 189831192151911096779 2 [7388951453999]
    (add_prime p335 prime_nil) (by decide +kernel)

lemma p406 : Nat.Prime 202910810432096824451 :=
  certify 202910810432096824451 2 [131523143,9313471]
    (add_prime p262 (add_prime p235 prime_nil)) (by decide +kernel)

lemma p407 : Nat.Prime 248175002707700022077 :=
  certify 248175002707700022077 2 [697120794122752871]
    (add_prime p391 prime_nil) (by decide +kernel)

lemma p408 : Nat.Prime 416615783077626665257 :=
  certify 416615783077626665257 2 [5786330320522592573]
    (add_prime p398 prime_nil) (by decide +kernel)

lemma p409 : Nat.Prime 497361589259733800101 :=
  certify 497361589259733800101 2 [9366508272311371]
    (add_prime p371 prime_nil) (by decide +kernel)

lemma p410 : Nat.Prime 794728083751588038781 :=
  certify 794728083751588038781 2 [183119,61637,54413]
    (add_prime p188 (add_prime p164 (add_prime p159 prime_nil))) (by decide +kernel)

lemma p411 : Nat.Prime 1238569170529286416433 :=
  certify 1238569170529286416433 2 [606490070732471]
    (add_prime p360 prime_nil) (by decide +kernel)

lemma p412 : Nat.Prime 1596026695252197647221 :=
  certify 1596026695252197647221 2 [1908748899949]
    (add_prime p329 prime_nil) (by decide +kernel)

lemma p413 : Nat.Prime 2644755291603797754307 :=
  certify 2644755291603797754307 2 [345926659326823]
    (add_prime p357 prime_nil) (by decide +kernel)

lemma p414 : Nat.Prime 15264641481645766194989 :=
  certify 15264641481645766194989 2 [2057859913,5209]
    (add_prime p286 (add_prime p110 prime_nil)) (by decide +kernel)

lemma p415 : Nat.Prime 31662799513899626559533 :=
  certify 31662799513899626559533 2 [416615783077626665257]
    (add_prime p408 prime_nil) (by decide +kernel)

lemma p416 : Nat.Prime 39736428128417245325873 :=
  certify 39736428128417245325873 2 [139192519,8886859]
    (add_prime p264 (add_prime p234 prime_nil)) (by decide +kernel)

lemma p417 : Nat.Prime 41392097054438185982489 :=
  certify 41392097054438185982489 2 [69778501811,25189]
    (add_prime p308 (add_prime p147 prime_nil)) (by decide +kernel)

lemma p418 : Nat.Prime 124200819135883014806357 :=
  certify 124200819135883014806357 2 [28448140247687]
    (add_prime p340 prime_nil) (by decide +kernel)

lemma p419 : Nat.Prime 496705164653258231789869 :=
  certify 496705164653258231789869 2 [41392097054438185982489]
    (add_prime p417 prime_nil) (by decide +kernel)

lemma p420 : Nat.Prime 503290422150883214023559 :=
  certify 503290422150883214023559 2 [323710646282873827]
    (add_prime p388 prime_nil) (by decide +kernel)

lemma p421 : Nat.Prime 5093261414067593208518383 :=
  certify 5093261414067593208518383 2 [8741556389547727]
    (add_prime p370 prime_nil) (by decide +kernel)

lemma p422 : Nat.Prime 6357828776039706884401729 :=
  certify 6357828776039706884401729 2 [37767340009813]
    (add_prime p342 prime_nil) (by decide +kernel)

lemma p423 : Nat.Prime 7818007817584306609746337 :=
  certify 7818007817584306609746337 2 [189831192151911096779]
    (add_prime p405 prime_nil) (by decide +kernel)

lemma p424 : Nat.Prime 12417640357316125711504741 :=
  certify 12417640357316125711504741 2 [44262578317561]
    (add_prime p345 prime_nil) (by decide +kernel)

lemma p425 : Nat.Prime 19868214914269192662944117 :=
  certify 19868214914269192662944117 2 [202910810432096824451]
    (add_prime p406 prime_nil) (by decide +kernel)

lemma p426 : Nat.Prime 38856017667371874186970447 :=
  certify 38856017667371874186970447 2 [209782407059821]
    (add_prime p354 prime_nil) (by decide +kernel)

lemma p427 : Nat.Prime 63578287760419104930912833 :=
  certify 63578287760419104930912833 2 [37949755367557340969]
    (add_prime p401 prime_nil) (by decide +kernel)

lemma p428 : Nat.Prime 65104166666666666666539913 :=
  certify 65104166666666666666539913 2 [125117594684101457]
    (add_prime p382 prime_nil) (by decide +kernel)

lemma p429 : Nat.Prime 194192784914232072087758477 :=
  certify 194192784914232072087758477 2 [16217409847339]
    (add_prime p337 prime_nil) (by decide +kernel)

lemma p430 : Nat.Prime 310440695338253889725241053 :=
  certify 310440695338253889725241053 2 [112974454284916644853]
    (add_prime p404 prime_nil) (by decide +kernel)

lemma p431 : Nat.Prime 692217534488160399893958919 :=
  certify 692217534488160399893958919 2 [19443035949996661]
    (add_prime p373 prime_nil) (by decide +kernel)

lemma p432 : Nat.Prime 7947285970051851554689749437 :=
  certify 7947285970051851554689749437 2 [91301491292597]
    (add_prime p351 prime_nil) (by decide +kernel)

lemma p433 : Nat.Prime 9829842760288194663913257983 :=
  certify 9829842760288194663913257983 2 [31662799513899626559533]
    (add_prime p415 prime_nil) (by decide +kernel)

lemma p434 : Nat.Prime 10491124770190406030482020691 :=
  certify 10491124770190406030482020691 2 [38856017667371874186970447]
    (add_prime p426 prime_nil) (by decide +kernel)

lemma p435 : Nat.Prime 12715657552083334260790833677 :=
  certify 12715657552083334260790833677 2 [2170155464776979]
    (add_prime p366 prime_nil) (by decide +kernel)

lemma p436 : Nat.Prime 14370266083653173334494127299 :=
  certify 14370266083653173334494127299 2 [194192784914232072087758477]
    (add_prime p429 prime_nil) (by decide +kernel)

lemma p437 : Nat.Prime 19868214925128354516917685109 :=
  certify 19868214925128354516917685109 2 [1596026695252197647221]
    (add_prime p412 prime_nil) (by decide +kernel)

lemma p438 : Nat.Prime 24835268658540919569452778529 :=
  certify 24835268658540919569452778529 2 [933062538894289103]
    (add_prime p392 prime_nil) (by decide +kernel)

lemma p439 : Nat.Prime 31044086100370902674379479837 :=
  certify 31044086100370902674379479837 2 [71435831774513,5718066227597]
    (add_prime p350 (add_prime p334 prime_nil)) (by decide +kernel)

lemma p440 : Nat.Prime 32552083333333333333338466733 :=
  certify 32552083333333333333338466733 2 [835590745411,1738560253]
    (add_prime p321 (add_prime p284 prime_nil)) (by decide +kernel)

lemma p441 : Nat.Prime 124116461566742857534308993689 :=
  certify 124116461566742857534308993689 2 [16844049872401,12049745749]
    (add_prime p338 (add_prime p301 prime_nil)) (by decide +kernel)

lemma p442 : Nat.Prime 203450520833333333333446311773 :=
  certify 203450520833333333333446311773 2 [3318269060237689]
    (add_prime p367 prime_nil) (by decide +kernel)

lemma p443 : Nat.Prime 310440858189866552182526653981 :=
  certify 310440858189866552182526653981 2 [2336570399699,9384364009]
    (add_prime p330 (add_prime p298 prime_nil)) (by decide +kernel)

lemma p444 : Nat.Prime 317891438802083371912933630789 :=
  certify 317891438802083371912933630789 2 [3703221008468126669]
    (add_prime p395 prime_nil) (by decide +kernel)

lemma p445 : Nat.Prime 1021688641549046462308032361783 :=
  certify 1021688641549046462308032361783 2 [157572035703713801]
    (add_prime p384 prime_nil) (by decide +kernel)

lemma p446 : Nat.Prime 4624373650655652698267129406613 :=
  certify 4624373650655652698267129406613 2 [65985303369463883]
    (add_prime p380 prime_nil) (by decide +kernel)

lemma p447 : Nat.Prime 7931829309329875427918480428253 :=
  certify 7931829309329875427918480428253 2 [15264641481645766194989]
    (add_prime p414 prime_nil) (by decide +kernel)

lemma p448 : Nat.Prime 292202951483027288220097255469939 :=
  certify 292202951483027288220097255469939 2 [1021688641549046462308032361783]
    (add_prime p445 prime_nil) (by decide +kernel)

lemma p449 : Nat.Prime 397364298502604171700222936381617 :=
  certify 397364298502604171700222936381617 2 [271343625552567209]
    (add_prime p385 prime_nil) (by decide +kernel)

lemma p450 : Nat.Prime 1519828866588106862699096650432753 :=
  certify 1519828866588106862699096650432753 2 [1076137567948279,288166157]
    (add_prime p362 (add_prime p270 prime_nil)) (by decide +kernel)

lemma p451 : Nat.Prime 1552204291024835617560999574792337 :=
  certify 1552204291024835617560999574792337 2 [2644755291603797754307]
    (add_prime p413 prime_nil) (by decide +kernel)

lemma p452 : Nat.Prime 2604166666666666666666666666648817 :=
  certify 2604166666666666666666666666648817 2 [692217534488160399893958919]
    (add_prime p431 prime_nil) (by decide +kernel)

lemma p453 : Nat.Prime 248352686564127602836061305632237601 :=
  certify 248352686564127602836061305632237601 2 [14370266083653173334494127299]
    (add_prime p436 prime_nil) (by decide +kernel)

lemma p454 : Nat.Prime 41122172462755272662271965856256265851 :=
  certify 41122172462755272662271965856256265851 2 [7931829309329875427918480428253]
    (add_prime p447 prime_nil) (by decide +kernel)

lemma p455 : Nat.Prime 315926594087277431181323933191934420711 :=
  certify 315926594087277431181323933191934420711 2 [402761405482508621,10427077]
    (add_prime p389 (add_prime p236 prime_nil)) (by decide +kernel)

lemma p456 : Nat.Prime 496705373128255208333413088712508501613 :=
  certify 496705373128255208333413088712508501613 2 [5093261414067593208518383]
    (add_prime p421 prime_nil) (by decide +kernel)

lemma p457 : Nat.Prime 9540344011359223257647096078651453677433 :=
  certify 9540344011359223257647096078651453677433 2 [41122172462755272662271965856256265851]
    (add_prime p454 prime_nil) (by decide +kernel)

lemma p458 : Nat.Prime 35073543529009527394166807257956328407167 :=
  certify 35073543529009527394166807257956328407167 2 [9829842760288194663913257983]
    (add_prime p433 prime_nil) (by decide +kernel)

lemma p459 : Nat.Prime 993410746256510416666666855555968192727369 :=
  certify 993410746256510416666666855555968192727369 2 [280485319921018627,34372716527]
    (add_prime p386 (add_prime p306 prime_nil)) (by decide +kernel)

lemma p460 : Nat.Prime 6208817164103190104166678365471320472972089 :=
  certify 6208817164103190104166678365471320472972089 2 [503290422150883214023559]
    (add_prime p420 prime_nil) (by decide +kernel)

lemma p461 : Nat.Prime 124176343282063802083333325527385023554341029 :=
  certify 124176343282063802083333325527385023554341029 2 [10491124770190406030482020691]
    (add_prime p434 prime_nil) (by decide +kernel)

lemma p462 : Nat.Prime 397364298502604166666666666667196623309011121 :=
  certify 397364298502604166666666666667196623309011121 2 [1519828866588106862699096650432753]
    (add_prime p450 prime_nil) (by decide +kernel)

lemma p463 : Nat.Prime 406901041666666666666666666666666666528201081 :=
  certify 406901041666666666666666666666666666528201081 2 [292202951483027288220097255469939]
    (add_prime p448 prime_nil) (by decide +kernel)

lemma p464 : Nat.Prime 15894571940104166666666666666666648458435620953 :=
  certify 15894571940104166666666666666666648458435620953 2 [7818007817584306609746337]
    (add_prime p423 prime_nil) (by decide +kernel)

lemma p465 : Nat.Prime 1271565755208333333333333333333333333354977414149 :=
  certify 1271565755208333333333333333333333333354977414149 2 [4903306158548416517,443265372659587]
    (add_prime p396 (add_prime p359 prime_nil)) (by decide +kernel)

lemma p466 : Nat.Prime 5086263020833333333333333333333333333419909656597 :=
  certify 5086263020833333333333333333333333333419909656597 2 [1271565755208333333333333333333333333354977414149]
    (add_prime p465 prime_nil) (by decide +kernel)

lemma p467 : Nat.Prime 198682149251302083333333333333333349493915427167093 :=
  certify 198682149251302083333333333333333349493915427167093 2 [733079237576207,662820135671]
    (add_prime p361 (add_prime p320 prime_nil)) (by decide +kernel)

lemma p468 : Nat.Prime 497931096412370000723304775225037841308315592284261 :=
  certify 497931096412370000723304775225037841308315592284261 2 [9540344011359223257647096078651453677433]
    (add_prime p457 prime_nil) (by decide +kernel)

lemma p469 : Nat.Prime 6208817164103190104166666666666666752152447615311178553 :=
  certify 6208817164103190104166666666666666752152447615311178553 2 [315926594087277431181323933191934420711]
    (add_prime p455 prime_nil) (by decide +kernel)

lemma p470 : Nat.Prime 325520833333333333333333333333333333333333333333332175277 :=
  certify 325520833333333333333333333333333333333333333333332175277 2 [124116461566742857534308993689]
    (add_prime p441 prime_nil) (by decide +kernel)

lemma p471 : Nat.Prime 410311717872734510207946498912665314489734096765154515090467 :=
  certify 410311717872734510207946498912665314489734096765154515090467 2 [35073543529009527394166807257956328407167]
    (add_prime p458 prime_nil) (by decide +kernel)

lemma p472 : Nat.Prime 992133733816272045682814634370824730436177045978143617488749207 :=
  certify 992133733816272045682814634370824730436177045978143617488749207 2 [410311717872734510207946498912665314489734096765154515090467]
    (add_prime p471 prime_nil) (by decide +kernel)

lemma p473 : Nat.Prime 18888389571705252867331636917118389576888865963178336095888037882823773 :=
  certify 18888389571705252867331636917118389576888865963178336095888037882823773 2 [497931096412370000723304775225037841308315592284261]
    (add_prime p468 prime_nil) (by decide +kernel)

lemma p474 : Nat.Prime 99341074625651041666666666666666666666666666666666666639383186078943561 :=
  certify 99341074625651041666666666666666666666666666666666666639383186078943561 2 [4624373650655652698267129406613,29007952149302437]
    (add_prime p446 (add_prime p376 prime_nil)) (by decide +kernel)

lemma p475 : Nat.Prime 9557525123282857950869808280061905125905766177368238064519347168708829139 :=
  certify 9557525123282857950869808280061905125905766177368238064519347168708829139 2 [18888389571705252867331636917118389576888865963178336095888037882823773]
    (add_prime p473 prime_nil) (by decide +kernel)

lemma p476 : Nat.Prime 62088171641031901041666666666666666666666666666666666666666666666641471983173053868857 :=
  certify 62088171641031901041666666666666666666666666666666666666666666666641471983173053868857 2 [992133733816272045682814634370824730436177045978143617488749207]
    (add_prime p472 prime_nil) (by decide +kernel)

lemma p477 : Nat.Prime 81380208333333333333333333333333333333333333333333333333333333333333333333333333333319061989 :=
  certify 81380208333333333333333333333333333333333333333333333333333333333333333333333333333319061989 2 [9557525123282857950869808280061905125905766177368238064519347168708829139]
    (add_prime p475 prime_nil) (by decide +kernel)

end ThreeCheck

/-!
# A size bound for a point of prime order from its first coordinate
-/

namespace ThreeCheck
open WeierstrassCurve Affine


theorem point_bound {p q : ℕ} [Fact p.Prime] (qr : q.Prime)
    {W : Affine (ZMod p)} (P : W.Point) (pn : P≠0) (zero : q • P=0) :
    q ≤ 2*p+2 := by
  by_contra! large
  let _ : Fact q.Prime := ⟨qr⟩
  have order : addOrderOf P=q := addOrderOf_eq_prime zero pn
  have away (n : ℕ) (lo : 0 < n) (hi : n < q) : n • P ≠ 0 := by
    intro bad
    have div := addOrderOf_dvd_iff_nsmul_eq_zero.mpr bad
    rw [order] at div
    exact hi.not_ge (Nat.le_of_dvd lo div)
  have pick (i : Fin (p+1)) : ∃ x : ZMod p, ((i.val+1) • P).xRep = ![x,1] := by
    have ne := away (i.val+1) (by omega) (by omega)
    generalize he : (i.val+1) • P = T at ne ⊢
    cases T with
    | zero => exact (ne rfl).elim
    | some x y h => exact ⟨x,Point.xRep_some h⟩
  choose f hf using pick
  have inj : Function.Injective f := by
    intro i j e
    have eq := hf i
    rw [e,← hf j] at eq
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep eq with he|he
    · have r := nsmul_eq_nsmul_iff_modEq.mp he
      rw [order,Nat.ModEq,Nat.mod_eq_of_lt (by omega : i.val+1 < q),
        Nat.mod_eq_of_lt (by omega : j.val+1 < q)] at r
      exact Fin.ext (by omega)
    have z := away (i.val+1+(j.val+1)) (by omega) (by omega)
    exact (z (by rw [add_smul,he,neg_add_cancel])).elim
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,ZMod.card] at bound
  omega

end ThreeCheck

/-!
# Coordinate identities for checking affine addition in a prime field
-/

namespace ThreeCheck
open WeierstrassCurve Affine


variable {F : Type} [Field F] {a b : F}

def cubic (a b : F) : Affine F := ⟨0,0,0,a,b⟩

def Represents {W : Affine F} (P : W.Point) (X Y Z : F) : Prop :=
  ∃ x y : F, ∃ h : W.Nonsingular x y, X=x*Z ∧ Y=y*Z ∧ P=Point.some x y h

lemma neg_formula (x y : F) : (cubic a b).negY x y = -y := by
  simp [cubic,negY]

lemma start_point (x y : F) (regular : 2*y ≠ 0) :
    (cubic a (y^2-x^3-a*x)).Nonsingular x y := by
  rw [nonsingular_iff]
  refine ⟨?_,.inr ?_⟩
  · rw [equation_iff]
    simp only [cubic]
    ring
  simp only [cubic]
  intro eq
  apply regular
  linear_combination eq

variable [DecidableEq F]

lemma affine_step {u v x y : F} (h₁ : (cubic a b).Nonsingular u v)
    (h₂ : (cubic a b).Nonsingular x y)
    (good : ¬(u=x ∧ v=(cubic a b).negY x y))
    (Z H L : F) (line : (cubic a b).slope u x v y * H=L) :
    let T := L*L*Z-H*H*(u*Z+x*Z)
    Represents (Point.some u v h₁+Point.some x y h₂)
      (T*H) (L*(u*Z)*H*H - (L*T+v*Z*H*H*H)) (Z*H*H*H) := by
  intro T
  rw [Point.add_some good]
  refine ⟨_,_,nonsingular_add h₁ h₂ good,?_,?_,rfl⟩
  · unfold T
    rw [← line]
    simp only [addX,cubic]
    ring
  unfold T
  rw [← line]
  simp only [addY,negAddY,negY,addX,cubic]
  ring

lemma doubling {P : (cubic a b).Point} {X Y Z H L : F}
    (h : Represents P X Y Z) (den : H=2*Y*Z)
    (num : L=3*X*X+a*Z*Z) (hn : H≠0) :
    let T := L*L*Z-H*H*(X+X)
    Represents (P+P) (T*H) (L*X*H*H - (L*T+Y*H*H*H)) (Z*H*H*H) := by
  obtain ⟨u,v,hu,rfl,rfl,rfl⟩ := h
  have ne : v ≠ (cubic a b).negY u v := by
    rw [neg_formula]
    intro bad
    apply hn
    rw [den]
    linear_combination Z^2*bad
  have e : (cubic a b).slope u u v v * H=L := by
    have nz : v- -v ≠ 0 := sub_ne_zero.mpr (by rwa [neg_formula] at ne)
    have eH : H=(v- -v)*Z^2 := by rw [den];ring
    rw [slope_of_Y_ne rfl ne,neg_formula,eH,← mul_assoc,div_mul_cancel₀ _ nz,num]
    simp only [cubic]
    ring
  exact affine_step hu hu (fun bad => ne bad.2) Z H L e

lemma mixed_add {P : (cubic a b).Point} {X Y Z H L x y : F}
    (h : Represents P X Y Z) (base : (cubic a b).Nonsingular x y)
    (den : H=X-x*Z) (num : L=Y-y*Z) (hn : H≠0) :
    let T := L*L*Z-H*H*(X+x*Z)
    Represents (P+Point.some x y base) (T*H) (L*X*H*H-(L*T+Y*H*H*H)) (Z*H*H*H) := by
  obtain ⟨u,v,hu,rfl,rfl,rfl⟩ := h
  have ne : u ≠ x := by
    intro bad
    apply hn
    rw [den,bad,sub_self]
  have line : (cubic a b).slope u x v y * H=L := by
    rw [slope_of_X_ne ne,den,num]
    have nz := sub_ne_zero.mpr ne
    field_simp
  exact affine_step hu base (fun bad => ne bad.1) Z H L line

end ThreeCheck

/-!
# Integer coordinates for a finite primality certificate
-/

namespace ThreeCheck
open WeierstrassCurve Affine


abbrev Triple := ℕ × ℕ × ℕ

def minusMod (n u v : ℕ) := (u%n+n-v%n)%n

def advance (n : ℕ) (R : Triple) (w h l : ℕ) : Triple :=
  let X := R.1
  let Y := R.2.1
  let Z := R.2.2
  let T := minusMod n (l*l*Z) (h*h*(X+w))
  ((T*h)%n,minusMod n (l*X*h*h) (l*T+Y*h*h*h),(Z*h*h*h)%n)

def twice (n a : ℕ) (R : Triple) : Triple :=
  advance n R R.1 ((2*R.2.1*R.2.2)%n) ((3*R.1*R.1+a*R.2.2*R.2.2)%n)

def plusBase (n x y : ℕ) (R : Triple) : Triple :=
  advance n R ((x*R.2.2)%n) (minusMod n R.1 (x*R.2.2)) (minusMod n R.2.1 (y*R.2.2))

def multiple (n a x y k : ℕ) : Triple :=
  Nat.binaryRec (motive:=fun _ => Triple) (x,y,1)
    (fun b t R => if t=0 then (x,y,1) else
      let D := twice n a R
      if b then plusBase n x y D else D) k

variable {n p : ℕ} [Fact p.Prime]

lemma red (dvd : p ∣ n) (u : ℕ) :
    ((u%n:ℕ):ZMod p)=(u:ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq u n).of_dvd dvd)

lemma red_sub (dvd : p ∣ n) (np : 0 < n) (u v : ℕ) :
    (minusMod n u v:ZMod p)=(u:ZMod p)-v := by
  have le : v%n ≤ u%n+n := (Nat.mod_lt _ np).le.trans (Nat.le_add_left _ _)
  rw [minusMod,red dvd,Nat.cast_sub le,Nat.cast_add,red dvd,red dvd,
    (ZMod.natCast_eq_zero_iff _ _).mpr dvd,add_zero]

def Models {W : Affine (ZMod p)} (P : W.Point) (R : Triple) : Prop :=
  (R.2.2:ZMod p)≠0 → Represents P R.1 R.2.1 R.2.2

lemma verify_twice (dvd : p ∣ n) (np : 0 < n) {a : ℕ} {b : ZMod p}
    {P : (cubic (a:ZMod p) b).Point} {R : Triple} (old : Models P R) :
    Models (P+P) (twice n a R) := by
  unfold Models
  simp only [twice,advance,red dvd,red_sub dvd np,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  intro nz
  have z : (R.2.2:ZMod p)≠0 := by intro zero;simp [zero] at nz
  have h : 2*(R.2.1:ZMod p)*R.2.2 ≠ 0 := by intro zero;simp only [zero,mul_zero,ne_eq,not_true_eq_false] at nz
  exact doubling (old z) rfl rfl h

lemma verify_plus (dvd : p ∣ n) (np : 0 < n) {x y : ℕ} {a b : ZMod p}
    {P : (cubic a b).Point} {R : Triple}
    (base : (cubic a b).Nonsingular (x:ZMod p) y) (old : Models P R) :
    Models (P+Point.some _ _ base) (plusBase n x y R) := by
  unfold Models
  simp only [plusBase,advance,red dvd,red_sub dvd np,Nat.cast_mul,Nat.cast_add]
  intro nz
  have z : (R.2.2:ZMod p)≠0 := by intro zero;simp [zero] at nz
  have h : (R.1:ZMod p)-(x:ZMod p)*R.2.2 ≠ 0 := by intro zero;simp [zero] at nz
  exact mixed_add (old z) base rfl rfl h

end ThreeCheck

/-!
# Checking a point-order certificate for one candidate
-/

namespace ThreeCheck
open WeierstrassCurve Affine


variable {p n q a x y : ℕ} [Fact p.Prime]

lemma multiple_correct (dvd : p ∣ n) (np : 0 < n) (k : ℕ) (kp : 0 < k)
    {b : ZMod p} (base : (cubic (a:ZMod p) b).Nonsingular (x:ZMod p) y) :
    Models (k • Point.some _ _ base) (multiple n a x y k) := by
  induction k using Nat.binaryRec' with
  | zero => omega
  | bit e k hb ih =>
    have m : multiple n a x y (Nat.bit e k) =
        if k=0 then (x,y,1) else
          let D := twice n a (multiple n a x y k)
          if e then plusBase n x y D else D := by
      unfold multiple
      rw [Nat.binaryRec_eq e k (Or.inr hb)]
    rw [m]
    by_cases z : k=0
    · subst k
      have b1 := hb rfl
      subst e
      rw [if_pos rfl,Nat.bit_true_apply,mul_zero,zero_add,one_nsmul]
      intro _
      exact ⟨_,_,base,by simp,by simp,rfl⟩
    rw [if_neg z]
    have doubled := verify_twice dvd np (ih (by omega))
    cases e with
    | false =>
      rw [Nat.bit_false_apply,two_mul,add_smul]
      exact doubled
    | true =>
      rw [Nat.bit_true_apply,two_mul,add_smul,add_smul,one_nsmul]
      exact verify_plus dvd np base doubled

lemma coprime_cast {v : ℕ} (dvd : p ∣ n) (good : Nat.gcd n v=1) :
    (v:ZMod p)≠0 := by
  intro zero
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
  exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_gcd dvd dv).trans (dvd_of_eq good))

lemma order_witness (dvd : p ∣ n) (np : 0 < n) (qr : q.Prime)
    (regular : Nat.gcd n (2*y)=1)
    (checked :
      let R := multiple n a x y (q-1)
      Nat.gcd n R.2.2=1 ∧ R.1%n=(x*R.2.2)%n ∧ (R.2.1+y*R.2.2)%n=0) :
    q ≤ 2*p+2 := by
  have good : 2*(y:ZMod p) ≠ 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using coprime_cast dvd regular
  have base := start_point (a:=(a:ZMod p)) (x:ZMod p) _ good
  let P := Point.some _ _ base
  let R := multiple n a x y (q-1)
  have hq := qr.two_le
  have nz : (R.2.2:ZMod p)≠0 := coprime_cast dvd checked.1
  have model : Represents ((q-1) • P) (R.1:ZMod p) R.2.1 R.2.2 :=
    multiple_correct dvd np (q-1) (by omega) base nz
  obtain ⟨u,v,h,hx,hy,rep⟩ := model
  have xeq : (R.1:ZMod p)=(x:ZMod p)*R.2.2 := by
    have c := congrArg (fun z : ℕ => (z:ZMod p))
      (show R.1%n=(x*R.2.2)%n from checked.2.1)
    simpa only [red dvd,Nat.cast_mul] using c
  have yeq : (R.2.1:ZMod p)+(y:ZMod p)*R.2.2=0 := by
    have c := congrArg (fun z : ℕ => (z:ZMod p))
      (show (R.2.1+y*R.2.2)%n=0 from checked.2.2)
    simpa only [red dvd,Nat.cast_mul,Nat.cast_add,Nat.cast_zero] using c
  have eu : u=(x:ZMod p) := mul_right_cancel₀ nz (hx.symm.trans xeq)
  have ev : v=(cubic (a:ZMod p) ((y:ZMod p)^2-(x:ZMod p)^3-a*x)).negY x y := by
    rw [neg_formula]
    apply mul_right_cancel₀ nz
    rw [← hy,neg_mul]
    exact eq_neg_of_add_eq_zero_left yeq
  subst u
  subst v
  have neg : (q-1) • P = -P := by
    exact rep
  apply point_bound qr P (Point.some_ne_zero base)
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ q),add_smul,one_nsmul,neg,neg_add_cancel]

theorem certify_point (n q a x y : ℕ) (qr : q.Prime)
    (data :
      let R := multiple n a x y (q-1)
      1 < n ∧ 4*n < (q-2)^2 ∧ Nat.gcd n (2*y)=1 ∧
      Nat.gcd n R.2.2=1 ∧ R.1%n=(x*R.2.2)%n ∧ (R.2.1+y*R.2.2)%n=0) :
    Nat.Prime n := by
  obtain ⟨hn,large,regular,checks⟩ := data
  by_contra comp
  let p := n.minFac
  let _ : Fact p.Prime := ⟨Nat.minFac_prime hn.ne'⟩
  have le := order_witness (Nat.minFac_dvd n) (by omega) qr regular checks
  have sq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) comp
  have upper := Nat.pow_le_pow_left (show q-2 ≤ 2*p by unfold p;omega) 2
  nlinarith

end ThreeCheck

/-!
# A point-order certificate for the candidate with 150 copies of 3

The witness data were obtained by applying PARI/GP 2.19.1 primecert to
the 165-digit candidate and using the indicated multiple of each point.
The supplied integers are checked by certify_point and four small
Pocklington certificates. No claim of an external procedure is used.
-/

namespace ThreeCheck

lemma leaf_163 : Nat.Prime 163 :=
  certify 163 2 [3,3,3]
    (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) (add_prime (by decide +kernel : Nat.Prime 3) prime_nil))) (by decide +kernel)

lemma leaf_2439133 : Nat.Prime 2439133 :=
  certify 2439133 2 [163,43]
    (add_prime leaf_163 (add_prime (by decide +kernel : Nat.Prime 43) prime_nil)) (by decide +kernel)

lemma leaf_58539193 : Nat.Prime 58539193 :=
  certify 58539193 2 [2439133]
    (add_prime leaf_2439133 prime_nil) (by decide +kernel)

lemma leaf_16119586341253 : Nat.Prime 16119586341253 :=
  certify 16119586341253 2 [58539193]
    (add_prime leaf_58539193 prime_nil) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_22 : Nat.Prime 43761365501813389015891 :=
  certify_point 43761365501813389015891
    16119586341253
    0
    14864907189274316396918
    9266511469799037678310
    leaf_16119586341253 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_21 : Nat.Prime 13434739209055406541556723 :=
  certify_point 13434739209055406541556723
    43761365501813389015891
    0
    10522146400114470878008788
    11973655852677888132486059
    level_22 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_20 : Nat.Prime 5112974078330543388980139365640823 :=
  certify_point 5112974078330543388980139365640823
    13434739209055406541556723
    0
    4386212266243532872414200327564066
    884458596540477406175804069922882
    level_21 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_19 : Nat.Prime 15217744749335196288705094363976598769291 :=
  certify_point 15217744749335196288705094363976598769291
    5112974078330543388980139365640823
    0
    8726545614934011282186712927131564758727
    3544925974434736264168412236332171916069
    level_20 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_18 : Nat.Prime 6292723774240595734020887150443004526235048919652877 :=
  certify_point 6292723774240595734020887150443004526235048919652877
    15217744749335196288705094363976598769291
    0
    3345305537579319398091323666674486170527805068696798
    4777922165491790158364354801348198116365837553524030
    level_19 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_17 : Nat.Prime 169903541904496084818563952942336822782567548152375559 :=
  certify_point 169903541904496084818563952942336822782567548152375559
    6292723774240595734020887150443004526235048919652877
    0
    8310018130253678039335629922232225690767113713914299
    25398869036590628101695679857910368782828421037424855
    level_18 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_16 : Nat.Prime 948306934638056341137980045200523280792736609154333347483039 :=
  certify_point 948306934638056341137980045200523280792736609154333347483039
    169903541904496084818563952942336822782567548152375559
    0
    113532345437829477974704041969383024127496948751934774082711
    818387854042008404348172749209134191232145682714579149697958
    level_17 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_15 : Nat.Prime 92012334404274942990541563466085829425231579524679343626514084472169353 :=
  certify_point 92012334404274942990541563466085829425231579524679343626514084472169353
    948306934638056341137980045200523280792736609154333347483039
    0
    41073755344201612636211018268168968455333235551098492593664673281968673
    74513539043351335816842036292637823402929193693761924185767882451681378
    level_16 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_14 : Nat.Prime 16417750522373324799008716228598586342735763257992412206577604454462535920304649 :=
  certify_point 16417750522373324799008716228598586342735763257992412206577604454462535920304649
    92012334404274942990541563466085829425231579524679343626514084472169353
    0
    15836328131216545127309561619831293994182310797268635263975045707114767746227607
    13973285963493727009168977966170527552032748147347945534992561605701347493805085
    level_15 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_13 : Nat.Prime 95945334052749710125406937639930138586948282020853802356946660853143972665180900441 :=
  certify_point 95945334052749710125406937639930138586948282020853802356946660853143972665180900441
    16417750522373324799008716228598586342735763257992412206577604454462535920304649
    0
    31449137077921926283270709645044317003202042664621891552314612440464002422917958832
    26762389598949652787714379154002963127596288917179865100149842297511907365838434786
    level_14 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_12 : Nat.Prime 1180799226187190682513383181534620215589572474011511965658121741074336979550133249106497 :=
  certify_point 1180799226187190682513383181534620215589572474011511965658121741074336979550133249106497
    95945334052749710125406937639930138586948282020853802356946660853143972665180900441
    0
    485965602165075777439275296394618330459299162315401971169332102426207224451528899907503
    193328318979306795996332589584510646028179481966519917213408217923508419357317130505660
    level_13 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_11 : Nat.Prime 57947900313868668041896782256953947627398931985576256097248212665491827349272691105808563619149166821 :=
  certify_point 57947900313868668041896782256953947627398931985576256097248212665491827349272691105808563619149166821
    1180799226187190682513383181534620215589572474011511965658121741074336979550133249106497
    0
    11472411072289529788183917379329102770594339715391654331520107182821907376918950173848646840562630523
    5219535899383728475525559392552669247473621275840761113174849024162667051230423337838673125703045222
    level_12 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_10 : Nat.Prime 48661633392770586250846739106712563612212998337023689768062237746261372684154406039000794395186843789469641 :=
  certify_point 48661633392770586250846739106712563612212998337023689768062237746261372684154406039000794395186843789469641
    57947900313868668041896782256953947627398931985576256097248212665491827349272691105808563619149166821
    0
    30105272418285509387916755746852028717003876297575447988072436322213412510190609017841852427941659231795423
    12192952605384540341168088614722674713777402009860360047179240646510392565721248001390447593747702207878162
    level_11 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_9 : Nat.Prime 34041537609713020235297341422535414150305276264654944319021769481327072455270933494308854152926970690530226860371 :=
  certify_point 34041537609713020235297341422535414150305276264654944319021769481327072455270933494308854152926970690530226860371
    48661633392770586250846739106712563612212998337023689768062237746261372684154406039000794395186843789469641
    11634575085927274866298019474300735701358861898787906306495970193073518140645230877177835325402718467385327340181
    27098039998977149121839461162342853355752322548333537805173940959969248870325021061089702857412826590825795283785
    10272578719510767020392992540904209272134889783157440243343339639026739582815719795453532769177450091209960618214
    level_10 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_8 : Nat.Prime 1449897169872896957861784365868628359489802326664183388435794428269539540680912749823615701979874573126262015118221699 :=
  certify_point 1449897169872896957861784365868628359489802326664183388435794428269539540680912749823615701979874573126262015118221699
    34041537609713020235297341422535414150305276264654944319021769481327072455270933494308854152926970690530226860371
    1449897169872896957861784365868628359489802326664183388435794428269539540680912749823615701979874573126262015066553824
    746160887473052047403574279643028341001769800142137999370710616707276804264853261480249816567192965390421804960715940
    492010144034845679752062097252550626551596324889486188916367039355636962844122846678885256536210716344621945237023495
    level_9 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_7 : Nat.Prime 299994587076299068325611485786688295342109398985850911129312027510419588526430458037600887816367754437754137417238195636850329 :=
  certify_point 299994587076299068325611485786688295342109398985850911129312027510419588526430458037600887816367754437754137417238195636850329
    1449897169872896957861784365868628359489802326664183388435794428269539540680912749823615701979874573126262015118221699
    129287336298774200686349570256338101174510924319780009466019317255630029109928686474286396089950169217322605027941124778339149
    42578346550024964927389980806320044185764895935001905302603891929693216244170456021715655376673593393986258326297375497834173
    128488754076996765602877894275544686504243854940599822050960398367827398460864640579282134414272653307437034958898321292223369
    level_8 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_6 : Nat.Prime 1517372621431920687590942895109069397840389340070433908492060235147264292742627164455297486632382333069283308844368321626417009803 :=
  certify_point 1517372621431920687590942895109069397840389340070433908492060235147264292742627164455297486632382333069283308844368321626417009803
    299994587076299068325611485786688295342109398985850911129312027510419588526430458037600887816367754437754137417238195636850329
    1517372621431920687590942895109069397840389340070433908492060235147264292742627164455297486632382333069283308844368321626266481803
    47344246563578276391363928355519974700064137859734872149024106227084558401238571028775703237940708271208552440973247862884803360
    222726825585470019506409624294860849634415230989550610914952650599427886869294291774369556818632633221512273670408822250773233744
    level_7 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_5 : Nat.Prime 1639965707635269855703477944433616441700107916022744475260859257725548649554282112888144235013181229779473903839343399208256747426293451 :=
  certify_point 1639965707635269855703477944433616441700107916022744475260859257725548649554282112888144235013181229779473903839343399208256747426293451
    1517372621431920687590942895109069397840389340070433908492060235147264292742627164455297486632382333069283308844368321626417009803
    1639965707635269855703477944433616441700107916022744475260859257725548649554282112888144235013181229779473903839343399208254394566452939
    212330883944022171402599694933245783155954480178435605932788154036984217384385492371625722894718929581830311489247388254266228285693706
    931957809899866323642145518905313983508507632232448540849849659149354577576114259980529876920255435978228181235606387304857973598519005
    level_6 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_4 : Nat.Prime 594978843284441769291423404330418318362585298047590633564855476842792716482677560563996673581049379217674704711897476012546962286188917719981293508583 :=
  certify_point 594978843284441769291423404330418318362585298047590633564855476842792716482677560563996673581049379217674704711897476012546962286188917719981293508583
    1639965707635269855703477944433616441700107916022744475260859257725548649554282112888144235013181229779473903839343399208256747426293451
    547730938255071352527807893778558378319200168409125893263026087979231126833215773725849317551521843868364438822831967034776491017646283535687761911330
    48438559074969825254420492037185570788664609117550481470063003633255151275738074851957168716449007429298630384273053144926310204535153270377423574412
    370504228181009510891543749103327259927232421751749144026078256654448864612220570388755406682853843042881871482627287214618376936181849706464777019053
    level_5 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_3 : Nat.Prime 359962200187087270421311159619903082609364105318792333306737563489889593472042939972324617860154248958623869830812183467533632734581827470152216828236039 :=
  certify_point 359962200187087270421311159619903082609364105318792333306737563489889593472042939972324617860154248958623869830812183467533632734581827470152216828236039
    594978843284441769291423404330418318362585298047590633564855476842792716482677560563996673581049379217674704711897476012546962286188917719981293508583
    359962200187087270421311159619903082609364105318792333306737563489889593472042939972324617860154248958623869830812183467533632734581827470149863968395527
    51152507636848993861677845739718899460815893382005829259073076102664707078318185359429221062079927602341095536023487873580353042381628431376945026613083
    278132062317010674690062383344246640990137683145291596280519350109460944222779585937635214215613941024626014409231031151968266045998285380452014558440139
    level_4 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_2 : Nat.Prime 15330790105968046847243642288211672288332817245527365475533952829034397785974310115497374923870801413133968175756867089613617260886723648554782607220708312311 :=
  certify_point 15330790105968046847243642288211672288332817245527365475533952829034397785974310115497374923870801413133968175756867089613617260886723648554782607220708312311
    359962200187087270421311159619903082609364105318792333306737563489889593472042939972324617860154248958623869830812183467533632734581827470152216828236039
    10220621208852204018460409846965988558851634828618017172723372208740049837546248509340794368783546583156331040750578992309059996101250878935844774064159166227
    14106583488963735527350300041812520710630601967060693765456444695808112656239698375800670451165620043956105420884403701634125750464359675386232763532726002293
    2164907204534399409809011275161641569272411836393962765771836021037936146033736983684024711667434748154848341096898146384831050238965147580020808697931243508
    level_3 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_1 : Nat.Prime 113532656715029761904761904761904761904761904761904761904761904761904761904761904759067533038606394665425877109524102499433083238831377528050368382988907407029040917 :=
  certify_point 113532656715029761904761904761904761904761904761904761904761904761904761904761904759067533038606394665425877109524102499433083238831377528050368382988907407029040917
    15330790105968046847243642288211672288332817245527365475533952829034397785974310115497374923870801413133968175756867089613617260886723648554782607220708312311
    89065603907395996571230011868245164413270714336641003228273616689538782600857588418643045623910337767403352408760783109432119733753451835904245599334203207695423201
    113384820834461335859604384683643602058263206636569857090484014178277346357674749607411438680478283779895929936807540667724958155792800138954036952705847122605339292
    51678385420171647569741766258168473463414727120615464953717506294387802088118915783736548949217615341180767302882256575031252933773404685558026908277326118689360662
    level_2 (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 900000 in
lemma level_0 : Nat.Prime 794728597005208333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334790404550013373 :=
  certify_point 794728597005208333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334790404550013373
    113532656715029761904761904761904761904761904761904761904761904761904761904761904759067533038606394665425877109524102499433083238831377528050368382988907407029040917
    38573557003954630278826073509364512010507517762405178646965109965779268571403842933948608207977497298433673312822792093627097574811464322876926059461117907479416532
    367242711414977730512886652144373067908427806507969650634042217391856739580630389682035929444476121916221455152789426654041655791893390660883807945124442813434009853
    675021181295683856126117755376788994782646223054764670876041137550006963093682516372702768169214000154023089576748716788213275762583413516914165886058671225282763839
    level_1 (by decide +kernel)

end ThreeCheck

/-!
# All eighty-two positive lengths, checked against the decimal digit count
-/

namespace ThreeCheck

lemma supply {n k d p : ℕ} (prime : Nat.Prime p)
    (eq : 1 ≤ k ∧ (Nat.digits 10 (2^n)).length=d ∧
        (10^k-1)/3*5^d + 2^(n-d)=p) :
    ∃ j : ℕ, 1 ≤ j ∧
      ((10^j-1)/3*5^(Nat.digits 10 (2^n)).length + 2^(n-(Nat.digits 10 (2^n)).length)).Prime := by
  obtain ⟨pos,h,e⟩ := eq
  refine ⟨k,pos,?_⟩
  rw [h,e]
  exact prime

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem window (n : ℕ) (lo : 19 ≤ n) (hi : n ≤ 100) :
    ∃ k : ℕ, 1 ≤ k ∧
      ((10^k-1)/3*5^(Nat.digits 10 (2^n)).length + 2^(n-(Nat.digits 10 (2^n)).length)).Prime := by
  interval_cases n
  · exact supply (n:=19) (k:=15) (d:=6) p397 (by decide +kernel)
  · exact supply (n:=20) (k:=29) (d:=7) p452 (by decide +kernel)
  · exact supply (n:=21) (k:=5) (d:=7) p289 (by decide +kernel)
  · exact supply (n:=22) (k:=1) (d:=7) p193 (by decide +kernel)
  · exact supply (n:=23) (k:=2) (d:=7) p221 (by decide +kernel)
  · exact supply (n:=24) (k:=3) (d:=8) p261 (by decide +kernel)
  · exact supply (n:=25) (k:=6) (d:=8) p312 (by decide +kernel)
  · exact supply (n:=26) (k:=1) (d:=8) p209 (by decide +kernel)
  · exact supply (n:=27) (k:=6) (d:=9) p318 (by decide +kernel)
  · exact supply (n:=28) (k:=20) (d:=9) p428 (by decide +kernel)
  · exact supply (n:=29) (k:=6) (d:=9) p319 (by decide +kernel)
  · exact supply (n:=30) (k:=3) (d:=10) p291 (by decide +kernel)
  · exact supply (n:=31) (k:=50) (d:=10) p470 (by decide +kernel)
  · exact supply (n:=32) (k:=3) (d:=10) p292 (by decide +kernel)
  · exact supply (n:=33) (k:=22) (d:=10) p440 (by decide +kernel)
  · exact supply (n:=34) (k:=8) (d:=11) p363 (by decide +kernel)
  · exact supply (n:=35) (k:=5) (d:=11) p326 (by decide +kernel)
  · exact supply (n:=36) (k:=5) (d:=11) p327 (by decide +kernel)
  · exact supply (n:=37) (k:=1) (d:=12) p277 (by decide +kernel)
  · exact supply (n:=38) (k:=84) (d:=12) p477 (by decide +kernel)
  · exact supply (n:=39) (k:=8) (d:=12) p369 (by decide +kernel)
  · exact supply (n:=40) (k:=7) (d:=13) p368 (by decide +kernel)
  · exact supply (n:=41) (k:=36) (d:=13) p463 (by decide +kernel)
  · exact supply (n:=42) (k:=3) (d:=13) p316 (by decide +kernel)
  · exact supply (n:=43) (k:=6) (d:=13) p358 (by decide +kernel)
  · exact supply (n:=44) (k:=7) (d:=14) p374 (by decide +kernel)
  · exact supply (n:=45) (k:=20) (d:=14) p442 (by decide +kernel)
  · exact supply (n:=46) (k:=6) (d:=14) p365 (by decide +kernel)
  · exact supply (n:=47) (k:=6) (d:=15) p372 (by decide +kernel)
  · exact supply (n:=48) (k:=8) (d:=15) p393 (by decide +kernel)
  · exact supply (n:=49) (k:=1) (d:=15) p311 (by decide +kernel)
  · exact supply (n:=50) (k:=6) (d:=16) p378 (by decide +kernel)
  · exact supply (n:=51) (k:=3) (d:=16) p347 (by decide +kernel)
  · exact supply (n:=52) (k:=2) (d:=16) p333 (by decide +kernel)
  · exact supply (n:=53) (k:=38) (d:=16) p466 (by decide +kernel)
  · exact supply (n:=54) (k:=1) (d:=17) p331 (by decide +kernel)
  · exact supply (n:=55) (k:=5) (d:=17) p375 (by decide +kernel)
  · exact supply (n:=56) (k:=3) (d:=17) p355 (by decide +kernel)
  · exact supply (n:=57) (k:=2) (d:=18) p353 (by decide +kernel)
  · exact supply (n:=58) (k:=5) (d:=18) p383 (by decide +kernel)
  · exact supply (n:=59) (k:=16) (d:=18) p435 (by decide +kernel)
  · exact supply (n:=60) (k:=1) (d:=19) p349 (by decide +kernel)
  · exact supply (n:=61) (k:=12) (d:=19) p422 (by decide +kernel)
  · exact supply (n:=62) (k:=13) (d:=19) p427 (by decide +kernel)
  · exact supply (n:=63) (k:=7) (d:=19) p402 (by decide +kernel)
  · exact supply (n:=64) (k:=1) (d:=20) p356 (by decide +kernel)
  · exact supply (n:=65) (k:=4) (d:=20) p387 (by decide +kernel)
  · exact supply (n:=66) (k:=16) (d:=20) p444 (by decide +kernel)
  · exact supply (n:=67) (k:=5) (d:=21) p400 (by decide +kernel)
  · exact supply (n:=68) (k:=32) (d:=21) p464 (by decide +kernel)
  · exact supply (n:=69) (k:=1) (d:=21) p364 (by decide +kernel)
  · exact supply (n:=70) (k:=6) (d:=22) p410 (by decide +kernel)
  · exact supply (n:=71) (k:=13) (d:=22) p432 (by decide +kernel)
  · exact supply (n:=72) (k:=4) (d:=22) p399 (by decide +kernel)
  · exact supply (n:=73) (k:=150) (d:=22) level_0 (by decide +kernel)
  · exact supply (n:=74) (k:=7) (d:=23) p416 (by decide +kernel)
  · exact supply (n:=75) (k:=29) (d:=23) p462 (by decide +kernel)
  · exact supply (n:=76) (k:=17) (d:=23) p449 (by decide +kernel)
  · exact supply (n:=77) (k:=9) (d:=24) p425 (by decide +kernel)
  · exact supply (n:=78) (k:=12) (d:=24) p437 (by decide +kernel)
  · exact supply (n:=79) (k:=34) (d:=24) p467 (by decide +kernel)
  · exact supply (n:=80) (k:=3) (d:=25) p403 (by decide +kernel)
  · exact supply (n:=81) (k:=54) (d:=25) p474 (by decide +kernel)
  · exact supply (n:=82) (k:=1) (d:=25) p394 (by decide +kernel)
  · exact supply (n:=83) (k:=25) (d:=25) p459 (by decide +kernel)
  · exact supply (n:=84) (k:=6) (d:=26) p419 (by decide +kernel)
  · exact supply (n:=85) (k:=21) (d:=26) p456 (by decide +kernel)
  · exact supply (n:=86) (k:=3) (d:=26) p409 (by decide +kernel)
  · exact supply (n:=87) (k:=17) (d:=27) p453 (by decide +kernel)
  · exact supply (n:=88) (k:=2) (d:=27) p407 (by decide +kernel)
  · exact supply (n:=89) (k:=10) (d:=27) p438 (by decide +kernel)
  · exact supply (n:=90) (k:=25) (d:=28) p461 (by decide +kernel)
  · exact supply (n:=91) (k:=2) (d:=28) p411 (by decide +kernel)
  · exact supply (n:=92) (k:=6) (d:=28) p424 (by decide +kernel)
  · exact supply (n:=93) (k:=4) (d:=28) p418 (by decide +kernel)
  · exact supply (n:=94) (k:=66) (d:=29) p476 (by decide +kernel)
  · exact supply (n:=95) (k:=23) (d:=29) p460 (by decide +kernel)
  · exact supply (n:=96) (k:=35) (d:=29) p469 (by decide +kernel)
  · exact supply (n:=97) (k:=6) (d:=30) p430 (by decide +kernel)
  · exact supply (n:=98) (k:=9) (d:=30) p443 (by decide +kernel)
  · exact supply (n:=99) (k:=8) (d:=30) p439 (by decide +kernel)
  · exact supply (n:=100) (k:=12) (d:=31) p451 (by decide +kernel)

end ThreeCheck

theorem OMA.solution : OMA.R_oeis_a247342_R1.H1 := ThreeCheck.window
