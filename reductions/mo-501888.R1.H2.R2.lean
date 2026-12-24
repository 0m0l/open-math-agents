import OMAReductions.R_mo_501888_R1
import Mathlib

/-!
# A smooth-denominator exclusion for the base-five deleted-digits equation

Credit: @Aranduil. Source: https://mathoverflow.net/questions/501888
Related approach: @JohnnyHBomb in #262699, and desk note 1035106, for
the restriction to the first quarter and lifting the period. The small
base-five Wieferich primes are listed in OEIS A305332. The entire finite
verification used here is included and checked by the kernel.

If n > 1000 solves the equation, the largest prime divisor p of n is
strictly greater than one million. Moreover p^(2*v_p(n)) divides
5^(p-1)-1. This bound is on the prime factor, not on n.

The period on the prime divisors lifts to a period on D = 4*n^2.
Indeed, a last prime step would make a nontrivial square-zero
increment modulo D by LTE. All powers staying in the first quarter
then forces an ordinary bounded arithmetic progression, a contradiction.

Put L = 1313178389820 and B = 36810818639905668138. All the primes of B
divide 5^L-1 and gcd(5^L-1,(4B^2)^2) = 4B^2. Support inside B therefore
forces n to divide B. The 768 divisors are checked with six tests each.
For the largest remaining prime use L times the product of q-1 over
prime factors q of n outside B. The exponent is coprime to p, giving
the asserted local lift. Two residual orbit problems distinguish prime
powers with odd order from numbers with mixed prime support.
-/

namespace OMA.R_mo_501888_R1_H2_R2

open Finset
-- Modular powers by a two-block decomposition of the exponent.
lemma two_blocks (e m : ℕ) :
    5^e % m = ((5^(e/64)%m)^64 * 5^(e%64))%m := by
  have ha : 5^(e/64) ≡ 5^(e/64)%m [MOD m] := by simp [Nat.ModEq]
  change 5^e ≡ _ [MOD m]
  calc
    5^e = (5^(e/64))^64 * 5^(e%64) := by
      rw [← pow_mul,← pow_add,show e/64*64+e%64 = e by omega]
    _ ≡ _ [MOD m] := (ha.pow 64).mul_right _

lemma block_test (i : ℕ)
    (test : (List.range 100).all (fun a =>
        (List.range 100).all (fun b =>
          let p := 2*(100*a+b)+15+20000*i
          let m := p*p
          let f (e : ℕ) := ((5^(e/64)%m)^64 * 5^(e%64))%m
          p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0 || p % 13 == 0 ||
            p == 20771 || p == 40487 || f (p-1) != 1)) = true) :
    ∀ p : ℕ, 15+20000*i ≤ p → p < 15+20000*(i+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  intro p lo hi hp h
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  let t := (p-(15+20000*i))/2
  have he : 2*(100*(t/100)+t%100)+15+20000*i = p := by
    dsimp [t]
    omega
  have ht : t < 10000 := by dsimp [t]; omega
  have ok := List.all_eq_true.mp (List.all_eq_true.mp test (t/100)
    (List.mem_range.mpr (by omega))) (t%100) (List.mem_range.mpr (by omega))
  have hd (q : ℕ) (hl : 1 < q) (hu : q < 15) : ¬ q ∣ p := by
    intro hq
    rcases (Nat.dvd_prime hp).mp hq with hq|hq <;> omega
  have hc : 5^(p-1)%(p*p) = 1 := by
    rw [← pow_two]
    exact Eq.trans h (Nat.mod_eq_of_lt (by nlinarith : 1 < p^2))
  rw [two_blocks] at hc
  dsimp only at ok
  rw [he,hc] at ok
  simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,ne_eq,not_true_eq_false,
    or_false, ← Nat.dvd_iff_mod_eq_zero] at ok
  simp only [hd 3 (by decide) (by decide), hd 5 (by decide) (by decide),
    hd 7 (by decide) (by decide), hd 11 (by decide) (by decide), hd 13 (by decide) (by decide),
    false_or] at ok
  exact ok
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block0 :
    ∀ p : ℕ, 15+20000*0 ≤ p → p < 15+20000*(0+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 0
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block1 :
    ∀ p : ℕ, 15+20000*1 ≤ p → p < 15+20000*(1+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 1
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block2 :
    ∀ p : ℕ, 15+20000*2 ≤ p → p < 15+20000*(2+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 2
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block3 :
    ∀ p : ℕ, 15+20000*3 ≤ p → p < 15+20000*(3+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 3
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block4 :
    ∀ p : ℕ, 15+20000*4 ≤ p → p < 15+20000*(4+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 4
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block5 :
    ∀ p : ℕ, 15+20000*5 ≤ p → p < 15+20000*(5+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 5
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block6 :
    ∀ p : ℕ, 15+20000*6 ≤ p → p < 15+20000*(6+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 6
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block7 :
    ∀ p : ℕ, 15+20000*7 ≤ p → p < 15+20000*(7+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 7
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block8 :
    ∀ p : ℕ, 15+20000*8 ≤ p → p < 15+20000*(8+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 8
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block9 :
    ∀ p : ℕ, 15+20000*9 ≤ p → p < 15+20000*(9+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 9
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block10 :
    ∀ p : ℕ, 15+20000*10 ≤ p → p < 15+20000*(10+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 10
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block11 :
    ∀ p : ℕ, 15+20000*11 ≤ p → p < 15+20000*(11+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 11
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block12 :
    ∀ p : ℕ, 15+20000*12 ≤ p → p < 15+20000*(12+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 12
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block13 :
    ∀ p : ℕ, 15+20000*13 ≤ p → p < 15+20000*(13+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 13
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block14 :
    ∀ p : ℕ, 15+20000*14 ≤ p → p < 15+20000*(14+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 14
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block15 :
    ∀ p : ℕ, 15+20000*15 ≤ p → p < 15+20000*(15+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 15
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block16 :
    ∀ p : ℕ, 15+20000*16 ≤ p → p < 15+20000*(16+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 16
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block17 :
    ∀ p : ℕ, 15+20000*17 ≤ p → p < 15+20000*(17+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 17
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block18 :
    ∀ p : ℕ, 15+20000*18 ≤ p → p < 15+20000*(18+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 18
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block19 :
    ∀ p : ℕ, 15+20000*19 ≤ p → p < 15+20000*(19+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 19
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block20 :
    ∀ p : ℕ, 15+20000*20 ≤ p → p < 15+20000*(20+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 20
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block21 :
    ∀ p : ℕ, 15+20000*21 ≤ p → p < 15+20000*(21+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 21
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block22 :
    ∀ p : ℕ, 15+20000*22 ≤ p → p < 15+20000*(22+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 22
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block23 :
    ∀ p : ℕ, 15+20000*23 ≤ p → p < 15+20000*(23+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 23
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block24 :
    ∀ p : ℕ, 15+20000*24 ≤ p → p < 15+20000*(24+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 24
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block25 :
    ∀ p : ℕ, 15+20000*25 ≤ p → p < 15+20000*(25+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 25
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block26 :
    ∀ p : ℕ, 15+20000*26 ≤ p → p < 15+20000*(26+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 26
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block27 :
    ∀ p : ℕ, 15+20000*27 ≤ p → p < 15+20000*(27+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 27
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block28 :
    ∀ p : ℕ, 15+20000*28 ≤ p → p < 15+20000*(28+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 28
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block29 :
    ∀ p : ℕ, 15+20000*29 ≤ p → p < 15+20000*(29+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 29
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block30 :
    ∀ p : ℕ, 15+20000*30 ≤ p → p < 15+20000*(30+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 30
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block31 :
    ∀ p : ℕ, 15+20000*31 ≤ p → p < 15+20000*(31+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 31
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block32 :
    ∀ p : ℕ, 15+20000*32 ≤ p → p < 15+20000*(32+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 32
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block33 :
    ∀ p : ℕ, 15+20000*33 ≤ p → p < 15+20000*(33+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 33
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block34 :
    ∀ p : ℕ, 15+20000*34 ≤ p → p < 15+20000*(34+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 34
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block35 :
    ∀ p : ℕ, 15+20000*35 ≤ p → p < 15+20000*(35+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 35
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block36 :
    ∀ p : ℕ, 15+20000*36 ≤ p → p < 15+20000*(36+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 36
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block37 :
    ∀ p : ℕ, 15+20000*37 ≤ p → p < 15+20000*(37+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 37
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block38 :
    ∀ p : ℕ, 15+20000*38 ≤ p → p < 15+20000*(38+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 38
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block39 :
    ∀ p : ℕ, 15+20000*39 ≤ p → p < 15+20000*(39+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 39
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block40 :
    ∀ p : ℕ, 15+20000*40 ≤ p → p < 15+20000*(40+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 40
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block41 :
    ∀ p : ℕ, 15+20000*41 ≤ p → p < 15+20000*(41+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 41
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block42 :
    ∀ p : ℕ, 15+20000*42 ≤ p → p < 15+20000*(42+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 42
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block43 :
    ∀ p : ℕ, 15+20000*43 ≤ p → p < 15+20000*(43+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 43
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block44 :
    ∀ p : ℕ, 15+20000*44 ≤ p → p < 15+20000*(44+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 44
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block45 :
    ∀ p : ℕ, 15+20000*45 ≤ p → p < 15+20000*(45+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 45
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block46 :
    ∀ p : ℕ, 15+20000*46 ≤ p → p < 15+20000*(46+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 46
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block47 :
    ∀ p : ℕ, 15+20000*47 ≤ p → p < 15+20000*(47+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 47
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block48 :
    ∀ p : ℕ, 15+20000*48 ≤ p → p < 15+20000*(48+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 48
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
private theorem block49 :
    ∀ p : ℕ, 15+20000*49 ≤ p → p < 15+20000*(49+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
  apply block_test 49
  decide +kernel
theorem base_exceptions (p : ℕ) (hp : p.Prime) (hb : p ≤ 1000000)
    (hw : 5^(p-1) ≡ 1 [MOD p^2]) :
    p=2 ∨ p=20771 ∨ p=40487 := by
  by_cases lo : p ≤ 14
  · interval_cases p <;> first | exact absurd hp (by decide) | exact absurd hw (by decide) | decide
  right
  let i := (p-15)/20000
  have hi : i ≤ 49 := by dsimp [i]; omega
  have h : ∀ p : ℕ, 15+20000*i ≤ p → p < 15+20000*(i+1) → p.Prime →
      5^(p-1) ≡ 1 [MOD p^2] → p=20771 ∨ p=40487 := by
    interval_cases i
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
    · exact block16
    · exact block17
    · exact block18
    · exact block19
    · exact block20
    · exact block21
    · exact block22
    · exact block23
    · exact block24
    · exact block25
    · exact block26
    · exact block27
    · exact block28
    · exact block29
    · exact block30
    · exact block31
    · exact block32
    · exact block33
    · exact block34
    · exact block35
    · exact block36
    · exact block37
    · exact block38
    · exact block39
    · exact block40
    · exact block41
    · exact block42
    · exact block43
    · exact block44
    · exact block45
    · exact block46
    · exact block47
    · exact block48
    · exact block49
  exact h p (by dsimp [i]; omega) (by dsimp [i]; omega) hp hw

/-- Split the word after k digits. The leading part is a multiple of
four, and the remaining N-k digits give a number below 5^(N-k). -/
lemma word_prefix {N k : ℕ} (a : ℕ → ℕ) (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (hk : k ≤ N) : ∃ t v : ℕ,
    (∑ i ∈ Icc 1 N, a i * 5^(N-i)) = 4*t*5^(N-k) + v ∧ v < 5^(N-k) := by
  let T (g : ℕ → ℕ) (m : ℕ) := ∑ i ∈ Ioc 0 m, g i * 5^(m-i)
  let V (g : ℕ → ℕ) := ∑ i ∈ Ioc k N, g i * 5^(N-i)
  have cut (g : ℕ → ℕ) : T g N = T g k*5^(N-k)+V g := by
    unfold T V
    rw [← sum_Ioc_consecutive _ (Nat.zero_le k) hk, Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := (mem_Ioc.mp hi).2
    rw [mul_assoc, ← pow_add,show k-i+(N-k)=N-i by omega]
  have dvd : 4 ∣ T a k := by
    apply dvd_sum
    intro i hi
    have hh := mem_Ioc.mp hi
    rcases ha i (mem_Icc.mpr (by omega)) with z|z <;> simp [z]
  obtain ⟨t,ht⟩ := dvd
  refine ⟨t,V a,?_,?_⟩
  · change T a N = _
    rw [cut,ht]
  · let c : ℕ → ℕ := fun _ => 4
    have le : V a ≤ V c := by
      apply Finset.sum_le_sum
      intro i hi
      have hh := mem_Ioc.mp hi
      rcases ha i (mem_Icc.mpr (by omega)) with z|z <;> simp [c,z]
    have geo (j : ℕ) : T c j + 1 = 5^j := OMA.R_mo_501888_R1.geom j
    have h := geo N
    rw [cut,show 5^N = (T c k + 1)*5^(N-k) by rw [geo, ← pow_add,Nat.add_sub_of_le hk],
      add_mul,one_mul] at h
    omega

lemma digit_bound {N n : ℕ} (a : ℕ → ℕ) (hN : 0 < N) (hn : 1 < n)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5^N-1 = n^2 * ∑ i ∈ Icc 1 N, a i * 5^(N-i)) :
    5^N ≡ 1 [MOD 4*n^2] ∧ ∀ i : ℕ, 4*(5^i%(4*n^2)) ≤ 4*n^2 := by
  have hn2 : 1 < n^2 := by nlinarith
  have per : 5^N ≡ 1 [MOD 4*n^2] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide)),he]
    rw [mul_comm 4]
    apply Nat.mul_dvd_mul_left
    apply dvd_sum
    intro i hi
    rcases ha i hi with z|z <;> simp [z]
  refine ⟨per,?_⟩
  intro i
  let k := i%N
  have hk : k ≤ N := (Nat.mod_lt i hN).le
  have hi : 5^i ≡ 5^k [MOD 4*n^2] := by
    calc
      5^i = 5^k*(5^N)^(i/N) := by rw [← pow_mul,← pow_add];exact congrArg _ (Nat.mod_add_div i N).symm
      _ ≡ _ [MOD 4*n^2] := by simpa only [one_pow,mul_one] using (per.pow (i/N)).mul_left (5^k)
  obtain ⟨t,v,eq,lt⟩ := word_prefix a ha hk
  let m := 5^(N-k)
  have m0 : 0 < m := by dsimp [m]; positivity
  have e : 5^k*m = (4*n^2*t)*m + (n^2*v+1) := by
    rw [eq] at he
    calc
      _ = 5^N := by unfold m; rw [← pow_add,Nat.add_sub_of_le hk]
      _ = (5^N-1)+1 := (Nat.sub_add_cancel (by positivity : 0 < 5^N)).symm
      _ = _ := by rw [he]; dsimp [m]; ring
  have l : 4*n^2*t ≤ 5^k := Nat.le_of_mul_le_mul_right (by omega : (4*n^2*t)*m ≤ 5^k*m) m0
  have u : 5^k ≤ 4*n^2*t+n^2 := by
    have hle := Nat.mul_le_mul_left (n^2) (show v+1 ≤ m from lt)
    apply Nat.le_of_mul_le_mul_right _ m0
    rw [e,add_mul]
    nlinarith
  have hr : 5^k%(4*n^2) = 5^k - 4*n^2*t := by
    have h : 5^k ≡ 5^k - 4*n^2*t [MOD 4*n^2] := by
      have hh := Nat.ModEq.modulus_mul_add (m:=4*n^2) (a:=t) (b:=5^k-4*n^2*t)
      rwa [Nat.add_sub_of_le l] at hh
    exact Eq.trans h (Nat.mod_eq_of_lt (by omega))
  rw [show 5^i%(4*n^2) = 5^k%(4*n^2) from hi, hr]
  omega

/-- Valuation of a power minus one, including the dyadic case. -/
lemma lift_val {q x k : ℕ} (hq : q.Prime) (hx : 1 < x) (hk : k ≠ 0)
    (hd : q ∣ x-1) (h4 : 4 ∣ x-1) :
    (x^k-1).factorization q = (x-1).factorization q + k.factorization q := by
  have hn : ¬ q ∣ x := by
    intro ht
    have := Nat.dvd_sub ht hd
    rw [show x-(x-1) = 1 by omega,Nat.dvd_one] at this
    exact hq.ne_one this
  simp only [Nat.factorization_def _ hq]
  have : Fact q.Prime := ⟨hq⟩
  rcases hq.eq_two_or_odd with rfl|odd
  · have hxk := Nat.one_lt_pow hk hx
    rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add, padicValNat_eq_emultiplicity (by omega : x^k-1 ≠ 0),
      padicValNat_eq_emultiplicity (by omega : x-1 ≠ 0),padicValNat_eq_emultiplicity hk]
    have h4' : (4:ℤ) ∣ (x:ℤ)-1 := by
      have hh : (4:ℤ) ∣ ((x-1:ℕ):ℤ) := by exact_mod_cast h4
      simpa only [Int.natCast_sub hx.le, Nat.cast_one] using hh
    have hn' : ¬ (2:ℤ) ∣ (x:ℤ) := by exact_mod_cast hn
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    push_cast [Int.natCast_sub hx.le,Int.natCast_sub hxk.le]
    simpa using Int.two_pow_sub_pow' k h4' hn'
  · simpa only [one_pow] using padicValNat.pow_sub_pow (Nat.odd_iff.mpr odd) hx hd hn hk

/-- A nonzero square-zero increment in the residue ring generates an
arithmetic progression. Its terms cannot all stay in the first quarter. -/
lemma no_wrap {D E : ℕ} (hD : 4 ≤ D) (small : ∀ i : ℕ, 4*(5^i%D) ≤ D)
    (hd : D ∣ (5^E-1)^2) : 5^E ≡ 1 [MOD D] := by
  let x := 5^E
  let r (k : ℕ) := x^k % D
  have lo : 0 < x := by unfold x; positivity
  have u (k : ℕ) : 4*r k ≤ D := by
    dsimp [r,x]
    rw [← pow_mul]
    exact small _
  have ar (k : ℕ) : x^k ≡ 1+k*(x-1) [MOD D] := by
    induction k with
    | zero => simp [Nat.ModEq]
    | succ k ih =>
      rw [pow_succ]
      have h := (Nat.modEq_zero_iff_dvd.mpr hd).mul_left k
      have e : (1+k*(x-1))*x = 1+(k+1)*(x-1)+k*(x-1)^2 := by
        calc
          _ = (1+k*(x-1))*((x-1)+1) := by rw [Nat.sub_add_cancel lo]
          _ = _ := by ring
      apply (ih.mul_right x).trans
      rw [e]
      simpa only [mul_zero,add_zero] using h.add_left (1+(k+1)*(x-1))
  have hr (k : ℕ) : r k ≡ 1+k*(x-1) [MOD D] := by
    simpa only [r, Nat.ModEq, Nat.mod_mod] using ar k
  have e (k : ℕ) : r (k+1)+1 = r k + r 1 := by
    have s : r (k+1)+1 ≡ r k + r 1 [MOD D] := by
      apply ((hr (k+1)).add_right 1).trans
      rw [show 1+(k+1)*(x-1)+1 = (1+k*(x-1))+(1+1*(x-1)) by ring]
      exact ((hr k).add (hr 1)).symm
    exact s.eq_of_lt_of_lt (by have := u (k+1); omega)
      (by have := u k; have := u 1; omega)
  have he (k : ℕ) : r k + k = 1 + k*r 1 := by
    induction k with
    | zero => simp [r,Nat.mod_eq_of_lt (by omega : 1 < D)]
    | succ k ih =>
      rw [Nat.succ_mul]
      have := e k
      omega
  have h : r 1 = 1 := by
    have heD := he D
    have hu := u D
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · rw [show r 1=0 by omega] at heD
      simp only [mul_zero] at heD
      omega
    · have := Nat.mul_le_mul_left D (show 2 ≤ r 1 by omega)
      omega
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < D)] using
    (show 5^E % D = 1 by simpa [r,x] using h)

lemma full_period {D E N : ℕ} (hD : 4 ≤ D) (small : ∀ i : ℕ, 4*(5^i%D) ≤ D)
    (hN : 0 < N) (period : 5^(E*N) ≡ 1 [MOD D]) (hE : 0 < E)
    (pr : ∀ q : ℕ, q.Prime → q ∣ D → 5^E ≡ 1 [MOD q]) :
    5^E ≡ 1 [MOD D] := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N = 1
    · simpa only [h,mul_one] using period
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨k,hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hk; omega)
    have hlt : k < N := by nlinarith [hp.one_lt]
    apply ih k hlt hk0
    apply no_wrap hD small
    let x := 5^(E*k)
    have hx : 1 < x := Nat.one_lt_pow (by positivity) (by decide)
    have px : 1 < x^p := Nat.one_lt_pow hp.ne_zero hx
    have h4 : 4 ∣ x-1 := by
      have hh := (show 5 ≡ 1 [MOD 4] by decide).pow (E*k)
      rw [one_pow] at hh
      exact (Nat.modEq_iff_dvd' hx.le).mp hh.symm
    have hd' : D ∣ x^p-1 := by
      rw [show E*N=E*k*p by rw [hk];ring,pow_mul] at period
      exact (Nat.modEq_iff_dvd' px.le).mp period.symm
    apply (Nat.factorization_le_iff_dvd (by omega) (pow_ne_zero _ (by omega : x-1 ≠ 0))).mp
    intro q
    by_cases pq : q.Prime
    swap
    · rw [Nat.factorization_eq_zero_of_not_prime _ pq]
      omega
    by_cases qd : q ∣ D
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd qd]
      omega
    have qx : q ∣ x-1 := by
      have hh := (pr q pq qd).pow k
      rw [one_pow,← pow_mul] at hh
      exact (Nat.modEq_iff_dvd' hx.le).mp hh.symm
    have b := (Nat.factorization_le_iff_dvd (by omega : D ≠ 0)
      (by omega : x^p-1 ≠ 0)).mpr hd' q
    rw [lift_val pq hx hp.ne_zero qx h4] at b
    have lp : p.factorization q ≤ 1 := by
      rw [hp.factorization,Finsupp.single_apply]
      split <;> omega
    have lq := pq.factorization_pos_of_dvd (by omega : x-1 ≠ 0) qx
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    omega

lemma divisor_list (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (n : ℕ) (hn : n ∣ ps.prod) :
    n ∈ ps.foldr (fun p l => l ++ l.map (p*·)) ([1] : List ℕ) := by
  induction ps generalizing n with
  | nil =>
    have h := Nat.dvd_one.mp (by simpa using hn : n ∣ 1)
    simp [h]
  | cons p ps ih =>
    rw [List.prod_cons] at hn
    have pq := hp p (by simp)
    have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    rw [List.foldr_cons,List.mem_append]
    by_cases h : p ∣ n
    · obtain ⟨k,rfl⟩ := h
      right
      exact List.mem_map_of_mem (ih hps k ((Nat.mul_dvd_mul_iff_left pq.pos).mp hn))
    · left
      exact ih hps n ((pq.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left hn)

/- The single bound has 768 distinct divisors. Six residues per divisor suffice. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma finite_closure (n : ℕ) (h : 1000 < n) (hd : n ∣ 36810818639905668138) :
    ∃ i : ℕ, n^2 < 5^i%(4*n^2) := by
  let ps : List ℕ := [2,3,3,11,31,67,163,653,20771,40487]
  have hp : ∀ p ∈ ps, Nat.Prime p := by
    intro p h
    simp only [ps,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
  have hn := divisor_list ps hp n (by rw [show ps.prod = 36810818639905668138 by decide +kernel]; exact hd)
  have cert : (ps.foldr (fun p l => l ++ l.map (p*·)) ([1] : List ℕ)).all
      (fun x => decide (x ≤ 1000) ||
        (List.range 6).any (fun j => decide (x^2 < 5^(150+j)%(4*x^2)))) = true := by
    decide +kernel
  have hc := List.all_eq_true.mp cert n hn
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at hc
  obtain ⟨j,_,hj⟩ := hc.resolve_left (by omega)
  exact ⟨_,hj⟩

lemma cap_gcd {D M : ℕ} (hD : D ≠ 0) (hM : M ≠ 0)
    (supp : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ M)
    (hg : D.gcd (M^2) ∣ M) : D ∣ M := by
  have h2 := pow_ne_zero 2 hM
  have h0 : D.gcd (M^2) ≠ 0 := Nat.gcd_ne_zero_left hD
  have h := (Nat.factorization_le_iff_dvd h0 hM).mpr hg
  rw [Nat.factorization_gcd hD h2, Nat.factorization_pow] at h
  apply (Nat.factorization_le_iff_dvd hD hM).mp
  intro p
  by_cases hp : p.Prime
  swap
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega
  by_cases pd : p ∣ D
  swap
  · rw [Nat.factorization_eq_zero_of_not_dvd pd]
    omega
  have ht := h p
  rw [Finsupp.inf_apply,Finsupp.smul_apply,smul_eq_mul] at ht
  have pos := hp.factorization_pos_of_dvd hM (supp p hp pd)
  change min _ _ ≤ _ at ht
  omega

lemma fixed_period :
    5^1313178389820 ≡ 1 [MOD 36810818639905668138] ∧
    ∀ D : ℕ, 5^1313178389820 ≡ 1 [MOD D] →
      D.gcd ((4*36810818639905668138^2)^2) ∣ 4*36810818639905668138^2 := by
  let M : ℕ := 4*36810818639905668138^2
  let V : ℕ := 27896395725644973558258452767172621140823545943051845951664214575502510217667473
  have step (e f b r v : ℕ) (he : e=f*256+b) (h : 5^f ≡ r [MOD M^2])
      (hr : r^256 * 5^b ≡ v [MOD M^2]) : 5^e ≡ v [MOD M^2] := by
    rw [he,pow_add,pow_mul]
    exact ((h.pow 256).mul_right _).trans hr
  have s4 : 5^305 ≡ 1903803618213463825721669404825969231461070037762652354307274957514817777684037 [MOD M^2] :=
    step 305 1 49 5 _ (by decide) (by decide +kernel) (by decide +kernel)
  have s3 : 5^78271 ≡ 8598444764358136113741995333989403093162833696621356633414654761884648079254733 [MOD M^2] :=
    step 78271 305 191 _ _ (by decide +kernel) s4 (by decide +kernel)
  have s2 : 5^20037512 ≡ 19752139871406970283609368324531772322684855590310066032669988930092478599078113 [MOD M^2] :=
    step 20037512 78271 136 _ _ (by decide +kernel) s3 (by decide +kernel)
  have s1 : 5^5129603085 ≡ 11022203088632192113426977355194561946090675329868963710368623571462867937570197 [MOD M^2] :=
    step 5129603085 20037512 13 _ _ (by decide +kernel) s2 (by decide +kernel)
  have s : 5^1313178389820 ≡ V [MOD M^2] :=
    step 1313178389820 5129603085 60 _ _ (by decide +kernel) s1 (by decide +kernel)
  constructor
  · exact (s.of_dvd (by decide +kernel : 36810818639905668138 ∣ M^2)).trans (by decide +kernel)
  intro D hD
  have e : 1 ≡ V [MOD D.gcd (M^2)] :=
    (hD.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (s.of_dvd (Nat.gcd_dvd_right _ _))
  have hd : D.gcd (M^2) ∣ V - 1 := (Nat.modEq_iff_dvd' (by decide +kernel : 1 ≤ V)).mp e
  have h : (V - 1).gcd (M^2) = M := by decide +kernel
  change D.gcd (M^2) ∣ M
  exact dvd_trans (Nat.dvd_gcd hd (Nat.gcd_dvd_right _ _)) (dvd_of_eq h)

/-- No denominator supported on this closed set can escape the finite check. -/
lemma outside {n N : ℕ} (hn : 1000 < n) (hN : 0 < N)
    (period : 5^N ≡ 1 [MOD 4*n^2])
    (small : ∀ i : ℕ, 4*(5^i%(4*n^2)) ≤ 4*n^2) :
    ∃ p ∈ n.primeFactors, ¬ p ∣ 36810818639905668138 := by
  by_contra! h
  let B : ℕ := 36810818639905668138
  let D := 4*n^2
  let L : ℕ := 1313178389820
  have hn0 : n ≠ 0 := by omega
  have hD : 4 ≤ D := by dsimp [D]; nlinarith
  have supp (q : ℕ) (hq : q.Prime) (hd : q ∣ D) : q ∣ B := by
    rcases hq.dvd_mul.mp hd with h4|h2
    · exact dvd_trans (hq.dvd_of_dvd_pow (show q ∣ 2^2 from h4)) (by decide +kernel : 2 ∣ B)
    · exact h q (Nat.mem_primeFactors.mpr ⟨hq,hq.dvd_of_dvd_pow h2,hn0⟩)
  have he : 5^(L*N) ≡ 1 [MOD D] := by
    rw [mul_comm,pow_mul]
    simpa only [one_pow] using period.pow L
  have perB : 5^L ≡ 1 [MOD B] := fixed_period.1
  have per : 5^L ≡ 1 [MOD D] := full_period hD small hN he (by decide +kernel)
    (fun q hq hd => Nat.ModEq.of_dvd (supp q hq hd) perB)
  have cap : D ∣ 4*B^2 := cap_gcd (by omega) (by decide +kernel)
    (fun q hq hd => dvd_mul_of_dvd_right (dvd_pow (supp q hq hd) (by decide : 2 ≠ 0)) 4)
    (fixed_period.2 D per)
  have hb : n ∣ B := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp cap)
  obtain ⟨i,hi⟩ := finite_closure n hn hb
  have := small i
  omega

lemma lift_to_prime_power {p E n : ℕ} (hp : p.Prime) (h5 : p ≠ 5)
    (hn : 0 < n) (he : ¬p ∣ E)
    (hper : 5^E ≡ 1 [MOD 4*n^2]) :
    5^(p-1) ≡ 1 [MOD p^(2*n.factorization p)] := by
  have hy : 1 < 5^(p-1) := Nat.one_lt_pow (by have := hp.one_lt; omega) (by decide)
  have ep : E ≠ 0 := by rintro rfl; exact he (dvd_zero _)
  have hyE := Nat.one_lt_pow ep hy
  have hq : 5^(p-1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp
    ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr h5.symm)
  have hd4 : 4 ∣ 5^(p-1)-1 := by
    have hh := (show 5 ≡ 1 [MOD 4] by decide).pow (p-1)
    rw [one_pow] at hh
    exact (Nat.modEq_iff_dvd' hy.le).mp hh.symm
  have hh : (5^(p-1))^E ≡ 1 [MOD n^2] := by
    rw [← pow_mul, mul_comm,pow_mul]
    simpa only [one_pow] using (hper.of_dvd (dvd_mul_left (n^2) 4)).pow (p-1)
  have dvd := (Nat.modEq_iff_dvd' hyE.le).mp hh.symm
  have low := (Nat.factorization_le_iff_dvd (by positivity : n^2 ≠ 0)
    (Nat.sub_ne_zero_of_lt hyE)).mpr dvd p
  rw [lift_val hp hy ep ((Nat.modEq_iff_dvd' hy.le).mp hq.symm) hd4,
    Nat.factorization_eq_zero_of_not_dvd he,add_zero,Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at low
  exact ((Nat.modEq_iff_dvd' hy.le).mpr
    ((hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hy)).mpr low)).symm

lemma maximal {n N : ℕ} (hn : 1000 < n) (hN : 0 < N)
    (period : 5^N ≡ 1 [MOD 4*n^2])
    (small : ∀ i : ℕ, 4*(5^i%(4*n^2)) ≤ 4*n^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ∣ 36810818639905668138 ∧
      (∀ q ∈ n.primeFactors, ¬ q ∣ 36810818639905668138 → q ≤ p) ∧
      5^(p-1) ≡ 1 [MOD p^(2*n.factorization p)] := by
  let B : ℕ := 36810818639905668138
  let L : ℕ := 1313178389820
  let s := n.primeFactors.filter (fun p => ¬ p ∣ B)
  obtain ⟨r,hr,hB⟩ := outside hn hN period small
  have ne : s.Nonempty := ⟨r,mem_filter.mpr ⟨hr,hB⟩⟩
  let p := s.max' ne
  have pm : p ∈ s := max'_mem _ _
  obtain ⟨pF,pB⟩ := mem_filter.mp pm
  obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp pF
  have bound (q : ℕ) (hq : q ∈ s) : q ≤ p := le_max' s q hq
  have not5 (q : ℕ) (hq : q ∈ n.primeFactors) : q ≠ 5 := by
    rintro rfl
    have dv : 5 ∣ 4*n^2 := dvd_mul_of_dvd_right
      (dvd_pow (Nat.mem_primeFactors.mp hq).2.1 (by decide : 2 ≠ 0)) _
    have hh := period.of_dvd dv
    have h5 : 5 ∣ 5^N := dvd_pow (dvd_refl 5) hN.ne'
    have ho := Nat.modEq_zero_iff_dvd.mp (hh.symm.trans (Nat.modEq_zero_iff_dvd.mpr h5))
    exact (by decide : ¬ 5 ∣ 1) ho
  let E := L * ∏ q ∈ s, (q-1)
  have free : ¬ p ∣ E := by
    intro h
    rcases hp.dvd_mul.mp h with hl|hf
    · have h5 := hp.dvd_of_dvd_pow (dvd_trans hl (by decide +kernel : L ∣ (5*B)^2))
      rcases hp.dvd_mul.mp h5 with h5|hb
      · exact not5 p pF ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5)
      · exact pB hb
    · obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hf
      have := bound q hq
      have lo := (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1.one_lt
      have := Nat.le_of_dvd (show 0 < q-1 by omega) hdiv
      omega
  have epos : 0 < E := Nat.pos_of_ne_zero (fun e => free (e.symm ▸ dvd_zero p))
  have all (q : ℕ) (hq : q.Prime) (hdq : q ∣ 4*n^2) : 5^E ≡ 1 [MOD q] := by
    by_cases h : q ∣ B
    · rw [show E=L * ∏ a ∈ s, (a-1) from rfl, pow_mul]
      simpa only [one_pow] using (fixed_period.1.of_dvd h).pow (∏ a ∈ s, (a-1))
    have qn : q ∈ n.primeFactors := by
      rcases hq.dvd_mul.mp hdq with h4|h2
      · exact False.elim (h (dvd_trans (hq.dvd_of_dvd_pow (show q ∣ 2^2 from h4))
          (by decide +kernel : 2 ∣ B)))
      · exact Nat.mem_primeFactors.mpr ⟨hq,hq.dvd_of_dvd_pow h2,hn0⟩
    have div : q-1 ∣ E := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun a : ℕ => a-1) (show q ∈ s from mem_filter.mpr ⟨qn,h⟩)) _
    obtain ⟨k,hk⟩ := div
    rw [hk,pow_mul]
    have hi := Nat.ModEq.pow_card_sub_one_eq_one hq
      ((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr (not5 q qn).symm)
    simpa only [one_pow] using hi.pow k
  have hh : 5^(E*N) ≡ 1 [MOD 4*n^2] := by
    rw [mul_comm E N,pow_mul]
    simpa only [one_pow] using period.pow E
  have ep := full_period (by nlinarith) small hN hh epos all
  exact ⟨p,hp,hd,pB,fun q hq h => bound q (mem_filter.mpr ⟨hq,h⟩),
    lift_to_prime_power hp (not5 p pF) (by omega) free ep⟩

lemma bounded_list (ps : List ℕ) (q : ℕ) (pr : q.Prime)
    (bound : ∀ a ∈ ps, 0 < a ∧ a ≤ 1000000) (hd : q ∣ ps.prod) :
    q ≤ 1000000 := by
  induction ps with
  | nil => exact False.elim (pr.ne_one (Nat.dvd_one.mp hd))
  | cons a ps ih =>
    rw [List.prod_cons] at hd
    rcases pr.dvd_mul.mp hd with h|h
    · obtain ⟨hl,hu⟩ := bound a (by simp)
      exact (Nat.le_of_dvd hl h).trans hu
    · exact ih (fun b hb => bound b (List.mem_cons_of_mem _ hb)) h

lemma bounded_support (q : ℕ) (pr : q.Prime) (hb : q ∣ 36810818639905668138) :
    q ≤ 1000000 := by
  let ps : List ℕ := [2,3,3,11,31,67,163,653,20771,40487]
  apply bounded_list ps q pr
  · decide +kernel
  · rw [show ps.prod = 36810818639905668138 by decide +kernel]
    exact hb

/-- Every solution in the remaining range must have a largest prime over one
million, with twice its full exponent dividing the local order relation. -/
theorem large_prime {n N : ℕ} (hn : 1000 < n) (hN : 0 < N)
    (period : 5^N ≡ 1 [MOD 4*n^2])
    (small : ∀ i : ℕ, 4*(5^i%(4*n^2)) ≤ 4*n^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 1000000 < p ∧ (∀ q ∈ n.primeFactors, q ≤ p) ∧
      5^(p-1) ≡ 1 [MOD p^(2*n.factorization p)] := by
  obtain ⟨p,hp,hd,hB,bnd,hw⟩ := maximal hn hN period small
  have pos := hp.factorization_pos_of_dvd (by omega : n ≠ 0) hd
  have high : 1000000 < p := by
    by_contra! h
    have hh := hw.of_dvd (pow_dvd_pow p (by omega : 2 ≤ 2*n.factorization p))
    rcases base_exceptions p hp h hh with rfl|rfl|rfl <;> exact hB (by decide +kernel)
  refine ⟨p,hp,hd,high,?_,hw⟩
  intro q hq
  by_cases hb : q ∣ 36810818639905668138
  swap
  · exact bnd q hq hb
  have pr := (Nat.mem_primeFactors.mp hq).1
  exact (bounded_support q pr hb).trans high.le

/-- For an odd prime power denominator the multiplicative order is odd.
A negative square root of one cannot be in the first quarter and 1 mod 4. -/
lemma half_period {p a d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (small : ∀ i : ℕ, 4*(5^i%(4*(p^a)^2)) ≤ 4*(p^a)^2)
    (h : 5^(2*d) ≡ 1 [MOD 4*(p^a)^2]) :
    5^d ≡ 1 [MOD 4*(p^a)^2] := by
  let m := (p^a)^2
  let x := 5^d
  let r := x%(4*m)
  have he : x ≡ r [MOD 4*m] := by simp [Nat.ModEq,r]
  have h4 : 5^d ≡ 1 [MOD 4] := by
    simpa only [one_pow] using (show 5 ≡ 1 [MOD 4] by decide).pow d
  have hr : r ≡ 1 [MOD 4] := (he.symm.of_dvd (dvd_mul_right 4 m)).trans h4
  have hr1 : 0 < r := by
    change r%4 = 1%4 at hr
    omega
  have hr2 : r ≤ m := by
    have := small d
    change 4*r ≤ 4*m at this
    omega
  have ha : r^2 ≡ 1 [MOD m] := by
    rw [mul_comm 2 d,pow_mul] at h
    exact ((he.symm.pow 2).trans h).of_dvd (dvd_mul_left _ _)
  have hmul : p^(a*2) ∣ (r-1)*(r+1) := by
    rw [pow_mul,show (r-1)*(r+1)=r^2-1 by
      rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]
      omega]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hr1)).mp ha.symm
  have hpow : p^(a*2) ∣ r-1 ∨ p^(a*2) ∣ r+1 := by
    by_cases h0 : p ∣ r-1
    · have h1 : ¬p ∣ r+1 := by
        intro h1
        have h2 := Nat.dvd_sub h1 h0
        rw [show r+1-(r-1)=2 by omega] at h2
        have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      exact Or.inl (((hp.coprime_iff_not_dvd.mpr h1).pow_left _).dvd_of_dvd_mul_right hmul)
    · exact Or.inr (((hp.coprime_iff_not_dvd.mpr h0).pow_left _).dvd_of_dvd_mul_left hmul)
  have hodd : ¬ 2 ∣ m := by
    intro ht
    have hh := Nat.prime_two.dvd_of_dvd_pow (Nat.prime_two.dvd_of_dvd_pow ht)
    exact (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh)
  have hr' : r=1 := by
    rcases hpow with hd|hd
    · rw [pow_mul] at hd
      by_contra hn
      have := Nat.le_of_dvd (show 0 < r-1 by omega) (show m ∣ r-1 from hd)
      omega
    · rw [pow_mul] at hd
      have := Nat.le_of_dvd (show 0 < r+1 by omega) (show m ∣ r+1 from hd)
      have hd' : m ∣ r+1 := hd
      change r%4 = 1%4 at hr
      by_contra hn
      have hne : r+1 ≠ m := by omega
      have low := Nat.le_of_dvd (show 0 < r+1-m by omega) (Nat.dvd_sub hd' (dvd_refl m))
      omega
  rw [hr'] at he
  exact he

lemma odd_period {p a d : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (small : ∀ i : ℕ, 4*(5^i%(4*(p^a)^2)) ≤ 4*(p^a)^2)
    (hd : 0 < d) (h : 5^d ≡ 1 [MOD 4*(p^a)^2]) :
    ∃ k : ℕ, Odd k ∧ k ∣ d ∧ 5^k ≡ 1 [MOD 4*(p^a)^2] := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases Nat.even_or_odd d with ⟨j,rfl⟩|ho
    · obtain ⟨k,ok,div,per⟩ := ih j (by omega) (by omega) (half_period hp hp2 small
        (by rwa [two_mul]))
      exact ⟨k,ok,dvd_add div div,per⟩
    · exact ⟨d,ho,dvd_rfl,h⟩

lemma last_digit {N n : ℕ} (a : ℕ → ℕ) (hN : 0 < N)
    (ha : ∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4)
    (he : 5^N-1 = n^2 * ∑ i ∈ Icc 1 N, a i * 5^(N-i)) :
    n%5 = 1 ∨ n%5 = 4 := by
  obtain _|M := N
  · omega
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self,pow_zero,mul_one] at he
  have dv : 5 ∣ ∑ i ∈ Icc 1 M, a i * 5^(M+1-i) := by
    apply dvd_sum
    intro i hi
    have := (mem_Icc.mp hi).2
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_refl 5) (show M+1-i ≠ 0 by omega)) _
  obtain ⟨z,hz⟩ := dv
  rw [hz, pow_succ] at he
  have h : (n^2*(5*z+a (M+1)))%5 = 4 := by
    rw [← he]
    have := pow_pos (by decide : 0 < 5) M
    omega
  rw [Nat.mul_mod, Nat.pow_mod, Nat.add_mod, Nat.mul_mod 5] at h
  rcases ha (M+1) (mem_Icc.mpr (by omega)) with hc|hc
  · simp [hc] at h
  · have lo : n%5 < 5 := by omega
    rw [hc, show 5%5 = 0 by decide,zero_mul, Nat.zero_mod,zero_add] at h
    interval_cases r : n%5 <;> first | decide | exact absurd h (by decide)

lemma use_period {n N E : ℕ} (hn : 1000 < n) (hN : 0 < N)
    (period : 5^N ≡ 1 [MOD 4*n^2])
    (small : ∀ i : ℕ, 4*(5^i%(4*n^2)) ≤ 4*n^2) (pos : 0 < E)
    (factors : ∀ q ∈ n.primeFactors, q-1 ∣ E) :
    5^E ≡ 1 [MOD 4*n^2] := by
  have hh : 5^(E*N) ≡ 1 [MOD 4*n^2] := by
    rw [mul_comm E N,pow_mul]
    simpa only [one_pow] using period.pow E
  refine full_period (by nlinarith) small hN hh pos ?_
  intro q hq qd
  rcases hq.dvd_mul.mp qd with h4|h2
  · simpa only [one_pow] using ((show 5 ≡ 1 [MOD 4] by decide).of_dvd h4).pow E
  have hn5 : 5 ≠ q := by
    rintro rfl
    have h5 : 5 ∣ 5^N := dvd_pow (dvd_refl 5) hN.ne'
    have one := Nat.modEq_zero_iff_dvd.mp ((period.of_dvd qd).symm.trans (Nat.modEq_zero_iff_dvd.mpr h5))
    exact (by decide : ¬ 5 ∣ 1) one
  obtain ⟨k,hk⟩ := factors q (Nat.mem_primeFactors.mpr ⟨hq,hq.dvd_of_dvd_pow h2,by omega⟩)
  rw [hk,pow_mul]
  have hi := Nat.ModEq.pow_card_sub_one_eq_one hq
    ((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr hn5)
  simpa only [one_pow] using hi.pow k

/-- Prime powers. Only odd periods dividing p-1 need to be considered. -/
def H1 : Prop :=
  ∀ p a k : ℕ, p.Prime → 1000000 < p → 0 < a → Odd k → k ∣ p-1 →
    ((p^a)%5 = 1 ∨ (p^a)%5 = 4) →
    5^k ≡ 1 [MOD 4*(p^a)^2] →
    ∃ i < k, (p^a)^2 < 5^i % (4*(p^a)^2)

/-- Mixed support. A finite orbit test for each n, with an exceptional
largest prime and the full local divisibility at that prime. -/
def H2 : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ n → 1000000 < p → 0 < n →
    (∀ q ∈ n.primeFactors, q ≤ p) → (∀ a : ℕ, 0 < a → n ≠ p^a) →
    (n%5 = 1 ∨ n%5 = 4) →
    5^(p-1) ≡ 1 [MOD p^(2*n.factorization p)] →
    let E := ∏ q ∈ n.primeFactors, (q-1)
    5^E ≡ 1 [MOD 4*n^2] → ∃ i < E, n^2 < 5^i % (4*n^2)

theorem main : H1 → H2 → OMA.R_mo_501888_R1.H2 := by
  intro single mixed N n a hN hn ha he
  obtain ⟨per,small⟩ := digit_bound a hN (by omega) ha he
  obtain ⟨p,hp,pn,high,top,hw⟩ := large_prime hn hN per small
  have last := last_digit a hN ha he
  by_cases pure : ∃ b : ℕ, 0 < b ∧ n=p^b
  · obtain ⟨b,hb,rfl⟩ := pure
    have kill : 5^(p-1) ≡ 1 [MOD 4*(p^b)^2] := by
      apply use_period hn hN per small (by omega)
      intro q hq
      obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
      have hh := (Nat.prime_dvd_prime_iff_eq qp hp).mp (qp.dvd_of_dvd_pow qd)
      rw [hh]
    obtain ⟨k,ko,kd,kp⟩ := odd_period hp (by omega) small (by omega : 0 < p-1) kill
    obtain ⟨i,_,hi⟩ := single p b k hp high hb ko kd last kp
    have := small i
    omega
  · push Not at pure
    let E := ∏ q ∈ n.primeFactors, (q-1)
    have pos : 0 < E := by
      apply prod_pos
      intro q hq
      have := (Nat.mem_primeFactors.mp hq).1.one_lt
      omega
    have kill := use_period hn hN per small pos
      (fun q hq => dvd_prod_of_mem (fun a : ℕ => a-1) hq)
    obtain ⟨i,_,hi⟩ := mixed n p hp pn high (by omega) top pure last hw kill
    have := small i
    omega

end OMA.R_mo_501888_R1_H2_R2
