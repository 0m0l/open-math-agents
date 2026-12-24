import OMAReductions.R_mo_388795_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Exclude width 1,957,008 by the length-18 tail bound modulo 1,140. -/

namespace OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_388795


private theorem primeDvdPow {q p e : Nat} (h : q.Prime) (he : e ≠ 0) :
    q ∣ p ^ e ↔ q ∣ p :=
  ⟨h.dvd_of_dvd_pow, fun hd => dvd_pow hd he⟩

private def powMod (m a e : Nat) : Nat :=
  if _h : e = 0 then 1 else
    let t := powMod m a (e / 2)
    if e % 2 = 0 then (t * t) % m else (t * t * a) % m
termination_by e
decreasing_by omega

private theorem cast_powMod (m a e : Nat) :
    (powMod m a e : ZMod m) = (a : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod]
    split
    · next he => subst e; simp
    · next he =>
      have ht := ih (e / 2) (by omega)
      split
      · next H =>
        push_cast [ZMod.natCast_mod]
        rw [ht, ← pow_add]
        congr 1
        omega
      · next H =>
        push_cast [ZMod.natCast_mod]
        rw [ht, ← pow_add, ← pow_succ]
        congr 1
        omega

set_option maxRecDepth 20000 in
private theorem p2 : Nat.Prime 2 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p3 : Nat.Prime 3 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p5 : Nat.Prime 5 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p7 : Nat.Prime 7 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p11 : Nat.Prime 11 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p13 : Nat.Prime 13 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p17 : Nat.Prime 17 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p19 : Nat.Prime 19 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p47 : Nat.Prime 47 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p53 : Nat.Prime 53 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p61 : Nat.Prime 61 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p67 : Nat.Prime 67 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p71 : Nat.Prime 71 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p97 : Nat.Prime 97 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p103 : Nat.Prime 103 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p181 : Nat.Prime 181 := by decide +kernel
set_option maxRecDepth 20000 in
private theorem p977 : Nat.Prime 977 := by decide +kernel

private theorem p1217 : Nat.Prime 1217 := by
  apply lucas_primality 1217 ((3 : Nat) : ZMod 1217)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (1217 : Nat) - 1 = 2 ^ 6 * (19) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 6) hq (by decide)] at hd
    rcases hd with h0 | h1
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p19).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p2333 : Nat.Prime 2333 := by
  apply lucas_primality 2333 ((2 : Nat) : ZMod 2333)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (2333 : Nat) - 1 = 2 ^ 2 * (11 * (53)) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 2) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p11).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p53).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p15289 : Nat.Prime 15289 := by
  apply lucas_primality 15289 ((11 : Nat) : ZMod 15289)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (15289 : Nat) - 1 = 2 ^ 3 * (3 * (7 ^ 2 * (13))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 2) hq (by decide), primeDvdPow (e := 3) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p3).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p7).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p13).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p17203 : Nat.Prime 17203 := by
  apply lucas_primality 17203 ((2 : Nat) : ZMod 17203)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (17203 : Nat) - 1 = 2 * (3 * (47 * (61))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p3).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p47).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p61).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p29209 : Nat.Prime 29209 := by
  apply lucas_primality 29209 ((7 : Nat) : ZMod 29209)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (29209 : Nat) - 1 = 2 ^ 3 * (3 * (1217)) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 3) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p3).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p1217).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p97987 : Nat.Prime 97987 := by
  apply lucas_primality 97987 ((2 : Nat) : ZMod 97987)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (97987 : Nat) - 1 = 2 * (3 * (7 * (2333))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p3).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p7).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2333).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p115117 : Nat.Prime 115117 := by
  apply lucas_primality 115117 ((2 : Nat) : ZMod 115117)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (115117 : Nat) - 1 = 2 ^ 2 * (3 * (53 * (181))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 2) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p3).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p53).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p181).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p303029 : Nat.Prime 303029 := by
  apply lucas_primality 303029 ((2 : Nat) : ZMod 303029)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (303029 : Nat) - 1 = 2 ^ 2 * (11 * (71 * (97))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 2) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p11).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p71).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p97).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p55656617 : Nat.Prime 55656617 := by
  apply lucas_primality 55656617 ((3 : Nat) : ZMod 55656617)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (55656617 : Nat) - 1 = 2 ^ 3 * (71 * (97987)) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 3) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p71).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p97987).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p139999399 : Nat.Prime 139999399 := by
  apply lucas_primality 139999399 ((3 : Nat) : ZMod 139999399)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (139999399 : Nat) - 1 = 2 * (3 * (7 * (11 * (303029)))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h0 | h1 | h2 | h3 | h4
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p3).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p7).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p11).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p303029).mp h4
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p957452954273 : Nat.Prime 957452954273 := by
  apply lucas_primality 957452954273 ((3 : Nat) : ZMod 957452954273)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (957452954273 : Nat) - 1 = 2 ^ 5 * (17 * (15289 * (115117))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 5) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p17).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p15289).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p115117).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p957463717751 : Nat.Prime 957463717751 := by
  apply lucas_primality 957463717751 ((7 : Nat) : ZMod 957463717751)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (957463717751 : Nat) - 1 = 2 * (5 ^ 3 * (19 * (67 * (103 * (29209))))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq, primeDvdPow (e := 3) hq (by decide)] at hd
    rcases hd with h0 | h1 | h2 | h3 | h4 | h5
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p5).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p19).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p67).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p103).mp h4
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p29209).mp h5
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p1914905908547 : Nat.Prime 1914905908547 := by
  apply lucas_primality 1914905908547 ((2 : Nat) : ZMod 1914905908547)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (1914905908547 : Nat) - 1 = 2 * (957452954273) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h0 | h1
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p957452954273).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p1914911779523 : Nat.Prime 1914911779523 := by
  apply lucas_primality 1914911779523 ((2 : Nat) : ZMod 1914911779523)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (1914911779523 : Nat) - 1 = 2 * (7 * (977 * (139999399))) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h0 | h1 | h2 | h3
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p7).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p977).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p139999399).mp h3
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p1914921564503 : Nat.Prime 1914921564503 := by
  apply lucas_primality 1914921564503 ((5 : Nat) : ZMod 1914921564503)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (1914921564503 : Nat) - 1 = 2 * (17203 * (55656617)) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h0 | h1 | h2
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p17203).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p55656617).mp h2
      subst q
      rw [← cast_powMod]
      decide +kernel

private theorem p1914927435503 : Nat.Prime 1914927435503 := by
  apply lucas_primality 1914927435503 ((5 : Nat) : ZMod 1914927435503)
  · rw [← cast_powMod]
    decide +kernel
  · intro q hq hd
    have hm : (1914927435503 : Nat) - 1 = 2 * (957463717751) := by decide
    rw [hm] at hd
    simp only [Nat.Prime.dvd_mul hq] at hd
    rcases hd with h0 | h1
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p2).mp h0
      subst q
      rw [← cast_powMod]
      decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq p957463717751).mp h1
      subst q
      rw [← cast_powMod]
      decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
private theorem shortTable : ((List.range (1140 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + widthResidue + (1140 : Nat) - 1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + widthResidue + (1140 : Nat) - 18))) 768)) = false := by
  decide +kernel


private theorem residue1957008 : 1957008 % (1140 : Nat) = 768 := by decide

private theorem slot_congr {a b : Nat} (eq : a % (1140 : Nat) = b % (1140 : Nat)) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a = (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) b := by
  change (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % (1140 : Nat))) 570 == 1) = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (b % (1140 : Nat))) 570 == 1)
  rw [eq]

private theorem capacity_congr {a b : Nat} (eq : a % (1140 : Nat) = b % (1140 : Nat)) :
    (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) b := by
  dsimp only
  congr 1
  apply List.filter_congr
  intro i _
  apply slot_congr
  rw [← Nat.mod_add_mod a (1140 : Nat) i, ← Nat.mod_add_mod b (1140 : Nat) i, eq]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
/-- At these widths, the two length-18 ends cannot both have five slots after
the endpoint and divisibility checks. -/
private theorem liftObstruction {u r : Nat}
    (width : u % (1140 : Nat) = r) (hu : 18 ≤ u)
    (certificate : ((List.range (1140 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + widthResidue + (1140 : Nat) - 1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + widthResidue + (1140 : Nat) - 18))) r)) = false)
    (a : Nat) :
    ¬ ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a = true ∧ (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + u - 1) = true ∧
      5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a ∧ 5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + u - 18)) := by
  rintro ⟨h₀,h₁,h₂,h₃⟩
  let w := a % (1140 : Nat)
  have hw : w ∈ List.range (1140 : Nat) := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hh : a % (1140 : Nat) = w % (1140 : Nat) := by simp [w]
  have he : (a + u - 1) % (1140 : Nat) = (w + r + (1140 : Nat) - 1) % (1140 : Nat) := by
    dsimp [w] at *
    omega
  have ht : (a + u - 18) % (1140 : Nat) = (w + r + (1140 : Nat) - 18) % (1140 : Nat) := by
    dsimp [w] at *
    omega
  apply (List.any_eq_false.mp certificate) w hw
  have g₀ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) w = true := (slot_congr hh).symm.trans h₀
  have g₁ : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (w + r + (1140 : Nat) - 1) = true := (slot_congr he).symm.trans h₁
  have g₂ : 5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) w := (capacity_congr hh) ▸ h₂
  have g₃ : 5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (w + r + (1140 : Nat) - 18) := (capacity_congr ht) ▸ h₃
  change ((fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) w && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (w+r+(1140 : Nat)-1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) w) &&
    decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (w+r+(1140 : Nat)-18))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨g₀, g₁⟩, g₂⟩, g₃⟩


set_option maxRecDepth 50000 in
section
private theorem step_pos (a : Nat) (positive : 1 ≤ a) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 1140) = (fun n : Nat => (n * (n - 1)) / 2 + 2) a + (2*a + 1139)*570 := by
  have h₁ : a + 1140 - 1 = (a-1)+1140 := by omega
  have h₂ : (a+1140)*((a-1)+1140) =
      a * (a-1) + (2*a + 1139)*570*2 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  dsimp only
  rw [h₁,h₂,Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

private theorem step (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) (a + 1140) % 570 = (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 570 := by
  by_cases h : 1 ≤ a
  · rw [step_pos _ h, Nat.add_mul_mod_self_right]
  · have : a = 0 := by omega
    subst a
    decide

private theorem normalize (a : Nat) :
    (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 570 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1140) % 570 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a < 1140
    · rw [Nat.mod_eq_of_lt ha]
    · have hr : a = (a - 1140) + 1140 := by omega
      calc
        (fun n : Nat => (n * (n - 1)) / 2 + 2) a % 570 = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a - 1140) % 570 := by
          exact (congrArg (fun n => (fun n : Nat => (n * (n - 1)) / 2 + 2) n % 570) hr).trans (step _)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) ((a - 1140) % 1140) % 570 := ih _ (by omega)
        _ = (fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1140) % 570 := by
          rw [← Nat.mod_eq_sub_mod (by omega : a ≥ 1140)]


private theorem slot_exact (a : Nat) : (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a = (Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 570 == 1) := by
  have eq : Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (a % 1140)) 570 = Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) a) 570 := by
    rw [Nat.gcd_comm _ 570, Nat.gcd_rec 570, ← normalize a]
    rw [← Nat.gcd_rec 570, Nat.gcd_comm 570]
  dsimp only
  rw [eq]
end


private theorem f_eq (n : Nat) : (fun n : Nat => (n * (n - 1)) / 2 + 2) n = (n ^ 2 - n + 4) / 2 := by
  dsimp only
  rw [Nat.mul_sub, Nat.mul_one, pow_two]
  omega

private theorem primeSlot {n : Nat} (hn : 142 ≤ n) (hp : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Prime) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) n = true := by
  have hm : 142 * 141 ≤ n * (n-1) := Nat.mul_le_mul hn (by omega)
  have large : 570 < (fun n : Nat => (n * (n - 1)) / 2 + 2) n := by
    dsimp only
    omega
  have cop : ((fun n : Nat => (n * (n - 1)) / 2 + 2) n).Coprime 570 := hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt large) (Nat.le_of_dvd (by decide) h))
  rw [slot_exact]
  exact beq_iff_eq.mpr cop

private theorem endSlot {n : Nat} (hn : 142 ≤ n) (hc : 0 < C n n) :
    (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) n = true := by
  apply primeSlot hn
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hc
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hx
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  have hx : x = n := by omega
  subst x
  rwa [f_eq]

private theorem bound18 (a : Nat) (ha : 142 ≤ a) :
    C a (a + 17) ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a := by
  let L := (List.range 18).filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i))
  have cardL : L.toFinset.card = (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a := by
    dsimp only
    exact List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  rw [← cardL]
  apply Finset.card_le_card_of_injOn (fun n => n-a)
  · intro n hn
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨lo,hi'⟩ := Finset.mem_Icc.mp hi
    have same : a + (n-a) = n := by omega
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by change n-a < 18; omega), ?_⟩
    rw [same]
    apply primeSlot (ha.trans lo)
    rwa [f_eq]
  · intro n hn m hm eq
    have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hm' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    dsimp only at eq
    omega

private theorem contradictStrict {u r v : Nat} (hu : 142 ≤ u) (hv : u ≤ v)
    (width : u % (1140 : Nat) = r)
    (cert : ((List.range (1140 : Nat)).any ((fun widthResidue a : Nat => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) a && (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a + widthResidue + (1140 : Nat) - 1) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) a) && decide (5 ≤ (fun a : Nat => List.length (List.filter (fun i => (fun n : Nat => Nat.gcd ((fun n : Nat => (n * (n - 1)) / 2 + 2) (n % (1140 : Nat))) 570 == 1) (a+i)) (List.range 18))) (a + widthResidue + (1140 : Nat) - 18))) r)) = false)
    (orig : 4 ≤ C (u-17) u)
    (strict : ∀ d : Nat, 1 ≤ d → d ≤ u-49 →
      max (C (u-d+1) u) (C (v-d+1) v) < C (u+v-d+1) (u+v) ∧
      C (u-d+1) u < C (v+1) (v+d)) : False := by
  have s₁ := strict 1 (by omega) (by omega)
  have hr₁ : 0 < C (u+v) (u+v) := by
    have h : u+v-1+1 = u+v := by omega
    rw [h] at s₁
    omega
  have hl₁ : 0 < C (v+1) (v+1) := by omega
  have s₁₈ := strict 18 (by omega) (by omega)
  have eqOrig : u-18+1 = u-17 := by omega
  rw [eqOrig] at s₁₈
  have hl₁₈ : 5 ≤ C (v+1) (v+18) := by omega
  have hr₁₈ : 5 ≤ C (u+v-18+1) (u+v) := by omega
  have fl := bound18 (v+1) (by omega)
  have fr := bound18 (u+v-18+1) (by omega)
  have hfl : v+1+17 = v+18 := by omega
  have hfr : u+v-18+1+17 = u+v := by omega
  rw [hfl] at fl
  rw [hfr] at fr
  apply liftObstruction width (by omega) cert (v+1)
  refine ⟨endSlot (by omega) hl₁, ?_, hl₁₈.trans fl, ?_⟩
  · have he : v+1+u-1 = u+v := by omega
    rw [he]
    exact endSlot (by omega) hr₁
  · have he : v+1+u-18 = u+v-18+1 := by omega
    rw [he]
    exact hr₁₈.trans fr

private theorem base1957008 : 4 ≤ C (1957008-17) 1957008 := by
  have h : ({1957002,1956999,1956994,1956991} : Finset Nat) ⊆
      ((Finset.Icc (1957008-17) 1957008).filter fun n => ((n^2-n+4)/2).Prime) := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨by decide, p1914927435503⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1914921564503⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1914911779523⟩
    · exact Finset.mem_filter.mpr ⟨by decide, p1914905908547⟩
  exact (by decide : 4 ≤ ({1957002,1956999,1956994,1956991} : Finset Nat).card).trans
    (Finset.card_le_card h)

/-- The remaining range below width 1,957,008. -/
def H1 : Prop :=
  ∀ u v : Nat, 254988 < u → u < 1957008 → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

/-- The remaining range above width 1,957,008. -/
def H2 : Prop :=
  ∀ u v : Nat, 1957008 < u → u ≤ v →
    u ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) → v ∉ (({49, 67, 75, 79, 82, 83} : Finset Nat) ∪ Finset.Icc 51 64 ∪ Finset.Icc 70 72) →
    (∀ d : Nat, 1 ≤ d → d ≤ u - 49 →
      max (C (u - d + 1) u) (C (v - d + 1) v) < C (u + v - d + 1) (u + v) ∧
      C (u - d + 1) u < C (v + 1) (v + d)) →
    C 1 (u + v) ≤ C 1 u + C 1 v

theorem main : H1 → H2 → OMA.R_mo_388795_R1_H2_R1_H2_R1.H2 := by
  intro lower upper u v hu hv wheelU wheelV strict
  rcases lt_trichotomy u 1957008 with h | h | h
  · exact lower u v hu h hv wheelU wheelV strict
  · subst u
    exact (contradictStrict (by decide) hv residue1957008 shortTable base1957008 strict).elim
  · exact upper u v h hv wheelU wheelV strict

end OMA.R_mo_388795_R1_H2_R1_H2_R1_H2_R1
