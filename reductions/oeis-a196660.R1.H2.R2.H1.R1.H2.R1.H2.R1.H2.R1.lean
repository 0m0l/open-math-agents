import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.H2.R1 at n = 1621 (cases in [1472, 1621]). -/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_1472 (ho : Odd 1472) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1472) ∣ p + 1 ∧ p < 1472 * 1472 :=
  by exact absurd ho (by decide)
private theorem exists_1473 (ho : Odd 1473) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1473) ∣ p + 1 ∧ p < 1473 * 1473 :=
  ⟨8837, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1474 (ho : Odd 1474) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1474) ∣ p + 1 ∧ p < 1474 * 1474 :=
  by exact absurd ho (by decide)
private theorem exists_1475 (ho : Odd 1475) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1475) ∣ p + 1 ∧ p < 1475 * 1475 :=
  ⟨8849, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1476 (ho : Odd 1476) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1476) ∣ p + 1 ∧ p < 1476 * 1476 :=
  by exact absurd ho (by decide)
private theorem exists_1477 (ho : Odd 1477) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1477) ∣ p + 1 ∧ p < 1477 * 1477 :=
  ⟨2953, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1478 (ho : Odd 1478) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1478) ∣ p + 1 ∧ p < 1478 * 1478 :=
  by exact absurd ho (by decide)
private theorem exists_1479 (ho : Odd 1479) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1479) ∣ p + 1 ∧ p < 1479 * 1479 :=
  ⟨2957, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1480 (ho : Odd 1480) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1480) ∣ p + 1 ∧ p < 1480 * 1480 :=
  by exact absurd ho (by decide)
private theorem exists_1481 (ho : Odd 1481) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1481) ∣ p + 1 ∧ p < 1481 * 1481 :=
  ⟨5923, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1482 (ho : Odd 1482) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1482) ∣ p + 1 ∧ p < 1482 * 1482 :=
  by exact absurd ho (by decide)
private theorem exists_1483 (ho : Odd 1483) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1483) ∣ p + 1 ∧ p < 1483 * 1483 :=
  ⟨11863, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1484 (ho : Odd 1484) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1484) ∣ p + 1 ∧ p < 1484 * 1484 :=
  by exact absurd ho (by decide)
private theorem exists_1485 (ho : Odd 1485) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1485) ∣ p + 1 ∧ p < 1485 * 1485 :=
  ⟨2969, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1486 (ho : Odd 1486) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1486) ∣ p + 1 ∧ p < 1486 * 1486 :=
  by exact absurd ho (by decide)
private theorem exists_1487 (ho : Odd 1487) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1487) ∣ p + 1 ∧ p < 1487 * 1487 :=
  ⟨14869, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1488 (ho : Odd 1488) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1488) ∣ p + 1 ∧ p < 1488 * 1488 :=
  by exact absurd ho (by decide)
private theorem exists_1489 (ho : Odd 1489) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1489) ∣ p + 1 ∧ p < 1489 * 1489 :=
  ⟨8933, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1490 (ho : Odd 1490) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1490) ∣ p + 1 ∧ p < 1490 * 1490 :=
  by exact absurd ho (by decide)
private theorem exists_1491 (ho : Odd 1491) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1491) ∣ p + 1 ∧ p < 1491 * 1491 :=
  ⟨11927, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1492 (ho : Odd 1492) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1492) ∣ p + 1 ∧ p < 1492 * 1492 :=
  by exact absurd ho (by decide)
private theorem exists_1493 (ho : Odd 1493) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1493) ∣ p + 1 ∧ p < 1493 * 1493 :=
  ⟨14929, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1494 (ho : Odd 1494) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1494) ∣ p + 1 ∧ p < 1494 * 1494 :=
  by exact absurd ho (by decide)
private theorem exists_1495 (ho : Odd 1495) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1495) ∣ p + 1 ∧ p < 1495 * 1495 :=
  ⟨8969, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1496 (ho : Odd 1496) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1496) ∣ p + 1 ∧ p < 1496 * 1496 :=
  by exact absurd ho (by decide)
private theorem exists_1497 (ho : Odd 1497) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1497) ∣ p + 1 ∧ p < 1497 * 1497 :=
  ⟨5987, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1498 (ho : Odd 1498) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1498) ∣ p + 1 ∧ p < 1498 * 1498 :=
  by exact absurd ho (by decide)
private theorem exists_1499 (ho : Odd 1499) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1499) ∣ p + 1 ∧ p < 1499 * 1499 :=
  ⟨17987, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1500 (ho : Odd 1500) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1500) ∣ p + 1 ∧ p < 1500 * 1500 :=
  by exact absurd ho (by decide)
private theorem exists_1501 (ho : Odd 1501) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1501) ∣ p + 1 ∧ p < 1501 * 1501 :=
  ⟨3001, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1502 (ho : Odd 1502) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1502) ∣ p + 1 ∧ p < 1502 * 1502 :=
  by exact absurd ho (by decide)
private theorem exists_1503 (ho : Odd 1503) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1503) ∣ p + 1 ∧ p < 1503 * 1503 :=
  ⟨6011, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1504 (ho : Odd 1504) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1504) ∣ p + 1 ∧ p < 1504 * 1504 :=
  by exact absurd ho (by decide)
private theorem exists_1505 (ho : Odd 1505) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1505) ∣ p + 1 ∧ p < 1505 * 1505 :=
  ⟨9029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1506 (ho : Odd 1506) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1506) ∣ p + 1 ∧ p < 1506 * 1506 :=
  by exact absurd ho (by decide)
private theorem exists_1507 (ho : Odd 1507) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1507) ∣ p + 1 ∧ p < 1507 * 1507 :=
  ⟨9041, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1508 (ho : Odd 1508) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1508) ∣ p + 1 ∧ p < 1508 * 1508 :=
  by exact absurd ho (by decide)
private theorem exists_1509 (ho : Odd 1509) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1509) ∣ p + 1 ∧ p < 1509 * 1509 :=
  ⟨12071, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1510 (ho : Odd 1510) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1510) ∣ p + 1 ∧ p < 1510 * 1510 :=
  by exact absurd ho (by decide)
private theorem exists_1511 (ho : Odd 1511) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1511) ∣ p + 1 ∧ p < 1511 * 1511 :=
  ⟨6043, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1512 (ho : Odd 1512) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1512) ∣ p + 1 ∧ p < 1512 * 1512 :=
  by exact absurd ho (by decide)
private theorem exists_1513 (ho : Odd 1513) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1513) ∣ p + 1 ∧ p < 1513 * 1513 :=
  ⟨30259, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1514 (ho : Odd 1514) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1514) ∣ p + 1 ∧ p < 1514 * 1514 :=
  by exact absurd ho (by decide)
private theorem exists_1515 (ho : Odd 1515) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1515) ∣ p + 1 ∧ p < 1515 * 1515 :=
  ⟨12119, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1516 (ho : Odd 1516) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1516) ∣ p + 1 ∧ p < 1516 * 1516 :=
  by exact absurd ho (by decide)
private theorem exists_1517 (ho : Odd 1517) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1517) ∣ p + 1 ∧ p < 1517 * 1517 :=
  ⟨6067, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1518 (ho : Odd 1518) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1518) ∣ p + 1 ∧ p < 1518 * 1518 :=
  by exact absurd ho (by decide)
private theorem exists_1519 (ho : Odd 1519) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1519) ∣ p + 1 ∧ p < 1519 * 1519 :=
  ⟨3037, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1520 (ho : Odd 1520) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1520) ∣ p + 1 ∧ p < 1520 * 1520 :=
  by exact absurd ho (by decide)
private theorem exists_1521 (ho : Odd 1521) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1521) ∣ p + 1 ∧ p < 1521 * 1521 :=
  ⟨3041, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1522 (ho : Odd 1522) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1522) ∣ p + 1 ∧ p < 1522 * 1522 :=
  by exact absurd ho (by decide)
private theorem exists_1523 (ho : Odd 1523) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1523) ∣ p + 1 ∧ p < 1523 * 1523 :=
  ⟨6091, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1524 (ho : Odd 1524) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1524) ∣ p + 1 ∧ p < 1524 * 1524 :=
  by exact absurd ho (by decide)
private theorem exists_1525 (ho : Odd 1525) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1525) ∣ p + 1 ∧ p < 1525 * 1525 :=
  ⟨3049, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1526 (ho : Odd 1526) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1526) ∣ p + 1 ∧ p < 1526 * 1526 :=
  by exact absurd ho (by decide)
private theorem exists_1527 (ho : Odd 1527) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1527) ∣ p + 1 ∧ p < 1527 * 1527 :=
  ⟨9161, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1528 (ho : Odd 1528) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1528) ∣ p + 1 ∧ p < 1528 * 1528 :=
  by exact absurd ho (by decide)
private theorem exists_1529 (ho : Odd 1529) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1529) ∣ p + 1 ∧ p < 1529 * 1529 :=
  ⟨9173, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1530 (ho : Odd 1530) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1530) ∣ p + 1 ∧ p < 1530 * 1530 :=
  by exact absurd ho (by decide)
private theorem exists_1531 (ho : Odd 1531) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1531) ∣ p + 1 ∧ p < 1531 * 1531 :=
  ⟨3061, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1532 (ho : Odd 1532) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1532) ∣ p + 1 ∧ p < 1532 * 1532 :=
  by exact absurd ho (by decide)
private theorem exists_1533 (ho : Odd 1533) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1533) ∣ p + 1 ∧ p < 1533 * 1533 :=
  ⟨6131, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1534 (ho : Odd 1534) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1534) ∣ p + 1 ∧ p < 1534 * 1534 :=
  by exact absurd ho (by decide)
private theorem exists_1535 (ho : Odd 1535) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1535) ∣ p + 1 ∧ p < 1535 * 1535 :=
  ⟨9209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1536 (ho : Odd 1536) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1536) ∣ p + 1 ∧ p < 1536 * 1536 :=
  by exact absurd ho (by decide)
private theorem exists_1537 (ho : Odd 1537) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1537) ∣ p + 1 ∧ p < 1537 * 1537 :=
  ⟨9221, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1538 (ho : Odd 1538) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1538) ∣ p + 1 ∧ p < 1538 * 1538 :=
  by exact absurd ho (by decide)
private theorem exists_1539 (ho : Odd 1539) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1539) ∣ p + 1 ∧ p < 1539 * 1539 :=
  ⟨24623, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1540 (ho : Odd 1540) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1540) ∣ p + 1 ∧ p < 1540 * 1540 :=
  by exact absurd ho (by decide)
private theorem exists_1541 (ho : Odd 1541) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1541) ∣ p + 1 ∧ p < 1541 * 1541 :=
  ⟨6163, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1542 (ho : Odd 1542) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1542) ∣ p + 1 ∧ p < 1542 * 1542 :=
  by exact absurd ho (by decide)
private theorem exists_1543 (ho : Odd 1543) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1543) ∣ p + 1 ∧ p < 1543 * 1543 :=
  ⟨9257, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1544 (ho : Odd 1544) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1544) ∣ p + 1 ∧ p < 1544 * 1544 :=
  by exact absurd ho (by decide)
private theorem exists_1545 (ho : Odd 1545) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1545) ∣ p + 1 ∧ p < 1545 * 1545 :=
  ⟨3089, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1546 (ho : Odd 1546) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1546) ∣ p + 1 ∧ p < 1546 * 1546 :=
  by exact absurd ho (by decide)
private theorem exists_1547 (ho : Odd 1547) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1547) ∣ p + 1 ∧ p < 1547 * 1547 :=
  ⟨9281, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1548 (ho : Odd 1548) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1548) ∣ p + 1 ∧ p < 1548 * 1548 :=
  by exact absurd ho (by decide)
private theorem exists_1549 (ho : Odd 1549) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1549) ∣ p + 1 ∧ p < 1549 * 1549 :=
  ⟨9293, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1550 (ho : Odd 1550) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1550) ∣ p + 1 ∧ p < 1550 * 1550 :=
  by exact absurd ho (by decide)
private theorem exists_1551 (ho : Odd 1551) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1551) ∣ p + 1 ∧ p < 1551 * 1551 :=
  ⟨6203, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1552 (ho : Odd 1552) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1552) ∣ p + 1 ∧ p < 1552 * 1552 :=
  by exact absurd ho (by decide)
private theorem exists_1553 (ho : Odd 1553) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1553) ∣ p + 1 ∧ p < 1553 * 1553 :=
  ⟨6211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1554 (ho : Odd 1554) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1554) ∣ p + 1 ∧ p < 1554 * 1554 :=
  by exact absurd ho (by decide)
private theorem exists_1555 (ho : Odd 1555) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1555) ∣ p + 1 ∧ p < 1555 * 1555 :=
  ⟨3109, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1556 (ho : Odd 1556) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1556) ∣ p + 1 ∧ p < 1556 * 1556 :=
  by exact absurd ho (by decide)
private theorem exists_1557 (ho : Odd 1557) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1557) ∣ p + 1 ∧ p < 1557 * 1557 :=
  ⟨9341, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1558 (ho : Odd 1558) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1558) ∣ p + 1 ∧ p < 1558 * 1558 :=
  by exact absurd ho (by decide)
private theorem exists_1559 (ho : Odd 1559) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1559) ∣ p + 1 ∧ p < 1559 * 1559 :=
  ⟨24943, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1560 (ho : Odd 1560) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1560) ∣ p + 1 ∧ p < 1560 * 1560 :=
  by exact absurd ho (by decide)
private theorem exists_1561 (ho : Odd 1561) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1561) ∣ p + 1 ∧ p < 1561 * 1561 :=
  ⟨3121, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1562 (ho : Odd 1562) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1562) ∣ p + 1 ∧ p < 1562 * 1562 :=
  by exact absurd ho (by decide)
private theorem exists_1563 (ho : Odd 1563) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1563) ∣ p + 1 ∧ p < 1563 * 1563 :=
  ⟨9377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1564 (ho : Odd 1564) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1564) ∣ p + 1 ∧ p < 1564 * 1564 :=
  by exact absurd ho (by decide)
private theorem exists_1565 (ho : Odd 1565) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1565) ∣ p + 1 ∧ p < 1565 * 1565 :=
  ⟨15649, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1566 (ho : Odd 1566) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1566) ∣ p + 1 ∧ p < 1566 * 1566 :=
  by exact absurd ho (by decide)
private theorem exists_1567 (ho : Odd 1567) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1567) ∣ p + 1 ∧ p < 1567 * 1567 :=
  ⟨18803, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1568 (ho : Odd 1568) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1568) ∣ p + 1 ∧ p < 1568 * 1568 :=
  by exact absurd ho (by decide)
private theorem exists_1569 (ho : Odd 1569) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1569) ∣ p + 1 ∧ p < 1569 * 1569 :=
  ⟨3137, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1570 (ho : Odd 1570) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1570) ∣ p + 1 ∧ p < 1570 * 1570 :=
  by exact absurd ho (by decide)
private theorem exists_1571 (ho : Odd 1571) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1571) ∣ p + 1 ∧ p < 1571 * 1571 :=
  ⟨28277, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1572 (ho : Odd 1572) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1572) ∣ p + 1 ∧ p < 1572 * 1572 :=
  by exact absurd ho (by decide)
private theorem exists_1573 (ho : Odd 1573) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1573) ∣ p + 1 ∧ p < 1573 * 1573 :=
  ⟨9437, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1574 (ho : Odd 1574) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1574) ∣ p + 1 ∧ p < 1574 * 1574 :=
  by exact absurd ho (by decide)
private theorem exists_1575 (ho : Odd 1575) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1575) ∣ p + 1 ∧ p < 1575 * 1575 :=
  ⟨6299, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1576 (ho : Odd 1576) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1576) ∣ p + 1 ∧ p < 1576 * 1576 :=
  by exact absurd ho (by decide)
private theorem exists_1577 (ho : Odd 1577) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1577) ∣ p + 1 ∧ p < 1577 * 1577 :=
  ⟨9461, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1578 (ho : Odd 1578) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1578) ∣ p + 1 ∧ p < 1578 * 1578 :=
  by exact absurd ho (by decide)
private theorem exists_1579 (ho : Odd 1579) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1579) ∣ p + 1 ∧ p < 1579 * 1579 :=
  ⟨9473, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1580 (ho : Odd 1580) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1580) ∣ p + 1 ∧ p < 1580 * 1580 :=
  by exact absurd ho (by decide)
private theorem exists_1581 (ho : Odd 1581) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1581) ∣ p + 1 ∧ p < 1581 * 1581 :=
  ⟨6323, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1582 (ho : Odd 1582) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1582) ∣ p + 1 ∧ p < 1582 * 1582 :=
  by exact absurd ho (by decide)
private theorem exists_1583 (ho : Odd 1583) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1583) ∣ p + 1 ∧ p < 1583 * 1583 :=
  ⟨9497, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1584 (ho : Odd 1584) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1584) ∣ p + 1 ∧ p < 1584 * 1584 :=
  by exact absurd ho (by decide)
private theorem exists_1585 (ho : Odd 1585) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1585) ∣ p + 1 ∧ p < 1585 * 1585 :=
  ⟨3169, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1586 (ho : Odd 1586) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1586) ∣ p + 1 ∧ p < 1586 * 1586 :=
  by exact absurd ho (by decide)
private theorem exists_1587 (ho : Odd 1587) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1587) ∣ p + 1 ∧ p < 1587 * 1587 :=
  ⟨9521, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1588 (ho : Odd 1588) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1588) ∣ p + 1 ∧ p < 1588 * 1588 :=
  by exact absurd ho (by decide)
private theorem exists_1589 (ho : Odd 1589) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1589) ∣ p + 1 ∧ p < 1589 * 1589 :=
  ⟨9533, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1590 (ho : Odd 1590) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1590) ∣ p + 1 ∧ p < 1590 * 1590 :=
  by exact absurd ho (by decide)
private theorem exists_1591 (ho : Odd 1591) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1591) ∣ p + 1 ∧ p < 1591 * 1591 :=
  ⟨3181, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1592 (ho : Odd 1592) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1592) ∣ p + 1 ∧ p < 1592 * 1592 :=
  by exact absurd ho (by decide)
private theorem exists_1593 (ho : Odd 1593) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1593) ∣ p + 1 ∧ p < 1593 * 1593 :=
  ⟨12743, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1594 (ho : Odd 1594) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1594) ∣ p + 1 ∧ p < 1594 * 1594 :=
  by exact absurd ho (by decide)
private theorem exists_1595 (ho : Odd 1595) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1595) ∣ p + 1 ∧ p < 1595 * 1595 :=
  ⟨6379, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1596 (ho : Odd 1596) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1596) ∣ p + 1 ∧ p < 1596 * 1596 :=
  by exact absurd ho (by decide)
private theorem exists_1597 (ho : Odd 1597) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1597) ∣ p + 1 ∧ p < 1597 * 1597 :=
  ⟨19163, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1598 (ho : Odd 1598) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1598) ∣ p + 1 ∧ p < 1598 * 1598 :=
  by exact absurd ho (by decide)
private theorem exists_1599 (ho : Odd 1599) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1599) ∣ p + 1 ∧ p < 1599 * 1599 :=
  ⟨12791, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1600 (ho : Odd 1600) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1600) ∣ p + 1 ∧ p < 1600 * 1600 :=
  by exact absurd ho (by decide)
private theorem exists_1601 (ho : Odd 1601) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1601) ∣ p + 1 ∧ p < 1601 * 1601 :=
  ⟨19211, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1602 (ho : Odd 1602) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1602) ∣ p + 1 ∧ p < 1602 * 1602 :=
  by exact absurd ho (by decide)
private theorem exists_1603 (ho : Odd 1603) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1603) ∣ p + 1 ∧ p < 1603 * 1603 :=
  ⟨12823, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1604 (ho : Odd 1604) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1604) ∣ p + 1 ∧ p < 1604 * 1604 :=
  by exact absurd ho (by decide)
private theorem exists_1605 (ho : Odd 1605) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1605) ∣ p + 1 ∧ p < 1605 * 1605 :=
  ⟨3209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1606 (ho : Odd 1606) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1606) ∣ p + 1 ∧ p < 1606 * 1606 :=
  by exact absurd ho (by decide)
private theorem exists_1607 (ho : Odd 1607) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1607) ∣ p + 1 ∧ p < 1607 * 1607 :=
  ⟨6427, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1608 (ho : Odd 1608) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1608) ∣ p + 1 ∧ p < 1608 * 1608 :=
  by exact absurd ho (by decide)
private theorem exists_1609 (ho : Odd 1609) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1609) ∣ p + 1 ∧ p < 1609 * 1609 :=
  ⟨3217, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1610 (ho : Odd 1610) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1610) ∣ p + 1 ∧ p < 1610 * 1610 :=
  by exact absurd ho (by decide)
private theorem exists_1611 (ho : Odd 1611) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1611) ∣ p + 1 ∧ p < 1611 * 1611 :=
  ⟨3221, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1612 (ho : Odd 1612) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1612) ∣ p + 1 ∧ p < 1612 * 1612 :=
  by exact absurd ho (by decide)
private theorem exists_1613 (ho : Odd 1613) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1613) ∣ p + 1 ∧ p < 1613 * 1613 :=
  ⟨6451, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1614 (ho : Odd 1614) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1614) ∣ p + 1 ∧ p < 1614 * 1614 :=
  by exact absurd ho (by decide)
private theorem exists_1615 (ho : Odd 1615) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1615) ∣ p + 1 ∧ p < 1615 * 1615 :=
  ⟨3229, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1616 (ho : Odd 1616) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1616) ∣ p + 1 ∧ p < 1616 * 1616 :=
  by exact absurd ho (by decide)
private theorem exists_1617 (ho : Odd 1617) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1617) ∣ p + 1 ∧ p < 1617 * 1617 :=
  ⟨19403, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1618 (ho : Odd 1618) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1618) ∣ p + 1 ∧ p < 1618 * 1618 :=
  by exact absurd ho (by decide)
private theorem exists_1619 (ho : Odd 1619) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1619) ∣ p + 1 ∧ p < 1619 * 1619 :=
  ⟨16189, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1620 (ho : Odd 1620) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1620) ∣ p + 1 ∧ p < 1620 * 1620 :=
  by exact absurd ho (by decide)
private theorem exists_1621 (ho : Odd 1621) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1621) ∣ p + 1 ∧ p < 1621 * 1621 :=
  ⟨12967, (by norm_num), by norm_num, by norm_num⟩

private theorem block_1472_1496 (n : ℕ) (hlo : 1472 ≤ n) (hhi : n ≤ 1496) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
  · exact exists_1485 h0
  · exact exists_1486 h0
  · exact exists_1487 h0
  · exact exists_1488 h0
  · exact exists_1489 h0
  · exact exists_1490 h0
  · exact exists_1491 h0
  · exact exists_1492 h0
  · exact exists_1493 h0
  · exact exists_1494 h0
  · exact exists_1495 h0
  · exact exists_1496 h0
private theorem block_1497_1521 (n : ℕ) (hlo : 1497 ≤ n) (hhi : n ≤ 1521) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1497 h0
  · exact exists_1498 h0
  · exact exists_1499 h0
  · exact exists_1500 h0
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
  · exact exists_1510 h0
  · exact exists_1511 h0
  · exact exists_1512 h0
  · exact exists_1513 h0
  · exact exists_1514 h0
  · exact exists_1515 h0
  · exact exists_1516 h0
  · exact exists_1517 h0
  · exact exists_1518 h0
  · exact exists_1519 h0
  · exact exists_1520 h0
  · exact exists_1521 h0
private theorem block_1522_1546 (n : ℕ) (hlo : 1522 ≤ n) (hhi : n ≤ 1546) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1522 h0
  · exact exists_1523 h0
  · exact exists_1524 h0
  · exact exists_1525 h0
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
  · exact exists_1532 h0
  · exact exists_1533 h0
  · exact exists_1534 h0
  · exact exists_1535 h0
  · exact exists_1536 h0
  · exact exists_1537 h0
  · exact exists_1538 h0
  · exact exists_1539 h0
  · exact exists_1540 h0
  · exact exists_1541 h0
  · exact exists_1542 h0
  · exact exists_1543 h0
  · exact exists_1544 h0
  · exact exists_1545 h0
  · exact exists_1546 h0
private theorem block_1547_1571 (n : ℕ) (hlo : 1547 ≤ n) (hhi : n ≤ 1571) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1547 h0
  · exact exists_1548 h0
  · exact exists_1549 h0
  · exact exists_1550 h0
  · exact exists_1551 h0
  · exact exists_1552 h0
  · exact exists_1553 h0
  · exact exists_1554 h0
  · exact exists_1555 h0
  · exact exists_1556 h0
  · exact exists_1557 h0
  · exact exists_1558 h0
  · exact exists_1559 h0
  · exact exists_1560 h0
  · exact exists_1561 h0
  · exact exists_1562 h0
  · exact exists_1563 h0
  · exact exists_1564 h0
  · exact exists_1565 h0
  · exact exists_1566 h0
  · exact exists_1567 h0
  · exact exists_1568 h0
  · exact exists_1569 h0
  · exact exists_1570 h0
  · exact exists_1571 h0
private theorem block_1572_1596 (n : ℕ) (hlo : 1572 ≤ n) (hhi : n ≤ 1596) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1572 h0
  · exact exists_1573 h0
  · exact exists_1574 h0
  · exact exists_1575 h0
  · exact exists_1576 h0
  · exact exists_1577 h0
  · exact exists_1578 h0
  · exact exists_1579 h0
  · exact exists_1580 h0
  · exact exists_1581 h0
  · exact exists_1582 h0
  · exact exists_1583 h0
  · exact exists_1584 h0
  · exact exists_1585 h0
  · exact exists_1586 h0
  · exact exists_1587 h0
  · exact exists_1588 h0
  · exact exists_1589 h0
  · exact exists_1590 h0
  · exact exists_1591 h0
  · exact exists_1592 h0
  · exact exists_1593 h0
  · exact exists_1594 h0
  · exact exists_1595 h0
  · exact exists_1596 h0
private theorem block_1597_1621 (n : ℕ) (hlo : 1597 ≤ n) (hhi : n ≤ 1621) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1597 h0
  · exact exists_1598 h0
  · exact exists_1599 h0
  · exact exists_1600 h0
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
  · exact exists_1606 h0
  · exact exists_1607 h0
  · exact exists_1608 h0
  · exact exists_1609 h0
  · exact exists_1610 h0
  · exact exists_1611 h0
  · exact exists_1612 h0
  · exact exists_1613 h0
  · exact exists_1614 h0
  · exact exists_1615 h0
  · exact exists_1616 h0
  · exact exists_1617 h0
  · exact exists_1618 h0
  · exact exists_1619 h0
  · exact exists_1620 h0
  · exact exists_1621 h0

private theorem of_range (n : ℕ) (hlo : 1472 ≤ n) (hN : n ≤ 1621) (h0 : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 1497 with h1497 | h1497
  · exact block_1472_1496 n hlo (Nat.lt_succ_iff.mp h1497) h0
  rcases Nat.lt_or_ge n 1522 with h1522 | h1522
  · exact block_1497_1521 n h1497 (Nat.lt_succ_iff.mp h1522) h0
  rcases Nat.lt_or_ge n 1547 with h1547 | h1547
  · exact block_1522_1546 n h1522 (Nat.lt_succ_iff.mp h1547) h0
  rcases Nat.lt_or_ge n 1572 with h1572 | h1572
  · exact block_1547_1571 n h1547 (Nat.lt_succ_iff.mp h1572) h0
  rcases Nat.lt_or_ge n 1597 with h1597 | h1597
  · exact block_1572_1596 n h1572 (Nat.lt_succ_iff.mp h1597) h0
  exact block_1597_1621 n h1597 hN h0

def H1 : Prop := ∀ n : ℕ, 1471 < n → n ≤ 1621 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop := ∀ n : ℕ, 1621 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1472 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1621
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
