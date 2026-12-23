import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R2
import Mathlib

/-
  Every q with 1494 ≤ q ≤ 1643: if q is a prime ≡ 2 mod 3, some b > 0 has 18b^2 ≢ q mod 5 and q - 18b^2 prime.
  The leftover is every q > 1643.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1

private theorem exists_1494 (hp : Nat.Prime 1494) (hm : 1494 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1494 % 5 ∧ (1494 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1495 (hp : Nat.Prime 1495) (hm : 1495 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1495 % 5 ∧ (1495 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1496 (hp : Nat.Prime 1496) (hm : 1496 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1496 % 5 ∧ (1496 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1497 (hp : Nat.Prime 1497) (hm : 1497 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1497 % 5 ∧ (1497 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1498 (hp : Nat.Prime 1498) (hm : 1498 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1498 % 5 ∧ (1498 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1499 (hp : Nat.Prime 1499) (hm : 1499 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1499 % 5 ∧ (1499 - 18 * b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (hp : Nat.Prime 1500) (hm : 1500 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1500 % 5 ∧ (1500 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1501 (hp : Nat.Prime 1501) (hm : 1501 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1501 % 5 ∧ (1501 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1502 (hp : Nat.Prime 1502) (hm : 1502 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1502 % 5 ∧ (1502 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1503 (hp : Nat.Prime 1503) (hm : 1503 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1503 % 5 ∧ (1503 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1504 (hp : Nat.Prime 1504) (hm : 1504 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1504 % 5 ∧ (1504 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1505 (hp : Nat.Prime 1505) (hm : 1505 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1505 % 5 ∧ (1505 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1506 (hp : Nat.Prime 1506) (hm : 1506 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1506 % 5 ∧ (1506 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1507 (hp : Nat.Prime 1507) (hm : 1507 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1507 % 5 ∧ (1507 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1508 (hp : Nat.Prime 1508) (hm : 1508 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1508 % 5 ∧ (1508 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1509 (hp : Nat.Prime 1509) (hm : 1509 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1509 % 5 ∧ (1509 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1510 (hp : Nat.Prime 1510) (hm : 1510 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1510 % 5 ∧ (1510 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1511 (hp : Nat.Prime 1511) (hm : 1511 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1511 % 5 ∧ (1511 - 18 * b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (hp : Nat.Prime 1512) (hm : 1512 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1512 % 5 ∧ (1512 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1513 (hp : Nat.Prime 1513) (hm : 1513 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1513 % 5 ∧ (1513 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1514 (hp : Nat.Prime 1514) (hm : 1514 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1514 % 5 ∧ (1514 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1515 (hp : Nat.Prime 1515) (hm : 1515 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1515 % 5 ∧ (1515 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1516 (hp : Nat.Prime 1516) (hm : 1516 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1516 % 5 ∧ (1516 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1517 (hp : Nat.Prime 1517) (hm : 1517 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1517 % 5 ∧ (1517 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1518 (hp : Nat.Prime 1518) (hm : 1518 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1518 % 5 ∧ (1518 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1519 (hp : Nat.Prime 1519) (hm : 1519 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1519 % 5 ∧ (1519 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1520 (hp : Nat.Prime 1520) (hm : 1520 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1520 % 5 ∧ (1520 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1521 (hp : Nat.Prime 1521) (hm : 1521 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1521 % 5 ∧ (1521 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1522 (hp : Nat.Prime 1522) (hm : 1522 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1522 % 5 ∧ (1522 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1523 (hp : Nat.Prime 1523) (hm : 1523 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1523 % 5 ∧ (1523 - 18 * b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (hp : Nat.Prime 1524) (hm : 1524 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1524 % 5 ∧ (1524 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1525 (hp : Nat.Prime 1525) (hm : 1525 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1525 % 5 ∧ (1525 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1526 (hp : Nat.Prime 1526) (hm : 1526 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1526 % 5 ∧ (1526 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1527 (hp : Nat.Prime 1527) (hm : 1527 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1527 % 5 ∧ (1527 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1528 (hp : Nat.Prime 1528) (hm : 1528 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1528 % 5 ∧ (1528 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1529 (hp : Nat.Prime 1529) (hm : 1529 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1529 % 5 ∧ (1529 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1530 (hp : Nat.Prime 1530) (hm : 1530 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1530 % 5 ∧ (1530 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1531 (hp : Nat.Prime 1531) (hm : 1531 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1531 % 5 ∧ (1531 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1532 (hp : Nat.Prime 1532) (hm : 1532 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1532 % 5 ∧ (1532 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1533 (hp : Nat.Prime 1533) (hm : 1533 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1533 % 5 ∧ (1533 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1534 (hp : Nat.Prime 1534) (hm : 1534 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1534 % 5 ∧ (1534 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1535 (hp : Nat.Prime 1535) (hm : 1535 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1535 % 5 ∧ (1535 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1536 (hp : Nat.Prime 1536) (hm : 1536 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1536 % 5 ∧ (1536 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1537 (hp : Nat.Prime 1537) (hm : 1537 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1537 % 5 ∧ (1537 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1538 (hp : Nat.Prime 1538) (hm : 1538 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1538 % 5 ∧ (1538 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1539 (hp : Nat.Prime 1539) (hm : 1539 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1539 % 5 ∧ (1539 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1540 (hp : Nat.Prime 1540) (hm : 1540 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1540 % 5 ∧ (1540 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1541 (hp : Nat.Prime 1541) (hm : 1541 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1541 % 5 ∧ (1541 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1542 (hp : Nat.Prime 1542) (hm : 1542 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1542 % 5 ∧ (1542 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1543 (hp : Nat.Prime 1543) (hm : 1543 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1543 % 5 ∧ (1543 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1544 (hp : Nat.Prime 1544) (hm : 1544 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1544 % 5 ∧ (1544 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1545 (hp : Nat.Prime 1545) (hm : 1545 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1545 % 5 ∧ (1545 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1546 (hp : Nat.Prime 1546) (hm : 1546 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1546 % 5 ∧ (1546 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1547 (hp : Nat.Prime 1547) (hm : 1547 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1547 % 5 ∧ (1547 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1548 (hp : Nat.Prime 1548) (hm : 1548 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1548 % 5 ∧ (1548 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1549 (hp : Nat.Prime 1549) (hm : 1549 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1549 % 5 ∧ (1549 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1550 (hp : Nat.Prime 1550) (hm : 1550 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1550 % 5 ∧ (1550 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1551 (hp : Nat.Prime 1551) (hm : 1551 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1551 % 5 ∧ (1551 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1552 (hp : Nat.Prime 1552) (hm : 1552 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1552 % 5 ∧ (1552 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1553 (hp : Nat.Prime 1553) (hm : 1553 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1553 % 5 ∧ (1553 - 18 * b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 (hp : Nat.Prime 1554) (hm : 1554 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1554 % 5 ∧ (1554 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1555 (hp : Nat.Prime 1555) (hm : 1555 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1555 % 5 ∧ (1555 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1556 (hp : Nat.Prime 1556) (hm : 1556 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1556 % 5 ∧ (1556 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1557 (hp : Nat.Prime 1557) (hm : 1557 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1557 % 5 ∧ (1557 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1558 (hp : Nat.Prime 1558) (hm : 1558 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1558 % 5 ∧ (1558 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1559 (hp : Nat.Prime 1559) (hm : 1559 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1559 % 5 ∧ (1559 - 18 * b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 (hp : Nat.Prime 1560) (hm : 1560 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1560 % 5 ∧ (1560 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1561 (hp : Nat.Prime 1561) (hm : 1561 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1561 % 5 ∧ (1561 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1562 (hp : Nat.Prime 1562) (hm : 1562 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1562 % 5 ∧ (1562 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1563 (hp : Nat.Prime 1563) (hm : 1563 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1563 % 5 ∧ (1563 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1564 (hp : Nat.Prime 1564) (hm : 1564 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1564 % 5 ∧ (1564 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1565 (hp : Nat.Prime 1565) (hm : 1565 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1565 % 5 ∧ (1565 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1566 (hp : Nat.Prime 1566) (hm : 1566 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1566 % 5 ∧ (1566 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1567 (hp : Nat.Prime 1567) (hm : 1567 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1567 % 5 ∧ (1567 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1568 (hp : Nat.Prime 1568) (hm : 1568 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1568 % 5 ∧ (1568 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1569 (hp : Nat.Prime 1569) (hm : 1569 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1569 % 5 ∧ (1569 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1570 (hp : Nat.Prime 1570) (hm : 1570 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1570 % 5 ∧ (1570 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1571 (hp : Nat.Prime 1571) (hm : 1571 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1571 % 5 ∧ (1571 - 18 * b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 (hp : Nat.Prime 1572) (hm : 1572 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1572 % 5 ∧ (1572 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1573 (hp : Nat.Prime 1573) (hm : 1573 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1573 % 5 ∧ (1573 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1574 (hp : Nat.Prime 1574) (hm : 1574 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1574 % 5 ∧ (1574 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1575 (hp : Nat.Prime 1575) (hm : 1575 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1575 % 5 ∧ (1575 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1576 (hp : Nat.Prime 1576) (hm : 1576 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1576 % 5 ∧ (1576 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1577 (hp : Nat.Prime 1577) (hm : 1577 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1577 % 5 ∧ (1577 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1578 (hp : Nat.Prime 1578) (hm : 1578 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1578 % 5 ∧ (1578 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1579 (hp : Nat.Prime 1579) (hm : 1579 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1579 % 5 ∧ (1579 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1580 (hp : Nat.Prime 1580) (hm : 1580 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1580 % 5 ∧ (1580 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1581 (hp : Nat.Prime 1581) (hm : 1581 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1581 % 5 ∧ (1581 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1582 (hp : Nat.Prime 1582) (hm : 1582 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1582 % 5 ∧ (1582 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1583 (hp : Nat.Prime 1583) (hm : 1583 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1583 % 5 ∧ (1583 - 18 * b ^ 2).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 (hp : Nat.Prime 1584) (hm : 1584 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1584 % 5 ∧ (1584 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1585 (hp : Nat.Prime 1585) (hm : 1585 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1585 % 5 ∧ (1585 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1586 (hp : Nat.Prime 1586) (hm : 1586 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1586 % 5 ∧ (1586 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1587 (hp : Nat.Prime 1587) (hm : 1587 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1587 % 5 ∧ (1587 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1588 (hp : Nat.Prime 1588) (hm : 1588 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1588 % 5 ∧ (1588 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1589 (hp : Nat.Prime 1589) (hm : 1589 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1589 % 5 ∧ (1589 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1590 (hp : Nat.Prime 1590) (hm : 1590 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1590 % 5 ∧ (1590 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1591 (hp : Nat.Prime 1591) (hm : 1591 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1591 % 5 ∧ (1591 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1592 (hp : Nat.Prime 1592) (hm : 1592 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1592 % 5 ∧ (1592 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1593 (hp : Nat.Prime 1593) (hm : 1593 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1593 % 5 ∧ (1593 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1594 (hp : Nat.Prime 1594) (hm : 1594 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1594 % 5 ∧ (1594 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1595 (hp : Nat.Prime 1595) (hm : 1595 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1595 % 5 ∧ (1595 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1596 (hp : Nat.Prime 1596) (hm : 1596 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1596 % 5 ∧ (1596 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1597 (hp : Nat.Prime 1597) (hm : 1597 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1597 % 5 ∧ (1597 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1598 (hp : Nat.Prime 1598) (hm : 1598 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1598 % 5 ∧ (1598 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1599 (hp : Nat.Prime 1599) (hm : 1599 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1599 % 5 ∧ (1599 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1600 (hp : Nat.Prime 1600) (hm : 1600 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1600 % 5 ∧ (1600 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1601 (hp : Nat.Prime 1601) (hm : 1601 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1601 % 5 ∧ (1601 - 18 * b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (hp : Nat.Prime 1602) (hm : 1602 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1602 % 5 ∧ (1602 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1603 (hp : Nat.Prime 1603) (hm : 1603 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1603 % 5 ∧ (1603 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1604 (hp : Nat.Prime 1604) (hm : 1604 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1604 % 5 ∧ (1604 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1605 (hp : Nat.Prime 1605) (hm : 1605 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1605 % 5 ∧ (1605 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1606 (hp : Nat.Prime 1606) (hm : 1606 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1606 % 5 ∧ (1606 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1607 (hp : Nat.Prime 1607) (hm : 1607 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1607 % 5 ∧ (1607 - 18 * b ^ 2).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 (hp : Nat.Prime 1608) (hm : 1608 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1608 % 5 ∧ (1608 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1609 (hp : Nat.Prime 1609) (hm : 1609 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1609 % 5 ∧ (1609 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1610 (hp : Nat.Prime 1610) (hm : 1610 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1610 % 5 ∧ (1610 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1611 (hp : Nat.Prime 1611) (hm : 1611 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1611 % 5 ∧ (1611 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1612 (hp : Nat.Prime 1612) (hm : 1612 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1612 % 5 ∧ (1612 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1613 (hp : Nat.Prime 1613) (hm : 1613 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1613 % 5 ∧ (1613 - 18 * b ^ 2).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 (hp : Nat.Prime 1614) (hm : 1614 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1614 % 5 ∧ (1614 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1615 (hp : Nat.Prime 1615) (hm : 1615 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1615 % 5 ∧ (1615 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1616 (hp : Nat.Prime 1616) (hm : 1616 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1616 % 5 ∧ (1616 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1617 (hp : Nat.Prime 1617) (hm : 1617 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1617 % 5 ∧ (1617 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1618 (hp : Nat.Prime 1618) (hm : 1618 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1618 % 5 ∧ (1618 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1619 (hp : Nat.Prime 1619) (hm : 1619 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1619 % 5 ∧ (1619 - 18 * b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 (hp : Nat.Prime 1620) (hm : 1620 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1620 % 5 ∧ (1620 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1621 (hp : Nat.Prime 1621) (hm : 1621 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1621 % 5 ∧ (1621 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1622 (hp : Nat.Prime 1622) (hm : 1622 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1622 % 5 ∧ (1622 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1623 (hp : Nat.Prime 1623) (hm : 1623 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1623 % 5 ∧ (1623 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1624 (hp : Nat.Prime 1624) (hm : 1624 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1624 % 5 ∧ (1624 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1625 (hp : Nat.Prime 1625) (hm : 1625 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1625 % 5 ∧ (1625 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1626 (hp : Nat.Prime 1626) (hm : 1626 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1626 % 5 ∧ (1626 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1627 (hp : Nat.Prime 1627) (hm : 1627 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1627 % 5 ∧ (1627 - 18 * b ^ 2).Prime :=
  absurd hm (by decide)
private theorem exists_1628 (hp : Nat.Prime 1628) (hm : 1628 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1628 % 5 ∧ (1628 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1629 (hp : Nat.Prime 1629) (hm : 1629 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1629 % 5 ∧ (1629 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1630 (hp : Nat.Prime 1630) (hm : 1630 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1630 % 5 ∧ (1630 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1631 (hp : Nat.Prime 1631) (hm : 1631 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1631 % 5 ∧ (1631 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1632 (hp : Nat.Prime 1632) (hm : 1632 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1632 % 5 ∧ (1632 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1633 (hp : Nat.Prime 1633) (hm : 1633 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1633 % 5 ∧ (1633 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1634 (hp : Nat.Prime 1634) (hm : 1634 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1634 % 5 ∧ (1634 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1635 (hp : Nat.Prime 1635) (hm : 1635 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1635 % 5 ∧ (1635 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1636 (hp : Nat.Prime 1636) (hm : 1636 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1636 % 5 ∧ (1636 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1637 (hp : Nat.Prime 1637) (hm : 1637 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1637 % 5 ∧ (1637 - 18 * b ^ 2).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 (hp : Nat.Prime 1638) (hm : 1638 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1638 % 5 ∧ (1638 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1639 (hp : Nat.Prime 1639) (hm : 1639 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1639 % 5 ∧ (1639 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1640 (hp : Nat.Prime 1640) (hm : 1640 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1640 % 5 ∧ (1640 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1641 (hp : Nat.Prime 1641) (hm : 1641 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1641 % 5 ∧ (1641 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1642 (hp : Nat.Prime 1642) (hm : 1642 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1642 % 5 ∧ (1642 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_1643 (hp : Nat.Prime 1643) (hm : 1643 % 3 = 2) : ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ 1643 % 5 ∧ (1643 - 18 * b ^ 2).Prime :=
  absurd hp (by norm_num)
private theorem exists_block_1494_1513 (q : ℕ) (hlo : 1494 ≤ q) (hhi : q ≤ 1513) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1494 hp hm
  · exact exists_1495 hp hm
  · exact exists_1496 hp hm
  · exact exists_1497 hp hm
  · exact exists_1498 hp hm
  · exact exists_1499 hp hm
  · exact exists_1500 hp hm
  · exact exists_1501 hp hm
  · exact exists_1502 hp hm
  · exact exists_1503 hp hm
  · exact exists_1504 hp hm
  · exact exists_1505 hp hm
  · exact exists_1506 hp hm
  · exact exists_1507 hp hm
  · exact exists_1508 hp hm
  · exact exists_1509 hp hm
  · exact exists_1510 hp hm
  · exact exists_1511 hp hm
  · exact exists_1512 hp hm
  · exact exists_1513 hp hm
private theorem exists_block_1514_1533 (q : ℕ) (hlo : 1514 ≤ q) (hhi : q ≤ 1533) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1514 hp hm
  · exact exists_1515 hp hm
  · exact exists_1516 hp hm
  · exact exists_1517 hp hm
  · exact exists_1518 hp hm
  · exact exists_1519 hp hm
  · exact exists_1520 hp hm
  · exact exists_1521 hp hm
  · exact exists_1522 hp hm
  · exact exists_1523 hp hm
  · exact exists_1524 hp hm
  · exact exists_1525 hp hm
  · exact exists_1526 hp hm
  · exact exists_1527 hp hm
  · exact exists_1528 hp hm
  · exact exists_1529 hp hm
  · exact exists_1530 hp hm
  · exact exists_1531 hp hm
  · exact exists_1532 hp hm
  · exact exists_1533 hp hm
private theorem exists_block_1534_1553 (q : ℕ) (hlo : 1534 ≤ q) (hhi : q ≤ 1553) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1534 hp hm
  · exact exists_1535 hp hm
  · exact exists_1536 hp hm
  · exact exists_1537 hp hm
  · exact exists_1538 hp hm
  · exact exists_1539 hp hm
  · exact exists_1540 hp hm
  · exact exists_1541 hp hm
  · exact exists_1542 hp hm
  · exact exists_1543 hp hm
  · exact exists_1544 hp hm
  · exact exists_1545 hp hm
  · exact exists_1546 hp hm
  · exact exists_1547 hp hm
  · exact exists_1548 hp hm
  · exact exists_1549 hp hm
  · exact exists_1550 hp hm
  · exact exists_1551 hp hm
  · exact exists_1552 hp hm
  · exact exists_1553 hp hm
private theorem exists_block_1554_1573 (q : ℕ) (hlo : 1554 ≤ q) (hhi : q ≤ 1573) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1554 hp hm
  · exact exists_1555 hp hm
  · exact exists_1556 hp hm
  · exact exists_1557 hp hm
  · exact exists_1558 hp hm
  · exact exists_1559 hp hm
  · exact exists_1560 hp hm
  · exact exists_1561 hp hm
  · exact exists_1562 hp hm
  · exact exists_1563 hp hm
  · exact exists_1564 hp hm
  · exact exists_1565 hp hm
  · exact exists_1566 hp hm
  · exact exists_1567 hp hm
  · exact exists_1568 hp hm
  · exact exists_1569 hp hm
  · exact exists_1570 hp hm
  · exact exists_1571 hp hm
  · exact exists_1572 hp hm
  · exact exists_1573 hp hm
private theorem exists_block_1574_1593 (q : ℕ) (hlo : 1574 ≤ q) (hhi : q ≤ 1593) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1574 hp hm
  · exact exists_1575 hp hm
  · exact exists_1576 hp hm
  · exact exists_1577 hp hm
  · exact exists_1578 hp hm
  · exact exists_1579 hp hm
  · exact exists_1580 hp hm
  · exact exists_1581 hp hm
  · exact exists_1582 hp hm
  · exact exists_1583 hp hm
  · exact exists_1584 hp hm
  · exact exists_1585 hp hm
  · exact exists_1586 hp hm
  · exact exists_1587 hp hm
  · exact exists_1588 hp hm
  · exact exists_1589 hp hm
  · exact exists_1590 hp hm
  · exact exists_1591 hp hm
  · exact exists_1592 hp hm
  · exact exists_1593 hp hm
private theorem exists_block_1594_1613 (q : ℕ) (hlo : 1594 ≤ q) (hhi : q ≤ 1613) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1594 hp hm
  · exact exists_1595 hp hm
  · exact exists_1596 hp hm
  · exact exists_1597 hp hm
  · exact exists_1598 hp hm
  · exact exists_1599 hp hm
  · exact exists_1600 hp hm
  · exact exists_1601 hp hm
  · exact exists_1602 hp hm
  · exact exists_1603 hp hm
  · exact exists_1604 hp hm
  · exact exists_1605 hp hm
  · exact exists_1606 hp hm
  · exact exists_1607 hp hm
  · exact exists_1608 hp hm
  · exact exists_1609 hp hm
  · exact exists_1610 hp hm
  · exact exists_1611 hp hm
  · exact exists_1612 hp hm
  · exact exists_1613 hp hm
private theorem exists_block_1614_1633 (q : ℕ) (hlo : 1614 ≤ q) (hhi : q ≤ 1633) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1614 hp hm
  · exact exists_1615 hp hm
  · exact exists_1616 hp hm
  · exact exists_1617 hp hm
  · exact exists_1618 hp hm
  · exact exists_1619 hp hm
  · exact exists_1620 hp hm
  · exact exists_1621 hp hm
  · exact exists_1622 hp hm
  · exact exists_1623 hp hm
  · exact exists_1624 hp hm
  · exact exists_1625 hp hm
  · exact exists_1626 hp hm
  · exact exists_1627 hp hm
  · exact exists_1628 hp hm
  · exact exists_1629 hp hm
  · exact exists_1630 hp hm
  · exact exists_1631 hp hm
  · exact exists_1632 hp hm
  · exact exists_1633 hp hm
private theorem exists_block_1634_1643 (q : ℕ) (hlo : 1634 ≤ q) (hhi : q ≤ 1643) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  interval_cases q
  · exact exists_1634 hp hm
  · exact exists_1635 hp hm
  · exact exists_1636 hp hm
  · exact exists_1637 hp hm
  · exact exists_1638 hp hm
  · exact exists_1639 hp hm
  · exact exists_1640 hp hm
  · exact exists_1641 hp hm
  · exact exists_1642 hp hm
  · exact exists_1643 hp hm

private theorem exists_of_range (q : ℕ) (hn : 1493 < q) (hN : q ≤ 1643) (hp : q.Prime) (hm : q % 3 = 2) :
    ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime := by
  rcases Nat.lt_or_ge q 1514 with h1514 | h1514
  · exact exists_block_1494_1513 q (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1514) hp hm
  rcases Nat.lt_or_ge q 1534 with h1534 | h1534
  · exact exists_block_1514_1533 q h1514 (Nat.lt_succ_iff.mp h1534) hp hm
  rcases Nat.lt_or_ge q 1554 with h1554 | h1554
  · exact exists_block_1534_1553 q h1534 (Nat.lt_succ_iff.mp h1554) hp hm
  rcases Nat.lt_or_ge q 1574 with h1574 | h1574
  · exact exists_block_1554_1573 q h1554 (Nat.lt_succ_iff.mp h1574) hp hm
  rcases Nat.lt_or_ge q 1594 with h1594 | h1594
  · exact exists_block_1574_1593 q h1574 (Nat.lt_succ_iff.mp h1594) hp hm
  rcases Nat.lt_or_ge q 1614 with h1614 | h1614
  · exact exists_block_1594_1613 q h1594 (Nat.lt_succ_iff.mp h1614) hp hm
  rcases Nat.lt_or_ge q 1634 with h1634 | h1634
  · exact exists_block_1614_1633 q h1614 (Nat.lt_succ_iff.mp h1634) hp hm
  exact exists_block_1634_1643 q h1634 hN hp hm

def H1 : Prop :=
  ∀ q : ℕ, 1493 < q → q ≤ 1643 → q.Prime → q % 3 = 2 → ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime

def H2 : Prop :=
  ∀ q : ℕ, 1643 < q → q.Prime → q % 3 = 2 → (¬ ∃ b : ℕ, 0 < b ∧ q = 3 + 2 * b ^ 2) → (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) → ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime

theorem H1_holds : H1 := by
  intro q hn hN hp hm
  exact exists_of_range q hn hN hp hm

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2.H2 := by
  intro h1 h2 q hp hl hm hx hy
  rcases Nat.lt_or_ge 1643 q with h | h
  · exact h2 q h hp hm hx hy
  · exact h1 q hl h hp hm

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1
