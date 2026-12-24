import OMAReductions.R_oeis_a047949_R1_H2_R1
import Mathlib

/-
  Every n with 1502 ≤ n ≤ 1651: some m ≤ n has n - m and n + m prime.
  The leftover is every n > 1651.
-/

namespace OMA.R_oeis_a047949_R1_H2_R1_H2_R1

private theorem exists_1502 : ∃ m : ℕ, m ≤ 1502 ∧ Nat.Prime (1502 - m) ∧ Nat.Prime (1502 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ m : ℕ, m ≤ 1503 ∧ Nat.Prime (1503 - m) ∧ Nat.Prime (1503 + m) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ m : ℕ, m ≤ 1504 ∧ Nat.Prime (1504 - m) ∧ Nat.Prime (1504 + m) :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ m : ℕ, m ≤ 1505 ∧ Nat.Prime (1505 - m) ∧ Nat.Prime (1505 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ m : ℕ, m ≤ 1506 ∧ Nat.Prime (1506 - m) ∧ Nat.Prime (1506 + m) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ m : ℕ, m ≤ 1507 ∧ Nat.Prime (1507 - m) ∧ Nat.Prime (1507 + m) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ m : ℕ, m ≤ 1508 ∧ Nat.Prime (1508 - m) ∧ Nat.Prime (1508 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ m : ℕ, m ≤ 1509 ∧ Nat.Prime (1509 - m) ∧ Nat.Prime (1509 + m) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ m : ℕ, m ≤ 1510 ∧ Nat.Prime (1510 - m) ∧ Nat.Prime (1510 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ m : ℕ, m ≤ 1511 ∧ Nat.Prime (1511 - m) ∧ Nat.Prime (1511 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ m : ℕ, m ≤ 1512 ∧ Nat.Prime (1512 - m) ∧ Nat.Prime (1512 + m) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ m : ℕ, m ≤ 1513 ∧ Nat.Prime (1513 - m) ∧ Nat.Prime (1513 + m) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ m : ℕ, m ≤ 1514 ∧ Nat.Prime (1514 - m) ∧ Nat.Prime (1514 + m) :=
  ⟨87, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ m : ℕ, m ≤ 1515 ∧ Nat.Prime (1515 - m) ∧ Nat.Prime (1515 + m) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ m : ℕ, m ≤ 1516 ∧ Nat.Prime (1516 - m) ∧ Nat.Prime (1516 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ m : ℕ, m ≤ 1517 ∧ Nat.Prime (1517 - m) ∧ Nat.Prime (1517 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ m : ℕ, m ≤ 1518 ∧ Nat.Prime (1518 - m) ∧ Nat.Prime (1518 + m) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ m : ℕ, m ≤ 1519 ∧ Nat.Prime (1519 - m) ∧ Nat.Prime (1519 + m) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ m : ℕ, m ≤ 1520 ∧ Nat.Prime (1520 - m) ∧ Nat.Prime (1520 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ m : ℕ, m ≤ 1521 ∧ Nat.Prime (1521 - m) ∧ Nat.Prime (1521 + m) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ m : ℕ, m ≤ 1522 ∧ Nat.Prime (1522 - m) ∧ Nat.Prime (1522 + m) :=
  ⟨75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ m : ℕ, m ≤ 1523 ∧ Nat.Prime (1523 - m) ∧ Nat.Prime (1523 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ m : ℕ, m ≤ 1524 ∧ Nat.Prime (1524 - m) ∧ Nat.Prime (1524 + m) :=
  ⟨25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ m : ℕ, m ≤ 1525 ∧ Nat.Prime (1525 - m) ∧ Nat.Prime (1525 + m) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ m : ℕ, m ≤ 1526 ∧ Nat.Prime (1526 - m) ∧ Nat.Prime (1526 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ m : ℕ, m ≤ 1527 ∧ Nat.Prime (1527 - m) ∧ Nat.Prime (1527 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ m : ℕ, m ≤ 1528 ∧ Nat.Prime (1528 - m) ∧ Nat.Prime (1528 + m) :=
  ⟨39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ m : ℕ, m ≤ 1529 ∧ Nat.Prime (1529 - m) ∧ Nat.Prime (1529 + m) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ m : ℕ, m ≤ 1530 ∧ Nat.Prime (1530 - m) ∧ Nat.Prime (1530 + m) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ m : ℕ, m ≤ 1531 ∧ Nat.Prime (1531 - m) ∧ Nat.Prime (1531 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ m : ℕ, m ≤ 1532 ∧ Nat.Prime (1532 - m) ∧ Nat.Prime (1532 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ m : ℕ, m ≤ 1533 ∧ Nat.Prime (1533 - m) ∧ Nat.Prime (1533 + m) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ m : ℕ, m ≤ 1534 ∧ Nat.Prime (1534 - m) ∧ Nat.Prime (1534 + m) :=
  ⟨45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ m : ℕ, m ≤ 1535 ∧ Nat.Prime (1535 - m) ∧ Nat.Prime (1535 + m) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ m : ℕ, m ≤ 1536 ∧ Nat.Prime (1536 - m) ∧ Nat.Prime (1536 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ m : ℕ, m ≤ 1537 ∧ Nat.Prime (1537 - m) ∧ Nat.Prime (1537 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ m : ℕ, m ≤ 1538 ∧ Nat.Prime (1538 - m) ∧ Nat.Prime (1538 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ m : ℕ, m ≤ 1539 ∧ Nat.Prime (1539 - m) ∧ Nat.Prime (1539 + m) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ m : ℕ, m ≤ 1540 ∧ Nat.Prime (1540 - m) ∧ Nat.Prime (1540 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ m : ℕ, m ≤ 1541 ∧ Nat.Prime (1541 - m) ∧ Nat.Prime (1541 + m) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ m : ℕ, m ≤ 1542 ∧ Nat.Prime (1542 - m) ∧ Nat.Prime (1542 + m) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ m : ℕ, m ≤ 1543 ∧ Nat.Prime (1543 - m) ∧ Nat.Prime (1543 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ m : ℕ, m ≤ 1544 ∧ Nat.Prime (1544 - m) ∧ Nat.Prime (1544 + m) :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ m : ℕ, m ≤ 1545 ∧ Nat.Prime (1545 - m) ∧ Nat.Prime (1545 + m) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ m : ℕ, m ≤ 1546 ∧ Nat.Prime (1546 - m) ∧ Nat.Prime (1546 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ m : ℕ, m ≤ 1547 ∧ Nat.Prime (1547 - m) ∧ Nat.Prime (1547 + m) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ m : ℕ, m ≤ 1548 ∧ Nat.Prime (1548 - m) ∧ Nat.Prime (1548 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ m : ℕ, m ≤ 1549 ∧ Nat.Prime (1549 - m) ∧ Nat.Prime (1549 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ m : ℕ, m ≤ 1550 ∧ Nat.Prime (1550 - m) ∧ Nat.Prime (1550 + m) :=
  ⟨51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ m : ℕ, m ≤ 1551 ∧ Nat.Prime (1551 - m) ∧ Nat.Prime (1551 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ m : ℕ, m ≤ 1552 ∧ Nat.Prime (1552 - m) ∧ Nat.Prime (1552 + m) :=
  ⟨69, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ m : ℕ, m ≤ 1553 ∧ Nat.Prime (1553 - m) ∧ Nat.Prime (1553 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ m : ℕ, m ≤ 1554 ∧ Nat.Prime (1554 - m) ∧ Nat.Prime (1554 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ m : ℕ, m ≤ 1555 ∧ Nat.Prime (1555 - m) ∧ Nat.Prime (1555 + m) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ m : ℕ, m ≤ 1556 ∧ Nat.Prime (1556 - m) ∧ Nat.Prime (1556 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ m : ℕ, m ≤ 1557 ∧ Nat.Prime (1557 - m) ∧ Nat.Prime (1557 + m) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ m : ℕ, m ≤ 1558 ∧ Nat.Prime (1558 - m) ∧ Nat.Prime (1558 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ m : ℕ, m ≤ 1559 ∧ Nat.Prime (1559 - m) ∧ Nat.Prime (1559 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ m : ℕ, m ≤ 1560 ∧ Nat.Prime (1560 - m) ∧ Nat.Prime (1560 + m) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ m : ℕ, m ≤ 1561 ∧ Nat.Prime (1561 - m) ∧ Nat.Prime (1561 + m) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ m : ℕ, m ≤ 1562 ∧ Nat.Prime (1562 - m) ∧ Nat.Prime (1562 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ m : ℕ, m ≤ 1563 ∧ Nat.Prime (1563 - m) ∧ Nat.Prime (1563 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ m : ℕ, m ≤ 1564 ∧ Nat.Prime (1564 - m) ∧ Nat.Prime (1564 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ m : ℕ, m ≤ 1565 ∧ Nat.Prime (1565 - m) ∧ Nat.Prime (1565 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ m : ℕ, m ≤ 1566 ∧ Nat.Prime (1566 - m) ∧ Nat.Prime (1566 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ m : ℕ, m ≤ 1567 ∧ Nat.Prime (1567 - m) ∧ Nat.Prime (1567 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ m : ℕ, m ≤ 1568 ∧ Nat.Prime (1568 - m) ∧ Nat.Prime (1568 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ m : ℕ, m ≤ 1569 ∧ Nat.Prime (1569 - m) ∧ Nat.Prime (1569 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ m : ℕ, m ≤ 1570 ∧ Nat.Prime (1570 - m) ∧ Nat.Prime (1570 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ m : ℕ, m ≤ 1571 ∧ Nat.Prime (1571 - m) ∧ Nat.Prime (1571 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ m : ℕ, m ≤ 1572 ∧ Nat.Prime (1572 - m) ∧ Nat.Prime (1572 + m) :=
  ⟨29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ m : ℕ, m ≤ 1573 ∧ Nat.Prime (1573 - m) ∧ Nat.Prime (1573 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ m : ℕ, m ≤ 1574 ∧ Nat.Prime (1574 - m) ∧ Nat.Prime (1574 + m) :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ m : ℕ, m ≤ 1575 ∧ Nat.Prime (1575 - m) ∧ Nat.Prime (1575 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ m : ℕ, m ≤ 1576 ∧ Nat.Prime (1576 - m) ∧ Nat.Prime (1576 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ m : ℕ, m ≤ 1577 ∧ Nat.Prime (1577 - m) ∧ Nat.Prime (1577 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ m : ℕ, m ≤ 1578 ∧ Nat.Prime (1578 - m) ∧ Nat.Prime (1578 + m) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ m : ℕ, m ≤ 1579 ∧ Nat.Prime (1579 - m) ∧ Nat.Prime (1579 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ m : ℕ, m ≤ 1580 ∧ Nat.Prime (1580 - m) ∧ Nat.Prime (1580 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ m : ℕ, m ≤ 1581 ∧ Nat.Prime (1581 - m) ∧ Nat.Prime (1581 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ m : ℕ, m ≤ 1582 ∧ Nat.Prime (1582 - m) ∧ Nat.Prime (1582 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ m : ℕ, m ≤ 1583 ∧ Nat.Prime (1583 - m) ∧ Nat.Prime (1583 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ m : ℕ, m ≤ 1584 ∧ Nat.Prime (1584 - m) ∧ Nat.Prime (1584 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ m : ℕ, m ≤ 1585 ∧ Nat.Prime (1585 - m) ∧ Nat.Prime (1585 + m) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ m : ℕ, m ≤ 1586 ∧ Nat.Prime (1586 - m) ∧ Nat.Prime (1586 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ m : ℕ, m ≤ 1587 ∧ Nat.Prime (1587 - m) ∧ Nat.Prime (1587 + m) :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ m : ℕ, m ≤ 1588 ∧ Nat.Prime (1588 - m) ∧ Nat.Prime (1588 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ m : ℕ, m ≤ 1589 ∧ Nat.Prime (1589 - m) ∧ Nat.Prime (1589 + m) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ m : ℕ, m ≤ 1590 ∧ Nat.Prime (1590 - m) ∧ Nat.Prime (1590 + m) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ m : ℕ, m ≤ 1591 ∧ Nat.Prime (1591 - m) ∧ Nat.Prime (1591 + m) :=
  ⟨102, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ m : ℕ, m ≤ 1592 ∧ Nat.Prime (1592 - m) ∧ Nat.Prime (1592 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ m : ℕ, m ≤ 1593 ∧ Nat.Prime (1593 - m) ∧ Nat.Prime (1593 + m) :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ m : ℕ, m ≤ 1594 ∧ Nat.Prime (1594 - m) ∧ Nat.Prime (1594 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ m : ℕ, m ≤ 1595 ∧ Nat.Prime (1595 - m) ∧ Nat.Prime (1595 + m) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ m : ℕ, m ≤ 1596 ∧ Nat.Prime (1596 - m) ∧ Nat.Prime (1596 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ m : ℕ, m ≤ 1597 ∧ Nat.Prime (1597 - m) ∧ Nat.Prime (1597 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ m : ℕ, m ≤ 1598 ∧ Nat.Prime (1598 - m) ∧ Nat.Prime (1598 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ m : ℕ, m ≤ 1599 ∧ Nat.Prime (1599 - m) ∧ Nat.Prime (1599 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ m : ℕ, m ≤ 1600 ∧ Nat.Prime (1600 - m) ∧ Nat.Prime (1600 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ m : ℕ, m ≤ 1601 ∧ Nat.Prime (1601 - m) ∧ Nat.Prime (1601 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ m : ℕ, m ≤ 1602 ∧ Nat.Prime (1602 - m) ∧ Nat.Prime (1602 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ m : ℕ, m ≤ 1603 ∧ Nat.Prime (1603 - m) ∧ Nat.Prime (1603 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ m : ℕ, m ≤ 1604 ∧ Nat.Prime (1604 - m) ∧ Nat.Prime (1604 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ m : ℕ, m ≤ 1605 ∧ Nat.Prime (1605 - m) ∧ Nat.Prime (1605 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ m : ℕ, m ≤ 1606 ∧ Nat.Prime (1606 - m) ∧ Nat.Prime (1606 + m) :=
  ⟨57, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ m : ℕ, m ≤ 1607 ∧ Nat.Prime (1607 - m) ∧ Nat.Prime (1607 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ m : ℕ, m ≤ 1608 ∧ Nat.Prime (1608 - m) ∧ Nat.Prime (1608 + m) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ m : ℕ, m ≤ 1609 ∧ Nat.Prime (1609 - m) ∧ Nat.Prime (1609 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ m : ℕ, m ≤ 1610 ∧ Nat.Prime (1610 - m) ∧ Nat.Prime (1610 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ m : ℕ, m ≤ 1611 ∧ Nat.Prime (1611 - m) ∧ Nat.Prime (1611 + m) :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ m : ℕ, m ≤ 1612 ∧ Nat.Prime (1612 - m) ∧ Nat.Prime (1612 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ m : ℕ, m ≤ 1613 ∧ Nat.Prime (1613 - m) ∧ Nat.Prime (1613 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ m : ℕ, m ≤ 1614 ∧ Nat.Prime (1614 - m) ∧ Nat.Prime (1614 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ m : ℕ, m ≤ 1615 ∧ Nat.Prime (1615 - m) ∧ Nat.Prime (1615 + m) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ m : ℕ, m ≤ 1616 ∧ Nat.Prime (1616 - m) ∧ Nat.Prime (1616 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ m : ℕ, m ≤ 1617 ∧ Nat.Prime (1617 - m) ∧ Nat.Prime (1617 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ m : ℕ, m ≤ 1618 ∧ Nat.Prime (1618 - m) ∧ Nat.Prime (1618 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ m : ℕ, m ≤ 1619 ∧ Nat.Prime (1619 - m) ∧ Nat.Prime (1619 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ m : ℕ, m ≤ 1620 ∧ Nat.Prime (1620 - m) ∧ Nat.Prime (1620 + m) :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ m : ℕ, m ≤ 1621 ∧ Nat.Prime (1621 - m) ∧ Nat.Prime (1621 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ m : ℕ, m ≤ 1622 ∧ Nat.Prime (1622 - m) ∧ Nat.Prime (1622 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ m : ℕ, m ≤ 1623 ∧ Nat.Prime (1623 - m) ∧ Nat.Prime (1623 + m) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ m : ℕ, m ≤ 1624 ∧ Nat.Prime (1624 - m) ∧ Nat.Prime (1624 + m) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ m : ℕ, m ≤ 1625 ∧ Nat.Prime (1625 - m) ∧ Nat.Prime (1625 + m) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ m : ℕ, m ≤ 1626 ∧ Nat.Prime (1626 - m) ∧ Nat.Prime (1626 + m) :=
  ⟨43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ m : ℕ, m ≤ 1627 ∧ Nat.Prime (1627 - m) ∧ Nat.Prime (1627 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ m : ℕ, m ≤ 1628 ∧ Nat.Prime (1628 - m) ∧ Nat.Prime (1628 + m) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ m : ℕ, m ≤ 1629 ∧ Nat.Prime (1629 - m) ∧ Nat.Prime (1629 + m) :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ m : ℕ, m ≤ 1630 ∧ Nat.Prime (1630 - m) ∧ Nat.Prime (1630 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ m : ℕ, m ≤ 1631 ∧ Nat.Prime (1631 - m) ∧ Nat.Prime (1631 + m) :=
  ⟨78, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ m : ℕ, m ≤ 1632 ∧ Nat.Prime (1632 - m) ∧ Nat.Prime (1632 + m) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ m : ℕ, m ≤ 1633 ∧ Nat.Prime (1633 - m) ∧ Nat.Prime (1633 + m) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ m : ℕ, m ≤ 1634 ∧ Nat.Prime (1634 - m) ∧ Nat.Prime (1634 + m) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ m : ℕ, m ≤ 1635 ∧ Nat.Prime (1635 - m) ∧ Nat.Prime (1635 + m) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ m : ℕ, m ≤ 1636 ∧ Nat.Prime (1636 - m) ∧ Nat.Prime (1636 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ m : ℕ, m ≤ 1637 ∧ Nat.Prime (1637 - m) ∧ Nat.Prime (1637 + m) :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ m : ℕ, m ≤ 1638 ∧ Nat.Prime (1638 - m) ∧ Nat.Prime (1638 + m) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ m : ℕ, m ≤ 1639 ∧ Nat.Prime (1639 - m) ∧ Nat.Prime (1639 + m) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ m : ℕ, m ≤ 1640 ∧ Nat.Prime (1640 - m) ∧ Nat.Prime (1640 + m) :=
  ⟨27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ m : ℕ, m ≤ 1641 ∧ Nat.Prime (1641 - m) ∧ Nat.Prime (1641 + m) :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ m : ℕ, m ≤ 1642 ∧ Nat.Prime (1642 - m) ∧ Nat.Prime (1642 + m) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ m : ℕ, m ≤ 1643 ∧ Nat.Prime (1643 - m) ∧ Nat.Prime (1643 + m) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ m : ℕ, m ≤ 1644 ∧ Nat.Prime (1644 - m) ∧ Nat.Prime (1644 + m) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ m : ℕ, m ≤ 1645 ∧ Nat.Prime (1645 - m) ∧ Nat.Prime (1645 + m) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ m : ℕ, m ≤ 1646 ∧ Nat.Prime (1646 - m) ∧ Nat.Prime (1646 + m) :=
  ⟨63, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ m : ℕ, m ≤ 1647 ∧ Nat.Prime (1647 - m) ∧ Nat.Prime (1647 + m) :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ m : ℕ, m ≤ 1648 ∧ Nat.Prime (1648 - m) ∧ Nat.Prime (1648 + m) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ m : ℕ, m ≤ 1649 ∧ Nat.Prime (1649 - m) ∧ Nat.Prime (1649 + m) :=
  ⟨48, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ m : ℕ, m ≤ 1650 ∧ Nat.Prime (1650 - m) ∧ Nat.Prime (1650 + m) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ m : ℕ, m ≤ 1651 ∧ Nat.Prime (1651 - m) ∧ Nat.Prime (1651 + m) :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1502_1521 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 1521) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520
  · exact exists_1521
private theorem exists_block_1522_1541 (n : ℕ) (hlo : 1522 ≤ n) (hhi : n ≤ 1541) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
  · exact exists_1541
private theorem exists_block_1542_1561 (n : ℕ) (hlo : 1542 ≤ n) (hhi : n ≤ 1561) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
  · exact exists_1561
private theorem exists_block_1562_1581 (n : ℕ) (hlo : 1562 ≤ n) (hhi : n ≤ 1581) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
  · exact exists_1581
private theorem exists_block_1582_1601 (n : ℕ) (hlo : 1582 ≤ n) (hhi : n ≤ 1601) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600
  · exact exists_1601
private theorem exists_block_1602_1621 (n : ℕ) (hlo : 1602 ≤ n) (hhi : n ≤ 1621) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
  · exact exists_1620
  · exact exists_1621
private theorem exists_block_1622_1641 (n : ℕ) (hlo : 1622 ≤ n) (hhi : n ≤ 1641) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
  · exact exists_1640
  · exact exists_1641
private theorem exists_block_1642_1651 (n : ℕ) (hlo : 1642 ≤ n) (hhi : n ≤ 1651) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  interval_cases n
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
  · exact exists_1651

private theorem exists_of_range (n : ℕ) (hn : 1501 < n) (hN : n ≤ 1651) :
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  rcases Nat.lt_or_ge n 1522 with h1522 | h1522
  · exact exists_block_1502_1521 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1522)
  rcases Nat.lt_or_ge n 1542 with h1542 | h1542
  · exact exists_block_1522_1541 n h1522 (Nat.lt_succ_iff.mp h1542)
  rcases Nat.lt_or_ge n 1562 with h1562 | h1562
  · exact exists_block_1542_1561 n h1542 (Nat.lt_succ_iff.mp h1562)
  rcases Nat.lt_or_ge n 1582 with h1582 | h1582
  · exact exists_block_1562_1581 n h1562 (Nat.lt_succ_iff.mp h1582)
  rcases Nat.lt_or_ge n 1602 with h1602 | h1602
  · exact exists_block_1582_1601 n h1582 (Nat.lt_succ_iff.mp h1602)
  rcases Nat.lt_or_ge n 1622 with h1622 | h1622
  · exact exists_block_1602_1621 n h1602 (Nat.lt_succ_iff.mp h1622)
  rcases Nat.lt_or_ge n 1642 with h1642 | h1642
  · exact exists_block_1622_1641 n h1622 (Nat.lt_succ_iff.mp h1642)
  exact exists_block_1642_1651 n h1642 hN

def H1 : Prop :=
  ∀ n : ℕ, 1501 < n → n ≤ 1651 → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

def H2 : Prop :=
  ∀ n : ℕ, 1651 < n → ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a047949_R1_H2_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1651 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a047949_R1_H2_R1_H2_R1
