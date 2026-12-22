import OMAReductions.R_oeis_a077767_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 1550 < n ≤ 1700: there is a prime p with n^2 < p < (n+1)^2.
  The leftover is every n > 1700.
-/

namespace OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1

private theorem exists_1551 : ∃ p : ℕ, p.Prime ∧ 1551 ^ 2 < p ∧ p < (1551 + 1) ^ 2 :=
  ⟨2405621, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ p : ℕ, p.Prime ∧ 1552 ^ 2 < p ∧ p < (1552 + 1) ^ 2 :=
  ⟨2408723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ p : ℕ, p.Prime ∧ 1553 ^ 2 < p ∧ p < (1553 + 1) ^ 2 :=
  ⟨2411821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ p : ℕ, p.Prime ∧ 1554 ^ 2 < p ∧ p < (1554 + 1) ^ 2 :=
  ⟨2414921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ p : ℕ, p.Prime ∧ 1555 ^ 2 < p ∧ p < (1555 + 1) ^ 2 :=
  ⟨2418037, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ p : ℕ, p.Prime ∧ 1556 ^ 2 < p ∧ p < (1556 + 1) ^ 2 :=
  ⟨2421137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ p : ℕ, p.Prime ∧ 1557 ^ 2 < p ∧ p < (1557 + 1) ^ 2 :=
  ⟨2424259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ p : ℕ, p.Prime ∧ 1558 ^ 2 < p ∧ p < (1558 + 1) ^ 2 :=
  ⟨2427371, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ p : ℕ, p.Prime ∧ 1559 ^ 2 < p ∧ p < (1559 + 1) ^ 2 :=
  ⟨2430487, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ p : ℕ, p.Prime ∧ 1560 ^ 2 < p ∧ p < (1560 + 1) ^ 2 :=
  ⟨2433631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ p : ℕ, p.Prime ∧ 1561 ^ 2 < p ∧ p < (1561 + 1) ^ 2 :=
  ⟨2436739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ p : ℕ, p.Prime ∧ 1562 ^ 2 < p ∧ p < (1562 + 1) ^ 2 :=
  ⟨2439881, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ p : ℕ, p.Prime ∧ 1563 ^ 2 < p ∧ p < (1563 + 1) ^ 2 :=
  ⟨2442971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ p : ℕ, p.Prime ∧ 1564 ^ 2 < p ∧ p < (1564 + 1) ^ 2 :=
  ⟨2446097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ p : ℕ, p.Prime ∧ 1565 ^ 2 < p ∧ p < (1565 + 1) ^ 2 :=
  ⟨2449231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ p : ℕ, p.Prime ∧ 1566 ^ 2 < p ∧ p < (1566 + 1) ^ 2 :=
  ⟨2452357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ p : ℕ, p.Prime ∧ 1567 ^ 2 < p ∧ p < (1567 + 1) ^ 2 :=
  ⟨2455499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ p : ℕ, p.Prime ∧ 1568 ^ 2 < p ∧ p < (1568 + 1) ^ 2 :=
  ⟨2458633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ p : ℕ, p.Prime ∧ 1569 ^ 2 < p ∧ p < (1569 + 1) ^ 2 :=
  ⟨2461769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ p : ℕ, p.Prime ∧ 1570 ^ 2 < p ∧ p < (1570 + 1) ^ 2 :=
  ⟨2464901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ p : ℕ, p.Prime ∧ 1571 ^ 2 < p ∧ p < (1571 + 1) ^ 2 :=
  ⟨2468047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ p : ℕ, p.Prime ∧ 1572 ^ 2 < p ∧ p < (1572 + 1) ^ 2 :=
  ⟨2471201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ p : ℕ, p.Prime ∧ 1573 ^ 2 < p ∧ p < (1573 + 1) ^ 2 :=
  ⟨2474383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ p : ℕ, p.Prime ∧ 1574 ^ 2 < p ∧ p < (1574 + 1) ^ 2 :=
  ⟨2477521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ p : ℕ, p.Prime ∧ 1575 ^ 2 < p ∧ p < (1575 + 1) ^ 2 :=
  ⟨2480663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ p : ℕ, p.Prime ∧ 1576 ^ 2 < p ∧ p < (1576 + 1) ^ 2 :=
  ⟨2483777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ p : ℕ, p.Prime ∧ 1577 ^ 2 < p ∧ p < (1577 + 1) ^ 2 :=
  ⟨2486951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ p : ℕ, p.Prime ∧ 1578 ^ 2 < p ∧ p < (1578 + 1) ^ 2 :=
  ⟨2490091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ p : ℕ, p.Prime ∧ 1579 ^ 2 < p ∧ p < (1579 + 1) ^ 2 :=
  ⟨2493259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ p : ℕ, p.Prime ∧ 1580 ^ 2 < p ∧ p < (1580 + 1) ^ 2 :=
  ⟨2496401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ p : ℕ, p.Prime ∧ 1581 ^ 2 < p ∧ p < (1581 + 1) ^ 2 :=
  ⟨2499577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ p : ℕ, p.Prime ∧ 1582 ^ 2 < p ∧ p < (1582 + 1) ^ 2 :=
  ⟨2502733, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ p : ℕ, p.Prime ∧ 1583 ^ 2 < p ∧ p < (1583 + 1) ^ 2 :=
  ⟨2505901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ p : ℕ, p.Prime ∧ 1584 ^ 2 < p ∧ p < (1584 + 1) ^ 2 :=
  ⟨2509061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ p : ℕ, p.Prime ∧ 1585 ^ 2 < p ∧ p < (1585 + 1) ^ 2 :=
  ⟨2512229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ p : ℕ, p.Prime ∧ 1586 ^ 2 < p ∧ p < (1586 + 1) ^ 2 :=
  ⟨2515397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ p : ℕ, p.Prime ∧ 1587 ^ 2 < p ∧ p < (1587 + 1) ^ 2 :=
  ⟨2518577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ p : ℕ, p.Prime ∧ 1588 ^ 2 < p ∧ p < (1588 + 1) ^ 2 :=
  ⟨2521747, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ p : ℕ, p.Prime ∧ 1589 ^ 2 < p ∧ p < (1589 + 1) ^ 2 :=
  ⟨2524927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ p : ℕ, p.Prime ∧ 1590 ^ 2 < p ∧ p < (1590 + 1) ^ 2 :=
  ⟨2528129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ p : ℕ, p.Prime ∧ 1591 ^ 2 < p ∧ p < (1591 + 1) ^ 2 :=
  ⟨2531293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ p : ℕ, p.Prime ∧ 1592 ^ 2 < p ∧ p < (1592 + 1) ^ 2 :=
  ⟨2534471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ p : ℕ, p.Prime ∧ 1593 ^ 2 < p ∧ p < (1593 + 1) ^ 2 :=
  ⟨2537653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ p : ℕ, p.Prime ∧ 1594 ^ 2 < p ∧ p < (1594 + 1) ^ 2 :=
  ⟨2540849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ p : ℕ, p.Prime ∧ 1595 ^ 2 < p ∧ p < (1595 + 1) ^ 2 :=
  ⟨2544029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ p : ℕ, p.Prime ∧ 1596 ^ 2 < p ∧ p < (1596 + 1) ^ 2 :=
  ⟨2547247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ p : ℕ, p.Prime ∧ 1597 ^ 2 < p ∧ p < (1597 + 1) ^ 2 :=
  ⟨2550437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ p : ℕ, p.Prime ∧ 1598 ^ 2 < p ∧ p < (1598 + 1) ^ 2 :=
  ⟨2553611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ p : ℕ, p.Prime ∧ 1599 ^ 2 < p ∧ p < (1599 + 1) ^ 2 :=
  ⟨2556803, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ p : ℕ, p.Prime ∧ 1600 ^ 2 < p ∧ p < (1600 + 1) ^ 2 :=
  ⟨2560021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ p : ℕ, p.Prime ∧ 1601 ^ 2 < p ∧ p < (1601 + 1) ^ 2 :=
  ⟨2563207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ p : ℕ, p.Prime ∧ 1602 ^ 2 < p ∧ p < (1602 + 1) ^ 2 :=
  ⟨2566411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ p : ℕ, p.Prime ∧ 1603 ^ 2 < p ∧ p < (1603 + 1) ^ 2 :=
  ⟨2569649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ p : ℕ, p.Prime ∧ 1604 ^ 2 < p ∧ p < (1604 + 1) ^ 2 :=
  ⟨2572859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ p : ℕ, p.Prime ∧ 1605 ^ 2 < p ∧ p < (1605 + 1) ^ 2 :=
  ⟨2576033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ p : ℕ, p.Prime ∧ 1606 ^ 2 < p ∧ p < (1606 + 1) ^ 2 :=
  ⟨2579249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ p : ℕ, p.Prime ∧ 1607 ^ 2 < p ∧ p < (1607 + 1) ^ 2 :=
  ⟨2582491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ p : ℕ, p.Prime ∧ 1608 ^ 2 < p ∧ p < (1608 + 1) ^ 2 :=
  ⟨2585707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ p : ℕ, p.Prime ∧ 1609 ^ 2 < p ∧ p < (1609 + 1) ^ 2 :=
  ⟨2588893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ p : ℕ, p.Prime ∧ 1610 ^ 2 < p ∧ p < (1610 + 1) ^ 2 :=
  ⟨2592103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ p : ℕ, p.Prime ∧ 1611 ^ 2 < p ∧ p < (1611 + 1) ^ 2 :=
  ⟨2595323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ p : ℕ, p.Prime ∧ 1612 ^ 2 < p ∧ p < (1612 + 1) ^ 2 :=
  ⟨2598553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ p : ℕ, p.Prime ∧ 1613 ^ 2 < p ∧ p < (1613 + 1) ^ 2 :=
  ⟨2601773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ p : ℕ, p.Prime ∧ 1614 ^ 2 < p ∧ p < (1614 + 1) ^ 2 :=
  ⟨2604997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ p : ℕ, p.Prime ∧ 1615 ^ 2 < p ∧ p < (1615 + 1) ^ 2 :=
  ⟨2608237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ p : ℕ, p.Prime ∧ 1616 ^ 2 < p ∧ p < (1616 + 1) ^ 2 :=
  ⟨2611457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ p : ℕ, p.Prime ∧ 1617 ^ 2 < p ∧ p < (1617 + 1) ^ 2 :=
  ⟨2614691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ p : ℕ, p.Prime ∧ 1618 ^ 2 < p ∧ p < (1618 + 1) ^ 2 :=
  ⟨2617957, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ p : ℕ, p.Prime ∧ 1619 ^ 2 < p ∧ p < (1619 + 1) ^ 2 :=
  ⟨2621167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ p : ℕ, p.Prime ∧ 1620 ^ 2 < p ∧ p < (1620 + 1) ^ 2 :=
  ⟨2624411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ p : ℕ, p.Prime ∧ 1621 ^ 2 < p ∧ p < (1621 + 1) ^ 2 :=
  ⟨2627657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ p : ℕ, p.Prime ∧ 1622 ^ 2 < p ∧ p < (1622 + 1) ^ 2 :=
  ⟨2630891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ p : ℕ, p.Prime ∧ 1623 ^ 2 < p ∧ p < (1623 + 1) ^ 2 :=
  ⟨2634131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ p : ℕ, p.Prime ∧ 1624 ^ 2 < p ∧ p < (1624 + 1) ^ 2 :=
  ⟨2637379, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ p : ℕ, p.Prime ∧ 1625 ^ 2 < p ∧ p < (1625 + 1) ^ 2 :=
  ⟨2640643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ p : ℕ, p.Prime ∧ 1626 ^ 2 < p ∧ p < (1626 + 1) ^ 2 :=
  ⟨2643889, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ p : ℕ, p.Prime ∧ 1627 ^ 2 < p ∧ p < (1627 + 1) ^ 2 :=
  ⟨2647133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ p : ℕ, p.Prime ∧ 1628 ^ 2 < p ∧ p < (1628 + 1) ^ 2 :=
  ⟨2650387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ p : ℕ, p.Prime ∧ 1629 ^ 2 < p ∧ p < (1629 + 1) ^ 2 :=
  ⟨2653681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ p : ℕ, p.Prime ∧ 1630 ^ 2 < p ∧ p < (1630 + 1) ^ 2 :=
  ⟨2656909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ p : ℕ, p.Prime ∧ 1631 ^ 2 < p ∧ p < (1631 + 1) ^ 2 :=
  ⟨2660173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ p : ℕ, p.Prime ∧ 1632 ^ 2 < p ∧ p < (1632 + 1) ^ 2 :=
  ⟨2663429, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ p : ℕ, p.Prime ∧ 1633 ^ 2 < p ∧ p < (1633 + 1) ^ 2 :=
  ⟨2666693, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ p : ℕ, p.Prime ∧ 1634 ^ 2 < p ∧ p < (1634 + 1) ^ 2 :=
  ⟨2669959, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ p : ℕ, p.Prime ∧ 1635 ^ 2 < p ∧ p < (1635 + 1) ^ 2 :=
  ⟨2673227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ p : ℕ, p.Prime ∧ 1636 ^ 2 < p ∧ p < (1636 + 1) ^ 2 :=
  ⟨2676523, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ p : ℕ, p.Prime ∧ 1637 ^ 2 < p ∧ p < (1637 + 1) ^ 2 :=
  ⟨2679773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ p : ℕ, p.Prime ∧ 1638 ^ 2 < p ∧ p < (1638 + 1) ^ 2 :=
  ⟨2683049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ p : ℕ, p.Prime ∧ 1639 ^ 2 < p ∧ p < (1639 + 1) ^ 2 :=
  ⟨2686337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ p : ℕ, p.Prime ∧ 1640 ^ 2 < p ∧ p < (1640 + 1) ^ 2 :=
  ⟨2689601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ p : ℕ, p.Prime ∧ 1641 ^ 2 < p ∧ p < (1641 + 1) ^ 2 :=
  ⟨2692891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ p : ℕ, p.Prime ∧ 1642 ^ 2 < p ∧ p < (1642 + 1) ^ 2 :=
  ⟨2696167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ p : ℕ, p.Prime ∧ 1643 ^ 2 < p ∧ p < (1643 + 1) ^ 2 :=
  ⟨2699453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ p : ℕ, p.Prime ∧ 1644 ^ 2 < p ∧ p < (1644 + 1) ^ 2 :=
  ⟨2702737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ p : ℕ, p.Prime ∧ 1645 ^ 2 < p ∧ p < (1645 + 1) ^ 2 :=
  ⟨2706029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ p : ℕ, p.Prime ∧ 1646 ^ 2 < p ∧ p < (1646 + 1) ^ 2 :=
  ⟨2709319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ p : ℕ, p.Prime ∧ 1647 ^ 2 < p ∧ p < (1647 + 1) ^ 2 :=
  ⟨2712613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ p : ℕ, p.Prime ∧ 1648 ^ 2 < p ∧ p < (1648 + 1) ^ 2 :=
  ⟨2715913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ p : ℕ, p.Prime ∧ 1649 ^ 2 < p ∧ p < (1649 + 1) ^ 2 :=
  ⟨2719207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ p : ℕ, p.Prime ∧ 1650 ^ 2 < p ∧ p < (1650 + 1) ^ 2 :=
  ⟨2722507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ p : ℕ, p.Prime ∧ 1651 ^ 2 < p ∧ p < (1651 + 1) ^ 2 :=
  ⟨2725817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ p : ℕ, p.Prime ∧ 1652 ^ 2 < p ∧ p < (1652 + 1) ^ 2 :=
  ⟨2729107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ p : ℕ, p.Prime ∧ 1653 ^ 2 < p ∧ p < (1653 + 1) ^ 2 :=
  ⟨2732437, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ p : ℕ, p.Prime ∧ 1654 ^ 2 < p ∧ p < (1654 + 1) ^ 2 :=
  ⟨2735717, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ p : ℕ, p.Prime ∧ 1655 ^ 2 < p ∧ p < (1655 + 1) ^ 2 :=
  ⟨2739031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ p : ℕ, p.Prime ∧ 1656 ^ 2 < p ∧ p < (1656 + 1) ^ 2 :=
  ⟨2742343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ p : ℕ, p.Prime ∧ 1657 ^ 2 < p ∧ p < (1657 + 1) ^ 2 :=
  ⟨2745661, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ p : ℕ, p.Prime ∧ 1658 ^ 2 < p ∧ p < (1658 + 1) ^ 2 :=
  ⟨2748971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ p : ℕ, p.Prime ∧ 1659 ^ 2 < p ∧ p < (1659 + 1) ^ 2 :=
  ⟨2752307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ p : ℕ, p.Prime ∧ 1660 ^ 2 < p ∧ p < (1660 + 1) ^ 2 :=
  ⟨2755601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ p : ℕ, p.Prime ∧ 1661 ^ 2 < p ∧ p < (1661 + 1) ^ 2 :=
  ⟨2758937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ p : ℕ, p.Prime ∧ 1662 ^ 2 < p ∧ p < (1662 + 1) ^ 2 :=
  ⟨2762251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ p : ℕ, p.Prime ∧ 1663 ^ 2 < p ∧ p < (1663 + 1) ^ 2 :=
  ⟨2765579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ p : ℕ, p.Prime ∧ 1664 ^ 2 < p ∧ p < (1664 + 1) ^ 2 :=
  ⟨2768897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ p : ℕ, p.Prime ∧ 1665 ^ 2 < p ∧ p < (1665 + 1) ^ 2 :=
  ⟨2772227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ p : ℕ, p.Prime ∧ 1666 ^ 2 < p ∧ p < (1666 + 1) ^ 2 :=
  ⟨2775559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ p : ℕ, p.Prime ∧ 1667 ^ 2 < p ∧ p < (1667 + 1) ^ 2 :=
  ⟨2778901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ p : ℕ, p.Prime ∧ 1668 ^ 2 < p ∧ p < (1668 + 1) ^ 2 :=
  ⟨2782279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ p : ℕ, p.Prime ∧ 1669 ^ 2 < p ∧ p < (1669 + 1) ^ 2 :=
  ⟨2785577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ p : ℕ, p.Prime ∧ 1670 ^ 2 < p ∧ p < (1670 + 1) ^ 2 :=
  ⟨2788927, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ p : ℕ, p.Prime ∧ 1671 ^ 2 < p ∧ p < (1671 + 1) ^ 2 :=
  ⟨2792249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ p : ℕ, p.Prime ∧ 1672 ^ 2 < p ∧ p < (1672 + 1) ^ 2 :=
  ⟨2795593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ p : ℕ, p.Prime ∧ 1673 ^ 2 < p ∧ p < (1673 + 1) ^ 2 :=
  ⟨2798933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ p : ℕ, p.Prime ∧ 1674 ^ 2 < p ∧ p < (1674 + 1) ^ 2 :=
  ⟨2802277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ p : ℕ, p.Prime ∧ 1675 ^ 2 < p ∧ p < (1675 + 1) ^ 2 :=
  ⟨2805631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ p : ℕ, p.Prime ∧ 1676 ^ 2 < p ∧ p < (1676 + 1) ^ 2 :=
  ⟨2808977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ p : ℕ, p.Prime ∧ 1677 ^ 2 < p ∧ p < (1677 + 1) ^ 2 :=
  ⟨2812331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ p : ℕ, p.Prime ∧ 1678 ^ 2 < p ∧ p < (1678 + 1) ^ 2 :=
  ⟨2815691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ p : ℕ, p.Prime ∧ 1679 ^ 2 < p ∧ p < (1679 + 1) ^ 2 :=
  ⟨2819051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ p : ℕ, p.Prime ∧ 1680 ^ 2 < p ∧ p < (1680 + 1) ^ 2 :=
  ⟨2822411, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ p : ℕ, p.Prime ∧ 1681 ^ 2 < p ∧ p < (1681 + 1) ^ 2 :=
  ⟨2825773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ p : ℕ, p.Prime ∧ 1682 ^ 2 < p ∧ p < (1682 + 1) ^ 2 :=
  ⟨2829133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ p : ℕ, p.Prime ∧ 1683 ^ 2 < p ∧ p < (1683 + 1) ^ 2 :=
  ⟨2832491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ p : ℕ, p.Prime ∧ 1684 ^ 2 < p ∧ p < (1684 + 1) ^ 2 :=
  ⟨2835857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ p : ℕ, p.Prime ∧ 1685 ^ 2 < p ∧ p < (1685 + 1) ^ 2 :=
  ⟨2839271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ p : ℕ, p.Prime ∧ 1686 ^ 2 < p ∧ p < (1686 + 1) ^ 2 :=
  ⟨2842597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ p : ℕ, p.Prime ∧ 1687 ^ 2 < p ∧ p < (1687 + 1) ^ 2 :=
  ⟨2845979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ p : ℕ, p.Prime ∧ 1688 ^ 2 < p ∧ p < (1688 + 1) ^ 2 :=
  ⟨2849351, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ p : ℕ, p.Prime ∧ 1689 ^ 2 < p ∧ p < (1689 + 1) ^ 2 :=
  ⟨2852743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ p : ℕ, p.Prime ∧ 1690 ^ 2 < p ∧ p < (1690 + 1) ^ 2 :=
  ⟨2856107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ p : ℕ, p.Prime ∧ 1691 ^ 2 < p ∧ p < (1691 + 1) ^ 2 :=
  ⟨2859491, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ p : ℕ, p.Prime ∧ 1692 ^ 2 < p ∧ p < (1692 + 1) ^ 2 :=
  ⟨2862883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ p : ℕ, p.Prime ∧ 1693 ^ 2 < p ∧ p < (1693 + 1) ^ 2 :=
  ⟨2866261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ p : ℕ, p.Prime ∧ 1694 ^ 2 < p ∧ p < (1694 + 1) ^ 2 :=
  ⟨2869649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ p : ℕ, p.Prime ∧ 1695 ^ 2 < p ∧ p < (1695 + 1) ^ 2 :=
  ⟨2873029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ p : ℕ, p.Prime ∧ 1696 ^ 2 < p ∧ p < (1696 + 1) ^ 2 :=
  ⟨2876443, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ p : ℕ, p.Prime ∧ 1697 ^ 2 < p ∧ p < (1697 + 1) ^ 2 :=
  ⟨2879819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ p : ℕ, p.Prime ∧ 1698 ^ 2 < p ∧ p < (1698 + 1) ^ 2 :=
  ⟨2883229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ p : ℕ, p.Prime ∧ 1699 ^ 2 < p ∧ p < (1699 + 1) ^ 2 :=
  ⟨2886607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ p : ℕ, p.Prime ∧ 1700 ^ 2 < p ∧ p < (1700 + 1) ^ 2 :=
  ⟨2890001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1551_1570 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1570) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
private theorem exists_block_1571_1590 (n : ℕ) (hlo : 1571 ≤ n) (hhi : n ≤ 1590) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
private theorem exists_block_1591_1610 (n : ℕ) (hlo : 1591 ≤ n) (hhi : n ≤ 1610) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
private theorem exists_block_1611_1630 (n : ℕ) (hlo : 1611 ≤ n) (hhi : n ≤ 1630) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
private theorem exists_block_1631_1650 (n : ℕ) (hlo : 1631 ≤ n) (hhi : n ≤ 1650) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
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
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
private theorem exists_block_1651_1670 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1670) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670
private theorem exists_block_1671_1690 (n : ℕ) (hlo : 1671 ≤ n) (hhi : n ≤ 1690) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
  · exact exists_1676
  · exact exists_1677
  · exact exists_1678
  · exact exists_1679
  · exact exists_1680
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684
  · exact exists_1685
  · exact exists_1686
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
  · exact exists_1690
private theorem exists_block_1691_1700 (n : ℕ) (hlo : 1691 ≤ n) (hhi : n ≤ 1700) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  interval_cases n
  · exact exists_1691
  · exact exists_1692
  · exact exists_1693
  · exact exists_1694
  · exact exists_1695
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700

private theorem exists_of_range (n : ℕ) (hn : 1550 < n) (hN : n ≤ 1700) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  rcases Nat.lt_or_ge n 1571 with h1571 | h1571
  · exact exists_block_1551_1570 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1571)
  rcases Nat.lt_or_ge n 1591 with h1591 | h1591
  · exact exists_block_1571_1590 n h1571 (Nat.lt_succ_iff.mp h1591)
  rcases Nat.lt_or_ge n 1611 with h1611 | h1611
  · exact exists_block_1591_1610 n h1591 (Nat.lt_succ_iff.mp h1611)
  rcases Nat.lt_or_ge n 1631 with h1631 | h1631
  · exact exists_block_1611_1630 n h1611 (Nat.lt_succ_iff.mp h1631)
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact exists_block_1631_1650 n h1631 (Nat.lt_succ_iff.mp h1651)
  rcases Nat.lt_or_ge n 1671 with h1671 | h1671
  · exact exists_block_1651_1670 n h1651 (Nat.lt_succ_iff.mp h1671)
  rcases Nat.lt_or_ge n 1691 with h1691 | h1691
  · exact exists_block_1671_1690 n h1671 (Nat.lt_succ_iff.mp h1691)
  exact exists_block_1691_1700 n h1691 hN

def H1 : Prop :=
  ∀ n : ℕ, 1550 < n → n ≤ 1700 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 1700 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a077767_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 1700 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a077767_R1_H2_R1_H2_R1_H4_R1
