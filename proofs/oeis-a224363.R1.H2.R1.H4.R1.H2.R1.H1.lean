import OMAReductions.R_oeis_a224363_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-
OEIS A224363, Legendre's conjecture. Statement by @JeremyDevs.
The rows below give a uniform bound on the distance over the entire interval.
We then use the two endpoints of the interval to finish the inequalities.
-/

private def closePrime (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + 82

private theorem row_1551 : closePrime 1551 :=
  ⟨2405621, by norm_num, by decide, by decide⟩
private theorem row_1552 : closePrime 1552 :=
  ⟨2408723, by norm_num, by decide, by decide⟩
private theorem row_1553 : closePrime 1553 :=
  ⟨2411821, by norm_num, by decide, by decide⟩
private theorem row_1554 : closePrime 1554 :=
  ⟨2414921, by norm_num, by decide, by decide⟩
private theorem row_1555 : closePrime 1555 :=
  ⟨2418037, by norm_num, by decide, by decide⟩
private theorem row_1556 : closePrime 1556 :=
  ⟨2421137, by norm_num, by decide, by decide⟩
private theorem row_1557 : closePrime 1557 :=
  ⟨2424259, by norm_num, by decide, by decide⟩
private theorem row_1558 : closePrime 1558 :=
  ⟨2427371, by norm_num, by decide, by decide⟩
private theorem row_1559 : closePrime 1559 :=
  ⟨2430487, by norm_num, by decide, by decide⟩
private theorem row_1560 : closePrime 1560 :=
  ⟨2433631, by norm_num, by decide, by decide⟩
private theorem row_1561 : closePrime 1561 :=
  ⟨2436739, by norm_num, by decide, by decide⟩
private theorem row_1562 : closePrime 1562 :=
  ⟨2439881, by norm_num, by decide, by decide⟩
private theorem row_1563 : closePrime 1563 :=
  ⟨2442971, by norm_num, by decide, by decide⟩
private theorem row_1564 : closePrime 1564 :=
  ⟨2446097, by norm_num, by decide, by decide⟩
private theorem row_1565 : closePrime 1565 :=
  ⟨2449231, by norm_num, by decide, by decide⟩
private theorem row_1566 : closePrime 1566 :=
  ⟨2452357, by norm_num, by decide, by decide⟩
private theorem row_1567 : closePrime 1567 :=
  ⟨2455499, by norm_num, by decide, by decide⟩
private theorem row_1568 : closePrime 1568 :=
  ⟨2458633, by norm_num, by decide, by decide⟩
private theorem row_1569 : closePrime 1569 :=
  ⟨2461769, by norm_num, by decide, by decide⟩
private theorem row_1570 : closePrime 1570 :=
  ⟨2464901, by norm_num, by decide, by decide⟩
private theorem row_1571 : closePrime 1571 :=
  ⟨2468047, by norm_num, by decide, by decide⟩
private theorem row_1572 : closePrime 1572 :=
  ⟨2471201, by norm_num, by decide, by decide⟩
private theorem row_1573 : closePrime 1573 :=
  ⟨2474383, by norm_num, by decide, by decide⟩
private theorem row_1574 : closePrime 1574 :=
  ⟨2477521, by norm_num, by decide, by decide⟩
private theorem row_1575 : closePrime 1575 :=
  ⟨2480663, by norm_num, by decide, by decide⟩
private theorem row_1576 : closePrime 1576 :=
  ⟨2483777, by norm_num, by decide, by decide⟩
private theorem row_1577 : closePrime 1577 :=
  ⟨2486951, by norm_num, by decide, by decide⟩
private theorem row_1578 : closePrime 1578 :=
  ⟨2490091, by norm_num, by decide, by decide⟩
private theorem row_1579 : closePrime 1579 :=
  ⟨2493259, by norm_num, by decide, by decide⟩
private theorem row_1580 : closePrime 1580 :=
  ⟨2496401, by norm_num, by decide, by decide⟩
private theorem row_1581 : closePrime 1581 :=
  ⟨2499577, by norm_num, by decide, by decide⟩
private theorem row_1582 : closePrime 1582 :=
  ⟨2502733, by norm_num, by decide, by decide⟩
private theorem row_1583 : closePrime 1583 :=
  ⟨2505901, by norm_num, by decide, by decide⟩
private theorem row_1584 : closePrime 1584 :=
  ⟨2509061, by norm_num, by decide, by decide⟩
private theorem row_1585 : closePrime 1585 :=
  ⟨2512229, by norm_num, by decide, by decide⟩
private theorem row_1586 : closePrime 1586 :=
  ⟨2515397, by norm_num, by decide, by decide⟩
private theorem row_1587 : closePrime 1587 :=
  ⟨2518577, by norm_num, by decide, by decide⟩
private theorem row_1588 : closePrime 1588 :=
  ⟨2521747, by norm_num, by decide, by decide⟩
private theorem row_1589 : closePrime 1589 :=
  ⟨2524927, by norm_num, by decide, by decide⟩
private theorem row_1590 : closePrime 1590 :=
  ⟨2528129, by norm_num, by decide, by decide⟩
private theorem row_1591 : closePrime 1591 :=
  ⟨2531293, by norm_num, by decide, by decide⟩
private theorem row_1592 : closePrime 1592 :=
  ⟨2534471, by norm_num, by decide, by decide⟩
private theorem row_1593 : closePrime 1593 :=
  ⟨2537653, by norm_num, by decide, by decide⟩
private theorem row_1594 : closePrime 1594 :=
  ⟨2540849, by norm_num, by decide, by decide⟩
private theorem row_1595 : closePrime 1595 :=
  ⟨2544029, by norm_num, by decide, by decide⟩
private theorem row_1596 : closePrime 1596 :=
  ⟨2547247, by norm_num, by decide, by decide⟩
private theorem row_1597 : closePrime 1597 :=
  ⟨2550437, by norm_num, by decide, by decide⟩
private theorem row_1598 : closePrime 1598 :=
  ⟨2553611, by norm_num, by decide, by decide⟩
private theorem row_1599 : closePrime 1599 :=
  ⟨2556803, by norm_num, by decide, by decide⟩
private theorem row_1600 : closePrime 1600 :=
  ⟨2560021, by norm_num, by decide, by decide⟩
private theorem row_1601 : closePrime 1601 :=
  ⟨2563207, by norm_num, by decide, by decide⟩
private theorem row_1602 : closePrime 1602 :=
  ⟨2566411, by norm_num, by decide, by decide⟩
private theorem row_1603 : closePrime 1603 :=
  ⟨2569649, by norm_num, by decide, by decide⟩
private theorem row_1604 : closePrime 1604 :=
  ⟨2572859, by norm_num, by decide, by decide⟩
private theorem row_1605 : closePrime 1605 :=
  ⟨2576033, by norm_num, by decide, by decide⟩
private theorem row_1606 : closePrime 1606 :=
  ⟨2579249, by norm_num, by decide, by decide⟩
private theorem row_1607 : closePrime 1607 :=
  ⟨2582491, by norm_num, by decide, by decide⟩
private theorem row_1608 : closePrime 1608 :=
  ⟨2585707, by norm_num, by decide, by decide⟩
private theorem row_1609 : closePrime 1609 :=
  ⟨2588893, by norm_num, by decide, by decide⟩
private theorem row_1610 : closePrime 1610 :=
  ⟨2592103, by norm_num, by decide, by decide⟩
private theorem row_1611 : closePrime 1611 :=
  ⟨2595323, by norm_num, by decide, by decide⟩
private theorem row_1612 : closePrime 1612 :=
  ⟨2598553, by norm_num, by decide, by decide⟩
private theorem row_1613 : closePrime 1613 :=
  ⟨2601773, by norm_num, by decide, by decide⟩
private theorem row_1614 : closePrime 1614 :=
  ⟨2604997, by norm_num, by decide, by decide⟩
private theorem row_1615 : closePrime 1615 :=
  ⟨2608237, by norm_num, by decide, by decide⟩
private theorem row_1616 : closePrime 1616 :=
  ⟨2611457, by norm_num, by decide, by decide⟩
private theorem row_1617 : closePrime 1617 :=
  ⟨2614691, by norm_num, by decide, by decide⟩
private theorem row_1618 : closePrime 1618 :=
  ⟨2617957, by norm_num, by decide, by decide⟩
private theorem row_1619 : closePrime 1619 :=
  ⟨2621167, by norm_num, by decide, by decide⟩
private theorem row_1620 : closePrime 1620 :=
  ⟨2624411, by norm_num, by decide, by decide⟩
private theorem row_1621 : closePrime 1621 :=
  ⟨2627657, by norm_num, by decide, by decide⟩
private theorem row_1622 : closePrime 1622 :=
  ⟨2630891, by norm_num, by decide, by decide⟩
private theorem row_1623 : closePrime 1623 :=
  ⟨2634131, by norm_num, by decide, by decide⟩
private theorem row_1624 : closePrime 1624 :=
  ⟨2637379, by norm_num, by decide, by decide⟩
private theorem row_1625 : closePrime 1625 :=
  ⟨2640643, by norm_num, by decide, by decide⟩
private theorem row_1626 : closePrime 1626 :=
  ⟨2643889, by norm_num, by decide, by decide⟩
private theorem row_1627 : closePrime 1627 :=
  ⟨2647133, by norm_num, by decide, by decide⟩
private theorem row_1628 : closePrime 1628 :=
  ⟨2650387, by norm_num, by decide, by decide⟩
private theorem row_1629 : closePrime 1629 :=
  ⟨2653681, by norm_num, by decide, by decide⟩
private theorem row_1630 : closePrime 1630 :=
  ⟨2656909, by norm_num, by decide, by decide⟩
private theorem row_1631 : closePrime 1631 :=
  ⟨2660173, by norm_num, by decide, by decide⟩
private theorem row_1632 : closePrime 1632 :=
  ⟨2663429, by norm_num, by decide, by decide⟩
private theorem row_1633 : closePrime 1633 :=
  ⟨2666693, by norm_num, by decide, by decide⟩
private theorem row_1634 : closePrime 1634 :=
  ⟨2669959, by norm_num, by decide, by decide⟩
private theorem row_1635 : closePrime 1635 :=
  ⟨2673227, by norm_num, by decide, by decide⟩
private theorem row_1636 : closePrime 1636 :=
  ⟨2676523, by norm_num, by decide, by decide⟩
private theorem row_1637 : closePrime 1637 :=
  ⟨2679773, by norm_num, by decide, by decide⟩
private theorem row_1638 : closePrime 1638 :=
  ⟨2683049, by norm_num, by decide, by decide⟩
private theorem row_1639 : closePrime 1639 :=
  ⟨2686337, by norm_num, by decide, by decide⟩
private theorem row_1640 : closePrime 1640 :=
  ⟨2689601, by norm_num, by decide, by decide⟩
private theorem row_1641 : closePrime 1641 :=
  ⟨2692891, by norm_num, by decide, by decide⟩
private theorem row_1642 : closePrime 1642 :=
  ⟨2696167, by norm_num, by decide, by decide⟩
private theorem row_1643 : closePrime 1643 :=
  ⟨2699453, by norm_num, by decide, by decide⟩
private theorem row_1644 : closePrime 1644 :=
  ⟨2702737, by norm_num, by decide, by decide⟩
private theorem row_1645 : closePrime 1645 :=
  ⟨2706029, by norm_num, by decide, by decide⟩
private theorem row_1646 : closePrime 1646 :=
  ⟨2709319, by norm_num, by decide, by decide⟩
private theorem row_1647 : closePrime 1647 :=
  ⟨2712613, by norm_num, by decide, by decide⟩
private theorem row_1648 : closePrime 1648 :=
  ⟨2715913, by norm_num, by decide, by decide⟩
private theorem row_1649 : closePrime 1649 :=
  ⟨2719207, by norm_num, by decide, by decide⟩
private theorem row_1650 : closePrime 1650 :=
  ⟨2722507, by norm_num, by decide, by decide⟩
private theorem row_1651 : closePrime 1651 :=
  ⟨2725817, by norm_num, by decide, by decide⟩
private theorem row_1652 : closePrime 1652 :=
  ⟨2729107, by norm_num, by decide, by decide⟩
private theorem row_1653 : closePrime 1653 :=
  ⟨2732437, by norm_num, by decide, by decide⟩
private theorem row_1654 : closePrime 1654 :=
  ⟨2735717, by norm_num, by decide, by decide⟩
private theorem row_1655 : closePrime 1655 :=
  ⟨2739031, by norm_num, by decide, by decide⟩
private theorem row_1656 : closePrime 1656 :=
  ⟨2742343, by norm_num, by decide, by decide⟩
private theorem row_1657 : closePrime 1657 :=
  ⟨2745661, by norm_num, by decide, by decide⟩
private theorem row_1658 : closePrime 1658 :=
  ⟨2748971, by norm_num, by decide, by decide⟩
private theorem row_1659 : closePrime 1659 :=
  ⟨2752307, by norm_num, by decide, by decide⟩
private theorem row_1660 : closePrime 1660 :=
  ⟨2755601, by norm_num, by decide, by decide⟩
private theorem row_1661 : closePrime 1661 :=
  ⟨2758937, by norm_num, by decide, by decide⟩
private theorem row_1662 : closePrime 1662 :=
  ⟨2762251, by norm_num, by decide, by decide⟩
private theorem row_1663 : closePrime 1663 :=
  ⟨2765579, by norm_num, by decide, by decide⟩
private theorem row_1664 : closePrime 1664 :=
  ⟨2768897, by norm_num, by decide, by decide⟩
private theorem row_1665 : closePrime 1665 :=
  ⟨2772227, by norm_num, by decide, by decide⟩
private theorem row_1666 : closePrime 1666 :=
  ⟨2775559, by norm_num, by decide, by decide⟩
private theorem row_1667 : closePrime 1667 :=
  ⟨2778901, by norm_num, by decide, by decide⟩
private theorem row_1668 : closePrime 1668 :=
  ⟨2782279, by norm_num, by decide, by decide⟩
private theorem row_1669 : closePrime 1669 :=
  ⟨2785577, by norm_num, by decide, by decide⟩
private theorem row_1670 : closePrime 1670 :=
  ⟨2788927, by norm_num, by decide, by decide⟩
private theorem row_1671 : closePrime 1671 :=
  ⟨2792249, by norm_num, by decide, by decide⟩
private theorem row_1672 : closePrime 1672 :=
  ⟨2795593, by norm_num, by decide, by decide⟩
private theorem row_1673 : closePrime 1673 :=
  ⟨2798933, by norm_num, by decide, by decide⟩
private theorem row_1674 : closePrime 1674 :=
  ⟨2802277, by norm_num, by decide, by decide⟩
private theorem row_1675 : closePrime 1675 :=
  ⟨2805631, by norm_num, by decide, by decide⟩
private theorem row_1676 : closePrime 1676 :=
  ⟨2808977, by norm_num, by decide, by decide⟩
private theorem row_1677 : closePrime 1677 :=
  ⟨2812331, by norm_num, by decide, by decide⟩
private theorem row_1678 : closePrime 1678 :=
  ⟨2815691, by norm_num, by decide, by decide⟩
private theorem row_1679 : closePrime 1679 :=
  ⟨2819051, by norm_num, by decide, by decide⟩
private theorem row_1680 : closePrime 1680 :=
  ⟨2822411, by norm_num, by decide, by decide⟩
private theorem row_1681 : closePrime 1681 :=
  ⟨2825773, by norm_num, by decide, by decide⟩
private theorem row_1682 : closePrime 1682 :=
  ⟨2829133, by norm_num, by decide, by decide⟩
private theorem row_1683 : closePrime 1683 :=
  ⟨2832491, by norm_num, by decide, by decide⟩
private theorem row_1684 : closePrime 1684 :=
  ⟨2835857, by norm_num, by decide, by decide⟩
private theorem row_1685 : closePrime 1685 :=
  ⟨2839271, by norm_num, by decide, by decide⟩
private theorem row_1686 : closePrime 1686 :=
  ⟨2842597, by norm_num, by decide, by decide⟩
private theorem row_1687 : closePrime 1687 :=
  ⟨2845979, by norm_num, by decide, by decide⟩
private theorem row_1688 : closePrime 1688 :=
  ⟨2849351, by norm_num, by decide, by decide⟩
private theorem row_1689 : closePrime 1689 :=
  ⟨2852743, by norm_num, by decide, by decide⟩
private theorem row_1690 : closePrime 1690 :=
  ⟨2856107, by norm_num, by decide, by decide⟩
private theorem row_1691 : closePrime 1691 :=
  ⟨2859491, by norm_num, by decide, by decide⟩
private theorem row_1692 : closePrime 1692 :=
  ⟨2862883, by norm_num, by decide, by decide⟩
private theorem row_1693 : closePrime 1693 :=
  ⟨2866261, by norm_num, by decide, by decide⟩
private theorem row_1694 : closePrime 1694 :=
  ⟨2869649, by norm_num, by decide, by decide⟩
private theorem row_1695 : closePrime 1695 :=
  ⟨2873029, by norm_num, by decide, by decide⟩
private theorem row_1696 : closePrime 1696 :=
  ⟨2876443, by norm_num, by decide, by decide⟩
private theorem row_1697 : closePrime 1697 :=
  ⟨2879819, by norm_num, by decide, by decide⟩
private theorem row_1698 : closePrime 1698 :=
  ⟨2883229, by norm_num, by decide, by decide⟩
private theorem row_1699 : closePrime 1699 :=
  ⟨2886607, by norm_num, by decide, by decide⟩
private theorem row_1700 : closePrime 1700 :=
  ⟨2890001, by norm_num, by decide, by decide⟩
private theorem row_1701 : closePrime 1701 :=
  ⟨2893409, by norm_num, by decide, by decide⟩
private theorem row_1702 : closePrime 1702 :=
  ⟨2896813, by norm_num, by decide, by decide⟩
private theorem row_1703 : closePrime 1703 :=
  ⟨2900237, by norm_num, by decide, by decide⟩
private theorem row_1704 : closePrime 1704 :=
  ⟨2903623, by norm_num, by decide, by decide⟩
private theorem row_1705 : closePrime 1705 :=
  ⟨2907029, by norm_num, by decide, by decide⟩
private theorem row_1706 : closePrime 1706 :=
  ⟨2910449, by norm_num, by decide, by decide⟩
private theorem row_1707 : closePrime 1707 :=
  ⟨2913863, by norm_num, by decide, by decide⟩
private theorem row_1708 : closePrime 1708 :=
  ⟨2917289, by norm_num, by decide, by decide⟩
private theorem row_1709 : closePrime 1709 :=
  ⟨2920691, by norm_num, by decide, by decide⟩
private theorem row_1710 : closePrime 1710 :=
  ⟨2924111, by norm_num, by decide, by decide⟩
private theorem row_1711 : closePrime 1711 :=
  ⟨2927531, by norm_num, by decide, by decide⟩
private theorem row_1712 : closePrime 1712 :=
  ⟨2930947, by norm_num, by decide, by decide⟩
private theorem row_1713 : closePrime 1713 :=
  ⟨2934401, by norm_num, by decide, by decide⟩
private theorem row_1714 : closePrime 1714 :=
  ⟨2937817, by norm_num, by decide, by decide⟩
private theorem row_1715 : closePrime 1715 :=
  ⟨2941231, by norm_num, by decide, by decide⟩
private theorem row_1716 : closePrime 1716 :=
  ⟨2944657, by norm_num, by decide, by decide⟩
private theorem row_1717 : closePrime 1717 :=
  ⟨2948119, by norm_num, by decide, by decide⟩
private theorem row_1718 : closePrime 1718 :=
  ⟨2951537, by norm_num, by decide, by decide⟩
private theorem row_1719 : closePrime 1719 :=
  ⟨2954977, by norm_num, by decide, by decide⟩
private theorem row_1720 : closePrime 1720 :=
  ⟨2958413, by norm_num, by decide, by decide⟩
private theorem row_1721 : closePrime 1721 :=
  ⟨2961851, by norm_num, by decide, by decide⟩
private theorem row_1722 : closePrime 1722 :=
  ⟨2965289, by norm_num, by decide, by decide⟩
private theorem row_1723 : closePrime 1723 :=
  ⟨2968733, by norm_num, by decide, by decide⟩
private theorem row_1724 : closePrime 1724 :=
  ⟨2972183, by norm_num, by decide, by decide⟩
private theorem row_1725 : closePrime 1725 :=
  ⟨2975639, by norm_num, by decide, by decide⟩
private theorem row_1726 : closePrime 1726 :=
  ⟨2979091, by norm_num, by decide, by decide⟩
private theorem row_1727 : closePrime 1727 :=
  ⟨2982557, by norm_num, by decide, by decide⟩
private theorem row_1728 : closePrime 1728 :=
  ⟨2985991, by norm_num, by decide, by decide⟩
private theorem row_1729 : closePrime 1729 :=
  ⟨2989447, by norm_num, by decide, by decide⟩
private theorem row_1730 : closePrime 1730 :=
  ⟨2992903, by norm_num, by decide, by decide⟩
private theorem row_1731 : closePrime 1731 :=
  ⟨2996377, by norm_num, by decide, by decide⟩
private theorem row_1732 : closePrime 1732 :=
  ⟨2999827, by norm_num, by decide, by decide⟩
private theorem row_1733 : closePrime 1733 :=
  ⟨3003307, by norm_num, by decide, by decide⟩
private theorem row_1734 : closePrime 1734 :=
  ⟨3006761, by norm_num, by decide, by decide⟩
private theorem row_1735 : closePrime 1735 :=
  ⟨3010279, by norm_num, by decide, by decide⟩
private theorem row_1736 : closePrime 1736 :=
  ⟨3013697, by norm_num, by decide, by decide⟩
private theorem row_1737 : closePrime 1737 :=
  ⟨3017171, by norm_num, by decide, by decide⟩
private theorem row_1738 : closePrime 1738 :=
  ⟨3020651, by norm_num, by decide, by decide⟩
private theorem row_1739 : closePrime 1739 :=
  ⟨3024137, by norm_num, by decide, by decide⟩
private theorem row_1740 : closePrime 1740 :=
  ⟨3027617, by norm_num, by decide, by decide⟩
private theorem row_1741 : closePrime 1741 :=
  ⟨3031103, by norm_num, by decide, by decide⟩
private theorem row_1742 : closePrime 1742 :=
  ⟨3034573, by norm_num, by decide, by decide⟩
private theorem row_1743 : closePrime 1743 :=
  ⟨3038071, by norm_num, by decide, by decide⟩
private theorem row_1744 : closePrime 1744 :=
  ⟨3041551, by norm_num, by decide, by decide⟩
private theorem row_1745 : closePrime 1745 :=
  ⟨3045041, by norm_num, by decide, by decide⟩
private theorem row_1746 : closePrime 1746 :=
  ⟨3048523, by norm_num, by decide, by decide⟩
private theorem row_1747 : closePrime 1747 :=
  ⟨3052033, by norm_num, by decide, by decide⟩
private theorem row_1748 : closePrime 1748 :=
  ⟨3055513, by norm_num, by decide, by decide⟩
private theorem row_1749 : closePrime 1749 :=
  ⟨3059003, by norm_num, by decide, by decide⟩
private theorem row_1750 : closePrime 1750 :=
  ⟨3062509, by norm_num, by decide, by decide⟩
private theorem row_1751 : closePrime 1751 :=
  ⟨3066017, by norm_num, by decide, by decide⟩
private theorem row_1752 : closePrime 1752 :=
  ⟨3069529, by norm_num, by decide, by decide⟩
private theorem row_1753 : closePrime 1753 :=
  ⟨3073013, by norm_num, by decide, by decide⟩
private theorem row_1754 : closePrime 1754 :=
  ⟨3076529, by norm_num, by decide, by decide⟩
private theorem row_1755 : closePrime 1755 :=
  ⟨3080029, by norm_num, by decide, by decide⟩
private theorem row_1756 : closePrime 1756 :=
  ⟨3083537, by norm_num, by decide, by decide⟩
private theorem row_1757 : closePrime 1757 :=
  ⟨3087053, by norm_num, by decide, by decide⟩
private theorem row_1758 : closePrime 1758 :=
  ⟨3090587, by norm_num, by decide, by decide⟩
private theorem row_1759 : closePrime 1759 :=
  ⟨3094099, by norm_num, by decide, by decide⟩
private theorem row_1760 : closePrime 1760 :=
  ⟨3097631, by norm_num, by decide, by decide⟩
private theorem row_1761 : closePrime 1761 :=
  ⟨3101141, by norm_num, by decide, by decide⟩
private theorem row_1762 : closePrime 1762 :=
  ⟨3104669, by norm_num, by decide, by decide⟩
private theorem row_1763 : closePrime 1763 :=
  ⟨3108173, by norm_num, by decide, by decide⟩
private theorem row_1764 : closePrime 1764 :=
  ⟨3111721, by norm_num, by decide, by decide⟩
private theorem row_1765 : closePrime 1765 :=
  ⟨3115237, by norm_num, by decide, by decide⟩
private theorem row_1766 : closePrime 1766 :=
  ⟨3118757, by norm_num, by decide, by decide⟩
private theorem row_1767 : closePrime 1767 :=
  ⟨3122299, by norm_num, by decide, by decide⟩
private theorem row_1768 : closePrime 1768 :=
  ⟨3125831, by norm_num, by decide, by decide⟩
private theorem row_1769 : closePrime 1769 :=
  ⟨3129383, by norm_num, by decide, by decide⟩
private theorem row_1770 : closePrime 1770 :=
  ⟨3132907, by norm_num, by decide, by decide⟩
private theorem row_1771 : closePrime 1771 :=
  ⟨3136447, by norm_num, by decide, by decide⟩
private theorem row_1772 : closePrime 1772 :=
  ⟨3139991, by norm_num, by decide, by decide⟩
private theorem row_1773 : closePrime 1773 :=
  ⟨3143533, by norm_num, by decide, by decide⟩
private theorem row_1774 : closePrime 1774 :=
  ⟨3147077, by norm_num, by decide, by decide⟩
private theorem row_1775 : closePrime 1775 :=
  ⟨3150643, by norm_num, by decide, by decide⟩
private theorem row_1776 : closePrime 1776 :=
  ⟨3154187, by norm_num, by decide, by decide⟩
private theorem row_1777 : closePrime 1777 :=
  ⟨3157751, by norm_num, by decide, by decide⟩
private theorem row_1778 : closePrime 1778 :=
  ⟨3161293, by norm_num, by decide, by decide⟩
private theorem row_1779 : closePrime 1779 :=
  ⟨3164851, by norm_num, by decide, by decide⟩
private theorem row_1780 : closePrime 1780 :=
  ⟨3168449, by norm_num, by decide, by decide⟩
private theorem row_1781 : closePrime 1781 :=
  ⟨3171967, by norm_num, by decide, by decide⟩
private theorem row_1782 : closePrime 1782 :=
  ⟨3175531, by norm_num, by decide, by decide⟩
private theorem row_1783 : closePrime 1783 :=
  ⟨3179107, by norm_num, by decide, by decide⟩
private theorem row_1784 : closePrime 1784 :=
  ⟨3182657, by norm_num, by decide, by decide⟩
private theorem row_1785 : closePrime 1785 :=
  ⟨3186229, by norm_num, by decide, by decide⟩
private theorem row_1786 : closePrime 1786 :=
  ⟨3189799, by norm_num, by decide, by decide⟩
private theorem row_1787 : closePrime 1787 :=
  ⟨3193381, by norm_num, by decide, by decide⟩
private theorem row_1788 : closePrime 1788 :=
  ⟨3196951, by norm_num, by decide, by decide⟩
private theorem row_1789 : closePrime 1789 :=
  ⟨3200543, by norm_num, by decide, by decide⟩
private theorem row_1790 : closePrime 1790 :=
  ⟨3204101, by norm_num, by decide, by decide⟩
private theorem row_1791 : closePrime 1791 :=
  ⟨3207689, by norm_num, by decide, by decide⟩
private theorem row_1792 : closePrime 1792 :=
  ⟨3211279, by norm_num, by decide, by decide⟩
private theorem row_1793 : closePrime 1793 :=
  ⟨3214867, by norm_num, by decide, by decide⟩
private theorem row_1794 : closePrime 1794 :=
  ⟨3218437, by norm_num, by decide, by decide⟩
private theorem row_1795 : closePrime 1795 :=
  ⟨3222031, by norm_num, by decide, by decide⟩
private theorem row_1796 : closePrime 1796 :=
  ⟨3225647, by norm_num, by decide, by decide⟩
private theorem row_1797 : closePrime 1797 :=
  ⟨3229231, by norm_num, by decide, by decide⟩
private theorem row_1798 : closePrime 1798 :=
  ⟨3232813, by norm_num, by decide, by decide⟩
private theorem row_1799 : closePrime 1799 :=
  ⟨3236407, by norm_num, by decide, by decide⟩
private theorem row_1800 : closePrime 1800 :=
  ⟨3240019, by norm_num, by decide, by decide⟩
private theorem row_1801 : closePrime 1801 :=
  ⟨3243613, by norm_num, by decide, by decide⟩
private theorem row_1802 : closePrime 1802 :=
  ⟨3247207, by norm_num, by decide, by decide⟩
private theorem row_1803 : closePrime 1803 :=
  ⟨3250811, by norm_num, by decide, by decide⟩
private theorem row_1804 : closePrime 1804 :=
  ⟨3254423, by norm_num, by decide, by decide⟩
private theorem row_1805 : closePrime 1805 :=
  ⟨3258029, by norm_num, by decide, by decide⟩
private theorem row_1806 : closePrime 1806 :=
  ⟨3261641, by norm_num, by decide, by decide⟩
private theorem row_1807 : closePrime 1807 :=
  ⟨3265331, by norm_num, by decide, by decide⟩
private theorem row_1808 : closePrime 1808 :=
  ⟨3268871, by norm_num, by decide, by decide⟩
private theorem row_1809 : closePrime 1809 :=
  ⟨3272491, by norm_num, by decide, by decide⟩
private theorem row_1810 : closePrime 1810 :=
  ⟨3276103, by norm_num, by decide, by decide⟩
private theorem row_1811 : closePrime 1811 :=
  ⟨3279737, by norm_num, by decide, by decide⟩
private theorem row_1812 : closePrime 1812 :=
  ⟨3283349, by norm_num, by decide, by decide⟩
private theorem row_1813 : closePrime 1813 :=
  ⟨3286991, by norm_num, by decide, by decide⟩
private theorem row_1814 : closePrime 1814 :=
  ⟨3290641, by norm_num, by decide, by decide⟩
private theorem row_1815 : closePrime 1815 :=
  ⟨3294233, by norm_num, by decide, by decide⟩
private theorem row_1816 : closePrime 1816 :=
  ⟨3297857, by norm_num, by decide, by decide⟩
private theorem row_1817 : closePrime 1817 :=
  ⟨3301499, by norm_num, by decide, by decide⟩
private theorem row_1818 : closePrime 1818 :=
  ⟨3305147, by norm_num, by decide, by decide⟩
private theorem row_1819 : closePrime 1819 :=
  ⟨3308777, by norm_num, by decide, by decide⟩
private theorem row_1820 : closePrime 1820 :=
  ⟨3312451, by norm_num, by decide, by decide⟩
private theorem row_1821 : closePrime 1821 :=
  ⟨3316057, by norm_num, by decide, by decide⟩
private theorem row_1822 : closePrime 1822 :=
  ⟨3319703, by norm_num, by decide, by decide⟩
private theorem row_1823 : closePrime 1823 :=
  ⟨3323399, by norm_num, by decide, by decide⟩
private theorem row_1824 : closePrime 1824 :=
  ⟨3326977, by norm_num, by decide, by decide⟩
private theorem row_1825 : closePrime 1825 :=
  ⟨3330641, by norm_num, by decide, by decide⟩
private theorem row_1826 : closePrime 1826 :=
  ⟨3334297, by norm_num, by decide, by decide⟩
private theorem row_1827 : closePrime 1827 :=
  ⟨3337931, by norm_num, by decide, by decide⟩
private theorem row_1828 : closePrime 1828 :=
  ⟨3341599, by norm_num, by decide, by decide⟩
private theorem row_1829 : closePrime 1829 :=
  ⟨3345247, by norm_num, by decide, by decide⟩
private theorem row_1830 : closePrime 1830 :=
  ⟨3348913, by norm_num, by decide, by decide⟩
private theorem row_1831 : closePrime 1831 :=
  ⟨3352571, by norm_num, by decide, by decide⟩
private theorem row_1832 : closePrime 1832 :=
  ⟨3356237, by norm_num, by decide, by decide⟩
private theorem row_1833 : closePrime 1833 :=
  ⟨3359899, by norm_num, by decide, by decide⟩
private theorem row_1834 : closePrime 1834 :=
  ⟨3363571, by norm_num, by decide, by decide⟩
private theorem row_1835 : closePrime 1835 :=
  ⟨3367253, by norm_num, by decide, by decide⟩
private theorem row_1836 : closePrime 1836 :=
  ⟨3370907, by norm_num, by decide, by decide⟩
private theorem row_1837 : closePrime 1837 :=
  ⟨3374599, by norm_num, by decide, by decide⟩
private theorem row_1838 : closePrime 1838 :=
  ⟨3378253, by norm_num, by decide, by decide⟩
private theorem row_1839 : closePrime 1839 :=
  ⟨3381923, by norm_num, by decide, by decide⟩
private theorem row_1840 : closePrime 1840 :=
  ⟨3385609, by norm_num, by decide, by decide⟩
private theorem row_1841 : closePrime 1841 :=
  ⟨3389299, by norm_num, by decide, by decide⟩
private theorem row_1842 : closePrime 1842 :=
  ⟨3392993, by norm_num, by decide, by decide⟩
private theorem row_1843 : closePrime 1843 :=
  ⟨3396661, by norm_num, by decide, by decide⟩
private theorem row_1844 : closePrime 1844 :=
  ⟨3400361, by norm_num, by decide, by decide⟩
private theorem row_1845 : closePrime 1845 :=
  ⟨3404033, by norm_num, by decide, by decide⟩
private theorem row_1846 : closePrime 1846 :=
  ⟨3407743, by norm_num, by decide, by decide⟩
private theorem row_1847 : closePrime 1847 :=
  ⟨3411433, by norm_num, by decide, by decide⟩
private theorem row_1848 : closePrime 1848 :=
  ⟨3415123, by norm_num, by decide, by decide⟩
private theorem row_1849 : closePrime 1849 :=
  ⟨3418829, by norm_num, by decide, by decide⟩
private theorem row_1850 : closePrime 1850 :=
  ⟨3422501, by norm_num, by decide, by decide⟩

set_option maxHeartbeats 8000000 in
private theorem nearby (n : ℕ) (hl : 1550 < n) (hu : n ≤ 1850) : closePrime n := by
  interval_cases n
  · exact row_1551
  · exact row_1552
  · exact row_1553
  · exact row_1554
  · exact row_1555
  · exact row_1556
  · exact row_1557
  · exact row_1558
  · exact row_1559
  · exact row_1560
  · exact row_1561
  · exact row_1562
  · exact row_1563
  · exact row_1564
  · exact row_1565
  · exact row_1566
  · exact row_1567
  · exact row_1568
  · exact row_1569
  · exact row_1570
  · exact row_1571
  · exact row_1572
  · exact row_1573
  · exact row_1574
  · exact row_1575
  · exact row_1576
  · exact row_1577
  · exact row_1578
  · exact row_1579
  · exact row_1580
  · exact row_1581
  · exact row_1582
  · exact row_1583
  · exact row_1584
  · exact row_1585
  · exact row_1586
  · exact row_1587
  · exact row_1588
  · exact row_1589
  · exact row_1590
  · exact row_1591
  · exact row_1592
  · exact row_1593
  · exact row_1594
  · exact row_1595
  · exact row_1596
  · exact row_1597
  · exact row_1598
  · exact row_1599
  · exact row_1600
  · exact row_1601
  · exact row_1602
  · exact row_1603
  · exact row_1604
  · exact row_1605
  · exact row_1606
  · exact row_1607
  · exact row_1608
  · exact row_1609
  · exact row_1610
  · exact row_1611
  · exact row_1612
  · exact row_1613
  · exact row_1614
  · exact row_1615
  · exact row_1616
  · exact row_1617
  · exact row_1618
  · exact row_1619
  · exact row_1620
  · exact row_1621
  · exact row_1622
  · exact row_1623
  · exact row_1624
  · exact row_1625
  · exact row_1626
  · exact row_1627
  · exact row_1628
  · exact row_1629
  · exact row_1630
  · exact row_1631
  · exact row_1632
  · exact row_1633
  · exact row_1634
  · exact row_1635
  · exact row_1636
  · exact row_1637
  · exact row_1638
  · exact row_1639
  · exact row_1640
  · exact row_1641
  · exact row_1642
  · exact row_1643
  · exact row_1644
  · exact row_1645
  · exact row_1646
  · exact row_1647
  · exact row_1648
  · exact row_1649
  · exact row_1650
  · exact row_1651
  · exact row_1652
  · exact row_1653
  · exact row_1654
  · exact row_1655
  · exact row_1656
  · exact row_1657
  · exact row_1658
  · exact row_1659
  · exact row_1660
  · exact row_1661
  · exact row_1662
  · exact row_1663
  · exact row_1664
  · exact row_1665
  · exact row_1666
  · exact row_1667
  · exact row_1668
  · exact row_1669
  · exact row_1670
  · exact row_1671
  · exact row_1672
  · exact row_1673
  · exact row_1674
  · exact row_1675
  · exact row_1676
  · exact row_1677
  · exact row_1678
  · exact row_1679
  · exact row_1680
  · exact row_1681
  · exact row_1682
  · exact row_1683
  · exact row_1684
  · exact row_1685
  · exact row_1686
  · exact row_1687
  · exact row_1688
  · exact row_1689
  · exact row_1690
  · exact row_1691
  · exact row_1692
  · exact row_1693
  · exact row_1694
  · exact row_1695
  · exact row_1696
  · exact row_1697
  · exact row_1698
  · exact row_1699
  · exact row_1700
  · exact row_1701
  · exact row_1702
  · exact row_1703
  · exact row_1704
  · exact row_1705
  · exact row_1706
  · exact row_1707
  · exact row_1708
  · exact row_1709
  · exact row_1710
  · exact row_1711
  · exact row_1712
  · exact row_1713
  · exact row_1714
  · exact row_1715
  · exact row_1716
  · exact row_1717
  · exact row_1718
  · exact row_1719
  · exact row_1720
  · exact row_1721
  · exact row_1722
  · exact row_1723
  · exact row_1724
  · exact row_1725
  · exact row_1726
  · exact row_1727
  · exact row_1728
  · exact row_1729
  · exact row_1730
  · exact row_1731
  · exact row_1732
  · exact row_1733
  · exact row_1734
  · exact row_1735
  · exact row_1736
  · exact row_1737
  · exact row_1738
  · exact row_1739
  · exact row_1740
  · exact row_1741
  · exact row_1742
  · exact row_1743
  · exact row_1744
  · exact row_1745
  · exact row_1746
  · exact row_1747
  · exact row_1748
  · exact row_1749
  · exact row_1750
  · exact row_1751
  · exact row_1752
  · exact row_1753
  · exact row_1754
  · exact row_1755
  · exact row_1756
  · exact row_1757
  · exact row_1758
  · exact row_1759
  · exact row_1760
  · exact row_1761
  · exact row_1762
  · exact row_1763
  · exact row_1764
  · exact row_1765
  · exact row_1766
  · exact row_1767
  · exact row_1768
  · exact row_1769
  · exact row_1770
  · exact row_1771
  · exact row_1772
  · exact row_1773
  · exact row_1774
  · exact row_1775
  · exact row_1776
  · exact row_1777
  · exact row_1778
  · exact row_1779
  · exact row_1780
  · exact row_1781
  · exact row_1782
  · exact row_1783
  · exact row_1784
  · exact row_1785
  · exact row_1786
  · exact row_1787
  · exact row_1788
  · exact row_1789
  · exact row_1790
  · exact row_1791
  · exact row_1792
  · exact row_1793
  · exact row_1794
  · exact row_1795
  · exact row_1796
  · exact row_1797
  · exact row_1798
  · exact row_1799
  · exact row_1800
  · exact row_1801
  · exact row_1802
  · exact row_1803
  · exact row_1804
  · exact row_1805
  · exact row_1806
  · exact row_1807
  · exact row_1808
  · exact row_1809
  · exact row_1810
  · exact row_1811
  · exact row_1812
  · exact row_1813
  · exact row_1814
  · exact row_1815
  · exact row_1816
  · exact row_1817
  · exact row_1818
  · exact row_1819
  · exact row_1820
  · exact row_1821
  · exact row_1822
  · exact row_1823
  · exact row_1824
  · exact row_1825
  · exact row_1826
  · exact row_1827
  · exact row_1828
  · exact row_1829
  · exact row_1830
  · exact row_1831
  · exact row_1832
  · exact row_1833
  · exact row_1834
  · exact row_1835
  · exact row_1836
  · exact row_1837
  · exact row_1838
  · exact row_1839
  · exact row_1840
  · exact row_1841
  · exact row_1842
  · exact row_1843
  · exact row_1844
  · exact row_1845
  · exact row_1846
  · exact row_1847
  · exact row_1848
  · exact row_1849
  · exact row_1850

theorem OMA.solution : OMA.R_oeis_a224363_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨p, hp, hn, hb⟩ := nearby n hl hu
  refine ⟨p, hp, ?_, ?_⟩
  · simpa only [sq] using hn
  · nlinarith
