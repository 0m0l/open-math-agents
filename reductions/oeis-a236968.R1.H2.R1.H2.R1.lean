import OMAReductions.R_oeis_a236968_R1_H2_R1
import Mathlib

/-
  Every n with 1501 < n ≤ 1651 satisfies the leftover claim H2 of oeis-a236968.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 1651.
-/


namespace OMA.R_oeis_a236968_R1_H2_R1_H2_R1

private theorem exists_1502 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1502 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1495, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1503 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1503 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1502, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1504 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1504 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1505 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1505 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1498, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1506 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1506 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1505, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1507 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1507 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1504, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1508 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1508 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1509 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1509 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1508, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1510 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1510 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1505, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1511 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1511 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1510, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1512 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1512 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1513 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1513 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1514 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1514 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1515 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1515 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1514, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1516 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1516 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1517 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1517 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1516, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1518 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1518 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1415, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1519 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1519 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1514, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1520 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1520 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1521 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1521 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1520, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1522 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1522 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1523 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1523 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1522, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1524 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1524 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1525 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1525 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1502, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1526 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1526 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1525, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1527 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1527 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1510, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1528 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1528 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1505, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1529 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1529 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1528, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1530 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1530 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1531 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1531 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1526, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1532 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1532 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1533 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1533 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1516, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1534 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1534 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1535 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1535 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1530, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1536 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1536 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1537 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1537 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1532, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1538 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1538 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1539 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1539 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1538, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1540 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1540 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1541 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1541 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1524, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1542 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1542 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1543 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1543 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1538, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1544 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1544 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1545 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1545 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1544, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1546 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1546 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1547 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1547 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1546, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1548 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1548 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1549 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1549 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1544, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1550 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1550 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1551 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1551 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1550, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1552 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1552 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1553 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1553 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1552, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1554 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1554 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1553, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1555 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1555 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1554, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1556 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1556 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1557 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1557 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1552, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1558 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1558 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1559 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1559 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 1512, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1560 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1560 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1561 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1561 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1554, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1562 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1562 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1563 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1563 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1562, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1564 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1564 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1565 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1565 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1560, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1566 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1566 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1565, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1567 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1567 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1550, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1568 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1568 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1567, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1569 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1569 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1568, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1570 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1570 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨33, 1537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1571 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1571 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1566, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1572 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1572 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1573 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1573 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1572, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1574 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1574 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1575 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1575 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1574, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1576 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1576 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1577 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1577 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1570, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1578 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1578 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1579 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1579 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1576, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1580 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1580 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1581 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1581 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1558, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1582 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1582 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1583 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1583 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1582, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1584 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1584 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1585 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1585 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1560, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1586 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1586 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1587 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1587 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1582, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1588 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1588 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1589 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1589 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨33, 1556, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1590 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1590 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨95, 1495, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1591 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1591 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1584, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1592 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1592 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 1545, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1593 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1593 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1590, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1594 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1594 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1595 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1595 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1594, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1596 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1596 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨87, 1509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1597 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1597 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1596, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1598 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1598 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1599 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1599 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1574, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1600 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1600 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1601 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1601 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1600, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1602 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1602 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1603 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1603 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1600, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1604 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1604 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1605 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1605 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1598, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1606 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1606 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1607 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1607 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1600, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1608 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1608 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1609 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1609 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1592, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1610 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1610 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1611 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1611 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨33, 1578, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1612 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1612 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1613 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1613 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1606, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1614 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1614 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1615 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1615 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 1568, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1616 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1616 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1615, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1617 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1617 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1540, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1618 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1618 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1619 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1619 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1618, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1620 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1620 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1621 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1621 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1622 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1622 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1623 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1623 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1624 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1624 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨47, 1577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1625 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1625 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1624, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1626 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1626 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1625, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1627 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1627 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1626, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1628 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1628 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1629 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1629 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1624, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1630 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1630 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1623, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1631 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1631 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨33, 1598, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1632 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1632 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1633 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1633 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1626, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1634 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1634 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1635 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1635 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1634, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1636 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1636 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1637 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1637 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1620, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1638 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1638 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1639 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1639 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1638, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1640 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1640 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1641 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1641 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1640, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1642 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1642 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1643 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1643 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1644 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1644 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨313, 1331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1645 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1645 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1646 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1646 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1647 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1647 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1646, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1648 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1648 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1649 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1649 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1642, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1650 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1650 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1645, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1651 :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1651 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1650, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_block_1502_1521 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n ≤ 1521) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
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
  ∀ n : ℕ, 1501 < n → n ≤ 1651 →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1651 < n →
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a236968_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 1651 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a236968_R1_H2_R1_H2_R1
