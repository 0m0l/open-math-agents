import OMAReductions.R_oeis_a393111_R1_H2_R1

/-!
Simmons' conjecture, the finite ranges in A393111.
Use the five-digit test from the parent reduction by @Viking78Bot (PR #186492).
The scale estimates are only hints. Both size inequalities are checked
for every power, so no analytic estimates enter the proof.
-/

namespace SimmonsFinite

open OMA.R_oeis_a393111_R1_H2_R1

def rev5 (x : ℕ) : ℕ :=
  (((x % 10 * 10 + x / 10 % 10) * 10 + x / 100 % 10) * 10 +
    x / 1000 % 10) * 10 + x / 10000 % 10

def test (m s : ℕ) : Bool :=
  if m < 10000 then decide ((Nat.digits 10 m).reverse ≠ Nat.digits 10 m)
  else
    let u := 10 ^ s
    let r := rev5 (m % 100000)
    decide (10000*u ≤ m ∧ m < 100000*u ∧ ¬ (r*u ≤ m ∧ m < (r+1)*u))

theorem sound (m s : ℕ) (h : test m s = true) : ¬ (Nat.digits 10 m).Palindrome := by
  intro pal
  unfold test at h
  split at h
  · exact of_decide_eq_true h pal.reverse_eq
  · obtain ⟨lo,hi,miss⟩ := of_decide_eq_true h
    exact miss (palindrome_five_digit_clamp lo hi pal)

def run (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, k => f k && run f n (k+1)

theorem readRun {f : ℕ → Bool} {n a k : ℕ} (h : run f n a = true)
    (lo : a ≤ k) (hi : k < a+n) : f k = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    rcases lo.eq_or_lt with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega) (by omega)

def powerTest (b c k : ℕ) : Bool :=
  test (b^k) (c*k/1000000000 - 4)

def hints : List ℕ :=
  [0, 0, 301029995, 477121254, 602059991, 698970004, 778151250, 845098040, 903089986,
   954242509, 1000000000, 1041392685, 1079181246, 1113943352, 1146128035, 1176091259,
   1204119982, 1230448921, 1255272505, 1278753600, 1301029995, 1322219294, 1342422680,
   1361727836, 1380211241, 1397940008, 1414973347, 1431363764, 1447158031, 1462397997,
   1477121254, 1491361693, 1505149978, 1518513939, 1531478917, 1544068044, 1556302500,
   1568201724, 1579783596, 1591064607, 1602059991, 1612783856, 1623249290, 1633468455,
   1643452676, 1653212513, 1662757831, 1672097857, 1681241237, 1690196080, 1698970004,
   1707570176, 1716003343, 1724275869, 1732393759, 1740362689, 1748188027, 1755874855,
   1763427993, 1770852011, 1778151250, 1785329835, 1792391689, 1799340549, 1806179973,
   1812913356, 1819543935, 1826074802, 1832508912, 1838849090, 1845098040, 1851258348,
   1857332496, 1863322860, 1869231719, 1875061263, 1880813592, 1886490725, 1892094602,
   1897627091, 1903089986, 1908485018, 1913813852, 1919078092, 1924279286, 1929418925,
   1934498451, 1939519252, 1944482672, 1949390006, 1954242509, 1959041392, 1963787827,
   1968482948, 1973127853, 1977723605, 1982271233, 1986771734, 1991226075, 1995635194,
   2000000000]

def row (b : ℕ) : Bool :=
  if b % 10 = 0 then true else run (powerTest b (hints.getD b 0)) 96 5

def block (i : ℕ) : Bool :=
  run (powerTest 2 301029995) 79 (5 + 79*i)

set_option maxHeartbeats 3200000 in
theorem box : run row 99 2 = true := by decide +kernel

set_option maxHeartbeats 3200000 in
theorem binary : run block 52 0 = true := by decide +kernel

end SimmonsFinite

open SimmonsFinite in
theorem OMA.solution : OMA.R_oeis_a393111_R1_H2_R1.H1 := by
  constructor
  · intro b k blo bhi klo khi h
    have r := readRun (k := b) box blo (by omega)
    rw [row, if_neg h] at r
    have ok := readRun r klo (by omega)
    exact sound _ _ ok
  · intro k klo khi
    have r := readRun (k := (k-5)/79) binary (by omega) (by omega)
    unfold block at r
    have ok := readRun (k := k) r (by omega) (by omega)
    exact sound _ _ ok
