import OMAReductions.R_oeis_a259764_R1

/-!
A259764, finite range. Prime ranks are computed by counting strict
predecessors. If m < q ≤ m², divisibility by small primes is detected
by the gcd with m!. The count is split into blocks for kernel evaluation.
-/

namespace PrimeRank

private theorem gcd_iff {q m : ℕ} (hm : 2 ≤ m) (lo : m < q) (hi : q ≤ m ^ 2) :
    q.gcd (Nat.factorial m) = 1 ↔ q.Prime := by
  constructor
  · intro hc
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < q) hn
    have hl := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    have hq : q.minFac ≤ m := by nlinarith
    have hh := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial (by omega) hq)
    rw [hc] at hh
    have := Nat.dvd_one.mp hh
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

private def test (q : ℕ) : Bool :=
  if q ≤ 32 then decide q.Prime
  else if q ≤ 1024 then q.gcd (Nat.factorial 32) == 1
  else q.gcd (Nat.factorial 1000) == 1

private theorem test_eq {q : ℕ} (h : q ≤ 1000000) : test q = true ↔ q.Prime := by
  unfold test
  split_ifs with h₁ h₂
  · simp
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h₂
  · rw [beq_iff_eq]
    exact gcd_iff (by decide) (by omega) h

private def block (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => block x i + if test (x + i) then 1 else 0

private theorem block_add (x n : ℕ) (h : x + n ≤ 1000000) :
    Nat.count Nat.Prime (x + n) = Nat.count Nat.Prime x + block x n := by
  induction n with
  | zero => simp [block]
  | succ i ih =>
    rw [← add_assoc, Nat.count_succ, ih (by omega), block, add_assoc]
    simp only [test_eq (by omega : x + i ≤ 1000000)]

private def runs (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => runs x i + block (x + 512 * i) 512

set_option maxRecDepth 4096 in
private theorem runs_add (x n : ℕ) (h : x + 512 * n ≤ 1000000) :
    Nat.count Nat.Prime (x + 512 * n) = Nat.count Nat.Prime x + runs x n := by
  induction n with
  | zero => simp [runs]
  | succ i ih =>
    rw [Nat.mul_succ, ← add_assoc, block_add (x + 512 * i) 512 (by omega), ih (by omega), runs, add_assoc]

private def total (x n : ℕ) :=
  runs x (n / 512) + block (x + 512 * (n / 512)) (n % 512)

private theorem extend {x y a b : ℕ} (hx : Nat.count Nat.Prime x = a)
    (hxy : x ≤ y) (hy : y ≤ 1000000) (hab : a + total x (y - x) = b) :
    Nat.count Nat.Prime y = b := by
  have e : y = (x + 512 * ((y - x) / 512)) + (y - x) % 512 := by omega
  conv_lhs => rw [e]
  rw [block_add _ _ (by omega), runs_add _ _ (by omega), hx, add_assoc]
  exact hab

private theorem rank {q j : ℕ} (h : Nat.count Nat.Prime q = j)
    (hp : q.Prime) : Nat.nth Nat.Prime j = q := by
  rw [← h]
  exact Nat.nth_count hp

private theorem c0 : Nat.count Nat.Prime 0 = 0 := by simp

set_option maxRecDepth 8000 in
private theorem c5 : Nat.count Nat.Prime 5 = 2 :=
  extend c0 (by decide) (by decide) (by decide +kernel)

private theorem p5 : Nat.nth Nat.Prime 2 = 5 :=
  rank c5 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c37 : Nat.count Nat.Prime 37 = 11 :=
  extend c5 (by decide) (by decide) (by decide +kernel)

private theorem p37 : Nat.nth Nat.Prime 11 = 37 :=
  rank c37 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c101 : Nat.count Nat.Prime 101 = 25 :=
  extend c37 (by decide) (by decide) (by decide +kernel)

private theorem p101 : Nat.nth Nat.Prime 25 = 101 :=
  rank c101 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c197 : Nat.count Nat.Prime 197 = 44 :=
  extend c101 (by decide) (by decide) (by decide +kernel)

private theorem p197 : Nat.nth Nat.Prime 44 = 197 :=
  rank c197 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c257 : Nat.count Nat.Prime 257 = 54 :=
  extend c197 (by decide) (by decide) (by decide +kernel)

private theorem p257 : Nat.nth Nat.Prime 54 = 257 :=
  rank c257 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c677 : Nat.count Nat.Prime 677 = 122 :=
  extend c257 (by decide) (by decide) (by decide +kernel)

private theorem p677 : Nat.nth Nat.Prime 122 = 677 :=
  rank c677 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c12101 : Nat.count Nat.Prime 12101 = 1447 :=
  extend c677 (by decide) (by decide) (by decide +kernel)

private theorem p12101 : Nat.nth Nat.Prime 1447 = 12101 :=
  rank c12101 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c14401 : Nat.count Nat.Prime 14401 = 1686 :=
  extend c12101 (by decide) (by decide) (by decide +kernel)

private theorem p14401 : Nat.nth Nat.Prime 1686 = 14401 :=
  rank c14401 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c20000 : Nat.count Nat.Prime 20000 = 2262 :=
  extend c14401 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c40000 : Nat.count Nat.Prime 40000 = 4203 :=
  extend c20000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c60000 : Nat.count Nat.Prime 60000 = 6057 :=
  extend c40000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c62501 : Nat.count Nat.Prime 62501 = 6275 :=
  extend c60000 (by decide) (by decide) (by decide +kernel)

private theorem p62501 : Nat.nth Nat.Prime 6275 = 62501 :=
  rank c62501 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c67601 : Nat.count Nat.Prime 67601 = 6735 :=
  extend c62501 (by decide) (by decide) (by decide +kernel)

private theorem p67601 : Nat.nth Nat.Prime 6735 = 67601 :=
  rank c67601 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c80000 : Nat.count Nat.Prime 80000 = 7837 :=
  extend c67601 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c100000 : Nat.count Nat.Prime 100000 = 9592 :=
  extend c80000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c120000 : Nat.count Nat.Prime 120000 = 11301 :=
  extend c100000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c140000 : Nat.count Nat.Prime 140000 = 13010 :=
  extend c120000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c160000 : Nat.count Nat.Prime 160000 = 14683 :=
  extend c140000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c180000 : Nat.count Nat.Prime 180000 = 16342 :=
  extend c160000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c200000 : Nat.count Nat.Prime 200000 = 17984 :=
  extend c180000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c220000 : Nat.count Nat.Prime 220000 = 19618 :=
  extend c200000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c240000 : Nat.count Nat.Prime 240000 = 21221 :=
  extend c220000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c260000 : Nat.count Nat.Prime 260000 = 22837 :=
  extend c240000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c280000 : Nat.count Nat.Prime 280000 = 24432 :=
  extend c260000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c300000 : Nat.count Nat.Prime 300000 = 25997 :=
  extend c280000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c320000 : Nat.count Nat.Prime 320000 = 27608 :=
  extend c300000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c340000 : Nat.count Nat.Prime 340000 = 29182 :=
  extend c320000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c341057 : Nat.count Nat.Prime 341057 = 29269 :=
  extend c340000 (by decide) (by decide) (by decide +kernel)

private theorem p341057 : Nat.nth Nat.Prime 29269 = 341057 :=
  rank c341057 ((test_eq (by decide)).mp (by decide +kernel))

set_option maxRecDepth 8000 in
private theorem c360000 : Nat.count Nat.Prime 360000 = 30757 :=
  extend c341057 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c380000 : Nat.count Nat.Prime 380000 = 32300 :=
  extend c360000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c400000 : Nat.count Nat.Prime 400000 = 33860 :=
  extend c380000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c420000 : Nat.count Nat.Prime 420000 = 35390 :=
  extend c400000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c440000 : Nat.count Nat.Prime 440000 = 36941 :=
  extend c420000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c460000 : Nat.count Nat.Prime 460000 = 38458 :=
  extend c440000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c480000 : Nat.count Nat.Prime 480000 = 40005 :=
  extend c460000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c500000 : Nat.count Nat.Prime 500000 = 41538 :=
  extend c480000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c520000 : Nat.count Nat.Prime 520000 = 43061 :=
  extend c500000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c540000 : Nat.count Nat.Prime 540000 = 44572 :=
  extend c520000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c560000 : Nat.count Nat.Prime 560000 = 46072 :=
  extend c540000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c580000 : Nat.count Nat.Prime 580000 = 47588 :=
  extend c560000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c600000 : Nat.count Nat.Prime 600000 = 49098 :=
  extend c580000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c620000 : Nat.count Nat.Prime 620000 = 50612 :=
  extend c600000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c640000 : Nat.count Nat.Prime 640000 = 52074 :=
  extend c620000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c660000 : Nat.count Nat.Prime 660000 = 53564 :=
  extend c640000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c680000 : Nat.count Nat.Prime 680000 = 55063 :=
  extend c660000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c700000 : Nat.count Nat.Prime 700000 = 56543 :=
  extend c680000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c720000 : Nat.count Nat.Prime 720000 = 58029 :=
  extend c700000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c740000 : Nat.count Nat.Prime 740000 = 59531 :=
  extend c720000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c760000 : Nat.count Nat.Prime 760000 = 60978 :=
  extend c740000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c780000 : Nat.count Nat.Prime 780000 = 62468 :=
  extend c760000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c800000 : Nat.count Nat.Prime 800000 = 63951 :=
  extend c780000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c820000 : Nat.count Nat.Prime 820000 = 65416 :=
  extend c800000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c840000 : Nat.count Nat.Prime 840000 = 66890 :=
  extend c820000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c860000 : Nat.count Nat.Prime 860000 = 68342 :=
  extend c840000 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
private theorem c876097 : Nat.count Nat.Prime 876097 = 69537 :=
  extend c860000 (by decide) (by decide) (by decide +kernel)

private theorem p876097 : Nat.nth Nat.Prime 69537 = 876097 :=
  rank c876097 ((test_eq (by decide)).mp (by decide +kernel))

end PrimeRank

open PrimeRank
theorem OMA.solution : OMA.R_oeis_a259764_R1.H1 := by
  intro n lo hi
  interval_cases n
  · refine ⟨3, by norm_num, 2, ?_⟩
    change Nat.nth Nat.Prime 2 - 1 = 2 * 2
    rw [p5]
  · refine ⟨13, by norm_num, 10, ?_⟩
    change Nat.nth Nat.Prime 25 - 1 = 10 * 10
    rw [p101]
  · refine ⟨41, by norm_num, 26, ?_⟩
    change Nat.nth Nat.Prime 122 - 1 = 26 * 26
    rw [p677]
  · refine ⟨3, by norm_num, 6, ?_⟩
    change Nat.nth Nat.Prime 11 - 1 = 6 * 6
    rw [p37]
  · refine ⟨11, by norm_num, 16, ?_⟩
    change Nat.nth Nat.Prime 54 - 1 = 16 * 16
    rw [p257]
  · refine ⟨2, by norm_num, 6, ?_⟩
    change Nat.nth Nat.Prime 11 - 1 = 6 * 6
    rw [p37]
  · refine ⟨241, by norm_num, 120, ?_⟩
    change Nat.nth Nat.Prime 1686 - 1 = 120 * 120
    rw [p14401]
  · refine ⟨181, by norm_num, 110, ?_⟩
    change Nat.nth Nat.Prime 1447 - 1 = 110 * 110
    rw [p12101]
  · refine ⟨5, by norm_num, 14, ?_⟩
    change Nat.nth Nat.Prime 44 - 1 = 14 * 14
    rw [p197]
  · refine ⟨2927, by norm_num, 584, ?_⟩
    change Nat.nth Nat.Prime 29269 - 1 = 584 * 584
    rw [p341057]
  · refine ⟨5, by norm_num, 16, ?_⟩
    change Nat.nth Nat.Prime 54 - 1 = 16 * 16
    rw [p257]
  · refine ⟨523, by norm_num, 250, ?_⟩
    change Nat.nth Nat.Prime 6275 - 1 = 250 * 250
    rw [p62501]
  · refine ⟨2, by norm_num, 10, ?_⟩
    change Nat.nth Nat.Prime 25 - 1 = 10 * 10
    rw [p101]
  · refine ⟨4967, by norm_num, 936, ?_⟩
    change Nat.nth Nat.Prime 69537 - 1 = 936 * 936
    rw [p876097]
  · refine ⟨3, by norm_num, 14, ?_⟩
    change Nat.nth Nat.Prime 44 - 1 = 14 * 14
    rw [p197]
  · refine ⟨421, by norm_num, 260, ?_⟩
    change Nat.nth Nat.Prime 6735 - 1 = 260 * 260
    rw [p67601]
