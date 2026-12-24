import OMAReductions.R_oeis_a008839_R1_H2_R1

/-!
# A008839, second branch, first group of residues
Credit: @Deldor14

The scan now grows linearly with k. Two rational bounds for log10(5)
with cross determinant one leave at most floor(k/2975394303)+2
leading decimal digits. The proof uses only integer inequalities.
Starting with the remainder of 5^(k-d) divided by 2^d, read all d
low digits via the descending recurrence from my disjoint #300407.
Only the quotient of that same division remains to be studied on
survivors. For k below 2975394303 this quotient has at most two digits.

A separate calculation using 160 places covers all 434176 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H2_R1_H1_R1

private lemma digit (x i m : ℕ) (h : i < m) :
    x / 10^i % 10 = x % 10^m / 10^i % 10 := by
  have hd : 10^i * 10 ∣ 10^m := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 h
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10^m),
    Nat.mod_mod_of_dvd x hd]


private lemma extract (r t d a : ℕ) (hr : d ≤ r)
    (h : (5:ℕ)^(16384*t) ≡ a [MOD 2^d]) :
    5^(r+16384*t) % 10^d = 5^d * ((5^(r-d) * a) % 2^d) := by
  calc
    _ = (5^d * (5^(r-d) * 5^(16384*t))) % (5^d * 2^d) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr, ← pow_add, ← mul_pow]
      rfl
    _ = _ := by
      rw [Nat.mul_mod_mul_left]
      exact congrArg (fun z : ℕ => 5^d * z) (h.mul_left (5^(r-d)))

private lemma stride (r t : ℕ) (hr : 160 ≤ r) :
    5^(r + 16384*t) % 10^160 =
      5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160) := by
  have h : (5 : ℕ)^16384 ≡ 428734345398535431945072739503177578807493066753 [MOD 2^160] := by decide +kernel
  have h32 : (428734345398535431945072739503177578807493066753 : ℕ)^32 ≡ 389227155413456354532643680764211396882791923713 [MOD 2^160] := by decide +kernel
  apply extract r t 160 _ hr
  rw [pow_mul]
  apply (h.pow t).trans
  conv_lhs => rw [← Nat.mod_add_div t 32, pow_add, pow_mul]
  exact (Nat.ModEq.refl _).mul (h32.pow _)

/-- The state before extracting digit i is the residue at precision i+1. -/
lemma digitAndCarry (k i : ℕ) (hi : i < k) :
    5^k / 10^i % 10 = 5 * (5^(k-(i+1)) % 2^(i+1)) / 2^i ∧
    5^(k-i) % 2^i = 5 * (5^(k-(i+1)) % 2^(i+1)) % 2^i := by
  constructor
  · have h := extract k 0 (i+1) 1 hi (by simp [Nat.ModEq])
    simp only [mul_zero, add_zero, mul_one] at h
    rw [← Nat.mod_mul_right_div_self, ← pow_succ, h, pow_succ 5 i,
        show (10:ℕ)^i = 5^i * 2^i by rw [← mul_pow]; rfl,
        mul_assoc, Nat.mul_div_mul_left _ _ (by positivity)]
  · have h := (Nat.mod_modEq (5^(k-(i+1))) (2^(i+1))).of_dvd
      (show 2^i ∣ 2^(i+1) from Nat.pow_dvd_pow 2 (by omega))
    rw [show k-i = k-(i+1)+1 by omega, pow_succ' 5 (k-(i+1))]
    exact h.symm.mul_left 5

/-- Bounds for the entire power, avoiding transcendental estimates. -/
lemma sharpSplit (k d : ℕ) (hd : d = 29384*k/42039) :
    10^d ≤ 5^k ∧ 5^k < 10^(k/2975394303+2+d) := by
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (42039:ℕ) ≠ 0)).mp
    calc
      _ = 10^(d*42039) := (pow_mul _ _ _).symm
      _ ≤ 10^(29384*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (10^29384)^k := pow_mul _ _ _
      _ ≤ (5^42039)^k := Nat.pow_le_pow_left (by decide +kernel) _
      _ = (5^k)^42039 := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  · have step : 49471*k < (k/2975394303+2+d)*70777 := by omega
    apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (70777:ℕ) ≠ 0)).mp
    calc
      _ = (5^70777)^k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ (10^49471)^k := Nat.pow_le_pow_left (by decide +kernel) _
      _ = 10^(49471*k) := (pow_mul _ _ _).symm
      _ < 10^((k/2975394303+2+d)*70777) := Nat.pow_lt_pow_right (by decide) step
      _ = _ := pow_mul _ _ _

-- High-part transfer as in @detochenko #272084, which cites
-- proofs/oeis-a300000.lean (mem_digits_of_div_pow).
private lemma liftZero {n d : ℕ} (h : 0 ∈ Nat.digits 10 (n / 10^d)) :
    0 ∈ Nat.digits 10 n := by
  induction d generalizing n with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at h
    have hh := ih h
    by_cases hn : n = 0
    · simp [hn] at hh
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ hh

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([234, 238, 239, 241, 243, 254, 259, 273, 275, 281, 286, 287, 298, 302, 303, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([362, 379, 399, 401, 402, 403, 409, 410, 411, 419, 431, 434, 435, 441, 442, 443, 447, 465, 466, 467, 478, 482, 483, 494, 495, 1259, 1262] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([1263, 1265, 1275, 1278, 1283, 1298, 1299, 1305, 1307, 1310, 1311, 1322, 1323, 1329, 1330, 1331, 1343, 1355, 1369, 1377, 1378, 1386, 1387, 1390, 1393, 1423] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([1433, 1434, 1435, 1451, 1454, 1455, 1457, 1465, 1466, 1467, 1470, 1471, 1483, 1489, 1490, 1491, 1498, 1502, 1503, 1505, 1506, 1507, 1514, 2282, 2283, 2286, 2287] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([2289, 2302, 2321, 2322, 2323, 2330, 2331, 2334, 2335, 2337, 2347, 2350, 2351, 2353, 2354, 2355, 2362, 2366, 2367, 2370, 2379, 2393, 2395, 2402, 2409, 2411] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([2414, 2427, 2451, 2467, 2478, 2481, 2482, 2490, 2491, 2495, 2507, 2513, 2515, 2526, 2527, 2529, 2530, 2531, 2538, 2542, 2543, 3306, 3307, 3310, 3311, 3314, 3315] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([3323, 3326, 3327, 3331, 3345, 3346, 3347, 3353, 3354, 3355, 3358, 3359, 3369, 3370, 3371, 3374, 3375, 3377, 3385, 3386, 3390, 3391, 3419, 3425, 3426, 3438] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([3441, 3473, 3474, 3475, 3481, 3482, 3499, 3502, 3505, 3506, 3513, 3514, 3515, 3518, 3539, 3551, 3553, 3554, 3555, 3562, 3566, 3567, 3569, 4330, 4331, 4334, 4337] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 53 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([234, 238, 239, 241, 243, 254, 259, 273, 275, 281, 286, 287, 298, 302, 303, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347, 362, 379, 399, 401, 402, 403, 409, 410, 411, 419, 431, 434, 435, 441, 442, 443, 447, 465, 466, 467, 478, 482, 483, 494, 495, 1259, 1262] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 q

/-- Rows 54 to 106 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([1263, 1265, 1275, 1278, 1283, 1298, 1299, 1305, 1307, 1310, 1311, 1322, 1323, 1329, 1330, 1331, 1343, 1355, 1369, 1377, 1378, 1386, 1387, 1390, 1393, 1423, 1433, 1434, 1435, 1451, 1454, 1455, 1457, 1465, 1466, 1467, 1470, 1471, 1483, 1489, 1490, 1491, 1498, 1502, 1503, 1505, 1506, 1507, 1514, 2282, 2283, 2286, 2287] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 q

/-- Rows 107 to 159 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([2289, 2302, 2321, 2322, 2323, 2330, 2331, 2334, 2335, 2337, 2347, 2350, 2351, 2353, 2354, 2355, 2362, 2366, 2367, 2370, 2379, 2393, 2395, 2402, 2409, 2411, 2414, 2427, 2451, 2467, 2478, 2481, 2482, 2490, 2491, 2495, 2507, 2513, 2515, 2526, 2527, 2529, 2530, 2531, 2538, 2542, 2543, 3306, 3307, 3310, 3311, 3314, 3315] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 q

/-- Rows 160 to 212 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([3323, 3326, 3327, 3331, 3345, 3346, 3347, 3353, 3354, 3355, 3358, 3359, 3369, 3370, 3371, 3374, 3375, 3377, 3385, 3386, 3390, 3391, 3419, 3425, 3426, 3438, 3441, 3473, 3474, 3475, 3481, 3482, 3499, 3502, 3505, 3506, 3513, 3514, 3515, 3518, 3539, 3551, 3553, 3554, 3555, 3562, 3566, 3567, 3569, 4330, 4331, 4334, 4337] : List ℕ) →
    ∀ d : ℕ, d = 29384*k/42039 →
    ∀ q : ℕ, q = 5^(k-d) / 2^d → 1 ≤ q → q < 10^(k/2975394303+2) →
    (∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 q


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H2_R1.H1 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([234, 238, 239, 241, 243, 254, 259, 273, 275, 281, 286, 287, 298, 302, 303, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347, 362, 379, 399, 401, 402, 403, 409, 410, 411, 419, 431, 434, 435, 441, 442, 443, 447, 465, 466, 467, 478, 482, 483, 494, 495, 1259, 1262] ++ [1263, 1265, 1275, 1278, 1283, 1298, 1299, 1305, 1307, 1310, 1311, 1322, 1323, 1329, 1330, 1331, 1343, 1355, 1369, 1377, 1378, 1386, 1387, 1390, 1393, 1423, 1433, 1434, 1435, 1451, 1454, 1455, 1457, 1465, 1466, 1467, 1470, 1471, 1483, 1489, 1490, 1491, 1498, 1502, 1503, 1505, 1506, 1507, 1514, 2282, 2283, 2286, 2287]) ++ ([2289, 2302, 2321, 2322, 2323, 2330, 2331, 2334, 2335, 2337, 2347, 2350, 2351, 2353, 2354, 2355, 2362, 2366, 2367, 2370, 2379, 2393, 2395, 2402, 2409, 2411, 2414, 2427, 2451, 2467, 2478, 2481, 2482, 2490, 2491, 2495, 2507, 2513, 2515, 2526, 2527, 2529, 2530, 2531, 2538, 2542, 2543, 3306, 3307, 3310, 3311, 3314, 3315] ++ [3323, 3326, 3327, 3331, 3345, 3346, 3347, 3353, 3354, 3355, 3358, 3359, 3369, 3370, 3371, 3374, 3375, 3377, 3385, 3386, 3390, 3391, 3419, 3425, 3426, 3438, 3441, 3473, 3474, 3475, 3481, 3482, 3499, 3502, 3505, 3506, 3513, 3514, 3515, 3518, 3539, 3551, 3553, 3554, 3555, 3562, 3566, 3567, 3569, 4330, 4331, 4334, 4337]))
  have proj : ([234, 238, 239, 241, 243, 254, 259, 273, 275, 281, 286, 287, 298, 302, 303, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347, 362, 379, 399, 401, 402, 403, 409, 410, 411, 419, 431, 434, 435, 441, 442, 443, 447, 465, 466, 467, 478, 482, 483, 494, 495, 1259, 1262, 1263, 1265, 1275, 1278, 1283, 1298, 1299, 1305, 1307, 1310, 1311, 1322, 1323, 1329, 1330, 1331, 1343, 1355, 1369, 1377, 1378, 1386, 1387, 1390, 1393, 1423, 1433, 1434, 1435, 1451, 1454, 1455, 1457, 1465, 1466, 1467, 1470, 1471, 1483, 1489, 1490, 1491, 1498, 1502, 1503, 1505, 1506, 1507, 1514, 2282, 2283, 2286, 2287, 2289, 2302, 2321, 2322, 2323, 2330, 2331, 2334, 2335, 2337, 2347, 2350, 2351, 2353, 2354, 2355, 2362, 2366, 2367, 2370, 2379, 2393, 2395, 2402, 2409, 2411, 2414, 2427, 2451, 2467, 2478, 2481, 2482, 2490, 2491, 2495, 2507, 2513, 2515, 2526, 2527, 2529, 2530, 2531, 2538, 2542, 2543, 3306, 3307, 3310, 3311, 3314, 3315, 3323, 3326, 3327, 3331, 3345, 3346, 3347, 3353, 3354, 3355, 3358, 3359, 3369, 3370, 3371, 3374, 3375, 3377, 3385, 3386, 3390, 3391, 3419, 3425, 3426, 3438, 3441, 3473, 3474, 3475, 3481, 3482, 3499, 3502, 3505, 3506, 3513, 3514, 3515, 3518, 3539, 3551, 3553, 3554, 3555, 3562, 3566, 3567, 3569, 4330, 4331, 4334, 4337] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 234 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (234 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  let d := 29384*k/42039
  have hd : d ≤ k := by unfold d; omega
  obtain ⟨hlow,hhigh⟩ := sharpSplit k d rfl
  have size (i : ℕ) (hi : i < d) : 10^(i+1) ≤ 5^k :=
    le_trans (Nat.pow_le_pow_right (by decide) hi) hlow
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∃ u : ℕ → ℕ, u d = 5^(k-d) % 2^d ∧
      ∀ i : ℕ, i < d → u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1) := by
      refine ⟨fun i => 5^(k-i) % 2^i, rfl, ?_⟩
      intro i hi
      obtain ⟨ha,hr⟩ := digitAndCarry k i (hi.trans_le hd)
      refine ⟨hr, le_of_not_gt ?_⟩
      intro bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit i _ (size i hi)
      exact ha.trans (Nat.div_eq_of_lt bad)
    let q := 5^k / 10^d
    have eq : q = 5^(k-d) / 2^d := by
      unfold q
      rw [show (5:ℕ)^k = 5^d * 5^(k-d) by rw [← pow_add, Nat.add_sub_of_le hd],
          show (10:ℕ)^d = 5^d * 2^d by rw [← mul_pow]; rfl,
          Nat.mul_div_mul_left _ _ (by positivity)]
    have lowQ : 1 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hlow)
    have highQ : q < 10^(k/2975394303+2) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add]
      exact hhigh
    apply liftZero (d := d)
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h d rfl q eq lowQ highQ sieve
    · exact p2 k hl h d rfl q eq lowQ highQ sieve
    · exact p3 k hl h d rfl q eq lowQ highQ sieve
    · exact p4 k hl h d rfl q eq lowQ highQ sieve
  · have cert : (rows.all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([234, 238, 239, 241, 243, 254, 259, 273, 275, 281, 286, 287, 298, 302, 303, 306, 307, 313, 314, 318, 319, 322, 323, 331, 345, 347] : List ℕ) ++ [362, 379, 399, 401, 402, 403, 409, 410, 411, 419, 431, 434, 435, 441, 442, 443, 447, 465, 466, 467, 478, 482, 483, 494, 495, 1259, 1262]) ++ ([1263, 1265, 1275, 1278, 1283, 1298, 1299, 1305, 1307, 1310, 1311, 1322, 1323, 1329, 1330, 1331, 1343, 1355, 1369, 1377, 1378, 1386, 1387, 1390, 1393, 1423] ++ [1433, 1434, 1435, 1451, 1454, 1455, 1457, 1465, 1466, 1467, 1470, 1471, 1483, 1489, 1490, 1491, 1498, 1502, 1503, 1505, 1506, 1507, 1514, 2282, 2283, 2286, 2287])) ++ (([2289, 2302, 2321, 2322, 2323, 2330, 2331, 2334, 2335, 2337, 2347, 2350, 2351, 2353, 2354, 2355, 2362, 2366, 2367, 2370, 2379, 2393, 2395, 2402, 2409, 2411] ++ [2414, 2427, 2451, 2467, 2478, 2481, 2482, 2490, 2491, 2495, 2507, 2513, 2515, 2526, 2527, 2529, 2530, 2531, 2538, 2542, 2543, 3306, 3307, 3310, 3311, 3314, 3315]) ++ ([3323, 3326, 3327, 3331, 3345, 3346, 3347, 3353, 3354, 3355, 3358, 3359, 3369, 3370, 3371, 3374, 3375, 3377, 3385, 3386, 3390, 3391, 3419, 3425, 3426, 3438] ++ [3441, 3473, 3474, 3475, 3481, 3482, 3499, 3502, 3505, 3506, 3513, 3514, 3515, 3518, 3539, 3551, 3553, 3554, 3555, 3562, 3566, 3567, 3569, 4330, 4331, 4334, 4337]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    have minK : 234 ≤ k := low.trans (Nat.mod_le k 16384)
    have minD : 160 ≤ d := (Nat.le_div_iff_mul_le (by decide : 0 < 42039)).mpr (by omega)
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384) (by omega)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 160 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H2_R1_H1_R1
