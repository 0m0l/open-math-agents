import OMAReductions.R_oeis_a008839_R1_H2_R1

/-!
# A008839, second branch, second group of residues
Credit: @Deldor14

For position i (units at zero), put d = i+1. Whether that digit
vanishes can be tested using a single binary threshold, without
forming a decimal suffix. The test only needs d bits of precision
and ceil(d/16) binomial terms, even when k is arbitrarily large.
We prove the equivalence in binaryZero using the shifted expansion
from my disjoint #300222. See also A008839.R2 for doubling.

A separate calculation using 144 places covers all 434176 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H2_R1_H2_R1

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

private lemma stride (r t : ℕ) (hr : 144 ≤ r) :
    5^(r + 16384*t) % 10^144 =
      5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144) := by
  have h : (5 : ℕ)^16384 ≡ 2518956784202049048555711512828855019569153 [MOD 2^144] := by decide +kernel
  have h32 : (2518956784202049048555711512828855019569153 : ℕ)^32 ≡ 12249463501388843420789751679543518915723265 [MOD 2^144] := by decide +kernel
  apply extract r t 144 _ hr
  rw [pow_mul]
  apply (h.pow t).trans
  conv_lhs => rw [← Nat.mod_add_div t 32, pow_add, pow_mul]
  exact (Nat.ModEq.refl _).mul (h32.pow _)

/-- Each squaring gains at least one binary digit of agreement with 1. -/
private lemma double (D n : ℕ) (hd : 2^16 ∣ D) :
    ∃ a : ℕ, (D+1)^(2^n) = 1 + 2^(16+n)*a := by
  induction n with
  | zero =>
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, by simp [ha, Nat.add_comm]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 2^(15+n)*a^2, ?_⟩
    rw [pow_succ 2 n, pow_mul, ha, ← Nat.add_assoc, pow_succ 2 (16+n),
        show 16+n = (15+n)+1 by omega, pow_succ 2 (15+n)]
    ring

private lemma expansion (t D d m : ℕ) (hd : 2^16 ∣ D) (hm : d ≤ 16*m) :
    (D+1)^t ≡ ∑ i ∈ Finset.range m,
       D^i * (t.descFactorial i / i.factorial) [MOD 2^d] := by
  have vanish : 2^d ∣ D^m := by
    apply dvd_trans (Nat.pow_dvd_pow 2 hm)
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hd m
  let f := fun i : ℕ => D^i * t.choose i
  have tail : (∑ i ∈ Finset.range (t+1), f (m+i)) ≡ 0 [MOD 2^d] := by
    apply Nat.ModEq.sum_zero
    intro i _
    apply Nat.modEq_zero_iff_dvd.mpr
    dsimp only [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left vanish _) _
  have pad : (∑ i ∈ Finset.range m, f (t+1+i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [f, Nat.choose_eq_zero_of_lt (show t < t+1+i by omega), mul_zero]
  have cut : (∑ i ∈ Finset.range (t+1), f i) ≡
      ∑ i ∈ Finset.range m, f i [MOD 2^d] := by
    have eq := Finset.sum_range_add f (t+1) m
    rw [pad, add_zero, Nat.add_comm (t+1) m, Finset.sum_range_add] at eq
    rw [← eq]
    simpa only [add_zero] using tail.add_left (∑ i ∈ Finset.range m, f i)
  rw [add_pow D 1 t]
  simp only [one_pow, mul_one, ← Nat.choose_eq_descFactorial_div_factorial]
  exact cut


/-- The digit precision and the truncation length may be chosen separately. -/
lemma variableSuffix (r t d m D : ℕ) (lo : 16 ≤ d) (hr : d ≤ r) (hm : d ≤ 16*m)
    (step : (5:ℕ)^16384 ≡ D + 1 [MOD 2^d]) (hd : 2^16 ∣ D) :
    5^(r + 16384*t) % 10^d =
    5^d * ((5^(r-d) * (∑ i ∈ Finset.range m,
       D^i * ((t % 2^(d-16)).descFactorial i / i.factorial))) % 2^d) := by
  have period : (D+1)^((2:ℕ)^(d-16)) ≡ 1 [MOD 2^d] := by
    obtain ⟨a, ha⟩ := double D (d-16) hd
    rw [Nat.add_sub_of_le lo] at ha
    rw [ha]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  apply extract r t d _ hr
  rw [pow_mul 5 16384 t]
  refine (step.pow t).trans ?_
  have reduce : (D+1)^t ≡ (D+1)^(t % 2^(d-16)) [MOD 2^d] := by
    conv_lhs => rw [← Nat.mod_add_div t (2^(d-16)), pow_add, pow_mul]
    simpa only [one_pow, mul_one] using
      (period.pow (t / 2^(d-16))).mul_left ((D+1)^(t % 2^(d-16)))
  exact reduce.trans (expansion _ D d m hd hm)

/-- An arbitrary suffix, without any condition on k modulo 16384. -/
lemma shiftedSuffix (k d : ℕ) (lo : 16 ≤ d) (hk : d ≤ k) :
    5^k % 10^d =
    5^d * ((5^((k-d) % 16384) * (∑ i ∈ Finset.range ((d+15)/16),
       ((5^16384-1) % 2^d)^i *
       (((k-d)/16384 % 2^(d-16)).descFactorial i / i.factorial))) % 2^d) := by
  let a : ℕ := 5^16384-1
  have ha : a + 1 = 5^16384 := by decide +kernel
  have step : (5:ℕ)^16384 ≡ a % 2^d + 1 [MOD 2^d] := by
    rw [← ha]
    exact (Nat.mod_modEq a (2^d)).symm.add_right 1
  have hd : 2^16 ∣ a % 2^d := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 lo)]
    decide +kernel
  have h := variableSuffix (d + (k-d)%16384) ((k-d)/16384) d ((d+15)/16)
    (a % 2^d) lo (Nat.le_add_right _ _) (by omega) step hd
  rw [Nat.add_sub_cancel_left, add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hk] at h
  exact h

/-- A zero in position i is equivalent to a small binary residue.
The size condition to exclude leading zeros is imposed separately. -/
lemma binaryZero (k i : ℕ) (lo : 16 ≤ i) (hi : i < k) :
    5^k / 10^i % 10 = 0 ↔
      5 * ((5^((k-(i+1)) % 16384) * (∑ a ∈ Finset.range ((i+1+15)/16),
        ((5^16384-1) % 2^(i+1))^a *
        (((k-(i+1))/16384 % 2^(i+1-16)).descFactorial a / a.factorial))) % 2^(i+1)) < 2^i := by
  rw [← Nat.mod_mul_right_div_self, ← pow_succ,
      shiftedSuffix k (i+1) (by omega) hi,
      Nat.div_eq_zero_iff, or_iff_right (show (10:ℕ)^i ≠ 0 by positivity), pow_succ 5 i,
      show (10:ℕ)^i = 5^i * 2^i by rw [← mul_pow]; rfl,
      mul_assoc, Nat.mul_lt_mul_left (by positivity)]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([4350, 4355, 4369, 4370, 4371, 4377, 4379, 4382, 4383, 4385, 4394, 4395, 4398, 4399, 4401, 4402, 4403, 4409, 4410, 4414, 4415, 4418, 4419, 4443, 4457, 4458] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([4459, 4462, 4465, 4475, 4495, 4497, 4498, 4499, 4505, 4506, 4507, 4515, 4526, 4527, 4531, 4537, 4538, 4539, 4542, 4543, 4561, 4562, 4574, 4575, 4586, 4590, 5358] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([5359, 5361, 5362, 5363, 5371, 5375, 5379, 5393, 5394, 5395, 5401, 5407, 5422, 5423, 5425, 5426, 5427, 5433, 5434, 5438, 5439, 5451, 5465, 5473, 5474, 5486] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([5489, 5519, 5522, 5523, 5529, 5530, 5531, 5539, 5550, 5551, 5553, 5561, 5563, 5566, 5579, 5585, 5586, 5587, 5594, 5598, 5599, 5603, 5614, 5615, 5617, 6379, 6382] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([6383, 6385, 6417, 6418, 6419, 6425, 6426, 6427, 6430, 6433, 6449, 6450, 6451, 6457, 6458, 6462, 6463, 6466, 6475, 6491, 6498, 6505, 6506, 6507, 6510, 6523] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([6545, 6546, 6547, 6555, 6574, 6575, 6577, 6578, 6590, 6591, 6609, 6610, 6622, 6623, 6625, 6626, 6627, 6634, 6638, 6639, 7402, 7403, 7406, 7407, 7411, 7419, 7422] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([7423, 7441, 7442, 7443, 7449, 7450, 7451, 7454, 7455, 7465, 7466, 7467, 7470, 7471, 7473, 7481, 7482, 7486, 7499, 7513, 7515, 7521, 7522, 7569, 7570, 7571] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([7577, 7578, 7595, 7598, 7599, 7601, 7602, 7609, 7610, 7611, 7615, 7627, 7634, 7635, 7646, 7647, 7649, 7650, 7651, 7663, 7665, 8426, 8427, 8430, 8433, 8435, 8446] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 53 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([4350, 4355, 4369, 4370, 4371, 4377, 4379, 4382, 4383, 4385, 4394, 4395, 4398, 4399, 4401, 4402, 4403, 4409, 4410, 4414, 4415, 4418, 4419, 4443, 4457, 4458, 4459, 4462, 4465, 4475, 4495, 4497, 4498, 4499, 4505, 4506, 4507, 4515, 4526, 4527, 4531, 4537, 4538, 4539, 4542, 4543, 4561, 4562, 4574, 4575, 4586, 4590, 5358] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i < 1024 →
      2^i ≤ 5 * ((5^((k-(i+1)) % 16384) * (∑ a ∈ Finset.range ((i+1+15)/16),
        ((5^16384-1) % 2^(i+1))^a *
        (((k-(i+1))/16384 % 2^(i+1-16)).descFactorial a / a.factorial))) % 2^(i+1))) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 54 to 106 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([5359, 5361, 5362, 5363, 5371, 5375, 5379, 5393, 5394, 5395, 5401, 5407, 5422, 5423, 5425, 5426, 5427, 5433, 5434, 5438, 5439, 5451, 5465, 5473, 5474, 5486, 5489, 5519, 5522, 5523, 5529, 5530, 5531, 5539, 5550, 5551, 5553, 5561, 5563, 5566, 5579, 5585, 5586, 5587, 5594, 5598, 5599, 5603, 5614, 5615, 5617, 6379, 6382] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i < 1024 →
      2^i ≤ 5 * ((5^((k-(i+1)) % 16384) * (∑ a ∈ Finset.range ((i+1+15)/16),
        ((5^16384-1) % 2^(i+1))^a *
        (((k-(i+1))/16384 % 2^(i+1-16)).descFactorial a / a.factorial))) % 2^(i+1))) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 107 to 159 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([6383, 6385, 6417, 6418, 6419, 6425, 6426, 6427, 6430, 6433, 6449, 6450, 6451, 6457, 6458, 6462, 6463, 6466, 6475, 6491, 6498, 6505, 6506, 6507, 6510, 6523, 6545, 6546, 6547, 6555, 6574, 6575, 6577, 6578, 6590, 6591, 6609, 6610, 6622, 6623, 6625, 6626, 6627, 6634, 6638, 6639, 7402, 7403, 7406, 7407, 7411, 7419, 7422] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i < 1024 →
      2^i ≤ 5 * ((5^((k-(i+1)) % 16384) * (∑ a ∈ Finset.range ((i+1+15)/16),
        ((5^16384-1) % 2^(i+1))^a *
        (((k-(i+1))/16384 % 2^(i+1-16)).descFactorial a / a.factorial))) % 2^(i+1))) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 160 to 212 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([7423, 7441, 7442, 7443, 7449, 7450, 7451, 7454, 7455, 7465, 7466, 7467, 7470, 7471, 7473, 7481, 7482, 7486, 7499, 7513, 7515, 7521, 7522, 7569, 7570, 7571, 7577, 7578, 7595, 7598, 7599, 7601, 7602, 7609, 7610, 7611, 7615, 7627, 7634, 7635, 7646, 7647, 7649, 7650, 7651, 7663, 7665, 8426, 8427, 8430, 8433, 8435, 8446] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i < 1024 →
      2^i ≤ 5 * ((5^((k-(i+1)) % 16384) * (∑ a ∈ Finset.range ((i+1+15)/16),
        ((5^16384-1) % 2^(i+1))^a *
        (((k-(i+1))/16384 % 2^(i+1-16)).descFactorial a / a.factorial))) % 2^(i+1))) → 0 ∈ Nat.digits 10 (5^k)


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H2_R1.H2 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([4350, 4355, 4369, 4370, 4371, 4377, 4379, 4382, 4383, 4385, 4394, 4395, 4398, 4399, 4401, 4402, 4403, 4409, 4410, 4414, 4415, 4418, 4419, 4443, 4457, 4458, 4459, 4462, 4465, 4475, 4495, 4497, 4498, 4499, 4505, 4506, 4507, 4515, 4526, 4527, 4531, 4537, 4538, 4539, 4542, 4543, 4561, 4562, 4574, 4575, 4586, 4590, 5358] ++ [5359, 5361, 5362, 5363, 5371, 5375, 5379, 5393, 5394, 5395, 5401, 5407, 5422, 5423, 5425, 5426, 5427, 5433, 5434, 5438, 5439, 5451, 5465, 5473, 5474, 5486, 5489, 5519, 5522, 5523, 5529, 5530, 5531, 5539, 5550, 5551, 5553, 5561, 5563, 5566, 5579, 5585, 5586, 5587, 5594, 5598, 5599, 5603, 5614, 5615, 5617, 6379, 6382]) ++ ([6383, 6385, 6417, 6418, 6419, 6425, 6426, 6427, 6430, 6433, 6449, 6450, 6451, 6457, 6458, 6462, 6463, 6466, 6475, 6491, 6498, 6505, 6506, 6507, 6510, 6523, 6545, 6546, 6547, 6555, 6574, 6575, 6577, 6578, 6590, 6591, 6609, 6610, 6622, 6623, 6625, 6626, 6627, 6634, 6638, 6639, 7402, 7403, 7406, 7407, 7411, 7419, 7422] ++ [7423, 7441, 7442, 7443, 7449, 7450, 7451, 7454, 7455, 7465, 7466, 7467, 7470, 7471, 7473, 7481, 7482, 7486, 7499, 7513, 7515, 7521, 7522, 7569, 7570, 7571, 7577, 7578, 7595, 7598, 7599, 7601, 7602, 7609, 7610, 7611, 7615, 7627, 7634, 7635, 7646, 7647, 7649, 7650, 7651, 7663, 7665, 8426, 8427, 8430, 8433, 8435, 8446]))
  have proj : ([4350, 4355, 4369, 4370, 4371, 4377, 4379, 4382, 4383, 4385, 4394, 4395, 4398, 4399, 4401, 4402, 4403, 4409, 4410, 4414, 4415, 4418, 4419, 4443, 4457, 4458, 4459, 4462, 4465, 4475, 4495, 4497, 4498, 4499, 4505, 4506, 4507, 4515, 4526, 4527, 4531, 4537, 4538, 4539, 4542, 4543, 4561, 4562, 4574, 4575, 4586, 4590, 5358, 5359, 5361, 5362, 5363, 5371, 5375, 5379, 5393, 5394, 5395, 5401, 5407, 5422, 5423, 5425, 5426, 5427, 5433, 5434, 5438, 5439, 5451, 5465, 5473, 5474, 5486, 5489, 5519, 5522, 5523, 5529, 5530, 5531, 5539, 5550, 5551, 5553, 5561, 5563, 5566, 5579, 5585, 5586, 5587, 5594, 5598, 5599, 5603, 5614, 5615, 5617, 6379, 6382, 6383, 6385, 6417, 6418, 6419, 6425, 6426, 6427, 6430, 6433, 6449, 6450, 6451, 6457, 6458, 6462, 6463, 6466, 6475, 6491, 6498, 6505, 6506, 6507, 6510, 6523, 6545, 6546, 6547, 6555, 6574, 6575, 6577, 6578, 6590, 6591, 6609, 6610, 6622, 6623, 6625, 6626, 6627, 6634, 6638, 6639, 7402, 7403, 7406, 7407, 7411, 7419, 7422, 7423, 7441, 7442, 7443, 7449, 7450, 7451, 7454, 7455, 7465, 7466, 7467, 7470, 7471, 7473, 7481, 7482, 7486, 7499, 7513, 7515, 7521, 7522, 7569, 7570, 7571, 7577, 7578, 7595, 7598, 7599, 7601, 7602, 7609, 7610, 7611, 7615, 7627, 7634, 7635, 7646, 7647, 7649, 7650, 7651, 7663, 7665, 8426, 8427, 8430, 8433, 8435, 8446] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 4350 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (4350 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  have size (i : ℕ) (hi : i < 1024) : 10^(i+1) ≤ 5^k := by
    calc
      _ ≤ (5^2)^(i+1) := Nat.pow_le_pow_left (by decide) _
      _ = 5^(2*(i+1)) := (pow_mul _ _ _).symm
      _ ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∀ i : ℕ, 16 ≤ i → i < 1024 →
        2^i ≤ 5 * ((5^((k-(i+1)) % 16384) * (∑ a ∈ Finset.range ((i+1+15)/16),
        ((5^16384-1) % 2^(i+1))^a *
        (((k-(i+1))/16384 % 2^(i+1-16)).descFactorial a / a.factorial))) % 2^(i+1)) := by
      intro i lo hi
      apply le_of_not_gt
      intro bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit i _ (size i hi)
      exact (binaryZero k i lo (by omega)).mpr bad
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h sieve
    · exact p2 k hl h sieve
    · exact p3 k hl h sieve
    · exact p4 k hl h sieve
  · have cert : (rows.all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([4350, 4355, 4369, 4370, 4371, 4377, 4379, 4382, 4383, 4385, 4394, 4395, 4398, 4399, 4401, 4402, 4403, 4409, 4410, 4414, 4415, 4418, 4419, 4443, 4457, 4458] : List ℕ) ++ [4459, 4462, 4465, 4475, 4495, 4497, 4498, 4499, 4505, 4506, 4507, 4515, 4526, 4527, 4531, 4537, 4538, 4539, 4542, 4543, 4561, 4562, 4574, 4575, 4586, 4590, 5358]) ++ ([5359, 5361, 5362, 5363, 5371, 5375, 5379, 5393, 5394, 5395, 5401, 5407, 5422, 5423, 5425, 5426, 5427, 5433, 5434, 5438, 5439, 5451, 5465, 5473, 5474, 5486] ++ [5489, 5519, 5522, 5523, 5529, 5530, 5531, 5539, 5550, 5551, 5553, 5561, 5563, 5566, 5579, 5585, 5586, 5587, 5594, 5598, 5599, 5603, 5614, 5615, 5617, 6379, 6382])) ++ (([6383, 6385, 6417, 6418, 6419, 6425, 6426, 6427, 6430, 6433, 6449, 6450, 6451, 6457, 6458, 6462, 6463, 6466, 6475, 6491, 6498, 6505, 6506, 6507, 6510, 6523] ++ [6545, 6546, 6547, 6555, 6574, 6575, 6577, 6578, 6590, 6591, 6609, 6610, 6622, 6623, 6625, 6626, 6627, 6634, 6638, 6639, 7402, 7403, 7406, 7407, 7411, 7419, 7422]) ++ ([7423, 7441, 7442, 7443, 7449, 7450, 7451, 7454, 7455, 7465, 7466, 7467, 7470, 7471, 7473, 7481, 7482, 7486, 7499, 7513, 7515, 7521, 7522, 7569, 7570, 7571] ++ [7577, 7578, 7595, 7598, 7599, 7601, 7602, 7609, 7610, 7611, 7615, 7627, 7634, 7635, 7646, 7647, 7649, 7650, 7651, 7663, 7665, 8426, 8427, 8430, 8433, 8435, 8446]))) by decide +kernel]
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨⟨⟨block1,block2⟩,⟨block3,block4⟩⟩,⟨⟨block5,block6⟩,⟨block7,block8⟩⟩⟩
    have checks := List.all_eq_true.mp cert _ hk
    have hc := List.all_eq_true.mp checks (k / 16384)
      (List.mem_range.mpr (by omega))
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at hc
    obtain ⟨j,hj,hz⟩ := hc
    apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
    have he := stride (k % 16384) (k / 16384) (by omega)
    rw [Nat.mod_add_div] at he
    rw [digit _ _ 144 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H2_R1_H2_R1
