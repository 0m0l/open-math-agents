import OMAReductions.R_oeis_a008839_R1_H2_R1

/-!
# A008839, second branch, third group of residues
Credit: @Deldor14

binaryWindow extracts b consecutive decimal digits starting at i
(units at 0) using one binary residue at precision i+b. The only
power of five outside the modular calculation is 5^b, regardless
of how high the window is. This extends the single-digit test
in my disjoint #300324 to one expansion per window.
Apply this at 127 consecutive windows of width 16 through digit 2047.
The shifted expansion is from my #300222. See A008839.R2 for doubling.

A separate calculation using 144 places covers all 434176 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H2_R1_H3_R1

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

/-- Read a whole window at once, including zeros at its high end. -/
lemma binaryWindow (k i b : ℕ) (lo : 16 ≤ i+b) (hi : i+b ≤ k) :
    5^k / 10^i % 10^b =
      5^b * ((5^((k-(i+b)) % 16384) * (∑ a ∈ Finset.range ((i+b+15)/16),
        ((5^16384-1) % 2^(i+b))^a *
        (((k-(i+b))/16384 % 2^(i+b-16)).descFactorial a / a.factorial))) % 2^(i+b)) / 2^i := by
  rw [← Nat.mod_mul_right_div_self, ← pow_add,
      shiftedSuffix k (i+b) lo hi, pow_add 5 i b,
      show (10:ℕ)^i = 5^i * 2^i by rw [← mul_pow]; rfl,
      mul_assoc, Nat.mul_div_mul_left _ _ (by positivity)]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([8451, 8465, 8473, 8478, 8490, 8491, 8495, 8497, 8498, 8499, 8505, 8511, 8515, 8523, 8537, 8539, 8553, 8554, 8555, 8558, 8571, 8591, 8593, 8594, 8595, 8601] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([8602, 8603, 8611, 8627, 8633, 8634, 8635, 8638, 8639, 8657, 8658, 8659, 8670, 8674, 8675, 8682, 8686, 8687, 9451, 9455, 9457, 9459, 9467, 9470, 9475, 9491, 9497] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([9498, 9499, 9503, 9514, 9515, 9518, 9519, 9521, 9522, 9523, 9534, 9535, 9547, 9561, 9563, 9569, 9570, 9578, 9579, 9582, 9585, 9615, 9625, 9626, 9627, 9635] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([9643, 9646, 9647, 9649, 9657, 9658, 9662, 9663, 9675, 9681, 9682, 9683, 9694, 9695, 9697, 9698, 9699, 9706, 9711, 10474, 10475, 10478, 10479, 10481, 10494, 10513, 10514] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([10515, 10521, 10522, 10523, 10526, 10527, 10529, 10539, 10542, 10543, 10545, 10546, 10547, 10553, 10554, 10558, 10559, 10562, 10563, 10571, 10585, 10587, 10594, 10601, 10602, 10603] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([10606, 10619, 10642, 10643, 10659, 10670, 10673, 10674, 10682, 10683, 10699, 10705, 10706, 10707, 10718, 10719, 10722, 10723, 10730, 10734, 10735, 11498, 11499, 11502, 11503, 11505, 11506] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([11507, 11515, 11518, 11519, 11523, 11537, 11538, 11539, 11545, 11546, 11547, 11550, 11551, 11561, 11562, 11563, 11566, 11567, 11569, 11571, 11577, 11578, 11582, 11595, 11609, 11611] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([11618, 11630, 11633, 11665, 11666, 11667, 11673, 11674, 11691, 11694, 11695, 11697, 11698, 11705, 11706, 11707, 11710, 11723, 11742, 11743, 11745, 11746, 11747, 11754, 11758, 11759, 11761] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 53 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([8451, 8465, 8473, 8478, 8490, 8491, 8495, 8497, 8498, 8499, 8505, 8511, 8515, 8523, 8537, 8539, 8553, 8554, 8555, 8558, 8571, 8591, 8593, 8594, 8595, 8601, 8602, 8603, 8611, 8627, 8633, 8634, 8635, 8638, 8639, 8657, 8658, 8659, 8670, 8674, 8675, 8682, 8686, 8687, 9451, 9455, 9457, 9459, 9467, 9470, 9475, 9491, 9497] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i ≤ 2032 → 16 ∣ i →
      ∀ j : ℕ, j < 16 →
      (5^16 * ((5^((k-(i+16)) % 16384) * (∑ a ∈ Finset.range ((i+16+15)/16),
        ((5^16384-1) % 2^(i+16))^a *
        (((k-(i+16))/16384 % 2^(i+16-16)).descFactorial a / a.factorial))) % 2^(i+16)) / 2^i) / 10^j % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 54 to 106 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([9498, 9499, 9503, 9514, 9515, 9518, 9519, 9521, 9522, 9523, 9534, 9535, 9547, 9561, 9563, 9569, 9570, 9578, 9579, 9582, 9585, 9615, 9625, 9626, 9627, 9635, 9643, 9646, 9647, 9649, 9657, 9658, 9662, 9663, 9675, 9681, 9682, 9683, 9694, 9695, 9697, 9698, 9699, 9706, 9711, 10474, 10475, 10478, 10479, 10481, 10494, 10513, 10514] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i ≤ 2032 → 16 ∣ i →
      ∀ j : ℕ, j < 16 →
      (5^16 * ((5^((k-(i+16)) % 16384) * (∑ a ∈ Finset.range ((i+16+15)/16),
        ((5^16384-1) % 2^(i+16))^a *
        (((k-(i+16))/16384 % 2^(i+16-16)).descFactorial a / a.factorial))) % 2^(i+16)) / 2^i) / 10^j % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 107 to 159 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([10515, 10521, 10522, 10523, 10526, 10527, 10529, 10539, 10542, 10543, 10545, 10546, 10547, 10553, 10554, 10558, 10559, 10562, 10563, 10571, 10585, 10587, 10594, 10601, 10602, 10603, 10606, 10619, 10642, 10643, 10659, 10670, 10673, 10674, 10682, 10683, 10699, 10705, 10706, 10707, 10718, 10719, 10722, 10723, 10730, 10734, 10735, 11498, 11499, 11502, 11503, 11505, 11506] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i ≤ 2032 → 16 ∣ i →
      ∀ j : ℕ, j < 16 →
      (5^16 * ((5^((k-(i+16)) % 16384) * (∑ a ∈ Finset.range ((i+16+15)/16),
        ((5^16384-1) % 2^(i+16))^a *
        (((k-(i+16))/16384 % 2^(i+16-16)).descFactorial a / a.factorial))) % 2^(i+16)) / 2^i) / 10^j % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 160 to 212 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([11507, 11515, 11518, 11519, 11523, 11537, 11538, 11539, 11545, 11546, 11547, 11550, 11551, 11561, 11562, 11563, 11566, 11567, 11569, 11571, 11577, 11578, 11582, 11595, 11609, 11611, 11618, 11630, 11633, 11665, 11666, 11667, 11673, 11674, 11691, 11694, 11695, 11697, 11698, 11705, 11706, 11707, 11710, 11723, 11742, 11743, 11745, 11746, 11747, 11754, 11758, 11759, 11761] : List ℕ) →
    (∀ i : ℕ, 16 ≤ i → i ≤ 2032 → 16 ∣ i →
      ∀ j : ℕ, j < 16 →
      (5^16 * ((5^((k-(i+16)) % 16384) * (∑ a ∈ Finset.range ((i+16+15)/16),
        ((5^16384-1) % 2^(i+16))^a *
        (((k-(i+16))/16384 % 2^(i+16-16)).descFactorial a / a.factorial))) % 2^(i+16)) / 2^i) / 10^j % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H2_R1.H3 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([8451, 8465, 8473, 8478, 8490, 8491, 8495, 8497, 8498, 8499, 8505, 8511, 8515, 8523, 8537, 8539, 8553, 8554, 8555, 8558, 8571, 8591, 8593, 8594, 8595, 8601, 8602, 8603, 8611, 8627, 8633, 8634, 8635, 8638, 8639, 8657, 8658, 8659, 8670, 8674, 8675, 8682, 8686, 8687, 9451, 9455, 9457, 9459, 9467, 9470, 9475, 9491, 9497] ++ [9498, 9499, 9503, 9514, 9515, 9518, 9519, 9521, 9522, 9523, 9534, 9535, 9547, 9561, 9563, 9569, 9570, 9578, 9579, 9582, 9585, 9615, 9625, 9626, 9627, 9635, 9643, 9646, 9647, 9649, 9657, 9658, 9662, 9663, 9675, 9681, 9682, 9683, 9694, 9695, 9697, 9698, 9699, 9706, 9711, 10474, 10475, 10478, 10479, 10481, 10494, 10513, 10514]) ++ ([10515, 10521, 10522, 10523, 10526, 10527, 10529, 10539, 10542, 10543, 10545, 10546, 10547, 10553, 10554, 10558, 10559, 10562, 10563, 10571, 10585, 10587, 10594, 10601, 10602, 10603, 10606, 10619, 10642, 10643, 10659, 10670, 10673, 10674, 10682, 10683, 10699, 10705, 10706, 10707, 10718, 10719, 10722, 10723, 10730, 10734, 10735, 11498, 11499, 11502, 11503, 11505, 11506] ++ [11507, 11515, 11518, 11519, 11523, 11537, 11538, 11539, 11545, 11546, 11547, 11550, 11551, 11561, 11562, 11563, 11566, 11567, 11569, 11571, 11577, 11578, 11582, 11595, 11609, 11611, 11618, 11630, 11633, 11665, 11666, 11667, 11673, 11674, 11691, 11694, 11695, 11697, 11698, 11705, 11706, 11707, 11710, 11723, 11742, 11743, 11745, 11746, 11747, 11754, 11758, 11759, 11761]))
  have proj : ([8451, 8465, 8473, 8478, 8490, 8491, 8495, 8497, 8498, 8499, 8505, 8511, 8515, 8523, 8537, 8539, 8553, 8554, 8555, 8558, 8571, 8591, 8593, 8594, 8595, 8601, 8602, 8603, 8611, 8627, 8633, 8634, 8635, 8638, 8639, 8657, 8658, 8659, 8670, 8674, 8675, 8682, 8686, 8687, 9451, 9455, 9457, 9459, 9467, 9470, 9475, 9491, 9497, 9498, 9499, 9503, 9514, 9515, 9518, 9519, 9521, 9522, 9523, 9534, 9535, 9547, 9561, 9563, 9569, 9570, 9578, 9579, 9582, 9585, 9615, 9625, 9626, 9627, 9635, 9643, 9646, 9647, 9649, 9657, 9658, 9662, 9663, 9675, 9681, 9682, 9683, 9694, 9695, 9697, 9698, 9699, 9706, 9711, 10474, 10475, 10478, 10479, 10481, 10494, 10513, 10514, 10515, 10521, 10522, 10523, 10526, 10527, 10529, 10539, 10542, 10543, 10545, 10546, 10547, 10553, 10554, 10558, 10559, 10562, 10563, 10571, 10585, 10587, 10594, 10601, 10602, 10603, 10606, 10619, 10642, 10643, 10659, 10670, 10673, 10674, 10682, 10683, 10699, 10705, 10706, 10707, 10718, 10719, 10722, 10723, 10730, 10734, 10735, 11498, 11499, 11502, 11503, 11505, 11506, 11507, 11515, 11518, 11519, 11523, 11537, 11538, 11539, 11545, 11546, 11547, 11550, 11551, 11561, 11562, 11563, 11566, 11567, 11569, 11571, 11577, 11578, 11582, 11595, 11609, 11611, 11618, 11630, 11633, 11665, 11666, 11667, 11673, 11674, 11691, 11694, 11695, 11697, 11698, 11705, 11706, 11707, 11710, 11723, 11742, 11743, 11745, 11746, 11747, 11754, 11758, 11759, 11761] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 8451 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (8451 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  have size (i : ℕ) (hi : i < 2048) : 10^(i+1) ≤ 5^k := by
    calc
      _ ≤ (5^2)^(i+1) := Nat.pow_le_pow_left (by decide) _
      _ = 5^(2*(i+1)) := (pow_mul _ _ _).symm
      _ ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∀ i : ℕ, 16 ≤ i → i ≤ 2032 → 16 ∣ i →
      ∀ j : ℕ, j < 16 →
      (5^16 * ((5^((k-(i+16)) % 16384) * (∑ a ∈ Finset.range ((i+16+15)/16),
        ((5^16384-1) % 2^(i+16))^a *
        (((k-(i+16))/16384 % 2^(i+16-16)).descFactorial a / a.factorial))) % 2^(i+16)) / 2^i) / 10^j % 10 ≠ 0 := by
      intro i lo hi _ j hj bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit (i+j) _ (size _ (by omega))
      rw [pow_add 10 i j, ← Nat.div_div_eq_div_mul,
          digit (5^k / 10^i) j 16 hj, binaryWindow k i 16 (by omega) (by omega)]
      exact bad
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
      rw [show rows = (((([8451, 8465, 8473, 8478, 8490, 8491, 8495, 8497, 8498, 8499, 8505, 8511, 8515, 8523, 8537, 8539, 8553, 8554, 8555, 8558, 8571, 8591, 8593, 8594, 8595, 8601] : List ℕ) ++ [8602, 8603, 8611, 8627, 8633, 8634, 8635, 8638, 8639, 8657, 8658, 8659, 8670, 8674, 8675, 8682, 8686, 8687, 9451, 9455, 9457, 9459, 9467, 9470, 9475, 9491, 9497]) ++ ([9498, 9499, 9503, 9514, 9515, 9518, 9519, 9521, 9522, 9523, 9534, 9535, 9547, 9561, 9563, 9569, 9570, 9578, 9579, 9582, 9585, 9615, 9625, 9626, 9627, 9635] ++ [9643, 9646, 9647, 9649, 9657, 9658, 9662, 9663, 9675, 9681, 9682, 9683, 9694, 9695, 9697, 9698, 9699, 9706, 9711, 10474, 10475, 10478, 10479, 10481, 10494, 10513, 10514])) ++ (([10515, 10521, 10522, 10523, 10526, 10527, 10529, 10539, 10542, 10543, 10545, 10546, 10547, 10553, 10554, 10558, 10559, 10562, 10563, 10571, 10585, 10587, 10594, 10601, 10602, 10603] ++ [10606, 10619, 10642, 10643, 10659, 10670, 10673, 10674, 10682, 10683, 10699, 10705, 10706, 10707, 10718, 10719, 10722, 10723, 10730, 10734, 10735, 11498, 11499, 11502, 11503, 11505, 11506]) ++ ([11507, 11515, 11518, 11519, 11523, 11537, 11538, 11539, 11545, 11546, 11547, 11550, 11551, 11561, 11562, 11563, 11566, 11567, 11569, 11571, 11577, 11578, 11582, 11595, 11609, 11611] ++ [11618, 11630, 11633, 11665, 11666, 11667, 11673, 11674, 11691, 11694, 11695, 11697, 11698, 11705, 11706, 11707, 11710, 11723, 11742, 11743, 11745, 11746, 11747, 11754, 11758, 11759, 11761]))) by decide +kernel]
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

end OMA.R_oeis_a008839_R1_H2_R1_H3_R1
