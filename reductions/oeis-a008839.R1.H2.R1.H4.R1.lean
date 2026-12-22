import OMAReductions.R_oeis_a008839_R1_H2_R1

/-!
# A008839, second branch, fourth group of residues
Credit: @Deldor14

One expansion starts the entire scan. At position i multiply the
current state by five and divide by 2^i. The quotient is the decimal
digit and the remainder is the next state. No further exponentiation
or binomial sum is needed. This replaces independent window evaluations
in my disjoint #300349 and covers positions 4095 down to 16.
The shifted expansion is from my #300222. See A008839.R2 for doubling.

A separate calculation using 160 places covers all 434176 exponents
in the group below 2^25 in eight finite kernel certificates.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H2_R1_H4_R1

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

/-- Only one truncated expansion is needed for the initial state. -/
lemma initialState (k d : ℕ) (lo : 16 ≤ d) (hi : d ≤ k) :
    5^(k-d) % 2^d =
      (5^((k-d) % 16384) * (∑ a ∈ Finset.range ((d+15)/16),
        ((5^16384-1) % 2^d)^a *
        (((k-d)/16384 % 2^(d-16)).descFactorial a / a.factorial))) % 2^d := by
  have h := extract k 0 d 1 hi (by simp [Nat.ModEq])
  simp only [mul_zero, add_zero, mul_one] at h
  apply Nat.mul_left_cancel (show 0 < (5:ℕ)^d by positivity)
  exact h.symm.trans (shiftedSuffix k d lo hi)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([12522, 12523, 12526, 12529, 12542, 12561, 12562, 12563, 12569, 12571, 12574, 12575, 12577, 12587, 12590, 12591, 12593, 12594, 12595, 12601, 12602, 12606, 12607, 12610, 12611, 12635] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([12649, 12650, 12651, 12654, 12657, 12667, 12687, 12689, 12690, 12697, 12698, 12699, 12707, 12718, 12719, 12729, 12730, 12731, 12734, 12735, 12753, 12754, 12771, 12778, 12782, 13550, 13551] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([13553, 13554, 13555, 13566, 13567, 13571, 13585, 13586, 13587, 13593, 13595, 13611, 13614, 13615, 13618, 13619, 13625, 13626, 13630, 13631, 13643, 13657, 13665, 13666, 13675, 13678] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([13681, 13711, 13714, 13715, 13721, 13722, 13731, 13739, 13742, 13743, 13745, 13753, 13754, 13755, 13758, 13759, 13771, 13777, 13778, 13779, 13786, 13790, 13791, 13794, 13795, 13806, 13807] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block5 : (([13809, 14570, 14571, 14574, 14575, 14577, 14610, 14611, 14617, 14618, 14619, 14622, 14625, 14641, 14642, 14643, 14649, 14650, 14654, 14655, 14658, 14681, 14683, 14690, 14697, 14698] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block6 : (([14699, 14702, 14715, 14737, 14738, 14739, 14747, 14755, 14766, 14767, 14769, 14770, 14782, 14783, 14801, 14802, 14803, 14814, 14815, 14817, 14818, 14819, 14826, 14831, 15594, 15595, 15598] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block7 : (([15599, 15602, 15603, 15611, 15614, 15615, 15633, 15634, 15635, 15642, 15643, 15646, 15647, 15657, 15658, 15659, 15662, 15663, 15665, 15674, 15678, 15691, 15705, 15707, 15713, 15714] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block8 : (([15729, 15759, 15761, 15762, 15763, 15769, 15770, 15787, 15791, 15793, 15794, 15801, 15802, 15803, 15806, 15807, 15819, 15826, 15827, 15838, 15839, 15841, 15842, 15850, 15854, 15855, 15857] : List ℕ).all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 53 after the binary sieve. -/
def H1 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([12522, 12523, 12526, 12529, 12542, 12561, 12562, 12563, 12569, 12571, 12574, 12575, 12577, 12587, 12590, 12591, 12593, 12594, 12595, 12601, 12602, 12606, 12607, 12610, 12611, 12635, 12649, 12650, 12651, 12654, 12657, 12667, 12687, 12689, 12690, 12697, 12698, 12699, 12707, 12718, 12719, 12729, 12730, 12731, 12734, 12735, 12753, 12754, 12771, 12778, 12782, 13550, 13551] : List ℕ) →
    (∃ u : ℕ → ℕ,
      u 4096 = (5^((k-4096) % 16384) * (∑ a ∈ Finset.range ((4096+15)/16),
        ((5^16384-1) % 2^4096)^a *
        (((k-4096)/16384 % 2^(4096-16)).descFactorial a / a.factorial))) % 2^4096 ∧
      ∀ i : ℕ, 16 ≤ i → i < 4096 →
        u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 54 to 106 after the binary sieve. -/
def H2 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([13553, 13554, 13555, 13566, 13567, 13571, 13585, 13586, 13587, 13593, 13595, 13611, 13614, 13615, 13618, 13619, 13625, 13626, 13630, 13631, 13643, 13657, 13665, 13666, 13675, 13678, 13681, 13711, 13714, 13715, 13721, 13722, 13731, 13739, 13742, 13743, 13745, 13753, 13754, 13755, 13758, 13759, 13771, 13777, 13778, 13779, 13786, 13790, 13791, 13794, 13795, 13806, 13807] : List ℕ) →
    (∃ u : ℕ → ℕ,
      u 4096 = (5^((k-4096) % 16384) * (∑ a ∈ Finset.range ((4096+15)/16),
        ((5^16384-1) % 2^4096)^a *
        (((k-4096)/16384 % 2^(4096-16)).descFactorial a / a.factorial))) % 2^4096 ∧
      ∀ i : ℕ, 16 ≤ i → i < 4096 →
        u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 107 to 159 after the binary sieve. -/
def H3 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([13809, 14570, 14571, 14574, 14575, 14577, 14610, 14611, 14617, 14618, 14619, 14622, 14625, 14641, 14642, 14643, 14649, 14650, 14654, 14655, 14658, 14681, 14683, 14690, 14697, 14698, 14699, 14702, 14715, 14737, 14738, 14739, 14747, 14755, 14766, 14767, 14769, 14770, 14782, 14783, 14801, 14802, 14803, 14814, 14815, 14817, 14818, 14819, 14826, 14831, 15594, 15595, 15598] : List ℕ) →
    (∃ u : ℕ → ℕ,
      u 4096 = (5^((k-4096) % 16384) * (∑ a ∈ Finset.range ((4096+15)/16),
        ((5^16384-1) % 2^4096)^a *
        (((k-4096)/16384 % 2^(4096-16)).descFactorial a / a.factorial))) % 2^4096 ∧
      ∀ i : ℕ, 16 ≤ i → i < 4096 →
        u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 160 to 212 after the binary sieve. -/
def H4 : Prop := ∀ k : ℕ, 33554432 ≤ k →
    k % 16384 ∈ ([15599, 15602, 15603, 15611, 15614, 15615, 15633, 15634, 15635, 15642, 15643, 15646, 15647, 15657, 15658, 15659, 15662, 15663, 15665, 15674, 15678, 15691, 15705, 15707, 15713, 15714, 15729, 15759, 15761, 15762, 15763, 15769, 15770, 15787, 15791, 15793, 15794, 15801, 15802, 15803, 15806, 15807, 15819, 15826, 15827, 15838, 15839, 15841, 15842, 15850, 15854, 15855, 15857] : List ℕ) →
    (∃ u : ℕ → ℕ,
      u 4096 = (5^((k-4096) % 16384) * (∑ a ∈ Finset.range ((4096+15)/16),
        ((5^16384-1) % 2^4096)^a *
        (((k-4096)/16384 % 2^(4096-16)).descFactorial a / a.factorial))) % 2^4096 ∧
      ∀ i : ℕ, 16 ≤ i → i < 4096 →
        u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1)) → 0 ∈ Nat.digits 10 (5^k)


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H2_R1.H4 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([12522, 12523, 12526, 12529, 12542, 12561, 12562, 12563, 12569, 12571, 12574, 12575, 12577, 12587, 12590, 12591, 12593, 12594, 12595, 12601, 12602, 12606, 12607, 12610, 12611, 12635, 12649, 12650, 12651, 12654, 12657, 12667, 12687, 12689, 12690, 12697, 12698, 12699, 12707, 12718, 12719, 12729, 12730, 12731, 12734, 12735, 12753, 12754, 12771, 12778, 12782, 13550, 13551] ++ [13553, 13554, 13555, 13566, 13567, 13571, 13585, 13586, 13587, 13593, 13595, 13611, 13614, 13615, 13618, 13619, 13625, 13626, 13630, 13631, 13643, 13657, 13665, 13666, 13675, 13678, 13681, 13711, 13714, 13715, 13721, 13722, 13731, 13739, 13742, 13743, 13745, 13753, 13754, 13755, 13758, 13759, 13771, 13777, 13778, 13779, 13786, 13790, 13791, 13794, 13795, 13806, 13807]) ++ ([13809, 14570, 14571, 14574, 14575, 14577, 14610, 14611, 14617, 14618, 14619, 14622, 14625, 14641, 14642, 14643, 14649, 14650, 14654, 14655, 14658, 14681, 14683, 14690, 14697, 14698, 14699, 14702, 14715, 14737, 14738, 14739, 14747, 14755, 14766, 14767, 14769, 14770, 14782, 14783, 14801, 14802, 14803, 14814, 14815, 14817, 14818, 14819, 14826, 14831, 15594, 15595, 15598] ++ [15599, 15602, 15603, 15611, 15614, 15615, 15633, 15634, 15635, 15642, 15643, 15646, 15647, 15657, 15658, 15659, 15662, 15663, 15665, 15674, 15678, 15691, 15705, 15707, 15713, 15714, 15729, 15759, 15761, 15762, 15763, 15769, 15770, 15787, 15791, 15793, 15794, 15801, 15802, 15803, 15806, 15807, 15819, 15826, 15827, 15838, 15839, 15841, 15842, 15850, 15854, 15855, 15857]))
  have proj : ([12522, 12523, 12526, 12529, 12542, 12561, 12562, 12563, 12569, 12571, 12574, 12575, 12577, 12587, 12590, 12591, 12593, 12594, 12595, 12601, 12602, 12606, 12607, 12610, 12611, 12635, 12649, 12650, 12651, 12654, 12657, 12667, 12687, 12689, 12690, 12697, 12698, 12699, 12707, 12718, 12719, 12729, 12730, 12731, 12734, 12735, 12753, 12754, 12771, 12778, 12782, 13550, 13551, 13553, 13554, 13555, 13566, 13567, 13571, 13585, 13586, 13587, 13593, 13595, 13611, 13614, 13615, 13618, 13619, 13625, 13626, 13630, 13631, 13643, 13657, 13665, 13666, 13675, 13678, 13681, 13711, 13714, 13715, 13721, 13722, 13731, 13739, 13742, 13743, 13745, 13753, 13754, 13755, 13758, 13759, 13771, 13777, 13778, 13779, 13786, 13790, 13791, 13794, 13795, 13806, 13807, 13809, 14570, 14571, 14574, 14575, 14577, 14610, 14611, 14617, 14618, 14619, 14622, 14625, 14641, 14642, 14643, 14649, 14650, 14654, 14655, 14658, 14681, 14683, 14690, 14697, 14698, 14699, 14702, 14715, 14737, 14738, 14739, 14747, 14755, 14766, 14767, 14769, 14770, 14782, 14783, 14801, 14802, 14803, 14814, 14815, 14817, 14818, 14819, 14826, 14831, 15594, 15595, 15598, 15599, 15602, 15603, 15611, 15614, 15615, 15633, 15634, 15635, 15642, 15643, 15646, 15647, 15657, 15658, 15659, 15662, 15663, 15665, 15674, 15678, 15691, 15705, 15707, 15713, 15714, 15729, 15759, 15761, 15762, 15763, 15769, 15770, 15787, 15791, 15793, 15794, 15801, 15802, 15803, 15806, 15807, 15819, 15826, 15827, 15838, 15839, 15841, 15842, 15850, 15854, 15855, 15857] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 12522 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (12522 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  have size (i : ℕ) (hi : i < 4096) : 10^(i+1) ≤ 5^k := by
    calc
      _ ≤ (5^2)^(i+1) := Nat.pow_le_pow_left (by decide) _
      _ = 5^(2*(i+1)) := (pow_mul _ _ _).symm
      _ ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hl : 33554432 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∃ u : ℕ → ℕ,
      u 4096 = (5^((k-4096) % 16384) * (∑ a ∈ Finset.range ((4096+15)/16),
        ((5^16384-1) % 2^4096)^a *
        (((k-4096)/16384 % 2^(4096-16)).descFactorial a / a.factorial))) % 2^4096 ∧
      ∀ i : ℕ, 16 ≤ i → i < 4096 →
        u i = 5 * u (i+1) % 2^i ∧ 2^i ≤ 5 * u (i+1) := by
      refine ⟨fun i => 5^(k-i) % 2^i, initialState k 4096 (by decide) (by omega), ?_⟩
      intro i _ hi
      obtain ⟨hd,hr⟩ := digitAndCarry k i (by omega)
      refine ⟨hr, le_of_not_gt ?_⟩
      intro bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit i _ (size i hi)
      exact hd.trans (Nat.div_eq_of_lt bad)
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h sieve
    · exact p2 k hl h sieve
    · exact p3 k hl h sieve
    · exact p4 k hl h sieve
  · have cert : (rows.all fun r => (List.range 2048).all fun t =>
        let x := 5^160 * ((5^(r-160) * (428734345398535431945072739503177578807493066753^(t%32) * 389227155413456354532643680764211396882791923713^(t/32))) % 2^160)
        (List.range 144).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      rw [show rows = (((([12522, 12523, 12526, 12529, 12542, 12561, 12562, 12563, 12569, 12571, 12574, 12575, 12577, 12587, 12590, 12591, 12593, 12594, 12595, 12601, 12602, 12606, 12607, 12610, 12611, 12635] : List ℕ) ++ [12649, 12650, 12651, 12654, 12657, 12667, 12687, 12689, 12690, 12697, 12698, 12699, 12707, 12718, 12719, 12729, 12730, 12731, 12734, 12735, 12753, 12754, 12771, 12778, 12782, 13550, 13551]) ++ ([13553, 13554, 13555, 13566, 13567, 13571, 13585, 13586, 13587, 13593, 13595, 13611, 13614, 13615, 13618, 13619, 13625, 13626, 13630, 13631, 13643, 13657, 13665, 13666, 13675, 13678] ++ [13681, 13711, 13714, 13715, 13721, 13722, 13731, 13739, 13742, 13743, 13745, 13753, 13754, 13755, 13758, 13759, 13771, 13777, 13778, 13779, 13786, 13790, 13791, 13794, 13795, 13806, 13807])) ++ (([13809, 14570, 14571, 14574, 14575, 14577, 14610, 14611, 14617, 14618, 14619, 14622, 14625, 14641, 14642, 14643, 14649, 14650, 14654, 14655, 14658, 14681, 14683, 14690, 14697, 14698] ++ [14699, 14702, 14715, 14737, 14738, 14739, 14747, 14755, 14766, 14767, 14769, 14770, 14782, 14783, 14801, 14802, 14803, 14814, 14815, 14817, 14818, 14819, 14826, 14831, 15594, 15595, 15598]) ++ ([15599, 15602, 15603, 15611, 15614, 15615, 15633, 15634, 15635, 15642, 15643, 15646, 15647, 15657, 15658, 15659, 15662, 15663, 15665, 15674, 15678, 15691, 15705, 15707, 15713, 15714] ++ [15729, 15759, 15761, 15762, 15763, 15769, 15770, 15787, 15791, 15793, 15794, 15801, 15802, 15803, 15806, 15807, 15819, 15826, 15827, 15838, 15839, 15841, 15842, 15850, 15854, 15855, 15857]))) by decide +kernel]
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
    rw [digit _ _ 160 (by omega), he]
    exact hz

end OMA.R_oeis_a008839_R1_H2_R1_H4_R1
