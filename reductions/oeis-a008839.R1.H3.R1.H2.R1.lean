import OMAReductions.R_oeis_a008839_R1_H3_R1

/-!
# A008839, third branch, second group of residues
Credit: @Deldor14

For k = r + 16384*t with r >= 256, strip the factor 5^256 first.
Only a residue modulo 2^256 remains. The step 5^16384 is 1 modulo
2^16. Repeated squaring makes 2^240 a period in t, and all terms of
degree >= 16 in the binomial expansion vanish modulo 2^256.
Thus the suffix test uses 16 terms and only 240 bits of t, independently
of how large k becomes. This refines my disjoint #299729.
The doubling argument is related to five_pow_two_pow in A008839.R2.

A separate calculation modulo 2^144 certifies all 208896 exponents in
this group below 2^24, using two short powers per lift.
The parent reduction is by @mushfique-dgist and zero_digit in R1
is by @loopstudioapp. See also @detochenko's alternative #272084.
Source: https://oeis.org/A008839 (the numerical search is not assumed).
-/

namespace OMA.R_oeis_a008839_R1_H3_R1_H2_R1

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

private lemma expansion (t D : ℕ) (hd : 2^16 ∣ D) :
    (D+1)^t ≡ ∑ i ∈ Finset.range 16,
       D^i * (t.descFactorial i / i.factorial) [MOD 2^256] := by
  have vanish : 2^256 ∣ D^16 := by
    rw [show (2:ℕ)^256 = (2^16)^16 by rw [← pow_mul]]
    exact pow_dvd_pow_of_dvd hd 16
  let f := fun i : ℕ => D^i * t.choose i
  have tail : (∑ i ∈ Finset.range (t+1), f (16+i)) ≡ 0 [MOD 2^256] := by
    apply Nat.ModEq.sum_zero
    intro i _
    apply Nat.modEq_zero_iff_dvd.mpr
    dsimp only [f]
    rw [pow_add]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left vanish _) _
  have pad : (∑ i ∈ Finset.range 16, f (t+1+i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [f, Nat.choose_eq_zero_of_lt (show t < t+1+i by omega), mul_zero]
  have cut : (∑ i ∈ Finset.range (t+1), f i) ≡
      ∑ i ∈ Finset.range 16, f i [MOD 2^256] := by
    have eq := Finset.sum_range_add f (t+1) 16
    rw [pad, add_zero, Nat.add_comm (t+1) 16, Finset.sum_range_add] at eq
    rw [← eq]
    simpa only [add_zero] using tail.add_left (∑ i ∈ Finset.range 16, f i)
  rw [add_pow D 1 t]
  simp only [one_pow, mul_one, ← Nat.choose_eq_descFactorial_div_factorial]
  exact cut


/-- The suffix depends only on the residue and 240 bits of the lift. -/
lemma suffix (r t : ℕ) (hr : 256 ≤ r) :
    5^(r + 16384*t) % 10^256 =
    5^256 * ((5^(r-256) * (∑ i ∈ Finset.range 16,
       13890693539465374009797789132415573326832766296488391821672182611845469634560^i * ((t % 2^240).descFactorial i / i.factorial))) % 2^256) := by
  have step : (5:ℕ)^16384 ≡ 13890693539465374009797789132415573326832766296488391821672182611845469634560 + 1 [MOD 2^256] := by decide +kernel
  have hd : (2:ℕ)^16 ∣ 13890693539465374009797789132415573326832766296488391821672182611845469634560 := by decide +kernel
  have period : (13890693539465374009797789132415573326832766296488391821672182611845469634560+1)^((2:ℕ)^240) ≡ 1 [MOD 2^256] := by
    obtain ⟨a, ha⟩ := double 13890693539465374009797789132415573326832766296488391821672182611845469634560 240 hd
    rw [ha]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  apply extract r t 256 _ hr
  rw [pow_mul 5 16384 t]
  refine (step.pow t).trans ?_
  have reduce : (13890693539465374009797789132415573326832766296488391821672182611845469634560+1)^t ≡ (13890693539465374009797789132415573326832766296488391821672182611845469634560+1)^(t % 2^240) [MOD 2^256] := by
    conv_lhs => rw [← Nat.mod_add_div t (2^240), pow_add, pow_mul]
    simpa only [one_pow, mul_one] using
      (period.pow (t / 2^240)).mul_left ((13890693539465374009797789132415573326832766296488391821672182611845469634560+1)^(t % 2^240))
  exact reduce.trans (expansion _ 13890693539465374009797789132415573326832766296488391821672182611845469634560 hd)

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block1 : (([4641, 4649, 4650, 4651, 4654, 4666, 4674, 4675, 4683, 4690, 4697, 4699, 4705, 4706, 4723, 4729, 4730, 4731, 4734, 4735, 4739, 4763, 4767, 4771, 4778, 4779, 4782, 4783, 4785, 4793, 4794, 4803, 4811, 4819, 4826, 4827, 4831, 4833, 4834, 4835, 4841, 4842, 5618, 5619, 5630, 5631, 5649, 5658, 5662, 5663, 5665] : List ℕ).all fun r => (List.range 1024).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block2 : (([5673, 5674, 5678, 5679, 5683, 5694, 5697, 5698, 5699, 5707, 5714, 5726, 5727, 5729, 5743, 5747, 5777, 5778, 5786, 5787, 5791, 5802, 5806, 5807, 5809, 5811, 5817, 5818, 5825, 5835, 5842, 5843, 5849, 5850, 5851, 5858, 5859, 5865, 5866, 6643, 6654, 6655, 6658, 6659, 6673, 6674, 6682, 6689, 6699, 6719, 6721] : List ℕ).all fun r => (List.range 1024).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block3 : (([6723, 6731, 6738, 6777, 6778, 6779, 6782, 6783, 6787, 6801, 6802, 6815, 6819, 6826, 6827, 6831, 6833, 6835, 6841, 6842, 6849, 6850, 6851, 6859, 6865, 6866, 6873, 6874, 6875, 6878, 6879, 6881, 6882, 6883, 6890, 7666, 7667, 7683, 7697, 7698, 7705, 7706, 7711, 7713, 7721, 7722, 7723, 7726, 7727, 7731, 7742] : List ℕ).all fun r => (List.range 1024).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private theorem block4 : (([7745, 7747, 7755, 7774, 7775, 7777, 7786, 7790, 7791, 7793, 7795, 7801, 7802, 7803, 7806, 7807, 7811, 7825, 7826, 7827, 7834, 7835, 7839, 7850, 7851, 7854, 7855, 7857, 7859, 7866, 7873, 7875, 7889, 7890, 7891, 7897, 7898, 7899, 7902, 7903, 7907, 7913, 7914, 8702, 8703, 8706, 8707, 8721, 8722, 8723, 8734] : List ℕ).all fun r => (List.range 1024).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
  decide +kernel

/-- Rows 1 to 51 after the sixteen-term sieve. -/
def H1 : Prop := ∀ k : ℕ, 16777216 ≤ k →
    k % 16384 ∈ ([4641, 4649, 4650, 4651, 4654, 4666, 4674, 4675, 4683, 4690, 4697, 4699, 4705, 4706, 4723, 4729, 4730, 4731, 4734, 4735, 4739, 4763, 4767, 4771, 4778, 4779, 4782, 4783, 4785, 4793, 4794, 4803, 4811, 4819, 4826, 4827, 4831, 4833, 4834, 4835, 4841, 4842, 5618, 5619, 5630, 5631, 5649, 5658, 5662, 5663, 5665] : List ℕ) →
    (∀ j : ℕ, j < 240 →
      5^256 * ((5^(k % 16384 - 256) * (∑ i ∈ Finset.range 16, 13890693539465374009797789132415573326832766296488391821672182611845469634560^i * ((k / 16384 % 2^240).descFactorial i / i.factorial))) % 2^256) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 52 to 102 after the sixteen-term sieve. -/
def H2 : Prop := ∀ k : ℕ, 16777216 ≤ k →
    k % 16384 ∈ ([5673, 5674, 5678, 5679, 5683, 5694, 5697, 5698, 5699, 5707, 5714, 5726, 5727, 5729, 5743, 5747, 5777, 5778, 5786, 5787, 5791, 5802, 5806, 5807, 5809, 5811, 5817, 5818, 5825, 5835, 5842, 5843, 5849, 5850, 5851, 5858, 5859, 5865, 5866, 6643, 6654, 6655, 6658, 6659, 6673, 6674, 6682, 6689, 6699, 6719, 6721] : List ℕ) →
    (∀ j : ℕ, j < 240 →
      5^256 * ((5^(k % 16384 - 256) * (∑ i ∈ Finset.range 16, 13890693539465374009797789132415573326832766296488391821672182611845469634560^i * ((k / 16384 % 2^240).descFactorial i / i.factorial))) % 2^256) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 103 to 153 after the sixteen-term sieve. -/
def H3 : Prop := ∀ k : ℕ, 16777216 ≤ k →
    k % 16384 ∈ ([6723, 6731, 6738, 6777, 6778, 6779, 6782, 6783, 6787, 6801, 6802, 6815, 6819, 6826, 6827, 6831, 6833, 6835, 6841, 6842, 6849, 6850, 6851, 6859, 6865, 6866, 6873, 6874, 6875, 6878, 6879, 6881, 6882, 6883, 6890, 7666, 7667, 7683, 7697, 7698, 7705, 7706, 7711, 7713, 7721, 7722, 7723, 7726, 7727, 7731, 7742] : List ℕ) →
    (∀ j : ℕ, j < 240 →
      5^256 * ((5^(k % 16384 - 256) * (∑ i ∈ Finset.range 16, 13890693539465374009797789132415573326832766296488391821672182611845469634560^i * ((k / 16384 % 2^240).descFactorial i / i.factorial))) % 2^256) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)

/-- Rows 154 to 204 after the sixteen-term sieve. -/
def H4 : Prop := ∀ k : ℕ, 16777216 ≤ k →
    k % 16384 ∈ ([7745, 7747, 7755, 7774, 7775, 7777, 7786, 7790, 7791, 7793, 7795, 7801, 7802, 7803, 7806, 7807, 7811, 7825, 7826, 7827, 7834, 7835, 7839, 7850, 7851, 7854, 7855, 7857, 7859, 7866, 7873, 7875, 7889, 7890, 7891, 7897, 7898, 7899, 7902, 7903, 7907, 7913, 7914, 8702, 8703, 8706, 8707, 8721, 8722, 8723, 8734] : List ℕ) →
    (∀ j : ℕ, j < 240 →
      5^256 * ((5^(k % 16384 - 256) * (∑ i ∈ Finset.range 16, 13890693539465374009797789132415573326832766296488391821672182611845469634560^i * ((k / 16384 % 2^240).descFactorial i / i.factorial))) % 2^256) /
        10^(16+j) % 10 ≠ 0) → 0 ∈ Nat.digits 10 (5^k)


set_option maxHeartbeats 44000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a008839_R1_H3_R1.H2 := by
  intro p1 p2 p3 p4 k _ hk
  let rows : List ℕ := (([4641, 4649, 4650, 4651, 4654, 4666, 4674, 4675, 4683, 4690, 4697, 4699, 4705, 4706, 4723, 4729, 4730, 4731, 4734, 4735, 4739, 4763, 4767, 4771, 4778, 4779, 4782, 4783, 4785, 4793, 4794, 4803, 4811, 4819, 4826, 4827, 4831, 4833, 4834, 4835, 4841, 4842, 5618, 5619, 5630, 5631, 5649, 5658, 5662, 5663, 5665] ++ [5673, 5674, 5678, 5679, 5683, 5694, 5697, 5698, 5699, 5707, 5714, 5726, 5727, 5729, 5743, 5747, 5777, 5778, 5786, 5787, 5791, 5802, 5806, 5807, 5809, 5811, 5817, 5818, 5825, 5835, 5842, 5843, 5849, 5850, 5851, 5858, 5859, 5865, 5866, 6643, 6654, 6655, 6658, 6659, 6673, 6674, 6682, 6689, 6699, 6719, 6721]) ++ ([6723, 6731, 6738, 6777, 6778, 6779, 6782, 6783, 6787, 6801, 6802, 6815, 6819, 6826, 6827, 6831, 6833, 6835, 6841, 6842, 6849, 6850, 6851, 6859, 6865, 6866, 6873, 6874, 6875, 6878, 6879, 6881, 6882, 6883, 6890, 7666, 7667, 7683, 7697, 7698, 7705, 7706, 7711, 7713, 7721, 7722, 7723, 7726, 7727, 7731, 7742] ++ [7745, 7747, 7755, 7774, 7775, 7777, 7786, 7790, 7791, 7793, 7795, 7801, 7802, 7803, 7806, 7807, 7811, 7825, 7826, 7827, 7834, 7835, 7839, 7850, 7851, 7854, 7855, 7857, 7859, 7866, 7873, 7875, 7889, 7890, 7891, 7897, 7898, 7899, 7902, 7903, 7907, 7913, 7914, 8702, 8703, 8706, 8707, 8721, 8722, 8723, 8734]))
  have proj : ([4641, 4649, 4650, 4651, 4654, 4666, 4674, 4675, 4683, 4690, 4697, 4699, 4705, 4706, 4723, 4729, 4730, 4731, 4734, 4735, 4739, 4763, 4767, 4771, 4778, 4779, 4782, 4783, 4785, 4793, 4794, 4803, 4811, 4819, 4826, 4827, 4831, 4833, 4834, 4835, 4841, 4842, 5618, 5619, 5630, 5631, 5649, 5658, 5662, 5663, 5665, 5673, 5674, 5678, 5679, 5683, 5694, 5697, 5698, 5699, 5707, 5714, 5726, 5727, 5729, 5743, 5747, 5777, 5778, 5786, 5787, 5791, 5802, 5806, 5807, 5809, 5811, 5817, 5818, 5825, 5835, 5842, 5843, 5849, 5850, 5851, 5858, 5859, 5865, 5866, 6643, 6654, 6655, 6658, 6659, 6673, 6674, 6682, 6689, 6699, 6719, 6721, 6723, 6731, 6738, 6777, 6778, 6779, 6782, 6783, 6787, 6801, 6802, 6815, 6819, 6826, 6827, 6831, 6833, 6835, 6841, 6842, 6849, 6850, 6851, 6859, 6865, 6866, 6873, 6874, 6875, 6878, 6879, 6881, 6882, 6883, 6890, 7666, 7667, 7683, 7697, 7698, 7705, 7706, 7711, 7713, 7721, 7722, 7723, 7726, 7727, 7731, 7742, 7745, 7747, 7755, 7774, 7775, 7777, 7786, 7790, 7791, 7793, 7795, 7801, 7802, 7803, 7806, 7807, 7811, 7825, 7826, 7827, 7834, 7835, 7839, 7850, 7851, 7854, 7855, 7857, 7859, 7866, 7873, 7875, 7889, 7890, 7891, 7897, 7898, 7899, 7902, 7903, 7907, 7913, 7914, 8702, 8703, 8706, 8707, 8721, 8722, 8723, 8734] : List ℕ) = rows := by decide +kernel
  rw [proj] at hk
  have low : 4641 ≤ k % 16384 := by
    have chk : (rows.all fun r => decide (4641 ≤ r)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp chk _ hk)
  have size (i : ℕ) (hi : i < 256) : 10^(i+1) ≤ 5^k := by
    calc
      _ ≤ (5^2)^(i+1) := Nat.pow_le_pow_left (by decide) _
      _ = 5^(2*(i+1)) := (pow_mul _ _ _).symm
      _ ≤ 5^k := Nat.pow_le_pow_right (by decide) (by omega)
  by_cases hl : 16777216 ≤ k
  · by_cases zero : 0 ∈ Nat.digits 10 (5^k)
    · exact zero
    have sieve : ∀ j : ℕ, j < 240 →
        5^256 * ((5^(k % 16384 - 256) * (∑ i ∈ Finset.range 16, 13890693539465374009797789132415573326832766296488391821672182611845469634560^i * ((k / 16384 % 2^240).descFactorial i / i.factorial))) % 2^256) /
          10^(16+j) % 10 ≠ 0 := by
      intro j hj bad
      apply zero
      apply OMA.R_oeis_a008839_R1.zero_digit (16+j) _ (size _ (by omega))
      have ha := suffix (k % 16384) (k / 16384) (by omega)
      rw [Nat.mod_add_div] at ha
      rw [digit _ _ 256 (by omega), ha]
      exact bad
    dsimp only [rows] at hk
    simp only [List.mem_append] at hk
    rcases hk with (h|h)|(h|h)
    · exact p1 k hl h sieve
    · exact p2 k hl h sieve
    · exact p3 k hl h sieve
    · exact p4 k hl h sieve
  · have cert : (rows.all fun r => (List.range 1024).all fun t =>
        let x := 5^144 * ((5^(r-144) * (2518956784202049048555711512828855019569153^(t%32) * 12249463501388843420789751679543518915723265^(t/32))) % 2^144)
        (List.range 128).any (fun j => x / 10^(16+j) % 10 == 0)) = true := by
      simp only [rows, List.all_append, Bool.and_eq_true]
      exact ⟨⟨block1,block2⟩,⟨block3,block4⟩⟩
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

end OMA.R_oeis_a008839_R1_H3_R1_H2_R1
