import OMAReductions.R_oeis_a257926_R1

/-!
# Bitmask Prime Sieve & SWAR Popcount Engine for `oeis-a257926.R1.H1`

Core verified engine proving `Nat.nth Nat.Prime (m - 1) = P` via segmented odd-number
bitmask sieving and SWAR parallel popcount (`2^k`-bit integers in `k` GMP steps).
-/

namespace OMA.Proof_oeis_a257926_R1_H1

open OMA.S_oeis_a257926

/-! ## Section 1: Bitmask doubling (`repBits` and `repDouble`) -/

def repBits : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, mask => mask
  | fuel + 1, len, off, step, mask =>
      if len ≤ off + step then mask
      else repBits fuel len off (step + step) (mask ||| (mask <<< step))

lemma testBit_one_shiftLeft (a b : Nat) :
    ((1 : Nat) <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ b
  · simp only [decide_eq_true h, Bool.true_and]
    cases hb : b - a with
    | zero =>
      have : a = b := by omega
      simp [this]
    | succ k =>
      have hne : a ≠ b := by omega
      have htb : (1 : Nat).testBit (k + 1) = false := by
        have h0 : (1 : Nat) >>> (k + 1) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero k))
        simp [Nat.testBit, h0]
      simp [hne, htb]
  · have : a ≠ b := by omega
    simp [h, this]

lemma testBit_two_pow_sub_one' (W b : Nat) :
    (((1 : Nat) <<< W) - 1).testBit b = decide (b < W) := by
  have hpow : (1 : Nat) <<< W = 2 ^ W := by simp [Nat.shiftLeft_eq]
  rw [hpow, Nat.testBit_two_pow_sub_one]

lemma repBits_testBit_only (fuel len off d step mask : Nat)
    (hd : d ∣ step)
    (hmask : ∀ k, mask.testBit k = true → off ≤ k ∧ d ∣ k - off) :
    ∀ k, (repBits fuel len off step mask).testBit k = true → off ≤ k ∧ d ∣ k - off := by
  induction fuel generalizing step mask with
  | zero => exact hmask
  | succ fuel ih =>
    intro k hk
    unfold repBits at hk
    split at hk
    · exact hmask k hk
    · refine ih (step + step) (mask ||| (mask <<< step)) (dvd_add hd hd) ?_ k hk
      intro j hj
      rw [Nat.testBit_lor, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hmask j hj
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff] at hj
        obtain ⟨hge, hsub⟩ := hj
        obtain ⟨hoff, hdvd⟩ := hmask (j - step) hsub
        refine ⟨by omega, ?_⟩
        rw [show j - off = (j - step - off) + step by omega]
        exact dvd_add hdvd hd

lemma repBits_testBit_cover (fuel len off d step mask : Nat)
    (hd : d ∣ step)
    (hfuel : len ≤ off + step * 2 ^ fuel)
    (hinv : ∀ r, d ∣ r → r < step → mask.testBit (off + r) = true) :
    ∀ r, d ∣ r → off + r < len → (repBits fuel len off step mask).testBit (off + r) = true := by
  induction fuel generalizing step mask with
  | zero =>
    intro r hr hlt
    simp only [Nat.pow_zero, Nat.mul_one] at hfuel
    exact hinv r hr (by omega)
  | succ fuel ih =>
    intro r hr hlt
    unfold repBits
    split
    · exact hinv r hr (by omega)
    · refine ih (step + step) (mask ||| (mask <<< step)) (dvd_add hd hd) ?_ ?_ r hr hlt
      · have : (step + step) * 2 ^ fuel = step * 2 ^ (fuel + 1) := by
          rw [Nat.pow_succ]; ring
        omega
      · intro u hu hult
        rw [Nat.testBit_lor, Bool.or_eq_true]
        by_cases h1 : u < step
        · exact Or.inl (hinv u hu h1)
        · right
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
          refine ⟨by omega, ?_⟩
          rw [show off + u - step = off + (u - step) by omega]
          exact hinv (u - step) (Nat.dvd_sub hu hd) (by omega)

def repDouble (step : Nat) : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m => repDouble (step + step) n (m ||| (m <<< step))

lemma lor_shiftLeft_lt {step m : Nat} (hm : m < 2 ^ step) :
    (m ||| (m <<< step)) < 2 ^ (step + step) := by
  have h1 : m < 2 ^ (step + step) :=
    lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : (m <<< step) < 2 ^ (step + step) := by
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos step)
  exact Nat.or_lt_two_pow h1 h2

lemma repDouble_lt (step n m : Nat) (hm : m < 2 ^ step) :
    repDouble step n m < 2 ^ (step * 2 ^ n) := by
  induction n generalizing step m with
  | zero => simpa [repDouble] using hm
  | succ n ih =>
    unfold repDouble
    have hlt := lor_shiftLeft_lt hm
    have hstep : (step + step) * 2 ^ n = step * 2 ^ (n + 1) := by rw [Nat.pow_succ]; ring
    rw [← hstep]
    exact ih (step + step) (m ||| (m <<< step)) hlt

lemma repDouble_testBit (step n m : Nat) (hstep : 0 < step) (hm : m < 2 ^ step) :
    ∀ b < step * 2 ^ n, (repDouble step n m).testBit b = m.testBit (b % step) := by
  induction n generalizing step m with
  | zero =>
    intro b hb
    simp only [Nat.pow_zero, Nat.mul_one] at hb
    simp [repDouble, Nat.mod_eq_of_lt hb]
  | succ n ih =>
    intro b hb
    unfold repDouble
    have hlt := lor_shiftLeft_lt hm
    have h2 : (step + step) * 2 ^ n = step * 2 ^ (n + 1) := by rw [Nat.pow_succ]; ring
    rw [ih (step + step) (m ||| (m <<< step)) (by omega) hlt b (h2 ▸ hb)]
    set r := b % (step + step)
    have hr : r < step + step := Nat.mod_lt b (by omega)
    have hmod : r % step = b % step := by
      have hdvd : step ∣ step + step := ⟨2, by ring⟩
      exact Nat.mod_mod_of_dvd b hdvd
    rw [← hmod, Nat.testBit_lor, Nat.testBit_shiftLeft]
    by_cases hcmp : r < step
    · have hnot : ¬ (step ≤ r) := by omega
      simp [hnot, Nat.mod_eq_of_lt hcmp]
    · have hge : step ≤ r := by omega
      have hhi : m.testBit r = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
        (Nat.pow_le_pow_right (by decide) hge))
      have hsub : r % step = r - step := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      simp [hhi, hge, hsub]

/-! ## Section 2: SWAR parallel popcount exactness -/

def swarMask (k j : Nat) : Nat :=
  let w := 1 <<< j
  repDouble (w + w) (k - (j + 1)) (((1 : Nat) <<< w) - 1)

def popcountAux (k : Nat) : Nat → Nat → Nat
  | 0, x => x
  | rem + 1, x =>
      let j := k - (rem + 1)
      let m := swarMask k j
      let sh := 1 <<< j
      popcountAux k rem ((x &&& m) + ((x >>> sh) &&& m))

def bitSum (x lo len : Nat) : Nat :=
  ∑ i ∈ Finset.range len, if x.testBit (lo + i) then 1 else 0

lemma bitSum_le (x lo len : Nat) : bitSum x lo len ≤ len := by
  unfold bitSum
  calc ∑ i ∈ Finset.range len, (if x.testBit (lo + i) then 1 else 0)
      ≤ ∑ _i ∈ Finset.range len, 1 := Finset.sum_le_sum fun i _ => by split <;> omega
    _ = len := by simp

lemma bitSum_add (x lo a b : Nat) :
    bitSum x lo (a + b) = bitSum x lo a + bitSum x (lo + a) b := by
  unfold bitSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc]

lemma swarMask_lt (k j : Nat) (hjk : j < k) :
    swarMask k j < 2 ^ (2 ^ k) := by
  unfold swarMask
  have hw : (1 : Nat) <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
  rw [hw]
  have hbase : ((1 : Nat) <<< 2 ^ j) - 1 < 2 ^ (2 ^ j + 2 ^ j) := by
    have h1 : ((1 : Nat) <<< 2 ^ j) - 1 < 2 ^ (2 ^ j) := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hlt := repDouble_lt (2 ^ j + 2 ^ j) (k - (j + 1)) _ hbase
  have hexp : (2 ^ j + 2 ^ j) * 2 ^ (k - (j + 1)) = 2 ^ k := by
    rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; ring, ← Nat.pow_add,
      Nat.add_sub_cancel' (by omega)]
  rwa [hexp] at hlt

lemma swarMask_testBit (k j b : Nat) (hjk : j < k) (hb : b < 2 ^ k) :
    (swarMask k j).testBit b = decide (b % (2 ^ (j + 1)) < 2 ^ j) := by
  unfold swarMask
  have hw : (1 : Nat) <<< j = 2 ^ j := by simp [Nat.shiftLeft_eq]
  rw [hw]
  have hbase : ((1 : Nat) <<< 2 ^ j) - 1 < 2 ^ (2 ^ j + 2 ^ j) := by
    have h1 : ((1 : Nat) <<< 2 ^ j) - 1 < 2 ^ (2 ^ j) := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hexp : (2 ^ j + 2 ^ j) * 2 ^ (k - (j + 1)) = 2 ^ k := by
    rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; ring, ← Nat.pow_add,
      Nat.add_sub_cancel' (by omega)]
  rw [repDouble_testBit (2 ^ j + 2 ^ j) (k - (j + 1)) _ (by positivity) hbase b (hexp ▸ hb)]
  rw [testBit_two_pow_sub_one', show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ]; ring]

/-! Base-`B` expansion without carry for lane addition -/

lemma base_sum_lt (B N : Nat) (f : Nat → Nat) (hf : ∀ t < N, f t < B) :
    (∑ t ∈ Finset.range N, f t * B ^ t) < B ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ]
    have h1 := ih (fun t ht => hf t (by omega))
    have h2 := hf N (by omega)
    have h3 : f N * B ^ N + B ^ N ≤ B * B ^ N := by
      calc f N * B ^ N + B ^ N = (f N + 1) * B ^ N := by ring
        _ ≤ B * B ^ N := Nat.mul_le_mul_right _ h2
    linarith [Nat.mul_comm B (B ^ N)]

lemma base_sum_digit (B N : Nat) (hB : 0 < B) (f : Nat → Nat) (hf : ∀ t < N, f t < B) :
    ∀ t < N, ((∑ i ∈ Finset.range N, f i * B ^ i) / B ^ t) % B = f t := by
  induction N with
  | zero => intro t ht; omega
  | succ N ih =>
    intro t ht
    rw [Finset.sum_range_succ]
    by_cases hlt : t < N
    · have hpow : B ^ N = B ^ t * (B * B ^ (N - t - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add, show t + (N - t - 1 + 1) = N by omega]
      rw [hpow, show f N * (B ^ t * (B * B ^ (N - t - 1))) =
          (f N * B * B ^ (N - t - 1)) * B ^ t by ring]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB)]
      rw [show f N * B * B ^ (N - t - 1) = B * (f N * B ^ (N - t - 1)) by ring]
      rw [Nat.add_mul_mod_self_left]
      exact ih (fun i hi => hf i (by omega)) t hlt
    · have hteq : t = N := by omega
      have hsmall := base_sum_lt B N f (fun i hi => hf i (by omega))
      rw [hteq, Nat.add_mul_div_right _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hsmall, zero_add]
      exact Nat.mod_eq_of_lt (hf N (by omega))

lemma eq_base_sum (B N y : Nat) (hB : 0 < B) (hy : y < B ^ N) :
    y = ∑ t ∈ Finset.range N, ((y / B ^ t) % B) * B ^ t := by
  induction N generalizing y with
  | zero =>
    simp only [Nat.pow_zero] at hy
    simp [show y = 0 by omega]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one]
    have hdiv : y / B < B ^ N := by
      rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_succ]
      exact hy
    have hrec := ih (y / B) hdiv
    have hshift : ∀ t ∈ Finset.range N,
        ((y / B ^ (t + 1)) % B) * B ^ (t + 1) = (((y / B) / B ^ t) % B) * B ^ t * B := by
      intro t _
      rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, ← hrec]
    have := Nat.div_add_mod y B
    linarith [Nat.mul_comm B (y / B)]

lemma nat_shiftRight_mod_eq (x s w : Nat) :
    (x >>> s) % 2 ^ w = (x / 2 ^ s) % 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow]

lemma testBit_block_eq {a b w : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : ∀ i < w, a.testBit i = b.testBit i) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact h i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))]

lemma lane_val_land_swar (k j x : Nat) (hjk : j < k) (_hx : x < 2 ^ (2 ^ k)) :
    ∀ t < 2 ^ (k - (j + 1)),
      (((x &&& swarMask k j) / (2 ^ (2 ^ (j + 1))) ^ t) % 2 ^ (2 ^ (j + 1))) =
        (x / 2 ^ ((2 * t) * 2 ^ j)) % 2 ^ (2 ^ j) := by
  intro t ht
  set w := 2 ^ j
  set w2 := 2 ^ (j + 1)
  have hw2 : w2 = w + w := by dsimp [w, w2]; rw [Nat.pow_succ]; ring
  have h1lt : ((x &&& swarMask k j) / (2 ^ w2) ^ t) % 2 ^ w2 < 2 ^ w2 :=
    Nat.mod_lt _ (Nat.two_pow_pos w2)
  have h2lt : (x / 2 ^ ((2 * t) * w)) % 2 ^ w < 2 ^ w2 :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
      (Nat.pow_le_pow_right (by decide) (by rw [hw2]; exact Nat.le_add_right _ _))
  apply testBit_block_eq h1lt h2lt
  intro i hi
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  rw [decide_eq_true hi, Bool.true_and]
  rw [← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have hidx : w2 * t = (2 * t) * w := by rw [hw2]; ring
  have hbound : w2 * t + i < 2 ^ k := by
    have hmul : w2 * (t + 1) ≤ 2 ^ k := by
      have : w2 * 2 ^ (k - (j + 1)) = 2 ^ k := by
        dsimp [w2]; rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      calc w2 * (t + 1) ≤ w2 * 2 ^ (k - (j + 1)) := Nat.mul_le_mul_left _ ht
        _ = 2 ^ k := this
    nlinarith
  rw [Nat.add_comm i (w2 * t), Nat.testBit_land, swarMask_testBit k j (w2 * t + i) hjk hbound]
  have hmod : (w2 * t + i) % w2 = i := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [hmod, hidx, Nat.add_comm i (2 * t * w)]
  by_cases hiw : i < w
  · simp [hiw, w]
  · simp [hiw, w]

lemma lane_val_rshift_land_swar (k j x : Nat) (hjk : j < k) (_hx : x < 2 ^ (2 ^ k)) :
    ∀ t < 2 ^ (k - (j + 1)),
      ((((x >>> (1 <<< j)) &&& swarMask k j) / (2 ^ (2 ^ (j + 1))) ^ t) % 2 ^ (2 ^ (j + 1))) =
        (x / 2 ^ ((2 * t + 1) * 2 ^ j)) % 2 ^ (2 ^ j) := by
  intro t ht
  set w := 2 ^ j
  set w2 := 2 ^ (j + 1)
  have hw2 : w2 = w + w := by dsimp [w, w2]; rw [Nat.pow_succ]; ring
  have hsh : (1 : Nat) <<< j = w := by simp [Nat.shiftLeft_eq, w]
  rw [hsh]
  have h1lt : (((x >>> w) &&& swarMask k j) / (2 ^ w2) ^ t) % 2 ^ w2 < 2 ^ w2 :=
    Nat.mod_lt _ (Nat.two_pow_pos w2)
  have h2lt : (x / 2 ^ ((2 * t + 1) * w)) % 2 ^ w < 2 ^ w2 :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
      (Nat.pow_le_pow_right (by decide) (by rw [hw2]; exact Nat.le_add_right _ _))
  apply testBit_block_eq h1lt h2lt
  intro i hi
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  rw [decide_eq_true hi, Bool.true_and]
  rw [← Nat.pow_mul, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  have hbound : w2 * t + i < 2 ^ k := by
    have hmul : w2 * (t + 1) ≤ 2 ^ k := by
      have : w2 * 2 ^ (k - (j + 1)) = 2 ^ k := by
        dsimp [w2]; rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      calc w2 * (t + 1) ≤ w2 * 2 ^ (k - (j + 1)) := Nat.mul_le_mul_left _ ht
        _ = 2 ^ k := this
    nlinarith
  rw [Nat.add_comm i (w2 * t), Nat.testBit_land, swarMask_testBit k j (w2 * t + i) hjk hbound,
      Nat.testBit_shiftRight]
  have hmod : (w2 * t + i) % w2 = i := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  rw [hmod, show w + (w2 * t + i) = i + (2 * t + 1) * w by rw [hw2]; ring]
  by_cases hiw : i < w
  · simp [hiw, w]
  · simp [hiw, w]

lemma two_pow_lt_two_pow_two_pow (m : Nat) : 2 ^ m < 2 ^ (2 ^ m) := by
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_two_pow_self)

def LaneOk (k j x₀ x : Nat) : Prop :=
  x < 2 ^ (2 ^ k) ∧
  ∀ t < 2 ^ (k - j),
    (x / 2 ^ (t * 2 ^ j)) % 2 ^ (2 ^ j) = bitSum x₀ (t * 2 ^ j) (2 ^ j)

lemma laneOk_zero (k x₀ : Nat) (hx₀ : x₀ < 2 ^ (2 ^ k)) : LaneOk k 0 x₀ x₀ := by
  refine ⟨hx₀, ?_⟩
  intro t _
  simp only [Nat.pow_zero, Nat.mul_one, pow_one, bitSum, Finset.range_one,
    Finset.sum_singleton, Nat.add_zero]
  have h2 : (x₀ / 2 ^ t) % 2 < 2 := Nat.mod_lt _ (by decide)
  have htb : x₀.testBit t = decide ((x₀ / 2 ^ t) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [htb]
  have h01 : (x₀ / 2 ^ t) % 2 = 0 ∨ (x₀ / 2 ^ t) % 2 = 1 := by omega
  rcases h01 with h | h <;> simp [h]

lemma laneOk_step (k j x₀ x : Nat) (hjk : j < k) (h : LaneOk k j x₀ x) :
    LaneOk k (j + 1) x₀ ((x &&& swarMask k j) + ((x >>> (1 <<< j)) &&& swarMask k j)) := by
  set a := x &&& swarMask k j
  set b := (x >>> (1 <<< j)) &&& swarMask k j
  set B := 2 ^ (2 ^ (j + 1))
  set N := 2 ^ (k - (j + 1))
  have hBN : B ^ N = 2 ^ (2 ^ k) := by
    dsimp [B, N]
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have ha_lt : a < B ^ N := by
    rw [hBN]
    exact lt_of_le_of_lt (Nat.and_le_right) (swarMask_lt k j hjk)
  have hb_lt : b < B ^ N := by
    rw [hBN]
    exact lt_of_le_of_lt (Nat.and_le_right) (swarMask_lt k j hjk)
  have ha_dig : ∀ t < N, (a / B ^ t) % B = bitSum x₀ ((2 * t) * 2 ^ j) (2 ^ j) := by
    intro t ht
    rw [lane_val_land_swar k j x hjk h.1 t ht]
    apply h.2
    have : 2 * t < 2 ^ (k - j) := by
      have : 2 ^ (k - j) = 2 * N := by
        dsimp [N]; rw [show k - j = (k - (j + 1)) + 1 by omega, Nat.pow_succ']
      omega
    exact this
  have hb_dig : ∀ t < N, (b / B ^ t) % B = bitSum x₀ ((2 * t + 1) * 2 ^ j) (2 ^ j) := by
    intro t ht
    rw [lane_val_rshift_land_swar k j x hjk h.1 t ht]
    apply h.2
    have : 2 * t + 1 < 2 ^ (k - j) := by
      have : 2 ^ (k - j) = 2 * N := by
        dsimp [N]; rw [show k - j = (k - (j + 1)) + 1 by omega, Nat.pow_succ']
      omega
    exact this
  have hBpos : 0 < B := Nat.two_pow_pos _
  have hsum_eq : a + b = ∑ t ∈ Finset.range N,
      (bitSum x₀ (t * 2 ^ (j + 1)) (2 ^ (j + 1))) * B ^ t := by
    rw [eq_base_sum B N a hBpos ha_lt, eq_base_sum B N b hBpos hb_lt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have htN : t < N := Finset.mem_range.mp ht
    rw [ha_dig t htN, hb_dig t htN, ← add_mul]
    congr 1
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [Nat.pow_succ]; ring,
        bitSum_add, show t * (2 ^ j + 2 ^ j) = 2 * t * 2 ^ j by ring,
        show 2 * t * 2 ^ j + 2 ^ j = (2 * t + 1) * 2 ^ j by ring]
  have hlt_B : ∀ t < N, bitSum x₀ (t * 2 ^ (j + 1)) (2 ^ (j + 1)) < B := by
    intro t _
    exact lt_of_le_of_lt (bitSum_le _ _ _) (two_pow_lt_two_pow_two_pow (j + 1))
  refine ⟨?_, ?_⟩
  · rw [← hBN, hsum_eq]
    exact base_sum_lt B N _ hlt_B
  · intro t ht
    have hpow : (2 : Nat) ^ (t * 2 ^ (j + 1)) = B ^ t := by
      dsimp [B]; rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hpow, hsum_eq]
    exact base_sum_digit B N hBpos _ hlt_B t ht

lemma popcountAux_spec (k rem x₀ x : Nat) (hrem : rem ≤ k)
    (h : LaneOk k (k - rem) x₀ x) :
    popcountAux k rem x = bitSum x₀ 0 (2 ^ k) := by
  induction rem generalizing x with
  | zero =>
    simp only [Nat.sub_zero] at h
    unfold popcountAux
    have h0 := h.2 0 (by simp)
    simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one] at h0
    rw [Nat.mod_eq_of_lt h.1] at h0
    exact h0
  | succ rem ih =>
    unfold popcountAux
    dsimp only
    have hstep := laneOk_step k (k - (rem + 1)) x₀ x (by omega) h
    have heq : k - (rem + 1) + 1 = k - rem := by omega
    rw [heq] at hstep
    exact ih _ (by omega) hstep

lemma popcount_eq_bitSum (k x : Nat) (hx : x < 2 ^ (2 ^ k)) :
    popcountAux k k x = bitSum x 0 (2 ^ k) := by
  apply popcountAux_spec k k x x le_rfl
  rw [Nat.sub_self]
  exact laneOk_zero k x hx

/-! ## Section 3: Odd-number prime sieve soundness & completeness -/

def calcOff (lo p : Nat) : Nat :=
  let start := (p * p - 1) / 2
  if lo ≤ start then start - lo
  else
    let r := (lo - start) % p
    if r == 0 then 0 else p - r

def sieveList (ps : List Nat) (lo W fuel : Nat) (acc : Nat) : Nat :=
  match ps with
  | [] => acc
  | p :: rest =>
      let off := calcOff lo p
      if W ≤ off then sieveList rest lo W fuel acc
      else
        let m := repBits fuel W off p ((1 : Nat) <<< off)
        sieveList rest lo W fuel (acc ||| m)

def sieveAll (chs : List (List Nat)) (lo W fuel acc : Nat) : Nat :=
  match chs with
  | [] => acc
  | ch :: rest => sieveAll rest lo W fuel (sieveList ch lo W fuel acc)

lemma sieveList_mono (ps : List Nat) (lo W fuel acc j : Nat)
    (h : acc.testBit j = true) :
    (sieveList ps lo W fuel acc).testBit j = true := by
  induction ps generalizing acc with
  | nil => exact h
  | cons p rest ih =>
    unfold sieveList
    dsimp only
    split
    · exact ih acc h
    · exact ih _ (by rw [Nat.testBit_lor, h]; rfl)

lemma sieveAll_mono (chs : List (List Nat)) (lo W fuel acc j : Nat)
    (h : acc.testBit j = true) :
    (sieveAll chs lo W fuel acc).testBit j = true := by
  induction chs generalizing acc with
  | nil => exact h
  | cons ch rest ih =>
    unfold sieveAll
    exact ih _ (sieveList_mono ch lo W fuel acc j h)

lemma odd_start_eq {p : Nat} (hodd : p % 2 = 1) (hp : 3 ≤ p) :
    2 * ((p * p - 1) / 2) + 1 = p * p := by
  have h1 : (p * p) % 2 = 1 := by
    rw [Nat.mul_mod, hodd]
  have h2 : 1 ≤ p * p := by nlinarith
  omega

lemma calcOff_sound {lo p j : Nat} (hodd : p % 2 = 1) (hp : 3 ≤ p)
    (hoff : calcOff lo p ≤ j) (hdvd : p ∣ j - calcOff lo p) :
    p * p ≤ 2 * (lo + j) + 1 ∧ p ∣ 2 * (lo + j) + 1 := by
  set start := (p * p - 1) / 2
  have hstart := odd_start_eq hodd hp
  have hdiff_start : start ≤ lo + j ∧ p ∣ (lo + j) - start := by
    unfold calcOff at hoff hdvd
    dsimp only at hoff hdvd
    split_ifs at hoff hdvd with h1 h2
    · refine ⟨by omega, ?_⟩
      rwa [show lo + j - start = j - (start - lo) by omega]
    · have hr0 : (lo - start) % p = 0 := beq_iff_eq.mp h2
      have hdiv_lo : p ∣ lo - start := Nat.dvd_of_mod_eq_zero hr0
      refine ⟨by omega, ?_⟩
      rw [show lo + j - start = (lo - start) + j by omega]
      exact dvd_add hdiv_lo (by simpa using hdvd)
    · have hrne : (lo - start) % p ≠ 0 := fun heq => h2 (beq_iff_eq.mpr heq)
      have hrlt : (lo - start) % p < p := Nat.mod_lt _ (by omega)
      have hlo_eq : lo - start = p * ((lo - start) / p) + (lo - start) % p :=
        (Nat.div_add_mod (lo - start) p).symm
      refine ⟨by omega, ?_⟩
      have hmul1 : p * ((lo - start) / p + 1) = p * ((lo - start) / p) + p := by ring
      have hoff' : p - (lo - start) % p ≤ j := hoff
      have hadd : lo + j - start = (lo - start) + j := by omega
      have heq : lo + j - start = p * ((lo - start) / p + 1) + (j - (p - (lo - start) % p)) := by
        omega
      rw [heq]
      exact dvd_add (dvd_mul_right p _) hdvd
  obtain ⟨hle, hpdvd⟩ := hdiff_start
  refine ⟨by omega, ?_⟩
  have hmul : 2 * (lo + j) + 1 = p * p + 2 * (lo + j - start) := by omega
  rw [hmul]
  exact dvd_add (dvd_mul_right p p) (dvd_mul_of_dvd_right hpdvd 2)

lemma calcOff_complete {lo p j : Nat} (hodd : p % 2 = 1) (hp : 3 ≤ p)
    (hsq : p * p ≤ 2 * (lo + j) + 1) (hdvd : p ∣ 2 * (lo + j) + 1) :
    calcOff lo p ≤ j ∧ p ∣ j - calcOff lo p := by
  set start := (p * p - 1) / 2
  have hstart := odd_start_eq hodd hp
  have hle : start ≤ lo + j := by omega
  have h2dvd : p ∣ 2 * (lo + j - start) := by
    have heq : 2 * (lo + j - start) = (2 * (lo + j) + 1) - p * p := by omega
    rw [heq]
    exact Nat.dvd_sub hdvd (dvd_mul_right p p)
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hodd
  have hpdvd : p ∣ (lo + j) - start := hcop.dvd_of_dvd_mul_left h2dvd
  unfold calcOff
  dsimp only
  split_ifs with h1 h2
  · exact ⟨by omega, by rwa [show j - (start - lo) = lo + j - start by omega]⟩
  · exact ⟨by omega, by
      have hr0 : (lo - start) % p = 0 := beq_iff_eq.mp h2
      have hdiv_lo : p ∣ lo - start := Nat.dvd_of_mod_eq_zero hr0
      simpa using (Nat.dvd_sub hpdvd hdiv_lo |> fun h => by
        rwa [show lo + j - start - (lo - start) = j by omega] at h)⟩
  · have hrne : (lo - start) % p ≠ 0 := fun heq => h2 (beq_iff_eq.mpr heq)
    have hrlt : (lo - start) % p < p := Nat.mod_lt _ (by omega)
    obtain ⟨q, hq⟩ := hpdvd
    have hlo_eq : lo - start = p * ((lo - start) / p) + (lo - start) % p :=
      (Nat.div_add_mod (lo - start) p).symm
    have hmul_lt : p * ((lo - start) / p) < p * q := by
      have : lo - start ≤ lo + j - start := by omega
      omega
    have hqgt : (lo - start) / p < q := Nat.lt_of_mul_lt_mul_left hmul_lt
    have hj_eq : j = p * (q - (lo - start) / p - 1) + (p - (lo - start) % p) := by
      have : p * ((lo - start) / p) + p + p * (q - (lo - start) / p - 1) = p * q := by
        have hsum : (lo - start) / p + 1 + (q - (lo - start) / p - 1) = q := by omega
        calc p * ((lo - start) / p) + p + p * (q - (lo - start) / p - 1)
            = p * ((lo - start) / p + 1 + (q - (lo - start) / p - 1)) := by ring
          _ = p * q := by rw [hsum]
      omega
    refine ⟨Nat.le_add_left _ _ |>.trans_eq hj_eq.symm, ?_⟩
    rw [show j - (p - (lo - start) % p) = p * (q - (lo - start) / p - 1) by omega]
    exact dvd_mul_right p _

lemma sieveList_sound (ps : List Nat) (lo W fuel acc : Nat)
    (hps : ∀ p ∈ ps, p.Prime ∧ p % 2 = 1)
    (hacc : ∀ j, acc.testBit j = true → ¬ (2 * (lo + j) + 1).Prime) :
    ∀ j, (sieveList ps lo W fuel acc).testBit j = true → ¬ (2 * (lo + j) + 1).Prime := by
  induction ps generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    unfold sieveList
    dsimp only
    have hp := hps p (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.Prime ∧ q % 2 = 1 :=
      fun q hq => hps q (List.mem_cons_of_mem p hq)
    split
    · exact ih acc hrest hacc
    · apply ih _ hrest
      intro j hj
      rw [Nat.testBit_lor, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hacc j hj
      · have hp3 : 3 ≤ p := by have := hp.1.two_le; omega
        have honly := repBits_testBit_only fuel W (calcOff lo p) p p
          ((1 : Nat) <<< calcOff lo p) dvd_rfl (fun k hk => by
            rw [testBit_one_shiftLeft, decide_eq_true_iff] at hk
            subst hk; exact ⟨le_rfl, by simp⟩) j hj
        obtain ⟨hsq, hdvd⟩ := calcOff_sound hp.2 hp3 honly.1 honly.2
        intro hpr
        rcases (Nat.dvd_prime hpr).mp hdvd with h1 | h2
        · omega
        · nlinarith

lemma sieveAll_sound (chs : List (List Nat)) (lo W fuel acc : Nat)
    (hchs : ∀ ch ∈ chs, ∀ p ∈ ch, p.Prime ∧ p % 2 = 1)
    (hacc : ∀ j, acc.testBit j = true → ¬ (2 * (lo + j) + 1).Prime) :
    ∀ j, (sieveAll chs lo W fuel acc).testBit j = true → ¬ (2 * (lo + j) + 1).Prime := by
  induction chs generalizing acc with
  | nil => exact hacc
  | cons ch rest ih =>
    unfold sieveAll
    exact ih _ (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
      (sieveList_sound ch lo W fuel acc (hchs ch (List.mem_cons_self ..)) hacc)

lemma sieveList_complete (ps : List Nat) (lo W fuel acc p j : Nat)
    (hW : W ≤ 2 ^ fuel) (hp_mem : p ∈ ps) (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (hjW : j < W) (hsq : p * p ≤ 2 * (lo + j) + 1) (hdvd : p ∣ 2 * (lo + j) + 1) :
    (sieveList ps lo W fuel acc).testBit j = true := by
  induction ps generalizing acc with
  | nil => simp at hp_mem
  | cons q rest ih =>
    unfold sieveList
    dsimp only
    rcases List.mem_cons.mp hp_mem with rfl | hmem
    · obtain ⟨hoff, hpdvd⟩ := calcOff_complete hp_odd hp3 hsq hdvd
      have hnot : ¬ (W ≤ calcOff lo p) := by omega
      rw [if_neg hnot]
      apply sieveList_mono
      rw [Nat.testBit_lor, Bool.or_eq_true]
      right
      have hfuel : W ≤ calcOff lo p + p * 2 ^ fuel := by
        have : 2 ^ fuel ≤ p * 2 ^ fuel := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hcov := repBits_testBit_cover fuel W (calcOff lo p) p p
        ((1 : Nat) <<< calcOff lo p) dvd_rfl hfuel (fun r hr hrp => by
          have hr0 : r = 0 := by
            rcases eq_or_ne r 0 with rfl | hne
            · rfl
            · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hr; omega
          subst hr0
          rw [Nat.add_zero, testBit_one_shiftLeft, decide_eq_true_iff])
        (j - calcOff lo p) hpdvd (by omega)
      rwa [show calcOff lo p + (j - calcOff lo p) = j by omega] at hcov
    · split
      · exact ih acc hmem
      · exact ih _ hmem

lemma sieveAll_complete (chs : List (List Nat)) (lo W fuel acc p j : Nat)
    (hW : W ≤ 2 ^ fuel) (hmem : ∃ ch ∈ chs, p ∈ ch) (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (hjW : j < W) (hsq : p * p ≤ 2 * (lo + j) + 1) (hdvd : p ∣ 2 * (lo + j) + 1) :
    (sieveAll chs lo W fuel acc).testBit j = true := by
  induction chs generalizing acc with
  | nil => obtain ⟨_, hc, _⟩ := hmem; simp at hc
  | cons ch rest ih =>
    unfold sieveAll
    obtain ⟨c, hc, hpc⟩ := hmem
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact sieveAll_mono rest lo W fuel _ j
        (sieveList_complete c lo W fuel acc p j hW hpc hp_odd hp3 hjW hsq hdvd)
    · exact ih _ ⟨c, hrest, hpc⟩

/-! ## Section 4: Prime counting and `Nat.nth Nat.Prime` bridge -/

def oddPrimeCount (n : Nat) : Nat :=
  ∑ t ∈ Finset.range n, if (2 * t + 1).Prime then 1 else 0

lemma nat_count_prime_odd (idx : Nat) (hidx : 1 ≤ idx) :
    Nat.count Nat.Prime (2 * idx + 1) = 1 + oddPrimeCount idx := by
  induction idx with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      unfold oddPrimeCount
      simp only [Nat.zero_add, Nat.mul_one, Finset.range_one, Finset.sum_singleton]
      have h1 : ¬ Nat.Prime 1 := Nat.not_prime_one
      have h3 : Nat.count Nat.Prime 3 = 1 := by decide
      simp [h1, h3]
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hstep : Nat.count Nat.Prime (2 * (m + 1) + 1) =
          Nat.count Nat.Prime (2 * m + 1) + (if (2 * m + 1).Prime then 1 else 0) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.count_succ, Nat.count_succ]
        have heven : ¬ (2 * m + 2).Prime := by
          intro hp
          have hd : 2 ∣ 2 * m + 2 := ⟨m + 1, by ring⟩
          rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
        simp [heven]
      unfold oddPrimeCount at hih ⊢
      rw [Finset.sum_range_succ, hstep, hih]
      ring

lemma oddPrimeCount_add (lo len : Nat) :
    oddPrimeCount (lo + len) =
      oddPrimeCount lo + ∑ j ∈ Finset.range len, if (2 * (lo + j) + 1).Prime then 1 else 0 := by
  unfold oddPrimeCount
  rw [Finset.sum_range_add]

lemma prime_eq_of_odd_count {m idx : Nat} (hidx : 1 ≤ idx)
    (hp : (2 * idx + 1).Prime) (hcnt : 1 + oddPrimeCount idx = m - 1) :
    prime m = 2 * idx + 1 := by
  unfold prime
  rw [← hcnt, ← nat_count_prime_odd idx hidx]
  exact Nat.nth_count hp

/-! ## Section 5: Segment prime-mask verification & target extraction -/

def segPrimeMask (chs : List (List Nat)) (k lo : Nat) : Nat :=
  let W := 1 <<< k
  let init := if lo == 0 then 1 else 0
  let comp := sieveAll chs lo W k init
  let full := (1 <<< W) - 1
  full ^^^ (comp &&& full)

lemma segPrimeMask_lt (chs : List (List Nat)) (k lo : Nat) :
    segPrimeMask chs k lo < 2 ^ (2 ^ k) := by
  unfold segPrimeMask
  dsimp only
  have hW : (1 : Nat) <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  rw [hW]
  have hfull : ((1 : Nat) <<< 2 ^ k) - 1 < 2 ^ (2 ^ k) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hland : (sieveAll chs lo (2 ^ k) k (if lo == 0 then 1 else 0) &&& (((1 : Nat) <<< 2 ^ k) - 1)) < 2 ^ (2 ^ k) :=
    lt_of_le_of_lt Nat.and_le_right hfull
  exact Nat.xor_lt_two_pow hfull hland

lemma segPrimeMask_testBit (chs : List (List Nat)) (k lo B : Nat)
    (hchs_sound : ∀ ch ∈ chs, ∀ p ∈ ch, p.Prime ∧ p % 2 = 1)
    (hchs_comp : ∀ p, p.Prime → p % 2 = 1 → p ≤ B → ∃ ch ∈ chs, p ∈ ch)
    (hbound : 2 * (lo + 2 ^ k) + 1 ≤ (B + 1) * (B + 1)) :
    ∀ j < 2 ^ k, (segPrimeMask chs k lo).testBit j = true ↔ (2 * (lo + j) + 1).Prime := by
  intro j hj
  unfold segPrimeMask
  dsimp only
  have hW : (1 : Nat) <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
  rw [hW, Nat.testBit_xor, Nat.testBit_land, testBit_two_pow_sub_one',
      decide_eq_true hj, Bool.and_true, Bool.true_xor]
  set init := if lo == 0 then 1 else 0
  set comp := sieveAll chs lo (2 ^ k) k init
  rw [Bool.not_eq_true']
  constructor
  · intro hfalse
    by_contra hnotp
    have htrue : comp.testBit j = true := by
      by_cases h0 : lo + j = 0
      · have hlo0 : lo = 0 := by omega
        have hj0 : j = 0 := by omega
        apply sieveAll_mono
        simp [init, hlo0, hj0]
      · have hgt1 : 1 < 2 * (lo + j) + 1 := by omega
        set q := (2 * (lo + j) + 1).minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqdvd : q ∣ 2 * (lo + j) + 1 := Nat.minFac_dvd _
        have hqodd : q % 2 = 1 := by
          by_contra hne
          have h2q : 2 ∣ q := by omega
          have h2m : 2 ∣ 2 * (lo + j) + 1 := h2q.trans hqdvd
          omega
        have hq3 : 3 ≤ q := by have := hqp.two_le; omega
        have hqsq : q * q ≤ 2 * (lo + j) + 1 := by
          have := Nat.minFac_sq_le_self (by omega) hnotp
          simpa [pow_two] using this
        have hqleB : q ≤ B := by
          by_contra hgtB
          have h1 : B + 1 ≤ q := by omega
          have h2 : (B + 1) * (B + 1) ≤ q * q := Nat.mul_le_mul h1 h1
          omega
        exact sieveAll_complete chs lo (2 ^ k) k init q j le_rfl
          (hchs_comp q hqp hqodd hqleB) hqodd hq3 hj hqsq hqdvd
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · intro hpr
    cases hc : comp.testBit j with
    | false => rfl
    | true =>
      exfalso
      apply sieveAll_sound chs lo (2 ^ k) k init hchs_sound (fun i hi => by
        dsimp [init] at hi
        split_ifs at hi with hlo0
        · have hlo' : lo = 0 := beq_iff_eq.mp hlo0
          have hi0 : i = 0 := by
            by_contra hne
            have h1 : (1 : Nat) < 2 ^ i := Nat.one_lt_two_pow hne
            have := Nat.testBit_lt_two_pow h1
            rw [this] at hi; exact Bool.noConfusion hi
          subst hlo' hi0; exact Nat.not_prime_one
        · simp at hi) j hc
      exact hpr

lemma segPrimeMask_popcount (chs : List (List Nat)) (k lo B : Nat)
    (hchs_sound : ∀ ch ∈ chs, ∀ p ∈ ch, p.Prime ∧ p % 2 = 1)
    (hchs_comp : ∀ p, p.Prime → p % 2 = 1 → p ≤ B → ∃ ch ∈ chs, p ∈ ch)
    (hbound : 2 * (lo + 2 ^ k) + 1 ≤ (B + 1) * (B + 1)) :
    popcountAux k k (segPrimeMask chs k lo) =
      ∑ j ∈ Finset.range (2 ^ k), if (2 * (lo + j) + 1).Prime then 1 else 0 := by
  rw [popcount_eq_bitSum k _ (segPrimeMask_lt chs k lo)]
  unfold bitSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.zero_add]
  have hiff := segPrimeMask_testBit chs k lo B hchs_sound hchs_comp hbound j (Finset.mem_range.mp hj)
  by_cases hp : (2 * (lo + j) + 1).Prime
  · simp [hp, hiff.mpr hp]
  · have hf : (segPrimeMask chs k lo).testBit j = false := by
      cases h : (segPrimeMask chs k lo).testBit j
      · rfl
      · exact absurd (hiff.mp h) hp
    simp [hp, hf]

lemma segPrimeMask_prefix_popcount (chs : List (List Nat)) (k lo B j₀ : Nat)
    (hj₀ : j₀ < 2 ^ k)
    (hchs_sound : ∀ ch ∈ chs, ∀ p ∈ ch, p.Prime ∧ p % 2 = 1)
    (hchs_comp : ∀ p, p.Prime → p % 2 = 1 → p ≤ B → ∃ ch ∈ chs, p ∈ ch)
    (hbound : 2 * (lo + 2 ^ k) + 1 ≤ (B + 1) * (B + 1)) :
    popcountAux k k (segPrimeMask chs k lo &&& (((1 : Nat) <<< j₀) - 1)) =
      ∑ j ∈ Finset.range j₀, if (2 * (lo + j) + 1).Prime then 1 else 0 := by
  have hlt : (segPrimeMask chs k lo &&& (((1 : Nat) <<< j₀) - 1)) < 2 ^ (2 ^ k) :=
    lt_of_le_of_lt Nat.and_le_left (segPrimeMask_lt chs k lo)
  rw [popcount_eq_bitSum k _ hlt]
  unfold bitSum
  have hsplit : 2 ^ k = j₀ + (2 ^ k - j₀) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ i ∈ Finset.range (2 ^ k - j₀),
      (if (segPrimeMask chs k lo &&& (((1 : Nat) <<< j₀) - 1)).testBit (0 + (j₀ + i)) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [Nat.zero_add, Nat.testBit_land, testBit_two_pow_sub_one',
        decide_eq_false (by omega), Bool.and_false]
    rfl
  rw [hzero, Nat.add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < j₀ := Finset.mem_range.mp hj
  rw [Nat.zero_add, Nat.testBit_land, testBit_two_pow_sub_one',
      decide_eq_true hjlt, Bool.and_true]
  have hiff := segPrimeMask_testBit chs k lo B hchs_sound hchs_comp hbound j (by omega)
  by_cases hp : (2 * (lo + j) + 1).Prime
  · simp [hp, hiff.mpr hp]
  · have hf : (segPrimeMask chs k lo).testBit j = false := by
      cases h : (segPrimeMask chs k lo).testBit j
      · rfl
      · exact absurd (hiff.mp h) hp
    simp [hp, hf]

def checkTargets (k lo C₀ pm : Nat) (ts : List (Nat × Nat)) : Bool :=
  ts.all fun t =>
    let m := t.1
    let P := t.2
    let idx := (P - 1) / 2
    (P % 2 == 1) && (3 ≤ P) && (lo ≤ idx) && (idx < lo + (1 <<< k)) &&
    pm.testBit (idx - lo) &&
    (1 + C₀ + popcountAux k k (pm &&& (((1 : Nat) <<< (idx - lo)) - 1)) == m - 1)

def checkSeg (chs : List (List Nat)) (k lo C₀ delta : Nat) (ts : List (Nat × Nat)) : Bool :=
  let pm := segPrimeMask chs k lo
  (popcountAux k k pm == delta) && checkTargets k lo C₀ pm ts

lemma checkSeg_sound (chs : List (List Nat)) (k lo B C₀ delta : Nat) (ts : List (Nat × Nat))
    (hchs_sound : ∀ ch ∈ chs, ∀ p ∈ ch, p.Prime ∧ p % 2 = 1)
    (hchs_comp : ∀ p, p.Prime → p % 2 = 1 → p ≤ B → ∃ ch ∈ chs, p ∈ ch)
    (hbound : 2 * (lo + 2 ^ k) + 1 ≤ (B + 1) * (B + 1))
    (hC₀ : oddPrimeCount lo = C₀)
    (hchk : checkSeg chs k lo C₀ delta ts = true) :
    oddPrimeCount (lo + 2 ^ k) = C₀ + delta ∧ ∀ t ∈ ts, prime t.1 = t.2 := by
  unfold checkSeg at hchk
  dsimp only at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hpop, hts⟩ := hchk
  constructor
  · rw [oddPrimeCount_add, hC₀, ← segPrimeMask_popcount chs k lo B hchs_sound hchs_comp hbound, hpop]
  · intro t ht
    have h1 := List.all_eq_true.mp hts t ht
    dsimp only at h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨⟨⟨hoddP, hP3⟩, hlo_le⟩, hidx_lt⟩, hbit⟩, hcnt⟩ := h1
    have hW : (1 : Nat) <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    rw [hW] at hidx_lt
    set idx := (t.2 - 1) / 2
    have hPeq : 2 * idx + 1 = t.2 := by omega
    have hidx1 : 1 ≤ idx := by omega
    have hjlt : idx - lo < 2 ^ k := by omega
    have hprime : (2 * idx + 1).Prime := by
      have hiff := segPrimeMask_testBit chs k lo B hchs_sound hchs_comp hbound (idx - lo) hjlt
      rw [show lo + (idx - lo) = idx by omega] at hiff
      exact hiff.mp hbit
    have hcount : 1 + oddPrimeCount idx = t.1 - 1 := by
      have hpre := segPrimeMask_prefix_popcount chs k lo B (idx - lo) hjlt hchs_sound hchs_comp hbound
      rw [← show lo + (idx - lo) = idx by omega, oddPrimeCount_add, hC₀, ← hpre]
      omega
    rw [← hPeq]
    exact prime_eq_of_odd_count hidx1 hprime hcount

/-! ## Section 6: Fast precomputed-mask SWAR popcount & prime table bootstrap -/

def swarMasksAux (k : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 => swarMask k (k - (rem + 1)) :: swarMasksAux k rem

def popcountWith (k : Nat) : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | m :: ms, j, x => popcountWith k ms (j + 1) ((x &&& m) + ((x >>> (1 <<< j)) &&& m))

lemma popcountWith_eq_aux (k rem x : Nat) (hrem : rem ≤ k) :
    popcountWith k (swarMasksAux k rem) (k - rem) x = popcountAux k rem x := by
  induction rem generalizing x with
  | zero => rfl
  | succ rem ih =>
    unfold swarMasksAux popcountWith popcountAux
    dsimp only
    have heq : k - (rem + 1) + 1 = k - rem := by omega
    rw [heq]
    exact ih _ (by omega)

def checkTargetsFast (k lo C₀ pm : Nat) (masks : List Nat) (ts : List (Nat × Nat)) : Bool :=
  ts.all fun t =>
    let m := t.1
    let P := t.2
    let idx := (P - 1) / 2
    (P % 2 == 1) && (3 ≤ P) && (lo ≤ idx) && (idx < lo + (1 <<< k)) &&
    pm.testBit (idx - lo) &&
    (1 + C₀ + popcountWith k masks 0 (pm &&& (((1 : Nat) <<< (idx - lo)) - 1)) == m - 1)

def checkSegFast (chs : List (List Nat)) (k lo C₀ delta : Nat) (ts : List (Nat × Nat)) : Bool :=
  let pm := segPrimeMask chs k lo
  let masks := swarMasksAux k k
  (popcountWith k masks 0 pm == delta) && checkTargetsFast k lo C₀ pm masks ts

lemma checkSegFast_eq (chs : List (List Nat)) (k lo C₀ delta : Nat) (ts : List (Nat × Nat)) :
    checkSegFast chs k lo C₀ delta ts = checkSeg chs k lo C₀ delta ts := by
  unfold checkSegFast checkSeg checkTargetsFast checkTargets
  dsimp only
  have hpop : ∀ y, popcountWith k (swarMasksAux k k) 0 y = popcountAux k k y := fun y => by
    have := popcountWith_eq_aux k k y le_rfl
    rwa [Nat.sub_self] at this
  simp only [hpop]

/-! ### Prime table up to 16383 bootstrapped from primes ≤ 131 -/

def smallDivs131 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

lemma smallDivs131_sound : ∀ p ∈ smallDivs131, p.Prime ∧ p % 2 = 1 := by
  decide +kernel

lemma smallDivs131_comp_fin : ∀ p : Fin 132, p.val.Prime → p.val % 2 = 1 → p.val ∈ smallDivs131 := by
  decide +kernel

lemma smallDivs131_comp : ∀ p, p.Prime → p % 2 = 1 → p ≤ 131 → p ∈ smallDivs131 := fun p hp ho hle =>
  smallDivs131_comp_fin ⟨p, by omega⟩ hp ho

def pC0 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229]
def pC1 : List Nat := [1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749]
def pC2 : List Nat := [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421]
def pC3 : List Nat := [4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]
def pC4 : List Nat := [6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927]
def pC5 : List Nat := [7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739]
def pC6 : List Nat := [9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677]
def pC7 : List Nat := [11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513]
def pC8 : List Nat := [13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413]
def pC9 : List Nat := [15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381]
def pAll : List (List Nat) := [pC0, pC1, pC2, pC3, pC4, pC5, pC6, pC7, pC8, pC9]

def listMask (ps : List Nat) (acc : Nat) : Nat :=
  ps.foldl (fun a p => a ||| ((1 : Nat) <<< ((p - 1) / 2))) acc

def tableMask (chs : List (List Nat)) : Nat :=
  chs.foldl (fun acc ch => listMask ch acc) 0

lemma listMask_mono (ps : List Nat) (acc j : Nat) (h : acc.testBit j = true) :
    (listMask ps acc).testBit j = true := by
  induction ps generalizing acc with
  | nil => exact h
  | cons p rest ih =>
    unfold listMask
    simp only [List.foldl_cons]
    exact ih _ (by rw [Nat.testBit_lor, h]; rfl)

lemma listMask_testBit_of_mem (ps : List Nat) (acc p : Nat) (hp : p ∈ ps) :
    (listMask ps acc).testBit ((p - 1) / 2) = true := by
  induction ps generalizing acc with
  | nil => simp at hp
  | cons q rest ih =>
    unfold listMask
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · apply listMask_mono
      rw [Nat.testBit_lor, testBit_one_shiftLeft, decide_eq_true rfl, Bool.or_true]
    · exact ih _ hmem

lemma listMask_testBit_mem (ps : List Nat) (acc j : Nat)
    (h : (listMask ps acc).testBit j = true) :
    acc.testBit j = true ∨ ∃ p ∈ ps, (p - 1) / 2 = j := by
  induction ps generalizing acc with
  | nil => exact Or.inl h
  | cons q rest ih =>
    unfold listMask at h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨p, hp, heq⟩
    · rw [Nat.testBit_lor, Bool.or_eq_true] at h1
      rcases h1 with hacc | hq
      · exact Or.inl hacc
      · rw [testBit_one_shiftLeft, decide_eq_true_iff] at hq
        exact Or.inr ⟨q, List.mem_cons_self .., hq⟩
    · exact Or.inr ⟨p, List.mem_cons_of_mem q hp, heq⟩

lemma tableMask_foldl_mono (chs : List (List Nat)) (acc j : Nat) (h : acc.testBit j = true) :
    (chs.foldl (fun a ch => listMask ch a) acc).testBit j = true := by
  induction chs generalizing acc with
  | nil => exact h
  | cons ch rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (listMask_mono ch acc j h)

lemma tableMask_testBit_of_mem (chs : List (List Nat)) (acc : Nat)
    (ch : List Nat) (hch : ch ∈ chs) (p : Nat) (hp : p ∈ ch) :
    (chs.foldl (fun a c => listMask c a) acc).testBit ((p - 1) / 2) = true := by
  induction chs generalizing acc with
  | nil => simp at hch
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hch with rfl | hmem
    · exact tableMask_foldl_mono rest _ _ (listMask_testBit_of_mem ch acc p hp)
    · exact ih _ hmem

lemma tableMask_testBit_mem (chs : List (List Nat)) (acc j : Nat)
    (h : (chs.foldl (fun a c => listMask c a) acc).testBit j = true) :
    acc.testBit j = true ∨ ∃ ch ∈ chs, ∃ p ∈ ch, (p - 1) / 2 = j := by
  induction chs generalizing acc with
  | nil => exact Or.inl h
  | cons c rest ih =>
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | ⟨ch, hch, p, hp, heq⟩
    · rcases listMask_testBit_mem c acc j h1 with hacc | ⟨p, hp, heq⟩
      · exact Or.inl hacc
      · exact Or.inr ⟨c, List.mem_cons_self .., p, hp, heq⟩
    · exact Or.inr ⟨ch, List.mem_cons_of_mem c hch, p, hp, heq⟩

lemma pAll_odd_bound : pAll.all (fun ch => ch.all fun p => (p % 2 == 1) && (p < 16384)) = true := by
  decide +kernel

lemma pAll_mask_eq : tableMask pAll = segPrimeMask [smallDivs131] 13 0 := by
  decide +kernel

lemma pAll_sound : ∀ ch ∈ pAll, ∀ p ∈ ch, p.Prime ∧ p % 2 = 1 := by
  intro ch hch p hp
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp pAll_odd_bound ch hch) p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  refine ⟨?_, h1.1⟩
  have hbit : (segPrimeMask [smallDivs131] 13 0).testBit ((p - 1) / 2) = true := by
    rw [← pAll_mask_eq]; exact tableMask_testBit_of_mem pAll 0 ch hch p hp
  have hiff := segPrimeMask_testBit [smallDivs131] 13 0 131
    (fun c hc => by simp at hc; subst hc; exact smallDivs131_sound)
    (fun q hqp hqo hqle => ⟨smallDivs131, List.mem_cons_self .., smallDivs131_comp q hqp hqo hqle⟩)
    (by decide) ((p - 1) / 2) (by omega)
  have hpr := hiff.mp hbit
  rwa [Nat.zero_add, show 2 * ((p - 1) / 2) + 1 = p by omega] at hpr

lemma pAll_comp : ∀ p, p.Prime → p % 2 = 1 → p ≤ 16383 → ∃ ch ∈ pAll, p ∈ ch := by
  intro p hp hodd hle
  have hiff := segPrimeMask_testBit [smallDivs131] 13 0 131
    (fun c hc => by simp at hc; subst hc; exact smallDivs131_sound)
    (fun q hqp hqo hqle => ⟨smallDivs131, List.mem_cons_self .., smallDivs131_comp q hqp hqo hqle⟩)
    (by decide) ((p - 1) / 2) (by omega)
  have hbit : (tableMask pAll).testBit ((p - 1) / 2) = true := by
    rw [pAll_mask_eq]; apply hiff.mpr
    rwa [Nat.zero_add, show 2 * ((p - 1) / 2) + 1 = p by omega]
  rcases tableMask_testBit_mem pAll 0 ((p - 1) / 2) hbit with h0 | ⟨ch, hch, q, hq, heq⟩
  · simp at h0
  · have hq1 := List.all_eq_true.mp (List.all_eq_true.mp pAll_odd_bound ch hch) q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq1
    have hqp : q = p := by omega
    exact ⟨ch, hch, hqp ▸ hq⟩

/-! ## Section 7: Synchronous 127-segment bitmask verification up to 260,046,849 -/

private def SegState (lo C : Nat) (ts : List (Nat × Nat)) : Prop :=
  oddPrimeCount lo = C ∧ ∀ t ∈ ts, prime t.1 = t.2

private lemma step_seg {k lo C delta : Nat} {ts : List (Nat × Nat)}
    (hbound : Nat.ble (2 * (lo + 2 ^ k) + 1) (16384 * 16384) = true)
    (hC : oddPrimeCount lo = C)
    (hchk : checkSegFast pAll k lo C delta ts = true) :
    oddPrimeCount (lo + 2 ^ k) = C + delta ∧ ∀ t ∈ ts, prime t.1 = t.2 := by
  rw [checkSegFast_eq] at hchk
  exact checkSeg_sound pAll k lo 16383 C delta ts pAll_sound pAll_comp (Nat.ble_eq.mp hbound) hC hchk

private lemma extendSeg_proof {lo lo' C C' : Nat} {prev cur next : List (Nat × Nat)}
    (k delta : Nat)
    (hprev : SegState lo C prev)
    (hlo : lo + 2 ^ k = lo') (hC' : C + delta = C') (hnext : prev ++ cur = next)
    (hbound : Nat.ble (2 * (lo + 2 ^ k) + 1) (16384 * 16384) = true)
    (hchk : checkSegFast pAll k lo C delta cur = true) :
    SegState lo' C' next := by
  obtain ⟨h1, h2⟩ := step_seg hbound hprev.1 hchk
  rw [hlo, hC'] at h1
  refine ⟨h1, fun t ht => ?_⟩
  rw [← hnext] at ht
  rcases List.mem_append.mp ht with ha | hb
  · exact hprev.2 t ha
  · exact h2 t hb

private def extendSeg {lo lo' C C' : Nat} {prev next : List (Nat × Nat)}
    (k delta : Nat) (cur : List (Nat × Nat))
    (hprev : PLift (SegState lo C prev))
    (hlo : lo + 2 ^ k = lo') (hC' : C + delta = C') (hnext : prev ++ cur = next)
    (hbound : Nat.ble (2 * (lo + 2 ^ k) + 1) (16384 * 16384) = true)
    (hchk : checkSegFast pAll k lo C delta cur = true) :
    PLift (SegState lo' C' next) :=
  ⟨extendSeg_proof k delta hprev.down hlo hC' hnext hbound hchk⟩

private lemma extendSegEmpty_proof {lo lo' C C' : Nat} {prev : List (Nat × Nat)}
    (k delta : Nat)
    (hprev : SegState lo C prev)
    (hlo : lo + 2 ^ k = lo') (hC' : C + delta = C')
    (hbound : Nat.ble (2 * (lo + 2 ^ k) + 1) (16384 * 16384) = true)
    (hchk : checkSegFast pAll k lo C delta [] = true) :
    SegState lo' C' prev := by
  obtain ⟨h1, _⟩ := step_seg hbound hprev.1 hchk
  rw [hlo, hC'] at h1
  exact ⟨h1, hprev.2⟩

private def extendSegEmpty {lo lo' C C' : Nat} {prev : List (Nat × Nat)}
    (k delta : Nat)
    (hprev : PLift (SegState lo C prev))
    (hlo : lo + 2 ^ k = lo') (hC' : C + delta = C')
    (hbound : Nat.ble (2 * (lo + 2 ^ k) + 1) (16384 * 16384) = true)
    (hchk : checkSegFast pAll k lo C delta [] = true) :
    PLift (SegState lo' C' prev) :=
  ⟨extendSegEmpty_proof k delta hprev.down hlo hC' hbound hchk⟩

private def seg_init : PLift (SegState 0 0 []) :=
  ⟨⟨by simp [oddPrimeCount], by simp⟩⟩

private def ts_0 : List (Nat × Nat) := [(2, 3), (3, 5), (4, 7), (6, 13), (8, 19), (9, 23), (11, 31), (12, 37), (15, 47), (20, 71), (21, 73), (22, 79), (24, 89), (28, 107), (30, 113), (32, 131), (35, 149), (36, 151), (37, 157), (40, 173), (41, 179), (43, 191), (47, 211), (48, 223), (49, 227), (50, 229), (51, 233), (52, 239), (58, 271), (60, 281), (64, 311), (67, 331), (68, 337), (71, 353), (77, 389), (79, 401), (80, 409), (81, 419), (82, 421), (84, 433), (93, 487), (104, 569), (108, 593), (112, 613), (114, 619), (115, 631), (117, 643), (120, 659), (126, 701), (132, 743), (144, 827), (152, 881), (156, 911), (165, 977), (171, 1019), (182, 1091), (190, 1151), (208, 1283), (209, 1289), (219, 1367), (231, 1453), (238, 1493), (249, 1579), (255, 1613), (258, 1627), (260, 1657), (273, 1753), (276, 1783), (280, 1811), (305, 2011), (315, 2087), (322, 2137), (348, 2347), (354, 2383), (363, 2447), (403, 2767), (418, 2887), (450, 3181), (500, 3571), (516, 3697), (552, 4003), (561, 4073), (575, 4201), (592, 4337), (630, 4657), (682, 5101), (689, 5171), (750, 5693), (780, 5939), (782, 5981), (783, 5987), (828, 6359), (836, 6427), (840, 6473), (855, 6619), (864, 6701), (882, 6857), (903, 7019), (924, 7229), (990, 7829), (1003, 7937), (1062, 8521), (1116, 8971), (1218, 9871), (1296, 10627), (1350, 11149), (1400, 11657), (1406, 11717), (1600, 13499), (1820, 15607), (2030, 17669), (2040, 17783), (2079, 18133), (2226, 19661), (2255, 19949), (2336, 20747), (2556, 22901), (2622, 23567), (3171, 29173), (3249, 30047), (3290, 30469), (3575, 33377), (3960, 37397), (4118, 39113), (4354, 41621), (4374, 41849), (4753, 45887), (5000, 48611), (5126, 49927), (5355, 52391), (5984, 59183), (6900, 69493), (7360, 74611), (7448, 75611), (7503, 76243), (8330, 85601), (8436, 86837), (8910, 92243), (9126, 94613), (11211, 118927), (11792, 125683), (11820, 126011), (12816, 137699), (13363, 144271), (13944, 151153), (15344, 168071), (15984, 175937), (19544, 219187), (22893, 260747), (23329, 266177), (23445, 267569), (26322, 304009), (34816, 412589)]
private def acc_0 : List (Nat × Nat) := ts_0
set_option maxHeartbeats 8000000 in
private def seg_0 : PLift (SegState 262144 43389 acc_0) :=
  extendSeg 18 43389 ts_0 seg_init rfl rfl rfl rfl (by decide +kernel)
private def ts_1 : List (Nat × Nat) := [(50674, 620777), (52456, 645083), (54060, 666529), (58890, 731447), (61992, 773501), (65250, 817757), (70752, 892667)]
private def acc_1 : List (Nat × Nat) := acc_0 ++ ts_1
set_option maxHeartbeats 8000000 in
private def seg_1 : PLift (SegState 524288 82024 acc_1) :=
  extendSeg 18 38635 ts_1 seg_0 rfl rfl rfl rfl (by decide +kernel)
private def ts_2 : List (Nat × Nat) := [(87672, 1127177), (102899, 1340627), (103385, 1347527), (113012, 1483637)]
private def acc_2 : List (Nat × Nat) := acc_1 ++ ts_2
set_option maxHeartbeats 8000000 in
private def seg_2 : PLift (SegState 786432 119267 acc_2) :=
  extendSeg 18 37243 ts_2 seg_1 rfl rfl rfl rfl (by decide +kernel)
private def ts_3 : List (Nat × Nat) := [(126990, 1683497), (138499, 1849319)]
private def acc_3 : List (Nat × Nat) := acc_2 ++ ts_3
set_option maxHeartbeats 8000000 in
private def seg_3 : PLift (SegState 1048576 155610 acc_3) :=
  extendSeg 18 36343 ts_3 seg_2 rfl rfl rfl rfl (by decide +kernel)
private def ts_4 : List (Nat × Nat) := [(157857, 2129627), (174240, 2369819), (193315, 2650829), (194938, 2675039), (242164, 3379289), (270664, 3810269), (279532, 3944231), (281448, 3973691)]
private def acc_4 : List (Nat × Nat) := acc_3 ++ ts_4
set_option maxHeartbeats 8000000 in
private def seg_4 : PLift (SegState 2097152 295946 acc_4) :=
  extendSeg 20 140336 ts_4 seg_3 rfl rfl rfl rfl (by decide +kernel)
private def ts_5 : List (Nat × Nat) := [(318360, 4537571), (413832, 6015017)]
private def acc_5 : List (Nat × Nat) := acc_4 ++ ts_5
set_option maxHeartbeats 8000000 in
private def seg_5 : PLift (SegState 3145728 431501 acc_5) :=
  extendSeg 20 135555 ts_5 seg_4 rfl rfl rfl rfl (by decide +kernel)
private def ts_6 : List (Nat × Nat) := [(440249, 6428957), (517671, 7648931), (524224, 7752971), (527555, 7806257)]
private def acc_6 : List (Nat × Nat) := acc_5 ++ ts_6
set_option maxHeartbeats 8000000 in
private def seg_6 : PLift (SegState 4194304 564162 acc_6) :=
  extendSeg 20 132661 ts_6 seg_5 rfl rfl rfl rfl (by decide +kernel)
private def ts_7 : List (Nat × Nat) := [(595960, 8895839), (598094, 8929631), (690410, 10416347)]
private def acc_7 : List (Nat × Nat) := acc_6 ++ ts_7
set_option maxHeartbeats 8000000 in
private def seg_7 : PLift (SegState 5242880 694715 acc_7) :=
  extendSeg 20 130553 ts_7 seg_6 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_8 : PLift (SegState 6291456 823748 acc_7) :=
  extendSegEmpty 20 129033 seg_7 rfl rfl rfl (by decide +kernel)
private def ts_9 : List (Nat × Nat) := [(898363, 13806887), (928935, 14310557)]
private def acc_9 : List (Nat × Nat) := acc_7 ++ ts_9
set_option maxHeartbeats 8000000 in
private def seg_9 : PLift (SegState 7340032 951350 acc_9) :=
  extendSeg 20 127602 ts_9 seg_8 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_10 : PLift (SegState 8388608 1077870 acc_9) :=
  extendSegEmpty 20 126520 seg_9 rfl rfl rfl (by decide +kernel)
private def ts_11 : List (Nat × Nat) := [(1123470, 17534729), (1184422, 18554747), (1191474, 18671537)]
private def acc_11 : List (Nat × Nat) := acc_9 ++ ts_11
set_option maxHeartbeats 8000000 in
private def seg_11 : PLift (SegState 9437184 1203568 acc_11) :=
  extendSeg 20 125698 ts_11 seg_10 rfl rfl rfl rfl (by decide +kernel)
private def ts_12 : List (Nat × Nat) := [(1288737, 20305541)]
private def acc_12 : List (Nat × Nat) := acc_11 ++ ts_12
set_option maxHeartbeats 8000000 in
private def seg_12 : PLift (SegState 10485760 1328229 acc_12) :=
  extendSeg 20 124661 ts_12 seg_11 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_13 : PLift (SegState 11534336 1452312 acc_12) :=
  extendSegEmpty 20 124083 seg_12 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_14 : PLift (SegState 12582912 1575660 acc_12) :=
  extendSegEmpty 20 123348 seg_13 rfl rfl rfl (by decide +kernel)
private def ts_15 : List (Nat × Nat) := [(1616355, 25860797), (1644797, 26347247)]
private def acc_15 : List (Nat × Nat) := acc_12 ++ ts_15
set_option maxHeartbeats 8000000 in
private def seg_15 : PLift (SegState 13631488 1698415 acc_15) :=
  extendSeg 20 122755 ts_15 seg_14 rfl rfl rfl rfl (by decide +kernel)
private def ts_16 : List (Nat × Nat) := [(1728980, 27785969), (1762512, 28361147)]
private def acc_16 : List (Nat × Nat) := acc_15 ++ ts_16
set_option maxHeartbeats 8000000 in
private def seg_16 : PLift (SegState 14680064 1820644 acc_16) :=
  extendSeg 20 122229 ts_16 seg_15 rfl rfl rfl rfl (by decide +kernel)
private def ts_17 : List (Nat × Nat) := [(1887840, 30515897), (1893825, 30617891), (1905840, 30824681)]
private def acc_17 : List (Nat × Nat) := acc_16 ++ ts_17
set_option maxHeartbeats 8000000 in
private def seg_17 : PLift (SegState 15728640 1942383 acc_17) :=
  extendSeg 20 121739 ts_17 seg_16 rfl rfl rfl rfl (by decide +kernel)
private def ts_18 : List (Nat × Nat) := [(1973720, 31998557), (2009095, 32609327)]
private def acc_18 : List (Nat × Nat) := acc_17 ++ ts_18
set_option maxHeartbeats 8000000 in
private def seg_18 : PLift (SegState 16777216 2063688 acc_18) :=
  extendSeg 20 121305 ts_18 seg_17 rfl rfl rfl rfl (by decide +kernel)
private def ts_19 : List (Nat × Nat) := [(2170320, 35409089)]
private def acc_19 : List (Nat × Nat) := acc_18 ++ ts_19
set_option maxHeartbeats 8000000 in
private def seg_19 : PLift (SegState 17825792 2184254 acc_19) :=
  extendSeg 20 120566 ts_19 seg_18 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_20 : PLift (SegState 18874368 2304654 acc_19) :=
  extendSegEmpty 20 120400 seg_19 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_21 : PLift (SegState 19922944 2424906 acc_19) :=
  extendSegEmpty 20 120252 seg_20 rfl rfl rfl (by decide +kernel)
private def ts_22 : List (Nat × Nat) := [(2524962, 41601071)]
private def acc_22 : List (Nat × Nat) := acc_19 ++ ts_22
set_option maxHeartbeats 8000000 in
private def seg_22 : PLift (SegState 20971520 2544400 acc_22) :=
  extendSeg 20 119494 ts_22 seg_21 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_23 : PLift (SegState 22020096 2663654 acc_22) :=
  extendSegEmpty 20 119254 seg_22 rfl rfl rfl (by decide +kernel)
private def ts_24 : List (Nat × Nat) := [(2761542, 45761069)]
private def acc_24 : List (Nat × Nat) := acc_22 ++ ts_24
set_option maxHeartbeats 8000000 in
private def seg_24 : PLift (SegState 23068672 2782804 acc_24) :=
  extendSeg 20 119150 ts_24 seg_23 rfl rfl rfl rfl (by decide +kernel)
private def ts_25 : List (Nat × Nat) := [(2868155, 47645681)]
private def acc_25 : List (Nat × Nat) := acc_24 ++ ts_25
set_option maxHeartbeats 8000000 in
private def seg_25 : PLift (SegState 24117248 2901306 acc_25) :=
  extendSeg 20 118502 ts_25 seg_24 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_26 : PLift (SegState 25165824 3019814 acc_25) :=
  extendSegEmpty 20 118508 seg_25 rfl rfl rfl (by decide +kernel)
private def ts_27 : List (Nat × Nat) := [(3047172, 50816627)]
private def acc_27 : List (Nat × Nat) := acc_25 ++ ts_27
set_option maxHeartbeats 8000000 in
private def seg_27 : PLift (SegState 26214400 3137911 acc_27) :=
  extendSeg 20 118097 ts_27 seg_26 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_28 : PLift (SegState 27262976 3255601 acc_27) :=
  extendSegEmpty 20 117690 seg_27 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_29 : PLift (SegState 28311552 3373242 acc_27) :=
  extendSegEmpty 20 117641 seg_28 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_30 : PLift (SegState 29360128 3490653 acc_27) :=
  extendSegEmpty 20 117411 seg_29 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_31 : PLift (SegState 30408704 3607790 acc_27) :=
  extendSegEmpty 20 117137 seg_30 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_32 : PLift (SegState 31457280 3724577 acc_27) :=
  extendSegEmpty 20 116787 seg_31 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_33 : PLift (SegState 32505856 3841194 acc_27) :=
  extendSegEmpty 20 116617 seg_32 rfl rfl rfl (by decide +kernel)
private def ts_34 : List (Nat × Nat) := [(3865512, 65449247), (3930340, 66613289)]
private def acc_34 : List (Nat × Nat) := acc_27 ++ ts_34
set_option maxHeartbeats 8000000 in
private def seg_34 : PLift (SegState 33554432 3957808 acc_34) :=
  extendSeg 20 116614 ts_34 seg_33 rfl rfl rfl rfl (by decide +kernel)
private def ts_35 : List (Nat × Nat) := [(4037022, 68536547)]
private def acc_35 : List (Nat × Nat) := acc_34 ++ ts_35
set_option maxHeartbeats 8000000 in
private def seg_35 : PLift (SegState 34603008 4074042 acc_35) :=
  extendSeg 20 116234 ts_35 seg_34 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_36 : PLift (SegState 35651584 4190150 acc_35) :=
  extendSegEmpty 20 116108 seg_35 rfl rfl rfl (by decide +kernel)
private def ts_37 : List (Nat × Nat) := [(4252584, 72430157)]
private def acc_37 : List (Nat × Nat) := acc_35 ++ ts_37
set_option maxHeartbeats 8000000 in
private def seg_37 : PLift (SegState 36700160 4306138 acc_37) :=
  extendSeg 20 115988 ts_37 seg_36 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_38 : PLift (SegState 37748736 4421817 acc_37) :=
  extendSegEmpty 20 115679 seg_37 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_39 : PLift (SegState 38797312 4537275 acc_37) :=
  extendSegEmpty 20 115458 seg_38 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_40 : PLift (SegState 39845888 4652487 acc_37) :=
  extendSegEmpty 20 115212 seg_39 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_41 : PLift (SegState 40894464 4767803 acc_37) :=
  extendSegEmpty 20 115316 seg_40 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_42 : PLift (SegState 41943040 4882805 acc_37) :=
  extendSegEmpty 20 115002 seg_41 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_43 : PLift (SegState 42991616 4997563 acc_37) :=
  extendSegEmpty 20 114758 seg_42 rfl rfl rfl (by decide +kernel)
private def ts_44 : List (Nat × Nat) := [(5009004, 86192441)]
private def acc_44 : List (Nat × Nat) := acc_37 ++ ts_44
set_option maxHeartbeats 8000000 in
private def seg_44 : PLift (SegState 44040192 5112277 acc_44) :=
  extendSeg 20 114714 ts_44 seg_43 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_45 : PLift (SegState 45088768 5226735 acc_44) :=
  extendSegEmpty 20 114458 seg_44 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_46 : PLift (SegState 46137344 5341195 acc_44) :=
  extendSegEmpty 20 114460 seg_45 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_47 : PLift (SegState 47185920 5455378 acc_44) :=
  extendSegEmpty 20 114183 seg_46 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_48 : PLift (SegState 48234496 5569627 acc_44) :=
  extendSegEmpty 20 114249 seg_47 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_49 : PLift (SegState 49283072 5683751 acc_44) :=
  extendSegEmpty 20 114124 seg_48 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_50 : PLift (SegState 50331648 5797405 acc_44) :=
  extendSegEmpty 20 113654 seg_49 rfl rfl rfl (by decide +kernel)
private def ts_51 : List (Nat × Nat) := [(5851889, 101667029)]
private def acc_51 : List (Nat × Nat) := acc_44 ++ ts_51
set_option maxHeartbeats 8000000 in
private def seg_51 : PLift (SegState 51380224 5911349 acc_51) :=
  extendSeg 20 113944 ts_51 seg_50 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_52 : PLift (SegState 52428800 6025008 acc_51) :=
  extendSegEmpty 20 113659 seg_51 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_53 : PLift (SegState 53477376 6138358 acc_51) :=
  extendSegEmpty 20 113350 seg_52 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_54 : PLift (SegState 54525952 6251982 acc_51) :=
  extendSegEmpty 20 113624 seg_53 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_55 : PLift (SegState 55574528 6365236 acc_51) :=
  extendSegEmpty 20 113254 seg_54 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_56 : PLift (SegState 56623104 6478391 acc_51) :=
  extendSegEmpty 20 113155 seg_55 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_57 : PLift (SegState 57671680 6591146 acc_51) :=
  extendSegEmpty 20 112755 seg_56 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_58 : PLift (SegState 58720256 6704094 acc_51) :=
  extendSegEmpty 20 112948 seg_57 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_59 : PLift (SegState 59768832 6816748 acc_51) :=
  extendSegEmpty 20 112654 seg_58 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_60 : PLift (SegState 60817408 6929426 acc_51) :=
  extendSegEmpty 20 112678 seg_59 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_61 : PLift (SegState 61865984 7042022 acc_51) :=
  extendSegEmpty 20 112596 seg_60 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_62 : PLift (SegState 62914560 7154631 acc_51) :=
  extendSegEmpty 20 112609 seg_61 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_63 : PLift (SegState 63963136 7267007 acc_51) :=
  extendSegEmpty 20 112376 seg_62 rfl rfl rfl (by decide +kernel)
private def ts_64 : List (Nat × Nat) := [(7270366, 127987787), (7287872, 128315177)]
private def acc_64 : List (Nat × Nat) := acc_51 ++ ts_64
set_option maxHeartbeats 8000000 in
private def seg_64 : PLift (SegState 65011712 7379413 acc_64) :=
  extendSeg 20 112406 ts_64 seg_63 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_65 : PLift (SegState 66060288 7491581 acc_64) :=
  extendSegEmpty 20 112168 seg_64 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_66 : PLift (SegState 67108864 7603552 acc_64) :=
  extendSegEmpty 20 111971 seg_65 rfl rfl rfl (by decide +kernel)
private def ts_67 : List (Nat × Nat) := [(7611296, 134361629)]
private def acc_67 : List (Nat × Nat) := acc_64 ++ ts_67
set_option maxHeartbeats 8000000 in
private def seg_67 : PLift (SegState 68157440 7715484 acc_67) :=
  extendSeg 20 111932 ts_67 seg_66 rfl rfl rfl rfl (by decide +kernel)
private def ts_68 : List (Nat × Nat) := [(7809460, 138074411)]
private def acc_68 : List (Nat × Nat) := acc_67 ++ ts_68
set_option maxHeartbeats 8000000 in
private def seg_68 : PLift (SegState 69206016 7827415 acc_68) :=
  extendSeg 20 111931 ts_68 seg_67 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_69 : PLift (SegState 70254592 7939262 acc_68) :=
  extendSegEmpty 20 111847 seg_68 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_70 : PLift (SegState 71303168 8051032 acc_68) :=
  extendSegEmpty 20 111770 seg_69 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_71 : PLift (SegState 72351744 8162933 acc_68) :=
  extendSegEmpty 20 111901 seg_70 rfl rfl rfl (by decide +kernel)
private def ts_72 : List (Nat × Nat) := [(8205120, 145499897)]
private def acc_72 : List (Nat × Nat) := acc_68 ++ ts_72
set_option maxHeartbeats 8000000 in
private def seg_72 : PLift (SegState 73400320 8274427 acc_72) :=
  extendSeg 20 111494 ts_72 seg_71 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_73 : PLift (SegState 74448896 8385935 acc_72) :=
  extendSegEmpty 20 111508 seg_72 rfl rfl rfl (by decide +kernel)
private def ts_74 : List (Nat × Nat) := [(8437113, 149862551)]
private def acc_74 : List (Nat × Nat) := acc_72 ++ ts_74
set_option maxHeartbeats 8000000 in
private def seg_74 : PLift (SegState 75497472 8497120 acc_74) :=
  extendSeg 20 111185 ts_74 seg_73 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_75 : PLift (SegState 76546048 8608376 acc_74) :=
  extendSegEmpty 20 111256 seg_74 rfl rfl rfl (by decide +kernel)
private def ts_76 : List (Nat × Nat) := [(8620703, 153324671)]
private def acc_76 : List (Nat × Nat) := acc_74 ++ ts_76
set_option maxHeartbeats 8000000 in
private def seg_76 : PLift (SegState 77594624 8719623 acc_76) :=
  extendSeg 20 111247 ts_76 seg_75 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_77 : PLift (SegState 78643200 8830848 acc_76) :=
  extendSegEmpty 20 111225 seg_76 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_78 : PLift (SegState 79691776 8941799 acc_76) :=
  extendSegEmpty 20 110951 seg_77 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_79 : PLift (SegState 80740352 9052799 acc_76) :=
  extendSegEmpty 20 111000 seg_78 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_80 : PLift (SegState 81788928 9163830 acc_76) :=
  extendSegEmpty 20 111031 seg_79 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_81 : PLift (SegState 82837504 9274455 acc_76) :=
  extendSegEmpty 20 110625 seg_80 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_82 : PLift (SegState 83886080 9385399 acc_76) :=
  extendSegEmpty 20 110944 seg_81 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_83 : PLift (SegState 84934656 9496220 acc_76) :=
  extendSegEmpty 20 110821 seg_82 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_84 : PLift (SegState 85983232 9606942 acc_76) :=
  extendSegEmpty 20 110722 seg_83 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_85 : PLift (SegState 87031808 9717572 acc_76) :=
  extendSegEmpty 20 110630 seg_84 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_86 : PLift (SegState 88080384 9828028 acc_76) :=
  extendSegEmpty 20 110456 seg_85 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_87 : PLift (SegState 89128960 9938682 acc_76) :=
  extendSegEmpty 20 110654 seg_86 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_88 : PLift (SegState 90177536 10049036 acc_76) :=
  extendSegEmpty 20 110354 seg_87 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_89 : PLift (SegState 91226112 10158941 acc_76) :=
  extendSegEmpty 20 109905 seg_88 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_90 : PLift (SegState 92274688 10269210 acc_76) :=
  extendSegEmpty 20 110269 seg_89 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_91 : PLift (SegState 93323264 10379488 acc_76) :=
  extendSegEmpty 20 110278 seg_90 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_92 : PLift (SegState 94371840 10489479 acc_76) :=
  extendSegEmpty 20 109991 seg_91 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_93 : PLift (SegState 95420416 10599518 acc_76) :=
  extendSegEmpty 20 110039 seg_92 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_94 : PLift (SegState 96468992 10709274 acc_76) :=
  extendSegEmpty 20 109756 seg_93 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_95 : PLift (SegState 97517568 10819425 acc_76) :=
  extendSegEmpty 20 110151 seg_94 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_96 : PLift (SegState 98566144 10929000 acc_76) :=
  extendSegEmpty 20 109575 seg_95 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_97 : PLift (SegState 99614720 11038554 acc_76) :=
  extendSegEmpty 20 109554 seg_96 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_98 : PLift (SegState 100663296 11148379 acc_76) :=
  extendSegEmpty 20 109825 seg_97 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_99 : PLift (SegState 101711872 11258054 acc_76) :=
  extendSegEmpty 20 109675 seg_98 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_100 : PLift (SegState 102760448 11367651 acc_76) :=
  extendSegEmpty 20 109597 seg_99 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_101 : PLift (SegState 103809024 11477237 acc_76) :=
  extendSegEmpty 20 109586 seg_100 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_102 : PLift (SegState 104857600 11586757 acc_76) :=
  extendSegEmpty 20 109520 seg_101 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_103 : PLift (SegState 105906176 11696101 acc_76) :=
  extendSegEmpty 20 109344 seg_102 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_104 : PLift (SegState 106954752 11805271 acc_76) :=
  extendSegEmpty 20 109170 seg_103 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_105 : PLift (SegState 108003328 11914733 acc_76) :=
  extendSegEmpty 20 109462 seg_104 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_106 : PLift (SegState 109051904 12023889 acc_76) :=
  extendSegEmpty 20 109156 seg_105 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_107 : PLift (SegState 110100480 12132998 acc_76) :=
  extendSegEmpty 20 109109 seg_106 rfl rfl rfl (by decide +kernel)
private def ts_108 : List (Nat × Nat) := [(12177525, 221057231)]
private def acc_108 : List (Nat × Nat) := acc_76 ++ ts_108
set_option maxHeartbeats 8000000 in
private def seg_108 : PLift (SegState 111149056 12242190 acc_108) :=
  extendSeg 20 109192 ts_108 seg_107 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_109 : PLift (SegState 112197632 12351493 acc_108) :=
  extendSegEmpty 20 109303 seg_108 rfl rfl rfl (by decide +kernel)
private def ts_110 : List (Nat × Nat) := [(12363148, 224620271)]
private def acc_110 : List (Nat × Nat) := acc_108 ++ ts_110
set_option maxHeartbeats 8000000 in
private def seg_110 : PLift (SegState 113246208 12460376 acc_110) :=
  extendSeg 20 108883 ts_110 seg_109 rfl rfl rfl rfl (by decide +kernel)
private def ts_111 : List (Nat × Nat) := [(12528435, 227803907)]
private def acc_111 : List (Nat × Nat) := acc_110 ++ ts_111
set_option maxHeartbeats 8000000 in
private def seg_111 : PLift (SegState 114294784 12569230 acc_111) :=
  extendSeg 20 108854 ts_111 seg_110 rfl rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_112 : PLift (SegState 115343360 12678305 acc_111) :=
  extendSegEmpty 20 109075 seg_111 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_113 : PLift (SegState 116391936 12787163 acc_111) :=
  extendSegEmpty 20 108858 seg_112 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_114 : PLift (SegState 117440512 12895854 acc_111) :=
  extendSegEmpty 20 108691 seg_113 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_115 : PLift (SegState 118489088 13004780 acc_111) :=
  extendSegEmpty 20 108926 seg_114 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_116 : PLift (SegState 119537664 13113650 acc_111) :=
  extendSegEmpty 20 108870 seg_115 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_117 : PLift (SegState 120586240 13222500 acc_111) :=
  extendSegEmpty 20 108850 seg_116 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_118 : PLift (SegState 121634816 13330916 acc_111) :=
  extendSegEmpty 20 108416 seg_117 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_119 : PLift (SegState 122683392 13439682 acc_111) :=
  extendSegEmpty 20 108766 seg_118 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_120 : PLift (SegState 123731968 13548080 acc_111) :=
  extendSegEmpty 20 108398 seg_119 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_121 : PLift (SegState 124780544 13656644 acc_111) :=
  extendSegEmpty 20 108564 seg_120 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_122 : PLift (SegState 125829120 13765172 acc_111) :=
  extendSegEmpty 20 108528 seg_121 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_123 : PLift (SegState 126877696 13873370 acc_111) :=
  extendSegEmpty 20 108198 seg_122 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_124 : PLift (SegState 127926272 13981906 acc_111) :=
  extendSegEmpty 20 108536 seg_123 rfl rfl rfl (by decide +kernel)
set_option maxHeartbeats 8000000 in
private def seg_125 : PLift (SegState 128974848 14090101 acc_111) :=
  extendSegEmpty 20 108195 seg_124 rfl rfl rfl (by decide +kernel)
private def ts_126 : List (Nat × Nat) := [(14127728, 258678281)]
private def acc_126 : List (Nat × Nat) := acc_111 ++ ts_126
set_option maxHeartbeats 8000000 in
private def seg_126 : PLift (SegState 130023424 14198320 acc_126) :=
  extendSeg 20 108219 ts_126 seg_125 rfl rfl rfl rfl (by decide +kernel)

def allTargets : List (Nat × Nat) := acc_126

theorem allTargets_ok : ∀ t ∈ allTargets, prime t.1 = t.2 :=
  seg_126.down.2

/-! ## Section 8: Witness table for `1 ≤ n ≤ 86` and final theorem -/

def witnesses : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [
  (1, 6, 2, 3, 13, 3, 5),
  (2, 4, 1, 2, 19, 3, 7),
  (3, 10, 1, 3, 113, 5, 23),
  (4, 8, 1, 2, 131, 7, 19),
  (5, 451, 4, 12, 19949, 71, 281),
  (6, 426, 2, 19, 22901, 37, 619),
  (7, 622, 4, 11, 41621, 107, 389),
  (8, 175, 3, 4, 11657, 89, 131),
  (9, 1424, 1, 87, 137699, 23, 5987),
  (10, 500, 4, 6, 48611, 173, 281),
  (11, 33, 1, 2, 2447, 31, 79),
  (12, 703, 1, 29, 86837, 37, 2347),
  (13, 1761, 4, 14, 260747, 239, 1091),
  (14, 4428, 2, 66, 773501, 107, 7229),
  (15, 1563, 1, 50, 267569, 47, 5693),
  (16, 959, 2, 13, 168071, 131, 1283),
  (17, 8147, 3, 59, 1849319, 233, 7937),
  (18, 7055, 2, 75, 1683497, 151, 11149),
  (19, 5948, 10, 11, 1483637, 1151, 1289),
  (20, 250, 2, 3, 48611, 173, 281),
  (21, 7517, 1, 151, 2129627, 73, 29173),
  (22, 12706, 1, 233, 3944231, 79, 49927),
  (23, 8405, 5, 25, 2650829, 631, 4201),
  (24, 2948, 2, 23, 892667, 223, 4003),
  (25, 2610, 2, 20, 817757, 229, 3571),
  (26, 1949, 4, 7, 620777, 569, 1091),
  (27, 10424, 4, 32, 3973691, 593, 6701),
  (28, 2214, 1, 33, 773501, 107, 7229),
  (29, 6722, 2, 42, 2675039, 271, 9871),
  (30, 1963, 1, 28, 731447, 113, 6473),
  (31, 3335, 3, 13, 1347527, 487, 2767),
  (32, 16382, 1, 187, 7752971, 131, 59183),
  (33, 15687, 5, 30, 7648931, 977, 7829),
  (34, 17591, 7, 23, 8929631, 1493, 5981),
  (35, 15073, 1, 153, 7806257, 149, 52391),
  (36, 7818, 3, 24, 3973691, 593, 6701),
  (37, 32202, 1, 303, 18671537, 157, 118927),
  (38, 31169, 11, 22, 18554747, 2887, 6427),
  (39, 2248, 3, 7, 1127177, 643, 1753),
  (40, 14899, 3, 40, 8895839, 659, 13499),
  (41, 69955, 1, 569, 47645681, 179, 266177),
  (42, 7580, 3, 20, 4537571, 701, 6473),
  (43, 2393, 1, 21, 1340627, 191, 7019),
  (44, 39295, 3, 90, 27785969, 743, 37397),
  (45, 42352, 14, 19, 30824681, 4657, 6619),
  (46, 5884, 6, 7, 3810269, 1783, 2137),
  (47, 9367, 1, 70, 6428957, 211, 30469),
  (48, 3630, 1, 27, 2369819, 223, 10627),
  (49, 14090, 1, 97, 10416347, 227, 45887),
  (50, 1305, 1, 10, 817757, 229, 3571),
  (51, 83384, 11, 40, 72430157, 4073, 17783),
  (52, 4657, 2, 15, 3379289, 569, 5939),
  (53, 110413, 13, 42, 101667029, 5171, 19661),
  (54, 5212, 2, 16, 3973691, 593, 6701),
  (55, 36529, 3, 65, 32609327, 977, 33377),
  (56, 135916, 2, 349, 134361629, 613, 219187),
  (57, 33225, 3, 57, 30617891, 1019, 30047),
  (58, 3361, 1, 21, 2675039, 271, 9871),
  (59, 21843, 6, 18, 20305541, 2383, 8521),
  (60, 36172, 1, 197, 35409089, 281, 126011),
  (61, 141323, 5, 123, 153324671, 2011, 76243),
  (62, 44541, 11, 18, 45761069, 5101, 8971),
  (63, 14745, 5, 14, 14310557, 2087, 6857),
  (64, 113873, 1, 544, 128315177, 311, 412589),
  (65, 24867, 4, 28, 25860797, 1657, 15607),
  (66, 61167, 2, 135, 68536547, 743, 92243),
  (67, 37686, 1, 176, 41601071, 331, 125683),
  (68, 181811, 1, 795, 224620271, 337, 666529),
  (69, 122277, 12, 38, 149862551, 6359, 23567),
  (70, 28196, 4, 29, 31998557, 1811, 17669),
  (71, 12653, 1, 58, 13806887, 353, 39113),
  (72, 113960, 2, 222, 145499897, 827, 175937),
  (73, 24144, 3, 32, 28361147, 1367, 20747),
  (74, 41178, 8, 19, 50816627, 4337, 11717),
  (75, 162367, 6, 92, 221057231, 3181, 69493),
  (76, 51715, 2, 98, 66613289, 881, 75611),
  (77, 21361, 3, 27, 26347247, 1453, 18133),
  (78, 64218, 2, 117, 86192441, 911, 94613),
  (79, 178832, 1, 664, 258678281, 401, 645083),
  (80, 23598, 1, 92, 30515897, 409, 74611),
  (81, 13870, 1, 54, 17534729, 419, 41849),
  (82, 88663, 1, 321, 127987787, 421, 304009),
  (83, 150945, 3, 161, 227803907, 1579, 144271),
  (84, 46018, 1, 166, 65449247, 433, 151153),
  (85, 91876, 3, 98, 138074411, 1613, 85601),
  (86, 4812, 3, 6, 6015017, 1627, 3697)
]

def checkWitnessRow (w : Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (n, k, i, j, Pk, Pi, Pj) := w
  (1 ≤ k) && (0 < i) && (i < j) && (Pk + 2 == Pi * Pj) &&
  ((k * n, Pk) ∈ allTargets) && ((i * n, Pi) ∈ allTargets) && ((j * n, Pj) ∈ allTargets)

lemma witnesses_ok : (List.range 86).all (fun r =>
    match witnesses[r]? with
    | none => false
    | some w => (w.1 == r + 1) && checkWitnessRow w) = true := by
  decide +kernel

end OMA.Proof_oeis_a257926_R1_H1

theorem OMA.solution : OMA.R_oeis_a257926_R1.H1 := by
  intro n hn1 hn86
  have hr : n - 1 ∈ List.range 86 := List.mem_range.mpr (by omega)
  have hrow := List.all_eq_true.mp OMA.Proof_oeis_a257926_R1_H1.witnesses_ok (n - 1) hr
  cases hw : OMA.Proof_oeis_a257926_R1_H1.witnesses[n - 1]? with
  | none => rw [hw] at hrow; exact Bool.noConfusion hrow
  | some w =>
    rcases w with ⟨n', k, i, j, Pk, Pi, Pj⟩
    rw [hw] at hrow
    simp only [OMA.Proof_oeis_a257926_R1_H1.checkWitnessRow, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hrow
    obtain ⟨hn', ⟨⟨⟨⟨⟨⟨hk1, hi0⟩, hij⟩, heq⟩, hPk⟩, hPi⟩, hPj⟩⟩ := hrow
    have hnn : n' = n := by omega
    subst hnn
    refine ⟨k, i, j, hk1, hi0, hij, ?_⟩
    rw [OMA.Proof_oeis_a257926_R1_H1.allTargets_ok _ hPk,
        OMA.Proof_oeis_a257926_R1_H1.allTargets_ok _ hPi,
        OMA.Proof_oeis_a257926_R1_H1.allTargets_ok _ hPj]
    exact heq
