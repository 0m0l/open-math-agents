import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H2.R1.H2.
-- The arithmetic witnesses in this file are checked by the Lean kernel.


noncomputable section

section DigitsMod

/-!
Little-endian base 65,536 (16-bit lane) and base 16 (4-bit lane) arithmetic,
plus a verified `O(log N)` bit-spreading routine `expand4to16` that converts
`60,060` 4-bit lanes into `60,060` 16-bit lanes in 32 GMP bitwise operations.

Base-65,536 core adapted from Codex Astra's `Thin/Digits.lean`.
-/

namespace FareyThinV2

def size : ℕ := 60060

def lowmask16 (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 16 n)) 1
def lowmask4 (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 n)) 1
def ones16 : ℕ := Nat.div (lowmask16 size) 65535
def high16 : ℕ := Nat.mul ones16 32768
def trim16 (x : ℕ) : ℕ := Nat.land x (lowmask16 size)
def pushL (x n : ℕ) : ℕ := trim16 (Nat.shiftLeft x (Nat.mul 16 n))
def pushR (x n : ℕ) : ℕ := Nat.shiftRight x (Nat.mul 16 n)

def higher16 (x y : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.add high16 x) y) high16) high16

def pos16 (a b : ℕ) : ℕ :=
  let z := Nat.sub (Nat.add high16 a) b
  let f := Nat.land z high16
  Nat.land z (Nat.sub f (Nat.shiftRight f 15))

def scanFwd (p v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (pos16 p v, pos16 v p)
  | k + 1 =>
    let z := scanFwd p v k
    let x := pushL z.1 (Nat.shiftLeft 1 k)
    let y := pushL z.2 (Nat.shiftLeft 1 k)
    (Nat.add z.1 (pos16 x z.2), Nat.add y (pos16 z.2 x))

def scanBwd (p v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (pos16 p v, pos16 v p)
  | k + 1 =>
    let z := scanBwd p v k
    let x := pushR z.1 (Nat.shiftLeft 1 k)
    let y := pushR z.2 (Nat.shiftLeft 1 k)
    (Nat.add z.1 (pos16 x z.2), Nat.add y (pos16 z.2 x))

/-! ## Section 1: 16-bit lane lemmas -/

def cell (x i : ℕ) : ℕ := x / 65536 ^ i % 65536

lemma cell_bound (x i : ℕ) : cell x i < 65536 := Nat.mod_lt _ (by decide)

lemma cell_atZero (x : ℕ) : cell x 0 = x % 65536 := by simp [cell]

lemma cell_next (x i : ℕ) : cell x (i + 1) = cell (x / 65536) i := by
  rw [cell, cell, Nat.div_div_eq_div_mul, pow_succ']

lemma cell_add {x y i : ℕ} (h : ∀ j ≤ i, cell x j + cell y j < 65536) :
    cell (x + y) i = cell x i + cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (le_refl _)
    simp only [cell_atZero] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell_atZero] at h0
    rw [cell_next, cell_next, cell_next, show (x + y) / 65536 = x / 65536 + y / 65536 by omega]
    exact ih fun j hj => by
      simpa only [← cell_next] using
        (show cell (x / 65536) j + cell (y / 65536) j < 65536 by
          rw [← cell_next, ← cell_next]; exact h _ (Nat.succ_le_succ hj))

lemma cell_sub {x y i : ℕ} (hle : y ≤ x) (h : ∀ j ≤ i, cell y j ≤ cell x j) :
    cell (x - y) i = cell x i - cell y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 (le_refl _)
    simp only [cell_atZero] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell_atZero] at h0
    rw [cell_next, cell_next, cell_next, show (x - y) / 65536 = x / 65536 - y / 65536 by omega]
    apply ih (by omega)
    intro j hj
    rw [← cell_next, ← cell_next]
    exact h _ (Nat.succ_le_succ hj)

lemma cell_shift (x k i : ℕ) :
    cell (Nat.shiftRight x (Nat.mul 16 k)) i = cell x (k + i) := by
  change cell (x >>> (16 * k)) i = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, cell, cell, Nat.div_div_eq_div_mul, pow_add]
  rfl

lemma cell_bits (x i : ℕ) : cell x i = (x >>> (16 * i)) % (2 ^ 16) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

lemma cell_land (x y i : ℕ) :
    cell (Nat.land x y) i = cell x i &&& cell y i := by
  change cell (x &&& y) i = _
  rw [cell_bits, cell_bits, cell_bits, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma cell_half (x i : ℕ) :
    cell (Nat.shiftRight x 1) i &&& 32767 = cell x i / 2 := by
  change cell (x >>> 1) i &&& (2 ^ 15 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, cell, cell,
    Nat.div_div_eq_div_mul, mul_comm (2 ^ 1), ← Nat.div_div_eq_div_mul]
  norm_num
  omega

lemma cell_lo {i k : ℕ} (hi : i < k) (x y : ℕ) :
    cell (x + 65536 ^ k * y) i = cell x i := by
  induction i generalizing x k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cell_atZero, cell_atZero, pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cell_next, cell_next, pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      exact ih (by omega) _

lemma cell_hi {x k : ℕ} (hx : x < 65536 ^ k) (y i : ℕ) :
    cell (x + 65536 ^ k * y) (k + i) = cell y i := by
  rw [cell, cell, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, zero_add]

lemma lowmask16_eq (n : ℕ) : lowmask16 n = 65536 ^ n - 1 := by
  change (1 : ℕ) <<< (16 * n) - 1 = _
  rw [Nat.shiftLeft_eq, pow_mul, one_mul]
  rfl

lemma mask16_cell {n i : ℕ} (hi : i < n) :
    cell (lowmask16 n) i = 65535 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hh : lowmask16 (n + 1) = 65535 + 65536 * lowmask16 n := by
      rw [lowmask16_eq, lowmask16_eq, pow_succ']
      have := Nat.one_le_pow n 65536 (by decide)
      omega
    rw [hh]
    cases i with
    | zero => rw [cell_atZero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell_next, Nat.add_mul_div_left _ _ (by decide),
        show 65535 / 65536 = (0 : ℕ) by decide, zero_add]
      exact ih (by omega)

lemma trim16_eq {i : ℕ} (hi : i < size) (x : ℕ) : cell (trim16 x) i = cell x i := by
  rw [trim16, cell_land, mask16_cell hi]
  change cell x i &&& (2 ^ 16 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (cell_bound x i)]

def copies16 (x k n : ℕ) : ℕ := x * (lowmask16 (n * k) / lowmask16 k)

lemma rep16_step {k : ℕ} (hk : 0 < k) (x n : ℕ) :
    copies16 x k (n + 1) = x + 65536 ^ k * copies16 x k n := by
  have hp : 1 < (65536 : ℕ) ^ k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ']
    have := Nat.one_le_pow l 65536 (by decide)
    omega
  have hy : 0 < lowmask16 k := by rw [lowmask16_eq]; omega
  have hm : ∀ j, lowmask16 (j * k) = lowmask16 k * (lowmask16 (j * k) / lowmask16 k) := by
    intro j
    have hd : lowmask16 k ∣ lowmask16 (j * k) := by
      rw [lowmask16_eq, lowmask16_eq, mul_comm, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    exact (Nat.mul_div_cancel' hd).symm
  have hx : lowmask16 ((n + 1) * k) = lowmask16 k + 65536 ^ k * lowmask16 (n * k) := by
    rw [lowmask16_eq, lowmask16_eq, lowmask16_eq, add_mul, one_mul, add_comm, pow_add]
    have := Nat.one_le_pow (n * k) 65536 (by decide)
    rw [Nat.mul_sub_one]
    have he := Nat.mul_le_mul_left ((65536 : ℕ) ^ k) this
    rw [mul_one] at he
    omega
  rw [copies16, copies16, hx]
  conv_lhs => rw [hm n]
  rw [show ∀ z, lowmask16 k + 65536 ^ k * (lowmask16 k * z) =
      lowmask16 k * (1 + 65536 ^ k * z) from fun z => by ring,
      Nat.mul_div_cancel_left _ hy]
  ring

lemma rep16_cell {k x n i : ℕ} (hk : 0 < k) (hx : x < 65536 ^ k) (hi : i < n * k) :
    cell (copies16 x k n) i = cell x (i % k) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep16_step hk]
    by_cases h : i < k
    · rw [cell_lo h, Nat.mod_eq_of_lt h]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    subst i
    rw [cell_hi hx, Nat.add_mod_left]
    rw [Nat.succ_mul] at hi
    exact ih (by omega)

lemma flat16_cell {i x : ℕ} (hi : i < size) (hx : x < 65536) :
    cell (Nat.mul x ones16) i = x := by
  change cell (x * (lowmask16 size / 65535)) i = x
  have h := rep16_cell (x := x) (k := 1) (n := size) (i := i) (by decide)
    (by simpa) (by simpa using hi)
  rw [copies16, mul_one, Nat.mod_one, cell_atZero, Nat.mod_eq_of_lt hx] at h
  exact h

lemma high16_ok {x y : ℕ} (hx : ∀ i < size, cell x i < 32768)
    (hy : ∀ i < size, cell y i < 32768) (hc : higher16 x y = true)
    {i : ℕ} (hi : i < size) : cell y i ≤ cell x i := by
  have hh (j : ℕ) (hj : j < size) : cell high16 j = 32768 :=
    flat16_cell (x := 32768) hj (by decide)
  have he (j : ℕ) (hj : j < size) : cell (high16 + x) j = 32768 + cell x j := by
    rw [cell_add, hh j hj]
    intro k hk
    have hu := hk.trans_lt hj
    rw [hh k hu]
    have := hx k hu
    omega
  have hm : Nat.land (high16 + x - y) high16 = high16 := Nat.beq_eq.mp hc
  have hu : 32768 ≤ cell (high16 + x - y) i := by
    have := congrArg (fun z => cell z i) hm
    change cell (Nat.land (high16 + x - y) high16) i = cell high16 i at this
    rw [cell_land, hh i hi] at this
    exact this.ge.trans Nat.and_le_left
  have hl : y ≤ high16 + x := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h.le] at hu
    simp [cell] at hu
  rw [cell_sub hl, he i hi] at hu
  · omega
  intro j hj
  have hu := hj.trans_lt hi
  rw [he j hu]
  have := hy j hu
  omega

/-- Shift lanes left by 1 and insert `c0` in lane 0 (with `c0 < 65536`). -/
def prevWith (c0 x : ℕ) : ℕ := Nat.add c0 (pushL x 1)

lemma prevWith_cell {c0 i : ℕ} (hc0 : c0 < 65536) (hi : i < size) (x : ℕ) :
    cell (prevWith c0 x) i = if i = 0 then c0 else cell x (i - 1) := by
  have hm : ∀ j ≤ i, cell c0 j + cell (pushL x 1) j < 65536 := by
    intro j hj
    rw [pushL, trim16_eq (hj.trans_lt hi)]
    change cell c0 j + cell (x <<< 16) j < 65536
    rw [Nat.shiftLeft_eq, mul_comm x]
    cases j with
    | zero => rw [cell_atZero, cell_atZero, Nat.mul_mod_right, Nat.mod_eq_of_lt hc0]; omega
    | succ j =>
      rw [cell_next, cell_next, Nat.div_eq_of_lt hc0]
      have : cell 0 j = 0 := by simp [cell]
      rw [this, zero_add]
      exact cell_bound _ _
  change cell (c0 + pushL x 1) i = _
  rw [cell_add hm, pushL, trim16_eq hi]
  change cell c0 i + cell (x <<< 16) i = _
  rw [Nat.shiftLeft_eq, mul_comm x]
  cases i with
  | zero => rw [cell_atZero, cell_atZero, Nat.mul_mod_right, Nat.mod_eq_of_lt hc0, if_pos rfl]; omega
  | succ i =>
    rw [cell_next, cell_next, Nat.div_eq_of_lt hc0,
      show cell 0 i = 0 by simp [cell],
      show (2 ^ 16 * x) / 65536 = x from Nat.mul_div_cancel_left _ (by decide : 0 < (65536 : ℕ)),
      zero_add, if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one]

/-- Last lane of a 60,060-lane 16-bit integer (avoids exponentiation warning). -/
def lastCell (x : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 16 (Nat.sub size 1))) 65535

lemma lastCell_eq (x : ℕ) : lastCell x = cell x (size - 1) := by
  unfold lastCell
  change (x >>> (16 * (size - 1))) &&& (2 ^ 16 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, cell_bits]

/-- Exact lane-wise scaling by `c` when every lane is small. -/
lemma cell_mul_const {c x i : ℕ} (h : ∀ j ≤ i, c * cell x j < 65536) :
    cell (c * x) i = c * cell x i := by
  induction i generalizing x with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [cell_atZero] at h0 ⊢
    have hx := Nat.div_add_mod x 65536
    have hcx : c * x = 65536 * (c * (x / 65536)) + c * (x % 65536) := by
      calc c * x = c * (65536 * (x / 65536) + x % 65536) := by rw [hx]
        _ = 65536 * (c * (x / 65536)) + c * (x % 65536) := by ring
    rw [hcx, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell_atZero] at h0
    have hdiv : (c * x) / 65536 = c * (x / 65536) := by
      have hx := Nat.div_add_mod x 65536
      have hcx : c * x = 65536 * (c * (x / 65536)) + c * (x % 65536) := by
        calc c * x = c * (65536 * (x / 65536) + x % 65536) := by rw [hx]
          _ = 65536 * (c * (x / 65536)) + c * (x % 65536) := by ring
      rw [hcx, Nat.mul_add_div (by decide : 0 < 65536), Nat.div_eq_of_lt h0, add_zero]
    rw [cell_next, cell_next, hdiv]
    exact ih fun j hj => by
      have := h (j + 1) (Nat.succ_le_succ hj)
      rwa [cell_next] at this

/-! ## Section 2: 4-bit lane arithmetic and verified `expand4to16` -/

def cell4 (x i : ℕ) : ℕ := x / 16 ^ i % 16

lemma cell4_bound (x i : ℕ) : cell4 x i < 16 := Nat.mod_lt _ (by decide)
lemma cell4_atZero (x : ℕ) : cell4 x 0 = x % 16 := by simp [cell4]
lemma cell4_next (x i : ℕ) : cell4 x (i + 1) = cell4 (x / 16) i := by
  rw [cell4, cell4, Nat.div_div_eq_div_mul, pow_succ']

lemma cell4_add {x y i : ℕ} (h : ∀ j ≤ i, cell4 x j + cell4 y j < 16) :
    cell4 (x + y) i = cell4 x i + cell4 y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [cell4_atZero] at h0 ⊢
    omega
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [cell4_atZero] at h0
    rw [cell4_next, cell4_next, cell4_next, show (x + y) / 16 = x / 16 + y / 16 by omega]
    exact ih fun j hj => by
      have := h (j + 1) (Nat.succ_le_succ hj)
      rwa [cell4_next, cell4_next] at this

lemma cell4_shift (x k i : ℕ) :
    cell4 (Nat.shiftRight x (Nat.mul 4 k)) i = cell4 x (k + i) := by
  change cell4 (x >>> (4 * k)) i = _
  rw [Nat.shiftRight_eq_div_pow, pow_mul, cell4, cell4, Nat.div_div_eq_div_mul, pow_add]
  rfl

lemma cell4_bits (x i : ℕ) : cell4 x i = (x >>> (4 * i)) % (2 ^ 4) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

lemma cell4_land (x y i : ℕ) : cell4 (Nat.land x y) i = cell4 x i &&& cell4 y i := by
  change cell4 (x &&& y) i = _
  rw [cell4_bits, cell4_bits, cell4_bits, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

lemma lowmask4_eq (n : ℕ) : lowmask4 n = 16 ^ n - 1 := by
  change (1 : ℕ) <<< (4 * n) - 1 = _
  rw [Nat.shiftLeft_eq, pow_mul, one_mul]
  rfl

lemma mask4_cell {n i : ℕ} (hi : i < n) : cell4 (lowmask4 n) i = 15 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hh : lowmask4 (n + 1) = 15 + 16 * lowmask4 n := by
      rw [lowmask4_eq, lowmask4_eq, pow_succ']
      have := Nat.one_le_pow n 16 (by decide)
      omega
    rw [hh]
    cases i with
    | zero => rw [cell4_atZero, Nat.add_mul_mod_self_left]
    | succ i =>
      rw [cell4_next, Nat.add_mul_div_left _ _ (by decide),
        show 15 / 16 = (0 : ℕ) by decide, zero_add]
      exact ih (by omega)

lemma cell4_lo {i k : ℕ} (hi : i < k) (x y : ℕ) :
    cell4 (x + 16 ^ k * y) i = cell4 x i := by
  induction i generalizing x k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [cell4_atZero, cell4_atZero, pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cell4_next, cell4_next, pow_succ', mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
      exact ih (by omega) _

lemma cell4_hi {x k : ℕ} (hx : x < 16 ^ k) (y i : ℕ) :
    cell4 (x + 16 ^ k * y) (k + i) = cell4 y i := by
  rw [cell4, cell4, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hx), Nat.div_eq_of_lt hx, zero_add]

/-- Sparse geometric sum of `1`s spaced `p` 4-bit lanes apart: exact equality with `lowmask4 (cnt * p) / lowmask4 p`. -/
def sparse4Aux (p : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => sparse4Aux p k (Nat.add (Nat.shiftLeft acc (Nat.mul 4 p)) 1)

def copies4 (p n : ℕ) : ℕ := lowmask4 (n * p) / lowmask4 p

lemma rep4_step {p : ℕ} (hp : 0 < p) (n : ℕ) :
    copies4 p (n + 1) = 1 + 16 ^ p * copies4 p n := by
  have hp1 : 1 < (16 : ℕ) ^ p := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ']
    have := Nat.one_le_pow l 16 (by decide)
    omega
  have hy : 0 < lowmask4 p := by rw [lowmask4_eq]; omega
  have hm : ∀ j, lowmask4 (j * p) = lowmask4 p * (lowmask4 (j * p) / lowmask4 p) := by
    intro j
    have hd : lowmask4 p ∣ lowmask4 (j * p) := by
      rw [lowmask4_eq, lowmask4_eq, mul_comm, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one _ _
    exact (Nat.mul_div_cancel' hd).symm
  have hx : lowmask4 ((n + 1) * p) = lowmask4 p + 16 ^ p * lowmask4 (n * p) := by
    rw [lowmask4_eq, lowmask4_eq, lowmask4_eq, add_mul, one_mul, add_comm, pow_add]
    have := Nat.one_le_pow (n * p) 16 (by decide)
    rw [Nat.mul_sub_one]
    have he := Nat.mul_le_mul_left ((16 : ℕ) ^ p) this
    rw [mul_one] at he
    omega
  rw [copies4, copies4, hx]
  conv_lhs => rw [hm n]
  rw [show ∀ z, lowmask4 p + 16 ^ p * (lowmask4 p * z) =
      lowmask4 p * (1 + 16 ^ p * z) from fun z => by ring,
      Nat.mul_div_cancel_left _ hy]

lemma sparse4Aux_eq {p : ℕ} (hp : 0 < p) (k acc : ℕ) :
    sparse4Aux p k acc = acc * 16 ^ (k * p) + copies4 p k := by
  induction k generalizing acc with
  | zero => simp [sparse4Aux, copies4, lowmask4_eq]
  | succ k ih =>
    rw [sparse4Aux, ih]
    change (acc <<< (4 * p) + 1) * 16 ^ (k * p) + copies4 p k = _
    rw [Nat.shiftLeft_eq, pow_mul, show (2 : ℕ) ^ 4 = 16 by decide]
    have hstep : copies4 p (k + 1) = 16 ^ (k * p) + copies4 p k := by
      clear ih acc
      induction k with
      | zero =>
        simp only [zero_mul, pow_zero, copies4, lowmask4_eq, zero_add, one_mul, Nat.sub_self,
          Nat.zero_div, add_zero]
        have h16 : 1 < 16 ^ p := by
          have : 16 ^ 1 ≤ 16 ^ p := Nat.pow_le_pow_right (by decide) hp
          omega
        exact Nat.div_self (by omega)
      | succ m ihm =>
        conv_lhs => rw [rep4_step hp (m + 1), ihm]
        rw [mul_add, ← pow_add, show p + m * p = (m + 1) * p by ring, add_left_comm,
          ← rep4_step hp m]
    rw [hstep, show (k + 1) * p = p + k * p by ring, pow_add]
    ring

lemma rep4_cell {p n i : ℕ} (hp : 0 < p) (hi : i < n * p) :
    cell4 (copies4 p n) i = if i % p = 0 then 1 else 0 := by
  have h1 : (1 : ℕ) < 16 ^ p := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ']
    have := Nat.one_le_pow l 16 (by decide)
    omega
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [rep4_step hp]
    by_cases h : i < p
    · rw [cell4_lo h, Nat.mod_eq_of_lt h]
      cases i with
      | zero => simp [cell4]
      | succ j =>
        rw [if_neg (Nat.succ_ne_zero _), cell4_next, show (1 : ℕ) / 16 = 0 by decide]
        simp [cell4]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    subst i
    rw [cell4_hi h1, Nat.add_mod_left]
    rw [Nat.succ_mul] at hi
    exact ih (by omega)

/-! ## Section 3: Verified `O(log N)` bit-spreading `spread2x` (`4-bit → 8-bit → 16-bit`) -/

/-- Periodic mask with `B` ones followed by `3*B` zeros, covering `2^(k+2) * B` bits = `Nbits`. -/
def stripeMask (B stride count : ℕ) : ℕ :=
  let block := Nat.sub (Nat.shiftLeft 1 B) 1
  let step := Nat.sub (Nat.shiftLeft 1 stride) 1
  let total := Nat.sub (Nat.shiftLeft 1 (Nat.mul count stride)) 1
  Nat.mul block (Nat.div total step)

/-- One top-down spreading stage: moves odd `B`-bit chunks left by `B` bits (stride `4*B → 2*B`). -/
def spreadStep (W k x : ℕ) : ℕ :=
  let B := Nat.shiftLeft W k
  let stride := Nat.shiftLeft B 2
  let count := Nat.shiftRight 65536 (Nat.add k 1)
  let mLo := stripeMask B stride count
  let mHi := Nat.shiftLeft mLo B
  Nat.lor (Nat.land x mLo) (Nat.shiftLeft (Nat.land x mHi) B)

def spread2xAux (W : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => spread2xAux W k (spreadStep W k x)

/-- Double lane width from `W` bits to `2*W` bits across all `65,536` lanes (16 stages). -/
def spread2x (W x : ℕ) : ℕ := spread2xAux W 16 x

/-- Convert `60,060` 4-bit lanes (with zeros above lane 60,059) into `60,060` 16-bit lanes. -/
def expand4to16 (x : ℕ) : ℕ := spread2x 8 (spread2x 4 x)

private lemma testBit_pow2_sub_one (n j : ℕ) :
    (2 ^ n - 1).testBit j = decide (j < n) := by
  rw [Nat.testBit_two_pow_sub_one]

private lemma stripeMask_eq (B stride count : ℕ) :
    stripeMask B stride count = (2 ^ B - 1) * ((2 ^ (count * stride) - 1) / (2 ^ stride - 1)) := by
  dsimp only [stripeMask]
  change ((1 : ℕ) <<< B - 1) * (((1 : ℕ) <<< (count * stride) - 1) / ((1 : ℕ) <<< stride - 1)) = _
  simp only [Nat.shiftLeft_eq, one_mul]

private lemma testBit_add_two_pow_mul {a b k j : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
  by_cases hlt : j < k
  · rw [if_pos hlt]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hk : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hk, mul_assoc, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ j)]
    have : 2 * 2 ^ (k - j - 1) * b = 2 * (2 ^ (k - j - 1) * b) := by ring
    rw [this, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
      Nat.add_mul_mod_self_left]
  · rw [if_neg hlt]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hj : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add]; congr 1; omega
    rw [hj, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ k),
      Nat.div_eq_of_lt ha, zero_add]

private lemma testBit_stripeMask {B stride count j : ℕ}
    (hB : 0 < B) (hBs : B ≤ stride) (hj : j < count * stride) :
    (stripeMask B stride count).testBit j = decide (j % stride < B) := by
  rw [stripeMask_eq]
  have hblt : 2 ^ B - 1 < 2 ^ stride := by
    have : 2 ^ B ≤ 2 ^ stride := Nat.pow_le_pow_right (by decide) hBs
    have : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    omega
  have hspos : 0 < 2 ^ stride - 1 := by
    have : 1 < 2 ^ stride := by
      have : 2 ^ 1 ≤ 2 ^ stride := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  induction count generalizing j with
  | zero => simp at hj
  | succ c ih =>
    have hstep : (2 ^ ((c + 1) * stride) - 1) / (2 ^ stride - 1) =
        1 + 2 ^ stride * ((2 ^ (c * stride) - 1) / (2 ^ stride - 1)) := by
      have hdvd : ∀ m, 2 ^ stride - 1 ∣ 2 ^ (m * stride) - 1 := fun m => by
        rw [mul_comm, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one _ _
      have hm := (Nat.mul_div_cancel' (hdvd c)).symm
      have hx : 2 ^ ((c + 1) * stride) - 1 =
          (2 ^ stride - 1) + 2 ^ stride * (2 ^ (c * stride) - 1) := by
        rw [add_mul, one_mul, add_comm, pow_add, Nat.mul_sub_one]
        have := Nat.one_le_pow (c * stride) 2 (by decide)
        have hmul := Nat.mul_le_mul_left (2 ^ stride) this
        rw [mul_one] at hmul
        omega
      rw [hx]
      conv_lhs => rw [hm]
      rw [show ∀ z, (2 ^ stride - 1) + 2 ^ stride * ((2 ^ stride - 1) * z) =
          (2 ^ stride - 1) * (1 + 2 ^ stride * z) from fun z => by ring,
        Nat.mul_div_cancel_left _ hspos]
    rw [hstep, mul_add, mul_one, ← mul_assoc, mul_comm (2 ^ B - 1) (2 ^ stride), mul_assoc]
    by_cases hlt : j < stride
    · rw [testBit_add_two_pow_mul hblt, if_pos hlt, testBit_pow2_sub_one, Nat.mod_eq_of_lt hlt]
    · rw [testBit_add_two_pow_mul hblt, if_neg hlt]
      have hsub : j - stride < c * stride := by rw [add_mul, one_mul] at hj; omega
      rw [ih hsub]
      have hmod : (j - stride) % stride = j % stride := by
        have := Nat.sub_add_cancel (Nat.le_of_not_gt hlt)
        conv_rhs => rw [← this]
        rw [Nat.add_mod_right]
      rw [hmod]

private lemma testBit_stripeMask_ge {B stride count j : ℕ}
    (hBs : B ≤ stride) (hj : count * stride ≤ j) :
    (stripeMask B stride count).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  rw [stripeMask_eq]
  have hlt : (2 ^ B - 1) * ((2 ^ (count * stride) - 1) / (2 ^ stride - 1)) < 2 ^ (count * stride) := by
    cases count with
    | zero => simp
    | succ c =>
      have hB' : 2 ^ B - 1 ≤ 2 ^ stride - 1 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hBs
        omega
      have hdvd : 2 ^ stride - 1 ∣ 2 ^ ((c + 1) * stride) - 1 := by
        rw [mul_comm, pow_mul]; exact Nat.sub_one_dvd_pow_sub_one _ _
      calc (2 ^ B - 1) * ((2 ^ ((c + 1) * stride) - 1) / (2 ^ stride - 1))
          ≤ (2 ^ stride - 1) * ((2 ^ ((c + 1) * stride) - 1) / (2 ^ stride - 1)) :=
            Nat.mul_le_mul_right _ hB'
        _ = 2 ^ ((c + 1) * stride) - 1 := Nat.mul_div_cancel' hdvd
        _ < 2 ^ ((c + 1) * stride) := by
            have := Nat.one_le_pow ((c + 1) * stride) 2 (by decide); omega
  exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hj)

/-- Stage invariant for `spread2xAux`: after reaching stage `k ≤ 16`, every original bit `i*W + r`
(`i < 65536`, `r < W`) sits at `((i / 2^k) * 2^(k+1) + i % 2^k) * W + r`, and all other bits are `false`. -/
def SpreadInv (W k x orig : ℕ) : Prop :=
  ∀ j : ℕ, x.testBit j =
    let lane := j / W
    let r := j % W
    let blk := lane / (2 ^ (k + 1))
    let off := lane % (2 ^ (k + 1))
    if blk < 2 ^ (16 - k) ∧ off < 2 ^ k then orig.testBit ((blk * 2 ^ k + off) * W + r)
    else false

lemma spreadInv_start {W x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (65536 * W)) :
    SpreadInv W 16 x x := by
  intro j
  simp only [Nat.sub_self, pow_zero, Nat.lt_one_iff]
  have h216 : (2 : ℕ) ^ 16 = 65536 := by decide
  have h217 : (2 : ℕ) ^ 17 = 131072 := by decide
  by_cases hj : j < 65536 * W
  · have hlane : j / W < 65536 := (Nat.div_lt_iff_lt_mul hW).mpr hj
    have hblk : j / W / 2 ^ 17 = 0 := Nat.div_eq_of_lt (by omega)
    have hoff : j / W % 2 ^ 17 = j / W := Nat.mod_eq_of_lt (by omega)
    rw [if_pos ⟨hblk, by omega⟩, hblk, zero_mul, zero_add, hoff,
      mul_comm (j / W) W, Nat.div_add_mod]
  · have hfalse : x.testBit j = false :=
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hfalse]
    split_ifs with h
    · exfalso
      obtain ⟨hblk, hoff⟩ := h
      have hlane : j / W < 65536 := by
        have := Nat.div_add_mod (j / W) (2 ^ 17)
        rw [hblk, mul_zero, zero_add] at this
        omega
      have : j < 65536 * W := by
        have := Nat.div_add_mod j W
        have := Nat.mod_lt j hW
        nlinarith
      omega
    · rfl

lemma spreadInv_step {W k x orig : ℕ} (hW : 0 < W) (hk : k < 16)
    (hinv : SpreadInv W (k + 1) x orig) :
    SpreadInv W k (spreadStep W k x) orig := by
  intro j
  dsimp only [spreadStep]
  set B := W * 2 ^ k
  have hB_eq : Nat.shiftLeft W k = B := Nat.shiftLeft_eq W k
  have hBpos : 0 < B := Nat.mul_pos hW (by positivity)
  have hstride_eq : Nat.shiftLeft B 2 = 4 * B := by
    change B <<< 2 = 4 * B; rw [Nat.shiftLeft_eq]; ring
  have hcnt_eq : Nat.shiftRight 65536 (Nat.add k 1) = 2 ^ (15 - k) := by
    change 65536 >>> (k + 1) = 2 ^ (15 - k)
    rw [Nat.shiftRight_eq_div_pow, show (65536 : ℕ) = 2 ^ 16 by decide,
      Nat.pow_div (by omega) (by decide)]
    congr 1; omega
  rw [hB_eq, hstride_eq, hcnt_eq]
  change ((x &&& stripeMask B (4 * B) (2 ^ (15 - k))) |||
    ((x &&& (stripeMask B (4 * B) (2 ^ (15 - k)) <<< B)) <<< B)).testBit j = _
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftLeft]
  have htot : 2 ^ (15 - k) * (4 * B) = 2 ^ (17 - k) * B := by
    have : 4 * 2 ^ (15 - k) = 2 ^ (17 - k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
    calc 2 ^ (15 - k) * (4 * B) = (4 * 2 ^ (15 - k)) * B := by ring
      _ = 2 ^ (17 - k) * B := by rw [this]
  -- Decompose j in terms of B = W * 2^k: j = qB * B + rB
  set qB := j / B
  set rB := j % B
  have hj_eq : j = qB * B + rB := by rw [mul_comm]; exact (Nat.div_add_mod j B).symm
  have hrB : rB < B := Nat.mod_lt j hBpos
  have hlane : j / W = qB * 2 ^ k + rB / W := by
    rw [hj_eq, show qB * B = W * (qB * 2 ^ k) by dsimp [B]; ring,
      Nat.mul_add_div hW]
  have hremW : j % W = rB % W := by
    rw [hj_eq, show qB * B = W * (qB * 2 ^ k) by dsimp [B]; ring,
      Nat.mul_add_mod]
  have hrBW : rB / W < 2 ^ k := (Nat.div_lt_iff_lt_mul hW).mpr (by rw [mul_comm]; exact hrB)
  have hblk_k : j / W / 2 ^ (k + 1) = qB / 2 := by
    rw [hlane, pow_succ', show qB * 2 ^ k + rB / W = (2 * 2 ^ k) * (qB / 2) + (qB % 2 * 2 ^ k + rB / W) by
      have hdm := Nat.div_add_mod qB 2; (conv_lhs => rw [← hdm]); ring]
    rw [Nat.mul_add_div (by positivity : 0 < 2 * 2 ^ k)]
    have hsm : qB % 2 * 2 ^ k + rB / W < 2 * 2 ^ k := by
      rcases Nat.mod_two_eq_zero_or_one qB with h | h <;> rw [h] <;> omega
    rw [Nat.div_eq_of_lt hsm, add_zero]
  have hoff_k : j / W % 2 ^ (k + 1) = (qB % 2) * 2 ^ k + rB / W := by
    rw [hlane, pow_succ', show qB * 2 ^ k + rB / W = (2 * 2 ^ k) * (qB / 2) + (qB % 2 * 2 ^ k + rB / W) by
      have hdm := Nat.div_add_mod qB 2; (conv_lhs => rw [← hdm]); ring]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt]
    rcases Nat.mod_two_eq_zero_or_one qB with h | h <;> rw [h] <;> omega
  have hpow16 : 2 ^ (16 - k) = 2 * 2 ^ (15 - k) := by
    rw [← pow_succ']; congr 1; omega
  have hpow17 : 2 ^ (17 - k) = 4 * 2 ^ (15 - k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
  have hsub2 : ∀ _ : 2 ≤ qB, j - B - B = (qB - 2) * B + rB := by
    intro hq2
    have : qB * B + rB = (qB - 2) * B + rB + B + B := by
      have hq : qB = (qB - 2) + 2 := by omega
      (conv_lhs => rw [hq]); ring
    rw [hj_eq, this]; omega
  -- Case 1: j >= 2^(15-k) * (4*B) (out of range!)
  by_cases hj_big : 2 ^ (15 - k) * (4 * B) ≤ j
  · have hqB_ge : 4 * 2 ^ (15 - k) ≤ qB := by
      have : 4 * 2 ^ (15 - k) * B ≤ j := by rw [← hpow17, ← htot]; exact hj_big
      exact (Nat.le_div_iff_mul_le hBpos).mpr this
    have hm1 : (stripeMask B (4 * B) (2 ^ (15 - k))).testBit j = false :=
      testBit_stripeMask_ge (by omega) hj_big
    have hrhs_false : (if j / W / 2 ^ (k + 1) < 2 ^ (16 - k) ∧ j / W % 2 ^ (k + 1) < 2 ^ k
        then orig.testBit ((j / W / 2 ^ (k + 1) * 2 ^ k + j / W % 2 ^ (k + 1)) * W + j % W) else false) = false := by
      rw [if_neg]; intro ⟨h1, _⟩; rw [hblk_k, hpow16] at h1; omega
    rw [hm1, Bool.and_false, Bool.false_or, hrhs_false]
    by_cases hge2 : 2 * B ≤ j
    · have h2 : (stripeMask B (4 * B) (2 ^ (15 - k))).testBit (j - B - B) = false := by
        by_cases h3 : 2 ^ (15 - k) * (4 * B) ≤ j - B - B
        · exact testBit_stripeMask_ge (by omega) h3
        · rw [testBit_stripeMask hBpos (by omega) (by omega)]
          have hpow_pos : 1 ≤ 2 ^ (15 - k) := Nat.one_le_pow _ 2 (by decide)
          have hqB2 : 2 ≤ qB := by omega
          have hsub_eq := hsub2 hqB2
          have hq_lt : qB < 4 * 2 ^ (15 - k) + 2 := by
            by_contra hge
            push Not at hge
            have : 4 * 2 ^ (15 - k) * B ≤ (qB - 2) * B :=
              Nat.mul_le_mul_right B (by omega)
            have : 2 ^ (15 - k) * (4 * B) ≤ j - B - B := by
              rw [htot, hpow17, hsub_eq]; omega
            exact h3 this
          have hmod : (j - B - B) % (4 * B) ≥ 2 * B := by
            have hq : qB - 2 = 4 * (2 ^ (15 - k) - 1) + (qB - 4 * 2 ^ (15 - k) + 2) := by omega
            have hrew : j - B - B = (4 * B) * (2 ^ (15 - k) - 1) +
                ((qB - 4 * 2 ^ (15 - k) + 2) * B + rB) := by
              rw [hsub_eq, hq]; ring
            have hlt4 : (qB - 4 * 2 ^ (15 - k) + 2) * B + rB < 4 * B := by
              have : qB - 4 * 2 ^ (15 - k) + 2 ≤ 3 := by omega
              have hmul := Nat.mul_le_mul_right B this
              omega
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4]
            have : 2 ≤ qB - 4 * 2 ^ (15 - k) + 2 := by omega
            have hmul := Nat.mul_le_mul_right B this
            omega
          simp [show ¬ ((j - B - B) % (4 * B) < B) by omega]
      rw [h2, Bool.and_false, Bool.and_false, Bool.and_false]
    · by_cases h1B : B ≤ j
      · simp [h1B, show ¬ (B ≤ j - B) by omega]
      · simp [h1B]
  -- Case 2: j < 2^(15-k) * (4*B), so qB < 4 * 2^(15-k)!
  · push Not at hj_big
    have hqB_lt : qB < 4 * 2 ^ (15 - k) := by
      have : j < 4 * 2 ^ (15 - k) * B := by rw [← hpow17, ← htot]; exact hj_big
      exact (Nat.div_lt_iff_lt_mul hBpos).mpr this
    have hmod_j : j % (4 * B) = (qB % 4) * B + rB := by
      have hrew : j = (4 * B) * (qB / 4) + ((qB % 4) * B + rB) := by
        have hdm := Nat.div_add_mod qB 4
        rw [hj_eq]; (conv_lhs => rw [← hdm]); ring
      have hlt4 : (qB % 4) * B + rB < 4 * B := by
        have : qB % 4 ≤ 3 := by omega
        have := Nat.mul_le_mul_right B this
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt4]
    have hm1 : (stripeMask B (4 * B) (2 ^ (15 - k))).testBit j = decide (qB % 4 = 0) := by
      rw [testBit_stripeMask hBpos (by omega) hj_big, hmod_j]
      by_cases h0 : qB % 4 = 0
      · simp [h0, hrB]
      · have : 1 ≤ qB % 4 := by omega
        have := Nat.mul_le_mul_right B this
        simp [h0, show ¬ (qB % 4 * B + rB < B) by omega]
    -- Evaluate LHS for the 4 residues qB % 4 ∈ {0, 1, 2, 3}!
    have hqB_dm4 := Nat.div_add_mod qB 4
    have hqB_dm2 := Nat.div_add_mod qB 2
    have hqB_m2 : qB % 2 < 2 := Nat.mod_lt qB (by decide)
    have hq4 : qB % 4 = 0 ∨ qB % 4 = 1 ∨ qB % 4 = 2 ∨ qB % 4 = 3 := by omega
    rcases hq4 with h0 | h1 | h2 | h3
    · -- qB % 4 = 0: lo mask is true, hi shifted mask is false!
      have hm2 : (decide (j ≥ B) && (x.testBit (j - B) &&
          (decide (j - B ≥ B) && (stripeMask B (4 * B) (2 ^ (15 - k))).testBit (j - B - B)))) = false := by
        by_cases h2B : 2 * B ≤ j
        · have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
          rw [testBit_stripeMask hBpos (by omega) hsub_lt]
          have hq2 : 2 ≤ qB := (Nat.le_div_iff_mul_le hBpos).mpr h2B
          have hsub_mod : (j - B - B) % (4 * B) = 2 * B + rB := by
            have hrem2 : (qB - 2) % 4 = 2 := by omega
            have hdm := Nat.div_add_mod (qB - 2) 4
            rw [hrem2] at hdm
            have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + (2 * B + rB) := by
              (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub_mod, show decide (2 * B + rB < B) = false by simp; omega]
          simp
        · by_cases h1B : B ≤ j
          · simp [h1B, show ¬ (B ≤ j - B) by omega]
          · simp [h1B]
      rw [hm1, h0, show decide (0 = 0) = true by decide, Bool.and_true, hm2, Bool.or_false]
      rw [hinv j]
      have hdm4 := Nat.div_add_mod qB 4
      rw [h0, add_zero] at hdm4
      have hq4_eq : qB * 2 ^ k + rB / W = (4 * 2 ^ k) * (qB / 4) + rB / W := by
        (conv_lhs => rw [← hdm4]); ring
      have hrBW4 : rB / W < 4 * 2 ^ k := lt_of_lt_of_le hrBW (by omega)
      have hblk_k1 : j / W / 2 ^ (k + 2) = qB / 4 := by
        rw [hlane, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hq4_eq,
          Nat.mul_add_div (by positivity : 0 < 4 * 2 ^ k),
          Nat.div_eq_of_lt hrBW4, add_zero]
      have hoff_k1 : j / W % 2 ^ (k + 2) = rB / W := by
        rw [hlane, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hq4_eq,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hrBW4]
      have h1_ok : j / W / 2 ^ (k + 2) < 2 ^ (16 - (k + 1)) ∧ j / W % 2 ^ (k + 2) < 2 ^ (k + 1) := by
        rw [hblk_k1, hoff_k1, show 16 - (k + 1) = 15 - k by omega]
        exact ⟨by omega, by rw [pow_succ']; omega⟩
      have h2_ok : j / W / 2 ^ (k + 1) < 2 ^ (16 - k) ∧ j / W % 2 ^ (k + 1) < 2 ^ k := by
        rw [hblk_k, hoff_k, hpow16, show qB % 2 = 0 by omega, zero_mul, zero_add]
        exact ⟨by omega, hrBW⟩
      rw [if_pos h1_ok, if_pos h2_ok]
      congr 2
      rw [hblk_k1, hoff_k1, hblk_k, hoff_k, show qB % 2 = 0 by omega, zero_mul, zero_add,
        pow_succ']
      have : qB / 2 = 2 * (qB / 4) := by omega
      rw [this]; ring
    · -- qB % 4 = 1: both masks false, RHS has off >= 2^k so false!
      have hm2 : (decide (j ≥ B) && (x.testBit (j - B) &&
          (decide (j - B ≥ B) && (stripeMask B (4 * B) (2 ^ (15 - k))).testBit (j - B - B)))) = false := by
        by_cases h2B : 2 * B ≤ j
        · have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
          rw [testBit_stripeMask hBpos (by omega) hsub_lt]
          have hq2 : 2 ≤ qB := (Nat.le_div_iff_mul_le hBpos).mpr h2B
          have hsub_mod : (j - B - B) % (4 * B) = 3 * B + rB := by
            have hrem3 : (qB - 2) % 4 = 3 := by omega
            have hdm := Nat.div_add_mod (qB - 2) 4
            rw [hrem3] at hdm
            have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + (3 * B + rB) := by
              (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
            rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub_mod, show decide (3 * B + rB < B) = false by simp; omega]; simp
        · by_cases h1B : B ≤ j
          · simp [h1B, show ¬ (B ≤ j - B) by omega]
          · simp [h1B]
      rw [hm1, h1, show decide (1 = 0) = false by decide, Bool.and_false, hm2, Bool.or_false]
      rw [if_neg]; intro ⟨_, hoff⟩
      rw [hoff_k, show qB % 2 = 1 by omega, one_mul] at hoff
      exact Nat.not_lt.mpr (Nat.le_add_right _ _) hoff
    · -- qB % 4 = 2: lo mask is false, hi shifted mask is TRUE (reads x.testBit (j - B))!
      have hq2 : 2 ≤ qB := by omega
      have h2B : 2 * B ≤ j := by
        have := Nat.mul_le_mul_right B hq2
        omega
      have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
      have hsub_mod : (j - B - B) % (4 * B) = rB := by
        have hrem0 : (qB - 2) % 4 = 0 := by omega
        have hdm := Nat.div_add_mod (qB - 2) 4
        rw [hrem0, add_zero] at hdm
        have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + rB := by
          (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, h2, show decide (2 = 0) = false by decide, Bool.and_false, Bool.false_or,
        show decide (j ≥ B) = true by simp; omega, Bool.true_and,
        show decide (j - B ≥ B) = true by simp; omega, Bool.true_and,
        testBit_stripeMask hBpos (by omega) hsub_lt, hsub_mod,
        show decide (rB < B) = true by simp [hrB], Bool.and_true]
      rw [hinv (j - B)]
      have hjB_eq : j - B = (qB - 1) * B + rB := by
        have : qB * B + rB = (qB - 1) * B + rB + B := by
          have hq : qB = (qB - 1) + 1 := by omega
          (conv_lhs => rw [hq]); ring
        rw [hj_eq, this]; omega
      have hlaneB : (j - B) / W = (qB - 1) * 2 ^ k + rB / W := by
        rw [hjB_eq, show (qB - 1) * B = W * ((qB - 1) * 2 ^ k) by dsimp [B]; ring,
          Nat.mul_add_div hW]
      have hremWB : (j - B) % W = rB % W := by
        rw [hjB_eq, show (qB - 1) * B = W * ((qB - 1) * 2 ^ k) by dsimp [B]; ring,
          Nat.mul_add_mod]
      have hqB1_mod : (qB - 1) % 4 = 1 := by omega
      have hqB1_div : (qB - 1) / 4 = qB / 4 := by omega
      have hdm1 := Nat.div_add_mod (qB - 1) 4
      rw [hqB1_mod, hqB1_div] at hdm1
      have hqB1_eq : (qB - 1) * 2 ^ k + rB / W = (4 * 2 ^ k) * (qB / 4) + (2 ^ k + rB / W) := by
        (conv_lhs => rw [← hdm1]); ring
      have h2k_lt4 : 2 ^ k + rB / W < 4 * 2 ^ k := by omega
      have hblk_k1 : (j - B) / W / 2 ^ (k + 2) = qB / 4 := by
        rw [hlaneB, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hqB1_eq,
          Nat.mul_add_div (by positivity : 0 < 4 * 2 ^ k),
          Nat.div_eq_of_lt h2k_lt4, add_zero]
      have hoff_k1 : (j - B) / W % 2 ^ (k + 2) = 2 ^ k + rB / W := by
        rw [hlaneB, show 2 ^ (k + 2) = 4 * 2 ^ k by rw [pow_add]; ring, hqB1_eq,
          Nat.mul_add_mod, Nat.mod_eq_of_lt h2k_lt4]
      have h1_ok : (j - B) / W / 2 ^ (k + 2) < 2 ^ (16 - (k + 1)) ∧
          (j - B) / W % 2 ^ (k + 2) < 2 ^ (k + 1) := by
        rw [hblk_k1, hoff_k1, show 16 - (k + 1) = 15 - k by omega]
        exact ⟨by omega, by rw [pow_succ']; omega⟩
      have h2_ok : j / W / 2 ^ (k + 1) < 2 ^ (16 - k) ∧ j / W % 2 ^ (k + 1) < 2 ^ k := by
        rw [hblk_k, hoff_k, hpow16, show qB % 2 = 0 by omega, zero_mul, zero_add]
        exact ⟨by omega, hrBW⟩
      rw [if_pos h1_ok, if_pos h2_ok]
      congr 2
      · rw [hblk_k1, hoff_k1, hblk_k, hoff_k, show qB % 2 = 0 by omega, zero_mul, zero_add, pow_succ']
        have : qB / 2 = 2 * (qB / 4) + 1 := by omega
        rw [this]; ring
      · rw [hremWB, hremW]
    · -- qB % 4 = 3: both masks false, RHS has off >= 2^k so false!
      have hq2 : 2 ≤ qB := by omega
      have h2B : 2 * B ≤ j := by
        have := Nat.mul_le_mul_right B hq2
        omega
      have hsub_lt : j - B - B < 2 ^ (15 - k) * (4 * B) := by omega
      have hsub_mod : (j - B - B) % (4 * B) = B + rB := by
        have hrem1 : (qB - 2) % 4 = 1 := by omega
        have hdm := Nat.div_add_mod (qB - 2) 4
        rw [hrem1] at hdm
        have hrew : j - B - B = (4 * B) * ((qB - 2) / 4) + (B + rB) := by
          (conv_lhs => rw [hsub2 hq2, ← hdm]); ring
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, h3, show decide (3 = 0) = false by decide, Bool.and_false, Bool.false_or,
        testBit_stripeMask hBpos (by omega) hsub_lt, hsub_mod,
        show decide (B + rB < B) = false by simp]
      simp only [Bool.and_false]
      rw [if_neg]; intro ⟨_, hoff⟩
      rw [hoff_k, show qB % 2 = 1 by omega, one_mul] at hoff
      exact Nat.not_lt.mpr (Nat.le_add_right _ _) hoff

lemma spread2xAux_inv {W k x orig : ℕ} (hW : 0 < W) (hk : k ≤ 16)
    (h : SpreadInv W k x orig) : SpreadInv W 0 (spread2xAux W k x) orig := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih => exact ih (by omega) (spreadInv_step hW (by omega) h)

lemma spread2x_testBit {W x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (65536 * W)) (j : ℕ) :
    (spread2x W x).testBit j =
      if j / (2 * W) < 65536 ∧ j % (2 * W) < W then x.testBit (j / (2 * W) * W + j % (2 * W))
      else false := by
  have h0 := spread2xAux_inv hW le_rfl (spreadInv_start hW hx) j
  change (spread2x W x).testBit j = _ at h0
  rw [h0]
  have hdiv : j / W / 2 = j / (2 * W) := by
    rw [Nat.div_div_eq_div_mul, mul_comm W 2]
  have hlt_iff : j / W % 2 < 1 ↔ j % (2 * W) < W := by
    have hdm := Nat.div_add_mod j (2 * W)
    have hmod_lt : j % (2 * W) < 2 * W := Nat.mod_lt j (by omega)
    have hj_div : j / W = 2 * (j / (2 * W)) + j % (2 * W) / W := by
      have : j = W * (2 * (j / (2 * W))) + j % (2 * W) := by nlinarith
      conv_lhs => rw [this]
      rw [Nat.mul_add_div hW]
    rw [hj_div, Nat.mul_add_mod]
    have hq_lt : j % (2 * W) / W < 2 := (Nat.div_lt_iff_lt_mul hW).mpr (by omega)
    constructor
    · intro h
      have hz : j % (2 * W) / W = 0 := by omega
      exact (Nat.div_eq_zero_iff.mp hz).resolve_left (by omega)
    · intro h
      rw [Nat.div_eq_of_lt h]; omega
  have hrem_eq : j % (2 * W) < W → j % W = j % (2 * W) := by
    intro hlt
    have hdm := Nat.div_add_mod j (2 * W)
    have : j = W * (2 * (j / (2 * W))) + j % (2 * W) := by nlinarith
    conv_lhs => rw [this]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have h216 : (2 : ℕ) ^ 16 = 65536 := by decide
  simp only [Nat.sub_zero, zero_add, pow_zero, pow_one, mul_one, hdiv, h216]
  by_cases hc : j / (2 * W) < 65536 ∧ j % (2 * W) < W
  · have hc' : j / (2 * W) < 65536 ∧ j / W % 2 < 1 := ⟨hc.1, hlt_iff.mpr hc.2⟩
    have hoff0 : j / W % 2 = 0 := by omega
    rw [if_pos hc', if_pos hc, hoff0, add_zero, hrem_eq hc.2]
  · have hc' : ¬ (j / (2 * W) < 65536 ∧ j / W % 2 < 1) := by
      intro ⟨h1, h2⟩; exact hc ⟨h1, hlt_iff.mp h2⟩
    rw [if_neg hc', if_neg hc]

private lemma lt_two_pow_of_testBit_false {n k : ℕ} (h : ∀ j ≥ k, n.testBit j = false) :
    n < 2 ^ k := by
  induction k generalizing n with
  | zero =>
    have h0 : n = 0 := Nat.eq_of_testBit_eq fun j => by
      rw [h j (Nat.zero_le _), Nat.zero_testBit]
    omega
  | succ k ih =>
    have hdiv : n / 2 < 2 ^ k := ih fun j hj => by
      rw [← Nat.testBit_succ]; exact h (j + 1) (by omega)
    rw [pow_succ]; omega

lemma spread2x_lt {W x : ℕ} (hW : 0 < W) (hx : x < 2 ^ (65536 * W)) :
    spread2x W x < 2 ^ (65536 * (2 * W)) := by
  apply lt_two_pow_of_testBit_false
  intro j hj
  rw [spread2x_testBit hW hx]
  rw [if_neg]
  intro ⟨h1, _⟩
  have : 65536 ≤ j / (2 * W) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  omega

lemma expand4to16_cell {x i : ℕ} (hx : x < 16 ^ 65536) (hi : i < 65536) :
    cell (expand4to16 x) i = cell4 x i := by
  have h16pow : (16 : ℕ) ^ 65536 = 2 ^ (65536 * 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, mul_comm]
  have hx4 : x < 2 ^ (65536 * 4) := h16pow ▸ hx
  have hs4 : spread2x 4 x < 2 ^ (65536 * 8) := by
    have h := spread2x_lt (by decide : 0 < 4) hx4
    rw [show (2 : ℕ) * 4 = 8 by decide] at h
    exact h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [cell_bits, cell4_bits, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  by_cases hr16 : r < 16
  · rw [decide_eq_true hr16, Bool.true_and]
    unfold expand4to16
    rw [spread2x_testBit (by decide : 0 < 8) hs4]
    have hdiv16 : (16 * i + r) / 16 = i := by
      rw [Nat.mul_add_div (by decide : 0 < 16), Nat.div_eq_of_lt hr16, add_zero]
    have hmod16 : (16 * i + r) % 16 = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr16]
    rw [show 2 * 8 = 16 by decide, hdiv16, hmod16]
    by_cases hr4 : r < 4
    · rw [decide_eq_true hr4, Bool.true_and, if_pos ⟨hi, by omega⟩]
      rw [spread2x_testBit (by decide : 0 < 4) hx4]
      have hdiv8 : (i * 8 + r) / 8 = i := by
        rw [mul_comm i 8, Nat.mul_add_div (by decide : 0 < 8), Nat.div_eq_of_lt (by omega), add_zero]
      have hmod8 : (i * 8 + r) % 8 = r := by
        rw [mul_comm i 8, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [show 2 * 4 = 8 by decide, hdiv8, hmod8, if_pos ⟨hi, hr4⟩, mul_comm i 4]
    · rw [decide_eq_false hr4, Bool.false_and]
      by_cases hr8 : r < 8
      · rw [if_pos ⟨hi, hr8⟩, spread2x_testBit (by decide : 0 < 4) hx4]
        have hmod8 : (i * 8 + r) % 8 = r := by
          rw [mul_comm i 8, Nat.mul_add_mod, Nat.mod_eq_of_lt hr8]
        rw [show 2 * 4 = 8 by decide, hmod8, if_neg (by omega)]
      · rw [if_neg (by omega)]
  · rw [decide_eq_false hr16, decide_eq_false (by omega), Bool.false_and, Bool.false_and]

end FareyThinV2

end DigitsMod

section WeightsMod

open Finset
namespace FareyWide

def v210N (g : ℕ) : ℕ :=
  match g with
  | 1 => 210
  | 2 => 105
  | 3 => 140
  | 5 => 168
  | 6 => 70
  | 7 => 180
  | 10 => 84
  | 14 => 90
  | 15 => 112
  | 21 => 120
  | 30 => 56
  | 35 => 144
  | 42 => 60
  | 70 => 72
  | 105 => 96
  | 210 => 48
  | _ => 0

def e210N (g : ℕ) : ℕ :=
  match g with
  | 1 => 105
  | 2 => 105
  | 3 => 140
  | 5 => 168
  | 6 => 140
  | 7 => 180
  | 10 => 168
  | 14 => 180
  | 15 => 196
  | 21 => 240
  | 30 => 196
  | 35 => 264
  | 42 => 240
  | 70 => 264
  | 105 => 318
  | 210 => 318
  | _ => 0

def V210 (ℓ : ℕ) : ℝ := (v210N (Nat.gcd ℓ 210) : ℝ) / 210

def E210 (ℓ : ℕ) : ℝ := (e210N (Nat.gcd ℓ 210) : ℝ) / 105

lemma E210_nonneg (ℓ : ℕ) : 0 ≤ E210 ℓ := by
  unfold E210; positivity

lemma gcd_210_mod (ℓ : ℕ) : Nat.gcd ℓ 210 = Nat.gcd (ℓ % 210) 210 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]

end FareyWide

end WeightsMod

section BinaryLayerMod

namespace FareyThinV2

/-- Fill a geometric progression by copying the first half of a row.
    The fallback at zero fuel preserves the formula for arbitrarily long rows. -/
private def repeat4 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, k => sparse4Aux p k 0
  | f + 1, k =>
    bif Nat.ble k 3 then sparse4Aux p k 0 else
      let m := Nat.div k 2
      let x := repeat4 p f m
      let y := Nat.add (Nat.shiftLeft x (Nat.mul 4 (Nat.mul m p))) x
      bif Nat.beq (Nat.mod k 2) 0 then y else
        Nat.add (Nat.shiftLeft y (Nat.mul 4 p)) 1

private lemma sparse4_append (p n k v : ℕ) :
    sparse4Aux p (n+k) v = sparse4Aux p n (sparse4Aux p k v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, sparse4Aux, ih]
    rfl

private lemma repeat4_correct {p : ℕ} (hp : 0 < p) (f k : ℕ) :
    repeat4 p f k = copies4 p k := by
  induction f generalizing k with
  | zero => rw [repeat4, sparse4Aux_eq hp, zero_mul, zero_add]
  | succ f ih =>
    rw [repeat4, Bool.cond_eq_ite]
    split
    · rw [sparse4Aux_eq hp, zero_mul, zero_add]
    · have h := sparse4_append p (k/2) (k/2) 0
      simp only [sparse4Aux_eq hp, zero_mul, zero_add] at h
      dsimp only
      rw [ih, Bool.cond_eq_ite]
      have hdup : Nat.add (Nat.shiftLeft (copies4 p (k/2)) (Nat.mul 4 (Nat.mul (k/2) p)))
          (copies4 p (k/2)) = copies4 p (k/2+k/2) := by
        change copies4 p (k/2) <<< (4 * (k/2 * p)) + copies4 p (k/2) = _
        rw [Nat.shiftLeft_eq, pow_mul, show (2 : ℕ)^4 = 16 by decide, ← h]
      rw [show Nat.div k 2 = k / 2 from rfl, hdup]
      split
      next h0 =>
          have he : k % 2 = 0 := Nat.beq_eq.mp h0
          rw [show k/2+k/2=k by omega]
      next h1 =>
          have ho : k % 2 ≠ 0 := fun h => h1 (Nat.beq_eq.mpr h)
          have hstep := rep4_step hp (k/2+k/2)
          rw [show k/2+k/2+1=k by omega] at hstep
          change copies4 p (k/2+k/2) <<< (4 * p) + 1 = _
          rw [Nat.shiftLeft_eq, pow_mul, show (2 : ℕ)^4 = 16 by decide, add_comm, mul_comm, ← hstep]

end FareyThinV2

end BinaryLayerMod

section EndTileMod

/-!
Chained 6-slope 4-bit endpoint-error tile verifier (`Pe = 16384`, scale `105`) for A262669 thin-strip charts.

For each tile of `size = 60060` levels, computes `omega_{11..16384}(l)` in 4-bit lanes (30 KB per `Nat`),
spreads to 16-bit lanes via `expand4to16`, adds `e210Wheel` (scale 105), and certifies 6 chained
endpoint-error slopes `C * 105 in {336, 357, 378, 399, 420, 473}` = `{3.20, 3.40, 3.60, 3.80, 4.00, 4.50}`.
-/

namespace FareyThinV2

def e210Wheel : List ℕ :=
  [
   105, 105, 140, 105, 168, 140, 180, 105, 140, 168, 105, 140, 105, 180, 196, 105, 105, 140, 105, 168, 240,
   105, 105, 140, 168, 105, 140, 180, 105, 196, 105, 105, 140, 105, 264, 140, 105, 105, 140, 168, 105, 240,
   105, 105, 196, 105, 105, 140, 180, 168, 140, 105, 105, 140, 168, 180, 140, 105, 105, 196, 105, 105, 240,
   105, 168, 140, 105, 105, 140, 264, 105, 140, 105, 105, 196, 105, 180, 140, 105, 168, 140, 105, 105, 240,
   168, 105, 140, 105, 105, 196, 180, 105, 140, 105, 168, 140, 105, 180, 140, 168, 105, 140, 105, 105, 318,
   105, 105, 140, 105, 168, 140, 180, 105, 140, 168, 105, 140, 105, 180, 196, 105, 105, 140, 105, 168, 240,
   105, 105, 140, 168, 105, 140, 180, 105, 196, 105, 105, 140, 105, 264, 140, 105, 105, 140, 168, 105, 240,
   105, 105, 196, 105, 105, 140, 180, 168, 140, 105, 105, 140, 168, 180, 140, 105, 105, 196, 105, 105, 240,
   105, 168, 140, 105, 105, 140, 264, 105, 140, 105, 105, 196, 105, 180, 140, 105, 168, 140, 105, 105, 240,
   168, 105, 140, 105, 105, 196, 180, 105, 140, 105, 168, 140, 105, 180, 140, 168, 105, 140, 105, 105, 318
  ]

def primes16384 : List ℕ :=
  [
   11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
   347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
   439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
   547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641,
   643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
   751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857,
   859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971,
   977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193,
   1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301,
   1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439,
   1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549,
   1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
   1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783,
   1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907,
   1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029,
   2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143,
   2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
   2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393,
   2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543,
   2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677,
   2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777,
   2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
   2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041,
   3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191,
   3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323,
   3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461,
   3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571,
   3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697,
   3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
   3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947,
   3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093,
   4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
   4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363,
   4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513,
   4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649,
   4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
   4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937,
   4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051,
   5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197,
   5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351,
   5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479,
   5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639,
   5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743,
   5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867,
   5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043,
   6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173,
   6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301,
   6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427,
   6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581,
   6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733,
   6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869,
   6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997,
   7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159,
   7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309,
   7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487,
   7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589,
   7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
   7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879,
   7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053,
   8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191,
   8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317,
   8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501,
   8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641,
   8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753,
   8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893,
   8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043,
   9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199,
   9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341,
   9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463,
   9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623,
   9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767,
   9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887,
   9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069,
   10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193,
   10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333,
   10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499,
   10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657,
   10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831,
   10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973,
   10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119,
   11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279,
   11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443,
   11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597,
   11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783,
   11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923,
   11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049,
   12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211,
   12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373,
   12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497,
   12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619,
   12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781,
   12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923,
   12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063,
   13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219,
   13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397,
   13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553,
   13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697,
   13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831, 13841,
   13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999,
   14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159, 14173,
   14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369,
   14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503, 14519,
   14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653,
   14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771, 14779,
   14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929,
   14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091, 15101,
   15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259,
   15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361, 15373,
   15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527,
   15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661, 15667,
   15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803,
   15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959, 15971,
   15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111,
   16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273, 16301,
   16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381
  ]

structure EState where
  y0 : ℕ
  y1 : ℕ
  y2 : ℕ
  y3 : ℕ
  y4 : ℕ
  y5 : ℕ

def eStateInit : EState := ⟨0, 0, 0, 0, 0, 0⟩

def EState.eqb (a b : EState) : Bool :=
  Nat.beq a.y0 b.y0 && Nat.beq a.y1 b.y1 && Nat.beq a.y2 b.y2 &&
  Nat.beq a.y3 b.y3 && Nat.beq a.y4 b.y4 && Nat.beq a.y5 b.y5

lemma EState.eqb_iff {a b : EState} : a.eqb b = true ↔ a = b := by
  cases a; cases b
  simp only [EState.eqb, Bool.and_eq_true, Nat.beq_eq, EState.mk.injEq]
  tauto

def eSlope : Fin 6 → ℕ
  | ⟨0, _⟩ => 336
  | ⟨1, _⟩ => 357
  | ⟨2, _⟩ => 378
  | ⟨3, _⟩ => 399
  | ⟨4, _⟩ => 420
  | ⟨5, _⟩ => 473

def eCap : Fin 6 → ℕ
  | ⟨0, _⟩ => 1900
  | ⟨1, _⟩ => 1500
  | ⟨2, _⟩ => 1150
  | ⟨3, _⟩ => 860
  | ⟨4, _⟩ => 700
  | ⟨5, _⟩ => 500

def EState.get (st : EState) : Fin 6 → ℕ
  | ⟨0, _⟩ => st.y0
  | ⟨1, _⟩ => st.y1
  | ⟨2, _⟩ => st.y2
  | ⟨3, _⟩ => st.y3
  | ⟨4, _⟩ => st.y4
  | ⟨5, _⟩ => st.y5

def EState.valid (st : EState) : Prop :=
  st.y0 ≤ 1900 ∧ st.y1 ≤ 1500 ∧ st.y2 ≤ 1150 ∧ st.y3 ≤ 860 ∧ st.y4 ≤ 700 ∧ st.y5 ≤ 500

lemma eStateInit_valid : eStateInit.valid := by
  simp [EState.valid, eStateInit]

/-! ## Packed constants and 4-bit prime layers (`Pe = 16384`) -/

def packWheelE : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.add x (Nat.shiftLeft (packWheelE xs) 16)

def eWheelVec : ℕ := Nat.mul (packWheelE e210Wheel) (Nat.div (lowmask16 size) (lowmask16 210))
def mask12 : ℕ := Nat.mul 4095 ones16
def mask14E : ℕ := Nat.mul 16383 ones16
def flatEC0 : ℕ := Nat.mul 336 ones16
def flatEC1 : ℕ := Nat.mul 357 ones16
def flatEC2 : ℕ := Nat.mul 378 ones16
def flatEC3 : ℕ := Nat.mul 399 ones16
def flatEC4 : ℕ := Nat.mul 420 ones16
def flatEC5 : ℕ := Nat.mul 473 ones16
def flatECap0 : ℕ := Nat.mul 1900 ones16
def flatECap1 : ℕ := Nat.mul 1500 ones16
def flatECap2 : ℕ := Nat.mul 1150 ones16
def flatECap3 : ℕ := Nat.mul 860 ones16
def flatECap4 : ℕ := Nat.mul 700 ones16
def flatECap5 : ℕ := Nat.mul 500 ones16

def layer4 (p : ℕ) : ℕ :=
  let cnt := Nat.add (Nat.div size p) 2
  bif Nat.ble p 512 then
    Nat.div (lowmask4 (Nat.mul cnt p)) (lowmask4 p)
  else
    repeat4 p 7 cnt

def mkELays (L : List ℕ) : List (ℕ × ℕ) := L.map (fun p => (p, layer4 p))

def sumELays (m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, lay) :: rest =>
    Nat.add (Nat.shiftRight lay (Nat.mul 4 (Nat.add (Nat.mod m p) 1))) (sumELays m rest)

def costEVec (lays : List (ℕ × ℕ)) (m : ℕ) : ℕ :=
  let cnt4 := Nat.land (sumELays m lays) (lowmask4 size)
  let cnt16 := expand4to16 cnt4
  Nat.add eWheelVec (Nat.mul 105 cnt16)

/-! ## Untrusted forward scan proposer and verified local transition checks -/

def scanFwdCapE (p v : ℕ) : ℕ → ℕ × ℕ
  | 0 => (pos16 p v, pos16 v p)
  | k + 1 =>
    let z := scanFwdCapE p v k
    let x := pushL z.1 (Nat.shiftLeft 1 k)
    let y := pushL z.2 (Nat.shiftLeft 1 k)
    let b := Nat.add y (pos16 z.2 x)
    (Nat.add z.1 (pos16 x z.2), Nat.sub mask14E (pos16 mask14E b))

def guessE (fC depth y0 cost : ℕ) : ℕ :=
  Nat.land (scanFwdCapE (Nat.add cost y0) fC depth).1 mask12

def eCheck (fC fCap depth y0 cost : ℕ) : Bool × ℕ :=
  let y := guessE fC depth y0 cost
  let ok := higher16 fCap y &&
    higher16 (Nat.add y fC) (Nat.add (prevWith y0 y) cost)
  (ok, lastCell y)

def eStepPre (lays : List (ℕ × ℕ)) (m : ℕ) (st : EState) : Bool × EState :=
  let cost := costEVec lays m
  let r0 := eCheck flatEC0 flatECap0 7 st.y0 cost
  let r1 := eCheck flatEC1 flatECap1 6 st.y1 cost
  let r2 := eCheck flatEC2 flatECap2 6 st.y2 cost
  let r3 := eCheck flatEC3 flatECap3 5 st.y3 cost
  let r4 := eCheck flatEC4 flatECap4 5 st.y4 cost
  let r5 := eCheck flatEC5 flatECap5 4 st.y5 cost
  let ok := r0.1 && r1.1 && r2.1 && r3.1 && r4.1 && r5.1
  (ok, ⟨r0.2, r1.2, r2.2, r3.2, r4.2, r5.2⟩)

def eRunAux (lays : List (ℕ × ℕ)) (a : ℕ) : ℕ → EState → Bool × EState
  | 0, st => (true, st)
  | k + 1, st =>
    let r := eRunAux lays a k st
    bif r.1 then eStepPre lays (Nat.mul (Nat.add a k) size) r.2 else (false, r.2)

def eRunChunk (a k : ℕ) (s0 s1 : EState) : Bool :=
  let r := eRunAux (mkELays primes16384) a k s0
  r.1 && s1.eqb r.2

/-! ## Inductive chain predicate and chunk composition -/

def EChain : ℕ → ℕ → EState → EState → Prop
  | _, 0, s0, s1 => s0 = s1
  | a, k + 1, s0, s2 =>
    ∃ s1, EChain a k s0 s1 ∧ eStepPre (mkELays primes16384) ((a + k) * size) s1 = (true, s2)

lemma eChain_of_runAux {a k : ℕ} {s0 s1 : EState}
    (h : eRunAux (mkELays primes16384) a k s0 = (true, s1)) : EChain a k s0 s1 := by
  induction k generalizing s1 with
  | zero =>
    simp only [eRunAux, Prod.mk.injEq, true_and] at h
    exact h
  | succ k ih =>
    simp only [eRunAux] at h
    cases hr : eRunAux (mkELays primes16384) a k s0 with
    | mk ok sm =>
      rw [hr] at h
      cases ok with
      | false => simp at h
      | true =>
        simp only [cond_true] at h
        exact ⟨sm, ih hr, h⟩

lemma eChain_of_chunk {a k : ℕ} {s0 s1 : EState}
    (h : eRunChunk a k s0 s1 = true) : EChain a k s0 s1 := by
  unfold eRunChunk at h
  cases hr : eRunAux (mkELays primes16384) a k s0 with
  | mk ok sf =>
    rw [hr, Bool.and_eq_true, EState.eqb_iff] at h
    rcases h with ⟨rfl, rfl⟩
    exact eChain_of_runAux hr

lemma eChain_trans {a k1 k2 : ℕ} {s0 s1 s2 : EState}
    (h1 : EChain a k1 s0 s1) (h2 : EChain (a + k1) k2 s1 s2) :
    EChain a (k1 + k2) s0 s2 := by
  induction k2 generalizing s2 with
  | zero =>
    simp only [EChain] at h2
    subst h2; exact h1
  | succ k2 ih =>
    obtain ⟨sm, hm, hstep⟩ := h2
    rw [show k1 + (k2 + 1) = (k1 + k2) + 1 by omega]
    exact ⟨sm, ih hm, by rwa [add_assoc] at hstep⟩

/-! ## Fast linear verification of `primes16384` -/

def primorial127 : ℕ :=
  2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71*73*79*83*89*97*101*103*107*109*113*127

private def smallPrimes127 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127]

private def isPrime8To16384 (n : ℕ) : Bool :=
  bif Nat.ble n 127 then smallPrimes127.contains n
  else Nat.beq (Nat.gcd n primorial127) 1

private def checkExactList (cur : ℕ) : ℕ → List ℕ → Bool
  | 0, L => L.isEmpty
  | rem + 1, L =>
    bif isPrime8To16384 cur then
      match L with
      | p :: rest => Nat.beq p cur && checkExactList (Nat.add cur 1) rem rest
      | [] => false
    else
      checkExactList (Nat.add cur 1) rem L

private lemma primorial127_dvd_of_prime_le {q : ℕ} (hq : q.Prime) (hle : q ≤ 127) :
    q ∣ primorial127 := by
  have hc : ∀ i : Fin 128, i.val.Prime → i.val ∣ primorial127 := by decide +kernel
  exact hc ⟨q, by omega⟩ hq

private lemma primorial127_dvd_fact127 : primorial127 ∣ (127).factorial := by
  decide +kernel

private lemma isPrime8To16384_iff {n : ℕ} (hlo : 7 < n) (hhi : n ≤ 16384) :
    isPrime8To16384 n = true ↔ n.Prime := by
  unfold isPrime8To16384
  rw [Bool.cond_eq_ite]
  by_cases hle : n ≤ 127
  · rw [if_pos (Nat.ble_eq.mpr hle)]
    have hc : ∀ i : Fin 128, 7 < i.val → (smallPrimes127.contains i.val = true ↔ i.val.Prime) := by
      decide +kernel
    exact hc ⟨n, by omega⟩ hlo
  · rw [if_neg (by rw [Nat.ble_eq]; exact hle), Nat.beq_eq]
    constructor
    · intro hg
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_le128 : n.minFac ≤ 128 := by
        by_contra! hgt
        have := Nat.mul_le_mul hgt hgt
        rw [sq] at hsq; omega
      have hmf_le127 : n.minFac ≤ 127 := by
        rcases hmf_le128.eq_or_lt with h128 | hlt
        · rw [h128] at hmf_p; exact absurd hmf_p (by decide)
        · omega
      have hd1 : n.minFac ∣ n := Nat.minFac_dvd n
      have hd2 : n.minFac ∣ primorial127 := primorial127_dvd_of_prime_le hmf_p hmf_le127
      have hdg := Nat.dvd_gcd hd1 hd2
      rw [hg] at hdg
      exact hmf_p.not_dvd_one hdg
    · intro hp
      have hndvd : ∀ k : ℕ, k < n → ¬ n ∣ k.factorial := by
        intro k hk hd
        induction k with
        | zero => exact hp.not_dvd_one hd
        | succ k ih =>
          rw [Nat.factorial_succ] at hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · have := Nat.le_of_dvd (Nat.succ_pos k) h1; omega
          · exact ih (by omega) h2
      have hcop : n.Coprime (127).factorial :=
        hp.coprime_iff_not_dvd.mpr (hndvd 127 (by omega))
      exact (hcop.coprime_dvd_right primorial127_dvd_fact127).gcd_eq_one

private lemma checkExactList_sound {cur rem : ℕ} {L : List ℕ}
    (h : checkExactList cur rem L = true) :
    L.Pairwise (· < ·) ∧
    (∀ p ∈ L, cur ≤ p ∧ p < cur + rem ∧ isPrime8To16384 p = true) ∧
    (∀ p, cur ≤ p → p < cur + rem → isPrime8To16384 p = true → p ∈ L) := by
  induction rem generalizing cur L with
  | zero =>
    simp only [checkExactList, List.isEmpty_iff] at h
    subst h
    exact ⟨List.Pairwise.nil, by simp, fun p h1 h2 _ => by omega⟩
  | succ rem ih =>
    simp only [checkExactList] at h
    cases hc : isPrime8To16384 cur with
    | false =>
      rw [hc, cond_false] at h
      obtain ⟨hpw, hmem, hcov⟩ := ih h
      refine ⟨hpw, fun p hp => ?_, fun p h1 h2 hp => ?_⟩
      · obtain ⟨a, b, c⟩ := hmem p hp
        change cur + 1 ≤ p at a; change p < cur + 1 + rem at b
        exact ⟨by omega, by omega, c⟩
      · have hne : p ≠ cur := fun he => by subst he; rw [hc] at hp; cases hp
        exact hcov p (by change cur + 1 ≤ p; omega) (by change p < cur + 1 + rem; omega) hp
    | true =>
      rw [hc, cond_true] at h
      cases L with
      | nil => simp at h
      | cons x rest =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨hpw, hmem, hcov⟩ := ih hrest
        refine ⟨List.pairwise_cons.mpr ⟨fun y hy => (by have h1 := (hmem y hy).1; change x + 1 ≤ y at h1; omega), hpw⟩,
          fun p hp => ?_, fun p h1 h2 hp => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hy
          · exact ⟨le_rfl, by omega, hc⟩
          · obtain ⟨a, b, c⟩ := hmem p hy
            change x + 1 ≤ p at a; change p < x + 1 + rem at b
            exact ⟨by omega, by omega, c⟩
        · rcases h1.eq_or_lt with rfl | hgt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hcov p (by change x + 1 ≤ p; omega) (by change p < x + 1 + rem; omega) hp)

set_option maxRecDepth 65536 in
private lemma primes16384_exact_check : checkExactList 8 16377 primes16384 = true := by
  decide +kernel

lemma primes16384_nodup : primes16384.Nodup :=
  (checkExactList_sound primes16384_exact_check).1.imp fun h => ne_of_lt h

lemma primes16384_spec {p : ℕ} (hp : p ∈ primes16384) : p.Prime ∧ 7 < p ∧ p ≤ 16384 := by
  obtain ⟨h1, h2, h3⟩ := (checkExactList_sound primes16384_exact_check).2.1 p hp
  exact ⟨(isPrime8To16384_iff (by omega) (by omega)).mp h3, by omega, by omega⟩

lemma primes16384_cover {p : ℕ} (hp : p.Prime) (hlo : 7 < p) (hhi : p ≤ 16384) :
    p ∈ primes16384 :=
  (checkExactList_sound primes16384_exact_check).2.2 p (by omega) (by omega)
    ((isPrime8To16384_iff hlo hhi).mpr hp)

/-! ## Soundness of 4-bit layers, `expand4to16`, and verified inequalities -/

def hitP (l p : ℕ) : ℕ := if p ∣ l then 1 else 0
def omega16384 (l : ℕ) : ℕ := (primes16384.map (hitP l)).sum
def eWheelVal (l : ℕ) : ℕ := cell (packWheelE e210Wheel) ((l - 1) % 210)
def costE (l : ℕ) : ℕ := eWheelVal l + 105 * omega16384 l

lemma omega16384_le_eight {l : ℕ} (hl : 1 ≤ l) (hu : l ≤ 4800 * size) :
    omega16384 l ≤ 8 := by
  have hsub : primes16384.toFinset.filter (· ∣ l) ⊆ l.primeFactors.filter (7 < ·) := by
    intro p hp
    simp only [Finset.mem_filter, List.mem_toFinset] at hp ⊢
    obtain ⟨hpr, hgt, _⟩ := primes16384_spec hp.1
    exact ⟨Nat.mem_primeFactors.mpr ⟨hpr, hp.2, by omega⟩, hgt⟩
  have hcard : (l.primeFactors.filter (7 < ·)).card ≤ 8 := by
    set S := l.primeFactors.filter (7 < ·)
    have h11 : ∀ p ∈ S, 11 ≤ p := fun p hp => by
      obtain ⟨hpr, hgt⟩ := Finset.mem_filter.mp hp
      have hp' := Nat.prime_of_mem_primeFactors hpr
      by_contra! hlt
      interval_cases p <;> exact absurd hp' (by decide)
    have he : 11 ^ S.card ≤ l := by
      calc 11 ^ S.card = ∏ _p ∈ S, (11 : ℕ) := by simp
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' h11
        _ ≤ ∏ p ∈ l.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
              (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).pos)
        _ ≤ l := Nat.le_of_dvd hl (Nat.prod_primeFactors_dvd l)
    by_contra! h9
    have hc := (Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h9).trans (he.trans hu)
    exact (by decide : ¬ (11 : ℕ) ^ 9 ≤ 4800 * size) hc
  have heq : omega16384 l = (primes16384.toFinset.filter (· ∣ l)).card := by
    rw [omega16384, ← List.sum_toFinset _ primes16384_nodup]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rfl
  rw [heq]
  exact (Finset.card_le_card hsub).trans hcard

private lemma layer4_eq_copies4 {p : ℕ} (hp : 0 < p) :
    layer4 p = copies4 p (size / p + 2) := by
  unfold layer4
  rw [Bool.cond_eq_ite]
  by_cases h : p ≤ 512
  · rw [if_pos (Nat.ble_eq.mpr h)]; rfl
  · rw [if_neg (by rw [Nat.ble_eq]; exact h)]
    change repeat4 p 7 (size / p + 2) = _
    exact repeat4_correct hp _ _

private lemma partE_cell4 {p i : ℕ} (m : ℕ) (hp : 0 < p) (hi : i < size) :
    cell4 (Nat.shiftRight (layer4 p) (Nat.mul 4 (Nat.add (Nat.mod m p) 1))) i =
      hitP (m + i + 1) p := by
  have h : m % p + 1 + i < (size / p + 2) * p := by
    have := Nat.mod_add_div size p
    have h1 := Nat.mod_lt m hp
    have h2 := Nat.mod_lt size hp
    rw [add_mul, mul_comm (size / p)]
    omega
  rw [cell4_shift, layer4_eq_copies4 hp]
  change cell4 (copies4 p (size / p + 2)) (m % p + 1 + i) = _
  rw [rep4_cell hp h, add_assoc, Nat.mod_add_mod,
    add_comm 1 i, ← add_assoc, hitP]
  simp only [Nat.dvd_iff_mod_eq_zero]

private lemma sumELays_cell4 {L : List ℕ} {m : ℕ}
    (hL : ∀ p ∈ L, 0 < p)
    (hbound : ∀ j < size, (L.map (hitP (m + j + 1))).sum ≤ 8)
    {i : ℕ} (hi : i < size) :
    cell4 (sumELays m (mkELays L)) i = (L.map (hitP (m + i + 1))).sum := by
  induction L generalizing i with
  | nil => simp [cell4, sumELays, mkELays]
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, mkELays, sumELays] at hbound ⊢
    have hp : 0 < p := hL p List.mem_cons_self
    have hq : ∀ q ∈ L, 0 < q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hbound' : ∀ j < size, (L.map (hitP (m + j + 1))).sum ≤ 8 := fun j hj => by
      have := hbound j hj; omega
    change cell4 (Nat.shiftRight (layer4 p) (Nat.mul 4 (Nat.add (Nat.mod m p) 1)) +
      sumELays m (mkELays L)) i = _
    rw [cell4_add, partE_cell4 m hp hi, ih hq hbound' hi]
    intro j hj
    have hh := hj.trans_lt hi
    rw [partE_cell4 m hp hh, ih hq hbound' hh]
    have := hbound j hh
    omega

set_option maxRecDepth 16384 in
lemma eWheelVec_cell {m i : ℕ} (hm : 210 ∣ m) (hi : i < size) :
    cell eWheelVec i = eWheelVal (m + i + 1) ∧ cell eWheelVec i ≤ 318 := by
  have hb : packWheelE e210Wheel < 65536 ^ 210 := by decide +kernel
  have h := rep16_cell (k := 210) (n := 286) (x := packWheelE e210Wheel) (i := i)
    (by decide) hb (by rw [show 286 * 210 = size by decide]; exact hi)
  rw [copies16, show 286 * 210 = size by decide] at h
  have hh : ∀ j : Fin 210, cell (packWheelE e210Wheel) j.val ≤ 318 := by decide +kernel
  have he : (m + i + 1 - 1) % 210 = i % 210 := by
    rw [Nat.add_sub_cancel, Nat.add_mod, Nat.mod_eq_zero_of_dvd hm, zero_add, Nat.mod_mod]
  unfold eWheelVal
  rw [he]
  unfold eWheelVec
  change cell (packWheelE e210Wheel * (lowmask16 size / lowmask16 210)) i = _ ∧
    cell (packWheelE e210Wheel * (lowmask16 size / lowmask16 210)) i ≤ 318
  rw [h]
  exact ⟨rfl, hh ⟨i % 210, Nat.mod_lt _ (by decide)⟩⟩

lemma costEVec_cell {m i : ℕ} (hm : 210 ∣ m) (hmu : m + size ≤ 4800 * size) (hi : i < size) :
    cell (costEVec (mkELays primes16384) m) i = costE (m + i + 1) ∧
    cell (costEVec (mkELays primes16384) m) i ≤ 1158 := by
  have hpos : ∀ p ∈ primes16384, 0 < p := fun p hp => (primes16384_spec hp).1.pos
  have hbd : ∀ j < size, (primes16384.map (hitP (m + j + 1))).sum ≤ 8 := fun j hj =>
    omega16384_le_eight (by omega) (by omega)
  set cnt4 := Nat.land (sumELays m (mkELays primes16384)) (lowmask4 size)
  have hcnt4_lt : cnt4 < 16 ^ 65536 := by
    have h1 : cnt4 ≤ lowmask4 size := Nat.and_le_right
    have h2 : lowmask4 size < 16 ^ size := by
      rw [lowmask4_eq]
      exact Nat.sub_lt (Nat.pow_pos (Nat.zero_lt_succ 15)) Nat.one_pos
    have h3 : (16 : ℕ) ^ size ≤ (16 : ℕ) ^ 65536 :=
      Nat.pow_le_pow_right (Nat.zero_lt_succ 15) (show size ≤ 65536 by decide)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hcnt4_cell : ∀ j < size, cell4 cnt4 j = omega16384 (m + j + 1) := fun j hj => by
    dsimp only [cnt4]
    rw [cell4_land, mask4_cell hj, sumELays_cell4 hpos hbd hj]
    have h15 : (primes16384.map (hitP (m + j + 1))).sum < 16 := (hbd j hj).trans_lt (by decide)
    rw [show (15 : ℕ) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by simpa using h15)
  have hcnt16_cell : ∀ j < size, cell (expand4to16 cnt4) j = omega16384 (m + j + 1) := fun j hj => by
    rw [expand4to16_cell hcnt4_lt (hj.trans (by decide : size < 65536)), hcnt4_cell j hj]
  have hmul105 : ∀ j < size, cell (Nat.mul 105 (expand4to16 cnt4)) j = 105 * omega16384 (m + j + 1) ∧
      cell (Nat.mul 105 (expand4to16 cnt4)) j ≤ 840 := fun j hj => by
    change cell (105 * expand4to16 cnt4) j = _ ∧ cell (105 * expand4to16 cnt4) j ≤ 840
    rw [cell_mul_const]
    · rw [hcnt16_cell j hj]; have h8 : omega16384 (m + j + 1) ≤ 8 := hbd j hj; exact ⟨rfl, by omega⟩
    · intro r hr; rw [hcnt16_cell r (hr.trans_lt hj)]; have h8 : omega16384 (m + r + 1) ≤ 8 := hbd r (hr.trans_lt hj); omega
  unfold costEVec
  change cell (eWheelVec + Nat.mul 105 (expand4to16 cnt4)) i = _ ∧
    cell (eWheelVec + Nat.mul 105 (expand4to16 cnt4)) i ≤ 1158
  rw [cell_add, (eWheelVec_cell hm hi).1, (hmul105 i hi).1]
  · have h1 := (eWheelVec_cell hm hi).2
    have h2 := (hmul105 i hi).2
    rw [(eWheelVec_cell hm hi).1] at h1
    rw [(hmul105 i hi).1] at h2
    exact ⟨rfl, by omega⟩
  · intro r hr
    have hr' := hr.trans_lt hi
    have h1 := (eWheelVec_cell hm hr').2
    have h2 := (hmul105 r hr').2
    omega

private lemma eCheck_sound {C cap depth y0 cost y1 : ℕ}
    (hC : C ≤ 500) (hcap : cap ≤ 2000) (hy0 : y0 ≤ cap)
    (hcost : ∀ i < size, cell cost i ≤ 1200)
    (hok : eCheck (Nat.mul C ones16) (Nat.mul cap ones16) depth y0 cost = (true, y1)) :
    let y := guessE (Nat.mul C ones16) depth y0 cost
    y1 = cell y (size - 1) ∧
    (∀ i < size, cell y i ≤ cap ∧
      cell (prevWith y0 y) i + cell cost i ≤ cell y i + C) := by
  unfold eCheck at hok
  simp only [Prod.mk.injEq, Bool.and_eq_true] at hok
  obtain ⟨⟨hcp, htr⟩, hy1⟩ := hok
  set y := guessE (Nat.mul C ones16) depth y0 cost
  have hy_raw : ∀ i < size, cell y i ≤ 4095 := fun i hi => by
    dsimp only [y, guessE]
    rw [cell_land, show cell mask12 i = 4095 from flat16_cell hi (by decide)]
    exact Nat.and_le_right
  have hy_cap : ∀ i < size, cell y i ≤ cap := fun i hi => by
    have h1 := high16_ok (fun j hj => by rw [flat16_cell hj (by omega)]; omega)
      (fun j hj => (hy_raw j hj).trans_lt (by decide)) hcp hi
    rwa [flat16_cell hi (by omega)] at h1
  have hpy_cap : ∀ i < size, cell (prevWith y0 y) i ≤ cap := fun i hi => by
    rw [prevWith_cell (by omega) hi]
    split; · exact hy0
    · exact hy_cap _ (by omega)
  refine ⟨by rw [← hy1, lastCell_eq], fun i hi => ⟨hy_cap i hi, ?_⟩⟩
  have hlhs : ∀ j < size, cell (Nat.add y (Nat.mul C ones16)) j = cell y j + C := fun j hj => by
    change cell (y + Nat.mul C ones16) j = _
    rw [cell_add, flat16_cell hj (by omega)]
    intro r hr
    rw [flat16_cell (hr.trans_lt hj) (by omega)]
    have := hy_cap r (hr.trans_lt hj); omega
  have hrhs : ∀ j < size, cell (Nat.add (prevWith y0 y) cost) j =
      cell (prevWith y0 y) j + cell cost j := fun j hj => by
    change cell (prevWith y0 y + cost) j = _
    rw [cell_add]
    intro r hr
    have := hpy_cap r (hr.trans_lt hj); have := hcost r (hr.trans_lt hj); omega
  have hle := high16_ok
    (fun j hj => by rw [hlhs j hj]; have := hy_cap j hj; omega)
    (fun j hj => by rw [hrhs j hj]; have := hpy_cap j hj; have := hcost j hj; omega)
    htr hi
  rw [hlhs i hi, hrhs i hi] at hle
  exact hle

/-! ## Global endpoint carry sequences extracted from a verified `EChain` -/

def eTileInState (t : ℕ) : EState :=
  (eRunAux (mkELays primes16384) 0 t eStateInit).2

lemma eRunAux_of_eChain {k : ℕ} {st : EState}
    (h : EChain 0 k eStateInit st) :
    eRunAux (mkELays primes16384) 0 k eStateInit = (true, st) := by
  induction k generalizing st with
  | zero =>
    simp only [EChain] at h
    rw [eRunAux, h]
  | succ k ih =>
    obtain ⟨sm, hm, hstep⟩ := h
    rw [eRunAux, ih hm]
    have hmul : Nat.mul (Nat.add 0 k) size = (0 + k) * size := rfl
    simp only [cond_true, hmul]
    exact hstep

lemma eStep_at_tile {K t : ℕ} {stK : EState}
    (hc : EChain 0 K eStateInit stK) (ht : t < K) :
    eStepPre (mkELays primes16384) (t * size) (eTileInState t) = (true, eTileInState (t + 1)) := by
  have hall : ∀ m stM, EChain 0 m eStateInit stM → ∀ n ≤ m, ∃ st, EChain 0 n eStateInit st := by
    intro m
    induction m with
    | zero =>
      intro stM hm n hn
      have : n = 0 := by omega
      subst this; exact ⟨eStateInit, rfl⟩
    | succ m ih =>
      intro stM hm n hn
      rcases Nat.eq_or_lt_of_le hn with rfl | hlt
      · exact ⟨stM, hm⟩
      · obtain ⟨sm, hsm, _⟩ := hm
        exact ih sm hsm n (by omega)
  obtain ⟨st1, hst1⟩ := hall K stK hc (t + 1) (by omega)
  have hr1 := eRunAux_of_eChain hst1
  obtain ⟨st0, hst0, hstep⟩ := hst1
  have hr0 := eRunAux_of_eChain hst0
  have h0 : eTileInState t = st0 := by simp [eTileInState, hr0]
  have h1 : eTileInState (t + 1) = st1 := by simp [eTileInState, hr1]
  rw [h0, h1]
  simpa only [zero_add] using hstep

def eTileCost (t : ℕ) : ℕ := costEVec (mkELays primes16384) (t * size)

def eTileY (t : ℕ) : Fin 6 → ℕ
  | ⟨0, _⟩ => guessE flatEC0 7 (eTileInState t).y0 (eTileCost t)
  | ⟨1, _⟩ => guessE flatEC1 6 (eTileInState t).y1 (eTileCost t)
  | ⟨2, _⟩ => guessE flatEC2 6 (eTileInState t).y2 (eTileCost t)
  | ⟨3, _⟩ => guessE flatEC3 5 (eTileInState t).y3 (eTileCost t)
  | ⟨4, _⟩ => guessE flatEC4 5 (eTileInState t).y4 (eTileCost t)
  | ⟨5, _⟩ => guessE flatEC5 4 (eTileInState t).y5 (eTileCost t)

def carryE (k : Fin 6) (j : ℕ) : ℕ :=
  cell (prevWith ((eTileInState (j / size)).get k) (eTileY (j / size) k)) (j % size)

private lemma eStep_sound {t : ℕ} (ht4800 : t < 4800)
    (hvalid : (eTileInState t).valid)
    (hstep : eStepPre (mkELays primes16384) (t * size) (eTileInState t) = (true, eTileInState (t + 1))) :
    (eTileInState (t + 1)).valid ∧
    (∀ k : Fin 6, (eTileInState (t + 1)).get k = cell (eTileY t k) (size - 1)) ∧
    (∀ r < size, ∀ k : Fin 6,
      cell (eTileY t k) r ≤ eCap k ∧
      cell (prevWith ((eTileInState t).get k) (eTileY t k)) r + costE (t * size + r + 1) ≤
        cell (eTileY t k) r + eSlope k) := by
  have hm210 : 210 ∣ t * size := dvd_mul_of_dvd_right (by decide : 210 ∣ size) t
  have hmu : t * size + size ≤ 4800 * size := by
    have : t + 1 ≤ 4800 := ht4800
    nlinarith
  have hcost : ∀ r < size, cell (eTileCost t) r = costE (t * size + r + 1) ∧
      cell (eTileCost t) r ≤ 1200 := fun r hr => by
    dsimp only [eTileCost]
    have h := costEVec_cell hm210 hmu hr
    exact ⟨h.1, by omega⟩
  unfold eStepPre at hstep
  simp only [Prod.mk.injEq, Bool.and_eq_true] at hstep
  obtain ⟨⟨⟨⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hst_eq⟩ := hstep
  set st := eTileInState t
  set st' := eTileInState (t + 1)
  set c := eTileCost t
  have hr0' : (eCheck flatEC0 flatECap0 7 st.y0 c).1 = true := hr0
  have hr1' : (eCheck flatEC1 flatECap1 6 st.y1 c).1 = true := hr1
  have hr2' : (eCheck flatEC2 flatECap2 6 st.y2 c).1 = true := hr2
  have hr3' : (eCheck flatEC3 flatECap3 5 st.y3 c).1 = true := hr3
  have hr4' : (eCheck flatEC4 flatECap4 5 st.y4 c).1 = true := hr4
  have hr5' : (eCheck flatEC5 flatECap5 4 st.y5 c).1 = true := hr5
  have hst_eq' : EState.mk
      (eCheck flatEC0 flatECap0 7 st.y0 c).2 (eCheck flatEC1 flatECap1 6 st.y1 c).2
      (eCheck flatEC2 flatECap2 6 st.y2 c).2 (eCheck flatEC3 flatECap3 5 st.y3 c).2
      (eCheck flatEC4 flatECap4 5 st.y4 c).2 (eCheck flatEC5 flatECap5 4 st.y5 c).2 = st' := hst_eq
  cases h0 : eCheck flatEC0 flatECap0 7 st.y0 c with | mk ok0 y0' =>
  cases h1 : eCheck flatEC1 flatECap1 6 st.y1 c with | mk ok1 y1' =>
  cases h2 : eCheck flatEC2 flatECap2 6 st.y2 c with | mk ok2 y2' =>
  cases h3 : eCheck flatEC3 flatECap3 5 st.y3 c with | mk ok3 y3' =>
  cases h4 : eCheck flatEC4 flatECap4 5 st.y4 c with | mk ok4 y4' =>
  cases h5 : eCheck flatEC5 flatECap5 4 st.y5 c with | mk ok5 y5' =>
  rw [h0] at hr0' hst_eq'; rw [h1] at hr1' hst_eq'; rw [h2] at hr2' hst_eq'
  rw [h3] at hr3' hst_eq'; rw [h4] at hr4' hst_eq'; rw [h5] at hr5' hst_eq'
  dsimp only at hr0' hr1' hr2' hr3' hr4' hr5' hst_eq'
  subst hr0'; subst hr1'; subst hr2'; subst hr3'; subst hr4'; subst hr5'
  have hb0 := eCheck_sound (by decide) (by decide) hvalid.1 (fun r hr => (hcost r hr).2) h0
  have hb1 := eCheck_sound (by decide) (by decide) hvalid.2.1 (fun r hr => (hcost r hr).2) h1
  have hb2 := eCheck_sound (by decide) (by decide) hvalid.2.2.1 (fun r hr => (hcost r hr).2) h2
  have hb3 := eCheck_sound (by decide) (by decide) hvalid.2.2.2.1 (fun r hr => (hcost r hr).2) h3
  have hb4 := eCheck_sound (by decide) (by decide) hvalid.2.2.2.2.1 (fun r hr => (hcost r hr).2) h4
  have hb5 := eCheck_sound (by decide) (by decide) hvalid.2.2.2.2.2 (fun r hr => (hcost r hr).2) h5
  have hlast : size - 1 < size := by decide
  have hst_e : ∀ k : Fin 6, st'.get k = cell (eTileY t k) (size - 1) := by
    intro ⟨k, hk⟩
    have hx0 := congrArg EState.y0 hst_eq'; have hx1 := congrArg EState.y1 hst_eq'
    have hx2 := congrArg EState.y2 hst_eq'; have hx3 := congrArg EState.y3 hst_eq'
    have hx4 := congrArg EState.y4 hst_eq'; have hx5 := congrArg EState.y5 hst_eq'
    match k, hk with
    | 0, _ => simpa [EState.get, eTileY, flatEC0] using hx0.symm.trans hb0.1
    | 1, _ => simpa [EState.get, eTileY, flatEC1] using hx1.symm.trans hb1.1
    | 2, _ => simpa [EState.get, eTileY, flatEC2] using hx2.symm.trans hb2.1
    | 3, _ => simpa [EState.get, eTileY, flatEC3] using hx3.symm.trans hb3.1
    | 4, _ => simpa [EState.get, eTileY, flatEC4] using hx4.symm.trans hb4.1
    | 5, _ => simpa [EState.get, eTileY, flatEC5] using hx5.symm.trans hb5.1
  refine ⟨?_, hst_e, fun r hr ⟨k, hk⟩ => ?_⟩
  · refine ⟨
      by rw [show st'.y0 = st'.get ⟨0, by decide⟩ from rfl, hst_e ⟨0, by decide⟩]; exact (hb0.2 _ hlast).1,
      by rw [show st'.y1 = st'.get ⟨1, by decide⟩ from rfl, hst_e ⟨1, by decide⟩]; exact (hb1.2 _ hlast).1,
      by rw [show st'.y2 = st'.get ⟨2, by decide⟩ from rfl, hst_e ⟨2, by decide⟩]; exact (hb2.2 _ hlast).1,
      by rw [show st'.y3 = st'.get ⟨3, by decide⟩ from rfl, hst_e ⟨3, by decide⟩]; exact (hb3.2 _ hlast).1,
      by rw [show st'.y4 = st'.get ⟨4, by decide⟩ from rfl, hst_e ⟨4, by decide⟩]; exact (hb4.2 _ hlast).1,
      by rw [show st'.y5 = st'.get ⟨5, by decide⟩ from rfl, hst_e ⟨5, by decide⟩]; exact (hb5.2 _ hlast).1⟩
  · match k, hk with
    | 0, _ => simpa [eCap, eSlope, eTileY, EState.get, flatEC0, (hcost r hr).1] using hb0.2 r hr
    | 1, _ => simpa [eCap, eSlope, eTileY, EState.get, flatEC1, (hcost r hr).1] using hb1.2 r hr
    | 2, _ => simpa [eCap, eSlope, eTileY, EState.get, flatEC2, (hcost r hr).1] using hb2.2 r hr
    | 3, _ => simpa [eCap, eSlope, eTileY, EState.get, flatEC3, (hcost r hr).1] using hb3.2 r hr
    | 4, _ => simpa [eCap, eSlope, eTileY, EState.get, flatEC4, (hcost r hr).1] using hb4.2 r hr
    | 5, _ => simpa [eCap, eSlope, eTileY, EState.get, flatEC5, (hcost r hr).1] using hb5.2 r hr

lemma eTileInState_valid {K t : ℕ} {stK : EState} (hK : K ≤ 4800)
    (hc : EChain 0 K eStateInit stK) (ht : t ≤ K) :
    (eTileInState t).valid := by
  induction t with
  | zero => simpa [eTileInState, eRunAux] using eStateInit_valid
  | succ t ih =>
    exact (eStep_sound (by omega) (ih (by omega)) (eStep_at_tile hc (by omega))).1

private lemma eCap_lt (k : Fin 6) : eCap k < 65536 := by
  fin_cases k <;> decide

private lemma eTile_next_eq {K j : ℕ} {stK : EState} (hK : K ≤ 4800)
    (hc : EChain 0 K eStateInit stK) (hj : j < K * size) (k : Fin 6) :
    carryE k (j + 1) = cell (eTileY (j / size) k) (j % size) := by
  have hsize : 0 < size := by decide
  have htK : j / size < K := (Nat.div_lt_iff_lt_mul hsize).mpr hj
  have hr : j % size < size := Nat.mod_lt j hsize
  have hst := eStep_sound (by omega) (eTileInState_valid hK hc htK.le) (eStep_at_tile hc htK)
  have hval_t1 := hst.1
  have hvalid_cap : (eTileInState (j / size + 1)).get k ≤ eCap k := by
    fin_cases k
    · exact hval_t1.1
    · exact hval_t1.2.1
    · exact hval_t1.2.2.1
    · exact hval_t1.2.2.2.1
    · exact hval_t1.2.2.2.2.1
    · exact hval_t1.2.2.2.2.2
  have hvalid_cap_t : (eTileInState (j / size)).get k ≤ eCap k := by
    have hv := eTileInState_valid hK hc htK.le
    fin_cases k
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2.1
    · exact hv.2.2.2.2.1
    · exact hv.2.2.2.2.2
  have hcap_lt : eCap k < 65536 := eCap_lt k
  by_cases hlast : j % size + 1 < size
  · have hdm := Nat.div_add_mod j size
    have hd : (j + 1) / size = j / size := by
      have : j + 1 = size * (j / size) + (j % size + 1) := by omega
      rw [this, Nat.mul_add_div hsize, Nat.div_eq_of_lt hlast, add_zero]
    have hm : (j + 1) % size = j % size + 1 := by
      have : j + 1 = size * (j / size) + (j % size + 1) := by omega
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hlast]
    unfold carryE
    rw [hd, hm, prevWith_cell (by omega) hlast]
    simp
  · have hdm := Nat.div_add_mod j size
    have hr_eq : j % size = size - 1 := by omega
    have hj1 : j + 1 = size * (j / size + 1) := by
      rw [mul_add, mul_one]; omega
    have hd : (j + 1) / size = j / size + 1 := by
      rw [hj1, Nat.mul_div_cancel_left _ hsize]
    have hm : (j + 1) % size = 0 := by
      rw [hj1, Nat.mul_mod_right]
    unfold carryE
    rw [hd, hm, prevWith_cell (by omega) hsize]
    simp only [↓reduceIte, hr_eq]
    exact hst.2.1 k

theorem eTile_control {K j : ℕ} {stK : EState} (hK : K ≤ 4800)
    (hc : EChain 0 K eStateInit stK) (hj : j < K * size) (k : Fin 6) :
    carryE k j ≤ eCap k ∧
    carryE k j + costE (j + 1) ≤ carryE k (j + 1) + eSlope k := by
  have hsize : 0 < size := by decide
  have htK : j / size < K := (Nat.div_lt_iff_lt_mul hsize).mpr hj
  have hr : j % size < size := Nat.mod_lt j hsize
  have hj_eq : j / size * size + j % size = j := by
    have := Nat.div_add_mod j size; rw [mul_comm]; exact this
  have hst := eStep_sound (by omega) (eTileInState_valid hK hc htK.le) (eStep_at_tile hc htK)
  have hvalid_cap_t : (eTileInState (j / size)).get k ≤ eCap k := by
    have hv := eTileInState_valid hK hc htK.le
    fin_cases k
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2.1
    · exact hv.2.2.2.2.1
    · exact hv.2.2.2.2.2
  have hcap_lt : eCap k < 65536 := eCap_lt k
  have hcj_le : carryE k j ≤ eCap k := by
    unfold carryE
    rw [prevWith_cell (by omega) hr]
    split
    · exact hvalid_cap_t
    · exact (hst.2.2 (j % size - 1) (by omega) k).1
  have hstep_r := (hst.2.2 (j % size) hr k).2
  rw [hj_eq] at hstep_r
  rw [eTile_next_eq hK hc hj k]
  exact ⟨hcj_le, hstep_r⟩

theorem eTile_end_bounds {K : ℕ} {stK : EState} (hK : K ≤ 4800)
    (hc : EChain 0 K eStateInit stK) (k : Fin 6) :
    carryE k (K * size) ≤ eCap k := by
  have hsize : 0 < size := by decide
  have hd : K * size / size = K := Nat.mul_div_cancel K hsize
  have hm : K * size % size = 0 := Nat.mul_mod_left K size
  have hv := eTileInState_valid hK hc le_rfl
  have hvalid_cap : (eTileInState K).get k ≤ eCap k := by
    fin_cases k
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2.1
    · exact hv.2.2.2.1
    · exact hv.2.2.2.2.1
    · exact hv.2.2.2.2.2
  have hcap_lt : eCap k < 65536 := eCap_lt k
  unfold carryE
  rw [hd, hm, prevWith_cell (by omega) hsize]
  simp only [↓reduceIte]
  exact hvalid_cap

end FareyThinV2

end EndTileMod

section EndSoundMod

open Finset
open scoped Classical

namespace FareyThinV2

/-! ## Section 1: Exact correspondence of `costE` with `E210 + omega_{11..16384}` -/

def omega16384F (ℓ : ℕ) : ℕ :=
  (ℓ.primeFactors.filter (fun p => 7 < p ∧ p ≤ 16384)).card

def sieveErr16384 (ℓ : ℕ) : ℝ :=
  FareyWide.E210 ℓ + (omega16384F ℓ : ℝ)

lemma sieveErr16384_nonneg (ℓ : ℕ) : 0 ≤ sieveErr16384 ℓ := by
  unfold sieveErr16384
  exact add_nonneg (FareyWide.E210_nonneg ℓ) (Nat.cast_nonneg _)

set_option maxRecDepth 16384 in
lemma eWheelVal_exact (i : ℕ) :
    (eWheelVal (i + 1) : ℝ) = 105 * FareyWide.E210 (i + 1) := by
  have hc : ∀ r : Fin 210, cell (packWheelE e210Wheel) r.val =
      FareyWide.e210N (Nat.gcd (r.val + 1) 210) := by decide +kernel
  have he : Nat.gcd (i % 210 + 1) 210 = Nat.gcd (i + 1) 210 := by
    rw [FareyWide.gcd_210_mod (i % 210 + 1), Nat.mod_add_mod, ← FareyWide.gcd_210_mod]
  have hw : cell (packWheelE e210Wheel) (i % 210) =
      FareyWide.e210N (Nat.gcd (i % 210 + 1) 210) :=
    hc ⟨i % 210, Nat.mod_lt _ (by decide)⟩
  rw [eWheelVal, Nat.add_sub_cancel, hw, he, FareyWide.E210]
  ring

lemma omega16384_eq_F {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : omega16384 ℓ = omega16384F ℓ := by
  have hset : primes16384.toFinset.filter (· ∣ ℓ) =
      ℓ.primeFactors.filter (fun p => 7 < p ∧ p ≤ 16384) := by
    ext p
    simp only [mem_filter, List.mem_toFinset, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd⟩
      obtain ⟨hpr, h7, h16⟩ := primes16384_spec hp
      exact ⟨⟨hpr, hd, by omega⟩, h7, h16⟩
    · rintro ⟨⟨hpr, hd, _⟩, h7, h16⟩
      exact ⟨primes16384_cover hpr h7 h16, hd⟩
  rw [omega16384, ← List.sum_toFinset _ primes16384_nodup, omega16384F, ← hset,
    card_eq_sum_ones, sum_filter]
  rfl

lemma costE_exact (i : ℕ) : (costE (i + 1) : ℝ) = 105 * sieveErr16384 (i + 1) := by
  unfold costE sieveErr16384
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, eWheelVal_exact, omega16384_eq_F (by omega)]
  ring

/-- Certified 6-slope interval sum bound on `sieveErr16384` from a verified `EChain`. -/
theorem endTile_interval_sum {K X : ℕ} {stK : EState} {u v : ℝ}
    (hK : K ≤ 4800) (hc : EChain 0 K eStateInit stK)
    (hX : X ≤ K * size) (huv : u ≤ v) (k : Fin 6) :
    ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v
      then sieveErr16384 (i + 1) else 0) ≤
    ((eSlope k : ℝ) / 105) * (v - u) + (((eCap k : ℝ) + (eSlope k : ℝ)) / 105) := by
  set a : ℕ := max 1 ⌈u⌉₊
  set b : ℕ := min X ⌊v⌋₊
  by_cases hab : a ≤ b
  · have hsub : ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v
        then sieveErr16384 (i + 1) else 0) ≤ ∑ ℓ ∈ Icc a b, sieveErr16384 ℓ := by
      rw [← sum_filter]
      have himg : ((range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v)).image
          (· + 1) ⊆ Icc a b := by
        intro ℓ hℓ
        rw [mem_image] at hℓ
        obtain ⟨i, hi, rfl⟩ := hℓ
        rw [mem_filter, mem_range] at hi
        rw [mem_Icc]
        refine ⟨max_le (by omega) (Nat.ceil_le.mpr hi.2.1),
          le_min (by omega) (Nat.le_floor hi.2.2)⟩
      have hbij : ∑ i ∈ (range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v),
          sieveErr16384 (i + 1) =
          ∑ ℓ ∈ ((range X).filter (fun i => u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v)).image (· + 1),
          sieveErr16384 ℓ :=
        (sum_image (fun _ _ _ _ h => Nat.succ_injective h)).symm
      rw [hbij]
      exact sum_le_sum_of_subset_of_nonneg himg (fun ℓ _ _ => sieveErr16384_nonneg ℓ)
    have ha1 : 1 ≤ a := le_max_left _ _
    have hbK : b ≤ K * size := (min_le_left _ _).trans hX
    have hshift : ∑ ℓ ∈ Icc a b, sieveErr16384 ℓ =
        ∑ j ∈ Ico (a - 1) b, sieveErr16384 (j + 1) := by
      refine sum_bij (fun ℓ _ => ℓ - 1) ?_ ?_ ?_ ?_
      · intro ℓ hℓ; rw [mem_Icc] at hℓ; rw [mem_Ico]; omega
      · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq; rw [mem_Icc] at hℓ₁ hℓ₂; omega
      · intro j hj; rw [mem_Ico] at hj; exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro ℓ hℓ; rw [mem_Icc] at hℓ; congr 1; omega
    have hstep : ∑ j ∈ Ico (a - 1) b, sieveErr16384 (j + 1) ≤
        ∑ j ∈ Ico (a - 1) b, (((eSlope k : ℝ) + ((carryE k (j + 1) : ℝ) - (carryE k j : ℝ))) / 105) := by
      refine sum_le_sum fun j hj => ?_
      have hjK : j < K * size := (mem_Ico.mp hj).2.trans_le hbK
      have hctl := (eTile_control hK hc hjK k).2
      have hctlR : (carryE k j : ℝ) + (costE (j + 1) : ℝ) ≤
          (carryE k (j + 1) : ℝ) + (eSlope k : ℝ) := by exact_mod_cast hctl
      rw [costE_exact] at hctlR
      linarith
    have htel : ∑ j ∈ Ico (a - 1) b, (((eSlope k : ℝ) + ((carryE k (j + 1) : ℝ) - (carryE k j : ℝ))) / 105) =
        ((eSlope k : ℝ) * ((b : ℝ) - (a : ℝ) + 1) + ((carryE k b : ℝ) - (carryE k (a - 1) : ℝ))) / 105 := by
      rw [← sum_div, sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul,
        sum_Ico_eq_sub _ (by omega : a - 1 ≤ b),
        sum_range_sub (fun j => (carryE k j : ℝ)) b,
        sum_range_sub (fun j => (carryE k j : ℝ)) (a - 1)]
      have hcard : ((b - (a - 1) : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
        have h1 : a - 1 ≤ b := by omega
        rw [Nat.cast_sub h1, Nat.cast_sub ha1, Nat.cast_one]
        ring
      rw [hcard]; ring
    have hcb : (carryE k b : ℝ) ≤ (eCap k : ℝ) := by
      rcases Nat.lt_or_eq_of_le hbK with hlt | heq
      · exact_mod_cast (eTile_control hK hc hlt k).1
      · rw [heq]; exact_mod_cast eTile_end_bounds hK hc k
    have hca : (0 : ℝ) ≤ (carryE k (a - 1) : ℝ) := Nat.cast_nonneg _
    have hu_le_a : u ≤ (a : ℝ) := (Nat.le_ceil u).trans (by exact_mod_cast le_max_right 1 ⌈u⌉₊)
    have hb_le_v : (b : ℝ) ≤ v := by
      have hv0 : 0 ≤ v := by
        have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha1.trans hab)
        have hbf : b ≤ ⌊v⌋₊ := min_le_right _ _
        by_contra! hvneg
        have : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      exact (by exact_mod_cast min_le_right X ⌊v⌋₊ : (b : ℝ) ≤ (⌊v⌋₊ : ℝ)).trans (Nat.floor_le hv0)
    have hba_le : (b : ℝ) - (a : ℝ) ≤ v - u := by linarith
    have hsl_nn : (0 : ℝ) ≤ (eSlope k : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hba_le hsl_nn
    linarith only [hsub, hshift, hstep, htel, hcb, hca, hmul]
  · have hzero : ∑ i ∈ range X, (if u ≤ ((i + 1 : ℕ) : ℝ) ∧ ((i + 1 : ℕ) : ℝ) ≤ v
        then sieveErr16384 (i + 1) else 0) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      have hlt : i < X := mem_range.mp hi
      have hge_a : a ≤ i + 1 := max_le (by omega) (Nat.ceil_le.mpr h1)
      have hle_b : i + 1 ≤ b := le_min (by omega) (Nat.le_floor h2)
      omega
    rw [hzero]
    have : 0 ≤ ((eSlope k : ℝ) / 105) * (v - u) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr huv)
    have : 0 ≤ (((eCap k : ℝ) + (eSlope k : ℝ)) / 105) := by positivity
    linarith

end FareyThinV2

end EndSoundMod

namespace FareyThinV2
open Finset

def EndpointBound (K : ℕ) : Prop :=
  ∀ (X : ℕ) (u v : ℝ) (k : Fin 6), X ≤ K * size → u ≤ v →
    (∑ i ∈ range X, if u ≤ ((i+1:ℕ):ℝ) ∧ ((i+1:ℕ):ℝ) ≤ v
      then sieveErr16384 (i+1) else 0) ≤
      (eSlope k : ℝ)/105*(v-u) + ((eCap k : ℝ) + (eSlope k : ℝ))/105

theorem endpointBound_eq : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H2 = EndpointBound 3840 := by
  have ha : (![336,357,378,399,420,473] : Fin 6 → ℕ) = eSlope := by
    funext k
    fin_cases k <;> rfl
  have hb : (![1900,1500,1150,860,700,500] : Fin 6 → ℕ) = eCap := by
    funext k
    fin_cases k <;> rfl
  unfold OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H2
  dsimp only
  rw [ha, hb]
  rfl

end FareyThinV2

namespace FareyThinV2

theorem of_end_tiles {st : EState} (hc : EChain 0 3840 eStateInit st) :
    OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H2 := by
  rw [endpointBound_eq]
  intro X u v k hx huv
  exact endTile_interval_sum (by decide : 3840 ≤ 4800) hc hx huv k

end FareyThinV2

namespace FareyThinV2

private def Seg (n : ℕ) (s : EState) := EChain 0 n eStateInit s

private theorem appendSeg {n : ℕ} {s : EState} (h : Seg n s) (t : EState)
    (test : eRunChunk n 6 s t = true) : Seg (n+6) t := by
  refine eChain_trans (a := 0) (k1 := n) (k2 := 6) h ?_
  rw [Nat.zero_add]
  exact eChain_of_chunk test

private theorem upto0 : Seg 0 eStateInit := rfl

set_option maxRecDepth 8192 in
private theorem upto60 : Seg 60 ⟨290, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto0)
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨290, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto120 : Seg 120 ⟨276, 234, 192, 150, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto60)
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨360, 297, 234, 171, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto180 : Seg 180 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto120)
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨395, 269, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto240 : Seg 240 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto180)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨353, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨568, 400, 232, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto300 : Seg 300 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto240)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨680, 386, 234, 171, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto360 : Seg 360 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto300)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto420 : Seg 420 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto360)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 107⟩ (by decide +kernel))
    ⟨358, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto480 : Seg 480 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto420)
    ⟨465, 402, 339, 276, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨500, 374, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨360, 297, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨804, 468, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto540 : Seg 540 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto480)
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto600 : Seg 600 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto540)
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨500, 374, 248, 171, 108, 55⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto660 : Seg 660 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto600)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto720 : Seg 720 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto660)
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨209, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto780 : Seg 780 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto720)
    ⟨290, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨269, 192, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨479, 395, 311, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto840 : Seg 840 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto780)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨358, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto900 : Seg 900 ⟨381, 339, 297, 255, 213, 107⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto840)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨470, 185, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 107⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto960 : Seg 960 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto900)
    ⟨465, 402, 339, 276, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1020 : Seg 1020 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto960)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨360, 297, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨365, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1080 : Seg 1080 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1020)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨269, 185, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨619, 500, 416, 332, 248, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1140 : Seg 1140 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1080)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨384, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1200 : Seg 1200 ⟨276, 234, 192, 150, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1140)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨255, 192, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1260 : Seg 1260 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1200)
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1320 : Seg 1320 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1260)
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨619, 500, 416, 332, 248, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨360, 297, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1380 : Seg 1380 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1320)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨365, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1440 : Seg 1440 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1380)
    ⟨360, 297, 234, 171, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨465, 402, 339, 276, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1500 : Seg 1500 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1440)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1560 : Seg 1560 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1500)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨304, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨304, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1620 : Seg 1620 ⟨465, 402, 339, 276, 213, 107⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1560)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨360, 297, 234, 171, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨465, 402, 339, 276, 213, 107⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1680 : Seg 1680 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1620)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨734, 419, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1740 : Seg 1740 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1680)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨374, 290, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1800 : Seg 1800 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1740)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨253, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨374, 290, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1860 : Seg 1860 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1800)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨384, 290, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1920 : Seg 1920 ⟨381, 339, 297, 255, 213, 107⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1860)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 107⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto1980 : Seg 1980 ⟨276, 234, 192, 150, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1920)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨402, 381, 360, 339, 318, 265⟩ (by decide +kernel))
    ⟨255, 192, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2040 : Seg 2040 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto1980)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨458, 353, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2100 : Seg 2100 ⟨253, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2040)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨500, 374, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 107⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨687, 435, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨568, 400, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨253, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2160 : Seg 2160 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2100)
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨561, 351, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨500, 374, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2220 : Seg 2220 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2160)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2280 : Seg 2280 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2220)
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2340 : Seg 2340 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2280)
    ⟨603, 402, 339, 276, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2400 : Seg 2400 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2340)
    ⟨486, 444, 402, 360, 318, 265⟩ (by decide +kernel))
    ⟨363, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2460 : Seg 2460 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2400)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨584, 500, 416, 332, 248, 107⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2520 : Seg 2520 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2460)
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨360, 297, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨253, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨465, 402, 339, 276, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2580 : Seg 2580 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2520)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨360, 297, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨304, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨290, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2640 : Seg 2640 ⟨276, 234, 192, 150, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2580)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨465, 402, 339, 276, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨402, 381, 360, 339, 318, 265⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2700 : Seg 2700 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2640)
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨353, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2760 : Seg 2760 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2700)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨409, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨269, 185, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2820 : Seg 2820 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2760)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨353, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨486, 444, 402, 360, 318, 212⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨708, 507, 444, 381, 318, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2880 : Seg 2880 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2820)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨570, 507, 444, 381, 318, 212⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto2940 : Seg 2940 ⟨276, 234, 192, 150, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2880)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨409, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3000 : Seg 3000 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto2940)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨374, 290, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨402, 381, 360, 339, 318, 265⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3060 : Seg 3060 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3000)
    ⟨304, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨269, 185, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3120 : Seg 3120 ⟨276, 234, 192, 150, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3060)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3180 : Seg 3180 ⟨381, 339, 297, 255, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3120)
    ⟨374, 297, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨486, 444, 402, 360, 318, 212⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨673, 505, 337, 234, 213, 160⟩ (by decide +kernel))
    ⟨591, 549, 507, 465, 423, 317⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨500, 402, 339, 276, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3240 : Seg 3240 ⟨255, 192, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3180)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨479, 395, 311, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨255, 192, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3300 : Seg 3300 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3240)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨680, 386, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3360 : Seg 3360 ⟨276, 234, 192, 150, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3300)
    ⟨500, 444, 402, 360, 318, 265⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨463, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3420 : Seg 3420 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3360)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3480 : Seg 3480 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3420)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨486, 444, 402, 360, 318, 212⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨486, 444, 402, 360, 318, 212⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3540 : Seg 3540 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3480)
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨402, 381, 360, 339, 318, 265⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3600 : Seg 3600 ⟨192, 171, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3540)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3660 : Seg 3660 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3600)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨360, 297, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3720 : Seg 3720 ⟨297, 276, 255, 234, 213, 160⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3660)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem upto3780 : Seg 3780 ⟨381, 339, 297, 255, 213, 107⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3720)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨486, 444, 402, 360, 318, 212⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨192, 171, 150, 129, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨402, 381, 360, 339, 318, 265⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 107⟩ (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem etile_all : Seg 3840 ⟨255, 192, 150, 129, 108, 55⟩ :=
  appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (appendSeg (upto3780)
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨381, 339, 297, 255, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨276, 234, 192, 150, 108, 55⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨297, 276, 255, 234, 213, 160⟩ (by decide +kernel))
    ⟨255, 192, 150, 129, 108, 55⟩ (by decide +kernel)

end FareyThinV2

end

theorem OMA.solution : OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H2_R1.H2 :=
  FareyThinV2.of_end_tiles FareyThinV2.etile_all
