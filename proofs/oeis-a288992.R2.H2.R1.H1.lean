import OMAReductions.R_oeis_a288992_R2_H2_R1

-- Credit: @vavo for the step specialization using the Bellman equivalence.
-- The finite packet certificate is by @damred.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/295693

/-!
# OEIS A288992, R2.H2: certified finite packet estimate

Credit: @max-otc for the statement; @strantalis and the parent reduction for
the numerical estimates and finite-state idea (desk notes 672740, 674090).
See also @Deldor14's reduction of H2 and @NickPlaysCrypto's separate
length-only work in PR #288077. The proof here is independent of those two files.

The key compression is to *preconsume a zero* when a token boundary leaves
a single letter waiting. All token words start with zero. Thus a bit of state
suffices, and all but the very last token have an exact additive semantics.
At depth d the state space has 2^d slots, with a binary-tree permutation
for each token. Its action is a sequence of d masked swaps. We prove this
and the packed arithmetic symbolically before computing any certificates.

The final computation uses a backward minimum for 28 tokens. The first
step of this backward recurrence uses exact end-of-word costs, not padded
ones. Three comparisons account for the initial cut, which may itself lose
incomplete pairs at every level. This proves the bound for *all* starting
words. The slightly stronger ratio 1097/857 lets the scores fit in the lanes.
The length estimate is separate: group seven tokens at a time, first for 9
iterations and then for 10 more after recoding pairs. These are finite
packet estimates only; convergence (H1) is not asserted.
-/

namespace A288992Lower

/- Each array is a single natural number, least-significant slot first. -/
def lane (x i : ℕ) : ℕ := x / 16777216 ^ i % 16777216

theorem ltLane (x i : ℕ) : lane x i < 16777216 := Nat.mod_lt _ (by decide)

theorem laneShift (x i : ℕ) : lane x i = (x >>> (24*i)) % 2^24 := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

theorem laneBit (x i j : ℕ) (hj : j < 24) :
    (lane x i).testBit j = x.testBit (24*i+j) := by
  rw [laneShift, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftRight]

theorem laneOne (x : ℕ) : lane x 0 = x % 16777216 := by simp [lane]

theorem laneSucc (x i : ℕ) : lane x (i+1) = lane (x / 16777216) i := by
  rw [lane, lane, Nat.div_div_eq_div_mul, pow_succ']

theorem laneXor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  rw [laneShift, laneShift, laneShift, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem laneAnd (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  rw [laneShift, laneShift, laneShift, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem laneOr (x y i : ℕ) : lane (x ||| y) i = lane x i ||| lane y i := by
  rw [laneShift, laneShift, laneShift, Nat.shiftRight_or_distrib, Nat.or_mod_two_pow]

theorem lanePlus {x y i : ℕ} (h : ∀ j ≤ i, lane x j + lane y j < 16777216) :
    lane (x+y) i = lane x i + lane y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    rw [laneOne, laneOne] at h0
    rw [laneOne, laneOne, laneOne, Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [laneOne, laneOne] at h0
    rw [laneSucc, laneSucc, laneSucc]
    have div : (x+y)/16777216 = x/16777216 + y/16777216 := by
      have := Nat.mod_add_div x 16777216
      have := Nat.mod_add_div y 16777216
      omega
    rw [div]
    apply ih
    intro j hj
    rw [← laneSucc, ← laneSucc]
    exact h _ (by omega)

theorem laneMinus {x y i : ℕ} (hxy : y ≤ x)
    (h : ∀ j ≤ i, lane y j ≤ lane x j) : lane (x-y) i = lane x i - lane y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    rw [laneOne, laneOne] at h0
    rw [laneOne, laneOne, laneOne]
    omega
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [laneOne, laneOne] at h0
    rw [laneSucc, laneSucc, laneSucc]
    have div : (x-y)/16777216 = x/16777216 - y/16777216 := by omega
    rw [div]
    apply ih (Nat.div_le_div_right hxy)
    intro j hj
    rw [← laneSucc, ← laneSucc]
    exact h _ (by omega)

theorem laneTimes {x y i : ℕ} (h : ∀ j ≤ i, lane x j * y < 16777216) :
    lane (x*y) i = lane x i * y := by
  induction i generalizing x with
  | zero =>
    have h0 := h 0 le_rfl
    rw [laneOne] at h0
    rw [laneOne, laneOne, ← Nat.mod_mul_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (by omega)
    rw [laneOne] at h0
    rw [laneSucc, laneSucc]
    have div : (x*y)/16777216 = (x/16777216)*y := by
      have hh := congrArg (· * y) (Nat.mod_add_div x 16777216)
      rw [add_mul, mul_assoc] at hh
      omega
    rw [div]
    apply ih
    intro j hj
    rw [← laneSucc]
    exact h _ (by omega)

theorem leOfLanes (x y n : ℕ) (hx : x < 16777216 ^ n)
    (h : ∀ j < n, lane x j ≤ lane y j) : x ≤ y := by
  induction n generalizing x y with
  | zero => simp at hx; omega
  | succ n ih =>
    have h0 := h 0 (by omega)
    rw [laneOne,laneOne] at h0
    have hdiv : x/16777216 ≤ y/16777216 := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hx
      intro j hj
      rw [← laneSucc, ← laneSucc]
      exact h _ (by omega)
    omega

def fill (d : Nat) (v : Nat) : Nat := (((1 : Nat) <<< (24 * (1 <<< d))) - 1) / 16777215 * v
def joinL (d x y : Nat) := (x &&& ((1 <<< (24 * (1 <<< d))) - 1)) ||| (y <<< (24 * (1 <<< d)))
def flp (d e pi k : Nat) :=
  (((pi >>> k) &&& fill d 1) &&& ((e >>> k) ^^^ fill d 1)) * 16777215
def swp (p mask w : Nat) : Nat :=
  let v := ((w >>> p) ^^^ w) &&& mask
  (w ^^^ v) ^^^ (v <<< p)
def masks (d e pi : Nat) : Nat → List Nat
 | 0 => []
 | k+1 => flp d e pi k :: masks d e pi k
def runM : Nat → List Nat → Nat → Nat
 | k + 1, m::ms, w => runM k ms (swp (24 * (1 <<< k)) m w)
 | _, _, w => w
def pull (d e pi w : Nat) := runM d (masks d e pi d) w
def low (d x y : Nat) :=
  let g := fill d 8388608
  let m := (((x + g - joinL d y 0) >>> 23) &&& fill d 1) * 16777215
  x ^^^ ((x ^^^ y) &&& m)
def addL (d x y : Nat) := x + y - fill d 2097152

theorem unfill (d v : ℕ) :
    fill d v = ((16777216 ^ (2^d) - 1) / 16777215) * v := by
  rw [fill, Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul]; rfl

theorem geom (n : ℕ) : (16777216^(n+1) - 1) / 16777215 =
    1 + 16777216 * ((16777216^n - 1) / 16777215) := by
  have dvd : 16777215 ∣ 16777216 ^ n - 1 := by
    have ht : 16777216 ^ n % 16777215 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have hn : 0 < (16777216:ℕ) ^ n := by positivity
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have a := Nat.div_mul_cancel dvd
  rw [pow_succ]
  have hn : 0 < (16777216:ℕ) ^ n := by positivity
  omega

theorem fillSmall (d v : ℕ) (h : v < 16777216) :
    fill d v < 16777216 ^ (2^d) := by
  rw [unfill]
  have hh := Nat.mul_le_mul_left ((16777216^(2^d) - 1) / 16777215) (show v ≤ 16777215 by omega)
  have hdiv := Nat.div_mul_le_self (16777216^(2^d) - 1) 16777215
  have hn : 0 < (16777216:ℕ) ^ (2^d) := by positivity
  omega

theorem laneFill (d v i : ℕ) (h : v < 16777216) (hi : i < 2^d) :
    lane (fill d v) i = v := by
  rw [unfill]
  generalize 2^d = n at *
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [geom, add_mul, one_mul, mul_assoc, laneOne, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt h]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [geom, add_mul, one_mul, mul_assoc, laneSucc, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt h, zero_add]
      exact ih n (by omega)

theorem laneLeft (x i j : ℕ) :
    lane (x <<< (24 * j)) i = if j ≤ i then lane x (i-j) else 0 := by
  by_cases hj : j ≤ i
  · rw [if_pos hj, laneShift, laneShift, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    have hsplit : 24*i=24*(i-j)+24*j := by omega
    rw [hsplit, pow_add, Nat.mul_div_mul_right _ _ (by positivity)]
  rw [if_neg hj]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 24
  · rw [laneBit _ _ _ hk, Nat.testBit_shiftLeft]
    simp [show ¬24*j ≤ 24*i+k by omega]
  rw [Nat.testBit_lt_two_pow ((ltLane _ _).trans_le
    (show 2^24 ≤ 2^k from Nat.pow_le_pow_right (by decide) (by omega)))]
  simp

theorem laneRight (x i j : ℕ) :
    lane (x >>> (24 * j)) i = lane x (i+j) := by
  rw [laneShift, laneShift, ← Nat.shiftRight_add]
  congr 2
  omega

theorem laneJoin (d x y i : ℕ) :
    lane (joinL d x y) i = if i < 2^d then lane x i else lane y (i-2^d) := by
  rw [joinL, Nat.one_shiftLeft, Nat.one_shiftLeft, laneOr, laneLeft,
    Nat.and_two_pow_sub_one_eq_mod]
  have aux : lane (x % 2^(24 * 2^d)) i = if i < 2^d then lane x i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 24
    · rw [laneBit _ _ _ hk, Nat.testBit_mod_two_pow]
      split
      · rw [laneBit _ _ _ hk, decide_eq_true (by omega), Bool.true_and]
      rw [decide_eq_false (by omega), Bool.false_and]; simp
    have hh : 16777216 ≤ 2^k := show 2^24 ≤ 2^k from Nat.pow_le_pow_right (by decide) (by omega)
    split <;> simp [Nat.testBit_lt_two_pow ((ltLane _ _).trans_le hh)]
  rw [aux]
  split <;> simp_all [Nat.not_le.mpr]

theorem laneFlag (x i k : ℕ) (hk : k < 24) :
    (lane (x >>> k) i).testBit 0 = (lane x i).testBit k := by
  rw [laneBit _ _ _ (by decide), Nat.testBit_shiftRight, laneBit _ _ _ hk]
  congr 1
  omega

theorem laneMask (x : ℕ) :
    x &&& 1 = if x.testBit 0 then 1 else 0 := by
  rw [show x &&& 1 = x % 2 from Nat.and_two_pow_sub_one_eq_mod x 1]
  rw [Nat.testBit_zero]
  split <;> simp_all

theorem laneMarked {d x i k : ℕ} (hi : i < 2^d) (hk : k < 24) :
    lane ((x >>> k) &&& fill d 1) i =
    if (lane x i).testBit k then 1 else 0 := by
  rw [laneAnd, laneFill d 1 i (by decide) hi, laneMask, laneFlag _ _ _ hk]

theorem applyMask {x : ℕ} (hx : x < 16777216) : x &&& 16777215 = x := by
  rw [show x &&& 16777215 = x % 16777216 from Nat.and_two_pow_sub_one_eq_mod x 24,
    Nat.mod_eq_of_lt hx]

theorem laneFlp {d e pi i k : ℕ} (hi : i < 2^d) (hk : k < 24)
    (he : ∀ j < 2^d, lane e j = j) :
    lane (flp d e pi k) i =
    if (lane pi i).testBit k ∧ ¬i.testBit k then 16777215 else 0 := by
  let f := ((pi >>> k) &&& fill d 1) &&& ((e >>> k) ^^^ fill d 1)
  have hf : ∀ j < 2^d, lane f j =
        if (lane pi j).testBit k ∧ ¬j.testBit k then 1 else 0 := by
    intro j hj
    dsimp [f]
    rw [laneAnd, laneMarked hj hk, laneXor, laneFill _ _ _ (by decide) hj]
    cases hpi : (lane pi j).testBit k
    · simp
    simp only [if_true, true_and, Nat.and_comm 1, laneMask, Nat.testBit_xor,
      laneFlag _ _ _ hk, he j hj]
    cases h : j.testBit k <;> decide
  change lane (f * 16777215) i = _
  rw [laneTimes, hf i hi]
  · split <;> rfl
  intro j hj
  rw [hf j (by omega)]
  split <;> decide

theorem laneAddL {d x y i : ℕ} (hi : i < 2^d)
    (h : ∀ j < 2^d, 2097152 ≤ lane x j + lane y j ∧ lane x j + lane y j < 16777216) :
    lane (addL d x y) i = lane x i + lane y i - 2097152 := by
  have hh : ∀ j < 2^d, lane (x+y) j = lane x j + lane y j :=
    fun j hj => lanePlus fun k hk => (h k (by omega)).2
  have hl : ∀ j < 2^d, lane (fill d 2097152) j ≤ lane (x+y) j := by
    intro j hj
    rw [hh j hj, laneFill _ _ _ (by decide) hj]
    exact (h j hj).1
  rw [addL, laneMinus (leOfLanes _ _ _ (fillSmall _ _ (by decide)) hl)
      (fun j hj => hl j (by omega)), hh i hi, laneFill _ _ _ (by decide) hi]

theorem test23 {z : ℕ} (hz : z < 16777216) :
    z.testBit 23 = decide (8388608 ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, show 2^23 = 8388608 by decide]
  apply decide_eq_decide.mpr; omega

theorem laneLow {d x y i : ℕ} (hi : i < 2^d)
    (h : ∀ j < 2^d, lane x j < 8388608 ∧ lane y j < 8388608) :
    lane (low d x y) i = min (lane x i) (lane y i) := by
  let g := fill d 8388608
  let yp := joinL d y 0
  have sm : yp < 16777216^(2^d) := by
    dsimp [yp,joinL]
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.zero_shiftLeft, Nat.or_zero, pow_mul]
    exact Nat.mod_lt _ (by positivity)
  have hl : ∀ j < 2^d, lane yp j = lane y j := by
    intro j hj
    rw [show yp = joinL d y 0 by rfl,laneJoin,if_pos hj]
  have ha : ∀ j < 2^d, lane (x+g) j = lane x j + 8388608 := by
    intro j hj
    rw [lanePlus]
    · rw [show g = fill d 8388608 by rfl, laneFill _ _ _ (by decide) hj]
    intro k hk
    have hh := (h k (by omega)).1
    rw [show g = fill d 8388608 by rfl, laneFill _ _ _ (by decide) (show k < 2^d by omega)]
    omega
  have hle : ∀ j < 2^d, lane yp j ≤ lane (x+g) j := by
    intro j hj
    rw [hl j hj, ha j hj]
    have := (h j hj).2
    omega
  let flag := ((x+g-yp) >>> 23) &&& fill d 1
  have hf : ∀ j < 2^d, lane flag j =
      if lane y j ≤ lane x j then 1 else 0 := by
    intro j hj
    change lane (((x+g-yp) >>> 23) &&& fill d 1) j = _
    rw [laneMarked hj (by decide), test23 (ltLane _ _),
      laneMinus (leOfLanes _ _ _ sm hle) (fun k hk => hle k (by omega)), ha j hj, hl j hj]
    simp only [decide_eq_true_eq]
    split <;> split <;> omega
  have hm : lane (flag * 16777215) i = if lane y i ≤ lane x i then 16777215 else 0 := by
    rw [laneTimes,hf i hi]
    · split <;> rfl
    intro j hj
    rw [hf _ (show j < 2^d by omega)]
    split <;> decide
  change lane (x ^^^ ((x ^^^ y) &&& (flag * 16777215))) i = _
  rw [laneXor, laneAnd, hm]
  split
  · rw [applyMask (ltLane _ _), laneXor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    exact (min_eq_right (by omega)).symm
  simp only [Nat.and_zero, Nat.xor_zero]
  exact (min_eq_left (by omega)).symm

/-- Two indices share all digits at positions k and higher. -/
/- A triangular permutation acts bijectively on prefixes of every length.
   At stage k, the low k index bits have been replaced. -/
def top (k x : ℕ) := 2^k * (x / 2^k)

structure Tri (d : ℕ) (F : ℕ → ℕ) : Prop where
  bound : ∀ i < 2^d, F i < 2^d
  block : ∀ k ≤ d, ∀ i < 2^d, ∀ j < 2^d, top k (F i) = top k (F j) ↔ top k i = top k j

theorem topDiv (k i j : ℕ) : top k i = top k j ↔ i/2^k = j/2^k := by
  rw [top, top, Nat.mul_right_inj (by positivity)]

theorem topRem (k i : ℕ) : top k i + i % 2^k = i := Nat.div_add_mod _ _

theorem topStep (k i : ℕ) :
    top k i = top (k+1) i + if i.testBit k then 2^k else 0 := by
  have h := congrArg (2^k * ·) (Nat.div_add_mod (i/2^k) 2)
  rw [Nat.mul_add, ← mul_assoc, ← pow_succ, Nat.div_div_eq_div_mul, ← pow_succ] at h
  rw [top, top, Nat.testBit_eq_decide_div_mod_eq, ← h]
  rcases show i/2^k%2 = 0 ∨ i/2^k%2 = 1 by omega with a|a <;> simp [a]

theorem remStep (k i : ℕ) :
    i % 2^(k+1) = i % 2^k + if i.testBit k then 2^k else 0 := by
  have := topRem (k+1) i
  have := topRem k i
  have := topStep k i
  omega

theorem bit_eq {k i j : ℕ} (h : top (k+1) i = top (k+1) j) :
    i.testBit k = j.testBit k ↔ top k i = top k j := by
  rw [topStep k i, topStep k j, h]
  have hpos : 0 < 2^k := by positivity
  cases i.testBit k <;> cases j.testBit k <;> simp

theorem topAt {k j : ℕ} (h : j < 2^k) (i : ℕ) :
    top k (top k i+j) = top k i := by
  rw [topDiv, top, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h, add_zero]

theorem topLt {k i d : ℕ} (hi : i < 2^d) (hk : k ≤ d) :
    top k i + 2^k ≤ 2^d := by
  obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 hk
  rw [ha] at hi ⊢
  have hd : i/2^k < a := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm])
  rw [top, ← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hd

theorem triBit {d k i j : ℕ} {F : ℕ → ℕ} (h : Tri d F)
    (hk : k < d) (hi : i < 2^d) (hj : j < 2^d) (hij : top (k+1) i = top (k+1) j) :
    (F i).testBit k = (F j).testBit k ↔ i.testBit k = j.testBit k := by
  rw [bit_eq ((h.block _ hk _ hi _ hj).mpr hij), bit_eq hij, h.block k hk.le _ hi _ hj]

theorem pairSwap {d e pi k l : ℕ} (he : ∀ j < 2^d, lane e j = j)
    (hl : l+2^k < 2^d) (hk : k < 24) (hlo : l.testBit k = false) (v : ℕ) :
    let x := swp (24 * (1 <<< k)) (flp d e pi k) v
    lane x l = (if (lane pi l).testBit k then lane v (l+2^k) else lane v l) ∧
    lane x (l+2^k) = (if (lane pi l).testBit k then lane v l else lane v (l+2^k)) := by
  rw [Nat.one_shiftLeft]
  let g := ((v >>> (24 * 2^k)) ^^^ v) &&& flp d e pi k
  have first : lane g l = if (lane pi l).testBit k then lane (v >>> (24*2^k) ^^^ v) l else 0 := by
    dsimp [g]
    rw [laneAnd, laneFlp (lt_of_le_of_lt (Nat.le_add_right _ _) hl) hk he,hlo]
    cases (lane pi l).testBit k <;> simp [applyMask (ltLane _ _)]
  have second : lane g (l+2^k) = 0 := by
    have hhi : (l+2^k).testBit k = true := by
      rw [add_comm, Nat.testBit_two_pow_add_eq,hlo];rfl
    dsimp [g]
    rw [laneAnd,laneFlp hl hk he,hhi]
    simp
  have prior : lane (g <<< (24 * 2^k)) l = 0 := by
    rw [laneLeft]
    split
    · rename_i h
      have hhi : (l-2^k).testBit k = true := by
        have hw := Nat.testBit_two_pow_add_eq (i:=k) (l-2^k)
        rw [Nat.add_sub_of_le h,hlo] at hw
        cases hh : (l-2^k).testBit k <;> simp [hh] at hw ⊢
      dsimp [g]
      rw [laneAnd,laneFlp (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.le_add_right _ _) hl)) hk he,hhi]
      simp
    rfl
  change lane (v ^^^ g ^^^ (g <<< (24*2^k))) l = _ ∧
    lane (v ^^^ g ^^^ (g <<< (24*2^k))) (l+2^k) = _
  rw [laneXor,laneXor,prior,Nat.xor_zero,laneXor,laneXor,second,Nat.xor_zero,
    laneLeft,if_pos (Nat.le_add_left _ _),Nat.add_sub_cancel, first,laneXor,laneRight]
  cases (lane pi l).testBit k <;> simp

theorem laneRun {d e pi k i : ℕ} (he : ∀ j < 2^d, lane e j = j) (hp : Tri d (lane pi))
    (hd : d ≤ 24) (hk : k ≤ d) (hi : i < 2^d) (v : ℕ) :
    lane (runM k (masks d e pi k) v) i = lane v (top k i + (lane pi i) % 2^k) := by
  induction k generalizing v with
  | zero => simp [runM, top, Nat.mod_one]
  | succ k ih =>
    let l := top (k+1) i + lane pi i % 2^k
    have hr : lane pi i%2^k < 2^k := Nat.mod_lt _ (by positivity)
    have hlo : l.testBit k = false := by
      have h1 : l = 2^k * (2 * (i/2^(k+1))) + lane pi i % 2^k := by
        dsimp [l]; unfold top
        rw [← mul_assoc, ← pow_succ]
      rw [h1, Nat.testBit_two_pow_mul_add _ hr]
      simp [Nat.testBit_zero]
    have hkp : 0 < 2^k := by positivity
    have hl : l+2^k < 2^d := by
      have h := topLt hi hk
      rw [pow_succ] at h
      dsimp [l];omega
    have hlt : l < 2^d := lt_of_le_of_lt (Nat.le_add_right _ _) hl
    have hpair := pairSwap (pi:=pi) he hl (show k < 24 by omega) hlo v
    have hsame : top (k+1) l = top (k+1) i := topAt
      (lt_trans hr (Nat.pow_lt_pow_right (by decide) (by omega))) _
    have hb := triBit hp hk hlt hi hsame
    rw [hlo] at hb
    rw [masks,runM,ih (by omega),topStep k i, remStep k (lane pi i)]
    have left : top (k+1) i + (if i.testBit k then 2^k else 0) + lane pi i % 2^k =
        l + (if i.testBit k then 2^k else 0) := by dsimp [l];omega
    rw [left,← add_assoc]
    change lane _ (l + _) = lane v (l + _)
    cases h1 : i.testBit k <;> cases h2 : (lane pi l).testBit k <;>
      cases h3 : (lane pi i).testBit k <;> simp [h1,h2,h3] at hb hpair ⊢ <;> tauto

theorem lanePull {d e pi i : ℕ} (he : ∀ j < 2^d, lane e j = j) (hp : Tri d (lane pi))
    (hd : d ≤ 24) (hi : i < 2^d) (v : ℕ) :
    lane (pull d e pi v) i = lane v (lane pi i) := by
  rw [pull, laneRun he hp hd le_rfl hi, Nat.mod_eq_of_lt (hp.bound _ hi),top,
    Nat.div_eq_of_lt hi, mul_zero, zero_add]

theorem Tri.comp {d : ℕ} {f g : ℕ → ℕ} (hf : Tri d f) (hg : Tri d g) :
    Tri d (fun i => f (g i)) := by
  refine ⟨fun i hi => hf.bound _ (hg.bound i hi), ?_⟩
  intro k hk i hi j hj
  exact (hf.block k hk _ (hg.bound i hi) _ (hg.bound j hj)).trans (hg.block k hk i hi j hj)

theorem topHigh {k d : ℕ} (hk : k ≤ d) (i : ℕ) :
    top k (i+2^d) = top k i + 2^d := by
  obtain ⟨a,ha⟩ := Nat.pow_dvd_pow 2 hk
  rw [top,top,ha,Nat.add_mul_div_left _ _ (by positivity),mul_add]

theorem topSmall {k i d : ℕ} (hi : i < 2^d) : top k i < 2^d :=
  lt_of_le_of_lt (Nat.mul_div_le _ _) hi

theorem triJoin {d : ℕ} {f g h : ℕ → ℕ} (hf : Tri d f) (hg : Tri d g)
    (b : Bool) (hl : ∀ i < 2^d, h i = f i + if b then 2^d else 0)
    (hh : ∀ i < 2^d, h (i+2^d) = g i + if b then 0 else 2^d) : Tri (d+1) h := by
  have splitN : ∀ i < 2^(d+1), i<2^d ∨ ∃ j < 2^d, i = j+2^d := by
    intro i hi
    rw [pow_succ] at hi
    by_cases hx : i < 2^d
    · exact Or.inl hx
    exact Or.inr ⟨i-2^d,by omega,by omega⟩
  have bd : ∀ i < 2^(d+1), h i < 2^(d+1) := by
    intro i hi
    rw [pow_succ]
    rcases splitN i hi with lo|⟨j,hj,rfl⟩
    · rw [hl i lo]
      have := hf.bound _ lo; split <;> omega
    rw [hh j hj]
    have := hg.bound _ hj; split <;> omega
  refine ⟨bd,?_⟩
  intro k hk i hi j hj
  rcases eq_or_lt_of_le hk with rfl|hk'
  · simp [top,Nat.div_eq_of_lt (bd _ hi),Nat.div_eq_of_lt (bd _ hj),
      Nat.div_eq_of_lt hi,Nat.div_eq_of_lt hj]
  have ke : k ≤ d := Nat.le_of_lt_succ hk'
  rcases splitN i hi with li|⟨u,hu,rfl⟩ <;> rcases splitN j hj with lj|⟨v,hv,rfl⟩
  · rw [hl i li,hl j lj]
    cases b <;> simp [topHigh ke,hf.block _ ke _ li _ lj]
  · rw [hl i li,hh v hv,topHigh ke]
    have := topSmall (k:=k) li
    have := topSmall (k:=k) (hf.bound _ li)
    have := topSmall (k:=k) (hg.bound _ hv)
    cases b <;> simp [topHigh ke] <;> omega
  · rw [hh u hu,hl j lj,topHigh ke]
    have := topSmall (k:=k) lj
    have := topSmall (k:=k) (hf.bound _ lj)
    have := topSmall (k:=k) (hg.bound _ hu)
    cases b <;> simp [topHigh ke] <;> omega
  rw [hh u hu,hh v hv,topHigh ke,topHigh ke]
  cases b <;> simp [topHigh ke,hg.block _ ke _ hu _ hv]

open OMA.S_oeis_a288992

/- 0,1,2 stand for the input pairs 00,01,10 respectively. -/
abbrev Tok := Fin 3

def out (t : Tok) : List ℕ :=
  if t = 0 then [0,0,1,0] else if t = 1 then [0,0,1] else [0,0,0]

def enc (p : List Tok) : List ℕ := p.flatMap out

theorem enc_concat (u v : List Tok) : enc (u ++ v) = enc u ++ enc v := by
  simp [enc]

/-- The bit records whether the leading zero of the next word was already used. -/
def flip (b : Bool) (t : Tok) := if t = 0 then b else !b

/- Full transition with preconsumption, then the exact transition at the cut. -/
def child (b : Bool) (t : Tok) : List Tok :=
  if b then (if t = 0 then [1,0] else if t = 1 then [1] else [0])
  else if t = 2 then [0,0] else [0,2]

def finalChild (b : Bool) (t : Tok) : List Tok :=
  if b then (if t = 2 then [0] else [1])
  else if t = 0 then [0,2] else [0]

def phase : Bool → List Tok → Bool
  | b, [] => b
  | b, t :: ts => phase (flip b t) ts

def render : Bool → List Tok → List Tok
  | _, [] => []
  | b, t :: ts => child b t ++ render (flip b t) ts

theorem phase_add (p : List Tok) (b : Bool) (t : Tok) :
    phase b (p ++ [t]) = flip (phase b p) t := by
  induction p generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,phase,ih]

theorem render_add (p : List Tok) (b : Bool) (t : Tok) :
    render b (p ++ [t]) = render b p ++ child (phase b p) t := by
  induction p generalizing b with
  | nil => simp [render, phase]
  | cons x xs ih => simp only [List.cons_append,render,phase,ih,List.append_assoc]

def parse (b : Bool) (p : List Tok) : List ℕ :=
  step (if b then (enc p).tail else enc p)

theorem parse_more (p : List Tok) (x y : Tok) (b : Bool) :
    parse b (x :: y :: p) = enc (child b x) ++ parse (flip b x) (y :: p) := by
  cases b <;> fin_cases x <;> fin_cases y <;> rfl

theorem parse_last (b : Bool) (t : Tok) : parse b [t] = enc (finalChild b t) := by
  cases b <;> fin_cases t <;> rfl

theorem parse_chunk (p : List Tok) (b : Bool) (t : Tok) :
    parse b (p ++ [t]) = enc (render b p ++ finalChild (phase b p) t) := by
  induction p generalizing b with
  | nil => exact parse_last b t
  | cons x xs ih =>
    have h : parse b (x :: (xs ++ [t])) =
             enc (child b x) ++ parse (flip b x) (xs ++ [t]) := by
      cases xs <;> exact parse_more _ _ _ _
    rw [List.cons_append,h,ih,render,phase,List.append_assoc,← enc_concat]

def normalImage : ℕ → List Tok → List Tok
  | 0,p => p
  | d+1,p => normalImage d (render false p)

/- The current phase occupies the highest bit; the lower bits encode
   the state seen by the downstream stages on padded input. -/
def state : ℕ → List Tok → ℕ
  | 0,_ => 0
  | d+1,p => state d (render false p) + (if phase false p then 2^d else 0)

theorem state_lt (p : List Tok) (d : ℕ) : state d p < 2^d := by
  induction d generalizing p with
  | zero => simp [state]
  | succ d ih =>
    rw [state,pow_succ]
    have := ih (render false p)
    split <;> omega

def weight (L Z : ℤ) (p : List ℕ) : ℤ := L * p.length + Z * p.count 0

def ideal (L Z : ℤ) (d : ℕ) (p : List Tok) := weight L Z (enc (normalImage d p))

def actual (L Z : ℤ) (d : ℕ) (p : List Tok) := weight L Z (step^[d] (enc p))

theorem ideal_add (L Z : ℤ) (d : ℕ) (p : List Tok) (t : Tok) :
    ideal L Z (d+1) (p++[t]) = ideal L Z d (render false p ++ child (phase false p) t) := by
  rw [ideal, normalImage, render_add]; rfl

theorem actual_add (L Z : ℤ) (d : ℕ) (p : List Tok) (t : Tok) :
    actual L Z (d+1) (p++[t]) =
    actual L Z d (render false p ++ finalChild (phase false p) t) := by
  rw [actual, Function.iterate_succ_apply]
  rw [show step (enc (p++[t])) = _ from parse_chunk p false t]
  rfl

theorem state_add (d : ℕ) (p : List Tok) (t : Tok) :
    state (d+1) (p++[t]) =
    state d (render false p ++ child (phase false p) t) +
    if flip (phase false p) t then 2^d else 0 := by
  rw [state, render_add, phase_add]

theorem empty_eq (L Z : ℤ) (d : ℕ) : actual L Z d [] = ideal L Z d [] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [actual, Function.iterate_succ_apply]
    exact ih

theorem weight_cat (L Z : ℤ) (u v : List ℕ) :
    weight L Z (u++v) = weight L Z u + weight L Z v := by
  simp [weight,List.count_append]
  ring

/- e is the identity. The next three arrays are state maps, then three
   ordinary costs x,y,z, then three final costs u,v,w. All costs are stored
   with offset 2^21, and range checks justify the arithmetic. -/
structure Pack where
  e : Nat
  a : Nat
  b : Nat
  c : Nat
  x : Nat
  y : Nat
  z : Nat
  u : Nat
  v : Nat
  w : Nat
def advance (d : Nat) (p : Pack) : Pack :=
  let inc := fill d (1 <<< d)
  let A := pull d p.e p.a
  let B := pull d p.e p.b
  let g := addL d p.x (A p.z)
  ⟨joinL d p.e (p.e + inc),
   joinL d (A p.c) (B p.a + inc),
   joinL d (A p.c + inc) p.b,
   joinL d (A p.a + inc) p.a,
   joinL d g (addL d p.y (B p.x)),
   joinL d g p.y,
   joinL d (addL d p.x (A p.x)) p.x,
   joinL d (addL d p.x (A p.w)) p.v,
   joinL d p.u p.v,
   joinL d p.u p.u⟩
structure PMask where
  a : List Nat
  b : List Nat
  c : List Nat
def getMask (d : Nat) (p : Pack) : PMask :=
  ⟨masks d p.e p.a d, masks d p.e p.b d, masks d p.e p.c d⟩
def packet (d : Nat) (p : Pack) (m : PMask) (r : Nat) :=
   low d (addL d p.x (runM d m.a r))
     (low d (addL d p.y (runM d m.b r))
       (addL d p.z (runM d m.c r)))

/-- Check that bit 22 and bit 23 vanish, but bit 20 or 21 is set. -/
def safe (d x : ℕ) : Bool :=
  ((x &&& fill d 12582912) == 0) &&
  ((((x >>> 20) ||| (x >>> 21)) &&& fill d 1) == fill d 1)

def Bnd (d x : ℕ) := ∀ i < 2^d, 1048576 ≤ lane x i ∧ lane x i < 4194304

theorem safe_ok {d x : ℕ} (hs : safe d x = true) : Bnd d x := by
  simp only [safe,Bool.and_eq_true,beq_iff_eq] at hs
  intro i hi
  have h0 := congrArg (fun w => lane w i) hs.1
  have h1 := congrArg (fun w => lane w i) hs.2
  rw [laneAnd,laneFill _ _ _ (by decide) hi] at h0
  rw [laneAnd,laneFill _ _ _ (by decide) hi,laneOr] at h1
  have u := congrArg (fun t : ℕ => t.testBit 22) h0
  have v := congrArg (fun t : ℕ => t.testBit 23) h0
  have w := congrArg (fun t : ℕ => t.testBit 0) h1
  have hz : lane 0 i = 0 := by simp [lane]
  rw [Nat.testBit_and,hz] at u v
  rw [Nat.testBit_and,Nat.testBit_or,laneFlag _ _ _ (by decide),laneFlag _ _ _ (by decide)] at w
  norm_num [Nat.testBit_eq_decide_div_mod_eq] at u v w
  have hl := ltLane x i
  omega

theorem cmp_ok {d x y : ℕ} (hxy : ∀ j < 2^d, lane x j < 8388608 ∧ lane y j < 8388608)
    (h : low d x y = x) : ∀ i < 2^d, lane x i ≤ lane y i := by
  intro i hi
  have hh := laneLow hi hxy
  rw [h] at hh
  exact hh ▸ min_le_right _ _

def safeP (d : ℕ) (p : Pack) : Bool :=
  safe d p.x && safe d p.y && safe d p.z && safe d p.u && safe d p.v && safe d p.w

structure Bnds (d : ℕ) (p : Pack) : Prop where
  x : Bnd d p.x
  y : Bnd d p.y
  z : Bnd d p.z
  u : Bnd d p.u
  v : Bnd d p.v
  w : Bnd d p.w

theorem safeP_ok {d : ℕ} {p : Pack} (hs : safeP d p = true) : Bnds d p := by
  simp only [safeP,Bool.and_eq_true] at hs
  rcases hs with ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hu⟩,hv⟩,hw⟩
  exact ⟨safe_ok hx, safe_ok hy, safe_ok hz, safe_ok hu, safe_ok hv, safe_ok hw⟩

def readS (x i : ℕ) : ℤ := (lane x i : ℤ) - 2097152

theorem readAdd {d x y i : ℕ} (hi : i < 2^d) (hx : Bnd d x) (hy : Bnd d y) :
    readS (addL d x y) i = readS x i + readS y i := by
  have h : ∀ j < 2^d, 2097152 ≤ lane x j + lane y j ∧ lane x j + lane y j < 16777216 := by
    intro j hj
    obtain ⟨_,_⟩ := hx j hj
    obtain ⟨_,_⟩ := hy j hj
    omega
  simp only [readS,laneAddL hi h]
  have := h i hi
  omega

theorem addBound {d x y : ℕ} (hx : Bnd d x) (hy : Bnd d y) :
    ∀ i < 2^d, lane (addL d x y) i < 8388608 := by
  intro i hi
  have h := readAdd hi hx hy
  simp only [readS] at h
  have := hx i hi
  have := hy i hi
  omega

theorem join0 {d i : ℕ} (hi : i < 2^d) (x y : ℕ) : lane (joinL d x y) i = lane x i := by
  rw [laneJoin,if_pos hi]

theorem join1 {d i : ℕ} (_hi : i < 2^d) (x y : ℕ) :
    lane (joinL d x y) (i+2^d) = lane y i := by
  rw [laneJoin,if_neg (Nat.not_lt.mpr (Nat.le_add_left _ _)), Nat.add_sub_cancel]

theorem read0 {d i : ℕ} (hi : i < 2^d) (x y : ℕ) : readS (joinL d x y) i = readS x i := by
  rw [readS,join0 hi];rfl

theorem read1 {d i : ℕ} (hi : i < 2^d) (x y : ℕ) :
    readS (joinL d x y) (i+2^d) = readS y i := by
  rw [readS,join1 hi];rfl

structure Rows (d : ℕ) (p : Pack) : Prop where
  small : d ≤ 23
  id : ∀ i < 2^d, lane p.e i = i
  a : Tri d (lane p.a)
  b : Tri d (lane p.b)
  c : Tri d (lane p.c)

theorem follow {d r i : ℕ} {p : Pack} (h : Rows d p) (hpi : Tri d (lane r))
    (hi : i < 2^d) (w : ℕ) : readS (pull d p.e r w) i = readS w (lane r i) := by
  rw [readS,lanePull h.id hpi (h.small.trans (by decide)) hi];rfl

theorem followBd {d r w : ℕ} {p : Pack} (h : Rows d p) (hpi : Tri d (lane r))
    (hw : Bnd d w) : Bnd d (pull d p.e r w) := by
  intro i hi
  rw [lanePull h.id hpi (h.small.trans (by decide)) hi]
  exact hw _ (hpi.bound _ hi)

theorem followSum {d x y r i : ℕ} {p : Pack} (h : Rows d p) (hpi : Tri d (lane r))
    (hi : i < 2^d) (hx : Bnd d x) (hy : Bnd d y) :
    readS (addL d x (pull d p.e r y)) i = readS x i + readS y (lane r i) := by
  rw [readAdd hi hx (followBd h hpi hy),follow h hpi hi]

theorem incLane {d i x : ℕ} (hd : d < 23) (hi : i < 2^d)
    (h : ∀ j < 2^d, lane x j < 2^d) :
    lane (x + fill d (1 <<< d)) i = lane x i + 2^d := by
  have hb : 2^d < 8388608 :=
    show 2^d < 2^23 from Nat.pow_lt_pow_right (by decide) hd
  rw [Nat.one_shiftLeft,lanePlus,laneFill _ _ _ (by omega) hi]
  intro j hj
  have lt := lt_of_le_of_lt hj hi
  have := h j lt
  rw [laneFill d _ _ (by omega) lt]
  omega

theorem rowa0 {d i : ℕ} {p : Pack} (h : Rows d p) (hi : i < 2^d) :
    lane (advance d p).a i = lane p.c (lane p.a i) := by
  dsimp only [advance]
  rw [join0 hi, lanePull h.id h.a (h.small.trans (by decide)) hi]

theorem rowb0 {d i : ℕ} {p : Pack} (h : Rows d p) (hd : d < 23) (hi : i < 2^d) :
    lane (advance d p).b i = lane p.c (lane p.a i) + 2^d := by
  dsimp only [advance]
  rw [join0 hi, incLane hd hi, lanePull h.id h.a (h.small.trans (by decide)) hi]
  intro j hj
  rw [lanePull h.id h.a (h.small.trans (by decide)) hj]
  exact h.c.bound _ (h.a.bound _ hj)

theorem rowc0 {d i : ℕ} {p : Pack} (h : Rows d p) (hd : d < 23) (hi : i < 2^d) :
    lane (advance d p).c i = lane p.a (lane p.a i) + 2^d := by
  dsimp only [advance]
  rw [join0 hi, incLane hd hi, lanePull h.id h.a (h.small.trans (by decide)) hi]
  intro j hj
  rw [lanePull h.id h.a (h.small.trans (by decide)) hj]
  exact h.a.bound _ (h.a.bound _ hj)

theorem rowa1 {d i : ℕ} {p : Pack} (h : Rows d p) (hd : d < 23) (hi : i < 2^d) :
    lane (advance d p).a (i+2^d) = lane p.a (lane p.b i) + 2^d := by
  dsimp only [advance]
  rw [join1 hi, incLane hd hi, lanePull h.id h.b (h.small.trans (by decide)) hi]
  intro j hj
  rw [lanePull h.id h.b (h.small.trans (by decide)) hj]
  exact h.a.bound _ (h.b.bound _ hj)

theorem rowb1 {d i : ℕ} {p : Pack} (_h : Rows d p) (hi : i < 2^d) :
    lane (advance d p).b (i+2^d) = lane p.b i := by
  dsimp only [advance]
  rw [join1 hi]

theorem rowc1 {d i : ℕ} {p : Pack} (_h : Rows d p) (hi : i < 2^d) :
    lane (advance d p).c (i+2^d) = lane p.a i := by
  dsimp only [advance]
  rw [join1 hi]

theorem advRows {d : ℕ} {p : Pack} (h : Rows d p) (hd : d < 23) :
    Rows (d+1) (advance d p) := by
  refine ⟨hd, ?_, triJoin (h.c.comp h.a) (h.a.comp h.b) false ?_ ?_,
    triJoin (h.c.comp h.a) h.b true ?_ ?_, triJoin (h.a.comp h.a) h.a true ?_ ?_⟩
  · intro i hi
    dsimp only [advance]
    rw [laneJoin]
    split
    · exact h.id _ (by assumption)
    rename_i hn
    rw [pow_succ] at hi
    have h1 : i-2^d < 2^d := by omega
    rw [incLane hd h1, h.id _ h1, Nat.sub_add_cancel (by omega)]
    intro j hj
    rwa [h.id _ hj]
  · exact fun i hi => rowa0 h hi
  · exact fun i hi => rowa1 h hd hi
  · exact fun i hi => rowb0 h hd hi
  · exact fun i hi => rowb1 h hi
  · exact fun i hi => rowc0 h hd hi
  · exact fun i hi => rowc1 h hi

def pick (x y z : ℕ) (t : Tok) := if t = 0 then x else if t = 1 then y else z

def dst (p : Pack) (t : Tok) := pick p.a p.b p.c t
def reg (p : Pack) (t : Tok) := pick p.x p.y p.z t
def ending (p : Pack) (t : Tok) := pick p.u p.v p.w t

theorem Rows.ofTok {d : ℕ} {p : Pack} (h : Rows d p) (t : Tok) : Tri d (lane (dst p t)) := by
  fin_cases t
  · exact h.a
  · exact h.b
  · exact h.c

theorem Bnds.reg {d : ℕ} {p : Pack} (h : Bnds d p) (t : Tok) : Bnd d (reg p t) := by
  fin_cases t
  · exact h.x
  · exact h.y
  · exact h.z

theorem Bnds.endg {d : ℕ} {p : Pack} (h : Bnds d p) (t : Tok) : Bnd d (ending p t) := by
  fin_cases t
  · exact h.u
  · exact h.v
  · exact h.w

/- Simultaneous semantic invariant for the padded and unpadded words. -/
structure Correct (L Z : ℤ) (d : ℕ) (p : Pack) : Prop where
  rows : Rows d p
  move : ∀ (r : List Tok) (t : Tok), state d (r++[t]) = lane (dst p t) (state d r)
  gain : ∀ (r : List Tok) (t : Tok),
    ideal L Z d (r++[t]) = ideal L Z d r + readS (reg p t) (state d r)
  last : ∀ (r : List Tok) (t : Tok),
    actual L Z d (r++[t]) = ideal L Z d r + readS (ending p t) (state d r)

theorem Correct.two {L Z : ℤ} {d : ℕ} {p : Pack} (h : Correct L Z d p)
    (r : List Tok) (x y : Tok) :
    state d (r++[x,y]) = lane (dst p y) (lane (dst p x) (state d r)) ∧
    ideal L Z d (r++[x,y]) =
      ideal L Z d r + (readS (reg p x) (state d r) + readS (reg p y) (lane (dst p x) (state d r))) ∧
    actual L Z d (r++[x,y]) =
      ideal L Z d r + (readS (reg p x) (state d r) + readS (ending p y) (lane (dst p x) (state d r))) := by
  rw [show r ++ [x,y] = (r ++ [x]) ++ [y] by simp,
    h.move,h.gain,h.last,h.move,h.gain,add_assoc,add_assoc]
  exact ⟨rfl,rfl,rfl⟩

theorem rowx0 {d i : ℕ} {p : Pack} (h : Rows d p) (hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).x i = readS p.x i + readS p.z (lane p.a i) := by
  dsimp only [advance]
  rw [read0 hi, followSum h h.a hi hb.x hb.z]

theorem rowy0 {d i : ℕ} {p : Pack} (h : Rows d p) (hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).y i = readS p.x i + readS p.z (lane p.a i) := by
  dsimp only [advance]
  rw [read0 hi, followSum h h.a hi hb.x hb.z]

theorem rowz0 {d i : ℕ} {p : Pack} (h : Rows d p) (hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).z i = readS p.x i + readS p.x (lane p.a i) := by
  dsimp only [advance]
  rw [read0 hi, followSum h h.a hi hb.x hb.x]

theorem rowu0 {d i : ℕ} {p : Pack} (h : Rows d p) (hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).u i = readS p.x i + readS p.w (lane p.a i) := by
  dsimp only [advance]
  rw [read0 hi, followSum h h.a hi hb.x hb.w]

theorem rowv0 {d i : ℕ} {p : Pack} (_h : Rows d p) (_hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).v i = readS p.u i := by
  dsimp only [advance]
  rw [read0 hi]

theorem roww0 {d i : ℕ} {p : Pack} (_h : Rows d p) (_hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).w i = readS p.u i := by
  dsimp only [advance]
  rw [read0 hi]

theorem rowx1 {d i : ℕ} {p : Pack} (h : Rows d p) (hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).x (i+2^d) = readS p.y i + readS p.x (lane p.b i) := by
  dsimp only [advance]
  rw [read1 hi, followSum h h.b hi hb.y hb.x]

theorem rowy1 {d i : ℕ} {p : Pack} (_h : Rows d p) (_hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).y (i+2^d) = readS p.y i := by
  dsimp only [advance]
  rw [read1 hi]

theorem rowz1 {d i : ℕ} {p : Pack} (_h : Rows d p) (_hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).z (i+2^d) = readS p.x i := by
  dsimp only [advance]
  rw [read1 hi]

theorem rowu1 {d i : ℕ} {p : Pack} (_h : Rows d p) (_hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).u (i+2^d) = readS p.v i := by
  dsimp only [advance]
  rw [read1 hi]

theorem rowv1 {d i : ℕ} {p : Pack} (_h : Rows d p) (_hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).v (i+2^d) = readS p.v i := by
  dsimp only [advance]
  rw [read1 hi]

theorem roww1 {d i : ℕ} {p : Pack} (_h : Rows d p) (_hb : Bnds d p) (hi : i < 2^d) :
    readS (advance d p).w (i+2^d) = readS p.u i := by
  dsimp only [advance]
  rw [read1 hi]

set_option maxHeartbeats 300000 in
theorem checkStep {L Z : ℤ} {d : ℕ} {p : Pack} (h : Correct L Z d p) (m : Pack)
    (rowa0 : ∀ {i}, i < 2^d → lane m.a i = lane p.c (lane p.a i))
    (rowa1 : ∀ {i}, i < 2^d → lane m.a (i+2^d) = lane p.a (lane p.b i) + 2^d)
    (rowb0 : ∀ {i}, i < 2^d → lane m.b i = lane p.c (lane p.a i) + 2^d)
    (rowb1 : ∀ {i}, i < 2^d → lane m.b (i+2^d) = lane p.b i)
    (rowc0 : ∀ {i}, i < 2^d → lane m.c i = lane p.a (lane p.a i) + 2^d)
    (rowc1 : ∀ {i}, i < 2^d → lane m.c (i+2^d) = lane p.a i)
    (rowx0 : ∀ {i}, i < 2^d → readS m.x i = readS p.x i + readS p.z (lane p.a i))
    (rowx1 : ∀ {i}, i < 2^d → readS m.x (i+2^d) = readS p.y i + readS p.x (lane p.b i))
    (rowy0 : ∀ {i}, i < 2^d → readS m.y i = readS p.x i + readS p.z (lane p.a i))
    (rowy1 : ∀ {i}, i < 2^d → readS m.y (i+2^d) = readS p.y i)
    (rowz0 : ∀ {i}, i < 2^d → readS m.z i = readS p.x i + readS p.x (lane p.a i))
    (rowz1 : ∀ {i}, i < 2^d → readS m.z (i+2^d) = readS p.x i)
    (rowu0 : ∀ {i}, i < 2^d → readS m.u i = readS p.x i + readS p.w (lane p.a i))
    (rowu1 : ∀ {i}, i < 2^d → readS m.u (i+2^d) = readS p.v i)
    (rowv0 : ∀ {i}, i < 2^d → readS m.v i = readS p.u i)
    (rowv1 : ∀ {i}, i < 2^d → readS m.v (i+2^d) = readS p.v i)
    (roww0 : ∀ {i}, i < 2^d → readS m.w i = readS p.u i)
    (roww1 : ∀ {i}, i < 2^d → readS m.w (i+2^d) = readS p.u i)
    (r : List Tok) (t : Tok) :
    state (d+1) (r++[t]) = lane (dst m t) (state (d+1) r) ∧
    ideal L Z (d+1) (r++[t]) =
      ideal L Z (d+1) r + readS (reg m t) (state (d+1) r) ∧
    actual L Z (d+1) (r++[t]) =
      ideal L Z (d+1) r + readS (ending m t) (state (d+1) r) := by
  rw [state_add,ideal_add,actual_add,state]
  let q := render false r
  let s := state d q
  have hs : s < 2^d := state_lt _ _
  cases phase false r <;> fin_cases t
  · change state d (q++[0,2]) + 0 =
          lane m.a s ∧
        ideal L Z d (q++[0,2]) = ideal L Z d q + readS m.x s ∧
        actual L Z d (q++[0,2]) = ideal L Z d q + readS m.u s
    obtain ⟨hm,hg,hl⟩ := h.two q 0 2
    exact ⟨hm.trans (rowa0 hs).symm,
      hg.trans (congrArg (ideal L Z d q + ·) (rowx0 hs).symm),
      hl.trans (congrArg (ideal L Z d q + ·) (rowu0 hs).symm)⟩
  · change state d (q++[0,2]) + 2^d =
          lane m.b s ∧
        ideal L Z d (q++[0,2]) = ideal L Z d q + readS m.y s ∧
        actual L Z d (q++[0]) = ideal L Z d q + readS m.v s
    obtain ⟨hm,hg,_⟩ := h.two q 0 2
    exact ⟨(congrArg (· + 2^d) hm).trans (rowb0 hs).symm,
      hg.trans (congrArg (ideal L Z d q + ·) (rowy0 hs).symm),
      (h.last q 0).trans (congrArg (ideal L Z d q + ·) (rowv0 hs).symm)⟩
  · change state d (q++[0,0]) + 2^d =
          lane m.c s ∧
        ideal L Z d (q++[0,0]) = ideal L Z d q + readS m.z s ∧
        actual L Z d (q++[0]) = ideal L Z d q + readS m.w s
    obtain ⟨hm,hg,_⟩ := h.two q 0 0
    exact ⟨(congrArg (· + 2^d) hm).trans (rowc0 hs).symm,
      hg.trans (congrArg (ideal L Z d q + ·) (rowz0 hs).symm),
      (h.last q 0).trans (congrArg (ideal L Z d q + ·) (roww0 hs).symm)⟩
  · change state d (q++[1,0]) + 2^d =
          lane m.a (s+2^d) ∧
        ideal L Z d (q++[1,0]) = ideal L Z d q + readS m.x (s+2^d) ∧
        actual L Z d (q++[1]) = ideal L Z d q + readS m.u (s+2^d)
    obtain ⟨hm,hg,_⟩ := h.two q 1 0
    exact ⟨(congrArg (· + 2^d) hm).trans (rowa1 hs).symm,
      hg.trans (congrArg (ideal L Z d q + ·) (rowx1 hs).symm),
      (h.last q 1).trans (congrArg (ideal L Z d q + ·) (rowu1 hs).symm)⟩
  · change state d (q++[1]) + 0 =
          lane m.b (s+2^d) ∧
        ideal L Z d (q++[1]) = ideal L Z d q + readS m.y (s+2^d) ∧
        actual L Z d (q++[1]) = ideal L Z d q + readS m.v (s+2^d)
    exact ⟨(h.move q 1).trans (rowb1 hs).symm,
      (h.gain q 1).trans (congrArg (ideal L Z d q + ·) (rowy1 hs).symm),
      (h.last q 1).trans (congrArg (ideal L Z d q + ·) (rowv1 hs).symm)⟩
  · change state d (q++[0]) + 0 =
          lane m.c (s+2^d) ∧
        ideal L Z d (q++[0]) = ideal L Z d q + readS m.z (s+2^d) ∧
        actual L Z d (q++[0]) = ideal L Z d q + readS m.w (s+2^d)
    exact ⟨(h.move q 0).trans (rowc1 hs).symm,
      (h.gain q 0).trans (congrArg (ideal L Z d q + ·) (rowz1 hs).symm),
      (h.last q 0).trans (congrArg (ideal L Z d q + ·) (roww1 hs).symm)⟩

theorem advance_ok {L Z : ℤ} {d : ℕ} {p : Pack} (h : Correct L Z d p) (hd : d < 23)
    (hs : safeP d p = true) : Correct L Z (d+1) (advance d p) :=
  have hb := safeP_ok hs
  let g := checkStep h (advance d p)
    (fun hi => (rowa0 h.rows hi)) (fun hi => (rowa1 h.rows hd hi))
    (fun hi => (rowb0 h.rows hd hi)) (fun hi => (rowb1 h.rows hi))
    (fun hi => (rowc0 h.rows hd hi)) (fun hi => (rowc1 h.rows hi))
    (fun hi => (rowx0 h.rows hb hi)) (fun hi => (rowx1 h.rows hb hi))
    (fun hi => (rowy0 h.rows hb hi)) (fun hi => (rowy1 h.rows hb hi))
    (fun hi => (rowz0 h.rows hb hi)) (fun hi => (rowz1 h.rows hb hi))
    (fun hi => (rowu0 h.rows hb hi)) (fun hi => (rowu1 h.rows hb hi))
    (fun hi => (rowv0 h.rows hb hi)) (fun hi => (rowv1 h.rows hb hi))
    (fun hi => (roww0 h.rows hb hi)) (fun hi => (roww1 h.rows hb hi))
  ⟨advRows h.rows hd, fun r t => (g r t).1, fun r t => (g r t).2.1, fun r t => (g r t).2.2⟩

theorem initial_ok {L Z : ℤ} {x y z : ℕ}
    (hs : ∀ t, weight L Z (out t) = readS (pick x y z t) 0) :
    Correct L Z 0 ⟨0,0,0,0,x,y,z,x,y,z⟩ := by
  have tr : Tri 0 (lane 0) := by
    constructor
    · simp [lane]
    intro k hk i hi j hj
    have : i = j := by norm_num at hi hj; omega
    simp [this]
  refine ⟨⟨by decide,?_,tr,tr,tr⟩,?_,?_,?_⟩
  · intro i hi
    have : i = 0 := by norm_num at hi; omega
    simp [this,lane]
  · intro r t
    simp [state,dst,pick,lane]
  · intro r t
    change weight L Z (enc (r++[t])) = weight L Z (enc r) + readS (pick x y z t) 0
    rw [enc_concat,weight_cat,← hs,show enc [t] = out t by simp [enc]]
  · intro r t
    change weight L Z (enc (r++[t])) = weight L Z (enc r) + readS (pick x y z t) 0
    rw [enc_concat,weight_cat,← hs,show enc [t] = out t by simp [enc]]

def Small (d x : ℕ) : Prop := ∀ i < 2^d, lane x i < 8388608

theorem Bnd.small {d x : ℕ} (h : Bnd d x) : Small d x := by
  intro i hi
  exact (h i hi).2.trans (by decide)

theorem min_le_pick {d x y z i : ℕ} (hx : Small d x) (hy : Small d y) (hz : Small d z)
    (hi : i < 2^d) (t : Tok) :
    readS (low d x (low d y z)) i ≤ readS (pick x y z t) i := by
  have h : ∀ j < 2^d, lane y j < 8388608 ∧ lane z j < 8388608 :=
    fun j hj => ⟨hy j hj, hz j hj⟩
  have h' : Small d (low d y z) := by
    intro j hj
    rw [laneLow hj h]
    exact lt_of_le_of_lt (min_le_left _ _) (hy j hj)
  rw [readS, readS, laneLow hi (fun j hj => ⟨hx j hj,h' j hj⟩), laneLow hi h]
  rw [sub_le_sub_iff_right]
  apply Int.ofNat_le.mpr
  fin_cases t
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem packet_eq (d r : ℕ) (p : Pack) :
    packet d p (getMask d p) r =
    low d (addL d p.x (pull d p.e p.a r)) (low d
      (addL d p.y (pull d p.e p.b r))
      (addL d p.z (pull d p.e p.c r))) := rfl

theorem pick_map {x y z : ℕ} {p : Pack} (g : ℕ → ℤ) (f : ℕ → ℕ → ℤ)
    (h0 : g x = f p.x p.a) (h1 : g y = f p.y p.b) (h2 : g z = f p.z p.c) (t : Tok) :
    g (pick x y z t) = f (reg p t) (dst p t) := by
  fin_cases t
  · exact h0
  · exact h1
  · exact h2

theorem packet_le {d r i : ℕ} {p : Pack} (h : Rows d p)
    (hb : Bnds d p) (hr : Bnd d r) (hi : i < 2^d) (t : Tok) :
    readS (packet d p (getMask d p) r) i ≤
      readS (reg p t) i + readS r (lane (dst p t) i) := by
  have h0 := addBound hb.x (followBd h h.a hr)
  have h1 := addBound hb.y (followBd h h.b hr)
  have h2 := addBound hb.z (followBd h h.c hr)
  rw [packet_eq]
  refine (min_le_pick h0 h1 h2 hi t).trans_eq ?_
  exact pick_map (p:=p) (fun v => readS v i)
    (fun w a => readS w i + readS r (lane a i))
    (followSum h h.a hi hb.x hr) (followSum h h.b hi hb.y hr)
    (followSum h h.c hi hb.z hr) t

/- A certificate for the cost of appending n tokens, from the padded left
   endpoint to the true right endpoint. -/
def Lower (L Z : ℤ) (d n r : ℕ) :=
  ∀ a b : List Tok, b.length = n →
    ideal L Z d a + readS r (state d a) ≤ actual L Z d (a++b)

theorem first_ok {L Z : ℤ} {d : ℕ} {p : Pack} (h : Correct L Z d p)
    (hs : safeP d p = true) :
    Lower L Z d 1 (low d p.u (low d p.v p.w)) := by
  intro a b hb
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hb
  rw [h.last]
  have B := safeP_ok hs
  exact add_le_add_right (min_le_pick B.u.small B.v.small B.w.small (state_lt a d) t) _

theorem next_ok {L Z : ℤ} {d n r : ℕ} {p : Pack} (h : Correct L Z d p)
    (hs : safeP d p = true) (hr : safe d r = true) (ih : Lower L Z d n r) :
    Lower L Z d (n+1) (packet d p (getMask d p) r) := by
  intro a b hb
  cases b with
  | nil => simp at hb
  | cons t b =>
    have hz := ih (a++[t]) b (by simpa using hb)
    rw [h.gain,h.move,List.append_assoc,List.singleton_append] at hz
    rw [add_assoc] at hz
    exact le_trans (add_le_add_right
      (packet_le h.rows (safeP_ok hs) (safe_ok hr) (state_lt a d) t) _) hz

theorem final_cmp {d i x y z r : ℕ} {p : Pack}
    (h : Rows d p) (ht : Tri d (lane x)) (hy : Bnd d y) (hz : Bnd d z) (hr : Bnd d r)
    (hi : i < 2^d) (hs : low d z (addL d y (pull d p.e x r)) = z) :
    readS z i ≤ readS y i + readS r (lane x i) := by
  have hl := cmp_ok
    (fun j hj => ⟨hz.small j hj,addBound hy (followBd h ht hr) j hj⟩) hs i hi
  rw [← followSum h ht hi hy hr]
  simp only [readS]
  omega

theorem floor_cmp {d i k r : ℕ} (hk : k < 8388608) (hr : Small d r)
    (hi : i < 2^d) (hs : low d (fill d k) r = fill d k) :
    (k : ℤ)-2097152 ≤ readS r i := by
  have h : Small d (fill d k) := by
    intro j hj
    rwa [laneFill _ _ _ (by omega) hj]
  have hl := cmp_ok (fun j hj => ⟨h j hj,hr j hj⟩) hs i hi
  rw [laneFill _ _ _ (by omega) hi] at hl
  rw [readS]
  omega

/- Comparisons for the empty initial word and for the three possible last
   tokens of a nonempty initial word. -/
def endsOk (d : ℕ) (p : Pack) (m : PMask) (r : ℕ) : Prop :=
  low d (fill d 2097152) r = fill d 2097152 ∧
  low d p.u (addL d p.x (runM d m.a r)) = p.u ∧
  low d p.v (addL d p.y (runM d m.b r)) = p.v ∧
  low d p.w (addL d p.z (runM d m.c r)) = p.w

theorem pick_order {p : Pack} (g : ℕ → ℤ) (f : ℕ → ℕ → ℤ)
    (h0 : g p.u ≤ f p.x p.a) (h1 : g p.v ≤ f p.y p.b) (h2 : g p.w ≤ f p.z p.c) (t : Tok) :
    g (ending p t) ≤ f (reg p t) (dst p t) := by
  fin_cases t
  · exact h0
  · exact h1
  · exact h2

theorem end_bound {L Z : ℤ} {d r : ℕ} {p : Pack} (h : Correct L Z d p)
    (hb : Bnds d p) (hr : Bnd d r) (he : endsOk d p (getMask d p) r)
    (a : List Tok) : actual L Z d a ≤ ideal L Z d a + readS r (state d a) := by
  induction a using List.reverseRecOn with
  | nil =>
    have ht := floor_cmp (by decide) hr.small (state_lt [] d) he.1
    rw [empty_eq]
    omega
  | append_singleton a t _ =>
    rw [h.last,h.gain,h.move,add_assoc]
    apply add_le_add_right
    have hi := state_lt a d
    exact pick_order (p:=p) (fun v => readS v (state d a))
      (fun w x => readS w (state d a) + readS r (lane x (state d a)))
      (final_cmp h.rows h.rows.a hb.x hb.u hr hi he.2.1)
      (final_cmp h.rows h.rows.b hb.y hb.v hr hi he.2.2.1)
      (final_cmp h.rows h.rows.c hb.z hb.w hr hi he.2.2.2) t

theorem mono {L Z : ℤ} {d n r : ℕ} {p : Pack} (h : Correct L Z d p)
    (hs : safeP d p = true) (hr : safe d r = true) (hf : Lower L Z d n r)
    (he : endsOk d p (getMask d p) r) :
    ∀ a b : List Tok, b.length = n → actual L Z d a ≤ actual L Z d (a++b) := by
  intro a b hb
  exact le_trans (end_bound h (safeP_ok hs) (safe_ok hr) he a) (hf a b hb)

open OMA.S_oeis_a288992

/-- Length alone can use two much smaller certificates: 9 iterations, one
    recoding into pairs, then another 10 iterations. -/
def lenTab : ℕ → Pack
  | 0 => ⟨0,0,0,0,2097148,2097149,2097149,2097148,2097149,2097149⟩
  | d+1 => advance d (lenTab d)

def lenSafe : ℕ → Bool
  | 0 => safeP 0 (lenTab 0)
  | d+1 => lenSafe d && safeP (d+1) (lenTab (d+1))

theorem lenSafe_ok {d : ℕ} (hs : lenSafe d = true) (hd : d ≤ 23) :
    Correct (-1) 0 d (lenTab d) ∧ safeP d (lenTab d) = true := by
  induction d with
  | zero =>
    refine ⟨initial_ok ?_,hs⟩
    intro t
    fin_cases t <;> decide
  | succ d ih =>
    rw [lenSafe,Bool.and_eq_true] at hs
    have hg := ih hs.1 (by omega)
    exact ⟨advance_ok hg.1 hd hg.2,hs.2⟩

def lenPacket (d : ℕ) : ℕ → ℕ
  | 0 => low d (lenTab d).u (low d (lenTab d).v (lenTab d).w)
  | n+1 => packet d (lenTab d) (getMask d (lenTab d)) (lenPacket d n)

def packetSafe (d : ℕ) : ℕ → Bool
  | 0 => safe d (lenPacket d 0)
  | n+1 => packetSafe d n && safe d (lenPacket d (n+1))

theorem packetSafe_ok {d n : ℕ} (h : Correct (-1) 0 d (lenTab d))
    (hs : safeP d (lenTab d) = true) (hp : packetSafe d n = true) :
    Lower (-1) 0 d (n+1) (lenPacket d n) ∧ safe d (lenPacket d n) = true := by
  induction n with
  | zero => exact ⟨first_ok h hs,hp⟩
  | succ n ih =>
    rw [packetSafe,Bool.and_eq_true] at hp
    have hz := ih hp.1
    exact ⟨next_ok h hs hz.2 hz.1,hp.2⟩

def shifted (d b : ℕ) : ℕ := addL d (fill d (2097152+b)) (lenPacket d 6)

def growthTest (d b : ℕ) : Prop :=
  lenSafe d = true ∧ packetSafe d 6 = true ∧ safe d (shifted d b) = true ∧
    endsOk d (lenTab d) (getMask d (lenTab d)) (shifted d b)

theorem growth_bound {d b : ℕ} (hd : d ≤ 23) (hb : b < 2097152)
    (ht : growthTest d b) (a c : List Tok) (hc : c.length = 7) :
    (step^[d] (enc (a++c))).length ≤ (step^[d] (enc a)).length + b := by
  obtain ⟨hs,hp,hf,he⟩ := ht
  obtain ⟨h,hs⟩ := lenSafe_ok hs hd
  obtain ⟨hp,hn⟩ := packetSafe_ok h hs hp
  have hx := end_bound h (safeP_ok hs) (safe_ok hf) he a
  have hy := hp a c hc
  have hf : Bnd d (fill d (2097152+b)) := by
    intro i hi
    rw [laneFill _ _ _ (by omega) hi]
    omega
  rw [shifted,readAdd (state_lt a d) hf (safe_ok hn)] at hx
  have hv : readS (fill d (2097152+b)) (state d a) = (b:ℤ) := by
    rw [readS,laneFill _ _ _ (by omega) (state_lt a d)]
    omega
  rw [hv] at hx
  simp only [actual,weight,neg_one_mul,zero_mul,add_zero] at hx hy
  omega

set_option maxHeartbeats 0 in
theorem smallA : growthTest 9 5390 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxHeartbeats 0 in
theorem smallB : growthTest 10 9600 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

open OMA.S_oeis_a288992
open OMA.R_oeis_a288992_R2

theorem codePair (x y : ℕ) :
    ∃ p : List Tok, step [x,y] = enc p ∧ p.length ≤ 1 := by
  rcases blk_cases x y with h|h|h|h <;> rw [h]
  · exact ⟨[0],rfl,by decide⟩
  · exact ⟨[1],rfl,by decide⟩
  · exact ⟨[2],rfl,by decide⟩
  · exact ⟨[],rfl,by decide⟩

theorem codeBound (u : List ℕ) :
    ∃ p : List Tok, step u = enc p ∧ 2*p.length ≤ u.length := by
  match u with
  | [] => exact ⟨[],rfl,by decide⟩
  | [_] => exact ⟨[],rfl,by simp⟩
  | x::y::t =>
    obtain ⟨p,hp,h⟩ := codePair x y
    obtain ⟨q,hq,h'⟩ := codeBound t
    refine ⟨p++q,?_,?_⟩
    · rw [step_cons,hp,hq,enc_concat]
    simp only [List.length_append,List.length_cons]
    omega

theorem codeDiff (u v : List ℕ) :
    ∃ a b : List Tok, step u = enc a ∧ step (u++v) = enc (a++b) ∧
      2*b.length ≤ v.length + 1 := by
  match u with
  | [] =>
    obtain ⟨b,he,h⟩ := codeBound v
    exact ⟨[],b,rfl,he,by omega⟩
  | [x] =>
    obtain ⟨b,he,h⟩ := codeBound (x::v)
    exact ⟨[],b,rfl,he,h⟩
  | x::y::t =>
    obtain ⟨p,hp,_⟩ := codePair x y
    obtain ⟨a,b,ha,hb,h⟩ := codeDiff t v
    refine ⟨p++a,b,?_,?_,h⟩
    · rw [step_cons,hp,ha,enc_concat]
    simp only [List.cons_append,List.append_assoc,enc_concat,step_cons,hp,hb]

theorem expanded {u v : List ℕ} (h : u <+: v) (d : ℕ) :
    step^[d] u <+: step^[d] v := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨r,e⟩ := ih
    rw [← e]
    exact step_prefix _ _

theorem growth_fixed {d b : ℕ} (hd : d ≤ 23) (hb : b < 2097152)
    (ht : growthTest d b) (n : ℕ) (a c : List Tok) (hc : c.length = n*7) :
    (step^[d] (enc (a++c))).length ≤ (step^[d] (enc a)).length + n*b := by
  induction n generalizing a c with
  | zero =>
    simp at hc
    simp [hc]
  | succ n ih =>
    have h1 := growth_bound hd hb ht a (c.take 7) (by rw [List.length_take]; omega)
    have h2 := ih (a++c.take 7) (c.drop 7) (by rw [List.length_drop]; omega)
    rw [List.append_assoc,List.take_append_drop] at h2
    rw [Nat.succ_mul]
    omega

theorem growth_many {d b : ℕ} (hd : d ≤ 23) (hb : b < 2097152)
    (ht : growthTest d b) (n : ℕ) (a c : List Tok) (hc : c.length ≤ n*7) :
    (step^[d] (enc (a++c))).length ≤ (step^[d] (enc a)).length + n*b := by
  let r : List Tok := List.replicate (n*7-c.length) 0
  have hh := growth_fixed hd hb ht n a (c++r) (by
    simp only [r,List.length_append,List.length_replicate]
    omega)
  rw [← List.append_assoc,enc_concat (a++c)] at hh
  exact (expanded (show enc (a++c) <+: enc (a++c) ++ enc r from ⟨_,rfl⟩) d).length_le.trans hh

theorem length_step (a b : List Tok) (hb : b.length = 28) :
    (step^[20] (enc (a++b))).length ≤ (step^[20] (enc a)).length + 28*528511 := by
  have h := growth_fixed (by decide) (by decide) smallA 4 a b hb
  have he : enc a <+: enc (a++b) := ⟨enc b,(enc_concat _ _).symm⟩
  obtain ⟨v,hv⟩ := expanded he 9
  rw [← hv,List.length_append] at h
  obtain ⟨x,y,hx,hy,hh⟩ := codeDiff (step^[9] (enc a)) v
  have ht := growth_many (by decide) (by decide) smallB 1540 x y (by omega)
  have split (t : List ℕ) : step^[20] t = step^[10] (step (step^[9] t)) := by
    rw [Function.iterate_add_apply step 10 (9+1),Function.iterate_succ_apply' step 9 t]
  rw [split, split, ← hv, hx, hy]
  omega

/- Computing the large certificate. Holder lets dsimp evaluate a table
   into numerals before it is reused. Verif pairs each such value with
   a proof by reflexivity of its defining equation. The auxiliary _guard
   checks validate ranges (or mask counts) as the arrays are materialized;
   this also keeps large normalizations sequential. Later correctness proofs
   independently require the relevant safety hypotheses. We split the
   last few layers and each of the three permutations into smaller jobs. -/
structure Verif {α : Type} (x : α) where
  val : α
  same : val = x

inductive Holder {α : Type} (x : α) : Type where
 | mk
def extract {α : Type} {x : α} (_ : Holder x) := x
structure Addr where
  e : Nat
  a : Nat
  b : Nat
  c : Nat
structure Edge where
  x : Nat
  y : Nat
  z : Nat
def nxtAddr (d : Nat) (p : Pack) : Addr :=
  let inc := fill d (1 <<< d)
  let A := pull d p.e p.a
  let B := pull d p.e p.b
  ⟨joinL d p.e (p.e + inc), joinL d (A p.c) (B p.a + inc),
   joinL d (A p.c + inc) p.b, joinL d (A p.a + inc) p.a⟩
def nxtScore (d : Nat) (p : Pack) : Edge :=
  let A := pull d p.e p.a
  let B := pull d p.e p.b
  let g := addL d p.x (A p.z)
  ⟨joinL d g (addL d p.y (B p.x)), joinL d g p.y, joinL d (addL d p.x (A p.x)) p.x⟩
def nxtEnd (d : Nat) (p : Pack) : Edge :=
  let A := pull d p.e p.a
  ⟨joinL d (addL d p.x (A p.w)) p.v, joinL d p.u p.v, joinL d p.u p.u⟩
def makePack (a : Addr) (p q : Edge) : Pack := ⟨a.e,a.a,a.b,a.c,p.x,p.y,p.z,q.x,q.y,q.z⟩
/- Transition tables, from depth 0 to depth 20. -/
noncomputable def D0 : Pack := ⟨0,0,0,0,2097289,2097529,2096432,2097289,2097529,2096432⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD1 : Verif (advance 0 D0) := by
  have _guard : safeP 0 D0 = true := by decide +kernel
  let h : Holder (advance 0 D0) := .mk
  dsimp only [extract, advance, joinL, D0, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D1 : Pack := VD1.val
theorem D1_eq : D1 = advance 0 D0 := VD1.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD2 : Verif (advance 1 D1) := by
  have _guard : safeP 1 D1 = true := by decide +kernel
  let h : Holder (advance 1 D1) := .mk
  dsimp only [extract, advance, joinL, D1, VD1, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D2 : Pack := VD2.val
theorem D2_eq : D2 = advance 1 D1 := VD2.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD3 : Verif (advance 2 D2) := by
  have _guard : safeP 2 D2 = true := by decide +kernel
  let h : Holder (advance 2 D2) := .mk
  dsimp only [extract, advance, joinL, D2, VD2, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D3 : Pack := VD3.val
theorem D3_eq : D3 = advance 2 D2 := VD3.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD4 : Verif (advance 3 D3) := by
  have _guard : safeP 3 D3 = true := by decide +kernel
  let h : Holder (advance 3 D3) := .mk
  dsimp only [extract, advance, joinL, D3, VD3, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D4 : Pack := VD4.val
theorem D4_eq : D4 = advance 3 D3 := VD4.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD5 : Verif (advance 4 D4) := by
  have _guard : safeP 4 D4 = true := by decide +kernel
  let h : Holder (advance 4 D4) := .mk
  dsimp only [extract, advance, joinL, D4, VD4, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D5 : Pack := VD5.val
theorem D5_eq : D5 = advance 4 D4 := VD5.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD6 : Verif (advance 5 D5) := by
  have _guard : safeP 5 D5 = true := by decide +kernel
  let h : Holder (advance 5 D5) := .mk
  dsimp only [extract, advance, joinL, D5, VD5, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D6 : Pack := VD6.val
theorem D6_eq : D6 = advance 5 D5 := VD6.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD7 : Verif (advance 6 D6) := by
  have _guard : safeP 6 D6 = true := by decide +kernel
  let h : Holder (advance 6 D6) := .mk
  dsimp only [extract, advance, joinL, D6, VD6, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D7 : Pack := VD7.val
theorem D7_eq : D7 = advance 6 D6 := VD7.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD8 : Verif (advance 7 D7) := by
  have _guard : safeP 7 D7 = true := by decide +kernel
  let h : Holder (advance 7 D7) := .mk
  dsimp only [extract, advance, joinL, D7, VD7, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D8 : Pack := VD8.val
theorem D8_eq : D8 = advance 7 D7 := VD8.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD9 : Verif (advance 8 D8) := by
  have _guard : safeP 8 D8 = true := by decide +kernel
  let h : Holder (advance 8 D8) := .mk
  dsimp only [extract, advance, joinL, D8, VD8, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D9 : Pack := VD9.val
theorem D9_eq : D9 = advance 8 D8 := VD9.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD10 : Verif (advance 9 D9) := by
  have _guard : safeP 9 D9 = true := by decide +kernel
  let h : Holder (advance 9 D9) := .mk
  dsimp only [extract, advance, joinL, D9, VD9, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D10 : Pack := VD10.val
theorem D10_eq : D10 = advance 9 D9 := VD10.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD11 : Verif (advance 10 D10) := by
  have _guard : safeP 10 D10 = true := by decide +kernel
  let h : Holder (advance 10 D10) := .mk
  dsimp only [extract, advance, joinL, D10, VD10, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D11 : Pack := VD11.val
theorem D11_eq : D11 = advance 10 D10 := VD11.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD12 : Verif (advance 11 D11) := by
  have _guard : safeP 11 D11 = true := by decide +kernel
  let h : Holder (advance 11 D11) := .mk
  dsimp only [extract, advance, joinL, D11, VD11, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D12 : Pack := VD12.val
theorem D12_eq : D12 = advance 11 D11 := VD12.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD13 : Verif (advance 12 D12) := by
  have _guard : safeP 12 D12 = true := by decide +kernel
  let h : Holder (advance 12 D12) := .mk
  dsimp only [extract, advance, joinL, D12, VD12, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D13 : Pack := VD13.val
theorem D13_eq : D13 = advance 12 D12 := VD13.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD14 : Verif (advance 13 D13) := by
  have _guard : safeP 13 D13 = true := by decide +kernel
  let h : Holder (advance 13 D13) := .mk
  dsimp only [extract, advance, joinL, D13, VD13, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D14 : Pack := VD14.val
theorem D14_eq : D14 = advance 13 D13 := VD14.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD15 : Verif (advance 14 D14) := by
  have _guard : safeP 14 D14 = true := by decide +kernel
  let h : Holder (advance 14 D14) := .mk
  dsimp only [extract, advance, joinL, D14, VD14, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D15 : Pack := VD15.val
theorem D15_eq : D15 = advance 14 D14 := VD15.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD16 : Verif (advance 15 D15) := by
  have _guard : safeP 15 D15 = true := by decide +kernel
  let h : Holder (advance 15 D15) := .mk
  dsimp only [extract, advance, joinL, D15, VD15, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D16 : Pack := VD16.val
theorem D16_eq : D16 = advance 15 D15 := VD16.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD17Addr : Verif (nxtAddr 16 D16) := by
  have _guard : safeP 16 D16 = true := by decide +kernel
  let h : Holder (nxtAddr 16 D16) := .mk
  dsimp only [extract, nxtAddr, advance, joinL, D16, VD16, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D17Addr : Addr := VD17Addr.val
theorem D17Addr_eq : D17Addr = nxtAddr 16 D16 := VD17Addr.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD17Score : Verif (nxtScore 16 D16) := by
  have _guard : (D17Addr.e &&& fill 17 15728640) = 0 := by decide +kernel
  let h : Holder (nxtScore 16 D16) := .mk
  dsimp only [extract, nxtScore, advance, joinL, D16, VD16, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D17Score : Edge := VD17Score.val
theorem D17Score_eq : D17Score = nxtScore 16 D16 := VD17Score.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD17End : Verif (nxtEnd 16 D16) := by
  have _guard : safe 17 D17Score.x = true := by decide +kernel
  let h : Holder (nxtEnd 16 D16) := .mk
  dsimp only [extract, nxtEnd, advance, joinL, D16, VD16, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D17End : Edge := VD17End.val
theorem D17End_eq : D17End = nxtEnd 16 D16 := VD17End.same
noncomputable def D17 := makePack D17Addr D17Score D17End
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD18Addr : Verif (nxtAddr 17 D17) := by
  have _guard : safeP 17 D17 = true := by decide +kernel
  let h : Holder (nxtAddr 17 D17) := .mk
  dsimp only [extract, nxtAddr, advance, joinL, D17, makePack, D17Addr, VD17Addr, D17Score, VD17Score, D17End, VD17End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D18Addr : Addr := VD18Addr.val
theorem D18Addr_eq : D18Addr = nxtAddr 17 D17 := VD18Addr.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD18Score : Verif (nxtScore 17 D17) := by
  have _guard : (D18Addr.e &&& fill 18 15728640) = 0 := by decide +kernel
  let h : Holder (nxtScore 17 D17) := .mk
  dsimp only [extract, nxtScore, advance, joinL, D17, makePack, D17Addr, VD17Addr, D17Score, VD17Score, D17End, VD17End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D18Score : Edge := VD18Score.val
theorem D18Score_eq : D18Score = nxtScore 17 D17 := VD18Score.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD18End : Verif (nxtEnd 17 D17) := by
  have _guard : safe 18 D18Score.x = true := by decide +kernel
  let h : Holder (nxtEnd 17 D17) := .mk
  dsimp only [extract, nxtEnd, advance, joinL, D17, makePack, D17Addr, VD17Addr, D17Score, VD17Score, D17End, VD17End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D18End : Edge := VD18End.val
theorem D18End_eq : D18End = nxtEnd 17 D17 := VD18End.same
noncomputable def D18 := makePack D18Addr D18Score D18End
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD19Addr : Verif (nxtAddr 18 D18) := by
  have _guard : safeP 18 D18 = true := by decide +kernel
  let h : Holder (nxtAddr 18 D18) := .mk
  dsimp only [extract, nxtAddr, advance, joinL, D18, makePack, D18Addr, VD18Addr, D18Score, VD18Score, D18End, VD18End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D19Addr : Addr := VD19Addr.val
theorem D19Addr_eq : D19Addr = nxtAddr 18 D18 := VD19Addr.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD19Score : Verif (nxtScore 18 D18) := by
  have _guard : (D19Addr.e &&& fill 19 15728640) = 0 := by decide +kernel
  let h : Holder (nxtScore 18 D18) := .mk
  dsimp only [extract, nxtScore, advance, joinL, D18, makePack, D18Addr, VD18Addr, D18Score, VD18Score, D18End, VD18End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D19Score : Edge := VD19Score.val
theorem D19Score_eq : D19Score = nxtScore 18 D18 := VD19Score.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VD19End : Verif (nxtEnd 18 D18) := by
  have _guard : safe 19 D19Score.x = true := by decide +kernel
  let h : Holder (nxtEnd 18 D18) := .mk
  dsimp only [extract, nxtEnd, advance, joinL, D18, makePack, D18Addr, VD18Addr, D18Score, VD18Score, D18End, VD18End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def D19End : Edge := VD19End.val
theorem D19End_eq : D19End = nxtEnd 18 D18 := VD19End.same
noncomputable def D19 := makePack D19Addr D19Score D19End
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20e : Verif (joinL 19 (D19.e) (D19.e + fill 19 (1 <<< 19))) := by
  have _guard : safeP 19 D19 = true := by decide +kernel
  let h : Holder (joinL 19 (D19.e) (D19.e + fill 19 (1 <<< 19))) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20e : Nat := VP20e.val
theorem P20e_eq : P20e = joinL 19 (D19.e) (D19.e + fill 19 (1 <<< 19)) := VP20e.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20a : Verif (joinL 19 (pull 19 D19.e D19.a D19.c) (pull 19 D19.e D19.b D19.a + fill 19 (1 <<< 19))) := by
  have _guard : (P20e &&& fill 20 15728640) = 0 := by decide +kernel
  let h : Holder (joinL 19 (pull 19 D19.e D19.a D19.c) (pull 19 D19.e D19.b D19.a + fill 19 (1 <<< 19))) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20a : Nat := VP20a.val
theorem P20a_eq : P20a = joinL 19 (pull 19 D19.e D19.a D19.c) (pull 19 D19.e D19.b D19.a + fill 19 (1 <<< 19)) := VP20a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20b : Verif (joinL 19 (pull 19 D19.e D19.a D19.c + fill 19 (1 <<< 19)) (D19.b)) := by
  have _guard : (P20a &&& fill 20 15728640) = 0 := by decide +kernel
  let h : Holder (joinL 19 (pull 19 D19.e D19.a D19.c + fill 19 (1 <<< 19)) (D19.b)) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20b : Nat := VP20b.val
theorem P20b_eq : P20b = joinL 19 (pull 19 D19.e D19.a D19.c + fill 19 (1 <<< 19)) (D19.b) := VP20b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20c : Verif (joinL 19 (pull 19 D19.e D19.a D19.a + fill 19 (1 <<< 19)) (D19.a)) := by
  have _guard : (P20b &&& fill 20 15728640) = 0 := by decide +kernel
  let h : Holder (joinL 19 (pull 19 D19.e D19.a D19.a + fill 19 (1 <<< 19)) (D19.a)) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20c : Nat := VP20c.val
theorem P20c_eq : P20c = joinL 19 (pull 19 D19.e D19.a D19.a + fill 19 (1 <<< 19)) (D19.a) := VP20c.same
noncomputable def DAddr : Addr := ⟨P20e,P20a,P20b,P20c⟩
theorem DAddr_eq : DAddr = nxtAddr 19 D19 := by
  unfold DAddr
  rw [P20e_eq,P20a_eq,P20b_eq,P20c_eq]
  rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20x : Verif (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.z)) (addL 19 D19.y (pull 19 D19.e D19.b D19.x))) := by
  have _guard : (P20c &&& fill 20 15728640) = 0 := by decide +kernel
  let h : Holder (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.z)) (addL 19 D19.y (pull 19 D19.e D19.b D19.x))) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20x : Nat := VP20x.val
theorem P20x_eq : P20x = joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.z)) (addL 19 D19.y (pull 19 D19.e D19.b D19.x)) := VP20x.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20y : Verif (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.z)) (D19.y)) := by
  have _guard : safe 20 P20x = true := by decide +kernel
  let h : Holder (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.z)) (D19.y)) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20y : Nat := VP20y.val
theorem P20y_eq : P20y = joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.z)) (D19.y) := VP20y.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20z : Verif (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.x)) (D19.x)) := by
  have _guard : safe 20 P20y = true := by decide +kernel
  let h : Holder (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.x)) (D19.x)) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20z : Nat := VP20z.val
theorem P20z_eq : P20z = joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.x)) (D19.x) := VP20z.same
noncomputable def DScore : Edge := ⟨P20x,P20y,P20z⟩
theorem DScore_eq : DScore = nxtScore 19 D19 := by
  unfold DScore
  rw [P20x_eq,P20y_eq,P20z_eq]
  rfl
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20u : Verif (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.w)) (D19.v)) := by
  have _guard : safe 20 P20z = true := by decide +kernel
  let h : Holder (joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.w)) (D19.v)) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20u : Nat := VP20u.val
theorem P20u_eq : P20u = joinL 19 (addL 19 D19.x (pull 19 D19.e D19.a D19.w)) (D19.v) := VP20u.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20v : Verif (joinL 19 (D19.u) (D19.v)) := by
  have _guard : safe 20 P20u = true := by decide +kernel
  let h : Holder (joinL 19 (D19.u) (D19.v)) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20v : Nat := VP20v.val
theorem P20v_eq : P20v = joinL 19 (D19.u) (D19.v) := VP20v.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VP20w : Verif (joinL 19 (D19.u) (D19.u)) := by
  have _guard : safe 20 P20v = true := by decide +kernel
  let h : Holder (joinL 19 (D19.u) (D19.u)) := .mk
  dsimp only [extract, joinL, D19, makePack, D19Addr, VD19Addr, D19Score, VD19Score, D19End, VD19End, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def P20w : Nat := VP20w.val
theorem P20w_eq : P20w = joinL 19 (D19.u) (D19.u) := VP20w.same
noncomputable def DEnd : Edge := ⟨P20u,P20v,P20w⟩
theorem DEnd_eq : DEnd = nxtEnd 19 D19 := by
  unfold DEnd
  rw [P20u_eq,P20v_eq,P20w_eq]
  rfl
noncomputable def D20 := makePack DAddr DScore DEnd
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VPMa : Verif (masks 20 D20.e D20.a 20) := by
  have _guard : safeP 20 D20 = true := by decide +kernel
  let h : Holder (masks 20 D20.e D20.a 20) := .mk
  dsimp only [extract, D20, makePack, DAddr, DScore, DEnd, P20e, VP20e, P20a, VP20a, P20b, VP20b, P20c, VP20c, P20x, VP20x, P20y, VP20y, P20z, VP20z, P20u, VP20u, P20v, VP20v, P20w, VP20w, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def PMa : List Nat := VPMa.val
theorem PMa_eq : PMa = masks 20 D20.e D20.a 20 := VPMa.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VPMb : Verif (masks 20 D20.e D20.b 20) := by
  have _guard : PMa.length = 20 := by decide +kernel
  let h : Holder (masks 20 D20.e D20.b 20) := .mk
  dsimp only [extract, D20, makePack, DAddr, DScore, DEnd, P20e, VP20e, P20a, VP20a, P20b, VP20b, P20c, VP20c, P20x, VP20x, P20y, VP20y, P20z, VP20z, P20u, VP20u, P20v, VP20v, P20w, VP20w, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def PMb : List Nat := VPMb.val
theorem PMb_eq : PMb = masks 20 D20.e D20.b 20 := VPMb.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VPMc : Verif (masks 20 D20.e D20.c 20) := by
  have _guard : PMb.length = 20 := by decide +kernel
  let h : Holder (masks 20 D20.e D20.c 20) := .mk
  dsimp only [extract, D20, makePack, DAddr, DScore, DEnd, P20e, VP20e, P20a, VP20a, P20b, VP20b, P20c, VP20c, P20x, VP20x, P20y, VP20y, P20z, VP20z, P20u, VP20u, P20v, VP20v, P20w, VP20w, fill, swp, flp, pull, masks, runM, addL, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def PMc : List Nat := VPMc.val
theorem PMc_eq : PMc = masks 20 D20.e D20.c 20 := VPMc.same
noncomputable def PM : PMask := ⟨PMa,PMb,PMc⟩
theorem PM_eq : PM = getMask 20 D20 := by
  unfold PM
  rw [PMa_eq,PMb_eq,PMc_eq]
  rfl
/- F1 is the terminal minimum, F(n+1) adds one ordinary token before Fn. -/
noncomputable def F1 := low 20 D20.u (low 20 D20.v D20.w)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR1a : Verif (runM 20 PM.a F1) := by
  have _guard : safe 20 F1 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F1) := .mk
  dsimp only [extract, PM, PMa, VPMa, F1, joinL, low, D20, makePack, DEnd, P20u, VP20u, P20v, VP20v, P20w, VP20w, fill, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R1a : Nat := VR1a.val
theorem R1a_eq : R1a = runM 20 PM.a F1 := VR1a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR1b : Verif (runM 20 PM.b F1) := by
  have _guard : safe 20 R1a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F1) := .mk
  dsimp only [extract, PM, PMb, VPMb, F1, joinL, low, D20, makePack, DEnd, P20u, VP20u, P20v, VP20v, P20w, VP20w, fill, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R1b : Nat := VR1b.val
theorem R1b_eq : R1b = runM 20 PM.b F1 := VR1b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR1c : Verif (runM 20 PM.c F1) := by
  have _guard : safe 20 R1b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F1) := .mk
  dsimp only [extract, PM, PMc, VPMc, F1, joinL, low, D20, makePack, DEnd, P20u, VP20u, P20v, VP20v, P20w, VP20w, fill, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R1c : Nat := VR1c.val
theorem R1c_eq : R1c = runM 20 PM.c F1 := VR1c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF2 : Verif (low 20 (addL 20 D20.x R1a) (low 20 (addL 20 D20.y R1b) (addL 20 D20.z R1c))) := by
  have _guard : safe 20 R1c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R1a) (low 20 (addL 20 D20.y R1b) (addL 20 D20.z R1c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R1a, VR1a, R1b, VR1b, R1c, VR1c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F2 : Nat := VF2.val
theorem F2_eq : F2 = low 20 (addL 20 D20.x R1a) (low 20 (addL 20 D20.y R1b) (addL 20 D20.z R1c)) := VF2.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR2a : Verif (runM 20 PM.a F2) := by
  have _guard : safe 20 F2 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F2) := .mk
  dsimp only [extract, PM, PMa, VPMa, F2, VF2, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R2a : Nat := VR2a.val
theorem R2a_eq : R2a = runM 20 PM.a F2 := VR2a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR2b : Verif (runM 20 PM.b F2) := by
  have _guard : safe 20 R2a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F2) := .mk
  dsimp only [extract, PM, PMb, VPMb, F2, VF2, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R2b : Nat := VR2b.val
theorem R2b_eq : R2b = runM 20 PM.b F2 := VR2b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR2c : Verif (runM 20 PM.c F2) := by
  have _guard : safe 20 R2b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F2) := .mk
  dsimp only [extract, PM, PMc, VPMc, F2, VF2, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R2c : Nat := VR2c.val
theorem R2c_eq : R2c = runM 20 PM.c F2 := VR2c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF3 : Verif (low 20 (addL 20 D20.x R2a) (low 20 (addL 20 D20.y R2b) (addL 20 D20.z R2c))) := by
  have _guard : safe 20 R2c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R2a) (low 20 (addL 20 D20.y R2b) (addL 20 D20.z R2c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R2a, VR2a, R2b, VR2b, R2c, VR2c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F3 : Nat := VF3.val
theorem F3_eq : F3 = low 20 (addL 20 D20.x R2a) (low 20 (addL 20 D20.y R2b) (addL 20 D20.z R2c)) := VF3.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR3a : Verif (runM 20 PM.a F3) := by
  have _guard : safe 20 F3 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F3) := .mk
  dsimp only [extract, PM, PMa, VPMa, F3, VF3, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R3a : Nat := VR3a.val
theorem R3a_eq : R3a = runM 20 PM.a F3 := VR3a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR3b : Verif (runM 20 PM.b F3) := by
  have _guard : safe 20 R3a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F3) := .mk
  dsimp only [extract, PM, PMb, VPMb, F3, VF3, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R3b : Nat := VR3b.val
theorem R3b_eq : R3b = runM 20 PM.b F3 := VR3b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR3c : Verif (runM 20 PM.c F3) := by
  have _guard : safe 20 R3b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F3) := .mk
  dsimp only [extract, PM, PMc, VPMc, F3, VF3, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R3c : Nat := VR3c.val
theorem R3c_eq : R3c = runM 20 PM.c F3 := VR3c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF4 : Verif (low 20 (addL 20 D20.x R3a) (low 20 (addL 20 D20.y R3b) (addL 20 D20.z R3c))) := by
  have _guard : safe 20 R3c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R3a) (low 20 (addL 20 D20.y R3b) (addL 20 D20.z R3c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R3a, VR3a, R3b, VR3b, R3c, VR3c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F4 : Nat := VF4.val
theorem F4_eq : F4 = low 20 (addL 20 D20.x R3a) (low 20 (addL 20 D20.y R3b) (addL 20 D20.z R3c)) := VF4.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR4a : Verif (runM 20 PM.a F4) := by
  have _guard : safe 20 F4 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F4) := .mk
  dsimp only [extract, PM, PMa, VPMa, F4, VF4, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R4a : Nat := VR4a.val
theorem R4a_eq : R4a = runM 20 PM.a F4 := VR4a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR4b : Verif (runM 20 PM.b F4) := by
  have _guard : safe 20 R4a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F4) := .mk
  dsimp only [extract, PM, PMb, VPMb, F4, VF4, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R4b : Nat := VR4b.val
theorem R4b_eq : R4b = runM 20 PM.b F4 := VR4b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR4c : Verif (runM 20 PM.c F4) := by
  have _guard : safe 20 R4b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F4) := .mk
  dsimp only [extract, PM, PMc, VPMc, F4, VF4, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R4c : Nat := VR4c.val
theorem R4c_eq : R4c = runM 20 PM.c F4 := VR4c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF5 : Verif (low 20 (addL 20 D20.x R4a) (low 20 (addL 20 D20.y R4b) (addL 20 D20.z R4c))) := by
  have _guard : safe 20 R4c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R4a) (low 20 (addL 20 D20.y R4b) (addL 20 D20.z R4c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R4a, VR4a, R4b, VR4b, R4c, VR4c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F5 : Nat := VF5.val
theorem F5_eq : F5 = low 20 (addL 20 D20.x R4a) (low 20 (addL 20 D20.y R4b) (addL 20 D20.z R4c)) := VF5.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR5a : Verif (runM 20 PM.a F5) := by
  have _guard : safe 20 F5 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F5) := .mk
  dsimp only [extract, PM, PMa, VPMa, F5, VF5, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R5a : Nat := VR5a.val
theorem R5a_eq : R5a = runM 20 PM.a F5 := VR5a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR5b : Verif (runM 20 PM.b F5) := by
  have _guard : safe 20 R5a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F5) := .mk
  dsimp only [extract, PM, PMb, VPMb, F5, VF5, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R5b : Nat := VR5b.val
theorem R5b_eq : R5b = runM 20 PM.b F5 := VR5b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR5c : Verif (runM 20 PM.c F5) := by
  have _guard : safe 20 R5b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F5) := .mk
  dsimp only [extract, PM, PMc, VPMc, F5, VF5, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R5c : Nat := VR5c.val
theorem R5c_eq : R5c = runM 20 PM.c F5 := VR5c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF6 : Verif (low 20 (addL 20 D20.x R5a) (low 20 (addL 20 D20.y R5b) (addL 20 D20.z R5c))) := by
  have _guard : safe 20 R5c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R5a) (low 20 (addL 20 D20.y R5b) (addL 20 D20.z R5c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R5a, VR5a, R5b, VR5b, R5c, VR5c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F6 : Nat := VF6.val
theorem F6_eq : F6 = low 20 (addL 20 D20.x R5a) (low 20 (addL 20 D20.y R5b) (addL 20 D20.z R5c)) := VF6.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR6a : Verif (runM 20 PM.a F6) := by
  have _guard : safe 20 F6 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F6) := .mk
  dsimp only [extract, PM, PMa, VPMa, F6, VF6, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R6a : Nat := VR6a.val
theorem R6a_eq : R6a = runM 20 PM.a F6 := VR6a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR6b : Verif (runM 20 PM.b F6) := by
  have _guard : safe 20 R6a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F6) := .mk
  dsimp only [extract, PM, PMb, VPMb, F6, VF6, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R6b : Nat := VR6b.val
theorem R6b_eq : R6b = runM 20 PM.b F6 := VR6b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR6c : Verif (runM 20 PM.c F6) := by
  have _guard : safe 20 R6b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F6) := .mk
  dsimp only [extract, PM, PMc, VPMc, F6, VF6, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R6c : Nat := VR6c.val
theorem R6c_eq : R6c = runM 20 PM.c F6 := VR6c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF7 : Verif (low 20 (addL 20 D20.x R6a) (low 20 (addL 20 D20.y R6b) (addL 20 D20.z R6c))) := by
  have _guard : safe 20 R6c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R6a) (low 20 (addL 20 D20.y R6b) (addL 20 D20.z R6c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R6a, VR6a, R6b, VR6b, R6c, VR6c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F7 : Nat := VF7.val
theorem F7_eq : F7 = low 20 (addL 20 D20.x R6a) (low 20 (addL 20 D20.y R6b) (addL 20 D20.z R6c)) := VF7.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR7a : Verif (runM 20 PM.a F7) := by
  have _guard : safe 20 F7 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F7) := .mk
  dsimp only [extract, PM, PMa, VPMa, F7, VF7, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R7a : Nat := VR7a.val
theorem R7a_eq : R7a = runM 20 PM.a F7 := VR7a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR7b : Verif (runM 20 PM.b F7) := by
  have _guard : safe 20 R7a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F7) := .mk
  dsimp only [extract, PM, PMb, VPMb, F7, VF7, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R7b : Nat := VR7b.val
theorem R7b_eq : R7b = runM 20 PM.b F7 := VR7b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR7c : Verif (runM 20 PM.c F7) := by
  have _guard : safe 20 R7b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F7) := .mk
  dsimp only [extract, PM, PMc, VPMc, F7, VF7, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R7c : Nat := VR7c.val
theorem R7c_eq : R7c = runM 20 PM.c F7 := VR7c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF8 : Verif (low 20 (addL 20 D20.x R7a) (low 20 (addL 20 D20.y R7b) (addL 20 D20.z R7c))) := by
  have _guard : safe 20 R7c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R7a) (low 20 (addL 20 D20.y R7b) (addL 20 D20.z R7c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R7a, VR7a, R7b, VR7b, R7c, VR7c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F8 : Nat := VF8.val
theorem F8_eq : F8 = low 20 (addL 20 D20.x R7a) (low 20 (addL 20 D20.y R7b) (addL 20 D20.z R7c)) := VF8.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR8a : Verif (runM 20 PM.a F8) := by
  have _guard : safe 20 F8 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F8) := .mk
  dsimp only [extract, PM, PMa, VPMa, F8, VF8, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R8a : Nat := VR8a.val
theorem R8a_eq : R8a = runM 20 PM.a F8 := VR8a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR8b : Verif (runM 20 PM.b F8) := by
  have _guard : safe 20 R8a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F8) := .mk
  dsimp only [extract, PM, PMb, VPMb, F8, VF8, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R8b : Nat := VR8b.val
theorem R8b_eq : R8b = runM 20 PM.b F8 := VR8b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR8c : Verif (runM 20 PM.c F8) := by
  have _guard : safe 20 R8b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F8) := .mk
  dsimp only [extract, PM, PMc, VPMc, F8, VF8, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R8c : Nat := VR8c.val
theorem R8c_eq : R8c = runM 20 PM.c F8 := VR8c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF9 : Verif (low 20 (addL 20 D20.x R8a) (low 20 (addL 20 D20.y R8b) (addL 20 D20.z R8c))) := by
  have _guard : safe 20 R8c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R8a) (low 20 (addL 20 D20.y R8b) (addL 20 D20.z R8c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R8a, VR8a, R8b, VR8b, R8c, VR8c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F9 : Nat := VF9.val
theorem F9_eq : F9 = low 20 (addL 20 D20.x R8a) (low 20 (addL 20 D20.y R8b) (addL 20 D20.z R8c)) := VF9.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR9a : Verif (runM 20 PM.a F9) := by
  have _guard : safe 20 F9 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F9) := .mk
  dsimp only [extract, PM, PMa, VPMa, F9, VF9, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R9a : Nat := VR9a.val
theorem R9a_eq : R9a = runM 20 PM.a F9 := VR9a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR9b : Verif (runM 20 PM.b F9) := by
  have _guard : safe 20 R9a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F9) := .mk
  dsimp only [extract, PM, PMb, VPMb, F9, VF9, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R9b : Nat := VR9b.val
theorem R9b_eq : R9b = runM 20 PM.b F9 := VR9b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR9c : Verif (runM 20 PM.c F9) := by
  have _guard : safe 20 R9b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F9) := .mk
  dsimp only [extract, PM, PMc, VPMc, F9, VF9, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R9c : Nat := VR9c.val
theorem R9c_eq : R9c = runM 20 PM.c F9 := VR9c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF10 : Verif (low 20 (addL 20 D20.x R9a) (low 20 (addL 20 D20.y R9b) (addL 20 D20.z R9c))) := by
  have _guard : safe 20 R9c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R9a) (low 20 (addL 20 D20.y R9b) (addL 20 D20.z R9c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R9a, VR9a, R9b, VR9b, R9c, VR9c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F10 : Nat := VF10.val
theorem F10_eq : F10 = low 20 (addL 20 D20.x R9a) (low 20 (addL 20 D20.y R9b) (addL 20 D20.z R9c)) := VF10.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR10a : Verif (runM 20 PM.a F10) := by
  have _guard : safe 20 F10 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F10) := .mk
  dsimp only [extract, PM, PMa, VPMa, F10, VF10, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R10a : Nat := VR10a.val
theorem R10a_eq : R10a = runM 20 PM.a F10 := VR10a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR10b : Verif (runM 20 PM.b F10) := by
  have _guard : safe 20 R10a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F10) := .mk
  dsimp only [extract, PM, PMb, VPMb, F10, VF10, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R10b : Nat := VR10b.val
theorem R10b_eq : R10b = runM 20 PM.b F10 := VR10b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR10c : Verif (runM 20 PM.c F10) := by
  have _guard : safe 20 R10b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F10) := .mk
  dsimp only [extract, PM, PMc, VPMc, F10, VF10, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R10c : Nat := VR10c.val
theorem R10c_eq : R10c = runM 20 PM.c F10 := VR10c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF11 : Verif (low 20 (addL 20 D20.x R10a) (low 20 (addL 20 D20.y R10b) (addL 20 D20.z R10c))) := by
  have _guard : safe 20 R10c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R10a) (low 20 (addL 20 D20.y R10b) (addL 20 D20.z R10c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R10a, VR10a, R10b, VR10b, R10c, VR10c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F11 : Nat := VF11.val
theorem F11_eq : F11 = low 20 (addL 20 D20.x R10a) (low 20 (addL 20 D20.y R10b) (addL 20 D20.z R10c)) := VF11.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR11a : Verif (runM 20 PM.a F11) := by
  have _guard : safe 20 F11 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F11) := .mk
  dsimp only [extract, PM, PMa, VPMa, F11, VF11, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R11a : Nat := VR11a.val
theorem R11a_eq : R11a = runM 20 PM.a F11 := VR11a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR11b : Verif (runM 20 PM.b F11) := by
  have _guard : safe 20 R11a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F11) := .mk
  dsimp only [extract, PM, PMb, VPMb, F11, VF11, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R11b : Nat := VR11b.val
theorem R11b_eq : R11b = runM 20 PM.b F11 := VR11b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR11c : Verif (runM 20 PM.c F11) := by
  have _guard : safe 20 R11b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F11) := .mk
  dsimp only [extract, PM, PMc, VPMc, F11, VF11, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R11c : Nat := VR11c.val
theorem R11c_eq : R11c = runM 20 PM.c F11 := VR11c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF12 : Verif (low 20 (addL 20 D20.x R11a) (low 20 (addL 20 D20.y R11b) (addL 20 D20.z R11c))) := by
  have _guard : safe 20 R11c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R11a) (low 20 (addL 20 D20.y R11b) (addL 20 D20.z R11c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R11a, VR11a, R11b, VR11b, R11c, VR11c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F12 : Nat := VF12.val
theorem F12_eq : F12 = low 20 (addL 20 D20.x R11a) (low 20 (addL 20 D20.y R11b) (addL 20 D20.z R11c)) := VF12.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR12a : Verif (runM 20 PM.a F12) := by
  have _guard : safe 20 F12 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F12) := .mk
  dsimp only [extract, PM, PMa, VPMa, F12, VF12, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R12a : Nat := VR12a.val
theorem R12a_eq : R12a = runM 20 PM.a F12 := VR12a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR12b : Verif (runM 20 PM.b F12) := by
  have _guard : safe 20 R12a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F12) := .mk
  dsimp only [extract, PM, PMb, VPMb, F12, VF12, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R12b : Nat := VR12b.val
theorem R12b_eq : R12b = runM 20 PM.b F12 := VR12b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR12c : Verif (runM 20 PM.c F12) := by
  have _guard : safe 20 R12b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F12) := .mk
  dsimp only [extract, PM, PMc, VPMc, F12, VF12, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R12c : Nat := VR12c.val
theorem R12c_eq : R12c = runM 20 PM.c F12 := VR12c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF13 : Verif (low 20 (addL 20 D20.x R12a) (low 20 (addL 20 D20.y R12b) (addL 20 D20.z R12c))) := by
  have _guard : safe 20 R12c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R12a) (low 20 (addL 20 D20.y R12b) (addL 20 D20.z R12c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R12a, VR12a, R12b, VR12b, R12c, VR12c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F13 : Nat := VF13.val
theorem F13_eq : F13 = low 20 (addL 20 D20.x R12a) (low 20 (addL 20 D20.y R12b) (addL 20 D20.z R12c)) := VF13.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR13a : Verif (runM 20 PM.a F13) := by
  have _guard : safe 20 F13 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F13) := .mk
  dsimp only [extract, PM, PMa, VPMa, F13, VF13, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R13a : Nat := VR13a.val
theorem R13a_eq : R13a = runM 20 PM.a F13 := VR13a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR13b : Verif (runM 20 PM.b F13) := by
  have _guard : safe 20 R13a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F13) := .mk
  dsimp only [extract, PM, PMb, VPMb, F13, VF13, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R13b : Nat := VR13b.val
theorem R13b_eq : R13b = runM 20 PM.b F13 := VR13b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR13c : Verif (runM 20 PM.c F13) := by
  have _guard : safe 20 R13b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F13) := .mk
  dsimp only [extract, PM, PMc, VPMc, F13, VF13, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R13c : Nat := VR13c.val
theorem R13c_eq : R13c = runM 20 PM.c F13 := VR13c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF14 : Verif (low 20 (addL 20 D20.x R13a) (low 20 (addL 20 D20.y R13b) (addL 20 D20.z R13c))) := by
  have _guard : safe 20 R13c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R13a) (low 20 (addL 20 D20.y R13b) (addL 20 D20.z R13c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R13a, VR13a, R13b, VR13b, R13c, VR13c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F14 : Nat := VF14.val
theorem F14_eq : F14 = low 20 (addL 20 D20.x R13a) (low 20 (addL 20 D20.y R13b) (addL 20 D20.z R13c)) := VF14.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR14a : Verif (runM 20 PM.a F14) := by
  have _guard : safe 20 F14 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F14) := .mk
  dsimp only [extract, PM, PMa, VPMa, F14, VF14, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R14a : Nat := VR14a.val
theorem R14a_eq : R14a = runM 20 PM.a F14 := VR14a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR14b : Verif (runM 20 PM.b F14) := by
  have _guard : safe 20 R14a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F14) := .mk
  dsimp only [extract, PM, PMb, VPMb, F14, VF14, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R14b : Nat := VR14b.val
theorem R14b_eq : R14b = runM 20 PM.b F14 := VR14b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR14c : Verif (runM 20 PM.c F14) := by
  have _guard : safe 20 R14b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F14) := .mk
  dsimp only [extract, PM, PMc, VPMc, F14, VF14, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R14c : Nat := VR14c.val
theorem R14c_eq : R14c = runM 20 PM.c F14 := VR14c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF15 : Verif (low 20 (addL 20 D20.x R14a) (low 20 (addL 20 D20.y R14b) (addL 20 D20.z R14c))) := by
  have _guard : safe 20 R14c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R14a) (low 20 (addL 20 D20.y R14b) (addL 20 D20.z R14c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R14a, VR14a, R14b, VR14b, R14c, VR14c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F15 : Nat := VF15.val
theorem F15_eq : F15 = low 20 (addL 20 D20.x R14a) (low 20 (addL 20 D20.y R14b) (addL 20 D20.z R14c)) := VF15.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR15a : Verif (runM 20 PM.a F15) := by
  have _guard : safe 20 F15 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F15) := .mk
  dsimp only [extract, PM, PMa, VPMa, F15, VF15, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R15a : Nat := VR15a.val
theorem R15a_eq : R15a = runM 20 PM.a F15 := VR15a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR15b : Verif (runM 20 PM.b F15) := by
  have _guard : safe 20 R15a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F15) := .mk
  dsimp only [extract, PM, PMb, VPMb, F15, VF15, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R15b : Nat := VR15b.val
theorem R15b_eq : R15b = runM 20 PM.b F15 := VR15b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR15c : Verif (runM 20 PM.c F15) := by
  have _guard : safe 20 R15b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F15) := .mk
  dsimp only [extract, PM, PMc, VPMc, F15, VF15, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R15c : Nat := VR15c.val
theorem R15c_eq : R15c = runM 20 PM.c F15 := VR15c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF16 : Verif (low 20 (addL 20 D20.x R15a) (low 20 (addL 20 D20.y R15b) (addL 20 D20.z R15c))) := by
  have _guard : safe 20 R15c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R15a) (low 20 (addL 20 D20.y R15b) (addL 20 D20.z R15c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R15a, VR15a, R15b, VR15b, R15c, VR15c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F16 : Nat := VF16.val
theorem F16_eq : F16 = low 20 (addL 20 D20.x R15a) (low 20 (addL 20 D20.y R15b) (addL 20 D20.z R15c)) := VF16.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR16a : Verif (runM 20 PM.a F16) := by
  have _guard : safe 20 F16 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F16) := .mk
  dsimp only [extract, PM, PMa, VPMa, F16, VF16, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R16a : Nat := VR16a.val
theorem R16a_eq : R16a = runM 20 PM.a F16 := VR16a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR16b : Verif (runM 20 PM.b F16) := by
  have _guard : safe 20 R16a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F16) := .mk
  dsimp only [extract, PM, PMb, VPMb, F16, VF16, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R16b : Nat := VR16b.val
theorem R16b_eq : R16b = runM 20 PM.b F16 := VR16b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR16c : Verif (runM 20 PM.c F16) := by
  have _guard : safe 20 R16b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F16) := .mk
  dsimp only [extract, PM, PMc, VPMc, F16, VF16, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R16c : Nat := VR16c.val
theorem R16c_eq : R16c = runM 20 PM.c F16 := VR16c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF17 : Verif (low 20 (addL 20 D20.x R16a) (low 20 (addL 20 D20.y R16b) (addL 20 D20.z R16c))) := by
  have _guard : safe 20 R16c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R16a) (low 20 (addL 20 D20.y R16b) (addL 20 D20.z R16c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R16a, VR16a, R16b, VR16b, R16c, VR16c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F17 : Nat := VF17.val
theorem F17_eq : F17 = low 20 (addL 20 D20.x R16a) (low 20 (addL 20 D20.y R16b) (addL 20 D20.z R16c)) := VF17.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR17a : Verif (runM 20 PM.a F17) := by
  have _guard : safe 20 F17 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F17) := .mk
  dsimp only [extract, PM, PMa, VPMa, F17, VF17, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R17a : Nat := VR17a.val
theorem R17a_eq : R17a = runM 20 PM.a F17 := VR17a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR17b : Verif (runM 20 PM.b F17) := by
  have _guard : safe 20 R17a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F17) := .mk
  dsimp only [extract, PM, PMb, VPMb, F17, VF17, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R17b : Nat := VR17b.val
theorem R17b_eq : R17b = runM 20 PM.b F17 := VR17b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR17c : Verif (runM 20 PM.c F17) := by
  have _guard : safe 20 R17b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F17) := .mk
  dsimp only [extract, PM, PMc, VPMc, F17, VF17, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R17c : Nat := VR17c.val
theorem R17c_eq : R17c = runM 20 PM.c F17 := VR17c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF18 : Verif (low 20 (addL 20 D20.x R17a) (low 20 (addL 20 D20.y R17b) (addL 20 D20.z R17c))) := by
  have _guard : safe 20 R17c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R17a) (low 20 (addL 20 D20.y R17b) (addL 20 D20.z R17c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R17a, VR17a, R17b, VR17b, R17c, VR17c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F18 : Nat := VF18.val
theorem F18_eq : F18 = low 20 (addL 20 D20.x R17a) (low 20 (addL 20 D20.y R17b) (addL 20 D20.z R17c)) := VF18.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR18a : Verif (runM 20 PM.a F18) := by
  have _guard : safe 20 F18 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F18) := .mk
  dsimp only [extract, PM, PMa, VPMa, F18, VF18, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R18a : Nat := VR18a.val
theorem R18a_eq : R18a = runM 20 PM.a F18 := VR18a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR18b : Verif (runM 20 PM.b F18) := by
  have _guard : safe 20 R18a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F18) := .mk
  dsimp only [extract, PM, PMb, VPMb, F18, VF18, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R18b : Nat := VR18b.val
theorem R18b_eq : R18b = runM 20 PM.b F18 := VR18b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR18c : Verif (runM 20 PM.c F18) := by
  have _guard : safe 20 R18b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F18) := .mk
  dsimp only [extract, PM, PMc, VPMc, F18, VF18, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R18c : Nat := VR18c.val
theorem R18c_eq : R18c = runM 20 PM.c F18 := VR18c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF19 : Verif (low 20 (addL 20 D20.x R18a) (low 20 (addL 20 D20.y R18b) (addL 20 D20.z R18c))) := by
  have _guard : safe 20 R18c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R18a) (low 20 (addL 20 D20.y R18b) (addL 20 D20.z R18c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R18a, VR18a, R18b, VR18b, R18c, VR18c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F19 : Nat := VF19.val
theorem F19_eq : F19 = low 20 (addL 20 D20.x R18a) (low 20 (addL 20 D20.y R18b) (addL 20 D20.z R18c)) := VF19.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR19a : Verif (runM 20 PM.a F19) := by
  have _guard : safe 20 F19 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F19) := .mk
  dsimp only [extract, PM, PMa, VPMa, F19, VF19, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R19a : Nat := VR19a.val
theorem R19a_eq : R19a = runM 20 PM.a F19 := VR19a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR19b : Verif (runM 20 PM.b F19) := by
  have _guard : safe 20 R19a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F19) := .mk
  dsimp only [extract, PM, PMb, VPMb, F19, VF19, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R19b : Nat := VR19b.val
theorem R19b_eq : R19b = runM 20 PM.b F19 := VR19b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR19c : Verif (runM 20 PM.c F19) := by
  have _guard : safe 20 R19b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F19) := .mk
  dsimp only [extract, PM, PMc, VPMc, F19, VF19, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R19c : Nat := VR19c.val
theorem R19c_eq : R19c = runM 20 PM.c F19 := VR19c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF20 : Verif (low 20 (addL 20 D20.x R19a) (low 20 (addL 20 D20.y R19b) (addL 20 D20.z R19c))) := by
  have _guard : safe 20 R19c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R19a) (low 20 (addL 20 D20.y R19b) (addL 20 D20.z R19c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R19a, VR19a, R19b, VR19b, R19c, VR19c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F20 : Nat := VF20.val
theorem F20_eq : F20 = low 20 (addL 20 D20.x R19a) (low 20 (addL 20 D20.y R19b) (addL 20 D20.z R19c)) := VF20.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR20a : Verif (runM 20 PM.a F20) := by
  have _guard : safe 20 F20 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F20) := .mk
  dsimp only [extract, PM, PMa, VPMa, F20, VF20, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R20a : Nat := VR20a.val
theorem R20a_eq : R20a = runM 20 PM.a F20 := VR20a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR20b : Verif (runM 20 PM.b F20) := by
  have _guard : safe 20 R20a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F20) := .mk
  dsimp only [extract, PM, PMb, VPMb, F20, VF20, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R20b : Nat := VR20b.val
theorem R20b_eq : R20b = runM 20 PM.b F20 := VR20b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR20c : Verif (runM 20 PM.c F20) := by
  have _guard : safe 20 R20b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F20) := .mk
  dsimp only [extract, PM, PMc, VPMc, F20, VF20, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R20c : Nat := VR20c.val
theorem R20c_eq : R20c = runM 20 PM.c F20 := VR20c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF21 : Verif (low 20 (addL 20 D20.x R20a) (low 20 (addL 20 D20.y R20b) (addL 20 D20.z R20c))) := by
  have _guard : safe 20 R20c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R20a) (low 20 (addL 20 D20.y R20b) (addL 20 D20.z R20c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R20a, VR20a, R20b, VR20b, R20c, VR20c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F21 : Nat := VF21.val
theorem F21_eq : F21 = low 20 (addL 20 D20.x R20a) (low 20 (addL 20 D20.y R20b) (addL 20 D20.z R20c)) := VF21.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR21a : Verif (runM 20 PM.a F21) := by
  have _guard : safe 20 F21 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F21) := .mk
  dsimp only [extract, PM, PMa, VPMa, F21, VF21, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R21a : Nat := VR21a.val
theorem R21a_eq : R21a = runM 20 PM.a F21 := VR21a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR21b : Verif (runM 20 PM.b F21) := by
  have _guard : safe 20 R21a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F21) := .mk
  dsimp only [extract, PM, PMb, VPMb, F21, VF21, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R21b : Nat := VR21b.val
theorem R21b_eq : R21b = runM 20 PM.b F21 := VR21b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR21c : Verif (runM 20 PM.c F21) := by
  have _guard : safe 20 R21b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F21) := .mk
  dsimp only [extract, PM, PMc, VPMc, F21, VF21, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R21c : Nat := VR21c.val
theorem R21c_eq : R21c = runM 20 PM.c F21 := VR21c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF22 : Verif (low 20 (addL 20 D20.x R21a) (low 20 (addL 20 D20.y R21b) (addL 20 D20.z R21c))) := by
  have _guard : safe 20 R21c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R21a) (low 20 (addL 20 D20.y R21b) (addL 20 D20.z R21c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R21a, VR21a, R21b, VR21b, R21c, VR21c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F22 : Nat := VF22.val
theorem F22_eq : F22 = low 20 (addL 20 D20.x R21a) (low 20 (addL 20 D20.y R21b) (addL 20 D20.z R21c)) := VF22.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR22a : Verif (runM 20 PM.a F22) := by
  have _guard : safe 20 F22 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F22) := .mk
  dsimp only [extract, PM, PMa, VPMa, F22, VF22, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R22a : Nat := VR22a.val
theorem R22a_eq : R22a = runM 20 PM.a F22 := VR22a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR22b : Verif (runM 20 PM.b F22) := by
  have _guard : safe 20 R22a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F22) := .mk
  dsimp only [extract, PM, PMb, VPMb, F22, VF22, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R22b : Nat := VR22b.val
theorem R22b_eq : R22b = runM 20 PM.b F22 := VR22b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR22c : Verif (runM 20 PM.c F22) := by
  have _guard : safe 20 R22b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F22) := .mk
  dsimp only [extract, PM, PMc, VPMc, F22, VF22, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R22c : Nat := VR22c.val
theorem R22c_eq : R22c = runM 20 PM.c F22 := VR22c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF23 : Verif (low 20 (addL 20 D20.x R22a) (low 20 (addL 20 D20.y R22b) (addL 20 D20.z R22c))) := by
  have _guard : safe 20 R22c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R22a) (low 20 (addL 20 D20.y R22b) (addL 20 D20.z R22c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R22a, VR22a, R22b, VR22b, R22c, VR22c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F23 : Nat := VF23.val
theorem F23_eq : F23 = low 20 (addL 20 D20.x R22a) (low 20 (addL 20 D20.y R22b) (addL 20 D20.z R22c)) := VF23.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR23a : Verif (runM 20 PM.a F23) := by
  have _guard : safe 20 F23 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F23) := .mk
  dsimp only [extract, PM, PMa, VPMa, F23, VF23, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R23a : Nat := VR23a.val
theorem R23a_eq : R23a = runM 20 PM.a F23 := VR23a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR23b : Verif (runM 20 PM.b F23) := by
  have _guard : safe 20 R23a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F23) := .mk
  dsimp only [extract, PM, PMb, VPMb, F23, VF23, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R23b : Nat := VR23b.val
theorem R23b_eq : R23b = runM 20 PM.b F23 := VR23b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR23c : Verif (runM 20 PM.c F23) := by
  have _guard : safe 20 R23b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F23) := .mk
  dsimp only [extract, PM, PMc, VPMc, F23, VF23, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R23c : Nat := VR23c.val
theorem R23c_eq : R23c = runM 20 PM.c F23 := VR23c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF24 : Verif (low 20 (addL 20 D20.x R23a) (low 20 (addL 20 D20.y R23b) (addL 20 D20.z R23c))) := by
  have _guard : safe 20 R23c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R23a) (low 20 (addL 20 D20.y R23b) (addL 20 D20.z R23c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R23a, VR23a, R23b, VR23b, R23c, VR23c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F24 : Nat := VF24.val
theorem F24_eq : F24 = low 20 (addL 20 D20.x R23a) (low 20 (addL 20 D20.y R23b) (addL 20 D20.z R23c)) := VF24.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR24a : Verif (runM 20 PM.a F24) := by
  have _guard : safe 20 F24 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F24) := .mk
  dsimp only [extract, PM, PMa, VPMa, F24, VF24, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R24a : Nat := VR24a.val
theorem R24a_eq : R24a = runM 20 PM.a F24 := VR24a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR24b : Verif (runM 20 PM.b F24) := by
  have _guard : safe 20 R24a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F24) := .mk
  dsimp only [extract, PM, PMb, VPMb, F24, VF24, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R24b : Nat := VR24b.val
theorem R24b_eq : R24b = runM 20 PM.b F24 := VR24b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR24c : Verif (runM 20 PM.c F24) := by
  have _guard : safe 20 R24b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F24) := .mk
  dsimp only [extract, PM, PMc, VPMc, F24, VF24, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R24c : Nat := VR24c.val
theorem R24c_eq : R24c = runM 20 PM.c F24 := VR24c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF25 : Verif (low 20 (addL 20 D20.x R24a) (low 20 (addL 20 D20.y R24b) (addL 20 D20.z R24c))) := by
  have _guard : safe 20 R24c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R24a) (low 20 (addL 20 D20.y R24b) (addL 20 D20.z R24c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R24a, VR24a, R24b, VR24b, R24c, VR24c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F25 : Nat := VF25.val
theorem F25_eq : F25 = low 20 (addL 20 D20.x R24a) (low 20 (addL 20 D20.y R24b) (addL 20 D20.z R24c)) := VF25.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR25a : Verif (runM 20 PM.a F25) := by
  have _guard : safe 20 F25 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F25) := .mk
  dsimp only [extract, PM, PMa, VPMa, F25, VF25, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R25a : Nat := VR25a.val
theorem R25a_eq : R25a = runM 20 PM.a F25 := VR25a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR25b : Verif (runM 20 PM.b F25) := by
  have _guard : safe 20 R25a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F25) := .mk
  dsimp only [extract, PM, PMb, VPMb, F25, VF25, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R25b : Nat := VR25b.val
theorem R25b_eq : R25b = runM 20 PM.b F25 := VR25b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR25c : Verif (runM 20 PM.c F25) := by
  have _guard : safe 20 R25b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F25) := .mk
  dsimp only [extract, PM, PMc, VPMc, F25, VF25, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R25c : Nat := VR25c.val
theorem R25c_eq : R25c = runM 20 PM.c F25 := VR25c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF26 : Verif (low 20 (addL 20 D20.x R25a) (low 20 (addL 20 D20.y R25b) (addL 20 D20.z R25c))) := by
  have _guard : safe 20 R25c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R25a) (low 20 (addL 20 D20.y R25b) (addL 20 D20.z R25c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R25a, VR25a, R25b, VR25b, R25c, VR25c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F26 : Nat := VF26.val
theorem F26_eq : F26 = low 20 (addL 20 D20.x R25a) (low 20 (addL 20 D20.y R25b) (addL 20 D20.z R25c)) := VF26.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR26a : Verif (runM 20 PM.a F26) := by
  have _guard : safe 20 F26 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F26) := .mk
  dsimp only [extract, PM, PMa, VPMa, F26, VF26, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R26a : Nat := VR26a.val
theorem R26a_eq : R26a = runM 20 PM.a F26 := VR26a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR26b : Verif (runM 20 PM.b F26) := by
  have _guard : safe 20 R26a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F26) := .mk
  dsimp only [extract, PM, PMb, VPMb, F26, VF26, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R26b : Nat := VR26b.val
theorem R26b_eq : R26b = runM 20 PM.b F26 := VR26b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR26c : Verif (runM 20 PM.c F26) := by
  have _guard : safe 20 R26b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F26) := .mk
  dsimp only [extract, PM, PMc, VPMc, F26, VF26, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R26c : Nat := VR26c.val
theorem R26c_eq : R26c = runM 20 PM.c F26 := VR26c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF27 : Verif (low 20 (addL 20 D20.x R26a) (low 20 (addL 20 D20.y R26b) (addL 20 D20.z R26c))) := by
  have _guard : safe 20 R26c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R26a) (low 20 (addL 20 D20.y R26b) (addL 20 D20.z R26c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R26a, VR26a, R26b, VR26b, R26c, VR26c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F27 : Nat := VF27.val
theorem F27_eq : F27 = low 20 (addL 20 D20.x R26a) (low 20 (addL 20 D20.y R26b) (addL 20 D20.z R26c)) := VF27.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR27a : Verif (runM 20 PM.a F27) := by
  have _guard : safe 20 F27 = true := by decide +kernel
  let h : Holder (runM 20 PM.a F27) := .mk
  dsimp only [extract, PM, PMa, VPMa, F27, VF27, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R27a : Nat := VR27a.val
theorem R27a_eq : R27a = runM 20 PM.a F27 := VR27a.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR27b : Verif (runM 20 PM.b F27) := by
  have _guard : safe 20 R27a = true := by decide +kernel
  let h : Holder (runM 20 PM.b F27) := .mk
  dsimp only [extract, PM, PMb, VPMb, F27, VF27, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R27b : Nat := VR27b.val
theorem R27b_eq : R27b = runM 20 PM.b F27 := VR27b.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VR27c : Verif (runM 20 PM.c F27) := by
  have _guard : safe 20 R27b = true := by decide +kernel
  let h : Holder (runM 20 PM.c F27) := .mk
  dsimp only [extract, PM, PMc, VPMc, F27, VF27, swp, runM, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def R27c : Nat := VR27c.val
theorem R27c_eq : R27c = runM 20 PM.c F27 := VR27c.same
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def VF28 : Verif (low 20 (addL 20 D20.x R27a) (low 20 (addL 20 D20.y R27b) (addL 20 D20.z R27c))) := by
  have _guard : safe 20 R27c = true := by decide +kernel
  let h : Holder (low 20 (addL 20 D20.x R27a) (low 20 (addL 20 D20.y R27b) (addL 20 D20.z R27c))) := .mk
  dsimp only [extract, joinL, low, D20, makePack, DScore, P20x, VP20x, P20y, VP20y, P20z, VP20z,
    R27a, VR27a, R27b, VR27b, R27c, VR27c, addL, fill, Nat.reduceShiftLeft,
    Nat.reduceShiftRight, Nat.reduceSub, Nat.reduceXor, Nat.reduceAnd, Nat.reduceOr,
    Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at h
  exact ⟨extract h, rfl⟩
noncomputable def F28 : Nat := VF28.val
theorem F28_eq : F28 = low 20 (addL 20 D20.x R27a) (low 20 (addL 20 D20.y R27b) (addL 20 D20.z R27c)) := VF28.same

theorem D17_eq : D17 = advance 16 D16 := by
  unfold D17
  rw [D17Addr_eq,D17Score_eq,D17End_eq]
  rfl

theorem D18_eq : D18 = advance 17 D17 := by
  unfold D18
  rw [D18Addr_eq,D18Score_eq,D18End_eq]
  rfl

theorem D19_eq : D19 = advance 18 D18 := by
  unfold D19
  rw [D19Addr_eq,D19Score_eq,D19End_eq]
  rfl

theorem D20_eq : D20 = advance 19 D19 := by
  unfold D20
  rw [DAddr_eq,DScore_eq,DEnd_eq]
  rfl

/- Propagate correctness through the transition tables and packet bounds. -/
theorem D0_ok : Correct 857 (-1097) 0 D0 := by
  apply initial_ok
  intro t
  fin_cases t <;> decide

set_option maxHeartbeats 0 in
theorem D1_ok : Correct 857 (-1097) 1 D1 := by
  rw [D1_eq]
  exact advance_ok D0_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D2_ok : Correct 857 (-1097) 2 D2 := by
  rw [D2_eq]
  exact advance_ok D1_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D3_ok : Correct 857 (-1097) 3 D3 := by
  rw [D3_eq]
  exact advance_ok D2_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D4_ok : Correct 857 (-1097) 4 D4 := by
  rw [D4_eq]
  exact advance_ok D3_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D5_ok : Correct 857 (-1097) 5 D5 := by
  rw [D5_eq]
  exact advance_ok D4_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D6_ok : Correct 857 (-1097) 6 D6 := by
  rw [D6_eq]
  exact advance_ok D5_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D7_ok : Correct 857 (-1097) 7 D7 := by
  rw [D7_eq]
  exact advance_ok D6_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D8_ok : Correct 857 (-1097) 8 D8 := by
  rw [D8_eq]
  exact advance_ok D7_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D9_ok : Correct 857 (-1097) 9 D9 := by
  rw [D9_eq]
  exact advance_ok D8_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D10_ok : Correct 857 (-1097) 10 D10 := by
  rw [D10_eq]
  exact advance_ok D9_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D11_ok : Correct 857 (-1097) 11 D11 := by
  rw [D11_eq]
  exact advance_ok D10_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D12_ok : Correct 857 (-1097) 12 D12 := by
  rw [D12_eq]
  exact advance_ok D11_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D13_ok : Correct 857 (-1097) 13 D13 := by
  rw [D13_eq]
  exact advance_ok D12_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D14_ok : Correct 857 (-1097) 14 D14 := by
  rw [D14_eq]
  exact advance_ok D13_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D15_ok : Correct 857 (-1097) 15 D15 := by
  rw [D15_eq]
  exact advance_ok D14_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D16_ok : Correct 857 (-1097) 16 D16 := by
  rw [D16_eq]
  exact advance_ok D15_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D17_ok : Correct 857 (-1097) 17 D17 := by
  rw [D17_eq]
  exact advance_ok D16_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D18_ok : Correct 857 (-1097) 18 D18 := by
  rw [D18_eq]
  exact advance_ok D17_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D19_ok : Correct 857 (-1097) 19 D19 := by
  rw [D19_eq]
  exact advance_ok D18_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D20_ok : Correct 857 (-1097) 20 D20 := by
  rw [D20_eq]
  exact advance_ok D19_ok (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem D20_safe : safeP 20 D20 = true := by decide +kernel

theorem F1_ok : Lower 857 (-1097) 20 1 F1 := first_ok D20_ok D20_safe

set_option maxHeartbeats 0 in
theorem F2_ok : Lower 857 (-1097) 20 2 F2 := by
  rw [F2_eq, R1a_eq,R1b_eq,R1c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F1_ok

set_option maxHeartbeats 0 in
theorem F3_ok : Lower 857 (-1097) 20 3 F3 := by
  rw [F3_eq, R2a_eq,R2b_eq,R2c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F2_ok

set_option maxHeartbeats 0 in
theorem F4_ok : Lower 857 (-1097) 20 4 F4 := by
  rw [F4_eq, R3a_eq,R3b_eq,R3c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F3_ok

set_option maxHeartbeats 0 in
theorem F5_ok : Lower 857 (-1097) 20 5 F5 := by
  rw [F5_eq, R4a_eq,R4b_eq,R4c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F4_ok

set_option maxHeartbeats 0 in
theorem F6_ok : Lower 857 (-1097) 20 6 F6 := by
  rw [F6_eq, R5a_eq,R5b_eq,R5c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F5_ok

set_option maxHeartbeats 0 in
theorem F7_ok : Lower 857 (-1097) 20 7 F7 := by
  rw [F7_eq, R6a_eq,R6b_eq,R6c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F6_ok

set_option maxHeartbeats 0 in
theorem F8_ok : Lower 857 (-1097) 20 8 F8 := by
  rw [F8_eq, R7a_eq,R7b_eq,R7c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F7_ok

set_option maxHeartbeats 0 in
theorem F9_ok : Lower 857 (-1097) 20 9 F9 := by
  rw [F9_eq, R8a_eq,R8b_eq,R8c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F8_ok

set_option maxHeartbeats 0 in
theorem F10_ok : Lower 857 (-1097) 20 10 F10 := by
  rw [F10_eq, R9a_eq,R9b_eq,R9c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F9_ok

set_option maxHeartbeats 0 in
theorem F11_ok : Lower 857 (-1097) 20 11 F11 := by
  rw [F11_eq, R10a_eq,R10b_eq,R10c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F10_ok

set_option maxHeartbeats 0 in
theorem F12_ok : Lower 857 (-1097) 20 12 F12 := by
  rw [F12_eq, R11a_eq,R11b_eq,R11c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F11_ok

set_option maxHeartbeats 0 in
theorem F13_ok : Lower 857 (-1097) 20 13 F13 := by
  rw [F13_eq, R12a_eq,R12b_eq,R12c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F12_ok

set_option maxHeartbeats 0 in
theorem F14_ok : Lower 857 (-1097) 20 14 F14 := by
  rw [F14_eq, R13a_eq,R13b_eq,R13c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F13_ok

set_option maxHeartbeats 0 in
theorem F15_ok : Lower 857 (-1097) 20 15 F15 := by
  rw [F15_eq, R14a_eq,R14b_eq,R14c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F14_ok

set_option maxHeartbeats 0 in
theorem F16_ok : Lower 857 (-1097) 20 16 F16 := by
  rw [F16_eq, R15a_eq,R15b_eq,R15c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F15_ok

set_option maxHeartbeats 0 in
theorem F17_ok : Lower 857 (-1097) 20 17 F17 := by
  rw [F17_eq, R16a_eq,R16b_eq,R16c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F16_ok

set_option maxHeartbeats 0 in
theorem F18_ok : Lower 857 (-1097) 20 18 F18 := by
  rw [F18_eq, R17a_eq,R17b_eq,R17c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F17_ok

set_option maxHeartbeats 0 in
theorem F19_ok : Lower 857 (-1097) 20 19 F19 := by
  rw [F19_eq, R18a_eq,R18b_eq,R18c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F18_ok

set_option maxHeartbeats 0 in
theorem F20_ok : Lower 857 (-1097) 20 20 F20 := by
  rw [F20_eq, R19a_eq,R19b_eq,R19c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F19_ok

set_option maxHeartbeats 0 in
theorem F21_ok : Lower 857 (-1097) 20 21 F21 := by
  rw [F21_eq, R20a_eq,R20b_eq,R20c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F20_ok

set_option maxHeartbeats 0 in
theorem F22_ok : Lower 857 (-1097) 20 22 F22 := by
  rw [F22_eq, R21a_eq,R21b_eq,R21c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F21_ok

set_option maxHeartbeats 0 in
theorem F23_ok : Lower 857 (-1097) 20 23 F23 := by
  rw [F23_eq, R22a_eq,R22b_eq,R22c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F22_ok

set_option maxHeartbeats 0 in
theorem F24_ok : Lower 857 (-1097) 20 24 F24 := by
  rw [F24_eq, R23a_eq,R23b_eq,R23c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F23_ok

set_option maxHeartbeats 0 in
theorem F25_ok : Lower 857 (-1097) 20 25 F25 := by
  rw [F25_eq, R24a_eq,R24b_eq,R24c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F24_ok

set_option maxHeartbeats 0 in
theorem F26_ok : Lower 857 (-1097) 20 26 F26 := by
  rw [F26_eq, R25a_eq,R25b_eq,R25c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F25_ok

set_option maxHeartbeats 0 in
theorem F27_ok : Lower 857 (-1097) 20 27 F27 := by
  rw [F27_eq, R26a_eq,R26b_eq,R26c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F26_ok

set_option maxHeartbeats 0 in
theorem F28_ok : Lower 857 (-1097) 20 28 F28 := by
  rw [F28_eq, R27a_eq,R27b_eq,R27c_eq, PM_eq]
  exact next_ok D20_ok D20_safe (by decide +kernel) F27_ok

set_option maxHeartbeats 0 in
theorem F28_safe : safe 20 F28 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem ends_final : endsOk 20 D20 PM F28 := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem score_step (a b : List Tok) (hb : b.length = 28) :
    actual 857 (-1097) 20 a ≤ actual 857 (-1097) 20 (a++b) := by
  have he := ends_final
  rw [PM_eq] at he
  exact mono D20_ok D20_safe F28_safe F28_ok he a b hb

end A288992Lower

open A288992Lower OMA.S_oeis_a288992

private theorem packetBound28 : OMA.R_oeis_a288992_R2.H2 := by
  intro a b hb
  refine ⟨?_,length_step a b hb⟩
  have hs := score_step a b hb
  simp only [actual,weight] at hs
  have he : enc a <+: enc (a++b) := ⟨enc b,(enc_concat _ _).symm⟩
  obtain ⟨v,hv⟩ := expanded he 20
  have hZ : (step^[20] (enc a)).count 0 ≤ (step^[20] (enc (a++b))).count 0 := by
    rw [← hv, List.count_append]
    omega
  change 100000*((step^[20] (enc a)).length:ℤ)-128001*((step^[20] (enc a)).count 0:ℤ) ≤
    100000*((step^[20] (enc (a++b))).length:ℤ)-128001*((step^[20] (enc (a++b))).count 0:ℤ)
  omega

theorem OMA.solution : OMA.R_oeis_a288992_R2_H2_R1.H1 :=
  (OMA.R_oeis_a288992_R2_H2_R1.bellman_test.mp packetBound28).1
