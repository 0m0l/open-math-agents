import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H4: hypothesis H4 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H4 := ∀ p ∈ ({131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233} : Finset ℕ),     ∀ a : Fin 9 → ℕ, a 0 = 1 → Monotone a → a 8 ≤ p / 2 →     ∀ y : Fin 9 → ℕ, (∀ i : Fin 9, y i % p = a i) →       1 ≤ (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card →       (Finset.univ.filter (fun i : Fin 9 => 2 ∣ y i)).card ≤ 7 →       (∃ i : Fin 9, 8 ∣ y i) →       ∃ s : ℕ, ∀ i : Fin 9,         8 * p ≤ 13 * ((s * y i) % (8 * p)) ∧ 13 * ((s * y i) % (8 * p)) ≤ 96 * p

namespace LR9Cover

open Finset


-- Packed-word lemmas, low-bit address recovery, and the modular lifting identity
-- adapted from LR10 in @rmanola's H3 proof,
-- whose packed-word routines were adapted from @Pampasgras.
-- Source: proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H3.lean
-- at 1bf0460b5ae13ad8e6887e963bdbfb0a22207ca3.

def pack (w : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => ih + f k * 2 ^ (w * k)) n

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem pack_succ (w : Nat) (f : Nat → Nat) (n : Nat) :
    pack w f (n + 1) = pack w f n + f n * 2 ^ (w * n) := rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem pack_lt {w : Nat} {f : Nat → Nat} {n : Nat} (hf : ∀ i < n, f i < 2 ^ w) :
    pack w f n < 2 ^ (w * n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n + 1 ≤ 2 ^ w := hf n (by omega)
    have h3 : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [pack_succ, h3]
    calc pack w f n + f n * 2 ^ (w * n) < 2 ^ (w * n) + f n * 2 ^ (w * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (w * n) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ h2

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem pack_bit {w : Nat} {f : Nat → Nat} {n : Nat} (hf : ∀ i < n, f i < 2 ^ w) (i r : Nat)
    (hi : i < n) (hr : r < w) : (pack w f n).testBit (w * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := pack_lt (fun a (ha : a < n) => hf a (by omega))
    rw [pack_succ, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge i n with h | h
    · have h4 : w * (i + 1) ≤ w * n := Nat.mul_le_mul_left w h
      have : w * i + r < w * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a ha => hf a (by omega)) h]
    · have hn : i = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem pack_add (w : Nat) (f g : Nat → Nat) (n : Nat) :
    pack w f n + pack w g n = pack w (fun a => f a + g a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack_succ, pack_succ, pack_succ, ← ih]; ring

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem pack_zero (w n : Nat) : pack w (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack_succ, ih]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem pack_get {w n : Nat} {f : Nat → Nat} (hf : ∀ i < n, f i < 2 ^ w) {i : Nat}
    (hi : i < n) : (pack w f n >>> (w*i)) % 2 ^ w = f i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < w
  · simp only [hb, decide_true, Bool.true_and]
    exact pack_bit hf i b hi hb
  · simp [hb, Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf i hi) (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_gt hb)))]

def has (m i : Nat) : Bool := m.testBit (8 * i)
def bit (i : Nat) : Nat := 2 ^ (8 * i)
def diff (m r : Nat) : Nat := m ^^^ (m &&& r)

def good (p x t : Nat) : Bool := decide (p ≤ 13 * ((x*t) % p) ∧ 13 * ((x*t) % p) ≤ 12*p)
def bad (p x t : Nat) : Bool := !good p x t

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem bad_comm (p x t : Nat) : bad p x t = bad p t x := by
  simp [bad, good, Nat.mul_comm]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem bad_zero (p t : Nat) (hp : 0 < p) : bad p 0 t = true := by
  simp [bad, good, Nat.ne_of_gt hp]

def row (p n t : Nat) : Nat := pack 8 (fun x => if bad p x t then 1 else 0) n
def table (p n : Nat) : Nat := pack (8*n) (row p n) n
def entry (n tbl t : Nat) : Nat := (tbl >>> (8*n*t)) % 2^(8*n)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem entry_eq (p n t : Nat) (ht : t < n) : entry n (table p n) t = row p n t := by
  apply pack_get _ ht
  intro i hi
  apply pack_lt
  intro j hj
  split <;> decide

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem row_has (p n x t : Nat) (hx : x < n) (ht : t < n) :
    has (entry n (table p n) t) x = bad p x t := by
  rw [entry_eq p n t ht]
  unfold has row
  rw [← Nat.add_zero (8*x), pack_bit (by intro i hi; split <;> decide) x 0 hx (by decide)]
  cases bad p x t <;> decide

def asSet (n m : Nat) : Finset Nat := (range n).filter (fun x => has m x)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
@[simp] theorem mem_asSet {n m x : Nat} : x ∈ asSet n m ↔ x < n ∧ has m x = true := by
  simp [asSet]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem has_and (m r x : Nat) : has (m &&& r) x = (has m x && has r x) := by
  simp [has, Nat.testBit_and]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem has_diff (m r x : Nat) : has (diff m r) x = (has m x && !has r x) := by
  simp only [has, diff, Nat.testBit_xor, Nat.testBit_and]
  cases m.testBit (8*x) <;> cases r.testBit (8*x) <;> decide

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem asSet_diff (n m r : Nat) : asSet n (diff m r) = asSet n m \ asSet n r := by
  ext x
  simp only [mem_asSet, Finset.mem_sdiff, has_diff, Bool.and_eq_true]
  cases has m x <;> cases has r x <;> simp

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem asSet_bit (n i : Nat) (hi : i < n) : asSet n (bit i) = {i} := by
  ext x
  simp only [mem_asSet, has, bit, Nat.testBit_two_pow, Finset.mem_singleton, decide_eq_true_eq]
  omega

def collect (n tbl m : Nat) (r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun t acc => if has m t then acc + entry n tbl t else acc) r

def cnt (p r m x : Nat) : Nat := ((asSet r m).filter fun t => bad p x t).card

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_eq (p n r m : Nat) (hr : r ≤ n) :
    collect n (table p n) m r = pack 8 (cnt p r m) n := by
  induction r with
  | zero =>
    have he : cnt p 0 m = fun _ => 0 := by funext x; simp [cnt, asSet]
    rw [he, pack_zero]
    rfl
  | succ r ih =>
    have hrr : r < n := by omega
    have he : collect n (table p n) m (r+1) =
        (if has m r then collect n (table p n) m r + entry n (table p n) r
         else collect n (table p n) m r) := rfl
    rw [he, ih (by omega)]
    by_cases hm : has m r = true
    · simp only [hm, if_true, entry_eq _ _ _ hrr, row, pack_add]
      congr 1
      funext x
      unfold cnt asSet
      rw [range_add_one]
      by_cases hx : bad p x r = true
      · simp [filter_insert, hm, hx, card_insert_of_notMem, show r ∉ ((range r).filter (fun x => has m x)).filter (fun t => bad p x t) by simp]
      · simp [filter_insert, hm, hx]
    · have hmf : has m r = false := Bool.eq_false_of_not_eq_true hm
      simp only [hmf, Bool.false_eq_true, if_false]
      congr 1
      funext x
      unfold cnt asSet
      rw [range_add_one]
      simp [filter_insert, hm]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem cnt_le (p n m x : Nat) : cnt p n m x ≤ n := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simpa [asSet] using (card_filter_le (range n) (fun x => has m x)))

def ones (n : Nat) : Nat := (2^(8*n)-1)/255

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ones_eq_pack (n : Nat) : ones n = pack 8 (fun _ => 1) n := by
  have key : pack 8 (fun _ => 1) n * 255 = 2^(8*n)-1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hpow : 2^(8*(n+1)) = 2^(8*n)*256 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have hpos : 0 < 2^(8*n) := Nat.two_pow_pos _
      rw [pack_succ, Nat.add_mul, ih, hpow]
      simp only [Nat.one_mul]
      omega
  unfold ones
  rw [← key]
  exact Nat.mul_div_cancel _ (by decide)

-- 各8bitの上位ビットに j 以上の判定を作る。各値が127以下なので桁上がりしない。
def above (n d j : Nat) : Nat := ((d + (128-j) * ones n) >>> 7) &&& ones n

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem pack_const (w n c : Nat) : c * pack w (fun _ => 1) n = pack w (fun _ => c) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack_succ, pack_succ, Nat.mul_add, ih]; ring

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem testBit_seven (z : Nat) (hz : z < 256) : z.testBit 7 = decide (128 ≤ z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  norm_num
  omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem above_has (p n m j x : Nat) (hn : n ≤ 127) (hj : j ≤ 128) (hx : x < n) :
    has (above n (collect n (table p n) m n) j) x = decide (j ≤ cnt p n m x) := by
  have hle := cnt_le p n m x
  unfold above has
  rw [Nat.testBit_and, Nat.testBit_shiftRight, collect_eq p n n m le_rfl]
  rw [show (128-j) * ones n = pack 8 (fun _ => 128-j) n by rw [ones_eq_pack, pack_const]]
  rw [pack_add, Nat.add_comm 7 (8*x), pack_bit (by intro i hi; have := cnt_le p n m i; norm_num; omega) x 7 hx (by decide)]
  have ho : (ones n).testBit (8*x) = true := by
    rw [ones_eq_pack]
    rw [← Nat.add_zero (8*x), pack_bit (by intro i hi; decide) x 0 hx (by decide)]
    decide
  rw [ho, Bool.and_true, testBit_seven _ (by omega)]
  by_cases h : j ≤ cnt p n m x
  · have h' : 128 ≤ cnt p n m x + (128-j) := by omega
    simp [h, h']
  · have h' : ¬ 128 ≤ cnt p n m x + (128-j) := by omega
    simp [h, h']

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_card (p n m : Nat) (hp : 0 < p) (hn : n ≤ 127) (hn0 : 0 < n) :
    collect n (table p n) m n % 256 = (asSet n m).card := by
  rw [collect_eq p n n m le_rfl]
  have h := pack_get (w := 8) (n := n) (f := cnt p n m)
    (by intro i hi; have := cnt_le p n m i; norm_num; omega) hn0
  simp only [Nat.mul_zero, Nat.shiftRight_zero] at h
  rw [show (2^8 : Nat) = 256 by decide] at h
  rw [h]
  simp [cnt, bad_zero p _ hp]

-- 各節は時刻、共通部分の要素数の上限、除外列で構成する。除外列は残りの時刻から部分集合を選ぶためにのみ用いる。
def readSkip : Nat → Nat → Nat × Nat
  | 0, data => (0, data)
  | k+1, data =>
    let (m, rest) := readSkip k (data >>> 7)
    (m ||| bit (data % 128), rest)

-- 仮定した被覆に属する最小の候補を選べるよう、候補を昇順に除去しながら全ての子を検査する。
def walk (sub : Nat → Nat → Nat → Option Nat) (C : Nat) :
    Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, data => some data
  | k+1, i, V, data =>
    if has C i then
      let V' := diff V (bit i)
      match sub i V' data with
      | none => none
      | some next => walk sub C k (i+1) V' next
    else walk sub C k (i+1) V data

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem walk_sound (sub : Nat → Nat → Nat → Option Nat) (n C : Nat) (S : Finset Nat) :
    ∀ (fuel i V data result : Nat), i+fuel ≤ n →
    walk sub C fuel i V data = some result → S ⊆ asSet n V →
    (∃ x ∈ S, i ≤ x ∧ x < i+fuel ∧ has C x = true) →
    ∃ x ∈ S, ∃ V' data' next, x < n ∧ S.erase x ⊆ asSet n V' ∧ sub x V' data' = some next := by
  intro fuel
  induction fuel with
  | zero =>
    intro i V data result hi hwalk hs hc
    obtain ⟨x, hx, hix, hxi, hC⟩ := hc
    omega
  | succ fuel ih =>
    intro i V data result hi hwalk hs hc
    have hin : i < n := by omega
    rw [walk] at hwalk
    by_cases hC : has C i = true
    · simp only [hC, if_true] at hwalk
      generalize hsub : sub i (diff V (bit i)) data = o at hwalk
      cases o with
      | none => simp at hwalk
      | some next =>
        by_cases hmem : i ∈ S
        · refine ⟨i, hmem, diff V (bit i), data, next, hin, ?_, hsub⟩
          rw [asSet_diff, asSet_bit n i hin]
          intro x hx
          have hh := mem_erase.mp hx
          exact mem_sdiff.mpr ⟨hs hh.2, by simpa using hh.1⟩
        · apply ih (i+1) (diff V (bit i)) next result (by omega) hwalk
          · rw [asSet_diff, asSet_bit n i hin]
            intro x hx
            exact mem_sdiff.mpr ⟨hs hx, by simpa using (show x ≠ i by rintro rfl; exact hmem hx)⟩
          · obtain ⟨x, hx, hix, hxi, hCx⟩ := hc
            refine ⟨x, hx, ?_, by omega, hCx⟩
            have : x ≠ i := by rintro rfl; exact hmem hx
            omega
    · simp only [hC] at hwalk
      apply ih (i+1) V data result (by omega) hwalk hs
      obtain ⟨x, hx, hix, hxi, hCx⟩ := hc
      refine ⟨x, hx, ?_, by omega, hCx⟩
      have : x ≠ i := by rintro rfl; contradiction
      omega

-- Gは残りk個の行が各m時刻を覆える場合に、なお必要な時刻数を自身で満たす候補に限定する。
set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem bound_of_cover (p n U W : Nat) (S : Finset Nat) (k m : Nat)
    (hW : asSet n W ⊆ asSet n U)
    (hcard : S.card ≤ k+1)
    (hcov : ∀ t ∈ asSet n U, ∃ x ∈ S, bad p x t = true)
    (hupper : ∀ x ∈ S, cnt p n W x ≤ m) {x : Nat} (hx : x ∈ S) :
    (asSet n W).card ≤ cnt p n W x + k*m := by
  have hw : asSet n W ⊆ S.biUnion (fun y => (asSet n W).filter (fun t => bad p y t)) := by
    intro t ht
    obtain ⟨y, hy, hbad⟩ := hcov t (hW ht)
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨ht, hbad⟩⟩
  have hb := (card_le_card hw).trans Finset.card_biUnion_le
  change (asSet n W).card ≤ ∑ y ∈ S, cnt p n W y at hb
  have he : ∑ y ∈ S, cnt p n W y = cnt p n W x + ∑ y ∈ S.erase x, cnt p n W y := by
    rw [add_comm, Finset.sum_erase_add _ _ hx]
  rw [he] at hb
  have hm : ∑ y ∈ S.erase x, cnt p n W y ≤ k*m := by
    calc
      _ ≤ ∑ _y ∈ S.erase x, m := Finset.sum_le_sum fun y hy => hupper y (mem_of_mem_erase hy)
      _ = (S.erase x).card * m := by simp
      _ ≤ k*m := Nat.mul_le_mul_right m (by have := card_erase_of_mem hx; omega)
  omega

def initUT (n tbl : Nat) : Nat := diff (diff (ones n) (bit 0)) (entry n tbl 1)
def initU (p n : Nat) : Nat := initUT n (table p n)
def initV (n : Nat) : Nat := diff (diff (ones n) (bit 0)) (bit 1)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ones_has (n x : Nat) (hx : x < n) : has (ones n) x = true := by
  unfold has
  rw [ones_eq_pack]
  rw [← Nat.add_zero (8*x), pack_bit (by intro i hi; decide) x 0 hx (by decide)]
  decide

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem asSet_ones (n : Nat) : asSet n (ones n) = range n := by
  ext x
  rw [mem_asSet, mem_range]
  exact ⟨And.left, fun h => ⟨h, ones_has n x h⟩⟩

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem lift (p : Nat) (a y : Fin 9 → Nat) (hy : ∀ i, y i % p = a i)
    (h : ∃ t, ∀ i : Fin 9, good p (a i) t = true) :
    ∃ s : Nat, ∀ i : Fin 9, 8*p ≤ 13*((s*y i)%(8*p)) ∧ 13*((s*y i)%(8*p)) ≤ 96*p := by
  obtain ⟨t, ht⟩ := h
  refine ⟨8*t, fun i => ?_⟩
  have e1 : 8 * t * y i % (8 * p) = 8 * (t * y i % p) := by rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have e2 : t * y i % p = t * a i % p := by rw [← hy i, Nat.mul_mod_mod]
  have hg := ht i
  simp only [good, decide_eq_true_eq, Nat.mul_comm (a i) t] at hg
  rw [e1, e2]
  omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ones_out (n x : Nat) (hx : n ≤ x) : has (ones n) x = false := by
  unfold has
  rw [ones_eq_pack]
  apply Nat.testBit_lt_two_pow
  have h := pack_lt (w := 8) (n := n) (f := fun _ => 1) (by intro i hi; decide)
  exact h.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 8 hx))


-- 部分集合を除いたとき、各時刻のパック値を再計算せずに差し引く。
set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_succ (n tbl m r : Nat) : collect n tbl m (r+1) =
    if has m r then collect n tbl m r + entry n tbl r else collect n tbl m r := rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_partition (n tbl U R r : Nat) :
    collect n tbl (diff U R) r + collect n tbl (U &&& R) r = collect n tbl U r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [collect_succ, collect_succ, collect_succ, has_diff, has_and]
    cases hu : has U r <;> cases hr : has R r <;> simp [hu,hr] <;> omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_diff_eq (n tbl U R r : Nat) :
    collect n tbl U r - collect n tbl (U &&& R) r = collect n tbl (diff U R) r := by
  have h := collect_partition n tbl U R r
  omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_zero_mask (n tbl r : Nat) : collect n tbl 0 r = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [collect_succ, has, ih]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem has_bit_eq (i t : Nat) : has (bit i) t = decide (i=t) := by
  simp only [has, bit, Nat.testBit_two_pow]
  by_cases h : i=t
  · simp [h]
  · have h' : 8*i ≠ 8*t := by omega
    simp [h, h']

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_single (n tbl U i r : Nat) :
    collect n tbl (U &&& bit i) r = if i<r ∧ has U i = true then entry n tbl i else 0 := by
  induction r with
  | zero => simp [collect]
  | succ r ih =>
    rw [collect_succ, has_and, has_bit_eq, ih]
    by_cases hi : i = r
    · subst i
      cases hu : has U r <;> simp [hu]
    · have hlt : i < r+1 ↔ i < r := by omega
      simp [hi, hlt]

-- base256の桁位置は、最低位の立ったビットを255^2で割った余りから得られる。
-- 任意のマスクに対して正しくなるよう、範囲とビットを確認し、必要なら通常の走査を使う。
def lowIndex (n m : Nat) : Nat := ((Nat.gcd m (2^(8*n)) % 65025)-1)/255

def sparse (n tbl : Nat) : Nat → Nat → Nat
  | 0, m => collect n tbl m n
  | k+1, m =>
    if m = 0 then 0 else
      let x := lowIndex n m
      if x<n ∧ has m x = true then entry n tbl x + sparse n tbl k (diff m (bit x))
      else collect n tbl m n

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem sparse_eq (n tbl fuel m : Nat) : sparse n tbl fuel m = collect n tbl m n := by
  induction fuel generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [sparse]
    split
    · rename_i he
      subst m
      exact (collect_zero_mask n tbl n).symm
    · dsimp only
      split
      · rename_i h
        let x := lowIndex n m
        have hx : x<n ∧ has m x = true := h
        change entry n tbl x + sparse n tbl k (diff m (bit x)) = collect n tbl m n
        rw [ih]
        have hpart := collect_partition n tbl m (bit x) n
        rw [collect_single, if_pos hx] at hpart
        omega
      · rfl

-- 1bitで格納した行表の各ビットを8bit間隔の位置に移す。
-- 各素数の展開結果は、元の定義から計算する表との等式をカーネルで検査する。
def spreadWords (N steps code : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) code (fun j x =>
    let k := N / 2^(j+1)
    let mask := ((2^(8*N)-1)/(2^(8*k)-1)) * (2^k-1)
    (x ||| (x <<< (7*k))) &&& mask) steps


set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem walk_congr_labels (sub : Nat → Nat → Nat → Option Nat) (fuel i C E V data : Nat)
    (h : ∀ j, i ≤ j → j < i+fuel → has C j = has E j) :
    walk sub C fuel i V data = walk sub E fuel i V data := by
  induction fuel generalizing i V data with
  | zero => rfl
  | succ k ih =>
    have hci := h i le_rfl (by omega)
    simp only [walk, hci]
    by_cases he : has E i = true
    · simp only [he, if_true]
      cases hs : sub i (diff V (bit i)) data with
      | none => simp only [hs]
      | some next =>
        simp only [hs]
        apply ih
        intro j hj hj'
        exact h j (by omega) (by omega)
    · have hef : has E i = false := Bool.eq_false_of_not_eq_true he
      simp only [hef, Bool.false_eq_true, if_false]
      apply ih
      intro j hj hj'
      exact h j (by omega) (by omega)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem walk_zero (sub : Nat → Nat → Nat → Option Nat) (fuel i V data : Nat) :
    walk sub 0 fuel i V data = some data := by
  induction fuel generalizing i with
  | zero => rfl
  | succ k ih => simp [walk, has, ih]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem walk_skip (sub : Nat → Nat → Nat → Option Nat) (C fuel gap i V data : Nat)
    (h : ∀ j, i ≤ j → j < i+gap → has C j = false) :
    walk sub C (fuel+gap) i V data = walk sub C fuel (i+gap) V data := by
  induction gap generalizing i with
  | zero => simp
  | succ k ih =>
    have hci := h i le_rfl (by omega)
    rw [show fuel+(k+1) = (fuel+k)+1 by omega, walk, hci]
    simp only [Bool.false_eq_true, if_false]
    have h' : ∀ j, i+1 ≤ j → j < i+1+k → has C j = false := by
      intro j hj hj'
      exact h j (by omega) (by omega)
    rw [ih (i+1) h']
    rw [show i+1+k = i+(k+1) by omega]

-- 空白の範囲をマスクで確認して、次の候補まで直接進む。
-- 任意の入力に対して完全な走査と一致するよう、条件不成立時は従来の走査を行う。
def walkJump (sub : Nat → Nat → Nat → Option Nat) (n : Nat) :
    Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, i, C, V, data => walk sub C (n-i) i V data
  | k+1, i, C, V, data =>
    bif Nat.beq C 0 then some data else
      let x := lowIndex n C
      bif Nat.ble i x && Nat.blt x n && has C x && Nat.beq (C &&& ones x) 0 then
        let V' := diff V (bit x)
        match sub x V' data with
        | none => none
        | some next => walkJump sub n k (x+1) (diff C (bit x)) V' next
      else walk sub C (n-i) i V data

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem walkJump_eq (sub : Nat → Nat → Nat → Option Nat) (n fuel i C V data : Nat) :
    walkJump sub n fuel i C V data = walk sub C (n-i) i V data := by
  induction fuel generalizing i C V data with
  | zero => rfl
  | succ k ih =>
    rw [walkJump]
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, Bool.and_eq_true, and_assoc]
    split
    · rename_i he
      subst C
      exact (walk_zero sub (n-i) i V data).symm
    · split
      · rename_i h
        let x := lowIndex n C
        have hx : i≤x ∧ x<n ∧ has C x=true ∧ C &&& ones x = 0 := h
        rcases hx with ⟨hix, hxn, hxC, hpre⟩
        have hzero : ∀ j, i ≤ j → j < i+(x-i) → has C j = false := by
          intro j hj hj'
          have hlt : j < x := by omega
          have hh := congrArg (fun m => has m j) hpre
          rw [has_and, ones_has x j hlt, Bool.and_true, show has 0 j = false by simp [has]] at hh
          exact hh
        have hstep : walk sub C (n-i) i V data = walk sub C (n-x) x V data := by
          calc
            _ = walk sub C ((n-x)+(x-i)) i V data := by rw [show (n-x)+(x-i) = n-i by omega]
            _ = walk sub C (n-x) (i+(x-i)) V data := walk_skip sub C (n-x) (x-i) i V data hzero
            _ = walk sub C (n-x) x V data := by rw [show i+(x-i)=x by omega]
        rw [hstep, show n-x = (n-(x+1))+1 by omega, walk, hxC]
        simp only [if_true]
        cases hs : sub x (diff V (bit x)) data with
        | none => simp only [hs]
        | some next =>
          simp only [hs]
          rw [ih]
          apply walk_congr_labels
          intro j hj hj'
          have hne : x≠j := by omega
          rw [has_diff, has_bit_eq]
          have hne' : lowIndex n C ≠ j := hne
          simp [hne']
      · rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem has_or (m r x : Nat) : has (m ||| r) x = (has m x || has r x) := by
  simp [has, Nat.testBit_or]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem collect_union_bit (n tbl U R B r : Nat) :
    collect n tbl (U &&& (R ||| B)) r =
      collect n tbl (U &&& B) r + collect n tbl (diff U B &&& R) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [collect_succ, has_and, has_or, has_diff]
    cases hu : has U r <;> cases hr : has R r <;> cases hb : has B r <;>
      simp [hu,hr,hb] <;> omega

-- 除外列のラベルを復号した時点で行の値を足す。重複したラベルは一度だけ扱う。
def readExcluded (n tbl : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, data => (0, data)
  | k+1, U, data =>
    let x := data%128
    let (cost, tail) := readExcluded n tbl k (diff U (bit x)) (data >>> 7)
    (bif Nat.blt x n && has U x then entry n tbl x + cost else cost, tail)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem readExcluded_eq (n tbl k U data : Nat) :
    readExcluded n tbl k U data =
      (collect n tbl (U &&& (readSkip k data).1) n, (readSkip k data).2) := by
  induction k generalizing U data with
  | zero => simp [readExcluded, readSkip, collect_zero_mask]
  | succ k ih =>
    rw [readExcluded, readSkip, ih]
    dsimp only
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq]
    rw [collect_union_bit, collect_single]
    split <;> simp_all

-- カーネル内の分岐ではBoolを直接使い、等価性の証明では元の条件式に戻す。
def sparseB (n tbl : Nat) : Nat → Nat → Nat
  | 0, m => collect n tbl m n
  | k+1, m =>
    bif Nat.beq m 0 then 0 else
      let x := lowIndex n m
      bif Nat.blt x n && has m x then entry n tbl x + sparseB n tbl k (diff m (bit x))
      else collect n tbl m n

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem sparseB_eq (n tbl fuel m : Nat) : sparseB n tbl fuel m = sparse n tbl fuel m := by
  induction fuel generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [sparseB, sparse]
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.blt_eq, Bool.and_eq_true, ih]


-- 剰余とその符号反転を同じラベルとして扱う。
def low (p z : Nat) : Nat := min (z%p) (p-z%p)
def scale (p a x : Nat) : Nat := low p (a*x)
def domain (n : Nat) : Finset Nat := (range n).erase 0

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
@[simp] theorem mem_domain {n x : Nat} : x ∈ domain n ↔ 0<x ∧ x<n := by
  simp only [domain, mem_erase, mem_range]
  omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem low_le (p z : Nat) : low p z ≤ p/2 := by
  have h1 := min_le_left (z%p) (p-z%p)
  have h2 := min_le_right (z%p) (p-z%p)
  unfold low
  omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem low_id (p x : Nat) (hp : 0<p) (hx : x≤p/2) : low p x = x := by
  have hxp : x<p := by omega
  have hmin : x≤p-x := by omega
  simp [low, Nat.mod_eq_of_lt hxp, min_eq_left hmin]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem low_mul_left (p z y : Nat) (hp : 0<p) : low p (low p z*y) = low p (z*y) := by
  let r := z%p
  have hr : r<p := Nat.mod_lt _ hp
  have hrMul : (r*y)%p = (z*y)%p := Nat.mod_mul_mod z y p
  by_cases h : r≤p-r
  · rw [show low p z = r by change min r (p-r) = r; exact min_eq_left h]
    unfold low
    rw [hrMul]
  · rw [show low p z = p-r by change min r (p-r) = p-r; exact min_eq_right (by omega)]
    let u := ((p-r)*y)%p
    let v := (r*y)%p
    have hsum : (p-r)*y+r*y = p*y := by rw [← Nat.add_mul, Nat.sub_add_cancel hr.le]
    have huv : (u+v)%p=0 := by
      dsimp [u,v]
      rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
    have hu : u<p := Nat.mod_lt _ hp
    have hv : v<p := Nat.mod_lt _ hp
    have hq : (u+v)/p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have heq := Nat.mod_add_div (u+v) p
    rw [huv] at heq
    have hcases : u+v=0 ∨ u+v=p := by
      have he : (u+v)/p=0 ∨ (u+v)/p=1 := by
        rcases Nat.eq_zero_or_pos ((u+v)/p) with h0 | hpos
        · exact Or.inl h0
        · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hq) hpos)
      rcases he with h0 | h1
      · left; rw [h0, Nat.mul_zero, Nat.zero_add] at heq; omega
      · right; rw [h1, Nat.mul_one, Nat.zero_add] at heq; omega
    unfold low
    rw [← hrMul]
    change min u (p-u) = min v (p-v)
    rcases hcases with h0 | h1
    · have hu0 : u=0 := by omega
      have hv0 : v=0 := by omega
      simp [hu0,hv0]
    · have hpu : p-u=v := by omega
      have hpv : p-v=u := by omega
      rw [hpu,hpv,min_comm]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem scale_comm (p a b : Nat) : scale p a b = scale p b a := by
  simp [scale, Nat.mul_comm]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem scale_assoc (p a b c : Nat) (hp : 0<p) :
    scale p (scale p a b) c = scale p a (scale p b c) := by
  unfold scale
  rw [low_mul_left p (a*b) c hp, Nat.mul_comm a (low p (b*c)), low_mul_left p (b*c) a hp]
  congr 1
  ring

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem scale_one (p n x : Nat) (hp : 0<p) (hn : n=p/2+1) (hx : x∈domain n) : scale p 1 x = x := by
  have hx' := (mem_domain.mp hx).2
  unfold scale
  rw [Nat.one_mul, low_id p x hp (by omega)]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem scale_zero (p a : Nat) : scale p a 0 = 0 := by simp [scale, low]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem good_low (p x t : Nat) (hp : 0<p) :
    good p x t = decide (p≤13*low p (x*t)) := by
  unfold good low
  have hr := Nat.mod_lt (x*t) hp
  by_cases h : (x*t)%p≤p-(x*t)%p
  · rw [min_eq_left h]
    apply decide_eq_decide.mpr
    omega
  · rw [min_eq_right (by omega : p-(x*t)%p≤(x*t)%p)]
    apply decide_eq_decide.mpr
    omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem bad_scale (p a x t : Nat) (hp : 0<p) :
    bad p (scale p a x) t = bad p x (scale p a t) := by
  simp only [bad, good_low p _ _ hp]
  have he : scale p (scale p a x) t = scale p x (scale p a t) := by
    rw [scale_comm p a x, scale_assoc p x a t hp]
  change low p (scale p a x*t) = low p (x*scale p a t) at he
  rw [he]

def InverseLaw (p n : Nat) : Prop :=
  ∀ a∈domain n, ∃ b∈domain n, scale p a b = 1

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem scale_cancel (p n a b x : Nat) (hp : 0<p) (hn : n=p/2+1)
    (hab : scale p a b=1) (hx : x∈domain n) : scale p b (scale p a x)=x := by
  rw [← scale_assoc p b a x hp, scale_comm p b a, hab, scale_one p n x hp hn hx]

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem scale_mem (p n a x : Nat) (hp : 0<p) (hn : n=p/2+1) (hi : InverseLaw p n)
    (ha : a∈domain n) (hx : x∈domain n) : scale p a x ∈ domain n := by
  apply mem_domain.mpr
  have hle : scale p a x < n := by
    unfold scale
    have := low_le p (a*x)
    omega
  refine ⟨?_,hle⟩
  obtain ⟨b,hb,hab⟩ := hi a ha
  have hcancel := scale_cancel p n a b x hp hn hab hx
  by_contra h
  have h0 : scale p a x=0 := by omega
  rw [h0,scale_zero] at hcancel
  have := (mem_domain.mp hx).1
  omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem scale_injective (p n a x y : Nat) (hp : 0<p) (hn : n=p/2+1) (hi : InverseLaw p n)
    (ha : a∈domain n) (hx : x∈domain n) (hy : y∈domain n)
    (hxy : scale p a x=scale p a y) : x=y := by
  obtain ⟨b,hb,hab⟩ := hi a ha
  calc
    x = scale p b (scale p a x) := (scale_cancel p n a b x hp hn hab hx).symm
    _ = scale p b (scale p a y) := congrArg (scale p b) hxy
    _ = y := scale_cancel p n a b y hp hn hab hy

def CoversAll (p n : Nat) (S : Finset Nat) : Prop :=
  S ⊆ domain n ∧ S.card≤9 ∧ ∀ t∈domain n, ∃ x∈S, bad p x t = true

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem cover_scale (p n a : Nat) (S : Finset Nat) (hp : 0<p) (hn : n=p/2+1)
    (hi : InverseLaw p n) (ha : a∈domain n) (hs : CoversAll p n S) :
    CoversAll p n (S.image (scale p a)) := by
  rcases hs with ⟨hS,hcard,hcov⟩
  refine ⟨?_,card_image_le.trans hcard,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact scale_mem p n a x hp hn hi ha (hS hx)
  · intro t ht
    obtain ⟨x,hx,hbad⟩ := hcov (scale p a t) (scale_mem p n a t hp hn hi ha ht)
    exact ⟨scale p a x,mem_image.mpr ⟨x,hx,rfl⟩,by rw [bad_scale p a x t hp]; exact hbad⟩

def NoEarlier (p : Nat) (S : Finset Nat) (earlier : List Nat) : Prop :=
  ∀ x∈S, ∀ y∈S, ∀ a∈earlier, scale p x a ≠ y

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem noEarlier_scale (p n a : Nat) (S : Finset Nat) (earlier : List Nat)
    (hp : 0<p) (hn : n=p/2+1) (hi : InverseLaw p n) (ha : a∈domain n)
    (hS : S⊆domain n) (hea : ∀ r∈earlier, r∈domain n) (h : NoEarlier p S earlier) :
    NoEarlier p (S.image (scale p a)) earlier := by
  intro x hx y hy r hr he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  rw [scale_assoc p a u r hp] at he
  have he' := scale_injective p n a (scale p u r) v hp hn hi ha
    (scale_mem p n u r hp hn hi (hS hu) (hea r hr)) (hS hv) he
  exact h u hu v hv r hr he'

-- 先に選ぶ比率を作る行の組を候補集合から除く。
def forbiddenMask (p x : Nat) : List Nat → Nat
  | [] => 0
  | r::rs => bit (scale p x r) ||| forbiddenMask p x rs

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem forbidden_zero (p x y : Nat) (earlier : List Nat)
    (h : ∀ a∈earlier, scale p x a ≠ y) : has (forbiddenMask p x earlier) y = false := by
  induction earlier with
  | nil => simp [forbiddenMask,has]
  | cons r rs ih =>
    rw [forbiddenMask,has_or,has_bit_eq,ih]
    · have hn := h r (List.mem_cons_self ..)
      simp [hn]
    · intro a ha
      exact h a (List.mem_cons_of_mem r ha)

def compRow (p n : Nat) (earlier : List Nat) (x : Nat) : Nat :=
  diff (diff (diff (ones n) (bit 0)) (bit x)) (forbiddenMask p x earlier)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem comp_has (p n x y : Nat) (earlier : List Nat) (hy : y∈domain n) (hxy : x≠y)
    (h : ∀ a∈earlier, scale p x a ≠ y) : has (compRow p n earlier x) y = true := by
  obtain ⟨hy0,hyn⟩ := mem_domain.mp hy
  have h0 : (0:Nat)≠y := by omega
  simp [compRow, has_diff, has_bit_eq, ones_has n y hyn, h0, hxy, forbidden_zero p x y earlier h]

def PairCompat (compat : Nat → Nat) (S : Finset Nat) : Prop :=
  ∀ x∈S, ∀ y∈S, x≠y → has (compat x) y=true

def CoversComp (p n k U V : Nat) (compat : Nat → Nat) : Prop :=
  ∃ S : Finset Nat, S ⊆ asSet n V ∧ S.card ≤ k ∧
    (∀ t∈asSet n U, ∃ x∈S, bad p x t=true) ∧ PairCompat compat S

def checkComp (n tbl : Nat) (compat : Nat → Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | k+1, U, V, data =>
    let q := data % 128
    let m := (data >>> 7) % 32
    let (excluded, tail) := readSkip ((data >>> 12) % 32) (data >>> 17)
    let W := diff U excluded
    let D := collect n tbl W n
    let G := V &&& above n D ((D % 256) - k*m)
    let C := G &&& entry n tbl q
    if q<n ∧ has U q=true ∧ V &&& above n D (m+1) = 0 then
      if C=0 then some tail else
        walk (fun i V' next => checkComp n tbl compat k (diff U (entry n tbl i)) (V' &&& compat i) next) C n 0 G tail
    else none

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem checkComp_sound (p n : Nat) (compat : Nat → Nat) (hp : 0 < p) (hn0 : 0 < n) (hn : n ≤ 127) :
    ∀ k U V data result, checkComp n (table p n) compat k U V data = some result →
      ¬ CoversComp p n k U V compat := by
  intro k
  induction k with
  | zero =>
    intro U V data result h
    simp [checkComp] at h
  | succ k ih =>
    intro U V data result hc hcov
    rcases hcov with ⟨S, hs, hcard, hcov, hcompat⟩
    let q := data % 128
    let m := (data >>> 7) % 32
    let excluded := (readSkip ((data >>> 12) % 32) (data >>> 17)).1
    let tail := (readSkip ((data >>> 12) % 32) (data >>> 17)).2
    let W := diff U excluded
    let D := collect n (table p n) W n
    let G := V &&& above n D ((D % 256)-k*m)
    let C := G &&& entry n (table p n) q
    change (if q < n ∧ has U q = true ∧ V &&& above n D (m+1) = 0 then
      if C = 0 then some tail else
        walk (fun i V' next => checkComp n (table p n) compat k (diff U (entry n (table p n) i)) (V' &&& compat i) next) C n 0 G tail
      else none) = some result at hc
    split at hc
    · rename_i htest
      rcases htest with ⟨hq, hUq, hu⟩
      have hm : m+1 ≤ 128 := by dsimp [m]; omega
      have hupper : ∀ x ∈ S, cnt p n W x ≤ m := by
        intro x hx
        obtain ⟨hxn, hvx⟩ := mem_asSet.mp (hs hx)
        have hz := congrArg (fun t => has t x) hu
        rw [has_and, hvx, Bool.true_and, show has 0 x = false by simp [has]] at hz
        rw [show D = collect n (table p n) W n by rfl, above_has p n W (m+1) x hn hm hxn] at hz
        simp at hz
        omega
      have hW : asSet n W ⊆ asSet n U := by
        rw [show W = diff U excluded by rfl, asSet_diff]
        exact sdiff_subset
      have hD : D % 256 = (asSet n W).card := collect_card p n W hp hn hn0
      have hDj : D % 256 - k*m ≤ 128 := by
        have hle := cnt_le p n W 0
        rw [show cnt p n W 0 = (asSet n W).card by simp [cnt, bad_zero p _ hp]] at hle
        omega
      have hsG : S ⊆ asSet n G := by
        intro x hx
        obtain ⟨hxn, hvx⟩ := mem_asSet.mp (hs hx)
        apply mem_asSet.mpr
        refine ⟨hxn, ?_⟩
        have hbound := bound_of_cover p n U W S k m hW hcard hcov hupper hx
        rw [show G = V &&& above n D (D%256-k*m) by rfl, has_and, hvx, Bool.true_and]
        rw [show D = collect n (table p n) W n by rfl, above_has p n W _ x hn hDj hxn]
        rw [hD]
        exact decide_eq_true (by omega)
      obtain ⟨x, hx, hbad⟩ := hcov q (mem_asSet.mpr ⟨hq, hUq⟩)
      obtain ⟨hxn, hxG⟩ := mem_asSet.mp (hsG hx)
      have hcand : has C x = true := by
        rw [show C = G &&& entry n (table p n) q by rfl, has_and, hxG, Bool.true_and, row_has p n x q hxn hq]
        exact hbad
      have hC0 : C ≠ 0 := by intro he; simp [he, has] at hcand
      rw [if_neg hC0] at hc
      obtain ⟨z, hz, V', data', next, hzn, hsz, hsub⟩ :=
        walk_sound _ n C S n 0 G tail result (by omega) hc hsG ⟨x, hx, by omega, by omega, hcand⟩
      apply ih _ _ _ _ hsub
      refine ⟨S.erase z, ?_, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨hyne,hyS⟩ := mem_erase.mp hy
        obtain ⟨hyn,hyV⟩ := mem_asSet.mp (hsz hy)
        refine mem_asSet.mpr ⟨hyn,?_⟩
        rw [has_and,hyV,Bool.true_and]
        exact hcompat z hz y hyS (Ne.symm hyne)
      · have := card_erase_of_mem hz; omega
      · intro t ht
        rw [asSet_diff] at ht
        obtain ⟨htu, htrow⟩ := mem_sdiff.mp ht
        obtain ⟨u, huS, hubad⟩ := hcov t htu
        have htn := (mem_asSet.mp htu).1
        refine ⟨u, mem_erase.mpr ⟨?_, huS⟩, hubad⟩
        intro he
        subst u
        apply htrow
        refine mem_asSet.mpr ⟨htn, ?_⟩
        rw [row_has p n t z htn hzn, bad_comm]
        exact hubad
      · intro x hx y hy hxy
        exact hcompat x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
    · simp at hc

def checkCompFast (n tbl : Nat) (compat : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _ => none
  | k+1, U, V, DU, data =>
    let q := data % 128
    let m := (data >>> 7) % 32
    let (excludedCost, tail) := readExcluded n tbl ((data >>> 12) % 32) U (data >>> 17)
    let D := DU-excludedCost
    let G := V &&& above n D ((D % 256) - k*m)
    let C := G &&& entry n tbl q
    bif Nat.blt q n && has U q && Nat.beq (V &&& above n D (m+1)) 0 then
      bif Nat.beq C 0 then some tail else
        walkJump (fun i V' next =>
          let row := entry n tbl i
          checkCompFast n tbl compat k (diff U row) (V' &&& compat i)
            (DU - sparseB n tbl n (U &&& row)) next) n n 0 C G tail
    else none

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem checkCompFast_eq (n tbl : Nat) (compat : Nat → Nat) (k U V data : Nat) :
    checkCompFast n tbl compat k U V (collect n tbl U n) data = checkComp n tbl compat k U V data := by
  induction k generalizing U V data with
  | zero => rfl
  | succ k ih =>
    rw [checkCompFast, checkComp]
    simp only [Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, and_assoc]
    rw [readExcluded_eq]
    cases hr : readSkip ((data >>> 12) % 32) (data >>> 17) with
    | mk excluded tail =>
      simp only [hr, sparseB_eq, sparse_eq, collect_diff_eq, walkJump_eq, Nat.sub_zero, ih]

abbrev RatioCert := Nat × Nat × Nat

abbrev ValidPair (p n : Nat) (c : RatioCert) : Prop :=
  1<c.1 ∧ c.1<n ∧ 1<c.2.1 ∧ c.2.1<n ∧ scale p c.1 c.2.1=1

def orderOK (p n : Nat) (certs : List RatioCert) : Bool :=
  (certs.all fun c => decide (ValidPair p n c)) &&
  (List.range n).all fun a => bif Nat.blt 1 a then certs.any (fun c => a==c.1 || a==c.2.1) else true

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem order_valid (p n : Nat) (certs : List RatioCert) (h : orderOK p n certs=true) :
    ∀ c∈certs, ValidPair p n c := by
  intro c hc
  unfold orderOK at h
  simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.1 c hc)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem order_contains (p n : Nat) (certs : List RatioCert) (h : orderOK p n certs=true) :
    ∀ a∈domain n, a≠1 → ∃ c∈certs, a=c.1 ∨ a=c.2.1 := by
  intro a ha ha1
  obtain ⟨ha0,han⟩ := mem_domain.mp ha
  have hal : 1<a := by omega
  unfold orderOK at h
  simp only [Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.2 a (List.mem_range.mpr han)
  have hb : Nat.blt 1 a=true := by simpa using hal
  rw [hb] at hh
  change certs.any (fun c => a==c.1 || a==c.2.1) = true at hh
  obtain ⟨c,hc,he⟩ := List.any_eq_true.mp hh
  refine ⟨c,hc,?_⟩
  simpa only [Bool.or_eq_true,beq_iff_eq] using he

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem inverse_of_order (p n : Nat) (certs : List RatioCert) (hp : 2≤p) (hn : n=p/2+1)
    (h : orderOK p n certs=true) : InverseLaw p n := by
  intro a ha
  by_cases ha1 : a=1
  · subst a
    exact ⟨1,ha,scale_one p n 1 (by omega) hn ha⟩
  · obtain ⟨c,hc,he⟩ := order_contains p n certs h a ha ha1
    obtain ⟨hr,hrn,hi,hin,hri⟩ := order_valid p n certs h c hc
    rcases he with he | he
    · exact ⟨c.2.1,mem_domain.mpr ⟨by omega,hin⟩,by rw [he,hri]⟩
    · exact ⟨c.1,mem_domain.mpr ⟨by omega,hrn⟩,by rw [he,scale_comm,hri]⟩

def ratioU (n tbl r : Nat) : Nat := diff (initUT n tbl) (entry n tbl r)
def ratioV (p n : Nat) (earlier : List Nat) (r : Nat) : Nat := compRow p n earlier 1 &&& compRow p n earlier r

def checkRatios (p n tbl : Nat) : List Nat → List RatioCert → Bool
  | _, [] => true
  | earlier, (r,inv,code)::cs =>
    let U := ratioU n tbl r
    let V := ratioV p n earlier r
    decide (checkCompFast n tbl (compRow p n earlier) 7 U V (collect n tbl U n) code = some 0) &&
    checkRatios p n tbl (r::inv::earlier) cs

-- 各比率の根は1の行を除いた時刻集合からさらにrの行を除く。
-- 共通の根のパック値を一度だけ計算し、その差を利用する。
def checkRatiosFast (p n tbl D0 : Nat) : List Nat → List RatioCert → Bool
  | _, [] => true
  | earlier, (r,inv,code)::cs =>
    let U := ratioU n tbl r
    let V := ratioV p n earlier r
    let D := D0 - sparseB n tbl n (initUT n tbl &&& entry n tbl r)
    decide (checkCompFast n tbl (compRow p n earlier) 7 U V D code = some 0) &&
    checkRatiosFast p n tbl D0 (r::inv::earlier) cs

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem checkRatiosFast_eq (p n tbl : Nat) (earlier : List Nat) (certs : List RatioCert) :
    checkRatiosFast p n tbl (collect n tbl (initUT n tbl) n) earlier certs =
      checkRatios p n tbl earlier certs := by
  induction certs generalizing earlier with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨r,inv,code⟩
    rw [checkRatiosFast,checkRatios]
    simp only [sparseB_eq,sparse_eq,collect_diff_eq,ratioU,ih]
    rfl

def CurrentRelation (p : Nat) (S : Finset Nat) (r inv : Nat) : Prop :=
  ∃ x∈S, ∃ y∈S, scale p x r=y ∨ scale p x inv=y

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem asSet_domain (n : Nat) (hn : 0<n) : asSet n (diff (ones n) (bit 0)) = domain n := by
  rw [asSet_diff,asSet_ones,asSet_bit n 0 hn]
  ext x
  simp [domain] <;> omega

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ratioCase_sound (p n : Nat) (S : Finset Nat) (earlier : List Nat) (c : RatioCert)
    (hp : 2≤p) (hn : n=p/2+1) (hi : InverseLaw p n)
    (hS : CoversAll p n S) (hea : ∀ a∈earlier, a∈domain n) (hNo : NoEarlier p S earlier)
    (hc : ValidPair p n c) (hrel : CurrentRelation p S c.1 c.2.1)
    (hcheck : ¬ CoversComp p n 7 (ratioU n (table p n) c.1) (ratioV p n earlier c.1) (compRow p n earlier)) : False := by
  have hp0 : 0<p := by omega
  have hn1 : 1<n := by omega
  let r := c.1
  let inv := c.2.1
  obtain ⟨hr,hrn,hi',hin,hrinv⟩ := hc
  have hrDom : r∈domain n := mem_domain.mpr ⟨by omega,hrn⟩
  have hinDom : inv∈domain n := mem_domain.mpr ⟨by omega,hin⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hrel
  have hpair : ∃ u∈S, ∃ v∈S, scale p u r=v := by
    rcases hxy with hxy | hxy
    · exact ⟨x,hx,y,hy,hxy⟩
    · refine ⟨y,hy,x,hx,?_⟩
      rw [← hxy, scale_assoc p x inv r hp0, scale_comm p inv r, hrinv, scale_comm p x 1,
        scale_one p n x hp0 hn (hS.1 hx)]
  obtain ⟨u,hu,v,hv,huv⟩ := hpair
  obtain ⟨w,hw,huw⟩ := hi u (hS.1 hu)
  have hwu : scale p w u=1 := by rw [scale_comm,huw]
  let T := S.image (scale p w)
  have hT : CoversAll p n T := cover_scale p n w S hp0 hn hi hw hS
  have h1T : 1∈T := mem_image.mpr ⟨u,hu,hwu⟩
  have hrT : r∈T := by
    refine mem_image.mpr ⟨v,hv,?_⟩
    rw [← huv, ← scale_assoc p w u r hp0, hwu, scale_one p n r hp0 hn hrDom]
  have hNoT : NoEarlier p T earlier := noEarlier_scale p n w S earlier hp0 hn hi hw hS.1 hea hNo
  let R := (T.erase 1).erase r
  have hrne : r≠1 := by omega
  have hrErase : r∈T.erase 1 := mem_erase.mpr ⟨hrne,hrT⟩
  apply hcheck
  refine ⟨R,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨haneR,ha'⟩ := mem_erase.mp ha
    obtain ⟨hane1,haT⟩ := mem_erase.mp ha'
    have haDom := hT.1 haT
    have h1C := comp_has p n 1 a earlier haDom (Ne.symm hane1) (fun i hi => hNoT 1 h1T a haT i hi)
    have hrC := comp_has p n r a earlier haDom (Ne.symm haneR) (fun i hi => hNoT r hrT a haT i hi)
    refine mem_asSet.mpr ⟨(mem_domain.mp haDom).2,?_⟩
    change has (compRow p n earlier 1 &&& compRow p n earlier r) a = true
    simp [has_and,h1C,hrC]
  · have hCard := hT.2.1
    have hR : R.card = T.card-1-1 := by
      unfold R
      rw [card_erase_of_mem hrErase,card_erase_of_mem h1T]
    omega
  · intro t ht
    rw [ratioU,initUT,asSet_diff,asSet_diff,asSet_domain n (by omega)] at ht
    obtain ⟨ht1,htr⟩ := mem_sdiff.mp ht
    obtain ⟨htDom,htnot1⟩ := mem_sdiff.mp ht1
    have htn := (mem_domain.mp htDom).2
    obtain ⟨a,haT,habad⟩ := hT.2.2 t htDom
    have hane1 : a≠1 := by
      intro he
      subst a
      apply htnot1
      exact mem_asSet.mpr ⟨htn,by rw [row_has p n t 1 htn hn1,bad_comm]; exact habad⟩
    have haner : a≠r := by
      intro he
      subst a
      apply htr
      exact mem_asSet.mpr ⟨htn,by rw [row_has p n t r htn hrn,bad_comm]; exact habad⟩
    exact ⟨a,mem_erase.mpr ⟨haner,mem_erase.mpr ⟨hane1,haT⟩⟩,habad⟩
  · intro a ha b hb hab
    have haT := mem_of_mem_erase (mem_of_mem_erase ha)
    have hbT := mem_of_mem_erase (mem_of_mem_erase hb)
    exact comp_has p n a b earlier (hT.1 hbT) hab (fun i hi => hNoT a haT b hbT i hi)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ratioWalk_sound (p n : Nat) (S : Finset Nat) (hp : 2≤p) (hn : n=p/2+1)
    (hnb : n≤127) (hi : InverseLaw p n) (hS : CoversAll p n S) (h1S : 1∈S) :
    ∀ earlier certs,
      (∀ c∈certs, ValidPair p n c) →
      (∀ a∈domain n, a≠1 → a∈earlier ∨ ∃ c∈certs, a=c.1 ∨ a=c.2.1) →
      (∀ a∈earlier, a∈domain n) → NoEarlier p S earlier →
      checkRatios p n (table p n) earlier certs=true → False := by
  classical
  intro earlier certs
  induction certs generalizing earlier with
  | nil =>
    intro hvalid hall hea hNo hcheck
    let t := p/2
    have ht : t∈domain n := by apply mem_domain.mpr; dsimp [t]; omega
    obtain ⟨x,hx,hbad⟩ := hS.2.2 t ht
    by_cases hx1 : x=1
    · subst x
      have htp : t<p := by dsimp [t]; omega
      have hg : good p 1 t=true := by
        unfold good
        simp only [Nat.one_mul, Nat.mod_eq_of_lt htp, decide_eq_true_eq]
        dsimp [t]
        omega
      simp [bad,hg] at hbad
    · have hxE : x∈earlier := by
        rcases hall x (hS.1 hx) hx1 with he | he
        · exact he
        · obtain ⟨c,hc,_⟩ := he; simp at hc
      apply hNo 1 h1S x hx x hxE
      exact scale_one p n x (by omega) hn (hS.1 hx)
  | cons c cs ih =>
    intro hvalid hall hea hNo hcheck
    obtain ⟨hr,hrn,hi',hin,hrinv⟩ := hvalid c (List.mem_cons_self ..)
    rcases c with ⟨r,inv,code⟩
    change 1 < r at hr
    change r < n at hrn
    change 1 < inv at hi'
    change inv < n at hin
    change scale p r inv = 1 at hrinv
    have hc : ValidPair p n (r,inv,code) := ⟨hr,hrn,hi',hin,hrinv⟩
    have hrDom : r∈domain n := mem_domain.mpr ⟨by omega,hrn⟩
    have hinDom : inv∈domain n := mem_domain.mpr ⟨by omega,hin⟩
    have hp0 : 0<p := by omega
    have hn0 : 0<n := by omega
    change (decide (checkCompFast n (table p n) (compRow p n earlier) 7
        (ratioU n (table p n) r) (ratioV p n earlier r)
        (collect n (table p n) (ratioU n (table p n) r) n) code = some 0) &&
      checkRatios p n (table p n) (r::inv::earlier) cs)=true at hcheck
    simp only [Bool.and_eq_true] at hcheck
    obtain ⟨hfirst,hrest⟩ := hcheck
    have hfast := of_decide_eq_true hfirst
    rw [checkCompFast_eq] at hfast
    have hnc := checkComp_sound p n (compRow p n earlier) hp0 hn0 hnb 7
      (ratioU n (table p n) r) (ratioV p n earlier r) code 0 hfast
    by_cases hrel : CurrentRelation p S r inv
    · exact ratioCase_sound p n S earlier (r,inv,code) hp hn hi hS hea hNo hc hrel hnc
    · apply ih (r::inv::earlier) ?_ ?_ ?_ ?_ hrest
      · intro c hc'
        exact hvalid c (List.mem_cons_of_mem _ hc')
      · intro a ha ha1
        rcases hall a ha ha1 with he | he
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
        · obtain ⟨c,hc',hca⟩ := he
          rcases List.mem_cons.mp hc' with heq | htail
          · subst c
            rcases hca with hca | hca
            · left; rw [hca]; exact List.mem_cons_self ..
            · left; rw [hca]; exact List.mem_cons_of_mem r (List.mem_cons_self ..)
          · exact Or.inr ⟨c,htail,hca⟩
      · intro a ha
        rcases List.mem_cons.mp ha with ha | ha
        · subst a; exact hrDom
        · rcases List.mem_cons.mp ha with ha | ha
          · subst a; exact hinDom
          · exact hea a ha
      · intro x hx y hy a ha he
        rcases List.mem_cons.mp ha with ha | ha
        · subst a; exact hrel ⟨x,hx,y,hy,Or.inl he⟩
        · rcases List.mem_cons.mp ha with ha | ha
          · subst a; exact hrel ⟨x,hx,y,hy,Or.inr he⟩
          · exact hNo x hx y hy a ha he

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ratio_noCover (p n : Nat) (certs : List RatioCert) (hp : 2≤p) (hn : n=p/2+1) (hnb : n≤127)
    (horder : orderOK p n certs=true) (hcheck : checkRatios p n (table p n) [] certs=true) :
    ∀ S : Finset Nat, 1∈S → ¬ CoversAll p n S := by
  intro S h1S hS
  refine ratioWalk_sound p n S hp hn hnb (inverse_of_order p n certs hp hn horder) hS h1S [] certs
    (order_valid p n certs horder) ?_ ?_ ?_ hcheck
  · intro a ha ha1
    exact Or.inr (order_contains p n certs horder a ha ha1)
  · intro a ha; simp at ha
  · intro x hx y hy a ha; simp at ha

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ratio_noCover_tbl (p n tbl : Nat) (certs : List RatioCert) (hp : 2≤p) (hn : n=p/2+1) (hnb : n≤127)
    (htbl : tbl=table p n) (horder : orderOK p n certs=true) (hcheck : checkRatios p n tbl [] certs=true) :
    ∀ S : Finset Nat, 1∈S → ¬ CoversAll p n S := by
  subst tbl
  exact ratio_noCover p n certs hp hn hnb horder hcheck

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem ratio_noCover_fast (p n tbl : Nat) (certs : List RatioCert) (hp : 2≤p) (hn : n=p/2+1) (hnb : n≤127)
    (htbl : tbl=table p n) (horder : orderOK p n certs=true)
    (hcheck : checkRatiosFast p n tbl (collect n tbl (initUT n tbl) n) [] certs=true) :
    ∀ S : Finset Nat, 1∈S → ¬ CoversAll p n S := by
  rw [checkRatiosFast_eq] at hcheck
  exact ratio_noCover_tbl p n tbl certs hp hn hnb htbl horder hcheck

set_option maxHeartbeats 500000 in
set_option maxRecDepth 10000 in
theorem bridgeRatio (p n : Nat) (hn : n=p/2+1)
    (hno : ∀ S : Finset Nat, 1∈S → ¬ CoversAll p n S) (a : Fin 9 → Nat)
    (ha0 : a 0=1) (hmono : Monotone a) (ha8 : a 8≤p/2) :
    ∃ t : Nat, ∀ i : Fin 9, good p (a i) t=true := by
  classical
  by_contra h
  let S := Finset.univ.image a
  have h1 : 1∈S := mem_image.mpr ⟨0,mem_univ _,ha0⟩
  apply hno S h1
  refine ⟨?_,card_image_le.trans (by simp),?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hlo := hmono (show (0 : Fin 9) ≤ i from Fin.zero_le i)
    have hhi := hmono (show i ≤ (8 : Fin 9) from by omega)
    exact mem_domain.mpr ⟨by omega,by omega⟩
  · intro t ht
    have hh : ¬∀ i : Fin 9, good p (a i) t=true := fun hg => h ⟨t,hg⟩
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    exact ⟨a i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,by simp [bad,hi]⟩

end LR9Cover

namespace LR9Cover

def bits131 : Nat :=
  0x5555540002aaa000000055005500000aa0000540a800150002a000505400a00140028014280140280140280114028040280402804201028140a04020110281020502040204a10204081020408110810210204204204800840842042102100842108420021084842108000210842102108084202108084808084042420210142424040404040404101202404048090140090120048012024124001240092000949000012490000124000000004924924949240000000024924012480009240004940024002480248024480240120480240140902008120481004408120408102408144081020408810204440801022044088104400880110222044044440008888011100000044444444444022222220000111102220111000888044220110880440220122110884020100804210084021008422121080421084001084000421084210842121042108010840084108210420841080120821041002082104104104104104104110410408208204106081040820410208110204083040810206040810102040c081101010302020604060202020203030101080c060201018080601008060100c06010c0300c030040100600c018030060080106006006006006006003001800c006003030006001c003000e000700070003000300e0001c00070000f00003c0000e00003001e000007800001f8000000f8000000700003f8000000003fe00000000000003f00000000000001fffffffffffffffffff
def tbl131 : Nat := spreadWords 8192 13 bits131
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl131_eq : tbl131 = table 131 66 := by
  decide +kernel

def certs131 : List RatioCert :=
  [(11,12,((0x1f3970c8f1b324505566cd11198900e39cb26280f9c2a3d057450888c68911118d396a98d90a420c072dd9b236410580d5a2020431582d9a9422531202163970d191e2440720a3609b115b410946ba6ac4d8d2955b964646554e1488a35cb86ec96a94a7cf101cb22d018680c50064105a88b020b968c9292314900c3532526328f72e1ab46498d9ca6c08586ca101c34a51b01fa74468698a75fa74480f9c3664a101ab24101c90d098fa21a233d406c465afdc354e88a11395c4070d511b28406a0a480858e5a263c44698a35fbd729d11a2235051a98261ae53a22840698b04a84c35f952232be203446250480d1946bf72d17264 <<< 8000) +
  0xa88d9422406b0850073a44261f01bb44c88e9b34508901cc23a80dda294468a11203c72cab0f04c39c8e1188397078d901c34e51a9cd152242a64e5489021478d0996b14e78d951a62ab4c4c451a382644e15274440718835c373632aa709ca0ca360384c334001881a2a4c651ae5c111948397068c90af5c84ca60a52a33410186c00987b76c94f1c3464a94263c730635cb83664851a94c88c360c07ee1ab4649d3253668a94224070d90e0810b0061cfdc284470d98b04074ae9bad386ca13396080e85ab25a88e141c72c14c6cc8ccd1f1f3c64914a380622fd4254470c98b040668030e018737364c6524e8a08cadd04cd00650e130f19603a70d8d941c62b6427cf1c3664a94244482ca41fb56674a131c72927ea0a0ca39fb25094a1484e03f72d5a3364a13a5447cd191cf1b580a138ca3888e1a328d669ca0ca3603a70a139d2872ba3813414a7868cb0603f68b94274478e1a1c35845c032d66a129a1c52a864131d509ca942146b2098ac07088f9e3262c10195405ca1110a34d04cf5384cf9fb55aa13a53e64a111ab22d3c130d6494f0ca3e0386aa13a5447ce9c3451844e042b26131238544624e5c376cd55203e68a11590a00ef4077a54267ae5ab24c80f9a2a508905909370986b75ca93a5404c8a0885ba74a328d6e9c98caa0064101f386eb8a90391f407cdca942062a92a13100189c06ad18ab5450e5569c890194695099f900998bf6a9d3223644e556dd710195015099400d01ba63c328d6ed9a325c6ca9ca6ca84ca8a84c400656542656f9cb86ed172a4e80f11590f2e098e394e40651a9c2656fdf261946bd6e94f9a2a40e57b01394199080ef5aa53650994a79cb76ac52a13e6d0562042d3e130e4e7ca0ca3939928328e80f9eb9649929f3c647ac8d0061a030d72cd91c3240c52064261cc911c3650a51cf5d3966c93a6386cc94590800ce99ae5088a148fd5141146c07ef9cb56688f991ca2351c131370cd91f3c64c520f9ab3509cc98835eb21146b966b539f3c70c94490780c41c323c44851ce5c336488718a88e141146a84e70651acd9263e78e18a99c141147b8282293707c4554e0a08a3dfb8669929f3c64824841f262832927e98451cf5c2e4c50a57a041a66c8d0ccf54121147940946a809469426228f70d941928529928130d3650461e030e7cf5cb53650c542038e26130d70d599b264469ca3cf14118780c49c1e34648540cc708cf9cb566c93a53c72b9018a00c5070d114e3d70d59a9509511d386cd1426e1934e6ca0ca39c1b11469a099eb80946a74a686540d53942642a07c9cf1b345099ca79c352838851ce14141c428f74a13942652b370a0d142438c41aa0788835f384c78a133109be72e1b3568a131e3a6ca308d808200496)),
   (24,60,(0x1c09863f64b541f3c38e552031172c979e32529454384680e99274450a51803bf7ee5c3664ad5243c754454e9b2b5464a0e39603338446518030f7ee1a323a50c534044164ad4222e3cc55eed9273e5c898b00f921e328d567cd0ca74b84c3dd3968b96a4447cc9726358422030c76d1397283cc51ed572b5094a580edaae56a121f3960010c1cb864ad3a23e72be72a94274a7cb93243462c860061ae57ab4e7cc97395f00c30062aed7254470a0d395da8099480cedc3556a13a5447cb91510a00e3921f38333302183f70d9ab256a941a2e447b0889484cbd904a31cb65694f9231063b72d93941862946cc888cc31404c79db96cd592e5aa929c34458476c8a12194600ea1fbb74e5b271872a201863f549ce172951010f5c321c332001863f76e1b3564b95aa4a7cf1930488c06700750e990e199aab09863f76cd41f3c64e550fdb33567cf1239463b74a8f9e3248e518fddb86ccd9253e78e995914811056982844851900261ae5c333c74898a3dcb364bcb923160c072e19b25cad2203e60b92223de382031d80fd92b4a52aa72130f80fdcb86ccd5a43c614440e15a42844a51901fb96cd199e325098d595a3a72d992a4a7ce9c2a3d6480e192e487ce98a4cb84c3d5223e64863294262afdb253e70a55ec82618c8608a31904c31cb86cc8f1d316080c34065ae0c88a35cb23e74a8f315c8f09869f3c231802103b72a0d192959ba48232976acc8e1a528c01863e4a70c911a62af0186b86abc88d295e80c31f386cd57ae56a92111ab217019980cb5b324a90d14ad8083c0423)),
   (6,22,(0x3b20231d7cf5db970d9930407cd9a323c73c6e9c363040714a31c37609c894a31da21190810fdb2f5278d0c3149344c809101a62a17ed9a3050992a446890a03c6cd18264480f1a32c350a5308cc5db76a7c694a31c84c3dc376a8c814a35cb86cd5a3262c14a74c88f1a263a0478f9db44c48818a31eb66ac132130728c6084f911c528c76c04618fdf3b74e5b3568c132038649111b023f7cdd01f346490d41463e09863e70dd9254680f9a32a2147cf1d386cd5a3262c14a64078d19284c90f1c36c378048b)),
   (7,56,(0x3f7cc56a8427cf1b2a4480f6905ba6cd18b05aa94234280f1c3441e416fdf3d76d1931529d1203e78e1b3464c101b418c7ef99b1528909f3c74d901e35c418f9a3364c51a2407cd9a2035a41905f3d78edb3462c11a2407cf1b346480f1c36a31604ac)),
   (8,49,(0x3f7aedc376ab96ac569d2a43868c9726386d0701fbe6ed17aa4e8cc92514f3e74e5bb466b15a83e74d9a28e20b7cedcb66ab15a74c74e1b2639c43004bc)),
   (9,29,(0xf97a64a8d11a284d255cfdcb752a1325467cd932241a4160431)),
   (10,13,(0x7ecd4a42253167cf5dba5e8889ca31cb15a84f9d323d05160438)),
   (15,35,(0x1f2a5298c8f1c350536f9bae3260a8f1a2d252cc54273c54a66004b6)),
   (16,41,(0x3c66bd01f3a54a20ad9f3c5eb93254888f9528487b482cd941a2c864004bd)),
   (17,54,(0x82fde3a72d18b05eb5628488501e3a68c95264888d1991bb)),
   (18,51,(0x101f3b72e1bb560b55284e8901f386cd192e509921b818b)),
   (19,62,(0xe5a2a509d321406ca1324c2b8)),
   (20,59,(0x203f7ce58a84c7324)),
   (21,25,(0x433)),
   (23,57,(0x3d6e7cd1928633c)),
   (30,48,(0x40b)),
   (31,38,(0x410)),
   (36,40,(0x48f)),
   (37,46,(0x40c)),
   (39,47,(0x38b)),
   (50,55,(0x30b)),
   (58,61,(0x38b)),
   (4,33,(0x40b)),
   (5,26,(0x38b)),
   (14,28,(0x30b)),
   (27,34,(0x40b)),
   (32,45,(0x20b)),
   (42,53,(0x38b)),
   (52,63,(0xb)),
   (3,44,(0x28b)),
   (43,64,(0xb)),
   (2,65,(0xb))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order131_ok : orderOK 131 66 certs131 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked131 : checkRatiosFast 131 66 tbl131 (collect 66 tbl131 (initUT 66 tbl131) 66) [] certs131 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover131 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 131 66 S :=
  ratio_noCover_fast 131 66 tbl131 certs131 (by decide) rfl (by decide) tbl131_eq order131_ok checked131

def bits137 : Nat :=
  0x1555550000555400000002a8015400002a8000054054000a800054000a05000a0014002a00505002805002801400850080100a01402804502814020100804021020102010281028110204081408102040902040840810210204420420420420420024204210800842002100002108421084210908400210842001084084042021080840424040404202021210140404040404848080820240480901202005002400900240090120920009200092000949000012490000024800000000124924925249000000000124920092400009240004940024802480048004890048024012009005024090240802008022048102048102008144081020408102040880102204088102204110220440088110020222004440088801100444444400000888800000044444444444088880004444002221100088044402201122010088040221100840211080402110804804210084201080420084210842000842121084200001084210821080108410840084821042084108010020820841040082084100820820820820820810410408208204104410208104082041030408102040820408110206040810202040c0808101030202040460602020202020203010180804040203010804030180c020100c030080201806010043006008030040180300200600c00c0180106003003001801800c0030018006001800c0e000c0018003000700018000e0007000300e0000e0001c0001e00003c0000700000c003c000007800000fc0000001f0000000700001fc0000000007fc00000000000000fc00000000000000ffffffffffffffffffff
def tbl137 : Nat := spreadWords 8192 13 bits137
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl137_eq : tbl137 = table 137 69 := by
  decide +kernel

def certs137 : List RatioCert :=
  [(11,25,(0x416ed92162985b72c4866170570b1993c16ed972d527ce9c2c2d6416d972d468501d365cb0e16c2a282d199b218840424c710c2e0bb70d52213e4d0572031082eda9d386cd13414d4176e9c376aa94a0a2e0bb6a8d09b1c2d06451098e16430b5c4c58cc497213e5c70b3145ae5a8d093298b345cb5528425ce516b96ab405898e3995c15a80663e8027570e0bb72d56901682a382d5a2a504c71ca8603c76331482d572d52a11a03c4c70b61514382edbb466b0d924945c16ed5a2e5aa92234070b13690580e3e0bd6cd572d262d055ce9b3438430f682c4680e9bb668b4e0f1682af02511309d01309d636508d09b26385a0a5a1345470d9220728b84edb2a385099cab172826330b76e1ab4484cc516d57131999c384edaad1c2ce688038b88f5ab45a8059cb0dcb55233306a130e76e9bb55ca909b2e5890e611b80c3a22c5280d931c2d0588b9513198a3b74e1bb66ab91a02c4c730acddb66ab4f163147b76cd4710c39b3568331a78edd366ad16a13c6c90e61073b6a9109e3638e51d05dad5878e963947ad5474b10c50e1b119536364c790cf5a2d548ce9b26732382d9727406ca9cb0a0366a331480e9b0cc2e0c070d9aae5aa90152841846101c355cb54a84e4d251701b355aa541e3945c17080a93294741709d015294738407c990c7e03658a88674039282e1bae54a539f26928e80e1b2e584c59cc856a81c330e6a2c462a9c98e1985bc544c6616bc261d01eaf509cd8e39502a4e230b16130b5eb960cc7d5161185b509c7c078b94162662c26cd57284e58c6340491)),
   (12,57,(0xc151a331282f18281a53126060a8d21993c4e34663cc162a52a13a63c6088e1ac2b786c9395284480d4158a83a4c690c7a12a4e80d15263d05630a03c64a8a66309e272a4311025bbc6acd9304874e192a506b0835e3b4a91014c99e2a2633266ac982a505312021bbd78d592432546a0ac1e386cd4694c815191a33403e744728f0e8d1988810de1b24e74694cc4e9311c830547ce9329869309d0c382d19304e7ce94264470d695b9d324c6662039082f0461ea93a4199d366abd41d2990c076e1b325e9521f32509911ae2a57cc0f0ccb1e3b6480865ef9e3b6080998c40d1322332b8705d303c68a9341473c6460a10cade346074a932235051b09e3a60a90931a834278a138cc3df3c6033208505fbe78a139f3c74d196107bf60a139f3c4ce51f06032509cf9d26828f78e141f3a68a134147c17cf5e3b68cd9315ead4274a80f9d304e6466049b)),
   (37,37,(0xbcd9819862f48446618bd7284e90e9b30549911cc29501c680e44071b05b2c56a8f123986437ae97a7488cf9c2e4888e6958b85878690c44f04c322407ce9c376cb962b54a12233c6c6c48de1b9567cf1d3660a922239854403ad01d2281c230d509046564c27180421)),
   (50,63,(0x10de3a72d9ab05eb9427467ce9c345c8c8908072b05e3b6cd592d56a13a34480e1b2e546c890a1be7ac93243e70d9722b2906c7c78cc74b911c330d86f5d3664bd5aa4e94f9a2e4888f1d122501c6c31e230e7a130d86acf9d3868b9528447acb059a02e330d7298461b0de911986c37af1dba6acd8b05eb55a84e992224070d972a4ae336040c)),
   (6,23,(0x315068c90c2dcb566c101f3a70c942235851705cb65291121284c628a2e0b9549d2233e74d1322b2bf80f9c364888e112039457e0495)),
   (7,39,(0x3509cd448505f3d70d592f5cad5234480f9c364480f1d6217)),
   (8,17,(0x10603e7ae9cb76cd58af5cb55aa5080f9d386cb95284c78e1bc18b)),
   (9,61,(0x10e03f76e9c376cd5a3364c562a52a12224280d972a509911bc18b)),
   (10,41,(0x1dba6ad17ac56992203e68a9322f2bf)),
   (13,21,(0x213a70d99304874d17284c88f1af29b)),
   (14,49,(0x43f)),
   (15,64,(0x10a0be7ae9ab466b15a84684f992e548901d420b)),
   (18,38,(0xf992b54a139b20832d)),
   (19,36,(0x203e6ebd417267327)),
   (20,48,(0x42585c9911a630b)),
   (22,56,(0x4bc)),
   (24,40,(0x416)),
   (26,58,(0x42d)),
   (29,52,(0x40b)),
   (30,32,(0x413)),
   (31,53,(0x38b)),
   (42,62,(0x38b)),
   (43,51,(0x38b)),
   (59,65,(0x30b)),
   (4,34,(0x40b)),
   (5,55,(0x38b)),
   (16,60,(0x30b)),
   (27,66,(0x38b)),
   (28,44,(0x40b)),
   (33,54,(0xb)),
   (35,47,(0x20b)),
   (3,46,(0x28b)),
   (45,67,(0xb)),
   (2,68,(0xb))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order137_ok : orderOK 137 69 certs137 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked137 : checkRatiosFast 137 69 tbl137 (collect 69 tbl137 (initUT 69 tbl137) 69) [] certs137 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover137 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 137 69 S :=
  ratio_noCover_fast 137 69 tbl137 certs137 (by decide) rfl (by decide) tbl137_eq order137_ok checked137

def bits139 : Nat :=
  0x5555540002aaa00000000550015400002a800005402a000540002a00050540028005000a00142801400a005002801040280500a0140200420100a05028040201100814080408040a0420408102040a0408110204204081021020481081081081081001108400421021080084842108000021084210210842108000210848004202108084202142021010108080840490901010101010101404008090101202404120240090120048014001200092004900240249000012480004949240000000002492400000000049249249490000049240000124092001240004900094012001200900480244802008024090240140812040102008120440810204810204081040810220408110204440881102204008010440088011002220440444400088880011100000004444444444400222222200001111022200111008880044220110088044022012211088040201008042100844201080420121008421008420008400004210842108421210801084210001084108010801082108212084100208410820041041040082082104100410410410410410408208104102082041104081040810408206081020408102040811030204080810202060404040808081810118080808080c040406020101808040602010806030080403008060180601804010040104018030040180300600400c00c0180180106003001801800c0060018006001800600301800300070006000e00038001c0006000300e0000e0000e0000f00001e00001c00003000f000000f000001f80000003e0000000700000fe0000000003fe000000000000003f000000000000001ffffffffffffffffffff
def tbl139 : Nat := spreadWords 8192 13 bits139
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl139_eq : tbl139 = table 139 70 := by
  decide +kernel

def certs139 : List RatioCert :=
  [(11,38,(0x70a94a4218700e3a2a43654861d1613d6cb501f384d2640f9e385aa119b2e49251eb519b2e430e5eb49921c53415a4c88cc3a12d48549923147457cd16a7484c8a0aade04c39a315a90d952672ba86f9ebb70b54234060b9220d2908af94213e5c8904157457cf5c37607ce9b284880f6917c27cf5c34547c820a39384e55a1f3644867d15a2a3640a642f9c345a7c8903996c25e5c661ebc2720602744039288f0c101e532276e58b05cb4f914195c376a521f2444e51ef1c2428432270b52152648c51d15214199ac56c90a932438e588f5c242a50918a3a2bd76d92152439051d161bc5c90f95399738684066890c808c3a2c31187375240661c03be76b0d8cd062bb6eb0f9d2c41062cf8f88ee62c222330e3e4447729c271c442772f9c344e84e1622828e8a7ce1121873c5848663c5890f19cc243e606654c1208c39e305a330e604878cc3df3c76d182d5488f9e2e49841d1614160bd6a43e78e9b2e54a1324422482e1a2f5cb56284e82b95cb488cc39404ec57ac223c861c9c2772e1a284e7ca662038e78e1a2e487ca114158427af1cb85090e51cbd39819cc3726238e7cd9824424c71ca75f1626408688dcb131987b76244661cc0261ce109526432070b158cd11f39487cd963162448709f3d78edbad549d09f3a70b152442644e048b)),
   (12,58,(0x4078a4f9d28628e870a03762c16aa529901426d20e2c13b380edbb64c85013419ec04c90990c71ab11c330d86f9e31428071ca3a1b656a4f952635051af8688ec93201186931a230d76130d6c13312648466909b264058a93398b435ab0890cf96ac26333486b15a6219f428301fbb72d9ab262b562b50992a4407cf1c364c8e06c9db66ab551f364c724aa19b120330e6cb1313219e36549929f365499049623f76d9aad549929f36649906959424c546666c168d19879528231901c9400987b626406669114a640430d5880475905a8d1986bf6aa53152986b74c23a45898e1b2a533458a54264884e151a93286ca8e9b2186c2546c661ad8e1219a13609c6c16c58661ee0b08c3deb95498f9b2c4d062604a7)),
   (25,50,(0x7cdda2e2a40c66040272a039a80fd3234068c1cd0613e5c33a501c680e31fbe5aad4a33454a1324418558038e01c74478d18a64060b952848830a30071909fbc72ddb2d54a101f3a60b93203e24580433)),
   (63,64,(0x104f1319e100e3a2bf78edd365e94e9a324c934aea2bf7cedc335ea139d305c934a400882039a8705fb962bd4274a8901b30549921f12257e130d7e5c98cc35a151186c17ef5dae1c34e684048c)),
   (6,23,(0x1e3a70d959a2a730b76d9a9b2644c61709a9f3654918c2de1d365486160499)),
   (7,20,(0x38c8b121c282f9cb76cd58b058ad525468901f3c74e1a244480f1dd19f)),
   (8,52,(0x427e7ce9c1c631a76e5b2e56a94254078e9b2c5498f1b128b)),
   (9,31,(0x1c5c5850603a72c55aa50992a34474d9a2c5098e1b622d)),
   (10,14,(0x3c76e5b2c56991213e58a1220e28b)),
   (13,32,(0x21c172d192c52991a23c6cb911cf290)),
   (15,37,(0x21407cf1a32549d31e3460a9120f2bb)),
   (16,26,(0x105f3c7699299208337)),
   (17,49,(0x4bd)),
   (18,54,(0x48b)),
   (19,22,(0x48b)),
   (21,53,(0x438)),
   (24,29,(0x40b)),
   (30,51,(0x418)),
   (33,59,(0x40b)),
   (39,57,(0x40b)),
   (40,66,(0x40b)),
   (42,43,(0x40b)),
   (44,60,(0x30b)),
   (62,65,(0x38b)),
   (4,35,(0x40b)),
   (5,28,(0x38b)),
   (27,36,(0x40b)),
   (34,45,(0x20b)),
   (41,61,(0x30b)),
   (48,55,(0x38b)),
   (56,67,(0xb)),
   (3,46,(0x28b)),
   (47,68,(0xb)),
   (2,69,(0xb))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order139_ok : orderOK 139 70 certs139 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked139 : checkRatiosFast 139 70 tbl139 (collect 70 tbl139 (initUT 70 tbl139) 70) [] certs139 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover139 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 139 70 S :=
  ratio_noCover_fast 139 70 tbl139 certs139 (by decide) rfl (by decide) tbl139_eq order139_ok checked139

def bits149 : Nat :=
  0x155555400015554000000002a80155000002a800001501540002a000150000a05400280014002a00141400a001400a0050028500a00400a0140280114020140201402014021008040a05028100804402040a04080408140940810204081020408110210204084081021024084084084084084004421081084004210010908421080000210842102108421084000108424002108084202108085080840420202101080921210101010101010140404808080901012020801202404809012005002400920048012004804900049000492000949000002492400000920000000000924924925249200000000004924802492000049200004940024800490009200120480240120090048025024010040120481200880204810240802048140810204081024081022040881020408110204102204408010220440888011002204400881104440008880111100220022222222000004444000000088888888888804444000222220011102200110088804440221100804402211008804884422100804020100842010804201080422121008421008421000420000210842108421084842004210842000210821002100210821082120841082104208010020820841041082080104020820820820820820810410408208208104110408204102081040830408102081020410204408102040c08102040c081010202040408181181010101010302020301010101808080c0404203018080402030100c020100c020100c06010c0300c0300802008030040180300401803004180300300600400c00c00c006006003003001030018006003000c0070006000c0018007000c070003000380018001c0003800070001c000300700003c0000e00007800003c00001e00000c001e000000f8000003f00000001f800000007000007f80000000001ff8000000000000000fc0000000000000007fffffffffffffffffffff
def tbl149 : Nat := spreadWords 8192 13 bits149
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl149_eq : tbl149 = table 149 75 := by
  decide +kernel

def certs149 : List RatioCert :=
  [(12,62,(0x1e3b70a4861d15e2d52430e3e138e78b54a121a1274878d8e299a00eba4bc529c861d1624276e5c376ad13a4447ce911d02b98ce9b0e2187466e9cb8e29882c4823c876e52171c532e8c7c70ce38071d15b9f3a48a64319c2c549d21d385c728d0621c2e58a14c79b2c50338f84a4471ea4271f14708e3e34588d901d3187c5890e13d6ac162b54a541f3a5ca8e8960a42223c88af1bb0543cc676542740dd59a1c430e784070ce822c056a511f3a68724a38b1011c94580f1b9f2c4078e49474680b109a2987488f15ebb70dd9ac56688b0cf59ad4280914d21104ecde911c338e6ea121222530e80f558e2187407aa120f29a1c609cb80e39a1e11cf013062376a91194c39b2c4684a92319d9509d8403a68b10c4162311d6c058a4e90c422111c330e1c13ba4813b85eb15a31c5314024f9a09c7465c54710c3a03c6ed8b94c3e23b6e8c86432623c588cf98cccd161c33a101c73b585cb151c631501c8c77af169629a3812e162924338e8af162921c73c58238f9114b0e21c7437af0e90eb5e1622338e8f15e2c4e6c89cf1d4a211c7c980f1ca95078e161ca28e01c7c458ad415299580e3a43c72a541f1c73106ea44749261294638a61c038e92b14172c54c62c882721162395838a61f1623c5250718c3c09251d81a19d3b052238e80d54223a68b114199ac09c7b058239e8501e2c3a68b9cc3a24058ad4a23e730f2c13a72c384791161c280f5e3b6ed582d58ad4a74688ec8aee22c3e33a192138e80f5d2d565c89cc39e9111c781059eae5aa4e1a31872b38446742542792ec271d09ebc76e95294480d112039a6200493)),
   (6,25,(0x5cb047189cb08e361407ef9dba6eb95254078e962a52056c98e88e35104e3531d11c83f09c6c07ef9db968ad2234278e9c2635e518b02718b02718582718a8e08e353a02c338d80dd61c2453928044471cb96272243bc6870474b05fb970438d7234471b160bc72b15284e8d11f26c3368c138c4c138c38138c2838471afc271b15fbe76e5521405498f59a200e300718ac2718b02718d95a13c70a618038c589d29c1a538e22139001c64058a86718e42719160c07ce9cb458ad527407ce162a50991203c6d88a4e1611cf345a58671b0dfb44670b0d3994b44e58678ef508d19d5c47eeda2c4870b131e31661901a08f2007191df88e30604f14984e300718edbb44054a71ad0b08e8deb93a58994c3d704e3e0bf4074b14c3d7224058a14c3c07230603f7af1d3970b52618051b)),
   (7,64,(0x40d8d1623e7aedcae5aa13a64a8501f344478da1582009c700e364458909f3d74e58b05ea12a3447cf1d3048854860081b1a2c278e5c376cd19305eb51203e74e1a26446d886a44276d19af508d09f3c70d932036054d1a1bd78e9b3464b5325447cf13223625409c271b223458909f3d76e57ad4c9509f3c74d9a264478db91800e34071ad8271b1a2b660b509822352660048c)),
   (8,56,(0x22c278d5a325ea51203a68734a322c484f5e366ad19b24e8d1203a68c972c4470db12480e662c486f5e3566c93a12e5888d7158ad44238e8b0e1407ced12136686accc0088d1624282f1db466c96274280d9a2e5488e1b4249890e13d78edd366ad19b25cb15a8468909d366888f1c3743600518)),
   (9,33,(0xedb2c569d19b2e39262519b345cb55a84e8cf9d384c90f795bc876e55a73e5c7a0c6a43d72d96a31e3906811a2355aa0f8f1a830c7aedb2d509918f1c35461804af)),
   (10,15,(0x3d72d5a27488d1172aa3258cd5a2b485c99cc322396abd5a84c6cb96519b4280f5d376ad1427447cb962235e57c04b8)),
   (11,27,(0x1a2e427ca94e3e13546448719263c274e5ab466b962b4e8d01f325ca93234292)),
   (13,23,(0x70bd20ce4254770d9ab466bd5a84c9101f3a68b151f32b1)),
   (17,35,(0x8f1624384f1d385eb96ab54890a03e74e182a4c80f1d9249)),
   (18,58,(0x2326239d92ec99221d8c98f11db8483ce61804c5)),
   (19,47,(0x9309f3d78d5a2e54a13213c70d192d128c)),
   (21,71,(0x498d09f3b74ddaaf5a951203c6cb142722bf)),
   (22,61,(0x1262c276ddab460b95a84e9509c3464c16264888f19820c)),
   (24,31,(0x4380d9ab35a78e1424a30d)),
   (26,63,(0x495)),
   (34,57,(0x493)),
   (39,42,(0x569d11e3a5398)),
   (43,52,(0x490)),
   (45,53,(0x491)),
   (46,68,(0x411)),
   (54,69,(0x48d)),
   (66,70,(0x40d)),
   (4,37,(0x48d)),
   (5,30,(0x40d)),
   (14,32,(0x40c)),
   (16,28,(0x40d)),
   (20,67,(0x40d)),
   (29,36,(0x48c)),
   (38,51,(0x28d)),
   (40,41,(0x30c)),
   (44,44,(0xc)),
   (48,59,(0x40d)),
   (55,65,(0xc)),
   (60,72,(0xc)),
   (3,50,(0x30c)),
   (49,73,(0xd)),
   (2,74,(0xc))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order149_ok : orderOK 149 75 certs149 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked149 : checkRatiosFast 149 75 tbl149 (collect 75 tbl149 (initUT 75 tbl149) 75) [] certs149 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover149 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 149 75 S :=
  ratio_noCover_fast 149 75 tbl149 certs149 (by decide) rfl (by decide) tbl149_eq order149_ok checked149

def bits151 : Nat :=
  0x55555500002aaa8000000005500155000002a800001500a8000550000a80005014000a0015000a800502801400a001400a0050500a014008014028010a0100a0100a0100a01140a0502010080402010810081008102810281102040810281020408120408102102040840811081081081081081001200210810840042102100842108421000084212108421000002108421021080842101084002120210108084042021014202020202021210101240404048080809010140480901202404008010480120048012004809400124001240092000900924800009240000494924800000000009249000000000024924924949000004924800000490249000920002480009400240124012001200912009024012008024014090200802048120401102408102408102008144081020408102040811002040881022040881040088110220440880111100220044400880110044440008888800111000000011111111111100222222220000011110888800444002220011022011008804402201108044220100804422012010084420100844201084201080421008402121080021084210004210000084210842108421210021084008421002104208400841080108212080104208010420841041041002082082104100410410410410410410208204104082082041104082040820410208182040810204082040811020604081020404081810102020404080818118181010101010101018080804040602020301080402030180c04020180403008040300806010c0300c0300401004018030040080300600c010600400c00c01801801800c00c00600600300103000c006001800600380030006000c001c00301c000c000600070003800070000e0001c000300700001c0000f00003c00001e00000f00000300078000001f0000007e00000001f800000007000007f80000000000ffc0000000000000003f0000000000000000ffffffffffffffffffffff
def tbl151 : Nat := spreadWords 8192 13 bits151
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl151_eq : tbl151 = table 151 76 := by
  decide +kernel

def certs151 : List RatioCert :=
  [(12,63,(0x41b44141b0207982e4c671f2a1c07aeda2b4888f982e4da63911208ee23bc48609903187a409c9242423948a91116284cc61e9027532a23c486c818f29584ee179811c7c0568cf982987c030239090ad4a3445cc65ee95982e430f9501eab467cf182e3d4695220223a60a18c3d21828338f9490b0ce425406ec582446730f9509e3160a4a1cce60376c338f01c7c280c14a42e50e6532a4c88b0a03c5090c162241a6931203c585ca61f08b911987c309c7c209cb4268c0b912987b96090e932987c885018284888f1320a3488854475f162382c50998c3ce84e3cc04e9e5316078c153187b13023a33e4447432a1386cc581f3c6cc15598dc05674b90c3cd982e3390911a03a5cb562b30928f62c15982e530f605c472d2222c5660b903987c072d98b05ab15982ea3398c58471f2521719c82d5490e942644e61f01208e3e33b56a8a113187982e23a472ad00ce624c88f1a13970a12203c74b96284c844b1d41c11cfa009dc1e09dc453c23b826138f3c5ca121e530f3c4c471ed0277b1a1c280f11213c549105988162623c94458471f0a03d74b0a640038f9101d3560b94243a588aca7e404e7911711c7c88088c162640e62109208e4a01711e54878ed7ac5074b962644830cf23242c33b5385cb0cee5204e49884ed519111c94154a51982263114888a8ce4549511daa94860662301bb12e58a728050e)),
   (6,25,(0x100271d00271d1c271d00271d01188e3a44580f9daf5c5080e1ab30d5e44471a44271a041e72a8b0ce78081b1613d2e4480e39c901034081a04272c142d5214118b0603b74d982e58a941c2645c6483c271c041284b8471cb8271a98688e364c88f1214180fdf3d76e9c366abd7264a5888f1c37046050271d09c2e19c6c25c238e5c138d84b8471b09708e3a4c88b0a03e70c172638588b4cc0784e3642f2c338d5e504720bc271a50271b1e23b6ca93202c5498d599d80e39e9611d000e35b84e38071a58271b2644580e97264a70b28d2241611c6b560a8671ac0271a58271b223c06cc16aa525880f5946c78501eb96098f9c2c356626050c)),
   (7,43,(0x206c98f11db85ea52a34478e8f1ae3440209477cf1cb66ac172d4685666cf5c315ea519a2240728c34086a041186f5db86ac582e52a12a23e70d1320364549263c478edd386a951a13c4c88f1c36259125f3b5ca132134386a8c924c78b121b86ac1413519fcb09c7cb5a238d8ee1b2d52a1311203d466c050c)),
   (8,19,(0x24c47aed9a84880d9a2a4478d71a0c78b05db76ad192e5aa901f3635e51b1a2c4870603e7aedb3568cd93160bd6ac52a101d345c8901c37a35711b3464b909e3a686a8cae23b6e54871b223c58905db566c982d54a11214070d9a2a36a4791e2417ad993160b55294880f9a2c548901e3aa494050c)),
   (9,67,(0x1ebb74d97ac50746a4c724c68af9eba72d14a8486cd187186417cd572d528ca0d498649911e34576e9bb45e78e982835e51905daf58ad41b3035264f223c68b01f3a6cd182e587cf1d385478e1b420c8af979d1e34c76204cb)),
   (10,15,(0x3b64bd3a4446cb0d498cc072d521c2a446a0c3243e4444874d264457ce5baf5288d9a2e586b8a31f3b5e88e162445061804bf)),
   (11,55,(0x84e57ae508ce9cef1db5508c8778c571d19ccca93223c68505fbe74e5ab45ca121e3a60a132362cb)),
   (13,58,(0x2c5654990e421a540648785263bd72d98ad58a54264280e1a325488f1d429e)),
   (17,71,(0x2104991161bb74e1bb160bd729509d2a23c74e192e4c8901fa22b)),
   (21,36,(0x415024d4b931e2c48701f3d76dd6ac529d3254684f94264480f1ba23f)),
   (22,48,(0x93222407aedcb55ead4274a8d09f3a70c972c4c88f1b920c)),
   (23,46,(0x20c05e992a03e70c961eb30c)),
   (24,44,(0x101db568a129d38608901ec314)),
   (26,29,(0x4982e55283e63c2)),
   (32,33,(0x24c56ab0b901a7394)),
   (34,40,(0x4076e169c22638e)),
   (35,69,(0x498)),
   (41,70,(0x7aa0e9c2e53c2)),
   (45,47,(0x92a8e9626538e)),
   (53,57,(0x48d)),
   (56,62,(0x48d)),
   (59,64,(0x48d)),
   (65,72,(0x40d)),
   (4,38,(0x48d)),
   (5,30,(0x40c)),
   (14,54,(0x40c)),
   (16,66,(0x40c)),
   (18,42,(0x38c)),
   (20,68,(0x38c)),
   (27,28,(0xc)),
   (31,39,(0x48c)),
   (37,49,(0x28d)),
   (52,61,(0x40d)),
   (60,73,(0xc)),
   (3,50,(0x30c)),
   (51,74,(0xd)),
   (2,75,(0xc))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order151_ok : orderOK 151 76 certs151 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked151 : checkRatiosFast 151 76 tbl151 (collect 76 tbl151 (initUT 76 tbl151) 76) [] certs151 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover151 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 151 76 S :=
  ratio_noCover_fast 151 76 tbl151 certs151 (by decide) rfl (by decide) tbl151_eq order151_ok checked151

def bits157 : Nat :=
  0x555555400005555000000000aa80055400000aa800001500540002a8000550000a054002a00050002a001414002801500280050028500280500280500280104028050080500a01402100805028140a0100804402050201028100814084081020502040814081102040810a10204081024081081021021020420442002102102108108109080084210010842042100002108421084210842421000842108400210840840421010840421010901090808404042021014242420202020202020248080901012020202405012024048090120040082400900240090024809480124001240012400120124900001249000012524920000000000249248000000000124924924949000000924900000492049200124800092000250009000900490049004890048024090048024014090240902408020080220481024081004081205120408102040810204088110204088102044081040881102204408810022220440088011002204411110022220044400088008888888800001111100000002222222222222011111000888880004440880044402220111008844022110088044022012211088440201008040210884021008442010804840210804210084201080210842108400108421210842100000842108420842004210821084008482100210420042084108208410020841042084120820820041041042082041041041041041041044104102082041041020c102081040820410208110204102040810608103020408102040c081020440408081010206040c0c08080808081818101011808080c040404060203010080c060201018080420180c020100c060100c03008020180601804010c01806008030040180300600400c018030060041801801801801801800c006003001800c00600303000e001800600180070007000700060006000c070001c000e00030001e0001c0001c00038000300780000e00003c00007800001e000007800001c001f0000001f0000003f000000007e00000000f000003fc00000000003ff80000000000000001fc0000000000000000fffffffffffffffffffffff
def tbl157 : Nat := spreadWords 8192 13 bits157
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl157_eq : tbl157 = table 157 79 := by
  decide +kernel

def certs157 : List RatioCert :=
  [(7,45,((0x12c24467ef532331d1bf7af19243a34e770048d7ac8481b186890d9e9f3c44694e340a3804198cfd3a6488501a26932a90ed19f3a53c06898489b220262434a71b394a43434a79101e931a43947ed13131a541c2813902813903e50476f3a6c88c80f9a2283122013991e13c73e44473d3a43e64508901e352690044a0212be68ad221284c88d4990810666c87cedcb462992213e4c89071594e3e239b9b2a4467ef9e3b52992a13e6899222406cc8964353e50814edd484e35d84e440762ed208e4273e74d592132446a4c855a412238103c082521fbe74992a02835263205389d3644174c11a13a3d466904988ede69d11c7ce1a23af9d3243d4c74d9424934c2413a20212a009c7ce91060244664820cc0084480273b3a43e5288f1920352652742752044c2013a948138d9ce99a64878e901a93274813a290d589b219bbd3623994813b79d21eb0488d09b20933074a122136530f4813c79afdf3a6ec57a94c88f1b1ed2cb0215ce80486752053940139380d53112187ca8098f1928447a0c51eb66494f9d223d062901f3664bd222426cc911ec2ce94f9eb24c6489cc365050e9f324c334c4c74890219e80e49484ed9bb364bd59d20733782684756038d244447812a43e6643a86413bc48138d2213ab64c1322427cd99244478d6147ca6abc661a34271a689111986b564886657299b0407ce9120832044138d9101b3364910a034933682ecf912213a509c825098a4e7e9929d3668e562039f8c9929b345310789447232233f6ebd323288337020dc88cfdd24283c6a0cc1a2f11d4c878d9a2f5094f9d26446b0b34071e038d90fd3243a5069ccfe4050da4141e330d90edb26448479cc6d51d11d88106e3416ca91a23e7898d5189810a64467eed3253a506a4cee43a283c861ac0f941a430d4c138d9cf0f8cc367488cd5a1f34506a4cd0072034271a74261efde303a4478d399801470082121fb55e9d19926833742138d0217ce9101d31488cf11498dbb3a238d9319db11a53c974c120d21c6ce8d01b313668c911aa30d3e138d7e4c88d21dbc88cd54a4467cc931ea3223e5088d21d51309cebf09c68d09c6bf76e93142034e68e052b6013aa508c472322 <<< 8000) +
  0x0bc76d57a74a8d01b2241a53721208e364304878a1120734d90f5e325ea521d2841461ac142332430d90fde3a6cc98283a4880f1ad29b90c8472521e326088a103946c864238d9521dba64c17a44078a11614d80e365461a33ce02152309c6c88cc582f528ca20c6e43f7af1b3260bd4a44674a10714d9109d5010a98a21e330f90c5829219b487a44810c7a41911ca4e972233f78c51a228406b0b35e84e48072234272434274ec0276f29e32627488d3946bd70a529e203c6a0c3c0a38f8272003903413934c13929b2a33f689d31f41a5210a25487ef9a324e98f111aa33b4e9447233643f68c97a83a35267004334c138d7ee5426428090d419f9309c6b94c3c661f05f324e9909f2283419319fa64268c75404119d19fb462ad31f1a933f8cfd9261a539901c8010aa33c68c53a63e3d061ef8f88e41f04e4654064c55a63e790664049c6a5080cec00844044b9213a28cfdd376cd59a94c7ca1161489109c7c97ef5e334c95019284c8b0a9c078d2a33d74d99a83e4c89059489109df4a8cfde3666a94a528488b0a94083e50888ee0784e80a04e426cc95263416ed99a33e50834b25d04e6cf84e3e6ca7ee9b2a247312666ca12218780ee26bf76ddb3362a4f9b2845857719808e3c073d282770fc272519fbe70a519139a33509d0c17ee9aa622633a024680e49004f312203a331001c83c404c6625297a54880f9320834a5684472484788e7633e56a522032508a4d180825364325ea52203e74c9422c2b840644762802764fd188e3e6bf66c131e26728f9b325487cf591920934a7c139d7ca51191e531190f90192187b03c4c664b2a43e5688f1920834a02090104a4b94264894f24071efd4992643cb02079d3240671f3664b8cf5e36647c828ca8082403bb9afd9b0526489cd2c072203a28ce5931607cf19419901045f294a80894eec0a39360bd6a34a71ad531e2848a65e04499b3203f6acd4264884f1b284c93c739a9a11d7ce82d4662305eb42843b028142f7aed9a7467cd8d41989a09d90d09ca412634661ad9a2444509911a831128131101d93466906644d9a1a19893568bd42442632f7a50473e04267af1a25467cd9cd28082706035689929a1a834a01d080e34984e84884e460bd78edb3364a53a3444d8564f52a02834a65234271b29208f35eb4668d01f1a728d9afdf3d68cd923325098d6149a309cf33488cd932234e51a8c688e460bb6ad18284c9522332518551360bd6ca139f3482929d0130cc9273d684c866068276739fa6199bce9b05fbd784ce561360bd78dda274688f9b28c2a2508c4728a1188ea4d04ea5aa74c8c861b364c66e91198a46084e4e33c68cd426466ca131ab21e66a118cf325b568cd93150992a44684d9a284c6c48840920058e)),
   (8,59,((0x498f161b864c16ac54950192e4880d890c2d09c741567c661d04f88ec5504ed24c786fdc203a650699282730038d991e14158a52a03e934c5c80e9221c6b256a5090c35fb23a64861b2a3c27ef9c3464a901e325c6b8ad2284e38c84e3a2b258a94a53673180291cc93223c370c982f5494f1924e2bd8f0d99221871209c74786fdc3466b15a03e6cb12695a00e34081acc272f221417ef9c2b4a7cf1b3258938a6e6487 <<< 8000) +
  0xcc17a1407ce1b2e4870d714d162423b15494471c48708e3a4c55458714c7a42f4a338f7e7c4757324c88f15fb868bd62b4270b9279660148e5498f15f9e32490630040d93223c57ee17a54249468909bad5290a744b0271d2a4c77ee5a325c90b121e39a51ed4271c040f972213f72d592f5695217243c73cb2c0860dc27607027372644788fd29c3083180288c884fdead548501c24a323932202e21ccc26ec0684501f38365ca71d218201a438d7ce1520386c90d41868144644486e0b8d31c6a009cbc98f121bf72d59af5ab101b2e5878e890b4c90fdc2c2e3ce61b222202e438d91121bf6ec8e171e9345932192f485c78e1a930d7e44472d223c5890dcb86acd7aa365da58204a382a50911e538f8ed59a23e78c972039451c0390931dfaf5c890a0323c72cafcb9120338e86cd5294070c9041a1498f05f386ed57ac4a84e97223de41f2e3c470b94a4405c80f594c4966bce191e38e58ecc273f259a93a64718a3a4b35cad0a032608901e3985303c273644276b1172d4280e103992a409c71009c7cb911df244240e631223c482b96a1244127252644486dda9e323c6a8cce03e70d4794c7e4ad423c861f24788ed24c7890df335cb101d323d858a040d9321f2c5294f8f419a487cd572140386a0c365488909f9e1e73b4021c81044081d264476ac1625386488d59982009c70f09c73709c7a109c73e70ddaa029da8148c071c041093223b764bcf12418f0103654486ddb2c3c487a4cb008832e5498f0dbb55ead09b3449a5360420972a4c87ee1b2b4a8078e61593809c68104a5be70ad2a43839067290273f26408e4242411cdcb932212f5a91120c8a504e88d84e3a5499109c3562bd09c363c734b0a54990bcc921e73b602a2c9910dc2f4478ca0cce5ca7080c8e31a14a3838661b2a44364bd6a94070d991c35a57f2a4375aa521c2e830d82e1bb2448501c2c39451d2169919c681078e04e364478505c2e5aa5221403c734a3e5c99105b2d4270c8e5146810a5204e365c88f05bad529111c325c834b2d684e64b84f31c171c331c9115cb762b54a13860baca62429446486652111c1986cb9521c305e88e1b325c6b0b280a3e94f19203ca66c78274038688e5a44356a94a51c35067e040d992e54886e19305e94f1c366480e1b1218990a0bd70dd92d549509c2c4073c83a4445aa48734e02731221c170c95a01a829801cc4886ad0a03258e558e0c88edde8e11e2384a84e1b206321529508d2186a909c74a32230d72c96ab426470d419cb86c64b10c39684ebe5c88709c2c5694d901c35853131c2c5684a51c03b970a4461b0dc08c6a54991121c27ae15a93664b0e1af23d70d8466e70261ae5c2a2e34a51a038d9711cb864c15aa5294d992e586bc8c80a3e05c6)),
   (9,35,(0x7ee94a83a538d747c80d21c6ce91096a53a631c7ee9cb8528501b303c6aca69fbc74e58a84035061b365c27ef9dba72e18af56a53a54280f9e3a6cc0db9222e5284e9b1a631f82f172b3a34c630f109b324c698c3529d11e73c76e9c315cb53a542416530e8271a64272d0dd3952990991a834001cd810764c878e95a94a84f1b325cb142636043121e3970b962b529d325325cb131b024a029fbd0a0a4d80c97284e63944e94e9c21dbc874c9410f093a512254e970df396ec57ae5aa93a64a80e9c325c80da95fa92640710e399254274e1b26407a4d29f3262b9521404c824c5dd2e527c871cf16992043c3930e0394280c901e93147c84e972053cc028d4d62b90a026633762b93a03a5c99ccfa1417ae58ae58ad3a1404d856505e3a728498d399427426cb931c34e69c9d09b326098d399bcd6284d9726633772c55a94278d99418c4174e53a14078d992e4c78d6987bf74e579d1e34e66d0e0bf72c57ae3c74e101ac28d80fd7264278c971a930d7ef9e3a5e9c69cc621c1569d0931a73187e13909d2a03e5eb96ab418780e6a6c382fdf3c62bd72c4e84f932036043e052a90bd42521c6c35e94d90ef26b13c6cc973186b05e94f9e2e58e686fcb8903582f3c5cb0d31e5c88505fb05e9d29e365cb0d698d4e97220b862a5316498c48623868313a5c870c5498e365c882b15a7427906312149e2e4ca75f2e4385cb4e9920830d90b948d0840a9a0595)),
   (10,47,(0x121eb53050898c4a6457adda254464a1322b28e8b09ba42e50991418b488b11eb76cd109b22a28e02a1c88ee9ab336446a0cda44111c6ba5484d9129c6cc95221417ae9ab358ad39d365c88e1b22c366c562b504cc6253654889099ac509109e3235a52d364283243c76ec95a84878c8d4186cc8ae99295090a20d1e44174ddb3258ad41e32506b4c8d8a93c48714e39e3364ac879321c941c4398745ca0e21e2cc97222c48709e3b72dda3364c562b54a52a13c70d91c90b32584c690eea0a522339890edcb464a929b284c8acb364c86ec96284a4c88e1ab28d99220bd74ddab262b14264a58a13244474ca5a6487ae54a136730d952223464a12984186cc8ce58aa4c78d9728386b0a8d5a51a33a19921eb964c4d9a305ca0e6146ca72dd9b24c6cc0e1aa31290d0d9a2e50c61cc9888e625488b11e396ec98a9509109b304c7448540a58d99ab5074998cdde3926488732f1cb619c74872d941c304c6a0d266488aedca95090f1c2639858ee5a294c70a61d221417af1db96cd5a2b52a13a54878e9b34649911c37247a052d)),
   (11,57,(0x9d2634580f9ebc6ac582c52a1120325cb142636c4212a0971a43ad9d29f3c62b1121365c98d61912426406730f56292643c6951a2c282f5db564c562950952234280b932442c466f4273104688e360bd11cc4b951a03d78d9a315ca54274480f1b345c9911b623b9d2a4c480f5e366ab9427488d01a2e4888da106b458a531b344c90d498d110a0f4584238d94f518ce3654684f9eb66ac96234478d992e5098d914a3d62b867308d088f2e6cc95161c07cf5e3664c582e58a53a1406cd19305cb14264b8328c4b88e92284eb654584f5b2e58a53a64878d9322360564f5a9619c6c55c238d951614180f5b3562b56264a911a23c68c932236c480052f)),
   (12,13,(0x11203f66c15a5325ca1359a6cc952644058ad5264a89093698e4b952202c5494e982641669b2a44480fdeb96498e99305ca101f02cd970dfbe7af1b3262c15aa52992223a64b14223ec45b2a43e72ddb2b54a51a03a70c142702c9972a3407ef9ebc60b15294c70c972646451e0538)),
   (16,49,(0x20c054a52a3386cd192e586b4cba0c07cf5e3970c96ac54a519b2e386c4ad25ca8f05eb75aa52234035869b2e44180fdbac54a52a32e4470d795a4244238d6cbc471d32547850603e78cd92f5cb55294a8901c3660bd893664b910a0bd78e5c3760b55a94a8d11c3664b96244480f1bb1cd5214425a138d951e14172dd9305aa94a34280f972c549111e36c4200535)),
   (17,37,(0x96f56223e3c71cec65c684f59ac5488a0d518ccb84c8a10e365c260b15a9467cf172a458687223427ed59304c35276c054e)),
   (18,61,(0x97261c17cf151c3664b2cc923c17ef19b254992a2427cc961ef2b69705e36507c80e41e6cb931e23e78e52a02e556694058d)),
   (19,33,(0x131e365c9cb8f1a830d92f1b334c94d171a930d9915ebc6cb13a5466946800515)),
   (20,55,(0x1300099b325ca91120c07cedcb65cb562b54a531e3a70c962a5088f1dc23d)),
   (22,50,(0x10562519ca012364c4585c87300548)),
   (23,41,(0x14426498705dba6cd5a3364b13a6488d09f3c74d192e4880f1bb24d)),
   (24,72,(0x4c972623f7cf5cb566b15a94a8d11e3a70c972c5498f1da20e)),
   (25,44,(0x12a32f3a68b8f1c83ce)),
   (30,68,(0x548)),
   (34,60,(0x12dcb66ab53a11a83b7)),
   (36,48,(0x518)),
   (43,73,(0x50d)),
   (67,75,(0x50d)),
   (70,74,(0x40d)),
   (5,63,(0x50d)),
   (6,26,(0x48d)),
   (14,56,(0x48d)),
   (15,21,(0x48d)),
   (27,64,(0x48d)),
   (28,28,(0x48d)),
   (29,65,(0x48d)),
   (31,76,(0x48d)),
   (32,54,(0x48d)),
   (38,62,(0x38d)),
   (42,71,(0xd)),
   (46,58,(0x38d)),
   (66,69,(0x40d)),
   (4,39,(0x40d)),
   (40,51,(0x28d)),
   (3,52,(0x30d)),
   (53,77,(0xd)),
   (2,78,(0xd))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order157_ok : orderOK 157 79 certs157 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked157 : checkRatiosFast 157 79 tbl157 (collect 79 tbl157 (initUT 79 tbl157) 79) [] certs157 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover157 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 157 79 S :=
  ratio_noCover_fast 157 79 tbl157 certs157 (by decide) rfl (by decide) tbl157_eq order157_ok checked157

def bits163 : Nat :=
  0x555555400002aaa80000000015500155000000aa8000005402a80005500002a00005015000a800150002800140a00140028005002a00505002805002801400a004280500a014028040080114020100a0100805028042010281008040a050201102810201020502040204a040810204081020408110210204084081021020481081081081081081001108408420021001084084842000108421080084210000042108421084210848400210840021084042102101080842021010808480808404042420202101424240404040404040404101202024040480809014048010024048090120041200490024009002400948002480024800248002400492400004924000049492480000000000124924000000000012492492494900000092490000009240924000490001248000940024002400248024802448024012009004802401409024090240100401004401020081204090204814081020408102408102044081102040810220408104088100204408110220444008811022004408801044400888011002220044044444000088888001110000000044444444444440022222222000001111102222001110008888004422001100880444022011220110880402201008804201008442211080402012010804201080420108842108402108402108002121084210000010842108400842108421000108421210421002108010840084108210420042084108012080104208210400821041041041082082080104100410410410410410410408208104104082082041104082041020810408206081020410204081040811020408103020408102060408081030204040808110101010302020206040602020202020303010101080c04060201010080c06030180c02010080402010c0201804030080201806018020080300c0300401040180300600c0180200600600c00c0080180180106003003001801800c006001800c0030018006003038006000c0018003000e0007000700030003000300c00038000e00038000f0000700007000038000300380000780000f00000f000001e000003c0000070003e0000003e0000001f800000000fc00000000f000001fe000000000007ff000000000000000007f000000000000000007fffffffffffffffffffffff
def tbl163 : Nat := spreadWords 8192 13 bits163
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl163_eq : tbl163 = table 163 82 := by
  decide +kernel

def certs163 : List RatioCert :=
  [(7,70,(0xf951a340d88c8d0d035ba844340f1a148d84b1422386898d4212519711fbc70a90951aa34da32dfb42238c71ef8d0d1a1dd180fdbac54a0f1322396676a910d1a20cb7edd5aa2234e79b4684f972613f6ed15223e5488e1b03240207cc970603f7ca94213c74e151ae2cca33a5bf7cc962038930da32df3246538d4050471edc271d29e355080f9d385526932df8907a0b964a8e8d31d3d180f9e354c80a8e1aa3a480fde3b6ca4c79ac8a0909e8cc7e34884e040ea342644870a03f78e5bab54a13223e78e8ea10fb94c34681a049fa32e0bf62ad4263e4c70d61d2010ea8cf80fd5a82a40724d368c98501fbd4a6c724c394221213517ea1011085105038081d0dfb55674d952240728d368d09501c2b5088d9551d23d647ca8e1a638da2f99223438c71af9a951a440d92a11203e70a9ceed5261a340d543868d0340a49413111a440d548c88d221d4380fcf932234e740fd31322440d7ef99aa509910d41dabf727ce9a2263ba7e344895468407ef870d39c6814d961a1c3421a28909f1c34c71b2d1952234a81b365bd344478e39de4a8901a315888f9c1c35661a88281f096223868a71b11e3b648cf98e3649f1206d1a13a53e62b15aa447c70d69e801040083f09fbe78d151d383526992612a3434a76b2a1152234a742f8689075fbc120781034071b261c27ef9e3a54706a8cea54984fd5274270a0d51a6010ce84f972552326447a4c4258503cd1111c750972613f7298e1a1aa35002a4407e240d2a344858040da34274c92fdea74c951203868a932112a87eed10d0364bf4e991112035071b2dfbd6694e1339d93f7274d1129dd3f0a14517e34684f461b362ad2a23e6898e1ac3b78468a8e1a538d9e4468ce34d050367cb68ad514e4129a1207cb7aedcab5470d20c38071a68a0e1a439a345488e1a53d05694d0e21c73238238d34138e84b0f1a1c53ac02073958239f992e1c276e59254470d111c35c5640513527c68d03510d11c6d186f509e36686a0c79caa2a348794f4d0903d5a911c7c2508901a29e13d2034671f462264434a73af42821461c27ef9ebb62ad3a8d0a1c27eed8ab549d3212035851b465c382f4d9a3986c27e68676744808e3408840442641390a3361c180fdeaa4e991212a35c58745fbb2a34a81c0592)),
   (8,61,(0x343644690e61d961206c95aacc90e464ad4068c94ecc0a2eed6a542438e68c90161a53989f324c78b121c07eeda32568501c2c486cca5e5213658879d0d82b486ca73100b09061805062549911e24176d16ab4280e99718ba124240d2c140d42142642804822d18a14058a82ed911a1e438d910592c566879cf165c868c122231cc4b48240d992643464b559a2c35461b25b22423ca73804319321db24c80d192c45475c040d992e2376a6cd12223d461f2dbb46090b18f3a6cb95264325698b125186cd992212434589101ea3309a4868d0366ac3648894f126cc95221c076c56ac32589111af32e92ddaa13664c79d21930586ca75cc121b2c438e0206c864b55961a639c9111db260b13254280f9b325893cb164ad58340e9d2e5499105db258ad3a44484d8d8193c46e88690e364264834871b3664990b5621364526712c6890e8f1a1218c988dcb10e3643b1a344f9321d8d21c6cd58992a429dacd910592d589510d49e3b762240e972a44180b4e962235463c6888912cd8503a54872b55a1365888d5186b970ddb3462b51212ca30d4e99096244469ce9624180d982d4a890915199b768c16ac1a638e91120365ab109141874b80fdb345899222424567320546)),
   (9,18,(0x1427ce9709fba64c162b4e8901f3a68b95283c758a40d050427cb951e24276cd92c56a53a03e78d171d32b958140f9f3a64b8b09fbd76e99b260a53a1407ce9c345ca8f1c374482041802074f8b121bf74e172c54a54203c74e15283a6521199992a50718e3a3bf120a4b951e2c07ecd7ab5080f9a2a39e682c82828c95890a15050625b2120a4a76c962b549cf9d3464b941c35e676c8d171e439894c938ce35fb36438874101f971e438f8ced92c21c6d19d2a2386478e9749e8bf78edd345c5ca0d4986be78ed92d29e6427cf1db21e63964c144386c8f9a1c5396971dfbb66b558e1a930d3c3c482cfde2d2e54a880f19a63e5ca78cfcb89062517120c3f5eb539729d43f785c790e3e5c57eedd3866ad4273e74d9a2e54a0f1c3685360531)),
   (10,49,(0x97262a83e70c8f41873e382428931df344a38c71b2624370b55a94a7cd192a506b8a364a53e70c9506068504a84c972a34486f5e396acd7ae56a921f3c6cc972c3c6e483dd85049f2f523487472e5467695118e3650f121a4a8ced11109a84f7c5478e31c6be4e74b0e29c6cf7e386830e8f8904a84f95263be76e9b3356a13a5488cf9d346478eb166bf0a1abf6824355088484f1dfbb50441892ed5a71e38c71cd878903878e12074d8d15e3b68b94a74c9511f3c70b0e89933f3c240d5070c8e21cdc77eed610e35d85035d850adebc5aa529e38686a4c364bf58a488313e3bf747cf171e39261afcb0e19c6d09f1e23d76e17a94a7878e69470e0a06cf9cb129e29dbc476a468372a4c570d17a94e94b15284878e1b031256142a7ab558e21d5445078e10e3a7cd9511e3b74d5a335ead5295088e1a2a3e855e0593)),
   (11,74,(0x11e34482e55284e80d9a2e586b8c4a74380f9cb65cad4a8447cd9a2a4c8909146cc8f11f294e9919f1aa3a8747c48228828233a64782fdd355ead39f3664b0d7989180a0e488eb9190e3674c90fdd395c8cf9a2a4c8907188c84e84810e35f395eacd14e462437ee57ab4c8d0a03e4c80d7194110a06d19cfdf1b22639c89059a5366489ce7284e98fdf395ea53a23e6cb952036068c0524)),
   (12,68,(0x110674d91161407eedd3868cd5a5488901d3260a91203f044204109f1dfbe7af1dba68c17ac569d2a44688f99a165cf9b3244780fde3b74e19af58ad525468901f3c74c982c5098fe8c7af0a0a812fe13f7ce99305ead2a43e78e9a325ca93223e8565222bf7cad3a5488cd192e447b8d423c68b0a03f78edd3466c95274888f9e345cb13223f041e0531)),
   (13,25,(0xa1097ae3854c79b29b2e5288e9c2a83d19cf17244688a9cef562312075093121417aedcb66ac582f5cad5244688e9c365ca111fa2b7)),
   (15,76,(0x478af1a305aa53223464a111ae310a13a3c366c929e383c6acc3674064a53111a739fa33e4477af18264a88d1461a5c768a53a54888f1c2845661a0546)),
   (16,51,(0x12e24380d131b2e35271aecb090d664584edd396871071b0e0c07cedd3964c0c972c35a69e05b7)),
   (20,57,(0x4f991e2427ef9ebc76e9a325eb96ac549d11e3868b96284888f1de237)),
   (21,31,(0x4f992a3c588f5e3a72e1ab464c162a50992a44478e9b3464b111de213)),
   (22,37,(0x26478b1203e7ae5b3566c9726488d1203a70c931d72bc)),
   (23,78,(0x508d1623e70d98b05eb5626448501e3a6cc931b628d)),
   (24,34,(0x4c8b09e3b74d13a632a3ab)),
   (26,69,(0x1426c688f9aaa529d1203c70d0f1d0351)),
   (30,38,(0x94eda2f5c9d2223893a8)),
   (36,77,(0x274584f9d315c9d2a23e74e191ef30d)),
   (39,46,(0x9909eb43e78e1a20938d)),
   (43,72,(0x4f9cf951a326451)),
   (44,63,(0x513)),
   (47,52,(0x50d)),
   (50,75,(0x495)),
   (58,59,(0x50d)),
   (62,71,(0x490)),
   (5,65,(0x50d)),
   (6,27,(0x48d)),
   (14,35,(0x48d)),
   (17,48,(0x48d)),
   (19,60,(0x40d)),
   (28,64,(0x40d)),
   (29,45,(0x40d)),
   (32,56,(0x48d)),
   (33,79,(0x30d)),
   (42,66,(0xd)),
   (67,73,(0xd)),
   (4,41,(0x40d)),
   (40,53,(0x28d)),
   (3,54,(0x30d)),
   (55,80,(0xd)),
   (2,81,(0xd))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order163_ok : orderOK 163 82 certs163 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked163 : checkRatiosFast 163 82 tbl163 (collect 82 tbl163 (initUT 82 tbl163) 82) [] certs163 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover163 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 163 82 S :=
  ratio_noCover_fast 163 82 tbl163 certs163 (by decide) rfl (by decide) tbl163_eq order163_ok checked163

def bits167 : Nat :=
  0x155555500000aaaa000000000155000554000002aa000001500aa0000540000aa000050150002a00050002a0005028005000a0014002a00505002801400a0050028010a0140280500a00400801140201402014020100a0108040205028140804020110081008100810281028108102040810205020408110204204081020420408120400408408408108108110800840842042002102121001084200210840042100000108421084210842121080002108421000842102100084202108084202120210101080840420210142020202020212101010124040404808080809010140480801012024048080104809002400901200480140012000900248012400900920001248002490000949000000492480000024900000000000124924924949248000000000004924900492400001249000004948004900012400248000902401240120012001200940120480240100480240112048120481004010040140812040802040102048110204081024081020408104081020440810204408111020040881002044088104408801102200440880101100222004440088801100444440008888800011100000000111111111111100022222222000001111100888004444002222001102201100088044402201108844022010088040220122110884020100804020108402110804201080420121008420108400108402100421084210800010842121084210000004210842104210801084008421002120042084008410801082104108210400821042080120820841041002082004100104104104104104104110410410008208208104102081040820810408204110208102081020810208182040810204081020408110202040810102040c081810102020604040808101181810101010101010101808080c0404060202010108040602010080c060201804020180c020100c02010c020080201806018040180200c010060180200c010400c0180300600c0080180180180180180180100106003001800c0060030018006001800600180060030380030006000c00180038001c000e00060003000300e0003800070000c0003c0001c0000e0000700003003c00003c00003800003c000003c000003c0000070003e0000000f80000007e000000001f800000000f000000ff000000000001ffc000000000000000007f000000000000000001ffffffffffffffffffffffff
def tbl167 : Nat := spreadWords 8192 13 bits167
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl167_eq : tbl167 = table 167 84 := by
  decide +kernel

def certs167 : List RatioCert :=
  [(7,24,(0x48d9b0e0bd70cd6ac5694e9626d3908b09fad20538d9f359a536538da1396a13e538f87056a03e74c7293a6c484f15274474d9659d54d7e84d90e3674d5a6c994e3568503e6ca72b51a131c6c36cb49910a968d1206d29a241d9a140f9af198d0369ce9b2e54582d56ac4c94d93223e066ad4281cc9689050d901207252c240e970deb766b129d364d477e049c3a34481b3e74d4a74d1626838d4a8068d0369ce8b0a0bd74e5ba94a4c70d71d51e0a06930a06cd0a07900a264e0a06a60a06ce9b325ca890e0bd6ed992c52a13a64a88e9b3458991203c6f08fe6a526340d4634481a04d0464c68d08284482f5c2d589d3254678d96263c6c4c3dcac3a70914e39e241215c374dd9ac4c638d26140e9678b0d0f9b85039ba43c34329f361c074e1bb558a101b264888f1d1320744068d048a050ed01b120681245a05035b14120f450a06ad4c88b1129c6812368cf950e0c07ae96ac509511d264480d91a78123522128342b9ab0d962848c71b3e739669109439e8374874e1626638e424c48a299089040091af5b8907274280f1cb35ab13a64a84f1d364888e91a0458905eb466b509e4986cf950e0ad26638d82e1ba221c6cd888091029c6c482b4e9c29c6a40a06d19d05eb866b542444a30e9b2e0a5484cc74d2e0a1384ca71b365c38505e253a4d261b3a6cb8705eb34688f28c3674b8905eb96ed59ad5081876a0595)),
   (8,21,(0x12c291a78291a048f9d361394e95117223d4861427c472ddb2444788a8c3a212120fcd24241972140f9b2624266c142644488acec27ad5868886b2c29613dd0d1a068128e7cd8b0e0bd5a74d191c35872122141729c698e7d90d120c9e0a06ac24240da3427ca9305cb76cc93a13c5c88d81984d6aa06840f5db91a133b72c57ad5048e71ac940903a6bd76e4884d3a68e1a58444c240d024881234096ef0b8903658d1206cb88240e9711ebc6e9d3174223c87a88b921a638d90149c44140d6448483234281a482841365c27a88f1d3868b921ec38f9eb8d0d06cd05035eb31206ce7ae4681e34291c3c281b2e0bd64b54274684d131cc3a82234486311eb74e38a71c90281b2c281d3622e4e38a71b3630d1a1d4d84f592f4e992a446a30d969d22226539978b932434538d9b2e242589d217264878d61cbcb0a18cb88243196844862f478906e5850425bd6e9d114e365c57ae0871cdd308e367cb82f5cb868b54274c94f1d364c90f1c36843d3a5c6890a0bd72dd9ad4e94e911e3a26660598)),
   (9,37,(0x1466c68705e2c4e8d11e3a586b8c363c68b0de33509d09b2c506b4e70685035a2b3c40694e3674878ad1203c5c88d51d53262c16233a6c8a0e622bb66c982d509d1911ab38d3440483d34281b462bd78cd9274484d172c4480d79a981039f1e1c348830040d7614189b1e2c38501ebc76cd93160b159d364478da166a134240d62b138d220bb34e6c681acd9141a294e98f5db364b1097283567300595)),
   (10,50,(0x76b96293c74d1524354730d569a264879906294f72d0d9a264878e51cc4582f5db96cd572d507898e1ae318a13664682fddb568b8f1b346498d81a38d0a06ca0a07d09f3a6bb68bd72d58a4e9c1e35e6460497a13a64682d5a2e5ab101f3a70d192c5098e1b52cb82141e4c149468344828d0282b426b4587ca71b3a6ba72e1b3568b9629407cc921c3626240530)),
   (11,76,(0x4e7ef9daa3868e8633a53b6cb1521364c88e59e8ce94a8e8e1a6449a73a13b70d199b264547a2ed61c1a438d9d2a2c282eda335eb14a13a70d9a324888da15fce9305d2c529d2a13a6cd1926386c0d0294e1215d29d262c282f9d396cd19ac54a13a64a84e1b3464b121c37642a0598)),
   (12,14,(0x4e8ef1d335aa1121407ce9a32e3439cf1dba587ce9a2293b99101d34447ce99264147213a1c078e8f9d2a83a19d3622c4874d172293b1930df3a68c1627488cf9d2645c672054c)),
   (13,77,(0x1325bd6c9119d385127212e13e6ac14223e838e3e6ca91220e52a3427cc8b09f3d6cd58283e74e172a509111f6353)),
   (15,78,(0x2b2a241896f1826325478e41d9516cb8c951c34e71b49e2e567ca8e39c74b8ad93252638e71c054d)),
   (17,59,(0x991e24384cd82a3493c0a32e54378b8f9a2a938fa54624384d9aaf5ca949f3839c649260be60b131f38492790054d)),
   (18,65,(0x86f9a32588cc9441cfcf8668b110ce34260748889467cb8b09f264251278805cd)),
   (19,44,(0x254d09c64681a0530)),
   (20,25,(0xa33a54984f9eb96ad18ae56a12203c74c162a4c80f1b92b8)),
   (22,38,(0x8709f3a68c95274a9101d386cd151d130d)),
   (23,29,(0x28ce94a94274c7453)),
   (26,45,(0x294c9715fbe5698f9c2ab3bd)),
   (30,39,(0x50d)),
   (32,47,(0x8ee9b1d1e5412)),
   (35,62,(0x4280f5e3a6ccd3a544a38d)),
   (36,51,(0x456cace9a326453)),
   (40,71,(0x48d)),
   (48,80,(0x513)),
   (52,61,(0x5aa)),
   (53,63,(0x48d)),
   (58,72,(0x48e)),
   (60,64,(0x516)),
   (74,79,(0x40d)),
   (5,67,(0x50d)),
   (6,28,(0x48d)),
   (16,73,(0x48d)),
   (27,68,(0x40d)),
   (31,70,(0x40d)),
   (33,81,(0x40d)),
   (34,54,(0x48d)),
   (43,66,(0xd)),
   (46,69,(0x40d)),
   (49,75,(0xd)),
   (4,42,(0x40d)),
   (41,57,(0x28d)),
   (3,56,(0x30d)),
   (55,82,(0xd)),
   (2,83,(0xd))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order167_ok : orderOK 167 84 certs167 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked167 : checkRatiosFast 167 84 tbl167 (collect 84 tbl167 (initUT 84 tbl167) 84) [] certs167 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover167 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 167 84 S :=
  ratio_noCover_fast 167 84 tbl167 certs167 (by decide) rfl (by decide) tbl167_eq order167_ok checked167

def bits173 : Nat :=
  0x155555540000155550000000000aa800555000000aa80000015005500002a80001540000a0150002a00054000a8001415000a0015000a001400281400a005002801400a0050500a0140080140280500214020140201402804028045028140a0100804020100840a0402040205020102811020102040a040810281025081020408102040810204408408108102102040840902102102102102102100110840042102108008420424210000842108420021084000010842108421084210908004210800421084042102101084042021080840424040420212101080808405090908080808080808080920202404040480808090140480901202404808010020900240480120048012025000480024801240092004804920009240002490000949000000492490000004920000000000024924924925249240000000000024924802492400001249000004948004920012400049000120480048004802480248025004802409004802401200890240902409004010040140812040102008120409022040902040810204810205102040810204088102040880102204088102204088104008811022044088110022220044008801100222044111100022220044440008800888888888000001111100000000222222222222220111110000888888000444088804440022201110008844022011008804402201122010088440201008844021008442010080422110804804201080420108042110842108042108042108002121084210800000842108420042108421084000421084841084200421002108010821042004208400841082120801042084100208410820820821041042082080104020820820820820820820810410410208208208104110408208104082081040830408204082040820408204408102040830408102040c08102040c08102040408110102020404080818103030202020202020606040404602020203010101018080c040203010080c040203010804020180c060300804030080601804030080201804300c01004018060180200c018020040180300600c010600c00c01801801003003003001801801800c00c0040c006003000c006003001c00380060018003000c00301800380038003000300070001c000e00030001c000c0380007000070000e0001e0000700001c0000f00003003c00001e00000f0000078000003c000003e000001c0007c0000001f80000003f0000000007f000000000f000000ff8000000000003ffc000000000000000001fc000000000000000001fffffffffffffffffffffffff
def tbl173 : Nat := spreadWords 8192 13 bits173
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl173_eq : tbl173 = table 173 87 := by
  decide +kernel

def certs173 : List RatioCert :=
  [(7,74,((0x200a4dcd911dfb9548d0162a456622b4b0915a6c4121c3f5c54684d462890e26c588548820050e5e44484101eba4e90898e895a8121dc380bd21629c78104eb53a13a444870603d5ea0f9324460524d57890ba0b450340f5e90f0d08009732203e78d9aaf39a1d6a13e4416ebd61e223d666f3a0be6cbd6a84e78b14598dce8f0d <<< 8000) +
  0x7ad2c48e84b462c1547c99139cdc35e240f9b05faf5ca0e9ce6e6af4450886f15aae284425a13a2bc5ea52a3407cf1322d3278b01faf5288b142293b49b14a1022473c5e88e962a1f0134a2c47ebd49d2c73baaa90e8d03cb121207d58a7c991096ad47ef97a44688e9628b30fab1de3668bd72b528d0a03a589921f12bd9af1a2c488ce9ce80082004abad19fb668bd2a32c4c8acc466c55ea111431c78123e7c88af9ca340739b8afd7a9488cb14420aaf0a47d184e5b2a2644e78d3a0365e84f1339d03f5ea52232c3ce73658292abc281f59fae1a082c26243d0207bf5cb159e2644e73cfcb092397852e2b528ef48752f82820042f5814549ad17a84a8ce9628447acc3c084520f1d2c43ab9b22128484481ce4244268bd4254478b1420b30f548898d0427cd90b4b142473d69e8490d151fab12079e2824383c48481ed12921a079624249b90bd3162207af2c4c685cbd3161a07d19af0681f351a21a07cd9118681f45d221a07a32644681f4673f1a07cd7e8c691d1603f76d54244478b1422c337a30140d03e29f3a5888730119e1a07c16890f9e22638fa27c4872040f91160a84478b1ce8878503e8ce8b0603f587cf152849862a04108afd69f2c5089ceb6abc6840876f5a8c58505fb55ab1422407cf1d1f02adad4674d91121c28301fbc76d5425467cf4cc9e2bf1269cd8cfd7aa5091195284d661ebc281f363c582fca81f5a8cd7ebd418e3e8cd7ef17ab508d12028b30f82fda254674a1ce3e8d07ebd6222873cf8afd4142207bf42240f7e1415a31603f78dda294a8cf94619b4d8f19faf5888a20ef00a1c4c294404bb9f3a6c688f1d2c3e509acc528cd91115962873a19b195a03e5891ce3e0222634109f3633f7448c71ead2911a07cd5658681f5274d8f00998e3e7ce9b056a531ea4e9a245402cdce9ad0b1529c7509d1e2bf5e9d09e2aa30f9b19a962a44c789357a82c54a7820435a13e3457ef5e2c52a0f9e223c73ca526ba6abd4223e73907e148f26138e9b21e2f5298f96283946911028a6040e86e5aaf508d01f2645468f467ce9b1a2a639e0cd8a7c681d5a7cd8f1a2bf78bd5a9509cb152644748d5a3455e588820f101019de81152ac25e951a13e54a1120b342a315f9f3c4c89cf4a2c484fd4274280f115192457ef9e234044e720fdf151a15467e991962263bba9467457e78c720fd0090b9f2d463390a94e8ce9b162428301fbb528cf9181548104408760426ab19fb52a44c7aa4028211603f4678998ef00a36fde2f503ca71d214891529b65e3c871ebc281cfc2824d8281d08287d04281cbc288f467c07ed5298e40081d466c06cbd72a52a0b28d35f9111c72f2a238fa33a0c07ed9aaf5ab15295099c56d4684e8d0a0af5cb54a54689a746059c)),
   (8,65,(0x28d09f121a94248824c392101207434248681cedba84e9519239cc53a0a121120638f22140e02c9c676d53a64863989648481d188090cc08214274a931623f7af1bb464b94244484f9c3640758ac28c98b121b24a809101eb34686d101920538e86b8481d121b75c6ca71d31b284048818ece4c586fd714ee80a27464b55294a71d116a41a07446ea529c2263b3a50d6a422538f5c70481c05935c9490d0392111207434424cc508ce0e2226364048681eb888e1a070144d28506192e4834184244481d212111a074a929d29222638fa94a1b96a6cc71d2634370d8898e3a9cb9511db55c9d292223d874d52322203ca71cc54a84a90818e3a3b55ea52a120738f9f2daa542538e6e84481d121bc3844818e3a43e6abd4a64889091203d874d2a2324870a73e043c9444481cbc286f2a22e4c80e1139ccbf0a1e508add7254880f9e3641668f3e5090665b23e44794e9e7ca8cb96a948742d5c140e7e140f910db2e506491cf2529d22340e64c129b22222e3624497ed4481c90f911a071b0a07b55c24cc44141896f94a22053b290e17a22440c71d44809068f92120c3f66241c911480d064091d210101a07488af58a13e4480f498753a12e4457ad97ae5aa54254064c122242665b2e33f66b5018e3a8c88d1569f31dbd09f2e3c67ce1b325cb51a020e28e9115b0d069b2222343396d901b2240c71d3e5c88d15fbe78d56a422c3438ca100d0863bf6ab5014e3c081c04188ee1aae5080c770040e0207d39f1a2ae3a639da94e5c88f19fbe6cd572d52a11a03246465205cd)),
   (9,77,(0x28cf8cfd21131cc3c48240ea54684f91161417ef1ab362b52223e4480fa107c67ccd62022638ea73e4464044c7314e8cf8d1614166bd6ab3ec3aa3c14b044804934049d1e148ea7465c666c972b4680f9c303c73ce62b052dc0934cc2986ad1111a073664c16ab54a11a23e5c8901ce3b0a33c481e7428213d58903e8cf92fde3666c98a4443d8755160b75a6488f39ea323224107a5888d152b3f64b4e9131c791202421911da19203cc71f5a4463e648990aa7b512074f36240e5c90b8d03a88503d70f1c3443405c481d467c788f5e2e5290f101e39a75346509062ac770dd8a431c75394cc683f295a44464a71cc4e8903d211120753a12a3c58505f3564c582e52a12223e74e1b2c4478ec9543f5624187e9048213e4463644a71f3e43f6478a7ad1e0b364bca71f3d90903e7ca88c922031c7d19f2e3c484fdb3564bd6ac56748c0d552171207455e240f8a140f8ad448614e7c58909fbe6cd19315cb55a24070c901e3aa5814ce8903a9c550340e22140e6a7880d0629c56ac56aa5073b8a51e2bf3c4481ce622b2203c883129fbe6ab96aa52a111e2e45a7aa0595)),
   (10,52,(0x159e3a340fa2dc481d427cd98fddb86eb96ab54a521e3658a13998cc878c900f29c7d4a33e5c990f1c325a9501f1e39e632f8e890521931c340e80142002194e93221c07ce9b2f5a9921f284c740c94f1a12074b2e240e6eac481f3969d2e438ea5467425a38c71c05998058483668284a68287a3c2871424406ec94a64884f9e3a5898f798cc3484c681c4c70909a18505684d992e4c884f9d375cb15a94e7ce182c5498eb150d180b14241c638e82dd48d05e64878dd4a61e73cb5aa470d12dba91207b7522455a3260375a38c7833e649910de3760b96ac5278e1a2e54748caa02f2634389c98481f38a8903a82f5c70c1331c71c0a07484054681d526484e80f931e8425a100e9c1c538e78b048a30900905e7ce3838881cb0282f3e48905eacf992644280a54203a7187a405ca)),
   (11,63,(0x5638484acc282284889050705039da8488488e320c56a12a4c784e1bb452992234274d962a3a662698283cec70904a621121b4c4e9509529c74b8f09eb86e9909b1ca3b8024c42627468235294c8b0debc76e9a2c52992213a6cd192c50758af00932ddb3564b12213864b911cc39ea52070d09508508e428121bd3a1223c278edcb856a54274a84e9a2c549111d629802680103a84c931e2c27aedb3466c56254270d95223a85510c70903a42736340e025e812b0c850463911207488ef191b2238e87205cd)),
   (12,72,(0xa7467438501f3d62c172d52a13a4468501f3668c98284c8ec8429d09b325468301eb76cd5a31549d2a2407cf1b3460a12d127d195161406cd15223c649b0f529ce8b0e14066c582e527cd9622f355201494a94e94c95121c180f99af5aa501b3260b152752d58c984824b4889046a52a33a6cc95162438501ebc6cd5a335ca1325426cc932447846a05bf)),
   (17,61,(0x13e34484d179d36649a8f5674c88f9d366880e9951c753950df36689d3224074d971ce30ea73e2b464bd3a62639471d4e745890df3964c57ae4c74d991f030e7ce5a2f4e88c97263947214e74d972a1c274dda325e9d3234482262005ac)),
   (19,82,(0x12a23f7ce93a64688b911ec38f7ce95a3444c89d14e8d08b0dcb05ea93a33c68c9726f32bab528ce9915f3d70bd471d426315e88a8520598)),
   (21,33,(0xa13a44772dd72a4688e9b3459c61d4274c7eb4e8e3a074f7cd19a6447cf20e968c486fd5264688f1b51e43e78c13a64474d1649c7d48b121c16ab961d49c74e8301e2e4c6ce71c05a0)),
   (22,55,(0x68c930d05673c5ca911c3665071d399281a0d45890c9910c2a41686c889805d3)),
   (24,36,(0x13a6c48701f305c84f1559c7d05a64b9103e50535214062b93a1406d07735284c950df385a99272405bf)),
   (25,83,(0x52a3425c7870a0bd78d572d58951203e74d9a3260b9325a2cd)),
   (30,75,(0x549f366437af1db86ab53a64a8901f29230e)),
   (38,41,(0x15284f9d365c57cf1d344e991a24274e1523432b)),
   (45,50,(0x9200524)),
   (47,81,(0x274b70d96a3407456)),
   (49,60,(0x537)),
   (5,69,(0x56a941cb8346412)),
   (6,29,(0x510)),
   (13,40,(0x522)),
   (14,37,(0x1b2f448501626740e)),
   (15,23,(0x29c986ad51f267418)),
   (16,54,(0x51f)),
   (18,48,(0x510)),
   (20,26,(0x50e)),
   (27,32,(0x50e)),
   (28,68,(0x511)),
   (31,67,(0x513)),
   (34,56,(0x50e)),
   (35,84,(0x511)),
   (39,71,(0x50f)),
   (42,70,(0x50e)),
   (46,79,(0x50e)),
   (51,78,(0xe)),
   (53,62,(0x40e)),
   (64,73,(0xe)),
   (66,76,(0x38e)),
   (80,80,(0xe)),
   (4,43,(0x48e)),
   (44,59,(0x30e)),
   (3,58,(0x38e)),
   (57,85,(0xe)),
   (2,86,(0xe))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order173_ok : orderOK 173 87 certs173 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked173 : checkRatiosFast 173 87 tbl173 (collect 87 tbl173 (initUT 87 tbl173) 87) [] certs173 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover173 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 173 87 S :=
  ratio_noCover_fast 173 87 tbl173 certs173 (by decide) rfl (by decide) tbl173_eq order173_ok checked173

def bits179 : Nat :=
  (0x1555555400 <<< 8000) +
  0x000aaaa8000000000155000554000000aaa0000005400aa00005500002a8000050150000a800150000a800140a8005000a80050002800505000a00500280050028014280140280140280100280104028050080100a0140280420140a0100804028140201140804020502010081408042040a0408040814081008110204081020502040810204810204084081020408408110810210210200204204204810840840042042002102110842002108400421080084842108420000004210842100108421084210000421084840421080842001084002102101080840420210108084808084840404202020210142424040404040404040404101012020240404808090140480901202404801002004120048012004801200480940012400920009000490024024900009240002490000949000000092492000000924000000000000924924924949249000000000000124924002492000009249000004948004920002480009200024090009000900092009200940120090048024012009004481200802009024090040140802048100409020081204408020408120408102408144081020408102040810204408810200408110204088104008110220440881102004440088011022004400881104440088800111002220044044444400008888800011100000000044444444444444002222222220000001111102222001111000888800044222011000880044022201122011008804022011008804201008044221108804020120100844201088402010804210084201080421008402121000421080021084201084000002108421084210842121080008421084200021084108400842084200421002120840084108210021042004104208010420801042084120820801041042082080104004104104104104104104110410410408208208004104082041040820410408204110408104081040820408206081020408102041020408110204040810204081810206040808101020204040818110101010302020202060406020202020202030301010108080404020301018080c06030180c04020100804020108060100c0201804020180601806018060100401004010c0180200c010060080300600c0080100300600c0180106006006006006006004006003001801800c00600300103000c0060018006001800e000c00180030006001c003018001c001c000c000c000e00018000e00038000e000300e0000e0000e0000e0000f00001c0000700001e00003001e00000f000003c00000f0000003c000001f00000070001f80000001f00000001f8000000001fc000000000f0000007fc0000000000007ff80000000000000000007f0000000000000000000ffffffffffffffffffffffffff
def tbl179 : Nat := spreadWords 8192 13 bits179
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl179_eq : tbl179 = table 179 90 := by
  decide +kernel

def certs179 : List RatioCert :=
  [(7,51,(0x3b405481114898e12073b0a534a788d1132a0756a94a8ca8cf9db95cb55a950992a34480e9c2a5080fc94957a044691c5870927528524070523940e1247393e24c9b15e8d08d161c180fdf3d5894e111d13c87638491c38291c05167638493f528427638a9256680925108f124fbb2024a6b038493e4c709238a111e38881d6284584e1829507c80f1cc44884f530f2207260a47170a47d01c248ea01492a1158a52e54c87aa91201c54386e889902207507280b910e28402a38881cdcb952638a85ef4709279eb94038884605c8b2a13202c4471d0b67a13a5cb111c74408ea10a028543f9eb0b141c540e505080e220750952213e74c5628405ca942240740f229d02e44881d4111c2a440ea0bd4a12e5489d0a22852522b1425c71503a28528ecb93844881d28b8e1a0751a1056274a70b911ca427b14101c2e5454aa148fb08478d0e28454a8099503dda240340fa070b902224970a47d8ab4a845509d00f4a09427299011156a421c340e5280481ea94201c440e8a88a8d0394202e3439405c98e2207203838683f00e162a440e9f04e0d0380b476683722441eb35a80e220f0123a8c44a44881c442929418a94a88e1139c74272a4681c048fb34213e62ad4a74474a922239c725014151a074f8484681c048e8aa8a9422075080e149110e8052528315a50881cf58aa1a075084b8681ec55141a0fb12e240e84ed8b054a541d2e941da2ed8172a541ea25ca90220751525c8110389852496272a340eb34602a529c99ce3a8ad2640881d668c26ea0a82509f292a440ea3096a7221fd184a068755a8c254a509739dfd8a30a0be76c17ad52a0e9c2e55e73a0624)),
   (8,67,(0x709d3252207476c24a7a54684c972a4c88f15b325e94f9c81e6bb26240ea12a499221d360a4dd09464681d52536569cf1939c8566cc8681d565499119db76cd15aa284da7ab4e84e4e441f9d194262229012ac091f4254572d9ab45ea11203650838f36b2f3c44884404a098148e6ec04947467c9911e33f7ce5b3462bd4263c64a1099a6ce9840681e049020148f0247d468c97ab5070821135305271c8527a5471255bb0a474f8f19cb15298821136645549c9950c53a6466c715039a8523a32b54a5315070d0527409208c29694233f6ca4a93280a0923aa90120836625071103ab263c340e8ed592828540ead1db346250c8754e3b768c98a83683a39f323bb6ad109420941a98dd40d03942536340e0262d00a5e8123a3bf12073c6e74681d29e3724440ea12a4456cd4c94209419025d5682d97942a1c465e4c681d58291d31b2f28440f509d31f2207d38f19f366abd4a84c94e936987539101b315ea13a64a20130a65d090a0681c049202485076ddb232a07d09115b142a075094dd2110762b64644881d425488addb305081284005b3)),
   (9,20,(0x48ea7262b668bd72d56a92a43e6cb3ce400aaf5a9cd95161b668c17ac4884f9d25039b024754a52a4c280e9c376ccd82f5aad2a44474d992c44760ae120526a2c26ed992d46740e024701238091d08291d4a43e6cbce992e845864149c6c148e3640491cdda3258acf9b24452830a8291f4e94d95261bf7ce9c376cd18b05eb13253e5c9111f82c38a148e024b012c920525a74574b55a33e6c925079bac12074424240eac148e0247100a47d69501d376cd182d488909924e39b02954844248e9929bb668c982c488948b005b9)),
   (10,18,(0x2bba72d11101e743fa93e13b74d18b05eb55294e8901f3a3a4679467cd7ce5a2a528501c2cc3a8405c491f5a73a68c982f5ca9420325880f79d5d5a94a54280f5d3960b562b4c8909f3864b15203c760aa00930049a9a9c482b529519d365458301f3d74e18b05ea931d325880f1d82bc024ad7a94a8cf9b2e3407ef9dba72e18af56a531f3c5cb0ec95e01239785238a8525c09314e8344480f9c2c841b024b0123d49a32340ea7462417ce9a2f5cb54a64274e1a325a465c0594)),
   (11,65,(0x55a93a6ca932223f7ae9b355090c9789965494e9baf50952174a070124aad4a7425488b11fb6503d87aa04a35e148fa72a4456ca0e974225d498d868255aa53911e2bf6ca93243ec398a94e84a90fdbb64888c9761cc56a9324c88f11f3b6ca53a64a90e972a3a66253a5475ea531d325d286805d9)),
   (12,15,(0x57ad56a539f3a6499101eba6ed17ae56a13233e70de0a62b539d364b466a12a03e6cb95244606235eb4c66bd2a13e64a9322c3d1024957ad56a539f3a4c866a54274c80f9c3464b95284c960a824c84c8909b3464b95521ab44c8501130e7264a5c893005d8)),
   (22,57,(0xa53e23e74cd2a23e78bace3e44570b151f36743d9f1e2ad547ca1d05694f9d2a2ba6cb562b3ab38e8afdb325c7491d0f67ce8b0da335e9511f3a71871c05d0)),
   (23,70,(0x1d264469313e20926131d325489533224278e911c2a841884fdeb94454c81c05a3)),
   (25,43,(0x2f50249fa93253e7addb2f5ca101361cfc96cb932340640fab2e54282b941d06239b2e4c89380659)),
   (26,62,(0x4afaf568cf95261c27af1d3466b55aa509d3254678e9b345ca1323d2d6)),
   (31,52,(0xad569ca93120bd76e19b262b562a4e992a24280f9e386cb131dd2c8)),
   (33,38,(0x56ab527ce9b2634384f5a2e54a12a1407cf1a1f6352)),
   (34,79,(0x162bd6ab4e94e9b324c68905f3d76e1b2d4e991203c5888f1dc28e)),
   (39,78,(0x1569cc97260b86ccd5284688f9d2d0390)),
   (40,85,(0x92f5c2b4e8ce9a2c9445)),
   (47,80,(0x95261b34678d18229410)),
   (49,84,(0x13e6465c44d8)),
   (54,63,(0x223968b0d9a26740e)),
   (73,76,(0x15e94f9318f9e388410)),
   (77,86,(0x531)),
   (5,36,(0x597)),
   (6,30,(0x517)),
   (13,55,(0x512)),
   (14,64,(0x5770248e)),
   (16,56,(0x519)),
   (17,21,(0x50e)),
   (19,66,(0x50e)),
   (24,82,(0x513)),
   (27,53,(0x50e)),
   (28,32,(0x50e)),
   (29,37,(0x48e)),
   (35,46,(0x50e)),
   (41,48,(0x50e)),
   (42,81,(0x48e)),
   (50,68,(0x40e)),
   (58,71,(0x48e)),
   (69,83,(0x50e)),
   (72,87,(0xe)),
   (74,75,(0xe)),
   (4,45,(0x48e)),
   (44,61,(0x30e)),
   (3,60,(0x38e)),
   (59,88,(0xe)),
   (2,89,(0xe))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order179_ok : orderOK 179 90 certs179 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked179 : checkRatiosFast 179 90 tbl179 (collect 90 tbl179 (initUT 90 tbl179) 90) [] certs179 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover179 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 179 90 S :=
  ratio_noCover_fast 179 90 tbl179 certs179 (by decide) rfl (by decide) tbl179_eq order179_ok checked179

def bits181 : Nat :=
  (0x1555555400001555500000000000aa8001550000002aa8000001500 <<< 8000) +
  0x5500000aa00005500000a0150002a000150002a0001405000a800540028001400281400a001400a001400a0050500a00500a00500200500214028040080500a0140200450080402814020100a01008402050201008040a050201100810281020102010205021020408102040814081020440810810204081021020409020420420408408008108110800840840840042042042420421080084200210800840210842108420000084210908421084000000421084210210840421080042108004240421010808400210108085080840404202021010108092121010101010101010101404040480808090101012020801012024048090120200500240480120048090024008248012000900048012400948002490004900009200012002492000004924800001252492400000000000024924800000000000092492492494900000012492400000049200924000492000249000025000920012400240024800481200900480048024012009401004812009024010048022408020080204812048100502040102048102008102408810204081024081020408104081020440810204088102220408810020440801022041102204400801102204400888801100222004400880110444400088880011110002200022222222200000044444000000000888888888888880444444000222220000111022200111008880044400221100880044022011008804488040220100884402011008402010084422110804020120108042210084021008402108402108002108042100848420000421084210004210800000210842108421084212100010842004210840084208400840084008420842084821042084108210020040082080104008210410820841208208208010410410020820010410410410410410410441041020820810410400208104082041020810408204110208102081020810204103040810204081020408102044080810204040810206040c080810102020404080818118101010101010302020203010101018080808080c04042030100808040602010180c060301804020100804020108020180403008060100c0300c0300c0300401004010041006008030060080300600c0180100300600400c0180106006006006006006002003001800c006003001800c0040c003000c003000c003001c00180030006000c001c003018001c000c000e000600070000c00038000e00038000c01c0001c0001c0001c0001e0000380000700001e00003001e000007800001e0000078000001e0000007c000001c0007e00000003e00000003f0000000001fc000000000f0000003fe0000000000003ffc0000000000000000001fc0000000000000000001ffffffffffffffffffffffffff
def tbl181 : Nat := spreadWords 16384 14 bits181
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl181_eq : tbl181 = table 181 91 := by
  decide +kernel

def certs181 : List RatioCert :=
  [(7,26,(0x3f0a47d8af425447ef58ae529909f3c407c0e48b052380a3b64291c048eb32a1385ea94263e5c8ad1208052e63c42a50881ca0291f4a84a8f1a2315eb0f9e2a5099079c95a78a931103ad546284b0e3207162024c3b554b0d2aed4a4c84f9532111f2c5479103ad4270c17213e58a9352240144a20523ab53a52a23b70c57264684f9e3a56079098291cc4b0923930523d885238091d4a8ca84f9c315ea8f9e2c54a1079e40f0a51c40a48c58850711038091e84291d66ad084fdd386ebd72a4278a101f03bf88148e88148eaf44a8d2768ae5a84f9503960523ca8523e185296c57a51a23e6ec57ae5284f962a4e07527c2944b02922c50131a083d2a44682054292054295ec42921096214078e152684120255012a8091d5e1131a07960a51c26e7ca1103d5273e340ea8c4b0d03abd4a7421c276e1bab527ce161cf39c2c14948a148f20149240149426148e425c498168291e048eb55e95184ddb2c4c5d486c04a25c84e9722070123c091cc4f951a070123960528a83d2c3c881cf5db142440e7ac4b0d2c2d2e2a4c8872f588924a12e2a340eb501db15ca4b131c938e86a4b8e2207151c24b684b941522083d5a54681d422c462bd09639c757a54613e7ae172d58a501d2a51e73a05a4)),
   (8,68,(0x1ea34048881c04941c148f024e58af427498eedc315e951a12239e734049e78cd90d03e0852867b53a340e9521994224d530a47012429a748340ea13e332629d292420d240a51a40a534e911a0c07aedb315ead4253e39e73450291cc0291c70291d4684a74d99af4880f8e5a0d01240091e0493a74a8ca9119cb662bd120325083ce68091e048eb14664a7ed58ab4a394834049066148e0247012392852519852424052aa8ca9048899a9829a8e02996048e1c149d6ecc491f20291d5a950911e03c76cd92f54992a14074d99284c90fb9a6812797a51c340e02484a0a47330a55cc7894891038091f466486294d94203928375e6403864a81c048e0247812380950c4e1220440e90c490e220757ab4684a93097a91ca45024148e0247110a47505294891038091c94291d5429395e8a422440faf529517add8b04a9148a805b4)),
   (9,20,(0x14a5c280d97a64a88e975a18191e248e62ac492e048eaf525c072ac91120943f44148fa7365ca8501f2d5690e1624d3d98644491c048e02ad0145a0c068b1310325f8145ea53a52e24180e5c2f5aad3254684e962444754d5120526488527c09472e5498301d376cb962236447b8efe022124c8123a94d971a1c180e5c2e4c88b1171dfa10a49534270681c88293d6a9d29729b33564928b2bc291c80291c048e2e148ea74a0345aad31f385cb122241c77e0618)),
   (10,18,(0x15e8c788f5a1c2e51283a048f9f2e13e5084a1d0a27ce64c54961c740e62149a02475842248fb15e9cf9cfdcb364c509d345c73ce56c4b124f580a47580a57d87084c142a4c170a0758a9463457af1a3354a53223a5cb141e3a668ccc2934a029875aa517ef59b05a9ce9c345ca38e621a7120a0125530525693f4c74d9a2e74467a149f0255d19afdeba5c70e8300590)),
   (11,33,(0x1565c672bd5a43e6cd191ec3949d19fbe7ad97ae3664b0f61ca5596edb2b3e78ca116a2ae589929d2e59081d4643f60b931f3a64b1259c7d6ab3e74d97263407cf5c365eb0f1a898757ad5642a4c64b2106243f5aad31f3c7508500595)),
   (12,15,(0x11dd386aa94274c9512159c8d9ab3a54984e9c3560bd62a4e98c172b23119d2a4386eb15aa5288c9761c957a94a84a84fd3a24270d1269da57ab3a131548ce9c2e4c8b0f02bd594cd7ac549921d3664bb4ee2bd48cfdb3156a511c364d872205cd)),
   (22,74,(0xd95171a69c970c901f3a38e81d3a6243e74b9903acd7ad5192624390831524bf6c9ca9b005a5)),
   (23,63,(0x12611d2e44929509b2d4470b9d092c427098d17320755a319b335c8ce81d5284e971214170cd72b4c8d09e3a6cb932543bb)),
   (25,29,(0x2ad3a33a5c072e1b3568c17ae58a93233c68b9427735a)),
   (38,81,(0x4f68ccf1d2a50e8355ead09f3a6cb9525ebb74d5a3360b95274a88f9e1f8332)),
   (39,65,(0x166a4e8901f3d76e5bb460bd6a94c8d1203c6cc961f835a)),
   (40,86,(0x1528d080f9aaf5ca92a33a70d171f03da)),
   (43,80,(0x55a74673970d9ab466c17a9468909f3c74d1729630e)),
   (47,77,(0xaf4e3c580cd7ad529d1a24274b111f13b1)),
   (48,49,(0x568cdd92f4e951961ca45a)),
   (51,71,(0xa73e24168a931f389410)),
   (52,87,(0x1325ca8af901e2c840f)),
   (54,57,(0x1159ab5444bd)),
   (58,78,(0x1120bc549511d34840e)),
   (64,82,(0x49342497)),
   (66,85,(0x54d)),
   (5,36,(0x599)),
   (6,30,(0x519)),
   (13,14,(0x513)),
   (16,34,(0x519)),
   (17,32,(0x50e)),
   (19,19,(0x50e)),
   (21,69,(0x519)),
   (24,83,(0x50e)),
   (27,67,(0x50e)),
   (28,84,(0x532)),
   (31,35,(0x519)),
   (37,44,(0x50e)),
   (41,53,(0x50e)),
   (42,56,(0x50e)),
   (50,76,(0x38e)),
   (55,79,(0x38e)),
   (62,73,(0x48e)),
   (70,75,(0xe)),
   (72,88,(0xe)),
   (4,45,(0x48e)),
   (46,59,(0x30e)),
   (3,60,(0x38e)),
   (61,89,(0xe)),
   (2,90,(0xe))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order181_ok : orderOK 181 91 certs181 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked181 : checkRatiosFast 181 91 tbl181 (collect 91 tbl181 (initUT 91 tbl181) 91) [] certs181 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover181 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 181 91 S :=
  ratio_noCover_fast 181 91 tbl181 certs181 (by decide) rfl (by decide) tbl181_eq order181_ok checked181

def bits191 : Nat :=
  (0x15555555000002aaaa800000000001550005550000000aaa00000015002a800005500000aa00001501540002a000150000a8000502a0015000280014000a800505400a00140028005000a0050a005002801400a0050028010400a0140280500a014008010a0100a0100a0100a0100a01140a05028040201008040201081408040a040205020102011028102050204080 <<< 8000) +
  0x408100812810204081020408102040811021020408108102040840812042040840840800810810811080084084004204210210212100108400421081084200210084210842108400001084212108421080000008421084210210840021084002108404212021080840021010840420214202101010808404042021012420202020202021210101014040404048480808080901010404808010120240404809014048012024048010024048010480120049002400900240094001240012400124009200090092400004920001248000494920000001249240000002490000000000000492492492494924900000000000002492490009249000004924800000494800092000249000124800090248024800480049000900094012009000900480240120091200802401004812009024014090200802008120481204011004081204090204010204814081020408102040902040811020408810204081022040810408010220408810220408811102204408811022004008010440088011002200440888110111002220004440088880110044444400008888880001110000000001111111111111110002222222222000000111110088880044440002222001110220011000888044402220110880440220110088044022012201008044220100804422010804221108040201088402012010804201080420108042210842000842010840210840212108400108421084000084210000004210842108421084212100010842100210842004210420042104210021002108212084108010021042084108010410820841002084100208412082080104104008208210410010410410410410410410411041041040820820820010410208104102082041020820411040810408204102041020818204081020810204081040811020408102060408102040818102060408081020204080811010102020604040c08081018181810101010101010101010808080c04040602020301018080406020101808040602010804020180c06030080402018040300806010040300806010c0300c0300c01004010040180200c0180200c0100600c010400c0180300200600c0180180180180180180180180100106003001800c00c0060030018006003000c0030018006003030006000c0038006000c00380018001800180038003800301c000600038001c0006000380003800070000e0001c00030070000380001e0000700003c00003c00003c00003800003000f000001e000003c000007c0000007c0000007c00000070000fc00000003f000000007f0000000000fe0000000000f0000001ff80000000000001ffe00000000000000000000ff000000000000000000007fffffffffffffffffffffffffff
def tbl191 : Nat := spreadWords 16384 14 bits191
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl191_eq : tbl191 = table 191 96 := by
  decide +kernel

def certs191 : List RatioCert :=
  [(8,24,(0xa68480d23e9a51247b80a47c3648d1213a48e8494d1213e74a81f6dc353a440fb76aad39f3664b94e1ab462133f5224907e1492a6a4b0d2fac51523492a74a8c27eb559a2a5147216eb3658a529b3a533f5aad0112f2a2d24349f5aa4a8d2f2b1b1247d67ed569c28640f96fdaad58a489d29aaa21247d282806978d4291ea4b092551101247bf6ab111c2a07dbb4d56294a44e94d4488923e9a51247da52248f7ee54a13444c82244291f45aac5488a81f56a51a13664268b54a12ac426a6d520d23c0a2a9510923eaaa1247d55474691f769901a4edd6c248fa69449294da89312b55a72dc2c4a9109ad4dfa51a47dab14a53f6884da103ea4a7ed0891e7cd941a47bf3a248fa93e6cc94fdeb668a511f3c6dc84d342a895df892896ab12622c5424c2aa148f98b148d23d2941262ad4a248f7eb049854a8ca7cd16ac54a5296283da872b0b09245fa012484a2c249080884940c8b092428911248538501aac4454e8b909fb568c96253a53270a4a519efdf232a08ca8424909614906c8049212c2a233429212c29212e035569ca8212dc894e6aa41247c46a248fa4ccb0d2ea514124fda58809112722401247ca44248f5258492114291ed56092eac55a536541223d09992ce8923cd1612483d0a47db58248fa0150f9b2d40d23edd4223494868c491f4548923e8cb6a6889503eddaaf5aad184f9c3658a94a84a8d11a1f33d6aa48491f29fb65844b2a6fd5a44648c81f712a224448f94fc90d23dfb6563490ab3e13f6c88c81f1608923e0921e349eaa68493f01fac56911163a2cdb94fdaac445092136ec51a105b2b488cb1151c7c15824d982dd6232a540f2a14b48254494561f8927290523dfa21250517eac69435a8ca6ab0a81f5a8c58278d190f2dd182fdab458ad11c2a4188200693)),
   (9,85,(0xcc2a1ef02a1eccf0943ed57a136546669cd992eb4b0029001481e243634a0a26c4946d9a8923ed53a341d396acd6a1364588614e2b562448fb2d598d2edf3568cc8970f1b356644b8a2d44924d9a892eebd0992a2c374d9ab3643d8861154111a58a236248f0287b55090891322bc54e3490b76abd39f3a64b931a2c274d5a335eb91214078e9bc19d35664c691f64d8923c0a4e050f646c49254e94a1a47d3a13e64972cd9303e6c9b10c2cd7a10c8920d82a5f402a51254094be828443490af4db2222625fa74683966b50114a5801476f3d1247a80a47bb5a248f0297d10a47ad3c249295264468ad94274c84f9e62105378248f78d4c8d24e9ca1247b20aa5d30a8ed378cc695f4e3251a47c78b11d36669d2a137ee53a0d59b15a45081f4da9b1a483c3624af6acc491ed490924a4c66a348f466c88d266f354e84f122274dfa0e8491f302ab55e8093728d088f8e913207814ee83426348fbd4260d242d57a74684c97263bb72dd99f385c99191d6b80a47b80a8f3a0a47b86224bdb2e049b8e0291e9c2962e131b1a484b70d8692166bd1a1325c97ce1bb56499121364627bc0618)),
   (10,19,(0xb0d44ab7628cf8f0603d76d5a315cb4f15224227b3563234058a92b6a32e1a4858a309eb764c572240788311796111247ac0a47d80a47d058248fa94274788ed72c468501e3a70a9181cc562e3c692358291f5910923e49b125756a3424c782fddb462c17234474b9089cc3b2c40691ed4a8927a82c2a34c368c50952247ddb7423c484edbb568cd6ac548d0a03c70b952242e630f42a2f5deac3644cabb72d56a105fbd76d9a325cb15a34074e1b2c42c630402922cd90923e30523d9233c34b1028cc77ef5bb364b109e364168314160923c0a2b422a33e44a81ec880923ec501247b4403c692b4a84f9311f3d76d5a3262b11a2404627520515b0c8491e8cf0923e48523edd8a54684e86f5a315eb51a24078e9b3260a90b18c1f0a47814d1fab1247a00a48490a47ab407cd9103df9e126dd5a125b3458ad422407d68500648)),
   (11,52,(0x2e59a74a6cb64c56274a84f1d385c9c4f01b8f1247dcb54e8ce9b2e3c486edb3262b55a94a8501d2d63404a8449216a5447af1dab4c84d995a20dda5421bb5ab129e2e59681f56a4d951e13e60b14a13a70d972703dfb9529cb951df182c945f5258491e58292108291f76dd4a74a7ca86f5e3b6ec582e5ab15aa52a129e3a70b962a53a5825c29274a8cd92b0a826e4d8924ce85266a529b1e1b25ab129d522aa93a248f386c491f2949d3660a81f4e94d972a44786dd92d58a931d2f0395028a01442f5da5365ca911dd3970ddb3160b96294e9909f3a70c97203f8572063f)),
   (12,16,(0xa935d2e5aa0e9c2c4d48b40538746c492b6ec56a94a8ce9b0e13668c98ae5ab15284a78e58d7ac3d12495cb15264a9319e365a6168bc0492bb66bd4a53a6cc9311e396ec572b509ce9c275333ac1492b34a8ce990dd315cb5425465dc74878a8925cd95124a57a53a64986f1cb762b12a2385c9c0efaedbaf4a74d93161c282f9e3a72d9a3262b95a53a70d992e5b858e0494b362bd2a3364c5890df3d74e1ab262a13a54688e9c32589ecb4c0a27682924b4e8924aedbb362a4d88d99315aad3a64474b1591e38124ecd7a54674d96f5bb55ab129d384e07580648)),
   (21,91,(0x5dab521415078e9322a443bb72b54a33664a8b09f3c74e5c3462b152950991a03d9290b156a4f992a2427af1d3362b15a94c8d01a3153160287debb72acd992a3c588f9a33589919e3854a13223ee66b76b45728ce962641286172cd5a93a64b8b120b3588cf1d3858a1321430fbf66acd96f98ac4680f9d345c99181c7ddb15eacc951e0b3548d11e2641e79c0648)),
   (22,26,(0x15684d992e4c3649111e2cc418b3626cb84f9e395e9948372e3992e448fab524c484f9e3964c54a84a78e161f138f9b325bc5ca501e32945a0287deb96284f9b324c384e9ab362b95224078e992c42e66006d1)),
   (23,83,(0x9b223be769cf1c26940fbb66745225fdeb55263e78b519728a4459f3653662b95a834940fb56670d23ef5db56674d9929f3150b4df)),
   (25,84,(0x7664b13225fdeb34a74988c509a4a085eb4b0991242b4a66b0d952400ab6065f)),
   (35,60,(0x129f2d3a5ca9233a2c180ad49d385528697ad59ad4274d97162438301f385eb95a94e80e9c3464a9323c31e)),
   (42,50,(0x57accc6954a02abf41d1d1a68da7c74691e05a4)),
   (57,67,(0x9c8880f224b5c6ac4694d76ace91162427cf5bb66acd82e5ab13a4468909f3a70d182bc312)),
   (61,72,(0x2edaad566c78d120be72d9a2d507cd9a2b3392)),
   (71,78,(0x16624282e18af4278e9c2cc417)),
   (87,90,(0x2e51972a43f7cf5e305e9d29e3a70d192b3392)),
   (5,38,(0x17ee407ce9c365cb4f1b34c40f)),
   (6,32,(0x4e74e1bab346497)),
   (7,82,(0x76c56ab4c548f)),
   (13,44,(0x2fd1a12e2bd5e990a03eb410)),
   (15,51,(0x176e56ab3e73a62b55aa3ac40f)),
   (17,45,(0x2ebe74ad4a42a74c2)),
   (18,53,(0x1669d29f3243a628490)),
   (20,86,(0x5c2)),
   (27,92,(0xa511f3768548f)),
   (28,75,(0x654)),
   (29,79,(0x5ac)),
   (30,70,(0x59b)),
   (31,37,(0x510)),
   (33,81,(0x59b)),
   (34,73,(0x5a3)),
   (36,69,(0x591)),
   (39,49,(0x590)),
   (40,43,(0x597)),
   (46,54,(0x591)),
   (55,66,(0x592)),
   (56,58,(0x58f)),
   (59,68,(0x50f)),
   (62,77,(0x510)),
   (74,80,(0x40f)),
   (76,93,(0x410)),
   (88,89,(0xf)),
   (4,48,(0x50f)),
   (14,41,(0xf)),
   (47,65,(0x30f)),
   (3,64,(0x38f)),
   (63,94,(0x10)),
   (2,95,(0xf))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order191_ok : orderOK 191 96 certs191 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked191 : checkRatiosFast 191 96 tbl191 (collect 96 tbl191 (initUT 96 tbl191) 96) [] certs191 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover191 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 191 96 S :=
  ratio_noCover_fast 191 96 tbl191 certs191 (by decide) rfl (by decide) tbl191_eq order191_ok checked191

def bits193 : Nat :=
  (0x155555550000015555400000000000aa80015540000002aa800000054005500000aa000015400002a0150000a8000550000a80005014000a80054000a000540028140028005000a001400a80141400a005002801400a005002140280100200500a0140280104028040280402805008050084020100a05028140201008044020102810081408040a04021020402040a04081408100811020408102050204081020409020408102102 <<< 8000) +
  0x0408102102044204084080081081021021024084004204204200210210211084204210010840042100109084200010842108400021084000000842108421084210842420010842100084210800421021000840421010840421010901080840404202101080840508080808484040404042020248080808080808090901010140404808090100202404048082004809012024048090020050024009002400900240090120920049000480024001240094800049000092400124800048009249000002492400000125249240000000000000492492000000000000049249249249492000000249248000000124802490000249000024900012500012400248004900092001204802480240024012001200940120480240120080240120089024090240900401004010050200810040902048100409022040102040812040810240814408102040810204081020408811020408810204408100204102204408810020440881002220044088011022004408801044400880111002220044008808888001111000222200044400111111111100000002222200000000011111111111111100222222000111111000008884444002220011100088800440880440022011008880440221100804402011008844022012211088440201008040201008422100844201008402010804804210084021008420108042108420008421000421080421210842108000000421084210801084210842108000042108484008420042108010842004208400841084108010801082120841082104208410020040082080104008208410420821048208208200410410410020820010410410410410410410411041040020820810410408208104082041020820410208104410204102041020410204103040810204081020410204081102040c08102040810102040c081010202040c08101020204404040c0808081010103020303030101010101010101010108080c040402020301010180c0402010180c040201018080420100c06010080403018040300802018040100c0201806010c0300401004018060180200c0180200c0180200401803004180300200600c0080180300300300300300300300300100106003001800c006003001800c003000c0060018006001800c0e00180030006000c001800700030003000300038003800301c000700018000e00030001c0001c000380007000070000c01c000070000380001e00007800007800007800003800003000f000001e000001e000003e0000001f0000001f0000001c0003f000000007e00000000fe0000000000fe0000000000f0000001ff80000000000000fff000000000000000000003fc00000000000000000000ffffffffffffffffffffffffffff
def tbl193 : Nat := spreadWords 16384 14 bits193
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl193_eq : tbl193 = table 193 97 := by
  decide +kernel

def certs193 : List RatioCert :=
  [(8,24,(0x587ee4d912a495496e5ab33c6caa103ea1b1247d836248f02885eab529d19d2e34382f5e396aa949e3646674e0510028836582491028f58a3121c282f9e355280e1b2ce427b111b132265dca710691f0dc921a47b328248fb848491f602a236ec54a2fdc376ad14a32c4c93909c78545220544dd921260100aa7dda33a1375880f1d365899222e427b111f932247ddb11089123e215284c89a74170923d005445705446c5397121355cad4252c548b509df8557598543ef436634c4bd5198d23c0a2172a51a10dab44680e9b2c549b909c0a2945dab1a47cc46248fbd6c78d272d9b1247cb0a87d0992e23d6ea91a03658a921ee427364c88d23e1b356348f666c491f49b0923edd778d99ae40741022151aa2cc90d23e32d2434a5b6d951e244479d33a9341247d86a50699739a8923ebb550349d58a118d23e62c1248382424acaea118d2f2e58af462c48709e396ad162b54a54263733a62a1491505449536e1ac3a54919046ba838349136544922fc2922e4292d5e92c446ca99046cd4a74a84c7af16ac568cf1b2c5499191d34656248f3c6ca8d2700a1f5549b1a5c4b527891134962034348f6a151c7ad500d23ec3f6a34cca53e5c57ef5cb5406cd15243dc873528cb4674a99042a351247d49678691e0514a94e8366ab9623427ca8f61e15422248f88b049700514028a56a94a89b26640fa92ddb66ab14a442525c7ef1ab45874da1084d96124fd70a47c67ed4e962a07b534248faed4491e051aa6ac491f6622c345489903e92b1252c62a248f466c49b94dfb66aa51961e84908a78a94225f413a406970fd9931a47d70a8ec1664069210df355c6cb153a07d73624b482e849a55e2ac1a4e537eb55952a078146ed578d160bf7cd19ac5678a9120f33ab762bd182fdb9d3668b12203dc834064d)),
   (9,43,(0xb14e83a529521e263d4960cc2a8e054d0290366a486950e9b223a44a1a74a84278d9ab3607891120d43084a090d2400a32f56a81a47a20aa6375094691f82a5084949111e84b0028ca544248f029c01465ba94874894141cb86eb54a534488901ec430ba84491ebd10923c0a474c80923e9d0991e2324c9509e34487b5131785440e854648054400a217e9be72d9ab466b54a63464839122a3942349c84148f028e130aa181469a8523efdea3426cb9509cb568cd49e364c944f800a1f624c5844ca95ea509e1a47d80a8d580a879e3a44691f213233a448fb14a8426cc49921e94e002ad8147af3d1e348f02895d68248f724078d23eed8a73243970d9a3362bd09e34649101f33c8a4e4491f3198923c0a22e829200528a47049274a7be6ed5a3362b531320c4316c150fb6ecf8d23df3912483e2424a06c74d0d23ec394e348f8ef9cb6529d09d0423b96a348fbd6a5c584e5bb66ad19ad529d31f364a47860618)),
   (10,58,(0x2fddb96ecd8a72e3407cf5c355e951a23a64a8fb1d80143e7cb8d15eb86ec4f952241886149a89242cd2124bab3a248fbf76cd6a72e03f6ed59b15e7ce91203e476088a892411151e348fa53e3407ef5bb668c57ae5a89095223e4760049168148f6a544933761386ad18ae5888a8f5a18014400a2d769c682d57254484c1a4d4a8d23ec1a1247ac0a47814da9cb9519eb4548d1212e5588390158f1a47dc0a8cda96d4691e5c2a2c0516bb6e9ca93162437cf5b3566c97ae568d09e3a5ca911f933e4654491e050f02878143d605256f5db14213e6cbd72b467ce0f7228252c40691e052d02a25da5015a520640fa7425bd5c9501d03eed3972a24070ddab466b96294a8d121407ce972a4706452918923d10523d1052711a21247a20a47d82c24b24614918a5c49656294f96fdc376cd11a23e41a8200618)),
   (11,35,(0x5a70b94a54280d954a5e014baa4d3a348fbf529d2a3365c47cf57ae5aa13214068c9626407dccca8a112480146c0a316ed54a32a24282f9baf5aa54264a80f9b3258990b9a50149ea519d365c382f9b2f5cb54a1407ce44ede8263840899982edcb7525ca930e0ba72e1b2e5aa5426407cf1d345480fd94f0143e9b91249dba12e54382f5d3970dd8ab529d29f2723b184155a02478145c0a2f72dd3a53a6c9870972d4c84f9c26407c8e62dad36349a70b8491f6e9cd972a1c280e5c365cb54a84280f9a2a4ea6800648)),
   (12,16,(0x124edd9b15e7ce992234384f1a2e56a911d325cad4ce40a277ae5bb15e94f9d365478af1c335eb962b549d2a23c70d9a2a4fa5516ec57a5397233a5ec370b14972664935c5c49276ed5794dd7ae58a94a74a6cd1779cc5fad2dfb95e992a33ca44202898144eddaa52e3c486f97ae4c951a23a6cd192e58a93b1a4dcb75aa4e9b325ca88f1db75eb92a43a70d93a989dbb15a94f9d3634368c921e3a69e7280612)),
   (19,61,(0x5db311f273a648f9d1202e2257cb8c5cb102a685db5525c45c94d164a07e0bb3a5c576a92a103e74b8d05db96894d931eb459a921f3662b95a74a8901d3864b1381dc5a5cad5244474d16203d68bd66a4f9d2e2233a4528b40649)),
   (21,46,(0x121aa63a448f9f11db93254b8ad528446ad18233c940f7cb131922705db349c272a5e5da93a24366acf9e4a07d7a94a7ce8d121c27cf1a2b4c8d01d232417)),
   (22,79,(0x5ba92e0b75eb8f9b4a07d4a74274384d96ab3e416839297a1407481937ef5bb566a509d2a13f74e1bb666c982f4e80c95b1a05baf5aa4278e9ba74051682a0648)),
   (25,54,(0x25313a64c13324d57970e12d2a495f94ecc9124619e2a4c89834a13b564ca9240649)),
   (26,52,(0xa217641c1a595d8ad95172a4c5d404c69216ebd39f3a5c88f160be74d9ab05eb95aa50992234484f972bc327)),
   (37,73,(0x84ccd972454bc9b2a133224f4a0aa2e0b75e5478b09d386cd59ae58ad4a4466cb932563e0)),
   (51,53,(0x4e5c2510a8d941d36549658484aa5527ce972a0be78d99af5ca949d310430)),
   (67,72,(0x2f5bb562bd6ab4a64a890e14180f9e3a72e19234470c9521b311)),
   (70,91,(0x2e5ab35ea4f992e34482fdf3c6cd56ab52a13a03e78e9c2fb32e)),
   (84,85,(0xbb6aa4176cd529508d11b30d412)),
   (86,92,(0x5ab35ead49d2e3305088f9726e448)),
   (5,77,(0xbf49f3c76e169e3a94ca)),
   (6,32,(0x13e74b6ed959d388490)),
   (7,55,(0x2d422512)),
   (13,89,(0x2ac572dd92f507490)),
   (15,90,(0x2c5296e8f972874cc)),
   (17,34,(0x5c5)),
   (18,75,(0x27a2283510)),
   (20,29,(0x5c8)),
   (23,42,(0x5e0)),
   (27,50,(0x619)),
   (28,62,(0x619)),
   (30,45,(0x5a6)),
   (31,56,(0x616)),
   (33,76,(0x511)),
   (36,59,(0x592)),
   (38,66,(0x596)),
   (39,94,(0x611)),
   (40,82,(0x597)),
   (41,80,(0x591)),
   (44,57,(0x30f)),
   (47,78,(0x50f)),
   (60,74,(0x50f)),
   (68,88,(0x48f)),
   (71,87,(0xf)),
   (81,81,(0xf)),
   (83,93,(0x48f)),
   (4,48,(0x50f)),
   (14,69,(0x40f)),
   (49,63,(0x30f)),
   (3,64,(0x38f)),
   (65,95,(0x10)),
   (2,96,(0xf))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order193_ok : orderOK 193 97 certs193 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked193 : checkRatiosFast 193 97 tbl193 (collect 97 tbl193 (initUT 97 tbl193) 97) [] certs193 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover193 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 193 97 S :=
  ratio_noCover_fast 193 97 tbl193 certs193 (by decide) rfl (by decide) tbl193_eq order193_ok checked193

def bits197 : Nat :=
  (0x1555555540000055555000000000002aa80015540000002aa8000000550015400002aa000015400002a0150000aa000150000aa00014054002a00054002a000500028140028005000a0015002a00505002801400a005002801400a140080140280500280500a004100a0140201402804028050084028140a010080402814020114080402050201008140a04021020502050204020402040a044081028102040810205020409020408102040810a102040811021020420408408108102102408408408408408408408400442102108008400421021081090840 <<< 8000) +
  0x0421084004210840042100000108421084210842108424210800421084210800021084084202108404210808420010901080842021010808404202142021210101080808404042024848484040404040404040405010101202020240404048480820240480901002024048090140480120240090120048090020900248012004900240090025200490004900049000490004804924000249000012480004949200000012492480000004920000000000000924924924925249248000000000000124924800492480000049248000024948000924000492000249000120490009000920012401240025004800480240124012009004890048120090240120080240140902409024090200802008022008100409020481024081205020408102408102040902040881020408102244081020408104081102040881022040811022204408010220440881102004110220044088011022004408888801110022200440088801104444400088880011110002220002222222222000000444444000000000888888888888888804444440000222222000111102220011110088880044400221100088044402201110088044880440221100880402201100840201008844221108804020120100844201008442010884021080421108402100840210084840210840210840210840010802108421084210000210842121084210840000010842108420842100210842004210801084801080108010841084108410820042084108210420841080120821040082104108200410820820820041041082082084104020820820820820820820820810410410408208208204104110410208204102082041040830408204102081020810408204408304081020810204082040c1810204081020408102040811030204080810206040810103020204040808181010202060460404040404040c0c0808080c040404040602020203030101080c0406020301008080406030180c06030100804020100804201804030180403008040300c0300802008060180601804010c010060180200c010060180300600c0180300600c01002004180300300200600600c00c00c00c00600600600300300300103001800c006003001800c007000c003000c003000c003800c0e000c00180030006000e001c000e0006000700070003000300c00070001c00070001c00078000700007000070000e0000c01e0000780001c0000700001e00000f00000f000007800003000f000000f000000f800000fc0000007c0000003e0000001c0001f800000003f000000007f80000000003fc0000000000f0000000ffc00000000000007ffe000000000000000000003fc000000000000000000007ffffffffffffffffffffffffffff
def tbl197 : Nat := spreadWords 16384 14 bits197
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl197_eq : tbl197 = table 197 99 := by
  decide +kernel

def certs197 : List RatioCert :=
  [(8,74,((0x2bcd6cad39f325dbf4a25117ed0f8d4e5415128ea60ad0c374a0f9144673f74d14113248c17ee9a2f4c94ea580491c15e84d70dda2f5a9d21b61e060a10dba73e6c9114a0855a13e6bf6ed4f21042d507ead39f3a6c925042d5086a13a53e7508a58274c8f0cd933a08d39b0cf902a6c60b5521b4509cda10400c595e84d88e0d99042f223848894f79e1b1a61bd406c89129e2af12502e4c6c692379eba5e6ca92179a2e5670d990400c594540929af5980ed41529ae508efd423384108a94541b1a48437ef4f9124aed67eb94232441086f828407ef5a2f5ca1324467ce1b2a5099099d657ab5284d5e40e8217aa5086d5791208410a9427c37abc89d10aeda50748939421bf5e7ca133a29545e24919ee978d286fd9a94264786e5a2f5ca13223e74e142333acbcdd427446cc8217ad5788e15223684107a9449855223e509501b3a08457ce17aa4a7ca2115ab261248deb54e8cd890dc376a9cf9b69cedaa8ad39c3 <<< 8000) +
  0x648e870062ca94e69f36549cbca84a415278950abbf12a73f727ca942a48437e251e7ed04a3d6aad4a7462c37eed4225a56540a90d4a3323c3786411a93239b2253aa447cd912429c786f15153063bb3e4089211de3b2a44a4a3363ad3654c69afde9222694d466c8112429cd8ea0d9524305db5528cd991e23b70a0f9b22f45dc17aed7a53663a70ad39b61e0014dc0a497aed29f35c2d2484219b31c0d30a73f68b5528446d08befda273e6ca9436a94d8b0dfaf549cf9459d0cc8f0111127a743787cd95361685446f437ced5a94e74da52b2e5786e151f2674108f0db2f5ca531f384d4722bd49f1a515d990d79c2a64115c8c498f65d2f1a704378e17ae4c7ce82172b51990dcb6529caa8e4131f1248518d0ddaf527cf1322a391b9668c33e4cc88d7549f2a44d7c1728c368bd72b4c94f9b2645c8575d3890440a497abd2a135d34509cd9222c3bb02dbdeaf423b43e74d9222a41db53a6c77ed0e9c36942e9a6c4a38fdab45a749923a08daab1dfbc74d15aa509d01b24e394a1363b44e549402add07e2493bd1e0344e9521b249445bd4274d78d5a283e74d9261ca012462407e9d29d364508417aad07edd69522842120152dbd76bd4a3421bf5aacd9222d3d4036c273a446922e9b294e44a84914297b82ddaa33e2ab528c9a8f6304c76d8a91322cdaaa9d2a028644e5a1491a29488d24704c6cbce9504b05cb5462b44e709a4efa83f7694f9c247424c17a2a7465441b561fb8509ce1d17ed55a6a13a33208cf86fd29f3a70e986fd1952244c1b9323af568cd9142095aa8bd4264664525ea909e365489042085a98f9db850991a0386c930f3a0bf76bd4263c70d935214dd5ead4a34070e89d82e5aa6ed7ad56a94264641a778052902485b468869835a64370bd6a82a4128200490b3323c36cb93a33e70a9461cae0b5113233c40e89c0491461492b21490bb6a6bf5ead32338944dc16a23f78d17aa509919c365083d0d139b126dbe704869206c296b0cd8929eeaf2234bdbb68e8d241c29508d11c32205970d16a836645bbae16a836543e0249e0a315eae4e74d9322a3c5baed7ad3c44c8b60490a741a28447cf1d36488acef00a5f6a2b96ab93a34470da8f01a0528c092176e5aa915fbd70d17244674db8d700c2b466b84c48a9bd3541d364490bb72d55a13a6be70b939c365099223135e76d97a8365410b545c2a509d3233649472976e5aa5462386e6d27213e33c6a8ce923a125bab4674d4670e841768365074d99042a4f9d357a34484f24e400a5f4e9509d31a1b284c91159dc8124409220491a745e3b74e1aa94a8d11e3849c64a0491ab35d2e508099d080092169ba61a08012409052f6e5aab4a8375099223446d87a55663c6ea13a54888ea91800c7e0696)),
   (9,22,(0xb76a9cd8f11e203e70d9426d3e29ef1c2f3e54e09aece0d2aa419304489b72e23c76dcf982649284c0526bd76d4978edd386ed901b61e4818c409213a3be7af1d3954a101f3651a7c4e8f895169d19f39caf3e7412bf11da8407ca1d0868c478d0f9c32264e9ae9a283e70e88b7aed4a745f3d76e1b2a509d2a03c6e2625529d19f3a6c476d17a83e6da863524bc74a0a821467aa1a50bb386089124279c30349fbf4a7ce485410bb528bc446081d0667281252ddb96a7374e641a02d8cd4e7ca132a48283e251bc33cc1122485e9e7ce112a54cf9d15b1f30509104a17015564a84c7089253c2a8a0631bd6a2395054e2a8d17a822495a8cd511129af5aab4644472cce25132fce90a0894321ca23044e1bd6aad492bd41d04ad5370dd4a8467410bd76d55a8bd7284445496335f3c74dca19242d54a74683e78e9c376c5187316a6a71a5c5aa73911d284ce8236a7141a50dea8e9ab43644e8216aa4d90f5d345094e9426c398ab4e8d092f5e3a6ea931161c85fa94e8d09b3244478e98142645e86339d361a715a749d21138ae549c7089693a4447c70a97f6a7ce9111eb536841ebd5223a6c98c11422ad49d21c1136ef5aa93dd396c74100318ddb4d93942a5ece76d8a112f99142434997ad84920051a96ed2142250a20a48d09e7c9112a4ce0bd6aad4a53e7447ee5b345e9d324447cf18284c91121a3189ef9a9b227132365081129dcb31289dc90c8a11279c36284889513223e76d591b228422bb569bf7cc8c9042084d76cd911282ad49b324447ad9ab4648ce1b22f311bd4e7b86aa0d92229455bf568c47ee5ab2447ce182848890820c509278891282db82634905e444a3972ddaa7263b95e844c8cf5b912248447cd4891246f5a7234a602a3da74d46925424b72244a1c57addaa5424ba72d59af528cf9d386cd18244485ce61c354e6ca1322741070a0a13205410781545c44c4940a4e142244ce9cd449b65029494deae284c899042a484c88e9b227433a8f1cb54e5089d1828b8609ce18284c8a5260905492f4f364c8824cd7892c2f55a0ddb3568bd11451c90148cd931251272848693d7aad39cf9b355088a1259c9557cd53922a0955a73d7a8366425bf427ce8ad9ab45e5092cf82235507899511f0cf6a88f9424741202d55eb53dab45ea0e914a105f74686920e57a23a4490a33dfb96674d9042105eb94931c36641102485f90edd273644e8997aa4d972233f74ddab052a13a34484e1b998981240092171bb4608d11f3a70d9a59cd5470a139b2a6fd178e9c376ca939b4a295db956a519b2223a6ebd39f284de8c206ca)),
   (10,59,(0x321532b2e162a22483d3258891241c241248dd6e911192a485682e1b112400c6376b421a4c190a8954a72e03940641cbf622b4224c5db55a4b9326416ad0559b22485db562b54a7362c27ae582f5ca52a34280f9e3a6cce0cc705692f5b9622745bbad97232c44c82182b3d6e58a921824365a890113a0e457aa51202c6410bac11202c5490c16eb495854160318bd6cc089124305ea9323374684f9151c8af3e6c8912666c962c16a33e7508737a6c35a8889904705270dd81f322dde3e446921766bd6c88f913a148195a8cd9309cb6607434b566a53870a0b86cb119f3a45c63d6612f587cd913a0c4d82ddb30447ce831766c17e88e990de44382b0b11320f5eb1569cd92dda3044a3989b261366ac11213e6547300656b51a0ab226f60b9664c170d95aa3465672182d59af35cac3a086072b52222464dbb36264580f5a92421960242518b76acc53a48c8256a6b96c44980318cc8c74692166a3d1a48597ab0e972c44e821512111a48cb82dd491348e162434dc8cddb172248597cd98b05874e174a58d39a44692166baf5844a931826c16ed0f913a2daf3a446933829d284e1ba93044828e424c12e4489a9669cd971e13f70ad4a44480f9a2e589112143d660151b844449232579f244490601510990daa94454aebcc110d2429b3447c892176c57a5264417ef5ab05cad1a2427c848c429cd4a88f9555a89112ad5880f5c2d425cb1049edc180f51912a62c14624aab3098292254e0a33088d36ecd5a72e1385c80b9622b3b2bb4e5c18044c82182cd36cc171d228424a9366426a74c8b606988900e9b2e48c8247cb921a6bd9808891124b038547cd97320954a6acf9d365ce88f765c06cb8d9915e5a23e6cb92320960bb5664b56a919e365d672575c2e486ca825362373e6cb96248496b8c16222c5410c162338225541466c6920b119d224490a30518d25e94b82b1196322152a33634072c16213a456721828b65874d17228433028de0bf4a6cc6ed5a2e465c830e5f05f9b05bb65eb91203a70834f0c0cbc06ca)),
   (11,18,(0x28860bd72bd69916243850603a72e1a3262bd72b529d3214074e15e95e814f5caf2a34bdaae9a2122484e68acd112f6a424034bdbd55090225edd8afdca02a9db2362490a505dba627ce1d04291f2a349ea4b8a8d2be0bb1248224224c6647449218a94176e9c2e5a80d162ac43db15dd1a224b200a8fd874c5011256a3a7284892b15d221a4ad774e4692b7abd48d160ba62ad09f3459a850c8d09256b437ee551f320ac4742495741496341555bf72b529b322c48705f3a72c97aa529d09f3a5cadccedf1a12483a3e68694cd02a20402a7d4c2a217add3a53624282fdd3968c97ae4e890a03e78e9c2a4326c57abd28ae561f2084103e704a59158a73e44adbd76c53a501c335c84f9c61cad7622490b8d0e1022585eb962a53a5160344e7ce1620e461a6bd60d2400a7b016263a44a8bce84920b02921622c01a4dba0a4ad7a7161ba5870e97eb13892ed79c3434907ee500d38315ea904e150cabd4a6d151f387419b8fd51f345410a704e0d242dd7a73664572b93a13e70ab5099a052ad7a13e3490bd1109c365cc8215e9cb72e16213a0da13424959a68492d09cb86884a92ef1cb460a93224280f9c2ec41860b110d2418261270ae0a480150edd2423490991449570500924315fb96ead4a5466cb8d1614078c98b0589d121405f06c40694)),
   (12,82,(0x186f092e66191249992a2492bf7acd6911a2bf74bd72d4cd425b331592224a4c4664991251b1912964d866491136ee59b15aacc93221bd5a70c9824f4254e4c495351bb35a9099904ea491254ad4e98e9c2a641332584930cd7aa4c7cc9904d31d12638184898544ea162634bc7498b13224957ab39c912a6a9a129e4e98e8e112f30ddb56673f78e9cb85eb56262e4e08290d3192a44ca7a14a9ab0df9f30541b5c98c952209dead30d992a4ce8297acc57eedb2f4c68c935a20335c74b9128db85585ba53a68b92321cdfa8ecb91249a192e3492b73e74d78edbb466b931f3c74c972a4a475afdbb43e48a9537eedcb4fdf396ea941d3849a77d76d59a8cca93d51baa484494bf7aedcb566a4e90fdbb45e8cf9c3258992a1f09c0a4a384e4c69c058989252f3f2634b3bd5272d265413c2e098d24ed3f74bce9c2674a9970de992270cd5e249896f5b9a2854408a1539b9322af5464c82478c892def34323498684c49475674c7ae4c982a84be90ccc932249376c6899126243a70dc89b955baf26449474cd79622495eb762b54971623466bd724467cf1d364e677606d0)),
   (20,69,(0xcd18924161f12494e951a2427ee9cb76ccd529467cc9789e8262c24a184e56a62a54614c8c496b7ad57a92a1c27ce5bb666c172c4c84f9c3458ad8d4199212563d3e58693310293581b0924998524ad4a8909f3d6ed9a33549909f3858944e600a8091109241211124861bd6abd69d2e5478909fb968cd72a4c9111c2442e6575aad37270a822d19a0386c819042ab970d1715042e3f7ce5995042ad492e5015042d55a63491bd420be6ed9a335298e1a3259c8a154b8926705aa290e1504af537acce17322860bf7ae56a94e8ce95223447ef9eba72e172b488901f384b65560547426c49200510c37e94a890df3c74e5bb64c7cc962513d00295e00a8ac444706920cd120384490c16ead4a5223448701fbe78ddb3466bd6213e70d972c4346ba06cd)),
   (24,41,(0x2ad49f3664382f97ae548cf9d34f3e1bd76dd7ad527c688e1a325eb55284c88f9c364ac6617ee58a9464c17eedc3768cd6ac548d11f364aa6a15198924ecd8ad529cc97263c688fde3766bd426467cd9a257353b966a5397261c17edd9ab467cd9a81e75fb956a4c97263b86cd19ae58a919c3668b92a9893e3a2494028adfb33e64b82fdf335eb93233e74d1389c9dfa94664b93121bd78e1bb466bd324467ce95264ae69c06c8)),
   (25,63,(0xb9529c58501a254684f1d3665c72551db568b1525485d28231623d549921e2c45282962ad3a32613e78d182e4a890972303e2c16a64480e9c3568c972136648bcf0ed4a911624360b93223c68c9671c8e1bb629c990cd82e4678e9b2a488c0eb705cab11f3464b95a54484f1d2e5a07600659)),
   (36,93,(0x22324a8889536afdeb75aad3a0fdf365ca92223446072372dc99101d2d5488ca9186fd5992a4c68901f3d70d9930487207237ef5ca74664b90f9d386cd59ab549d21e384ea62206c1)),
   (44,94,(0x2a4e7ceda2e589d297521c3b0a9cdbb0eca932a4c5fb95a3c57880e92d7edb44a8ca99a0659)),
   (47,88,(0x5eb35a1365674e95966b49686ca92131d33464ca958e5c365e4ca9380628)),
   (54,62,(0xc0f5cb54854c9a75eb3d72b8a92a0643)),
   (77,87,(0x1ea212a0dda87c69217eedaad56a53a13e6cb88f5cb86ad182f58a93a5407cc1527c328)),
   (6,33,(0x17ee57ad568ce992e33e7ae5c376cbd72d56a94274c6cd1523c314)),
   (7,28,(0x182e5b9d3664b950a03f7cf1ab466c96274b4390)),
   (16,37,(0x17ee54a7463c68901e3b74e5a2e5aad527468901f3a68b9423c341)),
   (17,58,(0xad4e64b95262407cf5c3466c56a03c58a942753c1)),
   (19,83,(0x60ab467cb8901db86ead19c2ee43a)),
   (21,75,(0x569d1e2b34268b9628a4e2)),
   (23,60,(0xc376bd19729f3b72d53a020d410)),
   (27,73,(0xb766b5380f5ab462c15294ed410)),
   (29,34,(0x598d09f3c76d5a2d4e80b962ae44d)),
   (30,46,(0x5897262345aad51e2aa49b)),
   (31,89,(0x61b)),
   (32,80,(0x613)),
   (35,45,(0x613)),
   (38,57,(0x613)),
   (42,61,(0x597)),
   (43,55,(0x62f)),
   (51,85,(0x642)),
   (52,72,(0x598)),
   (56,95,(0x593)),
   (68,84,(0x512)),
   (70,76,(0x593)),
   (71,86,(0x592)),
   (81,90,(0x490)),
   (4,49,(0x610)),
   (5,79,(0x510)),
   (13,91,(0x593)),
   (15,92,(0x10)),
   (26,53,(0x410)),
   (39,96,(0x510)),
   (40,64,(0x611)),
   (48,78,(0x10)),
   (50,67,(0x311)),
   (14,14,(0x10)),
   (3,66,(0x410)),
   (65,97,(0x10)),
   (2,98,(0x10))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order197_ok : orderOK 197 99 certs197 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked197 : checkRatiosFast 197 99 tbl197 (collect 99 tbl197 (initUT 99 tbl197) 99) [] certs197 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover197 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 197 99 S :=
  ratio_noCover_fast 197 99 tbl197 certs197 (by decide) rfl (by decide) tbl197_eq order197_ok checked197

def bits199 : Nat :=
  (0x55555555000000aaaaa0000000000055500015540000002aa800000055002aa000015400000aa00001500540002a8000540002a8000502a00054002a00054000a00050540028005000a0014002a00502801400a005002801400a0050500a01400a014008014028010a01002014028040280500a0114020100a050080402814020108040a050201008040a05020110081008100810281028102810810204081408102040a04081102040810204284081020408120408408102102042040810811081081081081081081081001200210010810840842042102110842100108420021084004212108421084000000842108421 <<< 8000) +
  0x0010842108421080002108421210108420010842021084002102101080842021010840420212020210108080840424202101420202020202021212101010124040404048080808090901014040080901012024040480901048090120240080120240480140090024009002400900248090490004800248012400124009480004920009240002490000900124920000009249000002494924920000000000000249249000000000000024924924924949200000024924900000002490049200004920000492400049480049000920012400049000902401240124012001200120094012009024012009004802401120480200802409024090040140802048100409020081204811024081024081024081020081448102040810204081020408110204408102044081020440810408810220440811020040881110220040088110220440880104400880110022004440888110111002222004444008880011004444440000888888000111100000000011111111111111110002222222222000000111111008888000444400222220011102220111008880044002220110880440220110088044022011220100884402011008044220108040201088442211080402012010884021008442010804201084201084021008420108402121080421084001084210004210000008421084210842108421210840004210842108000842104210021084108420042100212004208400841084108010821040082104208410821042080120821041002080104108208410410410410020820820841041004104104104104104104104102082081041041020820810411040820810408208104082041820410204102041020810208110204182040810204082040818102040810204081810204081103020404081010206040808181010302020604040808081011818181010101010101010101808080c040404060202030101080c040203010080c0402030180c060301804020100804020108060100c020180403008060180601806018060100401004010c01806008030040180200c0180300600c01803006004008010600400c00c00c01801801801801800c00c00600600300300103001800c006001800c0060038006001c003000c003000c0030380030006000e000c00180038001c000c000e00070003000300c00038000e00038000e0003c00038000380003800038000300780001e0000380000e00003c00001e00000f000007800003000f000000f80000078000007e0000001f0000000f8000000700007e000000007e00000000ff00000000003fc0000000000f0000000ffc00000000000003fff000000000000000000000ff000000000000000000000fffffffffffffffffffffffffffff
def tbl199 : Nat := spreadWords 16384 14 bits199
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl199_eq : tbl199 = table 199 100 := by
  decide +kernel

def certs199 : List RatioCert :=
  [(8,25,((0x57a3053952a4ace3a251bb2b130d51c0b2364989446cb7543511b566c4f9ca0f914254d9af3a42e50809a1492d4f9d35eab4a80b1551db5a9cf52962a084e587c695cf02a6d3a4355a44b6b319a282c4c89d112ecf9aed5162274367ad16282c54b6b75e7ce8cf52a13e58a9322d424b5461a53a54144c5849475e1bb5898a82345ca11a48d9a64c69236ed59ab4d6143a11d9a30e0be74b14213e588b0edad59a7421b86eb129f2c4d8784e8b131a925d9b2222c564c8a10f6ccd76e559528eeb92c4c897f6643a5aad315228450b5669ad567481d042fdeb565bb55aad08a7666ab444ca9557acce86b4b13228411b2b158d4f2cb45eac9952a80 <<< 8000) +
  0xd6d7ab344e44943a404aa55a6bb70d16a72684109b1623f70dda13229435ad11c37265490a93e73d6eace962a4d484d35593224490c17a2b7689cb154208d19111dba70dda2b26a410bd5e7343a5499d252cd17ae1a2b4e94e1b2645896d0d29d2c44c79c9511d22553826251076151436584a204c2a4b6d3253644904c584a2321c2d3e58a97c0624ae744921161bd5844908c88e902248597ae4b11241c2c1297222c2511bc88e90226801496f264434912c1553bf5e443769911d224149917aed69b2234588b4b1526c390bd5511b2c54a678dda9b2c5490af5aa162054a3af5aa3d2c54bab51a13d708899d042f4586f9eb72c55082311dba58aca9697ab547ae11162a8410b76ab487ae129b2c55496cac292135a294658a9911e6b4588489398684e9ad0b19042785246cd076d162b549912036589b4f62710128a160aa3cd7288d96266490c3355a12c54c8214a74d42589903a1c932024c3bb6a6b7565899d046cd1a13e6ad588909f3c589b4f680d915a6c17af1d385e9d29559c8417ae9c344e991154a124e88e9c91285a2b4a74d95264508200514b15aad29eace9d1717a73654894359ebc74a8a920e95951a4a4d8b04695d82cd69f05d2b26842d9d05caf365489d0b6f3d4e34a4c15eb4f9d19eba70d17ae4c548bd1227ce8505c253e74aa4e42cc17ce1a2832084e74e4e962a0859a8e5c25266410c345cb558acc820d4b151a48592c4c69214ca892aa0a12c34ba9f3a2ba4c88f9e2a5147a13a14174e5bb55ea91a13e78b13230311bb3e1bd6858c8200648af5a7b85ab0a9d041d345ab1595242b559d116963208343658991242bd6843490bb5eac376b4c9b8dcb09496abb68b562742741070b498d2e6dd9acedd133208375ab09912527bd5ab089200648ad1131d22484d7a88b132064108adda264480e96209410b755ba9205490b3356293e74d96209435aa5880d242cd69ab901d2c4108216633d3a44a92359d382c449c88584a8f82944584490c3357ac3a54908d05c2f5a88e96422c4f8b11baf3a58a1320a4949e74a8d29eb427658893f7ab09272b4d84f5d284c59082159c1f2c44d3ace04ac17aacd88e9aac5070b1359c86150249084edbaf5094b1d042acf82eda103214deb07cb1131debb3a588926049cbb527c170bd6274a74b2cf627bb5674898c061184a8e8d51b015125f812be0b84e74b15072cd686e152236590829120bb70b151905213854a4e962a741cad0a0b83a5414028fd69f05db85854e88d3a2415274d963a0ad4a73a24270b0e82b5a9509f0deb84274b28e52cd470bd6272c7439bd6561d3654149ee16ab3a54dd024e380a50d9a109c1d2a10deaf3e74476e16264274ab0f7aedcb35a84f9d360bd76e9c263a58ac4c500c200692)),
   (9,22,(0x16e7468ab949a2684638c8ca11224f5ba938a1129daae2640893d6dbb568cd7a926844bbd76dce8aa532548849ace400d646c2a20442a20a130947aac06ed491132485da2dce9424649e72944a3572a3a6aa0d94228532b72a43b5eb949d046dba28349128151ebb44492751fb75094f943a155e9501bb34c60e823217a81a554e72249a02d95e9115cb85c8cda10eaf5b3434cfc4cd70d24715da938d9527afdebab8d95349a05246f5ba8f5a9d2649089b7adc56ab8f1d364d2894e52233644cb03195f94dcd9124305b5034905068c0d242fdb406c815242a4c6ed50103249dba91dab45e9901d4a085b7498e912e2a4a8ae5b264a6d08200632b6b9490228fa50a8f5bab3d711242ed69eed49b3251dbad467c57cdd49d20a410c36e4335eb9325366148a33e43d76bca979767b94a6c89926adcf9b222c076e59af524189658a9483a4ca9c74a39d2844906868c14227062bf48d912431566898e9531a7488ebd01324410820dd3243a50a9c14a6c86ca541d2645289606b2c4dda8d52ea2822349ea93e42a225411c551bb53a50c84b19a911a4f5490ed191356acf90ed4a8367453c57add48ad4a1d07b161bd5aad4a33e4c88cf1db76cd5a294474e14b158629a98991273161bd76b55a9467cd952634578ddb3160bcf942644864c431548c349ebeddaae5498d904208629cd571c2644821042537404c89977e309441a2e4c6089240511a93a5466ed179d06ab262634cb6a153f033181772dc87e34d0b680f9b2248336080f932a6e5b5e80891241fb64c60892375820364490bb1dfb5685490c01527b72532022924980fdeb968bd01b3045698b86539506ca921527a13044a93d7adb93a6c9192da94666a101c247410728cd9222485ead297292a481d2425275c6090d2440a317a9c972a501d244528531921d2844c0bd15cb75291120365092d2c688547efb14e50915048092549eb36274d990fa7c8727cd950fb15599222b55c9d21d51dc550a9bc56a9d19d3650e88d3a6376ab8d933a23d4a315728466ce825366316094a133a0962ab466b33a6ce8713e6456c74a190780c30e14921a63dd70789112cef5d8d15eb9529d09d3645872114f89246f5da2ed99d32583b427469237ada03a44905c1511bb6eb548cf1cb45ca4e9261c8529e8469200490b95aa4f9ae0e9d151d05240e05268f8526edd48f19bb466bd5233c74934eaaf5dad467c070ddaae5078d13244608260699)),
   (10,20,(0x1869c882449190444a21826b8444490a72209622483f0a8d5570dcc912a4861bd72b4d910a0bf74e1bb66ad131f3464b91a9efac4c84698786b4d911d6a6488410bb6090d2430b94234905c884961766a6244498b55a74d9105f3a72dd7264a89096244246497ef5db962b4e84fdf3a72dda2e5a992a4427ce972444868d7edd6443490941540aed090d2411192e34c18c1532c27c90d25c0a815aa4b90dca921529c86e48a9555aa4a9109f2e4484d125a614a2e4469225c2a3cf9d1f1a48970a8f014640a225c2a3d4e2381a48e1705c69394e4c87ccd5244484e925a495ea9324464c88fa116af241248de487c6991366485688f9d3a085e549869217a6892430deb962acd992e2c37ef9d3866ad526427ce9ab160deb762b54992a4c87ce1b3458951213a42674ad57161a665ebab069ad82e96244490a6e8d8d25d6263e34b1ba98b0d30305da6ddb1232085990b96a03048e8213641f1a5361bae9bae545892135f04132349c7e1517ace9bb44a54c074a8c91224f5eb2dda2f4a48e8206c2a38dda0950eac96ed0c95246f5bb35aad39d365c98f0dfb76ad15264a6c954f7624270c8d152cdc3464b089527b0bf74e1a325aa909922b390badd08d2427386490896d3a54474910990c5fa1223491a8b088d30e9c47ce19223208427ee1b912a60818c26a138349042151672e049214d6ab1a48210a88d87270696361cb85484819042f5baf5aad39d365498efdcb86ad172c54951a1407cb92d1a4d34c252bbe9890d242a4e124f5f6c84698551f9b1a48564c24907e6c493b5a5496a94a8b962b55a7222c47ef9c376cd16a64480b1299cb4c7ce5baf5c74e8ae98e971a495f90e069249921d1a4c5d3a24afba74c0d24aecc911a09504ab4e987ce15048e85536abe7434c4b95a0bf7ce1a2f3a93960324816400b2e0590a6dd0922288212c25106a5c4a207488944705cb54e5c380fdf3a72e1bb45c911214074b922243075a06d2)),
   (11,18,(0x4b582495028d3b40406921655a61a484b5e98e91243161bd66bd5a54674d972a1bd76e992e529d3223a68864ca15162a3495028a900a8a900aa03f0a88100a8bd42c406a50f90092562854562ae124ae0ab528cd8af9c2e58a53106a27c52025187aa44a3b482a2182e56a535fbe70d14a1407ca907a0dd17288692ac10a02c4490b2c982c407cb1d042cd7203490c6edd384484c8217acca86edd3864a53224241a850e9c2f58a4a9215d6a920449ab8e9c2d525881d04149f203490aeb080d2600a8166c3e70c172c54a53223a41a883522a24240a921502a21502a2a84809476edcb35e94d8afda3364c582b528909f2e58854f5acbe124a990a8d56427c692afd9991a4acb7e5c692b8f0d8ad4a7bf7cf5dba5ca51213e74d1599e78145b0e0124b014680a5187058a94e94e96fdf3b74e1a335ab149799e1d674886a5f86a4e7a88a986f511b1a4bd38688e91241316128d3f0aa054a4b15a23e74b104a67d934249002ae5ea8f9a11262a172a3490028c01461a054af058a8e1a182a41099e0694)),
   (12,83,(0x3158ad568d09d3603e78d172d58ad5274a8cf9e3a6cc972db292c505318226d620aa48145afddb75eace8af9e3458a531d365ca1391d81b0a493e2e4c696a0519c56ed58ad5674d8af9ebc70d9ab460b562b50992a4386cb9325d2b03a1496685049245029244c2925768c5506cb9909efdebb465478ad16ac4878e9c365cac4e540a473e2c13a449382a098d24eec16e3493c55a8cd99220a52694bb581516b52960d2480a256ed458301f3d58ad529365ca391268cd8ae088247cb0927a00524e2be1249483e5c69298aedcad467ce9921d9f3a60bb90dde1f12490144eda52e34928e1513b75a7c770d17a5485cb1426d4189d14b8d24a7263e608925553241a5c01512edcad427458301f3d78e9cb76abd5aa4e99217284f069206d9)),
   (24,58,(0x5125e604a257ae56ab3e64688f9e3568bd3a54480f9c2743d8c17acd79f3a6c478edcb86ad182d5699223446ac6bf7ae59ad5264788f9e3b70c17ae58992234480b13b98926482492c582f5db35aad49d3234480f9eb768bd72b509901d3868c1325d2bb4a804924802aa00517bf66b55a91a2c180f1b3568950162713bc76d139c304cc8271a23b1a60b32625459f1898d24f0e0b35aacf9b323c68b11db84a78c1691cebb0a490124958545d40524b160bb528cd8f1a2c47ef9e3466b93a5488cf9e3773620289618d11c91252cd69919fbe68b93254880f1c3058a9391e48144aedab35aa529b323c57cf1b3466b13a64a90e9c364f06a406c3)),
   (36,94,(0xa217ebd2a32e5478b11f3b72d9a3362c169e3a5c992b9a1e2c176c4f92f1a2f5aa511e3a6cb9289ed62bb4a23c5680e9b32a41002485fbb1e2396cc169b2ea443b9629519d2e1bf7cf1b3568b96a950992222e54910c1a05fbb5eb54972a3c57cf1d396cd172a529929e3662e69206e3)),
   (38,89,(0x5db1462b362b8e1b2ea463c15aace8af9cab405cb2d18f05db962bd6a33654580e18ab4c8d0a03e74e1b2f7363c3567457ce59ad56a4a2d04715db94a8ce7ad99ae4878d97284a07c77eb519b2e5457ce59a94c78e9c3703b0c37ebd59b3253b72e18ab525dc83006c2)),
   (44,95,(0x186ed7a9018af424d282172bc77ce1a9a2a4d282172dd7a13e34580f9ab15cb119f270390ab15f2f585cc945726454254a9620648)),
   (52,88,(0x590c54673e6888c9213a23b6a4492bb19c99224861a74a7ce90d54a23c616894062c)),
   (60,63,(0x5cfc372dd7ab4684e992e5478d1603e74e5a3360bd725487ce9a31d344)),
   (69,75,(0x5ea0f161c2a4fb6582513bb1182322485594a86a560632)),
   (74,78,(0xa2b1c2a48e82a2f5e3bc5c64a9400659)),
   (6,33,(0x6c2a20ec2a5c0698)),
   (7,57,(0xbf426b05e5513)),
   (13,46,(0x2fd5a54684b8f1a03b6ad109d2af417)),
   (16,87,(0x61bb6a951991e03d78edcb568b93a34480b15296393)),
   (17,82,(0x30d5972a4c480f1a3358a10a03ef429)),
   (19,21,(0x186ad17af1d3666c17ad4c95116270432)),
   (23,26,(0x5aab4e64a7ce952628a4c2)),
   (27,59,(0xc36a9d29705d39389497)),
   (28,64,(0x60b14e1c174b912136a4a0)),
   (29,48,(0x618)),
   (30,73,(0x14e8ba72d19a02484bf)),
   (31,77,(0xbb628cc88e57972c9490)),
   (32,56,(0x6e3)),
   (34,41,(0x638)),
   (35,91,(0x61b)),
   (37,43,(0x597)),
   (42,90,(0x597)),
   (45,84,(0x590)),
   (47,72,(0x612)),
   (54,70,(0x590)),
   (55,76,(0x590)),
   (61,62,(0x592)),
   (81,86,(0x610)),
   (85,96,(0x510)),
   (4,50,(0x610)),
   (5,40,(0x510)),
   (14,71,(0x490)),
   (15,53,(0x310)),
   (39,51,(0x610)),
   (49,65,(0x311)),
   (68,79,(0x510)),
   (80,97,(0x410)),
   (92,93,(0x610)),
   (3,66,(0x410)),
   (67,98,(0x10)),
   (2,99,(0x10))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order199_ok : orderOK 199 100 certs199 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked199 : checkRatiosFast 199 100 tbl199 (collect 100 tbl199 (initUT 100 tbl199) 100) [] certs199 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover199 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 199 100 S :=
  ratio_noCover_fast 199 100 tbl199 certs199 (by decide) rfl (by decide) tbl199_eq order199_ok checked199

def bits211 : Nat :=
  (0x555555554000002aaaaa000000000000555000155500000002aa800000015400aa80000155000002a800001500540000aa0001540002a80001402a00054000a800150002a0005014002a0014002a0015000a00140a005000a005000a005400a00505002805002801402801400a004280500a0140280500a0040080114028040280402804028040280420100805028140a050080402011408040a04020102810081408042040a040804081408100810281102040a0408102040814081020481020408102040810a102040811021020420408408102102042048108108108108108108108100110840842042002100108108408484004210800842100108420421008421084210842000008421084842108421000000108421084210210842021084200108420010848004202108084202108084202142021010808404202101080840480808084040404242020212101424242404040404040404040404901012020202404048080809014048090100202404809012020041202400901200480900240480140092004801200 <<< 8000) +
  0x4900240090024124001240012400124009200094800049200012480004920001240049249000000492480000024949249200000000000000492492400000000000001249249249249492000000049249200000004924012490000249000024920000494800490001240024900092000240900090009000920092009200940120090048024012009004802448020090240120480200902401409020080200812048120481004401020081024081204090204814081020408120408102048102044081020408112204081020408104081102040881020440810220444080102204408010220440881044088110022044088011022004444008801110222004400880110444400888801111000222000440044444400008888888000111100000000004444444444444444400022222222222000000111111022222000111100008888800444222001110088800444022200110220110088044402201100880442211008844022010088040220122110884422010080402010080421108040210080422100844201201080421108402100840210084210840210840210840210800212108400008421084210004210840000010842108421084210842121080108421080108421000108410841084008420042104210021208400841080108210021042084104208410820041082104208012082004104208210410020821041041041040082082082084104100410410410410410410410410408208204104104082082081041104102081041020810410208106081040820408204102041020811020c10204081040810204102060c081020408102040810204081102020408181020404081030206040c08081010202040408081811810101010302020202060404060602020202020203030101010108080c040602030101008080c0602010080c0602010080c06020108040301804020100c0603008060100c03008060100c0200806010c0300c0300c030040100401006008030040180300c0180200c010400c0180300600c0180300200600600400c00c00c0180180180106003003003001801800c00c0060030018006003001800c00600303000c003000c003000c003800e000c00180030006000e001c003018001c001c000c000c000e000e00038000e00070001c0006000300e0001c000380003800070000f0000780001c0000e0000700003003c0000780000700000f00000f000003c000007800001e00000700078000001f0000007c000001f80000003f00000003e0000000700003f000000000fe000000003fc00000000001fe00000000001f00000003ff800000000000000fffc0000000000000000000001ff00000000000000000000007ffffffffffffffffffffffffffffff
def tbl211 : Nat := spreadWords 16384 14 bits211
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl211_eq : tbl211 = table 211 106 := by
  decide +kernel

def certs211 : List RatioCert :=
  [(9,47,((0x32b962888a258e6bc4445114016249cc5322225511401592c369a33444cca2386d59a13dd396cc4ea92fed549d29e396acd8aa529d121407c9452ab35188cd11a3249220aa4cf74b4f1d2a49405aacf1a2a491b0a8a5a788501b346492b565eb56688c9240592d36ed59a3427cd88f9b336275c77e062ac911ca43a4cc947921b96c990923a5ecb7225119d35fa64844c9235eb4a72809992450855089111288e99ce5b1d2a5a018ab2d09ee9c314a889a504abd69f35e315a4c9115234d19cc531e346491af3589a265491a341e3862b1325344d48c9427335a9929e344c9115a0881732d4e74e59b13650991521cd174b529322652ab34e9519b11cb766b092d0eb0e09a488a22802a2386d539b3191e24452823668b2584c8992470d37a849952af05ab1365bd62a0d93244588760511c36accf9af5cb666c52a0364c93ce6f0e0b5669cd88c961b26488b52aa813223511d396c20229669b34623c4e6491c98adcd92e55a0386892d04a0bc506c9152e34ce92a1120325be5c51141b2264910289e2c165e2934649cd34e9517ae5b284480f126208e9a2889915530dbb54a8ce9b1203f7af1cb86ad19b152a1121364c8e4efc0b3f29b9b284513c73529122 <<< 8000) +
  0x88db40446a22e42b3b3e2096700b498598967e73e78e599552c0d54e588970b2e0b73dbb662810922742b236901a264553a8f142022b3e0a2d99284480fa1302dc272cd8a3267491c2c511d265511cb51d0d589c9112d5d19e806a8206bfb34a8c97ab111d2ff24412c95184a11114472524484d913248c466c509a2a48d1889d2912a48bd72cd4a542649192844a714613d6cb142544509925a08d9a3427c46ed99a5446d687f92bd2a3098ac56a1121364da955867ba3c449172484a3ba264274d1420364d28238623a509d29927744d72b12923248e0ad11f273c64a4c16a64272c9422249411a4f5cb43448c95755c894adca74280995249314263511c16ed4e96edd39669509b22d39103aa5898cd8ab504ce9234498949a8cf64a13a23248d1262568c986c3b72d59b2629411a33dcb256549180f1cb56444c9d19273c72d18a94688d2904588558b0d188488a57867b31a88818ff3d7a2f9ebc6acd8ac508501b26f392b34c4a4fa71d9a33a0213c74e1a5a09d164a509a2864a7ab364c472b4c9256a23c4280a9256222848849993833d29311eb96ad19b15a8588959acd16484d133a4e590ae5d37a686a4e702a8605e4cf66c519ef1d336471489566b53a2f9cb62685544415119a152ba50d61322613c0a990144a95088c51213c6ca250ae1856726c41288e1a5364b15864b4c36d4132249e2ad4a6bc76b109426a411b6b13942644c9220511c34e94d7c9d09e364d48816672826451c0334910ad94c529929b2a5ae672506a3b4252d284ca924e8d931a8ebd6cb56284a9111426a441c3625222844c97c051dd13203b68cd6ac509511d364dc75a9cd931a8f66c3426497a649dcd496942644c9239294e92e5b3464b0f9b2845a722f59ad2648a92331ea94a4ca9254a7396cb1425446c9a91600d4135621264511c782d589ae5624386d4852b14221a94d79b0de91246d2c3a7089764c8894b118526adba5ab11a24271087d09d391a88a10a88ba729509e2664a9a73664366b11213a6d48cd92243746ca9232429258e9cc870a0be74e5421344c8b8f840a244c292362bcd98e5b2c4484e1b344da75960293488293511b093a2cd81208d9b14684478cd0a11400e299addab362bd19f2e13d78e1b33426a26254613d58a112138452823928c27ae9cb64245282366c3d6e8909e3a841184f1b28386cc94d6ecd16ca1299246cb958a0d15326d4e7ae5b2c5084ea516e8ce88f5e39427ce91522958a2f1c912a7059a32a0bd72d96213c4568c36eccf9d09b2c50748a909f2618909e3646848a514ad59a309e335ab14250980a34049102b1e5c96ac51a1121417af1bb568c5421386c8d0d968313a3411b21491501491b2c4492366c090472d9a309e3666b51a51940d260715)),
   (10,21,((0x2fd976dd415246f9b12da66b71dd305c4ce9250d71b1a88b9624c6a259b1e1b7464c88 <<< 8000) +
  0x8f1db96ec972c3a70d9a2e4ea8bd76ccc78e5221268412c97e34578e9c9f364c92d04992e509099524ad47486c99530725a70d921b2674bacb5e2b95aa121f364d483192f578b11e37589921f364da9bd6ac4c78e9cb3508128cf6223c76cd41932f05d9cf1c95262d4f8ed0f1531ad599f354152471dbaf3a6c776e59175233e09f11cb466a0ea104c0dbd7ed59a2ed419247358a2f1d334a450931628c576e9bb650789a909ed4f128c598f15e335c44e923923ba66b8a9236c9895740ebd86fba5090a9319af9324454576c9724404cc9c96582c4870a9259305c2245184c4c90d462c519f1e1bd64992a43a5c991726f5ab145d392644e9319afdbb5464ac248498b115dae404cc9236a8cf8ab099931ac4d98cd71c227491cb82c4976e171d262c1312cc01d7a6921288ce7884f9151d41b128ee0b8a12172a88ce9288f914d30d79add712324e3c72950172a49ce82f1d28406491b539e394a74c92206c6af45dba5044c922e94241a88bb72d86ab56e2ba3e4492485c88d52f26074448a96a110946335bb3468457aedcb24a90b91726f334c7ce9131b365b2f131732495984dce9124b0374c4889259a7bb6c70b9924a5c22635273e152774dd09f224cd9a2f1d1a2a7166cb82dd9b1467cc931e13c6ed9626488901f344ae74731617264534bb6e6c988e161d2d24971288e6c37249b2a8d5baf364c12a49e0bf766a13664b48288d9726552dc382e5ba33e6c1649413c2e9b0d4640e8c0511c58704c95222bc76cd91d3669c76b9b0364c94b9928a64878edb952930ce8a952173248cd99160bb72dd4253c6d682382e4c76e571927f04d92c98ac4c94f1b22b4119b31dba5c5cc92382fdc9cc96264a452923826283e5ca962052dc17edd198e9cb25c94639d3488d5480d4766239484caa232961f364ca9a10dcae2644da58984a4f2a0b96eccf993a48e7cd3e0b86ed19b04a09e0aee56213664dac3827ca72cd09f366148510dcb3424c8992d2e59a32a23a72d19a13e6cc9171c8e0af467c958a109b26456823261c272b12a4364d283986fdcaf4643358a109b26c466a3426ca93222c272dd926446c9bceb705db94653c72cd82c42789b527adca72351ac32a13a7278c9c792139364525bb3e0b95c6cc92361c896470458905e25428109c74a6c48274a925364b96cc8899246e5782e5c1d325a4d84e5b1b2664c4c176dd1a109d3964b93254079c72792ed09b31e3a4070d915a08cd8f05cb66474e114aa3e4b34263c669929b4a2fca727469239130952f35c9f39eb93262d17aa06a4141cb74e449178e59912249509ef19263c4ce9cd82839644491c8a129d265493b96e8b34a6899d046dd172c96133264e5c96ed58a3427ce990e0bc72d99b24a8909d364ee7b0072f)),
   (11,96,(0x1a22094440bbd760381a92160aee292c2519d0a0e0d46b45ba74a34470d561f3259898d6dfb15044a923722094451054473d8a5408a2288d961a88d095120a1326491cf9b2e4b1422417884d9662634988e17a13464e93b3e23c6cd0a922d510947683c42351da6ccd0d44622c3668b152774e8cf9ab4688fde385884e1b72634442606a2396ac96eb8c983a48a132446a23628c4384511c772c55a54684b8705e376ac97ae56a9421386cc982d93c6d015156e88f98224acf70b8692b971ddb540a92a882a3aa02a48f1c09719f8575e9416264895246aca7e90c952469cb90fd895256ebc128fbf7cf1bad3a649fd19eedcad4a8cb932223f78d56a88222e6c6bd221326495b6e1818224bd09105e1136add36460892b202a2ba24441a8adb70910a02a4eddb76654480fde3864c17ae4260b41156822129468222515587088d476a4a90d561539edd088f161e3248d8a6746a79990951a88e4b8f86a379b1dba7467cb8705fbd70cd8ac547ce169a22e896fcd914c692d363515d14a7c486fdbb14278c2d0464447e588a23964441a8abd78a06a3f4d7a81a88e888fde2c426cd215162214074892b7294b88fd0963a0ab1422515a52e4c1425495ab11f8d38adb86eb509538f34f7a80892d7aaca7884a93fa28bf784495a52e53e2c549503243f0a8ad0322511b8fd6192248bf62253ec93e13f585491701511cb5e81a224ae6c771e202a4adcaf41e192a57579efdeac406543aee04a23a2a894a560544742c4035119eb04a23542a22d5609446db538351aa50108d45f462b34e9507cf1bb566b1892a0747)),
   (12,88,(0x12d0a01a8e3b0a8a0179cf13128a66c97ab549d11d3358a5421407cf1d3254a13a9cc527e251e9311daf58a5320420ad29511fa02a4ac27498692e582a3b113253244974c1527d17a94b952603b74e19b262bd6284c80d17a1ca3f3a686a26edbaa34589992bb3ce12b24a3a7099146df9a128ed4946899144e52a12a660a33e4bf7ae9bad4a9ee1ad29e373264935e84a8d532b19263513ac950a022984a7e2516ad29d0d4530d6a92e54984dd7a84280e9b34649c5146dac568089292898944e53b5c7c995306d4c94f1093324f49782514544c4a2970f89453466c17ae5bb55264a9309e386ecd8aa52a13254280f9d2e4f869ce999e1a8a3a6280f9a2a4a4b92cc69292500945ae5652508928f1d336044e4b96eb4f97262396680f9e364dc7279b05cad3a54486f1d3962bd09e2704437e1515a51140d2500a28582a717a4c484c4f163a0fdd72bd6212a4a68951129125284e7ea0892986a4a8909f9e386cd292eb2c96680f9332576588fd4202a555db751fa02664ca4c744a29564b14c4ca9278531d26449b7e80d0d2500aaaa101f2644930312dd7ee4c9147d9161293a12625146e644a29a0c8945253212ade6acc8b1125141b2c3513bc6498d4b335c6ec94274c950192c4d8980b02b28f99ac4045147cb0b8d45131712ca6586bce9144d31f12c9e6c37ae5bad529ca84dd62a4c80f9e3a649d117f2bc6235134c4c4a26b14a61a8b5eb55aa5398f1db352992a1407ce992e4e68b40748)),
   (19,100,(0x110ad1b3466c991245e3212488144600557d305451ca84c8cd9525315dab29e344c90d9322b4bf02caa822251102d03950252702ca61ad2a4405ca0fa14add854c08854508854700a52ad5231a8a3f222514cd86e9f225491bb6aa8d24eec480fdd263e6cc1222b492941514d34a6242444c93b85e89451ea4128a4c0ac8bb4825496a904a29a73e6c37ef55a53e5ca8af5db96cbd31f386cd19b9ce01451f854440bcd9f161bb72b55a52e54782f5e3b74d5a2f54a131f3668c9825c34602cc5772251102c948827c6a24602b22ec2b33a70e0bf76bd5a1120b65e992203a6cd189a2e1b0a8a518ee51932a48b10a8a510a8d39482511c344c132254918ce519b2248816534e7c37aa4a72cd924264589957260949d320128ee9cd31d3562b88a1045185450d85453466c586f55a54244780fde3a72d9aaa4c8d01e3a6cc1525b33c4c151194fdc8d4f1e9812949b0aa2cc56649912a63537a254b90e992f2248a63c2511af526417acd9264880c1526d4d44c152b8a984a25213131a4961bf7931124531e1288e8cd87057a32a4447cedd366ac982f5ca13253f63a5028a9b34446a474e889444d13223523901513d39aedcb741eb15ea13254880f1b3464c15264ac7240763)),
   (23,55,(0x3a15e62815116a884a239aedbaf5674688edc3564bd39d2a462830f110945111a128a3c0a88df3a2518cd76ddab119fb66ac57a94e7ce9a2846488cfdc952244915858a8d255f991288e04c2517aac93952248ddb562a4d992e3437ed9ab460bd6274c890a03c68c9523a32d44644b23a335db76acd09f325c88505fbb74e5b3566c97ab50991213fc338221511cf0910d45b462c166c55a1365c27cd9aaf56a111e3a64c15b1f4c37625419b11fb03e50c99c88a09505d854826c47644892392ed8af3633b6aa8e915a6359ae2516b351114224a66c888e942a56d9a8c8e992a4a67cd92edbb35eb549b3213f78cd8284e88f15a9cc014b51054b55271288e64425119088c8d53df85447466c1668322a754564a84a235e80945321d1288ba0a96e464251a541511a13c4ac59b25eb75aa4d84e9ab04e98f9e325c8c9062bbc223511a0f088d44724f78351844159e78d99a0228adfb75ea509f31ebc6ac54274c88f992e46685a0747)),
   (24,44,(0x19911f1a8b5ab225143e1516cd9315db966a4a911613b72d99af5aad4264484f9e3a64a93e1b1e4b4886aad92d365e88c99250e19128f66c982d57a94e6cc890e14178e57a84e992223a72e726642a319b262c166bd6a94e5427ef1db966c17ad56991213c64a68c5c0a2605bac582fd9a7364c478e9cb05ead3a54278eccf6f2507635139a15135e1514c975caa2249bb66a0c9124f364c78acd6a74664a911213c76e57ad56a9422427cf1d324f86c7642b4894b0944db25128be7c582ed9a7161c27eedd3970c172a529d3253b63c39ac84a276990945aed4723493c151d3960a8c9d3a098544f160b351cb65aad5213a6589c6c12894555294835130289daa121fbc76b92a14065692c06b7)),
   (38,50,(0x19b1dda94a4bf74e5c365e80fb90af365c776ddaa53dfb86cd4e997222e5bb72c458505e3866c54a22ee44f028901453466b76213f72d98ad4c88eb515b363b14a23f74e5b315e990192af41302890144b3e6cb8b05aaf4a5ca9309fbc76e9cb860ad4a84c88e97d19b9f0a8a1b0a8a66c78b0e0b7529509f320bf7ce9cb86cd58ab54a531f3c6f662606e9)),
   (63,67,(0x66c7629406a84fa15210854673dfbb5a94f98f5ab35c9d121407cc982a4e87c93e3417ef1a2e5a9d321407cab90ab4e6bb66a4f972613f74cd6274c8501a2b3393c17eeca8f198ac447cd2d25f1c78505fb53e4d093870a8949f305455a95128d1c0a8d64b33e3427ef96223e55692d9b1daab4e7c88b120bf7ae1b315cb13a1407ce1a324f26260712)),
   (74,77,(0x3359a94e7ce992e43e76e19b15eb55a7488d01f3a6b062571ab05a58aabf9b2e0b94e63b487d29bf9b1e0b93a64b93222385ea501f7a2c5c9d2e4bb4c809924a63519d11c325cb521f4a4b68cf96cd7ad4e8cc890dc233e49e8580695)),
   (94,101,(0xbd66b4b76cd1202a9491bd44c95228f63c582f57a3323b966a53a23e55e8b7a715baf467c776b951f3255a8220694)),
   (6,35,(0x1529b14078aa7f9aa315264aa876a9cb66a4f1d248491cd6ea51a13e64b8501f3c76ad4a74114ca)),
   (7,30,(0x30159968a44a2301729224522a8a04bc806b2)),
   (8,79,(0xb2406a4)),
   (17,62,(0x1c2012d2669f1dcb54074e923514a33a44aa23502bba06c8)),
   (18,82,(0xc2b5282024451ccf8f160b35ead4a1325c48301f394280f9a2d5448)),
   (20,95,(0x19f364c586edcaf5a8ce86f5db866c572d4e9911d3868c9729c3d8)),
   (22,48,(0x18f1549d160bd76c97ad58ad09f3668c9725443f)),
   (25,76,(0x18acd7ad3e73e78e5ba52ac49c)),
   (26,73,(0xcf9b1dfbd76bd6a93a5ca7cf5e3668cd5254478d192f9391)),
   (27,86,(0xb35e23970d572d4a74e1a2ad4ab)),
   (31,34,(0xb2a0711)),
   (32,33,(0x33e6c98b0d7a7322be78cd6a94a8d11c2b3468)),
   (36,41,(0x6c7)),
   (37,57,(0x6cd)),
   (40,58,(0x67bd768cb8b0603e68ad11c2ee4c8)),
   (45,75,(0x629)),
   (46,78,(0x61b)),
   (49,56,(0xaf01ead2a551f)),
   (51,91,(0x6bf)),
   (59,93,(0x591)),
   (60,102,(0x6a2)),
   (61,83,(0x691)),
   (64,89,(0x612)),
   (68,90,(0x591)),
   (81,99,(0x611)),
   (87,97,(0x592)),
   (5,42,(0x611)),
   (13,65,(0x625)),
   (16,66,(0x591)),
   (28,98,(0x491)),
   (29,80,(0x411)),
   (39,92,(0x511)),
   (43,54,(0x611)),
   (72,85,(0x591)),
   (84,103,(0x11)),
   (4,53,(0x591)),
   (14,15,(0x591)),
   (52,69,(0x391)),
   (3,70,(0x411)),
   (71,104,(0x11)),
   (2,105,(0x11))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order211_ok : orderOK 211 106 certs211 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked211 : checkRatiosFast 211 106 tbl211 (collect 106 tbl211 (initUT 106 tbl211) 106) [] certs211 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover211 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 211 106 S :=
  ratio_noCover_fast 211 106 tbl211 certs211 (by decide) rfl (by decide) tbl211_eq order211_ok checked211

def bits223 : Nat :=
  (0x5555555550000002aaaaa8000000000000555000155500000000aaa8000000055000aa80000155000000aa8000015005500002a80001540000aa0000500a800154000a800054000a80005014000a00054002a0015000a8005028005000a00140028015002a00505002801400a005002801400a0050a00400a01400a01402801402801040280500a010020140280500a010805008040280402814020140a01140a0502814080402010080402010814080408040a0402050201028110281020502040a040804081008128102040810204081028102040811020408408102040810214204081204084081081020420408408108110810810810810810810810810012002102108108408400420421021108420021084084210010842002121084000210842108420001084210000002108421084210842108421210800421084200108421080042102108084200108404210108420212021010808420210108084042021420212101080808404042020210124202020202020202121210101014040404040484808080809090101040480809010120202404808090140480901202404809012004008010480120240090024048012004809400920049002400920048002400904920009200092000920009200094800049240002490000124800049000249248000002492480000024949249240000000000000012492490000000000000009249249249249492000000009249248000000124900492400009248000024920000494800492001248000 <<< 8000) +
  0x92000248000902480248004800490049000900094012001200900480248024012009120090040120090240120480240140902409024090240100401004011204090200812040102408020481408102408102408102408102008110204081020409120408102040814408102040881020408102204081100204088102204088102204088104008110220440881102204408011100220440088110022044008811044408880111002200444008801101111002222000444400888800110044444440000088888880001111000000000011111111111111111100022222222222200000001111110088888000444440022222000111022200111008888044400222001108800440220111008804440220112201100884402201100804402201080442211008040201108844020122100804021108040201088442010840210084420108042010804221201084021080421008420108402108421080021084201084210004212108421084200000010842108421002108421084210840000210842121002108420042108010842004210420042104210421002100210821208400841082104200420841080104108210400821042080104208412082004104208200410420820841041041041042082082082004104100410410410410410410410410410208208204104104082082081041104102081041020820410208204182041020810408104082041020811020810204102040820408106081830408102040810204081020408110206040810206040810204040818102020404081810202040408181101010302020604040c08080810181818181010101010101010101011808080c040404060202020301018080c04020301018080404020301080402010180c060301808040201804020180c020100c020100c06010c02018060100403008020180601806018020080200c0300c03004010c0180200c0180200c0100600c018030060040080180300600c018010600600c00c00c00801801801801801800c00c00600600600300300103001800c006003001800c006003800600180060018006001800e003038006000c00180030006001c003800180018001800380038003800301c000e000300018000e00070003800070000e0003800070001c00030070000700007000078000380003c0000700001c0000780001e00003003c00001e00000f000007800003c000003c000003c000007c0000070007c0000007c0000007c0000007e00000003f00000001f80000000700001fc000000001fc000000000ff000000000001ff000000000001f00000001ffe0000000000000003fff800000000000000000000001ff000000000000000000000003ffffffffffffffffffffffffffffffff
def tbl223 : Nat := spreadWords 16384 14 bits223
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl223_eq : tbl223 = table 223 112 := by
  decide +kernel

def certs223 : List RatioCert :=
  [(9,99,((0x1a70d9ace5b1b2a8495a8f1495228a3c6c946b2ce94a51aa2d490f96ab5094eabdbf76dcf86d549af52a934f3db7ca88a2951ba52a45a6cf6ea5286f9db96ebd6274a7ce152914929c704a4dbde223e70a927baa44809ca992ae225263513dd9af5b9c88f954274de7c8c6a73be7421a8b6ecf9afdd8ed4e92739a1d1a89ddad5202f4c94e9dbb82b3f04f09455a0549f7eec15aac280d17a54688e9671cb67cd6e74580f9c344074e162a51e929bf4dfab0a0a52a84cd3a54a0d49901d2a3514c2f529d228a3f72252f6ab0a0d452d5588f5115251f9d28353bdd460a83a58c92962bd58d01f35689511d3858a947a495c88a11152a89d5502513dd729be5aa111d24ecb53a352fcf9b0da84dda95426b66b3463bc5064a6d7562437ef541d24f76db43514dd994132289eec2d51932aa34258259303a46fbe946a57bf04e86f9e253c549a90a6ecf86fdebc7274b89cfde0d48ed253c6c99555e34368948a270dfbe1a916cbf71c25266493d4fdf355aa4c929b3553a2fd3a53e78e1526c413d7aafdcb3529488cfde344a8901f386ca13a2095b0ae7dd8a25939a1593cce5aae3a55143a1593cce5a25385568a309fba4a74cab5b928967372512c9eecd86f5dab45b2c467d69adb82c2807c8dd8538d64f7e1b76aad07cb10927bb35b9b0df3a2a8493dd1140d64f76a7af17 <<< 8000) +
  0x9d2a4d092786da83e4596dd9f0dbb455efcd7680d44f75a78a08a27bb5e12a4514ddaa12828554dddb7566c36ed56a9121c180fde3958a94a84074a5d04b35b7ef08a27bb568cd6ecd7a94273c70d54213e562727b82b45bae508900b153a49efd541fa82c6494c10d50d44f46086f1ab454a0f9c520a6ed47c6aadbefdb6a58aa43baabe6ab0aaad15c212a4513cd5672a4a58a9d24f7ddb75673c74a93a32c55888e06ded215b5b75273e6e58c927ba40969775cb75dfbb3289db90d86bafba42e5245e8dcf951622915c9d2119144f7363e3593d966a375c84f934249e1b0fdf292a8ae1b15242e2a89deb121fbe6ed8eb25855a7424513ccf0e0d45363e3a35134274e0d453761b635137288e0d452d3f4e3513b7363c47ee15254249cd46546a5b51c0951755aa9014a5384d099d85f2a1a89efb6f86b4606c8c36c4b27a561e1a89e68a2523b711fb76ab499d24edd112c9ac262593b69cb0d44f3511289c86ca911156b0bc589c8a27bee5ba94682c5689294ba9fac3a4514a945fad2293487ed96272ac95d0ac9e89ab14a03e74e927bb0a51a89ac3a546a2741eb53a45265c944a37752894566c5587ce9551ac557ef4e9544f6db1289c75c946a39568a31a89b95ab0e9159f76dc37ef5bb362ad174a13a546f4deab0ca8d44b7eed186dd48f010927baa407ed4aad772c40384caa5f6ed555c452fb7526c5890e0364275ee6ca931144add012f5db8f01fae406534cf521bb445512a901f93228ad486fde152ab5e9a8786a250c9094977e9b1560223276dbb1522c380f1b34509d11e38549c1252ed75ead01332636abce94a13e74e92d61e89455d27128f669cf5d9124f05f74d13952533cd82748926f4a131a89de4e25529ca098d44f0a8129de6c17edcd4e64c6cd8705fb6a139d33f361c0f48a27bebb7569d2a13e4d2adf9efb6504516bf72c45805512d97e42a509cf1d24940564a8213e351c9b21e223e50ca8985f3c6ca0aa399df094e75e89080f95472a45587c8a25a30daaaf562a5088e9626c46dc37ec487c8909f4249017040a259f0e0af160be7ad9a2a509cf9e2703a702d301649585483461bf66c57911613e56a9427447ca9391c9d8af5a1c27ef9eaa5088f9526e42584f950d6940edda2db61a8b5f7ef46a2baa0c07ef1b19254b0567b0dfb6f9b35427495c3604b2d86c3e6c45157c704a5d6e03f464546bf11b2c22a96ab762bac3a58aa12570db90d96224274966ca13a3448501d3b73c27eb15155b6fd684fd62732a76184f962a2a8a81bbac4e543512c215927e6c4b24a82bcfad60964ac547ea8b15485fac12e2ddae7899144f55938548a24fce89655b3512e0d85425a2d41592aeacf8d44ed5736588a256abd286d97aa3a493f7cb06c7c07a4)),
   (10,67,(0x293112895cae2512da15d6cb9188d44f05782a08a40d531c1a893b502512034cdd82c52233c64e8c98a4c07490d1d24b15d82e48a252a0b93e4512932208d64b55faf3e4c17ce50925aefddb88cd943a4901a66a52950603962a12a338b412af2601c22895d4c25bddb9e6ca8084ca419f364c57eedbaf466c980e5c2a466e2727b735ebb5e7c9830141b5a5064af260c07ee58a524a4a0c959b314670d94424969c905c263650eb33aa9254878aa6772bc07ea521a2684e7bcf1c1e245512c94e4c1285532c57add5a125fb554a4d1426d41372d4f13245512c979a9322d55e6a90d942aa501c67552828c99544898567714172988a25b632a36459c992602a3c4cca4591c896760c072d4f1b3291270ad801c674b85098e955b74d7624c8acee5c28244555aee5528285566d5a2dd79319514269493af25413228964aefd324346512c55d528485512038ceac55eac954a0a2132f2574c35a3d193161af3d8a83494cb68c54932299d78cc54114e58a812c9574e786b6ec55096cebd46ac54a8324d57a8f06aad5d4a81a893152a0d142665cabf7a94e8aa13a442495f926891152b66293054243c4909b75e7498ae98a9505129d131caa4250aa9fab25d78dd8aa3e7929a98aec962a0aa9faafdd3e74aaa8a0a0964b66ac57a9519d24f9d28b519d976b527e48ca3f958a33848aa3d5d209676bcb72e14a848751e241592bf5e94870553ba52a4284c8ce1242496770bd31c2a8f6d4c486b25a6bd09ae151b26492977922c172e18a6488ce293af64982e58aa52a119c26498a658a83c6aa8f9924b235507c8aacd15233e453bcd81d9b229066508cf91448f856df2dc3e6ca15253365a5324c13e690944f4f8975314f54a0893548f931a9781d2a43b529d09d2674926cc548d4874d7488899544b25352688aad9af921a8960a2c491144afd7623512d55cd0d49d3931289e27c890132a8964804c6a25aafd772452a035955a5422c17ac53a64878e9a6a09284c786a258ae3450452a9c844a2589321244512828490d48b15350748a2515b1d2845472415a0cf884b35802a418a9bf1a8962ab4e4418048e925931529c48abc8a02b4b960a81a89457c25a26ca118d4e2abf3e4c8a2593024364caa8f3a69f26454f5088d8d4bee45506c8a3b9a4c17c45128af84b61ab056a1366416cd15284e8d1203f03afcd820b75488f1d2480e97a521f1acedeb6689914cdbb5507c8a55a738944f65ba7488b67742b8ba15283c451bb6684a2705b9f284521c172dd4507cd1d2cf0dd82ed4233474933e6898d4c2e48363514d5529d282f1d1f3694edb70500d4680d2407e3)),
   (11,81,(0x3768886a7f750a034454ac4b11213a552d84b111d22a25a42746a2fa1b8944b1606eb11213a70d2553e3b7646c8a30dd01e1a8b6076c8d1144971a128be2aa80c9146109e36588a8989b201a8c60bee1bae5a9101b4a924740586a37b4e8945b0c7128b4774746a2dbe3894c76e3128b9d2c25168f10e8d4d2bc77480f16324b6dd376e539a992a24280e9b2ce492c27cb0d73edc074b0b1544901612cb202c2598cf084b3d7d6211ac96bd38aedcb75ea4c971a03b74dd9b25cb15a24280f9d2da3eeb54dc26228c69bb4e226346492c15a643345498a670d0d45f4a612896fbe2535af4e3203e5497d3a2b53991a2386e992203e71c94909fba1a95d5a6c86a335cb0965ae9d128bdf74b0b114b613a58352fd92614074e5c345cb159d325893d29108545c0b35a71211a9981678b05458b056ef43138588a2cc0e161aac554225167e84b0d4b7463c576e578d01fb760b509b2cf498d728b0d4816056ca32e12901a0acb302e586a412980945dbae343533dcd84abfb745ebb6a33760b96243a70d967a521d2c259bab35196228dcc0ae7b80ad5a30acb160acce1ab306a2d8a00945f4e37e588a2ce9c9d3258aa2d76b222c45162c161ab4c120d44a9c95e3512c165d0d44a9a63e3512d581796228954a69901157f05948488ad16a9a63e45126ebd30d44b3ddb35203a60bd626487ce99725fa23c2518441592446c4a2501a0944a39e128bd3442512c71c4a256a3a14064a92405eea61598d18b0e0b95ead4a73603b70b56214064bcd136a056480b25b8c896ae385449b8545b1dca688e9525f5cc6e748a2e88b09672e05448e961292e9a6586a5b8ead38edd21d36592a494d09d1a8b63722516b8704a2f14f8945b0253e35317294e8d45929612af63a904d115331e04a708a2d8f0547484e9925b05baf0109d324b63c382ed7ad565c972dd09c3461e9938705e62b962b448492d95e2bf2c5538b908b0d45b05eb30962b446d095b7ab4e84c101946212e2c35124480f9d228c6cc4fd6202aa360b2746a2581d2f58890163a495eaf5a1305e890212cf66bc57ae5aaf5a9ce6ebd121407ce9c3668c16b20d5b74bce9165ce9b12cbd83e25926ebc4b3586dd8ac90b19555d2b2c351284e91962289440acb1f0ac959af117ab4658e925bed59af55db96ebd5a338c412dba2f5bb35ead482edbac568d01f3c76493c0748)),
   (12,93,(0x3d0acf3d2a25ead9af4e7c96a94f9d1df3c6cc16ab54a119f3a6cb95c1de017573d7acc162b3a6909695d5281a8aa80acdedaf56847569ce974a4e6dd181b305e84ea125938565f1e0af4663d6aad19f3ab56302d8e6662531ccc168d4574bd2a3515d4b968d463566c98f05fb552746890deba6cc16a22e568843829191a8beec09c6b3b5938971b1b5603516669cc0d45f7487a35189c159eddb75eacf92d599f3a4478b01fb66acd9305eb53a2407cdece84f9b128c48526c6aa06cb951a8abf2e25158e5c4a2bb34d66cc949925f6ecd7a71e1c16acd7ad4a447890daaa4680f9e3664b95d1f1d32e546a388ca89454c15128aac362518d3356aa4054c92b80b89456cb546355136544a2b526b566b519b2a8527d21595ae744b36742b36842b51a82b35511094540b2baf567c366bd4a74a84e9b2223f7cd98ad58ad1a03e5cae8f41d85457255128a8166a6ac128aebaa746aa2059ac674d8d4598a33a3516d592dd9af5692e5888f9d3655c9b75c2b3399e89655fbd128aa93a6c6a2b82c57a245163a159502caead19f1e0b76acd7a9323c58901eba6ccd6a94688f9d325767c79e44760453b02cae0af15eaa4074e99f35fbd4045625aa942022965444546acd6ab2e1a8aea60a06b359acab1a97eacf82b545c74d984a9f5fa91c6a2a05e580584a2a059cd75d98d45603f2a351502cfcc90546a2b5dfb01a8b60af363c67ef5d2c4aa8e45eb15962a4b568eb06a62059902caad0ae9816f2b4e9af56aa46749502ce6dd39725bb35ea457aedd2f56a919b325e68c60742)),
   (22,71,(0x592d79305fbd5274b7cedcb460b56254674e4d061f856bd01612ce1a0acb0164f5e9cf8b05eb35ead4a53a6cc890603e68b96264a8d01d385b8790c0c8944ab467c351b8c4c4a24b02a25b654686e499933f1e012916ac15c99144b76bd5a3261c176bd4a73e5c686f9d345eb15a64074ce4eeafce2c3513ae944a2ed4b094692a0128b960a8b43422513bf5e4c36ac0b1d52490566d79912cda32425ad9ac4e8d66e2af3a35128c484b2592fd7a73e7468b09fbe76bd51d7a6860822519c0684a4fb643938452d8274b8d44df0573a9c11289be0a89eac17e5c88905cb84c8ce976a5e430ace4c0ad6bb4c8c6a2f053203a58aa380592c274d96228b4176252dd7aafdeb35264b9111fbb74d98264680c97a225130ae6a53a251302c9de622513d4ed71626551302eb0164ec53983513d5a6acc9501fbe76e9cb868c56233a5c9cd19c0b30802b30d42b6c850191a8d0166b261aeec8a47ab4e1c15ead49d3203e76e1a2c3864bc9070b8564c0b9f1589d2c45122415e886c501d22895962686a25798a11a89da3a586a7874b0964b5dfbd5e9ce8b0e14176e5c3056a90a03a5a88300724)),
   (25,107,(0xb2f102b2a05cbd5970e0bd5eb55a33a0bd78edc345c9d2a24074bdce5b6ead1970dfbd72b54a74674d8ce1bb464b95aa52990a02e5b8627b7569d17ebd59d2a14076e5c3766c172a4e992a03f8393b04c4a26b9514264558847098d44e239323513d5a31e0b75ead49b322428301db970d172a4c94e972993dbc0151402d7816c15056f3563c13e74470c572a4474bb52780b300593db5ea539f3a24282edc344c84e992e524862e17097beb8564f4857180b660595d5a74659b3254482edd3970bd726427ce99a217816be51f12ca8165302b324c8a27742b53b7669c17ef55a3120bd4a64a137a6c1f0acb130ac9930ac9b8322593d596fd49f364b970cd39f325c9bd3240b27bdc931a899d0aca160ac9e1c17eace72e1a284c9511d384de930075a)),
   (50,58,(0x98564f1e1b95274880edcb86acd6a94c8d11d386a8865ab0dfb55294982f9c354c88e9a325cac911e5058677ead39b2e1b95aa53a53e74d91120c07ce5c35548909ad1d081653466cb87053a53e6c87cf1db352991a24280e9a2e5707ddb3567cd829d29b223448301db96acd9305eb93a64a8d1213857a626059e78684a26059402cbefdbab3e6cb8f0dfb95eb54a73e74882f9db970a901ac9e45d9e2515cc744a2bab1e1bf529cf9d0603e76e5c334e992a34474d18b9ca68cd82fdca739db86ec1325468909a3256685b727aa1a994f2e2514cc544a29b3569c382bd4a53e74d911a2c48301db86acd527468901a2e57a6ae0751)),
   (61,106,(0x6da4f5daf5c6518dbb3455a53203d74a932d2db6e7cb86ad19ec4ba52534e3ab4e8cc890531c2ab493dbb33d6ab4a8b05e98dad24f6ecd34274c7aedcab4a8ca353bb465c772acc8cedd3138b493d9af4e5bd4a73b60ad3234480c1729146ed34e94c6070ca260766)),
   (6,37,(0x186f406274ab6586b8978f66ad39b2e1bd72d579d1a24180fde395cb54a03e5707256ab55a74a746870602e42c492cd7ef5487018af42b269cd8ef5c890602e5474ab124b561c17a2bc5eb962a4049892807d1)),
   (7,32,(0x1b2bae528cc1944add998d551d347513d992e589ce56a642896fcf9623968b8ea25566315664b9944aacc76e172b507512d96eacc6cacca240725)),
   (8,28,(0x5e5226647cc510d72b1dbb3324478d0603260b189939b14686e932332852a62984ba37ad57407caa240714)),
   (18,62,(0x1970dc8cfdd9a3a9469bd057ae246536d58ac4e4868cabb8a9c7890ddb766b119d34c492d9a70e0a7057274274aad24b565a73a0b95488e9a2ab493dba72bb5eb8cab60749)),
   (19,47,(0xdb5e64b8064ca25aeb097ba53f6aad31549cc9312c944322592dfb766bc37ecd7ab4684f9d325c487012a24354ef)),
   (20,78,(0xc14dd2b4a70ca3daeed79521a9c3a89c04a7c6b36075b)),
   (21,85,(0x2e4425ee8eb84b6e073e)),
   (23,97,(0x17234235d0dbb34dfbd76e5bad56a5297263396ad19ae4a8ce1b33943f)),
   (24,65,(0xe9ab24c74b9945b4dea45c8b6e076e)),
   (29,100,(0xdba3362c382fdbb35e647890ddb466b54a33a68b15279432)),
   (31,36,(0x601593c35e7254064ca260792)),
   (34,59,(0x36d8af5a9d2a342646890e03c74bd1203a70d992b7445)),
   (35,51,(0x376ad35e8d082f5e3b74a539c36f492)),
   (38,88,(0xdbaf365c75e84e8b0dd396ecd29c3714ef)),
   (41,87,(0x1af4e6c376d5680d582e529501a2b0493)),
   (43,83,(0x2f5bad1623a70d511728b56f)),
   (46,63,(0x6dc76ac5684d129928a513)),
   (49,91,(0x1bafd19f325bc68a92a34484e1a2d0494)),
   (53,101,(0x17eb3966c94a5428512)),
   (54,95,(0x1762a6344596)),
   (64,108,(0x1af569b766225368512)),
   (68,82,(0x713)),
   (70,86,(0x6bd)),
   (72,96,(0x728)),
   (77,84,(0x693)),
   (94,102,(0x612)),
   (5,89,(0x693)),
   (13,103,(0x6a5)),
   (17,105,(0x612)),
   (26,60,(0x613)),
   (27,33,(0x612)),
   (30,52,(0x592)),
   (39,40,(0x712)),
   (42,69,(0x592)),
   (44,76,(0x693)),
   (45,109,(0x492)),
   (48,79,(0x512)),
   (57,90,(0x12)),
   (66,98,(0x592)),
   (80,92,(0x12)),
   (4,56,(0x612)),
   (14,16,(0x12)),
   (15,104,(0x312)),
   (55,73,(0x412)),
   (3,74,(0x492)),
   (75,110,(0x13)),
   (2,111,(0x12))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order223_ok : orderOK 223 112 certs223 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked223 : checkRatiosFast 223 112 tbl223 (collect 112 tbl223 (initUT 112 tbl223) 112) [] certs223 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover223 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 223 112 S :=
  ratio_noCover_fast 223 112 tbl223 certs223 (by decide) rfl (by decide) tbl223_eq order223_ok checked223

def bits227 : Nat :=
  (0x1555555554000000aaaaaa00000000000005550000555400000002aaa0000000154002aa00000155000002aa0000015005500002a80001540000aa00001402a000150002a800150000a80005014000a80054002a00050002a00140a00140028005000a0015002a005050028014002801400a00500280142801402801402801402801002801040080500a0140280500a0140200420140201402014020140a0100a01140a050281402010080402010080420502010081408040a040205020110081028102010205020402040a0420408102040a0408102040a040811020408102040850810204081020481020420408108102042040810811081001021021021020420420420481084084084004204200210210211084004210010840842102108008484200210842100108421080004210000000842108421084210842108484210000421084210840001084210210840421080042108084210008480842021080840421010800420214202101080840404202101080840480808084840404042020202121014242424040404040404040404040490101202020240404048080809014048080101202404008090120240412024048012024048010024048014009002400900240090024009202412400920009000480024801240094800249000492000920001240002400492400004924000049240000494920000000049249240000000492400000000000000092492492492494924924000000000000000492492400249248000000924920000002494800012480001248000124900012409200024800490001240024900094002400240024002480248024802409004802401200900480240 <<< 8000) +
  0x1200940100481200902401204802009004481204812048120401004010040140812040102408120401020081204409020408120408100408102408144810204081020408102040810204408110204081022040810204408104080102204088102204088102204440881102204408811020040080104408801100220440088110022044444008880110022200444008801104444000888801111000222200044004444444000088888880000111100000000000444444444444444444000222222222222000000011111102222200011111000088888000444222201110008880044400222001102201100088044402201110088044220110880440220100880440220122010080442211008040221100804201088442010080402110884020120108840210084021108042010804210804201084021080420108402121000421080021084021084201084010842108421084200000210842121084210842000000042108421084108421002108420002108420042120042100210821080108410840084108210021042004208400841082120841082004008210420841082004104008200410420821041082084120820820041041042082082004104004104104104104104104104104110410410410008208208208104104082081041020820410410208204110408204102081040820410208106081020810208102081020810208110204082040810204081060810206040810204081020408181020408110302040c08102020408081020206040408081010302020404080818118101010103020202020206040406060202020202020203030101010108080c04040202030101808080c0602010080c04020301808040602010804020100c06030180c0201008060100c020180402018040300806010c0300802008020180601806010060080200c03004018060080300c0104018030060080100600c0180300600c00c0180100300600400c0180106006006006006006006006004006003003001801800c00600600300103001800c003001800c003001800e0018006001c003000c003000c0030380030006000c00180030007000e000600070007000300030003800301c000700038000c000700018000e0001c0003800070000e0001c0003007000078000380001c0001c0000f00001c0000380000f00001e00003001e00000f000007800003c00000f000000f8000007800000780000070003e0000003e0000001f0000001f800000007e00000001f80000000700001fc0000000007f0000000003fc000000000003fe000000000001f00000000fff0000000000000000fffe000000000000000000000001ff000000000000000000000000fffffffffffffffffffffffffffffffff
def tbl227 : Nat := spreadWords 16384 14 bits227
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl227_eq : tbl227 = table 227 114 := by
  decide +kernel

def certs227 : List RatioCert :=
  [(9,101,((0x5982f56233e6512589ca0d676eb75874b9544eb527a54a1544acd6a338b9547b63f12d1517e4c6b27beb559f05fbe465cb145a96d27625a3a4f4b8d702a21263596b35ea5384fcca2572a528445c3d6a04b26fd00967b83f3a3593a915da92e58ca4c072d030e17284c6b275e1281ac9e0a6506b2cecb931ac9e0465ca1164e9bf78b88b28fdc211aca60a8f9e213a5c9a16b61bb3e3596c5222bb5890a1d44aa2112d2f1cf7ee579115f3d <<< 8000) +
  0x485d6925c24456a9109f2a8512c321f35465cca25724097c6bc584f9c97328960b95eb3b6c9109f2e58a946a96d9a109f352a895f92d46b535eac9847ca1944f753a3221c26a510925bae0964aab55ea101544a13512c96eab2644784e942742496a5b8aed084f9daa505d29254a13b58a8f943a8ee17aed41f2e6514a0fdeab2e54ca41490971af8d6a8c109f2a89407ed8b962a89597eec6b295292e507cb963ab881cb5e9312e7bb6aa86b255684176d4aa2766bd6a8f4aa24f5db51ad8477ad46bbad4b896f384176d53a42a75addedca0d6c161412c9f150506b2b529d06a8ca994a8b1312d2d9282593ded44bbb04b096977e9b325eb96ac109e3858a354b5d9f26359276b120d64a13b2635ab90e0a8d682a3d12c955a73e13d72651270a4b8d64aad484f5c242a75add0fd09f2c55127ea8e8d64b0548435a7dd81d8d6db0562c359d7a15a778ed52322f6e08cfd6142a892c2c25d80313120aca3f462592035743587ca1149b62412c967a6eda9f2a8a71d7a69ac3e654fd79ebd586f4f9d24b5e7b55cf9544b5e7bb5deb03e5109b521da81acf536a2592cf5e9c27890ca51b6989677867bd5e4427cf582e4884a354ba0be547cb154bf3c154588a25b161f1ad3eeceb139144ec56507c8a259df2926454fa8f84b25bb4de8f0e03f7c5929455213b2c45305815a5cf55593228960b51e13f2c651203573d72a0f9144d50570ebd384548a297acd458a8aadfc5e131aac68b8f5db05870e9275d40965f0d37ca0e13329869c2a0e962a89d7a6d54152a8a5372bd4162a89e92c2597d97ecd7a945cac509912d56a4477ad56143289538ed519144a43f12ce5390b11942a8e2328259390fdba3265512911d423425520a87c4b25a2c3f1af86fad446a275918964aa35463512d8fd42322896cd55eb537a8ca212af7e1c17ebd690fd42328b51ed1404b24e4b0964b3a112c967c1486b28fdc8964b3a72c35a3cf444b259ca8964b3a12835c4cf644b259e8be7085019449fa44258a923292960ae267c382fd9ad569417ce1aaf569d21d2c56695fab057aa9519f3a49607ac06a57af5618e88f9d2884924615abc3827b522896d0ac9b54c9501144b0556a748a2582f59af1caaa28c2b57aac8944f05712c968c582bc776e512124afd984fc8a6e059dc381ba3447491d3775e8c1568c882fdbb5509d19f3a4a095551ea3264512a94dfb922896fc17dfa82a896084d541f2a8ee1a4f9cb5506525bf51fb94255127ea110d755fb96aa0f954773c27ee1a9544b560a8f142232a271bf4e9427cd54214a495376d53142a8f60bf05fb5507cb1528a492e39efc282fdebc70a0f9426d444c14a3c58505fbe76a121f6236eec582fd7ad529d282fddba72d54a8488d1213e4ee8ac07db)),
   (10,68,(0x2cd7a6a93933249605488d932aa63a0acd68c54591146a9cd263513d19b260b3529cd972a3c676e5bb66ad18ab52a13a2364f4733220374688f992480b39882b2525a0965118564b5669ad08a3560d897466c246748a280799bf0550d44b0b12635139a944b399afcb82a0f1944ae9412c96cd39ac9b2a8d4d0acdecc7766c92a89eccf3e5c98d0a0c064c52926a8ce08d09c9144a6b9603513b14e6b922b5dfa108a1144b04d649ca154499056e2b4872c93954c2fb960508a27bb668c57a5c684edca728c519c16231222b3e0b336611452fc97cc529550705e84a13154c364990a0d9546ac05743058509ce9544accd60988a29b3362c17ebd5a3426c27add931509d2a3446cc94ba0cdf4225bc2615934e1592504c4b4776cd19ac8aa26d42b57342b25089896cef192836198d00f93228946604c6a273498967098564b046788c99544b7e6c9348a27870362648aa255e689673466c982ed79d3509926b519cd6233d548d09a424a0186b4e3b09d09544b76242488a2566c121ac969cf4d9a82aaeeab2906a35b31c8444512629d1a13c5512d58acd8af365c9911a0bd6a9d19f3a4a4999bb3528d09ab442692927426aa4e50aa61ba6a11ac9ee92a06a27930c676e9a2842512927b9d345050aac1bb4211ac9eacd41a284484e9355e329424513c61593dd8abcd98d14a84c9509f62a6466cd111144db1a12c9373a2592dda191e22893564746a2591d1d1ac9599318f922a89676a259a6a74d8d64b5687c748a8f8ce097900e993c2b792d90964b42948748a76c890969901d12d5290ac9680ade68cf92fb76874ea41a32381a896990d06a24742b27a33e6c98b0dfa92213d6ead4a73a4a29b0c4f896a9ba312890187f466c58233d4e6d092405b6b34e12a3e48ca426c2b7566a498d0a03d6ed15274678e390de9856480c25a02b358dba93848aa24f9ba23c74aa25a29cf9708e923ae5c272486a24e82b5782b464a48aa9e06136c74992228961bca53a32465128c1594508c4bc7a3161a09891944b1604a70d132475128ce541a265513dda7464c15eb4d850603e72c54a84e952233a6cd12c23260a719f39487cf2124aad34e488a255a9c63c48aa24a02b28a0e89776ba84e848a26f9e8973f4e6ab188a255ea27464512d55ea4826551268c04b29bab5378d54a42484efa74a339505512d5a3157acc549d2480dd807e5)),
   (11,62,(0x35635e359246161be01612721612c6165fe38ed569f2643a68b9223447dca3381ca32645129b2210d44b18564920564b156783513481592c582f5cad427478ce5bb1488909f2f149942159adb66125485512c6159226484b258898968b10564a38564b1a112e1edd3931e2bd6a84f97223c282c9097252499d5804b418118965ef8587111212c9715c486b24c82b2e06224e484b25ab160bd72b509cdd29d365c93946704712cd608e2593bf65d0d6489856480b437090964a03a12c9f1dfaf1dfb362b4f971e03a6cb93a4252499c11e0355e4cca59c75c0468099944e01312cd71a1013132a89232425926abc98d64b86dc98f0e0af5684f9b1e0386abd3a648890192f7419c0904b2e6c2c9c482c97b520964ab2412cc62c17ec565c6512bead22022c971d58edd698d972b4e911a1407ce9a2e4a6998059a02cc34262598c1556272289e07225938015a5acd108d47ab40263513e04c4b27c704d68c5319731cb55e88995448b8586f1e074bc91544acba4e3592af197ab4e55129a8c4b25802b2593160b75a6c888e9c3568bd6203c5c9c92ca2a412c9454e259bbe1592dc904b245c90964971312c9629ee099144b6ecd77aece93161c274e1bad56911214074d1325745d8cdd20d72890567971812ce2e48486a25192121a89374674b9145edbb4a908a2519209670f1b2435128c1592c55eb4780f1bb668c172b4e911a24314bc404c4b2590b8971b005648b8564b5e45c608a38d4b932445f0ad0118d45f04768b8c1551305bac3512e3bf76bc582cd8af5a74d911a03c74e5b345c909dd1c70056e70562e3512c0bc4a2582b473e4512acad20d44b12f305c8a375919e1a890177ab3c485c8a88bd2121a89240ace60af5a84784edcb45eb921f3c4de92607e5)),
   (12,19,(0x383f2e35e87eb84a2bb58896596856bf866c972dcf93223bb6ed98b058a4d192e58ad506760569188567611512ca816540b2b242b2bb11098664244235982e1595030a970acad82a25952e1595d9af466c98f15db962bc27cedbb668c56a94684e192f9419db91197228a816692056540b41542b3bb2cd01a8aeccd218a33e70da14a80c6b3c2b40f82b2a062802caefd99f263bb729509d222b4445cb413a8f856b2c0565ac2a12cab30acaec802515b11dfbb385515bb62a4a9301da24064bad466cd812caa40ad50165ec1f12caa30aca8165786ccd93161bb6ecd7a13a4c88f1a2b15cb52234480f9c35b3d48a159602cb816591a234351702cb68cd92ed39d222be78d9a3160ad4a3448501f3c74d972da3b202cac8845c6c30063442159502caaa526c6b35b614058a52213e70d972ac532461595030b232e2595cd931e2c376e5baf4e8d093223bb6ed18ad468909f386cd17e1e801654d8567a285654c05658d856634d6686c8a2af82b35bb4e7c35eb4480f5e3668c572c52a12233e6cbd9111b1612ca8188c0c3c0595ae7c4b416958965715d84d18ae488909c30598a300765)),
   (23,79,(0xcb61d294c7ca9d70c0b2a682b2ac10096b203012cfefc1627467cf58212aa51b032c0165b75db15aacc92f5d3568c16264680f95921bbd0acc960ad0bd0acbebb95a9519d323407ef5c3054992a24268bd11040b2dbaed8af465c47ef5c344c8d01f390499dd72bd58701eba6acd82f58ad5294c7cd192f5424427cb0d69909612d1426625ea6ea5096228b210acc68bd76dd89d2a4c074dd9a13858ac137b0d8af5a2427ef5cb466c14a64a8d01c2e5688beb82b2b24b09668b05660b056634e8ab51ab360bd325467cb157256f10ad5f10aca9b0af7d80a8ad50ad171dfbb4e8bb6ec55a12e34180fdf3a6acd4a3386cb96c9e8016551056580b2b017971a8af0d382ed8af56a4e992622a52990a0305cad10600b2a059932159502d7017480a2cc150945786bcd86ecc7ef9eba6ccd82c54a52a1385e88660712)),
   (25,109,(0x330accf1cf9b2e0bd72c56a12a2c48705eb564a111f3a70b15c9f6130ac9d699098ac444ce926702b31af3e2c35aad49d2e5355eb14223864b139a14c20ac9eed19eed8a93a5478ce5ab058a1323427ce17aa1e0164e13a12c9c232259acb058aa525514cb3e3c68709f3d74e5aa13854a13824c2a0ac9e10ac99c0ac9aa0aca4c4c2593c382ed0992a3bb6ad16264674e16824c2c0aca222c2593ca1594d7a33e6cb7a9d09b1e2417ae192b4688f9629542f0310016534e8cf76e58ad565458705f3a72d56264670cd50e66056a6b056735e8cb8b0e0bd66b478d1613c74c16233e549d5060e856500c500665030a018af35484e5a3032cc70d19f161bf56a509f3a3427af1d396acd3a6468909c3257676207da)),
   (50,59,(0xc33bf461a139f3966bd5aa4665aab5257894557856618a7344c8a27c35e9c17ae5ab35e84f931dfbe72d99af569d3253c70c13d9d6bd7284d11456405656d0564f2e1c1467c88ce5a274a84e1626f4c9b2159302ca8165766bd19f1d47cf5cb362bd0967256efd78b053a13e7427ce1ab460ad3a64684f1c3464b1527a3ace3bf7626a9509a2695133e584b30e16096540b260593e3b3153a109aa72a4d4a93642b2c061f4a1596df87059b1567bd72dd5a74c9511d3858a93a2169d0acb160ad6eb0acd016780b27af0e0b35eaa33a4d2adc0714)),
   (51,89,(0x1c786acd970dd9d19fbd72950992704bcdb9eed8af56a539f220c07ae5aa94a8cc97275451cd5e7bf72e1a2b3864a93624d71dd8705ebb2a44172d52b124f0d5a8f552946650aa39abd4950a0c07ad53234470a137a5b60ab1a0ac54849a14af667cd971e1b1569c17ee5aa3384e0926074d)),
   (103,108,(0xcd6acd472ad41342896eb5667c4509892157f364b3523a74c9511e2a4d89259ae54a505caf5ca13243cc492cd727ba5290d9d54b5679d21198267512cd3d40d65f866a8988b640763)),
   (6,38,(0x353f5c848bad0c2c33621c26ea8a9944f7598f0d4a23a7513bf76cd53c5594607ce0d65b65e86c172140790a280792)),
   (7,65,(0x2dd5786c8bdfa1ab15e98e9b348513e3398b05aa4ca25bac1c1ad8549ef1aad5870ea240717)),
   (8,85,(0x508225aac13de0d6caeab403597d36c4b28073f)),
   (13,35,(0x5e86f901176f7eecb86f5db53e64486fddb970dd8b05ead4a74280f9c37b417)),
   (18,63,(0x57a0f57242aca67cd7a5467ce1a2b4aaa55a519b304e911a144b4e6c78212f5c9d0a24074d)),
   (20,34,(0x3386cd391ea92ae6cc7ae90932af55db8f9eb74684ea240754)),
   (21,54,(0x1493096494a712cf5c3e746b25bf25cb362ad4a54674a7cf5e3b74e5a2f54a5323447cb9427c41b)),
   (22,31,(0xe1bf566bd72cd1951a2c474d593160b15a54678e9c33946e)),
   (24,104,(0x36c53a2f909a2aca70dfab3e0bb72cd8af222417cf5e3b74cd8ab509d21a33a43f)),
   (26,96,(0x1c37eac57aedab35aad3a52e1325ea94a7448501f338413)),
   (28,73,(0xdfbb6debb72b55a5325458909e3a6ead5274a78c9527944d)),
   (29,47,(0xdf86edcaf3254482f5e3a708909d331492)),
   (32,78,(0x67cd82f5db14e64a8b121416ed97a52724e8)),
   (33,55,(0x6dd9a725595121c280e9b355eb95a13d2492)),
   (36,82,(0xbb72b5095121bd68c53a12ed529)),
   (37,92,(0xdf9f3558d1203a6ab13a646d52e)),
   (39,64,(0x36e4c5661c178ad3a43cb520)),
   (41,72,(0x6db74a549786592)),
   (43,95,(0x6a3)),
   (44,98,(0x72a)),
   (48,52,(0x717)),
   (49,88,(0xbd66b44525594)),
   (60,87,(0x6dc)),
   (69,102,(0x698)),
   (83,93,(0x72b)),
   (84,100,(0x612)),
   (97,110,(0x612)),
   (5,91,(0x696)),
   (16,71,(0x692)),
   (17,40,(0x592)),
   (27,42,(0x612)),
   (30,53,(0x592)),
   (45,111,(0x613)),
   (46,74,(0x692)),
   (58,90,(0x612)),
   (61,67,(0x592)),
   (66,86,(0x696)),
   (70,107,(0x592)),
   (80,105,(0x612)),
   (94,99,(0x12)),
   (4,57,(0x612)),
   (14,81,(0x12)),
   (15,106,(0x312)),
   (56,77,(0x412)),
   (3,76,(0x492)),
   (75,112,(0x13)),
   (2,113,(0x12))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order227_ok : orderOK 227 114 certs227 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked227 : checkRatiosFast 227 114 tbl227 (collect 114 tbl227 (initUT 114 tbl227) 114) [] certs227 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover227 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 227 114 S :=
  ratio_noCover_fast 227 114 tbl227 certs227 (by decide) rfl (by decide) tbl227_eq order227_ok checked227

def bits229 : Nat :=
  (0x155555555400000055555500000000000002aa8000555400000000aaa800000005500155000000aa800000554000002a005500002a80001540000aa0000140550002a000150000a8000540002815000280015000a80014000a80050540028005000a00140028005400a05002801400a001400a005002801414028014028014028014008014008500a0140280500a014020040080114020140201402014020140201402100804020140a0502814020100804502010281008040a0402010281008408040814081408100810081028110205020408102810204081008102508102040810204081020408102044084081020420408108102042040902002042042040840840810810811081080084084084004204204204240042102108008420421001084084021084200210842002108420021090842108421000000010842108421001084210842108420000042108424200108420010842001084210108408400210108404210108404210109010808404202101080840420210142020210101090808084040404202484848404040404040404040404050101010120202024240404048080820240400809010120240404809014048090020040090120240480900209002400901200480120048012025000480124009200480024009200480490004900049000492000920009480000924000049200012490000920004924900000049249000000092524924900000000000000009249248000000000000000924924924924949200000000924924800000002492009248000024920000492400001252000248000920002490009240004812401240024800480049000900094012401200900090048004802401224012009024012009004012009005024090040100 <<< 8000) +
  0x40120481204802008902008120401024090200812040140810040812040802040902040902204081204081020408102408102051020408102040810204408102040881102040081022040811020408810408811020040881102004088110222044008811022004008811022004110022004400880110022204440880888011100022200444008888011004444400088888000111110002220002222222222220000000044444400000000000888888888888888888004444444000022222220000111102222001111000888800444400022111008880044002200111008880440880440220110088044022011008844220110880402201008804022012211088442201008040201008040210884020108840201080402110804804201080420108042010804211084210084210084201084001084021210800210842100042108420008420000000842108421084210842108484210000084210842108000842108210840084210021084008421002120042004200420042104210421042084108210420040084108210420048200410821040082104008210420820821041042082004104208200412082082082004104104104008208200104104104104104104104104104410410408208208004104104082081040820810410208204102082041104082041020410208104082041030408104081020810204102040820440810204081020c1020408102040c0810204081010204081020604081101020404081810202040c081010302020404040808181010302020404604040404040404040c0c0808080c04040404060602020202030101010808040402020301018080c0406030100804020301808040203018080420100c060100804020180c060100c02018040300802018040300806010c0300c0300c0300802008020080300401806008030040180600803004100200c0180300600c0180300400c0080180300300600600c0080180106006006006006006006006002003001801800c006003003001800c0040c006001800c0030018006003001c00300060018006001c003000c0030380030006000e000c001800300070003800380018001c000c000c000c070001c000600038000e00030001c0001c0003800070000e0001c00030070000380003c0001c0000e0000780000f00001e0000380000700000c007800003c00000f000007800001e000001f000000f000000780000070003e0000001f0000001f0000000fc00000003f00000000fc00000001c00007f0000000001fc0000000007f8000000000003fe000000000001f00000000fff00000000000000007fff0000000000000000000000007fc000000000000000000000001fffffffffffffffffffffffffffffffff
def tbl229 : Nat := spreadWords 16384 14 bits229
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl229_eq : tbl229 = table 229 115 := by
  decide +kernel

def certs229 : List RatioCert :=
  [(9,51,(0x1a71bf1ac94a0b090185ac14132cc0762628d38ecd8910dfbe76e5c376abd7253e70b14a2576d4c25a13e484b254241f1a89503825b046159ec761d96228a600ac96384edd352a8a63bf4224276e17ae488d6a5d05d89649f856789856480cc5602b2561da11ad31d2a2592a8ed18d64b4d495221bb32d7407e25a77ef920d64b49312d3be4025a1af195292a553dc688a8d451d9512d3e9ab011152a896ed38af59a52234180f9da43e74ac12b9005691f2512c9be54951114c281f12d1685425adc7621ba3e55612c1593c1623407c88cac58ebca5294a996bb43f2c35add38cb0d64f4aa12f52b544c6b27602b29a6c274245d9c751d2a4654ca27a70cf82f9c2e5880e162a51aa5dc578969ce05659a9c12d3c66cb0e114496056c2c1c12c9b50ac9582425a9b0159270704b257ac364470ab88061e82984b3d8dfbe1acf38384c6b2d80f8964b40567b18569b01612e1699f04f962a89407cedb2f4a84eb5d3d18964ac4512c98189af0591ab2812e21f2c25922c1592c7604b28a9016264592a90118d6a776bd3a2c4f8d0e13c74e17ab549501f926e633825a03815a502d02f2625a28415ad86ecf8d454e05649c0569f4e2b566c427ce9bb65e9521c2af4ae4a15927e15927e15927e15923e15926a15ad7e15a9c15c4b25802b52fc2b4fbeedab35ead38b0e03f6abd6253e56298b6240968aa9624359250584b24fdb09679f85676c1c12d05652259eb0d949e22b55640586bdf51c0970f863b15ead37ad97ab52a12a43858a139257714a2593e47c4b278ec3c5874aa27625392a4514de704b27282b3f3c2b78f9d09652c0564ce0564f8d884fdd9544f8e3b966c5190f529c2c558ab8f8e0969f80564b48564a42b38548a278deb66a58a9944acd842488a56f890964b569b2a4e15449b355458a955c34406cac8a248cb151add59a709f292a8f3e2c5491169f8d97c58a9232f9294225a5d18160d4480b24942b24a02bad5d28964b03e1289200add016b704812eae8b15e0bf2a89580af55780fdd952a896dd166c488505fbe70dd7ab4a70b4136f0539ef9e9f247492c6904b4d527bf4c4512b0fd525425512dba703f22895484846b3979baa1a89600aca0171b1e07eed521328a2f0adb58a8fcf9144b054503527d982fd9b15e7c276bd22d04b7edd376c5484fdebb6ec17a44280b14924b69aefde9144af4a4a8c8aa3af5545894aa455ea42244512d6d4a8d44ac2512c96bb07c91144a12312ca230acf6b5894e1144f5deb0fc8a2562bd5a90529944928564f5d8823514df8705fb362bc884ec92d04b4d474d529c287492d36213f7a94cb800797)),
   (10,23,(0x7a804bbdb64c88ec8aa24842b291d2a11ad060ab246b354e38964b43f12cdefd98f058a94e6cb93223bf68a12a33324cdce5498d44b2058c69b4603512cf4c4b4da0e8964981512c9302a2593d39f263af5a9d19f2e44076d14253256499ba73c02a4512d74ddb22289400aca6f0ac93d0ac9150ac93f0ac9e09b055aa4665cdcb5128d66b4e7911deac4a7d0927b64bf4a451cdfa18253255134a544b45a740964f7eed9a7461a91dfb464c15254466099b9c2c6fa693f7a4512d1563bd76551c7a1594d5a3047765557c81592c982b2c3454ca29bb5e9c98f0e0a9363c17cf5e3b6ad141d9a66e9504c6a24c02b406c2b28061260a04b3f2540969f66bcb93058af5a7c168c14a83c66099b9c2b258940964a3c012c9e88e946b24c02c24742c71b34e8cf9b262b1569c98f01db95374e7cafc8a24d82c4f529896e63c03a35a7cb804b24d8e951ad8c058546b27bf3e5c162a53a52e4c780d9ab2467cac93373bd12cd6da625ba7ea04b3301e89649605651fbd12c90164a3bc12c93f7c25bad9a3363c34e3c17aed01462a5bf7a25124a744b2405d17a944a2405939321ea52289527a2512601592a6159dd37e4c88ef5da532514a97a5e896880c25b743d76d0aa279ec534654aa25802b2709daa1acfc1542592b151e8d44ac2412cda42a2592c362b54a7263c17cedb2562a5e52a2592c46c4b24061c0309018cf80586b2856480c280612dba745893223c180fddb154950a03a6cccd32f7edd18551545581512ce68c986a41586533d1931bf6eb141b2a949558159aa4544b3da19284254aa2b863c17e54aa39a20ac424519df8b0a82a55158505fbe76dce95424e64c786a5260acaa12734e4c58683f7ad182c54a12224274ac52930d6a94e0ac329f548225d97ef44b2501fbb5445c8ad504b2406597e1592a8c04b2504a896df0d27e848a25930d5a94e94260a92927b34e4c382c57a94e9477eed92a4274ac931dfaa424c8b3584a8964e0a312c9210ac93d562592d2fd18d649f9912c9c17e2594c2fd5a322cec07ef51212a8961c166c407ef5db868ad5284a911a24280e9b2a4ee83607cc)),
   (11,104,(0x590ac90185ecd888e5c305a9519b34b550030fd54c946b3c482cc76128964ac559b1e0b9629522336b5170319920b0e25482592d98705fb566c559b1e0bb6cc53a44278e1a2e4ac82ea11897c89859400c75c6fdeb362ace9b2e4478909e314e992234264c5905f00564d3a512c9016480c884c2b41aab558f0e13b6cc56a74c951937a4b8166d32412c9274a25ae4c15ad4c1592d9aed478905db84e992a4468503d25c0c6554c0964e585662aa612c9c94a25984a159ce3b355ab15aad1971e13b70c56a74c95223366ac82f602b26061302c96fdd66c4a90e932342496a2f102b2606438298d0d67588564da0564e68564f905677658ad2ddb5509d321304d8a369cc8964d38564d31212c9260ac9260b0c6db362bcd74b93a6488d13145d31212f15526486b5b79db86484aa2581c0966e62612c9262425924c1592e530c932289df911a13b689d31924a53403098184930587c0c240612030c6c9d21db64e48eb2e642b2474c896736e112e7e00ac93b6025c130159258159aaac84b8fb6fd88d05dba68cd6ac4a911203262295ad82b3179da74245126c159298159202db816c786dd982cd8ab223c282f1db54e992a44066887807c5)),
   (12,19,(0x61bb724bf6cb91a170f7ecd5a715db95ead2a12a3bf78d99305c8d01f386cd182e57879fb02b2b8b0ddb55e7c9911e34482fdebc6acd82e568cf9a325cae8eb2b0565786fc986edcaf5aad4a7460b65c8d1203e6e88588c2b38d02b2aecf8967b66ac586d55a7464c77ef5e3668ad1a23e74bd51b0f85657234503515c2159802ee6dd99f161bb6acd7ad4e4c68905e365c8d1203e74d182fa3d982159568159503196fd586ed4a7263c16cc982e4669e9580635681595dba648d45518565674912cfddb76a4c88ebd7232ea52c56159502caf1dbb34e8cd8ae57ab4e9446cc172d56a94a84480e192fa3eb2e159802cf170aca81866b2e12cc71dda65496cc1723447ce992e55e99d202b2b551896540c2a062902caae0acaedcf970dbb15eac482f9bb660b90a02f24e75c8c4b2e882b528c2b2ef9b1b345caa5b1118965f161b5468498ad98ad4688f9c345e09b40666d0604b7a062960159548644b40c02b2f002b53c335393223bc62b91a05a99dd788cf9b345cea800716)),
   (21,109,(0x5fa32a33c70b4fa15777e8b34e7ce8ce19b05eb54a73e74d9a32628892061ae566b4888e192d508d4ac20593e1ab35dad4e7c87ef9c3262c17a83e74d13a22ee9d197263a33a54688ed82d54a4f9d3464a5119e70564f45b9d2999d324d0a8a05924615a602c968cd6654680e1829447ce1a2649e98bab45fbd59c304c9521f32509b92480b240593e5c7865bd66b4f9d2a4c688f5e3860bd5284c94f9d3393b0be98d8d4489856480c540592df11f3862c131b2695500323ef3a25a4341592dfbb568bf6acd6a72a4477ee1ab364c582f4688f9e3a68a6cfb80c31bf464bf2a3447cf59315498d147a70b30acc018600b244c2b240592df92b55a73a02236956e60159202deb00ad34e0ac98164f35a943513cc604bdcfdf241a896bb35a9ce92f9e3864c17a94869e95e0797)),
   (25,55,(0xba991a13a64a9d655c856640b2b502b2bcb5e8cf9b0549d2e5468709f3b74e5c3260bd4a64688d68f9f25da2e5a213e74d255135e8b55a34384f9da74c84f9d724a816540b2bcb5e8cd8f160bf76d58a33e74b8cedc3464bd4a64688f9dd9da016574e8c95274d94cd8af4674d352b75e8bb69f32509d1a13ab516030af2dbab4e8cd82edaa34274c9119cb44c8d1213e76e841c6edab35a6c26a8cf9d5a9f72dfb766ad3a3260bb628ce9b222bf78edcb45e8d09d2e5b67580595db92ccc72e1ab25e9919f3a5dc9a80597dfa33427ce59304e8d09f3c75c9c20714)),
   (69,73,(0x1cb466bf6ec579909f3970bd21a7a5e69cb62a4d910e13e76e5c1b6a496ec37ef5b9490d934ab472df867be5e88d134a8af0cb6ec56911613e529119f3a69e92bbf4e5c98ef547ce94a4344da925a25488b0df3d549919d2c49a925a6dd970d94a6468546a21592d392a487aedc2f4e9519f344dc9c7bed4c971e24370c17a9488cd9a7a495eb6f9ebb748ceb24076d)),
   (102,110,(0x68cd7ec569f35dba62ad19f32e4c58708d0d69ec39643593c576c498cd111d44f96fd9af568c57eed69c8cc987249ead18aed168c119d4ab8e692f9d917b366ad1255a542690a27af4e8c586b2b34652a29bf5eac3824c776d19b2544da9260767)),
   (6,38,(0x1bf15f8cf1b2c56890a94cf42c4235949080d0d7271dfa91daac56850a26b109f1aca515c8c6b2586cd680ed8ab427d2b2407ee)),
   (7,98,(0x517c70d91662cb96c708b977ac1d1adabd6c74e116632deb55939d305d0a25c6cbd7645925ca44b240799)),
   (8,86,(0x4460bcf9164b15f7cc48b27764441ac94a90d971164f7ecd7aafdda0f98a342b5ee)),
   (13,88,(0x18dcac4a58ab5fbf23f1ad4d1a0e529164f7d684948b9bcb2d182fcab979d8ad4a74ab30074c)),
   (18,89,(0xc0c548d64e2b912c951528c6b254a1bb748c91944b464c54579568b6396e8c8b4a0763)),
   (20,103,(0x5994f9da92ac9598ed191164b24a2c35927ced28d64a9b152808b6eec2c25182c24074d)),
   (22,52,(0x3633629519564b65f66b119573160598f2e3c55c8bb4074d)),
   (24,105,(0x1bedc42e45b1c75c4b25bf6ebcb8b0ddb35e94e95120be76e19ae5280f9b3260b9529c471)),
   (26,44,(0x1bb9f85861e2d3a359976acc8d6e80ce20760)),
   (28,90,(0x1e9786fd9af4e4bb66b478afddb76cd17ae58ad3203c6cb9427b43c)),
   (29,79,(0xe1b3361b946345890e13e78d9a315cb55a64484c972d9412)),
   (30,84,(0xdfb34e5c37eed2a32a4c78301e3b74e582d4674b14279412)),
   (31,96,(0x386cd79b263bb72c57ad422417ae9bad4f34b1)),
   (32,93,(0x6fd5a3361bf6e2bb74b94a740e536)),
   (33,111,(0x69c972ad2a13a23c74cd72b4e84e93252492)),
   (34,101,(0x19b25cab09f2e3a85c0)),
   (35,72,(0x1c76522e4624)),
   (36,70,(0x69c376dd8af4274b76c561f34e54f)),
   (37,99,(0x30dfb73a32e5a75a3)),
   (39,47,(0x713)),
   (40,63,(0x721)),
   (42,60,(0x2dd4a3427467ac16ab48b512)),
   (48,62,(0x305fa51a2376abd72128b512)),
   (50,87,(0x69d)),
   (59,66,(0x692)),
   (64,68,(0x69f)),
   (65,74,(0x694)),
   (80,83,(0x692)),
   (85,97,(0x612)),
   (5,46,(0x694)),
   (14,49,(0x612)),
   (15,61,(0x612)),
   (16,43,(0x612)),
   (17,27,(0x592)),
   (41,67,(0x612)),
   (45,56,(0x697)),
   (53,108,(0x693)),
   (54,106,(0x612)),
   (71,100,(0x512)),
   (78,91,(0x613)),
   (81,82,(0x592)),
   (92,112,(0x492)),
   (94,95,(0x712)),
   (4,57,(0x612)),
   (58,75,(0x412)),
   (107,107,(0x12)),
   (3,76,(0x492)),
   (77,113,(0x13)),
   (2,114,(0x12))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order229_ok : orderOK 229 115 certs229 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked229 : checkRatiosFast 229 115 tbl229 (collect 115 tbl229 (initUT 115 tbl229) 115) [] certs229 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover229 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 229 115 S :=
  ratio_noCover_fast 229 115 tbl229 certs229 (by decide) rfl (by decide) tbl229_eq order229_ok checked229

def bits233 : Nat :=
  (0x555555555000000155555400000000000002aa8000555400000000aaa8000000015400155000000aa800000554000002a005500002a800005500002a80000501540002a000150000a80005400028150002a001500028001500028001415000a0014002a00140028005000a050028014002801400a001400a005050020050028050028014028014008500a0140280500a01400801002004100a0100a0100a0100a014020140210080502804020100805028140201140804020102810080402050281008408040804080408040a040a040a0440804081020102040a04081028102502040810204081020408102040811020420408102042040810204204090204204084080081081021020420442042042042042042042042002002400420021001081084084204210211084200210840042108008421001090842000008421084210800042108400000004210842108421084210842421000842108400210842100004210210808421010840021080842001090108004202101080842021010808508084040420210101080808404202404040404042420202020212101014240404040404040404848080808082020240404808090101012020240501202404008010120240480901002090120040090120048090024048014009002400920048012004801200482480024001240092000900049002520009240012480004900009200012002492000024920000049240000494920000000049249240000000092480000000000000002492492492492524924900000000000000002492492000249248000000924920000002494800012490000249000024900002481240004900012400249000920002500090009200920012001200124012048024012009000900480240120094010048024090048120090040120089024090240902401004010040100502008120401024080204810040902204810204810204810 <<< 8000) +
  0x2008102008140810204081020408102408102040881020440810204081020440810204102044081002040881022040811022204008110220440801022044080104408811002204408801002204400888801100220044008801100222044111000222004440008880111100220222220000444440008888800011100004444444444440000000088888800000000000444444444444444444008888888000004444444000022220111100088880044440022220001102200111008880444002200111008844022011000880440220110088044880442201100804402011008044021008040201108844221100804020120100804221008042210080422100842010804201080420108042010884800210804210084201084021080421084210004210840010842100042121084210842000000008421084210801084210842108420000008421084840084210801084200021084008420842084200420042104210021002120840084108010821042004208400820841082104008010420841082004820841040082004100208210410820820820801041041082082080104100020820820820820820820820820810410410410208208208200104104410408208204104082080041040820410208104082041020810408204110408104081040810408104081040c102040810208102040810208102044081020408102060408102040810302040808102060408101020408081101020204040808101020206040c0c0808081810101010202020206040460606020202020202020202020203010101808080c0404060202020101080c0402020101808040602010180c06030180c0402010080402010080420180402018040201804020180c03008020180601004030080201806010c030040100401006018060180200c0100600c010060080300600803004100200600c0180300600c0180100300300600600400c00c0080180180106006003003003001001801801800c006003001800c006003001800c0040c0030018006001800c003000c007000e0018003000c0018006000c003018003000300070006000e000c001c000e00070003000380018000c000c030000c00070001c00070001c0007000070000e0000e0001c0001c00030070000380001e000070000380001e00001c0000380000780000f00000c007800001e000007800001e0000078000003c000001e000000f80000070003e0000001f00000007c0000003f000000007e00000000fc00000001c00003f8000000000fe0000000001fe0000000000007fc000000000001f000000007ff80000000000000001fffc0000000000000000000000007fc0000000000000000000000007fffffffffffffffffffffffffffffffff
def tbl233 : Nat := spreadWords 16384 14 bits233
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tbl233_eq : tbl233 = table 233 117 := by
  decide +kernel

def certs233 : List RatioCert :=
  [(9,26,(0xb305eb72a4cca2572c921ac901925f85698a8564b62e485ca9544ae1312c973d992e5982fde365c549926ab2742a4c6b24542c38fc2b3c7ca8964d51512c98184d59512d8ab0ac96b8afd526487cebc9882b25052951acb9f2a259e54544b40062d3e704b29cf5e2c382cd8ab2e2b15cad5243e54a493900c3d202c53aeabe1ac9b9542592be1592d7aad59951a2c07eedca42849cac9b31c262b8aa2406223e15a684704b450988964ae0584b86dd9ab2e4c78ae58a0f9d2b4874e179272373a261384b84c40c42c29cc2c278a1098839eed772dd58d0a0c07eedb2e567e0ac9a82ce258909649f85649f8588ac4056a88a259498964b5e5b14684a80fdf3d78509b559352212d3d9622594d4d84b47557096c2e4212c9eed9aaedcb3621407ea8a3159254212c90184a51f12c9818c2f9312c971842592e74250d9935d612c9162626370309eed772b557e6512aa1612dcad50d64ab3e543592d772d56ab425488d1613f7ce58a95088e4d288b9512c9018bc0c3c5c2c41720a81ac9018480c394181c1ac90184b85e383592e7c775cb35ead48cfdeb04871ca44065b2a16130311737e54a116480c3cf89096480c24f82cda06122a1593e98ebd5a8ad29442e1c258546ba3aafb12445be62acb9522c9eabe586b25ab2dfb92951944a50589950587afab243592c529cb14a74ca25a890984f9eed9aafd9ab1a12c545493548ab056480c28949896480c78fca8964b5a512c9018c6a8564b5856480c27ac2cb1ac2c29cf5d094f9b953ad13f2425b0030e407e25927ef0a9222e5dfa02592e2544b260613d4544b25555952445927e544b6c5490971f663bb562c47ee55a83a549355100ce5ad8242a459354784b25ac2b25542c380612d76a51422c9120b09eb0b39567e25942a1638e7b35ddb966acb951e03a54a1ca96f9e172c54aa24fcb131acaf4484c6b56fdb941ac93f525c6b2529f941ad8f326259ed6bc4b24fc2c55d35bf1ac974aa506b25d09921ae4f4e3aecd7acf9eb7525169a3d39ebd572dbf78bd4a84849aab607a1)),
   (10,70,(0x6130349f2dd971d695220ba58a94264274ac158de9312c9663c2592cca04b240613cca04b25c72e4ad3a6ca93222425078e9b2a509c92d35b912c94f50506b26f14096493a13a488b24061bc0744b25bb0519b0e0c07ce5b2c52a12224274e149a5a4a54546b25c0a8964b805968f8594ea3d3a548b41cb86fcb826ca9111eac56a949e3a549492d3756a83592a8e84b28742b256ea0964aaa924359290f929222cf120b13f1c55aa4a9111bab5090e956a9a01870d856480cd520a096480c3bcb8efa8e95a84c9509d24c534d2a0a9322c9280b0da83a25920309282a262350544ccbc654482c962a52a0e9c2649aa68d540964c0c4f45409648f9312c9280b09c82a2592e5bb256ab528cf9ae9bb66ac962b50952223e70a13c21a3124261cc41659c4a04b24a02c8189a8964b865743592df9901422d271cd9254884d98a84c54a314f2a0590edc23e3593a2cc4b24b0a096494058578dba8b08b2606120329d1846c6b25cb8eedba7365c75aa519f09b3152a131d2744e8dca0e8d67251512c93550486b37b940964d41512c9545025926acc4c380595ab0940d64b8eed59ac4e90a11a12a5093553b55b12ce6a0ace1426259ce015926a159cb615926a1593e155aa84484ca25a8a0968d50564b867aaf5bb66aa54223a518acea10896540c98502cda0624847c4b38062bc6504b2994a096532d12a35ccca164be19de364a84a9442c9653e25a9dcf04b24061303101f0b0e6e3e25933e16539215926215920325ab2a2592cb244b27bf76bcb5a1bf6ed941f3a55aada079a)),
   (11,106,(0x1d398964c0c2606130309cd362597bf466cb74e54254684e9262894b50746b240612421649e92d10d6eba669721cb64a850bb40612d88c4b24602c7b2c2b25c6d0979fa70b5667ca86d97ae58a12233a609453780c244c2cdc982cddc3362b1363ba5c9922138c5429a161a9f34d0d65e7b612c92e362592e7c7358a73e6cc74d99ae509d19b3314d0241598c816129b2c90d64a7b912cc486025920333ecc98f1609d2e2325c7493145f868cd92c52a3366437aedd396ed97284a8cf9d386708274c2b26c0c8964d70587a785881c8564b7e7c58705aa33e5c486e592e3a4a098c061c030b818480c3135d1f1acbf4cf97260b14644486f5727488ce9c2e4a696a0592030bdfb7467bb5c9d2233a6ccb151c0c70842c6b9b057a33613966b93a54684f997a68019180c337640964b28564aba412c970b2b86b8b7a94b93221354a88f9d36c552030cb20b1a0190c0b24061ce1a334d74e59b24a8ce1b6299b624259ae5c745f972a33b74d93233e6093d31b9cb12cc620b1ee49225939a8490d66a6a712c9749a746b31893251ac94d4a89091667a64b33654274d9426467d8a8c07ad)),
   (12,97,(0xb2dc376dd78ee59a5325497ae1ab1548d11f3c5aa8adb35e3bf7aedbb1568cb9505f3d6cc55aa4484f9c2d841802cb220acabd0aca816591056577ca12cd73ddaf4e6bf7213d70ddb3462b8f978a776cd39b1d8af529d29929ebc6ed9a315e8d11f3864b61058b05656885859e161325160b16d12e2595dfb35e8bb72c54a54664a8b09eb66ac572d5288e95c20c0186b605654e856540c2bcf669cd7613d78b511d2ac55a78162ae7c785caf52951972613d6280e958256018659a912cae60b0c8185786fd9af365b95294c97161c27addb315e8d09f3258ae51080b2c6cb096680c3cc42c5b5cb0965b61612cd0187f25d98b159632cc018580c2a062d68a44b2a0616df92bbd70dd62b4674d1662ac818600b2c061838161ebecc4b2d931d7a32a4bf7ae12175a8b9f0b39212a2597627c4b2bcf7ebcb92fd7a5465417cf5bb662bd1a23a6cb962b841be1b294c972a1bd2c554be58d1096580c2d655096540c918da8965776bd18ecd682d911f3a558ada0730)),
   (21,111,(0x57ad51b2e509919f30a5127cedb2b4e94e99269512e3b7460a94603c76992a33e749bd24b456a94a64a74d982e56a94274c8cfc5347460bf5e84c32ed52a101d396cad41526a549e3b7460b75ea232a494ad3a294b7cd5a33608d01f38549b924f45faf31cb14074c1524b561031472c15a03b6cb95aa50992a3407cd198a7a0185396bd55e93a6cacf9a5294f4d56abcf6ccd72a509d6a29ab44c80fde243a692ab407f0)),
   (23,81,(0x30df94e9b314c75f402c96174ddab15c992232c4d6ad98ecca90e9c3668b96265a93f2ddaf160bd76c539526442744de927a2e59ab4a5be74d9a2e4c9101d270492e39efddb9662c27eed6ac4880e9382660164f8ebd18aedaab2e4427ef9d396eb13a6366a889d7100965970564b9e2c17294f9521e344c9501c364a0931cf76bd38b05ca12a44486fdf3a6ac4e9c264aa825ac2b24582c2e0612d192fd894f18a64a9119d2ed54fdda33e2c17eed7a52224280e9ab15880e9b264ac86007cd)),
   (52,112,(0x1cb76d8d010992a8593d0dcb8d67b464c15e23e407593d7ab261a51612c40714a27a33589d295a94c950955a89efd1930ce95057213e556a27cb25d84a8ab2791f2c5470ab65bb4e8a33a5c68ae58225aa6e8cb6ecd280f9a3364b95214071e92a0714)),
   (56,104,(0x72bb72bc480fd5a526a512e9c776ad39b15fb15294c92fda274a8cf9e355431b139fab4a559285058a6345592d362ad2a0d55274c9511f36d512d77ec274c6ccba3af4e6bf76c4180fdda45a8962b94a63f4e9919a24a55bc54a84a5ead5232c494a580714)),
   (64,91,(0x4680c0f9c2af86fc582ed7a5015a44a89efd9a6b51629922145396aaf5aabb5ca94a6488d8add768b15298ab97bf668c582e3b6aa52a29bc2c29d39f2dfaf4dfaf5a951972a4417ed12203f452c)),
   (74,85,(0x1917a44407c8b4fbe63d1ac95772d86b250c2c291dda74a459296604b240715)),
   (6,39,(0x2a0b095a427c991648f858feea112c93d5e7ce9164b1613e3594dfbb2e2c382eda6284f9d26d5f0)),
   (7,100,(0x190b0a6bb6f9a9164928585c98594db058537dfb345f3a6ac989c26b596)),
   (8,29,(0x4c2c3179ba3424592e3b35e0bf7ae54a74264a911e33e6ed5a3158ad523448501a2fd470)),
   (13,18,(0x1161ba1aca5c0b26018632b362ac8b28b0e898531deb95e5c582c112140b5cd)),
   (19,49,(0x1b75e1bf76951a1325c78d160bb72e1aaf58a9427468901527c42d)),
   (20,35,(0x2b9f2a35923e16146a1612c8164de4161e64544ce60724)),
   (22,53,(0xb01617d984e8d64b6ecc36ecd8af5a1c17cf5e3970dd9316078e9c2774f1)),
   (24,68,(0x5e1618df7ae5b9105c376cd17254680f9a33156e)),
   (25,28,(0x1b7569c37ebd07cf5ba44480f9d330516)),
   (32,51,(0x72dfa73d6a515f324c80f1a28e558)),
   (33,113,(0x3964c382f51971a2bb68ad3a544f54d)),
   (34,48,(0x39f1dfab161a125db25c9d31f34f54d)),
   (36,110,(0x6fbd6284a8d0d9af4c88f9c32e574)),
   (37,63,(0x1cf7ddaf4e0313485cd)),
   (38,92,(0x18ead18af9ab33485ae)),
   (40,99,(0x186fde88f93253e85ce)),
   (42,61,(0x72a34223c766592)),
   (43,65,(0x730)),
   (44,90,(0x18ab447ccd8a93485a6)),
   (45,88,(0x42662612)),
   (60,66,(0x716)),
   (67,80,(0x721)),
   (71,105,(0x692)),
   (75,87,(0x6a1)),
   (84,86,(0x612)),
   (89,89,(0x699)),
   (95,103,(0x698)),
   (98,107,(0x612)),
   (5,93,(0x694)),
   (14,50,(0x612)),
   (15,31,(0x69b)),
   (16,102,(0x512)),
   (17,96,(0x612)),
   (27,69,(0x612)),
   (30,101,(0x612)),
   (41,108,(0x512)),
   (46,76,(0x692)),
   (47,114,(0x512)),
   (54,82,(0x712)),
   (55,72,(0x592)),
   (57,94,(0x512)),
   (62,109,(0x392)),
   (73,83,(0x512)),
   (4,58,(0x612)),
   (59,79,(0x412)),
   (3,78,(0x492)),
   (77,115,(0x13)),
   (2,116,(0x12))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem order233_ok : orderOK 233 117 certs233 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem checked233 : checkRatiosFast 233 117 tbl233 (collect 117 tbl233 (initUT 117 tbl233) 117) [] certs233 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem noCover233 : ∀ S : Finset Nat, 1∈S → ¬ CoversAll 233 117 S :=
  ratio_noCover_fast 233 117 tbl233 certs233 (by decide) rfl (by decide) tbl233_eq order233_ok checked233

end LR9Cover

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1.H4 := by
  intro p hp a ha0 hmono ha8 y hy _ _ _
  apply LR9Cover.lift p a y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact LR9Cover.bridgeRatio 131 66 rfl LR9Cover.noCover131 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 137 69 rfl LR9Cover.noCover137 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 139 70 rfl LR9Cover.noCover139 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 149 75 rfl LR9Cover.noCover149 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 151 76 rfl LR9Cover.noCover151 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 157 79 rfl LR9Cover.noCover157 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 163 82 rfl LR9Cover.noCover163 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 167 84 rfl LR9Cover.noCover167 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 173 87 rfl LR9Cover.noCover173 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 179 90 rfl LR9Cover.noCover179 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 181 91 rfl LR9Cover.noCover181 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 191 96 rfl LR9Cover.noCover191 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 193 97 rfl LR9Cover.noCover193 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 197 99 rfl LR9Cover.noCover197 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 199 100 rfl LR9Cover.noCover199 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 211 106 rfl LR9Cover.noCover211 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 223 112 rfl LR9Cover.noCover223 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 227 114 rfl LR9Cover.noCover227 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 229 115 rfl LR9Cover.noCover229 a ha0 hmono ha8
  · exact LR9Cover.bridgeRatio 233 117 rfl LR9Cover.noCover233 a ha0 hmono ha8
