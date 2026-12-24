import OMAReductions.R_oeis_a140454_R1_H4_R1_H2_R1
import Mathlib

/-!
# A140454, an exact count for 250006016 ≤ p < 324979200
-- Credit: @Cameron-Lyons

This is one interval toward a(9), recorded by Donovan Johnson.
The count and its endpoints come from the subdivision by @abhitekula.
-- Source: https://oeis.org/history?seq=A140454 (Donovan Johnson, 2010)
The prime masks, residue hints, product tree, counting functions and
their proofs follow @jmillertasirio's verification of a lower interval.
-- Credit: @jmillertasirio
-- Source: https://github.com/jmillertasirio/open-math-agents/blob/0149aa89cb7f0371fef7a1d0b48cc316c1bd5bc2/proofs/oeis-a140454.R1.H4.R1.H1.R1.H4.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/328377

Each segment supplies a certified product of possible divisors. We join
products in a balanced tree with a specified interval at each node, then
count survivors over the requested part of each sieve window. Only the
classes 1 and 7 modulo 8 can contain an odd prime divisor of p² − 2.
Before reaching the target interval, we work with separate bitmaps for
these classes. The 72 final prime masks each support both the product
and the count. Every numerical hint is checked by the kernel.
-/

-- Source: https://oeis.org/A140454
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326584 (prime windows)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/5564 (geometric masks)

namespace Census
open Finset

def comb (b w : ℕ) := (2^(b*w)-1) / (2^b-1)
/- For b > 0, a multiple of d
   in column b+j occurs exactly when j+(b mod d) is a multiple of d; the
   right shift drops the preceding columns. The first window instead starts
   each stripe at 2d to avoid crossing out d itself. -/

/- Build a repeated mask by doubling. Unlike division by a wide geometric
   denominator, each step only shifts and combines disjoint copies. -/
def brush (b : ℕ) : ℕ → ℕ :=
  Nat.rec 1 fun k prev => Nat.lor prev (Nat.shiftLeft prev (Nat.shiftLeft b k))

lemma brush_iff {b : ℕ} (hb : 0 < b) (k i : ℕ) :
    (brush b k).testBit i = true ↔ b ∣ i ∧ i < b * 2^k := by
  induction k generalizing i with
  | zero =>
    change (1 : ℕ).testBit i = true ↔ _
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    exact ⟨by rintro rfl; exact ⟨dvd_zero b, hb⟩, fun ⟨dv,lt⟩ => by
      by_contra h
      exact lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) dv)⟩
  | succ k ih =>
    change (brush b k ||| (brush b k <<< (b <<< k))).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq, Nat.shiftLeft_eq, ih, ih, pow_succ, ← mul_assoc]
    constructor
    · rintro (⟨dv,lt⟩ | ⟨lo,dv,lt⟩)
      · exact ⟨dv, by omega⟩
      · exact ⟨by rw [← Nat.sub_add_cancel lo]; exact dvd_add dv (dvd_mul_right b _), by omega⟩
    · rintro ⟨dv,lt⟩
      by_cases lo : b * 2^k ≤ i
      · exact .inr ⟨lo, Nat.dvd_sub dv (dvd_mul_right b _), by omega⟩
      · exact .inl ⟨dv, by omega⟩

def stripe (b w d : ℕ) := if b == 0 then comb d (w/d+1) <<< (d*2)
  else brush d ((w/d+1).log2+1) >>> (b%d)

def sieve (ok : ℕ → Bool) (b w : ℕ) : ℕ → ℕ :=
  Nat.rec (if b == 0 then 3 else 0) fun n rest =>
    bif ok (Nat.add n 2) then Nat.lor rest (stripe b w (Nat.add n 2)) else rest

lemma sieve_zero (ok : ℕ → Bool) (b w : ℕ) :
    sieve ok b w 0 = if b == 0 then 3 else 0 := rfl

lemma sieve_next (ok : ℕ → Bool) (b w n : ℕ) :
    sieve ok b w (n+1) = sieve ok b w n ||| (if ok (n+2) then stripe b w (n+2) else 0) := by
  change (bif ok (n+2) then sieve ok b w n ||| stripe b w (n+2) else sieve ok b w n) = _
  cases ok (n+2) <;> simp

def primes (ok : ℕ → Bool) (b w D : ℕ) := (2^w - 1) ^^^ (sieve ok b w D % 2^w)

lemma comb_id (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b w * (2^b - 1) + 1 = 2^(b*w) := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  have e := geom_sum_mul_add (2^b - 1 : ℕ) w
  rw [Nat.sub_add_cancel h1.le, ← pow_mul] at e
  unfold comb
  rw [← e, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

lemma comb_succ (b : ℕ) (hb : 0 < b) (w : ℕ) :
    comb b (w+1) = 2^b * comb b w ||| 1 := by
  have h1 : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  rw [← Nat.two_pow_add_eq_or_of_lt h1]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^b - 1 by omega)
  apply Nat.add_right_cancel (m:=1)
  rw [comb_id b hb, Nat.mul_succ, pow_add, mul_comm (2^(b*w)), ← comb_id b hb w,
    add_mul, one_mul, add_assoc, Nat.sub_add_cancel h1.le]
  ring

lemma comb_iff {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (comb d k).testBit j = true ↔ d ∣ j ∧ j < d*k := by
  induction k generalizing j with
  | zero => simp [comb]
  | succ k ih =>
    rw [comb_succ d hd, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_mul,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, ih, Nat.mul_succ]
    constructor
    · rintro (⟨h,e,lt⟩|rfl)
      · exact ⟨by rw [← Nat.sub_add_cancel h]; exact dvd_add e (dvd_refl _),by omega⟩
      · exact ⟨dvd_zero _,by omega⟩
    · rintro ⟨dv,lt⟩
      by_cases hz : j = 0
      · exact .inr hz
      · have := Nat.le_of_dvd (by omega) dv
        exact .inl ⟨this,Nat.dvd_sub dv (dvd_refl _),by omega⟩

lemma strike {d N j : ℕ} (hd : 2 ≤ d) (hj : j < N) :
    ((comb d (N/d+1) <<< (d*2)).testBit j = true) ↔ d ∣ j ∧ d < j := by
  have pos : 0 < d := by omega
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, comb_iff pos]
  constructor
  · rintro ⟨hle,hv,_⟩
    exact ⟨by rw [← Nat.sub_add_cancel hle]; exact dvd_add hv (dvd_mul_right _ _),by omega⟩
  · rintro ⟨h,lt⟩
    have b : d*2 ≤ j := by
      obtain ⟨k,rfl⟩ := h
      exact Nat.mul_le_mul_left d (show 2 ≤ k from Nat.succ_le_of_lt
        (Nat.lt_of_mul_lt_mul_left (by simpa using lt : d*1 < d*k)))
    have c : N < d*(N/d+1) := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    exact ⟨b,Nat.dvd_sub h (dvd_mul_right _ _),by omega⟩

def Window (b w x : ℕ) : Prop := ∀ i, x.testBit i = true ↔ i < w ∧ (b+i).Prime

lemma stripe_spec {b w j d : ℕ} (hd : 2 ≤ d) (hb : b = 0 ∨ d < b) (hj : j < w) :
    (stripe b w d).testBit j = true ↔ d ∣ b+j ∧ d < b+j := by
  rcases hb with rfl|hb
  · rw [stripe, if_pos (by rfl), zero_add]; exact strike hd hj
  have pos : 0 < d := by omega
  have sm := Nat.mod_lt b pos
  have c : w < d*(w/d+1) := by rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have lt : j+b%d < d*(w/d+2) := by rw [Nat.mul_succ]; omega
  have upper : j+b%d < d * 2^((w/d+1).log2+1) :=
    lt.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_log2_self))
  rw [stripe,if_neg (by simp; omega),Nat.testBit_shiftRight,add_comm (b % d) j,brush_iff pos,
    and_iff_left upper,and_iff_left (by omega : d < b+j),Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod_mod,add_comm j,Nat.dvd_iff_mod_eq_zero]

lemma sieve_spec (ok : ℕ → Bool) {b w k j : ℕ} (hb : b = 0 ∨ k+1 < b) (hj : j < w) :
    (sieve ok b w k).testBit j = true ↔
    b+j < 2 ∨ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ ok d = true ∧ d ∣ b+j ∧ d < b+j := by
  induction k with
  | zero =>
    have no : ¬ ∃ d, 2 ≤ d ∧ d ≤ 0+1 ∧ ok d = true ∧ d ∣ b+j ∧ d < b+j := by rintro ⟨d,hd,le,_⟩; omega
    rw [or_iff_left no,sieve_zero]
    rcases hb with rfl|lt
    · rw [if_pos (by rfl),show 3 = 2^2-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,zero_add]
    · simp only [if_neg (show ¬ (b == 0) = true by simp; omega),Nat.zero_testBit]; simp; omega
  | succ k ih =>
    have hit : (if ok (k+2) then stripe b w (k+2) else 0).testBit j = true ↔
        ok (k+2) = true ∧ k+2 ∣ b+j ∧ k+2 < b+j := by
      cases ok (k+2) <;> simp [stripe_spec (show 2 ≤ k+2 by omega) hb hj]
    rw [sieve_next,Nat.testBit_or,Bool.or_eq_true,ih (by omega),hit]
    constructor
    · rintro ((lt|⟨d,hd,le,e⟩)|e)
      · exact .inl lt
      · exact .inr ⟨d,hd,by omega,e⟩
      · exact .inr ⟨_,by omega,le_rfl,e⟩
    · rintro (lt|⟨d,hd,le,e⟩)
      · exact .inl (.inl lt)
      by_cases ht : d = k+2
      · exact .inr (ht ▸ e)
      · exact .inl (.inr ⟨d,hd,by omega,e⟩)

lemma prime_window {b w D : ℕ} {ok : ℕ → Bool}
    (good : ∀ p, p ≤ D+1 → p.Prime → ok p = true) (hb : b = 0 ∨ D+1 < b) (up : b+w ≤ (D+2)^2) :
    Window b w (primes ok b w D) := by
  intro j
  rw [primes,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · simp only [hj,decide_true,Bool.true_and,Bool.true_xor,Bool.not_eq_true',true_and,
      Bool.eq_false_iff]
    rw [Ne, sieve_spec ok (k:=D) hb hj]
    constructor
    · intro z
      by_contra np
      apply z
      by_cases lt : b+j < 2
      · exact Or.inl lt
      have sq := Nat.minFac_sq_le_self (show 0 < b+j by omega) np
      have pr := Nat.minFac_prime (show b+j ≠ 1 by omega)
      have sl : (b+j).minFac < D+2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
      have ltj : (b+j).minFac < b+j := by have := pr.two_le; nlinarith
      exact Or.inr ⟨_,pr.two_le,by omega,good _ (by omega) pr,Nat.minFac_dvd _,ltj⟩
    · rintro p (lt|⟨d,hd,_,_,dv,hlt⟩)
      · exact lt.not_ge p.two_le
      · exact Nat.not_prime_of_dvd_of_lt dv hd hlt p
  · simp [hj]

/- Unpack the low bit of a non-empty 512-bit word. The list of shifts is not trusted;
   `index_ok` checks the inverse on the entire domain of one-bit words. -/
def lookup := 0x4160c2483cd84b85845366e09133d70c5584a7e9ccb9c290149513d9dec6cc3f04ad6d854c941b6a7ee998149cd1d4b5f05df92c1c14002d1c87bd4cda3ac47d384c02babaddcd85c9a66f250efb6f7ba82af768666a242be09d656914253342c0e0063a6ff754ba303afc14e800051b486393dc7c356a9ff3778c76d9c49d3eac6e1cf5831f2c45d5e66b7e639d58861fa4f039a52de69d515977f30dc516f800a8fc95924de2a50f936739d159e0b34fc2729dc572c7ca4d8e87f053b95a313b0b8dc3e706fa5d45dc003eedd74c7ad1bad0f3b1fa3f1517f424500608a492b50443237e55e3badd7cf65ad1caaa68019037fb7c9d41e23db58dc56bceab8fb0818fb2e23ba7c4d613fe40782c90630b4580b0cebbb818733a8e7e8eb3f98691cfe309400208239ae1298087a1513cca51a52cc6be05b263b5dc84e8d5ebe86c01c7a90e7e6bf56f324af1dede954854477f294167b7dd17445bef3e500bf6da9fef1360e6c59e47a2c65cbd5cfb02a5272c92fa2003e32354649cd9d691c6287bb17bdc9127179bd05c0775bd5ac758f8bc44c0a442036bbb73b11b4ce3fd9d3476335cb70fec5da4c7f1dc80b315ae8c1a7d17e08c2f0008b060729b25266ab5ed0255d0d71870bee5bc2f284ef501bd737d13fb5fd6bb123a64ab405372e0048b239c381ebdd11f296fabab1e90d20356dc6b1dd2c5adb604b3b2c973a6fb8b84206641a7675ce2af5de839fdc89dfc6198e012d90e6cf3102d6a884348cf456a4a58e945a053456d7882b8fecc52ccd43f5233e81274804ad207f52b870c89003404a86202948040000

def index (lsb : ℕ) := (lookup >>> ((lsb % 523) * 9)) % 512

private theorem index_ok (i : Fin 512) : index (1 <<< i.val) = i.val := by revert i; decide +kernel

def clear (m : ℕ) := m &&& (m-1)

private theorem remove {m : ℕ} (h : m ≠ 0) : ∃ j : ℕ,
    m - clear m = 2^j ∧ m.testBit j = true ∧
    ∀ i : ℕ, (clear m).testBit i = true ↔ m.testBit i = true ∧ i ≠ j := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases ho : m%2 = 1
    · have e : clear m = m-1 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [clear, Nat.testBit_and]
        cases i with
        | zero => simp [Nat.testBit_zero,ho]
        | succ i => simp [Nat.testBit_succ,show (m-1)/2 = m/2 by omega]
      refine ⟨0, by rw [e, pow_zero]; omega, by simp [Nat.testBit_zero, ho], ?_⟩
      rw [e]
      rintro (_|i)
      · simp [Nat.testBit_zero,show (m-1)%2 = 0 by omega]
      · simp [Nat.testBit_succ,show (m-1)/2 = m/2 by omega]
    obtain ⟨j,he,hj,hc⟩ := ih (m/2) (by omega) (by omega)
    have e : clear m = 2 * clear (m/2) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [clear, Nat.testBit_and]
      cases i with
      | zero => simp [Nat.testBit_zero,ho]
      | succ i =>
        rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,Nat.mul_div_cancel_left _ (by decide),
          show (m-1)/2 = m/2-1 by omega,clear,Nat.testBit_and]
    refine ⟨j+1, by rw [e,pow_succ,← he]; omega, by rwa [Nat.testBit_succ], ?_⟩
    rw [e]
    rintro (_|i)
    · simp [Nat.testBit_zero,ho]
    · simp [Nat.testBit_succ, hc]


def entries (m : ℕ) := (range 512).filter (fun i => m.testBit i = true)

lemma raise_power {m n j : ℕ} (hm : m < 2^n) (hj : n ≤ j) : m < 2^j :=
  hm.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hj)

lemma split_first {m : ℕ} (h : m ≠ 0) (hm : m < 2^512) :
    let j := index (m - clear m)
    j ∉ entries (clear m) ∧ entries m = insert j (entries (clear m)) := by
  obtain ⟨j,he,hj,hc⟩ := remove h
  have lt : j < 512 := by
    by_contra! ge
    have : m < 2^j := raise_power hm ge
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow this).symm.trans hj)
  have e := index_ok ⟨j,lt⟩
  simp only [Nat.shiftLeft_eq, one_mul] at e
  change index (2^j) = j at e
  dsimp only
  rw [he,e]
  constructor
  · simp [entries,hc]
  · ext i
    by_cases eq : i = j
    · subst i; simp [entries,hj,lt]
    · simp [entries,hc,eq]

lemma zero_entries : entries 0 = ∅ := by ext i; simp [entries]

lemma entries_all {m : ℕ} (hm : m < 2^512) (i : ℕ) : i ∈ entries m ↔ m.testBit i = true := by
  rw [entries,mem_filter,mem_range]
  refine and_iff_right_of_imp fun h => ?_
  by_contra! le
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow
    (raise_power hm le)).symm.trans h)

/- The four tight loops below use Nat operations and Boolean branching
directly. This keeps the kernel from having to unfold type class operations
and decidable propositions for each bit of each word. -/
def agg (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 1) (fun _ rest m =>
    let s := Nat.land m (Nat.sub m 1)
    let ix := Nat.mod (Nat.shiftRight lookup (Nat.mul (Nat.mod (Nat.sub m s) 523) 9)) 512
    bif Nat.beq m 0 then 1 else Nat.mul (f (Nat.add b ix)) (rest s))

def tree (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun b m => agg f b 512 m) (fun d rest b m =>
    let w := Nat.shiftLeft 512 d
    Nat.mul (rest b (Nat.mod m (Nat.shiftLeft 1 w))) (rest (Nat.add b w) (Nat.shiftRight m w)))

def sq (p : ℕ) := p*p-2

def tally (b r : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ => 0) (fun _ rest m =>
    let s := Nat.land m (Nat.sub m 1)
    let ix := Nat.mod (Nat.shiftRight lookup (Nat.mul (Nat.mod (Nat.sub m s) 523) 9)) 512
    bif Nat.beq m 0 then 0 else
      Nat.add (bif Nat.beq (Nat.gcd r (sq (Nat.add b ix))) 1 then 1 else 0) (rest s))

def count : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun b m r => tally b r 512 m) (fun d rest b m r =>
    let w := Nat.shiftLeft 512 d
    let l := Nat.mod m (Nat.shiftLeft 1 w)
    let u := Nat.shiftRight m w
    Nat.add (rest b l (Nat.mod r (tree sq d b l)))
      (rest (Nat.add b w) u (Nat.mod r (tree sq d (Nat.add b w) u))))

lemma branch (c : Bool) (u v : ℕ) : (bif c then u else v) = (if c then u else v) := by
  cases c <;> rfl

lemma clean_bound {m : ℕ} (h : m < 2^512) : clear m < 2^512 :=
  lt_of_le_of_lt Nat.and_le_left h

lemma agg_spec (f : ℕ → ℕ) (b : ℕ) {m t : ℕ} (hm : m < 2^512)
    (ht : (entries m).card ≤ t) :
    agg f b t m = ∏ j ∈ entries m, f (b+j) := by
  induction t generalizing m with
  | zero =>
    rw [Finset.card_eq_zero.mp (by omega : (entries m).card = 0),prod_empty]; rfl
  | succ t ih =>
    change (bif Nat.beq m 0 then 1 else f (b + index (m - clear m)) * agg f b t (clear m)) = _
    simp only [branch, Nat.beq_eq]
    by_cases h : m = 0
    · subst m; simp [zero_entries]
    obtain ⟨ha,hb⟩ := split_first h hm
    rw [hb,card_insert_of_notMem ha] at ht
    rw [if_neg h,hb,prod_insert ha,
      ih (clean_bound hm) (by omega)]

lemma tally_spec (b r : ℕ) {m t : ℕ} (hm : m < 2^512) (ht : (entries m).card ≤ t) :
    tally b r t m = ∑ j ∈ entries m, if Nat.gcd r (sq (b+j)) = 1 then 1 else 0 := by
  induction t generalizing m with
  | zero =>
    rw [Finset.card_eq_zero.mp (by omega : (entries m).card = 0),sum_empty]; rfl
  | succ t ih =>
    change (bif Nat.beq m 0 then 0 else (bif Nat.beq (Nat.gcd r (sq (b + index (m - clear m)))) 1 then 1 else 0) + tally b r t (clear m)) = _
    simp only [branch, Nat.beq_eq]
    by_cases h : m = 0
    · subst m; simp [zero_entries]
    obtain ⟨ha,hb⟩ := split_first h hm
    rw [hb,card_insert_of_notMem ha] at ht
    rw [if_neg h,hb,sum_insert ha,
      ih (clean_bound hm) (by omega)]

def width (d : ℕ) := 512 <<< d

lemma width_succ (d : ℕ) : width (d+1) = width d + width d := by
  simp only [width,Nat.shiftLeft_eq, pow_succ]; ring

lemma bound {m : ℕ} : (entries m).card ≤ 512 := by
  simpa [entries] using Finset.card_filter_le (range 512) (fun i => m.testBit i = true)

lemma lower {m : ℕ} (w : ℕ) : m % (1 <<< w) < 2^w := by
  rw [Nat.shiftLeft_eq,one_mul]; exact Nat.mod_lt _ (by positivity)

lemma upper {m w : ℕ} (hm : m < 2^(w+w)) : m >>> w < 2^w := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (by positivity),← pow_add]; exact hm

lemma le0 {m : ℕ} (h : m < 2^width 0) : m < 2^512 := by
  rwa [show width 0 = 512 by rfl] at h

lemma tree_dvd {q : ℕ} (hq : q.Prime) (f : ℕ → ℕ) (d b : ℕ) {m : ℕ} (hm : m < 2^width d) :
    q ∣ tree f d b m ↔ ∃ i < width d, m.testBit i = true ∧ q ∣ f (b+i) := by
  induction d generalizing b m with
  | zero =>
    change q ∣ agg f b 512 m ↔ ∃ i < 512, _
    rw [agg_spec f b (m:=m) (t:=512) (le0 hm) (bound (m:=m)),hq.prime.dvd_finsetProd_iff]
    simp [entries, and_assoc]
  | succ d ih =>
    rw [width_succ] at hm ⊢
    let w := width d
    change q ∣ tree f d b (m % (1 <<< w)) * tree f d (b+w) (m >>> w) ↔ _
    rw [hq.dvd_mul,ih _ (lower w),ih _ (upper hm)]
    simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_shiftRight,add_assoc]
    change (∃ i < w, (i < w ∧ m.testBit i = true) ∧ q ∣ f (b+i)) ∨
      (∃ i < w, m.testBit (w+i) = true ∧ q ∣ f (b+(w+i))) ↔ _
    constructor
    · rintro (⟨i,hi,⟨_,hh⟩,hd⟩|⟨i,hi,hh,hd⟩)
      · exact ⟨i,by omega,hh,hd⟩
      · exact ⟨w+i,by omega,hh,hd⟩
    · rintro ⟨i,hi,hh,hd⟩
      by_cases e : i < w
      · exact Or.inl ⟨i,e,⟨e,hh⟩,hd⟩
      · exact Or.inr ⟨i-w,by omega, by rwa [Nat.add_sub_of_le (by omega : w ≤ i)],
          by rwa [Nat.add_sub_of_le (by omega : w ≤ i)]⟩

lemma dvd_tree (f : ℕ → ℕ) (d b : ℕ) {m i : ℕ} (hm : m < 2^width d)
    (hi : i < width d) (h : m.testBit i = true) : f (b+i) ∣ tree f d b m := by
  induction d generalizing i b m with
  | zero =>
    change _ ∣ agg f b 512 m
    rw [agg_spec f b (le0 hm) (bound (m:=m))]
    exact dvd_prod_of_mem (fun j => f (b+j)) (by simp [entries,h,show i<512 from hi])
  | succ d ih =>
    rw [width_succ] at hm hi
    let w := width d
    change _ ∣ tree f d b (m % (1 <<< w)) * tree f d (b+w) (m >>> w)
    by_cases e : i < w
    · apply dvd_mul_of_dvd_left (ih _ (lower w) e ?_)
      simp [Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,e,h]
    · apply dvd_mul_of_dvd_right
      have ge : w ≤ i := by omega
      have e := ih (b+w) (upper hm) (show i-w < w by omega)
        (by rw [Nat.testBit_shiftRight,Nat.add_sub_of_le ge]; exact h)
      rwa [add_assoc, Nat.add_sub_of_le ge] at e

def Terms (b w m r : ℕ) := ∑ i ∈ range w,
    if m.testBit i = true ∧ Nat.gcd r (sq (b+i)) = 1 then 1 else 0

lemma count_spec (d b r : ℕ) {m : ℕ} (hm : m < 2^width d) :
    count d b m r = Terms b (width d) m r := by
  induction d generalizing b m r with
  | zero =>
    change tally b r 512 m = Terms b 512 m r
    rw [tally_spec b r (le0 hm) (bound (m:=m)),entries,sum_filter]
    simp [Terms,ite_and]
  | succ d ih =>
    rw [width_succ] at hm ⊢
    let w := width d
    let l := m % (1 <<< w)
    let u := m >>> w
    change count d b l (r % tree sq d b l) + count d (b+w) u (r % tree sq d (b+w) u) = _
    have hl : l < 2^width d := lower w
    have hu : u < 2^width d := upper hm
    rw [ih _ _ hl, ih _ _ hu,Terms,Terms,Terms,sum_range_add]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have e : l.testBit i = m.testBit i := by
        simp [l,w,Nat.shiftLeft_eq,Nat.testBit_mod_two_pow,mem_range.mp hi]
      by_cases t : l.testBit i = true
      · have he := ((Nat.mod_modEq r (tree sq d b l)).of_dvd (dvd_tree sq d b hl (mem_range.mp hi) t)).gcd_eq
        simp only [he,e]
      · rw [← e]; simp [t]
    · apply sum_congr rfl
      intro i hi
      have e : u.testBit i = m.testBit (width d+i) := Nat.testBit_shiftRight _
      by_cases t : u.testBit i = true
      · have he := ((Nat.mod_modEq r (tree sq d (b+w) u)).of_dvd
          (dvd_tree sq d (b+w) hu (mem_range.mp hi) t)).gcd_eq
        simp only [he,e]
        rw [add_assoc]
      · rw [← e]; simp [t]

lemma count_reduced (d b r : ℕ) {m : ℕ} (hm : m < 2^width d) :
    count d b m (r % tree sq d b m) = Terms b (width d) m r := by
  rw [count_spec d b _ hm,Terms, Terms]
  apply sum_congr rfl
  intro i hi
  by_cases t : m.testBit i = true
  · simp only [((Nat.mod_modEq r (tree sq d b m)).of_dvd (dvd_tree sq d b hm (mem_range.mp hi) t)).gcd_eq]
  · simp [t]


def small := eval% primes (fun _ => true) 0 32768 182

lemma small_spec : Window 0 32768 small := by
  rw [show small = primes (fun _ => true) 0 32768 182 by decide +kernel]
  exact prime_window (by intros; rfl) (.inl rfl) (by decide)

/- Filter the small prime mask once. Its encoding is checked before use.
   No ordering, primality or completeness of the list is assumed. -/
def mark : List ℕ → ℕ :=
  List.rec 0 fun p _ m => Nat.lor (Nat.shiftLeft 1 p) m

lemma marked (xs : List ℕ) (j : ℕ) : (mark xs).testBit j = true ↔ j ∈ xs := by
  induction xs with
  | nil => simp [mark]
  | cons p xs ih =>
    change ((1 <<< p) ||| mark xs).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero, ih, List.mem_cons]
    refine or_congr ?_ Iff.rfl
    omega

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def divisors := eval% (List.range 32768).filter small.testBit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma divisors_spec (p : ℕ) : p ∈ divisors ↔ small.testBit p = true := by
  rw [← marked, show mark divisors = small by decide +kernel]

def sweep (b w D : ℕ) : List ℕ → ℕ :=
  List.rec (if b == 0 then 3 else 0) (fun p _ m =>
    bif Nat.ble p (Nat.add D 1) then Nat.lor (stripe b w p) m else m)

lemma sweep_spec {b w D j : ℕ} (hb : b = 0 ∨ D+1 < b) (hj : j < w)
    (xs : List ℕ) (h : ∀ p ∈ xs, 2 ≤ p) :
    (sweep b w D xs).testBit j = true ↔
    b+j < 2 ∨ ∃ p ∈ xs, p ≤ D+1 ∧ p ∣ b+j ∧ p < b+j := by
  induction xs with
  | nil =>
    have h0 := sieve_spec (fun _ => false) (b := b) (k := 0) (by omega) hj
    change (sieve (fun _ => false) b w 0).testBit j = true ↔ _
    simpa using h0
  | cons p xs ih =>
    have hp := h p List.mem_cons_self
    specialize ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (bif Nat.ble p (D+1) then stripe b w p ||| sweep b w D xs
            else sweep b w D xs).testBit j = true ↔ _
    simp only [branch, Nat.ble_eq]
    by_cases le : p ≤ D+1
    · rw [if_pos le, Nat.testBit_or, Bool.or_eq_true, stripe_spec hp (by omega) hj, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (hit | low | ⟨q,hq,all⟩)
        · exact .inr ⟨p,.inl rfl,le,hit⟩
        · exact .inl low
        · exact .inr ⟨q,.inr hq,all⟩
      · rintro (low | ⟨q,rfl|mem,_,hit⟩)
        · exact .inr (.inl low)
        · exact .inl hit
        · exact .inr (.inr ⟨q,mem,by assumption,hit⟩)
    · rw [if_neg le, ih]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨q,hq,all⟩
        exact ⟨q,List.mem_cons_of_mem _ hq,all⟩
      · rintro ⟨q,hq,all⟩
        rcases List.mem_cons.mp hq with e|mem
        · exact (le (e ▸ all.1)).elim
        · exact ⟨q,mem,all⟩

def tab (b d D : ℕ) :=
  (2^width d - 1) ^^^ (sweep b (width d) D divisors % 2^width d)

lemma tab_spec {b d D : ℕ} (hd : D ≤ 32700) (hb : b = 0 ∨ D+1 < b)
    (hi : b+width d ≤ (D+2)^2) : Window b (width d) (tab b d D) := by
  have low : ∀ p ∈ divisors, 2 ≤ p := by
    intro p hp
    have pp := ((small_spec p).mp ((divisors_spec p).mp hp)).2
    simpa using pp.two_le
  have eq : sweep b (width d) D divisors % 2^width d =
      sieve small.testBit b (width d) D % 2^width d := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hj : j < width d
    · simp only [hj, decide_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [sweep_spec hb hj divisors low, sieve_spec small.testBit hb hj]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨p,hp,le,div,lt⟩
        exact ⟨p,low p hp,le,(divisors_spec p).mp hp,div,lt⟩
      · rintro ⟨p,_,le,bit,div,lt⟩
        exact ⟨p,(divisors_spec p).mpr bit,le,div,lt⟩
    · simp [hj]
  rw [tab, eq]
  apply prime_window (ok := small.testBit) _ hb hi
  intro p h hp
  exact (small_spec p).2 ⟨by omega,by simpa using hp⟩

lemma mask_bound {m w : ℕ} (h : ∀ i : ℕ, m.testBit i = true → i < w) : m < 2^w := by
  by_cases e : m = 0
  · subst m; positivity
  have le : m ≤ 2^w-1 := Nat.le_of_testBit fun i hi => by
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; exact h i hi
  have : 0 < 2^w := by positivity
  omega

def bal (d : ℕ) := (comb 8 (width d / 8 + 1) <<< 1) ||| (comb 8 (width d / 8 + 1) <<< 7)

lemma bal_spec {i d : ℕ} (hi : i < width d) :
    (bal d).testBit i = true ↔ i%8 = 1 ∨ i%8 = 7 := by
  simp only [bal,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq,comb_iff (show 0 < 8 by decide),Nat.dvd_iff_mod_eq_zero]
  omega

def part (d D b : ℕ) := tree id d b (tab b d D &&& bal d)

lemma part_spec {d D b : ℕ} (hd : D ≤ 32700) (hb : b = 0 ∨ D+1 < b)
    (hi : b+width d ≤ (D+2)^2) (e : b%8 = 0) {q : ℕ} (hq : q.Prime) :
    q ∣ part d D b ↔ b ≤ q ∧ q < b+width d ∧ (q%8=1 ∨ q%8=7) := by
  have ht := tab_spec hd hb hi
  have hm : tab b d D &&& bal d < 2^width d := by
    apply mask_bound
    intro i h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact ((ht i).mp h.1).1
  rw [part,tree_dvd hq _ _ _ hm]
  constructor
  · rintro ⟨i,hi,he,hqp⟩
    rw [Nat.testBit_and,Bool.and_eq_true,ht,bal_spec hi] at he
    have eq : q = b+i := (Nat.prime_dvd_prime_iff_eq hq he.1.2).mp hqp
    omega
  · rintro ⟨le,lt,hr⟩
    have h : q-b < width d := by omega
    refine ⟨q-b,h,?_,by simp [Nat.add_sub_of_le le]⟩
    rw [Nat.testBit_and,Bool.and_eq_true,ht,bal_spec h,Nat.add_sub_of_le le]
    exact ⟨⟨h,hq⟩,by omega⟩

def Covers (r n : ℕ) := ∀ q : ℕ, q.Prime → (q ∣ r ↔ q < n ∧ (q%8=1 ∨ q%8=7))

lemma divisor {p q : ℕ} (hp : 3 ≤ p) (pr : p.Prime) (hq : q.Prime) (hd : q ∣ sq p) :
    q%8 = 1 ∨ q%8 = 7 := by
  have h2 : 2 ≤ p*p := by nlinarith
  have h : q ≠ 2 := by
    rintro rfl
    have he : 2 ∣ p*p := by
      rw [← Nat.sub_add_cancel h2]
      exact dvd_add hd (dvd_refl _)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pr).mp
      ((Nat.prime_two.dvd_mul.mp he).elim id id)
    omega
  have : Fact q.Prime := ⟨hq⟩
  refine (ZMod.exists_sq_eq_two_iff h).mp ⟨(p : ZMod q), ?_⟩
  rw [← ZMod.natCast_eq_zero_iff] at hd
  rw [sq,Nat.cast_sub h2,Nat.cast_mul,Nat.cast_ofNat,sub_eq_zero] at hd
  exact hd.symm

lemma prime_iff {p r n : ℕ} (h : Covers r n) (pr : p.Prime) (hp : 3 ≤ p)
    (lo : n ≤ sq p) (hi : p ≤ n) : Nat.gcd r (sq p) = 1 ↔ (sq p).Prime := by
  constructor
  · intro he
    by_contra hn
    have pos : 2 ≤ sq p := le_trans (by omega : 2 ≤ n) lo
    have hq := Nat.minFac_prime (show sq p ≠ 1 by omega)
    have lt : (sq p).minFac < p := by
      have hh := Nat.minFac_sq_le_self (show 0 < sq p by omega) hn
      have hlt : sq p < p^2 := by unfold sq at pos ⊢; rw [pow_two]; omega
      exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hh.trans_lt hlt)
    have hd := Nat.minFac_dvd (sq p)
    have hv := (h _ hq).mpr ⟨by omega,divisor hp pr hq hd⟩
    apply hq.not_dvd_one; rw [← he]; exact Nat.dvd_gcd hv hd
  · intro pp
    rw [Nat.gcd_comm,← Nat.coprime_iff_gcd_eq_one,pp.coprime_iff_not_dvd,h _ pp]
    omega


def offset (b w d r : ℕ) := brush d ((w/d+1).log2+1) >>> ((b+d-r)%d)

lemma blocked {b w i d r : ℕ} (hd : 2 ≤ d) (hr : r ≤ d) (hh : r*r% d = 2%d)
    (lo : 2 ≤ b+i) (hit : (offset b w d r).testBit i = true) : d ∣ sq (b+i) := by
  rw [offset,Nat.testBit_shiftRight,brush_iff (by omega : 0 < d)] at hit
  have z : (b+d-r)%d+i ≡ 0 [MOD d] := by
    simpa [Nat.ModEq,Nat.dvd_iff_mod_eq_zero] using hit.1
  have a := (((Nat.mod_modEq (b+d-r) d).add_right i).symm.trans z).add_right r
  rw [zero_add,add_right_comm,Nat.sub_add_cancel (by omega : r ≤ b+d)] at a
  have e : b+i ≡ r [MOD d] := by
    rwa [add_right_comm,show b+i+d ≡ r [MOD d] ↔ b+i ≡ r [MOD d] by simp [Nat.ModEq]] at a
  have e' : (b+i)*(b+i) ≡ 2 [MOD d] := (e.mul e).trans hh
  exact (Nat.modEq_iff_dvd' (by nlinarith : 2 ≤ (b+i)*(b+i))).mp e'.symm

def Good (t : ℕ × ℕ) := 2 ≤ t.1 ∧ t.1 ≤ 3000 ∧ t.2 ≤ t.1 ∧ t.2 * t.2 % t.1 = 2 % t.1

instance (t : ℕ × ℕ) : Decidable (Good t) := by unfold Good; infer_instance

def strikeExtra (b w : ℕ) (xs : List (ℕ × ℕ)) := xs.foldl (fun acc t => acc ||| offset b w t.1 t.2) 0

lemma unblocked {b w i : ℕ} (lo : 2 ≤ b+i) (hs : 3000 < sq (b+i)) (hp : (sq (b+i)).Prime)
    {xs : List (ℕ × ℕ)} (hx : ∀ t ∈ xs, Good t) :
    (strikeExtra b w xs).testBit i = false := by
  suffices ∀ m : ℕ, m.testBit i = false →
      (xs.foldl (fun acc t => acc ||| offset b w t.1 t.2) m).testBit i = false from
    this 0 (by simp)
  induction xs with
  | nil => exact fun _ h => h
  | cons t xs ih =>
    intro m he
    rw [List.foldl_cons]
    apply ih (fun j hj => hx j (by simp [hj]))
    rw [Nat.testBit_or,he,Bool.false_or,Bool.eq_false_iff]
    have ht := hx t (by simp)
    exact fun hit => Nat.not_prime_of_dvd_of_lt (blocked ht.1 ht.2.2.1 ht.2.2.2 lo hit)
      ht.1 (ht.2.1.trans_lt hs) hp

def exclude (m e : ℕ) := m ^^^ (m &&& e)

lemma exclude_iff (m e i : ℕ) :
    (exclude m e).testBit i = true ↔ m.testBit i = true ∧ e.testBit i = false := by
  rw [exclude,Nat.testBit_xor,Nat.testBit_and]; cases m.testBit i <;> cases e.testBit i <;> decide

def wins (l h : ℕ) := ((Finset.Ico l h).filter (fun p => p.Prime ∧ (p^2-2).Prime)).card

lemma wins_add {a b c : ℕ} (ab : a ≤ b) (bc : b ≤ c) : wins a b + wins b c = wins a c := by
  unfold wins
  have ht := Finset.sum_Ico_consecutive
    (fun p : ℕ => if p.Prime ∧ (p^2-2).Prime then (1:ℕ) else 0) ab bc
  rw [sum_boole,sum_boole,sum_boole] at ht
  exact ht

def cand (b d D lo hi : ℕ) (xs : List (ℕ × ℕ)) :=
  exclude (tab b d D) (strikeExtra b (width d) xs ||| (2^(lo-b)-1)) % 2^(hi-b)

def ask (b d D lo hi : ℕ) (xs : List (ℕ × ℕ)) (r : ℕ) :=
  let m := cand b d D lo hi xs
  count d b m (r % tree sq d b m)

lemma query {r n b d D l h : ℕ} {xs : List (ℕ × ℕ)} (hr : Covers r n)
    (hd : D ≤ 32700) (hb : b = 0 ∨ D+1 < b) (hi : b + width d ≤ (D+2)^2)
    (hl : b ≤ l) (hu : h ≤ b + width d) (hle : l ≤ h) (h3 : 3 ≤ l)
    (hs : n ≤ sq l) (hu' : h ≤ n) (hx : ∀ t ∈ xs, Good t) (lx : xs = [] ∨ 3000 < sq l) :
    ask b d D l h xs r = wins l h := by
  let m := cand b d D l h xs
  have hm : ∀ i : ℕ, m.testBit i = true ↔ l ≤ b+i ∧ b+i < h ∧ (b+i).Prime ∧
      (strikeExtra b (width d) xs).testBit i = false := by
    intro i
    simp only [m,cand,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
      exclude_iff,tab_spec hd hb hi i,Nat.testBit_or,Bool.or_eq_false_iff,
      Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not]
    constructor <;> rintro h' <;> refine ⟨?_,?_⟩ <;> grind
  have bd : m < 2^width d := mask_bound fun i h' => by have := (hm i).mp h'; omega
  rw [ask,count_reduced d b r bd,Terms]
  have hwin : wins l h = ∑ i ∈ Ico b (b+width d),
      if l ≤ i ∧ i < h ∧ i.Prime ∧ (i*i-2).Prime then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id,wins]
    congr 1; ext i
    simp only [mem_filter,mem_Ico,pow_two]; grind
  rw [hwin,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  apply sum_congr rfl
  intro i _
  by_cases good : l ≤ b+i ∧ b+i < h ∧ (b+i).Prime
  · have le : sq l ≤ sq (b+i) := Nat.sub_le_sub_right (Nat.mul_self_le_mul_self good.1) _
    have pp := prime_iff hr good.2.2 (by omega) (hs.trans le) (by omega)
    have imp : (sq (b+i)).Prime → (strikeExtra b (width d) xs).testBit i = false := by
      rcases lx with rfl|t
      · simp [strikeExtra]
      · exact fun p => unblocked (by omega) (t.trans_le le) p hx
    simp only [hm,pp]
    change (if _ then 1 else 0) = (if l ≤ b+i ∧ b+i < h ∧ (b+i).Prime ∧ (sq (b+i)).Prime then 1 else 0)
    split_ifs <;> grind
  · simp only [hm]; split_ifs <;> grind


def W := 1048576

def cutoff (k : ℕ) := 1024 * (Nat.sqrt k + 1)

def make (k : ℕ) := part 11 (cutoff k) (k*W)

/- Each block is independent of the prefix product. A balanced multiplication
   combines the certificates, so no prefix has to be expanded again. -/
def Band (l u v : ℕ) := ∀ q : ℕ, q.Prime →
  (q ∣ v ↔ l*W ≤ q ∧ q < u*W ∧ (q%8=1 ∨ q%8=7))

lemma band_cell (k : ℕ) (hk : k < 961) : Band k (k+1) (make k) := by
  have lt : Nat.sqrt k < 31 := Nat.sqrt_lt.mpr hk
  have hi : k*W + width 11 ≤ (cutoff k + 2)^2 := by
    have hh : k < (Nat.sqrt k + 1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt k
    rw [show width 11 = 1048576 by rfl, W, cutoff]
    nlinarith
  have hd : cutoff k ≤ 32700 := by unfold cutoff; omega
  have hb : k*W = 0 ∨ cutoff k+1 < k*W := by unfold W; omega
  have he : k*W%8 = 0 := by unfold W; omega
  intro q hq
  rw [make, part_spec hd hb hi he hq, Nat.succ_mul]
  rfl

lemma combine {l m u v w z : ℕ} (a : Band l m v) (b : Band m u w)
    (lm : l ≤ m) (mu : m ≤ u) (eq : z = v * w) : Band l u z := by
  have := Nat.mul_le_mul_right W lm
  have := Nat.mul_le_mul_right W mu
  intro q hq
  rw [eq, hq.dvd_mul, a q hq, b q hq]
  omega

lemma band_covered {v u n : ℕ} (h : Band 0 u v) (hn : n = u*W) : Covers v n := by
  intro q hq
  rw [h q hq, hn, Nat.zero_mul, and_iff_right (Nat.zero_le q)]

lemma extend {a b c x y : ℕ} (hx : wins a b = x) (hy : wins b c = y)
    (hab : a ≤ b) (hbc : b ≤ c) : wins a c = x+y := by rw [← wins_add hab hbc,hx,hy]

lemma piece {r n b d D l h : ℕ} {xs : List (ℕ × ℕ)} {c : ℕ}
    (hr : Covers r n) (hx : ∀ t ∈ xs, Good t)
    (bounds : D ≤ 32700 ∧ (b = 0 ∨ D+1 < b) ∧ b + width d ≤ (D+2)^2 ∧
      b ≤ l ∧ h ≤ b + width d ∧ l ≤ h ∧ 3 ≤ l ∧ n ≤ sq l ∧ h ≤ n ∧ 3000 < sq l)
    (calc_eq : ask b d D l h xs r = c) : wins l h = c := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := bounds
  exact (query hr a1 a2 a3 a4 a5 a6 a7 a8 a9 hx (.inr a10)).symm.trans calc_eq

-- Root hints are checked once, independently of the interval.
def roots : List (ℕ × ℕ) :=
  [(7,3), (7,4), (17,6), (17,11), (23,5), (23,18), (31,8), (31,23), (41,17), (41,24), (47,7),
   (47,40), (71,12), (71,59), (73,32), (73,41), (79,9), (79,70), (89,25), (89,64), (97,14), (97,83),
   (103,38), (103,65), (113,51), (113,62), (127,16), (127,111), (137,31), (137,106), (151,46),
   (151,105), (167,13), (167,154), (191,57), (191,134), (193,52), (193,141), (199,20), (199,179),
   (223,15), (223,208), (233,85), (233,148), (239,99), (239,140), (241,22), (241,219), (257,60),
   (257,197), (263,110), (263,153), (271,96), (271,175), (281,132), (281,149), (311,66), (311,245),
   (313,120), (313,193), (337,26), (337,311), (353,167), (353,186), (359,19), (359,340), (367,79),
   (367,288), (383,137), (383,246), (401,53), (401,348), (409,97), (409,312), (431,188), (431,243),
   (433,206), (433,227), (439,21), (439,418), (449,30), (449,419), (457,80), (457,377), (463,203),
   (463,260), (479,187), (479,292), (487,91), (487,396), (503,157), (503,346), (521,249), (521,272),
   (569,201), (569,368), (577,34), (577,543), (593,142), (593,451), (599,166), (599,433), (601,222),
   (601,379), (607,194), (607,413), (617,296), (617,321), (631,94), (631,537), (641,67), (641,574),
   (647,36), (647,611), (673,283), (673,390), (719,324), (719,395), (727,27), (727,700), (743,102),
   (743,641), (751,113), (751,638), (761,73), (761,688), (769,133), (769,636), (809,195), (809,614),
   (823,284), (823,539), (839,29), (839,810), (857,163), (857,694), (863,251), (863,612), (881,42),
   (881,839), (887,202), (887,685), (911,176), (911,735), (919,125), (919,794), (929,240),
   (929,689), (937,81), (937,856), (953,461), (953,492), (967,44), (967,923), (977,212), (977,765),
   (983,450), (983,533), (991,420), (991,571), (1009,439), (1009,570), (1031,473), (1031,558),
   (1033,404), (1033,629), (1039,409), (1039,630), (1049,365), (1049,684), (1063,122), (1063,941),
   (1087,33), (1087,1054), (1097,407), (1097,690), (1103,322), (1103,781), (1129,406), (1129,723),
   (1151,48), (1151,1103), (1153,198), (1153,955), (1193,307), (1193,886), (1201,336), (1201,865),
   (1217,591), (1217,626), (1223,35), (1223,1188), (1231,331), (1231,900), (1249,50), (1249,1199),
   (1279,229), (1279,1050), (1289,95), (1289,1194), (1297,210), (1297,1087), (1303,551), (1303,752),
   (1319,535), (1319,784), (1321,136), (1321,1185), (1327,255), (1327,1072), (1361,662), (1361,699),
   (1367,37), (1367,1330), (1399,650), (1399,749), (1409,209), (1409,1200), (1423,401), (1423,1022),
   (1433,584), (1433,849), (1439,527), (1439,912), (1447,258), (1447,1189), (1471,302), (1471,1169),
   (1481,144), (1481,1337), (1487,159), (1487,1328), (1489,382), (1489,1107), (1511,352),
   (1511,1159), (1543,606), (1543,937), (1553,189), (1553,1364), (1559,501), (1559,1058), (1567,56),
   (1567,1511), (1583,232), (1583,1351), (1601,718), (1601,883), (1607,150), (1607,1457),
   (1609,275), (1609,1334), (1657,343), (1657,1314), (1663,568), (1663,1095), (1697,109),
   (1697,1588), (1721,640), (1721,1081), (1753,679), (1753,1074), (1759,824), (1759,935),
   (1777,289), (1777,1488), (1783,158), (1783,1625), (1801,813), (1801,988), (1823,855), (1823,968),
   (1831,596), (1831,1235), (1847,43), (1847,1804), (1871,716), (1871,1155), (1873,544),
   (1873,1329), (1879,294), (1879,1585), (1889,115), (1889,1774), (1913,617), (1913,1296),
   (1951,517), (1951,1434), (1993,487), (1993,1506), (1999,562), (1999,1437), (2017,986),
   (2017,1031), (2039,701), (2039,1338), (2063,631), (2063,1432), (2081,266), (2081,1815),
   (2087,552), (2087,1535), (2089,656), (2089,1433), (2111,898), (2111,1213), (2113,172),
   (2113,1941), (2129,903), (2129,1226), (2137,364), (2137,1773), (2143,819), (2143,1324),
   (2153,848), (2153,1305), (2161,123), (2161,2038), (2207,47), (2207,2160), (2239,503),
   (2239,1736), (2273,278), (2273,1995), (2281,521), (2281,1760), (2287,471), (2287,1816),
   (2297,434), (2297,1863), (2311,68), (2311,2243), (2351,480), (2351,1871), (2377,129),
   (2377,2248), (2383,778), (2383,1605), (2393,1172), (2393,1221), (2399,49), (2399,2350),
   (2417,867), (2417,1550), (2423,740), (2423,1683), (2441,837), (2441,1604), (2447,579),
   (2447,1868), (2473,921), (2473,1552), (2503,1080), (2503,1423), (2521,1046), (2521,1475),
   (2543,353), (2543,2190), (2551,500), (2551,2051), (2591,72), (2591,2519), (2593,1271),
   (2593,1322), (2609,788), (2609,1821), (2617,707), (2617,1910), (2633,192), (2633,2441),
   (2647,300), (2647,2347), (2657,287), (2657,2370), (2663,350), (2663,2313), (2671,468),
   (2671,2203), (2687,831), (2687,1856), (2689,1163), (2689,1526), (2711,767), (2711,1944),
   (2713,1100), (2713,1613), (2719,215), (2719,2504), (2729,885), (2729,1844), (2753,1129),
   (2753,1624), (2767,510), (2767,2257), (2777,681), (2777,2096), (2791,948), (2791,1843),
   (2801,1374), (2801,1427), (2833,1105), (2833,1728), (2857,200), (2857,2657), (2879,985),
   (2879,1894), (2887,76), (2887,2811), (2897,369), (2897,2528), (2903,345), (2903,2558),
   (2927,426), (2927,2501), (2953,483), (2953,2470), (2969,553), (2969,2416), (2999,786),
   (2999,2213)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma valid : ∀ t ∈ roots, Good t := by decide +kernel

/- Outside the first window there is no need to generate all eight
   residue classes when building a divisor product. For a = 1 or 7 the
   j-th bit now represents the number 8*(b+j)+a. -/
def inverse8 (p : ℕ) := Nat.sub p (Nat.shiftRight (Nat.mul (Nat.mod p 8) p) 3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
def odds := eval% divisors.tail

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma parity_list : divisors = 2 :: odds := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
lemma rotations : ∀ p ∈ odds, 2 < p ∧ (8 * inverse8 p) % p = 1 % p := by
  decide +kernel

def spin (b a p : ℕ) :=
  Nat.shiftRight (brush p ((131072/p+1).log2+1)) (Nat.mod (Nat.add b (Nat.mul (inverse8 p) a)) p)

lemma spin_iff {b a p j : ℕ} (ok : 2 < p ∧ (8 * inverse8 p) % p = 1 % p)
    (hj : j < 131072) :
    (spin b a p).testBit j = true ↔ p ∣ (b+j)*8+a := by
  have pos : 0 < p := by omega
  have sm := Nat.mod_lt (b+inverse8 p*a) pos
  have hi : 131072 < p*(131072/p+1) := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have u : (b+inverse8 p*a)%p + j < p*(131072/p+2) := by rw [Nat.mul_succ]; omega
  have upper := u.trans_le (Nat.mul_le_mul_left p (Nat.succ_le_of_lt Nat.lt_log2_self))
  have inv : 8 * inverse8 p ≡ 1 [MOD p] := ok.2
  have equiv : 8 * ((b+inverse8 p*a)+j) ≡ (b+j)*8+a [MOD p] := by
    convert (inv.mul_right a).add_left ((b+j)*8) using 1 <;> ring
  change (brush p ((131072/p+1).log2+1) >>> ((b+inverse8 p*a)%p)).testBit j = true ↔ _
  rw [Nat.testBit_shiftRight, brush_iff pos, and_iff_left upper,
    ((Nat.mod_modEq (b+inverse8 p*a) p).add_right j).dvd_iff (dvd_refl p),
    ← equiv.dvd_iff (dvd_refl p)]
  constructor
  · exact fun h => dvd_mul_of_dvd_right h _
  · intro h
    have hv := dvd_mul_of_dvd_left h (inverse8 p)
    rw [mul_right_comm] at hv
    have hh := ((inv.mul_right (b+inverse8 p*a+j)).dvd_iff (dvd_refl p)).mp hv
    simpa using hh

def roll (b a D : ℕ) : List ℕ → ℕ :=
  List.rec 0 (fun p _ mask =>
    bif Nat.ble p (Nat.add D 1) then Nat.lor (spin b a p) mask else mask)

lemma roll_iff {b a D j : ℕ} (hj : j < 131072)
    (xs : List ℕ) (ok : ∀ p ∈ xs, 2 < p ∧ (8 * inverse8 p) % p = 1 % p) :
    (roll b a D xs).testBit j = true ↔
      ∃ p ∈ xs, p ≤ D+1 ∧ p ∣ (b+j)*8+a := by
  induction xs with
  | nil => simp [roll]
  | cons p xs ih =>
    have hp := ok p List.mem_cons_self
    specialize ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    change (bif Nat.ble p (D+1) then spin b a p ||| roll b a D xs
            else roll b a D xs).testBit j = true ↔ _
    simp only [branch, Nat.ble_eq]
    by_cases le : p ≤ D+1
    · rw [if_pos le, Nat.testBit_or, Bool.or_eq_true, spin_iff hp hj, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (hit | ⟨q,hq,all⟩)
        · exact ⟨p,.inl rfl,le,hit⟩
        · exact ⟨q,.inr hq,all⟩
      · rintro ⟨q,rfl|mem,lq,hit⟩
        · exact .inl hit
        · exact .inr ⟨q,mem,lq,hit⟩
    · rw [if_neg le, ih]
      constructor
      · rintro ⟨q,hq,all⟩
        exact ⟨q,List.mem_cons_of_mem _ hq,all⟩
      · rintro ⟨q,hq,all⟩
        rcases List.mem_cons.mp hq with e|mem
        · exact (le (e ▸ all.1)).elim
        · exact ⟨q,mem,all⟩

def ribbon (k a : ℕ) :=
  (2^131072 - 1) ^^^ (roll (k*131072) a (cutoff k) odds % 2^131072)

lemma ribbon_iff {k a : ℕ} (hk : 0 < k) (ku : k < 961) (ha : a = 1 ∨ a = 7) (j : ℕ) :
    (ribbon k a).testBit j = true ↔ j < 131072 ∧ ((k*131072+j)*8+a).Prime := by
  rw [ribbon, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hj : j < 131072
  · simp only [hj,decide_true,Bool.true_and,Bool.true_xor,Bool.not_eq_true',true_and,
      Bool.eq_false_iff]
    rw [Ne, roll_iff hj odds rotations]
    have lt : Nat.sqrt k < 31 := Nat.sqrt_lt.mpr ku
    have hi : k * 1048576 + 1048576 ≤ (cutoff k + 2)^2 := by
      have hh : k < (Nat.sqrt k + 1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt k
      unfold cutoff
      nlinarith
    have hd : cutoff k ≤ 32700 := by unfold cutoff; omega
    let x := (k*131072+j)*8+a
    have hx : cutoff k + 1 < x := by dsimp [x]; omega
    have up : x < (cutoff k + 2)^2 := by dsimp [x]; omega
    constructor
    · intro no
      by_contra np
      have sq := Nat.minFac_sq_le_self (show 0 < x by omega) np
      have pr := Nat.minFac_prime (show x ≠ 1 by omega)
      have sl : x.minFac < cutoff k + 2 :=
        (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (sq.trans_lt up)
      have dv := Nat.minFac_dvd x
      have mem : x.minFac ∈ divisors := (divisors_spec x.minFac).mpr
        ((small_spec _).mpr ⟨by omega, by simpa using pr⟩)
      rw [parity_list, List.mem_cons] at mem
      rcases mem with e|m
      · rw [e] at dv
        dsimp [x] at dv
        omega
      · exact no ⟨_,m,by omega,dv⟩
    · rintro pr ⟨p,mem,le,dv⟩
      have two := (rotations p mem).1
      exact Nat.not_prime_of_dvd_of_lt (show p ∣ x from dv) (by omega) (by omega) pr
  · simp [hj]

def roll8 (k a : ℕ) :=
  tree (fun i => Nat.add (Nat.mul i 8) a) 8 (k*131072) (ribbon k a)

lemma roll8_hits {k a q : ℕ} (hk : 0 < k) (ku : k < 961) (ha : a = 1 ∨ a = 7)
    (hq : q.Prime) :
    q ∣ roll8 k a ↔ k*W ≤ q ∧ q < (k+1)*W ∧ q%8 = a := by
  have hm : ribbon k a < 2^width 8 := by
    apply mask_bound
    intro i h
    exact ((ribbon_iff hk ku ha i).mp h).1
  rw [roll8, tree_dvd hq _ _ _ hm, show width 8 = 131072 by rfl]
  change (∃ i < 131072, (ribbon k a).testBit i = true ∧ q ∣ (k*131072+i)*8+a) ↔ _
  unfold W
  constructor
  · rintro ⟨i,_,hit,dv⟩
    have pr := ((ribbon_iff hk ku ha i).mp hit).2
    have e := (Nat.prime_dvd_prime_iff_eq hq pr).mp dv
    omega
  · rintro ⟨hb,hu,he⟩
    refine ⟨q/8-k*131072, by omega, ?_⟩
    have e : (k*131072+(q/8-k*131072))*8+a = q := by omega
    rw [ribbon_iff hk ku ha, e]
    exact ⟨⟨by omega,hq⟩,dvd_refl q⟩

def slim (k : ℕ) := if k == 0 then make 0 else roll8 k 1 * roll8 k 7

lemma slim_spec (k : ℕ) (hk : k < 961) : Band k (k+1) (slim k) := by
  by_cases h : k = 0
  · subst k
    rw [slim, if_pos (by rfl)]
    exact band_cell 0 hk
  have pos : 0 < k := by omega
  intro q hq
  rw [slim, if_neg (by simpa using h), hq.dvd_mul,
    roll8_hits pos hk (Or.inl rfl) hq, roll8_hits pos hk (Or.inr rfl) hq]
  tauto

lemma certify_slim {k u v : ℕ} (hk : k < 961) (hu : u = k+1) (e : v = slim k) :
    Band k u v := by
  rw [e,hu]; exact slim_spec k hk

/- In the range being counted, one prime table serves both to build the
   product and to filter the p-values. A single equality certifies both uses. -/
def stencil (k : ℕ) := tab (k*W) 11 (cutoff k)

lemma certify {k m v u : ℕ} (hk : k < 961) (hu : u = k+1)
    (e : m = stencil k) (hm : v = tree id 11 (k*W) (m &&& bal 11)) :
    Band k u v := by
  rw [hu, hm, e]
  exact band_cell k hk

def askFrom (b d m lo hi : ℕ) (xs : List (ℕ × ℕ)) (r : ℕ) :=
  let z := exclude m (strikeExtra b (width d) xs ||| (2^(lo-b)-1)) % 2^(hi-b)
  count d b z (r % tree sq d b z)

lemma reuse {r n k m l h c : ℕ} {xs : List (ℕ × ℕ)} (hr : Covers r n)
    (hx : ∀ t ∈ xs, Good t) (e : m = stencil k)
    (bounds : cutoff k ≤ 32700 ∧ (k*W = 0 ∨ cutoff k+1 < k*W) ∧
      k*W + width 11 ≤ (cutoff k+2)^2 ∧ k*W ≤ l ∧ h ≤ k*W + width 11 ∧ l ≤ h ∧
      3 ≤ l ∧ n ≤ sq l ∧ h ≤ n ∧ 3000 < sq l)
    (eq : askFrom (k*W) 11 m l h xs r = c) : wins l h = c := by
  rw [e] at eq
  exact piece hr hx bounds eq

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def tables : List ℕ := eval% (List.range' 238 72).map stencil

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def mats : List ℕ := eval% (List.range 310).map (fun k => if k < 238 then slim k else make k)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def big := eval% ((((((((mats[0]! * mats[1]!) * (mats[2]! * mats[3]!)) * ((mats[4]! * mats[5]!) * (mats[6]! * mats[7]!))) * (((mats[8]! * mats[9]!) * (mats[10]! * mats[11]!)) * ((mats[12]! * mats[13]!) * (mats[14]! * mats[15]!)))) * ((((mats[16]! * mats[17]!) * (mats[18]! * mats[19]!)) * ((mats[20]! * mats[21]!) * (mats[22]! * mats[23]!))) * (((mats[24]! * mats[25]!) * (mats[26]! * mats[27]!)) * ((mats[28]! * mats[29]!) * (mats[30]! * mats[31]!))))) * (((((mats[32]! * mats[33]!) * (mats[34]! * mats[35]!)) * ((mats[36]! * mats[37]!) * (mats[38]! * mats[39]!))) * (((mats[40]! * mats[41]!) * (mats[42]! * mats[43]!)) * ((mats[44]! * mats[45]!) * (mats[46]! * mats[47]!)))) * (((((mats[48]! * mats[49]!) * (mats[50]! * mats[51]!)) * ((mats[52]! * mats[53]!) * (mats[54]! * mats[55]!))) * (((mats[56]! * mats[57]!) * (mats[58]! * mats[59]!)) * ((mats[60]! * mats[61]!) * (mats[62]! * mats[63]!)))) * ((((mats[64]! * mats[65]!) * (mats[66]! * mats[67]!)) * ((mats[68]! * mats[69]!) * (mats[70]! * mats[71]!))) * (((mats[72]! * mats[73]!) * (mats[74]! * mats[75]!)) * ((mats[76]! * mats[77]!) * (mats[78]! * mats[79]!))))))) * ((((((mats[80]! * mats[81]!) * (mats[82]! * mats[83]!)) * ((mats[84]! * mats[85]!) * (mats[86]! * mats[87]!))) * (((mats[88]! * mats[89]!) * (mats[90]! * mats[91]!)) * ((mats[92]! * mats[93]!) * (mats[94]! * mats[95]!)))) * ((((mats[96]! * mats[97]!) * (mats[98]! * mats[99]!)) * ((mats[100]! * mats[101]!) * (mats[102]! * mats[103]!))) * (((mats[104]! * mats[105]!) * (mats[106]! * mats[107]!)) * ((mats[108]! * mats[109]!) * (mats[110]! * mats[111]!))))) * (((((mats[112]! * mats[113]!) * (mats[114]! * mats[115]!)) * ((mats[116]! * mats[117]!) * (mats[118]! * mats[119]!))) * (((mats[120]! * mats[121]!) * (mats[122]! * mats[123]!)) * ((mats[124]! * mats[125]!) * (mats[126]! * mats[127]!)))) * (((((mats[128]! * mats[129]!) * (mats[130]! * mats[131]!)) * ((mats[132]! * mats[133]!) * (mats[134]! * mats[135]!))) * (((mats[136]! * mats[137]!) * (mats[138]! * mats[139]!)) * ((mats[140]! * mats[141]!) * (mats[142]! * mats[143]!)))) * ((((mats[144]! * mats[145]!) * (mats[146]! * mats[147]!)) * ((mats[148]! * mats[149]!) * (mats[150]! * mats[151]!))) * (((mats[152]! * mats[153]!) * (mats[154]! * mats[155]!)) * ((mats[156]! * mats[157]!) * (mats[158]! * mats[159]!)))))))) * (((((((mats[160]! * mats[161]!) * (mats[162]! * mats[163]!)) * ((mats[164]! * mats[165]!) * (mats[166]! * mats[167]!))) * (((mats[168]! * mats[169]!) * (mats[170]! * mats[171]!)) * ((mats[172]! * mats[173]!) * (mats[174]! * mats[175]!)))) * ((((mats[176]! * mats[177]!) * (mats[178]! * mats[179]!)) * ((mats[180]! * mats[181]!) * (mats[182]! * mats[183]!))) * (((mats[184]! * mats[185]!) * (mats[186]! * mats[187]!)) * ((mats[188]! * mats[189]!) * (mats[190]! * mats[191]!))))) * (((((mats[192]! * mats[193]!) * (mats[194]! * mats[195]!)) * ((mats[196]! * mats[197]!) * (mats[198]! * mats[199]!))) * (((mats[200]! * mats[201]!) * (mats[202]! * mats[203]!)) * ((mats[204]! * mats[205]!) * (mats[206]! * mats[207]!)))) * (((((mats[208]! * mats[209]!) * (mats[210]! * mats[211]!)) * ((mats[212]! * mats[213]!) * (mats[214]! * mats[215]!))) * (((mats[216]! * mats[217]!) * (mats[218]! * mats[219]!)) * ((mats[220]! * mats[221]!) * (mats[222]! * mats[223]!)))) * (((mats[224]! * (mats[225]! * mats[226]!)) * ((mats[227]! * mats[228]!) * (mats[229]! * mats[230]!))) * ((mats[231]! * (mats[232]! * mats[233]!)) * ((mats[234]! * mats[235]!) * (mats[236]! * mats[237]!))))))) * ((((((mats[238]! * mats[239]!) * (mats[240]! * mats[241]!)) * ((mats[242]! * mats[243]!) * (mats[244]! * mats[245]!))) * (((mats[246]! * mats[247]!) * (mats[248]! * mats[249]!)) * ((mats[250]! * mats[251]!) * (mats[252]! * mats[253]!)))) * ((((mats[254]! * mats[255]!) * (mats[256]! * mats[257]!)) * ((mats[258]! * mats[259]!) * (mats[260]! * mats[261]!))) * (((mats[262]! * mats[263]!) * (mats[264]! * mats[265]!)) * ((mats[266]! * mats[267]!) * (mats[268]! * mats[269]!))))) * (((((mats[270]! * mats[271]!) * (mats[272]! * mats[273]!)) * ((mats[274]! * mats[275]!) * (mats[276]! * mats[277]!))) * (((mats[278]! * mats[279]!) * (mats[280]! * mats[281]!)) * ((mats[282]! * mats[283]!) * (mats[284]! * mats[285]!)))) * (((((mats[286]! * mats[287]!) * (mats[288]! * mats[289]!)) * ((mats[290]! * mats[291]!) * (mats[292]! * mats[293]!))) * (((mats[294]! * mats[295]!) * (mats[296]! * mats[297]!)) * ((mats[298]! * mats[299]!) * (mats[300]! * mats[301]!)))) * (((mats[302]! * mats[303]!) * (mats[304]! * mats[305]!)) * ((mats[306]! * mats[307]!) * (mats[308]! * mats[309]!))))))))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem interval : wins 250006016 324979200 = 334117 := by
  have first0 : Band 0 16 ((((mats[0]! * mats[1]!) * (mats[2]! * mats[3]!)) * ((mats[4]! * mats[5]!) * (mats[6]! * mats[7]!))) * (((mats[8]! * mats[9]!) * (mats[10]! * mats[11]!)) * ((mats[12]! * mats[13]!) * (mats[14]! * mats[15]!)))) := by
    have l0 : Band 0 1 mats[0]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l1 : Band 1 2 mats[1]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l2 : Band 2 3 mats[2]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l3 : Band 3 4 mats[3]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l4 : Band 4 5 mats[4]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l5 : Band 5 6 mats[5]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l6 : Band 6 7 mats[6]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l7 : Band 7 8 mats[7]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l8 : Band 8 9 mats[8]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l9 : Band 9 10 mats[9]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l10 : Band 10 11 mats[10]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l11 : Band 11 12 mats[11]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l12 : Band 12 13 mats[12]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l13 : Band 13 14 mats[13]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l14 : Band 14 15 mats[14]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l15 : Band 15 16 mats[15]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z0_2 := combine l0 l1 (by decide) (by decide) rfl
    have z2_4 := combine l2 l3 (by decide) (by decide) rfl
    have z0_4 := combine z0_2 z2_4 (by decide) (by decide) rfl
    have z4_6 := combine l4 l5 (by decide) (by decide) rfl
    have z6_8 := combine l6 l7 (by decide) (by decide) rfl
    have z4_8 := combine z4_6 z6_8 (by decide) (by decide) rfl
    have z0_8 := combine z0_4 z4_8 (by decide) (by decide) rfl
    have z8_10 := combine l8 l9 (by decide) (by decide) rfl
    have z10_12 := combine l10 l11 (by decide) (by decide) rfl
    have z8_12 := combine z8_10 z10_12 (by decide) (by decide) rfl
    have z12_14 := combine l12 l13 (by decide) (by decide) rfl
    have z14_16 := combine l14 l15 (by decide) (by decide) rfl
    have z12_16 := combine z12_14 z14_16 (by decide) (by decide) rfl
    have z8_16 := combine z8_12 z12_16 (by decide) (by decide) rfl
    have z0_16 := combine z0_8 z8_16 (by decide) (by decide) rfl
    exact z0_16

  have first16 : Band 16 32 ((((mats[16]! * mats[17]!) * (mats[18]! * mats[19]!)) * ((mats[20]! * mats[21]!) * (mats[22]! * mats[23]!))) * (((mats[24]! * mats[25]!) * (mats[26]! * mats[27]!)) * ((mats[28]! * mats[29]!) * (mats[30]! * mats[31]!)))) := by
    have l16 : Band 16 17 mats[16]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l17 : Band 17 18 mats[17]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l18 : Band 18 19 mats[18]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l19 : Band 19 20 mats[19]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l20 : Band 20 21 mats[20]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l21 : Band 21 22 mats[21]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l22 : Band 22 23 mats[22]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l23 : Band 23 24 mats[23]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l24 : Band 24 25 mats[24]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l25 : Band 25 26 mats[25]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l26 : Band 26 27 mats[26]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l27 : Band 27 28 mats[27]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l28 : Band 28 29 mats[28]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l29 : Band 29 30 mats[29]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l30 : Band 30 31 mats[30]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l31 : Band 31 32 mats[31]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z16_18 := combine l16 l17 (by decide) (by decide) rfl
    have z18_20 := combine l18 l19 (by decide) (by decide) rfl
    have z16_20 := combine z16_18 z18_20 (by decide) (by decide) rfl
    have z20_22 := combine l20 l21 (by decide) (by decide) rfl
    have z22_24 := combine l22 l23 (by decide) (by decide) rfl
    have z20_24 := combine z20_22 z22_24 (by decide) (by decide) rfl
    have z16_24 := combine z16_20 z20_24 (by decide) (by decide) rfl
    have z24_26 := combine l24 l25 (by decide) (by decide) rfl
    have z26_28 := combine l26 l27 (by decide) (by decide) rfl
    have z24_28 := combine z24_26 z26_28 (by decide) (by decide) rfl
    have z28_30 := combine l28 l29 (by decide) (by decide) rfl
    have z30_32 := combine l30 l31 (by decide) (by decide) rfl
    have z28_32 := combine z28_30 z30_32 (by decide) (by decide) rfl
    have z24_32 := combine z24_28 z28_32 (by decide) (by decide) rfl
    have z16_32 := combine z16_24 z24_32 (by decide) (by decide) rfl
    exact z16_32

  have first32 : Band 32 48 ((((mats[32]! * mats[33]!) * (mats[34]! * mats[35]!)) * ((mats[36]! * mats[37]!) * (mats[38]! * mats[39]!))) * (((mats[40]! * mats[41]!) * (mats[42]! * mats[43]!)) * ((mats[44]! * mats[45]!) * (mats[46]! * mats[47]!)))) := by
    have l32 : Band 32 33 mats[32]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l33 : Band 33 34 mats[33]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l34 : Band 34 35 mats[34]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l35 : Band 35 36 mats[35]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l36 : Band 36 37 mats[36]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l37 : Band 37 38 mats[37]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l38 : Band 38 39 mats[38]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l39 : Band 39 40 mats[39]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l40 : Band 40 41 mats[40]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l41 : Band 41 42 mats[41]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l42 : Band 42 43 mats[42]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l43 : Band 43 44 mats[43]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l44 : Band 44 45 mats[44]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l45 : Band 45 46 mats[45]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l46 : Band 46 47 mats[46]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l47 : Band 47 48 mats[47]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z32_34 := combine l32 l33 (by decide) (by decide) rfl
    have z34_36 := combine l34 l35 (by decide) (by decide) rfl
    have z32_36 := combine z32_34 z34_36 (by decide) (by decide) rfl
    have z36_38 := combine l36 l37 (by decide) (by decide) rfl
    have z38_40 := combine l38 l39 (by decide) (by decide) rfl
    have z36_40 := combine z36_38 z38_40 (by decide) (by decide) rfl
    have z32_40 := combine z32_36 z36_40 (by decide) (by decide) rfl
    have z40_42 := combine l40 l41 (by decide) (by decide) rfl
    have z42_44 := combine l42 l43 (by decide) (by decide) rfl
    have z40_44 := combine z40_42 z42_44 (by decide) (by decide) rfl
    have z44_46 := combine l44 l45 (by decide) (by decide) rfl
    have z46_48 := combine l46 l47 (by decide) (by decide) rfl
    have z44_48 := combine z44_46 z46_48 (by decide) (by decide) rfl
    have z40_48 := combine z40_44 z44_48 (by decide) (by decide) rfl
    have z32_48 := combine z32_40 z40_48 (by decide) (by decide) rfl
    exact z32_48

  have first48 : Band 48 64 ((((mats[48]! * mats[49]!) * (mats[50]! * mats[51]!)) * ((mats[52]! * mats[53]!) * (mats[54]! * mats[55]!))) * (((mats[56]! * mats[57]!) * (mats[58]! * mats[59]!)) * ((mats[60]! * mats[61]!) * (mats[62]! * mats[63]!)))) := by
    have l48 : Band 48 49 mats[48]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l49 : Band 49 50 mats[49]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l50 : Band 50 51 mats[50]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l51 : Band 51 52 mats[51]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l52 : Band 52 53 mats[52]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l53 : Band 53 54 mats[53]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l54 : Band 54 55 mats[54]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l55 : Band 55 56 mats[55]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l56 : Band 56 57 mats[56]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l57 : Band 57 58 mats[57]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l58 : Band 58 59 mats[58]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l59 : Band 59 60 mats[59]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l60 : Band 60 61 mats[60]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l61 : Band 61 62 mats[61]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l62 : Band 62 63 mats[62]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l63 : Band 63 64 mats[63]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z48_50 := combine l48 l49 (by decide) (by decide) rfl
    have z50_52 := combine l50 l51 (by decide) (by decide) rfl
    have z48_52 := combine z48_50 z50_52 (by decide) (by decide) rfl
    have z52_54 := combine l52 l53 (by decide) (by decide) rfl
    have z54_56 := combine l54 l55 (by decide) (by decide) rfl
    have z52_56 := combine z52_54 z54_56 (by decide) (by decide) rfl
    have z48_56 := combine z48_52 z52_56 (by decide) (by decide) rfl
    have z56_58 := combine l56 l57 (by decide) (by decide) rfl
    have z58_60 := combine l58 l59 (by decide) (by decide) rfl
    have z56_60 := combine z56_58 z58_60 (by decide) (by decide) rfl
    have z60_62 := combine l60 l61 (by decide) (by decide) rfl
    have z62_64 := combine l62 l63 (by decide) (by decide) rfl
    have z60_64 := combine z60_62 z62_64 (by decide) (by decide) rfl
    have z56_64 := combine z56_60 z60_64 (by decide) (by decide) rfl
    have z48_64 := combine z48_56 z56_64 (by decide) (by decide) rfl
    exact z48_64

  have first64 : Band 64 80 ((((mats[64]! * mats[65]!) * (mats[66]! * mats[67]!)) * ((mats[68]! * mats[69]!) * (mats[70]! * mats[71]!))) * (((mats[72]! * mats[73]!) * (mats[74]! * mats[75]!)) * ((mats[76]! * mats[77]!) * (mats[78]! * mats[79]!)))) := by
    have l64 : Band 64 65 mats[64]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l65 : Band 65 66 mats[65]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l66 : Band 66 67 mats[66]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l67 : Band 67 68 mats[67]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l68 : Band 68 69 mats[68]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l69 : Band 69 70 mats[69]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l70 : Band 70 71 mats[70]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l71 : Band 71 72 mats[71]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l72 : Band 72 73 mats[72]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l73 : Band 73 74 mats[73]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l74 : Band 74 75 mats[74]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l75 : Band 75 76 mats[75]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l76 : Band 76 77 mats[76]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l77 : Band 77 78 mats[77]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l78 : Band 78 79 mats[78]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l79 : Band 79 80 mats[79]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z64_66 := combine l64 l65 (by decide) (by decide) rfl
    have z66_68 := combine l66 l67 (by decide) (by decide) rfl
    have z64_68 := combine z64_66 z66_68 (by decide) (by decide) rfl
    have z68_70 := combine l68 l69 (by decide) (by decide) rfl
    have z70_72 := combine l70 l71 (by decide) (by decide) rfl
    have z68_72 := combine z68_70 z70_72 (by decide) (by decide) rfl
    have z64_72 := combine z64_68 z68_72 (by decide) (by decide) rfl
    have z72_74 := combine l72 l73 (by decide) (by decide) rfl
    have z74_76 := combine l74 l75 (by decide) (by decide) rfl
    have z72_76 := combine z72_74 z74_76 (by decide) (by decide) rfl
    have z76_78 := combine l76 l77 (by decide) (by decide) rfl
    have z78_80 := combine l78 l79 (by decide) (by decide) rfl
    have z76_80 := combine z76_78 z78_80 (by decide) (by decide) rfl
    have z72_80 := combine z72_76 z76_80 (by decide) (by decide) rfl
    have z64_80 := combine z64_72 z72_80 (by decide) (by decide) rfl
    exact z64_80

  have first80 : Band 80 96 ((((mats[80]! * mats[81]!) * (mats[82]! * mats[83]!)) * ((mats[84]! * mats[85]!) * (mats[86]! * mats[87]!))) * (((mats[88]! * mats[89]!) * (mats[90]! * mats[91]!)) * ((mats[92]! * mats[93]!) * (mats[94]! * mats[95]!)))) := by
    have l80 : Band 80 81 mats[80]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l81 : Band 81 82 mats[81]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l82 : Band 82 83 mats[82]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l83 : Band 83 84 mats[83]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l84 : Band 84 85 mats[84]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l85 : Band 85 86 mats[85]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l86 : Band 86 87 mats[86]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l87 : Band 87 88 mats[87]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l88 : Band 88 89 mats[88]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l89 : Band 89 90 mats[89]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l90 : Band 90 91 mats[90]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l91 : Band 91 92 mats[91]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l92 : Band 92 93 mats[92]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l93 : Band 93 94 mats[93]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l94 : Band 94 95 mats[94]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l95 : Band 95 96 mats[95]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z80_82 := combine l80 l81 (by decide) (by decide) rfl
    have z82_84 := combine l82 l83 (by decide) (by decide) rfl
    have z80_84 := combine z80_82 z82_84 (by decide) (by decide) rfl
    have z84_86 := combine l84 l85 (by decide) (by decide) rfl
    have z86_88 := combine l86 l87 (by decide) (by decide) rfl
    have z84_88 := combine z84_86 z86_88 (by decide) (by decide) rfl
    have z80_88 := combine z80_84 z84_88 (by decide) (by decide) rfl
    have z88_90 := combine l88 l89 (by decide) (by decide) rfl
    have z90_92 := combine l90 l91 (by decide) (by decide) rfl
    have z88_92 := combine z88_90 z90_92 (by decide) (by decide) rfl
    have z92_94 := combine l92 l93 (by decide) (by decide) rfl
    have z94_96 := combine l94 l95 (by decide) (by decide) rfl
    have z92_96 := combine z92_94 z94_96 (by decide) (by decide) rfl
    have z88_96 := combine z88_92 z92_96 (by decide) (by decide) rfl
    have z80_96 := combine z80_88 z88_96 (by decide) (by decide) rfl
    exact z80_96

  have first96 : Band 96 112 ((((mats[96]! * mats[97]!) * (mats[98]! * mats[99]!)) * ((mats[100]! * mats[101]!) * (mats[102]! * mats[103]!))) * (((mats[104]! * mats[105]!) * (mats[106]! * mats[107]!)) * ((mats[108]! * mats[109]!) * (mats[110]! * mats[111]!)))) := by
    have l96 : Band 96 97 mats[96]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l97 : Band 97 98 mats[97]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l98 : Band 98 99 mats[98]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l99 : Band 99 100 mats[99]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l100 : Band 100 101 mats[100]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l101 : Band 101 102 mats[101]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l102 : Band 102 103 mats[102]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l103 : Band 103 104 mats[103]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l104 : Band 104 105 mats[104]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l105 : Band 105 106 mats[105]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l106 : Band 106 107 mats[106]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l107 : Band 107 108 mats[107]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l108 : Band 108 109 mats[108]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l109 : Band 109 110 mats[109]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l110 : Band 110 111 mats[110]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l111 : Band 111 112 mats[111]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z96_98 := combine l96 l97 (by decide) (by decide) rfl
    have z98_100 := combine l98 l99 (by decide) (by decide) rfl
    have z96_100 := combine z96_98 z98_100 (by decide) (by decide) rfl
    have z100_102 := combine l100 l101 (by decide) (by decide) rfl
    have z102_104 := combine l102 l103 (by decide) (by decide) rfl
    have z100_104 := combine z100_102 z102_104 (by decide) (by decide) rfl
    have z96_104 := combine z96_100 z100_104 (by decide) (by decide) rfl
    have z104_106 := combine l104 l105 (by decide) (by decide) rfl
    have z106_108 := combine l106 l107 (by decide) (by decide) rfl
    have z104_108 := combine z104_106 z106_108 (by decide) (by decide) rfl
    have z108_110 := combine l108 l109 (by decide) (by decide) rfl
    have z110_112 := combine l110 l111 (by decide) (by decide) rfl
    have z108_112 := combine z108_110 z110_112 (by decide) (by decide) rfl
    have z104_112 := combine z104_108 z108_112 (by decide) (by decide) rfl
    have z96_112 := combine z96_104 z104_112 (by decide) (by decide) rfl
    exact z96_112

  have first112 : Band 112 128 ((((mats[112]! * mats[113]!) * (mats[114]! * mats[115]!)) * ((mats[116]! * mats[117]!) * (mats[118]! * mats[119]!))) * (((mats[120]! * mats[121]!) * (mats[122]! * mats[123]!)) * ((mats[124]! * mats[125]!) * (mats[126]! * mats[127]!)))) := by
    have l112 : Band 112 113 mats[112]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l113 : Band 113 114 mats[113]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l114 : Band 114 115 mats[114]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l115 : Band 115 116 mats[115]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l116 : Band 116 117 mats[116]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l117 : Band 117 118 mats[117]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l118 : Band 118 119 mats[118]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l119 : Band 119 120 mats[119]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l120 : Band 120 121 mats[120]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l121 : Band 121 122 mats[121]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l122 : Band 122 123 mats[122]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l123 : Band 123 124 mats[123]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l124 : Band 124 125 mats[124]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l125 : Band 125 126 mats[125]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l126 : Band 126 127 mats[126]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l127 : Band 127 128 mats[127]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z112_114 := combine l112 l113 (by decide) (by decide) rfl
    have z114_116 := combine l114 l115 (by decide) (by decide) rfl
    have z112_116 := combine z112_114 z114_116 (by decide) (by decide) rfl
    have z116_118 := combine l116 l117 (by decide) (by decide) rfl
    have z118_120 := combine l118 l119 (by decide) (by decide) rfl
    have z116_120 := combine z116_118 z118_120 (by decide) (by decide) rfl
    have z112_120 := combine z112_116 z116_120 (by decide) (by decide) rfl
    have z120_122 := combine l120 l121 (by decide) (by decide) rfl
    have z122_124 := combine l122 l123 (by decide) (by decide) rfl
    have z120_124 := combine z120_122 z122_124 (by decide) (by decide) rfl
    have z124_126 := combine l124 l125 (by decide) (by decide) rfl
    have z126_128 := combine l126 l127 (by decide) (by decide) rfl
    have z124_128 := combine z124_126 z126_128 (by decide) (by decide) rfl
    have z120_128 := combine z120_124 z124_128 (by decide) (by decide) rfl
    have z112_128 := combine z112_120 z120_128 (by decide) (by decide) rfl
    exact z112_128

  have first128 : Band 128 144 ((((mats[128]! * mats[129]!) * (mats[130]! * mats[131]!)) * ((mats[132]! * mats[133]!) * (mats[134]! * mats[135]!))) * (((mats[136]! * mats[137]!) * (mats[138]! * mats[139]!)) * ((mats[140]! * mats[141]!) * (mats[142]! * mats[143]!)))) := by
    have l128 : Band 128 129 mats[128]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l129 : Band 129 130 mats[129]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l130 : Band 130 131 mats[130]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l131 : Band 131 132 mats[131]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l132 : Band 132 133 mats[132]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l133 : Band 133 134 mats[133]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l134 : Band 134 135 mats[134]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l135 : Band 135 136 mats[135]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l136 : Band 136 137 mats[136]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l137 : Band 137 138 mats[137]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l138 : Band 138 139 mats[138]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l139 : Band 139 140 mats[139]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l140 : Band 140 141 mats[140]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l141 : Band 141 142 mats[141]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l142 : Band 142 143 mats[142]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l143 : Band 143 144 mats[143]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z128_130 := combine l128 l129 (by decide) (by decide) rfl
    have z130_132 := combine l130 l131 (by decide) (by decide) rfl
    have z128_132 := combine z128_130 z130_132 (by decide) (by decide) rfl
    have z132_134 := combine l132 l133 (by decide) (by decide) rfl
    have z134_136 := combine l134 l135 (by decide) (by decide) rfl
    have z132_136 := combine z132_134 z134_136 (by decide) (by decide) rfl
    have z128_136 := combine z128_132 z132_136 (by decide) (by decide) rfl
    have z136_138 := combine l136 l137 (by decide) (by decide) rfl
    have z138_140 := combine l138 l139 (by decide) (by decide) rfl
    have z136_140 := combine z136_138 z138_140 (by decide) (by decide) rfl
    have z140_142 := combine l140 l141 (by decide) (by decide) rfl
    have z142_144 := combine l142 l143 (by decide) (by decide) rfl
    have z140_144 := combine z140_142 z142_144 (by decide) (by decide) rfl
    have z136_144 := combine z136_140 z140_144 (by decide) (by decide) rfl
    have z128_144 := combine z128_136 z136_144 (by decide) (by decide) rfl
    exact z128_144

  have first144 : Band 144 160 ((((mats[144]! * mats[145]!) * (mats[146]! * mats[147]!)) * ((mats[148]! * mats[149]!) * (mats[150]! * mats[151]!))) * (((mats[152]! * mats[153]!) * (mats[154]! * mats[155]!)) * ((mats[156]! * mats[157]!) * (mats[158]! * mats[159]!)))) := by
    have l144 : Band 144 145 mats[144]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l145 : Band 145 146 mats[145]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l146 : Band 146 147 mats[146]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l147 : Band 147 148 mats[147]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l148 : Band 148 149 mats[148]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l149 : Band 149 150 mats[149]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l150 : Band 150 151 mats[150]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l151 : Band 151 152 mats[151]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l152 : Band 152 153 mats[152]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l153 : Band 153 154 mats[153]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l154 : Band 154 155 mats[154]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l155 : Band 155 156 mats[155]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l156 : Band 156 157 mats[156]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l157 : Band 157 158 mats[157]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l158 : Band 158 159 mats[158]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l159 : Band 159 160 mats[159]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z144_146 := combine l144 l145 (by decide) (by decide) rfl
    have z146_148 := combine l146 l147 (by decide) (by decide) rfl
    have z144_148 := combine z144_146 z146_148 (by decide) (by decide) rfl
    have z148_150 := combine l148 l149 (by decide) (by decide) rfl
    have z150_152 := combine l150 l151 (by decide) (by decide) rfl
    have z148_152 := combine z148_150 z150_152 (by decide) (by decide) rfl
    have z144_152 := combine z144_148 z148_152 (by decide) (by decide) rfl
    have z152_154 := combine l152 l153 (by decide) (by decide) rfl
    have z154_156 := combine l154 l155 (by decide) (by decide) rfl
    have z152_156 := combine z152_154 z154_156 (by decide) (by decide) rfl
    have z156_158 := combine l156 l157 (by decide) (by decide) rfl
    have z158_160 := combine l158 l159 (by decide) (by decide) rfl
    have z156_160 := combine z156_158 z158_160 (by decide) (by decide) rfl
    have z152_160 := combine z152_156 z156_160 (by decide) (by decide) rfl
    have z144_160 := combine z144_152 z152_160 (by decide) (by decide) rfl
    exact z144_160

  have first160 : Band 160 176 ((((mats[160]! * mats[161]!) * (mats[162]! * mats[163]!)) * ((mats[164]! * mats[165]!) * (mats[166]! * mats[167]!))) * (((mats[168]! * mats[169]!) * (mats[170]! * mats[171]!)) * ((mats[172]! * mats[173]!) * (mats[174]! * mats[175]!)))) := by
    have l160 : Band 160 161 mats[160]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l161 : Band 161 162 mats[161]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l162 : Band 162 163 mats[162]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l163 : Band 163 164 mats[163]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l164 : Band 164 165 mats[164]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l165 : Band 165 166 mats[165]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l166 : Band 166 167 mats[166]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l167 : Band 167 168 mats[167]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l168 : Band 168 169 mats[168]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l169 : Band 169 170 mats[169]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l170 : Band 170 171 mats[170]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l171 : Band 171 172 mats[171]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l172 : Band 172 173 mats[172]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l173 : Band 173 174 mats[173]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l174 : Band 174 175 mats[174]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l175 : Band 175 176 mats[175]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z160_162 := combine l160 l161 (by decide) (by decide) rfl
    have z162_164 := combine l162 l163 (by decide) (by decide) rfl
    have z160_164 := combine z160_162 z162_164 (by decide) (by decide) rfl
    have z164_166 := combine l164 l165 (by decide) (by decide) rfl
    have z166_168 := combine l166 l167 (by decide) (by decide) rfl
    have z164_168 := combine z164_166 z166_168 (by decide) (by decide) rfl
    have z160_168 := combine z160_164 z164_168 (by decide) (by decide) rfl
    have z168_170 := combine l168 l169 (by decide) (by decide) rfl
    have z170_172 := combine l170 l171 (by decide) (by decide) rfl
    have z168_172 := combine z168_170 z170_172 (by decide) (by decide) rfl
    have z172_174 := combine l172 l173 (by decide) (by decide) rfl
    have z174_176 := combine l174 l175 (by decide) (by decide) rfl
    have z172_176 := combine z172_174 z174_176 (by decide) (by decide) rfl
    have z168_176 := combine z168_172 z172_176 (by decide) (by decide) rfl
    have z160_176 := combine z160_168 z168_176 (by decide) (by decide) rfl
    exact z160_176

  have first176 : Band 176 192 ((((mats[176]! * mats[177]!) * (mats[178]! * mats[179]!)) * ((mats[180]! * mats[181]!) * (mats[182]! * mats[183]!))) * (((mats[184]! * mats[185]!) * (mats[186]! * mats[187]!)) * ((mats[188]! * mats[189]!) * (mats[190]! * mats[191]!)))) := by
    have l176 : Band 176 177 mats[176]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l177 : Band 177 178 mats[177]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l178 : Band 178 179 mats[178]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l179 : Band 179 180 mats[179]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l180 : Band 180 181 mats[180]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l181 : Band 181 182 mats[181]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l182 : Band 182 183 mats[182]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l183 : Band 183 184 mats[183]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l184 : Band 184 185 mats[184]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l185 : Band 185 186 mats[185]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l186 : Band 186 187 mats[186]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l187 : Band 187 188 mats[187]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l188 : Band 188 189 mats[188]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l189 : Band 189 190 mats[189]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l190 : Band 190 191 mats[190]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l191 : Band 191 192 mats[191]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z176_178 := combine l176 l177 (by decide) (by decide) rfl
    have z178_180 := combine l178 l179 (by decide) (by decide) rfl
    have z176_180 := combine z176_178 z178_180 (by decide) (by decide) rfl
    have z180_182 := combine l180 l181 (by decide) (by decide) rfl
    have z182_184 := combine l182 l183 (by decide) (by decide) rfl
    have z180_184 := combine z180_182 z182_184 (by decide) (by decide) rfl
    have z176_184 := combine z176_180 z180_184 (by decide) (by decide) rfl
    have z184_186 := combine l184 l185 (by decide) (by decide) rfl
    have z186_188 := combine l186 l187 (by decide) (by decide) rfl
    have z184_188 := combine z184_186 z186_188 (by decide) (by decide) rfl
    have z188_190 := combine l188 l189 (by decide) (by decide) rfl
    have z190_192 := combine l190 l191 (by decide) (by decide) rfl
    have z188_192 := combine z188_190 z190_192 (by decide) (by decide) rfl
    have z184_192 := combine z184_188 z188_192 (by decide) (by decide) rfl
    have z176_192 := combine z176_184 z184_192 (by decide) (by decide) rfl
    exact z176_192

  have first192 : Band 192 208 ((((mats[192]! * mats[193]!) * (mats[194]! * mats[195]!)) * ((mats[196]! * mats[197]!) * (mats[198]! * mats[199]!))) * (((mats[200]! * mats[201]!) * (mats[202]! * mats[203]!)) * ((mats[204]! * mats[205]!) * (mats[206]! * mats[207]!)))) := by
    have l192 : Band 192 193 mats[192]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l193 : Band 193 194 mats[193]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l194 : Band 194 195 mats[194]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l195 : Band 195 196 mats[195]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l196 : Band 196 197 mats[196]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l197 : Band 197 198 mats[197]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l198 : Band 198 199 mats[198]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l199 : Band 199 200 mats[199]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l200 : Band 200 201 mats[200]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l201 : Band 201 202 mats[201]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l202 : Band 202 203 mats[202]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l203 : Band 203 204 mats[203]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l204 : Band 204 205 mats[204]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l205 : Band 205 206 mats[205]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l206 : Band 206 207 mats[206]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l207 : Band 207 208 mats[207]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z192_194 := combine l192 l193 (by decide) (by decide) rfl
    have z194_196 := combine l194 l195 (by decide) (by decide) rfl
    have z192_196 := combine z192_194 z194_196 (by decide) (by decide) rfl
    have z196_198 := combine l196 l197 (by decide) (by decide) rfl
    have z198_200 := combine l198 l199 (by decide) (by decide) rfl
    have z196_200 := combine z196_198 z198_200 (by decide) (by decide) rfl
    have z192_200 := combine z192_196 z196_200 (by decide) (by decide) rfl
    have z200_202 := combine l200 l201 (by decide) (by decide) rfl
    have z202_204 := combine l202 l203 (by decide) (by decide) rfl
    have z200_204 := combine z200_202 z202_204 (by decide) (by decide) rfl
    have z204_206 := combine l204 l205 (by decide) (by decide) rfl
    have z206_208 := combine l206 l207 (by decide) (by decide) rfl
    have z204_208 := combine z204_206 z206_208 (by decide) (by decide) rfl
    have z200_208 := combine z200_204 z204_208 (by decide) (by decide) rfl
    have z192_208 := combine z192_200 z200_208 (by decide) (by decide) rfl
    exact z192_208

  have first208 : Band 208 224 ((((mats[208]! * mats[209]!) * (mats[210]! * mats[211]!)) * ((mats[212]! * mats[213]!) * (mats[214]! * mats[215]!))) * (((mats[216]! * mats[217]!) * (mats[218]! * mats[219]!)) * ((mats[220]! * mats[221]!) * (mats[222]! * mats[223]!)))) := by
    have l208 : Band 208 209 mats[208]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l209 : Band 209 210 mats[209]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l210 : Band 210 211 mats[210]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l211 : Band 211 212 mats[211]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l212 : Band 212 213 mats[212]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l213 : Band 213 214 mats[213]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l214 : Band 214 215 mats[214]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l215 : Band 215 216 mats[215]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l216 : Band 216 217 mats[216]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l217 : Band 217 218 mats[217]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l218 : Band 218 219 mats[218]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l219 : Band 219 220 mats[219]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l220 : Band 220 221 mats[220]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l221 : Band 221 222 mats[221]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l222 : Band 222 223 mats[222]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l223 : Band 223 224 mats[223]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z208_210 := combine l208 l209 (by decide) (by decide) rfl
    have z210_212 := combine l210 l211 (by decide) (by decide) rfl
    have z208_212 := combine z208_210 z210_212 (by decide) (by decide) rfl
    have z212_214 := combine l212 l213 (by decide) (by decide) rfl
    have z214_216 := combine l214 l215 (by decide) (by decide) rfl
    have z212_216 := combine z212_214 z214_216 (by decide) (by decide) rfl
    have z208_216 := combine z208_212 z212_216 (by decide) (by decide) rfl
    have z216_218 := combine l216 l217 (by decide) (by decide) rfl
    have z218_220 := combine l218 l219 (by decide) (by decide) rfl
    have z216_220 := combine z216_218 z218_220 (by decide) (by decide) rfl
    have z220_222 := combine l220 l221 (by decide) (by decide) rfl
    have z222_224 := combine l222 l223 (by decide) (by decide) rfl
    have z220_224 := combine z220_222 z222_224 (by decide) (by decide) rfl
    have z216_224 := combine z216_220 z220_224 (by decide) (by decide) rfl
    have z208_224 := combine z208_216 z216_224 (by decide) (by decide) rfl
    exact z208_224

  have first224 : Band 224 238 (((mats[224]! * (mats[225]! * mats[226]!)) * ((mats[227]! * mats[228]!) * (mats[229]! * mats[230]!))) * ((mats[231]! * (mats[232]! * mats[233]!)) * ((mats[234]! * mats[235]!) * (mats[236]! * mats[237]!)))) := by
    have l224 : Band 224 225 mats[224]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l225 : Band 225 226 mats[225]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l226 : Band 226 227 mats[226]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l227 : Band 227 228 mats[227]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l228 : Band 228 229 mats[228]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l229 : Band 229 230 mats[229]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l230 : Band 230 231 mats[230]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l231 : Band 231 232 mats[231]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l232 : Band 232 233 mats[232]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l233 : Band 233 234 mats[233]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l234 : Band 234 235 mats[234]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l235 : Band 235 236 mats[235]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l236 : Band 236 237 mats[236]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have l237 : Band 237 238 mats[237]! := certify_slim (by decide) (by decide) (by decide +kernel)
    have z225_227 := combine l225 l226 (by decide) (by decide) rfl
    have z224_227 := combine l224 z225_227 (by decide) (by decide) rfl
    have z227_229 := combine l227 l228 (by decide) (by decide) rfl
    have z229_231 := combine l229 l230 (by decide) (by decide) rfl
    have z227_231 := combine z227_229 z229_231 (by decide) (by decide) rfl
    have z224_231 := combine z224_227 z227_231 (by decide) (by decide) rfl
    have z232_234 := combine l232 l233 (by decide) (by decide) rfl
    have z231_234 := combine l231 z232_234 (by decide) (by decide) rfl
    have z234_236 := combine l234 l235 (by decide) (by decide) rfl
    have z236_238 := combine l236 l237 (by decide) (by decide) rfl
    have z234_238 := combine z234_236 z236_238 (by decide) (by decide) rfl
    have z231_238 := combine z231_234 z234_238 (by decide) (by decide) rfl
    have z224_238 := combine z224_231 z231_238 (by decide) (by decide) rfl
    exact z224_238

  have t238 : tables[0]! = stencil 238 := by decide +kernel
  have l238 : Band 238 239 mats[238]! := certify (by decide) (by decide) t238 (by decide +kernel)
  have t239 : tables[1]! = stencil 239 := by decide +kernel
  have l239 : Band 239 240 mats[239]! := certify (by decide) (by decide) t239 (by decide +kernel)
  have t240 : tables[2]! = stencil 240 := by decide +kernel
  have l240 : Band 240 241 mats[240]! := certify (by decide) (by decide) t240 (by decide +kernel)
  have t241 : tables[3]! = stencil 241 := by decide +kernel
  have l241 : Band 241 242 mats[241]! := certify (by decide) (by decide) t241 (by decide +kernel)
  have t242 : tables[4]! = stencil 242 := by decide +kernel
  have l242 : Band 242 243 mats[242]! := certify (by decide) (by decide) t242 (by decide +kernel)
  have t243 : tables[5]! = stencil 243 := by decide +kernel
  have l243 : Band 243 244 mats[243]! := certify (by decide) (by decide) t243 (by decide +kernel)
  have t244 : tables[6]! = stencil 244 := by decide +kernel
  have l244 : Band 244 245 mats[244]! := certify (by decide) (by decide) t244 (by decide +kernel)
  have t245 : tables[7]! = stencil 245 := by decide +kernel
  have l245 : Band 245 246 mats[245]! := certify (by decide) (by decide) t245 (by decide +kernel)
  have t246 : tables[8]! = stencil 246 := by decide +kernel
  have l246 : Band 246 247 mats[246]! := certify (by decide) (by decide) t246 (by decide +kernel)
  have t247 : tables[9]! = stencil 247 := by decide +kernel
  have l247 : Band 247 248 mats[247]! := certify (by decide) (by decide) t247 (by decide +kernel)
  have t248 : tables[10]! = stencil 248 := by decide +kernel
  have l248 : Band 248 249 mats[248]! := certify (by decide) (by decide) t248 (by decide +kernel)
  have t249 : tables[11]! = stencil 249 := by decide +kernel
  have l249 : Band 249 250 mats[249]! := certify (by decide) (by decide) t249 (by decide +kernel)
  have t250 : tables[12]! = stencil 250 := by decide +kernel
  have l250 : Band 250 251 mats[250]! := certify (by decide) (by decide) t250 (by decide +kernel)
  have t251 : tables[13]! = stencil 251 := by decide +kernel
  have l251 : Band 251 252 mats[251]! := certify (by decide) (by decide) t251 (by decide +kernel)
  have t252 : tables[14]! = stencil 252 := by decide +kernel
  have l252 : Band 252 253 mats[252]! := certify (by decide) (by decide) t252 (by decide +kernel)
  have t253 : tables[15]! = stencil 253 := by decide +kernel
  have l253 : Band 253 254 mats[253]! := certify (by decide) (by decide) t253 (by decide +kernel)
  have z238_240 := combine l238 l239 (by decide) (by decide) rfl
  have z240_242 := combine l240 l241 (by decide) (by decide) rfl
  have z238_242 := combine z238_240 z240_242 (by decide) (by decide) rfl
  have z242_244 := combine l242 l243 (by decide) (by decide) rfl
  have z244_246 := combine l244 l245 (by decide) (by decide) rfl
  have z242_246 := combine z242_244 z244_246 (by decide) (by decide) rfl
  have z238_246 := combine z238_242 z242_246 (by decide) (by decide) rfl
  have z246_248 := combine l246 l247 (by decide) (by decide) rfl
  have z248_250 := combine l248 l249 (by decide) (by decide) rfl
  have z246_250 := combine z246_248 z248_250 (by decide) (by decide) rfl
  have z250_252 := combine l250 l251 (by decide) (by decide) rfl
  have z252_254 := combine l252 l253 (by decide) (by decide) rfl
  have z250_254 := combine z250_252 z252_254 (by decide) (by decide) rfl
  have z246_254 := combine z246_250 z250_254 (by decide) (by decide) rfl
  have z238_254 := combine z238_246 z246_254 (by decide) (by decide) rfl
  have t254 : tables[16]! = stencil 254 := by decide +kernel
  have l254 : Band 254 255 mats[254]! := certify (by decide) (by decide) t254 (by decide +kernel)
  have t255 : tables[17]! = stencil 255 := by decide +kernel
  have l255 : Band 255 256 mats[255]! := certify (by decide) (by decide) t255 (by decide +kernel)
  have t256 : tables[18]! = stencil 256 := by decide +kernel
  have l256 : Band 256 257 mats[256]! := certify (by decide) (by decide) t256 (by decide +kernel)
  have t257 : tables[19]! = stencil 257 := by decide +kernel
  have l257 : Band 257 258 mats[257]! := certify (by decide) (by decide) t257 (by decide +kernel)
  have t258 : tables[20]! = stencil 258 := by decide +kernel
  have l258 : Band 258 259 mats[258]! := certify (by decide) (by decide) t258 (by decide +kernel)
  have t259 : tables[21]! = stencil 259 := by decide +kernel
  have l259 : Band 259 260 mats[259]! := certify (by decide) (by decide) t259 (by decide +kernel)
  have t260 : tables[22]! = stencil 260 := by decide +kernel
  have l260 : Band 260 261 mats[260]! := certify (by decide) (by decide) t260 (by decide +kernel)
  have t261 : tables[23]! = stencil 261 := by decide +kernel
  have l261 : Band 261 262 mats[261]! := certify (by decide) (by decide) t261 (by decide +kernel)
  have t262 : tables[24]! = stencil 262 := by decide +kernel
  have l262 : Band 262 263 mats[262]! := certify (by decide) (by decide) t262 (by decide +kernel)
  have t263 : tables[25]! = stencil 263 := by decide +kernel
  have l263 : Band 263 264 mats[263]! := certify (by decide) (by decide) t263 (by decide +kernel)
  have t264 : tables[26]! = stencil 264 := by decide +kernel
  have l264 : Band 264 265 mats[264]! := certify (by decide) (by decide) t264 (by decide +kernel)
  have t265 : tables[27]! = stencil 265 := by decide +kernel
  have l265 : Band 265 266 mats[265]! := certify (by decide) (by decide) t265 (by decide +kernel)
  have t266 : tables[28]! = stencil 266 := by decide +kernel
  have l266 : Band 266 267 mats[266]! := certify (by decide) (by decide) t266 (by decide +kernel)
  have t267 : tables[29]! = stencil 267 := by decide +kernel
  have l267 : Band 267 268 mats[267]! := certify (by decide) (by decide) t267 (by decide +kernel)
  have t268 : tables[30]! = stencil 268 := by decide +kernel
  have l268 : Band 268 269 mats[268]! := certify (by decide) (by decide) t268 (by decide +kernel)
  have t269 : tables[31]! = stencil 269 := by decide +kernel
  have l269 : Band 269 270 mats[269]! := certify (by decide) (by decide) t269 (by decide +kernel)
  have z254_256 := combine l254 l255 (by decide) (by decide) rfl
  have z256_258 := combine l256 l257 (by decide) (by decide) rfl
  have z254_258 := combine z254_256 z256_258 (by decide) (by decide) rfl
  have z258_260 := combine l258 l259 (by decide) (by decide) rfl
  have z260_262 := combine l260 l261 (by decide) (by decide) rfl
  have z258_262 := combine z258_260 z260_262 (by decide) (by decide) rfl
  have z254_262 := combine z254_258 z258_262 (by decide) (by decide) rfl
  have z262_264 := combine l262 l263 (by decide) (by decide) rfl
  have z264_266 := combine l264 l265 (by decide) (by decide) rfl
  have z262_266 := combine z262_264 z264_266 (by decide) (by decide) rfl
  have z266_268 := combine l266 l267 (by decide) (by decide) rfl
  have z268_270 := combine l268 l269 (by decide) (by decide) rfl
  have z266_270 := combine z266_268 z268_270 (by decide) (by decide) rfl
  have z262_270 := combine z262_266 z266_270 (by decide) (by decide) rfl
  have z254_270 := combine z254_262 z262_270 (by decide) (by decide) rfl
  have t270 : tables[32]! = stencil 270 := by decide +kernel
  have l270 : Band 270 271 mats[270]! := certify (by decide) (by decide) t270 (by decide +kernel)
  have t271 : tables[33]! = stencil 271 := by decide +kernel
  have l271 : Band 271 272 mats[271]! := certify (by decide) (by decide) t271 (by decide +kernel)
  have t272 : tables[34]! = stencil 272 := by decide +kernel
  have l272 : Band 272 273 mats[272]! := certify (by decide) (by decide) t272 (by decide +kernel)
  have t273 : tables[35]! = stencil 273 := by decide +kernel
  have l273 : Band 273 274 mats[273]! := certify (by decide) (by decide) t273 (by decide +kernel)
  have t274 : tables[36]! = stencil 274 := by decide +kernel
  have l274 : Band 274 275 mats[274]! := certify (by decide) (by decide) t274 (by decide +kernel)
  have t275 : tables[37]! = stencil 275 := by decide +kernel
  have l275 : Band 275 276 mats[275]! := certify (by decide) (by decide) t275 (by decide +kernel)
  have t276 : tables[38]! = stencil 276 := by decide +kernel
  have l276 : Band 276 277 mats[276]! := certify (by decide) (by decide) t276 (by decide +kernel)
  have t277 : tables[39]! = stencil 277 := by decide +kernel
  have l277 : Band 277 278 mats[277]! := certify (by decide) (by decide) t277 (by decide +kernel)
  have t278 : tables[40]! = stencil 278 := by decide +kernel
  have l278 : Band 278 279 mats[278]! := certify (by decide) (by decide) t278 (by decide +kernel)
  have t279 : tables[41]! = stencil 279 := by decide +kernel
  have l279 : Band 279 280 mats[279]! := certify (by decide) (by decide) t279 (by decide +kernel)
  have t280 : tables[42]! = stencil 280 := by decide +kernel
  have l280 : Band 280 281 mats[280]! := certify (by decide) (by decide) t280 (by decide +kernel)
  have t281 : tables[43]! = stencil 281 := by decide +kernel
  have l281 : Band 281 282 mats[281]! := certify (by decide) (by decide) t281 (by decide +kernel)
  have t282 : tables[44]! = stencil 282 := by decide +kernel
  have l282 : Band 282 283 mats[282]! := certify (by decide) (by decide) t282 (by decide +kernel)
  have t283 : tables[45]! = stencil 283 := by decide +kernel
  have l283 : Band 283 284 mats[283]! := certify (by decide) (by decide) t283 (by decide +kernel)
  have t284 : tables[46]! = stencil 284 := by decide +kernel
  have l284 : Band 284 285 mats[284]! := certify (by decide) (by decide) t284 (by decide +kernel)
  have t285 : tables[47]! = stencil 285 := by decide +kernel
  have l285 : Band 285 286 mats[285]! := certify (by decide) (by decide) t285 (by decide +kernel)
  have z270_272 := combine l270 l271 (by decide) (by decide) rfl
  have z272_274 := combine l272 l273 (by decide) (by decide) rfl
  have z270_274 := combine z270_272 z272_274 (by decide) (by decide) rfl
  have z274_276 := combine l274 l275 (by decide) (by decide) rfl
  have z276_278 := combine l276 l277 (by decide) (by decide) rfl
  have z274_278 := combine z274_276 z276_278 (by decide) (by decide) rfl
  have z270_278 := combine z270_274 z274_278 (by decide) (by decide) rfl
  have z278_280 := combine l278 l279 (by decide) (by decide) rfl
  have z280_282 := combine l280 l281 (by decide) (by decide) rfl
  have z278_282 := combine z278_280 z280_282 (by decide) (by decide) rfl
  have z282_284 := combine l282 l283 (by decide) (by decide) rfl
  have z284_286 := combine l284 l285 (by decide) (by decide) rfl
  have z282_286 := combine z282_284 z284_286 (by decide) (by decide) rfl
  have z278_286 := combine z278_282 z282_286 (by decide) (by decide) rfl
  have z270_286 := combine z270_278 z278_286 (by decide) (by decide) rfl
  have t286 : tables[48]! = stencil 286 := by decide +kernel
  have l286 : Band 286 287 mats[286]! := certify (by decide) (by decide) t286 (by decide +kernel)
  have t287 : tables[49]! = stencil 287 := by decide +kernel
  have l287 : Band 287 288 mats[287]! := certify (by decide) (by decide) t287 (by decide +kernel)
  have t288 : tables[50]! = stencil 288 := by decide +kernel
  have l288 : Band 288 289 mats[288]! := certify (by decide) (by decide) t288 (by decide +kernel)
  have t289 : tables[51]! = stencil 289 := by decide +kernel
  have l289 : Band 289 290 mats[289]! := certify (by decide) (by decide) t289 (by decide +kernel)
  have t290 : tables[52]! = stencil 290 := by decide +kernel
  have l290 : Band 290 291 mats[290]! := certify (by decide) (by decide) t290 (by decide +kernel)
  have t291 : tables[53]! = stencil 291 := by decide +kernel
  have l291 : Band 291 292 mats[291]! := certify (by decide) (by decide) t291 (by decide +kernel)
  have t292 : tables[54]! = stencil 292 := by decide +kernel
  have l292 : Band 292 293 mats[292]! := certify (by decide) (by decide) t292 (by decide +kernel)
  have t293 : tables[55]! = stencil 293 := by decide +kernel
  have l293 : Band 293 294 mats[293]! := certify (by decide) (by decide) t293 (by decide +kernel)
  have t294 : tables[56]! = stencil 294 := by decide +kernel
  have l294 : Band 294 295 mats[294]! := certify (by decide) (by decide) t294 (by decide +kernel)
  have t295 : tables[57]! = stencil 295 := by decide +kernel
  have l295 : Band 295 296 mats[295]! := certify (by decide) (by decide) t295 (by decide +kernel)
  have t296 : tables[58]! = stencil 296 := by decide +kernel
  have l296 : Band 296 297 mats[296]! := certify (by decide) (by decide) t296 (by decide +kernel)
  have t297 : tables[59]! = stencil 297 := by decide +kernel
  have l297 : Band 297 298 mats[297]! := certify (by decide) (by decide) t297 (by decide +kernel)
  have t298 : tables[60]! = stencil 298 := by decide +kernel
  have l298 : Band 298 299 mats[298]! := certify (by decide) (by decide) t298 (by decide +kernel)
  have t299 : tables[61]! = stencil 299 := by decide +kernel
  have l299 : Band 299 300 mats[299]! := certify (by decide) (by decide) t299 (by decide +kernel)
  have t300 : tables[62]! = stencil 300 := by decide +kernel
  have l300 : Band 300 301 mats[300]! := certify (by decide) (by decide) t300 (by decide +kernel)
  have t301 : tables[63]! = stencil 301 := by decide +kernel
  have l301 : Band 301 302 mats[301]! := certify (by decide) (by decide) t301 (by decide +kernel)
  have z286_288 := combine l286 l287 (by decide) (by decide) rfl
  have z288_290 := combine l288 l289 (by decide) (by decide) rfl
  have z286_290 := combine z286_288 z288_290 (by decide) (by decide) rfl
  have z290_292 := combine l290 l291 (by decide) (by decide) rfl
  have z292_294 := combine l292 l293 (by decide) (by decide) rfl
  have z290_294 := combine z290_292 z292_294 (by decide) (by decide) rfl
  have z286_294 := combine z286_290 z290_294 (by decide) (by decide) rfl
  have z294_296 := combine l294 l295 (by decide) (by decide) rfl
  have z296_298 := combine l296 l297 (by decide) (by decide) rfl
  have z294_298 := combine z294_296 z296_298 (by decide) (by decide) rfl
  have z298_300 := combine l298 l299 (by decide) (by decide) rfl
  have z300_302 := combine l300 l301 (by decide) (by decide) rfl
  have z298_302 := combine z298_300 z300_302 (by decide) (by decide) rfl
  have z294_302 := combine z294_298 z298_302 (by decide) (by decide) rfl
  have z286_302 := combine z286_294 z294_302 (by decide) (by decide) rfl
  have t302 : tables[64]! = stencil 302 := by decide +kernel
  have l302 : Band 302 303 mats[302]! := certify (by decide) (by decide) t302 (by decide +kernel)
  have t303 : tables[65]! = stencil 303 := by decide +kernel
  have l303 : Band 303 304 mats[303]! := certify (by decide) (by decide) t303 (by decide +kernel)
  have t304 : tables[66]! = stencil 304 := by decide +kernel
  have l304 : Band 304 305 mats[304]! := certify (by decide) (by decide) t304 (by decide +kernel)
  have t305 : tables[67]! = stencil 305 := by decide +kernel
  have l305 : Band 305 306 mats[305]! := certify (by decide) (by decide) t305 (by decide +kernel)
  have t306 : tables[68]! = stencil 306 := by decide +kernel
  have l306 : Band 306 307 mats[306]! := certify (by decide) (by decide) t306 (by decide +kernel)
  have t307 : tables[69]! = stencil 307 := by decide +kernel
  have l307 : Band 307 308 mats[307]! := certify (by decide) (by decide) t307 (by decide +kernel)
  have t308 : tables[70]! = stencil 308 := by decide +kernel
  have l308 : Band 308 309 mats[308]! := certify (by decide) (by decide) t308 (by decide +kernel)
  have t309 : tables[71]! = stencil 309 := by decide +kernel
  have l309 : Band 309 310 mats[309]! := certify (by decide) (by decide) t309 (by decide +kernel)
  have z302_304 := combine l302 l303 (by decide) (by decide) rfl
  have z304_306 := combine l304 l305 (by decide) (by decide) rfl
  have z302_306 := combine z302_304 z304_306 (by decide) (by decide) rfl
  have z306_308 := combine l306 l307 (by decide) (by decide) rfl
  have z308_310 := combine l308 l309 (by decide) (by decide) rfl
  have z306_310 := combine z306_308 z308_310 (by decide) (by decide) rfl
  have z302_310 := combine z302_306 z306_310 (by decide) (by decide) rfl
  have z0_32 := combine first0 first16 (by decide) (by decide) rfl
  have z48_80 := combine first48 first64 (by decide) (by decide) rfl
  have z32_80 := combine first32 z48_80 (by decide) (by decide) rfl
  have z0_80 := combine z0_32 z32_80 (by decide) (by decide) rfl
  have z80_112 := combine first80 first96 (by decide) (by decide) rfl
  have z128_160 := combine first128 first144 (by decide) (by decide) rfl
  have z112_160 := combine first112 z128_160 (by decide) (by decide) rfl
  have z80_160 := combine z80_112 z112_160 (by decide) (by decide) rfl
  have z0_160 := combine z0_80 z80_160 (by decide) (by decide) rfl
  have z160_192 := combine first160 first176 (by decide) (by decide) rfl
  have z208_238 := combine first208 first224 (by decide) (by decide) rfl
  have z192_238 := combine first192 z208_238 (by decide) (by decide) rfl
  have z160_238 := combine z160_192 z192_238 (by decide) (by decide) rfl
  have z238_270 := combine z238_254 z254_270 (by decide) (by decide) rfl
  have z286_310 := combine z286_302 z302_310 (by decide) (by decide) rfl
  have z270_310 := combine z270_286 z286_310 (by decide) (by decide) rfl
  have z238_310 := combine z238_270 z270_310 (by decide) (by decide) rfl
  have z160_310 := combine z160_238 z238_310 (by decide) (by decide) rfl
  have z0_310 := combine z0_160 z160_310 (by decide) (by decide) rfl
  have complete : Covers big 325058560 := by
    rw [show big = ((((((((mats[0]! * mats[1]!) * (mats[2]! * mats[3]!)) * ((mats[4]! * mats[5]!) * (mats[6]! * mats[7]!))) * (((mats[8]! * mats[9]!) * (mats[10]! * mats[11]!)) * ((mats[12]! * mats[13]!) * (mats[14]! * mats[15]!)))) * ((((mats[16]! * mats[17]!) * (mats[18]! * mats[19]!)) * ((mats[20]! * mats[21]!) * (mats[22]! * mats[23]!))) * (((mats[24]! * mats[25]!) * (mats[26]! * mats[27]!)) * ((mats[28]! * mats[29]!) * (mats[30]! * mats[31]!))))) * (((((mats[32]! * mats[33]!) * (mats[34]! * mats[35]!)) * ((mats[36]! * mats[37]!) * (mats[38]! * mats[39]!))) * (((mats[40]! * mats[41]!) * (mats[42]! * mats[43]!)) * ((mats[44]! * mats[45]!) * (mats[46]! * mats[47]!)))) * (((((mats[48]! * mats[49]!) * (mats[50]! * mats[51]!)) * ((mats[52]! * mats[53]!) * (mats[54]! * mats[55]!))) * (((mats[56]! * mats[57]!) * (mats[58]! * mats[59]!)) * ((mats[60]! * mats[61]!) * (mats[62]! * mats[63]!)))) * ((((mats[64]! * mats[65]!) * (mats[66]! * mats[67]!)) * ((mats[68]! * mats[69]!) * (mats[70]! * mats[71]!))) * (((mats[72]! * mats[73]!) * (mats[74]! * mats[75]!)) * ((mats[76]! * mats[77]!) * (mats[78]! * mats[79]!))))))) * ((((((mats[80]! * mats[81]!) * (mats[82]! * mats[83]!)) * ((mats[84]! * mats[85]!) * (mats[86]! * mats[87]!))) * (((mats[88]! * mats[89]!) * (mats[90]! * mats[91]!)) * ((mats[92]! * mats[93]!) * (mats[94]! * mats[95]!)))) * ((((mats[96]! * mats[97]!) * (mats[98]! * mats[99]!)) * ((mats[100]! * mats[101]!) * (mats[102]! * mats[103]!))) * (((mats[104]! * mats[105]!) * (mats[106]! * mats[107]!)) * ((mats[108]! * mats[109]!) * (mats[110]! * mats[111]!))))) * (((((mats[112]! * mats[113]!) * (mats[114]! * mats[115]!)) * ((mats[116]! * mats[117]!) * (mats[118]! * mats[119]!))) * (((mats[120]! * mats[121]!) * (mats[122]! * mats[123]!)) * ((mats[124]! * mats[125]!) * (mats[126]! * mats[127]!)))) * (((((mats[128]! * mats[129]!) * (mats[130]! * mats[131]!)) * ((mats[132]! * mats[133]!) * (mats[134]! * mats[135]!))) * (((mats[136]! * mats[137]!) * (mats[138]! * mats[139]!)) * ((mats[140]! * mats[141]!) * (mats[142]! * mats[143]!)))) * ((((mats[144]! * mats[145]!) * (mats[146]! * mats[147]!)) * ((mats[148]! * mats[149]!) * (mats[150]! * mats[151]!))) * (((mats[152]! * mats[153]!) * (mats[154]! * mats[155]!)) * ((mats[156]! * mats[157]!) * (mats[158]! * mats[159]!)))))))) * (((((((mats[160]! * mats[161]!) * (mats[162]! * mats[163]!)) * ((mats[164]! * mats[165]!) * (mats[166]! * mats[167]!))) * (((mats[168]! * mats[169]!) * (mats[170]! * mats[171]!)) * ((mats[172]! * mats[173]!) * (mats[174]! * mats[175]!)))) * ((((mats[176]! * mats[177]!) * (mats[178]! * mats[179]!)) * ((mats[180]! * mats[181]!) * (mats[182]! * mats[183]!))) * (((mats[184]! * mats[185]!) * (mats[186]! * mats[187]!)) * ((mats[188]! * mats[189]!) * (mats[190]! * mats[191]!))))) * (((((mats[192]! * mats[193]!) * (mats[194]! * mats[195]!)) * ((mats[196]! * mats[197]!) * (mats[198]! * mats[199]!))) * (((mats[200]! * mats[201]!) * (mats[202]! * mats[203]!)) * ((mats[204]! * mats[205]!) * (mats[206]! * mats[207]!)))) * (((((mats[208]! * mats[209]!) * (mats[210]! * mats[211]!)) * ((mats[212]! * mats[213]!) * (mats[214]! * mats[215]!))) * (((mats[216]! * mats[217]!) * (mats[218]! * mats[219]!)) * ((mats[220]! * mats[221]!) * (mats[222]! * mats[223]!)))) * (((mats[224]! * (mats[225]! * mats[226]!)) * ((mats[227]! * mats[228]!) * (mats[229]! * mats[230]!))) * ((mats[231]! * (mats[232]! * mats[233]!)) * ((mats[234]! * mats[235]!) * (mats[236]! * mats[237]!))))))) * ((((((mats[238]! * mats[239]!) * (mats[240]! * mats[241]!)) * ((mats[242]! * mats[243]!) * (mats[244]! * mats[245]!))) * (((mats[246]! * mats[247]!) * (mats[248]! * mats[249]!)) * ((mats[250]! * mats[251]!) * (mats[252]! * mats[253]!)))) * ((((mats[254]! * mats[255]!) * (mats[256]! * mats[257]!)) * ((mats[258]! * mats[259]!) * (mats[260]! * mats[261]!))) * (((mats[262]! * mats[263]!) * (mats[264]! * mats[265]!)) * ((mats[266]! * mats[267]!) * (mats[268]! * mats[269]!))))) * (((((mats[270]! * mats[271]!) * (mats[272]! * mats[273]!)) * ((mats[274]! * mats[275]!) * (mats[276]! * mats[277]!))) * (((mats[278]! * mats[279]!) * (mats[280]! * mats[281]!)) * ((mats[282]! * mats[283]!) * (mats[284]! * mats[285]!)))) * (((((mats[286]! * mats[287]!) * (mats[288]! * mats[289]!)) * ((mats[290]! * mats[291]!) * (mats[292]! * mats[293]!))) * (((mats[294]! * mats[295]!) * (mats[296]! * mats[297]!)) * ((mats[298]! * mats[299]!) * (mats[300]! * mats[301]!)))) * (((mats[302]! * mats[303]!) * (mats[304]! * mats[305]!)) * ((mats[306]! * mats[307]!) * (mats[308]! * mats[309]!)))))))) by decide +kernel]
    exact band_covered z0_310 (by decide)
  have win0 : wins 250006016 250609664 = 2725 :=
    reuse complete valid t238 (by decide +kernel) (by decide +kernel)
  have add0 := win0
  have win1 : wins 250609664 251658240 = 4771 :=
    reuse complete valid t239 (by decide +kernel) (by decide +kernel)
  have add1 : wins 250006016 251658240 = 7496 := extend add0 win1 (by decide) (by decide)
  have win2 : wins 251658240 252706816 = 4800 :=
    reuse complete valid t240 (by decide +kernel) (by decide +kernel)
  have add2 : wins 250006016 252706816 = 12296 := extend add1 win2 (by decide) (by decide)
  have win3 : wins 252706816 253755392 = 4742 :=
    reuse complete valid t241 (by decide +kernel) (by decide +kernel)
  have add3 : wins 250006016 253755392 = 17038 := extend add2 win3 (by decide) (by decide)
  have win4 : wins 253755392 254803968 = 4750 :=
    reuse complete valid t242 (by decide +kernel) (by decide +kernel)
  have add4 : wins 250006016 254803968 = 21788 := extend add3 win4 (by decide) (by decide)
  have win5 : wins 254803968 255852544 = 4831 :=
    reuse complete valid t243 (by decide +kernel) (by decide +kernel)
  have add5 : wins 250006016 255852544 = 26619 := extend add4 win5 (by decide) (by decide)
  have win6 : wins 255852544 256901120 = 4686 :=
    reuse complete valid t244 (by decide +kernel) (by decide +kernel)
  have add6 : wins 250006016 256901120 = 31305 := extend add5 win6 (by decide) (by decide)
  have win7 : wins 256901120 257949696 = 4784 :=
    reuse complete valid t245 (by decide +kernel) (by decide +kernel)
  have add7 : wins 250006016 257949696 = 36089 := extend add6 win7 (by decide) (by decide)
  have win8 : wins 257949696 258998272 = 4794 :=
    reuse complete valid t246 (by decide +kernel) (by decide +kernel)
  have add8 : wins 250006016 258998272 = 40883 := extend add7 win8 (by decide) (by decide)
  have win9 : wins 258998272 260046848 = 4747 :=
    reuse complete valid t247 (by decide +kernel) (by decide +kernel)
  have add9 : wins 250006016 260046848 = 45630 := extend add8 win9 (by decide) (by decide)
  have win10 : wins 260046848 261095424 = 4700 :=
    reuse complete valid t248 (by decide +kernel) (by decide +kernel)
  have add10 : wins 250006016 261095424 = 50330 := extend add9 win10 (by decide) (by decide)
  have win11 : wins 261095424 262144000 = 4689 :=
    reuse complete valid t249 (by decide +kernel) (by decide +kernel)
  have add11 : wins 250006016 262144000 = 55019 := extend add10 win11 (by decide) (by decide)
  have win12 : wins 262144000 263192576 = 4812 :=
    reuse complete valid t250 (by decide +kernel) (by decide +kernel)
  have add12 : wins 250006016 263192576 = 59831 := extend add11 win12 (by decide) (by decide)
  have win13 : wins 263192576 264241152 = 4665 :=
    reuse complete valid t251 (by decide +kernel) (by decide +kernel)
  have add13 : wins 250006016 264241152 = 64496 := extend add12 win13 (by decide) (by decide)
  have win14 : wins 264241152 265289728 = 4675 :=
    reuse complete valid t252 (by decide +kernel) (by decide +kernel)
  have add14 : wins 250006016 265289728 = 69171 := extend add13 win14 (by decide) (by decide)
  have win15 : wins 265289728 266338304 = 4667 :=
    reuse complete valid t253 (by decide +kernel) (by decide +kernel)
  have add15 : wins 250006016 266338304 = 73838 := extend add14 win15 (by decide) (by decide)
  have win16 : wins 266338304 267386880 = 4729 :=
    reuse complete valid t254 (by decide +kernel) (by decide +kernel)
  have add16 : wins 250006016 267386880 = 78567 := extend add15 win16 (by decide) (by decide)
  have win17 : wins 267386880 268435456 = 4685 :=
    reuse complete valid t255 (by decide +kernel) (by decide +kernel)
  have add17 : wins 250006016 268435456 = 83252 := extend add16 win17 (by decide) (by decide)
  have win18 : wins 268435456 269484032 = 4678 :=
    reuse complete valid t256 (by decide +kernel) (by decide +kernel)
  have add18 : wins 250006016 269484032 = 87930 := extend add17 win18 (by decide) (by decide)
  have win19 : wins 269484032 270532608 = 4678 :=
    reuse complete valid t257 (by decide +kernel) (by decide +kernel)
  have add19 : wins 250006016 270532608 = 92608 := extend add18 win19 (by decide) (by decide)
  have win20 : wins 270532608 271581184 = 4594 :=
    reuse complete valid t258 (by decide +kernel) (by decide +kernel)
  have add20 : wins 250006016 271581184 = 97202 := extend add19 win20 (by decide) (by decide)
  have win21 : wins 271581184 272629760 = 4723 :=
    reuse complete valid t259 (by decide +kernel) (by decide +kernel)
  have add21 : wins 250006016 272629760 = 101925 := extend add20 win21 (by decide) (by decide)
  have win22 : wins 272629760 273678336 = 4695 :=
    reuse complete valid t260 (by decide +kernel) (by decide +kernel)
  have add22 : wins 250006016 273678336 = 106620 := extend add21 win22 (by decide) (by decide)
  have win23 : wins 273678336 274726912 = 4725 :=
    reuse complete valid t261 (by decide +kernel) (by decide +kernel)
  have add23 : wins 250006016 274726912 = 111345 := extend add22 win23 (by decide) (by decide)
  have win24 : wins 274726912 275775488 = 4723 :=
    reuse complete valid t262 (by decide +kernel) (by decide +kernel)
  have add24 : wins 250006016 275775488 = 116068 := extend add23 win24 (by decide) (by decide)
  have win25 : wins 275775488 276824064 = 4697 :=
    reuse complete valid t263 (by decide +kernel) (by decide +kernel)
  have add25 : wins 250006016 276824064 = 120765 := extend add24 win25 (by decide) (by decide)
  have win26 : wins 276824064 277872640 = 4730 :=
    reuse complete valid t264 (by decide +kernel) (by decide +kernel)
  have add26 : wins 250006016 277872640 = 125495 := extend add25 win26 (by decide) (by decide)
  have win27 : wins 277872640 278921216 = 4655 :=
    reuse complete valid t265 (by decide +kernel) (by decide +kernel)
  have add27 : wins 250006016 278921216 = 130150 := extend add26 win27 (by decide) (by decide)
  have win28 : wins 278921216 279969792 = 4700 :=
    reuse complete valid t266 (by decide +kernel) (by decide +kernel)
  have add28 : wins 250006016 279969792 = 134850 := extend add27 win28 (by decide) (by decide)
  have win29 : wins 279969792 281018368 = 4682 :=
    reuse complete valid t267 (by decide +kernel) (by decide +kernel)
  have add29 : wins 250006016 281018368 = 139532 := extend add28 win29 (by decide) (by decide)
  have win30 : wins 281018368 282066944 = 4691 :=
    reuse complete valid t268 (by decide +kernel) (by decide +kernel)
  have add30 : wins 250006016 282066944 = 144223 := extend add29 win30 (by decide) (by decide)
  have win31 : wins 282066944 283115520 = 4599 :=
    reuse complete valid t269 (by decide +kernel) (by decide +kernel)
  have add31 : wins 250006016 283115520 = 148822 := extend add30 win31 (by decide) (by decide)
  have win32 : wins 283115520 284164096 = 4702 :=
    reuse complete valid t270 (by decide +kernel) (by decide +kernel)
  have add32 : wins 250006016 284164096 = 153524 := extend add31 win32 (by decide) (by decide)
  have win33 : wins 284164096 285212672 = 4651 :=
    reuse complete valid t271 (by decide +kernel) (by decide +kernel)
  have add33 : wins 250006016 285212672 = 158175 := extend add32 win33 (by decide) (by decide)
  have win34 : wins 285212672 286261248 = 4675 :=
    reuse complete valid t272 (by decide +kernel) (by decide +kernel)
  have add34 : wins 250006016 286261248 = 162850 := extend add33 win34 (by decide) (by decide)
  have win35 : wins 286261248 287309824 = 4675 :=
    reuse complete valid t273 (by decide +kernel) (by decide +kernel)
  have add35 : wins 250006016 287309824 = 167525 := extend add34 win35 (by decide) (by decide)
  have win36 : wins 287309824 288358400 = 4545 :=
    reuse complete valid t274 (by decide +kernel) (by decide +kernel)
  have add36 : wins 250006016 288358400 = 172070 := extend add35 win36 (by decide) (by decide)
  have win37 : wins 288358400 289406976 = 4760 :=
    reuse complete valid t275 (by decide +kernel) (by decide +kernel)
  have add37 : wins 250006016 289406976 = 176830 := extend add36 win37 (by decide) (by decide)
  have win38 : wins 289406976 290455552 = 4640 :=
    reuse complete valid t276 (by decide +kernel) (by decide +kernel)
  have add38 : wins 250006016 290455552 = 181470 := extend add37 win38 (by decide) (by decide)
  have win39 : wins 290455552 291504128 = 4764 :=
    reuse complete valid t277 (by decide +kernel) (by decide +kernel)
  have add39 : wins 250006016 291504128 = 186234 := extend add38 win39 (by decide) (by decide)
  have win40 : wins 291504128 292552704 = 4695 :=
    reuse complete valid t278 (by decide +kernel) (by decide +kernel)
  have add40 : wins 250006016 292552704 = 190929 := extend add39 win40 (by decide) (by decide)
  have win41 : wins 292552704 293601280 = 4674 :=
    reuse complete valid t279 (by decide +kernel) (by decide +kernel)
  have add41 : wins 250006016 293601280 = 195603 := extend add40 win41 (by decide) (by decide)
  have win42 : wins 293601280 294649856 = 4652 :=
    reuse complete valid t280 (by decide +kernel) (by decide +kernel)
  have add42 : wins 250006016 294649856 = 200255 := extend add41 win42 (by decide) (by decide)
  have win43 : wins 294649856 295698432 = 4641 :=
    reuse complete valid t281 (by decide +kernel) (by decide +kernel)
  have add43 : wins 250006016 295698432 = 204896 := extend add42 win43 (by decide) (by decide)
  have win44 : wins 295698432 296747008 = 4682 :=
    reuse complete valid t282 (by decide +kernel) (by decide +kernel)
  have add44 : wins 250006016 296747008 = 209578 := extend add43 win44 (by decide) (by decide)
  have win45 : wins 296747008 297795584 = 4647 :=
    reuse complete valid t283 (by decide +kernel) (by decide +kernel)
  have add45 : wins 250006016 297795584 = 214225 := extend add44 win45 (by decide) (by decide)
  have win46 : wins 297795584 298844160 = 4773 :=
    reuse complete valid t284 (by decide +kernel) (by decide +kernel)
  have add46 : wins 250006016 298844160 = 218998 := extend add45 win46 (by decide) (by decide)
  have win47 : wins 298844160 299892736 = 4629 :=
    reuse complete valid t285 (by decide +kernel) (by decide +kernel)
  have add47 : wins 250006016 299892736 = 223627 := extend add46 win47 (by decide) (by decide)
  have win48 : wins 299892736 300941312 = 4722 :=
    reuse complete valid t286 (by decide +kernel) (by decide +kernel)
  have add48 : wins 250006016 300941312 = 228349 := extend add47 win48 (by decide) (by decide)
  have win49 : wins 300941312 301989888 = 4654 :=
    reuse complete valid t287 (by decide +kernel) (by decide +kernel)
  have add49 : wins 250006016 301989888 = 233003 := extend add48 win49 (by decide) (by decide)
  have win50 : wins 301989888 303038464 = 4723 :=
    reuse complete valid t288 (by decide +kernel) (by decide +kernel)
  have add50 : wins 250006016 303038464 = 237726 := extend add49 win50 (by decide) (by decide)
  have win51 : wins 303038464 304087040 = 4762 :=
    reuse complete valid t289 (by decide +kernel) (by decide +kernel)
  have add51 : wins 250006016 304087040 = 242488 := extend add50 win51 (by decide) (by decide)
  have win52 : wins 304087040 305135616 = 4668 :=
    reuse complete valid t290 (by decide +kernel) (by decide +kernel)
  have add52 : wins 250006016 305135616 = 247156 := extend add51 win52 (by decide) (by decide)
  have win53 : wins 305135616 306184192 = 4572 :=
    reuse complete valid t291 (by decide +kernel) (by decide +kernel)
  have add53 : wins 250006016 306184192 = 251728 := extend add52 win53 (by decide) (by decide)
  have win54 : wins 306184192 307232768 = 4682 :=
    reuse complete valid t292 (by decide +kernel) (by decide +kernel)
  have add54 : wins 250006016 307232768 = 256410 := extend add53 win54 (by decide) (by decide)
  have win55 : wins 307232768 308281344 = 4579 :=
    reuse complete valid t293 (by decide +kernel) (by decide +kernel)
  have add55 : wins 250006016 308281344 = 260989 := extend add54 win55 (by decide) (by decide)
  have win56 : wins 308281344 309329920 = 4640 :=
    reuse complete valid t294 (by decide +kernel) (by decide +kernel)
  have add56 : wins 250006016 309329920 = 265629 := extend add55 win56 (by decide) (by decide)
  have win57 : wins 309329920 310378496 = 4550 :=
    reuse complete valid t295 (by decide +kernel) (by decide +kernel)
  have add57 : wins 250006016 310378496 = 270179 := extend add56 win57 (by decide) (by decide)
  have win58 : wins 310378496 311427072 = 4588 :=
    reuse complete valid t296 (by decide +kernel) (by decide +kernel)
  have add58 : wins 250006016 311427072 = 274767 := extend add57 win58 (by decide) (by decide)
  have win59 : wins 311427072 312475648 = 4551 :=
    reuse complete valid t297 (by decide +kernel) (by decide +kernel)
  have add59 : wins 250006016 312475648 = 279318 := extend add58 win59 (by decide) (by decide)
  have win60 : wins 312475648 313524224 = 4503 :=
    reuse complete valid t298 (by decide +kernel) (by decide +kernel)
  have add60 : wins 250006016 313524224 = 283821 := extend add59 win60 (by decide) (by decide)
  have win61 : wins 313524224 314572800 = 4616 :=
    reuse complete valid t299 (by decide +kernel) (by decide +kernel)
  have add61 : wins 250006016 314572800 = 288437 := extend add60 win61 (by decide) (by decide)
  have win62 : wins 314572800 315621376 = 4646 :=
    reuse complete valid t300 (by decide +kernel) (by decide +kernel)
  have add62 : wins 250006016 315621376 = 293083 := extend add61 win62 (by decide) (by decide)
  have win63 : wins 315621376 316669952 = 4661 :=
    reuse complete valid t301 (by decide +kernel) (by decide +kernel)
  have add63 : wins 250006016 316669952 = 297744 := extend add62 win63 (by decide) (by decide)
  have win64 : wins 316669952 317718528 = 4586 :=
    reuse complete valid t302 (by decide +kernel) (by decide +kernel)
  have add64 : wins 250006016 317718528 = 302330 := extend add63 win64 (by decide) (by decide)
  have win65 : wins 317718528 318767104 = 4589 :=
    reuse complete valid t303 (by decide +kernel) (by decide +kernel)
  have add65 : wins 250006016 318767104 = 306919 := extend add64 win65 (by decide) (by decide)
  have win66 : wins 318767104 319815680 = 4591 :=
    reuse complete valid t304 (by decide +kernel) (by decide +kernel)
  have add66 : wins 250006016 319815680 = 311510 := extend add65 win66 (by decide) (by decide)
  have win67 : wins 319815680 320864256 = 4629 :=
    reuse complete valid t305 (by decide +kernel) (by decide +kernel)
  have add67 : wins 250006016 320864256 = 316139 := extend add66 win67 (by decide) (by decide)
  have win68 : wins 320864256 321912832 = 4537 :=
    reuse complete valid t306 (by decide +kernel) (by decide +kernel)
  have add68 : wins 250006016 321912832 = 320676 := extend add67 win68 (by decide) (by decide)
  have win69 : wins 321912832 322961408 = 4522 :=
    reuse complete valid t307 (by decide +kernel) (by decide +kernel)
  have add69 : wins 250006016 322961408 = 325198 := extend add68 win69 (by decide) (by decide)
  have win70 : wins 322961408 324009984 = 4658 :=
    reuse complete valid t308 (by decide +kernel) (by decide +kernel)
  have add70 : wins 250006016 324009984 = 329856 := extend add69 win70 (by decide) (by decide)
  have win71 : wins 324009984 324979200 = 4261 :=
    reuse complete valid t309 (by decide +kernel) (by decide +kernel)
  have add71 : wins 250006016 324979200 = 334117 := extend add70 win71 (by decide) (by decide)
  exact add71
end Census

theorem OMA.solution : OMA.R_oeis_a140454_R1_H4_R1_H2_R1.H3 := Census.interval
