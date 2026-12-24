import OMAReductions.R_oeis_a140454_R1_H4_R1_H3_R1
import Mathlib

/-!
# A140454, an exact count for 475187712 ≤ p < 550160896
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
For most earlier windows we sieve these classes separately in groups
of 4 consecutive windows. The 72 final prime masks each support both the product
and the count. A tree of up to 3 windows shares a single reduction
of the divisor product. Every numerical hint is checked by the kernel.
-/

-- Source: https://oeis.org/A140454
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326584 (prime windows)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/5564 (geometric masks)

namespace Series6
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
  Nat.shiftRight (brush p ((524288/p+1).log2+1)) (Nat.mod (Nat.add b (Nat.mul (inverse8 p) a)) p)

lemma spin_iff {b a p j : ℕ} (ok : 2 < p ∧ (8 * inverse8 p) % p = 1 % p)
    (hj : j < 524288) :
    (spin b a p).testBit j = true ↔ p ∣ (b+j)*8+a := by
  have pos : 0 < p := by omega
  have sm := Nat.mod_lt (b+inverse8 p*a) pos
  have hi : 524288 < p*(524288/p+1) := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have u : (b+inverse8 p*a)%p + j < p*(524288/p+2) := by rw [Nat.mul_succ]; omega
  have upper := u.trans_le (Nat.mul_le_mul_left p (Nat.succ_le_of_lt Nat.lt_log2_self))
  have inv : 8 * inverse8 p ≡ 1 [MOD p] := ok.2
  have equiv : 8 * ((b+inverse8 p*a)+j) ≡ (b+j)*8+a [MOD p] := by
    convert (inv.mul_right a).add_left ((b+j)*8) using 1 <;> ring
  change (brush p ((524288/p+1).log2+1) >>> ((b+inverse8 p*a)%p)).testBit j = true ↔ _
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

lemma roll_iff {b a D j : ℕ} (hj : j < 524288)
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
  (2^524288 - 1) ^^^ (roll (k*131072) a (cutoff (k+3)) odds % 2^524288)

lemma ribbon_iff {k a : ℕ} (hk : 0 < k) (ku : k+3 < 961) (ha : a = 1 ∨ a = 7) (j : ℕ) :
    (ribbon k a).testBit j = true ↔ j < 524288 ∧ ((k*131072+j)*8+a).Prime := by
  rw [ribbon, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hj : j < 524288
  · simp only [hj,decide_true,Bool.true_and,Bool.true_xor,Bool.not_eq_true',true_and,
      Bool.eq_false_iff]
    rw [Ne, roll_iff hj odds rotations]
    have lt : Nat.sqrt (k+3) < 31 := Nat.sqrt_lt.mpr ku
    have hi : k * 1048576 + 4194304 ≤ (cutoff (k+3) + 2)^2 := by
      have hh : k+3 < (Nat.sqrt (k+3) + 1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt (k+3)
      unfold cutoff
      nlinarith
    have hd : cutoff (k+3) ≤ 32700 := by unfold cutoff; omega
    let x := (k*131072+j)*8+a
    have hx : cutoff (k+3) + 1 < x := by dsimp [x]; omega
    have up : x < (cutoff (k+3) + 2)^2 := by dsimp [x]; omega
    constructor
    · intro no
      by_contra np
      have sq := Nat.minFac_sq_le_self (show 0 < x by omega) np
      have pr := Nat.minFac_prime (show x ≠ 1 by omega)
      have sl : x.minFac < cutoff (k+3) + 2 :=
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
  tree (fun i => Nat.add (Nat.mul i 8) a) 10 (k*131072) (ribbon k a)

lemma roll8_hits {k a q : ℕ} (hk : 0 < k) (ku : k+3 < 961) (ha : a = 1 ∨ a = 7)
    (hq : q.Prime) :
    q ∣ roll8 k a ↔ k*W ≤ q ∧ q < (k+4)*W ∧ q%8 = a := by
  have hm : ribbon k a < 2^width 10 := by
    apply mask_bound
    intro i h
    exact ((ribbon_iff hk ku ha i).mp h).1
  rw [roll8, tree_dvd hq _ _ _ hm, show width 10 = 524288 by rfl]
  change (∃ i < 524288, (ribbon k a).testBit i = true ∧ q ∣ (k*131072+i)*8+a) ↔ _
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

/- Use the two residue classes independently, so each kernel check
   has to hold just one of the two product trees. -/
lemma certifiedPair {k u v w : ℕ} (hk : 0 < k ∧ k+3 < 961) (hu : u = k+4)
    (hl : v = roll8 k 1) (hr : w = roll8 k 7) :
    Band k u (v*w) := by
  rw [hu,hl,hr]
  intro q hq
  rw [hq.dvd_mul, roll8_hits hk.1 hk.2 (Or.inl rfl) hq, roll8_hits hk.1 hk.2 (Or.inr rfl) hq]
  tauto

/- In the range being counted, one prime table serves both to build the
   product and to filter the p-values. A single equality certifies both uses. -/
def stencil (k : ℕ) := tab (k*W) 11 (cutoff k)

lemma certify {k m v u : ℕ} (hk : k < 961) (hu : u = k+1)
    (e : m = stencil k) (hm : v = tree id 11 (k*W) (m &&& bal 11)) :
    Band k u v := by
  rw [hu, hm, e]
  exact band_cell k hk

lemma bandEq {k u v : ℕ} (hk : k < 961) (hu : u = k+1) (e : v = make k) :
    Band k u v := by
  rw [e,hu]
  exact band_cell k hk

/- A product shared by a group of adjacent remainder trees. The parent
   takes one remainder of the large divisor product. Each child can then
   reduce this smaller argument again without altering its own count. -/
structure Run where
  modulus : ℕ
  read : ℕ → ℕ

def Run.atVal (t : Run) (r : ℕ) := t.read (Nat.mod r t.modulus)

def link (t u : Run) : Run :=
  ⟨Nat.mul t.modulus u.modulus, fun v => Nat.add (t.atVal v) (u.atVal v)⟩

def slot (b d m lo hi : ℕ) (xs : List (ℕ × ℕ)) : Run :=
  let z := exclude m (strikeExtra b (width d) xs ||| (2^(lo-b)-1)) % 2^(hi-b)
  ⟨tree sq d b z, count d b z⟩

theorem link_val (t u : Run) (v : ℕ) :
    (link t u).atVal v = t.atVal v + u.atVal v := by
  change t.read (v % (t.modulus*u.modulus) % t.modulus) +
      u.read (v % (t.modulus*u.modulus) % u.modulus) = t.read (v % t.modulus) + u.read (v % u.modulus)
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right t.modulus u.modulus),
      Nat.mod_mod_of_dvd _ (dvd_mul_left u.modulus t.modulus)]

def Counts (r a b : ℕ) (t : Run) : Prop := t.atVal r = wins a b

theorem stitch {r a b c : ℕ} {t u : Run}
    (ht : Counts r a b t) (hu : Counts r b c u) (ab : a ≤ b) (bc : b ≤ c) :
    Counts r a c (link t u) :=
  (link_val t u r).trans ((congrArg₂ Nat.add ht hu).trans (wins_add ab bc))

theorem slot_ok {r n k m l h : ℕ} {xs : List (ℕ × ℕ)} (hr : Covers r n)
    (hx : ∀ t ∈ xs, Good t) (e : m = tab (k*W) 11 (cutoff k))
    (bounds : cutoff k ≤ 32700 ∧ (k*W = 0 ∨ cutoff k+1 < k*W) ∧
      k*W + width 11 ≤ (cutoff k+2)^2 ∧ k*W ≤ l ∧ h ≤ k*W + width 11 ∧ l ≤ h ∧
      3 ≤ l ∧ n ≤ sq l ∧ h ≤ n ∧ 3000 < sq l) :
    Counts r l h (slot (k*W) 11 m l h xs) := by
  rw [e]
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩ := bounds
  exact query hr a1 a2 a3 a4 a5 a6 a7 a8 a9 hx (.inr a10)

theorem total {r a b i : ℕ} {t : Run} (h : Counts r a b t) (eq : t.atVal r = i) :
    wins a b = i := Eq.trans (Eq.symm h) eq

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def tables : List ℕ := eval% (List.range' 453 72).map stencil

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def mats : List ℕ := eval% ((List.range 1) ++ List.range' 453 72).map make

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def laneA : List ℕ := eval% (List.range 113).map (fun i => roll8 (1+4*i) 1)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def laneB : List ℕ := eval% (List.range 113).map (fun i => roll8 (1+4*i) 7)

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def big := eval% (((((((mats[0]! * ((laneA[0]! * laneB[0]!) * (laneA[1]! * laneB[1]!))) * (((laneA[2]! * laneB[2]!) * (laneA[3]! * laneB[3]!)) * ((laneA[4]! * laneB[4]!) * (laneA[5]! * laneB[5]!)))) * (((laneA[6]! * laneB[6]!) * ((laneA[7]! * laneB[7]!) * (laneA[8]! * laneB[8]!))) * (((laneA[9]! * laneB[9]!) * (laneA[10]! * laneB[10]!)) * ((laneA[11]! * laneB[11]!) * (laneA[12]! * laneB[12]!))))) * ((((laneA[13]! * laneB[13]!) * ((laneA[14]! * laneB[14]!) * (laneA[15]! * laneB[15]!))) * (((laneA[16]! * laneB[16]!) * (laneA[17]! * laneB[17]!)) * ((laneA[18]! * laneB[18]!) * (laneA[19]! * laneB[19]!)))) * (((laneA[20]! * laneB[20]!) * ((laneA[21]! * laneB[21]!) * (laneA[22]! * laneB[22]!))) * (((laneA[23]! * laneB[23]!) * (laneA[24]! * laneB[24]!)) * ((laneA[25]! * laneB[25]!) * (laneA[26]! * laneB[26]!)))))) * (((((laneA[27]! * laneB[27]!) * ((laneA[28]! * laneB[28]!) * (laneA[29]! * laneB[29]!))) * (((laneA[30]! * laneB[30]!) * (laneA[31]! * laneB[31]!)) * ((laneA[32]! * laneB[32]!) * (laneA[33]! * laneB[33]!)))) * (((laneA[34]! * laneB[34]!) * ((laneA[35]! * laneB[35]!) * (laneA[36]! * laneB[36]!))) * (((laneA[37]! * laneB[37]!) * (laneA[38]! * laneB[38]!)) * ((laneA[39]! * laneB[39]!) * (laneA[40]! * laneB[40]!))))) * ((((laneA[41]! * laneB[41]!) * ((laneA[42]! * laneB[42]!) * (laneA[43]! * laneB[43]!))) * (((laneA[44]! * laneB[44]!) * (laneA[45]! * laneB[45]!)) * ((laneA[46]! * laneB[46]!) * (laneA[47]! * laneB[47]!)))) * ((((laneA[48]! * laneB[48]!) * (laneA[49]! * laneB[49]!)) * ((laneA[50]! * laneB[50]!) * (laneA[51]! * laneB[51]!))) * (((laneA[52]! * laneB[52]!) * (laneA[53]! * laneB[53]!)) * ((laneA[54]! * laneB[54]!) * (laneA[55]! * laneB[55]!))))))) * ((((((laneA[56]! * laneB[56]!) * ((laneA[57]! * laneB[57]!) * (laneA[58]! * laneB[58]!))) * (((laneA[59]! * laneB[59]!) * (laneA[60]! * laneB[60]!)) * ((laneA[61]! * laneB[61]!) * (laneA[62]! * laneB[62]!)))) * (((laneA[63]! * laneB[63]!) * ((laneA[64]! * laneB[64]!) * (laneA[65]! * laneB[65]!))) * (((laneA[66]! * laneB[66]!) * (laneA[67]! * laneB[67]!)) * ((laneA[68]! * laneB[68]!) * (laneA[69]! * laneB[69]!))))) * ((((laneA[70]! * laneB[70]!) * ((laneA[71]! * laneB[71]!) * (laneA[72]! * laneB[72]!))) * (((laneA[73]! * laneB[73]!) * (laneA[74]! * laneB[74]!)) * ((laneA[75]! * laneB[75]!) * (laneA[76]! * laneB[76]!)))) * (((laneA[77]! * laneB[77]!) * ((laneA[78]! * laneB[78]!) * (laneA[79]! * laneB[79]!))) * (((laneA[80]! * laneB[80]!) * (laneA[81]! * laneB[81]!)) * ((laneA[82]! * laneB[82]!) * (laneA[83]! * laneB[83]!)))))) * (((((laneA[84]! * laneB[84]!) * ((laneA[85]! * laneB[85]!) * (laneA[86]! * laneB[86]!))) * (((laneA[87]! * laneB[87]!) * (laneA[88]! * laneB[88]!)) * ((laneA[89]! * laneB[89]!) * (laneA[90]! * laneB[90]!)))) * (((laneA[91]! * laneB[91]!) * ((laneA[92]! * laneB[92]!) * (laneA[93]! * laneB[93]!))) * (((laneA[94]! * laneB[94]!) * (laneA[95]! * laneB[95]!)) * ((laneA[96]! * laneB[96]!) * (laneA[97]! * laneB[97]!))))) * ((((laneA[98]! * laneB[98]!) * ((laneA[99]! * laneB[99]!) * (laneA[100]! * laneB[100]!))) * (((laneA[101]! * laneB[101]!) * (laneA[102]! * laneB[102]!)) * ((laneA[103]! * laneB[103]!) * (laneA[104]! * laneB[104]!)))) * ((((laneA[105]! * laneB[105]!) * (laneA[106]! * laneB[106]!)) * ((laneA[107]! * laneB[107]!) * (laneA[108]! * laneB[108]!))) * (((laneA[109]! * laneB[109]!) * (laneA[110]! * laneB[110]!)) * ((laneA[111]! * laneB[111]!) * (laneA[112]! * laneB[112]!)))))))) * ((((((mats[1]! * mats[2]!) * (mats[3]! * mats[4]!)) * ((mats[5]! * mats[6]!) * (mats[7]! * (mats[8]! * mats[9]!)))) * (((mats[10]! * mats[11]!) * (mats[12]! * mats[13]!)) * ((mats[14]! * mats[15]!) * (mats[16]! * (mats[17]! * mats[18]!))))) * ((((mats[19]! * mats[20]!) * (mats[21]! * mats[22]!)) * ((mats[23]! * mats[24]!) * (mats[25]! * (mats[26]! * mats[27]!)))) * (((mats[28]! * mats[29]!) * (mats[30]! * mats[31]!)) * ((mats[32]! * mats[33]!) * (mats[34]! * (mats[35]! * mats[36]!)))))) * (((((mats[37]! * mats[38]!) * (mats[39]! * mats[40]!)) * ((mats[41]! * mats[42]!) * (mats[43]! * (mats[44]! * mats[45]!)))) * (((mats[46]! * mats[47]!) * (mats[48]! * mats[49]!)) * ((mats[50]! * mats[51]!) * (mats[52]! * (mats[53]! * mats[54]!))))) * ((((mats[55]! * mats[56]!) * (mats[57]! * mats[58]!)) * ((mats[59]! * mats[60]!) * (mats[61]! * (mats[62]! * mats[63]!)))) * (((mats[64]! * mats[65]!) * (mats[66]! * mats[67]!)) * ((mats[68]! * mats[69]!) * (mats[70]! * (mats[71]! * mats[72]!))))))))

/- Certify the initial divisor bands independently of the count. -/
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem prior0 : Band 0 225 (((((mats[0]! * ((laneA[0]! * laneB[0]!) * (laneA[1]! * laneB[1]!))) * (((laneA[2]! * laneB[2]!) * (laneA[3]! * laneB[3]!)) * ((laneA[4]! * laneB[4]!) * (laneA[5]! * laneB[5]!)))) * (((laneA[6]! * laneB[6]!) * ((laneA[7]! * laneB[7]!) * (laneA[8]! * laneB[8]!))) * (((laneA[9]! * laneB[9]!) * (laneA[10]! * laneB[10]!)) * ((laneA[11]! * laneB[11]!) * (laneA[12]! * laneB[12]!))))) * ((((laneA[13]! * laneB[13]!) * ((laneA[14]! * laneB[14]!) * (laneA[15]! * laneB[15]!))) * (((laneA[16]! * laneB[16]!) * (laneA[17]! * laneB[17]!)) * ((laneA[18]! * laneB[18]!) * (laneA[19]! * laneB[19]!)))) * (((laneA[20]! * laneB[20]!) * ((laneA[21]! * laneB[21]!) * (laneA[22]! * laneB[22]!))) * (((laneA[23]! * laneB[23]!) * (laneA[24]! * laneB[24]!)) * ((laneA[25]! * laneB[25]!) * (laneA[26]! * laneB[26]!)))))) * (((((laneA[27]! * laneB[27]!) * ((laneA[28]! * laneB[28]!) * (laneA[29]! * laneB[29]!))) * (((laneA[30]! * laneB[30]!) * (laneA[31]! * laneB[31]!)) * ((laneA[32]! * laneB[32]!) * (laneA[33]! * laneB[33]!)))) * (((laneA[34]! * laneB[34]!) * ((laneA[35]! * laneB[35]!) * (laneA[36]! * laneB[36]!))) * (((laneA[37]! * laneB[37]!) * (laneA[38]! * laneB[38]!)) * ((laneA[39]! * laneB[39]!) * (laneA[40]! * laneB[40]!))))) * ((((laneA[41]! * laneB[41]!) * ((laneA[42]! * laneB[42]!) * (laneA[43]! * laneB[43]!))) * (((laneA[44]! * laneB[44]!) * (laneA[45]! * laneB[45]!)) * ((laneA[46]! * laneB[46]!) * (laneA[47]! * laneB[47]!)))) * ((((laneA[48]! * laneB[48]!) * (laneA[49]! * laneB[49]!)) * ((laneA[50]! * laneB[50]!) * (laneA[51]! * laneB[51]!))) * (((laneA[52]! * laneB[52]!) * (laneA[53]! * laneB[53]!)) * ((laneA[54]! * laneB[54]!) * (laneA[55]! * laneB[55]!))))))) := by
  have z0 : Band 0 1 mats[0]! := bandEq (by decide) (by decide) (by decide +kernel)
  have z1 : Band 1 5 (laneA[0]! * laneB[0]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z5 : Band 5 9 (laneA[1]! * laneB[1]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z9 : Band 9 13 (laneA[2]! * laneB[2]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z13 : Band 13 17 (laneA[3]! * laneB[3]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z17 : Band 17 21 (laneA[4]! * laneB[4]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z21 : Band 21 25 (laneA[5]! * laneB[5]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z25 : Band 25 29 (laneA[6]! * laneB[6]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z29 : Band 29 33 (laneA[7]! * laneB[7]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z33 : Band 33 37 (laneA[8]! * laneB[8]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z37 : Band 37 41 (laneA[9]! * laneB[9]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z41 : Band 41 45 (laneA[10]! * laneB[10]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z45 : Band 45 49 (laneA[11]! * laneB[11]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z49 : Band 49 53 (laneA[12]! * laneB[12]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z53 : Band 53 57 (laneA[13]! * laneB[13]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z57 : Band 57 61 (laneA[14]! * laneB[14]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z61 : Band 61 65 (laneA[15]! * laneB[15]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z65 : Band 65 69 (laneA[16]! * laneB[16]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z69 : Band 69 73 (laneA[17]! * laneB[17]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z73 : Band 73 77 (laneA[18]! * laneB[18]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z77 : Band 77 81 (laneA[19]! * laneB[19]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z81 : Band 81 85 (laneA[20]! * laneB[20]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z85 : Band 85 89 (laneA[21]! * laneB[21]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z89 : Band 89 93 (laneA[22]! * laneB[22]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z93 : Band 93 97 (laneA[23]! * laneB[23]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z97 : Band 97 101 (laneA[24]! * laneB[24]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z101 : Band 101 105 (laneA[25]! * laneB[25]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z105 : Band 105 109 (laneA[26]! * laneB[26]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z109 : Band 109 113 (laneA[27]! * laneB[27]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z113 : Band 113 117 (laneA[28]! * laneB[28]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z117 : Band 117 121 (laneA[29]! * laneB[29]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z121 : Band 121 125 (laneA[30]! * laneB[30]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z125 : Band 125 129 (laneA[31]! * laneB[31]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z129 : Band 129 133 (laneA[32]! * laneB[32]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z133 : Band 133 137 (laneA[33]! * laneB[33]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z137 : Band 137 141 (laneA[34]! * laneB[34]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z141 : Band 141 145 (laneA[35]! * laneB[35]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z145 : Band 145 149 (laneA[36]! * laneB[36]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z149 : Band 149 153 (laneA[37]! * laneB[37]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z153 : Band 153 157 (laneA[38]! * laneB[38]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z157 : Band 157 161 (laneA[39]! * laneB[39]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z161 : Band 161 165 (laneA[40]! * laneB[40]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z165 : Band 165 169 (laneA[41]! * laneB[41]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z169 : Band 169 173 (laneA[42]! * laneB[42]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z173 : Band 173 177 (laneA[43]! * laneB[43]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z177 : Band 177 181 (laneA[44]! * laneB[44]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z181 : Band 181 185 (laneA[45]! * laneB[45]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z185 : Band 185 189 (laneA[46]! * laneB[46]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z189 : Band 189 193 (laneA[47]! * laneB[47]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z193 : Band 193 197 (laneA[48]! * laneB[48]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z197 : Band 197 201 (laneA[49]! * laneB[49]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z201 : Band 201 205 (laneA[50]! * laneB[50]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z205 : Band 205 209 (laneA[51]! * laneB[51]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z209 : Band 209 213 (laneA[52]! * laneB[52]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z213 : Band 213 217 (laneA[53]! * laneB[53]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z217 : Band 217 221 (laneA[54]! * laneB[54]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z221 : Band 221 225 (laneA[55]! * laneB[55]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a1_9 := combine z1 z5 (by decide) (by decide) rfl
  have a0_9 := combine z0 a1_9 (by decide) (by decide) rfl
  have a9_17 := combine z9 z13 (by decide) (by decide) rfl
  have a17_25 := combine z17 z21 (by decide) (by decide) rfl
  have a9_25 := combine a9_17 a17_25 (by decide) (by decide) rfl
  have a0_25 := combine a0_9 a9_25 (by decide) (by decide) rfl
  have a29_37 := combine z29 z33 (by decide) (by decide) rfl
  have a25_37 := combine z25 a29_37 (by decide) (by decide) rfl
  have a37_45 := combine z37 z41 (by decide) (by decide) rfl
  have a45_53 := combine z45 z49 (by decide) (by decide) rfl
  have a37_53 := combine a37_45 a45_53 (by decide) (by decide) rfl
  have a25_53 := combine a25_37 a37_53 (by decide) (by decide) rfl
  have a0_53 := combine a0_25 a25_53 (by decide) (by decide) rfl
  have a57_65 := combine z57 z61 (by decide) (by decide) rfl
  have a53_65 := combine z53 a57_65 (by decide) (by decide) rfl
  have a65_73 := combine z65 z69 (by decide) (by decide) rfl
  have a73_81 := combine z73 z77 (by decide) (by decide) rfl
  have a65_81 := combine a65_73 a73_81 (by decide) (by decide) rfl
  have a53_81 := combine a53_65 a65_81 (by decide) (by decide) rfl
  have a85_93 := combine z85 z89 (by decide) (by decide) rfl
  have a81_93 := combine z81 a85_93 (by decide) (by decide) rfl
  have a93_101 := combine z93 z97 (by decide) (by decide) rfl
  have a101_109 := combine z101 z105 (by decide) (by decide) rfl
  have a93_109 := combine a93_101 a101_109 (by decide) (by decide) rfl
  have a81_109 := combine a81_93 a93_109 (by decide) (by decide) rfl
  have a53_109 := combine a53_81 a81_109 (by decide) (by decide) rfl
  have a0_109 := combine a0_53 a53_109 (by decide) (by decide) rfl
  have a113_121 := combine z113 z117 (by decide) (by decide) rfl
  have a109_121 := combine z109 a113_121 (by decide) (by decide) rfl
  have a121_129 := combine z121 z125 (by decide) (by decide) rfl
  have a129_137 := combine z129 z133 (by decide) (by decide) rfl
  have a121_137 := combine a121_129 a129_137 (by decide) (by decide) rfl
  have a109_137 := combine a109_121 a121_137 (by decide) (by decide) rfl
  have a141_149 := combine z141 z145 (by decide) (by decide) rfl
  have a137_149 := combine z137 a141_149 (by decide) (by decide) rfl
  have a149_157 := combine z149 z153 (by decide) (by decide) rfl
  have a157_165 := combine z157 z161 (by decide) (by decide) rfl
  have a149_165 := combine a149_157 a157_165 (by decide) (by decide) rfl
  have a137_165 := combine a137_149 a149_165 (by decide) (by decide) rfl
  have a109_165 := combine a109_137 a137_165 (by decide) (by decide) rfl
  have a169_177 := combine z169 z173 (by decide) (by decide) rfl
  have a165_177 := combine z165 a169_177 (by decide) (by decide) rfl
  have a177_185 := combine z177 z181 (by decide) (by decide) rfl
  have a185_193 := combine z185 z189 (by decide) (by decide) rfl
  have a177_193 := combine a177_185 a185_193 (by decide) (by decide) rfl
  have a165_193 := combine a165_177 a177_193 (by decide) (by decide) rfl
  have a193_201 := combine z193 z197 (by decide) (by decide) rfl
  have a201_209 := combine z201 z205 (by decide) (by decide) rfl
  have a193_209 := combine a193_201 a201_209 (by decide) (by decide) rfl
  have a209_217 := combine z209 z213 (by decide) (by decide) rfl
  have a217_225 := combine z217 z221 (by decide) (by decide) rfl
  have a209_225 := combine a209_217 a217_225 (by decide) (by decide) rfl
  have a193_225 := combine a193_209 a209_225 (by decide) (by decide) rfl
  have a165_225 := combine a165_193 a193_225 (by decide) (by decide) rfl
  have a109_225 := combine a109_165 a165_225 (by decide) (by decide) rfl
  have a0_225 := combine a0_109 a109_225 (by decide) (by decide) rfl
  exact a0_225

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem prior1 : Band 225 453 ((((((laneA[56]! * laneB[56]!) * ((laneA[57]! * laneB[57]!) * (laneA[58]! * laneB[58]!))) * (((laneA[59]! * laneB[59]!) * (laneA[60]! * laneB[60]!)) * ((laneA[61]! * laneB[61]!) * (laneA[62]! * laneB[62]!)))) * (((laneA[63]! * laneB[63]!) * ((laneA[64]! * laneB[64]!) * (laneA[65]! * laneB[65]!))) * (((laneA[66]! * laneB[66]!) * (laneA[67]! * laneB[67]!)) * ((laneA[68]! * laneB[68]!) * (laneA[69]! * laneB[69]!))))) * ((((laneA[70]! * laneB[70]!) * ((laneA[71]! * laneB[71]!) * (laneA[72]! * laneB[72]!))) * (((laneA[73]! * laneB[73]!) * (laneA[74]! * laneB[74]!)) * ((laneA[75]! * laneB[75]!) * (laneA[76]! * laneB[76]!)))) * (((laneA[77]! * laneB[77]!) * ((laneA[78]! * laneB[78]!) * (laneA[79]! * laneB[79]!))) * (((laneA[80]! * laneB[80]!) * (laneA[81]! * laneB[81]!)) * ((laneA[82]! * laneB[82]!) * (laneA[83]! * laneB[83]!)))))) * (((((laneA[84]! * laneB[84]!) * ((laneA[85]! * laneB[85]!) * (laneA[86]! * laneB[86]!))) * (((laneA[87]! * laneB[87]!) * (laneA[88]! * laneB[88]!)) * ((laneA[89]! * laneB[89]!) * (laneA[90]! * laneB[90]!)))) * (((laneA[91]! * laneB[91]!) * ((laneA[92]! * laneB[92]!) * (laneA[93]! * laneB[93]!))) * (((laneA[94]! * laneB[94]!) * (laneA[95]! * laneB[95]!)) * ((laneA[96]! * laneB[96]!) * (laneA[97]! * laneB[97]!))))) * ((((laneA[98]! * laneB[98]!) * ((laneA[99]! * laneB[99]!) * (laneA[100]! * laneB[100]!))) * (((laneA[101]! * laneB[101]!) * (laneA[102]! * laneB[102]!)) * ((laneA[103]! * laneB[103]!) * (laneA[104]! * laneB[104]!)))) * ((((laneA[105]! * laneB[105]!) * (laneA[106]! * laneB[106]!)) * ((laneA[107]! * laneB[107]!) * (laneA[108]! * laneB[108]!))) * (((laneA[109]! * laneB[109]!) * (laneA[110]! * laneB[110]!)) * ((laneA[111]! * laneB[111]!) * (laneA[112]! * laneB[112]!))))))) := by
  have z225 : Band 225 229 (laneA[56]! * laneB[56]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z229 : Band 229 233 (laneA[57]! * laneB[57]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z233 : Band 233 237 (laneA[58]! * laneB[58]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z237 : Band 237 241 (laneA[59]! * laneB[59]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z241 : Band 241 245 (laneA[60]! * laneB[60]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z245 : Band 245 249 (laneA[61]! * laneB[61]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z249 : Band 249 253 (laneA[62]! * laneB[62]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z253 : Band 253 257 (laneA[63]! * laneB[63]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z257 : Band 257 261 (laneA[64]! * laneB[64]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z261 : Band 261 265 (laneA[65]! * laneB[65]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z265 : Band 265 269 (laneA[66]! * laneB[66]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z269 : Band 269 273 (laneA[67]! * laneB[67]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z273 : Band 273 277 (laneA[68]! * laneB[68]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z277 : Band 277 281 (laneA[69]! * laneB[69]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z281 : Band 281 285 (laneA[70]! * laneB[70]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z285 : Band 285 289 (laneA[71]! * laneB[71]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z289 : Band 289 293 (laneA[72]! * laneB[72]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z293 : Band 293 297 (laneA[73]! * laneB[73]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z297 : Band 297 301 (laneA[74]! * laneB[74]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z301 : Band 301 305 (laneA[75]! * laneB[75]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z305 : Band 305 309 (laneA[76]! * laneB[76]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z309 : Band 309 313 (laneA[77]! * laneB[77]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z313 : Band 313 317 (laneA[78]! * laneB[78]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z317 : Band 317 321 (laneA[79]! * laneB[79]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z321 : Band 321 325 (laneA[80]! * laneB[80]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z325 : Band 325 329 (laneA[81]! * laneB[81]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z329 : Band 329 333 (laneA[82]! * laneB[82]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z333 : Band 333 337 (laneA[83]! * laneB[83]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z337 : Band 337 341 (laneA[84]! * laneB[84]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z341 : Band 341 345 (laneA[85]! * laneB[85]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z345 : Band 345 349 (laneA[86]! * laneB[86]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z349 : Band 349 353 (laneA[87]! * laneB[87]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z353 : Band 353 357 (laneA[88]! * laneB[88]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z357 : Band 357 361 (laneA[89]! * laneB[89]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z361 : Band 361 365 (laneA[90]! * laneB[90]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z365 : Band 365 369 (laneA[91]! * laneB[91]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z369 : Band 369 373 (laneA[92]! * laneB[92]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z373 : Band 373 377 (laneA[93]! * laneB[93]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z377 : Band 377 381 (laneA[94]! * laneB[94]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z381 : Band 381 385 (laneA[95]! * laneB[95]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z385 : Band 385 389 (laneA[96]! * laneB[96]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z389 : Band 389 393 (laneA[97]! * laneB[97]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z393 : Band 393 397 (laneA[98]! * laneB[98]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z397 : Band 397 401 (laneA[99]! * laneB[99]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z401 : Band 401 405 (laneA[100]! * laneB[100]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z405 : Band 405 409 (laneA[101]! * laneB[101]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z409 : Band 409 413 (laneA[102]! * laneB[102]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z413 : Band 413 417 (laneA[103]! * laneB[103]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z417 : Band 417 421 (laneA[104]! * laneB[104]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z421 : Band 421 425 (laneA[105]! * laneB[105]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z425 : Band 425 429 (laneA[106]! * laneB[106]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z429 : Band 429 433 (laneA[107]! * laneB[107]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z433 : Band 433 437 (laneA[108]! * laneB[108]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z437 : Band 437 441 (laneA[109]! * laneB[109]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z441 : Band 441 445 (laneA[110]! * laneB[110]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z445 : Band 445 449 (laneA[111]! * laneB[111]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have z449 : Band 449 453 (laneA[112]! * laneB[112]!) :=
    certifiedPair (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have a229_237 := combine z229 z233 (by decide) (by decide) rfl
  have a225_237 := combine z225 a229_237 (by decide) (by decide) rfl
  have a237_245 := combine z237 z241 (by decide) (by decide) rfl
  have a245_253 := combine z245 z249 (by decide) (by decide) rfl
  have a237_253 := combine a237_245 a245_253 (by decide) (by decide) rfl
  have a225_253 := combine a225_237 a237_253 (by decide) (by decide) rfl
  have a257_265 := combine z257 z261 (by decide) (by decide) rfl
  have a253_265 := combine z253 a257_265 (by decide) (by decide) rfl
  have a265_273 := combine z265 z269 (by decide) (by decide) rfl
  have a273_281 := combine z273 z277 (by decide) (by decide) rfl
  have a265_281 := combine a265_273 a273_281 (by decide) (by decide) rfl
  have a253_281 := combine a253_265 a265_281 (by decide) (by decide) rfl
  have a225_281 := combine a225_253 a253_281 (by decide) (by decide) rfl
  have a285_293 := combine z285 z289 (by decide) (by decide) rfl
  have a281_293 := combine z281 a285_293 (by decide) (by decide) rfl
  have a293_301 := combine z293 z297 (by decide) (by decide) rfl
  have a301_309 := combine z301 z305 (by decide) (by decide) rfl
  have a293_309 := combine a293_301 a301_309 (by decide) (by decide) rfl
  have a281_309 := combine a281_293 a293_309 (by decide) (by decide) rfl
  have a313_321 := combine z313 z317 (by decide) (by decide) rfl
  have a309_321 := combine z309 a313_321 (by decide) (by decide) rfl
  have a321_329 := combine z321 z325 (by decide) (by decide) rfl
  have a329_337 := combine z329 z333 (by decide) (by decide) rfl
  have a321_337 := combine a321_329 a329_337 (by decide) (by decide) rfl
  have a309_337 := combine a309_321 a321_337 (by decide) (by decide) rfl
  have a281_337 := combine a281_309 a309_337 (by decide) (by decide) rfl
  have a225_337 := combine a225_281 a281_337 (by decide) (by decide) rfl
  have a341_349 := combine z341 z345 (by decide) (by decide) rfl
  have a337_349 := combine z337 a341_349 (by decide) (by decide) rfl
  have a349_357 := combine z349 z353 (by decide) (by decide) rfl
  have a357_365 := combine z357 z361 (by decide) (by decide) rfl
  have a349_365 := combine a349_357 a357_365 (by decide) (by decide) rfl
  have a337_365 := combine a337_349 a349_365 (by decide) (by decide) rfl
  have a369_377 := combine z369 z373 (by decide) (by decide) rfl
  have a365_377 := combine z365 a369_377 (by decide) (by decide) rfl
  have a377_385 := combine z377 z381 (by decide) (by decide) rfl
  have a385_393 := combine z385 z389 (by decide) (by decide) rfl
  have a377_393 := combine a377_385 a385_393 (by decide) (by decide) rfl
  have a365_393 := combine a365_377 a377_393 (by decide) (by decide) rfl
  have a337_393 := combine a337_365 a365_393 (by decide) (by decide) rfl
  have a397_405 := combine z397 z401 (by decide) (by decide) rfl
  have a393_405 := combine z393 a397_405 (by decide) (by decide) rfl
  have a405_413 := combine z405 z409 (by decide) (by decide) rfl
  have a413_421 := combine z413 z417 (by decide) (by decide) rfl
  have a405_421 := combine a405_413 a413_421 (by decide) (by decide) rfl
  have a393_421 := combine a393_405 a405_421 (by decide) (by decide) rfl
  have a421_429 := combine z421 z425 (by decide) (by decide) rfl
  have a429_437 := combine z429 z433 (by decide) (by decide) rfl
  have a421_437 := combine a421_429 a429_437 (by decide) (by decide) rfl
  have a437_445 := combine z437 z441 (by decide) (by decide) rfl
  have a445_453 := combine z445 z449 (by decide) (by decide) rfl
  have a437_453 := combine a437_445 a445_453 (by decide) (by decide) rfl
  have a421_453 := combine a421_437 a437_453 (by decide) (by decide) rfl
  have a393_453 := combine a393_421 a421_453 (by decide) (by decide) rfl
  have a337_453 := combine a337_393 a393_453 (by decide) (by decide) rfl
  have a225_453 := combine a225_337 a337_453 (by decide) (by decide) rfl
  exact a225_453

set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem interval : wins 475187712 550160896 = 315981 := by
  have t453 : tables[0]! = stencil 453 := by decide +kernel
  have z453 : Band 453 454 mats[1]! := certify (by decide) (by decide) t453 (by decide +kernel)
  have t454 : tables[1]! = stencil 454 := by decide +kernel
  have z454 : Band 454 455 mats[2]! := certify (by decide) (by decide) t454 (by decide +kernel)
  have t455 : tables[2]! = stencil 455 := by decide +kernel
  have z455 : Band 455 456 mats[3]! := certify (by decide) (by decide) t455 (by decide +kernel)
  have t456 : tables[3]! = stencil 456 := by decide +kernel
  have z456 : Band 456 457 mats[4]! := certify (by decide) (by decide) t456 (by decide +kernel)
  have t457 : tables[4]! = stencil 457 := by decide +kernel
  have z457 : Band 457 458 mats[5]! := certify (by decide) (by decide) t457 (by decide +kernel)
  have t458 : tables[5]! = stencil 458 := by decide +kernel
  have z458 : Band 458 459 mats[6]! := certify (by decide) (by decide) t458 (by decide +kernel)
  have t459 : tables[6]! = stencil 459 := by decide +kernel
  have z459 : Band 459 460 mats[7]! := certify (by decide) (by decide) t459 (by decide +kernel)
  have t460 : tables[7]! = stencil 460 := by decide +kernel
  have z460 : Band 460 461 mats[8]! := certify (by decide) (by decide) t460 (by decide +kernel)
  have t461 : tables[8]! = stencil 461 := by decide +kernel
  have z461 : Band 461 462 mats[9]! := certify (by decide) (by decide) t461 (by decide +kernel)
  have t462 : tables[9]! = stencil 462 := by decide +kernel
  have z462 : Band 462 463 mats[10]! := certify (by decide) (by decide) t462 (by decide +kernel)
  have t463 : tables[10]! = stencil 463 := by decide +kernel
  have z463 : Band 463 464 mats[11]! := certify (by decide) (by decide) t463 (by decide +kernel)
  have t464 : tables[11]! = stencil 464 := by decide +kernel
  have z464 : Band 464 465 mats[12]! := certify (by decide) (by decide) t464 (by decide +kernel)
  have t465 : tables[12]! = stencil 465 := by decide +kernel
  have z465 : Band 465 466 mats[13]! := certify (by decide) (by decide) t465 (by decide +kernel)
  have t466 : tables[13]! = stencil 466 := by decide +kernel
  have z466 : Band 466 467 mats[14]! := certify (by decide) (by decide) t466 (by decide +kernel)
  have t467 : tables[14]! = stencil 467 := by decide +kernel
  have z467 : Band 467 468 mats[15]! := certify (by decide) (by decide) t467 (by decide +kernel)
  have t468 : tables[15]! = stencil 468 := by decide +kernel
  have z468 : Band 468 469 mats[16]! := certify (by decide) (by decide) t468 (by decide +kernel)
  have t469 : tables[16]! = stencil 469 := by decide +kernel
  have z469 : Band 469 470 mats[17]! := certify (by decide) (by decide) t469 (by decide +kernel)
  have t470 : tables[17]! = stencil 470 := by decide +kernel
  have z470 : Band 470 471 mats[18]! := certify (by decide) (by decide) t470 (by decide +kernel)
  have t471 : tables[18]! = stencil 471 := by decide +kernel
  have z471 : Band 471 472 mats[19]! := certify (by decide) (by decide) t471 (by decide +kernel)
  have t472 : tables[19]! = stencil 472 := by decide +kernel
  have z472 : Band 472 473 mats[20]! := certify (by decide) (by decide) t472 (by decide +kernel)
  have t473 : tables[20]! = stencil 473 := by decide +kernel
  have z473 : Band 473 474 mats[21]! := certify (by decide) (by decide) t473 (by decide +kernel)
  have t474 : tables[21]! = stencil 474 := by decide +kernel
  have z474 : Band 474 475 mats[22]! := certify (by decide) (by decide) t474 (by decide +kernel)
  have t475 : tables[22]! = stencil 475 := by decide +kernel
  have z475 : Band 475 476 mats[23]! := certify (by decide) (by decide) t475 (by decide +kernel)
  have t476 : tables[23]! = stencil 476 := by decide +kernel
  have z476 : Band 476 477 mats[24]! := certify (by decide) (by decide) t476 (by decide +kernel)
  have t477 : tables[24]! = stencil 477 := by decide +kernel
  have z477 : Band 477 478 mats[25]! := certify (by decide) (by decide) t477 (by decide +kernel)
  have t478 : tables[25]! = stencil 478 := by decide +kernel
  have z478 : Band 478 479 mats[26]! := certify (by decide) (by decide) t478 (by decide +kernel)
  have t479 : tables[26]! = stencil 479 := by decide +kernel
  have z479 : Band 479 480 mats[27]! := certify (by decide) (by decide) t479 (by decide +kernel)
  have t480 : tables[27]! = stencil 480 := by decide +kernel
  have z480 : Band 480 481 mats[28]! := certify (by decide) (by decide) t480 (by decide +kernel)
  have t481 : tables[28]! = stencil 481 := by decide +kernel
  have z481 : Band 481 482 mats[29]! := certify (by decide) (by decide) t481 (by decide +kernel)
  have t482 : tables[29]! = stencil 482 := by decide +kernel
  have z482 : Band 482 483 mats[30]! := certify (by decide) (by decide) t482 (by decide +kernel)
  have t483 : tables[30]! = stencil 483 := by decide +kernel
  have z483 : Band 483 484 mats[31]! := certify (by decide) (by decide) t483 (by decide +kernel)
  have t484 : tables[31]! = stencil 484 := by decide +kernel
  have z484 : Band 484 485 mats[32]! := certify (by decide) (by decide) t484 (by decide +kernel)
  have t485 : tables[32]! = stencil 485 := by decide +kernel
  have z485 : Band 485 486 mats[33]! := certify (by decide) (by decide) t485 (by decide +kernel)
  have t486 : tables[33]! = stencil 486 := by decide +kernel
  have z486 : Band 486 487 mats[34]! := certify (by decide) (by decide) t486 (by decide +kernel)
  have t487 : tables[34]! = stencil 487 := by decide +kernel
  have z487 : Band 487 488 mats[35]! := certify (by decide) (by decide) t487 (by decide +kernel)
  have t488 : tables[35]! = stencil 488 := by decide +kernel
  have z488 : Band 488 489 mats[36]! := certify (by decide) (by decide) t488 (by decide +kernel)
  have t489 : tables[36]! = stencil 489 := by decide +kernel
  have z489 : Band 489 490 mats[37]! := certify (by decide) (by decide) t489 (by decide +kernel)
  have t490 : tables[37]! = stencil 490 := by decide +kernel
  have z490 : Band 490 491 mats[38]! := certify (by decide) (by decide) t490 (by decide +kernel)
  have t491 : tables[38]! = stencil 491 := by decide +kernel
  have z491 : Band 491 492 mats[39]! := certify (by decide) (by decide) t491 (by decide +kernel)
  have t492 : tables[39]! = stencil 492 := by decide +kernel
  have z492 : Band 492 493 mats[40]! := certify (by decide) (by decide) t492 (by decide +kernel)
  have t493 : tables[40]! = stencil 493 := by decide +kernel
  have z493 : Band 493 494 mats[41]! := certify (by decide) (by decide) t493 (by decide +kernel)
  have t494 : tables[41]! = stencil 494 := by decide +kernel
  have z494 : Band 494 495 mats[42]! := certify (by decide) (by decide) t494 (by decide +kernel)
  have t495 : tables[42]! = stencil 495 := by decide +kernel
  have z495 : Band 495 496 mats[43]! := certify (by decide) (by decide) t495 (by decide +kernel)
  have t496 : tables[43]! = stencil 496 := by decide +kernel
  have z496 : Band 496 497 mats[44]! := certify (by decide) (by decide) t496 (by decide +kernel)
  have t497 : tables[44]! = stencil 497 := by decide +kernel
  have z497 : Band 497 498 mats[45]! := certify (by decide) (by decide) t497 (by decide +kernel)
  have t498 : tables[45]! = stencil 498 := by decide +kernel
  have z498 : Band 498 499 mats[46]! := certify (by decide) (by decide) t498 (by decide +kernel)
  have t499 : tables[46]! = stencil 499 := by decide +kernel
  have z499 : Band 499 500 mats[47]! := certify (by decide) (by decide) t499 (by decide +kernel)
  have t500 : tables[47]! = stencil 500 := by decide +kernel
  have z500 : Band 500 501 mats[48]! := certify (by decide) (by decide) t500 (by decide +kernel)
  have t501 : tables[48]! = stencil 501 := by decide +kernel
  have z501 : Band 501 502 mats[49]! := certify (by decide) (by decide) t501 (by decide +kernel)
  have t502 : tables[49]! = stencil 502 := by decide +kernel
  have z502 : Band 502 503 mats[50]! := certify (by decide) (by decide) t502 (by decide +kernel)
  have t503 : tables[50]! = stencil 503 := by decide +kernel
  have z503 : Band 503 504 mats[51]! := certify (by decide) (by decide) t503 (by decide +kernel)
  have t504 : tables[51]! = stencil 504 := by decide +kernel
  have z504 : Band 504 505 mats[52]! := certify (by decide) (by decide) t504 (by decide +kernel)
  have t505 : tables[52]! = stencil 505 := by decide +kernel
  have z505 : Band 505 506 mats[53]! := certify (by decide) (by decide) t505 (by decide +kernel)
  have t506 : tables[53]! = stencil 506 := by decide +kernel
  have z506 : Band 506 507 mats[54]! := certify (by decide) (by decide) t506 (by decide +kernel)
  have t507 : tables[54]! = stencil 507 := by decide +kernel
  have z507 : Band 507 508 mats[55]! := certify (by decide) (by decide) t507 (by decide +kernel)
  have t508 : tables[55]! = stencil 508 := by decide +kernel
  have z508 : Band 508 509 mats[56]! := certify (by decide) (by decide) t508 (by decide +kernel)
  have t509 : tables[56]! = stencil 509 := by decide +kernel
  have z509 : Band 509 510 mats[57]! := certify (by decide) (by decide) t509 (by decide +kernel)
  have t510 : tables[57]! = stencil 510 := by decide +kernel
  have z510 : Band 510 511 mats[58]! := certify (by decide) (by decide) t510 (by decide +kernel)
  have t511 : tables[58]! = stencil 511 := by decide +kernel
  have z511 : Band 511 512 mats[59]! := certify (by decide) (by decide) t511 (by decide +kernel)
  have t512 : tables[59]! = stencil 512 := by decide +kernel
  have z512 : Band 512 513 mats[60]! := certify (by decide) (by decide) t512 (by decide +kernel)
  have t513 : tables[60]! = stencil 513 := by decide +kernel
  have z513 : Band 513 514 mats[61]! := certify (by decide) (by decide) t513 (by decide +kernel)
  have t514 : tables[61]! = stencil 514 := by decide +kernel
  have z514 : Band 514 515 mats[62]! := certify (by decide) (by decide) t514 (by decide +kernel)
  have t515 : tables[62]! = stencil 515 := by decide +kernel
  have z515 : Band 515 516 mats[63]! := certify (by decide) (by decide) t515 (by decide +kernel)
  have t516 : tables[63]! = stencil 516 := by decide +kernel
  have z516 : Band 516 517 mats[64]! := certify (by decide) (by decide) t516 (by decide +kernel)
  have t517 : tables[64]! = stencil 517 := by decide +kernel
  have z517 : Band 517 518 mats[65]! := certify (by decide) (by decide) t517 (by decide +kernel)
  have t518 : tables[65]! = stencil 518 := by decide +kernel
  have z518 : Band 518 519 mats[66]! := certify (by decide) (by decide) t518 (by decide +kernel)
  have t519 : tables[66]! = stencil 519 := by decide +kernel
  have z519 : Band 519 520 mats[67]! := certify (by decide) (by decide) t519 (by decide +kernel)
  have t520 : tables[67]! = stencil 520 := by decide +kernel
  have z520 : Band 520 521 mats[68]! := certify (by decide) (by decide) t520 (by decide +kernel)
  have t521 : tables[68]! = stencil 521 := by decide +kernel
  have z521 : Band 521 522 mats[69]! := certify (by decide) (by decide) t521 (by decide +kernel)
  have t522 : tables[69]! = stencil 522 := by decide +kernel
  have z522 : Band 522 523 mats[70]! := certify (by decide) (by decide) t522 (by decide +kernel)
  have t523 : tables[70]! = stencil 523 := by decide +kernel
  have z523 : Band 523 524 mats[71]! := certify (by decide) (by decide) t523 (by decide +kernel)
  have t524 : tables[71]! = stencil 524 := by decide +kernel
  have z524 : Band 524 525 mats[72]! := certify (by decide) (by decide) t524 (by decide +kernel)
  have a0_453 := combine prior0 prior1 (by decide) (by decide) rfl
  have a453_455 := combine z453 z454 (by decide) (by decide) rfl
  have a455_457 := combine z455 z456 (by decide) (by decide) rfl
  have a453_457 := combine a453_455 a455_457 (by decide) (by decide) rfl
  have a457_459 := combine z457 z458 (by decide) (by decide) rfl
  have a460_462 := combine z460 z461 (by decide) (by decide) rfl
  have a459_462 := combine z459 a460_462 (by decide) (by decide) rfl
  have a457_462 := combine a457_459 a459_462 (by decide) (by decide) rfl
  have a453_462 := combine a453_457 a457_462 (by decide) (by decide) rfl
  have a462_464 := combine z462 z463 (by decide) (by decide) rfl
  have a464_466 := combine z464 z465 (by decide) (by decide) rfl
  have a462_466 := combine a462_464 a464_466 (by decide) (by decide) rfl
  have a466_468 := combine z466 z467 (by decide) (by decide) rfl
  have a469_471 := combine z469 z470 (by decide) (by decide) rfl
  have a468_471 := combine z468 a469_471 (by decide) (by decide) rfl
  have a466_471 := combine a466_468 a468_471 (by decide) (by decide) rfl
  have a462_471 := combine a462_466 a466_471 (by decide) (by decide) rfl
  have a453_471 := combine a453_462 a462_471 (by decide) (by decide) rfl
  have a471_473 := combine z471 z472 (by decide) (by decide) rfl
  have a473_475 := combine z473 z474 (by decide) (by decide) rfl
  have a471_475 := combine a471_473 a473_475 (by decide) (by decide) rfl
  have a475_477 := combine z475 z476 (by decide) (by decide) rfl
  have a478_480 := combine z478 z479 (by decide) (by decide) rfl
  have a477_480 := combine z477 a478_480 (by decide) (by decide) rfl
  have a475_480 := combine a475_477 a477_480 (by decide) (by decide) rfl
  have a471_480 := combine a471_475 a475_480 (by decide) (by decide) rfl
  have a480_482 := combine z480 z481 (by decide) (by decide) rfl
  have a482_484 := combine z482 z483 (by decide) (by decide) rfl
  have a480_484 := combine a480_482 a482_484 (by decide) (by decide) rfl
  have a484_486 := combine z484 z485 (by decide) (by decide) rfl
  have a487_489 := combine z487 z488 (by decide) (by decide) rfl
  have a486_489 := combine z486 a487_489 (by decide) (by decide) rfl
  have a484_489 := combine a484_486 a486_489 (by decide) (by decide) rfl
  have a480_489 := combine a480_484 a484_489 (by decide) (by decide) rfl
  have a471_489 := combine a471_480 a480_489 (by decide) (by decide) rfl
  have a453_489 := combine a453_471 a471_489 (by decide) (by decide) rfl
  have a489_491 := combine z489 z490 (by decide) (by decide) rfl
  have a491_493 := combine z491 z492 (by decide) (by decide) rfl
  have a489_493 := combine a489_491 a491_493 (by decide) (by decide) rfl
  have a493_495 := combine z493 z494 (by decide) (by decide) rfl
  have a496_498 := combine z496 z497 (by decide) (by decide) rfl
  have a495_498 := combine z495 a496_498 (by decide) (by decide) rfl
  have a493_498 := combine a493_495 a495_498 (by decide) (by decide) rfl
  have a489_498 := combine a489_493 a493_498 (by decide) (by decide) rfl
  have a498_500 := combine z498 z499 (by decide) (by decide) rfl
  have a500_502 := combine z500 z501 (by decide) (by decide) rfl
  have a498_502 := combine a498_500 a500_502 (by decide) (by decide) rfl
  have a502_504 := combine z502 z503 (by decide) (by decide) rfl
  have a505_507 := combine z505 z506 (by decide) (by decide) rfl
  have a504_507 := combine z504 a505_507 (by decide) (by decide) rfl
  have a502_507 := combine a502_504 a504_507 (by decide) (by decide) rfl
  have a498_507 := combine a498_502 a502_507 (by decide) (by decide) rfl
  have a489_507 := combine a489_498 a498_507 (by decide) (by decide) rfl
  have a507_509 := combine z507 z508 (by decide) (by decide) rfl
  have a509_511 := combine z509 z510 (by decide) (by decide) rfl
  have a507_511 := combine a507_509 a509_511 (by decide) (by decide) rfl
  have a511_513 := combine z511 z512 (by decide) (by decide) rfl
  have a514_516 := combine z514 z515 (by decide) (by decide) rfl
  have a513_516 := combine z513 a514_516 (by decide) (by decide) rfl
  have a511_516 := combine a511_513 a513_516 (by decide) (by decide) rfl
  have a507_516 := combine a507_511 a511_516 (by decide) (by decide) rfl
  have a516_518 := combine z516 z517 (by decide) (by decide) rfl
  have a518_520 := combine z518 z519 (by decide) (by decide) rfl
  have a516_520 := combine a516_518 a518_520 (by decide) (by decide) rfl
  have a520_522 := combine z520 z521 (by decide) (by decide) rfl
  have a523_525 := combine z523 z524 (by decide) (by decide) rfl
  have a522_525 := combine z522 a523_525 (by decide) (by decide) rfl
  have a520_525 := combine a520_522 a522_525 (by decide) (by decide) rfl
  have a516_525 := combine a516_520 a520_525 (by decide) (by decide) rfl
  have a507_525 := combine a507_516 a516_525 (by decide) (by decide) rfl
  have a489_525 := combine a489_507 a507_525 (by decide) (by decide) rfl
  have a453_525 := combine a453_489 a489_525 (by decide) (by decide) rfl
  have a0_525 := combine a0_453 a453_525 (by decide) (by decide) rfl
  have complete : Covers big 550502400 := by
    rw [show big = (((((((mats[0]! * ((laneA[0]! * laneB[0]!) * (laneA[1]! * laneB[1]!))) * (((laneA[2]! * laneB[2]!) * (laneA[3]! * laneB[3]!)) * ((laneA[4]! * laneB[4]!) * (laneA[5]! * laneB[5]!)))) * (((laneA[6]! * laneB[6]!) * ((laneA[7]! * laneB[7]!) * (laneA[8]! * laneB[8]!))) * (((laneA[9]! * laneB[9]!) * (laneA[10]! * laneB[10]!)) * ((laneA[11]! * laneB[11]!) * (laneA[12]! * laneB[12]!))))) * ((((laneA[13]! * laneB[13]!) * ((laneA[14]! * laneB[14]!) * (laneA[15]! * laneB[15]!))) * (((laneA[16]! * laneB[16]!) * (laneA[17]! * laneB[17]!)) * ((laneA[18]! * laneB[18]!) * (laneA[19]! * laneB[19]!)))) * (((laneA[20]! * laneB[20]!) * ((laneA[21]! * laneB[21]!) * (laneA[22]! * laneB[22]!))) * (((laneA[23]! * laneB[23]!) * (laneA[24]! * laneB[24]!)) * ((laneA[25]! * laneB[25]!) * (laneA[26]! * laneB[26]!)))))) * (((((laneA[27]! * laneB[27]!) * ((laneA[28]! * laneB[28]!) * (laneA[29]! * laneB[29]!))) * (((laneA[30]! * laneB[30]!) * (laneA[31]! * laneB[31]!)) * ((laneA[32]! * laneB[32]!) * (laneA[33]! * laneB[33]!)))) * (((laneA[34]! * laneB[34]!) * ((laneA[35]! * laneB[35]!) * (laneA[36]! * laneB[36]!))) * (((laneA[37]! * laneB[37]!) * (laneA[38]! * laneB[38]!)) * ((laneA[39]! * laneB[39]!) * (laneA[40]! * laneB[40]!))))) * ((((laneA[41]! * laneB[41]!) * ((laneA[42]! * laneB[42]!) * (laneA[43]! * laneB[43]!))) * (((laneA[44]! * laneB[44]!) * (laneA[45]! * laneB[45]!)) * ((laneA[46]! * laneB[46]!) * (laneA[47]! * laneB[47]!)))) * ((((laneA[48]! * laneB[48]!) * (laneA[49]! * laneB[49]!)) * ((laneA[50]! * laneB[50]!) * (laneA[51]! * laneB[51]!))) * (((laneA[52]! * laneB[52]!) * (laneA[53]! * laneB[53]!)) * ((laneA[54]! * laneB[54]!) * (laneA[55]! * laneB[55]!))))))) * ((((((laneA[56]! * laneB[56]!) * ((laneA[57]! * laneB[57]!) * (laneA[58]! * laneB[58]!))) * (((laneA[59]! * laneB[59]!) * (laneA[60]! * laneB[60]!)) * ((laneA[61]! * laneB[61]!) * (laneA[62]! * laneB[62]!)))) * (((laneA[63]! * laneB[63]!) * ((laneA[64]! * laneB[64]!) * (laneA[65]! * laneB[65]!))) * (((laneA[66]! * laneB[66]!) * (laneA[67]! * laneB[67]!)) * ((laneA[68]! * laneB[68]!) * (laneA[69]! * laneB[69]!))))) * ((((laneA[70]! * laneB[70]!) * ((laneA[71]! * laneB[71]!) * (laneA[72]! * laneB[72]!))) * (((laneA[73]! * laneB[73]!) * (laneA[74]! * laneB[74]!)) * ((laneA[75]! * laneB[75]!) * (laneA[76]! * laneB[76]!)))) * (((laneA[77]! * laneB[77]!) * ((laneA[78]! * laneB[78]!) * (laneA[79]! * laneB[79]!))) * (((laneA[80]! * laneB[80]!) * (laneA[81]! * laneB[81]!)) * ((laneA[82]! * laneB[82]!) * (laneA[83]! * laneB[83]!)))))) * (((((laneA[84]! * laneB[84]!) * ((laneA[85]! * laneB[85]!) * (laneA[86]! * laneB[86]!))) * (((laneA[87]! * laneB[87]!) * (laneA[88]! * laneB[88]!)) * ((laneA[89]! * laneB[89]!) * (laneA[90]! * laneB[90]!)))) * (((laneA[91]! * laneB[91]!) * ((laneA[92]! * laneB[92]!) * (laneA[93]! * laneB[93]!))) * (((laneA[94]! * laneB[94]!) * (laneA[95]! * laneB[95]!)) * ((laneA[96]! * laneB[96]!) * (laneA[97]! * laneB[97]!))))) * ((((laneA[98]! * laneB[98]!) * ((laneA[99]! * laneB[99]!) * (laneA[100]! * laneB[100]!))) * (((laneA[101]! * laneB[101]!) * (laneA[102]! * laneB[102]!)) * ((laneA[103]! * laneB[103]!) * (laneA[104]! * laneB[104]!)))) * ((((laneA[105]! * laneB[105]!) * (laneA[106]! * laneB[106]!)) * ((laneA[107]! * laneB[107]!) * (laneA[108]! * laneB[108]!))) * (((laneA[109]! * laneB[109]!) * (laneA[110]! * laneB[110]!)) * ((laneA[111]! * laneB[111]!) * (laneA[112]! * laneB[112]!)))))))) * ((((((mats[1]! * mats[2]!) * (mats[3]! * mats[4]!)) * ((mats[5]! * mats[6]!) * (mats[7]! * (mats[8]! * mats[9]!)))) * (((mats[10]! * mats[11]!) * (mats[12]! * mats[13]!)) * ((mats[14]! * mats[15]!) * (mats[16]! * (mats[17]! * mats[18]!))))) * ((((mats[19]! * mats[20]!) * (mats[21]! * mats[22]!)) * ((mats[23]! * mats[24]!) * (mats[25]! * (mats[26]! * mats[27]!)))) * (((mats[28]! * mats[29]!) * (mats[30]! * mats[31]!)) * ((mats[32]! * mats[33]!) * (mats[34]! * (mats[35]! * mats[36]!)))))) * (((((mats[37]! * mats[38]!) * (mats[39]! * mats[40]!)) * ((mats[41]! * mats[42]!) * (mats[43]! * (mats[44]! * mats[45]!)))) * (((mats[46]! * mats[47]!) * (mats[48]! * mats[49]!)) * ((mats[50]! * mats[51]!) * (mats[52]! * (mats[53]! * mats[54]!))))) * ((((mats[55]! * mats[56]!) * (mats[57]! * mats[58]!)) * ((mats[59]! * mats[60]!) * (mats[61]! * (mats[62]! * mats[63]!)))) * (((mats[64]! * mats[65]!) * (mats[66]! * mats[67]!)) * ((mats[68]! * mats[69]!) * (mats[70]! * (mats[71]! * mats[72]!)))))))) by decide +kernel]
    exact band_covered a0_525 (by decide)
  have w453 := slot_ok (k := 453) (l := 475187712) (h := 476053504) complete valid t453 (by decide +kernel)
  have w454 := slot_ok (k := 454) (l := 476053504) (h := 477102080) complete valid t454 (by decide +kernel)
  have w455 := slot_ok (k := 455) (l := 477102080) (h := 478150656) complete valid t455 (by decide +kernel)
  have pool454_455 := stitch w454 w455 (by decide) (by decide)
  have pool453_455 := stitch w453 pool454_455 (by decide) (by decide)
  have v0 : wins 475187712 478150656 = 12634 := total pool453_455 (by decide +kernel)
  have acc0 := v0
  have w456 := slot_ok (k := 456) (l := 478150656) (h := 479199232) complete valid t456 (by decide +kernel)
  have w457 := slot_ok (k := 457) (l := 479199232) (h := 480247808) complete valid t457 (by decide +kernel)
  have w458 := slot_ok (k := 458) (l := 480247808) (h := 481296384) complete valid t458 (by decide +kernel)
  have pool457_458 := stitch w457 w458 (by decide) (by decide)
  have pool456_458 := stitch w456 pool457_458 (by decide) (by decide)
  have v3 : wins 478150656 481296384 = 13356 := total pool456_458 (by decide +kernel)
  have acc3 : wins 475187712 481296384 = 25990 := extend acc0 v3 (by decide) (by decide)
  have w459 := slot_ok (k := 459) (l := 481296384) (h := 482344960) complete valid t459 (by decide +kernel)
  have w460 := slot_ok (k := 460) (l := 482344960) (h := 483393536) complete valid t460 (by decide +kernel)
  have w461 := slot_ok (k := 461) (l := 483393536) (h := 484442112) complete valid t461 (by decide +kernel)
  have pool460_461 := stitch w460 w461 (by decide) (by decide)
  have pool459_461 := stitch w459 pool460_461 (by decide) (by decide)
  have v6 : wins 481296384 484442112 = 13318 := total pool459_461 (by decide +kernel)
  have acc6 : wins 475187712 484442112 = 39308 := extend acc3 v6 (by decide) (by decide)
  have w462 := slot_ok (k := 462) (l := 484442112) (h := 485490688) complete valid t462 (by decide +kernel)
  have w463 := slot_ok (k := 463) (l := 485490688) (h := 486539264) complete valid t463 (by decide +kernel)
  have w464 := slot_ok (k := 464) (l := 486539264) (h := 487587840) complete valid t464 (by decide +kernel)
  have pool463_464 := stitch w463 w464 (by decide) (by decide)
  have pool462_464 := stitch w462 pool463_464 (by decide) (by decide)
  have v9 : wins 484442112 487587840 = 13502 := total pool462_464 (by decide +kernel)
  have acc9 : wins 475187712 487587840 = 52810 := extend acc6 v9 (by decide) (by decide)
  have w465 := slot_ok (k := 465) (l := 487587840) (h := 488636416) complete valid t465 (by decide +kernel)
  have w466 := slot_ok (k := 466) (l := 488636416) (h := 489684992) complete valid t466 (by decide +kernel)
  have w467 := slot_ok (k := 467) (l := 489684992) (h := 490733568) complete valid t467 (by decide +kernel)
  have pool466_467 := stitch w466 w467 (by decide) (by decide)
  have pool465_467 := stitch w465 pool466_467 (by decide) (by decide)
  have v12 : wins 487587840 490733568 = 13379 := total pool465_467 (by decide +kernel)
  have acc12 : wins 475187712 490733568 = 66189 := extend acc9 v12 (by decide) (by decide)
  have w468 := slot_ok (k := 468) (l := 490733568) (h := 491782144) complete valid t468 (by decide +kernel)
  have w469 := slot_ok (k := 469) (l := 491782144) (h := 492830720) complete valid t469 (by decide +kernel)
  have w470 := slot_ok (k := 470) (l := 492830720) (h := 493879296) complete valid t470 (by decide +kernel)
  have pool469_470 := stitch w469 w470 (by decide) (by decide)
  have pool468_470 := stitch w468 pool469_470 (by decide) (by decide)
  have v15 : wins 490733568 493879296 = 13280 := total pool468_470 (by decide +kernel)
  have acc15 : wins 475187712 493879296 = 79469 := extend acc12 v15 (by decide) (by decide)
  have w471 := slot_ok (k := 471) (l := 493879296) (h := 494927872) complete valid t471 (by decide +kernel)
  have w472 := slot_ok (k := 472) (l := 494927872) (h := 495976448) complete valid t472 (by decide +kernel)
  have w473 := slot_ok (k := 473) (l := 495976448) (h := 497025024) complete valid t473 (by decide +kernel)
  have pool472_473 := stitch w472 w473 (by decide) (by decide)
  have pool471_473 := stitch w471 pool472_473 (by decide) (by decide)
  have v18 : wins 493879296 497025024 = 13184 := total pool471_473 (by decide +kernel)
  have acc18 : wins 475187712 497025024 = 92653 := extend acc15 v18 (by decide) (by decide)
  have w474 := slot_ok (k := 474) (l := 497025024) (h := 498073600) complete valid t474 (by decide +kernel)
  have w475 := slot_ok (k := 475) (l := 498073600) (h := 499122176) complete valid t475 (by decide +kernel)
  have w476 := slot_ok (k := 476) (l := 499122176) (h := 500170752) complete valid t476 (by decide +kernel)
  have pool475_476 := stitch w475 w476 (by decide) (by decide)
  have pool474_476 := stitch w474 pool475_476 (by decide) (by decide)
  have v21 : wins 497025024 500170752 = 13137 := total pool474_476 (by decide +kernel)
  have acc21 : wins 475187712 500170752 = 105790 := extend acc18 v21 (by decide) (by decide)
  have w477 := slot_ok (k := 477) (l := 500170752) (h := 501219328) complete valid t477 (by decide +kernel)
  have w478 := slot_ok (k := 478) (l := 501219328) (h := 502267904) complete valid t478 (by decide +kernel)
  have w479 := slot_ok (k := 479) (l := 502267904) (h := 503316480) complete valid t479 (by decide +kernel)
  have pool478_479 := stitch w478 w479 (by decide) (by decide)
  have pool477_479 := stitch w477 pool478_479 (by decide) (by decide)
  have v24 : wins 500170752 503316480 = 13252 := total pool477_479 (by decide +kernel)
  have acc24 : wins 475187712 503316480 = 119042 := extend acc21 v24 (by decide) (by decide)
  have w480 := slot_ok (k := 480) (l := 503316480) (h := 504365056) complete valid t480 (by decide +kernel)
  have w481 := slot_ok (k := 481) (l := 504365056) (h := 505413632) complete valid t481 (by decide +kernel)
  have w482 := slot_ok (k := 482) (l := 505413632) (h := 506462208) complete valid t482 (by decide +kernel)
  have pool481_482 := stitch w481 w482 (by decide) (by decide)
  have pool480_482 := stitch w480 pool481_482 (by decide) (by decide)
  have v27 : wins 503316480 506462208 = 13395 := total pool480_482 (by decide +kernel)
  have acc27 : wins 475187712 506462208 = 132437 := extend acc24 v27 (by decide) (by decide)
  have w483 := slot_ok (k := 483) (l := 506462208) (h := 507510784) complete valid t483 (by decide +kernel)
  have w484 := slot_ok (k := 484) (l := 507510784) (h := 508559360) complete valid t484 (by decide +kernel)
  have w485 := slot_ok (k := 485) (l := 508559360) (h := 509607936) complete valid t485 (by decide +kernel)
  have pool484_485 := stitch w484 w485 (by decide) (by decide)
  have pool483_485 := stitch w483 pool484_485 (by decide) (by decide)
  have v30 : wins 506462208 509607936 = 13247 := total pool483_485 (by decide +kernel)
  have acc30 : wins 475187712 509607936 = 145684 := extend acc27 v30 (by decide) (by decide)
  have w486 := slot_ok (k := 486) (l := 509607936) (h := 510656512) complete valid t486 (by decide +kernel)
  have w487 := slot_ok (k := 487) (l := 510656512) (h := 511705088) complete valid t487 (by decide +kernel)
  have w488 := slot_ok (k := 488) (l := 511705088) (h := 512753664) complete valid t488 (by decide +kernel)
  have pool487_488 := stitch w487 w488 (by decide) (by decide)
  have pool486_488 := stitch w486 pool487_488 (by decide) (by decide)
  have v33 : wins 509607936 512753664 = 13232 := total pool486_488 (by decide +kernel)
  have acc33 : wins 475187712 512753664 = 158916 := extend acc30 v33 (by decide) (by decide)
  have w489 := slot_ok (k := 489) (l := 512753664) (h := 513802240) complete valid t489 (by decide +kernel)
  have w490 := slot_ok (k := 490) (l := 513802240) (h := 514850816) complete valid t490 (by decide +kernel)
  have w491 := slot_ok (k := 491) (l := 514850816) (h := 515899392) complete valid t491 (by decide +kernel)
  have pool490_491 := stitch w490 w491 (by decide) (by decide)
  have pool489_491 := stitch w489 pool490_491 (by decide) (by decide)
  have v36 : wins 512753664 515899392 = 13232 := total pool489_491 (by decide +kernel)
  have acc36 : wins 475187712 515899392 = 172148 := extend acc33 v36 (by decide) (by decide)
  have w492 := slot_ok (k := 492) (l := 515899392) (h := 516947968) complete valid t492 (by decide +kernel)
  have w493 := slot_ok (k := 493) (l := 516947968) (h := 517996544) complete valid t493 (by decide +kernel)
  have w494 := slot_ok (k := 494) (l := 517996544) (h := 519045120) complete valid t494 (by decide +kernel)
  have pool493_494 := stitch w493 w494 (by decide) (by decide)
  have pool492_494 := stitch w492 pool493_494 (by decide) (by decide)
  have v39 : wins 515899392 519045120 = 12986 := total pool492_494 (by decide +kernel)
  have acc39 : wins 475187712 519045120 = 185134 := extend acc36 v39 (by decide) (by decide)
  have w495 := slot_ok (k := 495) (l := 519045120) (h := 520093696) complete valid t495 (by decide +kernel)
  have w496 := slot_ok (k := 496) (l := 520093696) (h := 521142272) complete valid t496 (by decide +kernel)
  have w497 := slot_ok (k := 497) (l := 521142272) (h := 522190848) complete valid t497 (by decide +kernel)
  have pool496_497 := stitch w496 w497 (by decide) (by decide)
  have pool495_497 := stitch w495 pool496_497 (by decide) (by decide)
  have v42 : wins 519045120 522190848 = 13201 := total pool495_497 (by decide +kernel)
  have acc42 : wins 475187712 522190848 = 198335 := extend acc39 v42 (by decide) (by decide)
  have w498 := slot_ok (k := 498) (l := 522190848) (h := 523239424) complete valid t498 (by decide +kernel)
  have w499 := slot_ok (k := 499) (l := 523239424) (h := 524288000) complete valid t499 (by decide +kernel)
  have w500 := slot_ok (k := 500) (l := 524288000) (h := 525336576) complete valid t500 (by decide +kernel)
  have pool499_500 := stitch w499 w500 (by decide) (by decide)
  have pool498_500 := stitch w498 pool499_500 (by decide) (by decide)
  have v45 : wins 522190848 525336576 = 13231 := total pool498_500 (by decide +kernel)
  have acc45 : wins 475187712 525336576 = 211566 := extend acc42 v45 (by decide) (by decide)
  have w501 := slot_ok (k := 501) (l := 525336576) (h := 526385152) complete valid t501 (by decide +kernel)
  have w502 := slot_ok (k := 502) (l := 526385152) (h := 527433728) complete valid t502 (by decide +kernel)
  have w503 := slot_ok (k := 503) (l := 527433728) (h := 528482304) complete valid t503 (by decide +kernel)
  have pool502_503 := stitch w502 w503 (by decide) (by decide)
  have pool501_503 := stitch w501 pool502_503 (by decide) (by decide)
  have v48 : wins 525336576 528482304 = 13165 := total pool501_503 (by decide +kernel)
  have acc48 : wins 475187712 528482304 = 224731 := extend acc45 v48 (by decide) (by decide)
  have w504 := slot_ok (k := 504) (l := 528482304) (h := 529530880) complete valid t504 (by decide +kernel)
  have w505 := slot_ok (k := 505) (l := 529530880) (h := 530579456) complete valid t505 (by decide +kernel)
  have w506 := slot_ok (k := 506) (l := 530579456) (h := 531628032) complete valid t506 (by decide +kernel)
  have pool505_506 := stitch w505 w506 (by decide) (by decide)
  have pool504_506 := stitch w504 pool505_506 (by decide) (by decide)
  have v51 : wins 528482304 531628032 = 13303 := total pool504_506 (by decide +kernel)
  have acc51 : wins 475187712 531628032 = 238034 := extend acc48 v51 (by decide) (by decide)
  have w507 := slot_ok (k := 507) (l := 531628032) (h := 532676608) complete valid t507 (by decide +kernel)
  have w508 := slot_ok (k := 508) (l := 532676608) (h := 533725184) complete valid t508 (by decide +kernel)
  have w509 := slot_ok (k := 509) (l := 533725184) (h := 534773760) complete valid t509 (by decide +kernel)
  have pool508_509 := stitch w508 w509 (by decide) (by decide)
  have pool507_509 := stitch w507 pool508_509 (by decide) (by decide)
  have v54 : wins 531628032 534773760 = 13190 := total pool507_509 (by decide +kernel)
  have acc54 : wins 475187712 534773760 = 251224 := extend acc51 v54 (by decide) (by decide)
  have w510 := slot_ok (k := 510) (l := 534773760) (h := 535822336) complete valid t510 (by decide +kernel)
  have w511 := slot_ok (k := 511) (l := 535822336) (h := 536870912) complete valid t511 (by decide +kernel)
  have w512 := slot_ok (k := 512) (l := 536870912) (h := 537919488) complete valid t512 (by decide +kernel)
  have pool511_512 := stitch w511 w512 (by decide) (by decide)
  have pool510_512 := stitch w510 pool511_512 (by decide) (by decide)
  have v57 : wins 534773760 537919488 = 13261 := total pool510_512 (by decide +kernel)
  have acc57 : wins 475187712 537919488 = 264485 := extend acc54 v57 (by decide) (by decide)
  have w513 := slot_ok (k := 513) (l := 537919488) (h := 538968064) complete valid t513 (by decide +kernel)
  have w514 := slot_ok (k := 514) (l := 538968064) (h := 540016640) complete valid t514 (by decide +kernel)
  have w515 := slot_ok (k := 515) (l := 540016640) (h := 541065216) complete valid t515 (by decide +kernel)
  have pool514_515 := stitch w514 w515 (by decide) (by decide)
  have pool513_515 := stitch w513 pool514_515 (by decide) (by decide)
  have v60 : wins 537919488 541065216 = 13196 := total pool513_515 (by decide +kernel)
  have acc60 : wins 475187712 541065216 = 277681 := extend acc57 v60 (by decide) (by decide)
  have w516 := slot_ok (k := 516) (l := 541065216) (h := 542113792) complete valid t516 (by decide +kernel)
  have w517 := slot_ok (k := 517) (l := 542113792) (h := 543162368) complete valid t517 (by decide +kernel)
  have w518 := slot_ok (k := 518) (l := 543162368) (h := 544210944) complete valid t518 (by decide +kernel)
  have pool517_518 := stitch w517 w518 (by decide) (by decide)
  have pool516_518 := stitch w516 pool517_518 (by decide) (by decide)
  have v63 : wins 541065216 544210944 = 13239 := total pool516_518 (by decide +kernel)
  have acc63 : wins 475187712 544210944 = 290920 := extend acc60 v63 (by decide) (by decide)
  have w519 := slot_ok (k := 519) (l := 544210944) (h := 545259520) complete valid t519 (by decide +kernel)
  have w520 := slot_ok (k := 520) (l := 545259520) (h := 546308096) complete valid t520 (by decide +kernel)
  have w521 := slot_ok (k := 521) (l := 546308096) (h := 547356672) complete valid t521 (by decide +kernel)
  have pool520_521 := stitch w520 w521 (by decide) (by decide)
  have pool519_521 := stitch w519 pool520_521 (by decide) (by decide)
  have v66 : wins 544210944 547356672 = 13230 := total pool519_521 (by decide +kernel)
  have acc66 : wins 475187712 547356672 = 304150 := extend acc63 v66 (by decide) (by decide)
  have w522 := slot_ok (k := 522) (l := 547356672) (h := 548405248) complete valid t522 (by decide +kernel)
  have w523 := slot_ok (k := 523) (l := 548405248) (h := 549453824) complete valid t523 (by decide +kernel)
  have w524 := slot_ok (k := 524) (l := 549453824) (h := 550160896) complete valid t524 (by decide +kernel)
  have pool523_524 := stitch w523 w524 (by decide) (by decide)
  have pool522_524 := stitch w522 pool523_524 (by decide) (by decide)
  have v69 : wins 547356672 550160896 = 11831 := total pool522_524 (by decide +kernel)
  have acc69 : wins 475187712 550160896 = 315981 := extend acc66 v69 (by decide) (by decide)
  exact acc69
end Series6

theorem OMA.solution : OMA.R_oeis_a140454_R1_H4_R1_H3_R1.H2 := Series6.interval
